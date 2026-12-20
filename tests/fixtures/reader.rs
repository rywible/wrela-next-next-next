use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const FIXTURE_FORMAT_VERSION: &str = "wrela-fixtures-v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SuiteKind {
    Blobs,
    Hol,
    DetWasm,
    Pr10Vectors,
}

impl SuiteKind {
    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "blobs" => Ok(Self::Blobs),
            "hol" => Ok(Self::Hol),
            "detwasm" => Ok(Self::DetWasm),
            "pr10_vectors" => Ok(Self::Pr10Vectors),
            other => Err(format!("unknown fixture suite kind `{other}`")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManifestEntry {
    pub suite: String,
    pub file: String,
    pub kind: SuiteKind,
    pub generator_seed: String,
    pub expected_cases: usize,
    pub sha256_hex: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixtureManifest {
    pub format_version: String,
    pub lean_toolchain: String,
    pub source_git_revision: String,
    pub entries: Vec<ManifestEntry>,
}

impl FixtureManifest {
    pub fn find_entry(&self, suite: &str) -> Result<&ManifestEntry, String> {
        self.entries
            .iter()
            .find(|e| e.suite == suite)
            .ok_or_else(|| format!("manifest missing suite `{suite}`"))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HolFixtureCase {
    pub label: String,
    pub modules: Vec<([u8; 32], Vec<u8>)>,
    pub proofs: Vec<Vec<u8>>,
    pub expect_ok: Vec<bool>,
    pub expected_output: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DetWasmFixtureCase {
    pub label: String,
    pub mode: String,
    pub wasm: Vec<u8>,
    pub input: Vec<u8>,
    pub fuel: u64,
    pub expected_output: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pr10ReferenceVector {
    pub name: String,
    pub wasm: Vec<u8>,
    pub byte_len: usize,
    pub sha256_hex: String,
    pub lean_file: String,
    pub lean_def: String,
    pub lean_theorem: String,
    pub contract: String,
    pub fuel_bound: u64,
    pub domain_size: u64,
}

#[derive(Debug)]
struct BlobSlot {
    bid: String,
    digest_hex: String,
    expected_len: usize,
    raw_hex: String,
    decoded: OnceLock<Result<Vec<u8>, String>>,
}

impl BlobSlot {
    fn resolve(&self) -> Result<&[u8], String> {
        let res = self.decoded.get_or_init(|| {
            let bytes = if self.raw_hex == "-" {
                Vec::new()
            } else {
                from_hex(&self.raw_hex)?
            };
            if bytes.len() != self.expected_len {
                return Err(format!(
                    "blobs.tsv: blob `{}` length mismatch (expected {}, got {})",
                    self.bid,
                    self.expected_len,
                    bytes.len()
                ));
            }
            let actual_hex = to_hex(&sha256(&bytes));
            if actual_hex != self.digest_hex {
                return Err(format!(
                    "blobs.tsv: blob `{}` SHA-256 mismatch (expected {}, got {actual_hex})",
                    self.bid, self.digest_hex
                ));
            }
            Ok(bytes)
        });
        match res {
            Ok(bytes) => Ok(bytes.as_slice()),
            Err(err) => Err(err.clone()),
        }
    }
}

#[derive(Debug)]
pub struct FixtureStore {
    dir: PathBuf,
    manifest: FixtureManifest,
    blobs: BTreeMap<String, BlobSlot>,
}

static WORKSPACE_STORE: OnceLock<FixtureStore> = OnceLock::new();

impl FixtureStore {
    pub fn workspace() -> &'static Self {
        WORKSPACE_STORE.get_or_init(|| {
            let dir = find_workspace_fixtures_dir()
                .expect("locate tests/fixtures/manifest.tsv from workspace");
            Self::load_dir(&dir).expect("load and verify workspace test fixtures")
        })
    }

    pub fn load_dir(dir: &Path) -> Result<Self, String> {
        let manifest_path = dir.join("manifest.tsv");
        let manifest_text = fs::read_to_string(&manifest_path)
            .map_err(|e| format!("read {}: {e}", manifest_path.display()))?;
        let manifest = parse_manifest(&manifest_text)?;

        let blobs_entry = manifest.find_entry("blobs")?;
        if blobs_entry.kind != SuiteKind::Blobs {
            return Err("manifest `blobs` entry must have kind `blobs`".to_string());
        }
        let blobs_text = read_and_verify_file(dir, blobs_entry)?;
        let blobs = parse_blob_index(&blobs_text, blobs_entry.expected_cases)?;

        Ok(Self {
            dir: dir.to_path_buf(),
            manifest,
            blobs,
        })
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn manifest(&self) -> &FixtureManifest {
        &self.manifest
    }

    pub fn blob_count(&self) -> usize {
        self.blobs.len()
    }

    /// Verify SHA-256 digest and exact case count of every file and every blob recorded in `manifest.tsv`.
    pub fn verify_all_manifest_files(&self) -> Result<usize, String> {
        let mut total_items = 0usize;
        for entry in &self.manifest.entries {
            match entry.kind {
                SuiteKind::Blobs => {
                    if self.blobs.len() != entry.expected_cases {
                        return Err(format!(
                            "blobs count mismatch: expected {}, got {}",
                            entry.expected_cases,
                            self.blobs.len()
                        ));
                    }
                    for slot in self.blobs.values() {
                        slot.resolve()?;
                    }
                }
                SuiteKind::Hol => {
                    let cases = self.load_hol_suite(&entry.suite)?;
                    total_items += cases.len();
                }
                SuiteKind::DetWasm => {
                    let cases = self.load_detwasm_suite(&entry.suite)?;
                    total_items += cases.len();
                }
                SuiteKind::Pr10Vectors => {
                    let vectors = self.load_pr10_vectors(&entry.suite)?;
                    total_items += vectors.len();
                }
            }
        }
        Ok(total_items)
    }

    pub fn load_hol_suite(&self, suite: &str) -> Result<Vec<HolFixtureCase>, String> {
        let entry = self.manifest.find_entry(suite)?;
        if entry.kind != SuiteKind::Hol {
            return Err(format!(
                "suite `{suite}` has kind {:?}, expected Hol",
                entry.kind
            ));
        }
        let text = read_and_verify_file(&self.dir, entry)?;
        self.parse_hol_suite_str(suite, &text, entry.expected_cases)
    }

    pub fn parse_hol_suite_str(
        &self,
        suite: &str,
        text: &str,
        expected_cases: usize,
    ) -> Result<Vec<HolFixtureCase>, String> {
        let mut cases = Vec::with_capacity(expected_cases);
        let mut saw_header = false;
        for (line_no, raw) in text.lines().enumerate() {
            let line = raw.trim_end_matches('\r');
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if !saw_header {
                if line != "label\tmodules\tproofs\texpect_ok\texpected_output" {
                    return Err(format!(
                        "{suite}:{}: unexpected HOL header `{line}`",
                        line_no + 1
                    ));
                }
                saw_header = true;
                continue;
            }
            let cols: Vec<&str> = line.split('\t').collect();
            if cols.len() != 5 {
                return Err(format!(
                    "{suite}:{}: expected 5 columns, got {}",
                    line_no + 1,
                    cols.len()
                ));
            }
            let label = cols[0].to_string();
            let mut modules = Vec::new();
            if cols[1] != "-" {
                for spec in cols[1].split(',') {
                    let (h_hex, b_ref) = spec.split_once(':').ok_or_else(|| {
                        format!("{suite}/{label}: malformed module spec `{spec}`")
                    })?;
                    let expected_hash = from_hex_hash(h_hex)?;
                    let bytes = self.resolve_bytes(b_ref)?;
                    let actual_hash = sha256(&bytes);
                    if actual_hash != expected_hash {
                        return Err(format!(
                            "{suite}/{label}: module hash mismatch (expected {}, got {})",
                            to_hex(&expected_hash),
                            to_hex(&actual_hash)
                        ));
                    }
                    modules.push((expected_hash, bytes));
                }
            }
            let mut proofs = Vec::new();
            for p_ref in cols[2].split(',') {
                proofs.push(self.resolve_bytes(p_ref)?);
            }
            let mut expect_ok = Vec::new();
            for flag in cols[3].split(',') {
                match flag {
                    "1" => expect_ok.push(true),
                    "0" => expect_ok.push(false),
                    other => {
                        return Err(format!(
                            "{suite}/{label}: invalid expect_ok flag `{other}`"
                        ));
                    }
                }
            }
            if proofs.len() != expect_ok.len() {
                return Err(format!(
                    "{suite}/{label}: proof count {} != expect_ok count {}",
                    proofs.len(),
                    expect_ok.len()
                ));
            }
            cases.push(HolFixtureCase {
                label,
                modules,
                proofs,
                expect_ok,
                expected_output: cols[4].to_string(),
            });
        }
        if !saw_header {
            return Err(format!("{suite}: missing column header"));
        }
        if cases.len() != expected_cases {
            return Err(format!(
                "{suite}: case count mismatch (manifest expects {expected_cases}, file has {})",
                cases.len()
            ));
        }
        Ok(cases)
    }

    pub fn load_detwasm_suite(&self, suite: &str) -> Result<Vec<DetWasmFixtureCase>, String> {
        let entry = self.manifest.find_entry(suite)?;
        if entry.kind != SuiteKind::DetWasm {
            return Err(format!(
                "suite `{suite}` has kind {:?}, expected DetWasm",
                entry.kind
            ));
        }
        let text = read_and_verify_file(&self.dir, entry)?;
        self.parse_detwasm_suite_str(suite, &text, entry.expected_cases)
    }

    pub fn parse_detwasm_suite_str(
        &self,
        suite: &str,
        text: &str,
        expected_cases: usize,
    ) -> Result<Vec<DetWasmFixtureCase>, String> {
        let mut cases = Vec::with_capacity(expected_cases);
        let mut saw_header = false;
        for (line_no, raw) in text.lines().enumerate() {
            let line = raw.trim_end_matches('\r');
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if !saw_header {
                if line != "label\tmode\twasm\tinput\tfuel\texpected_output" {
                    return Err(format!(
                        "{suite}:{}: unexpected DetWasm header `{line}`",
                        line_no + 1
                    ));
                }
                saw_header = true;
                continue;
            }
            let cols: Vec<&str> = line.split('\t').collect();
            if cols.len() != 6 {
                return Err(format!(
                    "{suite}:{}: expected 6 columns, got {}",
                    line_no + 1,
                    cols.len()
                ));
            }
            let label = cols[0].to_string();
            let mode = cols[1].to_string();
            let wasm = self.resolve_bytes(cols[2])?;
            let input = self.resolve_bytes(cols[3])?;
            let fuel = cols[4]
                .parse::<u64>()
                .map_err(|e| format!("{suite}/{label}: invalid fuel `{}`: {e}", cols[4]))?;
            cases.push(DetWasmFixtureCase {
                label,
                mode,
                wasm,
                input,
                fuel,
                expected_output: cols[5].to_string(),
            });
        }
        if !saw_header {
            return Err(format!("{suite}: missing column header"));
        }
        if cases.len() != expected_cases {
            return Err(format!(
                "{suite}: case count mismatch (manifest expects {expected_cases}, file has {})",
                cases.len()
            ));
        }
        Ok(cases)
    }

    pub fn load_pr10_vectors(&self, suite: &str) -> Result<Vec<Pr10ReferenceVector>, String> {
        let entry = self.manifest.find_entry(suite)?;
        if entry.kind != SuiteKind::Pr10Vectors {
            return Err(format!(
                "suite `{suite}` has kind {:?}, expected Pr10Vectors",
                entry.kind
            ));
        }
        let text = read_and_verify_file(&self.dir, entry)?;
        let mut vectors = Vec::with_capacity(entry.expected_cases);
        let mut saw_header = false;
        for (line_no, raw) in text.lines().enumerate() {
            let line = raw.trim_end_matches('\r');
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if !saw_header {
                if line
                    != "name\twasm\tbyte_len\tsha256\tlean_file\tlean_def\tlean_theorem\tcontract\tfuel_bound\tdomain_size"
                {
                    return Err(format!(
                        "{suite}:{}: unexpected PR-10 vectors header `{line}`",
                        line_no + 1
                    ));
                }
                saw_header = true;
                continue;
            }
            let cols: Vec<&str> = line.split('\t').collect();
            if cols.len() != 10 {
                return Err(format!(
                    "{suite}:{}: expected 10 columns, got {}",
                    line_no + 1,
                    cols.len()
                ));
            }
            let name = cols[0].to_string();
            let wasm = self.resolve_bytes(cols[1])?;
            let byte_len = cols[2]
                .parse::<usize>()
                .map_err(|e| format!("{suite}/{name}: invalid byte_len: {e}"))?;
            let sha256_hex = cols[3].to_string();
            if wasm.len() != byte_len {
                return Err(format!(
                    "{suite}/{name}: byte_len mismatch (expected {byte_len}, got {})",
                    wasm.len()
                ));
            }
            let actual_hex = to_hex(&sha256(&wasm));
            if actual_hex != sha256_hex {
                return Err(format!(
                    "{suite}/{name}: vector sha256 mismatch (expected {sha256_hex}, got {actual_hex})"
                ));
            }
            let fuel_bound = cols[8]
                .parse::<u64>()
                .map_err(|e| format!("{suite}/{name}: invalid fuel_bound: {e}"))?;
            let domain_size = cols[9]
                .parse::<u64>()
                .map_err(|e| format!("{suite}/{name}: invalid domain_size: {e}"))?;
            vectors.push(Pr10ReferenceVector {
                name,
                wasm,
                byte_len,
                sha256_hex,
                lean_file: cols[4].to_string(),
                lean_def: cols[5].to_string(),
                lean_theorem: cols[6].to_string(),
                contract: cols[7].to_string(),
                fuel_bound,
                domain_size,
            });
        }
        if !saw_header {
            return Err(format!("{suite}: missing column header"));
        }
        if vectors.len() != entry.expected_cases {
            return Err(format!(
                "{suite}: vector count mismatch (manifest expects {}, file has {})",
                entry.expected_cases,
                vectors.len()
            ));
        }
        Ok(vectors)
    }

    pub fn load_pr10_vector(&self, name: &str) -> Result<Pr10ReferenceVector, String> {
        let vectors = self.load_pr10_vectors("pr10_reference_vectors")?;
        vectors
            .into_iter()
            .find(|v| v.name == name)
            .ok_or_else(|| format!("pr10_reference_vectors missing `{name}`"))
    }

    fn resolve_bytes(&self, token: &str) -> Result<Vec<u8>, String> {
        if token == "-" {
            return Ok(Vec::new());
        }
        if let Some(blob_id) = token.strip_prefix('@') {
            let slot = self
                .blobs
                .get(blob_id)
                .ok_or_else(|| format!("unknown fixture blob id `{blob_id}`"))?;
            return Ok(slot.resolve()?.to_vec());
        }
        from_hex(token)
    }
}

pub fn find_workspace_fixtures_dir() -> Result<PathBuf, String> {
    let start = Path::new(env!("CARGO_MANIFEST_DIR"));
    for ancestor in start.ancestors() {
        let candidate = ancestor.join("tests/fixtures");
        if candidate.join("manifest.tsv").is_file() {
            return Ok(candidate);
        }
    }
    Err(format!(
        "could not locate tests/fixtures/manifest.tsv starting from {}",
        start.display()
    ))
}

fn read_and_verify_file(dir: &Path, entry: &ManifestEntry) -> Result<String, String> {
    let path = dir.join(&entry.file);
    let raw = fs::read(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let actual_hex = to_hex(&sha256(&raw));
    if actual_hex != entry.sha256_hex {
        return Err(format!(
            "SHA-256 mismatch for fixture file {} (suite `{}`): manifest expects {}, got {}",
            entry.file, entry.suite, entry.sha256_hex, actual_hex
        ));
    }
    String::from_utf8(raw).map_err(|e| format!("invalid utf8 in {}: {e}", path.display()))
}

pub fn parse_manifest(text: &str) -> Result<FixtureManifest, String> {
    let mut format_version = None;
    let mut lean_toolchain = None;
    let mut source_git_revision = None;
    let mut saw_header = false;
    let mut entries = Vec::new();
    let mut seen_suites = HashSet::new();

    for (line_no, raw) in text.lines().enumerate() {
        let line = raw.trim_end_matches('\r');
        if line.is_empty() {
            continue;
        }
        if let Some(meta) = line.strip_prefix("# ") {
            if let Some((key, val)) = meta.split_once('\t') {
                match key {
                    "format_version" => format_version = Some(val.to_string()),
                    "lean_toolchain" => lean_toolchain = Some(val.to_string()),
                    "source_git_revision" => source_git_revision = Some(val.to_string()),
                    _ => {}
                }
            }
            continue;
        }
        if !saw_header {
            if line != "suite\tfile\tkind\tgenerator_seed\tcases\tsha256" {
                return Err(format!(
                    "manifest.tsv:{}: unexpected header `{line}`",
                    line_no + 1
                ));
            }
            saw_header = true;
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 6 {
            return Err(format!(
                "manifest.tsv:{}: expected 6 columns, got {}",
                line_no + 1,
                cols.len()
            ));
        }
        let suite = cols[0].to_string();
        if !seen_suites.insert(suite.clone()) {
            return Err(format!("manifest.tsv: duplicate suite `{suite}`"));
        }
        let file = cols[1].to_string();
        let kind = SuiteKind::parse(cols[2])?;
        let generator_seed = cols[3].to_string();
        let expected_cases = cols[4]
            .parse::<usize>()
            .map_err(|e| format!("manifest.tsv:{}: invalid cases `{}`: {e}", line_no + 1, cols[4]))?;
        let sha256_hex = cols[5].to_string();
        from_hex_hash(&sha256_hex)?;
        entries.push(ManifestEntry {
            suite,
            file,
            kind,
            generator_seed,
            expected_cases,
            sha256_hex,
        });
    }

    let format_version =
        format_version.ok_or_else(|| "manifest.tsv missing `# format_version`".to_string())?;
    if format_version != FIXTURE_FORMAT_VERSION {
        return Err(format!(
            "unsupported fixture format_version `{format_version}` (expected `{FIXTURE_FORMAT_VERSION}`)"
        ));
    }
    let lean_toolchain =
        lean_toolchain.ok_or_else(|| "manifest.tsv missing `# lean_toolchain`".to_string())?;
    let source_git_revision = source_git_revision
        .ok_or_else(|| "manifest.tsv missing `# source_git_revision`".to_string())?;
    if lean_toolchain.is_empty() || source_git_revision.is_empty() {
        return Err("manifest.tsv has empty toolchain or source_git_revision".to_string());
    }
    if !saw_header || entries.is_empty() {
        return Err("manifest.tsv contains no fixture entries".to_string());
    }

    Ok(FixtureManifest {
        format_version,
        lean_toolchain,
        source_git_revision,
        entries,
    })
}

fn parse_blob_index(text: &str, expected_count: usize) -> Result<BTreeMap<String, BlobSlot>, String> {
    let mut blobs = BTreeMap::new();
    let mut saw_header = false;
    for (line_no, raw) in text.lines().enumerate() {
        let line = raw.trim_end_matches('\r');
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if !saw_header {
            if line != "blob_id\tsha256\tbyte_len\thex" {
                return Err(format!(
                    "blobs.tsv:{}: unexpected header `{line}`",
                    line_no + 1
                ));
            }
            saw_header = true;
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 4 {
            return Err(format!(
                "blobs.tsv:{}: expected 4 columns, got {}",
                line_no + 1,
                cols.len()
            ));
        }
        let bid = cols[0];
        let digest_hex = cols[1];
        let expected_len = cols[2]
            .parse::<usize>()
            .map_err(|e| format!("blobs.tsv:{}: invalid byte_len: {e}", line_no + 1))?;
        if !digest_hex.starts_with(bid) || bid.len() != 16 || digest_hex.len() != 64 {
            return Err(format!(
                "blobs.tsv:{}: blob_id `{bid}` does not match 16-hex prefix of {digest_hex}",
                line_no + 1
            ));
        }
        let slot = BlobSlot {
            bid: bid.to_string(),
            digest_hex: digest_hex.to_string(),
            expected_len,
            raw_hex: cols[3].to_string(),
            decoded: OnceLock::new(),
        };
        if blobs.insert(bid.to_string(), slot).is_some() {
            return Err(format!("blobs.tsv:{}: duplicate blob_id `{bid}`", line_no + 1));
        }
    }
    if !saw_header {
        return Err("blobs.tsv: missing column header".to_string());
    }
    if blobs.len() != expected_count {
        return Err(format!(
            "blobs.tsv: count mismatch (manifest expects {expected_count}, file has {})",
            blobs.len()
        ));
    }
    Ok(blobs)
}

pub fn to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex byte 0x{b:02x}")),
    }
}

pub fn from_hex(s: &str) -> Result<Vec<u8>, String> {
    let raw = s.as_bytes();
    if !raw.len().is_multiple_of(2) {
        return Err(format!("odd-length hex string ({} chars)", raw.len()));
    }
    let mut out = Vec::with_capacity(raw.len() / 2);
    for pair in raw.as_chunks::<2>().0 {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

pub fn from_hex_hash(s: &str) -> Result<[u8; 32], String> {
    let bytes = from_hex(s)?;
    if bytes.len() != 32 {
        return Err(format!(
            "expected 32-byte SHA-256 hex digest, got {} bytes",
            bytes.len()
        ));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&bytes);
    Ok(out)
}

const SHA256_H0: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
    0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7, 0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for (i, chunk) in block.as_chunks::<4>().0.iter().enumerate() {
        w[i] = u32::from_be_bytes(*chunk);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    let delta = [a, b, c, d, e, f, g, h];
    for i in 0..8 {
        state[i] = state[i].wrapping_add(delta[i]);
    }
}

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut state = SHA256_H0;
    let (blocks, rem) = data.as_chunks::<64>();
    for block in blocks {
        sha256_compress(&mut state, block);
    }
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    let total_len = if rem.len() < 56 { 64 } else { 128 };
    let bit_len = (data.len() as u64).wrapping_mul(8);
    tail[total_len - 8..total_len].copy_from_slice(&bit_len.to_be_bytes());
    let first: &[u8; 64] = tail[..64].try_into().expect("first tail block");
    sha256_compress(&mut state, first);
    if total_len == 128 {
        let second: &[u8; 64] = tail[64..128].try_into().expect("second tail block");
        sha256_compress(&mut state, second);
    }
    let mut out = [0u8; 32];
    for (i, word) in state.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}
