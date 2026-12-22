//! CLI handlers for `wrela cas` (`publish` and `fetch [--verify-genesis]`, Stage 4 PR-52).
//!
//! Zero `unsafe`, zero `unwrap`/`expect`/`panic!`, and fail-closed verification of
//! dual-family `v2:sha512+sha3_512` digests, tar path safety, and cold `holw-seed` replay.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{self, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use archive_policy::{parse_json_value, JsonVal};
use holw_core::seed::seed_binary_path;
use holw_sdk::v2::{
    hv2_chk, hv2_holb, hv2_ledger, hv2_reg, Digest128, HashV2, V2LedgerRecord, DIGEST_ALG_NAME_V2,
    LEDGER_KIND_CHK, LEDGER_KIND_HOLB, LEDGER_KIND_REG, LEDGER_RECORD_BYTES,
};

pub const CAS_MANIFEST_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_RELEASE_TAG: &str = "v0.4.0-m3";
pub const DEFAULT_MANIFEST_PATH: &str = "archive/cas/manifest.json";

const MAX_TAR_STREAM_BYTES: u64 = 512 * 1024 * 1024;
const MAX_SINGLE_TAR_ENTRY_BYTES: u64 = 64 * 1024 * 1024;
const MAX_TAR_META_BYTES: u64 = 64 * 1024;
const TAR_BLOCK_BYTES: usize = 512;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CasBlobKind {
    Holb,
    Reg,
    Chk,
}

impl CasBlobKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Holb => "holb",
            Self::Reg => "reg",
            Self::Chk => "chk",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "holb" => Ok(Self::Holb),
            "reg" => Ok(Self::Reg),
            "chk" => Ok(Self::Chk),
            other => Err(format!(
                "invalid blob kind `{other}` (expected holb|reg|chk)"
            )),
        }
    }

    pub fn from_ledger_kind(kind: u8) -> Result<Self, String> {
        match kind {
            LEDGER_KIND_HOLB => Ok(Self::Holb),
            LEDGER_KIND_REG => Ok(Self::Reg),
            LEDGER_KIND_CHK => Ok(Self::Chk),
            other => Err(format!("invalid v2 ledger record kind {other}")),
        }
    }

    pub const fn to_ledger_kind(self) -> u8 {
        match self {
            Self::Holb => LEDGER_KIND_HOLB,
            Self::Reg => LEDGER_KIND_REG,
            Self::Chk => LEDGER_KIND_CHK,
        }
    }

    pub fn hash_blob(self, bytes: &[u8]) -> Digest128 {
        match self {
            Self::Holb => hv2_holb(bytes),
            Self::Reg => hv2_reg(bytes),
            Self::Chk => hv2_chk(bytes),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CasManifestBlob {
    pub kind: CasBlobKind,
    pub digest: String,
    pub bytes: u64,
}

impl CasManifestBlob {
    pub fn cas_rel_path(&self) -> Result<String, String> {
        let d = Digest128::from_hex(&self.digest)
            .map_err(|e| format!("invalid blob digest `{}`: {e}", self.digest))?;
        Ok(d.cas_rel_path(self.kind.as_str()))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CasManifest {
    pub schema_version: u32,
    pub digest_alg: String,
    pub release_tag: String,
    pub archive_name: String,
    pub archive_sha512: String,
    pub archive_sha3_512: String,
    pub ledger_tip: String,
    pub ledger_entries: u64,
    pub blobs: Vec<CasManifestBlob>,
}

impl CasManifest {
    pub fn validate(&self) -> Result<(), String> {
        if self.schema_version != CAS_MANIFEST_SCHEMA_VERSION {
            return Err(format!(
                "unsupported CAS manifest schema_version {} (expected {CAS_MANIFEST_SCHEMA_VERSION})",
                self.schema_version
            ));
        }
        if self.digest_alg != DIGEST_ALG_NAME_V2 {
            return Err(format!(
                "unsupported CAS manifest digest_alg `{}` (expected `{DIGEST_ALG_NAME_V2}`)",
                self.digest_alg
            ));
        }
        validate_safe_release_tag(&self.release_tag)?;
        validate_safe_archive_name(&self.archive_name)?;
        if !is_lower_hex(&self.archive_sha512, 128) {
            return Err("manifest archive_sha512 must be 128 lowercase hex chars".to_owned());
        }
        if !is_lower_hex(&self.archive_sha3_512, 128) {
            return Err("manifest archive_sha3_512 must be 128 lowercase hex chars".to_owned());
        }
        if !is_lower_hex(&self.ledger_tip, 256) {
            return Err("manifest ledger_tip must be 256 lowercase hex chars".to_owned());
        }
        if self.ledger_entries > 0 && self.blobs.is_empty() {
            return Err(
                "manifest has ledger_entries > 0 but empty blobs list".to_owned(),
            );
        }
        if self.ledger_entries == 0 && !self.blobs.is_empty() {
            return Err(
                "manifest has ledger_entries == 0 but non-empty blobs list".to_owned(),
            );
        }

        let mut seen_rel_paths = BTreeSet::new();
        let mut prev_key: Option<(&str, CasBlobKind)> = None;
        for (idx, blob) in self.blobs.iter().enumerate() {
            if !is_lower_hex(&blob.digest, 256) {
                return Err(format!(
                    "manifest blobs[{idx}].digest must be 256 lowercase hex chars"
                ));
            }
            if blob.bytes == 0 {
                return Err(format!(
                    "manifest blobs[{idx}].bytes must be greater than zero"
                ));
            }
            let cur_key = (blob.digest.as_str(), blob.kind);
            if let Some(prev) = prev_key {
                if cur_key <= prev {
                    return Err(format!(
                        "manifest blobs must be strictly sorted by (digest, kind) with no duplicates (index {idx})"
                    ));
                }
            }
            prev_key = Some(cur_key);

            let rel = blob.cas_rel_path()?;
            if !seen_rel_paths.insert(rel.clone()) {
                return Err(format!(
                    "manifest contains colliding blob relative path `{rel}`"
                ));
            }
        }
        Ok(())
    }

    pub fn from_json(raw: &str) -> Result<Self, String> {
        let root = parse_json_value(raw)
            .map_err(|e| format!("failed to parse CAS manifest JSON: {e}"))?;
        let obj = root
            .as_obj()
            .ok_or_else(|| "CAS manifest root must be a JSON object".to_owned())?;

        const ALLOWED_ROOT_KEYS: &[&str] = &[
            "schema_version",
            "digest_alg",
            "release_tag",
            "archive_name",
            "archive_sha512",
            "archive_sha3_512",
            "ledger_tip",
            "ledger_entries",
            "blobs",
        ];
        for k in obj.keys() {
            if !ALLOWED_ROOT_KEYS.contains(&k.as_str()) {
                return Err(format!("unknown CAS manifest field `{k}`"));
            }
        }

        let schema_version_u64 = req_u64(obj, "schema_version")?;
        let schema_version = u32::try_from(schema_version_u64)
            .map_err(|_| "manifest schema_version exceeds u32".to_owned())?;
        let digest_alg = req_str(obj, "digest_alg")?.to_owned();
        let release_tag = req_str(obj, "release_tag")?.to_owned();
        let archive_name = req_str(obj, "archive_name")?.to_owned();
        let archive_sha512 = req_str(obj, "archive_sha512")?.to_owned();
        let archive_sha3_512 = req_str(obj, "archive_sha3_512")?.to_owned();
        let ledger_tip = req_str(obj, "ledger_tip")?.to_owned();
        let ledger_entries = req_u64(obj, "ledger_entries")?;

        let blobs_arr = obj
            .get("blobs")
            .and_then(JsonVal::as_array)
            .ok_or_else(|| "manifest missing array field `blobs`".to_owned())?;
        let mut blobs = Vec::with_capacity(blobs_arr.len());
        const ALLOWED_BLOB_KEYS: &[&str] = &["kind", "digest", "bytes"];
        for (idx, item) in blobs_arr.iter().enumerate() {
            let bobj = item
                .as_obj()
                .ok_or_else(|| format!("manifest blobs[{idx}] must be a JSON object"))?;
            for k in bobj.keys() {
                if !ALLOWED_BLOB_KEYS.contains(&k.as_str()) {
                    return Err(format!("unknown field `{k}` in manifest blobs[{idx}]"));
                }
            }
            let kind = CasBlobKind::parse(req_str(bobj, "kind")?)?;
            let digest = req_str(bobj, "digest")?.to_owned();
            let bytes = req_u64(bobj, "bytes")?;
            blobs.push(CasManifestBlob {
                kind,
                digest,
                bytes,
            });
        }

        let manifest = Self {
            schema_version,
            digest_alg,
            release_tag,
            archive_name,
            archive_sha512,
            archive_sha3_512,
            ledger_tip,
            ledger_entries,
            blobs,
        };
        manifest.validate()?;
        Ok(manifest)
    }

    pub fn load_from_file(path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read CAS manifest {}: {e}", path.display()))?;
        Self::from_json(&raw)
    }

    pub fn to_canonical_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        let _ = writeln!(out, "  \"schema_version\": {},", self.schema_version);
        out.push_str("  \"digest_alg\": ");
        push_json_string(&mut out, &self.digest_alg);
        out.push_str(",\n  \"release_tag\": ");
        push_json_string(&mut out, &self.release_tag);
        out.push_str(",\n  \"archive_name\": ");
        push_json_string(&mut out, &self.archive_name);
        out.push_str(",\n  \"archive_sha512\": ");
        push_json_string(&mut out, &self.archive_sha512);
        out.push_str(",\n  \"archive_sha3_512\": ");
        push_json_string(&mut out, &self.archive_sha3_512);
        out.push_str(",\n  \"ledger_tip\": ");
        push_json_string(&mut out, &self.ledger_tip);
        let _ = writeln!(out, ",\n  \"ledger_entries\": {},", self.ledger_entries);
        if self.blobs.is_empty() {
            out.push_str("  \"blobs\": []\n}\n");
            return out;
        }
        out.push_str("  \"blobs\": [\n");
        for (idx, b) in self.blobs.iter().enumerate() {
            out.push_str("    {\n      \"kind\": ");
            push_json_string(&mut out, b.kind.as_str());
            out.push_str(",\n      \"digest\": ");
            push_json_string(&mut out, &b.digest);
            let _ = writeln!(out, ",\n      \"bytes\": {}", b.bytes);
            if idx + 1 < self.blobs.len() {
                out.push_str("    },\n");
            } else {
                out.push_str("    }\n");
            }
        }
        out.push_str("  ]\n}\n");
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CasAction {
    Help,
    Publish {
        cas_dir: PathBuf,
        out_path: PathBuf,
        manifest_path: PathBuf,
        release_tag: String,
        json: bool,
    },
    Fetch {
        manifest_path: PathBuf,
        cas_dir: PathBuf,
        source: Option<String>,
        verify_genesis: bool,
        json: bool,
    },
}

pub const CAS_HELP_TEXT: &str = "\
usage: wrela cas <subcommand> [options]

subcommands:
  publish   --cas <dir> --out <archive.tar.zst> [--manifest <manifest.json>]
            [--tag <tag>] [--json]
            Cold-replay <dir> through holw-seed, prune unreachable scratch,
            pack deterministic tar+zstd archive, and atomically write manifest.json.
  fetch     [--manifest <manifest.json>] --cas <dest_dir>
            [--source <local_file_or_url>] [--verify-genesis] [--json]
            Verify archive SHA-512 + SHA3-512, safely extract v2 ledger & blobs,
            verify every blob's v2:sha512+sha3_512 digest, and optionally cold-replay
            from genesis through holw-seed (--verify-genesis).
  --help
            Show this help message.
";

pub fn parse_cas_args(rest: &[String]) -> Result<CasAction, String> {
    let Some(sub) = rest.first().map(String::as_str) else {
        return Ok(CasAction::Help);
    };
    match sub {
        "-h" | "--help" | "help" => Ok(CasAction::Help),
        "publish" => {
            let mut cas_dir: Option<PathBuf> = None;
            let mut out_path: Option<PathBuf> = None;
            let mut manifest_path = PathBuf::from(DEFAULT_MANIFEST_PATH);
            let mut release_tag = DEFAULT_RELEASE_TAG.to_owned();
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CasAction::Help),
                    "--cas" => {
                        let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--out" => {
                        let v = rest.get(i + 1).ok_or("missing value for --out")?;
                        out_path = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--manifest" => {
                        let v = rest.get(i + 1).ok_or("missing value for --manifest")?;
                        manifest_path = PathBuf::from(v);
                        i += 2;
                    }
                    "--tag" => {
                        let v = rest.get(i + 1).ok_or("missing value for --tag")?;
                        release_tag = v.clone();
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!("unexpected argument `{other}` for cas publish"));
                    }
                }
            }
            let cas_dir = cas_dir.ok_or(
                "usage: wrela cas publish --cas <dir> --out <archive.tar.zst> [--manifest <manifest.json>] [--tag <tag>] [--json]",
            )?;
            let out_path = out_path.ok_or(
                "usage: wrela cas publish --cas <dir> --out <archive.tar.zst> [--manifest <manifest.json>] [--tag <tag>] [--json]",
            )?;
            Ok(CasAction::Publish {
                cas_dir,
                out_path,
                manifest_path,
                release_tag,
                json,
            })
        }
        "fetch" => {
            let mut manifest_path = PathBuf::from(DEFAULT_MANIFEST_PATH);
            let mut cas_dir: Option<PathBuf> = None;
            let mut source: Option<String> = None;
            let mut verify_genesis = false;
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CasAction::Help),
                    "--manifest" => {
                        let v = rest.get(i + 1).ok_or("missing value for --manifest")?;
                        manifest_path = PathBuf::from(v);
                        i += 2;
                    }
                    "--cas" => {
                        let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--source" => {
                        let v = rest.get(i + 1).ok_or("missing value for --source")?;
                        source = Some(v.clone());
                        i += 2;
                    }
                    "--verify-genesis" => {
                        verify_genesis = true;
                        i += 1;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!("unexpected argument `{other}` for cas fetch"));
                    }
                }
            }
            let cas_dir = cas_dir.ok_or(
                "usage: wrela cas fetch [--manifest <manifest.json>] --cas <dest_dir> [--source <local_file_or_url>] [--verify-genesis] [--json]",
            )?;
            Ok(CasAction::Fetch {
                manifest_path,
                cas_dir,
                source,
                verify_genesis,
                json,
            })
        }
        other => Err(format!(
            "unknown cas subcommand `{other}` (expected publish|fetch)"
        )),
    }
}

pub fn execute_cas_action(action: &CasAction) -> Result<String, String> {
    match action {
        CasAction::Help => Ok(CAS_HELP_TEXT.to_owned()),
        CasAction::Publish {
            cas_dir,
            out_path,
            manifest_path,
            release_tag,
            json,
        } => cmd_cas_publish(cas_dir, out_path, manifest_path, release_tag, *json),
        CasAction::Fetch {
            manifest_path,
            cas_dir,
            source,
            verify_genesis,
            json,
        } => cmd_cas_fetch(
            manifest_path,
            cas_dir,
            source.as_deref(),
            *verify_genesis,
            *json,
        ),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SeedReplayTip {
    tip_hex: String,
    entries: u64,
}

fn run_holw_seed_replay(cas_dir: &Path) -> Result<SeedReplayTip, String> {
    let seed_bin = seed_binary_path()
        .map_err(|e| format!("failed to locate or build holw-seed binary: {e}"))?;
    let output = Command::new(&seed_bin)
        .arg("replay")
        .arg("--cas")
        .arg(cas_dir)
        .output()
        .map_err(|e| format!("failed to spawn {}: {e}", seed_bin.display()))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        return Err(format!(
            "holw-seed replay --cas {} failed (status={}): stdout=`{stdout}` stderr=`{stderr}`",
            cas_dir.display(),
            output.status
        ));
    }
    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| format!("holw-seed replay emitted non-UTF-8 stdout: {e}"))?;
    parse_seed_replay_output(&stdout)
}

fn parse_seed_replay_output(stdout: &str) -> Result<SeedReplayTip, String> {
    let parts: Vec<&str> = stdout.split_whitespace().collect();
    if parts.len() != 4 || parts[0] != "tip" || parts[2] != "entries" {
        return Err(format!(
            "unexpected holw-seed replay output format: `{}`",
            stdout.trim()
        ));
    }
    if !is_lower_hex(parts[1], 256) {
        return Err(format!(
            "holw-seed replay returned invalid 256-hex tip `{}`",
            parts[1]
        ));
    }
    let entries = parts[3]
        .parse::<u64>()
        .map_err(|e| format!("holw-seed replay returned invalid entries count `{}`: {e}", parts[3]))?;
    Ok(SeedReplayTip {
        tip_hex: parts[1].to_owned(),
        entries,
    })
}

fn cmd_cas_publish(
    cas_dir: &Path,
    out_path: &Path,
    manifest_path: &Path,
    release_tag: &str,
    json: bool,
) -> Result<String, String> {
    validate_safe_release_tag(release_tag)?;
    let archive_name = out_path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| {
            format!(
                "invalid --out archive path `{}` (missing UTF-8 file name)",
                out_path.display()
            )
        })?
        .to_owned();
    validate_safe_archive_name(&archive_name)?;

    // 1. Cold-verify the source CAS directory through Layer-0 `holw-seed replay --cas`.
    let replay_tip = run_holw_seed_replay(cas_dir)?;

    // 2. Read and independently verify v2/ledger.bin and collect ONLY reachable blobs.
    let ledger_path = cas_dir.join("v2").join("ledger.bin");
    let ledger_bytes = fs::read(&ledger_path)
        .map_err(|e| format!("failed to read {}: {e}", ledger_path.display()))?;
    let (ledger_chunks, ledger_rem) = ledger_bytes.as_chunks::<LEDGER_RECORD_BYTES>();
    if !ledger_rem.is_empty() {
        return Err(format!(
            "{} length {} is not a multiple of {LEDGER_RECORD_BYTES}",
            ledger_path.display(),
            ledger_bytes.len()
        ));
    }
    let record_count = ledger_chunks.len() as u64;
    if record_count != replay_tip.entries {
        return Err(format!(
            "ledger record count mismatch: ledger.bin has {record_count} entries, holw-seed reported {}",
            replay_tip.entries
        ));
    }

    let mut running_tip = Digest128::ZERO;
    let mut reachable: BTreeMap<(String, CasBlobKind), (String, Vec<u8>)> = BTreeMap::new();

    for (idx, chunk) in ledger_chunks.iter().enumerate() {
        let rec = V2LedgerRecord::decode(chunk)
            .map_err(|e| format!("invalid ledger record at index {idx}: {e}"))?;
        if rec.entry_id != idx as u64 {
            return Err(format!(
                "ledger record {idx} has non-sequential entry_id {}",
                rec.entry_id
            ));
        }
        running_tip = hv2_ledger(&running_tip, chunk);

        let kind = CasBlobKind::from_ledger_kind(rec.kind)?;
        let digest_hex = rec.blob_digest.to_hex();
        let key = (digest_hex, kind);
        if let std::collections::btree_map::Entry::Vacant(slot) = reachable.entry(key) {
            let rel_path = rec.blob_digest.cas_rel_path(kind.as_str());
            let full_path = cas_dir.join(&rel_path);
            let blob_bytes = fs::read(&full_path)
                .map_err(|e| format!("missing reachable blob {}: {e}", full_path.display()))?;
            let actual_digest = kind.hash_blob(&blob_bytes);
            if actual_digest != rec.blob_digest {
                return Err(format!(
                    "blob digest mismatch for {}: expected {}, got {}",
                    full_path.display(),
                    rec.blob_digest.to_hex(),
                    actual_digest.to_hex()
                ));
            }
            slot.insert((rel_path, blob_bytes));
        }
    }

    if running_tip.to_hex() != replay_tip.tip_hex {
        return Err(format!(
            "ledger tip mismatch between Rust replay ({}) and holw-seed ({})",
            running_tip.to_hex(),
            replay_tip.tip_hex
        ));
    }

    // 3. Stage ONLY v2/ledger.bin and reachable blobs (all unreachable 3b scratch is pruned).
    let stage = TempDirGuard::new("publish")?;
    let stage_root = stage.path().join("root");
    let stage_v2 = stage_root.join("v2");
    fs::create_dir_all(&stage_v2)
        .map_err(|e| format!("create staging v2 dir {}: {e}", stage_v2.display()))?;
    fs::write(stage_v2.join("ledger.bin"), &ledger_bytes)
        .map_err(|e| format!("write staging ledger.bin: {e}"))?;

    let mut manifest_blobs = Vec::with_capacity(reachable.len());
    for ((digest, kind), (rel_path, bytes)) in &reachable {
        let dest = stage_root.join(rel_path);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("create staging shard dir {}: {e}", parent.display()))?;
        }
        fs::write(&dest, bytes)
            .map_err(|e| format!("write staging blob {}: {e}", dest.display()))?;
        manifest_blobs.push(CasManifestBlob {
            kind: *kind,
            digest: digest.clone(),
            bytes: bytes.len() as u64,
        });
    }

    // 4. Pack deterministic GNU tar + single-threaded zstd archive.
    let stage_tar = stage.path().join("pack.tar");
    let tar_out = Command::new("tar")
        .args([
            "--format=gnu",
            "--sort=name",
            "--mtime=@0",
            "--owner=0",
            "--group=0",
            "--numeric-owner",
            "--mode=u=rwX,go=rX",
            "-cf",
        ])
        .arg(&stage_tar)
        .arg("-C")
        .arg(&stage_root)
        .arg("v2")
        .output()
        .map_err(|e| format!("failed to run tar: {e}"))?;
    if !tar_out.status.success() {
        return Err(format!(
            "tar failed (status={}): {}",
            tar_out.status,
            String::from_utf8_lossy(&tar_out.stderr).trim()
        ));
    }

    let stage_zst = stage.path().join("pack.tar.zst");
    let zstd_out = Command::new("zstd")
        .args(["-q", "--no-progress", "-T1", "-f", "-o"])
        .arg(&stage_zst)
        .arg("--")
        .arg(&stage_tar)
        .output()
        .map_err(|e| format!("failed to run zstd: {e}"))?;
    if !zstd_out.status.success() {
        return Err(format!(
            "zstd failed (status={}): {}",
            zstd_out.status,
            String::from_utf8_lossy(&zstd_out.stderr).trim()
        ));
    }

    // 5. Compute untagged dual-family digests (SHA-512 + SHA3-512) and atomically install archive.
    let archive_digest = hash_file_untagged(&stage_zst)?;
    let archive_bytes = fs::metadata(&stage_zst)
        .map_err(|e| format!("stat packed archive: {e}"))?
        .len();
    atomic_install_file(&stage_zst, out_path)?;

    // 6. Build and atomically write canonical manifest.json.
    let manifest = CasManifest {
        schema_version: CAS_MANIFEST_SCHEMA_VERSION,
        digest_alg: DIGEST_ALG_NAME_V2.to_owned(),
        release_tag: release_tag.to_owned(),
        archive_name,
        archive_sha512: archive_digest.sha512_hex(),
        archive_sha3_512: archive_digest.sha3_512_hex(),
        ledger_tip: replay_tip.tip_hex,
        ledger_entries: replay_tip.entries,
        blobs: manifest_blobs,
    };
    manifest.validate()?;
    let manifest_json = manifest.to_canonical_json();
    atomic_write_bytes(manifest_path, manifest_json.as_bytes())?;

    if json {
        let mut out = String::new();
        out.push_str("{\"ok\":true,\"command\":\"cas publish\",\"archive\":");
        push_json_string(&mut out, &out_path.to_string_lossy());
        out.push_str(",\"manifest\":");
        push_json_string(&mut out, &manifest_path.to_string_lossy());
        out.push_str(",\"release_tag\":");
        push_json_string(&mut out, &manifest.release_tag);
        out.push_str(",\"archive_name\":");
        push_json_string(&mut out, &manifest.archive_name);
        let _ = write!(out, ",\"archive_bytes\":{archive_bytes}");
        out.push_str(",\"archive_sha512\":");
        push_json_string(&mut out, &manifest.archive_sha512);
        out.push_str(",\"archive_sha3_512\":");
        push_json_string(&mut out, &manifest.archive_sha3_512);
        out.push_str(",\"ledger_tip\":");
        push_json_string(&mut out, &manifest.ledger_tip);
        let _ = writeln!(
            out,
            ",\"ledger_entries\":{},\"blobs\":{}}}",
            manifest.ledger_entries,
            manifest.blobs.len()
        );
        Ok(out)
    } else {
        Ok(format!(
            "OK: cas publish archive={} ({archive_bytes} bytes) manifest={} entries={} blobs={} tip={}\n",
            out_path.display(),
            manifest_path.display(),
            manifest.ledger_entries,
            manifest.blobs.len(),
            manifest.ledger_tip
        ))
    }
}

fn cmd_cas_fetch(
    manifest_path: &Path,
    cas_dir: &Path,
    source: Option<&str>,
    verify_genesis: bool,
    json: bool,
) -> Result<String, String> {
    // 1. Load and strictly validate manifest.json.
    let manifest = CasManifest::load_from_file(manifest_path)?;

    // 2. Acquire archive file into temporary staging area (never touches `cas_dir` on failure).
    let stage = TempDirGuard::new("fetch")?;
    let archive_path = acquire_archive_file(source, &manifest, stage.path())?;

    // 3. Verify untagged SHA-512 AND SHA3-512 of the archive BEFORE decompressing or extracting.
    let actual_archive_digest = hash_file_untagged(&archive_path)?;
    if actual_archive_digest.sha512_hex() != manifest.archive_sha512 {
        return Err(format!(
            "archive SHA-512 mismatch before extraction: expected {}, got {}",
            manifest.archive_sha512,
            actual_archive_digest.sha512_hex()
        ));
    }
    if actual_archive_digest.sha3_512_hex() != manifest.archive_sha3_512 {
        return Err(format!(
            "archive SHA3-512 mismatch before extraction: expected {}, got {}",
            manifest.archive_sha3_512,
            actual_archive_digest.sha3_512_hex()
        ));
    }

    // 4. Safely decompress and parse tar stream into an isolated staging directory.
    let stage_cas = stage.path().join("cas_stage");
    fs::create_dir_all(&stage_cas)
        .map_err(|e| format!("create staging CAS dir {}: {e}", stage_cas.display()))?;
    let extracted_blobs = extract_and_verify_archive(&archive_path, &manifest, &stage_cas)?;

    // 5. Optional cold genesis verification through Layer-0 `holw-seed replay --cas`.
    let mut verified_tip: Option<SeedReplayTip> = None;
    if verify_genesis {
        let replay_tip = run_holw_seed_replay(&stage_cas)?;
        if replay_tip.tip_hex != manifest.ledger_tip {
            return Err(format!(
                "holw-seed genesis replay tip mismatch: manifest has {}, replay produced {}",
                manifest.ledger_tip, replay_tip.tip_hex
            ));
        }
        if replay_tip.entries != manifest.ledger_entries {
            return Err(format!(
                "holw-seed genesis replay entries mismatch: manifest has {}, replay produced {}",
                manifest.ledger_entries, replay_tip.entries
            ));
        }
        verified_tip = Some(replay_tip);
    }

    // 6. All checks passed! Install validated v2/ tree into `<cas_dir>/v2`.
    install_v2_tree(&stage_cas.join("v2"), cas_dir)?;

    if json {
        let mut out = String::new();
        out.push_str("{\"ok\":true,\"command\":\"cas fetch\",\"manifest\":");
        push_json_string(&mut out, &manifest_path.to_string_lossy());
        out.push_str(",\"cas\":");
        push_json_string(&mut out, &cas_dir.to_string_lossy());
        out.push_str(",\"release_tag\":");
        push_json_string(&mut out, &manifest.release_tag);
        out.push_str(",\"archive_name\":");
        push_json_string(&mut out, &manifest.archive_name);
        out.push_str(",\"ledger_tip\":");
        push_json_string(&mut out, &manifest.ledger_tip);
        let _ = writeln!(
            out,
            ",\"ledger_entries\":{},\"blobs_verified\":{},\"verify_genesis\":{},\"genesis_verified\":{}}}",
            manifest.ledger_entries,
            extracted_blobs,
            verify_genesis,
            verified_tip.is_some()
        );
        Ok(out)
    } else {
        Ok(format!(
            "OK: cas fetch cas={} entries={} blobs={} verify_genesis={} tip={}\n",
            cas_dir.display(),
            manifest.ledger_entries,
            extracted_blobs,
            verify_genesis,
            manifest.ledger_tip
        ))
    }
}

fn acquire_archive_file(
    source: Option<&str>,
    manifest: &CasManifest,
    stage_dir: &Path,
) -> Result<PathBuf, String> {
    match source {
        Some(src) => {
            if src.starts_with("https://") {
                let dst = stage_dir.join(&manifest.archive_name);
                let out = Command::new("curl")
                    .args([
                        "-fsSL",
                        "--proto",
                        "=https",
                        "--proto-redir",
                        "=https",
                        "-g",
                        "-o",
                    ])
                    .arg(&dst)
                    .arg("--")
                    .arg(src)
                    .output()
                    .map_err(|e| format!("failed to run curl for `{src}`: {e}"))?;
                if !out.status.success() {
                    return Err(format!(
                        "curl download of `{src}` failed (status={}): {}",
                        out.status,
                        String::from_utf8_lossy(&out.stderr).trim()
                    ));
                }
                Ok(dst)
            } else if src.starts_with("http://") {
                Err(format!(
                    "insecure http:// source `{src}` is forbidden (use https://, file://, or local path)"
                ))
            } else if let Some(rest) = src.strip_prefix("file://") {
                let path_str = rest.strip_prefix("localhost").unwrap_or(rest);
                if path_str.is_empty() {
                    return Err(format!("invalid file:// URL `{src}`"));
                }
                let p = PathBuf::from(path_str);
                if !p.is_file() {
                    return Err(format!(
                        "local archive file `{}` does not exist",
                        p.display()
                    ));
                }
                Ok(p)
            } else {
                let p = PathBuf::from(src);
                if !p.is_file() {
                    return Err(format!(
                        "local archive file `{}` does not exist",
                        p.display()
                    ));
                }
                Ok(p)
            }
        }
        None => {
            let dl_dir = stage_dir.join("gh_download");
            fs::create_dir_all(&dl_dir)
                .map_err(|e| format!("create download dir {}: {e}", dl_dir.display()))?;
            let out = Command::new("gh")
                .args(["release", "download", &manifest.release_tag, "--pattern", &manifest.archive_name, "--dir"])
                .arg(&dl_dir)
                .output()
                .map_err(|e| {
                    format!(
                        "failed to invoke `gh release download` (pass --source <file_or_https_url> for offline fetch): {e}"
                    )
                })?;
            if !out.status.success() {
                return Err(format!(
                    "gh release download `{}` (`{}`) failed (status={}): {}",
                    manifest.release_tag,
                    manifest.archive_name,
                    out.status,
                    String::from_utf8_lossy(&out.stderr).trim()
                ));
            }
            let downloaded = dl_dir.join(&manifest.archive_name);
            if !downloaded.is_file() {
                return Err(format!(
                    "gh release download did not produce expected asset `{}`",
                    manifest.archive_name
                ));
            }
            Ok(downloaded)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum NormalizedTarPath {
    RootDir,
    V2Dir,
    ShardDir(String),
    Ledger,
    Blob {
        kind: CasBlobKind,
        sha512_hex: String,
        rel_path: String,
    },
}

fn validate_tar_path(raw: &str, is_dir: bool) -> Result<NormalizedTarPath, String> {
    if raw.is_empty() {
        return Err("tar archive contains empty entry path".to_owned());
    }
    if raw.contains('\0') || raw.contains('\\') {
        return Err(format!(
            "tar archive contains forbidden NUL or backslash in path `{raw}`"
        ));
    }
    if raw.starts_with('/') {
        return Err(format!(
            "tar archive contains forbidden absolute path `{raw}`"
        ));
    }
    for seg in raw.split('/') {
        if seg == ".." {
            return Err(format!(
                "tar archive contains forbidden path traversal `..` in `{raw}`"
            ));
        }
    }

    let trimmed = raw.strip_prefix("./").unwrap_or(raw);
    let trimmed = if is_dir {
        trimmed.trim_end_matches('/')
    } else {
        trimmed
    };
    if is_dir && (trimmed.is_empty() || trimmed == ".") {
        return Ok(NormalizedTarPath::RootDir);
    }

    let parts: Vec<&str> = trimmed.split('/').collect();
    for p in &parts {
        if p.is_empty() || *p == "." || *p == ".." {
            return Err(format!("tar archive contains invalid path `{raw}`"));
        }
    }

    if is_dir {
        match parts.as_slice() {
            ["v2"] => Ok(NormalizedTarPath::V2Dir),
            ["v2", shard] if is_lower_hex(shard, 2) => {
                Ok(NormalizedTarPath::ShardDir((*shard).to_owned()))
            }
            _ => Err(format!(
                "tar archive contains unexpected directory outside v2/: `{raw}`"
            )),
        }
    } else {
        match parts.as_slice() {
            ["v2", "ledger.bin"] => Ok(NormalizedTarPath::Ledger),
            ["v2", shard, filename] if is_lower_hex(shard, 2) => {
                let (stem, ext) = filename.rsplit_once('.').ok_or_else(|| {
                    format!("tar archive contains unexpected file without extension: `{raw}`")
                })?;
                let kind = CasBlobKind::parse(ext).map_err(|_| {
                    format!("tar archive contains file with disallowed extension: `{raw}`")
                })?;
                if !is_lower_hex(stem, 126) {
                    return Err(format!(
                        "tar archive contains non-canonical blob path `{raw}`"
                    ));
                }
                let sha512_hex = format!("{shard}{stem}");
                let rel_path = format!("v2/{shard}/{filename}");
                Ok(NormalizedTarPath::Blob {
                    kind,
                    sha512_hex,
                    rel_path,
                })
            }
            _ => Err(format!(
                "tar archive contains unexpected file outside v2/ledger.bin and v2/<shard>/<blob>: `{raw}`"
            )),
        }
    }
}

fn extract_and_verify_archive(
    archive_path: &Path,
    manifest: &CasManifest,
    stage_cas: &Path,
) -> Result<usize, String> {
    let mut expected_blobs: BTreeMap<String, &CasManifestBlob> = BTreeMap::new();
    let mut expected_by_digest: BTreeMap<(&str, CasBlobKind), &CasManifestBlob> = BTreeMap::new();
    for blob in &manifest.blobs {
        let rel = blob.cas_rel_path()?;
        expected_blobs.insert(rel, blob);
        expected_by_digest.insert((blob.digest.as_str(), blob.kind), blob);
    }

    let mut child = Command::new("zstd")
        .args(["-d", "-q", "--no-progress", "-c", "--"])
        .arg(archive_path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn zstd for decompression: {e}"))?;

    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "failed to capture zstd stdout".to_owned())?;
    let mut stderr_pipe = child.stderr.take();

    let parse_res = parse_and_extract_tar_stream(
        BufReader::new(stdout),
        manifest,
        &expected_blobs,
        &expected_by_digest,
        stage_cas,
    );

    let mut stderr_buf = Vec::new();
    if let Some(ref mut err_r) = stderr_pipe {
        let _ = err_r.read_to_end(&mut stderr_buf);
    }

    if parse_res.is_err() {
        let _ = child.kill();
        let _ = child.wait();
        return parse_res;
    }

    let status = child
        .wait()
        .map_err(|e| format!("failed waiting for zstd child: {e}"))?;
    if !status.success() {
        let stderr_str = String::from_utf8_lossy(&stderr_buf).trim().to_owned();
        return Err(format!(
            "zstd decompression failed (status={status}): {stderr_str}"
        ));
    }

    parse_res
}

struct LimitedReader<R> {
    inner: R,
    read_bytes: u64,
    limit: u64,
}

impl<R: Read> LimitedReader<R> {
    fn new(inner: R, limit: u64) -> Self {
        Self {
            inner,
            read_bytes: 0,
            limit,
        }
    }

    fn read_exact_or_eof(&mut self, buf: &mut [u8]) -> Result<bool, String> {
        let mut off = 0usize;
        while off < buf.len() {
            let n = self
                .inner
                .read(&mut buf[off..])
                .map_err(|e| format!("tar stream read error: {e}"))?;
            if n == 0 {
                if off == 0 {
                    return Ok(false);
                }
                return Err("truncated tar stream inside block".to_owned());
            }
            self.read_bytes = self.read_bytes.saturating_add(n as u64);
            if self.read_bytes > self.limit {
                return Err(format!(
                    "decompressed tar stream exceeds safety limit ({} bytes)",
                    self.limit
                ));
            }
            off += n;
        }
        Ok(true)
    }

    fn read_exact_vec(&mut self, len: usize) -> Result<Vec<u8>, String> {
        let mut out = vec![0u8; len];
        let mut off = 0usize;
        while off < len {
            let n = self
                .inner
                .read(&mut out[off..])
                .map_err(|e| format!("tar stream read error: {e}"))?;
            if n == 0 {
                return Err("unexpected EOF while reading tar entry payload".to_owned());
            }
            self.read_bytes = self.read_bytes.saturating_add(n as u64);
            if self.read_bytes > self.limit {
                return Err(format!(
                    "decompressed tar stream exceeds safety limit ({} bytes)",
                    self.limit
                ));
            }
            off += n;
        }
        Ok(out)
    }
}

fn parse_and_extract_tar_stream<R: Read>(
    reader: R,
    manifest: &CasManifest,
    expected_blobs: &BTreeMap<String, &CasManifestBlob>,
    expected_by_digest: &BTreeMap<(&str, CasBlobKind), &CasManifestBlob>,
    stage_cas: &Path,
) -> Result<usize, String> {
    let mut r = LimitedReader::new(reader, MAX_TAR_STREAM_BYTES);
    let mut hdr = [0u8; TAR_BLOCK_BYTES];
    let mut pending_long_name: Option<String> = None;
    let mut pending_pax_path: Option<String> = None;
    let mut pending_pax_size: Option<u64> = None;

    let mut saw_ledger = false;
    let mut verified_blobs: BTreeSet<String> = BTreeSet::new();
    let mut ledger_referenced_rels: BTreeSet<String> = BTreeSet::new();

    loop {
        if !r.read_exact_or_eof(&mut hdr)? {
            break;
        }
        if hdr.iter().all(|&b| b == 0) {
            if pending_long_name.is_some()
                || pending_pax_path.is_some()
                || pending_pax_size.is_some()
            {
                return Err("tar archive ended with dangling extended header".to_owned());
            }
            // Drain any remaining trailing zero padding blocks and reject non-zero trailing data.
            while r.read_exact_or_eof(&mut hdr)? {
                if !hdr.iter().all(|&b| b == 0) {
                    return Err("tar archive contains non-zero data after EOF block".to_owned());
                }
            }
            break;
        }

        verify_tar_checksum(&hdr)?;

        let typeflag = hdr[156];
        let raw_size = parse_tar_size(&hdr[124..136])?;
        let size = pending_pax_size.take().unwrap_or(raw_size);

        match typeflag {
            b'L' => {
                // GNU long name for next entry.
                if size == 0 || size > MAX_TAR_META_BYTES {
                    return Err(format!("tar GNU longname size out of bounds: {size}"));
                }
                let data = read_tar_payload(&mut r, size)?;
                let trimmed = trim_trailing_nuls(&data);
                let name = std::str::from_utf8(trimmed)
                    .map_err(|_| "tar GNU longname is not valid UTF-8".to_owned())?
                    .to_owned();
                pending_long_name = Some(name);
                continue;
            }
            b'x' => {
                // PAX extended header for next entry.
                if size > MAX_TAR_META_BYTES {
                    return Err(format!("tar PAX header size out of bounds: {size}"));
                }
                let data = read_tar_payload(&mut r, size)?;
                parse_pax_records(&data, &mut pending_pax_path, &mut pending_pax_size)?;
                continue;
            }
            b'g' => {
                // PAX global header: validate syntax and reject linkpath.
                if size > MAX_TAR_META_BYTES {
                    return Err(format!("tar PAX global header size out of bounds: {size}"));
                }
                let data = read_tar_payload(&mut r, size)?;
                let mut ignored_path = None;
                let mut ignored_size = None;
                parse_pax_records(&data, &mut ignored_path, &mut ignored_size)?;
                continue;
            }
            b'K' => {
                return Err("tar archive contains forbidden GNU longlink entry".to_owned());
            }
            b'1' | b'2' => {
                return Err(
                    "tar archive contains forbidden symlink or hardlink entry".to_owned(),
                );
            }
            b'3' | b'4' | b'6' => {
                return Err(
                    "tar archive contains forbidden device or FIFO entry".to_owned(),
                );
            }
            b'5' | b'0' | b'\0' => {}
            other => {
                return Err(format!(
                    "tar archive contains unsupported entry typeflag 0x{other:02x}"
                ));
            }
        }

        let entry_path = if let Some(p) = pending_pax_path.take() {
            pending_long_name = None;
            p
        } else if let Some(l) = pending_long_name.take() {
            l
        } else {
            extract_header_path(&hdr)?
        };

        let is_dir = typeflag == b'5';
        let normalized = validate_tar_path(&entry_path, is_dir)?;

        if is_dir {
            if size != 0 {
                return Err(format!(
                    "tar directory entry `{entry_path}` has non-zero size {size}"
                ));
            }
            match normalized {
                NormalizedTarPath::RootDir => {}
                NormalizedTarPath::V2Dir => {
                    fs::create_dir_all(stage_cas.join("v2"))
                        .map_err(|e| format!("create staging v2 dir: {e}"))?;
                }
                NormalizedTarPath::ShardDir(shard) => {
                    fs::create_dir_all(stage_cas.join("v2").join(shard))
                        .map_err(|e| format!("create staging shard dir: {e}"))?;
                }
                NormalizedTarPath::Ledger | NormalizedTarPath::Blob { .. } => {
                    return Err("internal error: file variant returned for directory".to_owned());
                }
            }
            continue;
        }

        if size > MAX_SINGLE_TAR_ENTRY_BYTES {
            return Err(format!(
                "tar entry `{entry_path}` exceeds max single entry size ({size} > {MAX_SINGLE_TAR_ENTRY_BYTES})"
            ));
        }
        let payload = read_tar_payload(&mut r, size)?;

        match normalized {
            NormalizedTarPath::Ledger => {
                if saw_ledger {
                    return Err("tar archive contains duplicate v2/ledger.bin entry".to_owned());
                }
                saw_ledger = true;
                verify_ledger_payload(
                    &payload,
                    manifest,
                    expected_by_digest,
                    &mut ledger_referenced_rels,
                )?;
                let ledger_dest = stage_cas.join("v2").join("ledger.bin");
                if let Some(parent) = ledger_dest.parent() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("create staging v2 dir: {e}"))?;
                }
                fs::write(&ledger_dest, &payload)
                    .map_err(|e| format!("write staging ledger.bin: {e}"))?;
            }
            NormalizedTarPath::Blob {
                kind,
                sha512_hex,
                rel_path,
            } => {
                if verified_blobs.contains(&rel_path) {
                    return Err(format!(
                        "tar archive contains duplicate blob entry `{rel_path}`"
                    ));
                }
                let expected = expected_blobs.get(&rel_path).ok_or_else(|| {
                    format!("tar archive contains unexpected blob not in manifest: `{rel_path}`")
                })?;
                if expected.kind != kind {
                    return Err(format!(
                        "blob kind mismatch for `{rel_path}`: manifest says {}, archive has {}",
                        expected.kind.as_str(),
                        kind.as_str()
                    ));
                }
                if payload.len() as u64 != expected.bytes {
                    return Err(format!(
                        "blob size mismatch for `{rel_path}`: manifest says {} bytes, archive has {} bytes",
                        expected.bytes,
                        payload.len()
                    ));
                }
                let actual_digest = kind.hash_blob(&payload);
                let actual_hex = actual_digest.to_hex();
                if actual_hex != expected.digest {
                    return Err(format!(
                        "blob v2:sha512+sha3_512 digest mismatch for `{rel_path}`: manifest expected {}, got {actual_hex}",
                        expected.digest
                    ));
                }
                if actual_digest.sha512_hex() != sha512_hex {
                    return Err(format!(
                        "blob path `{rel_path}` does not match computed SHA-512 prefix"
                    ));
                }

                let blob_dest = stage_cas.join(&rel_path);
                if let Some(parent) = blob_dest.parent() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("create staging shard dir: {e}"))?;
                }
                fs::write(&blob_dest, &payload)
                    .map_err(|e| format!("write staging blob `{rel_path}`: {e}"))?;
                verified_blobs.insert(rel_path);
            }
            NormalizedTarPath::RootDir
            | NormalizedTarPath::V2Dir
            | NormalizedTarPath::ShardDir(_) => {
                return Err("internal error: directory variant returned for file".to_owned());
            }
        }
    }

    if !saw_ledger {
        return Err("tar archive is missing required v2/ledger.bin".to_owned());
    }
    if verified_blobs.len() != expected_blobs.len() {
        let missing: Vec<&String> = expected_blobs
            .keys()
            .filter(|k| !verified_blobs.contains(*k))
            .take(3)
            .collect();
        return Err(format!(
            "tar archive is missing {} manifest blob(s), e.g. {:?}",
            expected_blobs.len().saturating_sub(verified_blobs.len()),
            missing
        ));
    }
    for rel in &ledger_referenced_rels {
        if !verified_blobs.contains(rel) {
            return Err(format!(
                "v2/ledger.bin references blob `{rel}` absent from extracted archive"
            ));
        }
    }
    Ok(verified_blobs.len())
}

fn verify_ledger_payload(
    payload: &[u8],
    manifest: &CasManifest,
    expected_by_digest: &BTreeMap<(&str, CasBlobKind), &CasManifestBlob>,
    ledger_referenced_rels: &mut BTreeSet<String>,
) -> Result<(), String> {
    let (chunks, rem) = payload.as_chunks::<LEDGER_RECORD_BYTES>();
    if !rem.is_empty() {
        return Err(format!(
            "v2/ledger.bin length {} is not a multiple of {LEDGER_RECORD_BYTES}",
            payload.len()
        ));
    }
    let count = chunks.len() as u64;
    if count != manifest.ledger_entries {
        return Err(format!(
            "v2/ledger.bin entry count mismatch: manifest expects {}, archive has {count}",
            manifest.ledger_entries
        ));
    }
    let mut tip = Digest128::ZERO;
    for (idx, chunk) in chunks.iter().enumerate() {
        let rec = V2LedgerRecord::decode(chunk)
            .map_err(|e| format!("v2/ledger.bin malformed record {idx}: {e}"))?;
        if rec.entry_id != idx as u64 {
            return Err(format!(
                "v2/ledger.bin non-sequential entry_id {} at index {idx}",
                rec.entry_id
            ));
        }
        let kind = CasBlobKind::from_ledger_kind(rec.kind)?;
        let digest_hex = rec.blob_digest.to_hex();
        if !expected_by_digest.contains_key(&(digest_hex.as_str(), kind)) {
            return Err(format!(
                "v2/ledger.bin record {idx} references undeclared {} blob `{digest_hex}`",
                kind.as_str()
            ));
        }
        ledger_referenced_rels.insert(rec.blob_digest.cas_rel_path(kind.as_str()));
        tip = hv2_ledger(&tip, chunk);
    }
    if tip.to_hex() != manifest.ledger_tip {
        return Err(format!(
            "v2/ledger.bin tip mismatch: manifest expects {}, ledger computes {}",
            manifest.ledger_tip,
            tip.to_hex()
        ));
    }
    Ok(())
}

fn read_tar_payload<R: Read>(r: &mut LimitedReader<R>, size: u64) -> Result<Vec<u8>, String> {
    let len = usize::try_from(size)
        .map_err(|_| format!("tar entry size {size} exceeds platform usize"))?;
    let data = r.read_exact_vec(len)?;
    let rem = len % TAR_BLOCK_BYTES;
    if rem != 0 {
        let pad = TAR_BLOCK_BYTES - rem;
        let _ = r.read_exact_vec(pad)?;
    }
    Ok(data)
}

fn verify_tar_checksum(hdr: &[u8; TAR_BLOCK_BYTES]) -> Result<(), String> {
    let stored = parse_octal_u64(&hdr[148..156])?;
    let mut sum: u64 = 0;
    for (idx, &b) in hdr.iter().enumerate() {
        let v = if (148..156).contains(&idx) {
            u64::from(b' ')
        } else {
            u64::from(b)
        };
        sum = sum.saturating_add(v);
    }
    if sum != stored {
        return Err(format!(
            "tar header checksum mismatch (header={stored}, computed={sum})"
        ));
    }
    Ok(())
}

fn parse_tar_size(field: &[u8]) -> Result<u64, String> {
    if let Some(&first) = field.first() {
        if (first & 0x80) != 0 {
            // GNU base-256 big-endian positive integer (top bit set, sign bit 0x40 must be 0).
            if (first & 0x40) != 0 {
                return Err("negative GNU base-256 tar size is invalid".to_owned());
            }
            let mut val: u64 = u64::from(first & 0x3f);
            for &b in &field[1..] {
                val = val
                    .checked_mul(256)
                    .ok_or_else(|| "tar base-256 size overflow".to_owned())?
                    | u64::from(b);
            }
            return Ok(val);
        }
    }
    parse_octal_u64(field)
}

fn parse_octal_u64(field: &[u8]) -> Result<u64, String> {
    let mut start = 0usize;
    while start < field.len() && (field[start] == b' ' || field[start] == 0) {
        start += 1;
    }
    let mut end = start;
    while end < field.len() && field[end] != b' ' && field[end] != 0 {
        end += 1;
    }
    if start == end {
        return Ok(0);
    }
    let mut val: u64 = 0;
    for &b in &field[start..end] {
        if !(b'0'..=b'7').contains(&b) {
            return Err(format!("invalid octal byte 0x{b:02x} in tar header"));
        }
        val = val
            .checked_mul(8)
            .and_then(|v| v.checked_add(u64::from(b - b'0')))
            .ok_or_else(|| "tar octal field overflow".to_owned())?;
    }
    Ok(val)
}

fn extract_header_path(hdr: &[u8; TAR_BLOCK_BYTES]) -> Result<String, String> {
    let name_bytes = first_nul_slice(&hdr[0..100]);
    let name = std::str::from_utf8(name_bytes)
        .map_err(|_| "tar header name is not valid UTF-8".to_owned())?;
    let magic = &hdr[257..263];
    if magic == b"ustar\0" || magic == b"ustar " {
        let prefix_bytes = first_nul_slice(&hdr[345..500]);
        if !prefix_bytes.is_empty() {
            let prefix = std::str::from_utf8(prefix_bytes)
                .map_err(|_| "tar header prefix is not valid UTF-8".to_owned())?;
            return Ok(format!("{prefix}/{name}"));
        }
    }
    Ok(name.to_owned())
}

fn parse_pax_records(
    data: &[u8],
    path_out: &mut Option<String>,
    size_out: &mut Option<u64>,
) -> Result<(), String> {
    let mut pos = 0usize;
    while pos < data.len() {
        let sp_rel = data[pos..]
            .iter()
            .position(|&b| b == b' ')
            .ok_or_else(|| "malformed PAX extended header record (missing space)".to_owned())?;
        let len_str = std::str::from_utf8(&data[pos..pos + sp_rel])
            .map_err(|_| "non-UTF-8 length in PAX header".to_owned())?;
        let rec_len: usize = len_str
            .parse()
            .map_err(|_| format!("invalid PAX record length `{len_str}`"))?;
        if rec_len < sp_rel + 2 || pos.saturating_add(rec_len) > data.len() {
            return Err("PAX record length out of bounds".to_owned());
        }
        let rec_slice = &data[pos + sp_rel + 1..pos + rec_len];
        if rec_slice.last() != Some(&b'\n') {
            return Err("PAX record missing trailing newline".to_owned());
        }
        let body = &rec_slice[..rec_slice.len() - 1];
        let body_str = std::str::from_utf8(body)
            .map_err(|_| "PAX record body is not valid UTF-8".to_owned())?;
        if let Some((key, val)) = body_str.split_once('=') {
            match key {
                "path" => *path_out = Some(val.to_owned()),
                "size" => {
                    let s = val
                        .parse::<u64>()
                        .map_err(|_| format!("invalid PAX size `{val}`"))?;
                    *size_out = Some(s);
                }
                "linkpath" => {
                    return Err("tar PAX header contains forbidden `linkpath`".to_owned());
                }
                _ => {}
            }
        }
        pos += rec_len;
    }
    Ok(())
}

fn first_nul_slice(b: &[u8]) -> &[u8] {
    match b.iter().position(|&x| x == 0) {
        Some(idx) => &b[..idx],
        None => b,
    }
}

fn trim_trailing_nuls(b: &[u8]) -> &[u8] {
    let mut end = b.len();
    while end > 0 && b[end - 1] == 0 {
        end -= 1;
    }
    &b[..end]
}

fn hash_file_untagged(path: &Path) -> Result<Digest128, String> {
    let mut f = File::open(path)
        .map_err(|e| format!("failed to open {} for hashing: {e}", path.display()))?;
    let mut hasher = HashV2::new_untagged();
    let mut buf = [0u8; 65536];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("failed reading {} for hashing: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(hasher.finalize())
}

fn atomic_write_bytes(dest: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = dest.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("create parent dir {}: {e}", parent.display()))?;
        }
    }
    let tmp = sibling_temp_path(dest, "tmp")?;
    let write_res = (|| -> io::Result<()> {
        let mut f = File::create(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
        Ok(())
    })();
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(format!("write temp file {}: {e}", tmp.display()));
    }
    if let Err(e) = fs::rename(&tmp, dest) {
        let _ = fs::remove_file(&tmp);
        return Err(format!(
            "atomic rename {} -> {}: {e}",
            tmp.display(),
            dest.display()
        ));
    }
    Ok(())
}

fn atomic_install_file(src: &Path, dest: &Path) -> Result<(), String> {
    if let Some(parent) = dest.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("create parent dir {}: {e}", parent.display()))?;
        }
    }
    let tmp = sibling_temp_path(dest, "part")?;
    if let Err(e) = fs::copy(src, &tmp) {
        let _ = fs::remove_file(&tmp);
        return Err(format!(
            "copy archive {} -> {}: {e}",
            src.display(),
            tmp.display()
        ));
    }
    if let Err(e) = fs::rename(&tmp, dest) {
        let _ = fs::remove_file(&tmp);
        return Err(format!(
            "atomic rename {} -> {}: {e}",
            tmp.display(),
            dest.display()
        ));
    }
    Ok(())
}

fn install_v2_tree(src_v2: &Path, dest_cas_dir: &Path) -> Result<(), String> {
    fs::create_dir_all(dest_cas_dir)
        .map_err(|e| format!("create destination CAS dir {}: {e}", dest_cas_dir.display()))?;
    let dest_v2 = dest_cas_dir.join("v2");
    let staged_dest = sibling_temp_path(&dest_v2, "stage")?;
    if let Err(e) = copy_dir_recursive(src_v2, &staged_dest) {
        let _ = fs::remove_dir_all(&staged_dest);
        return Err(e);
    }
    if dest_v2.exists() {
        if let Err(e) = fs::remove_dir_all(&dest_v2) {
            let _ = fs::remove_dir_all(&staged_dest);
            return Err(format!("replace existing {}: {e}", dest_v2.display()));
        }
    }
    if let Err(e) = fs::rename(&staged_dest, &dest_v2) {
        let _ = fs::remove_dir_all(&staged_dest);
        return Err(format!(
            "install v2 directory {} -> {}: {e}",
            staged_dest.display(),
            dest_v2.display()
        ));
    }
    Ok(())
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst)
        .map_err(|e| format!("create directory {}: {e}", dst.display()))?;
    let entries = fs::read_dir(src)
        .map_err(|e| format!("read directory {}: {e}", src.display()))?;
    for entry_res in entries {
        let entry =
            entry_res.map_err(|e| format!("read dir entry in {}: {e}", src.display()))?;
        let src_path = entry.path();
        let dst_path = dst.join(entry.file_name());
        let ft = entry
            .file_type()
            .map_err(|e| format!("stat {}: {e}", src_path.display()))?;
        if ft.is_dir() {
            copy_dir_recursive(&src_path, &dst_path)?;
        } else if ft.is_file() {
            fs::copy(&src_path, &dst_path).map_err(|e| {
                format!("copy {} -> {}: {e}", src_path.display(), dst_path.display())
            })?;
        }
    }
    Ok(())
}

fn sibling_temp_path(target: &Path, suffix: &str) -> Result<PathBuf, String> {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let fname = target
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("invalid target path `{}`", target.display()))?;
    let tmp_name = format!(".{fname}.wrela-{suffix}-{}-{seq}", std::process::id());
    Ok(match target.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent.join(tmp_name),
        _ => PathBuf::from(tmp_name),
    })
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, String> {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_cas_{tag}_{}_{seq}",
            std::process::id()
        ));
        if dir.exists() {
            let _ = fs::remove_dir_all(&dir);
        }
        fs::create_dir_all(&dir)
            .map_err(|e| format!("create temp dir {}: {e}", dir.display()))?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn req_str<'a>(obj: &'a BTreeMap<String, JsonVal>, key: &str) -> Result<&'a str, String> {
    obj.get(key)
        .and_then(JsonVal::as_str)
        .ok_or_else(|| format!("manifest missing string field `{key}`"))
}

fn req_u64(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<u64, String> {
    obj.get(key)
        .and_then(JsonVal::as_u64)
        .ok_or_else(|| format!("manifest missing unsigned integer field `{key}`"))
}

fn is_lower_hex(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len
        && s.bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn validate_safe_release_tag(tag: &str) -> Result<(), String> {
    if tag.is_empty()
        || tag.len() > 128
        || tag.starts_with('-')
        || tag.starts_with('.')
        || tag.contains("..")
        || !tag
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'+'))
    {
        return Err(format!("invalid release_tag `{tag}`"));
    }
    Ok(())
}

fn validate_safe_archive_name(name: &str) -> Result<(), String> {
    if name.is_empty()
        || name.len() > 200
        || name.starts_with('-')
        || name.starts_with('.')
        || name.contains("..")
        || !name.ends_with(".tar.zst")
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    {
        return Err(format!(
            "invalid archive_name `{name}` (expected safe `*.tar.zst` filename)"
        ));
    }
    Ok(())
}

fn push_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
