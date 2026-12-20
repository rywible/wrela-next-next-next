//! Isolated unproved conjecture persistence (`conjectures.jsonl`) strictly
//! outside `core/`'s CAS ledger (`ledger.jsonl`, `scores.jsonl`, `blobs/`).

use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Component, Path};
use std::sync::atomic::{AtomicU64, Ordering};

use archive_provers::WrappingI32Expr;
use holw_core::sha256::{from_hex, to_hex, Hash, Sha256};

use crate::expr::parse_wrapping_expr;
use crate::separating::SeparatingSetSpec;

static TMP_FILE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Discovery family of a typed unproved conjecture.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConjectureKind {
    AlgebraicIdentity,
    Invariant,
    CanonicalForm,
    SeparatingSet,
}

impl ConjectureKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AlgebraicIdentity => "algebraic_identity",
            Self::Invariant => "invariant",
            Self::CanonicalForm => "canonical_form",
            Self::SeparatingSet => "separating_set",
        }
    }

    pub const fn tag_byte(self) -> u8 {
        match self {
            Self::AlgebraicIdentity => 1,
            Self::Invariant => 2,
            Self::CanonicalForm => 3,
            Self::SeparatingSet => 4,
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "algebraic_identity" => Ok(Self::AlgebraicIdentity),
            "invariant" => Ok(Self::Invariant),
            "canonical_form" => Ok(Self::CanonicalForm),
            "separating_set" => Ok(Self::SeparatingSet),
            other => Err(format!("unknown conjecture kind `{other}`")),
        }
    }
}

/// Typed, canonically hashed **unproved** conjecture record stored strictly
/// outside `core/`'s CAS ledger. Carries zero HOL-W proof authority (`proved: false`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConjectureRecord {
    pub conjecture_id: Hash,
    pub kind: ConjectureKind,
    pub family_tag: String,
    pub binders: Vec<u32>,
    pub lhs: String,
    pub rhs: String,
    pub lhs_expr: Option<WrappingI32Expr>,
    pub rhs_expr: Option<WrappingI32Expr>,
    pub separating_set: Option<SeparatingSetSpec>,
    pub canonical_thm_hash: Hash,
    pub probes_passed: usize,
    /// Deterministic integer novelty score in `1..=10_000`.
    pub novelty_score: u32,
    pub description_length: usize,
    /// Always `false` for discovery outputs!
    pub proved: bool,
}

/// Computes the domain-separated canonical SHA-256 `conjecture_id`.
pub fn compute_conjecture_id(
    kind: ConjectureKind,
    canonical_thm_hash: &Hash,
    binders: &[u32],
    lhs: &str,
    rhs: &str,
) -> Hash {
    let mut h = Sha256::new();
    h.update(b"WRELA-CONJECTURE-V1\0");
    h.update(&[kind.tag_byte()]);
    h.update(canonical_thm_hash);
    h.update(&(binders.len() as u32).to_le_bytes());
    for &b in binders {
        h.update(&b.to_le_bytes());
    }
    h.update(&(lhs.len() as u32).to_le_bytes());
    h.update(lhs.as_bytes());
    h.update(&(rhs.len() as u32).to_le_bytes());
    h.update(rhs.as_bytes());
    h.finalize()
}

impl ConjectureRecord {
    /// Constructs a canonically hashed unproved expression conjecture record (`proved: false`).
    #[allow(clippy::too_many_arguments)]
    pub fn new_expr(
        kind: ConjectureKind,
        family_tag: impl Into<String>,
        binders: Vec<u32>,
        lhs_expr: WrappingI32Expr,
        rhs_expr: WrappingI32Expr,
        canonical_thm_hash: Hash,
        probes_passed: usize,
        novelty_score: u32,
        description_length: usize,
    ) -> Self {
        let lhs = lhs_expr.to_string();
        let rhs = rhs_expr.to_string();
        let conjecture_id =
            compute_conjecture_id(kind, &canonical_thm_hash, &binders, &lhs, &rhs);
        Self {
            conjecture_id,
            kind,
            family_tag: family_tag.into(),
            binders,
            lhs,
            rhs,
            lhs_expr: Some(lhs_expr),
            rhs_expr: Some(rhs_expr),
            separating_set: None,
            canonical_thm_hash,
            probes_passed,
            novelty_score,
            description_length,
            proved: false,
        }
    }

    /// Constructs a canonically hashed unproved small-domain separating-set conjecture (`proved: false`).
    pub fn new_separating_set(
        spec: SeparatingSetSpec,
        canonical_thm_hash: Hash,
        probes_passed: usize,
        novelty_score: u32,
        description_length: usize,
    ) -> Self {
        let lhs = format!(
            "separating_set({}, {}, |F|={})",
            spec.fragment_id, spec.domain_name, spec.function_count
        );
        let probes_str: Vec<String> = spec.probes.iter().map(u32::to_string).collect();
        let rhs = format!("[{}]", probes_str.join(", "));
        let family_tag = spec.fragment_id.clone();
        let conjecture_id = compute_conjecture_id(
            ConjectureKind::SeparatingSet,
            &canonical_thm_hash,
            &[],
            &lhs,
            &rhs,
        );
        Self {
            conjecture_id,
            kind: ConjectureKind::SeparatingSet,
            family_tag,
            binders: Vec::new(),
            lhs,
            rhs,
            lhs_expr: None,
            rhs_expr: None,
            separating_set: Some(spec),
            canonical_thm_hash,
            probes_passed,
            novelty_score,
            description_length,
            proved: false,
        }
    }

    /// Serializes this unproved conjecture record to a canonical single-line JSON object.
    pub fn to_json_line(&self) -> String {
        let mut out = String::with_capacity(320);
        let _ = write!(
            out,
            r#"{{"conjecture_id":"{}","kind":"{}","family_tag":"#,
            to_hex(&self.conjecture_id),
            self.kind.as_str()
        );
        push_json_str(&mut out, &self.family_tag);
        out.push_str(r#","binders":"#);
        push_u32_array(&mut out, &self.binders);
        out.push_str(r#","lhs":"#);
        push_json_str(&mut out, &self.lhs);
        out.push_str(r#","rhs":"#);
        push_json_str(&mut out, &self.rhs);
        let _ = write!(
            out,
            r#","canonical_thm_hash":"{}","probes_passed":{},"novelty_score":{},"description_length":{},"proved":{}"#,
            to_hex(&self.canonical_thm_hash),
            self.probes_passed,
            self.novelty_score,
            self.description_length,
            if self.proved { "true" } else { "false" }
        );
        if let Some(sep) = &self.separating_set {
            out.push_str(r#","separating_set":{"fragment_id":"#);
            push_json_str(&mut out, &sep.fragment_id);
            out.push_str(r#","domain_name":"#);
            push_json_str(&mut out, &sep.domain_name);
            let _ = write!(
                out,
                r#","domain_size":{},"function_count":{},"probes":"#,
                sep.domain_size, sep.function_count
            );
            push_u32_array(&mut out, &sep.probes);
            let _ = write!(
                out,
                r#","matches_core_const_u32_sep":{}}}"#,
                if sep.matches_core_const_u32_sep {
                    "true"
                } else {
                    "false"
                }
            );
        }
        out.push('}');
        out
    }

    /// Parses and validates a single JSONL line from a discovery conjecture file.
    /// Rejects malformed records, mismatched `conjecture_id` digests, or `"proved":true`.
    pub fn from_json_line(line: &str) -> Result<Self, String> {
        let mut c = JsonCursor::new(line);
        let mut conjecture_id = [0u8; 32];
        let mut kind = ConjectureKind::AlgebraicIdentity;
        let mut family_tag = String::new();
        let mut binders = Vec::new();
        let mut lhs = String::new();
        let mut rhs = String::new();
        let mut canonical_thm_hash = [0u8; 32];
        let mut probes_passed = 0usize;
        let mut novelty_score = 0u32;
        let mut description_length = 0usize;
        let mut proved = false;
        let mut separating_set: Option<SeparatingSetSpec> = None;

        let mask = c.obj(|k, c| match k {
            "conjecture_id" => {
                conjecture_id = c.hash()?;
                Ok(0)
            }
            "kind" => {
                kind = ConjectureKind::parse(&c.str()?)?;
                Ok(1)
            }
            "family_tag" => {
                family_tag = c.str()?;
                Ok(2)
            }
            "binders" => {
                binders = c.u32_array()?;
                Ok(3)
            }
            "lhs" => {
                lhs = c.str()?;
                Ok(4)
            }
            "rhs" => {
                rhs = c.str()?;
                Ok(5)
            }
            "canonical_thm_hash" => {
                canonical_thm_hash = c.hash()?;
                Ok(6)
            }
            "probes_passed" => {
                probes_passed = usize::try_from(c.u64()?)
                    .map_err(|_| "probes_passed overflow".to_owned())?;
                Ok(7)
            }
            "novelty_score" => {
                novelty_score = u32::try_from(c.u64()?)
                    .map_err(|_| "novelty_score overflow".to_owned())?;
                Ok(8)
            }
            "description_length" => {
                description_length = usize::try_from(c.u64()?)
                    .map_err(|_| "description_length overflow".to_owned())?;
                Ok(9)
            }
            "proved" => {
                proved = c.bool()?;
                Ok(10)
            }
            "separating_set" => {
                separating_set = Some(parse_sep_spec(c)?);
                Ok(11)
            }
            other => Err(format!("unknown conjecture record field `{other}`")),
        })?;
        c.finish()?;

        const REQUIRED_MASK: u16 = 0x07ff; // bits 0..=10
        if (mask & REQUIRED_MASK) != REQUIRED_MASK {
            return Err("missing required field in ConjectureRecord".to_owned());
        }
        if proved {
            return Err(
                "invalid discovery conjecture record: `proved` MUST be false outside core/ CAS"
                    .to_owned(),
            );
        }

        let expected_id =
            compute_conjecture_id(kind, &canonical_thm_hash, &binders, &lhs, &rhs);
        if conjecture_id != expected_id {
            return Err(format!(
                "conjecture_id hash mismatch: expected {}, got {}",
                to_hex(&expected_id),
                to_hex(&conjecture_id)
            ));
        }

        let (lhs_expr, rhs_expr) = match kind {
            ConjectureKind::SeparatingSet => (None, None),
            ConjectureKind::AlgebraicIdentity
            | ConjectureKind::Invariant
            | ConjectureKind::CanonicalForm => {
                (Some(parse_wrapping_expr(&lhs)?), Some(parse_wrapping_expr(&rhs)?))
            }
        };

        Ok(Self {
            conjecture_id,
            kind,
            family_tag,
            binders,
            lhs,
            rhs,
            lhs_expr,
            rhs_expr,
            separating_set,
            canonical_thm_hash,
            probes_passed,
            novelty_score,
            description_length,
            proved: false,
        })
    }
}

/// Guardrail ensuring discovery output paths NEVER target `core/`'s CAS ledger
/// (`ledger.jsonl`, `scores.jsonl`, or `blobs/`).
pub fn ensure_outside_cas_ledger(out_path: &Path, cas_dir: Option<&Path>) -> Result<(), String> {
    if let Some(name) = out_path.file_name().and_then(|s| s.to_str()) {
        if name == "ledger.jsonl" || name == "scores.jsonl" {
            return Err(format!(
                "refusing to write unproved conjectures to reserved CAS ledger file `{}`",
                out_path.display()
            ));
        }
    }

    if out_path
        .components()
        .any(|c| matches!(c, Component::Normal(s) if s == "blobs"))
    {
        return Err(format!(
            "refusing to write unproved conjectures inside CAS blobs path `{}`",
            out_path.display()
        ));
    }

    if let Some(cas) = cas_dir {
        let norm_cas = fs::canonicalize(cas).unwrap_or_else(|_| cas.to_path_buf());
        let parent = out_path.parent().unwrap_or_else(|| Path::new("."));
        let norm_parent = fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
        let resolved = match out_path.file_name() {
            Some(name) => norm_parent.join(name),
            None => norm_parent,
        };
        if resolved == norm_cas.join("ledger.jsonl")
            || resolved == norm_cas.join("scores.jsonl")
            || resolved.starts_with(norm_cas.join("blobs"))
        {
            return Err(format!(
                "refusing to write unproved conjectures into CAS storage `{}`",
                resolved.display()
            ));
        }
    }

    Ok(())
}

/// Writes ranked unproved conjecture records atomically to `out_path` as JSONL,
/// strictly outside `core/`'s CAS ledger.
pub fn write_conjectures_jsonl(
    out_path: &Path,
    cas_dir: Option<&Path>,
    records: &[ConjectureRecord],
) -> Result<(), String> {
    ensure_outside_cas_ledger(out_path, cas_dir)?;
    for rec in records {
        if rec.proved {
            return Err(
                "refusing to persist conjecture with `proved: true` in discovery store".to_owned(),
            );
        }
    }

    let parent = out_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|e| format!("create_dir_all({}): {e}", parent.display()))?;

    let mut payload = String::with_capacity(records.len() * 320);
    for rec in records {
        payload.push_str(&rec.to_json_line());
        payload.push('\n');
    }

    let seq = TMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = parent.join(format!(
        ".conjectures-tmp-{}-{seq}.jsonl",
        std::process::id()
    ));
    let write_res = (|| -> std::io::Result<()> {
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)?;
        f.write_all(payload.as_bytes())?;
        f.sync_all()?;
        drop(f);
        fs::rename(&tmp_path, out_path)?;
        Ok(())
    })();

    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "failed writing conjectures to {}: {e}",
            out_path.display()
        ));
    }

    Ok(())
}

/// Reads and validates all unproved conjecture records from a JSONL file.
pub fn read_conjectures_jsonl(path: &Path) -> Result<Vec<ConjectureRecord>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed reading conjectures from {}: {e}", path.display()))?;
    if raw.is_empty() {
        return Ok(Vec::new());
    }
    let body = raw
        .strip_suffix('\n')
        .ok_or_else(|| "truncated trailing line (missing newline) in conjectures.jsonl".to_owned())?;
    if body.is_empty() {
        return Ok(Vec::new());
    }
    body.split('\n')
        .enumerate()
        .map(|(i, line)| {
            ConjectureRecord::from_json_line(line)
                .map_err(|e| format!("line {}: {e}", i + 1))
        })
        .collect()
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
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

fn push_u32_array(out: &mut String, vals: &[u32]) {
    out.push('[');
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{v}");
    }
    out.push(']');
}

fn parse_sep_spec(c: &mut JsonCursor<'_>) -> Result<SeparatingSetSpec, String> {
    let mut fragment_id = String::new();
    let mut domain_name = String::new();
    let mut domain_size = 0usize;
    let mut function_count = 0usize;
    let mut probes = Vec::new();
    let mut matches_core_const_u32_sep = false;

    let mask = c.obj(|k, c| match k {
        "fragment_id" => {
            fragment_id = c.str()?;
            Ok(0)
        }
        "domain_name" => {
            domain_name = c.str()?;
            Ok(1)
        }
        "domain_size" => {
            domain_size = usize::try_from(c.u64()?).map_err(|_| "domain_size overflow")?;
            Ok(2)
        }
        "function_count" => {
            function_count = usize::try_from(c.u64()?).map_err(|_| "function_count overflow")?;
            Ok(3)
        }
        "probes" => {
            probes = c.u32_array()?;
            Ok(4)
        }
        "matches_core_const_u32_sep" => {
            matches_core_const_u32_sep = c.bool()?;
            Ok(5)
        }
        other => Err(format!("unknown separating_set field `{other}`")),
    })?;
    if mask != 0x3f {
        return Err("missing required field in separating_set".to_owned());
    }
    Ok(SeparatingSetSpec {
        fragment_id,
        domain_name,
        domain_size,
        function_count,
        probes,
        matches_core_const_u32_sep,
    })
}

struct JsonCursor<'a> {
    raw: &'a str,
    s: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            raw: s,
            s: s.as_bytes(),
            pos: 0,
        }
    }

    fn ws(&mut self) {
        while self.pos < self.s.len() && matches!(self.s[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
            self.pos += 1;
        }
    }

    fn eat(&mut self, b: u8) -> bool {
        self.ws();
        if self.s.get(self.pos) == Some(&b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, b: u8) -> Result<(), String> {
        if self.eat(b) {
            Ok(())
        } else {
            Err(format!("expected '{}'", b as char))
        }
    }

    fn finish(&mut self) -> Result<(), String> {
        self.ws();
        if self.pos == self.s.len() {
            Ok(())
        } else {
            Err("trailing garbage".to_owned())
        }
    }

    fn hash(&mut self) -> Result<Hash, String> {
        from_hex(&self.str()?).ok_or_else(|| "invalid hex hash".to_owned())
    }

    fn bool(&mut self) -> Result<bool, String> {
        self.ws();
        if self.s[self.pos..].starts_with(b"true") {
            self.pos += 4;
            Ok(true)
        } else if self.s[self.pos..].starts_with(b"false") {
            self.pos += 5;
            Ok(false)
        } else {
            Err("expected boolean".to_owned())
        }
    }

    fn obj(&mut self, mut f: impl FnMut(&str, &mut Self) -> Result<u8, String>) -> Result<u16, String> {
        self.expect_byte(b'{')?;
        let mut mask = 0u16;
        if self.eat(b'}') {
            return Ok(mask);
        }
        loop {
            let k = self.str()?;
            self.expect_byte(b':')?;
            let bit = f(&k, self)?;
            if mask & (1 << bit) != 0 {
                return Err(format!("duplicate field: {k}"));
            }
            mask |= 1 << bit;
            if !self.eat(b',') {
                self.expect_byte(b'}')?;
                return Ok(mask);
            }
        }
    }

    fn u64(&mut self) -> Result<u64, String> {
        self.ws();
        let start = self.pos;
        while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let sl = &self.s[start..self.pos];
        if sl.is_empty() || (sl.len() > 1 && sl[0] == b'0') {
            return Err("invalid u64".to_owned());
        }
        std::str::from_utf8(sl)
            .map_err(|_| "utf8".to_owned())?
            .parse()
            .map_err(|_| "u64 overflow".to_owned())
    }

    fn u32_array(&mut self) -> Result<Vec<u32>, String> {
        self.expect_byte(b'[')?;
        let mut out = Vec::new();
        if self.eat(b']') {
            return Ok(out);
        }
        loop {
            let v = u32::try_from(self.u64()?).map_err(|_| "u32 overflow".to_owned())?;
            out.push(v);
            if !self.eat(b',') {
                self.expect_byte(b']')?;
                return Ok(out);
            }
        }
    }

    fn str(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(&b) = self.s.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.s.get(self.pos).ok_or("unterminated escape")?;
                    self.pos += 1;
                    out.push(match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{08}',
                        b'f' => '\u{0c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hex = self
                                .s
                                .get(self.pos..self.pos + 4)
                                .ok_or("bad \\u escape")?;
                            if !hex.iter().all(u8::is_ascii_hexdigit) {
                                return Err("bad \\u hex".to_owned());
                            }
                            self.pos += 4;
                            let code = u32::from_str_radix(
                                std::str::from_utf8(hex).map_err(|_| "bad \\u")?,
                                16,
                            )
                            .map_err(|_| "bad \\u hex")?;
                            char::from_u32(code).ok_or("invalid unicode")?
                        }
                        _ => return Err("invalid escape".to_owned()),
                    });
                }
                c if c < 0x20 => return Err("unescaped control char".to_owned()),
                c if c < 0x80 => out.push(c as char),
                _ => {
                    let ch = self
                        .raw
                        .get(self.pos - 1..)
                        .and_then(|t| t.chars().next())
                        .ok_or("utf8")?;
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        Err("unterminated string".to_owned())
    }
}
