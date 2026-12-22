//! Strictly untrusted Category 3a SDK module: Ledger admission entry, score record, and relationship metadata.
//!
//! Zero TCB and zero logical authority — migrated from legacy Rust Layer-1
//! (`core/src/relation.rs`) for PR-50 preparation. All Layer-0 logical admission
//! goes strictly through `holw_core::seed::SeedCore` (`kernel/c99/holw-seed`).

use std::fmt::Write as _;
use crate::{hol::AxiomSet, sha256::{from_hex, to_hex, Hash}};

pub const ALLOWED_FOUNDATIONAL_AXIOMS: u32 = AxiomSet::HOL_ETA.0 | AxiomSet::HOL_CHOICE.0 | AxiomSet::HOL_INFINITY.0 | AxiomSet::WASM_EVAL_REFL.0 | AxiomSet::WASM_SMALL_STEP.0 | AxiomSet::WASM_BYTECODE_BRIDGE.0;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Relationship {
    Theorem,
    Implements { spec_hash: Hash, module_hash: Hash },
    Refines { old_module_hash: Hash, new_module_hash: Hash, spec_hash: Hash },
    Equivalent { lhs_hash: Hash, rhs_hash: Hash },
    SoundChecker { checker_hash: Hash, spec_hash: Hash },
    ResourceBound { module_hash: Hash, max_fuel: u64 },
    RegisterChecker {
        checker_id: u32,
        checker_hash: Hash,
        soundness_thm_hash: Hash,
        switch_thm_hash: Hash,
        parent_checker_id: u32,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmitEntry {
    pub entry_id: u64,
    pub proof_hash: Hash,
    pub thm_hash: Hash,
    pub relationship: Relationship,
    pub used_axioms: u32,
    pub used_modules: Vec<Hash>,
    pub used_thms: Vec<Hash>,
    pub checker_id: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ScoreRecord { pub module_hash: Hash, pub split: String, pub solved: u64, pub total: u64, pub search_fuel: u64, pub cert_prod_fuel: u64, pub check_fuel: u64, pub archive_fuel: u64, pub install_fuel: u64, pub wall_ns: u64, pub note: String }

fn ph(s: &str, l: &str) -> Result<Hash, String> { from_hex(s).ok_or_else(|| format!("invalid {l} hash")) }

impl Relationship {
    pub(crate) fn module_arr(&self) -> ([Hash; 2], usize) {
        match *self {
            Self::Theorem => ([[0; 32]; 2], 0),
            Self::Implements { module_hash: m, .. } | Self::ResourceBound { module_hash: m, .. } | Self::SoundChecker { checker_hash: m, .. } | Self::RegisterChecker { checker_hash: m, .. } => ([m, [0; 32]], 1),
            Self::Refines { old_module_hash: a, new_module_hash: b, .. } | Self::Equivalent { lhs_hash: a, rhs_hash: b } => if a == b { ([a, [0; 32]], 1) } else { ([a, b], 2) },
        }
    }
    pub fn module_hashes(&self) -> Vec<Hash> { let (arr, n) = self.module_arr(); arr[..n].to_vec() }
    pub fn spec_hash(&self) -> Option<Hash> { match *self { Self::Implements { spec_hash: s, .. } | Self::Refines { spec_hash: s, .. } | Self::SoundChecker { spec_hash: s, .. } => Some(s), _ => None } }
    pub fn format_cli(&self) -> String {
        match self {
            Self::Theorem => "theorem".into(), Self::Implements { spec_hash: s, module_hash: m } => format!("implements:{}:{}", to_hex(s), to_hex(m)),
            Self::Refines { old_module_hash: a, new_module_hash: b, spec_hash: s } => format!("refines:{}:{}:{}", to_hex(a), to_hex(b), to_hex(s)),
            Self::Equivalent { lhs_hash: a, rhs_hash: b } => format!("equivalent:{}:{}", to_hex(a), to_hex(b)),
            Self::SoundChecker { checker_hash: c, spec_hash: s } => format!("sound-checker:{}:{}", to_hex(c), to_hex(s)),
            Self::ResourceBound { module_hash: m, max_fuel: f } => format!("resource-bound:{}:{f}", to_hex(m)),
            Self::RegisterChecker { checker_id: cid, checker_hash: ch, soundness_thm_hash: st, switch_thm_hash: sw, parent_checker_id: pcid } => {
                format!("register-checker:{cid}:{}:{}:{}:{pcid}", to_hex(ch), to_hex(st), to_hex(sw))
            }
        }
    }
    pub fn parse_cli(s: &str) -> Result<Self, String> {
        match s.split(':').collect::<Vec<_>>().as_slice() {
            ["theorem"] => Ok(Self::Theorem), ["implements", sp, m] => Ok(Self::Implements { spec_hash: ph(sp, "spec")?, module_hash: ph(m, "module")? }),
            ["refines", a, b, sp] => Ok(Self::Refines { old_module_hash: ph(a, "old_module")?, new_module_hash: ph(b, "new_module")?, spec_hash: ph(sp, "spec")? }),
            ["equivalent", a, b] => Ok(Self::Equivalent { lhs_hash: ph(a, "lhs")?, rhs_hash: ph(b, "rhs")? }),
            ["sound-checker", c, sp] => Ok(Self::SoundChecker { checker_hash: ph(c, "checker")?, spec_hash: ph(sp, "spec")? }),
            ["resource-bound", m, f] => Ok(Self::ResourceBound { module_hash: ph(m, "module")?, max_fuel: f.parse().map_err(|_| "invalid max_fuel")? }),
            ["register-checker", cid, ch, st, sw, pcid] => Ok(Self::RegisterChecker {
                checker_id: cid.parse().map_err(|_| "invalid checker_id")?,
                checker_hash: ph(ch, "checker")?,
                soundness_thm_hash: ph(st, "soundness_thm")?,
                switch_thm_hash: ph(sw, "switch_thm")?,
                parent_checker_id: pcid.parse().map_err(|_| "invalid parent_checker_id")?,
            }),
            _ => Err(format!("invalid relationship spec: {s}")),
        }
    }
    fn write_json(&self, out: &mut String) {
        let _ = match self {
            Self::Theorem => write!(out, r#"{{"kind":"theorem"}}"#),
            Self::Implements { spec_hash: s, module_hash: m } => write!(out, r#"{{"kind":"implements","spec_hash":"{}","module_hash":"{}"}}"#, to_hex(s), to_hex(m)),
            Self::Refines { old_module_hash: a, new_module_hash: b, spec_hash: s } => write!(out, r#"{{"kind":"refines","old_module_hash":"{}","new_module_hash":"{}","spec_hash":"{}"}}"#, to_hex(a), to_hex(b), to_hex(s)),
            Self::Equivalent { lhs_hash: a, rhs_hash: b } => write!(out, r#"{{"kind":"equivalent","lhs_hash":"{}","rhs_hash":"{}"}}"#, to_hex(a), to_hex(b)),
            Self::SoundChecker { checker_hash: c, spec_hash: s } => write!(out, r#"{{"kind":"sound_checker","checker_hash":"{}","spec_hash":"{}"}}"#, to_hex(c), to_hex(s)),
            Self::ResourceBound { module_hash: m, max_fuel: f } => write!(out, r#"{{"kind":"resource_bound","module_hash":"{}","max_fuel":{f}}}"#, to_hex(m)),
            Self::RegisterChecker { checker_id: cid, checker_hash: ch, soundness_thm_hash: st, switch_thm_hash: sw, parent_checker_id: pcid } => write!(
                out,
                r#"{{"kind":"register_checker","checker_id":{cid},"checker_hash":"{}","soundness_thm_hash":"{}","switch_thm_hash":"{}","parent_checker_id":{pcid}}}"#,
                to_hex(ch), to_hex(st), to_hex(sw)
            ),
        };
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c { '"' => out.push_str("\\\""), '\\' => out.push_str("\\\\"), '\u{08}' => out.push_str("\\b"), '\u{0c}' => out.push_str("\\f"), '\n' => out.push_str("\\n"), '\r' => out.push_str("\\r"), '\t' => out.push_str("\\t"), c if (c as u32) < 0x20 => { let _ = write!(out, "\\u{:04x}", c as u32); } c => out.push(c) }
    }
    out.push('"');
}
fn push_hashes(out: &mut String, hs: &[Hash]) { out.push('['); for (i, h) in hs.iter().enumerate() { let _ = write!(out, "{}\"{}\"", if i > 0 { "," } else { "" }, to_hex(h)); } out.push(']'); }

impl AdmitEntry {
    pub fn to_json_line(&self) -> String {
        let mut out = String::with_capacity(256);
        let _ = write!(out, r#"{{"entry_id":{},"proof_hash":"{}","thm_hash":"{}","relationship":"#, self.entry_id, to_hex(&self.proof_hash), to_hex(&self.thm_hash));
        self.relationship.write_json(&mut out); let _ = write!(out, r#","used_axioms":{},"used_modules":"#, self.used_axioms);
        push_hashes(&mut out, &self.used_modules); out.push_str(r#","used_thms":"#); push_hashes(&mut out, &self.used_thms);
        if self.checker_id != 0 { let _ = write!(out, r#","checker_id":{}"#, self.checker_id); }
        out.push('}'); out
    }
    pub fn from_json_line(line: &str) -> Result<Self, String> {
        let (mut c, mut e) = (JsonCursor::new(line), Self { entry_id: 0, proof_hash: [0; 32], thm_hash: [0; 32], relationship: Relationship::Theorem, used_axioms: 0, used_modules: Vec::new(), used_thms: Vec::new(), checker_id: 0 });
        let m = c.obj(|k, c| match k {
            "entry_id" => { e.entry_id = c.u64()?; Ok(0) } "proof_hash" => { e.proof_hash = c.hash()?; Ok(1) } "thm_hash" => { e.thm_hash = c.hash()?; Ok(2) } "relationship" => { e.relationship = parse_rel(c)?; Ok(3) }
            "used_axioms" => { e.used_axioms = u32::try_from(c.u64()?).map_err(|_| "used_axioms overflow")?; Ok(4) } "used_modules" => { e.used_modules = c.hash_array()?; Ok(5) } "used_thms" => { e.used_thms = c.hash_array()?; Ok(6) }
            "checker_id" => { e.checker_id = u32::try_from(c.u64()?).map_err(|_| "checker_id overflow")?; Ok(7) }
            _ => Err(format!("unknown field: {k}")),
        })?;
        c.finish()?; if (m & 0x7f) != 0x7f { Err("missing admit entry field".into()) } else { Ok(e) }
    }
}

impl ScoreRecord {
    pub fn to_json_line(&self) -> String {
        let mut out = String::with_capacity(256);
        let _ = write!(out, r#"{{"module_hash":"{}","split":"#, to_hex(&self.module_hash)); push_json_str(&mut out, &self.split);
        let _ = write!(out, r#","solved":{},"total":{},"search_fuel":{},"cert_prod_fuel":{},"check_fuel":{},"archive_fuel":{},"install_fuel":{},"wall_ns":{},"note":"#, self.solved, self.total, self.search_fuel, self.cert_prod_fuel, self.check_fuel, self.archive_fuel, self.install_fuel, self.wall_ns);
        push_json_str(&mut out, &self.note); out.push('}'); out
    }
    pub fn from_json_line(line: &str) -> Result<Self, String> {
        let (mut c, mut r) = (JsonCursor::new(line), Self::default());
        let m = c.obj(|k, c| match k {
            "module_hash" => { r.module_hash = c.hash()?; Ok(0) } "split" => { r.split = c.str()?; Ok(1) } "note" => { r.note = c.str()?; Ok(10) }
            _ => {
                let (bit, dst) = match k { "solved" => (2, &mut r.solved), "total" => (3, &mut r.total), "search_fuel" => (4, &mut r.search_fuel), "cert_prod_fuel" => (5, &mut r.cert_prod_fuel), "check_fuel" => (6, &mut r.check_fuel), "archive_fuel" => (7, &mut r.archive_fuel), "install_fuel" => (8, &mut r.install_fuel), "wall_ns" => (9, &mut r.wall_ns), _ => return Err(format!("unknown field: {k}")) };
                *dst = c.u64()?; Ok(bit)
            }
        })?;
        c.finish()?; if m != 0x7ff { Err("missing score field".into()) } else { Ok(r) }
    }
}

fn parse_rel(c: &mut JsonCursor<'_>) -> Result<Relationship, String> {
    let (mut kind, mut fuel, mut cid, mut pcid, mut h) = (String::new(), 0u64, 0u32, 0u32, [[0u8; 32]; 9]);
    let m = c.obj(|k, c| match k {
        "kind" => { kind = c.str()?; Ok(0) }
        "max_fuel" => { fuel = c.u64()?; Ok(8) }
        "checker_id" => { cid = u32::try_from(c.u64()?).map_err(|_| "checker_id overflow")?; Ok(9) }
        "soundness_thm_hash" => { h[7] = c.hash()?; Ok(10) }
        "switch_thm_hash" => { h[8] = c.hash()?; Ok(11) }
        "parent_checker_id" => { pcid = u32::try_from(c.u64()?).map_err(|_| "parent_checker_id overflow")?; Ok(12) }
        _ => { let i = match k { "spec_hash" => 0, "module_hash" => 1, "old_module_hash" => 2, "new_module_hash" => 3, "lhs_hash" => 4, "rhs_hash" => 5, "checker_hash" => 6, _ => return Err(format!("unknown relationship field: {k}")) }; h[i] = c.hash()?; Ok(i as u8 + 1) }
    })?;
    match (kind.as_str(), m) {
        ("theorem", 0x0001) => Ok(Relationship::Theorem), ("implements", 0x0007) => Ok(Relationship::Implements { spec_hash: h[0], module_hash: h[1] }),
        ("refines", 0x001b) => Ok(Relationship::Refines { old_module_hash: h[2], new_module_hash: h[3], spec_hash: h[0] }), ("equivalent", 0x0061) => Ok(Relationship::Equivalent { lhs_hash: h[4], rhs_hash: h[5] }),
        ("sound_checker", 0x0083) => Ok(Relationship::SoundChecker { checker_hash: h[6], spec_hash: h[0] }), ("resource_bound", 0x0105) => Ok(Relationship::ResourceBound { module_hash: h[1], max_fuel: fuel }),
        ("register_checker", 0x1e81) => Ok(Relationship::RegisterChecker { checker_id: cid, checker_hash: h[6], soundness_thm_hash: h[7], switch_thm_hash: h[8], parent_checker_id: pcid }),
        _ => Err(format!("invalid relationship kind or fields: {kind}")),
    }
}

struct JsonCursor<'a> { raw: &'a str, s: &'a [u8], pos: usize }
impl<'a> JsonCursor<'a> {
    fn new(s: &'a str) -> Self { Self { raw: s, s: s.as_bytes(), pos: 0 } }
    fn ws(&mut self) { while self.pos < self.s.len() && matches!(self.s[self.pos], b' ' | b'\t' | b'\r' | b'\n') { self.pos += 1; } }
    fn eat(&mut self, b: u8) -> bool { self.ws(); if self.s.get(self.pos) == Some(&b) { self.pos += 1; true } else { false } }
    fn expect_byte(&mut self, b: u8) -> Result<(), String> { if self.eat(b) { Ok(()) } else { Err(format!("expected '{}'", b as char)) } }
    fn finish(&mut self) -> Result<(), String> { self.ws(); if self.pos == self.s.len() { Ok(()) } else { Err("trailing garbage".into()) } }
    fn hash(&mut self) -> Result<Hash, String> { from_hex(&self.str()?).ok_or_else(|| "invalid hex hash".into()) }
    fn obj(&mut self, mut f: impl FnMut(&str, &mut Self) -> Result<u8, String>) -> Result<u16, String> {
        self.expect_byte(b'{')?; let mut mask = 0u16; if self.eat(b'}') { return Ok(mask); }
        loop { let k = self.str()?; self.expect_byte(b':')?; let bit = f(&k, self)?; if mask & (1 << bit) != 0 { return Err(format!("duplicate field: {k}")); } mask |= 1 << bit; if !self.eat(b',') { self.expect_byte(b'}')?; return Ok(mask); } }
    }
    fn u64(&mut self) -> Result<u64, String> {
        self.ws(); let s = self.pos; while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() { self.pos += 1; }
        let sl = &self.s[s..self.pos]; if sl.is_empty() || (sl.len() > 1 && sl[0] == b'0') { return Err("invalid u64".into()); }
        std::str::from_utf8(sl).map_err(|_| "utf8")?.parse().map_err(|_| "u64 overflow".into())
    }
    fn str(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?; let mut out = String::new();
        while let Some(&b) = self.s.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.s.get(self.pos).ok_or("unterminated escape")?; self.pos += 1;
                    out.push(match esc {
                        b'"' => '"', b'\\' => '\\', b'/' => '/', b'b' => '\u{08}', b'f' => '\u{0c}', b'n' => '\n', b'r' => '\r', b't' => '\t',
                        b'u' => {
                            let hex = self.s.get(self.pos..self.pos + 4).ok_or("bad \\u escape")?;
                            if !hex.iter().all(u8::is_ascii_hexdigit) { return Err("bad \\u hex".into()); }
                            self.pos += 4;
                            char::from_u32(u32::from_str_radix(std::str::from_utf8(hex).map_err(|_| "bad \\u")?, 16).map_err(|_| "bad \\u hex")?).ok_or("invalid unicode")?
                        }
                        _ => return Err("invalid escape".into()),
                    });
                }
                c if c < 0x20 => return Err("unescaped control char".into()),
                c if c < 0x80 => out.push(c as char),
                _ => {
                    let ch = self.raw.get(self.pos - 1..).and_then(|t| t.chars().next()).ok_or("utf8")?;
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        Err("unterminated string".into())
    }
    fn hash_array(&mut self) -> Result<Vec<Hash>, String> { self.expect_byte(b'[')?; let mut out = Vec::new(); if self.eat(b']') { return Ok(out); } loop { out.push(self.hash()?); if !self.eat(b',') { self.expect_byte(b']')?; return Ok(out); } } }
}
