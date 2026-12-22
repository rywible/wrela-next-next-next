#![forbid(unsafe_code)]

//! Stage 5 M1 (`PR-53b`) Proof Sketch DSL + Compiler (`wrela sketch`) lowering
//! structured proofs (`calc`, `have`, `exact`, `hole`) to pure `.holb` v2 or
//! `.hld2` drafts (Lock 2 §3.4).
//!
//! Strictly respects the Cargo DAG: defines `LemmaOracle` locally with zero
//! dependency on `archive-discovery`.

use std::collections::BTreeMap;
use std::fmt::{self, Write as _};

use holw_sdk::v2::{
    encode_holb_v2, hv2_holb, print_hol_v2_term, print_hol_v2_type, Digest128, V2ProofOp,
    V2Record, DIGEST_ALG_NAME_V2, MAX_AST_DEPTH, V2_CONST_EQ, V2_TY_FUN,
};

use crate::holes::{
    encode_hld2, has_fvar, hv2_hld2, inst_bvar, is_closed, max_fvar_id, mk_curried_imp, mk_true,
    subst_fvars_in_term, subst_type_in_term, subst_type_in_type, view_eq, view_forall, view_imp,
    FVarKey, HType, HTerm, Hld2Draft, Hld2Record, HoleEnv,
};

pub const SKETCH_SCHEMA_VERSION: u32 = 1;

// ============================================================================
// Cross-Worker Oracle Interfaces (Frozen in Lock 2 §3.0)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum MatchKind {
    Exact,
    Instance,
    Rewrite { rtl: bool },
    Backchain,
}

impl MatchKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Exact => "exact",
            Self::Instance => "instance",
            Self::Rewrite { .. } => "rewrite",
            Self::Backchain => "backchain",
        }
    }

    pub const fn is_rtl(self) -> bool {
        match self {
            Self::Rewrite { rtl } => rtl,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OracleHit {
    pub thm: [u8; 128],
    pub kind: MatchKind,
    pub inst_type: Vec<(u16, HType)>,
    pub inst_term: Vec<(u32, HType, HTerm)>,
    pub subgoals: Vec<HTerm>,
}

pub trait LemmaOracle {
    fn lookup(&self, goal: &HTerm, limit: usize) -> Vec<OracleHit>;
}

// ============================================================================
// ProofSketch AST (Lock 2 §3.4)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofSketch {
    pub schema_version: u32,
    pub name: String,
    pub assumptions: Vec<(String, HTerm)>,
    pub goal: HTerm,
    pub body: SketchStep,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SketchStep {
    Exact(SketchJust),
    Calc {
        start: HTerm,
        steps: Vec<(HTerm, SketchJust)>,
    },
    Have {
        name: String,
        claim: HTerm,
        by: SketchJust,
        next: Box<SketchStep>,
    },
    Hole {
        hole_id: u32,
        label: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SketchJust {
    Refl,
    Beta,
    Hyp(String),
    Sym(Box<SketchJust>),
    Ref {
        thm: String,
        inst_type: Vec<(u16, HType)>,
        inst_term: Vec<(u32, HType, HTerm)>,
    },
    Unfold {
        const_ext: u32,
    },
    Cong {
        fun: Box<SketchJust>,
        arg: Box<SketchJust>,
    },
    Rewrite {
        path: Vec<u8>,
        rtl: bool,
        eq: Box<SketchJust>,
    },
    Mp {
        imp: Box<SketchJust>,
        ant: Box<SketchJust>,
    },
    AutoMatch,
}

#[derive(Debug, Clone, Default)]
pub struct SketchCtx {
    pub env: HoleEnv,
    pub const_defs: BTreeMap<u32, [u8; 128]>,
}

impl SketchCtx {
    pub fn new() -> Self {
        Self::default()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SketchFormat {
    Holb,
    Hld2,
}

impl SketchFormat {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Holb => "holb",
            Self::Hld2 => "hld2",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SketchOutput {
    pub format: SketchFormat,
    pub bytes: Vec<u8>,
    pub out_blob_digest: Digest128,
    pub concl: HTerm,
    pub steps_compiled: u32,
    pub emitted_ops: u32,
    pub hole_count: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SketchError {
    pub code: &'static str,
    pub message: String,
    pub failing_step_index: Option<u32>,
}

impl SketchError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            failing_step_index: None,
        }
    }

    pub fn at_step(code: &'static str, step: u32, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            failing_step_index: Some(step),
        }
    }
}

impl fmt::Display for SketchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.failing_step_index {
            Some(idx) => write!(f, "{} (step {}): {}", self.code, idx, self.message),
            None => write!(f, "{}: {}", self.code, self.message),
        }
    }
}

impl std::error::Error for SketchError {}

// ============================================================================
// Standalone v2 S-expression Term / Type Parser (1:1 with `holw_sdk::v2`)
// ============================================================================

struct SexpCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> SexpCursor<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                b';' => {
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), SketchError> {
        self.skip_ws();
        match self.bytes.get(self.pos).copied() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(SketchError::new(
                "E_SYNTAX",
                format!(
                    "expected '{}', found {:?}",
                    expected as char,
                    other.map(|c| c as char)
                ),
            )),
        }
    }

    fn read_atom(&mut self) -> Result<&'a str, SketchError> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if matches!(
                b,
                b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';' | b',' | b']' | b'[' | b'}' | b'{'
            ) {
                break;
            }
            self.pos += 1;
        }
        if self.pos == start {
            return Err(SketchError::new("E_SYNTAX", "expected atom"));
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| SketchError::new("E_SYNTAX", "invalid utf8 atom"))
    }

    fn parse_hex32(&mut self) -> Result<u32, SketchError> {
        let tok = self.read_atom()?;
        parse_hex32_str(tok)
    }

    fn parse_u32(&mut self) -> Result<u32, SketchError> {
        let tok = self.read_atom()?;
        tok.parse::<u32>()
            .map_err(|_| SketchError::new("E_SYNTAX", format!("expected u32, got `{tok}`")))
    }

    fn parse_type(&mut self, depth: usize) -> Result<HType, SketchError> {
        if depth > MAX_AST_DEPTH {
            return Err(SketchError::new("E_LIMIT", "type AST depth exceeded"));
        }
        match self.peek() {
            Some(b'(') => {
                self.pos += 1;
                let head = self.read_atom()?;
                let ty = match head {
                    "fun" => {
                        let a = self.parse_type(depth + 1)?;
                        let b = self.parse_type(depth + 1)?;
                        HType::fun_ty(a, b)
                    }
                    "T" => {
                        let ctor = self.parse_hex32()?;
                        let mut args = Vec::new();
                        while self.peek() != Some(b')') {
                            args.push(self.parse_type(depth + 1)?);
                        }
                        HType::App(ctor, args)
                    }
                    other => {
                        return Err(SketchError::new(
                            "E_SYNTAX",
                            format!("unknown type head `{other}`"),
                        ));
                    }
                };
                self.expect_byte(b')')?;
                Ok(ty)
            }
            Some(_) => {
                let atom = self.read_atom()?;
                match atom {
                    "bool" => Ok(HType::bool_ty()),
                    "ind" => Ok(HType::ind_ty()),
                    s if s.starts_with('\'') => {
                        let v = s[1..].parse::<u16>().map_err(|_| {
                            SketchError::new("E_SYNTAX", format!("invalid tyvar `{s}`"))
                        })?;
                        Ok(HType::Var(v))
                    }
                    other => Err(SketchError::new(
                        "E_SYNTAX",
                        format!("unknown type atom `{other}`"),
                    )),
                }
            }
            None => Err(SketchError::new("E_SYNTAX", "unexpected EOF in type")),
        }
    }

    fn parse_term(&mut self, depth: usize) -> Result<HTerm, SketchError> {
        if depth > MAX_AST_DEPTH {
            return Err(SketchError::new("E_LIMIT", "term AST depth exceeded"));
        }
        self.expect_byte(b'(')?;
        let head = self.read_atom()?;
        let tm = match head {
            "bvar" => {
                let i = self.parse_u32()?;
                let ty = self.parse_type(depth + 1)?;
                HTerm::BVar(i, ty)
            }
            "fvar" => {
                let id = self.parse_u32()?;
                let ty = self.parse_type(depth + 1)?;
                HTerm::FVar(id, ty)
            }
            "const" => {
                let ext = self.parse_hex32()?;
                let mut args = Vec::new();
                while self.peek() != Some(b')') {
                    args.push(self.parse_type(depth + 1)?);
                }
                HTerm::Const(ext, args)
            }
            "app" => {
                let f = self.parse_term(depth + 1)?;
                let x = self.parse_term(depth + 1)?;
                HTerm::app(f, x)
            }
            "lam" => {
                let dom = self.parse_type(depth + 1)?;
                let body = self.parse_term(depth + 1)?;
                HTerm::abs(dom, body)
            }
            other => {
                return Err(SketchError::new(
                    "E_SYNTAX",
                    format!("unknown term head `{other}`"),
                ));
            }
        };
        self.expect_byte(b')')?;
        Ok(tm)
    }
}

fn parse_hex32_str(tok: &str) -> Result<u32, SketchError> {
    let hex = tok
        .strip_prefix("0x")
        .or_else(|| tok.strip_prefix("0X"))
        .ok_or_else(|| SketchError::new("E_SYNTAX", format!("expected 0x hex32, got `{tok}`")))?;
    if hex.is_empty() || hex.len() > 8 {
        return Err(SketchError::new(
            "E_SYNTAX",
            format!("invalid hex32 length `{tok}`"),
        ));
    }
    u32::from_str_radix(hex, 16)
        .map_err(|_| SketchError::new("E_SYNTAX", format!("invalid hex32 `{tok}`")))
}

pub fn parse_v2_type_sexp(src: &str) -> Result<HType, SketchError> {
    let mut cur = SexpCursor::new(src);
    let ty = cur.parse_type(0)?;
    cur.skip_ws();
    if cur.pos != cur.bytes.len() {
        return Err(SketchError::new("E_SYNTAX", "trailing input after type S-expr"));
    }
    Ok(ty)
}

pub fn parse_v2_term_sexp(src: &str) -> Result<HTerm, SketchError> {
    let mut cur = SexpCursor::new(src);
    let tm = cur.parse_term(0)?;
    cur.skip_ws();
    if cur.pos != cur.bytes.len() {
        return Err(SketchError::new("E_SYNTAX", "trailing input after term S-expr"));
    }
    Ok(tm)
}

// ============================================================================
// 1:1 Sketch Text DSL Parser & Printer (Lock 2 §3.4)
// ============================================================================

struct DslParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> DslParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                b'/' if self.bytes.get(self.pos + 1) == Some(&b'/') => {
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn starts_with(&mut self, kw: &str) -> bool {
        self.skip_ws();
        self.src[self.pos..].starts_with(kw)
    }

    fn expect_str(&mut self, kw: &str) -> Result<(), SketchError> {
        self.skip_ws();
        if self.src[self.pos..].starts_with(kw) {
            self.pos += kw.len();
            Ok(())
        } else {
            let preview: String = self.src[self.pos..].chars().take(24).collect();
            Err(SketchError::new(
                "E_SYNTAX",
                format!("expected `{kw}`, found `{preview}`"),
            ))
        }
    }

    fn read_ident(&mut self) -> Result<String, SketchError> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' || b == b'.' {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(SketchError::new("E_SYNTAX", "expected identifier"));
        }
        Ok(self.src[start..self.pos].to_string())
    }

    fn read_string_lit(&mut self) -> Result<String, SketchError> {
        self.expect_str("\"")?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = self
                        .bytes
                        .get(self.pos)
                        .copied()
                        .ok_or_else(|| SketchError::new("E_SYNTAX", "unterminated escape"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'n' => out.push('\n'),
                        other => {
                            return Err(SketchError::new(
                                "E_SYNTAX",
                                format!("unsupported escape \\{}", other as char),
                            ));
                        }
                    }
                }
                other => out.push(other as char),
            }
        }
        Err(SketchError::new("E_SYNTAX", "unterminated string literal"))
    }

    fn read_term(&mut self) -> Result<HTerm, SketchError> {
        self.skip_ws();
        let mut cur = SexpCursor::new(&self.src[self.pos..]);
        let tm = cur.parse_term(0)?;
        self.pos += cur.pos;
        Ok(tm)
    }

    fn read_type(&mut self) -> Result<HType, SketchError> {
        self.skip_ws();
        let mut cur = SexpCursor::new(&self.src[self.pos..]);
        let ty = cur.parse_type(0)?;
        self.pos += cur.pos;
        Ok(ty)
    }

    fn parse_sketch(&mut self) -> Result<ProofSketch, SketchError> {
        self.expect_str("sketch")?;
        let name = self.read_ident()?;
        self.expect_str("{")?;
        let mut assumptions = Vec::new();
        while self.starts_with("assume") {
            let save = self.pos;
            let kw = self.read_ident()?;
            if kw != "assume" {
                self.pos = save;
                break;
            }
            let id = self.read_ident()?;
            self.expect_str(":")?;
            let tm = self.read_term()?;
            self.expect_str(";")?;
            assumptions.push((id, tm));
        }
        self.expect_str("goal")?;
        let goal = self.read_term()?;
        self.expect_str(";")?;
        let body = self.parse_step()?;
        self.expect_str("}")?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(SketchError::new("E_SYNTAX", "trailing tokens after sketch"));
        }
        Ok(ProofSketch {
            schema_version: SKETCH_SCHEMA_VERSION,
            name,
            assumptions,
            goal,
            body,
        })
    }

    fn parse_step(&mut self) -> Result<SketchStep, SketchError> {
        let kw = self.read_ident()?;
        match kw.as_str() {
            "cases" | "induct" => Err(SketchError::new(
                "E_UNSUPPORTED_STEP",
                format!("step `{kw}` is deferred to schema 2 (unsupported in v1)"),
            )),
            "exact" => {
                let just = self.parse_just()?;
                self.expect_str(";")?;
                Ok(SketchStep::Exact(just))
            }
            "hole" => {
                let id_str = self.read_ident()?;
                let hole_id = id_str.parse::<u32>().map_err(|_| {
                    SketchError::new("E_SYNTAX", format!("invalid hole id `{id_str}`"))
                })?;
                let label = self.read_string_lit()?;
                self.expect_str(";")?;
                Ok(SketchStep::Hole { hole_id, label })
            }
            "have" => {
                let name = self.read_ident()?;
                self.expect_str(":")?;
                let claim = self.read_term()?;
                self.expect_str("by")?;
                let by = self.parse_just()?;
                self.expect_str(";")?;
                let next = self.parse_step()?;
                Ok(SketchStep::Have {
                    name,
                    claim,
                    by,
                    next: Box::new(next),
                })
            }
            "calc" => {
                self.expect_str("{")?;
                let start = self.read_term()?;
                let mut steps = Vec::new();
                while self.starts_with("==") {
                    self.expect_str("==")?;
                    let next_tm = self.read_term()?;
                    self.expect_str("by")?;
                    let just = self.parse_just()?;
                    if self.peek() == Some(b';') {
                        self.pos += 1;
                    }
                    steps.push((next_tm, just));
                }
                self.expect_str("}")?;
                if steps.is_empty() {
                    return Err(SketchError::new("E_SYNTAX", "calc requires at least one == step"));
                }
                Ok(SketchStep::Calc { start, steps })
            }
            other => Err(SketchError::new(
                "E_SYNTAX",
                format!("unknown sketch step `{other}`"),
            )),
        }
    }

    fn parse_just(&mut self) -> Result<SketchJust, SketchError> {
        let kw = self.read_ident()?;
        match kw.as_str() {
            "refl" => Ok(SketchJust::Refl),
            "beta" => Ok(SketchJust::Beta),
            "auto" => Ok(SketchJust::AutoMatch),
            "hyp" => {
                self.expect_str("(")?;
                let id = self.read_ident()?;
                self.expect_str(")")?;
                Ok(SketchJust::Hyp(id))
            }
            "sym" => {
                self.expect_str("(")?;
                let inner = self.parse_just()?;
                self.expect_str(")")?;
                Ok(SketchJust::Sym(Box::new(inner)))
            }
            "unfold" => {
                self.expect_str("(")?;
                let hex_tok = self.read_ident()?;
                let const_ext = parse_hex32_str(&hex_tok)?;
                self.expect_str(")")?;
                Ok(SketchJust::Unfold { const_ext })
            }
            "cong" => {
                self.expect_str("(")?;
                let fun = self.parse_just()?;
                self.expect_str(",")?;
                let arg = self.parse_just()?;
                self.expect_str(")")?;
                Ok(SketchJust::Cong {
                    fun: Box::new(fun),
                    arg: Box::new(arg),
                })
            }
            "mp" => {
                self.expect_str("(")?;
                let imp = self.parse_just()?;
                self.expect_str(",")?;
                let ant = self.parse_just()?;
                self.expect_str(")")?;
                Ok(SketchJust::Mp {
                    imp: Box::new(imp),
                    ant: Box::new(ant),
                })
            }
            "rewrite" => {
                self.expect_str("(")?;
                let path = self.parse_path()?;
                self.expect_str(",")?;
                let dir = self.read_ident()?;
                let rtl = match dir.as_str() {
                    "ltr" => false,
                    "rtl" => true,
                    other => {
                        return Err(SketchError::new(
                            "E_SYNTAX",
                            format!("expected ltr|rtl in rewrite, got `{other}`"),
                        ));
                    }
                };
                self.expect_str(",")?;
                let eq = self.parse_just()?;
                self.expect_str(")")?;
                Ok(SketchJust::Rewrite {
                    path,
                    rtl,
                    eq: Box::new(eq),
                })
            }
            "ref" => {
                self.expect_str("(")?;
                let thm = self.read_ident()?;
                self.expect_str(")")?;
                let mut inst_type = Vec::new();
                let mut inst_term = Vec::new();
                if self.peek() == Some(b'[') {
                    self.pos += 1;
                    while self.peek() != Some(b']') {
                        let v_str = self.read_ident()?;
                        let v = v_str
                            .strip_prefix('\'')
                            .unwrap_or(&v_str)
                            .parse::<u16>()
                            .map_err(|_| {
                                SketchError::new("E_SYNTAX", format!("invalid tyvar `{v_str}`"))
                            })?;
                        self.expect_str("=")?;
                        let ty = self.read_type()?;
                        inst_type.push((v, ty));
                        if self.peek() == Some(b',') {
                            self.pos += 1;
                        }
                    }
                    self.expect_str("]")?;
                }
                if self.peek() == Some(b'[') {
                    self.pos += 1;
                    while self.peek() != Some(b']') {
                        let id_str = self.read_ident()?;
                        let id = id_str.parse::<u32>().map_err(|_| {
                            SketchError::new("E_SYNTAX", format!("invalid fvar id `{id_str}`"))
                        })?;
                        self.expect_str(":")?;
                        let ty = self.read_type()?;
                        self.expect_str("=")?;
                        let tm = self.read_term()?;
                        inst_term.push((id, ty, tm));
                        if self.peek() == Some(b',') {
                            self.pos += 1;
                        }
                    }
                    self.expect_str("]")?;
                }
                Ok(SketchJust::Ref {
                    thm,
                    inst_type,
                    inst_term,
                })
            }
            other => Err(SketchError::new(
                "E_SYNTAX",
                format!("unknown justification `{other}`"),
            )),
        }
    }

    fn parse_path(&mut self) -> Result<Vec<u8>, SketchError> {
        let mut path = Vec::new();
        if self.peek() == Some(b'[') {
            self.pos += 1;
            while self.peek() != Some(b']') {
                let seg = self.read_ident()?;
                let v = seg.parse::<u8>().map_err(|_| {
                    SketchError::new("E_SYNTAX", format!("invalid rewrite path segment `{seg}`"))
                })?;
                if v > 2 {
                    return Err(SketchError::new(
                        "E_SYNTAX",
                        format!("rewrite path segment {v} must be 0, 1, or 2"),
                    ));
                }
                path.push(v);
                if self.peek() == Some(b',') {
                    self.pos += 1;
                }
            }
            self.expect_str("]")?;
        } else {
            let tok = self.read_ident()?;
            if tok != "root" && !tok.is_empty() {
                for seg in tok.split('.') {
                    let v = seg.parse::<u8>().map_err(|_| {
                        SketchError::new("E_SYNTAX", format!("invalid path segment `{seg}`"))
                    })?;
                    if v > 2 {
                        return Err(SketchError::new(
                            "E_SYNTAX",
                            format!("rewrite path segment {v} must be 0, 1, or 2"),
                        ));
                    }
                    path.push(v);
                }
            }
        }
        Ok(path)
    }
}

pub fn parse_sketch_dsl(src: &str) -> Result<ProofSketch, SketchError> {
    DslParser::new(src).parse_sketch()
}

pub fn print_sketch_dsl(sketch: &ProofSketch) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "sketch {} {{", sketch.name);
    for (name, tm) in &sketch.assumptions {
        out.push_str("  assume ");
        out.push_str(name);
        out.push_str(": ");
        print_hol_v2_term(tm, &mut out);
        out.push_str(";\n");
    }
    out.push_str("  goal ");
    print_hol_v2_term(&sketch.goal, &mut out);
    out.push_str(";\n");
    print_step_dsl(&sketch.body, 2, &mut out);
    out.push_str("}\n");
    out
}

fn print_step_dsl(step: &SketchStep, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match step {
        SketchStep::Exact(just) => {
            out.push_str(&pad);
            out.push_str("exact ");
            print_just_dsl(just, out);
            out.push_str(";\n");
        }
        SketchStep::Hole { hole_id, label } => {
            out.push_str(&pad);
            let _ = write!(out, "hole {hole_id} ");
            push_json_escaped(out, label);
            out.push_str(";\n");
        }
        SketchStep::Have {
            name,
            claim,
            by,
            next,
        } => {
            out.push_str(&pad);
            out.push_str("have ");
            out.push_str(name);
            out.push_str(": ");
            print_hol_v2_term(claim, out);
            out.push_str(" by ");
            print_just_dsl(by, out);
            out.push_str(";\n");
            print_step_dsl(next, indent, out);
        }
        SketchStep::Calc { start, steps } => {
            out.push_str(&pad);
            out.push_str("calc {\n");
            out.push_str(&pad);
            out.push_str("  ");
            print_hol_v2_term(start, out);
            out.push('\n');
            for (tm, just) in steps {
                out.push_str(&pad);
                out.push_str("  == ");
                print_hol_v2_term(tm, out);
                out.push_str(" by ");
                print_just_dsl(just, out);
                out.push('\n');
            }
            out.push_str(&pad);
            out.push_str("}\n");
        }
    }
}

fn print_just_dsl(just: &SketchJust, out: &mut String) {
    match just {
        SketchJust::Refl => out.push_str("refl"),
        SketchJust::Beta => out.push_str("beta"),
        SketchJust::AutoMatch => out.push_str("auto"),
        SketchJust::Hyp(id) => {
            let _ = write!(out, "hyp({id})");
        }
        SketchJust::Sym(inner) => {
            out.push_str("sym(");
            print_just_dsl(inner, out);
            out.push(')');
        }
        SketchJust::Unfold { const_ext } => {
            let _ = write!(out, "unfold(0x{const_ext:08x})");
        }
        SketchJust::Cong { fun, arg } => {
            out.push_str("cong(");
            print_just_dsl(fun, out);
            out.push(',');
            print_just_dsl(arg, out);
            out.push(')');
        }
        SketchJust::Mp { imp, ant } => {
            out.push_str("mp(");
            print_just_dsl(imp, out);
            out.push(',');
            print_just_dsl(ant, out);
            out.push(')');
        }
        SketchJust::Rewrite { path, rtl, eq } => {
            out.push_str("rewrite([");
            for (i, p) in path.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{p}");
            }
            out.push_str("],");
            out.push_str(if *rtl { "rtl" } else { "ltr" });
            out.push(',');
            print_just_dsl(eq, out);
            out.push(')');
        }
        SketchJust::Ref {
            thm,
            inst_type,
            inst_term,
        } => {
            let _ = write!(out, "ref({thm})");
            if !inst_type.is_empty() || !inst_term.is_empty() {
                out.push('[');
                for (i, (v, ty)) in inst_type.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, "{v}=");
                    print_hol_v2_type(ty, out);
                }
                out.push(']');
            }
            if !inst_term.is_empty() {
                out.push('[');
                for (i, (id, ty, tm)) in inst_term.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, "{id}:");
                    print_hol_v2_type(ty, out);
                    out.push('=');
                    print_hol_v2_term(tm, out);
                }
                out.push(']');
            }
        }
    }
}

// ============================================================================
// Minimal Zero-Dep JSON Sketch Parser (supports `.json` input files)
// ============================================================================

#[derive(Debug, Clone)]
enum JVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

struct JParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }
    fn parse(&mut self) -> Result<JVal, SketchError> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => Ok(JVal::Str(self.parse_str()?)),
            Some(b't') => {
                self.expect_lit(b"true")?;
                Ok(JVal::Bool(true))
            }
            Some(b'f') => {
                self.expect_lit(b"false")?;
                Ok(JVal::Bool(false))
            }
            Some(b'n') => {
                self.expect_lit(b"null")?;
                Ok(JVal::Null)
            }
            Some(b'-' | b'0'..=b'9') => self.parse_int(),
            _ => Err(SketchError::new("E_SYNTAX", "invalid JSON value")),
        }
    }
    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), SketchError> {
        self.skip_ws();
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(SketchError::new("E_SYNTAX", "invalid JSON literal"))
        }
    }
    fn parse_str(&mut self) -> Result<String, SketchError> {
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(SketchError::new("E_SYNTAX", "expected JSON string"));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let e = self
                        .bytes
                        .get(self.pos)
                        .copied()
                        .ok_or_else(|| SketchError::new("E_SYNTAX", "unterminated escape"))?;
                    self.pos += 1;
                    match e {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        _ => return Err(SketchError::new("E_SYNTAX", "unsupported JSON escape")),
                    }
                }
                other => out.push(other as char),
            }
        }
        Err(SketchError::new("E_SYNTAX", "unterminated JSON string"))
    }
    fn parse_int(&mut self) -> Result<JVal, SketchError> {
        self.skip_ws();
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| SketchError::new("E_SYNTAX", "invalid JSON integer"))?;
        let n = s
            .parse::<i64>()
            .map_err(|_| SketchError::new("E_SYNTAX", "JSON integer overflow"))?;
        Ok(JVal::Int(n))
    }
    fn parse_arr(&mut self) -> Result<JVal, SketchError> {
        self.pos += 1;
        let mut items = Vec::new();
        while self.peek() != Some(b']') {
            items.push(self.parse()?);
            if self.peek() == Some(b',') {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.peek() != Some(b']') {
            return Err(SketchError::new("E_SYNTAX", "expected ']'"));
        }
        self.pos += 1;
        Ok(JVal::Arr(items))
    }
    fn parse_obj(&mut self) -> Result<JVal, SketchError> {
        self.pos += 1;
        let mut map = BTreeMap::new();
        while self.peek() != Some(b'}') {
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(SketchError::new("E_SYNTAX", "expected ':'"));
            }
            self.pos += 1;
            let v = self.parse()?;
            map.insert(k, v);
            if self.peek() == Some(b',') {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.peek() != Some(b'}') {
            return Err(SketchError::new("E_SYNTAX", "expected '}'"));
        }
        self.pos += 1;
        Ok(JVal::Obj(map))
    }
}

fn j_str<'a>(obj: &'a BTreeMap<String, JVal>, k: &str) -> Result<&'a str, SketchError> {
    match obj.get(k) {
        Some(JVal::Str(s)) => Ok(s.as_str()),
        _ => Err(SketchError::new("E_SYNTAX", format!("missing string field `{k}`"))),
    }
}

fn j_u64(obj: &BTreeMap<String, JVal>, k: &str) -> Result<u64, SketchError> {
    match obj.get(k) {
        Some(JVal::Int(n)) if *n >= 0 => Ok(*n as u64),
        _ => Err(SketchError::new("E_SYNTAX", format!("missing uint field `{k}`"))),
    }
}

fn parse_step_json(val: &JVal) -> Result<SketchStep, SketchError> {
    let JVal::Obj(obj) = val else {
        return Err(SketchError::new("E_SYNTAX", "step must be JSON object"));
    };
    let kind = j_str(obj, "kind")?;
    match kind {
        "Cases" | "cases" | "Induct" | "induct" => Err(SketchError::new(
            "E_UNSUPPORTED_STEP",
            format!("step `{kind}` is deferred to schema 2"),
        )),
        "Exact" | "exact" => {
            let j = obj
                .get("by")
                .or_else(|| obj.get("just"))
                .ok_or_else(|| SketchError::new("E_SYNTAX", "Exact step missing `by`"))?;
            Ok(SketchStep::Exact(parse_just_json(j)?))
        }
        "Hole" | "hole" => {
            let hole_id = j_u64(obj, "hole_id")? as u32;
            let label = j_str(obj, "label")?.to_string();
            Ok(SketchStep::Hole { hole_id, label })
        }
        "Have" | "have" => {
            let name = j_str(obj, "name")?.to_string();
            let claim = parse_v2_term_sexp(j_str(obj, "claim")?)?;
            let by = parse_just_json(
                obj.get("by")
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "Have missing `by`"))?,
            )?;
            let next = parse_step_json(
                obj.get("next")
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "Have missing `next`"))?,
            )?;
            Ok(SketchStep::Have {
                name,
                claim,
                by,
                next: Box::new(next),
            })
        }
        "Calc" | "calc" => {
            let start = parse_v2_term_sexp(j_str(obj, "start")?)?;
            let Some(JVal::Arr(arr)) = obj.get("steps") else {
                return Err(SketchError::new("E_SYNTAX", "Calc missing `steps` array"));
            };
            let mut steps = Vec::with_capacity(arr.len());
            for item in arr {
                let JVal::Obj(so) = item else {
                    return Err(SketchError::new("E_SYNTAX", "calc step must be object"));
                };
                let rhs = parse_v2_term_sexp(j_str(so, "term")?)?;
                let by = parse_just_json(
                    so.get("by")
                        .ok_or_else(|| SketchError::new("E_SYNTAX", "calc step missing `by`"))?,
                )?;
                steps.push((rhs, by));
            }
            Ok(SketchStep::Calc { start, steps })
        }
        other => Err(SketchError::new(
            "E_SYNTAX",
            format!("unknown JSON step kind `{other}`"),
        )),
    }
}

fn parse_just_json(val: &JVal) -> Result<SketchJust, SketchError> {
    let JVal::Obj(obj) = val else {
        return Err(SketchError::new("E_SYNTAX", "just must be JSON object"));
    };
    let kind = j_str(obj, "kind")?;
    match kind {
        "Refl" | "refl" => Ok(SketchJust::Refl),
        "Beta" | "beta" => Ok(SketchJust::Beta),
        "AutoMatch" | "auto" => Ok(SketchJust::AutoMatch),
        "Hyp" | "hyp" => Ok(SketchJust::Hyp(j_str(obj, "name")?.to_string())),
        "Sym" | "sym" => Ok(SketchJust::Sym(Box::new(parse_just_json(
            obj.get("inner")
                .ok_or_else(|| SketchError::new("E_SYNTAX", "Sym missing `inner`"))?,
        )?))),
        "Unfold" | "unfold" => {
            let ext = match obj.get("const_ext") {
                Some(JVal::Int(n)) if *n >= 0 => *n as u32,
                Some(JVal::Str(s)) => parse_hex32_str(s)?,
                _ => return Err(SketchError::new("E_SYNTAX", "Unfold missing `const_ext`")),
            };
            Ok(SketchJust::Unfold { const_ext: ext })
        }
        "Cong" | "cong" => {
            let fun = parse_just_json(
                obj.get("fun")
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "Cong missing `fun`"))?,
            )?;
            let arg = parse_just_json(
                obj.get("arg")
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "Cong missing `arg`"))?,
            )?;
            Ok(SketchJust::Cong {
                fun: Box::new(fun),
                arg: Box::new(arg),
            })
        }
        "Mp" | "mp" => {
            let imp = parse_just_json(
                obj.get("imp")
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "Mp missing `imp`"))?,
            )?;
            let ant = parse_just_json(
                obj.get("ant")
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "Mp missing `ant`"))?,
            )?;
            Ok(SketchJust::Mp {
                imp: Box::new(imp),
                ant: Box::new(ant),
            })
        }
        "Rewrite" | "rewrite" => {
            let mut path = Vec::new();
            if let Some(JVal::Arr(arr)) = obj.get("path") {
                for v in arr {
                    if let JVal::Int(n) = v {
                        if *n >= 0 && *n <= 2 {
                            path.push(*n as u8);
                        } else {
                            return Err(SketchError::new("E_SYNTAX", "invalid path byte"));
                        }
                    }
                }
            }
            let rtl = matches!(obj.get("rtl"), Some(JVal::Bool(true)));
            let eq = parse_just_json(
                obj.get("eq")
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "Rewrite missing `eq`"))?,
            )?;
            Ok(SketchJust::Rewrite {
                path,
                rtl,
                eq: Box::new(eq),
            })
        }
        "Ref" | "ref" => {
            let thm = j_str(obj, "thm")?.to_string();
            let mut inst_type = Vec::new();
            if let Some(JVal::Arr(arr)) = obj.get("inst_type") {
                for item in arr {
                    if let JVal::Arr(pair) = item {
                        if pair.len() == 2 {
                            if let (JVal::Int(v), JVal::Str(ts)) = (&pair[0], &pair[1]) {
                                inst_type.push((*v as u16, parse_v2_type_sexp(ts)?));
                            }
                        }
                    }
                }
            }
            let mut inst_term = Vec::new();
            if let Some(JVal::Arr(arr)) = obj.get("inst_term") {
                for item in arr {
                    if let JVal::Arr(tri) = item {
                        if tri.len() == 3 {
                            if let (JVal::Int(id), JVal::Str(ts), JVal::Str(tms)) =
                                (&tri[0], &tri[1], &tri[2])
                            {
                                inst_term.push((
                                    *id as u32,
                                    parse_v2_type_sexp(ts)?,
                                    parse_v2_term_sexp(tms)?,
                                ));
                            }
                        }
                    }
                }
            }
            Ok(SketchJust::Ref {
                thm,
                inst_type,
                inst_term,
            })
        }
        other => Err(SketchError::new(
            "E_SYNTAX",
            format!("unknown JSON just kind `{other}`"),
        )),
    }
}

pub fn parse_sketch_json(src: &str) -> Result<ProofSketch, SketchError> {
    let mut jp = JParser::new(src);
    let val = jp.parse()?;
    let JVal::Obj(obj) = val else {
        return Err(SketchError::new("E_SYNTAX", "sketch JSON must be an object"));
    };
    let schema_version = j_u64(&obj, "schema_version").unwrap_or(1) as u32;
    let name = j_str(&obj, "name")?.to_string();
    let mut assumptions = Vec::new();
    if let Some(JVal::Arr(arr)) = obj.get("assumptions") {
        for a in arr {
            if let JVal::Arr(pair) = a {
                if pair.len() == 2 {
                    if let (JVal::Str(id), JVal::Str(tm_s)) = (&pair[0], &pair[1]) {
                        assumptions.push((id.clone(), parse_v2_term_sexp(tm_s)?));
                    }
                }
            }
        }
    }
    let goal = parse_v2_term_sexp(j_str(&obj, "goal")?)?;
    let body = parse_step_json(
        obj.get("body")
            .ok_or_else(|| SketchError::new("E_SYNTAX", "sketch JSON missing `body`"))?,
    )?;
    Ok(ProofSketch {
        schema_version,
        name,
        assumptions,
        goal,
        body,
    })
}

pub fn parse_sketch_auto(src: &str) -> Result<ProofSketch, SketchError> {
    let trimmed = src.trim_start();
    if trimmed.starts_with('{') {
        parse_sketch_json(src)
    } else {
        parse_sketch_dsl(src)
    }
}

// ============================================================================
// Local One-Way Pattern Matcher (for `Ref` with empty instantiations)
// ============================================================================

fn match_types(pat: &HType, goal: &HType, ty_env: &mut BTreeMap<u16, HType>) -> bool {
    match (pat, goal) {
        (HType::Var(v), g) => {
            if let Some(existing) = ty_env.get(v) {
                existing == g
            } else {
                ty_env.insert(*v, g.clone());
                true
            }
        }
        (HType::App(c1, a1), HType::App(c2, a2)) => {
            c1 == c2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| match_types(x, y, ty_env))
        }
        _ => false,
    }
}

fn match_term_types_pass(pat: &HTerm, goal: &HTerm, ty_env: &mut BTreeMap<u16, HType>) -> bool {
    match (pat, goal) {
        (HTerm::FVar(_, pty), g) => {
            // If goal has a direct type annotation on leaf, use it; otherwise skip
            match g {
                HTerm::FVar(_, gty) | HTerm::BVar(_, gty) => match_types(pty, gty, ty_env),
                _ => true,
            }
        }
        (HTerm::BVar(i1, ty1), HTerm::BVar(i2, ty2)) => i1 == i2 && match_types(ty1, ty2, ty_env),
        (HTerm::Const(c1, a1), HTerm::Const(c2, a2)) => {
            c1 == c2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| match_types(x, y, ty_env))
        }
        (HTerm::App(f1, x1), HTerm::App(f2, x2)) => {
            match_term_types_pass(f1, f2, ty_env) && match_term_types_pass(x1, x2, ty_env)
        }
        (HTerm::Abs(d1, b1), HTerm::Abs(d2, b2)) => {
            match_types(d1, d2, ty_env) && match_term_types_pass(b1, b2, ty_env)
        }
        _ => false,
    }
}

fn match_terms_after_ty(
    pat: &HTerm,
    goal: &HTerm,
    tm_env: &mut BTreeMap<FVarKey, (HType, HTerm)>,
) -> bool {
    match (pat, goal) {
        (HTerm::FVar(id, ty), g) => {
            if !is_closed(g) {
                return false;
            }
            let key = FVarKey::new(*id, ty);
            if let Some((_, existing)) = tm_env.get(&key) {
                existing == g
            } else {
                tm_env.insert(key, (ty.clone(), g.clone()));
                true
            }
        }
        (HTerm::BVar(i1, ty1), HTerm::BVar(i2, ty2)) => i1 == i2 && ty1 == ty2,
        (HTerm::Const(c1, a1), HTerm::Const(c2, a2)) => c1 == c2 && a1 == a2,
        (HTerm::App(f1, x1), HTerm::App(f2, x2)) => {
            match_terms_after_ty(f1, f2, tm_env) && match_terms_after_ty(x1, x2, tm_env)
        }
        (HTerm::Abs(d1, b1), HTerm::Abs(d2, b2)) => d1 == d2 && match_terms_after_ty(b1, b2, tm_env),
        _ => false,
    }
}

pub type MatchSubst = (Vec<(u16, HType)>, Vec<(u32, HType, HTerm)>);

pub fn local_one_way_match(pat: &HTerm, goal: &HTerm, env: &HoleEnv) -> Option<MatchSubst> {
    let mut ty_env = BTreeMap::new();
    if !match_term_types_pass(pat, goal, &mut ty_env) {
        return None;
    }
    let pat_ty = subst_type_in_term(pat, &ty_env);
    let mut tm_env = BTreeMap::new();
    if !match_terms_after_ty(&pat_ty, goal, &mut tm_env) {
        return None;
    }
    // Check inferred types of matched FVars against goal subterms if inferable.
    for (expected_ty, bound_tm) in tm_env.values() {
        if let Ok(actual_ty) = env.infer_type(bound_tm) {
            if !match_types(expected_ty, &actual_ty, &mut ty_env) {
                return None;
            }
        }
    }
    let pat_ty2 = subst_type_in_term(pat, &ty_env);
    let mut tm_env2 = BTreeMap::new();
    if !match_terms_after_ty(&pat_ty2, goal, &mut tm_env2) {
        return None;
    }
    let subst_only: BTreeMap<FVarKey, HTerm> = tm_env2
        .iter()
        .map(|(k, (_, tm))| (k.clone(), tm.clone()))
        .collect();
    let instantiated = subst_fvars_in_term(&pat_ty2, &subst_only);
    if instantiated != *goal {
        return None;
    }
    let inst_type: Vec<(u16, HType)> = ty_env.into_iter().collect();
    let inst_term: Vec<(u32, HType, HTerm)> = tm_env2
        .into_iter()
        .map(|(k, (ty, tm))| (k.id, ty, tm))
        .collect();
    Some((inst_type, inst_term))
}

// ============================================================================
// Sketch Compiler (`compile_sketch`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum SkTyKey {
    Var(u16),
    App(u32, Vec<u32>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum SkTmKey {
    BVar(u32, u32),
    FVar(u32, u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Abs(u32, u32),
}

struct Compiler<'a> {
    ctx: &'a SketchCtx,
    oracle: Option<&'a dyn LemmaOracle>,
    /// Unified stream of `Hld2Record` (if zero holes, converted cleanly to `V2Holb`).
    records: Vec<Hld2Record>,
    ty_map: BTreeMap<SkTyKey, u32>,
    tm_map: BTreeMap<SkTmKey, u32>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    hole_count: u32,
    steps_compiled: u32,
    next_fresh_fvar: u32,
    step_concls: Vec<HTerm>,
    /// Assumptions currently in scope (in declared order).
    assumptions: Vec<(String, HTerm)>,
    /// Local named bindings (`assume` and `have`) -> `(step_idx, claim)`.
    locals: BTreeMap<String, (u32, HTerm)>,
    cached_refl_id_bool: Option<u32>,
    cached_and_elim2_g1_g16: Option<(u32, u32)>,
}

impl<'a> Compiler<'a> {
    fn new(ctx: &'a SketchCtx, oracle: Option<&'a dyn LemmaOracle>, fresh_base: u32) -> Self {
        Self {
            ctx,
            oracle,
            records: Vec::new(),
            ty_map: BTreeMap::new(),
            tm_map: BTreeMap::new(),
            n_ty: 0,
            n_tm: 0,
            n_op: 0,
            hole_count: 0,
            steps_compiled: 0,
            next_fresh_fvar: fresh_base.max(10_000),
            step_concls: Vec::new(),
            assumptions: Vec::new(),
            locals: BTreeMap::new(),
            cached_refl_id_bool: None,
            cached_and_elim2_g1_g16: None,
        }
    }

    fn alloc_fresh_fvar(&mut self) -> u32 {
        let id = self.next_fresh_fvar;
        self.next_fresh_fvar = self.next_fresh_fvar.saturating_add(1);
        id
    }

    fn emit_type(&mut self, ty: &HType) -> Result<u32, SketchError> {
        let (key, rec) = match ty {
            HType::Var(v) => (SkTyKey::Var(*v), V2Record::TyVar { var_id: *v }),
            HType::App(ctor, args) => {
                let mut a_idxs = Vec::with_capacity(args.len());
                for a in args {
                    a_idxs.push(self.emit_type(a)?);
                }
                (
                    SkTyKey::App(*ctor, a_idxs.clone()),
                    V2Record::TyApp {
                        ctor_ext: *ctor,
                        args: a_idxs,
                    },
                )
            }
        };
        if let Some(&idx) = self.ty_map.get(&key) {
            return Ok(idx);
        }
        let idx = self.n_ty;
        self.n_ty += 1;
        self.records.push(Hld2Record::V2(rec));
        self.ty_map.insert(key, idx);
        Ok(idx)
    }

    fn emit_term(&mut self, tm: &HTerm) -> Result<u32, SketchError> {
        let (key, rec) = match tm {
            HTerm::BVar(i, ty) => {
                let ty_idx = self.emit_type(ty)?;
                (SkTmKey::BVar(*i, ty_idx), V2Record::TmBVar { idx: *i, ty_idx })
            }
            HTerm::FVar(id, ty) => {
                let ty_idx = self.emit_type(ty)?;
                (SkTmKey::FVar(*id, ty_idx), V2Record::TmFVar { id: *id, ty_idx })
            }
            HTerm::Const(ext, args) => {
                let mut ty_args = Vec::with_capacity(args.len());
                for a in args {
                    ty_args.push(self.emit_type(a)?);
                }
                (
                    SkTmKey::Const(*ext, ty_args.clone()),
                    V2Record::TmConst {
                        const_ext: *ext,
                        ty_args,
                    },
                )
            }
            HTerm::App(f, x) => {
                let fn_idx = self.emit_term(f)?;
                let arg_idx = self.emit_term(x)?;
                (SkTmKey::App(fn_idx, arg_idx), V2Record::TmApp { fn_idx, arg_idx })
            }
            HTerm::Abs(dom, body) => {
                let dom_ty_idx = self.emit_type(dom)?;
                let body_tm_idx = self.emit_term(body)?;
                (
                    SkTmKey::Abs(dom_ty_idx, body_tm_idx),
                    V2Record::TmAbs {
                        dom_ty_idx,
                        body_tm_idx,
                    },
                )
            }
        };
        if let Some(&idx) = self.tm_map.get(&key) {
            return Ok(idx);
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(Hld2Record::V2(rec));
        self.tm_map.insert(key, idx);
        Ok(idx)
    }

    fn emit_ty_app_raw(&mut self, ctor_ext: u32, args: Vec<u32>) -> u32 {
        let key = SkTyKey::App(ctor_ext, args.clone());
        if let Some(&idx) = self.ty_map.get(&key) {
            return idx;
        }
        let idx = self.n_ty;
        self.n_ty += 1;
        self.records.push(Hld2Record::V2(V2Record::TyApp { ctor_ext, args }));
        self.ty_map.insert(key, idx);
        idx
    }

    fn emit_tm_bvar_raw(&mut self, idx_b: u32, ty_idx: u32) -> u32 {
        let key = SkTmKey::BVar(idx_b, ty_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(Hld2Record::V2(V2Record::TmBVar { idx: idx_b, ty_idx }));
        self.tm_map.insert(key, idx);
        idx
    }

    fn emit_tm_fvar_raw(&mut self, id: u32, ty_idx: u32) -> u32 {
        let key = SkTmKey::FVar(id, ty_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(Hld2Record::V2(V2Record::TmFVar { id, ty_idx }));
        self.tm_map.insert(key, idx);
        idx
    }

    fn emit_tm_const_raw(&mut self, const_ext: u32, ty_args: Vec<u32>) -> u32 {
        let key = SkTmKey::Const(const_ext, ty_args.clone());
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(Hld2Record::V2(V2Record::TmConst { const_ext, ty_args }));
        self.tm_map.insert(key, idx);
        idx
    }

    fn emit_tm_app_raw(&mut self, fn_idx: u32, arg_idx: u32) -> u32 {
        let key = SkTmKey::App(fn_idx, arg_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(Hld2Record::V2(V2Record::TmApp { fn_idx, arg_idx }));
        self.tm_map.insert(key, idx);
        idx
    }

    fn emit_tm_abs_raw(&mut self, dom_ty_idx: u32, body_tm_idx: u32) -> u32 {
        let key = SkTmKey::Abs(dom_ty_idx, body_tm_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(Hld2Record::V2(V2Record::TmAbs {
            dom_ty_idx,
            body_tm_idx,
        }));
        self.tm_map.insert(key, idx);
        idx
    }

    fn push_op_raw(&mut self, op: V2ProofOp) -> u32 {
        let idx = self.n_op;
        self.n_op += 1;
        self.records.push(Hld2Record::V2(V2Record::Op(op)));
        self.step_concls.push(HTerm::BVar(0, HType::bool_ty()));
        idx
    }

    fn emit_sym_raw(&mut self, s: u32, a_idx: u32, ty_idx: u32) -> u32 {
        let eq_c = self.emit_tm_const_raw(V2_CONST_EQ, vec![ty_idx]);
        let r1 = self.push_op_raw(V2ProofOp::Refl { term: eq_c });
        let r2 = self.push_op_raw(V2ProofOp::MkComb { s1: r1, s2: s });
        let r3 = self.push_op_raw(V2ProofOp::Refl { term: a_idx });
        let r4 = self.push_op_raw(V2ProofOp::MkComb { s1: r2, s2: r3 });
        self.push_op_raw(V2ProofOp::EqMp { s_eq: r4, s_p: r3 })
    }

    /// O(1) pool-indexed `DISCH(a_idx, q_idx, s_q)` -> `(step, imp_idx)` with zero `HTerm` clones!
    fn emit_disch_raw(&mut self, a_idx: u32, q_idx: u32, s_q: u32) -> Result<(u32, u32), SketchError> {
        let ty_b = self.emit_ty_app_raw(holw_sdk::v2::V2_TY_BOOL, vec![]);
        let ty_bb = self.emit_ty_app_raw(V2_TY_FUN, vec![ty_b, ty_b]);
        let ty_bbb = self.emit_ty_app_raw(V2_TY_FUN, vec![ty_b, ty_bb]);
        let ty_bbb_b = self.emit_ty_app_raw(V2_TY_FUN, vec![ty_bbb, ty_b]);

        let bv0_b = self.emit_tm_bvar_raw(0, ty_b);
        let bv1_b = self.emit_tm_bvar_raw(1, ty_b);
        let bv0_bbb = self.emit_tm_bvar_raw(0, ty_bbb);

        let id_b = self.emit_tm_abs_raw(ty_b, bv0_b);
        let eq_bb = self.emit_tm_const_raw(V2_CONST_EQ, vec![ty_bb]);
        let eq_bb_id = self.emit_tm_app_raw(eq_bb, id_b);
        let t_idx = self.emit_tm_app_raw(eq_bb_id, id_b);

        let k1_inner = self.emit_tm_abs_raw(ty_b, bv1_b);
        let k1_idx = self.emit_tm_abs_raw(ty_b, k1_inner);
        let f_a = self.emit_tm_app_raw(bv0_bbb, a_idx);
        let f_a_q = self.emit_tm_app_raw(f_a, q_idx);
        let l_idx = self.emit_tm_abs_raw(ty_bbb, f_a_q);
        let f_t = self.emit_tm_app_raw(bv0_bbb, t_idx);
        let f_t_t = self.emit_tm_app_raw(f_t, t_idx);
        let r_idx = self.emit_tm_abs_raw(ty_bbb, f_t_t);
        let eq_bbb_b = self.emit_tm_const_raw(V2_CONST_EQ, vec![ty_bbb_b]);
        let eq_bbb_l = self.emit_tm_app_raw(eq_bbb_b, l_idx);
        let and_idx = self.emit_tm_app_raw(eq_bbb_l, r_idx);
        let eq_b = self.emit_tm_const_raw(V2_CONST_EQ, vec![ty_b]);
        let eq_b_and = self.emit_tm_app_raw(eq_b, and_idx);
        let imp_idx = self.emit_tm_app_raw(eq_b_and, a_idx);

        let u = self.ensure_refl_id_bool()?;

        // 1. s1 = AND_ELIM1(ASSUME(and(a, q)))
        let ass_and = self.push_op_raw(V2ProofOp::Assume { prop: and_idx });
        let const_a = self.emit_tm_abs_raw(ty_b, a_idx);
        let const_t = self.emit_tm_abs_raw(ty_b, t_idx);
        let g1 = self.push_op_raw(V2ProofOp::Refl { term: k1_idx });
        let g2 = self.push_op_raw(V2ProofOp::MkComb { s1: ass_and, s2: g1 });
        let g3 = self.push_op_raw(V2ProofOp::Beta { abs_t: l_idx, arg: k1_idx });
        let g4 = self.push_op_raw(V2ProofOp::Beta { abs_t: k1_idx, arg: a_idx });
        let g5 = self.push_op_raw(V2ProofOp::Refl { term: q_idx });
        let g6 = self.push_op_raw(V2ProofOp::MkComb { s1: g4, s2: g5 });
        let g7 = self.push_op_raw(V2ProofOp::Beta { abs_t: const_a, arg: q_idx });
        let g8 = self.push_op_raw(V2ProofOp::Trans { s1: g6, s2: g7 });
        let g9 = self.push_op_raw(V2ProofOp::Trans { s1: g3, s2: g8 });
        let g10 = self.push_op_raw(V2ProofOp::Beta { abs_t: r_idx, arg: k1_idx });
        let g11 = self.push_op_raw(V2ProofOp::Beta { abs_t: k1_idx, arg: t_idx });
        let g12 = self.push_op_raw(V2ProofOp::Refl { term: t_idx });
        let g13 = self.push_op_raw(V2ProofOp::MkComb { s1: g11, s2: g12 });
        let g14 = self.push_op_raw(V2ProofOp::Beta { abs_t: const_t, arg: t_idx });
        let g15 = self.push_op_raw(V2ProofOp::Trans { s1: g13, s2: g14 });
        let g16 = self.push_op_raw(V2ProofOp::Trans { s1: g10, s2: g15 });
        let app_l_k1 = self.emit_tm_app_raw(l_idx, k1_idx);
        let g17 = self.emit_sym_raw(g9, app_l_k1, ty_b);
        let g18 = self.push_op_raw(V2ProofOp::Trans { s1: g17, s2: g2 });
        let g19 = self.push_op_raw(V2ProofOp::Trans { s1: g18, s2: g16 });
        let sym_g19 = self.emit_sym_raw(g19, a_idx, ty_b);
        let s1 = self.push_op_raw(V2ProofOp::EqMp { s_eq: sym_g19, s_p: u });

        // 2. s2 = AND_INTRO(ASSUME(a), s_q)
        let ass_a = self.push_op_raw(V2ProofOp::Assume { prop: a_idx });
        let ep = self.push_op_raw(V2ProofOp::DeductAntisym { s1: ass_a, s2: u });
        let eq = self.push_op_raw(V2ProofOp::DeductAntisym { s1: s_q, s2: u });
        let fresh_id = self.alloc_fresh_fvar();
        let f_idx = self.emit_tm_fvar_raw(fresh_id, ty_bbb);
        let rf = self.push_op_raw(V2ProofOp::Refl { term: f_idx });
        let c1 = self.push_op_raw(V2ProofOp::MkComb { s1: rf, s2: ep });
        let c2 = self.push_op_raw(V2ProofOp::MkComb { s1: c1, s2: eq });
        let s2 = self.push_op_raw(V2ProofOp::Abs {
            fvar_id: fresh_id,
            ty: ty_bbb,
            step: c2,
        });

        // 3. DEDUCT_ANTISYM(s2, s1) -> imp(a, q)
        let res_step = self.push_op_raw(V2ProofOp::DeductAntisym { s1: s2, s2: s1 });
        Ok((res_step, imp_idx))
    }

    fn push_op(&mut self, op: V2ProofOp, concl: HTerm) -> u32 {
        let idx = self.n_op;
        self.n_op += 1;
        self.records.push(Hld2Record::V2(V2Record::Op(op)));
        self.step_concls.push(concl);
        idx
    }

    fn emit_refl_typed(&mut self, tm: &HTerm, ty: HType) -> Result<u32, SketchError> {
        let idx = self.emit_term(tm)?;
        Ok(self.push_op(
            V2ProofOp::Refl { term: idx },
            HTerm::eq_typed(ty, tm.clone(), tm.clone()),
        ))
    }

    fn emit_refl(&mut self, tm: &HTerm) -> Result<u32, SketchError> {
        let ty = self
            .ctx
            .env
            .infer_type(tm)
            .map_err(|e| SketchError::new("E_TYPE", e.to_string()))?;
        self.emit_refl_typed(tm, ty)
    }

    fn emit_sym(&mut self, s: u32) -> Result<u32, SketchError> {
        let concl = self
            .step_concls
            .get(s as usize)
            .cloned()
            .ok_or_else(|| SketchError::new("E_INTERNAL", "invalid step in SYM"))?;
        let (ty, a, b) = view_eq(&concl)
            .ok_or_else(|| SketchError::new("E_RULE", "SYM requires equality step"))?;
        let eq_c = self.emit_term(&HTerm::Const(V2_CONST_EQ, vec![ty.clone()]))?;
        let a_idx = self.emit_term(a)?;
        let eq_ty = HType::fun_ty(ty.clone(), HType::fun_ty(ty.clone(), HType::bool_ty()));
        let eq_c_tm = HTerm::Const(V2_CONST_EQ, vec![ty.clone()]);
        let r1 = self.push_op(
            V2ProofOp::Refl { term: eq_c },
            HTerm::eq_typed(eq_ty, eq_c_tm.clone(), eq_c_tm.clone()),
        );
        let r2 = self.push_op(
            V2ProofOp::MkComb { s1: r1, s2: s },
            HTerm::eq_typed(
                HType::fun_ty(ty.clone(), HType::bool_ty()),
                HTerm::app(eq_c_tm.clone(), a.clone()),
                HTerm::app(eq_c_tm, b.clone()),
            ),
        );
        let r3 = self.push_op(
            V2ProofOp::Refl { term: a_idx },
            HTerm::eq_typed(ty.clone(), a.clone(), a.clone()),
        );
        let r4 = self.push_op(
            V2ProofOp::MkComb { s1: r2, s2: r3 },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::eq_typed(ty.clone(), a.clone(), a.clone()),
                HTerm::eq_typed(ty.clone(), b.clone(), a.clone()),
            ),
        );
        Ok(self.push_op(
            V2ProofOp::EqMp { s_eq: r4, s_p: r3 },
            HTerm::eq_typed(ty.clone(), b.clone(), a.clone()),
        ))
    }

    fn ensure_refl_id_bool(&mut self) -> Result<u32, SketchError> {
        if let Some(u) = self.cached_refl_id_bool {
            return Ok(u);
        }
        let id = crate::holes::mk_identity_bool();
        let u = self.emit_refl(&id)?;
        self.cached_refl_id_bool = Some(u);
        Ok(u)
    }

    fn emit_eqt_elim(&mut self, s: u32, q: &HTerm) -> Result<u32, SketchError> {
        let t = self.emit_sym(s)?;
        let u = self.ensure_refl_id_bool()?;
        Ok(self.push_op(V2ProofOp::EqMp { s_eq: t, s_p: u }, q.clone()))
    }

    fn ensure_and_elim2_constants(&mut self) -> Result<(u32, u32), SketchError> {
        if let Some(pair) = self.cached_and_elim2_g1_g16 {
            return Ok(pair);
        }
        let bbb = crate::holes::ty_bbb();
        let k = crate::holes::mk_k2_bool();
        let id = crate::holes::mk_identity_bool();
        let t = mk_true();
        let r_abs = HTerm::abs(
            bbb.clone(),
            HTerm::app(HTerm::app(HTerm::BVar(0, bbb.clone()), t.clone()), t.clone()),
        );
        let k_idx = self.emit_term(&k)?;
        let id_idx = self.emit_term(&id)?;
        let t_idx = self.emit_term(&t)?;
        let r_idx = self.emit_term(&r_abs)?;

        let g1 = self.emit_refl(&k)?;
        let g10 = self.push_op(
            V2ProofOp::Beta {
                abs_t: r_idx,
                arg: k_idx,
            },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(r_abs.clone(), k.clone()),
                HTerm::app(HTerm::app(k.clone(), t.clone()), t.clone()),
            ),
        );
        let g11 = self.push_op(
            V2ProofOp::Beta {
                abs_t: k_idx,
                arg: t_idx,
            },
            HTerm::eq_typed(
                HType::fun_ty(HType::bool_ty(), HType::bool_ty()),
                HTerm::app(k.clone(), t.clone()),
                id.clone(),
            ),
        );
        let g12 = self.emit_refl_typed(&t, HType::bool_ty())?;
        let g13 = self.push_op(
            V2ProofOp::MkComb { s1: g11, s2: g12 },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(HTerm::app(k.clone(), t.clone()), t.clone()),
                HTerm::app(id.clone(), t.clone()),
            ),
        );
        let g14 = self.push_op(
            V2ProofOp::Beta {
                abs_t: id_idx,
                arg: t_idx,
            },
            HTerm::eq_typed(HType::bool_ty(), HTerm::app(id, t.clone()), t.clone()),
        );
        let g15 = self.push_op(
            V2ProofOp::Trans { s1: g13, s2: g14 },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(HTerm::app(k.clone(), t.clone()), t.clone()),
                t.clone(),
            ),
        );
        let g16 = self.push_op(
            V2ProofOp::Trans { s1: g10, s2: g15 },
            HTerm::eq_typed(HType::bool_ty(), HTerm::app(r_abs, k), t),
        );
        self.cached_and_elim2_g1_g16 = Some((g1, g16));
        Ok((g1, g16))
    }

    fn emit_and_elim2(&mut self, s: u32, p: &HTerm, q: &HTerm) -> Result<u32, SketchError> {
        let (g1, g16) = self.ensure_and_elim2_constants()?;
        let bbb = crate::holes::ty_bbb();
        let k = crate::holes::mk_k2_bool();
        let id = crate::holes::mk_identity_bool();
        let t = mk_true();
        let l_abs = HTerm::abs(
            bbb.clone(),
            HTerm::app(HTerm::app(HTerm::BVar(0, bbb.clone()), p.clone()), q.clone()),
        );
        let r_abs = HTerm::abs(
            bbb.clone(),
            HTerm::app(HTerm::app(HTerm::BVar(0, bbb.clone()), t.clone()), t.clone()),
        );
        let k_idx = self.emit_term(&k)?;
        let id_idx = self.emit_term(&id)?;
        let l_idx = self.emit_term(&l_abs)?;
        let p_idx = self.emit_term(p)?;
        let q_idx = self.emit_term(q)?;

        let g2 = self.push_op(
            V2ProofOp::MkComb { s1: s, s2: g1 },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(l_abs.clone(), k.clone()),
                HTerm::app(r_abs.clone(), k.clone()),
            ),
        );
        let g3 = self.push_op(
            V2ProofOp::Beta {
                abs_t: l_idx,
                arg: k_idx,
            },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(l_abs.clone(), k.clone()),
                HTerm::app(HTerm::app(k.clone(), p.clone()), q.clone()),
            ),
        );
        let g4 = self.push_op(
            V2ProofOp::Beta {
                abs_t: k_idx,
                arg: p_idx,
            },
            HTerm::eq_typed(
                HType::fun_ty(HType::bool_ty(), HType::bool_ty()),
                HTerm::app(k.clone(), p.clone()),
                id.clone(),
            ),
        );
        let g5 = self.emit_refl_typed(q, HType::bool_ty())?;
        let g6 = self.push_op(
            V2ProofOp::MkComb { s1: g4, s2: g5 },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(HTerm::app(k.clone(), p.clone()), q.clone()),
                HTerm::app(id.clone(), q.clone()),
            ),
        );
        let g7 = self.push_op(
            V2ProofOp::Beta {
                abs_t: id_idx,
                arg: q_idx,
            },
            HTerm::eq_typed(HType::bool_ty(), HTerm::app(id, q.clone()), q.clone()),
        );
        let g8 = self.push_op(
            V2ProofOp::Trans { s1: g6, s2: g7 },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(HTerm::app(k.clone(), p.clone()), q.clone()),
                q.clone(),
            ),
        );
        let g9 = self.push_op(
            V2ProofOp::Trans { s1: g3, s2: g8 },
            HTerm::eq_typed(HType::bool_ty(), HTerm::app(l_abs.clone(), k.clone()), q.clone()),
        );
        let g17 = self.emit_sym(g9)?;
        let g18 = self.push_op(
            V2ProofOp::Trans { s1: g17, s2: g2 },
            HTerm::eq_typed(HType::bool_ty(), q.clone(), HTerm::app(r_abs, k)),
        );
        let g19 = self.push_op(
            V2ProofOp::Trans { s1: g18, s2: g16 },
            HTerm::eq_typed(HType::bool_ty(), q.clone(), t),
        );
        self.emit_eqt_elim(g19, q)
    }

    fn emit_mp_steps(&mut self, s_imp: u32, s_ant: u32) -> Result<u32, SketchError> {
        let imp_concl = self
            .step_concls
            .get(s_imp as usize)
            .cloned()
            .ok_or_else(|| SketchError::new("E_INTERNAL", "invalid imp step in MP"))?;
        let (p, q) = view_imp(&imp_concl)
            .ok_or_else(|| SketchError::new("E_RULE", "MP first operand is not an implication"))?;
        let ant_concl = self
            .step_concls
            .get(s_ant as usize)
            .cloned()
            .ok_or_else(|| SketchError::new("E_INTERNAL", "invalid ant step in MP"))?;
        if ant_concl != *p {
            return Err(SketchError::new("E_RULE", "MP antecedent does not match implication"));
        }
        let sym_s = self.emit_sym(s_imp)?;
        let and_pq = crate::holes::mk_and(p.clone(), q.clone());
        let e = self.push_op(
            V2ProofOp::EqMp {
                s_eq: sym_s,
                s_p: s_ant,
            },
            and_pq,
        );
        self.emit_and_elim2(e, p, q)
    }

    /// Instantiate a universally quantified step `s: Γ ⊢ ∀x:τ. body` at `arg: τ`.
    fn emit_spec(&mut self, s: u32, arg: &HTerm) -> Result<u32, SketchError> {
        let concl = self
            .step_concls
            .get(s as usize)
            .cloned()
            .ok_or_else(|| SketchError::new("E_INTERNAL", "invalid step in SPEC"))?;
        let (dom, body) = view_forall(&concl)
            .ok_or_else(|| SketchError::new("E_RULE", "SPEC requires universal quantifier"))?;
        let abs_body = HTerm::abs(dom.clone(), body.clone());
        let abs_t = HTerm::abs(dom.clone(), mk_true());
        let abs_b_idx = self.emit_term(&abs_body)?;
        let abs_t_idx = self.emit_term(&abs_t)?;
        let arg_idx = self.emit_term(arg)?;

        let r_arg = self.emit_refl(arg)?;
        let c = self.push_op(
            V2ProofOp::MkComb { s1: s, s2: r_arg },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(abs_body.clone(), arg.clone()),
                HTerm::app(abs_t.clone(), arg.clone()),
            ),
        );
        let reduced = inst_bvar(body, 0, arg);
        let b1 = self.push_op(
            V2ProofOp::Beta {
                abs_t: abs_b_idx,
                arg: arg_idx,
            },
            HTerm::eq_typed(
                HType::bool_ty(),
                HTerm::app(abs_body, arg.clone()),
                reduced.clone(),
            ),
        );
        let b2 = self.push_op(
            V2ProofOp::Beta {
                abs_t: abs_t_idx,
                arg: arg_idx,
            },
            HTerm::eq_typed(HType::bool_ty(), HTerm::app(abs_t, arg.clone()), mk_true()),
        );
        let sym_b1 = self.emit_sym(b1)?;
        let t1 = self.push_op(
            V2ProofOp::Trans { s1: sym_b1, s2: c },
            HTerm::eq_typed(
                HType::bool_ty(),
                reduced.clone(),
                HTerm::app(HTerm::abs(dom.clone(), mk_true()), arg.clone()),
            ),
        );
        let t2 = self.push_op(
            V2ProofOp::Trans { s1: t1, s2: b2 },
            HTerm::eq_typed(HType::bool_ty(), reduced.clone(), mk_true()),
        );
        self.emit_eqt_elim(t2, &reduced)
    }

    fn emit_inst_step(
        &mut self,
        mut step: u32,
        inst_type: &[(u16, HType)],
        inst_term: &[(u32, HType, HTerm)],
    ) -> Result<u32, SketchError> {
        if !inst_type.is_empty() {
            let mut map = BTreeMap::new();
            let mut subst = Vec::with_capacity(inst_type.len());
            for (v, ty) in inst_type {
                let ty_idx = self.emit_type(ty)?;
                subst.push((*v, ty_idx));
                map.insert(*v, ty.clone());
            }
            let cur = self
                .step_concls
                .get(step as usize)
                .cloned()
                .ok_or_else(|| SketchError::new("E_INTERNAL", "missing step"))?;
            let next_c = subst_type_in_term(&cur, &map);
            step = self.push_op(V2ProofOp::InstType { subst, step }, next_c);
        }
        if !inst_term.is_empty() {
            // Separate FVars that actually appear in `cur` vs any outer `∀` binders.
            let mut cur = self
                .step_concls
                .get(step as usize)
                .cloned()
                .ok_or_else(|| SketchError::new("E_INTERNAL", "missing step"))?;
            let mut fvar_subst = Vec::new();
            let mut fvar_map: BTreeMap<FVarKey, HTerm> = BTreeMap::new();
            let mut forall_args = Vec::new();
            for (id, ty, tm) in inst_term {
                if has_fvar(&cur, *id, ty) {
                    let ty_idx = self.emit_type(ty)?;
                    let tm_idx = self.emit_term(tm)?;
                    fvar_subst.push((*id, ty_idx, tm_idx));
                    fvar_map.insert(FVarKey::new(*id, ty), tm.clone());
                } else {
                    forall_args.push(tm.clone());
                }
            }
            if !fvar_subst.is_empty() {
                cur = subst_fvars_in_term(&cur, &fvar_map);
                step = self.push_op(
                    V2ProofOp::InstTerm {
                        subst: fvar_subst,
                        step,
                    },
                    cur,
                );
            }
            for arg in &forall_args {
                if view_forall(
                    self.step_concls
                        .get(step as usize)
                        .ok_or_else(|| SketchError::new("E_INTERNAL", "missing step"))?,
                )
                .is_some()
                {
                    step = self.emit_spec(step, arg)?;
                }
            }
        }
        Ok(step)
    }

    fn lower_just(
        &mut self,
        just: &SketchJust,
        expected: Option<&HTerm>,
        step_idx: u32,
    ) -> Result<u32, SketchError> {
        match just {
            SketchJust::Refl => {
                let target = expected.ok_or_else(|| {
                    SketchError::at_step("E_JUST", step_idx, "refl requires an expected equality")
                })?;
                let (_, l, r) = view_eq(target).ok_or_else(|| {
                    SketchError::at_step("E_JUST", step_idx, "refl goal is not an equality")
                })?;
                if l != r {
                    return Err(SketchError::at_step(
                        "E_JUST",
                        step_idx,
                        "refl LHS and RHS are not identical",
                    ));
                }
                self.emit_refl(l)
            }
            SketchJust::Beta => {
                let target = expected.ok_or_else(|| {
                    SketchError::at_step("E_JUST", step_idx, "beta requires an expected equality")
                })?;
                let (_, l, r) = view_eq(target).ok_or_else(|| {
                    SketchError::at_step("E_JUST", step_idx, "beta goal is not an equality")
                })?;
                if let HTerm::App(f, arg) = l {
                    if let HTerm::Abs(_, body) = f.as_ref() {
                        if inst_bvar(body, 0, arg) == *r {
                            let abs_t = self.emit_term(f)?;
                            let arg_i = self.emit_term(arg)?;
                            return Ok(self.push_op(
                                V2ProofOp::Beta { abs_t, arg: arg_i },
                                target.clone(),
                            ));
                        }
                    }
                }
                if let HTerm::App(f, arg) = r {
                    if let HTerm::Abs(_, body) = f.as_ref() {
                        if inst_bvar(body, 0, arg) == *l {
                            let abs_t = self.emit_term(f)?;
                            let arg_i = self.emit_term(arg)?;
                            let eq_ty = self
                                .ctx
                                .env
                                .infer_type(l)
                                .map_err(|e| SketchError::at_step("E_TYPE", step_idx, e.to_string()))?;
                            let fwd = self.push_op(
                                V2ProofOp::Beta { abs_t, arg: arg_i },
                                HTerm::eq_typed(eq_ty, r.clone(), l.clone()),
                            );
                            return self.emit_sym(fwd);
                        }
                    }
                }
                Err(SketchError::at_step(
                    "E_JUST",
                    step_idx,
                    "terms are not single-step beta-convertible",
                ))
            }
            SketchJust::Hyp(name) => {
                let &(s_idx, _) = self.locals.get(name).ok_or_else(|| {
                    SketchError::at_step(
                        "E_UNKNOWN_HYP",
                        step_idx,
                        format!("unknown hypothesis `{name}`"),
                    )
                })?;
                Ok(s_idx)
            }
            SketchJust::Sym(inner) => {
                let rev_expected = expected.and_then(|e| {
                    view_eq(e).map(|(ty, a, b)| HTerm::eq_typed(ty.clone(), b.clone(), a.clone()))
                });
                let s = self.lower_just(inner, rev_expected.as_ref(), step_idx)?;
                self.emit_sym(s)
            }
            SketchJust::Ref {
                thm,
                inst_type,
                inst_term,
            } => {
                let digest = Digest128::from_hex(thm).map_err(|e| {
                    SketchError::at_step("E_BAD_DIGEST", step_idx, e.to_string())
                })?;
                let thm_concl = self.ctx.env.thms.get(&digest.0).cloned().ok_or_else(|| {
                    SketchError::at_step(
                        "E_UNKNOWN_THM",
                        step_idx,
                        format!("theorem {thm} not found in SketchCtx"),
                    )
                })?;
                let base_step = self.push_op(V2ProofOp::RefThm { digest }, thm_concl.clone());

                if inst_type.is_empty() && inst_term.is_empty() {
                    if let Some(target) = expected {
                        if thm_concl == *target {
                            return Ok(base_step);
                        }
                        if let Some((ty_s, tm_s)) =
                            local_one_way_match(&thm_concl, target, &self.ctx.env)
                        {
                            return self.emit_inst_step(base_step, &ty_s, &tm_s);
                        }
                        // Also try reversed equality if target is Eq(ty, a, b).
                        if let Some((ty, a, b)) = view_eq(target) {
                            let rev = HTerm::eq_typed(ty.clone(), b.clone(), a.clone());
                            if let Some((ty_s, tm_s)) =
                                local_one_way_match(&thm_concl, &rev, &self.ctx.env)
                            {
                                let inst = self.emit_inst_step(base_step, &ty_s, &tm_s)?;
                                return self.emit_sym(inst);
                            }
                        }
                        // Also try stripping outer forall binders via SPEC!
                        let mut stripped = thm_concl.clone();
                        let mut binder_fvars = Vec::new();
                        let mut next_id = max_fvar_id(&stripped).saturating_add(1);
                        while let Some((dom, body)) = view_forall(&stripped) {
                            let fv = HTerm::FVar(next_id, dom.clone());
                            binder_fvars.push((next_id, dom.clone()));
                            next_id = next_id.saturating_add(1);
                            stripped = inst_bvar(body, 0, &fv);
                        }
                        if !binder_fvars.is_empty() {
                            if let Some((ty_s, tm_s)) =
                                local_one_way_match(&stripped, target, &self.ctx.env)
                            {
                                let mut s = self.emit_inst_step(base_step, &ty_s, &[])?;
                                let ty_map: BTreeMap<u16, HType> = ty_s.into_iter().collect();
                                let tm_map: BTreeMap<FVarKey, HTerm> = tm_s
                                    .into_iter()
                                    .map(|(id, ty, tm)| (FVarKey::new(id, &ty), tm))
                                    .collect();
                                for (bid, bty) in binder_fvars {
                                    let bty_s = subst_type_in_type(&bty, &ty_map);
                                    if let Some(arg) = tm_map.get(&FVarKey::new(bid, &bty_s)) {
                                        s = self.emit_spec(s, arg)?;
                                    }
                                }
                                return Ok(s);
                            }
                        }
                    }
                    return Ok(base_step);
                }

                self.emit_inst_step(base_step, inst_type, inst_term)
            }
            SketchJust::Unfold { const_ext } => {
                let def_digest = if let Some(&d) = self.ctx.const_defs.get(const_ext) {
                    Digest128(d)
                } else {
                    // Fallback: scan ctx.env.thms for definitional theorem `Const(const_ext, ...) = rhs`.
                    let found = self.ctx.env.thms.iter().find_map(|(d, concl)| {
                        let (_, lhs, _) = view_eq(concl)?;
                        if let HTerm::Const(ext, _) = lhs {
                            if ext == const_ext {
                                return Some(Digest128(*d));
                            }
                        }
                        None
                    });
                    found.ok_or_else(|| {
                        SketchError::at_step(
                            "E_UNKNOWN_DEF",
                            step_idx,
                            format!("no definitional theorem registered for const 0x{const_ext:08x}"),
                        )
                    })?
                };
                let thm_concl = self.ctx.env.thms.get(&def_digest.0).cloned().ok_or_else(|| {
                    SketchError::at_step(
                        "E_UNKNOWN_THM",
                        step_idx,
                        format!("definitional theorem missing for const 0x{const_ext:08x}"),
                    )
                })?;
                let base_step =
                    self.push_op(V2ProofOp::RefThm { digest: def_digest }, thm_concl.clone());
                if let Some(target) = expected {
                    if let Some((ty_s, _)) = local_one_way_match(&thm_concl, target, &self.ctx.env)
                    {
                        return self.emit_inst_step(base_step, &ty_s, &[]);
                    }
                    if let Some((ty, a, b)) = view_eq(target) {
                        let rev = HTerm::eq_typed(ty.clone(), b.clone(), a.clone());
                        if let Some((ty_s, _)) =
                            local_one_way_match(&thm_concl, &rev, &self.ctx.env)
                        {
                            let inst = self.emit_inst_step(base_step, &ty_s, &[])?;
                            return self.emit_sym(inst);
                        }
                    }
                }
                Ok(base_step)
            }
            SketchJust::Cong { fun, arg } => {
                let (exp_fun, exp_arg, res_ty) = if let Some(target) = expected {
                    let (rty, l, r) = view_eq(target).ok_or_else(|| {
                        SketchError::at_step("E_JUST", step_idx, "cong goal is not an equality")
                    })?;
                    let (HTerm::App(lf, la), HTerm::App(rf, ra)) = (l, r) else {
                        return Err(SketchError::at_step(
                            "E_JUST",
                            step_idx,
                            "cong requires App on both sides",
                        ));
                    };
                    let fty = self
                        .ctx
                        .env
                        .infer_type(lf)
                        .map_err(|e| SketchError::at_step("E_TYPE", step_idx, e.to_string()))?;
                    let aty = self
                        .ctx
                        .env
                        .infer_type(la)
                        .map_err(|e| SketchError::at_step("E_TYPE", step_idx, e.to_string()))?;
                    (
                        Some(HTerm::eq_typed(fty, lf.as_ref().clone(), rf.as_ref().clone())),
                        Some(HTerm::eq_typed(aty, la.as_ref().clone(), ra.as_ref().clone())),
                        Some(rty.clone()),
                    )
                } else {
                    (None, None, None)
                };
                let s_fun = self.lower_just(fun, exp_fun.as_ref(), step_idx)?;
                let s_arg = self.lower_just(arg, exp_arg.as_ref(), step_idx)?;
                let cf = self
                    .step_concls
                    .get(s_fun as usize)
                    .cloned()
                    .ok_or_else(|| SketchError::new("E_INTERNAL", "missing fun step"))?;
                let ca = self
                    .step_concls
                    .get(s_arg as usize)
                    .cloned()
                    .ok_or_else(|| SketchError::new("E_INTERNAL", "missing arg step"))?;
                let (fty, lf, rf) = view_eq(&cf)
                    .ok_or_else(|| SketchError::at_step("E_RULE", step_idx, "cong fun not Eq"))?;
                let (_, la, ra) = view_eq(&ca)
                    .ok_or_else(|| SketchError::at_step("E_RULE", step_idx, "cong arg not Eq"))?;
                let out_ty = match res_ty {
                    Some(t) => t,
                    None => match fty {
                        HType::App(V2_TY_FUN, args) if args.len() == 2 => args[1].clone(),
                        _ => {
                            return Err(SketchError::at_step(
                                "E_TYPE",
                                step_idx,
                                "cong fun is not function type",
                            ));
                        }
                    },
                };
                Ok(self.push_op(
                    V2ProofOp::MkComb {
                        s1: s_fun,
                        s2: s_arg,
                    },
                    HTerm::eq_typed(
                        out_ty,
                        HTerm::app(lf.clone(), la.clone()),
                        HTerm::app(rf.clone(), ra.clone()),
                    ),
                ))
            }
            SketchJust::Rewrite { path, rtl, eq } => {
                let target = expected.ok_or_else(|| {
                    SketchError::at_step(
                        "E_JUST",
                        step_idx,
                        "rewrite requires an expected equality goal",
                    )
                })?;
                let (_, src, dst) = view_eq(target).ok_or_else(|| {
                    SketchError::at_step("E_JUST", step_idx, "rewrite goal is not an equality")
                })?;
                self.lower_rewrite_along(src, dst, path, *rtl, eq, step_idx)
            }
            SketchJust::Mp { imp, ant } => {
                let s_ant = self.lower_just(ant, None, step_idx)?;
                let ant_concl = self
                    .step_concls
                    .get(s_ant as usize)
                    .cloned()
                    .ok_or_else(|| SketchError::new("E_INTERNAL", "missing ant step"))?;
                let exp_imp = expected.map(|g| crate::holes::mk_imp(ant_concl, g.clone()));
                let s_imp = self.lower_just(imp, exp_imp.as_ref(), step_idx)?;
                self.emit_mp_steps(s_imp, s_ant)
            }
            SketchJust::AutoMatch => {
                let oracle = self.oracle.ok_or_else(|| {
                    SketchError::at_step(
                        "E_NO_ORACLE",
                        step_idx,
                        "AutoMatch requires a LemmaOracle (pass --catalog / oracle)",
                    )
                })?;
                let target = expected.ok_or_else(|| {
                    SketchError::at_step("E_JUST", step_idx, "auto requires an expected goal")
                })?;
                let hits = oracle.lookup(target, 16);
                for hit in hits {
                    let digest = Digest128(hit.thm);
                    let Some(thm_concl) = self.ctx.env.thms.get(&hit.thm).cloned() else {
                        continue;
                    };
                    match hit.kind {
                        MatchKind::Exact | MatchKind::Instance => {
                            let base = self.push_op(V2ProofOp::RefThm { digest }, thm_concl);
                            let s = self.emit_inst_step(base, &hit.inst_type, &hit.inst_term)?;
                            if self.step_concls.get(s as usize) == Some(target) {
                                return Ok(s);
                            }
                        }
                        MatchKind::Rewrite { rtl } => {
                            let base = self.push_op(V2ProofOp::RefThm { digest }, thm_concl);
                            let mut s =
                                self.emit_inst_step(base, &hit.inst_type, &hit.inst_term)?;
                            if rtl {
                                s = self.emit_sym(s)?;
                            }
                            if self.step_concls.get(s as usize) == Some(target) {
                                return Ok(s);
                            }
                        }
                        MatchKind::Backchain => {
                            let mut ant_steps = Vec::with_capacity(hit.subgoals.len());
                            let mut all_found = true;
                            for sg in &hit.subgoals {
                                if let Some((_, &(ls, _))) =
                                    self.locals.iter().find(|(_, (_, c))| c == sg)
                                {
                                    ant_steps.push(ls);
                                } else {
                                    all_found = false;
                                    break;
                                }
                            }
                            if all_found {
                                let base = self.push_op(V2ProofOp::RefThm { digest }, thm_concl);
                                let mut s =
                                    self.emit_inst_step(base, &hit.inst_type, &hit.inst_term)?;
                                for a in ant_steps {
                                    s = self.emit_mp_steps(s, a)?;
                                }
                                if self.step_concls.get(s as usize) == Some(target) {
                                    return Ok(s);
                                }
                            }
                        }
                    }
                }
                Err(SketchError::at_step(
                    "E_AUTO_NO_MATCH",
                    step_idx,
                    "oracle found no closing theorem for goal",
                ))
            }
        }
    }

    fn lower_rewrite_along(
        &mut self,
        src: &HTerm,
        dst: &HTerm,
        path: &[u8],
        rtl: bool,
        eq_just: &SketchJust,
        step_idx: u32,
    ) -> Result<u32, SketchError> {
        if path.is_empty() {
            let eq_ty = self
                .ctx
                .env
                .infer_type(src)
                .map_err(|e| SketchError::at_step("E_TYPE", step_idx, e.to_string()))?;
            let sub_expected = if rtl {
                HTerm::eq_typed(eq_ty, dst.clone(), src.clone())
            } else {
                HTerm::eq_typed(eq_ty, src.clone(), dst.clone())
            };
            let s = self.lower_just(eq_just, Some(&sub_expected), step_idx)?;
            if rtl {
                return self.emit_sym(s);
            }
            return Ok(s);
        }
        let head = path[0];
        let rest = &path[1..];
        match head {
            0 => {
                let (HTerm::App(sf, sa), HTerm::App(df, da)) = (src, dst) else {
                    return Err(SketchError::at_step(
                        "E_REWRITE_PATH",
                        step_idx,
                        "path 0 requires App",
                    ));
                };
                if sa != da {
                    return Err(SketchError::at_step(
                        "E_REWRITE_PATH",
                        step_idx,
                        "path 0 args differ",
                    ));
                }
                let s_f = self.lower_rewrite_along(sf, df, rest, rtl, eq_just, step_idx)?;
                let s_a = self.emit_refl(sa)?;
                let out_ty = self
                    .ctx
                    .env
                    .infer_type(src)
                    .map_err(|e| SketchError::at_step("E_TYPE", step_idx, e.to_string()))?;
                Ok(self.push_op(
                    V2ProofOp::MkComb { s1: s_f, s2: s_a },
                    HTerm::eq_typed(out_ty, src.clone(), dst.clone()),
                ))
            }
            1 => {
                let (HTerm::App(sf, sa), HTerm::App(df, da)) = (src, dst) else {
                    return Err(SketchError::at_step(
                        "E_REWRITE_PATH",
                        step_idx,
                        "path 1 requires App",
                    ));
                };
                if sf != df {
                    return Err(SketchError::at_step(
                        "E_REWRITE_PATH",
                        step_idx,
                        "path 1 fns differ",
                    ));
                }
                let s_f = self.emit_refl(sf)?;
                let s_a = self.lower_rewrite_along(sa, da, rest, rtl, eq_just, step_idx)?;
                let out_ty = self
                    .ctx
                    .env
                    .infer_type(src)
                    .map_err(|e| SketchError::at_step("E_TYPE", step_idx, e.to_string()))?;
                Ok(self.push_op(
                    V2ProofOp::MkComb { s1: s_f, s2: s_a },
                    HTerm::eq_typed(out_ty, src.clone(), dst.clone()),
                ))
            }
            2 => {
                let (HTerm::Abs(sd, sb), HTerm::Abs(dd, db)) = (src, dst) else {
                    return Err(SketchError::at_step(
                        "E_REWRITE_PATH",
                        step_idx,
                        "path 2 requires Abs",
                    ));
                };
                if sd != dd {
                    return Err(SketchError::at_step(
                        "E_REWRITE_PATH",
                        step_idx,
                        "path 2 Abs domain types differ",
                    ));
                }
                let fresh_id = self.alloc_fresh_fvar();
                let fv = HTerm::FVar(fresh_id, sd.clone());
                let sb_open = inst_bvar(sb, 0, &fv);
                let db_open = inst_bvar(db, 0, &fv);
                let s_body =
                    self.lower_rewrite_along(&sb_open, &db_open, rest, rtl, eq_just, step_idx)?;
                let dom_idx = self.emit_type(sd)?;
                let out_ty = self
                    .ctx
                    .env
                    .infer_type(src)
                    .map_err(|e| SketchError::at_step("E_TYPE", step_idx, e.to_string()))?;
                Ok(self.push_op(
                    V2ProofOp::Abs {
                        fvar_id: fresh_id,
                        ty: dom_idx,
                        step: s_body,
                    },
                    HTerm::eq_typed(out_ty, src.clone(), dst.clone()),
                ))
            }
            other => Err(SketchError::at_step(
                "E_REWRITE_PATH",
                step_idx,
                format!("invalid rewrite path byte {other}"),
            )),
        }
    }

    fn lower_step(&mut self, step: &SketchStep, goal: &HTerm) -> Result<u32, SketchError> {
        match step {
            SketchStep::Exact(just) => {
                let idx = self.steps_compiled;
                self.steps_compiled += 1;
                let s = self.lower_just(just, Some(goal), idx)?;
                let actual = self
                    .step_concls
                    .get(s as usize)
                    .cloned()
                    .ok_or_else(|| SketchError::new("E_INTERNAL", "missing step"))?;
                if actual != *goal {
                    return Err(SketchError::at_step(
                        "E_GOAL_MISMATCH",
                        idx,
                        "exact step conclusion does not match goal",
                    ));
                }
                Ok(s)
            }
            SketchStep::Have {
                name,
                claim,
                by,
                next,
            } => {
                let idx = self.steps_compiled;
                self.steps_compiled += 1;
                let s = self.lower_just(by, Some(claim), idx)?;
                let actual = self
                    .step_concls
                    .get(s as usize)
                    .cloned()
                    .ok_or_else(|| SketchError::new("E_INTERNAL", "missing have step"))?;
                if actual != *claim {
                    return Err(SketchError::at_step(
                        "E_GOAL_MISMATCH",
                        idx,
                        format!("have `{name}` justification did not prove declared claim"),
                    ));
                }
                self.locals.insert(name.clone(), (s, claim.clone()));
                self.lower_step(next, goal)
            }
            SketchStep::Hole { hole_id, label } => {
                let idx = self.steps_compiled;
                self.steps_compiled += 1;
                let expected_id = self.hole_count;
                if *hole_id != expected_id {
                    return Err(SketchError::at_step(
                        "E_HOLE_ID",
                        idx,
                        format!("hole_id {hole_id} must be dense (expected {expected_id})"),
                    ));
                }
                let ass_terms: Vec<HTerm> =
                    self.assumptions.iter().map(|(_, t)| t.clone()).collect();
                let mut hyp_idxs = Vec::with_capacity(ass_terms.len());
                for a_tm in &ass_terms {
                    hyp_idxs.push(self.emit_term(a_tm)?);
                }
                let concl_idx = self.emit_term(goal)?;
                let step_num = self.n_op;
                self.n_op += 1;
                self.hole_count += 1;
                self.records.push(Hld2Record::Hole {
                    hole_id: *hole_id,
                    hyps: hyp_idxs,
                    concl: concl_idx,
                    label: label.clone(),
                });
                self.step_concls.push(goal.clone());
                Ok(step_num)
            }
            SketchStep::Calc { start, steps } => {
                if steps.is_empty() {
                    return Err(SketchError::new("E_SYNTAX", "calc has zero steps"));
                }
                let eq_ty = self
                    .ctx
                    .env
                    .infer_type(start)
                    .map_err(|e| SketchError::new("E_TYPE", e.to_string()))?;
                let mut cur_lhs = start.clone();
                let mut acc_step: Option<u32> = None;

                for (next_rhs, just) in steps {
                    let s_idx = self.steps_compiled;
                    self.steps_compiled += 1;
                    let step_goal =
                        HTerm::eq_typed(eq_ty.clone(), cur_lhs.clone(), next_rhs.clone());
                    let mut s = match self.lower_just(just, Some(&step_goal), s_idx) {
                        Ok(s) => s,
                        Err(err) => {
                            // Auto-insert BETA if steps are single-step beta-convertible.
                            if let Ok(beta_s) =
                                self.lower_just(&SketchJust::Beta, Some(&step_goal), s_idx)
                            {
                                beta_s
                            } else {
                                return Err(err);
                            }
                        }
                    };
                    let produced = self
                        .step_concls
                        .get(s as usize)
                        .cloned()
                        .ok_or_else(|| SketchError::new("E_INTERNAL", "missing calc step"))?;
                    // Auto-insert SYM if justification proved the reversed equality.
                    if produced != step_goal {
                        if let Some((pty, pl, pr)) = view_eq(&produced) {
                            if *pty == eq_ty && *pl == *next_rhs && *pr == cur_lhs {
                                s = self.emit_sym(s)?;
                            } else {
                                return Err(SketchError::at_step(
                                    "E_CALC_MISMATCH",
                                    s_idx,
                                    "calc step did not prove expected equality",
                                ));
                            }
                        } else {
                            return Err(SketchError::at_step(
                                "E_CALC_MISMATCH",
                                s_idx,
                                "calc step is not an equality",
                            ));
                        }
                    }
                    acc_step = Some(match acc_step {
                        None => s,
                        Some(prev) => self.push_op(
                            V2ProofOp::Trans { s1: prev, s2: s },
                            HTerm::eq_typed(eq_ty.clone(), start.clone(), next_rhs.clone()),
                        ),
                    });
                    cur_lhs = next_rhs.clone();
                }

                let final_s = acc_step
                    .ok_or_else(|| SketchError::new("E_SYNTAX", "calc produced no steps"))?;
                let final_concl = self
                    .step_concls
                    .get(final_s as usize)
                    .cloned()
                    .ok_or_else(|| SketchError::new("E_INTERNAL", "missing final calc step"))?;
                if final_concl != *goal {
                    return Err(SketchError::new(
                        "E_GOAL_MISMATCH",
                        "calc conclusion does not match sketch goal",
                    ));
                }
                Ok(final_s)
            }
        }
    }
}

pub fn compile_sketch(
    sketch: &ProofSketch,
    ctx: &SketchCtx,
    oracle: Option<&dyn LemmaOracle>,
) -> Result<SketchOutput, SketchError> {
    if sketch.schema_version != SKETCH_SCHEMA_VERSION {
        return Err(SketchError::new(
            "E_SCHEMA_VERSION",
            format!("unsupported sketch schema_version {}", sketch.schema_version),
        ));
    }
    let mut max_fv = max_fvar_id(&sketch.goal);
    for (_, a) in &sketch.assumptions {
        if !is_closed(a) {
            return Err(SketchError::new("E_RULE", "assumption must be closed"));
        }
        max_fv = max_fv.max(max_fvar_id(a));
    }
    if !is_closed(&sketch.goal) {
        return Err(SketchError::new("E_RULE", "goal must be closed"));
    }

    let mut comp = Compiler::new(ctx, oracle, max_fv.saturating_add(100));
    comp.assumptions = sketch.assumptions.clone();

    // Emit ASSUME for each assumption in declared order.
    let mut ass_idxs = Vec::with_capacity(sketch.assumptions.len());
    for (name, a_tm) in &sketch.assumptions {
        let a_idx = comp.emit_term(a_tm)?;
        let s = comp.push_op(V2ProofOp::Assume { prop: a_idx }, a_tm.clone());
        comp.locals.insert(name.clone(), (s, a_tm.clone()));
        ass_idxs.push(a_idx);
    }

    let mut cur_step = comp.lower_step(&sketch.body, &sketch.goal)?;

    // Discharge assumptions in reverse declared order via O(1) pool-indexed DISCH gadget
    // so the final conclusion is `imp(a_1, ... imp(a_n, goal))` with empty hyps.
    if !ass_idxs.is_empty() {
        let mut cur_concl_idx = comp.emit_term(&sketch.goal)?;
        for &a_idx in ass_idxs.iter().rev() {
            let (next_step, next_idx) = comp.emit_disch_raw(a_idx, cur_concl_idx, cur_step)?;
            cur_step = next_step;
            cur_concl_idx = next_idx;
        }
        let _ = cur_concl_idx;
    }
    let _ = cur_step;

    let cur_concl = mk_curried_imp(
        &sketch
            .assumptions
            .iter()
            .map(|(_, t)| t.clone())
            .collect::<Vec<_>>(),
        sketch.goal.clone(),
    );

    let emitted_ops = comp.n_op;
    let hole_count = comp.hole_count;
    let steps_compiled = comp.steps_compiled;

    if hole_count == 0 {
        let mut v2_recs = Vec::with_capacity(comp.records.len());
        for rec in comp.records {
            match rec {
                Hld2Record::V2(r) => v2_recs.push(r),
                Hld2Record::Hole { .. } => {
                    return Err(SketchError::new("E_INTERNAL", "unexpected hole"));
                }
            }
        }
        let bytes = encode_holb_v2(&holw_sdk::v2::V2Holb { records: v2_recs })
            .map_err(|e| SketchError::new("E_V2_CODEC", e.to_string()))?;
        let out_blob_digest = hv2_holb(&bytes);
        Ok(SketchOutput {
            format: SketchFormat::Holb,
            bytes,
            out_blob_digest,
            concl: cur_concl,
            steps_compiled,
            emitted_ops,
            hole_count: 0,
        })
    } else {
        let bytes = encode_hld2(&Hld2Draft {
            records: comp.records,
        })
        .map_err(|e| SketchError::new("E_HLD2_CODEC", e.to_string()))?;
        let out_blob_digest = hv2_hld2(&bytes);
        Ok(SketchOutput {
            format: SketchFormat::Hld2,
            bytes,
            out_blob_digest,
            concl: cur_concl,
            steps_compiled,
            emitted_ops,
            hole_count,
        })
    }
}

// ============================================================================
// Private Deterministic JSON Report Writer (Lock 2 §3.4 & §7.3)
// ============================================================================

fn push_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SketchJsonReport {
    pub ok: bool,
    pub sketch_path: String,
    pub out_path: String,
    pub format: SketchFormat,
    pub steps_compiled: u32,
    pub emitted_ops: u32,
    pub hole_count: u32,
    pub out_blob_digest: Option<Digest128>,
    pub concl: Option<HTerm>,
    pub verified_by_seed: bool,
    pub failing_step_index: Option<u32>,
    pub error: Option<String>,
    pub elapsed_ms: u64,
}

impl SketchJsonReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"digest_alg":"#,
            SKETCH_SCHEMA_VERSION
        );
        push_json_escaped(&mut out, DIGEST_ALG_NAME_V2);
        let _ = write!(
            out,
            r#","ok":{},"sketch":"#,
            if self.ok { "true" } else { "false" }
        );
        push_json_escaped(&mut out, &self.sketch_path);
        out.push_str(r#","out":"#);
        push_json_escaped(&mut out, &self.out_path);
        out.push_str(r#","format":"#);
        push_json_escaped(&mut out, self.format.as_str());
        let _ = write!(
            out,
            r#","steps_compiled":{},"emitted_ops":{},"hole_count":{},"out_blob_digest":"#,
            self.steps_compiled, self.emitted_ops, self.hole_count
        );
        match &self.out_blob_digest {
            Some(d) => push_json_escaped(&mut out, &d.to_hex()),
            None => out.push_str("null"),
        }
        out.push_str(r#","concl":"#);
        match &self.concl {
            Some(c) => {
                let mut s = String::new();
                print_hol_v2_term(c, &mut s);
                push_json_escaped(&mut out, &s);
            }
            None => out.push_str("null"),
        }
        let _ = write!(
            out,
            r#","verified_by_seed":{},"failing_step_index":"#,
            if self.verified_by_seed { "true" } else { "false" }
        );
        match self.failing_step_index {
            Some(i) => {
                let _ = write!(out, "{i}");
            }
            None => out.push_str("null"),
        }
        out.push_str(r#","error":"#);
        match &self.error {
            Some(e) => push_json_escaped(&mut out, e),
            None => out.push_str("null"),
        }
        let _ = write!(out, r#","elapsed_ms":{}}}"#, self.elapsed_ms);
        out
    }
}
