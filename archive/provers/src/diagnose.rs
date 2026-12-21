use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use archive_policy::{
    format_hol_term_compact, format_hol_type_compact, push_json_escaped, resolve_checker_by_hash,
    resolve_checker_id_by_hash,
};
use holw_core::core::Core;
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, Kernel, ProofOp, TermId, TermKind, TypeId,
    TypeKind, CONST_EQ, MAX_AST_DEPTH, TY_FUN,
};
use holw_core::holb::{
    decode_holb, decode_wchk, encode_term_canonical, hash_thm_concl, HOLB_MAGIC, WCHK_MAGIC,
};
use holw_sdk::detwasm::{decode_alu, eval_alu, AluOp, ALU_TABLE};
use holw_core::sha256::{to_hex, Hash};
use holw_sdk::detwasm::{
    eval_module_bytes_with_config, parse_det_wasm, ParseError, Trap, Val, ValType, VmMemoryConfig,
    VmOutcome, DEFAULT_MAX_MEM_PAGES, MAX_MEM_PAGES,
};

use crate::composite::build_checker_vm_input;

pub const DIAGNOSE_SCHEMA_VERSION: u32 = 1;

const PAGE_SIZE: usize = 65_536;
const MAX_CALL_DEPTH: usize = 256;
const MAX_STACK_HEIGHT: usize = 65_536;
const MAX_LABELS: usize = 16_384;
const MAX_STACK_SNAPSHOT: usize = 64;
const MAX_MEMORY_DIFF_RANGES: usize = 64;
const MAX_MEMORY_DIFF_BYTES_PER_RANGE: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofFormat {
    Holb,
    Wchk,
}

impl ProofFormat {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Holb => "holb",
            Self::Wchk => "wchk",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoryDiffRange {
    pub offset: usize,
    pub len: usize,
    pub before_hex: String,
    pub after_hex: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HolbDiagnoseReport {
    pub schema_version: u32,
    pub ok: bool,
    pub total_ops: usize,
    pub failing_op_index: Option<usize>,
    pub failing_op_name: Option<String>,
    pub error: Option<String>,
    pub expected_term: Option<String>,
    pub actual_term: Option<String>,
    pub expected_type: Option<String>,
    pub actual_type: Option<String>,
    pub context_thms_loaded: usize,
    pub stack_depth: usize,
    pub thm_hash: Option<Hash>,
    pub canonical_statement: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WchkDiagnoseReport {
    pub schema_version: u32,
    pub ok: bool,
    pub checker_id: Option<u32>,
    pub checker_hash: Option<Hash>,
    pub failing_pc: Option<u32>,
    pub failing_func_idx: Option<u32>,
    pub failing_opcode: Option<String>,
    pub return_code: Option<i32>,
    pub trap: Option<String>,
    pub steps_executed: u64,
    pub fuel_used: u64,
    pub fuel_limit: u64,
    pub stack: Vec<String>,
    pub memory_diff: Vec<MemoryDiffRange>,
    pub memory_diff_truncated: usize,
    pub thm_hash: Option<Hash>,
    pub canonical_statement: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnoseReport {
    Holb(HolbDiagnoseReport),
    Wchk(WchkDiagnoseReport),
}

impl DiagnoseReport {
    pub fn is_ok(&self) -> bool {
        match self {
            Self::Holb(r) => r.ok,
            Self::Wchk(r) => r.ok,
        }
    }

    pub fn to_json(&self) -> String {
        match self {
            Self::Holb(r) => r.to_json(),
            Self::Wchk(r) => r.to_json(),
        }
    }

    pub fn to_text(&self) -> String {
        match self {
            Self::Holb(r) => r.to_text(),
            Self::Wchk(r) => r.to_text(),
        }
    }
}

fn push_opt_str(out: &mut String, opt: Option<&str>) {
    match opt {
        Some(s) => push_json_escaped(out, s),
        None => out.push_str("null"),
    }
}

fn push_opt_hash(out: &mut String, opt: Option<&Hash>) {
    match opt {
        Some(h) => {
            let _ = write!(out, r#""{}""#, to_hex(h));
        }
        None => out.push_str("null"),
    }
}

fn push_opt_u32(out: &mut String, opt: Option<u32>) {
    match opt {
        Some(v) => {
            let _ = write!(out, "{v}");
        }
        None => out.push_str("null"),
    }
}

fn push_opt_usize(out: &mut String, opt: Option<usize>) {
    match opt {
        Some(v) => {
            let _ = write!(out, "{v}");
        }
        None => out.push_str("null"),
    }
}

fn push_opt_i32(out: &mut String, opt: Option<i32>) {
    match opt {
        Some(v) => {
            let _ = write!(out, "{v}");
        }
        None => out.push_str("null"),
    }
}

impl HolbDiagnoseReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"ok":{},"format":"holb","total_ops":{},"failing_op_index":"#,
            self.schema_version,
            if self.ok { "true" } else { "false" },
            self.total_ops,
        );
        push_opt_usize(&mut out, self.failing_op_index);
        out.push_str(r#","failing_op_name":"#);
        push_opt_str(&mut out, self.failing_op_name.as_deref());
        out.push_str(r#","error":"#);
        push_opt_str(&mut out, self.error.as_deref());
        out.push_str(r#","expected_term":"#);
        push_opt_str(&mut out, self.expected_term.as_deref());
        out.push_str(r#","actual_term":"#);
        push_opt_str(&mut out, self.actual_term.as_deref());
        out.push_str(r#","expected_type":"#);
        push_opt_str(&mut out, self.expected_type.as_deref());
        out.push_str(r#","actual_type":"#);
        push_opt_str(&mut out, self.actual_type.as_deref());
        let _ = write!(
            out,
            r#","context_thms_loaded":{},"stack_depth":{},"thm_hash":"#,
            self.context_thms_loaded, self.stack_depth,
        );
        push_opt_hash(&mut out, self.thm_hash.as_ref());
        out.push_str(r#","canonical_statement":"#);
        push_opt_str(&mut out, self.canonical_statement.as_deref());
        out.push('}');
        out
    }

    pub fn to_text(&self) -> String {
        if self.ok {
            format!(
                "diagnose-proof format=holb ok=true ops={} thm={} stmt={}\n",
                self.total_ops,
                self.thm_hash
                    .as_ref()
                    .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
                self.canonical_statement.as_deref().unwrap_or(""),
            )
        } else {
            format!(
                "diagnose-proof format=holb ok=false ops={} failing_op={:?} op_name={} error={} expected_term={:?} actual_term={:?} expected_type={:?} actual_type={:?}\n",
                self.total_ops,
                self.failing_op_index,
                self.failing_op_name.as_deref().unwrap_or("decode"),
                self.error.as_deref().unwrap_or("unknown"),
                self.expected_term,
                self.actual_term,
                self.expected_type,
                self.actual_type,
            )
        }
    }
}

impl WchkDiagnoseReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(768);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"ok":{},"format":"wchk","checker_id":"#,
            self.schema_version,
            if self.ok { "true" } else { "false" },
        );
        push_opt_u32(&mut out, self.checker_id);
        out.push_str(r#","checker_hash":"#);
        push_opt_hash(&mut out, self.checker_hash.as_ref());
        out.push_str(r#","failing_pc":"#);
        push_opt_u32(&mut out, self.failing_pc);
        out.push_str(r#","failing_func_idx":"#);
        push_opt_u32(&mut out, self.failing_func_idx);
        out.push_str(r#","failing_opcode":"#);
        push_opt_str(&mut out, self.failing_opcode.as_deref());
        out.push_str(r#","return_code":"#);
        push_opt_i32(&mut out, self.return_code);
        out.push_str(r#","trap":"#);
        push_opt_str(&mut out, self.trap.as_deref());
        let _ = write!(
            out,
            r#","steps_executed":{},"fuel_used":{},"fuel_limit":{},"stack":["#,
            self.steps_executed, self.fuel_used, self.fuel_limit,
        );
        for (i, v) in self.stack.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_json_escaped(&mut out, v);
        }
        out.push_str(r#"],"memory_diff":["#);
        for (i, d) in self.memory_diff.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                r#"{{"offset":{},"len":{},"before_hex":"{}","after_hex":"{}"}}"#,
                d.offset, d.len, d.before_hex, d.after_hex,
            );
        }
        let _ = write!(
            out,
            r#"],"memory_diff_truncated":{},"thm_hash":"#,
            self.memory_diff_truncated,
        );
        push_opt_hash(&mut out, self.thm_hash.as_ref());
        out.push_str(r#","canonical_statement":"#);
        push_opt_str(&mut out, self.canonical_statement.as_deref());
        out.push_str(r#","error":"#);
        push_opt_str(&mut out, self.error.as_deref());
        out.push('}');
        out
    }

    pub fn to_text(&self) -> String {
        if self.ok {
            format!(
                "diagnose-proof format=wchk ok=true checker_id={:?} fuel_used={}/{} thm={}\n",
                self.checker_id,
                self.fuel_used,
                self.fuel_limit,
                self.thm_hash
                    .as_ref()
                    .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
            )
        } else {
            format!(
                "diagnose-proof format=wchk ok=false checker_id={:?} pc={:?} opcode={} return_code={:?} trap={:?} fuel={}/{} mem_diffs={} error={}\n",
                self.checker_id,
                self.failing_pc,
                self.failing_opcode.as_deref().unwrap_or("none"),
                self.return_code,
                self.trap,
                self.fuel_used,
                self.fuel_limit,
                self.memory_diff.len(),
                self.error.as_deref().unwrap_or("unknown"),
            )
        }
    }
}

pub fn detect_proof_format(bytes: &[u8], path: Option<&Path>) -> ProofFormat {
    if bytes.starts_with(WCHK_MAGIC) {
        return ProofFormat::Wchk;
    }
    if bytes.starts_with(HOLB_MAGIC) {
        return ProofFormat::Holb;
    }
    if let Some(ext) = path.and_then(|p| p.extension()).and_then(|e| e.to_str()) {
        if ext.eq_ignore_ascii_case("wchk") {
            return ProofFormat::Wchk;
        }
        if ext.eq_ignore_ascii_case("holb") {
            return ProofFormat::Holb;
        }
    }
    ProofFormat::Holb
}

pub fn diagnose_proof_file(
    path: &Path,
    cas_dir: Option<&Path>,
    checker_hash_override: Option<Hash>,
) -> Result<DiagnoseReport, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read proof file {}: {e}", path.display()))?;
    let format = detect_proof_format(&bytes, Some(path));
    let cas_core = match cas_dir {
        Some(dir) if dir.is_dir() => Some(
            Core::replay(dir)
                .map_err(|e| format!("failed to replay CAS {}: {e}", dir.display()))?,
        ),
        Some(dir) => {
            return Err(format!("CAS directory does not exist: {}", dir.display()));
        }
        None => None,
    };
    Ok(diagnose_proof_bytes(
        &bytes,
        Some(format),
        cas_core.as_ref(),
        checker_hash_override,
    ))
}

pub fn diagnose_proof_bytes(
    bytes: &[u8],
    format_hint: Option<ProofFormat>,
    core_ctx: Option<&Core>,
    checker_hash_override: Option<Hash>,
) -> DiagnoseReport {
    let format = format_hint.unwrap_or_else(|| detect_proof_format(bytes, None));
    match format {
        ProofFormat::Holb => DiagnoseReport::Holb(diagnose_holb_bytes(bytes, core_ctx)),
        ProofFormat::Wchk => {
            DiagnoseReport::Wchk(diagnose_wchk_bytes(bytes, core_ctx, checker_hash_override))
        }
    }
}

fn proof_op_name(op: &ProofOp) -> &'static str {
    match op {
        ProofOp::Refl(_) => "Refl",
        ProofOp::Trans(_, _) => "Trans",
        ProofOp::MkComb(_, _) => "MkComb",
        ProofOp::Abs { .. } => "Abs",
        ProofOp::Beta { .. } => "Beta",
        ProofOp::Assume(_) => "Assume",
        ProofOp::EqMp { .. } => "EqMp",
        ProofOp::DeductAntisym(_, _) => "DeductAntisym",
        ProofOp::InstType { .. } => "InstType",
        ProofOp::InstTerm { .. } => "InstTerm",
        ProofOp::DefConst { .. } => "DefConst",
        ProofOp::DefType { .. } => "DefType",
        ProofOp::FoundationalAxiom(_) => "FoundationalAxiom",
        ProofOp::RefThm(_) => "RefThm",
        ProofOp::WasmEval { .. } => "WasmEval",
        ProofOp::WasmBridge { .. } => "WasmBridge",
        ProofOp::WasmBytes { .. } => "WasmBytes",
        ProofOp::WasmStepRefl { .. } => "WasmStepRefl",
    }
}

struct StepDiagError {
    error: String,
    expected_term: Option<String>,
    actual_term: Option<String>,
    expected_type: Option<String>,
    actual_type: Option<String>,
}

impl StepDiagError {
    fn msg(error: impl Into<String>) -> Self {
        Self {
            error: error.into(),
            expected_term: None,
            actual_term: None,
            expected_type: None,
            actual_type: None,
        }
    }
}

#[derive(Clone)]
struct ShadowThm {
    hyps: Vec<TermId>,
    concl: TermId,
}

struct ShadowHolStepper<'a> {
    arena: HolArena,
    core_ctx: Option<&'a Core>,
    consts: HashMap<u32, ConstSig>,
    type_arities: HashMap<u32, u16>,
    thms: HashMap<Hash, ShadowThm>,
    steps: Vec<ShadowThm>,
    type_cache: HashMap<TermId, TypeId>,
    term_depth_cache: HashMap<TermId, u16>,
    type_depth_cache: HashMap<TypeId, u16>,
    core_ty_map: HashMap<TypeId, TypeId>,
    core_tm_map: HashMap<TermId, TermId>,
    aux_kernel: Kernel,
    aux_registered_mods: HashSet<Hash>,
    aux_axiom_cache: HashMap<FoundationalAxiomKind, TermId>,
    used_external_ctx: bool,
}

impl<'a> ShadowHolStepper<'a> {
    fn new(core_ctx: Option<&'a Core>) -> Self {
        let arena = HolArena::new();
        let mut consts = HashMap::new();
        for id in 0u32..32u32 {
            if let Some(sig) = arena.const_sig(id) {
                consts.insert(id, sig);
            }
        }
        let mut type_arities = HashMap::new();
        for id in 0u32..9u32 {
            if let Some(arity) = arena.type_arity(id) {
                type_arities.insert(id, arity);
            }
        }
        let aux_kernel = core_ctx
            .map_or_else(Kernel::new, |c| Kernel::with_mem_config(c.kernel().vm_mem_config()));
        Self {
            arena,
            core_ctx,
            consts,
            type_arities,
            thms: HashMap::new(),
            steps: Vec::new(),
            type_cache: HashMap::new(),
            term_depth_cache: HashMap::new(),
            type_depth_cache: HashMap::new(),
            core_ty_map: HashMap::new(),
            core_tm_map: HashMap::new(),
            aux_kernel,
            aux_registered_mods: HashSet::new(),
            aux_axiom_cache: HashMap::new(),
            used_external_ctx: false,
        }
    }

    fn import_type_from(&mut self, src: &HolArena, ty: TypeId, use_core_cache: bool) -> Result<TypeId, HolError> {
        if use_core_cache {
            if let Some(&mapped) = self.core_ty_map.get(&ty) {
                return Ok(mapped);
            }
        }
        let mapped = match src.types.get(ty)?.clone() {
            TypeKind::Var(v) => self.arena.ty_var(v),
            TypeKind::App(ctor, args) => {
                let mut nargs = Vec::with_capacity(args.len());
                for a in args {
                    nargs.push(self.import_type_from(src, a, use_core_cache)?);
                }
                if ctor == TY_FUN && nargs.len() == 2 {
                    self.arena.ty_fun(nargs[0], nargs[1])
                } else {
                    self.arena.ty_app(ctor, nargs)
                }
            }
        };
        if use_core_cache {
            self.core_ty_map.insert(ty, mapped);
        }
        Ok(mapped)
    }

    fn import_term_from(&mut self, src: &HolArena, tm: TermId, use_core_cache: bool) -> Result<TermId, HolError> {
        if use_core_cache {
            if let Some(&mapped) = self.core_tm_map.get(&tm) {
                return Ok(mapped);
            }
        }
        let mapped = match src.terms.get(tm)?.clone() {
            TermKind::BVar(i, ty) => {
                let nty = self.import_type_from(src, ty, use_core_cache)?;
                self.arena.mk_bvar(i, nty)
            }
            TermKind::FVar(id, ty) => {
                let nty = self.import_type_from(src, ty, use_core_cache)?;
                self.arena.mk_fvar(id, nty)
            }
            TermKind::Const(id, args) => {
                let mut nargs = Vec::with_capacity(args.len());
                for a in args {
                    nargs.push(self.import_type_from(src, a, use_core_cache)?);
                }
                if nargs.is_empty() {
                    self.arena.mk_const0(id)
                } else if id == CONST_EQ && nargs.len() == 1 {
                    self.arena.mk_eq_const(nargs[0])
                } else {
                    self.arena.mk_const(id, nargs)
                }
            }
            TermKind::App(f, a) => {
                let nf = self.import_term_from(src, f, use_core_cache)?;
                let na = self.import_term_from(src, a, use_core_cache)?;
                self.arena.mk_app(nf, na)
            }
            TermKind::Abs(ty, b) => {
                let nty = self.import_type_from(src, ty, use_core_cache)?;
                let nb = self.import_term_from(src, b, use_core_cache)?;
                self.arena.mk_abs(nty, nb)
            }
            TermKind::HashLit(h) => self.arena.intern_term(TermKind::HashLit(h)),
            TermKind::BytesLit(b) => self.arena.intern_bytes(&b),
            TermKind::U32Lit(v) => self.arena.intern_term(TermKind::U32Lit(v)),
            TermKind::U64Lit(v) => self.arena.intern_term(TermKind::U64Lit(v)),
            TermKind::OutcomeLit(o) => self.arena.intern_term(TermKind::OutcomeLit(o)),
        };
        if use_core_cache {
            self.core_tm_map.insert(tm, mapped);
        }
        Ok(mapped)
    }

    fn lookup_type_arity(&mut self, ctor: u32) -> Option<u16> {
        if let Some(&arity) = self.type_arities.get(&ctor) {
            return Some(arity);
        }
        let core = self.core_ctx?;
        let arity = core.kernel().arena().type_arity(ctor)?;
        self.type_arities.insert(ctor, arity);
        self.used_external_ctx = true;
        Some(arity)
    }

    fn lookup_const_sig(&mut self, id: u32) -> Result<ConstSig, StepDiagError> {
        if let Some(&sig) = self.consts.get(&id) {
            return Ok(sig);
        }
        if let Some(core) = self.core_ctx {
            if let Some(src_sig) = core.kernel().arena().const_sig(id) {
                let imported_ty = self
                    .import_type_from(core.kernel().arena(), src_sig.ty, true)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                let sig = ConstSig {
                    ty_arity: src_sig.ty_arity,
                    ty: imported_ty,
                };
                self.consts.insert(id, sig);
                self.used_external_ctx = true;
                return Ok(sig);
            }
        }
        Err(StepDiagError::msg(format!("UnknownConst({id:#x})")))
    }

    fn type_depth(&mut self, root: TypeId) -> Result<u16, HolError> {
        if let Some(&d) = self.type_depth_cache.get(&root) {
            return Ok(d);
        }
        let mut stack: Vec<(TypeId, bool)> = vec![(root, false)];
        let mut in_progress: HashSet<TypeId> = HashSet::new();
        while let Some((cur, expanded)) = stack.pop() {
            if self.type_depth_cache.contains_key(&cur) {
                continue;
            }
            if expanded {
                let d = match self.arena.types.get(cur)? {
                    TypeKind::Var(_) => 1u16,
                    TypeKind::App(_, args) => args
                        .iter()
                        .map(|a| self.type_depth_cache.get(a).copied().unwrap_or(u16::MAX))
                        .max()
                        .unwrap_or(0)
                        .saturating_add(1),
                };
                in_progress.remove(&cur);
                self.type_depth_cache.insert(cur, d);
            } else {
                if !in_progress.insert(cur) {
                    return Err(HolError::InvalidHolb("ast depth limit exceeded"));
                }
                stack.push((cur, true));
                if let TypeKind::App(_, args) = self.arena.types.get(cur)?.clone() {
                    for a in args {
                        if !self.type_depth_cache.contains_key(&a) {
                            stack.push((a, false));
                        }
                    }
                }
            }
        }
        Ok(self.type_depth_cache.get(&root).copied().unwrap_or(u16::MAX))
    }

    fn term_depth(&mut self, root: TermId) -> Result<u16, HolError> {
        if let Some(&d) = self.term_depth_cache.get(&root) {
            return Ok(d);
        }
        let mut stack: Vec<(TermId, bool)> = vec![(root, false)];
        let mut in_progress: HashSet<TermId> = HashSet::new();
        while let Some((cur, expanded)) = stack.pop() {
            if self.term_depth_cache.contains_key(&cur) {
                continue;
            }
            if expanded {
                let d = match self.arena.terms.get(cur)? {
                    TermKind::App(f, a) => {
                        let df = self.term_depth_cache.get(f).copied().unwrap_or(u16::MAX);
                        let da = self.term_depth_cache.get(a).copied().unwrap_or(u16::MAX);
                        df.max(da).saturating_add(1)
                    }
                    TermKind::Abs(_, b) => self
                        .term_depth_cache
                        .get(b)
                        .copied()
                        .unwrap_or(u16::MAX)
                        .saturating_add(1),
                    _ => 1u16,
                };
                in_progress.remove(&cur);
                self.term_depth_cache.insert(cur, d);
            } else {
                if !in_progress.insert(cur) {
                    return Err(HolError::InvalidHolb("ast depth limit exceeded"));
                }
                stack.push((cur, true));
                match *self.arena.terms.get(cur)? {
                    TermKind::App(f, a) => {
                        if !self.term_depth_cache.contains_key(&a) {
                            stack.push((a, false));
                        }
                        if !self.term_depth_cache.contains_key(&f) {
                            stack.push((f, false));
                        }
                    }
                    TermKind::Abs(_, b) if !self.term_depth_cache.contains_key(&b) => {
                        stack.push((b, false));
                    }
                    _ => {}
                }
            }
        }
        Ok(self.term_depth_cache.get(&root).copied().unwrap_or(u16::MAX))
    }

    fn validate_type(&mut self, ty: TypeId) -> Result<(), StepDiagError> {
        if self
            .type_depth(ty)
            .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
            > MAX_AST_DEPTH
        {
            return Err(StepDiagError::msg("InvalidHolb(\"ast depth limit exceeded\")"));
        }
        let mut stack = vec![ty];
        let mut seen = HashSet::new();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            let kind = self
                .arena
                .types
                .get(cur)
                .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                .clone();
            if let TypeKind::App(ctor, args) = kind {
                let Some(arity) = self.lookup_type_arity(ctor) else {
                    return Err(StepDiagError::msg(format!("UnknownType({ctor:#x})")));
                };
                if args.len() != arity as usize {
                    return Err(StepDiagError::msg(format!(
                        "TypeArityMismatch(id={ctor:#x}, expected={arity}, got={})",
                        args.len()
                    )));
                }
                stack.extend(args);
            }
        }
        Ok(())
    }

    fn type_of(&mut self, t: TermId) -> Result<TypeId, StepDiagError> {
        if let Some(&ty) = self.type_cache.get(&t) {
            return Ok(ty);
        }
        let mut bvars = Vec::new();
        let ty = self.compute_type(t, &mut bvars, 0)?;
        self.type_cache.insert(t, ty);
        Ok(ty)
    }

    fn compute_type(
        &mut self,
        t: TermId,
        bvars: &mut Vec<TypeId>,
        depth: u16,
    ) -> Result<TypeId, StepDiagError> {
        if depth > MAX_AST_DEPTH
            || self
                .term_depth(t)
                .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                > MAX_AST_DEPTH
        {
            return Err(StepDiagError::msg("ast depth limit exceeded"));
        }
        let closed = bvars.is_empty() || self.arena.terms.bvar_depth(t) == 0;
        if closed {
            if let Some(&ty) = self.type_cache.get(&t) {
                return Ok(ty);
            }
        }
        let kind = self
            .arena
            .terms
            .get(t)
            .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
            .clone();
        let ty = match kind {
            TermKind::BVar(idx, bty) => {
                let i = idx as usize;
                if i >= bvars.len() {
                    return Err(StepDiagError::msg(format!("DanglingBVar({idx})")));
                }
                let expected = bvars[bvars.len() - 1 - i];
                if expected != bty {
                    return Err(StepDiagError {
                        error: "TypeMismatch (bound variable type mismatch)".to_owned(),
                        expected_term: None,
                        actual_term: Some(format_hol_term_compact(&self.arena, t)),
                        expected_type: Some(format_hol_type_compact(&self.arena, expected)),
                        actual_type: Some(format_hol_type_compact(&self.arena, bty)),
                    });
                }
                bty
            }
            TermKind::FVar(_, fty) => {
                self.validate_type(fty)?;
                fty
            }
            TermKind::Const(id, args) => {
                let sig = self.lookup_const_sig(id)?;
                if args.len() != sig.ty_arity as usize {
                    return Err(StepDiagError::msg(format!(
                        "ConstTypeArityMismatch(id={id:#x}, expected={}, got={})",
                        sig.ty_arity,
                        args.len()
                    )));
                }
                for &a in &args {
                    self.validate_type(a)?;
                }
                if args.is_empty() {
                    sig.ty
                } else {
                    let subst: Vec<(u16, TypeId)> = args
                        .iter()
                        .enumerate()
                        .map(|(i, &a)| (i as u16, a))
                        .collect();
                    self.arena
                        .subst_type_map(sig.ty, &subst)
                        .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                }
            }
            TermKind::App(f, a) => {
                let fty = self.compute_type(f, bvars, depth + 1)?;
                let (dom, cod) = self.arena.dest_fun(fty).map_err(|_| StepDiagError {
                    error: "NotFunctionType (application head is not a function)".to_owned(),
                    expected_term: None,
                    actual_term: Some(format_hol_term_compact(&self.arena, f)),
                    expected_type: Some("_ -> _".to_owned()),
                    actual_type: Some(format_hol_type_compact(&self.arena, fty)),
                })?;
                let aty = self.compute_type(a, bvars, depth + 1)?;
                if dom != aty {
                    return Err(StepDiagError {
                        error: "TypeMismatch (application argument type mismatch)".to_owned(),
                        expected_term: None,
                        actual_term: Some(format_hol_term_compact(&self.arena, a)),
                        expected_type: Some(format_hol_type_compact(&self.arena, dom)),
                        actual_type: Some(format_hol_type_compact(&self.arena, aty)),
                    });
                }
                cod
            }
            TermKind::Abs(aty, body) => {
                self.validate_type(aty)?;
                bvars.push(aty);
                let cod = self.compute_type(body, bvars, depth + 1);
                bvars.pop();
                let cod_ty = cod?;
                self.arena.ty_fun(aty, cod_ty)
            }
            TermKind::HashLit(_) => self.arena.ty_hash(),
            TermKind::BytesLit(_) => self.arena.ty_bytes(),
            TermKind::U32Lit(_) => self.arena.ty_u32(),
            TermKind::U64Lit(_) => self.arena.ty_u64(),
            TermKind::OutcomeLit(_) => self.arena.ty_outcome(),
        };
        if closed {
            self.type_cache.insert(t, ty);
        }
        Ok(ty)
    }

    fn subst_type_in_term(&mut self, t: TermId, subst: &[(u16, TypeId)]) -> Result<TermId, HolError> {
        if subst.is_empty() || self.arena.terms.max_tyvar(t) < 0 {
            return Ok(t);
        }
        let mut memo = HashMap::new();
        self.subst_type_in_term_rec(t, subst, &mut memo, 0)
    }

    fn subst_type_in_term_rec(
        &mut self,
        t: TermId,
        subst: &[(u16, TypeId)],
        memo: &mut HashMap<TermId, TermId>,
        depth: u16,
    ) -> Result<TermId, HolError> {
        if subst.is_empty() || self.arena.terms.max_tyvar(t) < 0 {
            return Ok(t);
        }
        if depth > MAX_AST_DEPTH || self.term_depth(t)? > MAX_AST_DEPTH {
            return Err(HolError::InvalidHolb("ast depth limit exceeded"));
        }
        if let Some(&r) = memo.get(&t) {
            return Ok(r);
        }
        let res = match self.arena.terms.get(t)?.clone() {
            TermKind::BVar(i, ty) => {
                let n = self.arena.subst_type_map(ty, subst)?;
                if n == ty { t } else { self.arena.mk_bvar(i, n) }
            }
            TermKind::FVar(id, ty) => {
                let n = self.arena.subst_type_map(ty, subst)?;
                if n == ty { t } else { self.arena.mk_fvar(id, n) }
            }
            TermKind::Const(id, args) => {
                let mut ch = false;
                let mut na = Vec::with_capacity(args.len());
                for a in args {
                    let q = self.arena.subst_type_map(a, subst)?;
                    ch |= q != a;
                    na.push(q);
                }
                if ch { self.arena.mk_const(id, na) } else { t }
            }
            TermKind::App(f, a) => {
                let nf = self.subst_type_in_term_rec(f, subst, memo, depth + 1)?;
                let na = self.subst_type_in_term_rec(a, subst, memo, depth + 1)?;
                if nf == f && na == a { t } else { self.arena.mk_app(nf, na) }
            }
            TermKind::Abs(ty, b) => {
                let nty = self.arena.subst_type_map(ty, subst)?;
                let nb = self.subst_type_in_term_rec(b, subst, memo, depth + 1)?;
                if nty == ty && nb == b { t } else { self.arena.mk_abs(nty, nb) }
            }
            _ => t,
        };
        if self.term_depth(res)? > MAX_AST_DEPTH {
            return Err(HolError::InvalidHolb("ast depth limit exceeded"));
        }
        memo.insert(t, res);
        Ok(res)
    }

    fn subst_fvars_in_term(
        &mut self,
        t: TermId,
        subst: &[(u32, TypeId, TermId)],
    ) -> Result<TermId, HolError> {
        if subst.is_empty() || !self.arena.terms.has_fvar(t) {
            return Ok(t);
        }
        let mut memo = HashMap::new();
        self.subst_fvars_in_term_rec(t, subst, &mut memo, 0)
    }

    fn subst_fvars_in_term_rec(
        &mut self,
        t: TermId,
        subst: &[(u32, TypeId, TermId)],
        memo: &mut HashMap<TermId, TermId>,
        depth: u16,
    ) -> Result<TermId, HolError> {
        if subst.is_empty() || !self.arena.terms.has_fvar(t) {
            return Ok(t);
        }
        if depth > MAX_AST_DEPTH || self.term_depth(t)? > MAX_AST_DEPTH {
            return Err(HolError::InvalidHolb("ast depth limit exceeded"));
        }
        if let Some(&r) = memo.get(&t) {
            return Ok(r);
        }
        let res = match self.arena.terms.get(t)?.clone() {
            TermKind::FVar(id, ty) => subst
                .iter()
                .find(|&&(k, kt, _)| k == id && kt == ty)
                .map_or(t, |&(_, _, r)| r),
            TermKind::App(f, a) => {
                let nf = self.subst_fvars_in_term_rec(f, subst, memo, depth + 1)?;
                let na = self.subst_fvars_in_term_rec(a, subst, memo, depth + 1)?;
                if nf == f && na == a { t } else { self.arena.mk_app(nf, na) }
            }
            TermKind::Abs(ty, b) => {
                let nb = self.subst_fvars_in_term_rec(b, subst, memo, depth + 1)?;
                if nb == b { t } else { self.arena.mk_abs(ty, nb) }
            }
            _ => t,
        };
        if self.term_depth(res)? > MAX_AST_DEPTH {
            return Err(HolError::InvalidHolb("ast depth limit exceeded"));
        }
        memo.insert(t, res);
        Ok(res)
    }

    fn instantiate_bvar(&mut self, t: TermId, target: u32, arg: TermId) -> Result<TermId, HolError> {
        let mut memo = HashMap::new();
        self.instantiate_bvar_rec(t, target, arg, &mut memo, 0)
    }

    fn instantiate_bvar_rec(
        &mut self,
        t: TermId,
        target: u32,
        arg: TermId,
        memo: &mut HashMap<(TermId, u32), TermId>,
        depth: u16,
    ) -> Result<TermId, HolError> {
        if self.arena.terms.bvar_depth(t) <= target {
            return Ok(t);
        }
        if depth > MAX_AST_DEPTH || self.term_depth(t)? > MAX_AST_DEPTH {
            return Err(HolError::InvalidHolb("ast depth limit exceeded"));
        }
        if let Some(&r) = memo.get(&(t, target)) {
            return Ok(r);
        }
        let res = match self.arena.terms.get(t)?.clone() {
            TermKind::BVar(i, ty) => {
                if i == target {
                    arg
                } else {
                    self.arena.mk_bvar(i - 1, ty)
                }
            }
            TermKind::App(f, a) => {
                let nf = self.instantiate_bvar_rec(f, target, arg, memo, depth + 1)?;
                let na = self.instantiate_bvar_rec(a, target, arg, memo, depth + 1)?;
                if nf == f && na == a { t } else { self.arena.mk_app(nf, na) }
            }
            TermKind::Abs(ty, b) => {
                let nb = self.instantiate_bvar_rec(b, target.saturating_add(1), arg, memo, depth + 1)?;
                if nb == b { t } else { self.arena.mk_abs(ty, nb) }
            }
            _ => t,
        };
        if self.term_depth(res)? > MAX_AST_DEPTH {
            return Err(HolError::InvalidHolb("ast depth limit exceeded"));
        }
        memo.insert((t, target), res);
        Ok(res)
    }

    fn ensure_aux_wasm(&mut self, hash: Hash) -> Result<(), StepDiagError> {
        if self.aux_registered_mods.contains(&hash) {
            return Ok(());
        }
        let Some(core) = self.core_ctx else {
            return Err(StepDiagError::msg(format!(
                "UnknownWasmModule({}) (no CAS context loaded)",
                to_hex(&hash)
            )));
        };
        let bytes = core.get_wasm(&hash).map_err(|_| {
            StepDiagError::msg(format!("UnknownWasmModule({})", to_hex(&hash)))
        })?;
        self.aux_kernel.register_wasm_module(bytes);
        self.aux_registered_mods.insert(hash);
        self.used_external_ctx = true;
        Ok(())
    }

    fn merge_hyps(a: &[TermId], b: &[TermId]) -> Vec<TermId> {
        if a.is_empty() {
            return b.to_vec();
        }
        if b.is_empty() {
            return a.to_vec();
        }
        let mut out = Vec::with_capacity(a.len() + b.len());
        out.extend_from_slice(a);
        out.extend_from_slice(b);
        out.sort_unstable();
        out.dedup();
        out
    }

    fn get_step(&self, idx: u32) -> Result<&ShadowThm, StepDiagError> {
        self.steps.get(idx as usize).ok_or_else(|| {
            StepDiagError::msg(format!(
                "InvalidThmRef({idx}) (stack_depth={})",
                self.steps.len()
            ))
        })
    }

    fn step_op(&mut self, op: &ProofOp) -> Result<ShadowThm, StepDiagError> {
        match op {
            ProofOp::Refl(t) => {
                let ty = self.type_of(*t)?;
                let concl = self.arena.mk_eq_typed(ty, *t, *t);
                Ok(ShadowThm {
                    hyps: Vec::new(),
                    concl,
                })
            }
            ProofOp::Trans(i1, i2) => {
                let t1 = self.get_step(*i1)?.clone();
                let t2 = self.get_step(*i2)?.clone();
                let (ty1, l1, r1) = self.arena.dest_eq(t1.concl).map_err(|_| StepDiagError {
                    error: "NotEquality (Trans lhs theorem is not an equality)".to_owned(),
                    expected_term: Some("lhs = mid".to_owned()),
                    actual_term: Some(format_hol_term_compact(&self.arena, t1.concl)),
                    expected_type: None,
                    actual_type: None,
                })?;
                let (ty2, l2, r2) = self.arena.dest_eq(t2.concl).map_err(|_| StepDiagError {
                    error: "NotEquality (Trans rhs theorem is not an equality)".to_owned(),
                    expected_term: Some("mid = rhs".to_owned()),
                    actual_term: Some(format_hol_term_compact(&self.arena, t2.concl)),
                    expected_type: None,
                    actual_type: None,
                })?;
                if r1 != l2 || ty1 != ty2 {
                    return Err(StepDiagError {
                        error: "TermMismatch (Trans middle terms or types do not match)".to_owned(),
                        expected_term: Some(format_hol_term_compact(&self.arena, r1)),
                        actual_term: Some(format_hol_term_compact(&self.arena, l2)),
                        expected_type: Some(format_hol_type_compact(&self.arena, ty1)),
                        actual_type: Some(format_hol_type_compact(&self.arena, ty2)),
                    });
                }
                let hyps = Self::merge_hyps(&t1.hyps, &t2.hyps);
                let concl = self.arena.mk_eq_typed(ty1, l1, r2);
                Ok(ShadowThm { hyps, concl })
            }
            ProofOp::MkComb(i_f, i_a) => {
                let tf = self.get_step(*i_f)?.clone();
                let ta = self.get_step(*i_a)?.clone();
                let (fty, f, g) = self.arena.dest_eq(tf.concl).map_err(|_| StepDiagError {
                    error: "NotEquality (MkComb function theorem is not an equality)".to_owned(),
                    expected_term: Some("f = g".to_owned()),
                    actual_term: Some(format_hol_term_compact(&self.arena, tf.concl)),
                    expected_type: None,
                    actual_type: None,
                })?;
                let (aty, x, y) = self.arena.dest_eq(ta.concl).map_err(|_| StepDiagError {
                    error: "NotEquality (MkComb argument theorem is not an equality)".to_owned(),
                    expected_term: Some("x = y".to_owned()),
                    actual_term: Some(format_hol_term_compact(&self.arena, ta.concl)),
                    expected_type: None,
                    actual_type: None,
                })?;
                let (dom, cod) = self.arena.dest_fun(fty).map_err(|_| StepDiagError {
                    error: "NotFunctionType (MkComb lhs equality is not function-typed)".to_owned(),
                    expected_term: Some("f : dom -> cod".to_owned()),
                    actual_term: Some(format_hol_term_compact(&self.arena, f)),
                    expected_type: Some("_ -> _".to_owned()),
                    actual_type: Some(format_hol_type_compact(&self.arena, fty)),
                })?;
                if dom != aty {
                    return Err(StepDiagError {
                        error: "TypeMismatch (MkComb argument type does not match function domain)"
                            .to_owned(),
                        expected_term: Some(format_hol_term_compact(&self.arena, f)),
                        actual_term: Some(format_hol_term_compact(&self.arena, x)),
                        expected_type: Some(format_hol_type_compact(&self.arena, dom)),
                        actual_type: Some(format_hol_type_compact(&self.arena, aty)),
                    });
                }
                let fx = self.arena.mk_app(f, x);
                let gy = self.arena.mk_app(g, y);
                if self
                    .term_depth(fx)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                    > MAX_AST_DEPTH
                    || self
                        .term_depth(gy)
                        .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                        > MAX_AST_DEPTH
                {
                    return Err(StepDiagError::msg("InvalidHolb(\"ast depth limit exceeded\")"));
                }
                let hyps = Self::merge_hyps(&tf.hyps, &ta.hyps);
                let concl = self.arena.mk_eq_typed(cod, fx, gy);
                Ok(ShadowThm { hyps, concl })
            }
            ProofOp::Abs { fvar_id, ty, thm } => {
                self.validate_type(*ty)?;
                let t = self.get_step(*thm)?.clone();
                let (eq_ty, l, r) = self.arena.dest_eq(t.concl).map_err(|_| StepDiagError {
                    error: "NotEquality (Abs theorem is not an equality)".to_owned(),
                    expected_term: Some("l = r".to_owned()),
                    actual_term: Some(format_hol_term_compact(&self.arena, t.concl)),
                    expected_type: None,
                    actual_type: None,
                })?;
                for &h in &t.hyps {
                    if self.arena.contains_fvar(h, *fvar_id, *ty) {
                        return Err(StepDiagError {
                            error: format!("VarFreeInHyps (v{fvar_id} appears free in hypothesis)"),
                            expected_term: None,
                            actual_term: Some(format_hol_term_compact(&self.arena, h)),
                            expected_type: None,
                            actual_type: Some(format_hol_type_compact(&self.arena, *ty)),
                        });
                    }
                }
                let lb = self.arena.abstract_fvar(l, *fvar_id, *ty, 0);
                let rb = self.arena.abstract_fvar(r, *fvar_id, *ty, 0);
                let al = self.arena.mk_abs(*ty, lb);
                let ar = self.arena.mk_abs(*ty, rb);
                let fty = self.arena.ty_fun(*ty, eq_ty);
                if self
                    .term_depth(al)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                    > MAX_AST_DEPTH
                    || self
                        .term_depth(ar)
                        .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                        > MAX_AST_DEPTH
                    || self
                        .type_depth(fty)
                        .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                        > MAX_AST_DEPTH
                {
                    return Err(StepDiagError::msg("InvalidHolb(\"ast depth limit exceeded\")"));
                }
                let concl = self.arena.mk_eq_typed(fty, al, ar);
                Ok(ShadowThm { hyps: t.hyps, concl })
            }
            ProofOp::Beta { abs, arg } => {
                let (dom_ty, body) = match self.arena.terms.get(*abs) {
                    Ok(&TermKind::Abs(d, b)) => (d, b),
                    Ok(_) => {
                        return Err(StepDiagError {
                            error: "NotAbstraction (Beta lhs is not a lambda abstraction)"
                                .to_owned(),
                            expected_term: Some("\\x. body".to_owned()),
                            actual_term: Some(format_hol_term_compact(&self.arena, *abs)),
                            expected_type: None,
                            actual_type: None,
                        });
                    }
                    Err(e) => return Err(StepDiagError::msg(format!("{e:?}"))),
                };
                let abs_ty = self.type_of(*abs)?;
                let arg_ty = self.type_of(*arg)?;
                if dom_ty != arg_ty {
                    return Err(StepDiagError {
                        error: "TypeMismatch (Beta argument type does not match abstraction domain)"
                            .to_owned(),
                        expected_term: Some(format_hol_term_compact(&self.arena, *abs)),
                        actual_term: Some(format_hol_term_compact(&self.arena, *arg)),
                        expected_type: Some(format_hol_type_compact(&self.arena, dom_ty)),
                        actual_type: Some(format_hol_type_compact(&self.arena, arg_ty)),
                    });
                }
                let (_, cod_ty) = self
                    .arena
                    .dest_fun(abs_ty)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                let lhs = self.arena.mk_app(*abs, *arg);
                let rhs = self
                    .instantiate_bvar(body, 0, *arg)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                if self
                    .term_depth(lhs)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                    > MAX_AST_DEPTH
                    || self
                        .term_depth(rhs)
                        .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                        > MAX_AST_DEPTH
                {
                    return Err(StepDiagError::msg("InvalidHolb(\"ast depth limit exceeded\")"));
                }
                let concl = self.arena.mk_eq_typed(cod_ty, lhs, rhs);
                Ok(ShadowThm {
                    hyps: Vec::new(),
                    concl,
                })
            }
            ProofOp::Assume(p) => {
                let p_ty = self.type_of(*p)?;
                let b = self.arena.ty_bool();
                if p_ty != b {
                    return Err(StepDiagError {
                        error: "NotBool (Assume term must have type bool)".to_owned(),
                        expected_term: None,
                        actual_term: Some(format_hol_term_compact(&self.arena, *p)),
                        expected_type: Some("bool".to_owned()),
                        actual_type: Some(format_hol_type_compact(&self.arena, p_ty)),
                    });
                }
                Ok(ShadowThm {
                    hyps: vec![*p],
                    concl: *p,
                })
            }
            ProofOp::EqMp { eq_thm, p_thm } => {
                let teq = self.get_step(*eq_thm)?.clone();
                let tp = self.get_step(*p_thm)?.clone();
                let (ty, p, q) = self.arena.dest_eq(teq.concl).map_err(|_| StepDiagError {
                    error: "NotEquality (EqMp first theorem is not an equality)".to_owned(),
                    expected_term: Some("p = q".to_owned()),
                    actual_term: Some(format_hol_term_compact(&self.arena, teq.concl)),
                    expected_type: None,
                    actual_type: None,
                })?;
                if ty != self.arena.ty_bool() {
                    return Err(StepDiagError {
                        error: "NotBool (EqMp equality must be boolean-typed)".to_owned(),
                        expected_term: None,
                        actual_term: Some(format_hol_term_compact(&self.arena, teq.concl)),
                        expected_type: Some("bool".to_owned()),
                        actual_type: Some(format_hol_type_compact(&self.arena, ty)),
                    });
                }
                if p != tp.concl {
                    return Err(StepDiagError {
                        error: "TermMismatch (EqMp lhs does not match premise theorem)".to_owned(),
                        expected_term: Some(format_hol_term_compact(&self.arena, p)),
                        actual_term: Some(format_hol_term_compact(&self.arena, tp.concl)),
                        expected_type: Some("bool".to_owned()),
                        actual_type: Some("bool".to_owned()),
                    });
                }
                let hyps = Self::merge_hyps(&teq.hyps, &tp.hyps);
                Ok(ShadowThm { hyps, concl: q })
            }
            ProofOp::DeductAntisym(i1, i2) => {
                let t1 = self.get_step(*i1)?.clone();
                let t2 = self.get_step(*i2)?.clone();
                let h1: Vec<TermId> = t1
                    .hyps
                    .iter()
                    .copied()
                    .filter(|&h| h != t2.concl)
                    .collect();
                let h2: Vec<TermId> = t2
                    .hyps
                    .iter()
                    .copied()
                    .filter(|&h| h != t1.concl)
                    .collect();
                let hyps = Self::merge_hyps(&h1, &h2);
                let b = self.arena.ty_bool();
                let concl = self.arena.mk_eq_typed(b, t1.concl, t2.concl);
                Ok(ShadowThm { hyps, concl })
            }
            ProofOp::InstType { subst, thm } => {
                let mut seen = HashSet::new();
                for &(k, ty) in subst {
                    self.validate_type(ty)?;
                    if !seen.insert(k) {
                        return Err(StepDiagError::msg(format!(
                            "DuplicateSubst (type variable a{k})"
                        )));
                    }
                }
                let t = self.get_step(*thm)?.clone();
                let mut hyps = Vec::with_capacity(t.hyps.len());
                for h in t.hyps {
                    hyps.push(
                        self.subst_type_in_term(h, subst)
                            .map_err(|e| StepDiagError::msg(format!("{e:?}")))?,
                    );
                }
                hyps.sort_unstable();
                hyps.dedup();
                let concl = self
                    .subst_type_in_term(t.concl, subst)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                Ok(ShadowThm { hyps, concl })
            }
            ProofOp::InstTerm { subst, thm } => {
                let mut seen = HashSet::new();
                for &(id, ty, repl) in subst {
                    self.validate_type(ty)?;
                    let rty = self.type_of(repl)?;
                    if rty != ty {
                        return Err(StepDiagError {
                            error: format!("TypeMismatch (InstTerm replacement for v{id})"),
                            expected_term: None,
                            actual_term: Some(format_hol_term_compact(&self.arena, repl)),
                            expected_type: Some(format_hol_type_compact(&self.arena, ty)),
                            actual_type: Some(format_hol_type_compact(&self.arena, rty)),
                        });
                    }
                    if !seen.insert((id, ty)) {
                        return Err(StepDiagError::msg(format!(
                            "DuplicateSubst (free variable v{id})"
                        )));
                    }
                }
                let t = self.get_step(*thm)?.clone();
                let mut hyps = Vec::with_capacity(t.hyps.len());
                for h in t.hyps {
                    hyps.push(
                        self.subst_fvars_in_term(h, subst)
                            .map_err(|e| StepDiagError::msg(format!("{e:?}")))?,
                    );
                }
                hyps.sort_unstable();
                hyps.dedup();
                let concl = self
                    .subst_fvars_in_term(t.concl, subst)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                Ok(ShadowThm { hyps, concl })
            }
            ProofOp::DefConst { id, ty_arity, rhs } => {
                if self.consts.contains_key(id)
                    || self
                        .core_ctx
                        .is_some_and(|c| c.kernel().arena().has_const(*id))
                {
                    return Err(StepDiagError::msg(format!("DuplicateConst({id:#x})")));
                }
                let rhs_ty = self.type_of(*rhs)?;
                if self.arena.terms.has_fvar(*rhs) {
                    return Err(StepDiagError {
                        error: "NonClosedDef (DefConst rhs contains free variables)".to_owned(),
                        expected_term: None,
                        actual_term: Some(format_hol_term_compact(&self.arena, *rhs)),
                        expected_type: None,
                        actual_type: Some(format_hol_type_compact(&self.arena, rhs_ty)),
                    });
                }
                if self.arena.terms.max_tyvar(*rhs) >= i32::from(*ty_arity)
                    || self.arena.types.max_tyvar(rhs_ty) >= i32::from(*ty_arity)
                {
                    return Err(StepDiagError::msg("FreeTypeVarInDef"));
                }
                self.consts.insert(
                    *id,
                    ConstSig {
                        ty_arity: *ty_arity,
                        ty: rhs_ty,
                    },
                );
                let ty_args = (0..*ty_arity).map(|v| self.arena.ty_var(v)).collect();
                let lhs = self.arena.mk_const(*id, ty_args);
                let concl = self.arena.mk_eq_typed(rhs_ty, lhs, *rhs);
                Ok(ShadowThm {
                    hyps: Vec::new(),
                    concl,
                })
            }
            ProofOp::DefType {
                ty_id,
                ty_arity,
                abs_id,
                rep_id,
                witness_thm,
            } => {
                if self.type_arities.contains_key(ty_id)
                    || self
                        .core_ctx
                        .is_some_and(|c| c.kernel().arena().has_type(*ty_id))
                {
                    return Err(StepDiagError::msg(format!("DuplicateType({ty_id:#x})")));
                }
                if abs_id == rep_id
                    || self.consts.contains_key(abs_id)
                    || self.consts.contains_key(rep_id)
                    || self.core_ctx.is_some_and(|c| {
                        c.kernel().arena().has_const(*abs_id)
                            || c.kernel().arena().has_const(*rep_id)
                    })
                {
                    let dup_id = if abs_id == rep_id
                        || self.consts.contains_key(abs_id)
                        || self
                            .core_ctx
                            .is_some_and(|c| c.kernel().arena().has_const(*abs_id))
                    {
                        *abs_id
                    } else {
                        *rep_id
                    };
                    return Err(StepDiagError::msg(format!(
                        "DuplicateConst({dup_id:#x}) in DefType"
                    )));
                }
                let wthm = self.get_step(*witness_thm)?.clone();
                if !wthm.hyps.is_empty() {
                    return Err(StepDiagError {
                        error: "UnclosedHypotheses (DefType witness theorem has hypotheses)"
                            .to_owned(),
                        expected_term: None,
                        actual_term: Some(format_hol_term_compact(&self.arena, wthm.hyps[0])),
                        expected_type: None,
                        actual_type: None,
                    });
                }
                let TermKind::App(pred, _) = *self
                    .arena
                    .terms
                    .get(wthm.concl)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?
                else {
                    return Err(StepDiagError {
                        error: "NotApplication (DefType witness conclusion must be P x)".to_owned(),
                        expected_term: Some("P x".to_owned()),
                        actual_term: Some(format_hol_term_compact(&self.arena, wthm.concl)),
                        expected_type: None,
                        actual_type: None,
                    });
                };
                let pred_ty = self.type_of(pred)?;
                let (rep_ty, cod) = self.arena.dest_fun(pred_ty).map_err(|_| StepDiagError {
                    error: "NotFunctionType (DefType predicate is not a function)".to_owned(),
                    expected_term: None,
                    actual_term: Some(format_hol_term_compact(&self.arena, pred)),
                    expected_type: Some("rep -> bool".to_owned()),
                    actual_type: Some(format_hol_type_compact(&self.arena, pred_ty)),
                })?;
                if cod != self.arena.ty_bool() {
                    return Err(StepDiagError {
                        error: "NotBool (DefType predicate codomain must be bool)".to_owned(),
                        expected_term: None,
                        actual_term: Some(format_hol_term_compact(&self.arena, pred)),
                        expected_type: Some("bool".to_owned()),
                        actual_type: Some(format_hol_type_compact(&self.arena, cod)),
                    });
                }
                if self.arena.terms.has_fvar(pred) {
                    return Err(StepDiagError::msg("NonClosedDef"));
                }
                if self.arena.terms.max_tyvar(pred) >= i32::from(*ty_arity)
                    || self.arena.types.max_tyvar(rep_ty) >= i32::from(*ty_arity)
                {
                    return Err(StepDiagError::msg("FreeTypeVarInDef"));
                }
                self.type_arities.insert(*ty_id, *ty_arity);
                let ty_args: Vec<TypeId> = (0..*ty_arity).map(|v| self.arena.ty_var(v)).collect();
                let new_ty = self.arena.ty_app(*ty_id, ty_args.clone());
                let abs_ty = self.arena.ty_fun(rep_ty, new_ty);
                let rep_fn_ty = self.arena.ty_fun(new_ty, rep_ty);
                self.consts.insert(
                    *abs_id,
                    ConstSig {
                        ty_arity: *ty_arity,
                        ty: abs_ty,
                    },
                );
                self.consts.insert(
                    *rep_id,
                    ConstSig {
                        ty_arity: *ty_arity,
                        ty: rep_fn_ty,
                    },
                );
                let abs_c = self.arena.mk_const(*abs_id, ty_args.clone());
                let rep_c = self.arena.mk_const(*rep_id, ty_args);
                let a0 = self.arena.mk_bvar(0, new_ty);
                let rep_a = self.arena.mk_app(rep_c, a0);
                let abs_rep_a = self.arena.mk_app(abs_c, rep_a);
                let lhs = self.arena.mk_abs(new_ty, abs_rep_a);
                let rhs = self.arena.mk_abs(new_ty, a0);
                let id_ty = self.arena.ty_fun(new_ty, new_ty);
                let abs_rep_concl = self.arena.mk_eq_typed(id_ty, lhs, rhs);

                let r0 = self.arena.mk_bvar(0, rep_ty);
                let p_r = self.arena.mk_app(pred, r0);
                let abs_r = self.arena.mk_app(abs_c, r0);
                let rep_abs_r = self.arena.mk_app(rep_c, abs_r);
                let eq_r = self.arena.mk_eq_typed(rep_ty, rep_abs_r, r0);
                let ra_lhs = self.arena.mk_abs(rep_ty, p_r);
                let ra_rhs = self.arena.mk_abs(rep_ty, eq_r);
                let ra_concl = self.arena.mk_eq_typed(pred_ty, ra_lhs, ra_rhs);
                if let Ok(ra_hash) = hash_thm_concl(&self.arena, ra_concl) {
                    self.thms.entry(ra_hash).or_insert(ShadowThm {
                        hyps: Vec::new(),
                        concl: ra_concl,
                    });
                }
                Ok(ShadowThm {
                    hyps: wthm.hyps,
                    concl: abs_rep_concl,
                })
            }
            ProofOp::FoundationalAxiom(kind) => {
                if let Some(&cached) = self.aux_axiom_cache.get(kind) {
                    return Ok(ShadowThm {
                        hyps: Vec::new(),
                        concl: cached,
                    });
                }
                let (_, thm) = self
                    .aux_kernel
                    .verify_ops(&[ProofOp::FoundationalAxiom(*kind)])
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                let src_concl = thm.concl;
                let mut aux_ty_map = HashMap::new();
                let mut aux_tm_map = HashMap::new();
                let concl = import_term_nocache(
                    self.aux_kernel.arena(),
                    &mut self.arena,
                    src_concl,
                    &mut aux_ty_map,
                    &mut aux_tm_map,
                )
                .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                self.aux_axiom_cache.insert(*kind, concl);
                Ok(ShadowThm {
                    hyps: Vec::new(),
                    concl,
                })
            }
            ProofOp::RefThm(hash) => {
                if let Some(st) = self.thms.get(hash).cloned() {
                    return Ok(st);
                }
                let Some(core) = self.core_ctx else {
                    return Err(StepDiagError::msg(format!(
                        "UnknownThm({}) (no CAS context loaded)",
                        to_hex(hash)
                    )));
                };
                let Some(stored) = core.kernel().get_thm(hash) else {
                    return Err(StepDiagError::msg(format!("UnknownThm({})", to_hex(hash))));
                };
                if !stored.hyps.is_empty() {
                    return Err(StepDiagError::msg("UnclosedHypotheses in referenced thm"));
                }
                let concl = self
                    .import_term_from(core.kernel().arena(), stored.concl, true)
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                let st = ShadowThm {
                    hyps: Vec::new(),
                    concl,
                };
                self.thms.insert(*hash, st.clone());
                self.used_external_ctx = true;
                Ok(st)
            }
            ProofOp::WasmEval { wasm_hash, .. }
            | ProofOp::WasmBridge {
                module_hash: wasm_hash,
                ..
            }
            | ProofOp::WasmBytes {
                module_hash: wasm_hash,
            }
            | ProofOp::WasmStepRefl {
                module_hash: wasm_hash,
                ..
            } => {
                self.ensure_aux_wasm(*wasm_hash)?;
                let (_, thm) = self
                    .aux_kernel
                    .verify_ops(std::slice::from_ref(op))
                    .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                let mut aux_ty_map = HashMap::new();
                let mut aux_tm_map = HashMap::new();
                let concl = import_term_nocache(
                    self.aux_kernel.arena(),
                    &mut self.arena,
                    thm.concl,
                    &mut aux_ty_map,
                    &mut aux_tm_map,
                )
                .map_err(|e| StepDiagError::msg(format!("{e:?}")))?;
                Ok(ShadowThm {
                    hyps: Vec::new(),
                    concl,
                })
            }
        }
    }
}

fn import_type_nocache(
    src: &HolArena,
    dst: &mut HolArena,
    ty: TypeId,
    ty_map: &mut HashMap<TypeId, TypeId>,
) -> Result<TypeId, HolError> {
    if let Some(&mapped) = ty_map.get(&ty) {
        return Ok(mapped);
    }
    let mapped = match src.types.get(ty)?.clone() {
        TypeKind::Var(v) => dst.ty_var(v),
        TypeKind::App(ctor, args) => {
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                nargs.push(import_type_nocache(src, dst, a, ty_map)?);
            }
            if ctor == TY_FUN && nargs.len() == 2 {
                dst.ty_fun(nargs[0], nargs[1])
            } else {
                dst.ty_app(ctor, nargs)
            }
        }
    };
    ty_map.insert(ty, mapped);
    Ok(mapped)
}

fn import_term_nocache(
    src: &HolArena,
    dst: &mut HolArena,
    tm: TermId,
    ty_map: &mut HashMap<TypeId, TypeId>,
    tm_map: &mut HashMap<TermId, TermId>,
) -> Result<TermId, HolError> {
    if let Some(&mapped) = tm_map.get(&tm) {
        return Ok(mapped);
    }
    let mapped = match src.terms.get(tm)?.clone() {
        TermKind::BVar(i, ty) => {
            let nty = import_type_nocache(src, dst, ty, ty_map)?;
            dst.mk_bvar(i, nty)
        }
        TermKind::FVar(id, ty) => {
            let nty = import_type_nocache(src, dst, ty, ty_map)?;
            dst.mk_fvar(id, nty)
        }
        TermKind::Const(id, args) => {
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                nargs.push(import_type_nocache(src, dst, a, ty_map)?);
            }
            if nargs.is_empty() {
                dst.mk_const0(id)
            } else if id == CONST_EQ && nargs.len() == 1 {
                dst.mk_eq_const(nargs[0])
            } else {
                dst.mk_const(id, nargs)
            }
        }
        TermKind::App(f, a) => {
            let nf = import_term_nocache(src, dst, f, ty_map, tm_map)?;
            let na = import_term_nocache(src, dst, a, ty_map, tm_map)?;
            dst.mk_app(nf, na)
        }
        TermKind::Abs(ty, b) => {
            let nty = import_type_nocache(src, dst, ty, ty_map)?;
            let nb = import_term_nocache(src, dst, b, ty_map, tm_map)?;
            dst.mk_abs(nty, nb)
        }
        TermKind::HashLit(h) => dst.intern_term(TermKind::HashLit(h)),
        TermKind::BytesLit(b) => dst.intern_bytes(&b),
        TermKind::U32Lit(v) => dst.intern_term(TermKind::U32Lit(v)),
        TermKind::U64Lit(v) => dst.intern_term(TermKind::U64Lit(v)),
        TermKind::OutcomeLit(o) => dst.intern_term(TermKind::OutcomeLit(o)),
    };
    tm_map.insert(tm, mapped);
    Ok(mapped)
}

fn diagnose_holb_bytes(bytes: &[u8], core_ctx: Option<&Core>) -> HolbDiagnoseReport {
    let context_thms_loaded = core_ctx.map_or(0, |c| c.entries().len());
    let mut stepper = ShadowHolStepper::new(core_ctx);
    let ops = match decode_holb(&mut stepper.arena, bytes) {
        Ok(ops) => ops,
        Err(e) => {
            return HolbDiagnoseReport {
                schema_version: DIAGNOSE_SCHEMA_VERSION,
                ok: false,
                total_ops: 0,
                failing_op_index: None,
                failing_op_name: None,
                error: Some(format!("decode_holb failed: {e:?}")),
                expected_term: None,
                actual_term: None,
                expected_type: None,
                actual_type: None,
                context_thms_loaded,
                stack_depth: 0,
                thm_hash: None,
                canonical_statement: None,
            };
        }
    };

    if ops.is_empty() {
        return HolbDiagnoseReport {
            schema_version: DIAGNOSE_SCHEMA_VERSION,
            ok: false,
            total_ops: 0,
            failing_op_index: Some(0),
            failing_op_name: None,
            error: Some("EmptyProof".to_owned()),
            expected_term: None,
            actual_term: None,
            expected_type: None,
            actual_type: None,
            context_thms_loaded,
            stack_depth: 0,
            thm_hash: None,
            canonical_statement: None,
        };
    }

    for (idx, op) in ops.iter().enumerate() {
        match stepper.step_op(op) {
            Ok(st) => stepper.steps.push(st),
            Err(diag) => {
                return HolbDiagnoseReport {
                    schema_version: DIAGNOSE_SCHEMA_VERSION,
                    ok: false,
                    total_ops: ops.len(),
                    failing_op_index: Some(idx),
                    failing_op_name: Some(proof_op_name(op).to_owned()),
                    error: Some(diag.error),
                    expected_term: diag.expected_term,
                    actual_term: diag.actual_term,
                    expected_type: diag.expected_type,
                    actual_type: diag.actual_type,
                    context_thms_loaded,
                    stack_depth: stepper.steps.len(),
                    thm_hash: None,
                    canonical_statement: None,
                };
            }
        }
    }

    let Some(last) = stepper.steps.last().cloned() else {
        return HolbDiagnoseReport {
            schema_version: DIAGNOSE_SCHEMA_VERSION,
            ok: false,
            total_ops: ops.len(),
            failing_op_index: Some(0),
            failing_op_name: None,
            error: Some("EmptyProof".to_owned()),
            expected_term: None,
            actual_term: None,
            expected_type: None,
            actual_type: None,
            context_thms_loaded,
            stack_depth: 0,
            thm_hash: None,
            canonical_statement: None,
        };
    };

    if !last.hyps.is_empty() {
        let last_idx = ops.len().saturating_sub(1);
        return HolbDiagnoseReport {
            schema_version: DIAGNOSE_SCHEMA_VERSION,
            ok: false,
            total_ops: ops.len(),
            failing_op_index: Some(last_idx),
            failing_op_name: ops.last().map(|o| proof_op_name(o).to_owned()),
            error: Some(format!(
                "UnclosedHypotheses ({} remaining hypothesis)",
                last.hyps.len()
            )),
            expected_term: Some("(empty hypotheses)".to_owned()),
            actual_term: Some(format_hol_term_compact(&stepper.arena, last.hyps[0])),
            expected_type: None,
            actual_type: None,
            context_thms_loaded,
            stack_depth: stepper.steps.len(),
            thm_hash: None,
            canonical_statement: None,
        };
    }

    let thm_hash = match hash_thm_concl(&stepper.arena, last.concl) {
        Ok(h) => h,
        Err(e) => {
            return HolbDiagnoseReport {
                schema_version: DIAGNOSE_SCHEMA_VERSION,
                ok: false,
                total_ops: ops.len(),
                failing_op_index: Some(ops.len().saturating_sub(1)),
                failing_op_name: ops.last().map(|o| proof_op_name(o).to_owned()),
                error: Some(format!("hash_thm_concl failed: {e:?}")),
                expected_term: None,
                actual_term: None,
                expected_type: None,
                actual_type: None,
                context_thms_loaded,
                stack_depth: stepper.steps.len(),
                thm_hash: None,
                canonical_statement: None,
            };
        }
    };

    if !stepper.used_external_ctx {
        let mut check_core = Core::in_memory();
        if let Err(e) = check_core.admit(bytes, holw_core::relation::Relationship::Theorem) {
            return HolbDiagnoseReport {
                schema_version: DIAGNOSE_SCHEMA_VERSION,
                ok: false,
                total_ops: ops.len(),
                failing_op_index: Some(ops.len().saturating_sub(1)),
                failing_op_name: ops.last().map(|o| proof_op_name(o).to_owned()),
                error: Some(format!("core.admit cross-check failed: {e}")),
                expected_term: None,
                actual_term: None,
                expected_type: None,
                actual_type: None,
                context_thms_loaded,
                stack_depth: stepper.steps.len(),
                thm_hash: None,
                canonical_statement: None,
            };
        }
    }

    HolbDiagnoseReport {
        schema_version: DIAGNOSE_SCHEMA_VERSION,
        ok: true,
        total_ops: ops.len(),
        failing_op_index: None,
        failing_op_name: None,
        error: None,
        expected_term: None,
        actual_term: None,
        expected_type: None,
        actual_type: None,
        context_thms_loaded,
        stack_depth: stepper.steps.len(),
        thm_hash: Some(thm_hash),
        canonical_statement: Some(format_hol_term_compact(&stepper.arena, last.concl)),
    }
}

fn wchk_error_report(
    checker_id: Option<u32>,
    checker_hash: Option<Hash>,
    fuel_limit: u64,
    error: String,
) -> WchkDiagnoseReport {
    WchkDiagnoseReport {
        schema_version: DIAGNOSE_SCHEMA_VERSION,
        ok: false,
        checker_id,
        checker_hash,
        failing_pc: None,
        failing_func_idx: None,
        failing_opcode: None,
        return_code: None,
        trap: None,
        steps_executed: 0,
        fuel_used: 0,
        fuel_limit,
        stack: Vec::new(),
        memory_diff: Vec::new(),
        memory_diff_truncated: 0,
        thm_hash: None,
        canonical_statement: None,
        error: Some(error),
    }
}

fn diagnose_wchk_bytes(
    bytes: &[u8],
    core_ctx: Option<&Core>,
    checker_hash_override: Option<Hash>,
) -> WchkDiagnoseReport {
    let mut stepper = ShadowHolStepper::new(core_ctx);
    let decoded = match decode_wchk(&mut stepper.arena, bytes) {
        Ok(d) => d,
        Err(e) => {
            return wchk_error_report(
                None,
                checker_hash_override,
                0,
                format!("decode_wchk failed: {e:?}"),
            );
        }
    };

    let Some(core) = core_ctx else {
        return wchk_error_report(
            Some(decoded.checker_id),
            checker_hash_override,
            decoded.fuel,
            "CAS context (--cas) required to resolve WCHK checker module".to_owned(),
        );
    };

    let (resolved_checker_id, resolved_checker_hash) = match checker_hash_override {
        Some(h) => {
            let cid = resolve_checker_id_by_hash(core, &h).unwrap_or(decoded.checker_id);
            (cid, h)
        }
        None => {
            let Some(reg) = core.get_checker(decoded.checker_id) else {
                return wchk_error_report(
                    Some(decoded.checker_id),
                    None,
                    decoded.fuel,
                    format!("unregistered checker_id {}", decoded.checker_id),
                );
            };
            if reg.checker_id == 0 {
                return wchk_error_report(
                    Some(decoded.checker_id),
                    None,
                    decoded.fuel,
                    "checker_id 0 is native K_0, not a Wasm checker".to_owned(),
                );
            }
            let by_hash = resolve_checker_by_hash(core, &reg.checker_hash);
            let cid = by_hash.map_or(reg.checker_id, |r| r.checker_id);
            (cid, reg.checker_hash)
        }
    };

    let wasm_bytes = match core.get_wasm(&resolved_checker_hash) {
        Ok(b) => b,
        Err(e) => {
            return wchk_error_report(
                Some(resolved_checker_id),
                Some(resolved_checker_hash),
                decoded.fuel,
                format!("failed to load checker wasm {}: {e}", to_hex(&resolved_checker_hash)),
            );
        }
    };

    if stepper.arena.terms.bvar_depth(decoded.claim) != 0 {
        return wchk_error_report(
            Some(resolved_checker_id),
            Some(resolved_checker_hash),
            decoded.fuel,
            "WCHK claim contains dangling bound variable".to_owned(),
        );
    }
    if stepper.arena.terms.has_fvar(decoded.claim) {
        return wchk_error_report(
            Some(resolved_checker_id),
            Some(resolved_checker_hash),
            decoded.fuel,
            "WCHK claim contains free variables".to_owned(),
        );
    }
    match stepper.type_of(decoded.claim) {
        Ok(ty) if ty == stepper.arena.ty_bool() => {}
        Ok(ty) => {
            return wchk_error_report(
                Some(resolved_checker_id),
                Some(resolved_checker_hash),
                decoded.fuel,
                format!(
                    "WCHK claim has non-bool type {}",
                    format_hol_type_compact(&stepper.arena, ty)
                ),
            );
        }
        Err(diag) => {
            return wchk_error_report(
                Some(resolved_checker_id),
                Some(resolved_checker_hash),
                decoded.fuel,
                format!("WCHK claim typecheck failed: {}", diag.error),
            );
        }
    }

    let claim_bytes = match encode_term_canonical(&stepper.arena, decoded.claim) {
        Ok(b) => b,
        Err(e) => {
            return wchk_error_report(
                Some(resolved_checker_id),
                Some(resolved_checker_hash),
                decoded.fuel,
                format!("encode_term_canonical failed: {e:?}"),
            );
        }
    };
    let claim_hash = match hash_thm_concl(&stepper.arena, decoded.claim) {
        Ok(h) => h,
        Err(e) => {
            return wchk_error_report(
                Some(resolved_checker_id),
                Some(resolved_checker_hash),
                decoded.fuel,
                format!("hash_thm_concl failed: {e:?}"),
            );
        }
    };
    let canonical_statement = format_hol_term_compact(&stepper.arena, decoded.claim);
    let vm_input = build_checker_vm_input(&claim_hash, &claim_bytes, decoded.cert_bytes);

    let det_mod = match parse_det_wasm(&wasm_bytes) {
        Ok(m) => m,
        Err(e) => {
            return wchk_error_report(
                Some(resolved_checker_id),
                Some(resolved_checker_hash),
                decoded.fuel,
                format!("parse_det_wasm failed: {e:?}"),
            );
        }
    };
    let diag_mod = match parse_diag_wasm(&wasm_bytes) {
        Ok(m) => m,
        Err(e) => {
            return wchk_error_report(
                Some(resolved_checker_id),
                Some(resolved_checker_hash),
                decoded.fuel,
                format!("diag wasm parse failed: {e:?}"),
            );
        }
    };

    let core_mem_cfg = core.kernel().vm_mem_config();
    let mem_cfg = VmMemoryConfig {
        max_mem_pages: core_mem_cfg.max_mem_pages,
        page_alloc_fuel: core_mem_cfg.page_alloc_fuel,
    };
    let trace = step_diag_vm(&diag_mod, &vm_input, decoded.fuel, mem_cfg);
    let det_run = eval_module_bytes_with_config(&det_mod, &vm_input, decoded.fuel, mem_cfg);
    if trace.outcome != det_run.outcome || trace.fuel_used != det_run.fuel_used {
        return wchk_error_report(
            Some(resolved_checker_id),
            Some(resolved_checker_hash),
            decoded.fuel,
            format!(
                "diag DetVm stepper parity mismatch: trace={:?}/{} vs det={:?}/{}",
                trace.outcome, trace.fuel_used, det_run.outcome, det_run.fuel_used
            ),
        );
    }

    match trace.outcome {
        VmOutcome::Ok(Some(Val::I32(1))) => WchkDiagnoseReport {
            schema_version: DIAGNOSE_SCHEMA_VERSION,
            ok: true,
            checker_id: Some(resolved_checker_id),
            checker_hash: Some(resolved_checker_hash),
            failing_pc: None,
            failing_func_idx: None,
            failing_opcode: None,
            return_code: Some(1),
            trap: None,
            steps_executed: trace.steps_executed,
            fuel_used: trace.fuel_used,
            fuel_limit: decoded.fuel,
            stack: trace.stack,
            memory_diff: trace.memory_diff,
            memory_diff_truncated: trace.memory_diff_truncated,
            thm_hash: Some(claim_hash),
            canonical_statement: Some(canonical_statement),
            error: None,
        },
        VmOutcome::Ok(Some(Val::I32(code))) => {
            let signed = code as i32;
            let err_msg = if code == 2 {
                format!("checker {resolved_checker_id} returned Fallback (2)")
            } else {
                format!("checker {resolved_checker_id} returned Reject ({signed})")
            };
            WchkDiagnoseReport {
                schema_version: DIAGNOSE_SCHEMA_VERSION,
                ok: false,
                checker_id: Some(resolved_checker_id),
                checker_hash: Some(resolved_checker_hash),
                failing_pc: trace.last_pc,
                failing_func_idx: trace.last_func_idx,
                failing_opcode: trace.last_opcode,
                return_code: Some(signed),
                trap: None,
                steps_executed: trace.steps_executed,
                fuel_used: trace.fuel_used,
                fuel_limit: decoded.fuel,
                stack: trace.stack,
                memory_diff: trace.memory_diff,
                memory_diff_truncated: trace.memory_diff_truncated,
                thm_hash: None,
                canonical_statement: Some(canonical_statement),
                error: Some(err_msg),
            }
        }
        VmOutcome::Trap(trap) => WchkDiagnoseReport {
            schema_version: DIAGNOSE_SCHEMA_VERSION,
            ok: false,
            checker_id: Some(resolved_checker_id),
            checker_hash: Some(resolved_checker_hash),
            failing_pc: trace.last_pc,
            failing_func_idx: trace.last_func_idx,
            failing_opcode: trace.last_opcode,
            return_code: None,
            trap: Some(format!("{trap:?}")),
            steps_executed: trace.steps_executed,
            fuel_used: trace.fuel_used,
            fuel_limit: decoded.fuel,
            stack: trace.stack,
            memory_diff: trace.memory_diff,
            memory_diff_truncated: trace.memory_diff_truncated,
            thm_hash: None,
            canonical_statement: Some(canonical_statement),
            error: Some(format!("checker trapped: {trap:?}")),
        },
        other => WchkDiagnoseReport {
            schema_version: DIAGNOSE_SCHEMA_VERSION,
            ok: false,
            checker_id: Some(resolved_checker_id),
            checker_hash: Some(resolved_checker_hash),
            failing_pc: trace.last_pc,
            failing_func_idx: trace.last_func_idx,
            failing_opcode: trace.last_opcode,
            return_code: None,
            trap: None,
            steps_executed: trace.steps_executed,
            fuel_used: trace.fuel_used,
            fuel_limit: decoded.fuel,
            stack: trace.stack,
            memory_diff: trace.memory_diff,
            memory_diff_truncated: trace.memory_diff_truncated,
            thm_hash: None,
            canonical_statement: Some(canonical_statement),
            error: Some(format!("checker returned invalid outcome: {other:?}")),
        },
    }
}

#[derive(Clone, Copy)]
struct DiagFuncType {
    params_start: u32,
    params_len: u16,
    result: Option<ValType>,
}

#[derive(Clone, Copy)]
struct DiagGlobalDef {
    mutable: bool,
    init: Val,
}

#[derive(Clone)]
struct DiagDataSegment {
    offset: usize,
    bytes: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiagExportKind {
    Func,
    Table,
    Memory,
    Global,
}

#[derive(Clone)]
struct DiagExport {
    name: String,
    kind: DiagExportKind,
    index: u32,
}

#[derive(Clone, Copy)]
enum DiagLoadKind {
    I32,
    I64,
    I32S8,
    I32U8,
    I32S16,
    I32U16,
    I64S8,
    I64U8,
    I64S16,
    I64U16,
    I64S32,
    I64U32,
    V128,
}

impl DiagLoadKind {
    const fn mnemonic(self) -> &'static str {
        match self {
            Self::I32 => "i32.load",
            Self::I64 => "i64.load",
            Self::I32S8 => "i32.load8_s",
            Self::I32U8 => "i32.load8_u",
            Self::I32S16 => "i32.load16_s",
            Self::I32U16 => "i32.load16_u",
            Self::I64S8 => "i64.load8_s",
            Self::I64U8 => "i64.load8_u",
            Self::I64S16 => "i64.load16_s",
            Self::I64U16 => "i64.load16_u",
            Self::I64S32 => "i64.load32_s",
            Self::I64U32 => "i64.load32_u",
            Self::V128 => "v128.load",
        }
    }
}

#[derive(Clone, Copy)]
enum DiagStoreKind {
    I32,
    I64,
    I32_8,
    I32_16,
    I64_8,
    I64_16,
    I64_32,
    V128,
}

impl DiagStoreKind {
    const fn mnemonic(self) -> &'static str {
        match self {
            Self::I32 => "i32.store",
            Self::I64 => "i64.store",
            Self::I32_8 => "i32.store8",
            Self::I32_16 => "i32.store16",
            Self::I64_8 => "i64.store8",
            Self::I64_16 => "i64.store16",
            Self::I64_32 => "i64.store32",
            Self::V128 => "v128.store",
        }
    }
}

#[derive(Clone, Copy)]
enum DiagSimdOp {
    I32x4Splat,
    I32x4ExtractLane(u8),
    I32x4ReplaceLane(u8),
    I32x4Eq,
    I32x4Ne,
    I32x4LtS,
    I32x4LtU,
    V128Not,
    V128And,
    V128Or,
    V128Xor,
    V128Bitselect,
    I32x4Shl,
    I32x4ShrS,
    I32x4ShrU,
    I32x4Add,
    I32x4Sub,
    I32x4Mul,
}

impl DiagSimdOp {
    const fn mnemonic(self) -> &'static str {
        match self {
            Self::I32x4Splat => "i32x4.splat",
            Self::I32x4ExtractLane(_) => "i32x4.extract_lane",
            Self::I32x4ReplaceLane(_) => "i32x4.replace_lane",
            Self::I32x4Eq => "i32x4.eq",
            Self::I32x4Ne => "i32x4.ne",
            Self::I32x4LtS => "i32x4.lt_s",
            Self::I32x4LtU => "i32x4.lt_u",
            Self::V128Not => "v128.not",
            Self::V128And => "v128.and",
            Self::V128Or => "v128.or",
            Self::V128Xor => "v128.xor",
            Self::V128Bitselect => "v128.bitselect",
            Self::I32x4Shl => "i32x4.shl",
            Self::I32x4ShrS => "i32x4.shr_s",
            Self::I32x4ShrU => "i32x4.shr_u",
            Self::I32x4Add => "i32x4.add",
            Self::I32x4Sub => "i32x4.sub",
            Self::I32x4Mul => "i32x4.mul",
        }
    }
}

#[derive(Clone, Copy)]
enum DiagOp {
    Unreachable,
    Nop,
    Block { end_pc: u32, result: Option<ValType> },
    Loop { result: Option<ValType> },
    If { else_pc: u32, end_pc: u32, result: Option<ValType> },
    Else { end_pc: u32 },
    End,
    Br(u32),
    BrIf(u32),
    BrTable { start: u32, len: u32, default: u32 },
    Return,
    Call(u32),
    CallIndirect(u32),
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    Load(DiagLoadKind, u32),
    Store(DiagStoreKind, u32),
    MemSize,
    MemGrow,
    MemCopy,
    MemFill,
    I32Const(u32),
    I64Const(u64),
    V128Const(u32),
    Alu(AluOp),
    Simd(DiagSimdOp),
}

impl DiagOp {
    fn mnemonic(self) -> String {
        match self {
            Self::Unreachable => "unreachable".to_owned(),
            Self::Nop => "nop".to_owned(),
            Self::Block { .. } => "block".to_owned(),
            Self::Loop { .. } => "loop".to_owned(),
            Self::If { .. } => "if".to_owned(),
            Self::Else { .. } => "else".to_owned(),
            Self::End => "end".to_owned(),
            Self::Br(d) => format!("br {d}"),
            Self::BrIf(d) => format!("br_if {d}"),
            Self::BrTable { .. } => "br_table".to_owned(),
            Self::Return => "return".to_owned(),
            Self::Call(f) => format!("call {f}"),
            Self::CallIndirect(t) => format!("call_indirect {t}"),
            Self::Drop => "drop".to_owned(),
            Self::Select => "select".to_owned(),
            Self::LocalGet(i) => format!("local.get {i}"),
            Self::LocalSet(i) => format!("local.set {i}"),
            Self::LocalTee(i) => format!("local.tee {i}"),
            Self::GlobalGet(i) => format!("global.get {i}"),
            Self::GlobalSet(i) => format!("global.set {i}"),
            Self::Load(k, off) => format!("{} offset={off}", k.mnemonic()),
            Self::Store(k, off) => format!("{} offset={off}", k.mnemonic()),
            Self::MemSize => "memory.size".to_owned(),
            Self::MemGrow => "memory.grow".to_owned(),
            Self::MemCopy => "memory.copy".to_owned(),
            Self::MemFill => "memory.fill".to_owned(),
            Self::I32Const(v) => format!("i32.const {v}"),
            Self::I64Const(v) => format!("i64.const {v}"),
            Self::V128Const(_) => "v128.const".to_owned(),
            Self::Alu(a) => ALU_TABLE
                .iter()
                .find(|s| s.op == a)
                .map_or_else(|| format!("{a:?}"), |s| s.sym_name.to_owned()),
            Self::Simd(s) => s.mnemonic().to_owned(),
        }
    }
}

#[derive(Clone, Copy)]
struct DiagCompiledFunc {
    type_idx: u32,
    ops_start: u32,
    ops_len: u32,
    locals_start: u32,
    locals_len: u16,
}

struct DiagModule {
    types: Vec<DiagFuncType>,
    type_params: Vec<ValType>,
    funcs: Vec<DiagCompiledFunc>,
    func_locals: Vec<ValType>,
    ops: Vec<DiagOp>,
    br_tables: Vec<u32>,
    v128_consts: Vec<[u8; 16]>,
    globals: Vec<DiagGlobalDef>,
    exports: Vec<DiagExport>,
    table: Vec<Option<u32>>,
    has_memory: bool,
    mem_min: u32,
    mem_max: u32,
    data_segments: Vec<DiagDataSegment>,
}

impl DiagModule {
    fn params_of(&self, ft: DiagFuncType) -> &[ValType] {
        let s = ft.params_start as usize;
        &self.type_params[s..s + ft.params_len as usize]
    }

    fn ops_of(&self, f: DiagCompiledFunc) -> &[DiagOp] {
        let s = f.ops_start as usize;
        &self.ops[s..s + f.ops_len as usize]
    }

    fn locals_of(&self, f: DiagCompiledFunc) -> &[ValType] {
        let s = f.locals_start as usize;
        &self.func_locals[s..s + f.locals_len as usize]
    }

    fn types_equal(&self, a: usize, b: usize) -> bool {
        let (ta, tb) = (self.types[a], self.types[b]);
        ta.result == tb.result && self.params_of(ta) == self.params_of(tb)
    }
}

struct WasmReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WasmReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn read_u8(&mut self) -> Result<u8, ParseError> {
        let b = *self.bytes.get(self.pos).ok_or(ParseError::UnexpectedEof)?;
        self.pos += 1;
        Ok(b)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ParseError> {
        let end = self.pos.checked_add(len).ok_or(ParseError::UnexpectedEof)?;
        if end > self.bytes.len() {
            return Err(ParseError::UnexpectedEof);
        }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn read_u32(&mut self) -> Result<u32, ParseError> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 {
            return Ok(u32::from(b0));
        }
        let mut res = u32::from(b0 & 0x7f);
        let mut shift = 7u32;
        for _ in 1..5 {
            let b = self.read_u8()?;
            res |= u32::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(res);
            }
            shift += 7;
        }
        Err(ParseError::BadModule("u32 leb128 too long"))
    }

    fn read_signed(&mut self, bits: u32) -> Result<i64, ParseError> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 {
            let mut v = u64::from(b0 & 0x7f);
            if b0 & 0x40 != 0 {
                v |= !0u64 << 7;
            }
            return Ok(v as i64);
        }
        let max_bytes = bits.div_ceil(7);
        let mut res = u64::from(b0 & 0x7f);
        let mut shift = 7u32;
        for _ in 1..max_bytes {
            let b = self.read_u8()?;
            res |= u64::from(b & 0x7f) << shift;
            shift += 7;
            if b & 0x80 == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0u64 << shift;
                }
                return Ok(res as i64);
            }
        }
        Err(ParseError::BadModule("signed leb128 too long"))
    }

    fn read_val_type(&mut self) -> Result<ValType, ParseError> {
        match self.read_u8()? {
            0x7f => Ok(ValType::I32),
            0x7e => Ok(ValType::I64),
            0x7b => Ok(ValType::V128),
            0x7d | 0x7c => Err(ParseError::ForbiddenFloat),
            _ => Err(ParseError::BadModule("unsupported value type")),
        }
    }

    fn read_limits(&mut self) -> Result<(u32, Option<u32>), ParseError> {
        match self.read_u8()? {
            0x00 => Ok((self.read_u32()?, None)),
            0x01 => Ok((self.read_u32()?, Some(self.read_u32()?))),
            _ => Err(ParseError::BadModule("invalid limits")),
        }
    }

    fn read_memarg(&mut self) -> Result<u32, ParseError> {
        let _align = self.read_u32()?;
        self.read_u32()
    }

    fn read_name(&mut self) -> Result<String, ParseError> {
        let len = self.read_u32()? as usize;
        std::str::from_utf8(self.read_slice(len)?)
            .map(str::to_owned)
            .map_err(|_| ParseError::BadModule("invalid utf8 name"))
    }
}

fn eval_diag_const_expr(
    r: &mut WasmReader<'_>,
    globals: &[DiagGlobalDef],
) -> Result<Val, ParseError> {
    let val = match r.read_u8()? {
        0x41 => Val::I32(r.read_signed(32)? as u32),
        0x42 => Val::I64(r.read_signed(64)? as u64),
        0x23 => {
            let idx = r.read_u32()? as usize;
            globals
                .get(idx)
                .ok_or(ParseError::BadModule("const global out of range"))?
                .init
        }
        0xfd => {
            let _sub = r.read_u32()?;
            let mut bytes = [0u8; 16];
            bytes.copy_from_slice(r.read_slice(16)?);
            Val::V128(bytes)
        }
        _ => return Err(ParseError::BadModule("unsupported const expr")),
    };
    let _end = r.read_u8()?;
    Ok(val)
}

#[derive(Clone, Copy)]
enum DiagCtrlKind {
    Func,
    Block,
    Loop,
    If,
}

#[derive(Clone, Copy)]
struct DiagCtrlFrame {
    kind: DiagCtrlKind,
    op_idx: usize,
    else_idx: Option<usize>,
    result: Option<ValType>,
}

fn read_diag_block_type(
    r: &mut WasmReader<'_>,
    types: &[DiagFuncType],
) -> Result<Option<ValType>, ParseError> {
    match r.read_u8()? {
        0x40 => Ok(None),
        0x7f => Ok(Some(ValType::I32)),
        0x7e => Ok(Some(ValType::I64)),
        0x7b => Ok(Some(ValType::V128)),
        _ => {
            r.pos -= 1;
            let idx = r.read_signed(33)?;
            let ft = types
                .get(idx as usize)
                .ok_or(ParseError::BadModule("block type out of range"))?;
            Ok(ft.result)
        }
    }
}

fn parse_diag_wasm(bytes: &[u8]) -> Result<DiagModule, ParseError> {
    if bytes.len() < 8 || &bytes[..8] != b"\0asm\x01\0\0\0" {
        return Err(ParseError::BadHeader);
    }
    let mut r = WasmReader::new(&bytes[8..]);
    let mut types = Vec::new();
    let mut type_params = Vec::new();
    let mut func_types = Vec::new();
    let mut funcs = Vec::new();
    let mut func_locals = Vec::new();
    let mut ops = Vec::new();
    let mut br_tables = Vec::new();
    let mut v128_consts = Vec::new();
    let mut globals = Vec::new();
    let mut exports = Vec::new();
    let mut table = Vec::new();
    let mut data_segments = Vec::new();
    let (mut has_memory, mut mem_min, mut mem_max) = (false, 0u32, 0u32);

    while !r.is_eof() {
        let sec_id = r.read_u8()?;
        let sec_len = r.read_u32()? as usize;
        let payload = r.read_slice(sec_len)?;
        if sec_id == 0 {
            continue;
        }
        let mut sr = WasmReader::new(payload);
        match sec_id {
            1 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    let _ = sr.read_u8()?;
                    let p_cnt = sr.read_u32()? as usize;
                    let params_start = type_params.len() as u32;
                    for _ in 0..p_cnt {
                        type_params.push(sr.read_val_type()?);
                    }
                    let r_cnt = sr.read_u32()? as usize;
                    let result = if r_cnt == 1 {
                        Some(sr.read_val_type()?)
                    } else {
                        None
                    };
                    types.push(DiagFuncType {
                        params_start,
                        params_len: p_cnt as u16,
                        result,
                    });
                }
            }
            3 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    func_types.push(sr.read_u32()?);
                }
            }
            4 => {
                let count = sr.read_u32()?;
                if count == 1 {
                    let _ = sr.read_u8()?;
                    let (min, _) = sr.read_limits()?;
                    table = vec![None; min as usize];
                }
            }
            5 => {
                let count = sr.read_u32()?;
                if count == 1 {
                    let (min, max) = sr.read_limits()?;
                    has_memory = true;
                    mem_min = min;
                    mem_max = max.map_or(MAX_MEM_PAGES, |m| m.min(MAX_MEM_PAGES));
                }
            }
            6 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    let _ty = sr.read_val_type()?;
                    let mutable = sr.read_u8()? == 0x01;
                    let init = eval_diag_const_expr(&mut sr, &globals)?;
                    globals.push(DiagGlobalDef { mutable, init });
                }
            }
            7 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    let name = sr.read_name()?;
                    let kind = match sr.read_u8()? {
                        0x00 => DiagExportKind::Func,
                        0x01 => DiagExportKind::Table,
                        0x02 => DiagExportKind::Memory,
                        0x03 => DiagExportKind::Global,
                        _ => return Err(ParseError::BadModule("invalid export kind")),
                    };
                    exports.push(DiagExport {
                        name,
                        kind,
                        index: sr.read_u32()?,
                    });
                }
            }
            9 => {
                for _ in 0..sr.read_u32()? {
                    let _ = sr.read_u32()?;
                    let Val::I32(off) = eval_diag_const_expr(&mut sr, &globals)? else {
                        return Err(ParseError::BadModule("element offset not i32"));
                    };
                    let n = sr.read_u32()? as usize;
                    for i in 0..n {
                        let fidx = sr.read_u32()?;
                        if let Some(slot) = table.get_mut(off as usize + i) {
                            *slot = Some(fidx);
                        }
                    }
                }
            }
            10 => {
                let count = sr.read_u32()? as usize;
                for &type_idx in func_types.iter().take(count) {
                    let body_len = sr.read_u32()? as usize;
                    let body = sr.read_slice(body_len)?;
                    let mut br = WasmReader::new(body);
                    let ft = types[type_idx as usize];
                    let locals_start = func_locals.len() as u32;
                    let mut local_cnt = 0usize;
                    for _ in 0..br.read_u32()? {
                        let rep = br.read_u32()? as usize;
                        let ty = br.read_val_type()?;
                        func_locals.resize(func_locals.len() + rep, ty);
                        local_cnt += rep;
                    }
                    let ops_start = ops.len();
                    let mut ctrl = vec![DiagCtrlFrame {
                        kind: DiagCtrlKind::Func,
                        op_idx: 0,
                        else_idx: None,
                        result: ft.result,
                    }];
                    while !ctrl.is_empty() {
                        let b = br.read_u8()?;
                        match b {
                            0x00 => ops.push(DiagOp::Unreachable),
                            0x01 => ops.push(DiagOp::Nop),
                            0x02..=0x04 => {
                                let res = read_diag_block_type(&mut br, &types)?;
                                let op_idx = ops.len() - ops_start;
                                let (kind, op) = match b {
                                    0x02 => (
                                        DiagCtrlKind::Block,
                                        DiagOp::Block {
                                            end_pc: 0,
                                            result: res,
                                        },
                                    ),
                                    0x03 => (DiagCtrlKind::Loop, DiagOp::Loop { result: res }),
                                    _ => (
                                        DiagCtrlKind::If,
                                        DiagOp::If {
                                            else_pc: 0,
                                            end_pc: 0,
                                            result: res,
                                        },
                                    ),
                                };
                                ops.push(op);
                                ctrl.push(DiagCtrlFrame {
                                    kind,
                                    op_idx,
                                    else_idx: None,
                                    result: res,
                                });
                            }
                            0x05 => {
                                if let Some(top) = ctrl.last_mut() {
                                    top.else_idx = Some(ops.len() - ops_start);
                                }
                                ops.push(DiagOp::Else { end_pc: 0 });
                            }
                            0x0b => {
                                let frame = ctrl
                                    .pop()
                                    .ok_or(ParseError::BadModule("unexpected end"))?;
                                let end_pc = (ops.len() - ops_start) as u32;
                                match frame.kind {
                                    DiagCtrlKind::Block => {
                                        ops[ops_start + frame.op_idx] = DiagOp::Block {
                                            end_pc,
                                            result: frame.result,
                                        };
                                    }
                                    DiagCtrlKind::If => {
                                        ops[ops_start + frame.op_idx] = DiagOp::If {
                                            else_pc: frame.else_idx.unwrap_or(0) as u32,
                                            end_pc,
                                            result: frame.result,
                                        };
                                        if let Some(ep) = frame.else_idx {
                                            ops[ops_start + ep] = DiagOp::Else { end_pc };
                                        }
                                    }
                                    DiagCtrlKind::Loop | DiagCtrlKind::Func => {}
                                }
                                ops.push(DiagOp::End);
                            }
                            0x0c => ops.push(DiagOp::Br(br.read_u32()?)),
                            0x0d => ops.push(DiagOp::BrIf(br.read_u32()?)),
                            0x0e => {
                                let cnt = br.read_u32()? as usize;
                                let start = br_tables.len() as u32;
                                for _ in 0..cnt {
                                    br_tables.push(br.read_u32()?);
                                }
                                let default = br.read_u32()?;
                                ops.push(DiagOp::BrTable {
                                    start,
                                    len: cnt as u32,
                                    default,
                                });
                            }
                            0x0f => ops.push(DiagOp::Return),
                            0x10 => ops.push(DiagOp::Call(br.read_u32()?)),
                            0x11 => {
                                let tidx = br.read_u32()?;
                                let _tbl = br.read_u32()?;
                                ops.push(DiagOp::CallIndirect(tidx));
                            }
                            0x1a => ops.push(DiagOp::Drop),
                            0x1b => ops.push(DiagOp::Select),
                            0x20 => ops.push(DiagOp::LocalGet(br.read_u32()?)),
                            0x21 => ops.push(DiagOp::LocalSet(br.read_u32()?)),
                            0x22 => ops.push(DiagOp::LocalTee(br.read_u32()?)),
                            0x23 => ops.push(DiagOp::GlobalGet(br.read_u32()?)),
                            0x24 => ops.push(DiagOp::GlobalSet(br.read_u32()?)),
                            0x28 | 0x29 | 0x2c..=0x35 => {
                                let kind = match b {
                                    0x28 => DiagLoadKind::I32,
                                    0x29 => DiagLoadKind::I64,
                                    0x2c => DiagLoadKind::I32S8,
                                    0x2d => DiagLoadKind::I32U8,
                                    0x2e => DiagLoadKind::I32S16,
                                    0x2f => DiagLoadKind::I32U16,
                                    0x30 => DiagLoadKind::I64S8,
                                    0x31 => DiagLoadKind::I64U8,
                                    0x32 => DiagLoadKind::I64S16,
                                    0x33 => DiagLoadKind::I64U16,
                                    0x34 => DiagLoadKind::I64S32,
                                    _ => DiagLoadKind::I64U32,
                                };
                                ops.push(DiagOp::Load(kind, br.read_memarg()?));
                            }
                            0x36 | 0x37 | 0x3a..=0x3e => {
                                let kind = match b {
                                    0x36 => DiagStoreKind::I32,
                                    0x37 => DiagStoreKind::I64,
                                    0x3a => DiagStoreKind::I32_8,
                                    0x3b => DiagStoreKind::I32_16,
                                    0x3c => DiagStoreKind::I64_8,
                                    0x3d => DiagStoreKind::I64_16,
                                    _ => DiagStoreKind::I64_32,
                                };
                                ops.push(DiagOp::Store(kind, br.read_memarg()?));
                            }
                            0x3f => {
                                let _ = br.read_u8()?;
                                ops.push(DiagOp::MemSize);
                            }
                            0x40 => {
                                let _ = br.read_u8()?;
                                ops.push(DiagOp::MemGrow);
                            }
                            0x41 => ops.push(DiagOp::I32Const(br.read_signed(32)? as u32)),
                            0x42 => ops.push(DiagOp::I64Const(br.read_signed(64)? as u64)),
                            0xfc => match br.read_u32()? {
                                0x0a => {
                                    let _ = br.read_u8()?;
                                    let _ = br.read_u8()?;
                                    ops.push(DiagOp::MemCopy);
                                }
                                0x0b => {
                                    let _ = br.read_u8()?;
                                    ops.push(DiagOp::MemFill);
                                }
                                _ => return Err(ParseError::ForbiddenExtension(0xfc)),
                            },
                            0xfd => {
                                let sub = br.read_u32()?;
                                match sub {
                                    0 => ops.push(DiagOp::Load(DiagLoadKind::V128, br.read_memarg()?)),
                                    11 => ops.push(DiagOp::Store(DiagStoreKind::V128, br.read_memarg()?)),
                                    12 => {
                                        let mut arr = [0u8; 16];
                                        arr.copy_from_slice(br.read_slice(16)?);
                                        let idx = v128_consts.len() as u32;
                                        v128_consts.push(arr);
                                        ops.push(DiagOp::V128Const(idx));
                                    }
                                    17 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4Splat)),
                                    27 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4ExtractLane(br.read_u8()?))),
                                    28 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4ReplaceLane(br.read_u8()?))),
                                    55 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4Eq)),
                                    56 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4Ne)),
                                    57 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4LtS)),
                                    58 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4LtU)),
                                    77 => ops.push(DiagOp::Simd(DiagSimdOp::V128Not)),
                                    78 => ops.push(DiagOp::Simd(DiagSimdOp::V128And)),
                                    80 => ops.push(DiagOp::Simd(DiagSimdOp::V128Or)),
                                    81 => ops.push(DiagOp::Simd(DiagSimdOp::V128Xor)),
                                    82 => ops.push(DiagOp::Simd(DiagSimdOp::V128Bitselect)),
                                    171 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4Shl)),
                                    172 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4ShrS)),
                                    173 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4ShrU)),
                                    174 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4Add)),
                                    177 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4Sub)),
                                    181 => ops.push(DiagOp::Simd(DiagSimdOp::I32x4Mul)),
                                    _ => return Err(ParseError::ForbiddenExtension(0xfd)),
                                }
                            }
                            other => {
                                let alu = decode_alu(other)
                                    .ok_or(ParseError::UnsupportedOpcode(other))?;
                                ops.push(DiagOp::Alu(alu));
                            }
                        }
                    }
                    funcs.push(DiagCompiledFunc {
                        type_idx,
                        ops_start: ops_start as u32,
                        ops_len: (ops.len() - ops_start) as u32,
                        locals_start,
                        locals_len: local_cnt as u16,
                    });
                }
            }
            11 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    let _ = sr.read_u32()?;
                    let Val::I32(off) = eval_diag_const_expr(&mut sr, &globals)? else {
                        return Err(ParseError::BadModule("data offset not i32"));
                    };
                    let len = sr.read_u32()? as usize;
                    let raw = sr.read_slice(len)?;
                    data_segments.push(DiagDataSegment {
                        offset: off as usize,
                        bytes: raw.to_vec(),
                    });
                }
            }
            other => return Err(ParseError::UnsupportedSection(other)),
        }
    }

    Ok(DiagModule {
        types,
        type_params,
        funcs,
        func_locals,
        ops,
        br_tables,
        v128_consts,
        globals,
        exports,
        table,
        has_memory,
        mem_min,
        mem_max,
        data_segments,
    })
}

#[derive(Clone, Copy)]
struct DiagLabel {
    target_pc: u32,
    stack_height: u32,
    br_type: Option<ValType>,
    result_type: Option<ValType>,
    is_loop: bool,
}

#[derive(Clone, Copy)]
struct DiagFrame {
    func_idx: u32,
    pc: u32,
    locals_base: u32,
    label_base: u32,
    stack_base: u32,
}

struct DiagVmTrace {
    outcome: VmOutcome,
    fuel_used: u64,
    steps_executed: u64,
    last_func_idx: Option<u32>,
    last_pc: Option<u32>,
    last_opcode: Option<String>,
    stack: Vec<String>,
    memory_diff: Vec<MemoryDiffRange>,
    memory_diff_truncated: usize,
}

fn format_val(v: Val) -> String {
    match v {
        Val::I32(x) => format!("i32:{x}"),
        Val::I64(x) => format!("i64:{x}"),
        Val::V128(b) => {
            let mut s = String::from("v128:");
            for byte in b {
                let _ = write!(s, "{byte:02x}");
            }
            s
        }
    }
}

fn format_stack_snapshot(stack: &[Val]) -> Vec<String> {
    let start = stack.len().saturating_sub(MAX_STACK_SNAPSHOT);
    stack[start..].iter().copied().map(format_val).collect()
}

fn encode_hex_slice(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn compute_memory_diff(initial: &[u8], final_mem: &[u8]) -> (Vec<MemoryDiffRange>, usize) {
    let total = initial.len().max(final_mem.len());
    let mut ranges = Vec::new();
    let mut truncated = 0usize;
    let mut i = 0usize;

    while i < total {
        let b0 = initial.get(i).copied().unwrap_or(0);
        let b1 = final_mem.get(i).copied().unwrap_or(0);
        if b0 == b1 {
            i += 1;
            continue;
        }
        let start = i;
        while i < total {
            let x0 = initial.get(i).copied().unwrap_or(0);
            let x1 = final_mem.get(i).copied().unwrap_or(0);
            if x0 == x1 {
                break;
            }
            i += 1;
        }
        let len = i - start;
        if ranges.len() < MAX_MEMORY_DIFF_RANGES {
            let preview_len = len.min(MAX_MEMORY_DIFF_BYTES_PER_RANGE);
            let mut before = Vec::with_capacity(preview_len);
            let mut after = Vec::with_capacity(preview_len);
            for k in 0..preview_len {
                before.push(initial.get(start + k).copied().unwrap_or(0));
                after.push(final_mem.get(start + k).copied().unwrap_or(0));
            }
            ranges.push(MemoryDiffRange {
                offset: start,
                len,
                before_hex: encode_hex_slice(&before),
                after_hex: encode_hex_slice(&after),
            });
        } else {
            truncated += 1;
        }
    }
    (ranges, truncated)
}

fn pop_val(stack: &mut Vec<Val>, floor: usize) -> Result<Val, Trap> {
    if stack.len() <= floor {
        return Err(Trap::StackUnderflow);
    }
    stack.pop().ok_or(Trap::StackUnderflow)
}

fn pop_i32(stack: &mut Vec<Val>, floor: usize) -> Result<u32, Trap> {
    match pop_val(stack, floor)? {
        Val::I32(v) => Ok(v),
        _ => Err(Trap::TypeMismatch),
    }
}

fn pop_i64(stack: &mut Vec<Val>, floor: usize) -> Result<u64, Trap> {
    match pop_val(stack, floor)? {
        Val::I64(v) => Ok(v),
        _ => Err(Trap::TypeMismatch),
    }
}

fn pop_v128(stack: &mut Vec<Val>, floor: usize) -> Result<[u8; 16], Trap> {
    match pop_val(stack, floor)? {
        Val::V128(v) => Ok(v),
        _ => Err(Trap::TypeMismatch),
    }
}

fn read_mem<const N: usize>(mem: &[u8], base: u32, offset: u32) -> Result<[u8; N], Trap> {
    let ea = u64::from(base) + u64::from(offset);
    if ea + (N as u64) > mem.len() as u64 {
        return Err(Trap::OutOfBounds);
    }
    let mut out = [0u8; N];
    out.copy_from_slice(&mem[ea as usize..ea as usize + N]);
    Ok(out)
}

fn write_mem<const N: usize>(
    mem: &mut [u8],
    base: u32,
    offset: u32,
    data: [u8; N],
) -> Result<(), Trap> {
    let ea = u64::from(base) + u64::from(offset);
    if ea + (N as u64) > mem.len() as u64 {
        return Err(Trap::OutOfBounds);
    }
    mem[ea as usize..ea as usize + N].copy_from_slice(&data);
    Ok(())
}

fn v128_to_lanes(v: [u8; 16]) -> [u32; 4] {
    [
        u32::from_le_bytes([v[0], v[1], v[2], v[3]]),
        u32::from_le_bytes([v[4], v[5], v[6], v[7]]),
        u32::from_le_bytes([v[8], v[9], v[10], v[11]]),
        u32::from_le_bytes([v[12], v[13], v[14], v[15]]),
    ]
}

fn lanes_to_v128(l: [u32; 4]) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&l[0].to_le_bytes());
    out[4..8].copy_from_slice(&l[1].to_le_bytes());
    out[8..12].copy_from_slice(&l[2].to_le_bytes());
    out[12..16].copy_from_slice(&l[3].to_le_bytes());
    out
}

fn eval_diag_simd(op: DiagSimdOp, stack: &mut Vec<Val>, floor: usize) -> Result<(), Trap> {
    match op {
        DiagSimdOp::I32x4Splat => {
            let x = pop_i32(stack, floor)?;
            stack.push(Val::V128(lanes_to_v128([x, x, x, x])));
        }
        DiagSimdOp::I32x4ExtractLane(lane) => {
            let v = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::I32(v[lane as usize]));
        }
        DiagSimdOp::I32x4ReplaceLane(lane) => {
            let x = pop_i32(stack, floor)?;
            let mut v = v128_to_lanes(pop_v128(stack, floor)?);
            v[lane as usize] = x;
            stack.push(Val::V128(lanes_to_v128(v)));
        }
        DiagSimdOp::I32x4Eq => {
            let b = v128_to_lanes(pop_v128(stack, floor)?);
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                if a[0] == b[0] { u32::MAX } else { 0 },
                if a[1] == b[1] { u32::MAX } else { 0 },
                if a[2] == b[2] { u32::MAX } else { 0 },
                if a[3] == b[3] { u32::MAX } else { 0 },
            ])));
        }
        DiagSimdOp::I32x4Ne => {
            let b = v128_to_lanes(pop_v128(stack, floor)?);
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                if a[0] != b[0] { u32::MAX } else { 0 },
                if a[1] != b[1] { u32::MAX } else { 0 },
                if a[2] != b[2] { u32::MAX } else { 0 },
                if a[3] != b[3] { u32::MAX } else { 0 },
            ])));
        }
        DiagSimdOp::I32x4LtS => {
            let b = v128_to_lanes(pop_v128(stack, floor)?);
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                if (a[0] as i32) < (b[0] as i32) { u32::MAX } else { 0 },
                if (a[1] as i32) < (b[1] as i32) { u32::MAX } else { 0 },
                if (a[2] as i32) < (b[2] as i32) { u32::MAX } else { 0 },
                if (a[3] as i32) < (b[3] as i32) { u32::MAX } else { 0 },
            ])));
        }
        DiagSimdOp::I32x4LtU => {
            let b = v128_to_lanes(pop_v128(stack, floor)?);
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                if a[0] < b[0] { u32::MAX } else { 0 },
                if a[1] < b[1] { u32::MAX } else { 0 },
                if a[2] < b[2] { u32::MAX } else { 0 },
                if a[3] < b[3] { u32::MAX } else { 0 },
            ])));
        }
        DiagSimdOp::V128Not => {
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for i in 0..16 {
                out[i] = !a[i];
            }
            stack.push(Val::V128(out));
        }
        DiagSimdOp::V128And => {
            let b = pop_v128(stack, floor)?;
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for i in 0..16 {
                out[i] = a[i] & b[i];
            }
            stack.push(Val::V128(out));
        }
        DiagSimdOp::V128Or => {
            let b = pop_v128(stack, floor)?;
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for i in 0..16 {
                out[i] = a[i] | b[i];
            }
            stack.push(Val::V128(out));
        }
        DiagSimdOp::V128Xor => {
            let b = pop_v128(stack, floor)?;
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for i in 0..16 {
                out[i] = a[i] ^ b[i];
            }
            stack.push(Val::V128(out));
        }
        DiagSimdOp::V128Bitselect => {
            let c = pop_v128(stack, floor)?;
            let v2 = pop_v128(stack, floor)?;
            let v1 = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for i in 0..16 {
                out[i] = (v1[i] & c[i]) | (v2[i] & !c[i]);
            }
            stack.push(Val::V128(out));
        }
        DiagSimdOp::I32x4Shl => {
            let s = pop_i32(stack, floor)? & 31;
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                a[0].wrapping_shl(s),
                a[1].wrapping_shl(s),
                a[2].wrapping_shl(s),
                a[3].wrapping_shl(s),
            ])));
        }
        DiagSimdOp::I32x4ShrS => {
            let s = pop_i32(stack, floor)? & 31;
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                ((a[0] as i32).wrapping_shr(s)) as u32,
                ((a[1] as i32).wrapping_shr(s)) as u32,
                ((a[2] as i32).wrapping_shr(s)) as u32,
                ((a[3] as i32).wrapping_shr(s)) as u32,
            ])));
        }
        DiagSimdOp::I32x4ShrU => {
            let s = pop_i32(stack, floor)? & 31;
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                a[0].wrapping_shr(s),
                a[1].wrapping_shr(s),
                a[2].wrapping_shr(s),
                a[3].wrapping_shr(s),
            ])));
        }
        DiagSimdOp::I32x4Add => {
            let b = v128_to_lanes(pop_v128(stack, floor)?);
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                a[0].wrapping_add(b[0]),
                a[1].wrapping_add(b[1]),
                a[2].wrapping_add(b[2]),
                a[3].wrapping_add(b[3]),
            ])));
        }
        DiagSimdOp::I32x4Sub => {
            let b = v128_to_lanes(pop_v128(stack, floor)?);
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                a[0].wrapping_sub(b[0]),
                a[1].wrapping_sub(b[1]),
                a[2].wrapping_sub(b[2]),
                a[3].wrapping_sub(b[3]),
            ])));
        }
        DiagSimdOp::I32x4Mul => {
            let b = v128_to_lanes(pop_v128(stack, floor)?);
            let a = v128_to_lanes(pop_v128(stack, floor)?);
            stack.push(Val::V128(lanes_to_v128([
                a[0].wrapping_mul(b[0]),
                a[1].wrapping_mul(b[1]),
                a[2].wrapping_mul(b[2]),
                a[3].wrapping_mul(b[3]),
            ])));
        }
    }
    Ok(())
}

fn step_diag_vm(
    module: &DiagModule,
    input_bytes: &[u8],
    fuel: u64,
    cfg: VmMemoryConfig,
) -> DiagVmTrace {
    let find = |n: &str| {
        module
            .exports
            .iter()
            .find(|e| e.kind == DiagExportKind::Func && e.name == n)
    };
    let target = find("check")
        .or_else(|| find("run"))
        .or_else(|| find("search"))
        .or_else(|| {
            module
                .exports
                .iter()
                .find(|e| e.kind == DiagExportKind::Func)
        });
    let Some(exp) = target else {
        return DiagVmTrace {
            outcome: VmOutcome::Trap(Trap::BadFunc),
            fuel_used: 0,
            steps_executed: 0,
            last_func_idx: None,
            last_pc: None,
            last_opcode: None,
            stack: Vec::new(),
            memory_diff: Vec::new(),
            memory_diff_truncated: 0,
        };
    };

    let entry_func = exp.index as usize;
    let params = module.params_of(module.types[module.funcs[entry_func].type_idx as usize]);
    let (args, init_mem): (Vec<Val>, Option<&[u8]>) = if module.has_memory {
        let len = Val::I32(input_bytes.len() as u32);
        let a = match params {
            [] => Vec::new(),
            [ValType::I32, ValType::I32] => vec![Val::I32(0), len],
            _ => vec![len],
        };
        (a, Some(input_bytes))
    } else if params == [ValType::V128] && input_bytes.len() == 16 {
        let mut arr = [0u8; 16];
        arr.copy_from_slice(input_bytes);
        (vec![Val::V128(arr)], None)
    } else if input_bytes.len() == 4 {
        let v = u32::from_le_bytes([
            input_bytes[0],
            input_bytes[1],
            input_bytes[2],
            input_bytes[3],
        ]);
        (vec![Val::I32(v)], None)
    } else {
        (Vec::new(), None)
    };

    let eff_max_pages = cfg.max_mem_pages.min(MAX_MEM_PAGES);
    let eff_max = module.mem_max.min(eff_max_pages);
    let mut used = 0u64;
    let mut steps_executed = 0u64;
    let mut mem = Vec::new();
    let mut initial_mem = Vec::new();
    let mut active_pages = 0u32;
    let mut stack: Vec<Val> = Vec::new();
    let mut last_func_idx: Option<u32> = None;
    let mut last_pc: Option<u32> = None;
    let mut last_opcode: Option<String> = None;

    let res: Result<Option<Val>, Trap> = (|| {
        if module.has_memory {
            if module.mem_min > cfg.max_mem_pages || module.mem_min > MAX_MEM_PAGES {
                return Err(Trap::OutOfBounds);
            }
            let cost = u64::from(module.mem_min).checked_mul(cfg.page_alloc_fuel);
            match cost {
                Some(c) if c <= fuel => used = c,
                _ => {
                    used = fuel;
                    return Err(Trap::OutOfFuel);
                }
            }
            active_pages = module.mem_min;
            mem.resize((active_pages as usize) * PAGE_SIZE, 0);
        }
        for seg in &module.data_segments {
            let end = seg.offset.checked_add(seg.bytes.len()).ok_or(Trap::OutOfBounds)?;
            if end > mem.len() {
                return Err(Trap::OutOfBounds);
            }
            mem[seg.offset..end].copy_from_slice(&seg.bytes);
        }
        if let Some(inp) = init_mem {
            if !inp.is_empty() {
                if !module.has_memory || inp.len() > mem.len() {
                    return Err(Trap::OutOfBounds);
                }
                mem[..inp.len()].copy_from_slice(inp);
            }
        }
        initial_mem = mem.clone();

        let func = *module.funcs.get(entry_func).ok_or(Trap::BadFunc)?;
        let entry_type = module.types[func.type_idx as usize];
        let entry_params = module.params_of(entry_type);
        if args.len() != entry_params.len()
            || !args
                .iter()
                .zip(entry_params)
                .all(|(v, &ty)| v.val_type() == ty)
        {
            return Err(Trap::TypeMismatch);
        }

        let mut globals: Vec<Val> = module.globals.iter().map(|g| g.init).collect();
        let mut locals = args;
        for &ty in module.locals_of(func) {
            locals.push(Val::zero(ty));
        }

        let mut frames: Vec<DiagFrame> = Vec::new();
        let mut labels: Vec<DiagLabel> = Vec::new();
        let (mut cur_func, mut pc, mut locals_base, mut label_base, mut stack_base, mut stack_floor) =
            (entry_func, 0usize, 0usize, 0usize, 0usize, 0usize);
        let mut ops = module.ops_of(func);
        labels.push(DiagLabel {
            target_pc: ops.len() as u32,
            stack_height: 0,
            br_type: entry_type.result,
            result_type: entry_type.result,
            is_loop: false,
        });

        macro_rules! finish_frame {
            () => {
                locals.truncate(locals_base);
                labels.truncate(label_base);
                if let Some(c) = frames.pop() {
                    cur_func = c.func_idx as usize;
                    ops = module.ops_of(module.funcs[cur_func]);
                    pc = c.pc as usize;
                    locals_base = c.locals_base as usize;
                    label_base = c.label_base as usize;
                    stack_base = c.stack_base as usize;
                    stack_floor = labels
                        .last()
                        .map_or(stack_base, |l| l.stack_height as usize);
                } else {
                    return Ok(if entry_type.result.is_some() {
                        stack.pop()
                    } else {
                        None
                    });
                }
            };
        }

        macro_rules! do_branch {
            ($depth:expr) => {{
                let label_idx = labels
                    .len()
                    .checked_sub(1 + $depth as usize)
                    .ok_or(Trap::Unreachable)?;
                if label_idx < label_base {
                    return Err(Trap::Unreachable);
                }
                let target = labels[label_idx];
                let sh = target.stack_height as usize;
                if let Some(ty) = target.br_type {
                    if stack.len() <= stack_floor || stack.len() <= sh {
                        return Err(Trap::StackUnderflow);
                    }
                    let val = stack.pop().ok_or(Trap::StackUnderflow)?;
                    if val.val_type() != ty {
                        return Err(Trap::TypeMismatch);
                    }
                    stack.truncate(sh);
                    stack.push(val);
                } else {
                    if stack.len() < sh {
                        return Err(Trap::StackUnderflow);
                    }
                    stack.truncate(sh);
                }
                if target.is_loop {
                    labels.truncate(label_idx + 1);
                    stack_floor = sh;
                    pc = target.target_pc as usize;
                } else {
                    labels.truncate(label_idx);
                    if label_idx == label_base {
                        finish_frame!();
                    } else {
                        stack_floor = labels
                            .last()
                            .map_or(stack_base, |l| l.stack_height as usize);
                        pc = target.target_pc as usize;
                    }
                }
            }};
        }

        macro_rules! do_call {
            ($callee_idx:expr) => {{
                if frames.len() + 1 >= MAX_CALL_DEPTH || labels.len() >= MAX_LABELS {
                    return Err(Trap::CallDepthExceeded);
                }
                let callee = *module.funcs.get($callee_idx).ok_or(Trap::BadFunc)?;
                let ct = module.types[callee.type_idx as usize];
                let cparams = module.params_of(ct);
                let p_cnt = cparams.len();
                if stack.len() < stack_floor + p_cnt {
                    return Err(Trap::StackUnderflow);
                }
                let arg_start = stack.len() - p_cnt;
                if !stack[arg_start..]
                    .iter()
                    .zip(cparams)
                    .all(|(v, &ty)| v.val_type() == ty)
                {
                    return Err(Trap::TypeMismatch);
                }
                let new_locals_base = locals.len();
                locals.extend_from_slice(&stack[arg_start..]);
                stack.truncate(arg_start);
                for &ty in module.locals_of(callee) {
                    locals.push(Val::zero(ty));
                }
                frames.push(DiagFrame {
                    func_idx: cur_func as u32,
                    pc: pc as u32,
                    locals_base: locals_base as u32,
                    label_base: label_base as u32,
                    stack_base: stack_base as u32,
                });
                cur_func = $callee_idx;
                ops = module.ops_of(callee);
                pc = 0;
                locals_base = new_locals_base;
                label_base = labels.len();
                stack_base = stack.len();
                stack_floor = stack_base;
                labels.push(DiagLabel {
                    target_pc: ops.len() as u32,
                    stack_height: stack_base as u32,
                    br_type: ct.result,
                    result_type: ct.result,
                    is_loop: false,
                });
            }};
        }

        loop {
            let op_pc = pc;
            let op = *ops.get(op_pc).ok_or(Trap::Unreachable)?;
            last_func_idx = Some(cur_func as u32);
            last_pc = Some(op_pc as u32);
            last_opcode = Some(op.mnemonic());

            if used >= fuel {
                return Err(Trap::OutOfFuel);
            }
            used += 1;
            steps_executed += 1;
            pc += 1;

            match op {
                DiagOp::Unreachable => return Err(Trap::Unreachable),
                DiagOp::Nop => {}
                DiagOp::Block { end_pc, result } => {
                    if labels.len() >= MAX_LABELS {
                        return Err(Trap::CallDepthExceeded);
                    }
                    stack_floor = stack.len();
                    labels.push(DiagLabel {
                        target_pc: end_pc + 1,
                        stack_height: stack_floor as u32,
                        br_type: result,
                        result_type: result,
                        is_loop: false,
                    });
                }
                DiagOp::Loop { result } => {
                    if labels.len() >= MAX_LABELS {
                        return Err(Trap::CallDepthExceeded);
                    }
                    stack_floor = stack.len();
                    labels.push(DiagLabel {
                        target_pc: pc as u32,
                        stack_height: stack_floor as u32,
                        br_type: None,
                        result_type: result,
                        is_loop: true,
                    });
                }
                DiagOp::If {
                    else_pc,
                    end_pc,
                    result,
                } => {
                    let cond = pop_i32(&mut stack, stack_floor)?;
                    if cond != 0 || else_pc != 0 {
                        if labels.len() >= MAX_LABELS {
                            return Err(Trap::CallDepthExceeded);
                        }
                        stack_floor = stack.len();
                        labels.push(DiagLabel {
                            target_pc: end_pc + 1,
                            stack_height: stack_floor as u32,
                            br_type: result,
                            result_type: result,
                            is_loop: false,
                        });
                        if cond == 0 {
                            pc = (else_pc as usize) + 1;
                        }
                    } else {
                        pc = (end_pc as usize) + 1;
                    }
                }
                DiagOp::Else { end_pc } => {
                    let label = labels.pop().ok_or(Trap::Unreachable)?;
                    let base = label.stack_height as usize;
                    match label.result_type {
                        Some(_) if stack.len() < base + 1 => return Err(Trap::StackUnderflow),
                        Some(ty) if stack.len() != base + 1 || stack[base].val_type() != ty => {
                            return Err(Trap::TypeMismatch);
                        }
                        None if stack.len() != base => return Err(Trap::TypeMismatch),
                        _ => {}
                    }
                    stack_floor = labels
                        .last()
                        .map_or(stack_base, |l| l.stack_height as usize);
                    pc = (end_pc as usize) + 1;
                }
                DiagOp::End => {
                    let label = labels.pop().ok_or(Trap::Unreachable)?;
                    let base = label.stack_height as usize;
                    match label.result_type {
                        Some(_) if stack.len() < base + 1 => return Err(Trap::StackUnderflow),
                        Some(ty) if stack.len() != base + 1 || stack[base].val_type() != ty => {
                            return Err(Trap::TypeMismatch);
                        }
                        None if stack.len() != base => return Err(Trap::TypeMismatch),
                        _ => {}
                    }
                    if labels.len() == label_base {
                        finish_frame!();
                    } else {
                        stack_floor = labels
                            .last()
                            .map_or(stack_base, |l| l.stack_height as usize);
                    }
                }
                DiagOp::Br(d) => do_branch!(d),
                DiagOp::BrIf(d) => {
                    if pop_i32(&mut stack, stack_floor)? != 0 {
                        do_branch!(d);
                    }
                }
                DiagOp::BrTable {
                    start,
                    len,
                    default,
                } => {
                    let idx = pop_i32(&mut stack, stack_floor)?;
                    let d = if idx < len {
                        module.br_tables[start as usize + idx as usize]
                    } else {
                        default
                    };
                    do_branch!(d);
                }
                DiagOp::Return => do_branch!((labels.len() - 1 - label_base) as u32),
                DiagOp::Call(idx) => do_call!(idx as usize),
                DiagOp::CallIndirect(type_idx) => {
                    let elem_idx = pop_i32(&mut stack, stack_floor)? as usize;
                    let fidx = module
                        .table
                        .get(elem_idx)
                        .copied()
                        .flatten()
                        .ok_or(Trap::BadIndirectCall)?;
                    if !module.types_equal(
                        module.funcs[fidx as usize].type_idx as usize,
                        type_idx as usize,
                    ) {
                        return Err(Trap::BadIndirectCall);
                    }
                    do_call!(fidx as usize);
                }
                DiagOp::Drop => {
                    pop_val(&mut stack, stack_floor)?;
                }
                DiagOp::Select => {
                    let cond = pop_i32(&mut stack, stack_floor)?;
                    let v2 = pop_val(&mut stack, stack_floor)?;
                    let v1 = pop_val(&mut stack, stack_floor)?;
                    if v1.val_type() != v2.val_type() {
                        return Err(Trap::TypeMismatch);
                    }
                    stack.push(if cond != 0 { v1 } else { v2 });
                }
                DiagOp::LocalGet(idx) => {
                    if stack.len() >= MAX_STACK_HEIGHT {
                        return Err(Trap::CallDepthExceeded);
                    }
                    let v = *locals
                        .get(locals_base + idx as usize)
                        .ok_or(Trap::BadLocal)?;
                    stack.push(v);
                }
                DiagOp::LocalSet(idx) => {
                    let v = pop_val(&mut stack, stack_floor)?;
                    let slot = locals
                        .get_mut(locals_base + idx as usize)
                        .ok_or(Trap::BadLocal)?;
                    if slot.val_type() != v.val_type() {
                        return Err(Trap::TypeMismatch);
                    }
                    *slot = v;
                }
                DiagOp::LocalTee(idx) => {
                    if stack.len() <= stack_floor {
                        return Err(Trap::StackUnderflow);
                    }
                    let v = *stack.last().ok_or(Trap::StackUnderflow)?;
                    let slot = locals
                        .get_mut(locals_base + idx as usize)
                        .ok_or(Trap::BadLocal)?;
                    if slot.val_type() != v.val_type() {
                        return Err(Trap::TypeMismatch);
                    }
                    *slot = v;
                }
                DiagOp::GlobalGet(idx) => {
                    if stack.len() >= MAX_STACK_HEIGHT {
                        return Err(Trap::CallDepthExceeded);
                    }
                    let v = *globals.get(idx as usize).ok_or(Trap::BadGlobal)?;
                    stack.push(v);
                }
                DiagOp::GlobalSet(idx) => {
                    let v = pop_val(&mut stack, stack_floor)?;
                    if !module.globals.get(idx as usize).is_some_and(|g| g.mutable) {
                        return Err(Trap::BadGlobal);
                    }
                    let slot = globals.get_mut(idx as usize).ok_or(Trap::BadGlobal)?;
                    if slot.val_type() != v.val_type() {
                        return Err(Trap::TypeMismatch);
                    }
                    *slot = v;
                }
                DiagOp::Load(kind, offset) => {
                    let b = pop_i32(&mut stack, stack_floor)?;
                    let v = match kind {
                        DiagLoadKind::I32 => Val::I32(u32::from_le_bytes(read_mem(&mem, b, offset)?)),
                        DiagLoadKind::I64 => Val::I64(u64::from_le_bytes(read_mem(&mem, b, offset)?)),
                        DiagLoadKind::I32S8 => {
                            Val::I32((read_mem::<1>(&mem, b, offset)?[0] as i8 as i32) as u32)
                        }
                        DiagLoadKind::I32U8 => Val::I32(u32::from(read_mem::<1>(&mem, b, offset)?[0])),
                        DiagLoadKind::I32S16 => {
                            Val::I32((i16::from_le_bytes(read_mem(&mem, b, offset)?) as i32) as u32)
                        }
                        DiagLoadKind::I32U16 => {
                            Val::I32(u32::from(u16::from_le_bytes(read_mem(&mem, b, offset)?)))
                        }
                        DiagLoadKind::I64S8 => {
                            Val::I64((read_mem::<1>(&mem, b, offset)?[0] as i8 as i64) as u64)
                        }
                        DiagLoadKind::I64U8 => Val::I64(u64::from(read_mem::<1>(&mem, b, offset)?[0])),
                        DiagLoadKind::I64S16 => {
                            Val::I64((i16::from_le_bytes(read_mem(&mem, b, offset)?) as i64) as u64)
                        }
                        DiagLoadKind::I64U16 => {
                            Val::I64(u64::from(u16::from_le_bytes(read_mem(&mem, b, offset)?)))
                        }
                        DiagLoadKind::I64S32 => {
                            Val::I64((i32::from_le_bytes(read_mem(&mem, b, offset)?) as i64) as u64)
                        }
                        DiagLoadKind::I64U32 => {
                            Val::I64(u64::from(u32::from_le_bytes(read_mem(&mem, b, offset)?)))
                        }
                        DiagLoadKind::V128 => Val::V128(read_mem(&mem, b, offset)?),
                    };
                    stack.push(v);
                }
                DiagOp::Store(kind, offset) => match kind {
                    DiagStoreKind::I32 => {
                        let v = pop_i32(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, v.to_le_bytes())?;
                    }
                    DiagStoreKind::I64 => {
                        let v = pop_i64(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, v.to_le_bytes())?;
                    }
                    DiagStoreKind::I32_8 => {
                        let v = pop_i32(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, [v as u8])?;
                    }
                    DiagStoreKind::I32_16 => {
                        let v = pop_i32(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, (v as u16).to_le_bytes())?;
                    }
                    DiagStoreKind::I64_8 => {
                        let v = pop_i64(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, [v as u8])?;
                    }
                    DiagStoreKind::I64_16 => {
                        let v = pop_i64(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, (v as u16).to_le_bytes())?;
                    }
                    DiagStoreKind::I64_32 => {
                        let v = pop_i64(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, (v as u32).to_le_bytes())?;
                    }
                    DiagStoreKind::V128 => {
                        let v = pop_v128(&mut stack, stack_floor)?;
                        let b = pop_i32(&mut stack, stack_floor)?;
                        write_mem(&mut mem, b, offset, v)?;
                    }
                },
                DiagOp::MemSize => {
                    if stack.len() >= MAX_STACK_HEIGHT {
                        return Err(Trap::CallDepthExceeded);
                    }
                    stack.push(Val::I32(active_pages));
                }
                DiagOp::MemGrow => {
                    let delta = pop_i32(&mut stack, stack_floor)?;
                    let cur = active_pages;
                    match cur.checked_add(delta) {
                        Some(new_p) if new_p <= eff_max => {
                            if delta > 0 && cfg.page_alloc_fuel > 0 {
                                let cost = u64::from(delta).checked_mul(cfg.page_alloc_fuel);
                                match cost {
                                    Some(c) if used <= fuel && c <= fuel - used => used += c,
                                    _ => {
                                        used = fuel;
                                        return Err(Trap::OutOfFuel);
                                    }
                                }
                            }
                            active_pages = new_p;
                            mem.resize((new_p as usize) * PAGE_SIZE, 0);
                            stack.push(Val::I32(cur));
                        }
                        _ => stack.push(Val::I32(u32::MAX)),
                    }
                }
                DiagOp::MemCopy => {
                    let n = pop_i32(&mut stack, stack_floor)?;
                    let src = pop_i32(&mut stack, stack_floor)?;
                    let dst = pop_i32(&mut stack, stack_floor)?;
                    let n64 = u64::from(n);
                    if used > fuel || n64 > fuel - used {
                        used = fuel;
                        return Err(Trap::OutOfFuel);
                    }
                    used += n64;
                    let ml = mem.len() as u64;
                    if u64::from(src) + n64 > ml || u64::from(dst) + n64 > ml {
                        return Err(Trap::OutOfBounds);
                    }
                    if n > 0 {
                        mem.copy_within(src as usize..src as usize + n as usize, dst as usize);
                    }
                }
                DiagOp::MemFill => {
                    let n = pop_i32(&mut stack, stack_floor)?;
                    let val = pop_i32(&mut stack, stack_floor)?;
                    let dst = pop_i32(&mut stack, stack_floor)?;
                    let n64 = u64::from(n);
                    if used > fuel || n64 > fuel - used {
                        used = fuel;
                        return Err(Trap::OutOfFuel);
                    }
                    used += n64;
                    if u64::from(dst) + n64 > mem.len() as u64 {
                        return Err(Trap::OutOfBounds);
                    }
                    if n > 0 {
                        mem[dst as usize..dst as usize + n as usize].fill(val as u8);
                    }
                }
                DiagOp::I32Const(v) => {
                    if stack.len() >= MAX_STACK_HEIGHT {
                        return Err(Trap::CallDepthExceeded);
                    }
                    stack.push(Val::I32(v));
                }
                DiagOp::I64Const(v) => {
                    if stack.len() >= MAX_STACK_HEIGHT {
                        return Err(Trap::CallDepthExceeded);
                    }
                    stack.push(Val::I64(v));
                }
                DiagOp::V128Const(idx) => {
                    if stack.len() >= MAX_STACK_HEIGHT {
                        return Err(Trap::CallDepthExceeded);
                    }
                    stack.push(Val::V128(module.v128_consts[idx as usize]));
                }
                DiagOp::Alu(alu) => {
                    let arity = ALU_TABLE
                        .iter()
                        .find(|s| s.op == alu)
                        .map_or(2, |s| s.arity as usize);
                    if stack.len() < stack_floor + arity {
                        return Err(Trap::StackUnderflow);
                    }
                    eval_alu(alu, &mut stack)?;
                }
                DiagOp::Simd(s) => eval_diag_simd(s, &mut stack, stack_floor)?,
            }
        }
    })();

    let outcome = match res {
        Ok(v) => VmOutcome::Ok(v),
        Err(t) => VmOutcome::Trap(t),
    };
    let (memory_diff, memory_diff_truncated) = compute_memory_diff(&initial_mem, &mem);
    DiagVmTrace {
        outcome,
        fuel_used: used,
        steps_executed,
        last_func_idx,
        last_pc,
        last_opcode,
        stack: format_stack_snapshot(&stack),
        memory_diff,
        memory_diff_truncated,
    }
}

pub fn default_diag_mem_config() -> VmMemoryConfig {
    VmMemoryConfig::with_max_pages(DEFAULT_MAX_MEM_PAGES)
}
