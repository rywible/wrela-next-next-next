use std::collections::BTreeMap;
use std::fmt;

use archive_prelude::{admit_prelude, PreludeHashes};
use archive_provers::{
    expected_io_table_spec_thm_hash, prove_io_table_implements, prove_io_table_resource_bound,
    prove_io_table_spec_def,
};
use holw_core::core::Core;
use holw_sdk::detwasm::{decode_alu, AluOp, ALU_TABLE};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, Hash};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_core::wasm_axioms::SymbolicAluOp;
use holw_sdk::WasmBuilder;
use wrela_ir::{IrBinaryOp, IrExpr, IrExprKind, IrType, IrUnaryOp, MachineIr, TransitionUpdate};

use crate::abi::LowerError;

pub use archive_provers::{
    expected_symbolic_rewrite_thm_hash, mk_wasm_step_term, prove_extracted_rewrite,
    prove_io_table_refines, ArithDomain, ExprChild, ExtractedRewrite, ProverBudget, ProverOutcome,
    RewriteDirection, RewriteProofArtifact, RewriteRule, RewriteStep, WrappingI32Expr,
    C_WRAPPING_I32_IO_SPEC,
};

/// Distinguishing 32-bit boundary and mixed-bit probes used for separate emitted-byte
/// `WasmEval` validation (never conflated with an all-input binary theorem).
pub const DEFAULT_WRAPPING_I32_PROBES: [u32; 16] = [
    0,
    1,
    2,
    3,
    7,
    31,
    32,
    33,
    42,
    0x7FFF_FFFF,
    0x8000_0000,
    0xFFFF_FFFE,
    0xFFFF_FFFF,
    0x1234_5678,
    0xDEAD_BEEF,
    0xA5A5_5A5A,
];

pub const DEFAULT_WRAPPING_I32_FUEL: u64 = 1024;

pub const SYMBOLIC_SCOPE_DESC: &str =
    "UniversalFunction (symbolic WASM_STEP only; NOT an all-input .wasm binary theorem)";
pub const EMITTED_BYTES_SCOPE_DESC: &str =
    "FiniteDomain (separate WasmEval + ResourceBound over actual emitted .wasm bytes)";

/// Decoded narrow DetWasm instruction from an emitted `.wasm` function body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodedWasmInstr {
    Unreachable,
    Nop,
    End,
    Return,
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    I32Const(i32),
    Alu(AluOp),
    OtherOpcode(u8),
}

impl fmt::Display for DecodedWasmInstr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unreachable => write!(f, "unreachable"),
            Self::Nop => write!(f, "nop"),
            Self::End => write!(f, "end"),
            Self::Return => write!(f, "return"),
            Self::Drop => write!(f, "drop"),
            Self::Select => write!(f, "select"),
            Self::LocalGet(idx) => write!(f, "local.get {idx}"),
            Self::LocalSet(idx) => write!(f, "local.set {idx}"),
            Self::LocalTee(idx) => write!(f, "local.tee {idx}"),
            Self::I32Const(v) => write!(f, "i32.const {v}"),
            Self::Alu(op) => {
                let sym = ALU_TABLE
                    .iter()
                    .find(|s| s.op == *op)
                    .map_or("alu.unknown", |s| s.sym_name);
                write!(f, "{sym}")
            }
            Self::OtherOpcode(b) => write!(f, "op_0x{b:02x}"),
        }
    }
}

pub fn format_wasm_disassembly(instrs: &[DecodedWasmInstr]) -> String {
    instrs
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("; ")
}

struct ByteCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> ByteCursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn read_u8(&mut self) -> Result<u8, LowerError> {
        let b = *self
            .bytes
            .get(self.pos)
            .ok_or_else(|| LowerError::new("unexpected EOF decoding wasm bytecode"))?;
        self.pos += 1;
        Ok(b)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], LowerError> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| LowerError::new("wasm section length overflow"))?;
        if end > self.bytes.len() {
            return Err(LowerError::new("unexpected EOF reading wasm slice"));
        }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn read_u32_leb(&mut self) -> Result<u32, LowerError> {
        let mut res = 0u32;
        let mut shift = 0u32;
        for _ in 0..5 {
            let b = self.read_u8()?;
            if shift == 28 && b > 0x0f {
                return Err(LowerError::new("u32 leb128 overflow"));
            }
            res |= u32::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(res);
            }
            shift += 7;
        }
        Err(LowerError::new("unterminated u32 leb128"))
    }

    fn read_i32_leb(&mut self) -> Result<i32, LowerError> {
        let mut res = 0i64;
        let mut shift = 0u32;
        for _ in 0..5 {
            let b = self.read_u8()?;
            res |= i64::from(b & 0x7f) << shift;
            shift += 7;
            if (b & 0x80) == 0 {
                if shift < 32 && (b & 0x40) != 0 {
                    res |= !0i64 << shift;
                }
                return Ok(res as i32);
            }
        }
        Err(LowerError::new("unterminated i32 leb128"))
    }
}

/// Validates `wasm` with `parse_det_wasm` and decodes the actual instruction stream of
/// function 0 from the Code section.
pub fn decode_narrow_wasm_instructions(wasm: &[u8]) -> Result<Vec<DecodedWasmInstr>, LowerError> {
    parse_det_wasm(wasm).map_err(|e| LowerError::new(format!("invalid DetWasm: {e:?}")))?;
    let mut cur = ByteCursor::new(wasm);
    let hdr = cur.read_slice(8)?;
    if hdr != b"\0asm\x01\0\0\0" {
        return Err(LowerError::new("bad wasm header"));
    }

    let mut code_payload: Option<&[u8]> = None;
    while !cur.is_eof() {
        let sec_id = cur.read_u8()?;
        let sec_len = cur.read_u32_leb()? as usize;
        let payload = cur.read_slice(sec_len)?;
        if sec_id == 10 {
            code_payload = Some(payload);
            break;
        }
    }
    let code_bytes =
        code_payload.ok_or_else(|| LowerError::new("wasm module missing code section"))?;
    let mut ccur = ByteCursor::new(code_bytes);
    let func_count = ccur.read_u32_leb()?;
    if func_count == 0 {
        return Err(LowerError::new("wasm code section has zero functions"));
    }
    let body_len = ccur.read_u32_leb()? as usize;
    let body = ccur.read_slice(body_len)?;
    let mut bcur = ByteCursor::new(body);

    // Skip local declarations.
    let local_groups = bcur.read_u32_leb()?;
    for _ in 0..local_groups {
        let _count = bcur.read_u32_leb()?;
        let _val_ty = bcur.read_u8()?;
    }

    let mut instrs = Vec::new();
    while !bcur.is_eof() {
        let op = bcur.read_u8()?;
        let decoded = match op {
            0x00 => DecodedWasmInstr::Unreachable,
            0x01 => DecodedWasmInstr::Nop,
            0x0b => DecodedWasmInstr::End,
            0x0f => DecodedWasmInstr::Return,
            0x1a => DecodedWasmInstr::Drop,
            0x1b => DecodedWasmInstr::Select,
            0x20 => DecodedWasmInstr::LocalGet(bcur.read_u32_leb()?),
            0x21 => DecodedWasmInstr::LocalSet(bcur.read_u32_leb()?),
            0x22 => DecodedWasmInstr::LocalTee(bcur.read_u32_leb()?),
            0x41 => DecodedWasmInstr::I32Const(bcur.read_i32_leb()?),
            b => {
                if let Some(alu) = decode_alu(b) {
                    DecodedWasmInstr::Alu(alu)
                } else {
                    DecodedWasmInstr::OtherOpcode(b)
                }
            }
        };
        instrs.push(decoded);
    }
    Ok(instrs)
}

pub fn expected_instructions_for_expr(expr: &WrappingI32Expr) -> Vec<DecodedWasmInstr> {
    let mut out = Vec::with_capacity(expr.node_count() + 1);
    push_expected_expr_instrs(expr, &mut out);
    out.push(DecodedWasmInstr::End);
    out
}

fn push_expected_expr_instrs(expr: &WrappingI32Expr, out: &mut Vec<DecodedWasmInstr>) {
    match expr {
        WrappingI32Expr::Var(idx) => out.push(DecodedWasmInstr::LocalGet(*idx)),
        WrappingI32Expr::Const(v) => out.push(DecodedWasmInstr::I32Const(*v as i32)),
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            push_expected_expr_instrs(lhs, out);
            push_expected_expr_instrs(rhs, out);
            out.push(DecodedWasmInstr::Alu(
                decode_alu(op.opcode_byte()).expect("symbolic alu opcode"),
            ));
        }
        WrappingI32Expr::UnaryEqz(a) => {
            push_expected_expr_instrs(a, out);
            out.push(DecodedWasmInstr::Alu(AluOp::I32Eqz));
        }
    }
}

fn emit_expr_to_wasm(expr: &WrappingI32Expr, wb: &mut WasmBuilder) -> Result<(), LowerError> {
    match expr {
        WrappingI32Expr::Var(0) => {
            wb.local_get(0);
            Ok(())
        }
        WrappingI32Expr::Var(idx) => Err(LowerError::new(format!(
            "single-i32 narrow DetWasm ABI only supports parameter Var(0), got Var({idx})"
        ))),
        WrappingI32Expr::Const(v) => {
            wb.i32_const(*v as i32);
            Ok(())
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            emit_expr_to_wasm(lhs, wb)?;
            emit_expr_to_wasm(rhs, wb)?;
            match op {
                SymbolicAluOp::I32Add => {
                    wb.i32_add();
                }
                SymbolicAluOp::I32Sub => {
                    wb.i32_sub();
                }
                SymbolicAluOp::I32Mul => {
                    wb.i32_mul();
                }
                SymbolicAluOp::I32Xor => {
                    wb.i32_xor();
                }
                SymbolicAluOp::I32And => {
                    wb.i32_and();
                }
                SymbolicAluOp::I32Or => {
                    wb.i32_or();
                }
                SymbolicAluOp::I32Shl => {
                    wb.i32_shl();
                }
                SymbolicAluOp::I32ShrU => {
                    wb.i32_shr_u();
                }
                SymbolicAluOp::I32Eq => {
                    wb.i32_eq();
                }
                SymbolicAluOp::I32Ne => {
                    wb.i32_ne();
                }
                SymbolicAluOp::I32LtU => {
                    wb.i32_lt_u();
                }
                SymbolicAluOp::I32LeS => {
                    wb.i32_le_s();
                }
                SymbolicAluOp::I32GeU => {
                    wb.i32_ge_u();
                }
                SymbolicAluOp::I32Eqz => {
                    return Err(LowerError::new(
                        "I32Eqz is unary and must use WrappingI32Expr::UnaryEqz",
                    ));
                }
            }
            Ok(())
        }
        WrappingI32Expr::UnaryEqz(a) => {
            emit_expr_to_wasm(a, wb)?;
            wb.i32_eqz();
            Ok(())
        }
    }
}

/// Compiled narrow DetWasm artifact lowered directly from a typed `WrappingI32Expr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledWrappingI32Plan {
    pub name: String,
    pub expr: WrappingI32Expr,
    pub wasm: Vec<u8>,
    pub code_size: usize,
    pub instructions: Vec<DecodedWasmInstr>,
    pub body_instruction_count: usize,
}

impl CompiledWrappingI32Plan {
    pub fn disassembly(&self) -> String {
        format_wasm_disassembly(&self.instructions)
    }
}

/// Lowers a typed pure wrapping-`i32` expression directly to narrow DetWasm `.wasm` bytes
/// and verifies both `parse_det_wasm` and decoded instruction correspondence.
pub fn lower_wrapping_i32_expr(
    name: impl Into<String>,
    expr: &WrappingI32Expr,
    binders: &[u32],
) -> Result<CompiledWrappingI32Plan, LowerError> {
    if !(binders.is_empty() || binders == [0]) {
        return Err(LowerError::new(format!(
            "single-i32 narrow DetWasm lowering requires binders [] or [0], got {binders:?}"
        )));
    }
    expr.check_well_formed(binders)
        .map_err(LowerError::new)?;

    let mut wb = WasmBuilder::with_export("run");
    emit_expr_to_wasm(expr, &mut wb)?;
    let wasm = wb
        .finish_narrow_verified()
        .map_err(|e| LowerError::new(format!("lowered narrow DetWasm failed parse: {e:?}")))?;
    let instructions = decode_narrow_wasm_instructions(&wasm)?;
    let expected = expected_instructions_for_expr(expr);
    if instructions != expected {
        return Err(LowerError::new(format!(
            "decoded wasm instructions [{}] did not match expected [{}]",
            format_wasm_disassembly(&instructions),
            format_wasm_disassembly(&expected),
        )));
    }
    let body_instruction_count = instructions.len().saturating_sub(1);
    let code_size = wasm.len();
    Ok(CompiledWrappingI32Plan {
        name: name.into(),
        expr: expr.clone(),
        wasm,
        code_size,
        instructions,
        body_instruction_count,
    })
}

/// Translation check and DetVm execution report over actual emitted `.wasm` bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedBytesValidationReport {
    pub baseline_hash: Hash,
    pub extracted_hash: Hash,
    pub baseline_code_size: usize,
    pub extracted_code_size: usize,
    pub baseline_instruction_count: usize,
    pub extracted_instruction_count: usize,
    pub baseline_instructions: Vec<DecodedWasmInstr>,
    pub extracted_instructions: Vec<DecodedWasmInstr>,
    pub baseline_max_fuel: u64,
    pub extracted_max_fuel: u64,
    pub baseline_total_probe_fuel: u64,
    pub extracted_total_probe_fuel: u64,
    pub probe_cases: Vec<(u32, u32)>,
}

/// Validates actual emitted baseline and extracted `.wasm` bytes separately from any
/// symbolic expression proof:
/// 1. Decodes both `.wasm` binaries via `parse_det_wasm` and inspects decoded instructions.
/// 2. Verifies structural instruction match against `original_expr` and `extracted_expr`.
/// 3. Runs `eval_module_bytes` on every distinguishing probe input and rejects any output
///    mismatch (catching swapped binaries) or fuel regression.
pub fn validate_emitted_wrapping_i32_bytes(
    baseline_wasm: &[u8],
    extracted_wasm: &[u8],
    original_expr: &WrappingI32Expr,
    extracted_expr: &WrappingI32Expr,
    probes: &[u32],
    fuel_cap: u64,
) -> Result<EmittedBytesValidationReport, LowerError> {
    if probes.len() < 2 {
        return Err(LowerError::new(
            "emitted-byte validation requires at least 2 distinguishing probe inputs",
        ));
    }

    let base_mod = parse_det_wasm(baseline_wasm)
        .map_err(|e| LowerError::new(format!("baseline wasm parse failed: {e:?}")))?;
    let ext_mod = parse_det_wasm(extracted_wasm)
        .map_err(|e| LowerError::new(format!("extracted wasm parse failed: {e:?}")))?;

    let baseline_instructions = decode_narrow_wasm_instructions(baseline_wasm)?;
    let extracted_instructions = decode_narrow_wasm_instructions(extracted_wasm)?;

    let expected_base_instrs = expected_instructions_for_expr(original_expr);
    if baseline_instructions != expected_base_instrs {
        return Err(LowerError::new(format!(
            "baseline emitted wasm instructions [{}] do not match original expr `{original_expr}`",
            format_wasm_disassembly(&baseline_instructions),
        )));
    }
    let expected_ext_instrs = expected_instructions_for_expr(extracted_expr);
    if extracted_instructions != expected_ext_instrs {
        return Err(LowerError::new(format!(
            "extracted emitted wasm instructions [{}] do not match extracted expr `{extracted_expr}` (possible swapped binary)",
            format_wasm_disassembly(&extracted_instructions),
        )));
    }

    let mut probe_cases = Vec::with_capacity(probes.len());
    let mut baseline_max_fuel = 0u64;
    let mut extracted_max_fuel = 0u64;
    let mut baseline_total_probe_fuel = 0u64;
    let mut extracted_total_probe_fuel = 0u64;

    for &x in probes {
        let expected_orig = original_expr.eval(&[x]).map_err(LowerError::new)?;
        let expected_ext = extracted_expr.eval(&[x]).map_err(LowerError::new)?;
        if expected_orig != expected_ext {
            return Err(LowerError::new(format!(
                "symbolic expression mismatch on probe x=0x{x:08x}: orig=0x{expected_orig:08x} != ext=0x{expected_ext:08x}"
            )));
        }

        let input = x.to_le_bytes();
        let base_run = eval_module_bytes(&base_mod, &input, fuel_cap);
        let ext_run = eval_module_bytes(&ext_mod, &input, fuel_cap);

        let VmOutcome::Ok(Some(Val::I32(base_out))) = base_run.outcome else {
            return Err(LowerError::new(format!(
                "baseline wasm failed on probe x=0x{x:08x}: {:?}",
                base_run.outcome
            )));
        };
        let VmOutcome::Ok(Some(Val::I32(ext_out))) = ext_run.outcome else {
            return Err(LowerError::new(format!(
                "extracted wasm failed on probe x=0x{x:08x}: {:?}",
                ext_run.outcome
            )));
        };
        if base_out != expected_orig {
            return Err(LowerError::new(format!(
                "baseline wasm output mismatch on x=0x{x:08x}: got 0x{base_out:08x}, expected 0x{expected_orig:08x}"
            )));
        }
        if ext_out != expected_orig {
            return Err(LowerError::new(format!(
                "emitted extracted wasm output mismatch on x=0x{x:08x}: got 0x{ext_out:08x}, expected 0x{expected_orig:08x}"
            )));
        }
        baseline_max_fuel = baseline_max_fuel.max(base_run.fuel_used);
        extracted_max_fuel = extracted_max_fuel.max(ext_run.fuel_used);
        baseline_total_probe_fuel = baseline_total_probe_fuel.saturating_add(base_run.fuel_used);
        extracted_total_probe_fuel = extracted_total_probe_fuel.saturating_add(ext_run.fuel_used);
        probe_cases.push((x, expected_orig));
    }

    if extracted_max_fuel > baseline_max_fuel {
        return Err(LowerError::new(format!(
            "extracted wasm runtime fuel ({extracted_max_fuel}) regressed over baseline ({baseline_max_fuel})"
        )));
    }

    Ok(EmittedBytesValidationReport {
        baseline_hash: sha256(baseline_wasm),
        extracted_hash: sha256(extracted_wasm),
        baseline_code_size: baseline_wasm.len(),
        extracted_code_size: extracted_wasm.len(),
        baseline_instruction_count: baseline_instructions.len(),
        extracted_instruction_count: extracted_instructions.len(),
        baseline_instructions,
        extracted_instructions,
        baseline_max_fuel,
        extracted_max_fuel,
        baseline_total_probe_fuel,
        extracted_total_probe_fuel,
        probe_cases,
    })
}

/// Separate record for the symbolic `WASM_STEP` expression theorem (`used_modules = []`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolicRewriteProofRecord {
    pub scope: &'static str,
    pub thm_hash: Hash,
    pub proof_op_count: usize,
    pub rewrite_step_count: usize,
    pub used_axioms: u32,
    pub used_modules: Vec<Hash>,
    pub used_prior_lemmas: Vec<Hash>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymbolicProofOutcome {
    Proved(SymbolicRewriteProofRecord),
    FallbackUnknown(String),
    FallbackTimeout,
}

/// Separate record for emitted `.wasm` binary validation via `WasmEval` + `ResourceBound`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedBytesProofRecord {
    pub scope: &'static str,
    pub spec_const_id: u32,
    pub spec_hash: Hash,
    pub baseline_hash: Hash,
    pub baseline_implements_thm: Hash,
    pub baseline_resource_bound_thm: Hash,
    pub baseline_max_fuel: u64,
    pub candidate_hash: Hash,
    pub candidate_implements_thm: Hash,
    pub candidate_resource_bound_thm: Hash,
    pub candidate_max_fuel: u64,
    pub refines_thm: Option<Hash>,
    pub refines_holb: Option<Vec<u8>>,
    pub probe_cases: Vec<(u32, u32)>,
}

/// Combined admission report keeping symbolic expression proofs and emitted-byte
/// `WasmEval` proofs strictly separate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WrappingI32AdmissionReport {
    pub prelude: PreludeHashes,
    pub baseline_plan: CompiledWrappingI32Plan,
    pub active_plan: CompiledWrappingI32Plan,
    pub used_extracted_candidate: bool,
    pub symbolic_proof: SymbolicProofOutcome,
    pub symbolic_expr_thm_hash: Option<Hash>,
    pub validation: EmittedBytesValidationReport,
    pub emitted_bytes_check: EmittedBytesProofRecord,
    pub non_foundational_axioms: u32,
}

fn admit_or_reuse_io_spec(
    core: &mut Core,
    spec_const_id: u32,
    cases: &[(u32, u32)],
) -> Result<Hash, LowerError> {
    if core.kernel().arena().has_const(spec_const_id) {
        let expected = expected_io_table_spec_thm_hash(spec_const_id, cases)
            .map_err(|e| LowerError::new(format!("hash io spec: {e:?}")))?;
        if core.kernel().get_thm(&expected).is_some() {
            return Ok(expected);
        }
    }
    let def = prove_io_table_spec_def(spec_const_id, cases)
        .map_err(|e| LowerError::new(format!("prove io spec def: {e:?}")))?;
    let entry = core
        .admit(&def.holb, Relationship::Theorem)
        .map_err(|e| LowerError::new(format!("admit io spec def: {e}")))?;
    Ok(entry.thm_hash)
}

/// Proves the extracted symbolic rewrite, lowers baseline and (if proved) extracted `.wasm`
/// binaries, validates emitted bytes separately via `WasmEval` + `ResourceBound`, and
/// falls back cleanly to the checked baseline on prover `Timeout` or `Unknown`.
pub fn admit_wrapping_i32_rewrite(
    core: &mut Core,
    rewrite: &ExtractedRewrite,
    budget: ProverBudget,
    probes: &[u32],
    fuel_cap: u64,
    admit_refines_now: bool,
) -> Result<WrappingI32AdmissionReport, LowerError> {
    let prelude = admit_prelude(core)
        .map_err(|e| LowerError::new(format!("admit prelude: {e}")))?;

    let baseline_plan =
        lower_wrapping_i32_expr("wrapping_i32_baseline", &rewrite.original, &rewrite.binders)?;
    let baseline_hash = core
        .put_wasm(&baseline_plan.wasm)
        .map_err(|e| LowerError::new(format!("put baseline wasm: {e}")))?;

    let (symbolic_proof, symbolic_expr_thm_hash, active_plan, used_extracted_candidate) =
        match prove_extracted_rewrite(rewrite, budget) {
            ProverOutcome::Proved(art) => {
                let entry = core
                    .admit(&art.holb, Relationship::Theorem)
                    .map_err(|e| LowerError::new(format!("admit symbolic rewrite theorem: {e}")))?;
                if entry.thm_hash != art.expected_thm_hash {
                    return Err(LowerError::new(
                        "admitted symbolic theorem hash did not match expected closed conclusion",
                    ));
                }
                if !entry.used_modules.is_empty() {
                    return Err(LowerError::new(
                        "symbolic WASM_STEP theorem unexpectedly referenced module bytes",
                    ));
                }
                let extracted_plan = lower_wrapping_i32_expr(
                    "wrapping_i32_extracted",
                    &rewrite.extracted,
                    &rewrite.binders,
                )?;
                let rec = SymbolicRewriteProofRecord {
                    scope: SYMBOLIC_SCOPE_DESC,
                    thm_hash: entry.thm_hash,
                    proof_op_count: art.proof_op_count,
                    rewrite_step_count: art.rewrite_step_count,
                    used_axioms: entry.used_axioms,
                    used_modules: entry.used_modules,
                    used_prior_lemmas: art.used_prior_lemmas,
                };
                (
                    SymbolicProofOutcome::Proved(rec),
                    Some(entry.thm_hash),
                    extracted_plan,
                    true,
                )
            }
            ProverOutcome::Unknown(reason) => (
                SymbolicProofOutcome::FallbackUnknown(reason),
                None,
                baseline_plan.clone(),
                false,
            ),
            ProverOutcome::Timeout => (
                SymbolicProofOutcome::FallbackTimeout,
                None,
                baseline_plan.clone(),
                false,
            ),
        };

    // SEPARATE emitted-byte validation over actual lowered `.wasm` bytes!
    let validation = validate_emitted_wrapping_i32_bytes(
        &baseline_plan.wasm,
        &active_plan.wasm,
        &baseline_plan.expr,
        &active_plan.expr,
        probes,
        fuel_cap,
    )?;

    let spec_const_id = C_WRAPPING_I32_IO_SPEC;
    let spec_hash = admit_or_reuse_io_spec(core, spec_const_id, &validation.probe_cases)?;

    let base_impl_holb = prove_io_table_implements(
        &prelude.refs,
        spec_const_id,
        spec_hash,
        baseline_hash,
        &validation.probe_cases,
        validation.baseline_max_fuel,
    )
    .map_err(|e| LowerError::new(format!("prove baseline WasmEval implements: {e:?}")))?;
    let baseline_implements_thm = core
        .admit(
            &base_impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: baseline_hash,
            },
        )
        .map_err(|e| LowerError::new(format!("admit baseline WasmEval implements: {e}")))?
        .thm_hash;

    let base_rb_holb = prove_io_table_resource_bound(
        &prelude.refs,
        baseline_hash,
        &validation.probe_cases,
        validation.baseline_max_fuel,
    )
    .map_err(|e| LowerError::new(format!("prove baseline ResourceBound: {e:?}")))?;
    let baseline_resource_bound_thm = core
        .admit(
            &base_rb_holb,
            Relationship::ResourceBound {
                module_hash: baseline_hash,
                max_fuel: validation.baseline_max_fuel,
            },
        )
        .map_err(|e| LowerError::new(format!("admit baseline ResourceBound: {e}")))?
        .thm_hash;

    let (
        candidate_hash,
        candidate_implements_thm,
        candidate_resource_bound_thm,
        candidate_max_fuel,
        refines_holb,
        refines_thm,
    ) = if used_extracted_candidate && active_plan.wasm != baseline_plan.wasm {
        let cand_hash = core
            .put_wasm(&active_plan.wasm)
            .map_err(|e| LowerError::new(format!("put extracted wasm: {e}")))?;
        let cand_impl_holb = prove_io_table_implements(
            &prelude.refs,
            spec_const_id,
            spec_hash,
            cand_hash,
            &validation.probe_cases,
            validation.extracted_max_fuel,
        )
        .map_err(|e| LowerError::new(format!("prove extracted WasmEval implements: {e:?}")))?;
        let cand_impl_thm = core
            .admit(
                &cand_impl_holb,
                Relationship::Implements {
                    spec_hash,
                    module_hash: cand_hash,
                },
            )
            .map_err(|e| LowerError::new(format!("admit extracted WasmEval implements: {e}")))?
            .thm_hash;

        let cand_rb_holb = prove_io_table_resource_bound(
            &prelude.refs,
            cand_hash,
            &validation.probe_cases,
            validation.extracted_max_fuel,
        )
        .map_err(|e| LowerError::new(format!("prove extracted ResourceBound: {e:?}")))?;
        let cand_rb_thm = core
            .admit(
                &cand_rb_holb,
                Relationship::ResourceBound {
                    module_hash: cand_hash,
                    max_fuel: validation.extracted_max_fuel,
                },
            )
            .map_err(|e| LowerError::new(format!("admit extracted ResourceBound: {e}")))?
            .thm_hash;

        let ref_holb = prove_io_table_refines(
            &prelude.refs,
            spec_const_id,
            baseline_implements_thm,
            baseline_hash,
            validation.baseline_max_fuel,
            cand_impl_thm,
            cand_hash,
            validation.extracted_max_fuel,
        )
        .map_err(|e| LowerError::new(format!("prove emitted-bytes refines: {e:?}")))?;
        let ref_thm = if admit_refines_now {
            Some(
                core.admit(
                    &ref_holb,
                    Relationship::Refines {
                        old_module_hash: baseline_hash,
                        new_module_hash: cand_hash,
                        spec_hash,
                    },
                )
                .map_err(|e| LowerError::new(format!("admit emitted-bytes refines: {e}")))?
                .thm_hash,
            )
        } else {
            None
        };
        (
            cand_hash,
            cand_impl_thm,
            cand_rb_thm,
            validation.extracted_max_fuel,
            Some(ref_holb),
            ref_thm,
        )
    } else {
        (
            baseline_hash,
            baseline_implements_thm,
            baseline_resource_bound_thm,
            validation.baseline_max_fuel,
            None,
            None,
        )
    };

    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }

    Ok(WrappingI32AdmissionReport {
        prelude,
        baseline_plan,
        active_plan,
        used_extracted_candidate,
        symbolic_proof,
        symbolic_expr_thm_hash,
        emitted_bytes_check: EmittedBytesProofRecord {
            scope: EMITTED_BYTES_SCOPE_DESC,
            spec_const_id,
            spec_hash,
            baseline_hash,
            baseline_implements_thm,
            baseline_resource_bound_thm,
            baseline_max_fuel: validation.baseline_max_fuel,
            candidate_hash,
            candidate_implements_thm,
            candidate_resource_bound_thm,
            candidate_max_fuel,
            refines_thm,
            refines_holb,
            probe_cases: validation.probe_cases.clone(),
        },
        validation,
        non_foundational_axioms: bad_axioms,
    })
}

/// Converts a pure `U32` `IrExpr` into a typed `WrappingI32Expr`, strictly rejecting `Q16`
/// or non-wrapping-i32 expressions so approximate contracts never enter exact proofs.
pub fn wrapping_i32_from_ir_expr(
    expr: &IrExpr,
    param_order: &[String],
    views: &BTreeMap<String, IrExpr>,
) -> Result<WrappingI32Expr, String> {
    if matches!(expr.ty, IrType::Q16) {
        return Err(
            "Q16 fixed-point expression rejected by exact wrapping-i32 domain (approximate contract preserved)"
                .to_owned(),
        );
    }
    match &expr.kind {
        IrExprKind::IntLit(v) => Ok(WrappingI32Expr::Const(*v as i32 as u32)),
        IrExprKind::BoolLit(b) => Ok(WrappingI32Expr::Const(u32::from(*b))),
        IrExprKind::ParamVar(name) | IrExprKind::LocalVar(name) => {
            let idx = param_order
                .iter()
                .position(|p| p == name)
                .ok_or_else(|| format!("unbound parameter `{name}` in wrapping-i32 expression"))?;
            Ok(WrappingI32Expr::Var(idx as u32))
        }
        IrExprKind::ViewCall { name, args } if args.is_empty() => {
            let body = views
                .get(name)
                .ok_or_else(|| format!("unknown view `{name}` in wrapping-i32 expression"))?;
            wrapping_i32_from_ir_expr(body, param_order, views)
        }
        IrExprKind::Unary { op, expr: inner } => {
            let a = wrapping_i32_from_ir_expr(inner, param_order, views)?;
            match op {
                IrUnaryOp::Not => Ok(WrappingI32Expr::i32_eqz(a)),
                IrUnaryOp::Neg => Ok(WrappingI32Expr::i32_sub(WrappingI32Expr::Const(0), a)),
            }
        }
        IrExprKind::Binary { op, lhs, rhs } => {
            if matches!(lhs.ty, IrType::Q16) || matches!(rhs.ty, IrType::Q16) {
                return Err(
                    "Q16 operand rejected by exact wrapping-i32 domain (approximate contract preserved)"
                        .to_owned(),
                );
            }
            let l = wrapping_i32_from_ir_expr(lhs, param_order, views)?;
            let r = wrapping_i32_from_ir_expr(rhs, param_order, views)?;
            let alu = match op {
                IrBinaryOp::Add => SymbolicAluOp::I32Add,
                IrBinaryOp::Sub => SymbolicAluOp::I32Sub,
                IrBinaryOp::Mul => SymbolicAluOp::I32Mul,
                IrBinaryOp::Eq => SymbolicAluOp::I32Eq,
                IrBinaryOp::Ne => SymbolicAluOp::I32Ne,
                IrBinaryOp::Lt => SymbolicAluOp::I32LtU,
                IrBinaryOp::Le => SymbolicAluOp::I32LeS,
                IrBinaryOp::Ge => SymbolicAluOp::I32GeU,
                IrBinaryOp::And => SymbolicAluOp::I32And,
                IrBinaryOp::Or => SymbolicAluOp::I32Or,
                other => {
                    return Err(format!(
                        "unsupported binary op `{other:?}` in exact wrapping-i32 expression"
                    ));
                }
            };
            Ok(WrappingI32Expr::bin(alu, l, r))
        }
        other => Err(format!(
            "unsupported IR expression `{other:?}` in exact wrapping-i32 domain"
        )),
    }
}

/// Extracted specification of a pure single-input wrapping-`U32` `.wrela` machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WrappingI32MachineSpec {
    pub machine_name: String,
    pub event_name: String,
    pub state_field: String,
    pub param_name: String,
    pub expr: WrappingI32Expr,
    pub binders: Vec<u32>,
}

/// Detects and extracts a pure single-input wrapping-`U32` expression machine from `MachineIr`.
///
/// Strictly rejects any machine with `Q16` types or `AccuracyContract`s.
pub fn extract_wrapping_i32_machine_spec(
    machine: &MachineIr,
) -> Result<WrappingI32MachineSpec, String> {
    if !machine.contracts.is_empty() {
        return Err(format!(
            "machine `{}` declares accuracy contracts and is outside exact wrapping-i32 domain",
            machine.name
        ));
    }
    if machine.state_fields.len() != 1 || machine.state_fields[0].ty != IrType::U32 {
        return Err(format!(
            "machine `{}` is not a single-U32-state wrapping-i32 machine",
            machine.name
        ));
    }
    if !machine.parts.is_empty() || machine.events.len() != 1 {
        return Err(format!(
            "machine `{}` must have 1 event and no parts for pure wrapping-i32 lowering",
            machine.name
        ));
    }
    let ev = &machine.events[0];
    if !ev.guards.is_empty() || !ev.choices.is_empty() || ev.transitions.len() != 1 {
        return Err(format!(
            "event `{}` must be a pure single-assignment transition",
            ev.name
        ));
    }
    if ev.params.len() != 1 || ev.params[0].1 != IrType::U32 {
        return Err(format!(
            "event `{}` must take exactly one U32 parameter",
            ev.name
        ));
    }
    let tr = &ev.transitions[0];
    let TransitionUpdate::Assign(rhs) = &tr.update else {
        return Err(format!(
            "transition on `{}` must be a direct assignment",
            tr.field
        ));
    };
    let mut views = BTreeMap::new();
    for v in &machine.views {
        if v.params.is_empty() {
            views.insert(v.name.clone(), v.body.clone());
        }
    }
    let param_name = ev.params[0].0.clone();
    let expr = wrapping_i32_from_ir_expr(rhs, std::slice::from_ref(&param_name), &views)?;
    Ok(WrappingI32MachineSpec {
        machine_name: machine.name.clone(),
        event_name: ev.name.clone(),
        state_field: tr.field.clone(),
        param_name,
        expr,
        binders: vec![0],
    })
}

pub fn is_pure_wrapping_i32_machine(machine: &MachineIr) -> bool {
    extract_wrapping_i32_machine_spec(machine).is_ok()
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_provers::prove_io_table_implements;
    use holw_core::core::Core;
    use holw_sdk::detwasm::AluOp;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::wasm_axioms::SymbolicAluOp;

    use super::{
        admit_wrapping_i32_rewrite, lower_wrapping_i32_expr, validate_emitted_wrapping_i32_bytes,
        ArithDomain, DecodedWasmInstr, ExprChild, ExtractedRewrite, ProverBudget, RewriteDirection,
        RewriteRule, RewriteStep, SymbolicProofOutcome, WrappingI32Expr, C_WRAPPING_I32_IO_SPEC,
        DEFAULT_WRAPPING_I32_FUEL, DEFAULT_WRAPPING_I32_PROBES,
    };

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> PathBuf {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_expr_wasm_test_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn add0_mul1_rewrite() -> ExtractedRewrite {
        let x = WrappingI32Expr::var(0);
        let orig = WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(1),
        );
        let mid = WrappingI32Expr::i32_mul(x.clone(), WrappingI32Expr::constant(1));
        ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: orig,
            extracted: x.clone(),
            steps: vec![
                RewriteStep {
                    path: vec![ExprChild::Lhs],
                    rule: RewriteRule::AluIdentity {
                        op: SymbolicAluOp::I32Add,
                        direction: RewriteDirection::Forward,
                    },
                    after: mid,
                },
                RewriteStep {
                    path: vec![],
                    rule: RewriteRule::AluIdentity {
                        op: SymbolicAluOp::I32Mul,
                        direction: RewriteDirection::Forward,
                    },
                    after: x,
                },
            ],
        }
    }

    #[test]
    fn lowers_verifies_instruction_reduction_admits_separately_and_replays_cleanly() {
        let rw = add0_mul1_rewrite();
        let dir = temp_cas("positive_add0_mul1");
        let mut core = Core::open(&dir).expect("open cas");

        let report = admit_wrapping_i32_rewrite(
            &mut core,
            &rw,
            ProverBudget::default(),
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
            true,
        )
        .expect("admit wrapping i32 rewrite");

        assert!(report.used_extracted_candidate);
        assert_eq!(report.non_foundational_axioms, 0);
        assert!(report.symbolic_expr_thm_hash.is_some());
        assert!(matches!(
            report.symbolic_proof,
            SymbolicProofOutcome::Proved(ref s) if s.used_modules.is_empty()
        ));

        // Verify actual decoded instruction reduction on real emitted .wasm bytes!
        assert_eq!(
            report.baseline_plan.instructions,
            vec![
                DecodedWasmInstr::LocalGet(0),
                DecodedWasmInstr::I32Const(0),
                DecodedWasmInstr::Alu(AluOp::I32Add),
                DecodedWasmInstr::I32Const(1),
                DecodedWasmInstr::Alu(AluOp::I32Mul),
                DecodedWasmInstr::End,
            ]
        );
        assert_eq!(
            report.active_plan.instructions,
            vec![DecodedWasmInstr::LocalGet(0), DecodedWasmInstr::End]
        );
        assert!(report.active_plan.code_size < report.baseline_plan.code_size);
        assert!(
            report.active_plan.body_instruction_count
                < report.baseline_plan.body_instruction_count
        );
        assert_eq!(report.validation.baseline_max_fuel, 6);
        assert_eq!(report.validation.extracted_max_fuel, 2);
        assert!(report.validation.extracted_max_fuel < report.validation.baseline_max_fuel);

        // Separate emitted-bytes WasmEval theorems are present alongside symbolic Theorem.
        assert!(report.emitted_bytes_check.refines_thm.is_some());
        assert_ne!(
            report.symbolic_expr_thm_hash.unwrap(),
            report.emitted_bytes_check.candidate_implements_thm
        );

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        // Clean-slate Core::replay from disk with zero e-graph state present.
        let replayed = Core::replay(&dir).expect("clean-slate Core::replay");
        assert_eq!(replayed.entries().len(), core.entries().len());
        assert_eq!(replayed.wasm_count(), core.wasm_count());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn negative_2_swapped_emitted_binary_bytes_rejected_by_validation_and_core_admit() {
        let rw = add0_mul1_rewrite();
        let mut core = Core::in_memory();
        let report = admit_wrapping_i32_rewrite(
            &mut core,
            &rw,
            ProverBudget::default(),
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
            true,
        )
        .expect("admit valid rewrite");

        // Emit swapped binary bytes for `x + 1` while trying to pass them off under `(x + 0) * 1 = x`!
        let swapped_expr =
            WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::constant(1));
        let swapped_plan =
            lower_wrapping_i32_expr("swapped_x_plus_1", &swapped_expr, &[0]).expect("lower x+1");

        // 1. Emitted-byte translation & WasmEval validator MUST reject swapped binary!
        assert!(
            validate_emitted_wrapping_i32_bytes(
                &report.baseline_plan.wasm,
                &swapped_plan.wasm,
                &rw.original,
                &rw.extracted,
                &DEFAULT_WRAPPING_I32_PROBES,
                DEFAULT_WRAPPING_I32_FUEL,
            )
            .is_err(),
            "swapped x+1 binary must fail emitted-byte validation"
        );

        // 2. Forging a WasmEval Implements proof for swapped binary under the real spec MUST fail Core::admit!
        let swapped_hash = core.put_wasm(&swapped_plan.wasm).expect("put swapped wasm");
        let forged_impl = prove_io_table_implements(
            &report.prelude.refs,
            C_WRAPPING_I32_IO_SPEC,
            report.emitted_bytes_check.spec_hash,
            swapped_hash,
            &report.emitted_bytes_check.probe_cases,
            DEFAULT_WRAPPING_I32_FUEL,
        )
        .expect("build forged WasmEval proof");
        assert!(
            core.admit(
                &forged_impl,
                Relationship::Implements {
                    spec_hash: report.emitted_bytes_check.spec_hash,
                    module_hash: swapped_hash,
                },
            )
            .is_err(),
            "Core::admit must reject swapped binary bytes even when symbolic proof succeeded"
        );
    }

    #[test]
    fn negative_5_timeout_and_unknown_fall_back_cleanly_to_checked_baseline() {
        let rw = add0_mul1_rewrite();

        // Timeout (budget = 0) falls back to checked baseline without panicking
        let mut core_to = Core::in_memory();
        let rep_to = admit_wrapping_i32_rewrite(
            &mut core_to,
            &rw,
            ProverBudget {
                max_proof_ops: 0,
                max_rewrite_steps: 10,
            },
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
            true,
        )
        .expect("timeout must fall back cleanly to baseline");
        assert!(!rep_to.used_extracted_candidate);
        assert!(rep_to.symbolic_expr_thm_hash.is_none());
        assert_eq!(rep_to.symbolic_proof, SymbolicProofOutcome::FallbackTimeout);
        assert_eq!(rep_to.active_plan.wasm, rep_to.baseline_plan.wasm);
        assert_eq!(
            rep_to.emitted_bytes_check.candidate_hash,
            rep_to.emitted_bytes_check.baseline_hash
        );

        // Unknown / unsupported rule also falls back cleanly to checked baseline
        let mut bad_rw = rw;
        bad_rw.steps[0].rule = RewriteRule::Unsupported("unproved_magic".to_owned());
        let mut core_unk = Core::in_memory();
        let rep_unk = admit_wrapping_i32_rewrite(
            &mut core_unk,
            &bad_rw,
            ProverBudget::default(),
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
            true,
        )
        .expect("unknown rule must fall back cleanly to baseline");
        assert!(!rep_unk.used_extracted_candidate);
        assert!(rep_unk.symbolic_expr_thm_hash.is_none());
        assert!(matches!(
            rep_unk.symbolic_proof,
            SymbolicProofOutcome::FallbackUnknown(_)
        ));
        assert_eq!(rep_unk.active_plan.wasm, rep_unk.baseline_plan.wasm);
    }
}
