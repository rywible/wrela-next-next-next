#![forbid(unsafe_code)]

//! Stage 5 M1 (`PR-53b`) Deterministic Property Falsifier (`wrela falsify --json`)
//! across HOL-W goals, ChkISA checkers, and `.wrela` state machines (Lock 2 §3.1).
//!
//! Determinism rule: search order and verdict depend strictly on
//! `(target, seed, max_samples, shrink_steps)`. `budget_ms` is a safety cap only;
//! hitting it produces `Verdict::Timeout` (exit 2), never a truncated pass.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::time::{Duration, Instant};

use archive_provers::holes::{
    inst_bvar, view_and, view_eq, view_forall, view_imp, FVarKey, HType, HTerm,
};
use archive_theories::bv::{
    C_BOOL_XOR, C_BV32_ADD, C_BV32_AND, C_BV32_DIVU, C_BV32_EQ, C_BV32_LTU, C_BV32_MODU,
    C_BV32_MUL, C_BV32_OF_NAT, C_BV32_ONE, C_BV32_OR, C_BV32_SHL, C_BV32_SHRU, C_BV32_SUB,
    C_BV32_SUC, C_BV32_XOR, C_BV32_ZERO, C_BV64_ADD, C_BV64_AND, C_BV64_DIVU, C_BV64_EQ,
    C_BV64_LTU, C_BV64_MODU, C_BV64_MUL, C_BV64_OF_NAT, C_BV64_ONE, C_BV64_OR, C_BV64_SHL,
    C_BV64_SHRU, C_BV64_SUB, C_BV64_XOR, C_BV64_ZERO, C_BV8_ADD, C_BV8_AND, C_BV8_DIVU, C_BV8_EQ,
    C_BV8_LTU, C_BV8_MODU, C_BV8_MUL, C_BV8_OF_NAT, C_BV8_ONE, C_BV8_OR, C_BV8_SHL, C_BV8_SHRU,
    C_BV8_SUB, C_BV8_XOR, C_BV8_ZERO, C_NAT_BIT_AT, C_NAT_POW2, C_REP_BV32, C_REP_BV64, C_REP_BV8,
    TY_BV32, TY_BV64, TY_BV8,
};
use archive_theories::logic::{C_COND, C_FALSE, C_FST, C_NOT, C_OR, C_PAIR, C_SND, TY_PAIR};
use archive_theories::nat_list::{
    C_APPEND, C_CONS, C_NAT_PRED, C_NAT_SUC, C_NAT_ZERO, C_NIL, TY_LIST, TY_NAT,
};
use archive_theories::proof_combinators::{C_INL, C_INR, C_SUM_CASE, TY_SUM};
use holw_sdk::v2::{
    bytes_to_hex, hv2_thm, C_BYTES_LEN, DIGEST_ALG_NAME_V2, V2_CONST_EQ, V2_TY_BOOL, VM_MEM_BYTES,
};
use wrela_ir::{
    eval_bool_expr, eval_machine_step_allowed, initial_state, EventCall, IrType, MachineIr,
    ProgramIr, Value,
};

use crate::machine_check::{check_machine_ir, format_value, MachineCheckConfig};
use crate::probes::{SplitMix64, BOUNDARY_WORDS};

pub const FALSIFY_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_FALSIFY_SEED: u64 = 0x5752_454c_4135_0001;
pub const DEFAULT_FALSIFY_MAX_SAMPLES: u32 = 4096;
pub const DEFAULT_FALSIFY_SHRINK_STEPS: u32 = 256;
pub const DEFAULT_FALSIFY_BUDGET_MS: u64 = 200;

pub const BOUNDARY_BV64: [u64; 13] = [
    0,
    1,
    2,
    31,
    32,
    63,
    64,
    (1u64 << 32) - 1,
    1u64 << 32,
    (1u64 << 63) - 1,
    1u64 << 63,
    u64::MAX - 1,
    u64::MAX,
];

pub const BOUNDARY_NAT: [u64; 18] = [
    0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 34, 63, 64, 127, 128, 255, 256,
];

pub const BOUNDARY_BV8: [u8; 15] = [
    0, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 254, 255,
];

pub const BOUNDARY_LINMEM_OFFSETS: [u32; 9] = [0, 1, 3, 4, 7, 8, 128, 132, 136];

// ============================================================================
// Public Types (Lock 2 §3.1)
// ============================================================================

#[derive(Debug, Clone)]
#[allow(clippy::large_enum_variant)]
pub enum FalsifyTarget {
    HolGoal(HTerm),
    Checker {
        code: Vec<u8>,
        corpus: Vec<CheckerCase>,
    },
    Machine(MachineIr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerCase {
    pub claim_pkg: Vec<u8>,
    pub cert: Vec<u8>,
    pub expect_accept: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FalsifyConfig {
    pub seed: u64,
    pub max_samples: u32,
    pub shrink_steps: u32,
    pub budget_ms: u64,
}

impl Default for FalsifyConfig {
    fn default() -> Self {
        Self {
            seed: DEFAULT_FALSIFY_SEED,
            max_samples: DEFAULT_FALSIFY_MAX_SAMPLES,
            shrink_steps: DEFAULT_FALSIFY_SHRINK_STEPS,
            budget_ms: DEFAULT_FALSIFY_BUDGET_MS,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FalsifyVerdict {
    NoCounterexampleFound,
    CounterexampleFound,
    UnsupportedFragment,
    Timeout,
    Error,
}

impl FalsifyVerdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoCounterexampleFound => "no_counterexample_found",
            Self::CounterexampleFound => "counterexample_found",
            Self::UnsupportedFragment => "unsupported_fragment",
            Self::Timeout => "timeout",
            Self::Error => "error",
        }
    }

    pub const fn exit_code(self) -> i32 {
        match self {
            Self::NoCounterexampleFound => 0,
            Self::CounterexampleFound => 1,
            Self::UnsupportedFragment | Self::Timeout | Self::Error => 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEventRow {
    pub step: u32,
    pub event: String,
    pub args: Vec<String>,
    pub reply: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FalsifyCounterexample {
    pub kind: &'static str, // "bindings" | "checker_input" | "event_trace"
    pub bindings: Vec<(String, String)>,
    pub raw_input_hex: String,
    pub expected: String,
    pub actual: String,
    pub trace: Vec<TraceEventRow>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FalsifyReport {
    pub schema_version: u32,
    pub target_kind: &'static str, // "hol_goal" | "checker" | "machine"
    pub target_ref: String,
    pub seed: u64,
    pub samples_tested: u32,
    pub shrink_steps: u32,
    pub verdict: FalsifyVerdict,
    pub counterexample: Option<FalsifyCounterexample>,
    pub error: Option<String>,
    pub elapsed_ms: u64,
    pub repro_cmd: String,
}

// ============================================================================
// Private ChkISA Interpreter (Lock 1 §2.2–§2.3, ~120 LOC)
// ============================================================================

const VM_REJECT: u32 = 0;
const VM_ACCEPT: u32 = 1;
const VM_FALLBACK: u32 = 2;
const VM_TRAP: u32 = 3;
const VM_OOF: u32 = 4;

const TRAP_NONE: u32 = 0;
const TRAP_PC: u32 = 1;
const TRAP_BAD_OP: u32 = 2;
const TRAP_BAD_FIELD: u32 = 3;
const TRAP_MEM_OOB: u32 = 4;
const TRAP_RO_WRITE: u32 = 5;
const TRAP_DIV_ZERO: u32 = 6;

const DEFAULT_CHK_FUEL: u64 = 100_000;
const MAX_CHK_ENV: usize = 4_194_304;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ChkVmOut {
    status: u32,
    trap: u32,
    pc: u32,
    fuel_used: u64,
}

struct ChkVmRunner {
    mem: Vec<u8>,
    mem_hi: usize,
}

impl ChkVmRunner {
    fn new() -> Self {
        Self {
            mem: Vec::new(),
            mem_hi: 0,
        }
    }

    fn ensure_cap(&mut self, needed: usize) {
        if self.mem.len() < needed {
            let cap = needed.clamp(4096, VM_MEM_BYTES);
            self.mem.resize(cap, 0);
        }
    }

    fn run_envelope(&mut self, code: &[u8], claim_pkg: &[u8], cert: &[u8], fuel: u64) -> ChkVmOut {
        if code.len() < 4 || !code.len().is_multiple_of(4) {
            return ChkVmOut {
                status: VM_TRAP,
                trap: TRAP_BAD_OP,
                pc: 0,
                fuel_used: 0,
            };
        }
        let n_instrs = (code.len() / 4) as u32;
        let env_len = 136usize.saturating_add(claim_pkg.len()).saturating_add(cert.len());
        if env_len > MAX_CHK_ENV {
            return ChkVmOut {
                status: VM_TRAP,
                trap: TRAP_MEM_OOB,
                pc: 0,
                fuel_used: 0,
            };
        }

        // Rule 2.4 high-water reset
        for b in &mut self.mem[..self.mem_hi] {
            *b = 0;
        }
        self.ensure_cap(env_len);
        let claim_hash = hv2_thm(claim_pkg);
        self.mem[0..128].copy_from_slice(&claim_hash.0);
        self.mem[128..132].copy_from_slice(&(claim_pkg.len() as u32).to_le_bytes());
        self.mem[132..136].copy_from_slice(&(cert.len() as u32).to_le_bytes());
        self.mem[136..136 + claim_pkg.len()].copy_from_slice(claim_pkg);
        self.mem[136 + claim_pkg.len()..env_len].copy_from_slice(cert);
        self.mem_hi = env_len;
        let ro_end = env_len as u32;

        let mut regs = [0u64; 16];
        let mut pc = 0u32;
        let mut fuel_left = fuel;
        let mut fuel_used = 0u64;

        loop {
            if fuel_left == 0 {
                return ChkVmOut { status: VM_OOF, trap: TRAP_NONE, pc, fuel_used };
            }
            if pc >= n_instrs {
                return ChkVmOut { status: VM_TRAP, trap: TRAP_PC, pc, fuel_used };
            }
            fuel_left -= 1;
            fuel_used += 1;
            let off = (pc as usize) * 4;
            let (op, dst, a, b) = (code[off], code[off + 1], code[off + 2], code[off + 3]);
            let imm16 = u16::from_le_bytes([a, b]);
            let imm8 = u64::from(b);

            if op >= 23 {
                return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_OP, pc, fuel_used };
            }
            let r_ok = |x: u8| x < 16;
            match op {
                0 => {
                    if (dst & 0x80) != 0 {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_FIELD, pc, fuel_used };
                    }
                    let reg = (dst & 15) as usize;
                    let lane = u32::from((dst >> 4) & 3) * 16;
                    let keep = (dst >> 6) & 1;
                    let v = u64::from(imm16) << lane;
                    if keep == 0 {
                        regs[reg] = v;
                    } else {
                        regs[reg] = (regs[reg] & !(0xFFFFu64 << lane)) | v;
                    }
                    pc += 1;
                }
                1 => {
                    if !r_ok(dst) || !r_ok(a) || b != 0 {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_FIELD, pc, fuel_used };
                    }
                    regs[dst as usize] = regs[a as usize];
                    pc += 1;
                }
                2..=13 => {
                    if !r_ok(dst) || !r_ok(a) || !r_ok(b) {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_FIELD, pc, fuel_used };
                    }
                    let (va, vb) = (regs[a as usize], regs[b as usize]);
                    let res = match op {
                        2 => va.wrapping_add(vb),
                        3 => va.wrapping_sub(vb),
                        4 => va.wrapping_mul(vb),
                        5 => {
                            if vb == 0 {
                                return ChkVmOut { status: VM_TRAP, trap: TRAP_DIV_ZERO, pc, fuel_used };
                            }
                            va / vb
                        }
                        6 => {
                            if vb == 0 {
                                return ChkVmOut { status: VM_TRAP, trap: TRAP_DIV_ZERO, pc, fuel_used };
                            }
                            va % vb
                        }
                        7 => va & vb,
                        8 => va | vb,
                        9 => va ^ vb,
                        10 => va.wrapping_shl((vb & 63) as u32),
                        11 => va.wrapping_shr((vb & 63) as u32),
                        12 => u64::from(va == vb),
                        _ => u64::from(va < vb),
                    };
                    regs[dst as usize] = res;
                    pc += 1;
                }
                14..=19 => {
                    if !r_ok(dst) || !r_ok(a) {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_FIELD, pc, fuel_used };
                    }
                    let width: u64 = match op {
                        14 | 17 => 1,
                        15 | 18 => 4,
                        _ => 8,
                    };
                    let base = regs[a as usize];
                    if base > (VM_MEM_BYTES as u64) - width - imm8 {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_MEM_OOB, pc, fuel_used };
                    }
                    let ea = (base as u32) + (b as u32);
                    let ea_u = ea as usize;
                    let end = ea_u + (width as usize);
                    if op >= 17 && ea < ro_end {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_RO_WRITE, pc, fuel_used };
                    }
                    if op <= 16 {
                        let read_b = |i: usize| self.mem.get(i).copied().unwrap_or(0);
                        regs[dst as usize] = match op {
                            14 => u64::from(read_b(ea_u)),
                            15 => u64::from(u32::from_le_bytes([
                                read_b(ea_u),
                                read_b(ea_u + 1),
                                read_b(ea_u + 2),
                                read_b(ea_u + 3),
                            ])),
                            _ => u64::from_le_bytes([
                                read_b(ea_u),
                                read_b(ea_u + 1),
                                read_b(ea_u + 2),
                                read_b(ea_u + 3),
                                read_b(ea_u + 4),
                                read_b(ea_u + 5),
                                read_b(ea_u + 6),
                                read_b(ea_u + 7),
                            ]),
                        };
                    } else {
                        self.ensure_cap(end);
                        let val = regs[dst as usize];
                        match op {
                            17 => self.mem[ea_u] = val as u8,
                            18 => self.mem[ea_u..end].copy_from_slice(&(val as u32).to_le_bytes()),
                            _ => self.mem[ea_u..end].copy_from_slice(&val.to_le_bytes()),
                        }
                        if end > self.mem_hi {
                            self.mem_hi = end;
                        }
                    }
                    pc += 1;
                }
                20 => {
                    if !r_ok(dst) {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_FIELD, pc, fuel_used };
                    }
                    pc = if regs[dst as usize] == 0 {
                        u32::from(imm16)
                    } else {
                        pc + 1
                    };
                }
                21 => {
                    if dst != 0 {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_FIELD, pc, fuel_used };
                    }
                    pc = u32::from(imm16);
                }
                22 => {
                    if a != 0 || b != 0 || dst > 2 {
                        return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_FIELD, pc, fuel_used };
                    }
                    return ChkVmOut {
                        status: u32::from(dst),
                        trap: TRAP_NONE,
                        pc,
                        fuel_used,
                    };
                }
                _ => return ChkVmOut { status: VM_TRAP, trap: TRAP_BAD_OP, pc, fuel_used },
            }
        }
    }
}

fn vm_status_name(status: u32) -> &'static str {
    match status {
        VM_REJECT => "reject",
        VM_ACCEPT => "accept",
        VM_FALLBACK => "fallback",
        VM_TRAP => "trap",
        VM_OOF => "oof",
        _ => "unknown",
    }
}

// ============================================================================
// HOL-W Fragment Evaluator & Generators
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum EvalVal {
    Bool(bool),
    Nat(u64),
    Bv8(u8),
    Bv32(u32),
    Bv64(u64),
    Pair(Box<EvalVal>, Box<EvalVal>),
    List(Vec<EvalVal>),
    Inl(Box<EvalVal>),
    Inr(Box<EvalVal>),
}

impl EvalVal {
    fn format_binding(&self) -> String {
        match self {
            Self::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Self::Nat(n) => {
                if *n > (1u64 << 53) {
                    format!("0x{n:x}")
                } else {
                    n.to_string()
                }
            }
            Self::Bv8(v) => format!("0x{v:02x}"),
            Self::Bv32(v) => format!("0x{v:08x}"),
            Self::Bv64(v) => format!("0x{v:016x}"),
            Self::Pair(a, b) => format!("({}, {})", a.format_binding(), b.format_binding()),
            Self::List(items) => {
                let mut s = String::from("[");
                for (i, it) in items.iter().enumerate() {
                    if i > 0 {
                        s.push_str(", ");
                    }
                    s.push_str(&it.format_binding());
                }
                s.push(']');
                s
            }
            Self::Inl(x) => format!("Inl({})", x.format_binding()),
            Self::Inr(x) => format!("Inr({})", x.format_binding()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FragType {
    Bool,
    Nat,
    Bv8,
    Bv32,
    Bv64,
    Pair(Box<FragType>, Box<FragType>),
    List(Box<FragType>),
    Sum(Box<FragType>, Box<FragType>),
}

fn classify_frag_type(ty: &HType) -> Option<FragType> {
    match ty {
        HType::App(V2_TY_BOOL, args) if args.is_empty() => Some(FragType::Bool),
        HType::App(TY_NAT, args) if args.is_empty() => Some(FragType::Nat),
        HType::App(TY_BV8, args) if args.is_empty() => Some(FragType::Bv8),
        HType::App(TY_BV32, args) if args.is_empty() => Some(FragType::Bv32),
        HType::App(TY_BV64, args) if args.is_empty() => Some(FragType::Bv64),
        HType::App(TY_PAIR, args) if args.len() == 2 => Some(FragType::Pair(
            Box::new(classify_frag_type(&args[0])?),
            Box::new(classify_frag_type(&args[1])?),
        )),
        HType::App(TY_LIST, args) if args.len() == 1 => {
            Some(FragType::List(Box::new(classify_frag_type(&args[0])?)))
        }
        HType::App(TY_SUM, args) if args.len() == 2 => Some(FragType::Sum(
            Box::new(classify_frag_type(&args[0])?),
            Box::new(classify_frag_type(&args[1])?),
        )),
        _ => None,
    }
}

fn sample_frag_value(ft: &FragType, sample_idx: usize, var_idx: usize, rng: &mut SplitMix64) -> EvalVal {
    match ft {
        FragType::Bool => {
            if sample_idx < 2 {
                EvalVal::Bool(((sample_idx + var_idx) & 1) == 1)
            } else {
                EvalVal::Bool((rng.next_u64() & 1) == 1)
            }
        }
        FragType::Bv8 => {
            if sample_idx < BOUNDARY_BV8.len() {
                EvalVal::Bv8(BOUNDARY_BV8[(sample_idx + var_idx * 3) % BOUNDARY_BV8.len()])
            } else {
                EvalVal::Bv8((rng.next_u64() & 0xFF) as u8)
            }
        }
        FragType::Bv32 => {
            if sample_idx < BOUNDARY_WORDS.len() {
                EvalVal::Bv32(BOUNDARY_WORDS[(sample_idx + var_idx * 3) % BOUNDARY_WORDS.len()])
            } else {
                EvalVal::Bv32(rng.next_u32())
            }
        }
        FragType::Bv64 => {
            if sample_idx < BOUNDARY_BV64.len() {
                EvalVal::Bv64(BOUNDARY_BV64[(sample_idx + var_idx * 3) % BOUNDARY_BV64.len()])
            } else {
                EvalVal::Bv64(rng.next_u64())
            }
        }
        FragType::Nat => {
            if sample_idx < BOUNDARY_NAT.len() {
                EvalVal::Nat(BOUNDARY_NAT[(sample_idx + var_idx * 3) % BOUNDARY_NAT.len()])
            } else {
                EvalVal::Nat(rng.next_u64() % 65)
            }
        }
        FragType::Pair(a, b) => EvalVal::Pair(
            Box::new(sample_frag_value(a, sample_idx, var_idx, rng)),
            Box::new(sample_frag_value(b, sample_idx, var_idx + 1, rng)),
        ),
        FragType::List(elem) => {
            let len = if sample_idx <= 8 {
                sample_idx
            } else {
                (rng.next_u64() % 9) as usize
            };
            let mut items = Vec::with_capacity(len);
            for i in 0..len {
                items.push(sample_frag_value(elem, sample_idx + i, var_idx + i, rng));
            }
            EvalVal::List(items)
        }
        FragType::Sum(a, b) => {
            if ((sample_idx + var_idx) & 1) == 0 {
                EvalVal::Inl(Box::new(sample_frag_value(a, sample_idx, var_idx, rng)))
            } else {
                EvalVal::Inr(Box::new(sample_frag_value(b, sample_idx, var_idx, rng)))
            }
        }
    }
}

fn collect_decl_vars(tm: &HTerm, out: &mut Vec<(u32, HType)>) {
    match tm {
        HTerm::FVar(id, ty) => {
            if !out.iter().any(|(eid, ety)| eid == id && ety == ty) {
                out.push((*id, ty.clone()));
            }
        }
        HTerm::BVar(_, _) | HTerm::Const(_, _) => {}
        HTerm::App(f, x) => {
            collect_decl_vars(f, out);
            collect_decl_vars(x, out);
        }
        HTerm::Abs(_, body) => collect_decl_vars(body, out),
    }
}

fn flatten_app(tm: &HTerm) -> (&HTerm, Vec<&HTerm>) {
    let mut args = Vec::new();
    let mut cur = tm;
    while let HTerm::App(f, a) = cur {
        args.push(a.as_ref());
        cur = f.as_ref();
    }
    args.reverse();
    (cur, args)
}

fn eval_hol_term(
    tm: &HTerm,
    env: &BTreeMap<FVarKey, EvalVal>,
    depth: usize,
) -> Result<EvalVal, &'static str> {
    if depth > 256 {
        return Err("eval depth exceeded");
    }
    // Check primitive connectives first (Lock 1 §1.2)
    if let Some((p, q)) = view_imp(tm) {
        let EvalVal::Bool(pv) = eval_hol_term(p, env, depth + 1)? else {
            return Err("imp operand not bool");
        };
        let EvalVal::Bool(qv) = eval_hol_term(q, env, depth + 1)? else {
            return Err("imp operand not bool");
        };
        return Ok(EvalVal::Bool(!pv || qv));
    }
    if let Some((p, q)) = view_and(tm) {
        let EvalVal::Bool(pv) = eval_hol_term(p, env, depth + 1)? else {
            return Err("and operand not bool");
        };
        let EvalVal::Bool(qv) = eval_hol_term(q, env, depth + 1)? else {
            return Err("and operand not bool");
        };
        return Ok(EvalVal::Bool(pv && qv));
    }
    if archive_provers::holes::is_true_term(tm) {
        return Ok(EvalVal::Bool(true));
    }
    if *tm == archive_provers::holes::mk_false() {
        return Ok(EvalVal::Bool(false));
    }
    if let Some((dom, body)) = view_forall(tm) {
        if *dom == HType::bool_ty() {
            let fv_id = 900_000 + (depth as u32);
            let opened = inst_bvar(body, 0, &HTerm::FVar(fv_id, HType::bool_ty()));
            for b in [false, true] {
                let mut sub = env.clone();
                sub.insert(FVarKey::new(fv_id, &HType::bool_ty()), EvalVal::Bool(b));
                if eval_hol_term(&opened, &sub, depth + 1)? != EvalVal::Bool(true) {
                    return Ok(EvalVal::Bool(false));
                }
            }
            return Ok(EvalVal::Bool(true));
        }
        return Err("nested quantifier over non-bool unsupported");
    }
    if let Some((_, lhs, rhs)) = view_eq(tm) {
        let lv = eval_hol_term(lhs, env, depth + 1)?;
        let rv = eval_hol_term(rhs, env, depth + 1)?;
        return Ok(EvalVal::Bool(lv == rv));
    }

    // Beta-redex reduction
    if let HTerm::App(f, arg) = tm {
        if let HTerm::Abs(_, body) = f.as_ref() {
            let reduced = inst_bvar(body, 0, arg);
            return eval_hol_term(&reduced, env, depth + 1);
        }
    }

    match tm {
        HTerm::FVar(id, ty) => env
            .get(&FVarKey::new(*id, ty))
            .cloned()
            .ok_or("unbound fvar"),
        HTerm::BVar(_, _) => Err("unbound bvar"),
        HTerm::Abs(_, _) => Err("higher-order lambda unsupported"),
        HTerm::Const(ext, _) => eval_const_app(*ext, &[], env, depth),
        HTerm::App(_, _) => {
            let (head, args) = flatten_app(tm);
            match head {
                HTerm::Const(ext, _) => eval_const_app(*ext, &args, env, depth),
                _ => Err("unsupported application head"),
            }
        }
    }
}

fn eval_const_app(
    ext: u32,
    args: &[&HTerm],
    env: &BTreeMap<FVarKey, EvalVal>,
    depth: usize,
) -> Result<EvalVal, &'static str> {
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        vals.push(eval_hol_term(a, env, depth + 1)?);
    }
    match (ext, vals.as_slice()) {
        (V2_CONST_EQ, [a, b]) => Ok(EvalVal::Bool(a == b)),
        (C_FALSE, []) => Ok(EvalVal::Bool(false)),
        (C_NOT, [EvalVal::Bool(a)]) => Ok(EvalVal::Bool(!a)),
        (C_OR, [EvalVal::Bool(a), EvalVal::Bool(b)]) => Ok(EvalVal::Bool(*a || *b)),
        (C_BOOL_XOR, [EvalVal::Bool(a), EvalVal::Bool(b)]) => Ok(EvalVal::Bool(*a ^ *b)),
        (C_COND, [EvalVal::Bool(c), t, e]) => Ok(if *c { t.clone() } else { e.clone() }),

        // Nat
        (C_NAT_ZERO, []) => Ok(EvalVal::Nat(0)),
        (C_NAT_SUC, [EvalVal::Nat(n)]) => Ok(EvalVal::Nat(n.saturating_add(1))),
        (C_NAT_PRED, [EvalVal::Nat(n)]) => Ok(EvalVal::Nat(n.saturating_sub(1))),
        (C_NAT_POW2, [EvalVal::Nat(n)]) => Ok(EvalVal::Nat(if *n < 64 { 1u64 << n } else { 0 })),
        (C_NAT_BIT_AT, [EvalVal::Nat(n), EvalVal::Nat(k)]) => {
            Ok(EvalVal::Bool(*k < 64 && ((n >> k) & 1) == 1))
        }

        // Bv8
        (C_BV8_ZERO, []) => Ok(EvalVal::Bv8(0)),
        (C_BV8_ONE, []) => Ok(EvalVal::Bv8(1)),
        (C_BV8_OF_NAT, [EvalVal::Nat(n)]) => Ok(EvalVal::Bv8((*n & 0xFF) as u8)),
        (C_REP_BV8, [EvalVal::Bv8(v)]) => Ok(EvalVal::Nat(u64::from(*v))),
        (C_BV8_ADD, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a.wrapping_add(*b))),
        (C_BV8_SUB, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a.wrapping_sub(*b))),
        (C_BV8_MUL, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a.wrapping_mul(*b))),
        (C_BV8_DIVU, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => {
            Ok(EvalVal::Bv8(if *b == 0 { 0 } else { a / b }))
        }
        (C_BV8_MODU, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => {
            Ok(EvalVal::Bv8(if *b == 0 { 0 } else { a % b }))
        }
        (C_BV8_AND, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a & b)),
        (C_BV8_OR, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a | b)),
        (C_BV8_XOR, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a ^ b)),
        (C_BV8_SHL, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a.wrapping_shl(u32::from(b & 7)))),
        (C_BV8_SHRU, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bv8(a.wrapping_shr(u32::from(b & 7)))),
        (C_BV8_EQ, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bool(a == b)),
        (C_BV8_LTU, [EvalVal::Bv8(a), EvalVal::Bv8(b)]) => Ok(EvalVal::Bool(a < b)),

        // Bv32
        (C_BV32_ZERO, []) => Ok(EvalVal::Bv32(0)),
        (C_BV32_ONE, []) => Ok(EvalVal::Bv32(1)),
        (C_BV32_SUC, [EvalVal::Bv32(a)]) => Ok(EvalVal::Bv32(a.wrapping_add(1))),
        (C_BV32_OF_NAT, [EvalVal::Nat(n)]) => Ok(EvalVal::Bv32((*n & 0xFFFF_FFFF) as u32)),
        (C_REP_BV32, [EvalVal::Bv32(v)]) => Ok(EvalVal::Nat(u64::from(*v))),
        (C_BV32_ADD, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a.wrapping_add(*b))),
        (C_BV32_SUB, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a.wrapping_sub(*b))),
        (C_BV32_MUL, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a.wrapping_mul(*b))),
        (C_BV32_DIVU, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => {
            Ok(EvalVal::Bv32(if *b == 0 { 0 } else { a / b }))
        }
        (C_BV32_MODU, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => {
            Ok(EvalVal::Bv32(if *b == 0 { 0 } else { a % b }))
        }
        (C_BV32_AND, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a & b)),
        (C_BV32_OR, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a | b)),
        (C_BV32_XOR, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a ^ b)),
        (C_BV32_SHL, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a.wrapping_shl(b & 31))),
        (C_BV32_SHRU, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bv32(a.wrapping_shr(b & 31))),
        (C_BV32_EQ, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bool(a == b)),
        (C_BV32_LTU, [EvalVal::Bv32(a), EvalVal::Bv32(b)]) => Ok(EvalVal::Bool(a < b)),

        // Bv64
        (C_BV64_ZERO, []) => Ok(EvalVal::Bv64(0)),
        (C_BV64_ONE, []) => Ok(EvalVal::Bv64(1)),
        (C_BV64_OF_NAT, [EvalVal::Nat(n)]) => Ok(EvalVal::Bv64(*n)),
        (C_REP_BV64, [EvalVal::Bv64(v)]) => Ok(EvalVal::Nat(*v)),
        (C_BV64_ADD, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a.wrapping_add(*b))),
        (C_BV64_SUB, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a.wrapping_sub(*b))),
        (C_BV64_MUL, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a.wrapping_mul(*b))),
        (C_BV64_DIVU, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => {
            Ok(EvalVal::Bv64(if *b == 0 { 0 } else { a / b }))
        }
        (C_BV64_MODU, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => {
            Ok(EvalVal::Bv64(if *b == 0 { 0 } else { a % b }))
        }
        (C_BV64_AND, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a & b)),
        (C_BV64_OR, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a | b)),
        (C_BV64_XOR, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a ^ b)),
        (C_BV64_SHL, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a.wrapping_shl((b & 63) as u32))),
        (C_BV64_SHRU, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bv64(a.wrapping_shr((b & 63) as u32))),
        (C_BV64_EQ, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bool(a == b)),
        (C_BV64_LTU, [EvalVal::Bv64(a), EvalVal::Bv64(b)]) => Ok(EvalVal::Bool(a < b)),

        // Pair
        (C_PAIR, [a, b]) => Ok(EvalVal::Pair(Box::new(a.clone()), Box::new(b.clone()))),
        (C_FST, [EvalVal::Pair(a, _)]) => Ok(a.as_ref().clone()),
        (C_SND, [EvalVal::Pair(_, b)]) => Ok(b.as_ref().clone()),

        // List / Bytes len
        (C_NIL, []) => Ok(EvalVal::List(Vec::new())),
        (C_CONS, [h, EvalVal::List(t)]) => {
            let mut out = Vec::with_capacity(t.len() + 1);
            out.push(h.clone());
            out.extend_from_slice(t);
            Ok(EvalVal::List(out))
        }
        (C_APPEND, [EvalVal::List(a), EvalVal::List(b)]) => {
            let mut out = Vec::with_capacity(a.len() + b.len());
            out.extend_from_slice(a);
            out.extend_from_slice(b);
            Ok(EvalVal::List(out))
        }
        (C_BYTES_LEN, [EvalVal::List(a)]) => Ok(EvalVal::Nat(a.len() as u64)),

        // Sum / Option
        (C_INL, [x]) => Ok(EvalVal::Inl(Box::new(x.clone()))),
        (C_INR, [x]) => Ok(EvalVal::Inr(Box::new(x.clone()))),
        (C_SUM_CASE, _) => Err("sum_case higher-order unsupported"),

        _ => Err("unsupported constant in HOL fragment"),
    }
}

fn shrink_u64_candidates(v: u64) -> Vec<u64> {
    if v == 0 {
        return Vec::new();
    }
    let mut cands = Vec::new();
    cands.push(0);
    // Binary search toward 0
    let mut step = v / 2;
    while step > 0 {
        let cand = v - step;
        if cand < v && !cands.contains(&cand) {
            cands.push(cand);
        }
        if !cands.contains(&step) {
            cands.push(step);
        }
        step /= 2;
    }
    // Bit clearing from MSB to LSB
    for bit in (0..64).rev() {
        let mask = 1u64 << bit;
        if (v & mask) != 0 {
            let cleared = v & !mask;
            if cleared < v && !cands.contains(&cleared) {
                cands.push(cleared);
            }
        }
    }
    cands
}

fn shrink_eval_val(val: &EvalVal) -> Vec<EvalVal> {
    match val {
        EvalVal::Bool(true) => vec![EvalVal::Bool(false)],
        EvalVal::Bool(false) => Vec::new(),
        EvalVal::Nat(n) => shrink_u64_candidates(*n)
            .into_iter()
            .map(EvalVal::Nat)
            .collect(),
        EvalVal::Bv8(v) => shrink_u64_candidates(u64::from(*v))
            .into_iter()
            .map(|x| EvalVal::Bv8(x as u8))
            .collect(),
        EvalVal::Bv32(v) => shrink_u64_candidates(u64::from(*v))
            .into_iter()
            .map(|x| EvalVal::Bv32(x as u32))
            .collect(),
        EvalVal::Bv64(v) => shrink_u64_candidates(*v)
            .into_iter()
            .map(EvalVal::Bv64)
            .collect(),
        EvalVal::Pair(a, b) => {
            let mut out = Vec::new();
            for sa in shrink_eval_val(a) {
                out.push(EvalVal::Pair(Box::new(sa), b.clone()));
            }
            for sb in shrink_eval_val(b) {
                out.push(EvalVal::Pair(a.clone(), Box::new(sb)));
            }
            out
        }
        EvalVal::List(items) => {
            let mut out = Vec::new();
            if !items.is_empty() {
                out.push(EvalVal::List(Vec::new()));
                for idx in (0..items.len()).rev() {
                    let mut dropped = items.clone();
                    dropped.remove(idx);
                    out.push(EvalVal::List(dropped));
                }
                for idx in 0..items.len() {
                    for si in shrink_eval_val(&items[idx]) {
                        let mut mutated = items.clone();
                        mutated[idx] = si;
                        out.push(EvalVal::List(mutated));
                    }
                }
            }
            out
        }
        EvalVal::Inl(x) => shrink_eval_val(x)
            .into_iter()
            .map(|s| EvalVal::Inl(Box::new(s)))
            .collect(),
        EvalVal::Inr(x) => shrink_eval_val(x)
            .into_iter()
            .map(|s| EvalVal::Inr(Box::new(s)))
            .collect(),
    }
}

// ============================================================================
// Main Entrypoint: `falsify` (Lock 2 §3.1)
// ============================================================================

pub fn falsify(target: &FalsifyTarget, cfg: &FalsifyConfig) -> FalsifyReport {
    let start = Instant::now();
    let budget = Duration::from_millis(cfg.budget_ms);
    match target {
        FalsifyTarget::HolGoal(goal) => falsify_hol_goal(goal, cfg, start, budget),
        FalsifyTarget::Checker { code, corpus } => {
            falsify_checker(code, corpus, cfg, start, budget)
        }
        FalsifyTarget::Machine(ir) => falsify_machine(ir, cfg, start, budget),
    }
}

fn falsify_hol_goal(
    goal: &HTerm,
    cfg: &FalsifyConfig,
    start: Instant,
    budget: Duration,
) -> FalsifyReport {
    let target_ref = holw_sdk::v2::hash_v2_thm(goal)
        .map(|d| d.to_hex())
        .unwrap_or_else(|_| "hol_goal".to_string());
    let repro_cmd = format!(
        "wrela falsify --goal <goal> --seed 0x{:016x} --max-samples {} --shrink-steps {} --json",
        cfg.seed, cfg.max_samples, cfg.shrink_steps
    );

    // Strip outer `∀` binders into fresh FVars in declaration order.
    let mut body = goal.clone();
    let mut vars: Vec<(u32, HType)> = Vec::new();
    let mut next_id = archive_provers::holes::max_fvar_id(&body).saturating_add(1);
    while let Some((dom, inner)) = view_forall(&body) {
        let fv = HTerm::FVar(next_id, dom.clone());
        vars.push((next_id, dom.clone()));
        next_id = next_id.saturating_add(1);
        body = inst_bvar(inner, 0, &fv);
    }
    collect_decl_vars(&body, &mut vars);

    let mut frag_types = Vec::with_capacity(vars.len());
    for (_, ty) in &vars {
        let Some(ft) = classify_frag_type(ty) else {
            return FalsifyReport {
                schema_version: FALSIFY_SCHEMA_VERSION,
                target_kind: "hol_goal",
                target_ref,
                seed: cfg.seed,
                samples_tested: 0,
                shrink_steps: 0,
                verdict: FalsifyVerdict::UnsupportedFragment,
                counterexample: None,
                error: Some("unsupported type in HOL goal fragment".to_string()),
                elapsed_ms: start.elapsed().as_millis() as u64,
                repro_cmd,
            };
        };
        frag_types.push(ft);
    }

    let mut rng = SplitMix64::new(cfg.seed);
    let max_samples = if vars.is_empty() { 1 } else { cfg.max_samples };
    let mut samples_tested = 0u32;

    for sample_idx in 0..max_samples {
        if (sample_idx & 63) == 0 && start.elapsed() >= budget {
            return FalsifyReport {
                schema_version: FALSIFY_SCHEMA_VERSION,
                target_kind: "hol_goal",
                target_ref,
                seed: cfg.seed,
                samples_tested,
                shrink_steps: 0,
                verdict: FalsifyVerdict::Timeout,
                counterexample: None,
                error: Some(format!("exceeded budget_ms={}", cfg.budget_ms)),
                elapsed_ms: start.elapsed().as_millis() as u64,
                repro_cmd,
            };
        }
        let mut assignment = Vec::with_capacity(vars.len());
        let mut env = BTreeMap::new();
        for (vi, (vid, vty)) in vars.iter().enumerate() {
            let val = sample_frag_value(&frag_types[vi], sample_idx as usize, vi, &mut rng);
            env.insert(FVarKey::new(*vid, vty), val.clone());
            assignment.push(val);
        }
        samples_tested += 1;

        match eval_hol_term(&body, &env, 0) {
            Ok(EvalVal::Bool(true)) => {}
            Ok(EvalVal::Bool(false)) => {
                // Found counterexample! Shrink deterministically in declaration order.
                let mut used_shrinks = 0u32;
                let mut cur = assignment;
                let mut improved = true;
                while improved && used_shrinks < cfg.shrink_steps {
                    improved = false;
                    for vi in 0..vars.len() {
                        if used_shrinks >= cfg.shrink_steps {
                            break;
                        }
                        let cands = shrink_eval_val(&cur[vi]);
                        for cand in cands {
                            if used_shrinks >= cfg.shrink_steps {
                                break;
                            }
                            let mut trial = cur.clone();
                            trial[vi] = cand;
                            let mut tenv = BTreeMap::new();
                            for (k, (vid, vty)) in vars.iter().enumerate() {
                                tenv.insert(FVarKey::new(*vid, vty), trial[k].clone());
                            }
                            used_shrinks += 1;
                            if matches!(eval_hol_term(&body, &tenv, 0), Ok(EvalVal::Bool(false))) {
                                cur = trial;
                                improved = true;
                                break;
                            }
                        }
                    }
                }
                let bindings = vars
                    .iter()
                    .enumerate()
                    .map(|(i, (vid, _))| (format!("v{vid}"), cur[i].format_binding()))
                    .collect();
                return FalsifyReport {
                    schema_version: FALSIFY_SCHEMA_VERSION,
                    target_kind: "hol_goal",
                    target_ref,
                    seed: cfg.seed,
                    samples_tested,
                    shrink_steps: used_shrinks,
                    verdict: FalsifyVerdict::CounterexampleFound,
                    counterexample: Some(FalsifyCounterexample {
                        kind: "bindings",
                        bindings,
                        raw_input_hex: String::new(),
                        expected: "true".to_string(),
                        actual: "false".to_string(),
                        trace: Vec::new(),
                    }),
                    error: None,
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    repro_cmd,
                };
            }
            Ok(_) | Err(_) => {
                return FalsifyReport {
                    schema_version: FALSIFY_SCHEMA_VERSION,
                    target_kind: "hol_goal",
                    target_ref,
                    seed: cfg.seed,
                    samples_tested,
                    shrink_steps: 0,
                    verdict: FalsifyVerdict::UnsupportedFragment,
                    counterexample: None,
                    error: Some("unsupported operator or non-bool HOL goal".to_string()),
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    repro_cmd,
                };
            }
        }
    }

    FalsifyReport {
        schema_version: FALSIFY_SCHEMA_VERSION,
        target_kind: "hol_goal",
        target_ref,
        seed: cfg.seed,
        samples_tested,
        shrink_steps: 0,
        verdict: FalsifyVerdict::NoCounterexampleFound,
        counterexample: None,
        error: None,
        elapsed_ms: start.elapsed().as_millis() as u64,
        repro_cmd,
    }
}

fn is_checker_failure(expect_accept: bool, out: ChkVmOut) -> bool {
    if out.status == VM_TRAP || out.status == VM_OOF {
        return true;
    }
    if !expect_accept && out.status == VM_ACCEPT {
        return true;
    }
    if expect_accept && out.status != VM_ACCEPT {
        return true;
    }
    false
}

fn falsify_checker(
    code: &[u8],
    corpus: &[CheckerCase],
    cfg: &FalsifyConfig,
    start: Instant,
    budget: Duration,
) -> FalsifyReport {
    let target_ref = holw_sdk::v2::hv2_prog(code)
        .map(|d| d.to_hex())
        .unwrap_or_else(|_| "checker".to_string());
    let repro_cmd = format!(
        "wrela falsify --checker <checker> --corpus <corpus> --seed 0x{:016x} --max-samples {} --shrink-steps {} --json",
        cfg.seed, cfg.max_samples, cfg.shrink_steps
    );

    if code.len() < 4 || !code.len().is_multiple_of(4) {
        return FalsifyReport {
            schema_version: FALSIFY_SCHEMA_VERSION,
            target_kind: "checker",
            target_ref,
            seed: cfg.seed,
            samples_tested: 0,
            shrink_steps: 0,
            verdict: FalsifyVerdict::Error,
            counterexample: None,
            error: Some("checker bytecode must be non-empty multiple of 4 bytes".to_string()),
            elapsed_ms: start.elapsed().as_millis() as u64,
            repro_cmd,
        };
    }

    let mut runner = ChkVmRunner::new();
    let mut rng = SplitMix64::new(cfg.seed);
    let mut samples_tested = 0u32;

    // 1. Evaluate every explicit corpus case first.
    for (ci, case) in corpus.iter().enumerate() {
        if (ci & 31) == 0 && start.elapsed() >= budget {
            return FalsifyReport {
                schema_version: FALSIFY_SCHEMA_VERSION,
                target_kind: "checker",
                target_ref,
                seed: cfg.seed,
                samples_tested,
                shrink_steps: 0,
                verdict: FalsifyVerdict::Timeout,
                counterexample: None,
                error: Some(format!("exceeded budget_ms={}", cfg.budget_ms)),
                elapsed_ms: start.elapsed().as_millis() as u64,
                repro_cmd,
            };
        }
        samples_tested += 1;
        let out = runner.run_envelope(code, &case.claim_pkg, &case.cert, DEFAULT_CHK_FUEL);
        if is_checker_failure(case.expect_accept, out) {
            let (shrunk_cert, shrinks, final_out) =
                shrink_checker_cert(&mut runner, code, &case.claim_pkg, &case.cert, case.expect_accept, out, cfg.shrink_steps);
            return FalsifyReport {
                schema_version: FALSIFY_SCHEMA_VERSION,
                target_kind: "checker",
                target_ref,
                seed: cfg.seed,
                samples_tested,
                shrink_steps: shrinks,
                verdict: FalsifyVerdict::CounterexampleFound,
                counterexample: Some(FalsifyCounterexample {
                    kind: "checker_input",
                    bindings: vec![
                        ("corpus_index".to_string(), ci.to_string()),
                        ("pc".to_string(), final_out.pc.to_string()),
                        ("trap".to_string(), final_out.trap.to_string()),
                        ("fuel_used".to_string(), format!("0x{:x}", final_out.fuel_used)),
                    ],
                    raw_input_hex: bytes_to_hex(&shrunk_cert),
                    expected: if case.expect_accept { "accept" } else { "reject" }.to_string(),
                    actual: vm_status_name(final_out.status).to_string(),
                    trace: Vec::new(),
                }),
                error: None,
                elapsed_ms: start.elapsed().as_millis() as u64,
                repro_cmd,
            };
        }
    }

    // 2. Deterministic mutation fuzzing of reject cases' certificates (cannot turn a reject claim into a valid claim!).
    let reject_cases: Vec<&CheckerCase> = corpus.iter().filter(|c| !c.expect_accept).collect();
    if !reject_cases.is_empty() {
        let remaining = cfg.max_samples.saturating_sub(samples_tested);
        for step in 0..remaining {
            if (step & 31) == 0 && start.elapsed() >= budget {
                return FalsifyReport {
                    schema_version: FALSIFY_SCHEMA_VERSION,
                    target_kind: "checker",
                    target_ref,
                    seed: cfg.seed,
                    samples_tested,
                    shrink_steps: 0,
                    verdict: FalsifyVerdict::Timeout,
                    counterexample: None,
                    error: Some(format!("exceeded budget_ms={}", cfg.budget_ms)),
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    repro_cmd,
                };
            }
            let base = reject_cases[(step as usize) % reject_cases.len()];
            let mut cert = base.cert.clone();
            let mut_kind = rng.next_u32() % 4;
            match mut_kind {
                0 => {
                    let len = (rng.next_u32() % 32) as usize;
                    cert.clear();
                    for _ in 0..len {
                        cert.push((rng.next_u64() & 0xFF) as u8);
                    }
                }
                1 if !cert.is_empty() => {
                    let idx = (rng.next_u64() as usize) % cert.len();
                    cert[idx] ^= 1u8 << (rng.next_u32() & 7);
                }
                2 => {
                    let off = BOUNDARY_LINMEM_OFFSETS[(step as usize) % BOUNDARY_LINMEM_OFFSETS.len()];
                    cert.extend_from_slice(&off.to_le_bytes());
                }
                _ => {
                    let w = BOUNDARY_WORDS[(step as usize) % BOUNDARY_WORDS.len()];
                    cert.extend_from_slice(&w.to_le_bytes());
                }
            }
            samples_tested += 1;
            let out = runner.run_envelope(code, &base.claim_pkg, &cert, DEFAULT_CHK_FUEL);
            if is_checker_failure(false, out) {
                let (shrunk_cert, shrinks, final_out) = shrink_checker_cert(
                    &mut runner,
                    code,
                    &base.claim_pkg,
                    &cert,
                    false,
                    out,
                    cfg.shrink_steps,
                );
                return FalsifyReport {
                    schema_version: FALSIFY_SCHEMA_VERSION,
                    target_kind: "checker",
                    target_ref,
                    seed: cfg.seed,
                    samples_tested,
                    shrink_steps: shrinks,
                    verdict: FalsifyVerdict::CounterexampleFound,
                    counterexample: Some(FalsifyCounterexample {
                        kind: "checker_input",
                        bindings: vec![
                            ("pc".to_string(), final_out.pc.to_string()),
                            ("trap".to_string(), final_out.trap.to_string()),
                            ("fuel_used".to_string(), format!("0x{:x}", final_out.fuel_used)),
                        ],
                        raw_input_hex: bytes_to_hex(&shrunk_cert),
                        expected: "reject".to_string(),
                        actual: vm_status_name(final_out.status).to_string(),
                        trace: Vec::new(),
                    }),
                    error: None,
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    repro_cmd,
                };
            }
        }
    }

    FalsifyReport {
        schema_version: FALSIFY_SCHEMA_VERSION,
        target_kind: "checker",
        target_ref,
        seed: cfg.seed,
        samples_tested,
        shrink_steps: 0,
        verdict: FalsifyVerdict::NoCounterexampleFound,
        counterexample: None,
        error: None,
        elapsed_ms: start.elapsed().as_millis() as u64,
        repro_cmd,
    }
}

fn shrink_checker_cert(
    runner: &mut ChkVmRunner,
    code: &[u8],
    claim_pkg: &[u8],
    init_cert: &[u8],
    expect_accept: bool,
    init_out: ChkVmOut,
    max_steps: u32,
) -> (Vec<u8>, u32, ChkVmOut) {
    let mut cur = init_cert.to_vec();
    let mut cur_out = init_out;
    let mut steps = 0u32;

    // Try empty cert first
    if !cur.is_empty() && steps < max_steps {
        steps += 1;
        let out = runner.run_envelope(code, claim_pkg, &[], DEFAULT_CHK_FUEL);
        if is_checker_failure(expect_accept, out) {
            return (Vec::new(), steps, out);
        }
    }

    let mut improved = true;
    while improved && steps < max_steps {
        improved = false;
        // Drop bytes from back
        if !cur.is_empty() {
            let half = cur.len() / 2;
            if half < cur.len() && steps < max_steps {
                steps += 1;
                let cand = cur[..half].to_vec();
                let out = runner.run_envelope(code, claim_pkg, &cand, DEFAULT_CHK_FUEL);
                if is_checker_failure(expect_accept, out) {
                    cur = cand;
                    cur_out = out;
                    improved = true;
                    continue;
                }
            }
            for i in (0..cur.len()).rev() {
                if steps >= max_steps {
                    break;
                }
                let mut cand = cur.clone();
                cand.remove(i);
                steps += 1;
                let out = runner.run_envelope(code, claim_pkg, &cand, DEFAULT_CHK_FUEL);
                if is_checker_failure(expect_accept, out) {
                    cur = cand;
                    cur_out = out;
                    improved = true;
                    break;
                }
            }
        }
    }
    (cur, steps, cur_out)
}

fn sample_ir_value(ty: &IrType, rng: &mut SplitMix64) -> Value {
    match ty {
        IrType::Bool => Value::Bool((rng.next_u64() & 1) == 1),
        IrType::U32 => {
            let pick = rng.next_u32();
            if (pick & 3) == 0 {
                Value::U32(BOUNDARY_WORDS[(pick as usize >> 2) % BOUNDARY_WORDS.len()])
            } else {
                Value::U32(rng.next_u32() % 64)
            }
        }
        IrType::Range { start: lo, end: hi } => {
            if lo >= hi {
                Value::U32(*lo)
            } else {
                let span = u64::from(*hi - *lo).saturating_add(1);
                Value::U32(lo.saturating_add((rng.next_u64() % span) as u32))
            }
        }
        IrType::Q16 => Value::Q16((rng.next_u64() % 64) as i32),
        IrType::Unit => Value::Unit,
        IrType::Enum { variants, .. } => Value::Reply(
            variants
                .get((rng.next_u64() as usize) % variants.len().max(1))
                .cloned()
                .unwrap_or_default(),
        ),
        _ => Value::U32(0),
    }
}

fn falsify_machine(
    ir: &MachineIr,
    cfg: &FalsifyConfig,
    start: Instant,
    budget: Duration,
) -> FalsifyReport {
    let target_ref = ir.name.clone();
    let repro_cmd = format!(
        "wrela falsify --machine <machine.wrela> --seed 0x{:016x} --max-samples {} --shrink-steps {} --json",
        cfg.seed, cfg.max_samples, cfg.shrink_steps
    );

    // 1. Run `machine_check` BFS first (shortest counterexample within shallow bound).
    let bfs_cfg = MachineCheckConfig {
        max_depth: 5,
        max_states: 128,
        max_transitions: 1024,
    };
    let mut machines = BTreeMap::new();
    machines.insert(ir.name.clone(), ir.clone());
    let prog = ProgramIr {
        machines,
        deploys: Vec::new(),
    };
    let report = check_machine_ir("<memory>", "", &prog, ir, bfs_cfg);
    if !report.ok {
        if let Some(diag) = report.diagnostics.first() {
            let trace: Vec<TraceEventRow> = diag
                .counterexample_trace
                .iter()
                .map(|st| TraceEventRow {
                    step: st.step as u32,
                    event: st.event.clone(),
                    args: st.args.clone(),
                    reply: String::new(),
                })
                .collect();
            return FalsifyReport {
                schema_version: FALSIFY_SCHEMA_VERSION,
                target_kind: "machine",
                target_ref,
                seed: cfg.seed,
                samples_tested: report.transitions_explored.max(1) as u32,
                shrink_steps: 0,
                verdict: FalsifyVerdict::CounterexampleFound,
                counterexample: Some(FalsifyCounterexample {
                    kind: "event_trace",
                    bindings: vec![("clause".to_string(), diag.clause_name.clone())],
                    raw_input_hex: String::new(),
                    expected: "invariants_hold".to_string(),
                    actual: diag.code.clone(),
                    trace,
                }),
                error: None,
                elapsed_ms: start.elapsed().as_millis() as u64,
                repro_cmd,
            };
        }
    }

    // 2. Deterministic seeded random traces using `SplitMix64` + `eval_machine_step_allowed`.
    let mut rng = SplitMix64::new(cfg.seed);
    let mut samples_tested = report.transitions_explored as u32;
    let init_st = match initial_state(ir) {
        Ok(s) => s,
        Err(e) => {
            return FalsifyReport {
                schema_version: FALSIFY_SCHEMA_VERSION,
                target_kind: "machine",
                target_ref,
                seed: cfg.seed,
                samples_tested,
                shrink_steps: 0,
                verdict: FalsifyVerdict::Error,
                counterexample: None,
                error: Some(format!("initial_state error: {e}")),
                elapsed_ms: start.elapsed().as_millis() as u64,
                repro_cmd,
            };
        }
    };

    if ir.events.is_empty() {
        return FalsifyReport {
            schema_version: FALSIFY_SCHEMA_VERSION,
            target_kind: "machine",
            target_ref,
            seed: cfg.seed,
            samples_tested,
            shrink_steps: 0,
            verdict: FalsifyVerdict::NoCounterexampleFound,
            counterexample: None,
            error: None,
            elapsed_ms: start.elapsed().as_millis() as u64,
            repro_cmd,
        };
    }

    let max_traces = cfg.max_samples.min(512);
    for t_idx in 0..max_traces {
        if (t_idx & 15) == 0 && start.elapsed() >= budget {
            return FalsifyReport {
                schema_version: FALSIFY_SCHEMA_VERSION,
                target_kind: "machine",
                target_ref,
                seed: cfg.seed,
                samples_tested,
                shrink_steps: 0,
                verdict: FalsifyVerdict::Timeout,
                counterexample: None,
                error: Some(format!("exceeded budget_ms={}", cfg.budget_ms)),
                elapsed_ms: start.elapsed().as_millis() as u64,
                repro_cmd,
            };
        }
        let mut st = init_st.clone();
        let mut trace_rows = Vec::new();
        let trace_len = 1 + ((rng.next_u32() % 12) as usize);
        for step_num in 0..trace_len {
            let ev = &ir.events[(rng.next_u64() as usize) % ir.events.len()];
            let mut arg_vals = Vec::with_capacity(ev.params.len());
            let mut arg_strs = Vec::with_capacity(ev.params.len());
            for (_, pty) in &ev.params {
                let v = sample_ir_value(pty, &mut rng);
                arg_strs.push(format_value(&v));
                arg_vals.push(v);
            }
            let call = EventCall {
                name: ev.name.clone(),
                args: arg_vals,
            };
            samples_tested += 1;
            let Ok(outcomes) = eval_machine_step_allowed(ir, &st, &call) else {
                break;
            };
            let Some(step_res) = outcomes
                .get((rng.next_u64() as usize) % outcomes.len().max(1))
                .cloned()
            else {
                break;
            };
            trace_rows.push(TraceEventRow {
                step: step_num as u32,
                event: ev.name.clone(),
                args: arg_strs,
                reply: format_value(&step_res.reply),
            });
            st = step_res.next_state;

            for inv in &ir.invariants {
                if matches!(eval_bool_expr(ir, &st, &inv.expr), Ok(false)) {
                    return FalsifyReport {
                        schema_version: FALSIFY_SCHEMA_VERSION,
                        target_kind: "machine",
                        target_ref,
                        seed: cfg.seed,
                        samples_tested,
                        shrink_steps: 0,
                        verdict: FalsifyVerdict::CounterexampleFound,
                        counterexample: Some(FalsifyCounterexample {
                            kind: "event_trace",
                            bindings: vec![("invariant".to_string(), inv.name.clone())],
                            raw_input_hex: String::new(),
                            expected: "true".to_string(),
                            actual: "false".to_string(),
                            trace: trace_rows,
                        }),
                        error: None,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                        repro_cmd,
                    };
                }
            }
        }
    }

    FalsifyReport {
        schema_version: FALSIFY_SCHEMA_VERSION,
        target_kind: "machine",
        target_ref,
        seed: cfg.seed,
        samples_tested,
        shrink_steps: 0,
        verdict: FalsifyVerdict::NoCounterexampleFound,
        counterexample: None,
        error: None,
        elapsed_ms: start.elapsed().as_millis() as u64,
        repro_cmd,
    }
}

// ============================================================================
// Private Deterministic JSON Writer (Lock 2 §3.1 & §7.3)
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

impl FalsifyReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"digest_alg":"#,
            self.schema_version
        );
        push_json_escaped(&mut out, DIGEST_ALG_NAME_V2);
        out.push_str(r#","target_kind":"#);
        push_json_escaped(&mut out, self.target_kind);
        out.push_str(r#","target_ref":"#);
        push_json_escaped(&mut out, &self.target_ref);
        let _ = write!(
            out,
            r#","seed":"0x{:016x}","samples_tested":{},"shrink_steps":{},"verdict":"#,
            self.seed, self.samples_tested, self.shrink_steps
        );
        push_json_escaped(&mut out, self.verdict.as_str());
        out.push_str(r#","counterexample":"#);
        match &self.counterexample {
            None => out.push_str("null"),
            Some(ce) => {
                out.push_str(r#"{"kind":"#);
                push_json_escaped(&mut out, ce.kind);
                out.push_str(r#","bindings":["#);
                for (i, (k, v)) in ce.bindings.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push('[');
                    push_json_escaped(&mut out, k);
                    out.push(',');
                    push_json_escaped(&mut out, v);
                    out.push(']');
                }
                out.push_str(r#"],"raw_input_hex":"#);
                push_json_escaped(&mut out, &ce.raw_input_hex);
                out.push_str(r#","expected":"#);
                push_json_escaped(&mut out, &ce.expected);
                out.push_str(r#","actual":"#);
                push_json_escaped(&mut out, &ce.actual);
                out.push_str(r#","trace":["#);
                for (i, row) in ce.trace.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, r#"{{"step":{},"event":"#, row.step);
                    push_json_escaped(&mut out, &row.event);
                    out.push_str(r#","args":["#);
                    for (j, a) in row.args.iter().enumerate() {
                        if j > 0 {
                            out.push(',');
                        }
                        push_json_escaped(&mut out, a);
                    }
                    out.push_str(r#"],"reply":"#);
                    push_json_escaped(&mut out, &row.reply);
                    out.push_str("}}");
                }
                out.push_str("]}");
            }
        }
        out.push_str(r#","error":"#);
        match &self.error {
            Some(e) => push_json_escaped(&mut out, e),
            None => out.push_str("null"),
        }
        let _ = write!(out, r#","elapsed_ms":{},"repro_cmd":"#, self.elapsed_ms);
        push_json_escaped(&mut out, &self.repro_cmd);
        out.push('}');
        out
    }
}
