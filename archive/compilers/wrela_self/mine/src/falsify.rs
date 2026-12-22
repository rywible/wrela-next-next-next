//! Op `0x01 FALSIFY` (Lock 2 §3.1 & §6.4): fuel-metered deterministic counterexample search
//! and shrinking across `HolGoal`, `Checker` (ChkISA), and `Machine` (`MIR2`), guaranteeing
//! `ReportedTracesReplay` and `DetParVm` lane invariance (`lanes ∈ {1, 2, 4, 8}`).

use std::collections::{BTreeMap, BTreeSet};

use holw_sdk::v2::{V2Term, V2Type, DIGEST_ALG_NAME_V2, V2_CONST_EQ, V2_TY_BOOL};

use crate::chkisa::{ChkVmBuf, VM_ACCEPT, VM_OOF, VM_TRAP};
use crate::detpar::{
    detpar_map, SplitMix64, BV32_BOUNDARY_WORDS, BV64_BOUNDARY_WORDS, NAT_BOUNDARY_VALUES,
};
use crate::json::{escape_json_str, fmt_u64_hex16, hex_encode, push_u64_json};
use crate::mir2::{
    eval_machine_trace, mir2_digest, MirMachine, MirType, MirValue, TraceCall,
};
use crate::wire::{BinReader, BinWriter, MineAuthorityGate, WireError};

// Recognized HOL-W constant IDs for the Lock 2 §3.1 evaluable fragment
const TY_PAIR: u32 = 0x3000_0022;
const TY_NAT: u32 = 0x3000_0104;
const C_NAT_ZERO: u32 = 0x3000_0107;
const C_NAT_SUC: u32 = 0x3000_0108;
const TY_LIST: u32 = 0x3000_0123;
const C_LIST_NIL: u32 = 0x3000_0126;
const C_LIST_CONS: u32 = 0x3000_0127;
const C_NAT_ADD: u32 = 0x3012_0012;
const C_NAT_SUB: u32 = 0x3012_0013;
const C_NAT_MUL: u32 = 0x3012_0014;
const C_NAT_LE: u32 = 0x3012_0015;
const C_NAT_LT: u32 = 0x3012_0016;
const C_NAT_DIV: u32 = 0x3012_0017;
const C_NAT_MOD: u32 = 0x3012_0018;
const TY_BV32: u32 = 0x3013_0002;
const TY_BV64: u32 = 0x3013_0003;
const C_BV32_ADD: u32 = 0x3013_0010;
const C_BV32_SUB: u32 = 0x3013_0011;
const C_BV32_MUL: u32 = 0x3013_0012;
const C_BV32_XOR: u32 = 0x3013_0013;
const C_BV32_AND: u32 = 0x3013_0014;
const C_BV32_OR: u32 = 0x3013_0015;
const C_BV32_SHL: u32 = 0x3013_0016;
const C_BV32_SHR: u32 = 0x3013_0017;
const C_BV32_LTU: u32 = 0x3013_0018;
const C_TRUE: u32 = 0x3020_0060;
const C_FALSE: u32 = 0x3020_0061;
const C_AND: u32 = 0x3020_0062;
const C_IMP: u32 = 0x3020_0063;
const C_NOT: u32 = 0x3020_0064;
const C_FORALL: u32 = 0x3020_0065;
const C_OR: u32 = 0x3020_0067;
const C_NAT_LE_5: u32 = 0x3020_0070;
const C_NAT_LT_5: u32 = 0x3020_0071;
const C_NAT_ADD_5: u32 = 0x3020_0072;
const C_NAT_SUB_5: u32 = 0x3020_0073;
const C_NAT_MUL_5: u32 = 0x3020_0074;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerCase {
    pub claim_pkg: Vec<u8>,
    pub cert: Vec<u8>,
    pub expect_accept: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FalsifyTarget {
    HolGoal {
        goal_ref: String,
        term: V2Term,
    },
    Checker {
        target_ref: String,
        code: Vec<u8>,
        corpus: Vec<CheckerCase>,
    },
    Machine {
        target_ref: String,
        mir2_bytes: Vec<u8>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FalsifyRequest {
    pub target: FalsifyTarget,
    pub max_samples: u32,
    pub shrink_steps: u32,
    pub max_depth: u32,
}

impl FalsifyRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(256);
        w.push_le32(self.max_samples);
        w.push_le32(self.shrink_steps);
        w.push_le32(self.max_depth);
        match &self.target {
            FalsifyTarget::HolGoal { goal_ref, term } => {
                w.push_u8(0);
                w.push_str(goal_ref);
                let canon = holw_sdk::v2::canon_term(term).unwrap_or_default();
                w.push_bytes(&canon);
            }
            FalsifyTarget::Checker {
                target_ref,
                code,
                corpus,
            } => {
                w.push_u8(1);
                w.push_str(target_ref);
                w.push_bytes(code);
                w.push_le32(corpus.len() as u32);
                for c in corpus {
                    w.push_bytes(&c.claim_pkg);
                    w.push_bytes(&c.cert);
                    w.push_u8(u8::from(c.expect_accept));
                }
            }
            FalsifyTarget::Machine {
                target_ref,
                mir2_bytes,
            } => {
                w.push_u8(2);
                w.push_str(target_ref);
                w.push_bytes(mir2_bytes);
            }
        }
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let max_samples = r.read_le32()?;
        let shrink_steps = r.read_le32()?;
        let max_depth = r.read_le32()?;
        let kind = r.read_u8()?;
        let target = match kind {
            0 => {
                let goal_ref = r.read_str()?;
                let canon = r.read_bytes()?;
                let term = decode_canon_term(canon)?;
                FalsifyTarget::HolGoal { goal_ref, term }
            }
            1 => {
                let target_ref = r.read_str()?;
                let code = r.read_bytes()?.to_vec();
                let nc = r.read_le32()? as usize;
                let mut corpus = Vec::with_capacity(nc.min(4096));
                for _ in 0..nc {
                    let claim_pkg = r.read_bytes()?.to_vec();
                    let cert = r.read_bytes()?.to_vec();
                    let expect_accept = r.read_u8()? != 0;
                    corpus.push(CheckerCase {
                        claim_pkg,
                        cert,
                        expect_accept,
                    });
                }
                FalsifyTarget::Checker {
                    target_ref,
                    code,
                    corpus,
                }
            }
            2 => {
                let target_ref = r.read_str()?;
                let mir2_bytes = r.read_bytes()?.to_vec();
                FalsifyTarget::Machine {
                    target_ref,
                    mir2_bytes,
                }
            }
            other => return Err(WireError::UnknownTag(other)),
        };
        r.expect_eof()?;
        Ok(Self {
            target,
            max_samples,
            shrink_steps,
            max_depth,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceStepJson {
    pub step: usize,
    pub event: String,
    pub args: Vec<String>,
    pub reply: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FalsifyCounterexample {
    pub kind: String, // "bindings" | "checker_input" | "event_trace"
    pub bindings: Vec<(String, String)>,
    pub raw_input_hex: String,
    pub expected: String,
    pub actual: String,
    pub trace: Vec<TraceStepJson>,
    pub replayed_verified: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FalsifyReport {
    pub target_kind: String,
    pub target_ref: String,
    pub seed: u64,
    pub samples_tested: u32,
    pub shrink_steps: u32,
    pub verdict: String,
    pub counterexample: Option<FalsifyCounterexample>,
    pub error: Option<String>,
    pub fuel_used: u64,
    pub repro_cmd: String,
}

impl FalsifyReport {
    /// Deterministic Lock 2 §3.1 / §6.4 JSON output (`fuel_used` instead of `elapsed_ms`).
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"target_kind\":");
        escape_json_str(&self.target_kind, &mut out);
        out.push_str(",\"target_ref\":");
        escape_json_str(&self.target_ref, &mut out);
        out.push_str(",\"seed\":");
        escape_json_str(&fmt_u64_hex16(self.seed), &mut out);
        out.push_str(&format!(
            ",\"samples_tested\":{},\"shrink_steps\":{},\"verdict\":",
            self.samples_tested, self.shrink_steps
        ));
        escape_json_str(&self.verdict, &mut out);
        out.push_str(",\"counterexample\":");
        match &self.counterexample {
            None => out.push_str("null"),
            Some(ce) => {
                out.push_str("{\"kind\":");
                escape_json_str(&ce.kind, &mut out);
                out.push_str(",\"bindings\":[");
                for (i, (k, v)) in ce.bindings.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push('[');
                    escape_json_str(k, &mut out);
                    out.push(',');
                    escape_json_str(v, &mut out);
                    out.push(']');
                }
                out.push_str("],\"raw_input_hex\":");
                escape_json_str(&ce.raw_input_hex, &mut out);
                out.push_str(",\"expected\":");
                escape_json_str(&ce.expected, &mut out);
                out.push_str(",\"actual\":");
                escape_json_str(&ce.actual, &mut out);
                out.push_str(",\"trace\":[");
                for (i, st) in ce.trace.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push_str(&format!("{{\"step\":{},\"event\":", st.step));
                    escape_json_str(&st.event, &mut out);
                    out.push_str(",\"args\":[");
                    for (j, a) in st.args.iter().enumerate() {
                        if j > 0 {
                            out.push(',');
                        }
                        escape_json_str(a, &mut out);
                    }
                    out.push_str("],\"reply\":");
                    escape_json_str(&st.reply, &mut out);
                    out.push('}');
                }
                out.push_str(&format!("],\"replayed_verified\":{}}}", ce.replayed_verified));
            }
        }
        out.push_str(",\"error\":");
        match &self.error {
            None => out.push_str("null"),
            Some(e) => escape_json_str(e, &mut out),
        }
        out.push_str(",\"fuel_used\":");
        push_u64_json(self.fuel_used, &mut out);
        out.push_str(",\"repro_cmd\":");
        escape_json_str(&self.repro_cmd, &mut out);
        out.push_str("}\n");
        out
    }
}

/// Execute `0x01 FALSIFY` deterministically across `lanes` (`DetParVm` invariant).
pub fn run_falsify(
    req: &FalsifyRequest,
    seed: u64,
    fuel_budget: u64,
    lanes: usize,
    gate: &mut MineAuthorityGate,
) -> Result<(FalsifyReport, u64), WireError> {
    let report = match &req.target {
        FalsifyTarget::HolGoal { goal_ref, term } => {
            falsify_hol_goal(goal_ref, term, req.max_samples, req.shrink_steps, seed, fuel_budget, lanes)
        }
        FalsifyTarget::Checker {
            target_ref,
            code,
            corpus,
        } => falsify_checker(target_ref, code, corpus, seed, fuel_budget, lanes),
        FalsifyTarget::Machine {
            target_ref,
            mir2_bytes,
        } => falsify_machine(
            target_ref,
            mir2_bytes,
            req.max_samples,
            req.shrink_steps,
            req.max_depth,
            seed,
            fuel_budget,
            lanes,
        ),
    };
    let fuel_used = report.fuel_used;
    gate.emit_json(1, &report.to_json())?;
    Ok((report, fuel_used))
}

// ============================================================================
// 1. HOL-W Goal Falsifier (Lock 2 §3.1 Fragment)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum HolVal {
    Bool(bool),
    Nat(u64),
    Bv32(u32),
    Bv64(u64),
    List(Vec<HolVal>),
    Pair(Box<HolVal>, Box<HolVal>),
}

impl HolVal {
    fn fmt_val(&self) -> String {
        match self {
            Self::Bool(b) => b.to_string(),
            Self::Nat(n) => n.to_string(),
            Self::Bv32(w) => format!("0x{w:08x}"),
            Self::Bv64(w) => format!("0x{w:016x}"),
            Self::List(xs) => {
                let s: Vec<String> = xs.iter().map(Self::fmt_val).collect();
                format!("[{}]", s.join(","))
            }
            Self::Pair(a, b) => format!("({},{})", a.fmt_val(), b.fmt_val()),
        }
    }
}

fn collect_free_vars(term: &V2Term, out: &mut BTreeMap<u32, V2Type>) {
    match term {
        V2Term::BVar(_, _) | V2Term::Const(_, _) => {}
        V2Term::FVar(id, ty) => {
            out.entry(*id).or_insert_with(|| ty.clone());
        }
        V2Term::App(f, a) => {
            collect_free_vars(f, out);
            collect_free_vars(a, out);
        }
        V2Term::Abs(_, body) => collect_free_vars(body, out),
    }
}

/// Strip outer `∀x:T. body` quantifiers (`0x3020_0065`) into free variables for testing.
fn strip_outer_foralls(term: &V2Term, next_fvar: &mut u32) -> V2Term {
    if let V2Term::App(f, arg) = term {
        if let V2Term::Const(C_FORALL, _) = f.as_ref() {
            if let V2Term::Abs(dom, body) = arg.as_ref() {
                let fv_id = *next_fvar;
                *next_fvar = next_fvar.saturating_add(1);
                let instantiated = subst_bvar0(body, 0, &V2Term::FVar(fv_id, dom.clone()));
                return strip_outer_foralls(&instantiated, next_fvar);
            }
        }
    }
    term.clone()
}

fn subst_bvar0(term: &V2Term, depth: u32, repl: &V2Term) -> V2Term {
    match term {
        V2Term::BVar(i, ty) => {
            if *i == depth {
                repl.clone()
            } else if *i > depth {
                V2Term::BVar(*i - 1, ty.clone())
            } else {
                V2Term::BVar(*i, ty.clone())
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => term.clone(),
        V2Term::App(f, a) => V2Term::app(
            subst_bvar0(f, depth, repl),
            subst_bvar0(a, depth, repl),
        ),
        V2Term::Abs(dom, body) => {
            V2Term::abs(dom.clone(), subst_bvar0(body, depth + 1, repl))
        }
    }
}

fn is_supported_hol_ty(ty: &V2Type) -> bool {
    match ty {
        V2Type::App(V2_TY_BOOL, a) if a.is_empty() => true,
        V2Type::App(TY_NAT, a) if a.is_empty() => true,
        V2Type::App(TY_BV32, a) if a.is_empty() => true,
        V2Type::App(TY_BV64, a) if a.is_empty() => true,
        V2Type::App(TY_LIST, a) if a.len() == 1 => is_supported_hol_ty(&a[0]),
        V2Type::App(TY_PAIR, a) if a.len() == 2 => {
            is_supported_hol_ty(&a[0]) && is_supported_hol_ty(&a[1])
        }
        _ => false,
    }
}

fn gen_hol_val(ty: &V2Type, sample_idx: usize, var_idx: usize, rng: &mut SplitMix64) -> Option<HolVal> {
    match ty {
        V2Type::App(V2_TY_BOOL, a) if a.is_empty() => {
            let b = if sample_idx < 4 {
                ((sample_idx >> (var_idx & 1)) & 1) != 0
            } else {
                (rng.next_u64() & 1) != 0
            };
            Some(HolVal::Bool(b))
        }
        V2Type::App(TY_NAT, a) if a.is_empty() => {
            let v = if sample_idx < NAT_BOUNDARY_VALUES.len() {
                NAT_BOUNDARY_VALUES[(sample_idx + var_idx * 3) % NAT_BOUNDARY_VALUES.len()]
            } else {
                rng.next_u64() % 65
            };
            Some(HolVal::Nat(v))
        }
        V2Type::App(TY_BV32, a) if a.is_empty() => {
            let v = if sample_idx < BV32_BOUNDARY_WORDS.len() {
                BV32_BOUNDARY_WORDS[(sample_idx + var_idx * 3) % BV32_BOUNDARY_WORDS.len()]
            } else {
                rng.next_u32()
            };
            Some(HolVal::Bv32(v))
        }
        V2Type::App(TY_BV64, a) if a.is_empty() => {
            let v = if sample_idx < BV64_BOUNDARY_WORDS.len() {
                BV64_BOUNDARY_WORDS[(sample_idx + var_idx * 5) % BV64_BOUNDARY_WORDS.len()]
            } else {
                rng.next_u64()
            };
            Some(HolVal::Bv64(v))
        }
        V2Type::App(TY_LIST, a) if a.len() == 1 => {
            let len = (sample_idx + var_idx) % 9;
            let mut items = Vec::with_capacity(len);
            for k in 0..len {
                items.push(gen_hol_val(&a[0], sample_idx + k, var_idx + k, rng)?);
            }
            Some(HolVal::List(items))
        }
        V2Type::App(TY_PAIR, a) if a.len() == 2 => {
            let l = gen_hol_val(&a[0], sample_idx, var_idx, rng)?;
            let r = gen_hol_val(&a[1], sample_idx + 1, var_idx + 1, rng)?;
            Some(HolVal::Pair(Box::new(l), Box::new(r)))
        }
        _ => None,
    }
}

fn eval_hol_term(
    term: &V2Term,
    env: &BTreeMap<u32, HolVal>,
    fuel: &mut u64,
) -> Result<HolVal, &'static str> {
    if *fuel == 0 {
        return Err("out_of_fuel");
    }
    *fuel -= 1;

    match term {
        V2Term::FVar(id, _) => env.get(id).cloned().ok_or("unbound_fvar"),
        V2Term::Const(C_TRUE, _) => Ok(HolVal::Bool(true)),
        V2Term::Const(C_FALSE, _) => Ok(HolVal::Bool(false)),
        V2Term::Const(C_NAT_ZERO, _) => Ok(HolVal::Nat(0)),
        V2Term::Const(C_LIST_NIL, _) => Ok(HolVal::List(Vec::new())),
        V2Term::App(f, a) => {
            // Unary applications
            if let V2Term::Const(ext, _) = f.as_ref() {
                let va = eval_hol_term(a, env, fuel)?;
                return match (*ext, va) {
                    (C_NOT, HolVal::Bool(b)) => Ok(HolVal::Bool(!b)),
                    (C_NAT_SUC, HolVal::Nat(n)) => Ok(HolVal::Nat(n.saturating_add(1))),
                    _ => Err("unsupported_unary"),
                };
            }
            // Binary applications: ((Const ext) x) y
            if let V2Term::App(ff, x) = f.as_ref() {
                if let V2Term::Const(ext, _) = ff.as_ref() {
                    let vx = eval_hol_term(x, env, fuel)?;
                    let vy = eval_hol_term(a, env, fuel)?;
                    return match (*ext, vx, vy) {
                        (V2_CONST_EQ, l, r) => Ok(HolVal::Bool(l == r)),
                        (C_AND, HolVal::Bool(l), HolVal::Bool(r)) => Ok(HolVal::Bool(l && r)),
                        (C_OR, HolVal::Bool(l), HolVal::Bool(r)) => Ok(HolVal::Bool(l || r)),
                        (C_IMP, HolVal::Bool(l), HolVal::Bool(r)) => Ok(HolVal::Bool(!l || r)),
                        (C_NAT_ADD | C_NAT_ADD_5, HolVal::Nat(l), HolVal::Nat(r)) => {
                            Ok(HolVal::Nat(l.saturating_add(r)))
                        }
                        (C_NAT_SUB | C_NAT_SUB_5, HolVal::Nat(l), HolVal::Nat(r)) => {
                            Ok(HolVal::Nat(l.saturating_sub(r)))
                        }
                        (C_NAT_MUL | C_NAT_MUL_5, HolVal::Nat(l), HolVal::Nat(r)) => {
                            Ok(HolVal::Nat(l.saturating_mul(r)))
                        }
                        (C_NAT_LE | C_NAT_LE_5, HolVal::Nat(l), HolVal::Nat(r)) => {
                            Ok(HolVal::Bool(l <= r))
                        }
                        (C_NAT_LT | C_NAT_LT_5, HolVal::Nat(l), HolVal::Nat(r)) => {
                            Ok(HolVal::Bool(l < r))
                        }
                        (C_NAT_DIV, HolVal::Nat(l), HolVal::Nat(r)) => {
                            Ok(HolVal::Nat(l.checked_div(r).unwrap_or(0)))
                        }
                        (C_NAT_MOD, HolVal::Nat(l), HolVal::Nat(r)) => {
                            Ok(HolVal::Nat(l.checked_rem(r).unwrap_or(l)))
                        }
                        (C_BV32_ADD, HolVal::Bv32(l), HolVal::Bv32(r)) => {
                            Ok(HolVal::Bv32(l.wrapping_add(r)))
                        }
                        (C_BV32_SUB, HolVal::Bv32(l), HolVal::Bv32(r)) => {
                            Ok(HolVal::Bv32(l.wrapping_sub(r)))
                        }
                        (C_BV32_MUL, HolVal::Bv32(l), HolVal::Bv32(r)) => {
                            Ok(HolVal::Bv32(l.wrapping_mul(r)))
                        }
                        (C_BV32_XOR, HolVal::Bv32(l), HolVal::Bv32(r)) => Ok(HolVal::Bv32(l ^ r)),
                        (C_BV32_AND, HolVal::Bv32(l), HolVal::Bv32(r)) => Ok(HolVal::Bv32(l & r)),
                        (C_BV32_OR, HolVal::Bv32(l), HolVal::Bv32(r)) => Ok(HolVal::Bv32(l | r)),
                        (C_BV32_SHL, HolVal::Bv32(l), HolVal::Bv32(r)) => {
                            Ok(HolVal::Bv32(l.wrapping_shl(r & 31)))
                        }
                        (C_BV32_SHR, HolVal::Bv32(l), HolVal::Bv32(r)) => {
                            Ok(HolVal::Bv32(l.wrapping_shr(r & 31)))
                        }
                        (C_BV32_LTU, HolVal::Bv32(l), HolVal::Bv32(r)) => Ok(HolVal::Bool(l < r)),
                        (C_LIST_CONS, head, HolVal::List(mut tail)) => {
                            tail.insert(0, head);
                            Ok(HolVal::List(tail))
                        }
                        _ => Err("unsupported_binary"),
                    };
                }
            }
            Err("unsupported_app")
        }
        _ => Err("unsupported_fragment"),
    }
}

fn shrink_hol_env(
    term: &V2Term,
    vars: &[(u32, V2Type)],
    mut env: BTreeMap<u32, HolVal>,
    max_shrink_steps: u32,
    fuel: &mut u64,
) -> (BTreeMap<u32, HolVal>, u32) {
    let mut steps = 0u32;
    for (id, _) in vars {
        if steps >= max_shrink_steps || *fuel == 0 {
            break;
        }
        let Some(cur) = env.get(id).cloned() else {
            continue;
        };
        let candidates: Vec<HolVal> = match cur {
            HolVal::Nat(n) if n > 0 => {
                let mut c = vec![HolVal::Nat(0), HolVal::Nat(n / 2)];
                for bit in 0..64u32 {
                    let cleared = n & !(1u64 << bit);
                    if cleared < n {
                        c.push(HolVal::Nat(cleared));
                    }
                }
                c
            }
            HolVal::Bv32(w) if w > 0 => {
                let mut c = vec![HolVal::Bv32(0), HolVal::Bv32(w / 2)];
                for bit in 0..32u32 {
                    let cleared = w & !(1u32 << bit);
                    if cleared < w {
                        c.push(HolVal::Bv32(cleared));
                    }
                }
                c
            }
            HolVal::Bv64(w) if w > 0 => {
                let mut c = vec![HolVal::Bv64(0), HolVal::Bv64(w / 2)];
                for bit in 0..64u32 {
                    let cleared = w & !(1u64 << bit);
                    if cleared < w {
                        c.push(HolVal::Bv64(cleared));
                    }
                }
                c
            }
            HolVal::List(xs) if !xs.is_empty() => {
                let mut c = vec![HolVal::List(Vec::new())];
                for drop_i in 0..xs.len() {
                    let mut shorter = xs.clone();
                    shorter.remove(drop_i);
                    c.push(HolVal::List(shorter));
                }
                c
            }
            _ => Vec::new(),
        };
        for cand in candidates {
            if steps >= max_shrink_steps || *fuel == 0 {
                break;
            }
            let prev = env.insert(*id, cand);
            steps += 1;
            if eval_hol_term(term, &env, fuel) != Ok(HolVal::Bool(false)) {
                if let Some(p) = prev {
                    env.insert(*id, p);
                }
            }
        }
    }
    (env, steps)
}

fn falsify_hol_goal(
    goal_ref: &str,
    raw_term: &V2Term,
    max_samples: u32,
    shrink_steps: u32,
    seed: u64,
    fuel_budget: u64,
    lanes: usize,
) -> FalsifyReport {
    let mut next_fv = 10_000u32;
    let body = strip_outer_foralls(raw_term, &mut next_fv);
    let mut vars_map = BTreeMap::new();
    collect_free_vars(&body, &mut vars_map);
    let vars: Vec<(u32, V2Type)> = vars_map.into_iter().collect();

    let repro_cmd = format!(
        "wrela falsify --goal {goal_ref} --seed {} --json",
        fmt_u64_hex16(seed)
    );

    if vars.iter().any(|(_, t)| !is_supported_hol_ty(t)) {
        return FalsifyReport {
            target_kind: "hol_goal".to_owned(),
            target_ref: goal_ref.to_owned(),
            seed,
            samples_tested: 0,
            shrink_steps: 0,
            verdict: "unsupported_fragment".to_owned(),
            counterexample: None,
            error: Some("unsupported HOL-W variable type outside §3.1 fragment".to_owned()),
            fuel_used: 1,
            repro_cmd,
        };
    }

    let n_samples = max_samples.max(1) as usize;
    let sample_indices: Vec<usize> = (0..n_samples).collect();
    let per_sample_fuel = (fuel_budget / (n_samples as u64).max(1)).max(64);

    // Deterministic per-index generation & evaluation via DetParVm (bit-identical for all lanes >= 1).
    type HolSampleEval = (Result<HolVal, &'static str>, BTreeMap<u32, HolVal>, u64);
    let results: Vec<HolSampleEval> =
        detpar_map(&sample_indices, lanes, |idx, _| {
            let mut rng = SplitMix64::new(seed ^ ((idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)));
            let mut env = BTreeMap::new();
            for (v_i, (vid, vty)) in vars.iter().enumerate() {
                if let Some(val) = gen_hol_val(vty, idx, v_i, &mut rng) {
                    env.insert(*vid, val);
                }
            }
            let mut f = per_sample_fuel;
            let res = eval_hol_term(&body, &env, &mut f);
            (res, env, per_sample_fuel.saturating_sub(f))
        });

    let mut fuel_used = 0u64;
    let mut tested = 0u32;
    let mut unsupported = false;
    let mut found: Option<BTreeMap<u32, HolVal>> = None;

    for (res, env, used) in results {
        tested += 1;
        fuel_used = fuel_used.saturating_add(used);
        match res {
            Ok(HolVal::Bool(false)) => {
                found = Some(env);
                break;
            }
            Ok(HolVal::Bool(true)) => {}
            Ok(_) | Err(_) => {
                unsupported = true;
                break;
            }
        }
    }

    if unsupported {
        return FalsifyReport {
            target_kind: "hol_goal".to_owned(),
            target_ref: goal_ref.to_owned(),
            seed,
            samples_tested: tested,
            shrink_steps: 0,
            verdict: "unsupported_fragment".to_owned(),
            counterexample: None,
            error: Some("term outside evaluable §3.1 fragment".to_owned()),
            fuel_used,
            repro_cmd,
        };
    }

    if let Some(ce_env) = found {
        let mut shrink_fuel = fuel_budget.saturating_sub(fuel_used).max(4096);
        let init_sf = shrink_fuel;
        let (shrunk, s_steps) = shrink_hol_env(&body, &vars, ce_env, shrink_steps, &mut shrink_fuel);
        // ReportedTracesReplay: independently replay shrunk counterexample!
        let mut replay_fuel = 1024u64;
        let replayed_ok = eval_hol_term(&body, &shrunk, &mut replay_fuel) == Ok(HolVal::Bool(false));
        fuel_used = fuel_used
            .saturating_add(init_sf.saturating_sub(shrink_fuel))
            .saturating_add(1024u64.saturating_sub(replay_fuel));

        let bindings: Vec<(String, String)> = shrunk
            .iter()
            .map(|(k, v)| (format!("v{k}"), v.fmt_val()))
            .collect();
        return FalsifyReport {
            target_kind: "hol_goal".to_owned(),
            target_ref: goal_ref.to_owned(),
            seed,
            samples_tested: tested,
            shrink_steps: s_steps,
            verdict: "counterexample_found".to_owned(),
            counterexample: Some(FalsifyCounterexample {
                kind: "bindings".to_owned(),
                bindings,
                raw_input_hex: String::new(),
                expected: "true".to_owned(),
                actual: "false".to_owned(),
                trace: Vec::new(),
                replayed_verified: replayed_ok,
            }),
            error: None,
            fuel_used,
            repro_cmd,
        };
    }

    FalsifyReport {
        target_kind: "hol_goal".to_owned(),
        target_ref: goal_ref.to_owned(),
        seed,
        samples_tested: tested,
        shrink_steps: 0,
        verdict: "no_counterexample_found".to_owned(),
        counterexample: None,
        error: None,
        fuel_used,
        repro_cmd,
    }
}

// ============================================================================
// 2. ChkISA Checker Falsifier (Lock 2 §3.1)
// ============================================================================

fn falsify_checker(
    target_ref: &str,
    code: &[u8],
    corpus: &[CheckerCase],
    seed: u64,
    fuel_budget: u64,
    lanes: usize,
) -> FalsifyReport {
    let repro_cmd = format!(
        "wrela falsify --checker {target_ref} --seed {} --json",
        fmt_u64_hex16(seed)
    );
    let per_case_fuel = (fuel_budget / (corpus.len() as u64).max(1)).max(10_000);
    let outcomes = detpar_map(corpus, lanes, |_, case| {
        let mut vm = ChkVmBuf::new();
        let out = vm.run_case(code, &case.claim_pkg, &case.cert, per_case_fuel);
        (out, case.expect_accept)
    });

    let mut fuel_used = 0u64;
    let mut tested = 0u32;
    for (idx, (out, expect_accept)) in outcomes.into_iter().enumerate() {
        tested += 1;
        fuel_used = fuel_used.saturating_add(out.fuel_used);
        let is_bad = (!expect_accept && out.status == VM_ACCEPT)
            || out.status == VM_TRAP
            || out.status == VM_OOF;
        if is_bad {
            // ReportedTracesReplay: replay counterexample independently!
            let mut replay_vm = ChkVmBuf::new();
            let replay = replay_vm.run_case(
                code,
                &corpus[idx].claim_pkg,
                &corpus[idx].cert,
                per_case_fuel,
            );
            let verified = replay == out;
            let actual = format!(
                "status={}({}) trap={} pc={}",
                out.status,
                crate::chkisa::ChkVmOut::status_name(out.status),
                out.trap,
                out.pc
            );
            return FalsifyReport {
                target_kind: "checker".to_owned(),
                target_ref: target_ref.to_owned(),
                seed,
                samples_tested: tested,
                shrink_steps: 0,
                verdict: "counterexample_found".to_owned(),
                counterexample: Some(FalsifyCounterexample {
                    kind: "checker_input".to_owned(),
                    bindings: vec![
                        ("case_index".to_owned(), idx.to_string()),
                        ("pc".to_owned(), out.pc.to_string()),
                        ("trap".to_owned(), out.trap.to_string()),
                    ],
                    raw_input_hex: hex_encode(&corpus[idx].cert),
                    expected: if expect_accept {
                        "accept".to_owned()
                    } else {
                        "reject".to_owned()
                    },
                    actual,
                    trace: Vec::new(),
                    replayed_verified: verified,
                }),
                error: None,
                fuel_used,
                repro_cmd,
            };
        }
    }

    FalsifyReport {
        target_kind: "checker".to_owned(),
        target_ref: target_ref.to_owned(),
        seed,
        samples_tested: tested,
        shrink_steps: 0,
        verdict: "no_counterexample_found".to_owned(),
        counterexample: None,
        error: None,
        fuel_used,
        repro_cmd,
    }
}

// ============================================================================
// 3. Machine (`MIR2`) Falsifier (BFS + Seeded Boundary Traces + Shrinking)
// ============================================================================

pub fn gen_param_candidates(ty: &MirType, rng: &mut SplitMix64) -> Vec<MirValue> {
    match ty {
        MirType::Bool => vec![MirValue::Bool(false), MirValue::Bool(true)],
        MirType::Range { lo, hi } => {
            let mut vals = vec![*lo, *hi];
            if *lo < *hi {
                vals.push(lo.saturating_add(1));
                vals.push(hi.saturating_sub(1));
                vals.push(*lo + (*hi - *lo) / 2);
            }
            if *lo <= 0 && 0 <= *hi {
                vals.push(0);
            }
            vals.sort_unstable();
            vals.dedup();
            vals.into_iter().map(MirValue::Int).collect()
        }
        MirType::U32 => {
            let mut vals = vec![0i64, 1, 2, 31, 32, 33, i64::from(u32::MAX)];
            vals.push(i64::from(rng.next_u32() % 256));
            vals.sort_unstable();
            vals.dedup();
            vals.into_iter().map(MirValue::Int).collect()
        }
        MirType::U64 | MirType::Q16 => {
            let mut vals = vec![0i64, 1, 2, 31, 32, 100, 1024];
            vals.push((rng.next_u64() % 1024) as i64);
            vals.sort_unstable();
            vals.dedup();
            vals.into_iter().map(MirValue::Int).collect()
        }
        MirType::Bytes => vec![
            MirValue::Bytes(Vec::new()),
            MirValue::Bytes(b"a".to_vec()),
            MirValue::Bytes(b"archive/catalog/curated/".to_vec()),
            MirValue::Bytes(b"core/seed/main.c".to_vec()),
        ],
        MirType::Unit => vec![MirValue::Unit],
        MirType::Set(_) => vec![MirValue::Set(BTreeSet::new())],
        MirType::Map(_, _) => vec![MirValue::Map(BTreeMap::new())],
        MirType::Enum { variants, .. } => variants.iter().cloned().map(MirValue::Reply).collect(),
        _ => vec![MirValue::Int(0)],
    }
}

pub fn generate_candidate_calls(machine: &MirMachine, seed: u64, limit: usize) -> Vec<TraceCall> {
    let mut rng = SplitMix64::new(seed ^ 0x4d49_4e45_4341_4c4c);
    let mut calls = Vec::new();
    for ev in &machine.events {
        if ev.params.is_empty() {
            calls.push(TraceCall {
                event: ev.name.clone(),
                args: Vec::new(),
            });
            continue;
        }
        let param_domains: Vec<Vec<MirValue>> = ev
            .params
            .iter()
            .map(|p| gen_param_candidates(&p.ty, &mut rng))
            .collect();
        // Deterministic cartesian product capped per event
        let mut combos: Vec<Vec<MirValue>> = vec![Vec::new()];
        for dom in &param_domains {
            let mut next = Vec::new();
            for prefix in &combos {
                for val in dom {
                    if next.len() >= 32 {
                        break;
                    }
                    let mut row = prefix.clone();
                    row.push(val.clone());
                    next.push(row);
                }
            }
            combos = next;
        }
        for args in combos {
            calls.push(TraceCall {
                event: ev.name.clone(),
                args,
            });
            if calls.len() >= limit {
                return calls;
            }
        }
    }
    calls
}

#[allow(clippy::too_many_arguments)]
fn falsify_machine(
    target_ref: &str,
    mir2_bytes: &[u8],
    max_samples: u32,
    shrink_steps: u32,
    max_depth: u32,
    seed: u64,
    fuel_budget: u64,
    lanes: usize,
) -> FalsifyReport {
    let digest_hex = mir2_digest(mir2_bytes).to_hex();
    let effective_ref = if target_ref.is_empty() {
        digest_hex
    } else {
        target_ref.to_owned()
    };
    let repro_cmd = format!(
        "wrela falsify --machine {effective_ref} --seed {} --json",
        fmt_u64_hex16(seed)
    );

    let machine = match MirMachine::decode(mir2_bytes) {
        Ok(m) => m,
        Err(e) => {
            return FalsifyReport {
                target_kind: "machine".to_owned(),
                target_ref: effective_ref,
                seed,
                samples_tested: 0,
                shrink_steps: 0,
                verdict: "error".to_owned(),
                counterexample: None,
                error: Some(e.to_string()),
                fuel_used: 1,
                repro_cmd,
            };
        }
    };

    let depth_cap = max_depth.clamp(1, 8) as usize;
    let single_calls = generate_candidate_calls(&machine, seed, 64);
    if single_calls.is_empty() {
        return FalsifyReport {
            target_kind: "machine".to_owned(),
            target_ref: effective_ref,
            seed,
            samples_tested: 0,
            shrink_steps: 0,
            verdict: "no_counterexample_found".to_owned(),
            counterexample: None,
            error: None,
            fuel_used: 1,
            repro_cmd,
        };
    }

    // Build deterministic candidate trace suite: depth-1..2 BFS + seeded random traces up to max_samples
    let n_budget = (max_samples as usize).clamp(1, 512);
    let mut traces: Vec<Vec<TraceCall>> = Vec::with_capacity(n_budget);
    // Depth 1
    for c in &single_calls {
        if traces.len() >= n_budget {
            break;
        }
        traces.push(vec![c.clone()]);
    }
    // Depth 2 BFS pairs
    if depth_cap >= 2 {
        'outer: for a in single_calls.iter().take(12) {
            for b in single_calls.iter().take(12) {
                if traces.len() >= n_budget {
                    break 'outer;
                }
                traces.push(vec![a.clone(), b.clone()]);
            }
        }
    }
    // Seeded random traces up to depth_cap
    let mut rng = SplitMix64::new(seed ^ 0x5752_454c_415f_5452);
    while traces.len() < n_budget {
        let len = 1 + rng.next_usize(depth_cap);
        let mut tr = Vec::with_capacity(len);
        for _ in 0..len {
            let idx = rng.next_usize(single_calls.len());
            tr.push(single_calls[idx].clone());
        }
        traces.push(tr);
    }

    let per_trace_fuel = (fuel_budget / (traces.len() as u64).max(1)).max(2048);
    // DetParVm lane-invariant trace evaluation!
    let evals = detpar_map(&traces, lanes, |_, tr| {
        eval_machine_trace(&machine, tr, per_trace_fuel)
    });

    let mut fuel_used = 0u64;
    let mut tested = 0u32;
    let mut failing: Option<(Vec<TraceCall>, String)> = None;

    for (idx, res) in evals.into_iter().enumerate() {
        tested += 1;
        fuel_used = fuel_used.saturating_add(res.fuel_used);
        if !res.ok {
            let viol = res
                .first_violation
                .unwrap_or_else(|| "invariant_violation".to_owned());
            failing = Some((traces[idx].clone(), viol));
            break;
        }
    }

    if let Some((mut ce_trace, mut viol)) = failing {
        // Shrink trace: drop steps from end or middle while preserving failure
        let mut s_steps = 0u32;
        while ce_trace.len() > 1 && s_steps < shrink_steps {
            let mut improved = false;
            for drop_idx in (0..ce_trace.len()).rev() {
                if s_steps >= shrink_steps {
                    break;
                }
                let mut shorter = ce_trace.clone();
                shorter.remove(drop_idx);
                let r = eval_machine_trace(&machine, &shorter, per_trace_fuel);
                fuel_used = fuel_used.saturating_add(r.fuel_used);
                s_steps += 1;
                if !r.ok {
                    ce_trace = shorter;
                    if let Some(v) = r.first_violation {
                        viol = v;
                    }
                    improved = true;
                    break;
                }
            }
            if !improved {
                break;
            }
        }

        // ReportedTracesReplay: replay shrunk trace independently and verify failure!
        let replay = eval_machine_trace(&machine, &ce_trace, per_trace_fuel);
        fuel_used = fuel_used.saturating_add(replay.fuel_used);
        let replayed_verified = !replay.ok;
        let trace_json: Vec<TraceStepJson> = replay
            .steps
            .iter()
            .map(|st| TraceStepJson {
                step: st.step,
                event: st.event.clone(),
                args: st.args.iter().map(MirValue::display_compact).collect(),
                reply: st.reply.clone(),
            })
            .collect();

        return FalsifyReport {
            target_kind: "machine".to_owned(),
            target_ref: effective_ref,
            seed,
            samples_tested: tested,
            shrink_steps: s_steps,
            verdict: "counterexample_found".to_owned(),
            counterexample: Some(FalsifyCounterexample {
                kind: "event_trace".to_owned(),
                bindings: Vec::new(),
                raw_input_hex: String::new(),
                expected: "invariants_and_safe_defaults_hold".to_owned(),
                actual: viol,
                trace: trace_json,
                replayed_verified,
            }),
            error: None,
            fuel_used,
            repro_cmd,
        };
    }

    FalsifyReport {
        target_kind: "machine".to_owned(),
        target_ref: effective_ref,
        seed,
        samples_tested: tested,
        shrink_steps: 0,
        verdict: "no_counterexample_found".to_owned(),
        counterexample: None,
        error: None,
        fuel_used,
        repro_cmd,
    }
}

// ============================================================================
// Canonical HOL-W v2 Term Decoder (Lock 1 §4.3)
// ============================================================================

pub fn decode_canon_type(r: &mut BinReader<'_>, depth: usize) -> Result<V2Type, WireError> {
    if depth > 1024 {
        return Err(WireError::FrameTooLarge(depth));
    }
    let tag = r.read_u8()?;
    match tag {
        0x00 => Ok(V2Type::Var(r.read_le16()?)),
        0x01 => {
            let ctor = r.read_le32()?;
            let n = r.read_le16()? as usize;
            let mut args = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                args.push(decode_canon_type(r, depth + 1)?);
            }
            Ok(V2Type::App(ctor, args))
        }
        other => Err(WireError::UnknownTag(other)),
    }
}

pub fn decode_canon_term_inner(r: &mut BinReader<'_>, depth: usize) -> Result<V2Term, WireError> {
    if depth > 1024 {
        return Err(WireError::FrameTooLarge(depth));
    }
    let tag = r.read_u8()?;
    match tag {
        0x10 => {
            let idx = r.read_le32()?;
            let ty = decode_canon_type(r, depth + 1)?;
            Ok(V2Term::BVar(idx, ty))
        }
        0x11 => {
            let id = r.read_le32()?;
            let ty = decode_canon_type(r, depth + 1)?;
            Ok(V2Term::FVar(id, ty))
        }
        0x12 => {
            let ext = r.read_le32()?;
            let n = r.read_le16()? as usize;
            let mut tys = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                tys.push(decode_canon_type(r, depth + 1)?);
            }
            Ok(V2Term::Const(ext, tys))
        }
        0x13 => {
            let f = decode_canon_term_inner(r, depth + 1)?;
            let a = decode_canon_term_inner(r, depth + 1)?;
            Ok(V2Term::app(f, a))
        }
        0x14 => {
            let dom = decode_canon_type(r, depth + 1)?;
            let body = decode_canon_term_inner(r, depth + 1)?;
            Ok(V2Term::abs(dom, body))
        }
        other => Err(WireError::UnknownTag(other)),
    }
}

pub fn decode_canon_term(bytes: &[u8]) -> Result<V2Term, WireError> {
    let mut r = BinReader::new(bytes);
    let tm = decode_canon_term_inner(&mut r, 0)?;
    r.expect_eof()?;
    Ok(tm)
}
