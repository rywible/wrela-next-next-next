//! Kernel-pinned `SwitchGateBase` canonical `Nat` and `evalRollout` bridge specification.
//!
//! Constant/type IDs `0x3003_0001..=0x3003_0031` and `ROLLOUT_PIN_HEX` are audited against
//! `core/src/pins.rs`. Derived switch proofs live in `archive/theories/src/godel_switch.rs`.

use std::fmt;

use holw_core::hol::{HolArena, TermId, TermKind, TypeId};
use holw_core::sha256::Hash;

/// Pinned `HOLW-DEFINITIONS-V1` SHA-256 digest checked by `core/src/pins.rs::rollout`.
pub const ROLLOUT_PIN_HEX: &str =
    "8bfa555e16b43c544602e8c3eaf694bb6d51cb537d98b70722ebda6816d9183c";

// Fast single-`.holb` SwitchGateBase block (`0x3003_0000..0x3003_003F`)
pub const C_SW_TRUE: u32 = 0x3003_0001;
pub const C_SW_AND: u32 = 0x3003_0002;
pub const C_SW_IMP: u32 = 0x3003_0003;
pub const C_SW_FORALL: u32 = 0x3003_0004;
pub const C_SW_FALSE: u32 = 0x3003_0005;
pub const C_SW_NOT: u32 = 0x3003_0006;
pub const C_SW_EXISTS: u32 = 0x3003_0007;

pub const C_SW_IND_SUC: u32 = 0x3003_0010;
pub const C_SW_IND_ZERO: u32 = 0x3003_0011;
pub const C_SW_IS_NAT_REP: u32 = 0x3003_0012;
pub const TY_SW_NAT: u32 = 0x3003_0013;
pub const C_SW_ABS_NAT: u32 = 0x3003_0014;
pub const C_SW_REP_NAT: u32 = 0x3003_0015;
pub const C_SW_ZERO: u32 = 0x3003_0016;
pub const C_SW_SUC: u32 = 0x3003_0017;

pub const C_SW_ADD_REL: u32 = 0x3003_0020;
pub const C_SW_ADD: u32 = 0x3003_0021;
pub const C_SW_BIT0: u32 = 0x3003_0022;
pub const C_SW_BIT1: u32 = 0x3003_0023;
pub const C_SW_LE: u32 = 0x3003_0024;
pub const C_SW_LT: u32 = 0x3003_0025;
pub const C_SW_COND: u32 = 0x3003_0026;
pub const C_SW_SUB: u32 = 0x3003_0027;
pub const C_SW_MUL_REL: u32 = 0x3003_0028;
pub const C_SW_MUL: u32 = 0x3003_0029;
pub const C_SW_DIV: u32 = 0x3003_002A;
pub const C_SW_FROZEN_JOBS: u32 = 0x3003_002B;
pub const C_SW_EVAL_ROLLOUT: u32 = 0x3003_002C;
pub const C_SWITCH_GATE_CLAIM: u32 = 0x3003_0030;
pub const C_SWITCH_ROLLOUT_CLAIM: u32 = 0x3003_0031;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwitchGateBaseHashes {
    pub bundle_thm_hash: Hash,
    pub claim_def_rhs_hash: Hash,
    pub rollout_claim_def_rhs_hash: Hash,
}

/// Full HOL-W `evalRollout` switch-gate proof specification binding deployment
/// horizon, check/apply/continuation costs, worker sweep costs/jobs, and reward
/// directly to `C_SW_EVAL_ROLLOUT` inside `C_SWITCH_ROLLOUT_CLAIM`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwitchRolloutProofSpec {
    pub prev_snapshot_id: Hash,
    pub prev_module_hash: Hash,
    pub prev_policy_hash: Hash,
    pub candidate_module_hash: Hash,
    pub patch_hash: Hash,
    pub cert_digest: Hash,
    pub search_cursor: u64,
    pub remaining_horizon: u64,
    pub check_overhead_fuel: u64,
    pub install_apply_cost: u64,
    pub install_extra_cost: u64,
    pub candidate_jobs_per_sweep: u64,
    pub candidate_cost_per_sweep: u64,
    pub continue_extra_cost: u64,
    pub current_jobs_per_sweep: u64,
    pub current_cost_per_sweep: u64,
    pub job_reward: u64,
    pub proven_install_lower_bound: u64,
    pub proven_continue_upper_bound: u64,
    pub migration_verified: bool,
    pub is_policy_self_upgrade: bool,
}

impl SwitchRolloutProofSpec {
    pub fn eval_install_now(&self) -> Option<u128> {
        let tc = u128::from(self.check_overhead_fuel)
            + u128::from(self.install_apply_cost)
            + u128::from(self.install_extra_cost);
        let hor = u128::from(self.remaining_horizon);
        if tc > hor
            || self.candidate_cost_per_sweep == 0
            || self.candidate_jobs_per_sweep == 0
            || self.job_reward == 0
        {
            return None;
        }
        let rem = hor - tc;
        let q = (rem * u128::from(self.candidate_jobs_per_sweep))
            / u128::from(self.candidate_cost_per_sweep);
        q.checked_mul(u128::from(self.job_reward))
    }

    pub fn eval_continue_current(&self) -> Option<u128> {
        let tc = u128::from(self.check_overhead_fuel) + u128::from(self.continue_extra_cost);
        let hor = u128::from(self.remaining_horizon);
        if tc > hor
            || self.current_cost_per_sweep == 0
            || self.current_jobs_per_sweep == 0
            || self.job_reward == 0
        {
            return None;
        }
        let rem = hor - tc;
        let q = (rem * u128::from(self.current_jobs_per_sweep))
            / u128::from(self.current_cost_per_sweep);
        q.checked_mul(u128::from(self.job_reward))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwitchGateInstanceParams {
    pub prev_snapshot_id: Hash,
    pub prev_module_hash: Hash,
    pub prev_policy_hash: Hash,
    pub candidate_module_hash: Hash,
    pub patch_hash: Hash,
    pub cert_digest: Hash,
    pub search_cursor: u64,
    pub remaining_horizon: u64,
    pub check_overhead_fuel: u64,
    pub install_apply_cost: u64,
    pub continue_search_cost: u64,
    pub proven_install_lower_bound: u64,
    pub proven_continue_upper_bound: u64,
    pub install_now_value: u64,
    pub continue_current_value: u64,
    pub migration_verified: bool,
    pub is_policy_self_upgrade: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwitchProofError {
    InvalidPremise(String),
    MissingBaseBundle,
    TamperedClaimDefinition,
    MissingTheorem(Hash),
    OpenHypotheses(Hash),
    ForbiddenAxioms { thm_hash: Hash, bad_mask: u32 },
    ConclusionMismatch { expected: Hash, got: Hash },
    Hol(String),
    Core(String),
}

impl fmt::Display for SwitchProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPremise(msg) => write!(f, "invalid switch premise: {msg}"),
            Self::MissingBaseBundle => write!(f, "missing SwitchGateBase bundle theorem in Core"),
            Self::TamperedClaimDefinition => {
                write!(f, "C_SWITCH_GATE_CLAIM definition does not match canonical RHS")
            }
            Self::MissingTheorem(h) => {
                write!(
                    f,
                    "missing switch theorem {} in Core",
                    holw_core::sha256::to_hex(h)
                )
            }
            Self::OpenHypotheses(h) => {
                write!(
                    f,
                    "switch theorem {} has open hypotheses",
                    holw_core::sha256::to_hex(h)
                )
            }
            Self::ForbiddenAxioms { thm_hash, bad_mask } => write!(
                f,
                "switch theorem {} uses forbidden axioms 0x{bad_mask:x}",
                holw_core::sha256::to_hex(thm_hash)
            ),
            Self::ConclusionMismatch { expected, got } => write!(
                f,
                "switch theorem conclusion mismatch: expected {}, got {}",
                holw_core::sha256::to_hex(expected),
                holw_core::sha256::to_hex(got)
            ),
            Self::Hol(msg) => write!(f, "HOL error: {msg}"),
            Self::Core(msg) => write!(f, "Core error: {msg}"),
        }
    }
}

impl std::error::Error for SwitchProofError {}

fn mk_app2(a: &mut HolArena, f: TermId, x: TermId, y: TermId) -> TermId {
    let fx = a.mk_app(f, x);
    a.mk_app(fx, y)
}

fn mk_app3(a: &mut HolArena, f: TermId, x: TermId, y: TermId, z: TermId) -> TermId {
    let fxy = mk_app2(a, f, x, y);
    a.mk_app(fxy, z)
}

fn mk_app_many(a: &mut HolArena, mut f: TermId, args: &[TermId]) -> TermId {
    for &arg in args {
        f = a.mk_app(f, arg);
    }
    f
}

pub fn ty_sw_nat(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SW_NAT, Vec::new())
}

pub fn mk_sw_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_SW_ZERO)
}

pub fn mk_sw_suc(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_SUC);
    a.mk_app(c, n)
}

pub fn mk_sw_add(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_ADD);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_bit0(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_BIT0);
    a.mk_app(c, n)
}

pub fn mk_sw_bit1(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_BIT1);
    a.mk_app(c, n)
}

pub fn mk_sw_le(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_LE);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_lt(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_LT);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_cond(
    a: &mut HolArena,
    ty: TypeId,
    cond: TermId,
    t_br: TermId,
    f_br: TermId,
) -> TermId {
    let c = a.mk_const(C_SW_COND, vec![ty]);
    mk_app3(a, c, cond, t_br, f_br)
}

pub fn mk_sw_sub(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_SUB);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_mul(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_MUL);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_div(a: &mut HolArena, m: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_SW_DIV);
    mk_app2(a, c, m, n)
}

pub fn mk_sw_frozen_jobs(
    a: &mut HolArena,
    fuel: TermId,
    jobs: TermId,
    cost: TermId,
    reward: TermId,
) -> TermId {
    let c = a.mk_const0(C_SW_FROZEN_JOBS);
    mk_app_many(a, c, &[fuel, jobs, cost, reward])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_sw_eval_rollout(
    a: &mut HolArena,
    hor: TermId,
    chk: TermId,
    app: TermId,
    cand_extra: TermId,
    cand_jobs: TermId,
    cand_cost: TermId,
    cont_extra: TermId,
    cur_jobs: TermId,
    cur_cost: TermId,
    reward: TermId,
    is_install: TermId,
) -> TermId {
    let c = a.mk_const0(C_SW_EVAL_ROLLOUT);
    mk_app_many(
        a,
        c,
        &[
            hor, chk, app, cand_extra, cand_jobs, cand_cost, cont_extra, cur_jobs, cur_cost,
            reward, is_install,
        ],
    )
}

/// Encode any `u128` as a canonical binary `TY_SW_NAT` numeral (`ZERO`, `BIT0`, `BIT1`).
/// Depth is at most `bits + 1` (<= 65 for `u64`, <= 129 for `u128`).
pub fn mk_sw_numeral(a: &mut HolArena, n: u128) -> TermId {
    if n == 0 {
        mk_sw_zero(a)
    } else if (n & 1) == 0 {
        let half = mk_sw_numeral(a, n >> 1);
        mk_sw_bit0(a, half)
    } else {
        let half = mk_sw_numeral(a, n >> 1);
        mk_sw_bit1(a, half)
    }
}

fn mk_sw_bool(a: &mut HolArena, v: bool) -> TermId {
    if v {
        a.mk_const0(C_SW_TRUE)
    } else {
        a.mk_const0(C_SW_FALSE)
    }
}

pub fn mk_switch_rollout_claim_app(a: &mut HolArena, s: &SwitchRolloutProofSpec) -> TermId {
    let args = [
        a.intern_term(TermKind::HashLit(s.prev_snapshot_id)),
        a.intern_term(TermKind::HashLit(s.prev_module_hash)),
        a.intern_term(TermKind::HashLit(s.prev_policy_hash)),
        a.intern_term(TermKind::HashLit(s.candidate_module_hash)),
        a.intern_term(TermKind::HashLit(s.patch_hash)),
        a.intern_term(TermKind::HashLit(s.cert_digest)),
        mk_sw_numeral(a, u128::from(s.search_cursor)),
        mk_sw_numeral(a, u128::from(s.remaining_horizon)),
        mk_sw_numeral(a, u128::from(s.check_overhead_fuel)),
        mk_sw_numeral(a, u128::from(s.install_apply_cost)),
        mk_sw_numeral(a, u128::from(s.install_extra_cost)),
        mk_sw_numeral(a, u128::from(s.candidate_jobs_per_sweep)),
        mk_sw_numeral(a, u128::from(s.candidate_cost_per_sweep)),
        mk_sw_numeral(a, u128::from(s.continue_extra_cost)),
        mk_sw_numeral(a, u128::from(s.current_jobs_per_sweep)),
        mk_sw_numeral(a, u128::from(s.current_cost_per_sweep)),
        mk_sw_numeral(a, u128::from(s.job_reward)),
        mk_sw_numeral(a, u128::from(s.proven_install_lower_bound)),
        mk_sw_numeral(a, u128::from(s.proven_continue_upper_bound)),
        mk_sw_bool(a, s.migration_verified),
        mk_sw_bool(a, s.is_policy_self_upgrade),
    ];
    let c = a.mk_const0(C_SWITCH_ROLLOUT_CLAIM);
    mk_app_many(a, c, &args)
}

pub fn mk_switch_gate_claim_app(a: &mut HolArena, p: &SwitchGateInstanceParams) -> TermId {
    let args = [
        a.intern_term(TermKind::HashLit(p.prev_snapshot_id)),
        a.intern_term(TermKind::HashLit(p.prev_module_hash)),
        a.intern_term(TermKind::HashLit(p.prev_policy_hash)),
        a.intern_term(TermKind::HashLit(p.candidate_module_hash)),
        a.intern_term(TermKind::HashLit(p.patch_hash)),
        a.intern_term(TermKind::HashLit(p.cert_digest)),
        mk_sw_numeral(a, u128::from(p.search_cursor)),
        mk_sw_numeral(a, u128::from(p.remaining_horizon)),
        mk_sw_numeral(a, u128::from(p.check_overhead_fuel)),
        mk_sw_numeral(a, u128::from(p.install_apply_cost)),
        mk_sw_numeral(a, u128::from(p.continue_search_cost)),
        mk_sw_numeral(a, u128::from(p.proven_install_lower_bound)),
        mk_sw_numeral(a, u128::from(p.proven_continue_upper_bound)),
        mk_sw_numeral(a, u128::from(p.install_now_value)),
        mk_sw_numeral(a, u128::from(p.continue_current_value)),
        mk_sw_bool(a, p.migration_verified),
        mk_sw_bool(a, p.is_policy_self_upgrade),
    ];
    let c = a.mk_const0(C_SWITCH_GATE_CLAIM);
    mk_app_many(a, c, &args)
}
