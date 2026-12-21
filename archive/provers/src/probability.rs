//! Certifying probabilistic verification consumers, union-bound composition,
//! deterministic baselines, and strict negative-control guards (PR-35).
//!
//! Pairs the conservative HOL-W theorems in `archive_theories::probability` with
//! executable DetWasm randomized checkers in `archive/checkers/probabilistic_checkers.rs`:
//! 1. **Schwartz-Zippel** multivariate polynomial identity testing over prime fields `F_p`,
//! 2. **Freivalds** linear-algebra / matrix-product verification over `GF(2)` and `F_p`,
//! 3. **Union-bound composition** explicitly summing `eps_1 + eps_2` in exact rational
//!    arithmetic over HOL-W `Nat` (zero floating point, zero hidden error).

#[path = "../../checkers/probabilistic_checkers.rs"]
pub mod wasm_checkers;

use std::cmp::Ordering;
use std::fmt;

use archive_theories::godel_switch::{
    mk_list_len, mk_nat_add, mk_nat_le, mk_nat_lt, mk_nat_mod, mk_nat_mul, C_LIST_LEN, C_NAT_LE,
    C_NAT_MUL,
};
use archive_theories::logic::{
    mk_app2, mk_c_forall, mk_c_not, mk_c_or, mk_lam, mk_lam_many, Step, TheoryProof,
};
use archive_theories::nat_list::{mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat};
use archive_theories::probability::{
    admit_thm_prob, mk_equiv_mpoly, mk_fin_range, mk_is_mat_mod, mk_is_mpoly_deg_le,
    mk_is_prime, mk_is_vec_mod, mk_list_all, mk_mat_mul_mod, mk_mat_vec_mod, mk_mk_mat,
    mk_mpoly_add, mk_mpoly_const, mk_mpoly_mul, mk_mpoly_sub, mk_mpoly_var, mk_nat_pow, mk_pr_le,
    mk_trial_space, prove_bignat_add, prove_bignat_le, prove_bignat_lt, prove_bignat_mul,
    prove_bignat_pow, prove_bignat_suc, prove_freivalds_pow2_error_bound, prove_is_prime_concrete,
    prove_sz_pow2_error_bound, BigNat, ProbabilityTheoryHashes, C_IS_MPOLY_DEG_LE,
};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{HolArena, HolError, TermId, TermKind, TypeId};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_sdk::detwasm::{Val, VmOutcome};
use holw_sdk::{mk_c_and, mk_c_imp, ProofBuilder};

pub use wasm_checkers::{
    emit_freivalds_u16_checker_wasm, emit_freivalds_u16_deterministic_matmul_wasm,
    emit_schwartz_zippel_checker_wasm, emit_schwartz_zippel_deterministic_grid_wasm,
    emit_uncertified_prob_always_one_wasm, encode_freivalds_input, encode_matmul_input,
    encode_sz_grid_input, encode_sz_input, run_probabilistic_checker_wasm, RpnOp,
};

// ============================================================================
// Public Types & Explicit Rejection Errors
// ============================================================================

/// Explicit rejection errors for PR-35 probabilistic certification and negative controls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProbabilisticError {
    OutOfFragment(String),
    UndersizedParameters(String),
    UncertifiedWasmChecker(String),
    UnionBoundExceeded {
        sum_num: BigNat,
        sum_den: BigNat,
        target_neg_log2: u32,
        reason: String,
    },
    CounterexampleFound {
        checker: &'static str,
        reason: String,
    },
    MissingSoundnessTheorem(String),
    Wasm(String),
    Hol(String),
    Core(String),
}

impl fmt::Display for ProbabilisticError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutOfFragment(s) => write!(f, "out-of-fragment impostor: {s}"),
            Self::UndersizedParameters(s) => write!(f, "undersized field or trial count: {s}"),
            Self::UncertifiedWasmChecker(s) => write!(f, "uncertified wasm checker: {s}"),
            Self::UnionBoundExceeded {
                target_neg_log2,
                reason,
                ..
            } => write!(
                f,
                "union bound exceeded target 2^-{target_neg_log2}: {reason}"
            ),
            Self::CounterexampleFound { checker, reason } => {
                write!(f, "{checker} counterexample found: {reason}")
            }
            Self::MissingSoundnessTheorem(s) => write!(f, "missing soundness theorem: {s}"),
            Self::Wasm(s) => write!(f, "wasm error: {s}"),
            Self::Hol(s) => write!(f, "hol error: {s}"),
            Self::Core(s) => write!(f, "core error: {s}"),
        }
    }
}

impl std::error::Error for ProbabilisticError {}

impl From<CoreError> for ProbabilisticError {
    fn from(e: CoreError) -> Self {
        Self::Core(format!("{e:?}"))
    }
}

impl From<HolError> for ProbabilisticError {
    fn from(e: HolError) -> Self {
        Self::Hol(format!("{e:?}"))
    }
}

/// Multivariate polynomial expression AST over `F_p`, plus an explicit out-of-fragment
/// non-polynomial indicator variant (`EqConst`) for Negative Control 1.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MPolyExpr {
    Const(u64),
    Var(usize),
    Add(Box<MPolyExpr>, Box<MPolyExpr>),
    Sub(Box<MPolyExpr>, Box<MPolyExpr>),
    Mul(Box<MPolyExpr>, Box<MPolyExpr>),
    /// Out-of-fragment non-polynomial indicator `1` iff `x[var] == constant (mod p)` else `0`.
    EqConst { var: usize, constant: u64 },
}

impl MPolyExpr {
    pub fn c(v: u64) -> Self {
        Self::Const(v)
    }
    pub fn var(i: usize) -> Self {
        Self::Var(i)
    }
    #[allow(clippy::should_implement_trait)]
    pub fn add(a: Self, b: Self) -> Self {
        Self::Add(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn sub(a: Self, b: Self) -> Self {
        Self::Sub(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn mul(a: Self, b: Self) -> Self {
        Self::Mul(Box::new(a), Box::new(b))
    }
    pub fn eq_const(var: usize, constant: u64) -> Self {
        Self::EqConst { var, constant }
    }

    /// Returns `true` iff every node is in the certified multivariate polynomial fragment.
    pub fn is_in_fragment(&self) -> bool {
        match self {
            Self::Const(_) | Self::Var(_) => true,
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) => {
                a.is_in_fragment() && b.is_in_fragment()
            }
            Self::EqConst { .. } => false,
        }
    }

    /// Syntactic total degree upper bound (for in-fragment expressions).
    pub fn total_degree(&self) -> u64 {
        match self {
            Self::Const(_) => 0,
            Self::Var(_) => 1,
            Self::Add(a, b) | Self::Sub(a, b) => a.total_degree().max(b.total_degree()),
            Self::Mul(a, b) => a.total_degree().saturating_add(b.total_degree()),
            Self::EqConst { .. } => u64::MAX,
        }
    }

    /// Maximum variable index referenced, if any.
    pub fn max_var_index(&self) -> Option<usize> {
        match self {
            Self::Const(_) => None,
            Self::Var(i) | Self::EqConst { var: i, .. } => Some(*i),
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) => {
                match (a.max_var_index(), b.max_var_index()) {
                    (Some(x), Some(y)) => Some(x.max(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                }
            }
        }
    }

    /// Compiles an in-fragment polynomial to DetWasm RPN bytecode.
    pub fn compile_rpn(&self) -> Result<Vec<RpnOp>, ProbabilisticError> {
        let mut out = Vec::new();
        self.compile_rpn_into(&mut out)?;
        Ok(out)
    }

    fn compile_rpn_into(&self, out: &mut Vec<RpnOp>) -> Result<(), ProbabilisticError> {
        match self {
            Self::Const(c) => {
                let c32 = u32::try_from(*c).map_err(|_| {
                    ProbabilisticError::OutOfFragment(format!("constant {c} exceeds u32"))
                })?;
                out.push(RpnOp::Const(c32));
                Ok(())
            }
            Self::Var(i) => {
                let i32_v = u32::try_from(*i).map_err(|_| {
                    ProbabilisticError::OutOfFragment(format!("var index {i} exceeds u32"))
                })?;
                out.push(RpnOp::Var(i32_v));
                Ok(())
            }
            Self::Add(a, b) => {
                a.compile_rpn_into(out)?;
                b.compile_rpn_into(out)?;
                out.push(RpnOp::Add);
                Ok(())
            }
            Self::Sub(a, b) => {
                a.compile_rpn_into(out)?;
                b.compile_rpn_into(out)?;
                out.push(RpnOp::Sub);
                Ok(())
            }
            Self::Mul(a, b) => {
                a.compile_rpn_into(out)?;
                b.compile_rpn_into(out)?;
                out.push(RpnOp::Mul);
                Ok(())
            }
            Self::EqConst { var, constant } => Err(ProbabilisticError::OutOfFragment(format!(
                "non-polynomial indicator EqConst(x_{var} == {constant}) is outside the Schwartz-Zippel polynomial fragment"
            ))),
        }
    }

    /// Evaluates the expression at `vec` over `F_prime` (for testing/counterexample checks).
    pub fn eval_mod(&self, prime: u64, vec: &[u32]) -> u64 {
        match self {
            Self::Const(c) => c % prime,
            Self::Var(i) => u64::from(vec.get(*i).copied().unwrap_or(0)) % prime,
            Self::Add(a, b) => (a.eval_mod(prime, vec) + b.eval_mod(prime, vec)) % prime,
            Self::Sub(a, b) => {
                let va = a.eval_mod(prime, vec);
                let vb = b.eval_mod(prime, vec);
                (va + prime - vb) % prime
            }
            Self::Mul(a, b) => (a.eval_mod(prime, vec) * b.eval_mod(prime, vec)) % prime,
            Self::EqConst { var, constant } => {
                let v = u64::from(vec.get(*var).copied().unwrap_or(0)) % prime;
                u64::from(v == (*constant % prime))
            }
        }
    }
}

/// Matrix specification over `F_q` for Freivalds certification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatrixSpec {
    /// Symbolic modular bilinear/quadratic entry formula
    /// `M[i, j] = (k_ij * i * j + k_i * i + k_j * j + k_0) mod q`,
    /// encoded in HOL-W via `MK_MAT n f` with an O(1) `IS_MAT_MOD` proof for arbitrary `n`.
    QuadMod {
        k_ij: u64,
        k_i: u64,
        k_j: u64,
        k_0: u64,
    },
    /// Explicit dense row-major `n x n` matrix entries (encoded as `List (List Nat)` in HOL-W;
    /// suitable for arbitrary small matrices such as `16 x 16` over `GF(2)`).
    Explicit { entries: Vec<u16> },
}

impl MatrixSpec {
    /// Materializes the row-major `n x n` `u16` buffer (entries in `0..prime`).
    pub fn materialize_u16(&self, prime: u64, n: usize) -> Result<Vec<u16>, ProbabilisticError> {
        match self {
            Self::QuadMod {
                k_ij,
                k_i,
                k_j,
                k_0,
            } => {
                let mut out = Vec::with_capacity(n * n);
                for i in 0..n {
                    let iu = i as u64;
                    for j in 0..n {
                        let ju = j as u64;
                        let v = (k_ij
                            .wrapping_mul(iu)
                            .wrapping_mul(ju)
                            .wrapping_add(k_i.wrapping_mul(iu))
                            .wrapping_add(k_j.wrapping_mul(ju))
                            .wrapping_add(*k_0))
                            % prime;
                        out.push(v as u16);
                    }
                }
                Ok(out)
            }
            Self::Explicit { entries } => {
                if entries.len() != n * n {
                    return Err(ProbabilisticError::OutOfFragment(format!(
                        "explicit matrix length {} != {n}*{n}",
                        entries.len()
                    )));
                }
                for (idx, &e) in entries.iter().enumerate() {
                    if u64::from(e) >= prime {
                        return Err(ProbabilisticError::OutOfFragment(format!(
                            "explicit matrix entry {e} at index {idx} is >= prime {prime}"
                        )));
                    }
                }
                Ok(entries.clone())
            }
        }
    }
}

/// Target for Freivalds matrix-product certification (`A * B == C (mod prime)`),
/// including a non-linear impostor variant for Negative Control 1.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FreivaldsTarget {
    Linear {
        prime: u64,
        n: usize,
        a: MatrixSpec,
        b: MatrixSpec,
        c: MatrixSpec,
    },
    /// Out-of-fragment non-linear operator (e.g. entrywise threshold/ReLU `v -> [v_i == 0]`),
    /// which violates linearity and cannot use Freivalds' theorem.
    NonLinearImpostor {
        prime: u64,
        n: usize,
        description: String,
    },
}

/// Machine-checked certificate produced by a PR-35 randomized checker consumer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbabilisticCert {
    pub checker_kind: &'static str,
    /// `Core`-admitted general soundness theorem hash (`schwartz_zippel_amplified_sound` or
    /// `freivalds_amplified_sound`).
    pub soundness_thm_hash: Hash,
    /// `Core`-admitted target-specific soundness theorem hash with discharged fragment
    /// membership and exact `eps <= 2^-target_neg_log2` bound!
    pub target_bound_thm_hash: Hash,
    /// `Core`-admitted `ProofOp::WasmEval` theorem hash proving the DetWasm checker returned `1`.
    pub wasm_eval_thm_hash: Hash,
    /// SHA-256 hash of the verified DetWasm checker module stored in CAS.
    pub wasm_hash: Hash,
    /// Exact DetWasm checking fuel consumed.
    pub fuel_used: u64,
    /// Exact rational error bound `1 / 2^eps_den_pow2`.
    pub eps_den_pow2: u32,
    pub field_prime: u64,
    pub trials: u64,
}

/// Certificate produced by an apples-to-apples deterministic baseline checker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeterministicBaselineCert {
    pub baseline_kind: &'static str,
    pub wasm_eval_thm_hash: Hash,
    pub wasm_hash: Hash,
    pub fuel_used: u64,
}

/// Request audited by [`verify_probabilistic_wasm_claim_strict`] (Negative Control 3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbabilisticWasmVerdictRequest {
    pub checker_label: String,
    pub wasm_bytes: Vec<u8>,
    pub input_bytes: Vec<u8>,
    pub claimed_soundness_thm: Option<Hash>,
    pub claimed_target_bound_thm: Option<Hash>,
    pub fragment_membership_proved: bool,
    pub parameter_bound_proved: bool,
    pub fuel_limit: u64,
}

/// Exact rational probability bound `num / den` (`den > 0`) for union-bound composition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ErrorBoundSpec {
    pub num: BigNat,
    pub den: BigNat,
}

impl ErrorBoundSpec {
    pub fn pow2_inv(neg_log2: u32) -> Self {
        Self {
            num: BigNat::one(),
            den: BigNat::pow2(neg_log2),
        }
    }

    pub fn ratio(num: u128, den: u128) -> Self {
        Self {
            num: BigNat::from_u128(num),
            den: BigNat::from_u128(den),
        }
    }
}

/// Machine-checked union-bound composition certificate (`eps_1 + eps_2 <= 2^-target`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnionBoundCert {
    pub thm_hash: Hash,
    pub sum_num: BigNat,
    pub sum_den: BigNat,
    pub target_neg_log2: u32,
}

// ============================================================================
// Deterministic Challenge Generators & Fresh Benchmark Target Builders
// ============================================================================

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Generates `trials` deterministic challenge vectors in `{0..prime}^num_vars`.
pub fn generate_sz_challenges(
    seed: u64,
    prime: u32,
    num_vars: usize,
    trials: usize,
) -> Vec<Vec<u32>> {
    let mut st = seed;
    let p = u64::from(prime);
    (0..trials)
        .map(|_| {
            (0..num_vars)
                .map(|_| (splitmix64(&mut st) % p) as u32)
                .collect()
        })
        .collect()
}

/// Generates `trials` deterministic Freivalds challenge vectors in `{0..prime}^n`.
pub fn generate_freivalds_challenges(
    seed: u64,
    prime: u32,
    n: usize,
    trials: usize,
) -> Vec<Vec<u16>> {
    let mut st = seed;
    let p = u64::from(prime);
    (0..trials)
        .map(|_| (0..n).map(|_| (splitmix64(&mut st) % p) as u16).collect())
        .collect()
}

/// Builds a fresh non-trivial 5-variable, total-degree-4 multivariate polynomial identity
/// `(A + B) * (A - B) == A * A - B * B` over `F_p` with distinct ASTs.
pub fn build_fresh_sz_target_5var_deg4() -> (MPolyExpr, MPolyExpr) {
    build_fresh_sz_target_5var_deg4_seeded(0)
}

/// Seeded variant of [`build_fresh_sz_target_5var_deg4`] so every benchmark iteration uses a
/// genuinely distinct mathematical target (zero HOL-W theorem cache shortcutting).
pub fn build_fresh_sz_target_5var_deg4_seeded(salt: u64) -> (MPolyExpr, MPolyExpr) {
    // A = (3*x0 + 5*x1 + 7*x4 + 11) * (13*x2 + 17*x3 + 19) + 23*x0*x4 + (29 + salt)  (deg 2)
    let l1 = MPolyExpr::add(
        MPolyExpr::add(
            MPolyExpr::mul(MPolyExpr::c(3), MPolyExpr::var(0)),
            MPolyExpr::mul(MPolyExpr::c(5), MPolyExpr::var(1)),
        ),
        MPolyExpr::add(
            MPolyExpr::mul(MPolyExpr::c(7), MPolyExpr::var(4)),
            MPolyExpr::c(11),
        ),
    );
    let l2 = MPolyExpr::add(
        MPolyExpr::add(
            MPolyExpr::mul(MPolyExpr::c(13), MPolyExpr::var(2)),
            MPolyExpr::mul(MPolyExpr::c(17), MPolyExpr::var(3)),
        ),
        MPolyExpr::c(19),
    );
    let a = MPolyExpr::add(
        MPolyExpr::mul(l1, l2),
        MPolyExpr::add(
            MPolyExpr::mul(
                MPolyExpr::c(23),
                MPolyExpr::mul(MPolyExpr::var(0), MPolyExpr::var(4)),
            ),
            MPolyExpr::c(29 + salt),
        ),
    );

    // B = (2*x0 + 9*x2 + 31) * (4*x1 + 6*x3 + 8*x4 + 37) + (41 + salt)  (deg 2)
    let r1 = MPolyExpr::add(
        MPolyExpr::add(
            MPolyExpr::mul(MPolyExpr::c(2), MPolyExpr::var(0)),
            MPolyExpr::mul(MPolyExpr::c(9), MPolyExpr::var(2)),
        ),
        MPolyExpr::c(31),
    );
    let r2 = MPolyExpr::add(
        MPolyExpr::add(
            MPolyExpr::mul(MPolyExpr::c(4), MPolyExpr::var(1)),
            MPolyExpr::mul(MPolyExpr::c(6), MPolyExpr::var(3)),
        ),
        MPolyExpr::add(
            MPolyExpr::mul(MPolyExpr::c(8), MPolyExpr::var(4)),
            MPolyExpr::c(37),
        ),
    );
    let b = MPolyExpr::add(MPolyExpr::mul(r1, r2), MPolyExpr::c(41 + salt));

    // P = (A + B) * (A - B)  vs  Q = A * A - B * B
    let p = MPolyExpr::mul(
        MPolyExpr::add(a.clone(), b.clone()),
        MPolyExpr::sub(a.clone(), b.clone()),
    );
    let q = MPolyExpr::sub(
        MPolyExpr::mul(a.clone(), a),
        MPolyExpr::mul(b.clone(), b),
    );
    (p, q)
}

/// Builds a fresh `n x n` explicit `GF(2)` matrix-product target `A * B == C (mod 2)`.
pub fn build_fresh_freivalds_gf2_target(n: usize, seed: u64) -> FreivaldsTarget {
    let mut st = seed;
    let mut a = vec![0u16; n * n];
    let mut b = vec![0u16; n * n];
    for x in &mut a {
        *x = (splitmix64(&mut st) & 1) as u16;
    }
    for x in &mut b {
        *x = (splitmix64(&mut st) & 1) as u16;
    }
    let mut c = vec![0u16; n * n];
    for i in 0..n {
        for j in 0..n {
            let mut acc = 0u64;
            for t in 0..n {
                acc ^= u64::from(a[i * n + t] & b[t * n + j]);
            }
            c[i * n + j] = (acc & 1) as u16;
        }
    }
    FreivaldsTarget::Linear {
        prime: 2,
        n,
        a: MatrixSpec::Explicit { entries: a },
        b: MatrixSpec::Explicit { entries: b },
        c: MatrixSpec::Explicit { entries: c },
    }
}

/// Builds a fresh `n x n` prime-field matrix-product target `A * B == C (mod prime)`
/// where `A`, `B`, and `C` are three distinct closed-form `QuadMod` (`MK_MAT`) matrices!
///
/// Algebraically:
/// - `A[i, t] = (a1 * i + b1 * t + c1) mod prime`
/// - `B[t, j] = (a2 * t + b2 * j + c2) mod prime`
/// - `C[i, j] = (k_ij * i * j + k_i * i + k_j * j + k_0) mod prime == (A * B)[i, j] mod prime`
pub fn build_fresh_freivalds_prime_target(prime: u64, n: usize) -> FreivaldsTarget {
    build_fresh_freivalds_prime_target_seeded(prime, n, 0)
}

/// Seeded variant of [`build_fresh_freivalds_prime_target`] so every benchmark iteration
/// uses a distinct target matrix triple (zero HOL-W theorem cache shortcutting).
pub fn build_fresh_freivalds_prime_target_seeded(
    prime: u64,
    n: usize,
    salt: u64,
) -> FreivaldsTarget {
    let (a1, b1, c1) = (3u128, 5u128, 7u128 + u128::from(salt));
    let (a2, b2, c2) = (11u128, 13u128, 17u128 + u128::from(salt));
    let p = u128::from(prime);
    let nu = n as u128;
    let s0 = nu % p;
    let s1 = (nu * nu.saturating_sub(1) / 2) % p;
    let s2 = (nu * nu.saturating_sub(1) * (2 * nu).saturating_sub(1) / 6) % p;

    let k_ij = ((a1 * b2) % p * s0) % p;
    let k_i = ((a1 * c2) % p * s0 + (a1 * a2) % p * s1) % p;
    let k_j = ((c1 * b2) % p * s0 + (b1 * b2) % p * s1) % p;
    let k_0 = ((c1 * c2) % p * s0 + ((c1 * a2 + b1 * c2) % p) * s1 + (b1 * a2) % p * s2) % p;

    FreivaldsTarget::Linear {
        prime,
        n,
        a: MatrixSpec::QuadMod {
            k_ij: 0,
            k_i: a1 as u64,
            k_j: b1 as u64,
            k_0: c1 as u64,
        },
        b: MatrixSpec::QuadMod {
            k_ij: 0,
            k_i: a2 as u64,
            k_j: b2 as u64,
            k_0: c2 as u64,
        },
        c: MatrixSpec::QuadMod {
            k_ij: k_ij as u64,
            k_i: k_i as u64,
            k_j: k_j as u64,
            k_0: k_0 as u64,
        },
    }
}

// ============================================================================
// Internal Primality & Kernel Audit Helpers
// ============================================================================

fn is_prime_u64(q: u64) -> bool {
    if q < 2 {
        return false;
    }
    if q == 2 {
        return true;
    }
    if q.is_multiple_of(2) {
        return false;
    }
    let mut d = 3u64;
    while d.saturating_mul(d) <= q {
        if q.is_multiple_of(d) {
            return false;
        }
        d += 2;
    }
    true
}

fn verify_admitted_soundness_thm(
    core: &Core,
    thm_hash: Hash,
    label: &str,
) -> Result<(), ProbabilisticError> {
    let Some(thm) = core.kernel().get_thm(&thm_hash) else {
        return Err(ProbabilisticError::MissingSoundnessTheorem(format!(
            "{label} ({}) is not admitted in Core",
            to_hex(&thm_hash)
        )));
    };
    if !thm.hyps.is_empty() {
        return Err(ProbabilisticError::MissingSoundnessTheorem(format!(
            "{label} has {} open hypotheses",
            thm.hyps.len()
        )));
    }
    if (thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return Err(ProbabilisticError::MissingSoundnessTheorem(format!(
            "{label} uses forbidden axioms 0x{:x}",
            thm.used_axioms.0
        )));
    }
    Ok(())
}

fn admit_wasm_eval_returning_one(
    core: &mut Core,
    wasm_bytes: &[u8],
    input_bytes: Vec<u8>,
    fuel: u64,
) -> Result<(Hash, Hash), ProbabilisticError> {
    let wasm_hash = core.put_wasm(wasm_bytes)?;
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    pb.wasm_eval(wasm_hash, input_bytes, fuel);
    let holb = pb.encode_holb()?;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    // Verify the admitted theorem conclusion actually ends in `Ok(Some(Val::I32(1)))`.
    let thm = core
        .kernel()
        .get_thm(&entry.thm_hash)
        .ok_or_else(|| ProbabilisticError::Core("admitted WasmEval thm missing".into()))?;
    let TermKind::App(_, rhs) = core.kernel().arena().terms.get(thm.concl)? else {
        return Err(ProbabilisticError::Hol("WasmEval concl not eq".into()));
    };
    match holw_sdk::dest_outcome_lit(core.kernel().arena(), *rhs) {
        Some(VmOutcome::Ok(Some(Val::I32(1)))) => Ok((wasm_hash, entry.thm_hash)),
        other => Err(ProbabilisticError::Wasm(format!(
            "WasmEval did not return Ok(Some(I32(1))): {other:?}"
        ))),
    }
}

fn ensure_prime_thm(
    core: &mut Core,
    th: &ProbabilityTheoryHashes,
    prime: u64,
) -> Result<Hash, ProbabilisticError> {
    match prime {
        2 => Ok(th.pf.is_prime_2),
        251 => Ok(th.pf.is_prime_251),
        65521 => Ok(th.pf.is_prime_65521),
        other => {
            if !is_prime_u64(other) {
                return Err(ProbabilisticError::UndersizedParameters(format!(
                    "modulus {other} is not prime"
                )));
            }
            Ok(prove_is_prime_concrete(core, &th.pf, other)?)
        }
    }
}

// ============================================================================
// Compositional HOL-W Provers for MPolyExpr & MatrixSpec
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn weaken_mpoly_deg(
    tp: &mut TheoryProof<'_>,
    th: &ProbabilityTheoryHashes,
    q_tm: TermId,
    m_tm: TermId,
    d1: u64,
    d2: u64,
    f_tm: TermId,
    step_d1: Step,
) -> Step {
    if d1 == d2 {
        return step_d1;
    }
    let l = &th.fp.na.nl.logic;
    let nat = ty_nat(tp.arena_mut());
    let lnat = ty_list(tp.arena_mut(), nat);
    let fty = tp.arena_mut().ty_fun(lnat, nat);
    let d1_bn = BigNat::from_u128(u128::from(d1));
    let d2_bn = BigNat::from_u128(u128::from(d2));
    let d1_tm = d1_bn.to_nat_term(tp.arena_mut());
    let d2_tm = d2_bn.to_nat_term(tp.arena_mut());
    let le_step = prove_bignat_le(tp, &th.fp.na, &d1_bn, &d2_bn);

    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let v3 = tp.arena_mut().mk_fvar(3, nat);
    let v4 = tp.arena_mut().mk_fvar(4, fty);
    let h_le = mk_nat_le(tp.arena_mut(), v2, v3);
    let h_d1 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
    let g_d2 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v3, v4);
    let i2 = mk_c_imp(tp.arena_mut(), h_d1, g_d2);
    let s = mk_c_imp(tp.arena_mut(), h_le, i2);
    let r = tp.ref_thm_concl(th.sz.mpoly_weaken_deg, s);
    let inst = tp.inst_term(
        r,
        vec![
            (0, nat, q_tm),
            (1, nat, m_tm),
            (2, nat, d1_tm),
            (3, nat, d2_tm),
            (4, fty, f_tm),
        ],
    );
    tp.mp_many(l, inst, &[le_step, step_d1])
}

/// Emits the HOL-W term for `expr` AND proves `IS_MPOLY_DEG_LE q_tm m_tm (BigNat(deg)) expr_tm`.
fn prove_mpoly_expr_deg(
    tp: &mut TheoryProof<'_>,
    th: &ProbabilityTheoryHashes,
    q_tm: TermId,
    q_pos: Step,
    num_vars: usize,
    m_tm: TermId,
    expr: &MPolyExpr,
) -> (TermId, u64, Step) {
    let l = &th.fp.na.nl.logic;
    let na = &th.fp.na;
    let nat = ty_nat(tp.arena_mut());
    let lnat = ty_list(tp.arena_mut(), nat);
    let fty = tp.arena_mut().ty_fun(lnat, nat);
    let nz = mk_nat_zero(tp.arena_mut());

    match expr {
        MPolyExpr::Const(c) => {
            let c_tm = BigNat::from_u128(u128::from(*c)).to_nat_term(tp.arena_mut());
            let f_tm = mk_mpoly_const(tp.arena_mut(), q_tm, c_tm);
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
            let mc = mk_mpoly_const(tp.arena_mut(), v0, v2);
            let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, nz, mc);
            let s = mk_c_imp(tp.arena_mut(), hp, g);
            let r = tp.ref_thm_concl(th.sz.mpoly_const, s);
            let inst = tp.inst_term(r, vec![(0, nat, q_tm), (1, nat, m_tm), (2, nat, c_tm)]);
            let st = tp.mp(l, inst, q_pos);
            (f_tm, 0, st)
        }
        MPolyExpr::Var(idx) => {
            let i_bn = BigNat::from_u128(*idx as u128);
            let m_bn = BigNat::from_u128(num_vars as u128);
            let i_tm = i_bn.to_nat_term(tp.arena_mut());
            let f_tm = mk_mpoly_var(tp.arena_mut(), q_tm, i_tm);
            let i_lt_m = prove_bignat_lt(tp, na, &i_bn, &m_bn);
            let one_s = mk_nat_suc(tp.arena_mut(), nz);
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
            let hlt = mk_nat_lt(tp.arena_mut(), v2, v1);
            let mv = mk_mpoly_var(tp.arena_mut(), v0, v2);
            let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, one_s, mv);
            let i2 = mk_c_imp(tp.arena_mut(), hlt, g);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(th.sz.mpoly_var, s);
            let inst = tp.inst_term(r, vec![(0, nat, q_tm), (1, nat, m_tm), (2, nat, i_tm)]);
            let st_suc = tp.mp_many(l, inst, &[q_pos, i_lt_m]);
            // Rewrite degree `SUC 0` to `BIT1 0` (= BigNat::one())
            let suc_eq = prove_bignat_suc(tp, na, &BigNat::zero());
            let im_c = tp.arena_mut().mk_const0(C_IS_MPOLY_DEG_LE);
            let rq = tp.refl(q_tm);
            let rm = tp.refl(m_tm);
            let rf = tp.refl(f_tm);
            let eq_g = tp.app_many_eq(im_c, &[rq, rm, suc_eq, rf]);
            let st = tp.eq_mp(eq_g, st_suc);
            (f_tm, 1, st)
        }
        MPolyExpr::Add(a, b) | MPolyExpr::Sub(a, b) => {
            let is_add = matches!(expr, MPolyExpr::Add(_, _));
            let (fa, da, sa) = prove_mpoly_expr_deg(tp, th, q_tm, q_pos, num_vars, m_tm, a);
            let (fb, db, sb) = prove_mpoly_expr_deg(tp, th, q_tm, q_pos, num_vars, m_tm, b);
            let d = da.max(db);
            let sa_w = weaken_mpoly_deg(tp, th, q_tm, m_tm, da, d, fa, sa);
            let sb_w = weaken_mpoly_deg(tp, th, q_tm, m_tm, db, d, fb, sb);
            let d_tm = BigNat::from_u128(u128::from(d)).to_nat_term(tp.arena_mut());
            let f_tm = if is_add {
                mk_mpoly_add(tp.arena_mut(), q_tm, fa, fb)
            } else {
                mk_mpoly_sub(tp.arena_mut(), q_tm, fa, fb)
            };
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let v3 = tp.arena_mut().mk_fvar(3, fty);
            let v4 = tp.arena_mut().mk_fvar(4, fty);
            let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
            let h1 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v3);
            let h2 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
            let comb = if is_add {
                mk_mpoly_add(tp.arena_mut(), v0, v3, v4)
            } else {
                mk_mpoly_sub(tp.arena_mut(), v0, v3, v4)
            };
            let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, comb);
            let i3 = mk_c_imp(tp.arena_mut(), h2, g);
            let i2 = mk_c_imp(tp.arena_mut(), h1, i3);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let thm_h = if is_add {
                th.sz.mpoly_add
            } else {
                th.sz.mpoly_sub
            };
            let r = tp.ref_thm_concl(thm_h, s);
            let inst = tp.inst_term(
                r,
                vec![
                    (0, nat, q_tm),
                    (1, nat, m_tm),
                    (2, nat, d_tm),
                    (3, fty, fa),
                    (4, fty, fb),
                ],
            );
            let st = tp.mp_many(l, inst, &[q_pos, sa_w, sb_w]);
            (f_tm, d, st)
        }
        MPolyExpr::Mul(a, b) => {
            let (fa, da, sa) = prove_mpoly_expr_deg(tp, th, q_tm, q_pos, num_vars, m_tm, a);
            let (fb, db, sb) = prove_mpoly_expr_deg(tp, th, q_tm, q_pos, num_vars, m_tm, b);
            let d = da + db;
            let da_bn = BigNat::from_u128(u128::from(da));
            let db_bn = BigNat::from_u128(u128::from(db));
            let da_tm = da_bn.to_nat_term(tp.arena_mut());
            let db_tm = db_bn.to_nat_term(tp.arena_mut());
            let f_tm = mk_mpoly_mul(tp.arena_mut(), q_tm, fa, fb);

            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let v3 = tp.arena_mut().mk_fvar(3, nat);
            let v4 = tp.arena_mut().mk_fvar(4, fty);
            let v5 = tp.arena_mut().mk_fvar(5, fty);
            let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
            let h1 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
            let h2 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v3, v5);
            let d12 = mk_nat_add(tp.arena_mut(), v2, v3);
            let mfg = mk_mpoly_mul(tp.arena_mut(), v0, v4, v5);
            let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, d12, mfg);
            let i3 = mk_c_imp(tp.arena_mut(), h2, g);
            let i2 = mk_c_imp(tp.arena_mut(), h1, i3);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(th.sz.mpoly_mul, s);
            let inst = tp.inst_term(
                r,
                vec![
                    (0, nat, q_tm),
                    (1, nat, m_tm),
                    (2, nat, da_tm),
                    (3, nat, db_tm),
                    (4, fty, fa),
                    (5, fty, fb),
                ],
            );
            let st_add = tp.mp_many(l, inst, &[q_pos, sa, sb]);
            // Normalize `NAT_ADD da db` to `BigNat(da + db)`
            let add_eq = prove_bignat_add(tp, na, &da_bn, &db_bn);
            let im_c = tp.arena_mut().mk_const0(C_IS_MPOLY_DEG_LE);
            let rq = tp.refl(q_tm);
            let rm = tp.refl(m_tm);
            let rf = tp.refl(f_tm);
            let eq_g = tp.app_many_eq(im_c, &[rq, rm, add_eq, rf]);
            let st = tp.eq_mp(eq_g, st_add);
            (f_tm, d, st)
        }
        MPolyExpr::EqConst { .. } => {
            unreachable!("EqConst must be rejected before HOL-W proof construction")
        }
    }
}

/// Emits the HOL-W term for `MatrixSpec` AND proves `IS_MAT_MOD q_tm n_tm mat_tm`.
#[allow(clippy::too_many_arguments)]
fn prove_matrix_spec_is_mat_mod(
    tp: &mut TheoryProof<'_>,
    th: &ProbabilityTheoryHashes,
    prime: u64,
    q_tm: TermId,
    q_pos: Step,
    n: usize,
    n_tm: TermId,
    spec: &MatrixSpec,
) -> (TermId, Step) {
    let l = &th.fp.na.nl.logic;
    let na = &th.fp.na;
    let nat = ty_nat(tp.arena_mut());
    let lnat = ty_list(tp.arena_mut(), nat);
    let mat_ty = ty_list(tp.arena_mut(), lnat);
    let nz = mk_nat_zero(tp.arena_mut());

    match spec {
        MatrixSpec::QuadMod {
            k_ij,
            k_i,
            k_j,
            k_0,
        } => {
            let n_n = tp.arena_mut().ty_fun(nat, nat);
            let fty = tp.arena_mut().ty_fun(nat, n_n);
            let c_ij = BigNat::from_u128(u128::from(*k_ij)).to_nat_term(tp.arena_mut());
            let c_i = BigNat::from_u128(u128::from(*k_i)).to_nat_term(tp.arena_mut());
            let c_j = BigNat::from_u128(u128::from(*k_j)).to_nat_term(tp.arena_mut());
            let c_0 = BigNat::from_u128(u128::from(*k_0)).to_nat_term(tp.arena_mut());

            let vi = tp.arena_mut().mk_fvar(20, nat);
            let vj = tp.arena_mut().mk_fvar(21, nat);
            let t_ij_0 = mk_nat_mul(tp.arena_mut(), c_ij, vi);
            let t_ij = mk_nat_mul(tp.arena_mut(), t_ij_0, vj);
            let t_i = mk_nat_mul(tp.arena_mut(), c_i, vi);
            let t_j = mk_nat_mul(tp.arena_mut(), c_j, vj);
            let sum1 = mk_nat_add(tp.arena_mut(), t_ij, t_i);
            let sum2 = mk_nat_add(tp.arena_mut(), sum1, t_j);
            let raw = mk_nat_add(tp.arena_mut(), sum2, c_0);
            let body = mk_nat_mod(tp.arena_mut(), raw, q_tm);
            let f_inner = mk_lam(tp.arena_mut(), 21, nat, body);
            let f_tm = mk_lam_many(tp.arena_mut(), &[(20, nat), (21, nat)], body);
            let mat_tm = mk_mk_mat(tp.arena_mut(), n_tm, f_tm);

            // Prove `∀i j. i < n -> j < n -> f i j < q` using `na.nat_mod_lt`!
            let bnd_all = {
                let w0 = tp.arena_mut().mk_fvar(0, nat);
                let w1 = tp.arena_mut().mk_fvar(1, nat);
                let hp = mk_nat_lt(tp.arena_mut(), nz, w1);
                let mod_w = mk_nat_mod(tp.arena_mut(), w0, w1);
                let lt_w = mk_nat_lt(tp.arena_mut(), mod_w, w1);
                let s = mk_c_imp(tp.arena_mut(), hp, lt_w);
                let r = tp.ref_thm_concl(na.nat_mod_lt, s);
                let inst = tp.inst_term(r, vec![(0, nat, raw), (1, nat, q_tm)]);
                let body_lt = tp.mp(l, inst, q_pos);
                // Beta-reduce `f vi vj = body`
                let b1 = tp.beta(f_tm, vi);
                let r_vj = tp.refl(vj);
                let c1 = tp.mk_comb(b1, r_vj);
                let b2 = tp.beta(f_inner, vj);
                let app_eq = tp.trans(c1, b2);
                let lt_c = tp.arena_mut().mk_const0(archive_theories::godel_switch::C_NAT_LT);
                let r_q = tp.refl(q_tm);
                let lt_eq = tp.app2_eq(lt_c, app_eq, r_q);
                let fij_lt = tp.eq_mp_rev(lt_eq, body_lt);

                let hi = mk_nat_lt(tp.arena_mut(), vi, n_tm);
                let hj = mk_nat_lt(tp.arena_mut(), vj, n_tm);
                let imp1 = tp.disch(l, hj, fij_lt);
                let imp2 = tp.disch(l, hi, imp1);
                let all_j = tp.forall_intro(l, 21, nat, imp2);
                tp.forall_intro(l, 20, nat, all_j)
            };

            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, fty);
            let v3 = tp.arena_mut().mk_fvar(3, nat);
            let v4 = tp.arena_mut().mk_fvar(4, nat);
            let app_f = mk_app2(tp.arena_mut(), v2, v3, v4);
            let hj_s = mk_nat_lt(tp.arena_mut(), v4, v1);
            let hlt_s = mk_nat_lt(tp.arena_mut(), app_f, v0);
            let hi_s = mk_nat_lt(tp.arena_mut(), v3, v1);
            let i2 = mk_c_imp(tp.arena_mut(), hj_s, hlt_s);
            let i1 = mk_c_imp(tp.arena_mut(), hi_s, i2);
            let a4 = mk_c_forall(tp.arena_mut(), 4, nat, i1);
            let h_bnd = mk_c_forall(tp.arena_mut(), 3, nat, a4);
            let mk_s = mk_mk_mat(tp.arena_mut(), v1, v2);
            let g = mk_is_mat_mod(tp.arena_mut(), v0, v1, mk_s);
            let s = mk_c_imp(tp.arena_mut(), h_bnd, g);
            let r = tp.ref_thm_concl(th.fv.is_mat_mod_mk_mat, s);
            let inst = tp.inst_term(r, vec![(0, nat, q_tm), (1, nat, n_tm), (2, fty, f_tm)]);
            let st = tp.mp(l, inst, bnd_all);
            (mat_tm, st)
        }
        MatrixSpec::Explicit { entries } => {
            // Direct `List (List Nat)` construction + direct `IS_MAT_MOD` proof!
            let b = tp.arena().ty_bool();
            let q_bn = BigNat::from_u128(u128::from(prime));
            let nil_n = mk_nil(tp.arena_mut(), nat);
            let nil_m = mk_nil(tp.arena_mut(), lnat);
            let vx = tp.arena_mut().mk_fvar(30, nat);
            let lt_q_body = mk_nat_lt(tp.arena_mut(), vx, q_tm);
            let lt_q_pred = mk_lam(tp.arena_mut(), 30, nat, lt_q_body);

            let vr = tp.arena_mut().mk_fvar(31, lnat);
            let isv_body = mk_is_vec_mod(tp.arena_mut(), q_tm, n_tm, vr);
            let isv_pred = mk_lam(tp.arena_mut(), 31, lnat, isv_body);

            // Cache `LIST_LEN nil`, `LIST_ALL nil`, and `e < q` proofs for small entries
            let len_nil = |tp: &mut TheoryProof<'_>, elem: TypeId| -> Step {
                let tv0 = tp.arena_mut().ty_var(0);
                let nil0 = mk_nil(tp.arena_mut(), tv0);
                let lhs = mk_list_len(tp.arena_mut(), tv0, nil0);
                let s = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
                let r = tp.ref_thm_concl(na.list_len_nil, s);
                tp.inst_type(r, vec![(0, elem)])
            };
            let len_cons = |tp: &mut TheoryProof<'_>, elem: TypeId, x: TermId, xs: TermId| -> Step {
                let tv0 = tp.arena_mut().ty_var(0);
                let l0 = ty_list(tp.arena_mut(), tv0);
                let w0 = tp.arena_mut().mk_fvar(0, tv0);
                let w1 = tp.arena_mut().mk_fvar(1, l0);
                let c = mk_cons(tp.arena_mut(), tv0, w0, w1);
                let lhs = mk_list_len(tp.arena_mut(), tv0, c);
                let lxs = mk_list_len(tp.arena_mut(), tv0, w1);
                let rhs = mk_nat_suc(tp.arena_mut(), lxs);
                let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
                let r = tp.ref_thm_concl(na.list_len_cons, s);
                let it = tp.inst_type(r, vec![(0, elem)]);
                let le = ty_list(tp.arena_mut(), elem);
                tp.inst_term(it, vec![(0, elem, x), (1, le, xs)])
            };
            let all_nil = |tp: &mut TheoryProof<'_>, elem: TypeId, pred: TermId| -> Step {
                let tv0 = tp.arena_mut().ty_var(0);
                let pty = tp.arena_mut().ty_fun(tv0, b);
                let w0 = tp.arena_mut().mk_fvar(0, pty);
                let nil0 = mk_nil(tp.arena_mut(), tv0);
                let lhs = mk_list_all(tp.arena_mut(), tv0, w0, nil0);
                let tr = holw_sdk::mk_c_true(tp.arena_mut());
                let s = tp.arena_mut().mk_eq_typed(b, lhs, tr);
                let r = tp.ref_thm_concl(th.fp.list_all_nil, s);
                let it = tp.inst_type(r, vec![(0, elem)]);
                let pe = tp.arena_mut().ty_fun(elem, b);
                let eq_t = tp.inst_term(it, vec![(0, pe, pred)]);
                let tru = tp.truth(l);
                tp.eq_mp_rev(eq_t, tru)
            };
            let all_cons = |tp: &mut TheoryProof<'_>,
                            elem: TypeId,
                            pred: TermId,
                            x: TermId,
                            xs: TermId,
                            px: Step,
                            pxs: Step|
             -> Step {
                let tv0 = tp.arena_mut().ty_var(0);
                let pty = tp.arena_mut().ty_fun(tv0, b);
                let l0 = ty_list(tp.arena_mut(), tv0);
                let w0 = tp.arena_mut().mk_fvar(0, pty);
                let w1 = tp.arena_mut().mk_fvar(1, tv0);
                let w2 = tp.arena_mut().mk_fvar(2, l0);
                let c = mk_cons(tp.arena_mut(), tv0, w1, w2);
                let lhs = mk_list_all(tp.arena_mut(), tv0, w0, c);
                let pw1 = tp.arena_mut().mk_app(w0, w1);
                let law = mk_list_all(tp.arena_mut(), tv0, w0, w2);
                let rhs = mk_c_and(tp.arena_mut(), pw1, law);
                let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                let r = tp.ref_thm_concl(th.fp.list_all_cons, s);
                let it = tp.inst_type(r, vec![(0, elem)]);
                let pe = tp.arena_mut().ty_fun(elem, b);
                let le = ty_list(tp.arena_mut(), elem);
                let eq_c = tp.inst_term(it, vec![(0, pe, pred), (1, elem, x), (2, le, xs)]);
                let conj_s = tp.conj(l, px, pxs);
                tp.eq_mp_rev(eq_c, conj_s)
            };

            let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);

            let mut mat_tm = nil_m;
            let mut mat_len_eq = len_nil(tp, lnat);
            let mut mat_all = all_nil(tp, lnat, isv_pred);

            for (cur_rows, i) in (0..n).rev().enumerate() {
                let mut row_tm = nil_n;
                let mut row_len_eq = len_nil(tp, nat);
                let mut row_all = all_nil(tp, nat, lt_q_pred);

                for (cur_cols, j) in (0..n).rev().enumerate() {
                    let e_val = u128::from(entries[i * n + j]);
                    let e_bn = BigNat::from_u128(e_val);
                    let e_tm = e_bn.to_nat_term(tp.arena_mut());
                    let e_lt = prove_bignat_lt(tp, na, &e_bn, &q_bn);
                    let b_e = tp.beta(lt_q_pred, e_tm);
                    let pe = tp.eq_mp_rev(b_e, e_lt);

                    let lc = len_cons(tp, nat, e_tm, row_tm);
                    let s_eq = tp.app_eq(suc_c, row_len_eq);
                    let suc_bn = prove_bignat_suc(tp, na, &BigNat::from_u128(cur_cols as u128));
                    row_len_eq = tp.trans_chain(&[lc, s_eq, suc_bn]);
                    row_all = all_cons(tp, nat, lt_q_pred, e_tm, row_tm, pe, row_all);
                    row_tm = mk_cons(tp.arena_mut(), nat, e_tm, row_tm);
                }

                // Prove `IS_VEC_MOD q_tm n_tm row_tm`
                let isv_row = {
                    let w0 = tp.arena_mut().mk_fvar(0, nat);
                    let w1 = tp.arena_mut().mk_fvar(1, nat);
                    let w2 = tp.arena_mut().mk_fvar(2, lnat);
                    let lhs = mk_is_vec_mod(tp.arena_mut(), w0, w1, w2);
                    let l_w = mk_list_len(tp.arena_mut(), nat, w2);
                    let c1 = tp.arena_mut().mk_eq_typed(nat, l_w, w1);
                    let wx = tp.arena_mut().mk_fvar(3, nat);
                    let xlt = mk_nat_lt(tp.arena_mut(), wx, w0);
                    let lp = mk_lam(tp.arena_mut(), 3, nat, xlt);
                    let c2 = mk_list_all(tp.arena_mut(), nat, lp, w2);
                    let rhs = mk_c_and(tp.arena_mut(), c1, c2);
                    let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
                    let r = tp.ref_thm_concl(th.sz.is_vec_mod_unfold, s);
                    let unf = tp.inst_term(r, vec![(0, nat, q_tm), (1, nat, n_tm), (2, lnat, row_tm)]);
                    let cj = tp.conj(l, row_len_eq, row_all);
                    tp.eq_mp_rev(unf, cj)
                };
                let b_r = tp.beta(isv_pred, row_tm);
                let pr_row = tp.eq_mp_rev(b_r, isv_row);

                let lc = len_cons(tp, lnat, row_tm, mat_tm);
                let s_eq = tp.app_eq(suc_c, mat_len_eq);
                let suc_bn = prove_bignat_suc(tp, na, &BigNat::from_u128(cur_rows as u128));
                mat_len_eq = tp.trans_chain(&[lc, s_eq, suc_bn]);
                mat_all = all_cons(tp, lnat, isv_pred, row_tm, mat_tm, pr_row, mat_all);
                mat_tm = mk_cons(tp.arena_mut(), lnat, row_tm, mat_tm);
            }

            // Unfold `IS_MAT_MOD q_tm n_tm mat_tm`
            // Note: `IS_MAT_MOD q n M = (LIST_LEN M = n /\ LIST_ALL (IS_VEC_MOD q n) M)`.
            // Need eta-equality `(\r. IS_VEC_MOD q n r) = IS_VEC_MOD q n`!
            let isv_c = tp
                .arena_mut()
                .mk_const0(archive_theories::probability::C_IS_VEC_MOD);
            let isv_qn = mk_app2(tp.arena_mut(), isv_c, q_tm, n_tm);
            let eta_isv = {
                let tv0 = tp.arena_mut().ty_var(0);
                let tv1 = tp.arena_mut().ty_var(1);
                let ft = tp.arena_mut().ty_fun(tv0, tv1);
                let vf = tp.arena_mut().mk_fvar(0, ft);
                let vx0 = tp.arena_mut().mk_fvar(1, tv0);
                let body = tp.arena_mut().mk_app(vf, vx0);
                let lam = mk_lam(tp.arena_mut(), 1, tv0, body);
                let eq_t = tp.arena_mut().mk_eq_typed(ft, lam, vf);
                let ax = tp.foundational_axiom(
                    holw_core::hol::FoundationalAxiomKind::HolEta,
                    eq_t,
                );
                let it = tp.inst_type(ax, vec![(0, lnat), (1, b)]);
                let lb = tp.arena_mut().ty_fun(lnat, b);
                tp.inst_term(it, vec![(0, lb, isv_qn)])
            };
            let la_c = tp.arena_mut().mk_const(
                archive_theories::probability::C_LIST_ALL,
                vec![lnat],
            );
            let rm = tp.refl(mat_tm);
            let la_eq = tp.app2_eq(la_c, eta_isv, rm);
            let mat_all_eta = tp.eq_mp(la_eq, mat_all);

            let w0 = tp.arena_mut().mk_fvar(0, nat);
            let w1 = tp.arena_mut().mk_fvar(1, nat);
            let w2 = tp.arena_mut().mk_fvar(2, mat_ty);
            let lhs = mk_is_mat_mod(tp.arena_mut(), w0, w1, w2);
            let lm = mk_list_len(tp.arena_mut(), lnat, w2);
            let c1 = tp.arena_mut().mk_eq_typed(nat, lm, w1);
            let isv_w = mk_app2(tp.arena_mut(), isv_c, w0, w1);
            let c2 = mk_list_all(tp.arena_mut(), lnat, isv_w, w2);
            let rhs = mk_c_and(tp.arena_mut(), c1, c2);
            let s = tp.arena_mut().mk_eq_typed(b, lhs, rhs);
            let r = tp.ref_thm_concl(th.fv.is_mat_mod_unfold, s);
            let unf = tp.inst_term(
                r,
                vec![(0, nat, q_tm), (1, nat, n_tm), (2, mat_ty, mat_tm)],
            );
            let cj = tp.conj(l, mat_len_eq, mat_all_eta);
            let st = tp.eq_mp_rev(unf, cj);
            let _ = C_LIST_LEN;
            (mat_tm, st)
        }
    }
}

// ============================================================================
// Consumer 1: Certified Schwartz-Zippel Multivariate Polynomial Checker
// ============================================================================

/// Certifies multivariate polynomial identity `P == Q` over `F_prime` with machine-checked
/// false-accept error bound `eps <= 2^-target_neg_log2` backed by:
/// 1. `Core`-admitted `schwartz_zippel_amplified_sound`,
/// 2. Compositional HOL-W `IS_MPOLY_DEG_LE` fragment proofs for `P` and `Q`,
/// 3. Exact HOL-W rational bound `(max_deg / prime)^trials <= 2^-target_neg_log2`, and
/// 4. `Core`-admitted `ProofOp::WasmEval` proof that the DetWasm checker returned `1`.
#[allow(clippy::too_many_arguments)]
pub fn prove_schwartz_zippel_certified(
    core: &mut Core,
    th: &ProbabilityTheoryHashes,
    p_expr: &MPolyExpr,
    q_expr: &MPolyExpr,
    prime: u64,
    num_vars: usize,
    max_deg: u64,
    trials: u64,
    target_neg_log2: u32,
    challenges: &[Vec<u32>],
    fuel_limit: u64,
) -> Result<ProbabilisticCert, ProbabilisticError> {
    // 1. Audit Core-admitted soundness theorem BEFORE mutating Core.
    verify_admitted_soundness_thm(
        core,
        th.sz.schwartz_zippel_amplified_sound,
        "schwartz_zippel_amplified_sound",
    )?;

    // 2. Fragment membership & degree checks (Negative Control 1).
    if num_vars == 0 {
        return Err(ProbabilisticError::OutOfFragment(
            "num_vars must be >= 1".into(),
        ));
    }
    if !p_expr.is_in_fragment() {
        return Err(ProbabilisticError::OutOfFragment(
            "LHS expression is outside the multivariate polynomial fragment".into(),
        ));
    }
    if !q_expr.is_in_fragment() {
        return Err(ProbabilisticError::OutOfFragment(
            "RHS expression is outside the multivariate polynomial fragment".into(),
        ));
    }
    if p_expr.max_var_index().is_some_and(|i| i >= num_vars) {
        return Err(ProbabilisticError::OutOfFragment(format!(
            "LHS references variable >= num_vars ({num_vars})"
        )));
    }
    if q_expr.max_var_index().is_some_and(|i| i >= num_vars) {
        return Err(ProbabilisticError::OutOfFragment(format!(
            "RHS references variable >= num_vars ({num_vars})"
        )));
    }
    let deg_p = p_expr.total_degree();
    let deg_q = q_expr.total_degree();
    if deg_p > max_deg {
        return Err(ProbabilisticError::OutOfFragment(format!(
            "LHS degree {deg_p} exceeds declared max_deg {max_deg}"
        )));
    }
    if deg_q > max_deg {
        return Err(ProbabilisticError::OutOfFragment(format!(
            "RHS degree {deg_q} exceeds declared max_deg {max_deg}"
        )));
    }

    // 3. Field primality & exact error-bound parameter check (Negative Control 2).
    if !is_prime_u64(prime) {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "field modulus {prime} is not prime"
        )));
    }
    if trials == 0 || challenges.len() as u64 != trials {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "trials ({trials}) must be > 0 and match challenges.len() ({})",
            challenges.len()
        )));
    }
    if challenges.iter().any(|v| v.len() != num_vars) {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "every challenge vector must have length {num_vars}"
        )));
    }
    let d_bn = BigNat::from_u128(u128::from(max_deg));
    let q_bn = BigNat::from_u128(u128::from(prime));
    let lhs_bn = d_bn.pow(trials as u32).mul(&BigNat::pow2(target_neg_log2));
    let rhs_bn = q_bn.pow(trials as u32);
    if lhs_bn.cmp_val(&rhs_bn) == Ordering::Greater {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "(d/q)^k = ({max_deg}/{prime})^{trials} exceeds target 2^-{target_neg_log2}"
        )));
    }

    // 4. Execute verified DetWasm Schwartz-Zippel checker BEFORE mutating Core.
    let wasm = emit_schwartz_zippel_checker_wasm()
        .map_err(|e| ProbabilisticError::Wasm(format!("{e:?}")))?;
    let p_ops = p_expr.compile_rpn()?;
    let q_ops = q_expr.compile_rpn()?;
    let prime32 = u32::try_from(prime)
        .map_err(|_| ProbabilisticError::UndersizedParameters("prime exceeds u32".into()))?;
    let input = encode_sz_input(prime32, num_vars as u32, &p_ops, &q_ops, challenges);
    let (verdict, fuel_used) = run_probabilistic_checker_wasm(&wasm, &input, fuel_limit)
        .map_err(ProbabilisticError::Wasm)?;
    if verdict != 1 {
        return Err(ProbabilisticError::CounterexampleFound {
            checker: "schwartz_zippel",
            reason: "DetWasm checker observed P(r) != Q(r) on at least one challenge vector".into(),
        });
    }

    // 5. Admit target-specific closed HOL-W soundness theorem:
    //    `⊢ ¬ EQUIV_MPOLY q m P Q -> PR_LE (ALL_PASS (\v. P v = Q v)) (TRIAL_SPACE (TRIAL_SPACE (FIN_RANGE q) m) k) 1 (NAT_POW 2 target)`
    let prime_thm_hash = ensure_prime_thm(core, th, prime)?;
    let target_bound_thm_hash = admit_thm_prob(core, |tp| {
        let l = &th.fp.na.nl.logic;
        let na = &th.fp.na;
        let nat = ty_nat(tp.arena_mut());
        let lnat = ty_list(tp.arena_mut(), nat);
        let fty = tp.arena_mut().ty_fun(lnat, nat);
        let q_tm = BigNat::from_u128(u128::from(prime)).to_nat_term(tp.arena_mut());
        let m_tm = BigNat::from_u128(num_vars as u128).to_nat_term(tp.arena_mut());
        let d_tm = BigNat::from_u128(u128::from(max_deg)).to_nat_term(tp.arena_mut());
        let k_tm = BigNat::from_u128(u128::from(trials)).to_nat_term(tp.arena_mut());
        let en_tm = BigNat::one().to_nat_term(tp.arena_mut());
        let two_tm = BigNat::from_u128(2).to_nat_term(tp.arena_mut());
        let t_tm = BigNat::from_u128(u128::from(target_neg_log2)).to_nat_term(tp.arena_mut());
        let ed_tm = mk_nat_pow(tp.arena_mut(), two_tm, t_tm);

        let pr_s = mk_is_prime(tp.arena_mut(), q_tm);
        let pr_step = tp.ref_thm_concl(prime_thm_hash, pr_s);
        let q_pos = prove_bignat_lt(tp, na, &BigNat::zero(), &BigNat::from_u128(u128::from(prime)));

        let (p_tm, dp, sp) = prove_mpoly_expr_deg(tp, th, q_tm, q_pos, num_vars, m_tm, p_expr);
        let sp_max = weaken_mpoly_deg(tp, th, q_tm, m_tm, dp, max_deg, p_tm, sp);
        let (qf_tm, dq, sq) = prove_mpoly_expr_deg(tp, th, q_tm, q_pos, num_vars, m_tm, q_expr);
        let sq_max = weaken_mpoly_deg(tp, th, q_tm, m_tm, dq, max_deg, qf_tm, sq);

        let rat_step = prove_sz_pow2_error_bound(tp, &th.fp, max_deg, prime, trials, target_neg_log2)
            .expect("pre-checked exact BigNat error bound");

        // Instantiate `schwartz_zippel_amplified_sound`:
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let v2 = tp.arena_mut().mk_fvar(2, nat);
        let v3 = tp.arena_mut().mk_fvar(3, fty);
        let v4 = tp.arena_mut().mk_fvar(4, fty);
        let v5 = tp.arena_mut().mk_fvar(5, nat);
        let v6 = tp.arena_mut().mk_fvar(6, nat);
        let v7 = tp.arena_mut().mk_fvar(7, nat);
        let h_pr = mk_is_prime(tp.arena_mut(), v0);
        let h_p = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v3);
        let h_q = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
        let eqv = mk_equiv_mpoly(tp.arena_mut(), v0, v1, v3, v4);
        let h_neq = mk_c_not(tp.arena_mut(), eqv);
        let dk = mk_nat_pow(tp.arena_mut(), v2, v5);
        let qk = mk_nat_pow(tp.arena_mut(), v0, v5);
        let lmul = mk_nat_mul(tp.arena_mut(), dk, v7);
        let rmul = mk_nat_mul(tp.arena_mut(), v6, qk);
        let h_rat = mk_nat_le(tp.arena_mut(), lmul, rmul);

        let wv = tp.arena_mut().mk_fvar(13, lnat);
        let pv = tp.arena_mut().mk_app(v3, wv);
        let qv = tp.arena_mut().mk_app(v4, wv);
        let pq_eq = tp.arena_mut().mk_eq_typed(nat, pv, qv);
        let ev_eq = mk_lam(tp.arena_mut(), 13, lnat, pq_eq);
        let fr = mk_fin_range(tp.arena_mut(), v0);
        let ts = mk_trial_space(tp.arena_mut(), nat, fr, v1);
        let tsk = mk_trial_space(tp.arena_mut(), lnat, ts, v5);
        let ap_c = tp.arena_mut().mk_const(
            archive_theories::probability::C_ALL_PASS,
            vec![lnat],
        );
        let ap_f = tp.arena_mut().mk_app(ap_c, ev_eq);
        let l_ln = ty_list(tp.arena_mut(), lnat);
        let goal = mk_pr_le(tp.arena_mut(), l_ln, ap_f, tsk, v6, v7);

        let i5 = mk_c_imp(tp.arena_mut(), h_rat, goal);
        let i4 = mk_c_imp(tp.arena_mut(), h_neq, i5);
        let i3 = mk_c_imp(tp.arena_mut(), h_q, i4);
        let i2 = mk_c_imp(tp.arena_mut(), h_p, i3);
        let s = mk_c_imp(tp.arena_mut(), h_pr, i2);
        let r = tp.ref_thm_concl(th.sz.schwartz_zippel_amplified_sound, s);
        let inst = tp.inst_term(
            r,
            vec![
                (0, nat, q_tm),
                (1, nat, m_tm),
                (2, nat, d_tm),
                (3, fty, p_tm),
                (4, fty, qf_tm),
                (5, nat, k_tm),
                (6, nat, en_tm),
                (7, nat, ed_tm),
            ],
        );
        // Discharge `h_pr`, `h_p`, `h_q`, assume `h_neq`, discharge `h_rat`, then discharge `h_neq`!
        let step_imp = tp.mp_many(l, inst, &[pr_step, sp_max, sq_max]);
        let eqv_c = mk_equiv_mpoly(tp.arena_mut(), q_tm, m_tm, p_tm, qf_tm);
        let neq_c = mk_c_not(tp.arena_mut(), eqv_c);
        let a_neq = tp.assume(neq_c);
        let step_pr = tp.mp_many(l, step_imp, &[a_neq, rat_step]);
        tp.disch(l, neq_c, step_pr)
    })?;

    // 6. Admit `ProofOp::WasmEval` proof in Core with exact fuel_used!
    let (wasm_hash, wasm_eval_thm_hash) =
        admit_wasm_eval_returning_one(core, &wasm, input, fuel_used)?;

    Ok(ProbabilisticCert {
        checker_kind: "schwartz_zippel",
        soundness_thm_hash: th.sz.schwartz_zippel_amplified_sound,
        target_bound_thm_hash,
        wasm_eval_thm_hash,
        wasm_hash,
        fuel_used,
        eps_den_pow2: target_neg_log2,
        field_prime: prime,
        trials,
    })
}

/// Deterministic interpolation grid baseline (`{0..=max_deg}^num_vars`) on the SAME
/// `MPolyExpr` pair, admitting `ProofOp::WasmEval` in `Core` for apples-to-apples perf testing.
pub fn prove_sz_deterministic_grid_baseline(
    core: &mut Core,
    p_expr: &MPolyExpr,
    q_expr: &MPolyExpr,
    prime: u64,
    num_vars: usize,
    max_deg: u64,
    fuel_limit: u64,
) -> Result<DeterministicBaselineCert, ProbabilisticError> {
    let wasm = emit_schwartz_zippel_deterministic_grid_wasm()
        .map_err(|e| ProbabilisticError::Wasm(format!("{e:?}")))?;
    let p_ops = p_expr.compile_rpn()?;
    let q_ops = q_expr.compile_rpn()?;
    let prime32 = u32::try_from(prime)
        .map_err(|_| ProbabilisticError::UndersizedParameters("prime exceeds u32".into()))?;
    let input = encode_sz_grid_input(prime32, num_vars as u32, (max_deg + 1) as u32, &p_ops, &q_ops);
    let (verdict, fuel_used) = run_probabilistic_checker_wasm(&wasm, &input, fuel_limit)
        .map_err(ProbabilisticError::Wasm)?;
    if verdict != 1 {
        return Err(ProbabilisticError::CounterexampleFound {
            checker: "sz_deterministic_grid",
            reason: "deterministic grid found P(x) != Q(x)".into(),
        });
    }
    let (wasm_hash, wasm_eval_thm_hash) =
        admit_wasm_eval_returning_one(core, &wasm, input, fuel_used)?;
    Ok(DeterministicBaselineCert {
        baseline_kind: "sz_deterministic_grid",
        wasm_eval_thm_hash,
        wasm_hash,
        fuel_used,
    })
}

// ============================================================================
// Consumer 2: Certified Freivalds Matrix-Product Checker
// ============================================================================

/// Certifies matrix product `A * B == C (mod prime)` with machine-checked false-accept
/// error bound `eps <= 2^-target_neg_log2` backed by:
/// 1. `Core`-admitted `freivalds_amplified_sound`,
/// 2. HOL-W `IS_MAT_MOD` proofs for `A`, `B`, `C`,
/// 3. Exact HOL-W rational bound `1 / prime^trials <= 2^-target_neg_log2`, and
/// 4. `Core`-admitted `ProofOp::WasmEval` proof that the DetWasm checker returned `1`.
pub fn prove_freivalds_certified(
    core: &mut Core,
    th: &ProbabilityTheoryHashes,
    target: &FreivaldsTarget,
    trials: u64,
    target_neg_log2: u32,
    challenges: &[Vec<u16>],
    fuel_limit: u64,
) -> Result<ProbabilisticCert, ProbabilisticError> {
    // 1. Audit Core-admitted soundness theorem BEFORE mutating Core.
    verify_admitted_soundness_thm(
        core,
        th.fv.freivalds_amplified_sound,
        "freivalds_amplified_sound",
    )?;

    // 2. Fragment check (Negative Control 1: reject non-linear impostors!).
    let (prime, n, a_spec, b_spec, c_spec) = match target {
        FreivaldsTarget::NonLinearImpostor { description, .. } => {
            return Err(ProbabilisticError::OutOfFragment(format!(
                "non-linear operator '{description}' is outside the Freivalds matrix-product fragment"
            )));
        }
        FreivaldsTarget::Linear { prime, n, a, b, c } => (*prime, *n, a, b, c),
    };
    if n == 0 || n > 512 {
        return Err(ProbabilisticError::OutOfFragment(format!(
            "matrix dimension {n} must be in 1..=512"
        )));
    }

    // 3. Field primality & exact error-bound check (Negative Control 2).
    if !is_prime_u64(prime) || prime > u64::from(u16::MAX) {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "field modulus {prime} must be a prime <= 65535"
        )));
    }
    if trials == 0 || challenges.len() as u64 != trials {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "trials ({trials}) must be > 0 and match challenges.len() ({})",
            challenges.len()
        )));
    }
    if challenges.iter().any(|r| r.len() != n) {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "every Freivalds challenge vector must have length {n}"
        )));
    }
    let q_bn = BigNat::from_u128(u128::from(prime));
    let lhs_bn = BigNat::pow2(target_neg_log2);
    let rhs_bn = q_bn.pow(trials as u32);
    if lhs_bn.cmp_val(&rhs_bn) == Ordering::Greater {
        return Err(ProbabilisticError::UndersizedParameters(format!(
            "(1/{prime})^{trials} exceeds target 2^-{target_neg_log2}"
        )));
    }

    // 4. Materialize matrices & execute verified DetWasm Freivalds checker BEFORE mutating Core.
    let a_buf = a_spec.materialize_u16(prime, n)?;
    let b_buf = b_spec.materialize_u16(prime, n)?;
    let c_buf = c_spec.materialize_u16(prime, n)?;
    let wasm = emit_freivalds_u16_checker_wasm()
        .map_err(|e| ProbabilisticError::Wasm(format!("{e:?}")))?;
    let input = encode_freivalds_input(prime as u32, n as u32, &a_buf, &b_buf, &c_buf, challenges);
    let (verdict, fuel_used) = run_probabilistic_checker_wasm(&wasm, &input, fuel_limit)
        .map_err(ProbabilisticError::Wasm)?;
    if verdict != 1 {
        return Err(ProbabilisticError::CounterexampleFound {
            checker: "freivalds",
            reason: "DetWasm checker observed A*(B*r) != C*r (mod p) on at least one trial".into(),
        });
    }

    // 5. Admit target-specific closed HOL-W soundness theorem:
    //    `⊢ ¬ (MAT_MUL_MOD q n A B = C) -> PR_LE (ALL_PASS (\r. MAT_VEC_MOD q A (MAT_VEC_MOD q B r) = MAT_VEC_MOD q C r)) (TRIAL_SPACE (TRIAL_SPACE (FIN_RANGE q) n) k) 1 (NAT_POW 2 target)`
    let prime_thm_hash = ensure_prime_thm(core, th, prime)?;
    let target_bound_thm_hash = admit_thm_prob(core, |tp| {
        let l = &th.fp.na.nl.logic;
        let na = &th.fp.na;
        let nat = ty_nat(tp.arena_mut());
        let lnat = ty_list(tp.arena_mut(), nat);
        let mat_ty = ty_list(tp.arena_mut(), lnat);
        let q_tm = BigNat::from_u128(u128::from(prime)).to_nat_term(tp.arena_mut());
        let n_tm = BigNat::from_u128(n as u128).to_nat_term(tp.arena_mut());
        let k_tm = BigNat::from_u128(u128::from(trials)).to_nat_term(tp.arena_mut());
        let en_tm = BigNat::one().to_nat_term(tp.arena_mut());
        let two_tm = BigNat::from_u128(2).to_nat_term(tp.arena_mut());
        let t_tm = BigNat::from_u128(u128::from(target_neg_log2)).to_nat_term(tp.arena_mut());
        let ed_tm = mk_nat_pow(tp.arena_mut(), two_tm, t_tm);

        let pr_s = mk_is_prime(tp.arena_mut(), q_tm);
        let pr_step = tp.ref_thm_concl(prime_thm_hash, pr_s);
        let q_pos = prove_bignat_lt(tp, na, &BigNat::zero(), &BigNat::from_u128(u128::from(prime)));

        let (a_tm, ma_step) = prove_matrix_spec_is_mat_mod(tp, th, prime, q_tm, q_pos, n, n_tm, a_spec);
        let (b_tm, mb_step) = prove_matrix_spec_is_mat_mod(tp, th, prime, q_tm, q_pos, n, n_tm, b_spec);
        let (c_tm, mc_step) = prove_matrix_spec_is_mat_mod(tp, th, prime, q_tm, q_pos, n, n_tm, c_spec);

        let rat_step = prove_freivalds_pow2_error_bound(tp, &th.fp, prime, trials, target_neg_log2)
            .expect("pre-checked exact Freivalds error bound");

        // Instantiate `freivalds_amplified_sound`
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let v2 = tp.arena_mut().mk_fvar(2, mat_ty);
        let v3 = tp.arena_mut().mk_fvar(3, mat_ty);
        let v4 = tp.arena_mut().mk_fvar(4, mat_ty);
        let v5 = tp.arena_mut().mk_fvar(5, nat);
        let v6 = tp.arena_mut().mk_fvar(6, nat);
        let v7 = tp.arena_mut().mk_fvar(7, nat);
        let h_pr = mk_is_prime(tp.arena_mut(), v0);
        let h_ma = mk_is_mat_mod(tp.arena_mut(), v0, v1, v2);
        let h_mb = mk_is_mat_mod(tp.arena_mut(), v0, v1, v3);
        let h_mc = mk_is_mat_mod(tp.arena_mut(), v0, v1, v4);
        let ab = mk_mat_mul_mod(tp.arena_mut(), v0, v1, v2, v3);
        let eq_ab = tp.arena_mut().mk_eq_typed(mat_ty, ab, v4);
        let h_neq = mk_c_not(tp.arena_mut(), eq_ab);
        let qk = mk_nat_pow(tp.arena_mut(), v0, v5);
        let rmul = mk_nat_mul(tp.arena_mut(), v6, qk);
        let h_rat = mk_nat_le(tp.arena_mut(), v7, rmul);

        let wr = tp.arena_mut().mk_fvar(12, lnat);
        let br = mk_mat_vec_mod(tp.arena_mut(), v0, v3, wr);
        let abr = mk_mat_vec_mod(tp.arena_mut(), v0, v2, br);
        let cr = mk_mat_vec_mod(tp.arena_mut(), v0, v4, wr);
        let ev_eq = tp.arena_mut().mk_eq_typed(lnat, abr, cr);
        let ev_fv = mk_lam(tp.arena_mut(), 12, lnat, ev_eq);
        let ap_c = tp.arena_mut().mk_const(
            archive_theories::probability::C_ALL_PASS,
            vec![lnat],
        );
        let ap_f = tp.arena_mut().mk_app(ap_c, ev_fv);
        let fr = mk_fin_range(tp.arena_mut(), v0);
        let tsn = mk_trial_space(tp.arena_mut(), nat, fr, v1);
        let tsk = mk_trial_space(tp.arena_mut(), lnat, tsn, v5);
        let goal = mk_pr_le(tp.arena_mut(), mat_ty, ap_f, tsk, v6, v7);

        let i6 = mk_c_imp(tp.arena_mut(), h_rat, goal);
        let i5 = mk_c_imp(tp.arena_mut(), h_neq, i6);
        let i4 = mk_c_imp(tp.arena_mut(), h_mc, i5);
        let i3 = mk_c_imp(tp.arena_mut(), h_mb, i4);
        let i2 = mk_c_imp(tp.arena_mut(), h_ma, i3);
        let s = mk_c_imp(tp.arena_mut(), h_pr, i2);
        let r = tp.ref_thm_concl(th.fv.freivalds_amplified_sound, s);
        let inst = tp.inst_term(
            r,
            vec![
                (0, nat, q_tm),
                (1, nat, n_tm),
                (2, mat_ty, a_tm),
                (3, mat_ty, b_tm),
                (4, mat_ty, c_tm),
                (5, nat, k_tm),
                (6, nat, en_tm),
                (7, nat, ed_tm),
            ],
        );
        let step_imp = tp.mp_many(l, inst, &[pr_step, ma_step, mb_step, mc_step]);
        let ab_c = mk_mat_mul_mod(tp.arena_mut(), q_tm, n_tm, a_tm, b_tm);
        let eq_c = tp.arena_mut().mk_eq_typed(mat_ty, ab_c, c_tm);
        let neq_c = mk_c_not(tp.arena_mut(), eq_c);
        let a_neq = tp.assume(neq_c);
        let step_pr = tp.mp_many(l, step_imp, &[a_neq, rat_step]);
        tp.disch(l, neq_c, step_pr)
    })?;

    // 6. Admit `ProofOp::WasmEval` proof in Core with exact fuel_used!
    let (wasm_hash, wasm_eval_thm_hash) =
        admit_wasm_eval_returning_one(core, &wasm, input, fuel_used)?;

    Ok(ProbabilisticCert {
        checker_kind: "freivalds",
        soundness_thm_hash: th.fv.freivalds_amplified_sound,
        target_bound_thm_hash,
        wasm_eval_thm_hash,
        wasm_hash,
        fuel_used,
        eps_den_pow2: target_neg_log2,
        field_prime: prime,
        trials,
    })
}

/// Deterministic full `O(n^3)` matrix multiplication baseline on the SAME `FreivaldsTarget`,
/// admitting `ProofOp::WasmEval` in `Core` for apples-to-apples perf testing.
pub fn prove_freivalds_deterministic_matmul_baseline(
    core: &mut Core,
    target: &FreivaldsTarget,
    fuel_limit: u64,
) -> Result<DeterministicBaselineCert, ProbabilisticError> {
    let FreivaldsTarget::Linear { prime, n, a, b, c } = target else {
        return Err(ProbabilisticError::OutOfFragment(
            "non-linear impostor rejected by deterministic baseline".into(),
        ));
    };
    let a_buf = a.materialize_u16(*prime, *n)?;
    let b_buf = b.materialize_u16(*prime, *n)?;
    let c_buf = c.materialize_u16(*prime, *n)?;
    let wasm = emit_freivalds_u16_deterministic_matmul_wasm()
        .map_err(|e| ProbabilisticError::Wasm(format!("{e:?}")))?;
    let input = encode_matmul_input(*prime as u32, *n as u32, &a_buf, &b_buf, &c_buf);
    let (verdict, fuel_used) = run_probabilistic_checker_wasm(&wasm, &input, fuel_limit)
        .map_err(ProbabilisticError::Wasm)?;
    if verdict != 1 {
        return Err(ProbabilisticError::CounterexampleFound {
            checker: "freivalds_deterministic_matmul",
            reason: "deterministic matrix multiplication found A*B != C (mod p)".into(),
        });
    }
    let (wasm_hash, wasm_eval_thm_hash) =
        admit_wasm_eval_returning_one(core, &wasm, input, fuel_used)?;
    Ok(DeterministicBaselineCert {
        baseline_kind: "freivalds_deterministic_matmul",
        wasm_eval_thm_hash,
        wasm_hash,
        fuel_used,
    })
}

// ============================================================================
// Negative Control 3: Strict Uncertified Wasm Checker Gate
// ============================================================================

/// Strictly audits any probabilistic Wasm checker verdict request without mutating `Core`.
///
/// Even when the raw Wasm module executes and returns `1`, this gate REJECTS unless:
/// 1. The Wasm module hash matches a verified certified checker (`schwartz_zippel` or `freivalds`),
/// 2. A `Core`-admitted general soundness theorem AND target-bound theorem are both present
///    (closed, allowed foundational axioms only), and
/// 3. Both fragment membership and exact rational parameter bounds have been proved.
pub fn verify_probabilistic_wasm_claim_strict(
    core: &Core,
    th: &ProbabilityTheoryHashes,
    req: &ProbabilisticWasmVerdictRequest,
) -> Result<(), ProbabilisticError> {
    let (verdict, _fuel) =
        run_probabilistic_checker_wasm(&req.wasm_bytes, &req.input_bytes, req.fuel_limit)
            .map_err(ProbabilisticError::Wasm)?;
    if verdict != 1 {
        return Err(ProbabilisticError::CounterexampleFound {
            checker: "strict_gate",
            reason: format!("checker '{}' returned {verdict}", req.checker_label),
        });
    }

    let sz_wasm = emit_schwartz_zippel_checker_wasm()
        .map_err(|e| ProbabilisticError::Wasm(format!("{e:?}")))?;
    let fv_wasm = emit_freivalds_u16_checker_wasm()
        .map_err(|e| ProbabilisticError::Wasm(format!("{e:?}")))?;
    let observed_hash = sha256(&req.wasm_bytes);
    let expected_sound_thm = if observed_hash == sha256(&sz_wasm) {
        th.sz.schwartz_zippel_amplified_sound
    } else if observed_hash == sha256(&fv_wasm) {
        th.fv.freivalds_amplified_sound
    } else {
        return Err(ProbabilisticError::UncertifiedWasmChecker(format!(
            "checker '{}' (sha256={}) returned 1 but has no certified soundness binding",
            req.checker_label,
            to_hex(&observed_hash)
        )));
    };

    let Some(claimed_sound) = req.claimed_soundness_thm else {
        return Err(ProbabilisticError::UncertifiedWasmChecker(format!(
            "checker '{}' omitted required Core-admitted soundness theorem",
            req.checker_label
        )));
    };
    if claimed_sound != expected_sound_thm {
        return Err(ProbabilisticError::UncertifiedWasmChecker(format!(
            "checker '{}' cited wrong soundness theorem {} (expected {})",
            req.checker_label,
            to_hex(&claimed_sound),
            to_hex(&expected_sound_thm)
        )));
    }
    verify_admitted_soundness_thm(core, claimed_sound, "claimed_soundness_thm")?;

    let Some(claimed_target) = req.claimed_target_bound_thm else {
        return Err(ProbabilisticError::UncertifiedWasmChecker(format!(
            "checker '{}' omitted target error-bound theorem",
            req.checker_label
        )));
    };
    verify_admitted_soundness_thm(core, claimed_target, "claimed_target_bound_thm")?;

    if !req.fragment_membership_proved {
        return Err(ProbabilisticError::UncertifiedWasmChecker(format!(
            "checker '{}' lacks fragment membership proof",
            req.checker_label
        )));
    }
    if !req.parameter_bound_proved {
        return Err(ProbabilisticError::UncertifiedWasmChecker(format!(
            "checker '{}' lacks parameter error-bound proof",
            req.checker_label
        )));
    }
    Ok(())
}

// ============================================================================
// Union-Bound Composition (`eps_1 + eps_2` Explicitly Preserved in HOL-W!)
// ============================================================================

/// Composes two rational error bounds `eps_1 = n1/d1` and `eps_2 = n2/d2` via the
/// HOL-W union bound (`pr_le_union_bound_general` + `pr_le_weaken_ratio`), explicitly
/// computing `eps_1 + eps_2 = (n1*d2 + n2*d1) / (d1*d2)` and verifying `<= 2^-target_neg_log2`.
///
/// Rejects deterministically with [`ProbabilisticError::UnionBoundExceeded`] and ZERO
/// mutation to `core` whenever `eps_1 + eps_2 > 2^-target_neg_log2` (e.g., `2^-128 + 2^-128`
/// fails `<= 2^-128`, whereas `2^-129 + 2^-129 = 2^-128` passes!).
pub fn compose_probabilistic_bounds(
    core: &mut Core,
    th: &ProbabilityTheoryHashes,
    bound1: &ErrorBoundSpec,
    bound2: &ErrorBoundSpec,
    target_neg_log2: u32,
) -> Result<UnionBoundCert, ProbabilisticError> {
    verify_admitted_soundness_thm(
        core,
        th.fp.pr_le_union_bound_general,
        "pr_le_union_bound_general",
    )?;
    verify_admitted_soundness_thm(core, th.fp.pr_le_weaken_ratio, "pr_le_weaken_ratio")?;

    if bound1.den.is_zero() || bound2.den.is_zero() {
        return Err(ProbabilisticError::UndersizedParameters(
            "union-bound denominators must be > 0".into(),
        ));
    }

    // Exact rational sum: sum_num / sum_den = (n1*d2 + n2*d1) / (d1*d2)
    let n1d2 = bound1.num.mul(&bound2.den);
    let n2d1 = bound2.num.mul(&bound1.den);
    let sum_num = n1d2.add(&n2d1);
    let sum_den = bound1.den.mul(&bound2.den);
    let pow2_t = BigNat::pow2(target_neg_log2);
    let lhs_check = sum_num.mul(&pow2_t);
    if lhs_check.cmp_val(&sum_den) == Ordering::Greater {
        return Err(ProbabilisticError::UnionBoundExceeded {
            sum_num,
            sum_den,
            target_neg_log2,
            reason: format!(
                "explicit union-bound sum eps_1 + eps_2 strictly exceeds 2^-{target_neg_log2}"
            ),
        });
    }

    // Admit closed polymorphic HOL-W theorem:
    // `⊢ PR_LE ev1 space n1 d1 ∧ PR_LE ev2 space n2 d2 -> PR_LE (\x. ev1 x ∨ ev2 x) space 1 (NAT_POW 2 target)`
    let thm_hash = admit_thm_prob(core, |tp| {
        let l = &th.fp.na.nl.logic;
        let na = &th.fp.na;
        let tv0 = tp.arena_mut().ty_var(0);
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let pty = tp.arena_mut().ty_fun(tv0, b);
        let l0 = ty_list(tp.arena_mut(), tv0);
        let nz = mk_nat_zero(tp.arena_mut());

        let ve1 = tp.arena_mut().mk_fvar(0, pty);
        let ve2 = tp.arena_mut().mk_fvar(1, pty);
        let vsp = tp.arena_mut().mk_fvar(2, l0);
        let vx = tp.arena_mut().mk_fvar(7, tv0);
        let e1x = tp.arena_mut().mk_app(ve1, vx);
        let e2x = tp.arena_mut().mk_app(ve2, vx);
        let or_x = mk_c_or(tp.arena_mut(), e1x, e2x);
        let ev_u = mk_lam(tp.arena_mut(), 7, tv0, or_x);

        let n1_tm = bound1.num.to_nat_term(tp.arena_mut());
        let d1_tm = bound1.den.to_nat_term(tp.arena_mut());
        let n2_tm = bound2.num.to_nat_term(tp.arena_mut());
        let d2_tm = bound2.den.to_nat_term(tp.arena_mut());
        let one_tm = BigNat::one().to_nat_term(tp.arena_mut());
        let two_bn = BigNat::from_u128(2);
        let two_tm = two_bn.to_nat_term(tp.arena_mut());
        let t_tm = BigNat::from_u128(u128::from(target_neg_log2)).to_nat_term(tp.arena_mut());
        let p2t_tm = mk_nat_pow(tp.arena_mut(), two_tm, t_tm);

        let p1 = mk_pr_le(tp.arena_mut(), tv0, ve1, vsp, n1_tm, d1_tm);
        let p2 = mk_pr_le(tp.arena_mut(), tv0, ve2, vsp, n2_tm, d2_tm);
        let hyp = mk_c_and(tp.arena_mut(), p1, p2);
        let a_hyp = tp.assume(hyp);

        // 1. Apply `pr_le_union_bound_general`:
        let ubg = {
            let vn1 = tp.arena_mut().mk_fvar(3, nat);
            let vd1 = tp.arena_mut().mk_fvar(4, nat);
            let vn2 = tp.arena_mut().mk_fvar(5, nat);
            let vd2 = tp.arena_mut().mk_fvar(6, nat);
            let hp1 = mk_pr_le(tp.arena_mut(), tv0, ve1, vsp, vn1, vd1);
            let hp2 = mk_pr_le(tp.arena_mut(), tv0, ve2, vsp, vn2, vd2);
            let h_both = mk_c_and(tp.arena_mut(), hp1, hp2);
            let a1 = mk_nat_mul(tp.arena_mut(), vn1, vd2);
            let a2 = mk_nat_mul(tp.arena_mut(), vn2, vd1);
            let snum = mk_nat_add(tp.arena_mut(), a1, a2);
            let sden = mk_nat_mul(tp.arena_mut(), vd1, vd2);
            let g = mk_pr_le(tp.arena_mut(), tv0, ev_u, vsp, snum, sden);
            let s = mk_c_imp(tp.arena_mut(), h_both, g);
            let r = tp.ref_thm_concl(th.fp.pr_le_union_bound_general, s);
            let inst = tp.inst_term(
                r,
                vec![
                    (3, nat, n1_tm),
                    (4, nat, d1_tm),
                    (5, nat, n2_tm),
                    (6, nat, d2_tm),
                ],
            );
            tp.mp(l, inst, a_hyp)
        };

        // 2. Prove `0 < d1 * d2` and `(n1*d2 + n2*d1) * NAT_POW 2 t <= 1 * (d1*d2)` via BigNat!
        let n1d2_eq = prove_bignat_mul(tp, na, &bound1.num, &bound2.den);
        let n2d1_eq = prove_bignat_mul(tp, na, &bound2.num, &bound1.den);
        let add_c = tp.arena_mut().mk_const0(archive_theories::godel_switch::C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let snum_a = tp.app2_eq(add_c, n1d2_eq, n2d1_eq);
        let snum_b = prove_bignat_add(tp, na, &n1d2, &n2d1);
        let snum_eq = tp.trans(snum_a, snum_b);
        let sden_eq = prove_bignat_mul(tp, na, &bound1.den, &bound2.den);
        let (p2t_bn, p2t_eq) = prove_bignat_pow(tp, &th.fp, &two_bn, u64::from(target_neg_log2));
        debug_assert_eq!(p2t_bn, pow2_t);

        let d1d2_pos = {
            let pos_bn = prove_bignat_lt(tp, na, &BigNat::zero(), &sum_den);
            let lt_c = tp.arena_mut().mk_const0(archive_theories::godel_switch::C_NAT_LT);
            let r_nz = tp.refl(nz);
            let eq_lt = tp.app2_eq(lt_c, r_nz, sden_eq);
            tp.eq_mp_rev(eq_lt, pos_bn)
        };

        let lhs_a = tp.app2_eq(mul_c, snum_eq, p2t_eq);
        let lhs_b = prove_bignat_mul(tp, na, &sum_num, &pow2_t);
        let lhs_eq = tp.trans(lhs_a, lhs_b);
        let r_one = tp.refl(one_tm);
        let rhs_a = tp.app2_eq(mul_c, r_one, sden_eq);
        let rhs_b = prove_bignat_mul(tp, na, &BigNat::one(), &sum_den);
        let rhs_eq = tp.trans(rhs_a, rhs_b);
        let le_bn = prove_bignat_le(tp, na, &lhs_check, &sum_den);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let eq_le = tp.app2_eq(le_c, lhs_eq, rhs_eq);
        let rat_step = tp.eq_mp_rev(eq_le, le_bn);

        // 3. Apply `pr_le_weaken_ratio`:
        let t_n1d2 = mk_nat_mul(tp.arena_mut(), n1_tm, d2_tm);
        let t_n2d1 = mk_nat_mul(tp.arena_mut(), n2_tm, d1_tm);
        let snum_tm = mk_nat_add(tp.arena_mut(), t_n1d2, t_n2d1);
        let sden_tm = mk_nat_mul(tp.arena_mut(), d1_tm, d2_tm);
        let weakened = {
            let w0 = tp.arena_mut().mk_fvar(0, pty);
            let w1 = tp.arena_mut().mk_fvar(1, l0);
            let w2 = tp.arena_mut().mk_fvar(2, nat);
            let w3 = tp.arena_mut().mk_fvar(3, nat);
            let w4 = tp.arena_mut().mk_fvar(4, nat);
            let w5 = tp.arena_mut().mk_fvar(5, nat);
            let hp = mk_nat_lt(tp.arena_mut(), nz, w3);
            let hpr = mk_pr_le(tp.arena_mut(), tv0, w0, w1, w2, w3);
            let l_m = mk_nat_mul(tp.arena_mut(), w2, w5);
            let r_m = mk_nat_mul(tp.arena_mut(), w4, w3);
            let hrat = mk_nat_le(tp.arena_mut(), l_m, r_m);
            let g = mk_pr_le(tp.arena_mut(), tv0, w0, w1, w4, w5);
            let i3 = mk_c_imp(tp.arena_mut(), hrat, g);
            let i2 = mk_c_imp(tp.arena_mut(), hpr, i3);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(th.fp.pr_le_weaken_ratio, s);
            let inst = tp.inst_term(
                r,
                vec![
                    (0, pty, ev_u),
                    (1, l0, vsp),
                    (2, nat, snum_tm),
                    (3, nat, sden_tm),
                    (4, nat, one_tm),
                    (5, nat, p2t_tm),
                ],
            );
            tp.mp_many(l, inst, &[d1d2_pos, ubg, rat_step])
        };
        tp.disch(l, hyp, weakened)
    })?;

    Ok(UnionBoundCert {
        thm_hash,
        sum_num,
        sum_den,
        target_neg_log2,
    })
}

// ============================================================================
// Comprehensive Positive, Negative (1-4), Live Replay, and Release Perf Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use archive_theories::probability::admit_probability_theories;
    use std::time::{Duration, Instant};

    fn fresh_temp_cas_dir(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "wrela-pr35-{tag}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).expect("create temp cas dir");
        dir
    }

    #[test]
    fn positive_schwartz_zippel_and_freivalds_replay_from_genesis_at_2_neg_128() {
        let export_dir = std::env::var_os("WRELA_PR35_EXPORT_CAS_DIR").map(std::path::PathBuf::from);
        let cas_dir = if let Some(ref d) = export_dir {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).expect("create export cas dir");
            d.clone()
        } else {
            fresh_temp_cas_dir("positive-replay")
        };
        let mut core = Core::open(&cas_dir).expect("Core::open");
        let th = admit_probability_theories(&mut core).expect("admit_probability_theories");

        // 1. Fresh 5-var degree-4 multivariate polynomial identity over F_65521, k=10 (eps <= 2^-128)
        let (p_expr, q_expr) = build_fresh_sz_target_5var_deg4();
        let sz_challenges = generate_sz_challenges(0x5A35_0001, 65521, 5, 10);
        let sz_cert = prove_schwartz_zippel_certified(
            &mut core,
            &th,
            &p_expr,
            &q_expr,
            65521,
            5,
            4,
            10,
            128,
            &sz_challenges,
            10_000_000,
        )
        .expect("certified Schwartz-Zippel proof");
        assert_eq!(sz_cert.eps_den_pow2, 128);
        assert_eq!(sz_cert.trials, 10);

        // 2. Fresh 16x16 GF(2) matrix product, k=128 (eps = 2^-128 exact!)
        let fv_gf2_target = build_fresh_freivalds_gf2_target(16, 0xF702_0001);
        let fv_gf2_challenges = generate_freivalds_challenges(0xF702_0002, 2, 16, 128);
        let fv_gf2_cert = prove_freivalds_certified(
            &mut core,
            &th,
            &fv_gf2_target,
            128,
            128,
            &fv_gf2_challenges,
            50_000_000,
        )
        .expect("certified Freivalds GF(2) k=128 proof");
        assert_eq!(fv_gf2_cert.eps_den_pow2, 128);
        assert_eq!(fv_gf2_cert.trials, 128);

        // 3. Fresh 32x32 F_65521 matrix product, k=9 (eps <= 65521^-9 < 2^-128)
        let fv_p_target = build_fresh_freivalds_prime_target(65521, 32);
        let fv_p_challenges = generate_freivalds_challenges(0xF765_0003, 65521, 32, 9);
        let fv_p_cert = prove_freivalds_certified(
            &mut core,
            &th,
            &fv_p_target,
            9,
            128,
            &fv_p_challenges,
            50_000_000,
        )
        .expect("certified Freivalds F_65521 k=9 proof");
        assert_eq!(fv_p_cert.eps_den_pow2, 128);

        // 4. Verify tampered polynomial and tampered matrix are caught with ZERO ledger mutation!
        let ledger_before = core.entries().len();
        let bad_q = MPolyExpr::add(q_expr.clone(), MPolyExpr::c(1));
        let err_sz = prove_schwartz_zippel_certified(
            &mut core,
            &th,
            &p_expr,
            &bad_q,
            65521,
            5,
            4,
            10,
            128,
            &sz_challenges,
            10_000_000,
        )
        .expect_err("tampered polynomial must fail");
        assert!(matches!(
            err_sz,
            ProbabilisticError::CounterexampleFound { .. }
        ));
        assert_eq!(core.entries().len(), ledger_before);

        let mut bad_gf2 = fv_gf2_target.clone();
        if let FreivaldsTarget::Linear {
            c: MatrixSpec::Explicit { ref mut entries },
            ..
        } = bad_gf2
        {
            entries[0] ^= 1;
        }
        let err_fv = prove_freivalds_certified(
            &mut core,
            &th,
            &bad_gf2,
            128,
            128,
            &fv_gf2_challenges,
            50_000_000,
        )
        .expect_err("tampered GF(2) matrix must fail");
        assert!(matches!(
            err_fv,
            ProbabilisticError::CounterexampleFound { .. }
        ));
        assert_eq!(core.entries().len(), ledger_before);

        // 5. Replay entire CAS directory from genesis in Core::replay!
        let replayed = Core::replay(&cas_dir).expect("replay from genesis");
        assert_eq!(replayed.entries().len(), core.entries().len());
        for h in [
            th.fp.pr_le_def,
            th.fp.pr_le_union_bound,
            th.fp.pr_le_union_bound_general,
            th.fp.pr_le_trial_amplification,
            th.fp.pr_le_trial_amplification_target,
            th.sz.schwartz_zippel_root_count,
            th.sz.schwartz_zippel_pr_le,
            th.sz.schwartz_zippel_amplified_sound,
            th.fv.freivalds_dot_bound,
            th.fv.freivalds_single_trial,
            th.fv.freivalds_amplified_sound,
            sz_cert.target_bound_thm_hash,
            sz_cert.wasm_eval_thm_hash,
            fv_gf2_cert.target_bound_thm_hash,
            fv_gf2_cert.wasm_eval_thm_hash,
            fv_p_cert.target_bound_thm_hash,
            fv_p_cert.wasm_eval_thm_hash,
        ] {
            let thm = replayed.kernel().get_thm(&h).expect("replayed theorem");
            assert!(thm.hyps.is_empty());
            assert_eq!(thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        println!("=== PR-35 ADMITTED HOL-W THEOREM HASHES ===");
        println!("pr_le_def:                       {}", to_hex(&th.fp.pr_le_def));
        println!("pr_le_union_bound:               {}", to_hex(&th.fp.pr_le_union_bound));
        println!("pr_le_union_bound_general:       {}", to_hex(&th.fp.pr_le_union_bound_general));
        println!("pr_le_trial_amplification:       {}", to_hex(&th.fp.pr_le_trial_amplification));
        println!("pr_le_trial_amplification_tgt:   {}", to_hex(&th.fp.pr_le_trial_amplification_target));
        println!("schwartz_zippel_root_count:      {}", to_hex(&th.sz.schwartz_zippel_root_count));
        println!("schwartz_zippel_pr_le:           {}", to_hex(&th.sz.schwartz_zippel_pr_le));
        println!("schwartz_zippel_amplified_sound: {}", to_hex(&th.sz.schwartz_zippel_amplified_sound));
        println!("impostor_indicator_not_mpoly:    {}", to_hex(&th.sz.impostor_indicator_not_mpoly_deg_le));
        println!("freivalds_dot_bound:             {}", to_hex(&th.fv.freivalds_dot_bound));
        println!("freivalds_single_trial:          {}", to_hex(&th.fv.freivalds_single_trial));
        println!("freivalds_amplified_sound:       {}", to_hex(&th.fv.freivalds_amplified_sound));
        println!("sz_target_2neg128_thm:           {}", to_hex(&sz_cert.target_bound_thm_hash));
        println!("sz_target_wasm_eval_thm:         {}", to_hex(&sz_cert.wasm_eval_thm_hash));
        println!("fv_gf2_target_2neg128_thm:       {}", to_hex(&fv_gf2_cert.target_bound_thm_hash));
        println!("fv_gf2_target_wasm_eval_thm:     {}", to_hex(&fv_gf2_cert.wasm_eval_thm_hash));
        println!("fv_f65521_target_2neg128_thm:    {}", to_hex(&fv_p_cert.target_bound_thm_hash));
        println!("fv_f65521_target_wasm_eval_thm:  {}", to_hex(&fv_p_cert.wasm_eval_thm_hash));

        if export_dir.is_none() {
            let _ = std::fs::remove_dir_all(&cas_dir);
        }
    }

    #[test]
    fn negative_1_rejects_out_of_fragment_impostors() {
        let mut core = Core::in_memory();
        let th = admit_probability_theories(&mut core).expect("admit_probability_theories");
        let ledger_before = core.entries().len();
        let sz_challenges = generate_sz_challenges(11, 65521, 5, 10);

        // 1a. Polynomial exceeding declared degree d (deg 5 > 4)
        let (p4, _) = build_fresh_sz_target_5var_deg4();
        let p5 = MPolyExpr::mul(p4.clone(), MPolyExpr::var(0));
        assert_eq!(p5.total_degree(), 5);
        let err_deg = prove_schwartz_zippel_certified(
            &mut core,
            &th,
            &p5,
            &p5,
            65521,
            5,
            4,
            10,
            128,
            &sz_challenges,
            10_000_000,
        )
        .expect_err("degree-5 polynomial must be rejected at declared max_deg=4");
        assert!(matches!(err_deg, ProbabilisticError::OutOfFragment(_)));
        assert_eq!(core.entries().len(), ledger_before);

        // 1b. Non-polynomial indicator `x_0 == 7` (both consumer rejection AND admitted HOL-W impossibility theorem!)
        let ind = MPolyExpr::eq_const(0, 7);
        let err_ind = prove_schwartz_zippel_certified(
            &mut core,
            &th,
            &ind,
            &MPolyExpr::c(0),
            65521,
            5,
            4,
            10,
            128,
            &sz_challenges,
            10_000_000,
        )
        .expect_err("non-polynomial indicator must be rejected");
        assert!(matches!(err_ind, ProbabilisticError::OutOfFragment(_)));
        assert_eq!(core.entries().len(), ledger_before);
        assert!(core
            .kernel()
            .get_thm(&th.sz.impostor_indicator_not_mpoly_deg_le)
            .is_some());

        // 1c. Non-linear matrix operator impostor
        let nl_target = FreivaldsTarget::NonLinearImpostor {
            prime: 65521,
            n: 16,
            description: "entrywise threshold indicator [v_i == 0]".into(),
        };
        let fv_challenges = generate_freivalds_challenges(12, 65521, 16, 9);
        let err_nl = prove_freivalds_certified(
            &mut core,
            &th,
            &nl_target,
            9,
            128,
            &fv_challenges,
            10_000_000,
        )
        .expect_err("non-linear operator must be rejected");
        assert!(matches!(err_nl, ProbabilisticError::OutOfFragment(_)));
        assert_eq!(core.entries().len(), ledger_before);
    }

    #[test]
    fn negative_2_rejects_undersized_field_and_trial_counts() {
        let mut core = Core::in_memory();
        let th = admit_probability_theories(&mut core).expect("admit_probability_theories");
        let ledger_before = core.entries().len();
        let (p_expr, q_expr) = build_fresh_sz_target_5var_deg4();

        // 2a. SZ undersized field & trials: p=251, d=4, k=4 -> (4/251)^4 > 2^-24 >> 2^-128
        let c_small = generate_sz_challenges(21, 251, 5, 4);
        let err1 = prove_schwartz_zippel_certified(
            &mut core, &th, &p_expr, &q_expr, 251, 5, 4, 4, 128, &c_small, 10_000_000,
        )
        .expect_err("p=251, k=4 must be rejected for 2^-128");
        assert!(matches!(err1, ProbabilisticError::UndersizedParameters(_)));

        // 2b. SZ sharp threshold: p=65521, d=4, k=9 -> (4/65521)^9 > 2^-126 > 2^-128
        let c_sz9 = generate_sz_challenges(22, 65521, 5, 9);
        let err2 = prove_schwartz_zippel_certified(
            &mut core, &th, &p_expr, &q_expr, 65521, 5, 4, 9, 128, &c_sz9, 10_000_000,
        )
        .expect_err("p=65521, d=4, k=9 must be rejected for 2^-128");
        assert!(matches!(err2, ProbabilisticError::UndersizedParameters(_)));

        // 2c. Freivalds GF(2) undersized trials: k=64 -> 2^-64 > 2^-128
        let gf2_t = build_fresh_freivalds_gf2_target(16, 23);
        let c_gf2_64 = generate_freivalds_challenges(24, 2, 16, 64);
        let err3 = prove_freivalds_certified(
            &mut core, &th, &gf2_t, 64, 128, &c_gf2_64, 10_000_000,
        )
        .expect_err("GF(2) k=64 must be rejected for 2^-128");
        assert!(matches!(err3, ProbabilisticError::UndersizedParameters(_)));

        // 2d. Freivalds F_65521 sharp threshold: k=8 -> 65521^-8 > 2^-128
        let fp_t = build_fresh_freivalds_prime_target(65521, 16);
        let c_fp8 = generate_freivalds_challenges(25, 65521, 16, 8);
        let err4 = prove_freivalds_certified(
            &mut core, &th, &fp_t, 8, 128, &c_fp8, 10_000_000,
        )
        .expect_err("F_65521 k=8 must be rejected for 2^-128");
        assert!(matches!(err4, ProbabilisticError::UndersizedParameters(_)));

        // 2e. Non-prime modulus p=15 rejected!
        let c_comp = generate_sz_challenges(26, 15, 5, 64);
        let err5 = prove_schwartz_zippel_certified(
            &mut core, &th, &p_expr, &q_expr, 15, 5, 4, 64, 128, &c_comp, 10_000_000,
        )
        .expect_err("composite modulus 15 must be rejected");
        assert!(matches!(err5, ProbabilisticError::UndersizedParameters(_)));

        assert_eq!(core.entries().len(), ledger_before);
    }

    #[test]
    fn negative_3_rejects_uncertified_wasm_checker_returning_one() {
        let mut core = Core::in_memory();
        let th = admit_probability_theories(&mut core).expect("admit_probability_theories");
        let ledger_before = core.entries().len();

        let impostor_wasm =
            emit_uncertified_prob_always_one_wasm().expect("emit always-1 impostor");
        let (raw_verdict, _fuel) =
            run_probabilistic_checker_wasm(&impostor_wasm, &[0u8; 8], 10_000)
                .expect("raw impostor runs");
        assert_eq!(raw_verdict, 1, "impostor Wasm returns 1 raw");

        // Reject uncertified impostor even when claiming soundness theorem hash!
        let req_impostor = ProbabilisticWasmVerdictRequest {
            checker_label: "uncertified_always_one".into(),
            wasm_bytes: impostor_wasm,
            input_bytes: vec![0u8; 8],
            claimed_soundness_thm: Some(th.sz.schwartz_zippel_amplified_sound),
            claimed_target_bound_thm: Some(th.sz.schwartz_zippel_amplified_sound),
            fragment_membership_proved: true,
            parameter_bound_proved: true,
            fuel_limit: 10_000,
        };
        let err1 = verify_probabilistic_wasm_claim_strict(&core, &th, &req_impostor)
            .expect_err("uncertified Wasm checker returning 1 MUST be rejected");
        assert!(matches!(err1, ProbabilisticError::UncertifiedWasmChecker(_)));

        // Also reject even a genuine SZ Wasm returning 1 if missing target bound / fragment proof!
        let (p_expr, q_expr) = build_fresh_sz_target_5var_deg4();
        let sz_wasm = emit_schwartz_zippel_checker_wasm().expect("emit sz");
        let sz_input = encode_sz_input(
            65521,
            5,
            &p_expr.compile_rpn().unwrap(),
            &q_expr.compile_rpn().unwrap(),
            &generate_sz_challenges(31, 65521, 5, 10),
        );
        let req_no_proof = ProbabilisticWasmVerdictRequest {
            checker_label: "sz_without_target_proof".into(),
            wasm_bytes: sz_wasm,
            input_bytes: sz_input,
            claimed_soundness_thm: Some(th.sz.schwartz_zippel_amplified_sound),
            claimed_target_bound_thm: None,
            fragment_membership_proved: false,
            parameter_bound_proved: false,
            fuel_limit: 10_000_000,
        };
        let err2 = verify_probabilistic_wasm_claim_strict(&core, &th, &req_no_proof)
            .expect_err("checker without admitted target proof MUST be rejected");
        assert!(matches!(err2, ProbabilisticError::UncertifiedWasmChecker(_)));

        assert_eq!(core.entries().len(), ledger_before);
    }

    #[test]
    fn negative_4_union_bound_composition_preserves_exact_error_sum() {
        let mut core = Core::in_memory();
        let th = admit_probability_theories(&mut core).expect("admit_probability_theories");

        // 4a. 2^-129 + 2^-129 = 2^-128 <= 2^-128 -> PASSES & admits closed HOL-W theorem!
        let b129 = ErrorBoundSpec::pow2_inv(129);
        let ok_cert = compose_probabilistic_bounds(&mut core, &th, &b129, &b129, 128)
            .expect("2^-129 + 2^-129 <= 2^-128 must succeed");
        let thm = core
            .kernel()
            .get_thm(&ok_cert.thm_hash)
            .expect("admitted union bound theorem");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        println!(
            "union_bound_2neg129_plus_2neg129_thm: {}",
            to_hex(&ok_cert.thm_hash)
        );

        // 4b. 2^-128 + 2^-128 = 2^-127 > 2^-128 -> REJECTED deterministically with ZERO ledger mutation!
        let ledger_before = core.entries().len();
        let b128 = ErrorBoundSpec::pow2_inv(128);
        let err_ub = compose_probabilistic_bounds(&mut core, &th, &b128, &b128, 128)
            .expect_err("2^-128 + 2^-128 must FAIL <= 2^-128");
        assert!(matches!(
            err_ub,
            ProbabilisticError::UnionBoundExceeded {
                target_neg_log2: 128,
                ..
            }
        ));
        assert_eq!(core.entries().len(), ledger_before);

        // 4c. 2^-128 + 2^-128 = 2^-127 <= 2^-127 -> PASSES cleanly!
        let ok_127 = compose_probabilistic_bounds(&mut core, &th, &b128, &b128, 127)
            .expect("2^-128 + 2^-128 <= 2^-127 must succeed");
        assert!(core.kernel().get_thm(&ok_127.thm_hash).unwrap().hyps.is_empty());
    }

    fn median_and_range(mut durs: Vec<Duration>) -> (Duration, Duration, Duration) {
        durs.sort();
        let min = durs[0];
        let max = *durs.last().unwrap();
        let med = durs[durs.len() / 2];
        (med, min, max)
    }

    #[test]
    fn perf_randomized_vs_deterministic_at_2_neg_128() {
        // Pre-admit base theories once (shared across all targets, just like an active archive).
        let mut base_core = Core::in_memory();
        let th = admit_probability_theories(&mut base_core).expect("admit_probability_theories");

        const RUNS: usize = 5;

        // ---- 1. Schwartz-Zippel (p=65521, m=5, d=4, k=10, eps <= 2^-128) vs 5^5 = 3125 grid ----
        let mut sz_rand_times = Vec::with_capacity(RUNS);
        let mut sz_det_times = Vec::with_capacity(RUNS);
        let mut sz_rand_fuel = 0u64;
        let mut sz_det_fuel = 0u64;

        for run in 0..RUNS {
            let (p_expr, q_expr) = build_fresh_sz_target_5var_deg4_seeded(run as u64 + 1);
            let challenges = generate_sz_challenges(0x1000 + run as u64, 65521, 5, 10);
            let t0 = Instant::now();
            let cert = prove_schwartz_zippel_certified(
                &mut base_core,
                &th,
                &p_expr,
                &q_expr,
                65521,
                5,
                4,
                10,
                128,
                &challenges,
                10_000_000,
            )
            .expect("SZ certified");
            sz_rand_times.push(t0.elapsed());
            sz_rand_fuel = cert.fuel_used;

            let mut det_core = Core::in_memory();
            let t1 = Instant::now();
            let det = prove_sz_deterministic_grid_baseline(
                &mut det_core,
                &p_expr,
                &q_expr,
                65521,
                5,
                4,
                100_000_000,
            )
            .expect("SZ deterministic grid");
            sz_det_times.push(t1.elapsed());
            sz_det_fuel = det.fuel_used;
        }

        let (sz_r_med, sz_r_min, sz_r_max) = median_and_range(sz_rand_times);
        let (sz_d_med, sz_d_min, sz_d_max) = median_and_range(sz_det_times);
        let sz_fuel_speedup = sz_det_fuel as f64 / sz_rand_fuel as f64;
        let sz_time_speedup = sz_d_med.as_secs_f64() / sz_r_med.as_secs_f64();

        // ---- 2. Freivalds (p=65521, n=192, k=9, eps <= 2^-128) vs O(n^3) matmul ----
        let mut fv_rand_times = Vec::with_capacity(RUNS);
        let mut fv_det_times = Vec::with_capacity(RUNS);
        let mut fv_rand_fuel = 0u64;
        let mut fv_det_fuel = 0u64;

        for run in 0..RUNS {
            let fv_target = build_fresh_freivalds_prime_target_seeded(65521, 192, run as u64 + 1);
            let challenges = generate_freivalds_challenges(0x2000 + run as u64, 65521, 192, 9);
            let t0 = Instant::now();
            let cert = prove_freivalds_certified(
                &mut base_core,
                &th,
                &fv_target,
                9,
                128,
                &challenges,
                100_000_000,
            )
            .expect("Freivalds certified");
            fv_rand_times.push(t0.elapsed());
            fv_rand_fuel = cert.fuel_used;

            let mut det_core = Core::in_memory();
            let t1 = Instant::now();
            let det = prove_freivalds_deterministic_matmul_baseline(
                &mut det_core,
                &fv_target,
                500_000_000,
            )
            .expect("Freivalds deterministic matmul");
            fv_det_times.push(t1.elapsed());
            fv_det_fuel = det.fuel_used;
        }

        let (fv_r_med, fv_r_min, fv_r_max) = median_and_range(fv_rand_times);
        let (fv_d_med, fv_d_min, fv_d_max) = median_and_range(fv_det_times);
        let fv_fuel_speedup = fv_det_fuel as f64 / fv_rand_fuel as f64;
        let fv_time_speedup = fv_d_med.as_secs_f64() / fv_r_med.as_secs_f64();

        println!("=== PR-35 PERF COMPARISON (eps <= 2^-128, {RUNS} runs) ===");
        println!(
            "Schwartz-Zippel (p=65521, m=5, d=4, k=10 vs 5^5=3125 grid):\n  \
             rand_gen_check: median={:.3}ms (range {:.3}..{:.3}ms), fuel={}\n  \
             det_grid:       median={:.3}ms (range {:.3}..{:.3}ms), fuel={}\n  \
             speedup:        time={:.2}x, fuel={:.2}x",
            sz_r_med.as_secs_f64() * 1e3,
            sz_r_min.as_secs_f64() * 1e3,
            sz_r_max.as_secs_f64() * 1e3,
            sz_rand_fuel,
            sz_d_med.as_secs_f64() * 1e3,
            sz_d_min.as_secs_f64() * 1e3,
            sz_d_max.as_secs_f64() * 1e3,
            sz_det_fuel,
            sz_time_speedup,
            sz_fuel_speedup,
        );
        println!(
            "Freivalds (p=65521, n=192, k=9 vs O(n^3) matmul):\n  \
             rand_gen_check: median={:.3}ms (range {:.3}..{:.3}ms), fuel={}\n  \
             det_matmul:     median={:.3}ms (range {:.3}..{:.3}ms), fuel={}\n  \
             speedup:        time={:.2}x, fuel={:.2}x",
            fv_r_med.as_secs_f64() * 1e3,
            fv_r_min.as_secs_f64() * 1e3,
            fv_r_max.as_secs_f64() * 1e3,
            fv_rand_fuel,
            fv_d_med.as_secs_f64() * 1e3,
            fv_d_min.as_secs_f64() * 1e3,
            fv_d_max.as_secs_f64() * 1e3,
            fv_det_fuel,
            fv_time_speedup,
            fv_fuel_speedup,
        );

        assert!(
            sz_fuel_speedup >= 5.0,
            "SZ fuel speedup {sz_fuel_speedup:.2}x < 5x"
        );
        assert!(
            sz_time_speedup >= 5.0,
            "SZ time speedup {sz_time_speedup:.2}x < 5x"
        );
        assert!(
            fv_fuel_speedup >= 5.0,
            "Freivalds fuel speedup {fv_fuel_speedup:.2}x < 5x"
        );
        assert!(
            fv_time_speedup >= 5.0,
            "Freivalds time speedup {fv_time_speedup:.2}x < 5x"
        );
    }
}
