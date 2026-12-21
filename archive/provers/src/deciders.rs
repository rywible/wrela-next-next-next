//! Certified fragment decision-procedure consumers, untrusted Artifact-1 deciders,
//! compositional HOL-W membership provers, brute-force enumeration baselines,
//! and strict two-artifact / negative-control guards (PR-29).
//!
//! # Strict Two-Artifact Separation
//!
//! For every decision procedure `C` over mathematical fragment `F`:
//! - **Artifact 1 (untrusted):** fast Rust evaluator / canonical normalizer and
//!   narrow DetWasm checker (`wasm_checkers`) that checks probe agreement on the
//!   discovered minimal separating basis. Grants **zero** logical authority alone.
//! - **Artifact 2 (`Core`-admitted HOL-W soundness theorem):** closed theorem
//!   `∀ p q. IN_FRAGMENT_F(p) ∧ IN_FRAGMENT_F(q) ∧ CHECK_COND_C(p, q) ==> EQUIV_F(p, q)`
//!   proved in `archive/theories/src/deciders.rs`.
//!
//! Every consumer in this module:
//! 1. Verifies the Artifact-2 soundness theorem is admitted in `Core` with zero
//!    open hypotheses, allowed foundational axioms only, and exact canonical hash;
//! 2. Discharges genuine HOL-W fragment membership proofs `⊢ IN_FRAGMENT_F(p)` and
//!    `⊢ IN_FRAGMENT_F(q)` for the concrete target expressions `p, q`;
//! 3. Discharges `⊢ CHECK_COND_C(p, q)` on the certified minimal separating basis;
//! 4. Instantiates the admitted soundness theorem via `RefThm` + `MP` to derive
//!    the target equivalence `⊢ EQUIV_F(p, q)` in a single self-contained `.holb`
//!    proof whose conclusion hash is bit-identical to brute-force enumeration.

#[path = "../../checkers/decider_wasm_emitters.rs"]
pub mod wasm_checkers;

use std::fmt;

use archive_theories::deciders::{
    apply_z32_cases, eval_z32_binop_lit, expected_mask_xor_bv8_sound_hash,
    expected_quad_poly_mod32_sound_hash, expected_xor_affine_bv8_sound_hash,
    extract_in_z32_lit_step, mk_bool_lit, mk_bv8_from_bits, mk_bv8_lit, mk_c1, mk_c2,
    mk_fragment_soundness_concl, mk_in_z32_packed_concl, mk_wasm_step_u32,
    mk_z32_binop_unfold_schema, mk_z32_cases_schema, register_decider_sigs, ty_bit2, ty_bit4,
    ty_bit8, Bv8DeciderHashes, DeciderTheoryHashes, QuadZ32DeciderHashes, BV8_BASIS_CONSTS,
    BV8_BASIS_VALUES, C_AGREES_012_Z32, C_AGREES_EXTREMAL_BV8, C_AGREES_XOR_BASIS_BV8,
    C_BV8_ALL_ONES, C_BV8_AND, C_BV8_EQ_CONST, C_BV8_ROTL1, C_BV8_SHL1, C_BV8_SHR1,
    C_BV8_SWAP_NIBBLES, C_BV8_XOR, C_BV8_ZERO, C_BXOR, C_EQUIV_BV8, C_EQUIV_Z32, C_IN_LIN_Z32,
    C_IN_MASK_XOR_BV8, C_IN_QUAD_Z32, C_IN_XOR_AFFINE_BV8, C_IN_Z32, C_QUAD_EVAL_Z32, C_Z32_ADD,
    C_Z32_MUL, C_Z32_SUB, QUAD_Z32_PROBES,
};
use archive_theories::logic::{
    mk_app_many, mk_c_forall, mk_lam, mk_pair, LogicHashes, Step, TheoryArena, TheoryProof, C_PAIR,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, HolError, TermId, TermKind};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{to_hex, Hash};
use holw_sdk::detwasm::{Val, VmOutcome};
use holw_core::wasm_axioms::SymbolicAluOp;
use holw_sdk::{mk_c_and, mk_c_imp, C_AND};

pub use wasm_checkers::{
    emit_mask_xor_bv8_checker_wasm, emit_quad_poly_mod32_checker_wasm,
    emit_uncertified_always_one_checker_wasm, emit_xor_affine_bv8_basis_checker_wasm,
    pack_bv8_mask_bias_pair, pack_quad_z32_pair, run_fragment_checker_wasm,
};

// ============================================================================
// Core Types & Explicit Rejection Errors
// ============================================================================

/// The three genuinely distinct certified mathematical fragments in PR-29.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FragmentKind {
    /// Fragment 1: 8-bit GF(2) XOR-affine maps `f(x) = A x ^ c` over `Bit8 = Bool^8`
    /// (domain size 256, minimal 9-probe basis `{0, 1, 2, 4, 8, 16, 32, 64, 128}`).
    XorAffineBv8,
    /// Fragment 2: Degree-<=2 polynomials over `Z/32Z` on `CONST_WASM_STEP`
    /// (domain size 32, minimal 3-probe Newton separating set `{0, 1, 2}`).
    QuadPolyMod32,
    /// Fragment 3: 8-bit masked-AND-XOR maps `f(x) = (x & m) ^ c` over `Bit8`
    /// (domain size 256, minimal 2-probe extremal separating set `{0x00, 0xFF}`).
    MaskXorBv8,
}

impl FragmentKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::XorAffineBv8 => "xor_affine_bv8",
            Self::QuadPolyMod32 => "quad_poly_mod32",
            Self::MaskXorBv8 => "mask_xor_bv8",
        }
    }

    pub const fn domain_size(self) -> usize {
        match self {
            Self::XorAffineBv8 | Self::MaskXorBv8 => 256,
            Self::QuadPolyMod32 => 32,
        }
    }

    pub fn required_probes(self) -> Vec<u32> {
        match self {
            Self::XorAffineBv8 => BV8_BASIS_VALUES.iter().map(|&v| u32::from(v)).collect(),
            Self::QuadPolyMod32 => QUAD_Z32_PROBES.to_vec(),
            Self::MaskXorBv8 => vec![0, 255],
        }
    }

    pub fn expected_soundness_hash(self) -> Result<Hash, HolError> {
        match self {
            Self::XorAffineBv8 => expected_xor_affine_bv8_sound_hash(),
            Self::QuadPolyMod32 => expected_quad_poly_mod32_sound_hash(),
            Self::MaskXorBv8 => expected_mask_xor_bv8_sound_hash(),
        }
    }
}

/// Strict two-artifact bundle representing a certified decision procedure over fragment `F`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertifiedDecisionProcedure {
    pub fragment: FragmentKind,
    pub procedure_name: String,
    /// Artifact 1: discovered minimal separating probe set.
    pub separating_probes: Vec<u32>,
    /// Artifact 1: untrusted narrow DetWasm executable checker bytes.
    pub checker_wasm: Vec<u8>,
    /// Artifact 2: `Core`-admitted closed HOL-W soundness theorem hash.
    pub soundness_thm_hash: Hash,
    /// Optional companion canonical normal-form theorem hash admitted in `Core`.
    pub canonical_normalizer_thm_hash: Option<Hash>,
}

/// Closed `.holb` proof artifact proving `⊢ EQUIV_F p q` (either via a certified
/// decision procedure or via the brute-force enumeration baseline).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeciderProofArtifact {
    pub fragment: FragmentKind,
    pub strategy: &'static str,
    pub expected_thm_hash: Hash,
    pub holb: Vec<u8>,
    pub proof_op_count: usize,
    pub probes_evaluated: usize,
    pub cited_soundness_thm: Option<Hash>,
}

/// Explicit rejection errors enforced across membership proving, separating-set
/// validation, and untrusted Wasm checker consumption.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeciderError {
    OutOfFragment {
        fragment: FragmentKind,
        side: &'static str,
        reason: String,
    },
    UndersizedSeparatingSet {
        fragment: FragmentKind,
        provided: Vec<u32>,
        required: Vec<u32>,
        reason: String,
    },
    UncertifiedWasmChecker {
        checker_id: String,
        observed_outcome: String,
        reason: String,
    },
    MissingSoundnessTheorem {
        fragment: FragmentKind,
        expected_hash: Hash,
    },
    SoundnessTheoremMismatch {
        fragment: FragmentKind,
        expected_hash: Hash,
        actual_hash: Hash,
    },
    MissingMembershipProof {
        fragment: FragmentKind,
        side: &'static str,
    },
    NotEquivalent {
        fragment: FragmentKind,
        counterexample_input: u32,
        lhs_val: u32,
        rhs_val: u32,
    },
    HolError(String),
    CoreError(String),
}

impl fmt::Display for DeciderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutOfFragment {
                fragment,
                side,
                reason,
            } => write!(
                f,
                "out-of-fragment expression rejected for `{}` ({side}): {reason}",
                fragment.as_str()
            ),
            Self::UndersizedSeparatingSet {
                fragment,
                provided,
                required,
                reason,
            } => write!(
                f,
                "undersized/incomplete separating set for `{}` (provided {:?}, required {:?}): {reason}",
                fragment.as_str(),
                provided,
                required
            ),
            Self::UncertifiedWasmChecker {
                checker_id,
                observed_outcome,
                reason,
            } => write!(
                f,
                "uncertified Wasm checker `{checker_id}` (returned {observed_outcome}) rejected: {reason}",
            ),
            Self::MissingSoundnessTheorem {
                fragment,
                expected_hash,
            } => write!(
                f,
                "missing Core-admitted soundness theorem for `{}` (expected {})",
                fragment.as_str(),
                to_hex(expected_hash)
            ),
            Self::SoundnessTheoremMismatch {
                fragment,
                expected_hash,
                actual_hash,
            } => write!(
                f,
                "soundness theorem hash mismatch for `{}`: expected {}, got {}",
                fragment.as_str(),
                to_hex(expected_hash),
                to_hex(actual_hash)
            ),
            Self::MissingMembershipProof { fragment, side } => write!(
                f,
                "missing checked {side} HOL-W fragment membership proof for `{}`",
                fragment.as_str()
            ),
            Self::NotEquivalent {
                fragment,
                counterexample_input,
                lhs_val,
                rhs_val,
            } => write!(
                f,
                "target pair not equivalent in `{}` at x={counterexample_input}: lhs={lhs_val} != rhs={rhs_val}",
                fragment.as_str()
            ),
            Self::HolError(msg) => write!(f, "HOL error: {msg}"),
            Self::CoreError(msg) => write!(f, "Core error: {msg}"),
        }
    }
}

impl std::error::Error for DeciderError {}

// ============================================================================
// Typed Fragment Expression ASTs (With Impostor Support for Negative Controls)
// ============================================================================

/// 8-bit bit-vector expression AST over `Bit8 = Bool^8`.
///
/// Supports all Fragment 1 (`xor_affine_bv8`) and Fragment 3 (`mask_xor_bv8`)
/// constructors plus the explicit out-of-fragment impostor `EqConst(k)` (`x == k`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Bv8Expr {
    Var,
    Const(u8),
    Xor(Box<Bv8Expr>, Box<Bv8Expr>),
    AndMask(Box<Bv8Expr>, u8),
    Shl1(Box<Bv8Expr>),
    Shr1(Box<Bv8Expr>),
    Rotl1(Box<Bv8Expr>),
    SwapNibbles(Box<Bv8Expr>),
    /// Out-of-fragment non-affine indicator `x == k` (returns `1` at `x == k`, `0` else).
    EqConst(u8),
}

impl Bv8Expr {
    pub fn var() -> Self {
        Self::Var
    }
    pub fn constant(v: u8) -> Self {
        Self::Const(v)
    }
    pub fn xor(a: Self, b: Self) -> Self {
        Self::Xor(Box::new(a), Box::new(b))
    }
    pub fn and_mask(a: Self, m: u8) -> Self {
        Self::AndMask(Box::new(a), m)
    }
    pub fn shl1(a: Self) -> Self {
        Self::Shl1(Box::new(a))
    }
    pub fn shr1(a: Self) -> Self {
        Self::Shr1(Box::new(a))
    }
    pub fn rotl1(a: Self) -> Self {
        Self::Rotl1(Box::new(a))
    }
    pub fn swap_nibbles(a: Self) -> Self {
        Self::SwapNibbles(Box::new(a))
    }
    pub fn eq_const(k: u8) -> Self {
        Self::EqConst(k)
    }

    pub fn eval(&self, x: u8) -> u8 {
        match self {
            Self::Var => x,
            Self::Const(c) => *c,
            Self::Xor(a, b) => a.eval(x) ^ b.eval(x),
            Self::AndMask(a, m) => a.eval(x) & *m,
            Self::Shl1(a) => a.eval(x).wrapping_shl(1),
            Self::Shr1(a) => a.eval(x) >> 1,
            Self::Rotl1(a) => a.eval(x).rotate_left(1),
            Self::SwapNibbles(a) => a.eval(x).rotate_left(4),
            Self::EqConst(k) => u8::from(x == *k),
        }
    }

    pub fn check_xor_affine(&self) -> Result<(), String> {
        match self {
            Self::Var | Self::Const(_) => Ok(()),
            Self::Xor(a, b) => {
                a.check_xor_affine()?;
                b.check_xor_affine()
            }
            Self::AndMask(a, _)
            | Self::Shl1(a)
            | Self::Shr1(a)
            | Self::Rotl1(a)
            | Self::SwapNibbles(a) => a.check_xor_affine(),
            Self::EqConst(k) => Err(format!(
                "indicator predicate `x == {k}` is nonlinear over GF(2)^8 and outside `xor_affine_bv8`"
            )),
        }
    }

    pub fn check_mask_xor(&self) -> Result<(), String> {
        match self {
            Self::Var | Self::Const(_) => Ok(()),
            Self::AndMask(a, _) => a.check_mask_xor(),
            Self::Xor(a, b) => match b.as_ref() {
                Self::Const(_) => a.check_mask_xor(),
                _ => Err("`mask_xor_bv8` permits XOR only with a constant right-hand operand".to_owned()),
            },
            Self::Shl1(_) | Self::Shr1(_) | Self::Rotl1(_) | Self::SwapNibbles(_) => {
                Err("bit shifts/permutations mix bit positions outside `mask_xor_bv8`".to_owned())
            }
            Self::EqConst(k) => Err(format!(
                "indicator predicate `x == {k}` is outside `mask_xor_bv8`"
            )),
        }
    }

    pub fn to_hol_body(&self, a: &mut HolArena, vx: TermId) -> TermId {
        match self {
            Self::Var => vx,
            Self::Const(c) => mk_bv8_lit(a, *c),
            Self::Xor(l, r) => {
                let tl = l.to_hol_body(a, vx);
                let tr = r.to_hol_body(a, vx);
                mk_c2(a, C_BV8_XOR, tl, tr)
            }
            Self::AndMask(e, m) => {
                let te = e.to_hol_body(a, vx);
                let tm = mk_bv8_lit(a, *m);
                mk_c2(a, C_BV8_AND, te, tm)
            }
            Self::Shl1(e) => {
                let te = e.to_hol_body(a, vx);
                mk_c1(a, C_BV8_SHL1, te)
            }
            Self::Shr1(e) => {
                let te = e.to_hol_body(a, vx);
                mk_c1(a, C_BV8_SHR1, te)
            }
            Self::Rotl1(e) => {
                let te = e.to_hol_body(a, vx);
                mk_c1(a, C_BV8_ROTL1, te)
            }
            Self::SwapNibbles(e) => {
                let te = e.to_hol_body(a, vx);
                mk_c1(a, C_BV8_SWAP_NIBBLES, te)
            }
            Self::EqConst(k) => {
                let tk = mk_bv8_lit(a, *k);
                mk_c2(a, C_BV8_EQ_CONST, tk, vx)
            }
        }
    }

    pub fn to_hol_lambda(&self, a: &mut HolArena) -> TermId {
        let t8 = ty_bit8(a);
        let vx = a.mk_fvar(0, t8);
        let body = self.to_hol_body(a, vx);
        mk_lam(a, 0, t8, body)
    }
}

/// Canonical `(A, c)` GF(2)^8 affine matrix-vector representation computed by Artifact 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct XorAffineCanonForm {
    pub bias: u8,
    pub cols: [u8; 8],
}

/// Canonical `(mask, bias)` normal form for `mask_xor_bv8` computed by Artifact 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MaskXorCanonForm {
    pub mask: u8,
    pub bias: u8,
}

/// Degree-<=2 polynomial expression AST over `Z/32Z` on `CONST_WASM_STEP`.
///
/// Supports constants (`< 32`), `Var`, `Add`, `Sub`, `Mul`, canonical `QuadCanon`,
/// and the explicit out-of-fragment impostor `EqConst(k)` (`WASM_STEP(I32Eq, x, k)`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum QuadZ32Expr {
    Var,
    Const(u32),
    Add(Box<QuadZ32Expr>, Box<QuadZ32Expr>),
    Sub(Box<QuadZ32Expr>, Box<QuadZ32Expr>),
    Mul(Box<QuadZ32Expr>, Box<QuadZ32Expr>),
    QuadCanon { c0: u32, c1: u32, c2: u32 },
    /// Out-of-fragment indicator `x == k` (`WASM_STEP(I32Eq, x, k)`).
    EqConst(u32),
}

impl QuadZ32Expr {
    pub fn var() -> Self {
        Self::Var
    }
    pub fn constant(c: u32) -> Self {
        Self::Const(c)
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
    pub fn quad_canon(c0: u32, c1: u32, c2: u32) -> Self {
        Self::QuadCanon { c0, c1, c2 }
    }
    pub fn eq_const(k: u32) -> Self {
        Self::EqConst(k)
    }

    pub fn eval(&self, x: u32) -> u32 {
        let x = x & 31;
        match self {
            Self::Var => x,
            Self::Const(c) => *c,
            Self::Add(a, b) => a.eval(x).wrapping_add(b.eval(x)) & 31,
            Self::Sub(a, b) => a.eval(x).wrapping_sub(b.eval(x)) & 31,
            Self::Mul(a, b) => a.eval(x).wrapping_mul(b.eval(x)) & 31,
            Self::QuadCanon { c0, c1, c2 } => {
                let lin = c0.wrapping_add(c1.wrapping_mul(x) & 31) & 31;
                let xx = x.wrapping_mul(x) & 31;
                lin.wrapping_add(c2.wrapping_mul(xx) & 31) & 31
            }
            Self::EqConst(k) => u32::from(x == *k),
        }
    }

    /// Syntactically classifies polynomial degree (`0`, `1`, `2`) or rejects out-of-fragment ASTs.
    pub fn classify_degree(&self) -> Result<u8, String> {
        match self {
            Self::Var => Ok(1),
            Self::Const(c) => {
                if *c < 32 {
                    Ok(0)
                } else {
                    Err(format!("constant {c} is outside Z/32Z (0..32)"))
                }
            }
            Self::Add(a, b) | Self::Sub(a, b) => Ok(a.classify_degree()?.max(b.classify_degree()?)),
            Self::Mul(a, b) => {
                let da = a.classify_degree()?;
                let db = b.classify_degree()?;
                if da + db > 2 {
                    return Err(format!(
                        "polynomial product has degree {} > 2 (outside `quad_poly_mod32`)",
                        da + db
                    ));
                }
                if da == 2 && db == 0 {
                    return Err(
                        "scalar scaling of a degree-2 term must place the constant on the left"
                            .to_owned(),
                    );
                }
                Ok(da + db)
            }
            Self::QuadCanon { c0, c1, c2 } => {
                if *c0 < 32 && *c1 < 32 && *c2 < 32 {
                    Ok(2)
                } else {
                    Err(format!(
                        "QuadCanon coefficients ({c0}, {c1}, {c2}) must lie in 0..32"
                    ))
                }
            }
            Self::EqConst(k) => Err(format!(
                "comparison indicator `x == {k}` is not a degree-<=2 polynomial over Z/32Z"
            )),
        }
    }

    pub fn to_hol_body(&self, a: &mut HolArena, vx: TermId) -> TermId {
        match self {
            Self::Var => vx,
            Self::Const(c) => a.intern_term(TermKind::U32Lit(*c)),
            Self::Add(l, r) => {
                let tl = l.to_hol_body(a, vx);
                let tr = r.to_hol_body(a, vx);
                mk_c2(a, C_Z32_ADD, tl, tr)
            }
            Self::Sub(l, r) => {
                let tl = l.to_hol_body(a, vx);
                let tr = r.to_hol_body(a, vx);
                mk_c2(a, C_Z32_SUB, tl, tr)
            }
            Self::Mul(l, r) => {
                let tl = l.to_hol_body(a, vx);
                let tr = r.to_hol_body(a, vx);
                mk_c2(a, C_Z32_MUL, tl, tr)
            }
            Self::QuadCanon { c0, c1, c2 } => {
                let qe = a.mk_const0(C_QUAD_EVAL_Z32);
                let t0 = a.intern_term(TermKind::U32Lit(*c0));
                let t1 = a.intern_term(TermKind::U32Lit(*c1));
                let t2 = a.intern_term(TermKind::U32Lit(*c2));
                mk_app_many(a, qe, &[t0, t1, t2, vx])
            }
            Self::EqConst(k) => {
                let tk = a.intern_term(TermKind::U32Lit(*k));
                mk_wasm_step_u32(a, SymbolicAluOp::I32Eq, vx, tk)
            }
        }
    }

    pub fn to_hol_lambda(&self, a: &mut HolArena) -> TermId {
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let body = self.to_hol_body(a, vx);
        mk_lam(a, 0, u, body)
    }
}

/// Canonical Newton-difference triple `(y0, y1, y2)` & `(d1, d2)` for `quad_poly_mod32`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuadZ32CanonForm {
    pub y0: u32,
    pub y1: u32,
    pub y2: u32,
    pub delta1: u32,
    pub delta2: u32,
}

// ============================================================================
// Artifact 1: Untrusted Fast Deciders & Canonical Normalizers
// ============================================================================

/// Untrusted Artifact-1 decider for Fragment 1 (`xor_affine_bv8`).
///
/// Computes canonical `(bias, cols[0..8])` on ONLY the 9 basis probes
/// `{0, 1, 2, 4, 8, 16, 32, 64, 128}` and checks normal-form equality.
pub fn decide_xor_affine_bv8_untrusted(
    p: &Bv8Expr,
    q: &Bv8Expr,
) -> Result<XorAffineCanonForm, DeciderError> {
    p.check_xor_affine().map_err(|reason| DeciderError::OutOfFragment {
        fragment: FragmentKind::XorAffineBv8,
        side: "lhs",
        reason,
    })?;
    q.check_xor_affine().map_err(|reason| DeciderError::OutOfFragment {
        fragment: FragmentKind::XorAffineBv8,
        side: "rhs",
        reason,
    })?;
    let p0 = p.eval(0);
    let q0 = q.eval(0);
    if p0 != q0 {
        return Err(DeciderError::NotEquivalent {
            fragment: FragmentKind::XorAffineBv8,
            counterexample_input: 0,
            lhs_val: u32::from(p0),
            rhs_val: u32::from(q0),
        });
    }
    let mut cols = [0u8; 8];
    for (i, &probe) in BV8_BASIS_VALUES[1..].iter().enumerate() {
        let pv = p.eval(probe);
        let qv = q.eval(probe);
        if pv != qv {
            return Err(DeciderError::NotEquivalent {
                fragment: FragmentKind::XorAffineBv8,
                counterexample_input: u32::from(probe),
                lhs_val: u32::from(pv),
                rhs_val: u32::from(qv),
            });
        }
        cols[i] = pv ^ p0;
    }
    Ok(XorAffineCanonForm { bias: p0, cols })
}

/// Untrusted Artifact-1 decider for Fragment 2 (`quad_poly_mod32`).
///
/// Computes canonical Newton values `(y0, y1, y2)` on ONLY `{0, 1, 2}` and
/// checks equivalence mod 32.
pub fn decide_quad_poly_mod32_untrusted(
    p: &QuadZ32Expr,
    q: &QuadZ32Expr,
) -> Result<QuadZ32CanonForm, DeciderError> {
    p.classify_degree().map_err(|reason| DeciderError::OutOfFragment {
        fragment: FragmentKind::QuadPolyMod32,
        side: "lhs",
        reason,
    })?;
    q.classify_degree().map_err(|reason| DeciderError::OutOfFragment {
        fragment: FragmentKind::QuadPolyMod32,
        side: "rhs",
        reason,
    })?;
    let mut ys = [0u32; 3];
    for (idx, &x) in QUAD_Z32_PROBES.iter().enumerate() {
        let pv = p.eval(x);
        let qv = q.eval(x);
        if pv != qv {
            return Err(DeciderError::NotEquivalent {
                fragment: FragmentKind::QuadPolyMod32,
                counterexample_input: x,
                lhs_val: pv,
                rhs_val: qv,
            });
        }
        ys[idx] = pv;
    }
    let delta1 = ys[1].wrapping_sub(ys[0]) & 31;
    let delta2 = ys[2]
        .wrapping_sub(ys[1])
        .wrapping_sub(delta1)
        & 31;
    Ok(QuadZ32CanonForm {
        y0: ys[0],
        y1: ys[1],
        y2: ys[2],
        delta1,
        delta2,
    })
}

/// Untrusted Artifact-1 decider for Fragment 3 (`mask_xor_bv8`).
///
/// Evaluates ONLY the 2 extremal probes `{0x00, 0xFF}` to recover canonical `(mask, bias)`.
pub fn decide_mask_xor_bv8_untrusted(
    p: &Bv8Expr,
    q: &Bv8Expr,
) -> Result<MaskXorCanonForm, DeciderError> {
    p.check_mask_xor().map_err(|reason| DeciderError::OutOfFragment {
        fragment: FragmentKind::MaskXorBv8,
        side: "lhs",
        reason,
    })?;
    q.check_mask_xor().map_err(|reason| DeciderError::OutOfFragment {
        fragment: FragmentKind::MaskXorBv8,
        side: "rhs",
        reason,
    })?;
    let p0 = p.eval(0);
    let q0 = q.eval(0);
    if p0 != q0 {
        return Err(DeciderError::NotEquivalent {
            fragment: FragmentKind::MaskXorBv8,
            counterexample_input: 0,
            lhs_val: u32::from(p0),
            rhs_val: u32::from(q0),
        });
    }
    let p255 = p.eval(255);
    let q255 = q.eval(255);
    if p255 != q255 {
        return Err(DeciderError::NotEquivalent {
            fragment: FragmentKind::MaskXorBv8,
            counterexample_input: 255,
            lhs_val: u32::from(p255),
            rhs_val: u32::from(q255),
        });
    }
    Ok(MaskXorCanonForm {
        mask: p255 ^ p0,
        bias: p0,
    })
}

// ============================================================================
// Strict Artifact-2 Soundness Verification & Negative Control 3 Guard
// ============================================================================

/// Validates that a `CertifiedDecisionProcedure` carries:
/// 1. The complete required separating probe set (rejecting any undersized set!),
/// 2. A `Core`-admitted closed soundness theorem with zero open hypotheses,
///    only `ALLOWED_FOUNDATIONAL_AXIOMS`, and exact canonical conclusion hash!
pub fn verify_certified_procedure_in_core(
    core: &Core,
    proc: &CertifiedDecisionProcedure,
) -> Result<(), DeciderError> {
    let required = proc.fragment.required_probes();
    let mut provided_sorted = proc.separating_probes.clone();
    provided_sorted.sort_unstable();
    provided_sorted.dedup();
    if provided_sorted != required {
        return Err(DeciderError::UndersizedSeparatingSet {
            fragment: proc.fragment,
            provided: proc.separating_probes.clone(),
            required,
            reason: "separating probe set does not match the certified minimal basis required by the HOL-W soundness theorem".to_owned(),
        });
    }

    let expected = proc
        .fragment
        .expected_soundness_hash()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    if proc.soundness_thm_hash != expected {
        return Err(DeciderError::SoundnessTheoremMismatch {
            fragment: proc.fragment,
            expected_hash: expected,
            actual_hash: proc.soundness_thm_hash,
        });
    }
    let Some(thm) = core.kernel().get_thm(&proc.soundness_thm_hash) else {
        return Err(DeciderError::MissingSoundnessTheorem {
            fragment: proc.fragment,
            expected_hash: expected,
        });
    };
    if !thm.hyps.is_empty() {
        return Err(DeciderError::CoreError(
            "soundness theorem has open hypotheses".to_owned(),
        ));
    }
    if (thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return Err(DeciderError::CoreError(format!(
            "soundness theorem uses forbidden axiom bits 0x{:x}",
            thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS
        )));
    }
    if !core
        .entries_by_thm(&proc.soundness_thm_hash)
        .into_iter()
        .any(|e| e.relationship == Relationship::Theorem)
    {
        return Err(DeciderError::MissingSoundnessTheorem {
            fragment: proc.fragment,
            expected_hash: expected,
        });
    }
    Ok(())
}

/// Request attempting to consume an executable DetWasm checker verdict in `Core`.
///
/// Strict two-artifact gate (Negative Control 3):
/// Even when the DetWasm checker executes cleanly and returns
/// `VmOutcome::Ok(Some(Val::I32(1)))`, this gate REJECTS with explicit error and
/// zero ledger mutation unless:
/// 1. `soundness_thm_hash` is present AND admitted in `Core` matching the fragment's
///    exact expected HOL-W soundness theorem, AND
/// 2. BOTH `lhs_membership_thm` and `rhs_membership_thm` are present AND admitted in `Core`
///    as closed, axiom-clean HOL-W fragment membership theorems.
#[derive(Debug, Clone)]
pub struct WasmCheckerVerdictRequest {
    pub checker_id: String,
    pub fragment: FragmentKind,
    pub wasm_bytes: Vec<u8>,
    pub packed_input: u32,
    pub fuel: u64,
    pub soundness_thm_hash: Option<Hash>,
    pub lhs_membership_thm: Option<Hash>,
    pub rhs_membership_thm: Option<Hash>,
}

/// Evaluates an executable DetWasm checker and enforces strict two-artifact certification.
///
/// Never admits anything into `Core` on its own; returns `Ok((outcome, fuel_used))`
/// ONLY when the Wasm checker returned `1` AND all three `Core`-admitted HOL-W
/// theorems (soundness + lhs membership + rhs membership) are cryptographically verified.
pub fn verify_wasm_checker_claim_strict(
    core: &Core,
    req: &WasmCheckerVerdictRequest,
) -> Result<(VmOutcome, u64), DeciderError> {
    let (outcome, fuel_used) = run_fragment_checker_wasm(&req.wasm_bytes, req.packed_input, req.fuel)
        .map_err(|e| DeciderError::UncertifiedWasmChecker {
            checker_id: req.checker_id.clone(),
            observed_outcome: format!("ParseError({e:?})"),
            reason: "invalid DetWasm checker bytes".to_owned(),
        })?;

    let observed_str = format!("{outcome:?}");
    if outcome != VmOutcome::Ok(Some(Val::I32(1))) {
        return Err(DeciderError::UncertifiedWasmChecker {
            checker_id: req.checker_id.clone(),
            observed_outcome: observed_str,
            reason: "DetWasm checker did not return Ok(Some(I32(1)))".to_owned(),
        });
    }

    let expected_sound = req
        .fragment
        .expected_soundness_hash()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let Some(sound_hash) = req.soundness_thm_hash else {
        return Err(DeciderError::UncertifiedWasmChecker {
            checker_id: req.checker_id.clone(),
            observed_outcome: observed_str,
            reason: "DetWasm checker returned 1 without a Core-admitted HOL-W soundness theorem; untrusted Wasm verdicts carry zero logical authority".to_owned(),
        });
    };
    if sound_hash != expected_sound || core.kernel().get_thm(&sound_hash).is_none() {
        return Err(DeciderError::UncertifiedWasmChecker {
            checker_id: req.checker_id.clone(),
            observed_outcome: observed_str,
            reason: "supplied soundness_thm_hash is not admitted in Core or does not match the declared fragment soundness theorem".to_owned(),
        });
    }
    let Some(lhs_mem) = req.lhs_membership_thm else {
        return Err(DeciderError::MissingMembershipProof {
            fragment: req.fragment,
            side: "lhs",
        });
    };
    if core
        .kernel()
        .get_thm(&lhs_mem)
        .is_none_or(|t| !t.hyps.is_empty() || (t.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0)
    {
        return Err(DeciderError::MissingMembershipProof {
            fragment: req.fragment,
            side: "lhs",
        });
    }
    let Some(rhs_mem) = req.rhs_membership_thm else {
        return Err(DeciderError::MissingMembershipProof {
            fragment: req.fragment,
            side: "rhs",
        });
    };
    if core
        .kernel()
        .get_thm(&rhs_mem)
        .is_none_or(|t| !t.hyps.is_empty() || (t.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0)
    {
        return Err(DeciderError::MissingMembershipProof {
            fragment: req.fragment,
            side: "rhs",
        });
    }

    Ok((outcome, fuel_used))
}

// ============================================================================
// Expected Equivalence Conclusion Hash Helpers
// ============================================================================

/// Computes the exact expected canonical conclusion hash for `⊢ C_EQUIV_BV8 p q`.
pub fn expected_bv8_equiv_thm_hash(p: &Bv8Expr, q: &Bv8Expr) -> Result<Hash, HolError> {
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let pl = p.to_hol_lambda(&mut a);
    let ql = q.to_hol_lambda(&mut a);
    let concl = mk_c2(&mut a, C_EQUIV_BV8, pl, ql);
    hash_thm_concl(&a, concl)
}

/// Computes the exact expected canonical conclusion hash for `⊢ C_EQUIV_Z32 p q`.
pub fn expected_quad_z32_equiv_thm_hash(
    p: &QuadZ32Expr,
    q: &QuadZ32Expr,
) -> Result<Hash, HolError> {
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let pl = p.to_hol_lambda(&mut a);
    let ql = q.to_hol_lambda(&mut a);
    let concl = mk_c2(&mut a, C_EQUIV_Z32, pl, ql);
    hash_thm_concl(&a, concl)
}

// ============================================================================
// Bit8 HOL-W Ground Evaluator & Compositional Membership Provers
// ============================================================================

struct Bv8EvalCtx {
    bxor_evals: [Step; 4], // [ff, ft, tf, tt]
    band_evals: [Step; 4], // [ff, ft, tf, tt]
    xor_ub: Step,
    and_ub: Step,
    shl1_ub: Step,
    shr1_ub: Step,
    rotl1_ub: Step,
    swap_ub: Step,
    basis_defs: [Step; 9],
    all_ones_def: Step,
}

impl Bv8EvalCtx {
    fn new(tp: &mut TheoryProof<'_>, h: &Bv8DeciderHashes) -> Self {
        let b = tp.arena().ty_bool();
        let t8 = ty_bit8(tp.arena_mut());

        let mk_b_eval = |tp: &mut TheoryProof<'_>, op: u32, hash: Hash, av: bool, bv: bool, rv: bool| {
            let la = mk_bool_lit(tp.arena_mut(), av);
            let lb = mk_bool_lit(tp.arena_mut(), bv);
            let lr = mk_bool_lit(tp.arena_mut(), rv);
            let lhs = mk_c2(tp.arena_mut(), op, la, lb);
            let concl = tp.arena_mut().mk_eq_typed(b, lhs, lr);
            tp.ref_thm_concl(hash, concl)
        };

        let bxor_evals = [
            mk_b_eval(tp, C_BXOR, h.bxor_ff, false, false, false),
            mk_b_eval(tp, C_BXOR, h.bxor_ft, false, true, true),
            mk_b_eval(tp, C_BXOR, h.bxor_tf, true, false, true),
            mk_b_eval(tp, C_BXOR, h.bxor_tt, true, true, false),
        ];
        let band_evals = [
            mk_b_eval(tp, C_AND, h.logic.and_ff_eq, false, false, false),
            mk_b_eval(tp, C_AND, h.logic.and_ft_eq, false, true, false),
            mk_b_eval(tp, C_AND, h.logic.and_tf_eq, true, false, false),
            mk_b_eval(tp, C_AND, h.logic.and_tt_eq, true, true, true),
        ];

        let mk_bin_ub = |tp: &mut TheoryProof<'_>, op8: u32, op1: u32, hash: Hash| {
            let va: [TermId; 8] = core::array::from_fn(|i| tp.arena_mut().mk_fvar(i as u32, b));
            let vb: [TermId; 8] =
                core::array::from_fn(|i| tp.arena_mut().mk_fvar((i + 8) as u32, b));
            let xa = mk_bv8_from_bits(tp.arena_mut(), va);
            let xb = mk_bv8_from_bits(tp.arena_mut(), vb);
            let lhs = mk_c2(tp.arena_mut(), op8, xa, xb);
            let rb: [TermId; 8] =
                core::array::from_fn(|i| mk_c2(tp.arena_mut(), op1, va[i], vb[i]));
            let rhs = mk_bv8_from_bits(tp.arena_mut(), rb);
            let concl = tp.arena_mut().mk_eq_typed(t8, lhs, rhs);
            tp.ref_thm_concl(hash, concl)
        };
        let mk_un_ub = |tp: &mut TheoryProof<'_>, op8: u32, hash: Hash, map: [Option<usize>; 8]| {
            let vb: [TermId; 8] = core::array::from_fn(|i| tp.arena_mut().mk_fvar(i as u32, b));
            let x = mk_bv8_from_bits(tp.arena_mut(), vb);
            let lhs = mk_c1(tp.arena_mut(), op8, x);
            let f = mk_bool_lit(tp.arena_mut(), false);
            let rb: [TermId; 8] = core::array::from_fn(|i| match map[i] {
                Some(src) => vb[src],
                None => f,
            });
            let rhs = mk_bv8_from_bits(tp.arena_mut(), rb);
            let concl = tp.arena_mut().mk_eq_typed(t8, lhs, rhs);
            tp.ref_thm_concl(hash, concl)
        };

        let xor_ub = mk_bin_ub(tp, C_BV8_XOR, C_BXOR, h.bv8_xor_unfold_bits);
        let and_ub = mk_bin_ub(tp, C_BV8_AND, C_AND, h.bv8_and_unfold_bits);
        let shl1_ub = mk_un_ub(
            tp,
            C_BV8_SHL1,
            h.bv8_shl1_unfold_bits,
            [None, Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)],
        );
        let shr1_ub = mk_un_ub(
            tp,
            C_BV8_SHR1,
            h.bv8_shr1_unfold_bits,
            [Some(1), Some(2), Some(3), Some(4), Some(5), Some(6), Some(7), None],
        );
        let rotl1_ub = mk_un_ub(
            tp,
            C_BV8_ROTL1,
            h.bv8_rotl1_unfold_bits,
            [Some(7), Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)],
        );
        let swap_ub = mk_un_ub(
            tp,
            C_BV8_SWAP_NIBBLES,
            h.bv8_swap_nibbles_unfold_bits,
            [Some(4), Some(5), Some(6), Some(7), Some(0), Some(1), Some(2), Some(3)],
        );

        let basis_defs: [Step; 9] = core::array::from_fn(|i| {
            let l = tp.arena_mut().mk_const0(BV8_BASIS_CONSTS[i]);
            let r = mk_bv8_lit(tp.arena_mut(), BV8_BASIS_VALUES[i]);
            let concl = tp.arena_mut().mk_eq_typed(t8, l, r);
            let dh = if i == 0 {
                h.bv8_zero_def
            } else {
                h.bv8_e_defs[i - 1]
            };
            tp.ref_thm_concl(dh, concl)
        });
        let all_ones_def = {
            let l = tp.arena_mut().mk_const0(C_BV8_ALL_ONES);
            let r = mk_bv8_lit(tp.arena_mut(), 0xFF);
            let concl = tp.arena_mut().mk_eq_typed(t8, l, r);
            tp.ref_thm_concl(h.bv8_all_ones_def, concl)
        };

        Self {
            bxor_evals,
            band_evals,
            xor_ub,
            and_ub,
            shl1_ub,
            shr1_ub,
            rotl1_ub,
            swap_ub,
            basis_defs,
            all_ones_def,
        }
    }

    fn eval_bin_lits(&self, tp: &mut TheoryProof<'_>, is_xor: bool, a_val: u8, b_val: u8) -> Step {
        let b = tp.arena().ty_bool();
        let t2 = ty_bit2(tp.arena_mut());
        let t4 = ty_bit4(tp.arena_mut());
        let mut subst = Vec::with_capacity(16);
        for i in 0..8 {
            let bit_a = mk_bool_lit(tp.arena_mut(), ((a_val >> i) & 1) != 0);
            subst.push((i as u32, b, bit_a));
        }
        for i in 0..8 {
            let bit_b = mk_bool_lit(tp.arena_mut(), ((b_val >> i) & 1) != 0);
            subst.push(((i + 8) as u32, b, bit_b));
        }
        let s1 = tp.inst_term(if is_xor { self.xor_ub } else { self.and_ub }, subst);
        let table = if is_xor {
            &self.bxor_evals
        } else {
            &self.band_evals
        };
        let eqs: [Step; 8] = core::array::from_fn(|i| {
            let ba = usize::from((a_val >> i) & 1);
            let bb = usize::from((b_val >> i) & 1);
            table[(ba << 1) | bb]
        });
        let p1 = tp.arena_mut().mk_const(C_PAIR, vec![b, b]);
        let p2 = tp.arena_mut().mk_const(C_PAIR, vec![t2, t2]);
        let p4 = tp.arena_mut().mk_const(C_PAIR, vec![t4, t4]);
        let e01 = tp.app2_eq(p1, eqs[0], eqs[1]);
        let e23 = tp.app2_eq(p1, eqs[2], eqs[3]);
        let e45 = tp.app2_eq(p1, eqs[4], eqs[5]);
        let e67 = tp.app2_eq(p1, eqs[6], eqs[7]);
        let elo = tp.app2_eq(p2, e01, e23);
        let ehi = tp.app2_eq(p2, e45, e67);
        let s2 = tp.app2_eq(p4, elo, ehi);
        tp.trans(s1, s2)
    }

    fn eval_un_lit(&self, tp: &mut TheoryProof<'_>, schema: Step, a_val: u8) -> Step {
        let b = tp.arena().ty_bool();
        let subst: Vec<_> = (0..8)
            .map(|i| {
                let bit = mk_bool_lit(tp.arena_mut(), ((a_val >> i) & 1) != 0);
                (i as u32, b, bit)
            })
            .collect();
        tp.inst_term(schema, subst)
    }

    /// Evaluates `expr[lit(x_val)] = lit(expr.eval(x_val))` in HOL-W.
    fn eval_expr_at_lit(&self, tp: &mut TheoryProof<'_>, expr: &Bv8Expr, x_val: u8) -> (Step, u8) {
        match expr {
            Bv8Expr::Var => {
                let lx = mk_bv8_lit(tp.arena_mut(), x_val);
                (tp.refl(lx), x_val)
            }
            Bv8Expr::Const(c) => {
                let lc = mk_bv8_lit(tp.arena_mut(), *c);
                (tp.refl(lc), *c)
            }
            Bv8Expr::Xor(l, r) => {
                let (el, vl) = self.eval_expr_at_lit(tp, l, x_val);
                let (er, vr) = self.eval_expr_at_lit(tp, r, x_val);
                let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
                let s1 = tp.app2_eq(c_xor, el, er);
                let s2 = self.eval_bin_lits(tp, true, vl, vr);
                (tp.trans(s1, s2), vl ^ vr)
            }
            Bv8Expr::AndMask(e, m) => {
                let (ee, ve) = self.eval_expr_at_lit(tp, e, x_val);
                let c_and = tp.arena_mut().mk_const0(C_BV8_AND);
                let lm = mk_bv8_lit(tp.arena_mut(), *m);
                let rm = tp.refl(lm);
                let s1 = tp.app2_eq(c_and, ee, rm);
                let s2 = self.eval_bin_lits(tp, false, ve, *m);
                (tp.trans(s1, s2), ve & *m)
            }
            Bv8Expr::Shl1(e) => {
                let (ee, ve) = self.eval_expr_at_lit(tp, e, x_val);
                let c = tp.arena_mut().mk_const0(C_BV8_SHL1);
                let s1 = tp.app_eq(c, ee);
                let s2 = self.eval_un_lit(tp, self.shl1_ub, ve);
                (tp.trans(s1, s2), ve.wrapping_shl(1))
            }
            Bv8Expr::Shr1(e) => {
                let (ee, ve) = self.eval_expr_at_lit(tp, e, x_val);
                let c = tp.arena_mut().mk_const0(C_BV8_SHR1);
                let s1 = tp.app_eq(c, ee);
                let s2 = self.eval_un_lit(tp, self.shr1_ub, ve);
                (tp.trans(s1, s2), ve >> 1)
            }
            Bv8Expr::Rotl1(e) => {
                let (ee, ve) = self.eval_expr_at_lit(tp, e, x_val);
                let c = tp.arena_mut().mk_const0(C_BV8_ROTL1);
                let s1 = tp.app_eq(c, ee);
                let s2 = self.eval_un_lit(tp, self.rotl1_ub, ve);
                (tp.trans(s1, s2), ve.rotate_left(1))
            }
            Bv8Expr::SwapNibbles(e) => {
                let (ee, ve) = self.eval_expr_at_lit(tp, e, x_val);
                let c = tp.arena_mut().mk_const0(C_BV8_SWAP_NIBBLES);
                let s1 = tp.app_eq(c, ee);
                let s2 = self.eval_un_lit(tp, self.swap_ub, ve);
                (tp.trans(s1, s2), ve.rotate_left(4))
            }
            Bv8Expr::EqConst(_) => {
                panic!("EqConst is out-of-fragment and should be rejected before evaluation")
            }
        }
    }

    /// Evaluates `(lam) (lit(x_val)) = lit(expr.eval(x_val))`.
    fn eval_lambda_at_lit(
        &self,
        tp: &mut TheoryProof<'_>,
        lam: TermId,
        expr: &Bv8Expr,
        x_val: u8,
    ) -> (Step, u8) {
        let lx = mk_bv8_lit(tp.arena_mut(), x_val);
        let b = tp.beta(lam, lx);
        let (ev, val) = self.eval_expr_at_lit(tp, expr, x_val);
        (tp.trans(b, ev), val)
    }

    /// Evaluates `(lam) (basis_const[basis_idx]) = lit(expr.eval(BV8_BASIS_VALUES[basis_idx]))`.
    fn eval_lambda_at_basis(
        &self,
        tp: &mut TheoryProof<'_>,
        lam: TermId,
        expr: &Bv8Expr,
        basis_idx: usize,
    ) -> (Step, u8) {
        let s1 = tp.app_eq(lam, self.basis_defs[basis_idx]);
        let (s2, val) = self.eval_lambda_at_lit(tp, lam, expr, BV8_BASIS_VALUES[basis_idx]);
        (tp.trans(s1, s2), val)
    }
}

/// Compositional HOL-W membership prover discharging `⊢ C_IN_XOR_AFFINE_BV8 (expr.to_hol_lambda())`.
fn prove_xor_affine_bv8_mem_in_tp(
    tp: &mut TheoryProof<'_>,
    h: &Bv8DeciderHashes,
    expr: &Bv8Expr,
) -> Result<Step, DeciderError> {
    let t8 = ty_bit8(tp.arena_mut());
    let ft = tp.arena_mut().ty_fun(t8, t8);
    let c_in = tp.arena_mut().mk_const0(C_IN_XOR_AFFINE_BV8);

    match expr {
        Bv8Expr::Var => {
            let vx = tp.arena_mut().mk_fvar(0, t8);
            let id_lam = mk_lam(tp.arena_mut(), 0, t8, vx);
            let concl = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, id_lam);
            Ok(tp.ref_thm_concl(h.xor_affine_id, concl))
        }
        Bv8Expr::Const(c) => {
            let vc = tp.arena_mut().mk_fvar(0, t8);
            let c_lam = mk_lam(tp.arena_mut(), 1, t8, vc);
            let schema = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, c_lam);
            let r = tp.ref_thm_concl(h.xor_affine_const, schema);
            let lc = mk_bv8_lit(tp.arena_mut(), *c);
            Ok(tp.inst_term(r, vec![(0, t8, lc)]))
        }
        Bv8Expr::Xor(l, r) => {
            let th_l = prove_xor_affine_bv8_mem_in_tp(tp, h, l)?;
            let th_r = prove_xor_affine_bv8_mem_in_tp(tp, h, r)?;
            let lam_l = l.to_hol_lambda(tp.arena_mut());
            let lam_r = r.to_hol_lambda(tp.arena_mut());

            let vf = tp.arena_mut().mk_fvar(0, ft);
            let vg = tp.arena_mut().mk_fvar(1, ft);
            let vx = tp.arena_mut().mk_fvar(2, t8);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let gx = tp.arena_mut().mk_app(vg, vx);
            let xor_fg = mk_c2(tp.arena_mut(), C_BV8_XOR, fx, gx);
            let fg_lam = mk_lam(tp.arena_mut(), 2, t8, xor_fg);
            let hf = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, vf);
            let hg = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, vg);
            let hfg = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, fg_lam);
            let imp2 = mk_c_imp(tp.arena_mut(), hg, hfg);
            let schema = mk_c_imp(tp.arena_mut(), hf, imp2);
            let r_cl = tp.ref_thm_concl(h.xor_affine_xor, schema);
            let inst = tp.inst_term(r_cl, vec![(0, ft, lam_l), (1, ft, lam_r)]);
            let raw = tp.mp_many(&h.logic, inst, &[th_l, th_r]);

            // Beta-normalize `(\x. BV8_XOR (lam_l x) (lam_r x)) = (\x. BV8_XOR body_l body_r)`
            let vx0 = tp.arena_mut().mk_fvar(0, t8);
            let bl = tp.beta(lam_l, vx0);
            let br = tp.beta(lam_r, vx0);
            let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
            let body_eq = tp.app2_eq(c_xor, bl, br);
            let lam_eq = tp.abs(0, t8, body_eq);
            let pred_eq = tp.app_eq(c_in, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        Bv8Expr::AndMask(e, m) => {
            let th_e = prove_xor_affine_bv8_mem_in_tp(tp, h, e)?;
            let lam_e = e.to_hol_lambda(tp.arena_mut());
            let lm = mk_bv8_lit(tp.arena_mut(), *m);

            let vf = tp.arena_mut().mk_fvar(0, ft);
            let vm = tp.arena_mut().mk_fvar(1, t8);
            let vx = tp.arena_mut().mk_fvar(2, t8);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let and_fm = mk_c2(tp.arena_mut(), C_BV8_AND, fx, vm);
            let out_lam = mk_lam(tp.arena_mut(), 2, t8, and_fm);
            let hf = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, vf);
            let hout = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, out_lam);
            let schema = mk_c_imp(tp.arena_mut(), hf, hout);
            let r_cl = tp.ref_thm_concl(h.xor_affine_and_mask, schema);
            let inst = tp.inst_term(r_cl, vec![(0, ft, lam_e), (1, t8, lm)]);
            let raw = tp.mp(&h.logic, inst, th_e);

            let vx0 = tp.arena_mut().mk_fvar(0, t8);
            let be = tp.beta(lam_e, vx0);
            let rm = tp.refl(lm);
            let c_and = tp.arena_mut().mk_const0(C_BV8_AND);
            let body_eq = tp.app2_eq(c_and, be, rm);
            let lam_eq = tp.abs(0, t8, body_eq);
            let pred_eq = tp.app_eq(c_in, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        Bv8Expr::Shl1(e)
        | Bv8Expr::Shr1(e)
        | Bv8Expr::Rotl1(e)
        | Bv8Expr::SwapNibbles(e) => {
            let (op_cid, cl_hash) = match expr {
                Bv8Expr::Shl1(_) => (C_BV8_SHL1, h.xor_affine_shl1),
                Bv8Expr::Shr1(_) => (C_BV8_SHR1, h.xor_affine_shr1),
                Bv8Expr::Rotl1(_) => (C_BV8_ROTL1, h.xor_affine_rotl1),
                Bv8Expr::SwapNibbles(_) => (C_BV8_SWAP_NIBBLES, h.xor_affine_swap_nibbles),
                _ => unreachable!(),
            };
            let th_e = prove_xor_affine_bv8_mem_in_tp(tp, h, e)?;
            let lam_e = e.to_hol_lambda(tp.arena_mut());

            let vf = tp.arena_mut().mk_fvar(0, ft);
            let vx = tp.arena_mut().mk_fvar(2, t8);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let op_fx = mk_c1(tp.arena_mut(), op_cid, fx);
            let out_lam = mk_lam(tp.arena_mut(), 2, t8, op_fx);
            let hf = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, vf);
            let hout = mk_c1(tp.arena_mut(), C_IN_XOR_AFFINE_BV8, out_lam);
            let schema = mk_c_imp(tp.arena_mut(), hf, hout);
            let r_cl = tp.ref_thm_concl(cl_hash, schema);
            let inst = tp.inst_term(r_cl, vec![(0, ft, lam_e)]);
            let raw = tp.mp(&h.logic, inst, th_e);

            let vx0 = tp.arena_mut().mk_fvar(0, t8);
            let be = tp.beta(lam_e, vx0);
            let c_op = tp.arena_mut().mk_const0(op_cid);
            let body_eq = tp.app_eq(c_op, be);
            let lam_eq = tp.abs(0, t8, body_eq);
            let pred_eq = tp.app_eq(c_in, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        Bv8Expr::EqConst(k) => Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::XorAffineBv8,
            side: "expr",
            reason: format!(
                "cannot discharge HOL-W membership `IN_XOR_AFFINE_BV8` for nonlinear impostor `x == {k}`"
            ),
        }),
    }
}

/// Compositional HOL-W membership prover discharging `⊢ C_IN_MASK_XOR_BV8 (expr.to_hol_lambda())`.
fn prove_mask_xor_bv8_mem_in_tp(
    tp: &mut TheoryProof<'_>,
    h: &Bv8DeciderHashes,
    expr: &Bv8Expr,
) -> Result<Step, DeciderError> {
    let t8 = ty_bit8(tp.arena_mut());
    let ft = tp.arena_mut().ty_fun(t8, t8);
    let c_in = tp.arena_mut().mk_const0(C_IN_MASK_XOR_BV8);

    match expr {
        Bv8Expr::Var => {
            let vx = tp.arena_mut().mk_fvar(0, t8);
            let id_lam = mk_lam(tp.arena_mut(), 0, t8, vx);
            let concl = mk_c1(tp.arena_mut(), C_IN_MASK_XOR_BV8, id_lam);
            Ok(tp.ref_thm_concl(h.mask_xor_id, concl))
        }
        Bv8Expr::Const(c) => {
            let vc = tp.arena_mut().mk_fvar(0, t8);
            let c_lam = mk_lam(tp.arena_mut(), 1, t8, vc);
            let schema = mk_c1(tp.arena_mut(), C_IN_MASK_XOR_BV8, c_lam);
            let r = tp.ref_thm_concl(h.mask_xor_const, schema);
            let lc = mk_bv8_lit(tp.arena_mut(), *c);
            Ok(tp.inst_term(r, vec![(0, t8, lc)]))
        }
        Bv8Expr::AndMask(e, m) => {
            let th_e = prove_mask_xor_bv8_mem_in_tp(tp, h, e)?;
            let lam_e = e.to_hol_lambda(tp.arena_mut());
            let lm = mk_bv8_lit(tp.arena_mut(), *m);

            let vf = tp.arena_mut().mk_fvar(0, ft);
            let vk = tp.arena_mut().mk_fvar(1, t8);
            let vx = tp.arena_mut().mk_fvar(4, t8);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let and_fk = mk_c2(tp.arena_mut(), C_BV8_AND, fx, vk);
            let out_lam = mk_lam(tp.arena_mut(), 4, t8, and_fk);
            let hf = mk_c1(tp.arena_mut(), C_IN_MASK_XOR_BV8, vf);
            let hout = mk_c1(tp.arena_mut(), C_IN_MASK_XOR_BV8, out_lam);
            let schema = mk_c_imp(tp.arena_mut(), hf, hout);
            let r_cl = tp.ref_thm_concl(h.mask_xor_and_mask, schema);
            let inst = tp.inst_term(r_cl, vec![(0, ft, lam_e), (1, t8, lm)]);
            let raw = tp.mp(&h.logic, inst, th_e);

            let vx0 = tp.arena_mut().mk_fvar(0, t8);
            let be = tp.beta(lam_e, vx0);
            let rm = tp.refl(lm);
            let c_and = tp.arena_mut().mk_const0(C_BV8_AND);
            let body_eq = tp.app2_eq(c_and, be, rm);
            let lam_eq = tp.abs(0, t8, body_eq);
            let pred_eq = tp.app_eq(c_in, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        Bv8Expr::Xor(e, rhs) => {
            let Bv8Expr::Const(k) = rhs.as_ref() else {
                return Err(DeciderError::OutOfFragment {
                    fragment: FragmentKind::MaskXorBv8,
                    side: "expr",
                    reason: "`mask_xor_bv8` requires constant RHS in XOR".to_owned(),
                });
            };
            // Fast path: `(x & m) ^ c` directly matches `mask_xor_canonical` in 1 InstTerm!
            if let Bv8Expr::AndMask(inner, m) = e.as_ref() {
                if matches!(inner.as_ref(), Bv8Expr::Var) {
                    let vm = tp.arena_mut().mk_fvar(0, t8);
                    let vc = tp.arena_mut().mk_fvar(1, t8);
                    let vx = tp.arena_mut().mk_fvar(2, t8);
                    let xm = mk_c2(tp.arena_mut(), C_BV8_AND, vx, vm);
                    let body = mk_c2(tp.arena_mut(), C_BV8_XOR, xm, vc);
                    let f_lam = mk_lam(tp.arena_mut(), 2, t8, body);
                    let schema = mk_c1(tp.arena_mut(), C_IN_MASK_XOR_BV8, f_lam);
                    let r = tp.ref_thm_concl(h.mask_xor_canonical, schema);
                    let lm = mk_bv8_lit(tp.arena_mut(), *m);
                    let lk = mk_bv8_lit(tp.arena_mut(), *k);
                    return Ok(tp.inst_term(r, vec![(0, t8, lm), (1, t8, lk)]));
                }
            }
            let th_e = prove_mask_xor_bv8_mem_in_tp(tp, h, e)?;
            let lam_e = e.to_hol_lambda(tp.arena_mut());
            let lk = mk_bv8_lit(tp.arena_mut(), *k);

            let vf = tp.arena_mut().mk_fvar(0, ft);
            let vk = tp.arena_mut().mk_fvar(1, t8);
            let vx = tp.arena_mut().mk_fvar(4, t8);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let xor_fk = mk_c2(tp.arena_mut(), C_BV8_XOR, fx, vk);
            let out_lam = mk_lam(tp.arena_mut(), 4, t8, xor_fk);
            let hf = mk_c1(tp.arena_mut(), C_IN_MASK_XOR_BV8, vf);
            let hout = mk_c1(tp.arena_mut(), C_IN_MASK_XOR_BV8, out_lam);
            let schema = mk_c_imp(tp.arena_mut(), hf, hout);
            let r_cl = tp.ref_thm_concl(h.mask_xor_xor_const, schema);
            let inst = tp.inst_term(r_cl, vec![(0, ft, lam_e), (1, t8, lk)]);
            let raw = tp.mp(&h.logic, inst, th_e);

            let vx0 = tp.arena_mut().mk_fvar(0, t8);
            let be = tp.beta(lam_e, vx0);
            let rk = tp.refl(lk);
            let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
            let body_eq = tp.app2_eq(c_xor, be, rk);
            let lam_eq = tp.abs(0, t8, body_eq);
            let pred_eq = tp.app_eq(c_in, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        other => Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::MaskXorBv8,
            side: "expr",
            reason: format!("expression {other:?} is outside `mask_xor_bv8`"),
        }),
    }
}

/// Emits a standalone closed `.holb` proof of `⊢ C_IN_XOR_AFFINE_BV8 (expr.to_hol_lambda())`.
pub fn prove_xor_affine_bv8_membership_holb(
    h: &Bv8DeciderHashes,
    expr: &Bv8Expr,
) -> Result<(Hash, Vec<u8>, usize), DeciderError> {
    expr.check_xor_affine()
        .map_err(|reason| DeciderError::OutOfFragment {
            fragment: FragmentKind::XorAffineBv8,
            side: "expr",
            reason,
        })?;
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let step = prove_xor_affine_bv8_mem_in_tp(&mut tp, h, expr)?;
    let thm_hash = hash_thm_concl(tp.arena(), step.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let ops = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    Ok((thm_hash, holb, ops))
}

/// Emits a standalone closed `.holb` proof of `⊢ C_IN_MASK_XOR_BV8 (expr.to_hol_lambda())`.
pub fn prove_mask_xor_bv8_membership_holb(
    h: &Bv8DeciderHashes,
    expr: &Bv8Expr,
) -> Result<(Hash, Vec<u8>, usize), DeciderError> {
    expr.check_mask_xor()
        .map_err(|reason| DeciderError::OutOfFragment {
            fragment: FragmentKind::MaskXorBv8,
            side: "expr",
            reason,
        })?;
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let step = prove_mask_xor_bv8_mem_in_tp(&mut tp, h, expr)?;
    let thm_hash = hash_thm_concl(tp.arena(), step.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let ops = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    Ok((thm_hash, holb, ops))
}

// ============================================================================
// Fragment 1 & Fragment 3 Certified Decision-Procedure Consumers
// ============================================================================

/// Certified Fragment 1 (`xor_affine_bv8`) decision-procedure consumer.
///
/// 1. Validates `proc` against `Core` (soundness theorem admitted, exact hash, full 9-probe basis).
/// 2. Runs Artifact-1 fast basis decider (`decide_xor_affine_bv8_untrusted`).
/// 3. Emits a single self-contained closed `.holb` proof that:
///    - discharges `⊢ C_IN_XOR_AFFINE_BV8 p` and `⊢ C_IN_XOR_AFFINE_BV8 q`,
///    - discharges `⊢ C_AGREES_XOR_BASIS_BV8 p q` on ONLY the 9 basis probes, and
///    - instantiates `RefThm(xor_affine_bv8_sound)` + `MP` to derive `⊢ C_EQUIV_BV8 p q`!
pub fn prove_xor_affine_bv8_equiv_certified(
    core: &Core,
    h: &Bv8DeciderHashes,
    proc: &CertifiedDecisionProcedure,
    p: &Bv8Expr,
    q: &Bv8Expr,
) -> Result<DeciderProofArtifact, DeciderError> {
    if proc.fragment != FragmentKind::XorAffineBv8 {
        return Err(DeciderError::SoundnessTheoremMismatch {
            fragment: FragmentKind::XorAffineBv8,
            expected_hash: FragmentKind::XorAffineBv8
                .expected_soundness_hash()
                .map_err(|e| DeciderError::HolError(format!("{e:?}")))?,
            actual_hash: proc.soundness_thm_hash,
        });
    }
    verify_certified_procedure_in_core(core, proc)?;
    let _canon = decide_xor_affine_bv8_untrusted(p, q)?;

    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let b = a.ty_bool();
    let t8 = ty_bit8(&mut a);
    let ft = a.ty_fun(t8, t8);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);
    let sound_concl = mk_fragment_soundness_concl(
        &mut a,
        t8,
        C_IN_XOR_AFFINE_BV8,
        C_AGREES_XOR_BASIS_BV8,
        C_EQUIV_BV8,
    );
    let ag_unf_concl = {
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let lhs = mk_c2(&mut a, C_AGREES_XOR_BASIS_BV8, vf, vg);
        let eqs: Vec<TermId> = BV8_BASIS_CONSTS
            .iter()
            .map(|&cid| {
                let pr = a.mk_const0(cid);
                let fp = a.mk_app(vf, pr);
                let gp = a.mk_app(vg, pr);
                a.mk_eq_typed(t8, fp, gp)
            })
            .collect();
        let mut iter = eqs.into_iter().rev();
        let mut rhs = iter.next().expect("9 probes");
        for item in iter {
            rhs = mk_c_and(&mut a, item, rhs);
        }
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    // Step 1: Discharge genuine HOL-W fragment membership proofs `⊢ IN_XOR_AFFINE_BV8 p` & `q`
    let th_in_p = prove_xor_affine_bv8_mem_in_tp(&mut tp, h, p)?;
    let th_in_q = prove_xor_affine_bv8_mem_in_tp(&mut tp, h, q)?;

    // Step 2: Discharge `⊢ AGREES_XOR_BASIS_BV8 p q` on ONLY the 9 basis probes!
    let ev = Bv8EvalCtx::new(&mut tp, h);
    let mut probe_eqs = Vec::with_capacity(9);
    for (i, &probe_val) in BV8_BASIS_VALUES.iter().enumerate() {
        let (sp, vp) = ev.eval_lambda_at_basis(&mut tp, p_lam, p, i);
        let (sq, vq) = ev.eval_lambda_at_basis(&mut tp, q_lam, q, i);
        if vp != vq {
            return Err(DeciderError::NotEquivalent {
                fragment: FragmentKind::XorAffineBv8,
                counterexample_input: u32::from(probe_val),
                lhs_val: u32::from(vp),
                rhs_val: u32::from(vq),
            });
        }
        let sq_s = tp.sym(sq);
        probe_eqs.push(tp.trans(sp, sq_s));
    }
    let mut ag_conj = probe_eqs[8];
    for &s in probe_eqs[..8].iter().rev() {
        ag_conj = tp.conj(&h.logic, s, ag_conj);
    }
    let r_ag_unf = tp.ref_thm_concl(h.agrees_xor_basis_bv8_unfold, ag_unf_concl);
    let ag_unf_pq = tp.inst_term(r_ag_unf, vec![(0, ft, p_lam), (1, ft, q_lam)]);
    let th_ag = tp.eq_mp_rev(ag_unf_pq, ag_conj);

    // Step 3: Instantiate `Core`-admitted soundness theorem via `RefThm` + `MP`!
    let r_sound = tp.ref_thm_concl(proc.soundness_thm_hash, sound_concl);
    let inst = tp.forall_elim_many(&h.logic, r_sound, &[p_lam, q_lam]);
    let rhs_pair = tp.conj(&h.logic, th_in_q, th_ag);
    let hyp_all = tp.conj(&h.logic, th_in_p, rhs_pair);
    let goal = tp.mp(&h.logic, inst, hyp_all);

    let expected_thm_hash = hash_thm_concl(tp.arena(), goal.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let proof_op_count = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;

    Ok(DeciderProofArtifact {
        fragment: FragmentKind::XorAffineBv8,
        strategy: "certified_xor_affine_bv8_basis9",
        expected_thm_hash,
        holb,
        proof_op_count,
        probes_evaluated: 9,
        cited_soundness_thm: Some(proc.soundness_thm_hash),
    })
}

/// Certified Fragment 3 (`mask_xor_bv8`) decision-procedure consumer (2 extremal probes `{0, 255}`).
pub fn prove_mask_xor_bv8_equiv_certified(
    core: &Core,
    h: &Bv8DeciderHashes,
    proc: &CertifiedDecisionProcedure,
    p: &Bv8Expr,
    q: &Bv8Expr,
) -> Result<DeciderProofArtifact, DeciderError> {
    if proc.fragment != FragmentKind::MaskXorBv8 {
        return Err(DeciderError::SoundnessTheoremMismatch {
            fragment: FragmentKind::MaskXorBv8,
            expected_hash: FragmentKind::MaskXorBv8
                .expected_soundness_hash()
                .map_err(|e| DeciderError::HolError(format!("{e:?}")))?,
            actual_hash: proc.soundness_thm_hash,
        });
    }
    verify_certified_procedure_in_core(core, proc)?;
    let _canon = decide_mask_xor_bv8_untrusted(p, q)?;

    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let b = a.ty_bool();
    let t8 = ty_bit8(&mut a);
    let ft = a.ty_fun(t8, t8);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);
    let sound_concl = mk_fragment_soundness_concl(
        &mut a,
        t8,
        C_IN_MASK_XOR_BV8,
        C_AGREES_EXTREMAL_BV8,
        C_EQUIV_BV8,
    );
    let ag_unf_concl = {
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let z = a.mk_const0(C_BV8_ZERO);
        let o = a.mk_const0(C_BV8_ALL_ONES);
        let lhs = mk_c2(&mut a, C_AGREES_EXTREMAL_BV8, vf, vg);
        let f0 = a.mk_app(vf, z);
        let g0 = a.mk_app(vg, z);
        let eq0 = a.mk_eq_typed(t8, f0, g0);
        let f1 = a.mk_app(vf, o);
        let g1 = a.mk_app(vg, o);
        let eq1 = a.mk_eq_typed(t8, f1, g1);
        let rhs = mk_c_and(&mut a, eq0, eq1);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let th_in_p = prove_mask_xor_bv8_mem_in_tp(&mut tp, h, p)?;
    let th_in_q = prove_mask_xor_bv8_mem_in_tp(&mut tp, h, q)?;

    let ev = Bv8EvalCtx::new(&mut tp, h);
    let (sp0, vp0) = ev.eval_lambda_at_basis(&mut tp, p_lam, p, 0);
    let (sq0, vq0) = ev.eval_lambda_at_basis(&mut tp, q_lam, q, 0);
    if vp0 != vq0 {
        return Err(DeciderError::NotEquivalent {
            fragment: FragmentKind::MaskXorBv8,
            counterexample_input: 0,
            lhs_val: u32::from(vp0),
            rhs_val: u32::from(vq0),
        });
    }
    let sq0_s = tp.sym(sq0);
    let eq0 = tp.trans(sp0, sq0_s);

    let p_o1 = tp.app_eq(p_lam, ev.all_ones_def);
    let (p_o2, vp1) = ev.eval_lambda_at_lit(&mut tp, p_lam, p, 255);
    let sp1 = tp.trans(p_o1, p_o2);
    let q_o1 = tp.app_eq(q_lam, ev.all_ones_def);
    let (q_o2, vq1) = ev.eval_lambda_at_lit(&mut tp, q_lam, q, 255);
    let sq1 = tp.trans(q_o1, q_o2);
    if vp1 != vq1 {
        return Err(DeciderError::NotEquivalent {
            fragment: FragmentKind::MaskXorBv8,
            counterexample_input: 255,
            lhs_val: u32::from(vp1),
            rhs_val: u32::from(vq1),
        });
    }
    let sq1_s = tp.sym(sq1);
    let eq1 = tp.trans(sp1, sq1_s);

    let ag_conj = tp.conj(&h.logic, eq0, eq1);
    let r_ag_unf = tp.ref_thm_concl(h.agrees_extremal_bv8_unfold, ag_unf_concl);
    let ag_unf_pq = tp.inst_term(r_ag_unf, vec![(0, ft, p_lam), (1, ft, q_lam)]);
    let th_ag = tp.eq_mp_rev(ag_unf_pq, ag_conj);

    let r_sound = tp.ref_thm_concl(proc.soundness_thm_hash, sound_concl);
    let inst = tp.forall_elim_many(&h.logic, r_sound, &[p_lam, q_lam]);
    let rhs_pair = tp.conj(&h.logic, th_in_q, th_ag);
    let hyp_all = tp.conj(&h.logic, th_in_p, rhs_pair);
    let goal = tp.mp(&h.logic, inst, hyp_all);

    let expected_thm_hash = hash_thm_concl(tp.arena(), goal.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let proof_op_count = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;

    Ok(DeciderProofArtifact {
        fragment: FragmentKind::MaskXorBv8,
        strategy: "certified_mask_xor_bv8_extremal2",
        expected_thm_hash,
        holb,
        proof_op_count,
        probes_evaluated: 2,
        cited_soundness_thm: Some(proc.soundness_thm_hash),
    })
}

// ============================================================================
// Brute-Force Enumeration Baseline for `Bit8` (All 256 Inputs, Bit-Identical Hash!)
// ============================================================================

/// General brute-force enumeration baseline proving `⊢ C_EQUIV_BV8 p q` by
/// exhaustive case splitting (`pair_cases` + `bool_ind`) over ALL 256 elements of `Bit8`.
///
/// Produces the **bit-identical `thm_hash`** as `prove_xor_affine_bv8_equiv_certified`
/// and `prove_mask_xor_bv8_equiv_certified` on the exact same target `(p, q)`!
pub fn prove_bv8_equiv_brute_force(
    h: &Bv8DeciderHashes,
    p: &Bv8Expr,
    q: &Bv8Expr,
) -> Result<DeciderProofArtifact, DeciderError> {
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let b = a.ty_bool();
    let t2 = ty_bit2(&mut a);
    let t4 = ty_bit4(&mut a);
    let t8 = ty_bit8(&mut a);
    let ft = a.ty_fun(t8, t8);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);

    let eq_unf_concl = {
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, t8);
        let lhs = mk_c2(&mut a, C_EQUIV_BV8, vf, vg);
        let px = a.mk_app(vf, vx);
        let qx = a.mk_app(vg, vx);
        let eq = a.mk_eq_typed(t8, px, qx);
        let rhs = mk_c_forall(&mut a, 2, t8, eq);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let ev = Bv8EvalCtx::new(&mut tp, h);

    // Exhaustively split 8 booleans (`b0..b7`, 256 leaves) and rebuild `∀ x: Bit8. p x = q x`!
    #[allow(clippy::too_many_arguments)]
    fn split_bool_tree(
        tp: &mut TheoryProof<'_>,
        logic: &LogicHashes,
        ev: &Bv8EvalCtx,
        p_lam: TermId,
        q_lam: TermId,
        p: &Bv8Expr,
        q: &Bv8Expr,
        depth: usize,
        fixed: &mut [TermId; 8],
        val_acc: u8,
    ) -> Result<Step, DeciderError> {
        let b = tp.arena().ty_bool();
        let t8 = ty_bit8(tp.arena_mut());
        if depth == 8 {
            let (sp, vp) = ev.eval_lambda_at_lit(tp, p_lam, p, val_acc);
            let (sq, vq) = ev.eval_lambda_at_lit(tp, q_lam, q, val_acc);
            if vp != vq {
                return Err(DeciderError::NotEquivalent {
                    fragment: FragmentKind::XorAffineBv8,
                    counterexample_input: u32::from(val_acc),
                    lhs_val: u32::from(vp),
                    rhs_val: u32::from(vq),
                });
            }
            let sq_s = tp.sym(sq);
            return Ok(tp.trans(sp, sq_s));
        }

        // Build predicate `\b_d. ∀ b_{d+1}..b_7. p(bits) = q(bits)`
        let pred = {
            let mut bits = *fixed;
            for (k, slot) in bits.iter_mut().enumerate().skip(depth) {
                *slot = tp.arena_mut().mk_fvar((100 + k) as u32, b);
            }
            let x_tm = mk_bv8_from_bits(tp.arena_mut(), bits);
            let px = tp.arena_mut().mk_app(p_lam, x_tm);
            let qx = tp.arena_mut().mk_app(q_lam, x_tm);
            let mut body = tp.arena_mut().mk_eq_typed(t8, px, qx);
            for k in (depth + 1..8).rev() {
                body = mk_c_forall(tp.arena_mut(), (100 + k) as u32, b, body);
            }
            mk_lam(tp.arena_mut(), (100 + depth) as u32, b, body)
        };

        fixed[depth] = mk_bool_lit(tp.arena_mut(), true);
        let th_t = split_bool_tree(
            tp,
            logic,
            ev,
            p_lam,
            q_lam,
            p,
            q,
            depth + 1,
            fixed,
            val_acc | (1u8 << depth),
        )?;
        fixed[depth] = mk_bool_lit(tp.arena_mut(), false);
        let th_f = split_bool_tree(tp, logic, ev, p_lam, q_lam, p, q, depth + 1, fixed, val_acc)?;
        Ok(tp.bool_ind_step(logic, pred, th_t, th_f))
    }

    let f_dummy = mk_bool_lit(tp.arena_mut(), false);
    let mut fixed = [f_dummy; 8];
    let all_8_bools = split_bool_tree(
        &mut tp,
        &h.logic,
        &ev,
        p_lam,
        q_lam,
        p,
        q,
        0,
        &mut fixed,
        0,
    )?;

    // Fold `∀ b0..b7. p(mk_bv8_from_bits([b0..b7])) = q(...)` -> `∀ x:Bit8. p x = q x`
    // via 3 levels of `pair_cases_step` (`Bool×Bool -> Bit2`, `Bit2×Bit2 -> Bit4`, `Bit4×Bit4 -> Bit8`)!
    // Level 1: eliminate 8 bools with variables, then group into 4 `Bit2` pairs
    let bvars: [TermId; 8] = core::array::from_fn(|i| tp.arena_mut().mk_fvar((200 + i) as u32, b));
    let body_b = tp.forall_elim_many(&h.logic, all_8_bools, &bvars);

    // Fold 4 `Bit2` vars `(p01, p23, p45, p67)` from right to left using `pair_cases_step`
    let p2_vars: [TermId; 4] =
        core::array::from_fn(|i| tp.arena_mut().mk_fvar((210 + i) as u32, t2));
    // Group (b6, b7) -> p67
    let pred_67 = {
        let p01 = mk_pair(tp.arena_mut(), b, b, bvars[0], bvars[1]);
        let p23 = mk_pair(tp.arena_mut(), b, b, bvars[2], bvars[3]);
        let p45 = mk_pair(tp.arena_mut(), b, b, bvars[4], bvars[5]);
        let lo = mk_pair(tp.arena_mut(), t2, t2, p01, p23);
        let hi = mk_pair(tp.arena_mut(), t2, t2, p45, p2_vars[3]);
        let x = mk_pair(tp.arena_mut(), t4, t4, lo, hi);
        let px = tp.arena_mut().mk_app(p_lam, x);
        let qx = tp.arena_mut().mk_app(q_lam, x);
        let eq = tp.arena_mut().mk_eq_typed(t8, px, qx);
        mk_lam(tp.arena_mut(), 213, t2, eq)
    };
    let for_67 = {
        let pr = mk_pair(tp.arena_mut(), b, b, bvars[6], bvars[7]);
        let b_eq = tp.beta(pred_67, pr);
        let body_app = tp.eq_mp_rev(b_eq, body_b);
        let ab = tp.forall_intro_many(&h.logic, &[(206, b), (207, b)], body_app);
        tp.pair_cases_step(&h.logic, b, b, pred_67, ab)
    };
    let s_p67 = tp.forall_elim(&h.logic, for_67, p2_vars[3]);

    // Group (b4, b5) -> p45
    let pred_45 = {
        let p01 = mk_pair(tp.arena_mut(), b, b, bvars[0], bvars[1]);
        let p23 = mk_pair(tp.arena_mut(), b, b, bvars[2], bvars[3]);
        let lo = mk_pair(tp.arena_mut(), t2, t2, p01, p23);
        let hi = mk_pair(tp.arena_mut(), t2, t2, p2_vars[2], p2_vars[3]);
        let x = mk_pair(tp.arena_mut(), t4, t4, lo, hi);
        let px = tp.arena_mut().mk_app(p_lam, x);
        let qx = tp.arena_mut().mk_app(q_lam, x);
        let eq = tp.arena_mut().mk_eq_typed(t8, px, qx);
        mk_lam(tp.arena_mut(), 212, t2, eq)
    };
    let for_45 = {
        let pr = mk_pair(tp.arena_mut(), b, b, bvars[4], bvars[5]);
        let b_eq = tp.beta(pred_45, pr);
        let body_app = tp.eq_mp_rev(b_eq, s_p67);
        let ab = tp.forall_intro_many(&h.logic, &[(204, b), (205, b)], body_app);
        tp.pair_cases_step(&h.logic, b, b, pred_45, ab)
    };
    let s_p45 = tp.forall_elim(&h.logic, for_45, p2_vars[2]);

    // Group (b2, b3) -> p23
    let pred_23 = {
        let p01 = mk_pair(tp.arena_mut(), b, b, bvars[0], bvars[1]);
        let lo = mk_pair(tp.arena_mut(), t2, t2, p01, p2_vars[1]);
        let hi = mk_pair(tp.arena_mut(), t2, t2, p2_vars[2], p2_vars[3]);
        let x = mk_pair(tp.arena_mut(), t4, t4, lo, hi);
        let px = tp.arena_mut().mk_app(p_lam, x);
        let qx = tp.arena_mut().mk_app(q_lam, x);
        let eq = tp.arena_mut().mk_eq_typed(t8, px, qx);
        mk_lam(tp.arena_mut(), 211, t2, eq)
    };
    let for_23 = {
        let pr = mk_pair(tp.arena_mut(), b, b, bvars[2], bvars[3]);
        let b_eq = tp.beta(pred_23, pr);
        let body_app = tp.eq_mp_rev(b_eq, s_p45);
        let ab = tp.forall_intro_many(&h.logic, &[(202, b), (203, b)], body_app);
        tp.pair_cases_step(&h.logic, b, b, pred_23, ab)
    };
    let s_p23 = tp.forall_elim(&h.logic, for_23, p2_vars[1]);

    // Group (b0, b1) -> p01
    let pred_01 = {
        let lo = mk_pair(tp.arena_mut(), t2, t2, p2_vars[0], p2_vars[1]);
        let hi = mk_pair(tp.arena_mut(), t2, t2, p2_vars[2], p2_vars[3]);
        let x = mk_pair(tp.arena_mut(), t4, t4, lo, hi);
        let px = tp.arena_mut().mk_app(p_lam, x);
        let qx = tp.arena_mut().mk_app(q_lam, x);
        let eq = tp.arena_mut().mk_eq_typed(t8, px, qx);
        mk_lam(tp.arena_mut(), 210, t2, eq)
    };
    let for_01 = {
        let pr = mk_pair(tp.arena_mut(), b, b, bvars[0], bvars[1]);
        let b_eq = tp.beta(pred_01, pr);
        let body_app = tp.eq_mp_rev(b_eq, s_p23);
        let ab = tp.forall_intro_many(&h.logic, &[(200, b), (201, b)], body_app);
        tp.pair_cases_step(&h.logic, b, b, pred_01, ab)
    };
    let s_p01 = tp.forall_elim(&h.logic, for_01, p2_vars[0]);

    // Level 2: Group `(p45, p67) -> hi4` and `(p01, p23) -> lo4`
    let v_lo4 = tp.arena_mut().mk_fvar(220, t4);
    let v_hi4 = tp.arena_mut().mk_fvar(221, t4);
    let pred_hi4 = {
        let lo = mk_pair(tp.arena_mut(), t2, t2, p2_vars[0], p2_vars[1]);
        let x = mk_pair(tp.arena_mut(), t4, t4, lo, v_hi4);
        let px = tp.arena_mut().mk_app(p_lam, x);
        let qx = tp.arena_mut().mk_app(q_lam, x);
        let eq = tp.arena_mut().mk_eq_typed(t8, px, qx);
        mk_lam(tp.arena_mut(), 221, t4, eq)
    };
    let for_hi4 = {
        let pr = mk_pair(tp.arena_mut(), t2, t2, p2_vars[2], p2_vars[3]);
        let b_eq = tp.beta(pred_hi4, pr);
        let body_app = tp.eq_mp_rev(b_eq, s_p01);
        let ab = tp.forall_intro_many(&h.logic, &[(212, t2), (213, t2)], body_app);
        tp.pair_cases_step(&h.logic, t2, t2, pred_hi4, ab)
    };
    let s_hi4 = tp.forall_elim(&h.logic, for_hi4, v_hi4);

    let pred_lo4 = {
        let x = mk_pair(tp.arena_mut(), t4, t4, v_lo4, v_hi4);
        let px = tp.arena_mut().mk_app(p_lam, x);
        let qx = tp.arena_mut().mk_app(q_lam, x);
        let eq = tp.arena_mut().mk_eq_typed(t8, px, qx);
        mk_lam(tp.arena_mut(), 220, t4, eq)
    };
    let for_lo4 = {
        let pr = mk_pair(tp.arena_mut(), t2, t2, p2_vars[0], p2_vars[1]);
        let b_eq = tp.beta(pred_lo4, pr);
        let body_app = tp.eq_mp_rev(b_eq, s_hi4);
        let ab = tp.forall_intro_many(&h.logic, &[(210, t2), (211, t2)], body_app);
        tp.pair_cases_step(&h.logic, t2, t2, pred_lo4, ab)
    };
    let s_lo4 = tp.forall_elim(&h.logic, for_lo4, v_lo4);

    // Level 3: Group `(lo4, hi4) -> x: Bit8`!
    let vx_final = tp.arena_mut().mk_fvar(230, t8);
    let pred_x8 = {
        let px = tp.arena_mut().mk_app(p_lam, vx_final);
        let qx = tp.arena_mut().mk_app(q_lam, vx_final);
        let eq = tp.arena_mut().mk_eq_typed(t8, px, qx);
        mk_lam(tp.arena_mut(), 230, t8, eq)
    };
    let for_x8 = {
        let pr = mk_pair(tp.arena_mut(), t4, t4, v_lo4, v_hi4);
        let b_eq = tp.beta(pred_x8, pr);
        let body_app = tp.eq_mp_rev(b_eq, s_lo4);
        let ab = tp.forall_intro_many(&h.logic, &[(220, t4), (221, t4)], body_app);
        tp.pair_cases_step(&h.logic, t4, t4, pred_x8, ab)
    };

    let r_equ = tp.ref_thm_concl(h.equiv_bv8_unfold, eq_unf_concl);
    let equ_pq = tp.inst_term(r_equ, vec![(0, ft, p_lam), (1, ft, q_lam)]);
    let goal = tp.eq_mp_rev(equ_pq, for_x8);

    let expected_thm_hash = hash_thm_concl(tp.arena(), goal.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let proof_op_count = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;

    Ok(DeciderProofArtifact {
        fragment: FragmentKind::XorAffineBv8,
        strategy: "brute_force_enumeration_bv8_256",
        expected_thm_hash,
        holb,
        proof_op_count,
        probes_evaluated: 256,
        cited_soundness_thm: None,
    })
}

// ============================================================================
// Fragment 2 (`quad_poly_mod32`): Ground Evaluator, Membership Prover, Consumer & Baseline
// ============================================================================

struct QuadZ32EvalCtx {
    r_add: Step,
    r_sub: Step,
    r_mul: Step,
    r_qe: Step,
}

impl QuadZ32EvalCtx {
    fn new(tp: &mut TheoryProof<'_>, h: &QuadZ32DeciderHashes) -> Self {
        let u = tp.arena().ty_u32();
        let add_c = mk_z32_binop_unfold_schema(tp.arena_mut(), C_Z32_ADD, SymbolicAluOp::I32Add);
        let sub_c = mk_z32_binop_unfold_schema(tp.arena_mut(), C_Z32_SUB, SymbolicAluOp::I32Sub);
        let mul_c = mk_z32_binop_unfold_schema(tp.arena_mut(), C_Z32_MUL, SymbolicAluOp::I32Mul);
        let qe_c = {
            let qe = tp.arena_mut().mk_const0(C_QUAD_EVAL_Z32);
            let a0 = tp.arena_mut().mk_fvar(0, u);
            let a1 = tp.arena_mut().mk_fvar(1, u);
            let a2 = tp.arena_mut().mk_fvar(2, u);
            let ax = tp.arena_mut().mk_fvar(3, u);
            let lhs = mk_app_many(tp.arena_mut(), qe, &[a0, a1, a2, ax]);
            let a1x = mk_c2(tp.arena_mut(), C_Z32_MUL, a1, ax);
            let lin = mk_c2(tp.arena_mut(), C_Z32_ADD, a0, a1x);
            let xx = mk_c2(tp.arena_mut(), C_Z32_MUL, ax, ax);
            let a2xx = mk_c2(tp.arena_mut(), C_Z32_MUL, a2, xx);
            let rhs = mk_c2(tp.arena_mut(), C_Z32_ADD, lin, a2xx);
            tp.arena_mut().mk_eq_typed(u, lhs, rhs)
        };
        Self {
            r_add: tp.ref_thm_concl(h.z32_add_unfold, add_c),
            r_sub: tp.ref_thm_concl(h.z32_sub_unfold, sub_c),
            r_mul: tp.ref_thm_concl(h.z32_mul_unfold, mul_c),
            r_qe: tp.ref_thm_concl(h.quad_eval_z32_unfold, qe_c),
        }
    }

    fn eval_expr_at_lit(
        &self,
        tp: &mut TheoryProof<'_>,
        expr: &QuadZ32Expr,
        x_val: u32,
    ) -> (Step, u32) {
        let u = tp.arena().ty_u32();
        match expr {
            QuadZ32Expr::Var => {
                let lx = tp.arena_mut().intern_term(TermKind::U32Lit(x_val));
                (tp.refl(lx), x_val)
            }
            QuadZ32Expr::Const(c) => {
                let lc = tp.arena_mut().intern_term(TermKind::U32Lit(*c));
                (tp.refl(lc), *c)
            }
            QuadZ32Expr::Add(l, r) => {
                let (el, vl) = self.eval_expr_at_lit(tp, l, x_val);
                let (er, vr) = self.eval_expr_at_lit(tp, r, x_val);
                let c = tp.arena_mut().mk_const0(C_Z32_ADD);
                let s1 = tp.app2_eq(c, el, er);
                let s2 = eval_z32_binop_lit(tp, self.r_add, SymbolicAluOp::I32Add, vl, vr);
                (tp.trans(s1, s2), vl.wrapping_add(vr) & 31)
            }
            QuadZ32Expr::Sub(l, r) => {
                let (el, vl) = self.eval_expr_at_lit(tp, l, x_val);
                let (er, vr) = self.eval_expr_at_lit(tp, r, x_val);
                let c = tp.arena_mut().mk_const0(C_Z32_SUB);
                let s1 = tp.app2_eq(c, el, er);
                let s2 = eval_z32_binop_lit(tp, self.r_sub, SymbolicAluOp::I32Sub, vl, vr);
                (tp.trans(s1, s2), vl.wrapping_sub(vr) & 31)
            }
            QuadZ32Expr::Mul(l, r) => {
                let (el, vl) = self.eval_expr_at_lit(tp, l, x_val);
                let (er, vr) = self.eval_expr_at_lit(tp, r, x_val);
                let c = tp.arena_mut().mk_const0(C_Z32_MUL);
                let s1 = tp.app2_eq(c, el, er);
                let s2 = eval_z32_binop_lit(tp, self.r_mul, SymbolicAluOp::I32Mul, vl, vr);
                (tp.trans(s1, s2), vl.wrapping_mul(vr) & 31)
            }
            QuadZ32Expr::QuadCanon { c0, c1, c2 } => {
                let t0 = tp.arena_mut().intern_term(TermKind::U32Lit(*c0));
                let t1 = tp.arena_mut().intern_term(TermKind::U32Lit(*c1));
                let t2 = tp.arena_mut().intern_term(TermKind::U32Lit(*c2));
                let tx = tp.arena_mut().intern_term(TermKind::U32Lit(x_val));
                let s0 = tp.inst_term(self.r_qe, vec![(0, u, t0), (1, u, t1), (2, u, t2), (3, u, tx)]);
                let c_add = tp.arena_mut().mk_const0(C_Z32_ADD);
                let c_mul = tp.arena_mut().mk_const0(C_Z32_MUL);

                let s_c1x = eval_z32_binop_lit(tp, self.r_mul, SymbolicAluOp::I32Mul, *c1, x_val);
                let v_c1x = c1.wrapping_mul(x_val) & 31;
                let rt0 = tp.refl(t0);
                let s_lin1 = tp.app2_eq(c_add, rt0, s_c1x);
                let s_lin2 = eval_z32_binop_lit(tp, self.r_add, SymbolicAluOp::I32Add, *c0, v_c1x);
                let s_lin = tp.trans(s_lin1, s_lin2);
                let v_lin = c0.wrapping_add(v_c1x) & 31;

                let s_xx = eval_z32_binop_lit(tp, self.r_mul, SymbolicAluOp::I32Mul, x_val, x_val);
                let v_xx = x_val.wrapping_mul(x_val) & 31;
                let rt2 = tp.refl(t2);
                let s_q1 = tp.app2_eq(c_mul, rt2, s_xx);
                let s_q2 = eval_z32_binop_lit(tp, self.r_mul, SymbolicAluOp::I32Mul, *c2, v_xx);
                let s_q = tp.trans(s_q1, s_q2);
                let v_q = c2.wrapping_mul(v_xx) & 31;

                let s_sum1 = tp.app2_eq(c_add, s_lin, s_q);
                let s_sum2 = eval_z32_binop_lit(tp, self.r_add, SymbolicAluOp::I32Add, v_lin, v_q);
                let total = tp.trans_chain(&[s0, s_sum1, s_sum2]);
                (total, v_lin.wrapping_add(v_q) & 31)
            }
            QuadZ32Expr::EqConst(_) => {
                panic!("EqConst is out-of-fragment and should be rejected before evaluation")
            }
        }
    }

    fn eval_lambda_at_lit(
        &self,
        tp: &mut TheoryProof<'_>,
        lam: TermId,
        expr: &QuadZ32Expr,
        x_val: u32,
    ) -> (Step, u32) {
        let lx = tp.arena_mut().intern_term(TermKind::U32Lit(x_val));
        let b = tp.beta(lam, lx);
        let (ev, val) = self.eval_expr_at_lit(tp, expr, x_val);
        (tp.trans(b, ev), val)
    }
}

/// Compositional HOL-W membership prover discharging `⊢ C_IN_LIN_Z32` (for degree <= 1).
fn prove_lin_z32_mem_in_tp(
    tp: &mut TheoryProof<'_>,
    h: &QuadZ32DeciderHashes,
    r_packed: Step,
    expr: &QuadZ32Expr,
) -> Result<Step, DeciderError> {
    let u = tp.arena().ty_u32();
    let ft = tp.arena_mut().ty_fun(u, u);
    let c_in_l = tp.arena_mut().mk_const0(C_IN_LIN_Z32);

    match expr {
        QuadZ32Expr::Var => {
            let vx = tp.arena_mut().mk_fvar(0, u);
            let id_lam = mk_lam(tp.arena_mut(), 0, u, vx);
            let concl = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, id_lam);
            Ok(tp.ref_thm_concl(h.lin_z32_id, concl))
        }
        QuadZ32Expr::Const(c) => {
            if *c >= 32 {
                return Err(DeciderError::OutOfFragment {
                    fragment: FragmentKind::QuadPolyMod32,
                    side: "expr",
                    reason: format!("constant {c} >= 32 outside Z/32Z"),
                });
            }
            let vc = tp.arena_mut().mk_fvar(0, u);
            let c_lam = mk_lam(tp.arena_mut(), 1, u, vc);
            let h_in = mk_c1(tp.arena_mut(), C_IN_Z32, vc);
            let h_out = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, c_lam);
            let schema = mk_c_imp(tp.arena_mut(), h_in, h_out);
            let r_cl = tp.ref_thm_concl(h.lin_z32_const, schema);
            let lc = tp.arena_mut().intern_term(TermKind::U32Lit(*c));
            let inst = tp.inst_term(r_cl, vec![(0, u, lc)]);
            let in_c = extract_in_z32_lit_step(tp, &h.logic, r_packed, *c);
            Ok(tp.mp(&h.logic, inst, in_c))
        }
        QuadZ32Expr::Add(l, r) | QuadZ32Expr::Sub(l, r) => {
            let is_sub = matches!(expr, QuadZ32Expr::Sub(_, _));
            let op_cid = if is_sub { C_Z32_SUB } else { C_Z32_ADD };
            let cl_hash = if is_sub { h.lin_z32_sub } else { h.lin_z32_add };

            let th_l = prove_lin_z32_mem_in_tp(tp, h, r_packed, l)?;
            let th_r = prove_lin_z32_mem_in_tp(tp, h, r_packed, r)?;
            let lam_l = l.to_hol_lambda(tp.arena_mut());
            let lam_r = r.to_hol_lambda(tp.arena_mut());

            let vf = tp.arena_mut().mk_fvar(0, ft);
            let vg = tp.arena_mut().mk_fvar(1, ft);
            let vx = tp.arena_mut().mk_fvar(6, u);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let gx = tp.arena_mut().mk_app(vg, vx);
            let op_fg = mk_c2(tp.arena_mut(), op_cid, fx, gx);
            let out_lam = mk_lam(tp.arena_mut(), 6, u, op_fg);
            let hf = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, vf);
            let hg = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, vg);
            let hout = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, out_lam);
            let imp2 = mk_c_imp(tp.arena_mut(), hg, hout);
            let schema = mk_c_imp(tp.arena_mut(), hf, imp2);
            let r_cl = tp.ref_thm_concl(cl_hash, schema);
            let inst = tp.inst_term(r_cl, vec![(0, ft, lam_l), (1, ft, lam_r)]);
            let raw = tp.mp_many(&h.logic, inst, &[th_l, th_r]);

            let vx0 = tp.arena_mut().mk_fvar(0, u);
            let bl = tp.beta(lam_l, vx0);
            let br = tp.beta(lam_r, vx0);
            let c_op = tp.arena_mut().mk_const0(op_cid);
            let body_eq = tp.app2_eq(c_op, bl, br);
            let lam_eq = tp.abs(0, u, body_eq);
            let pred_eq = tp.app_eq(c_in_l, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        QuadZ32Expr::Mul(l, r) => {
            let QuadZ32Expr::Const(k) = l.as_ref() else {
                return Err(DeciderError::OutOfFragment {
                    fragment: FragmentKind::QuadPolyMod32,
                    side: "expr",
                    reason: "linear product requires constant left factor `k * f(x)`".to_owned(),
                });
            };
            if *k >= 32 {
                return Err(DeciderError::OutOfFragment {
                    fragment: FragmentKind::QuadPolyMod32,
                    side: "expr",
                    reason: format!("constant factor {k} >= 32 outside Z/32Z"),
                });
            }
            let th_r = prove_lin_z32_mem_in_tp(tp, h, r_packed, r)?;
            let lam_r = r.to_hol_lambda(tp.arena_mut());
            let lk = tp.arena_mut().intern_term(TermKind::U32Lit(*k));

            let vk = tp.arena_mut().mk_fvar(0, u);
            let vf = tp.arena_mut().mk_fvar(1, ft);
            let vx = tp.arena_mut().mk_fvar(4, u);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let kfx = mk_c2(tp.arena_mut(), C_Z32_MUL, vk, fx);
            let out_lam = mk_lam(tp.arena_mut(), 4, u, kfx);
            let hk = mk_c1(tp.arena_mut(), C_IN_Z32, vk);
            let hf = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, vf);
            let hout = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, out_lam);
            let imp2 = mk_c_imp(tp.arena_mut(), hf, hout);
            let schema = mk_c_imp(tp.arena_mut(), hk, imp2);
            let r_cl = tp.ref_thm_concl(h.lin_z32_scale, schema);
            let inst = tp.inst_term(r_cl, vec![(0, u, lk), (1, ft, lam_r)]);
            let in_k = extract_in_z32_lit_step(tp, &h.logic, r_packed, *k);
            let raw = tp.mp_many(&h.logic, inst, &[in_k, th_r]);

            let vx0 = tp.arena_mut().mk_fvar(0, u);
            let br = tp.beta(lam_r, vx0);
            let rk = tp.refl(lk);
            let c_mul = tp.arena_mut().mk_const0(C_Z32_MUL);
            let body_eq = tp.app2_eq(c_mul, rk, br);
            let lam_eq = tp.abs(0, u, body_eq);
            let pred_eq = tp.app_eq(c_in_l, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        _ => Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::QuadPolyMod32,
            side: "expr",
            reason: "expression is not linear over Z/32Z".to_owned(),
        }),
    }
}

/// Compositional HOL-W membership prover discharging `⊢ C_IN_QUAD_Z32 (expr.to_hol_lambda())`.
fn prove_quad_z32_mem_in_tp(
    tp: &mut TheoryProof<'_>,
    h: &QuadZ32DeciderHashes,
    r_packed: Step,
    expr: &QuadZ32Expr,
) -> Result<Step, DeciderError> {
    let deg = expr
        .classify_degree()
        .map_err(|reason| DeciderError::OutOfFragment {
            fragment: FragmentKind::QuadPolyMod32,
            side: "expr",
            reason,
        })?;
    let u = tp.arena().ty_u32();
    let ft = tp.arena_mut().ty_fun(u, u);
    let c_in_q = tp.arena_mut().mk_const0(C_IN_QUAD_Z32);

    if deg <= 1 {
        let th_lin = prove_lin_z32_mem_in_tp(tp, h, r_packed, expr)?;
        let lam = expr.to_hol_lambda(tp.arena_mut());
        let vf = tp.arena_mut().mk_fvar(0, ft);
        let hl = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, vf);
        let hq = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, vf);
        let schema = mk_c_imp(tp.arena_mut(), hl, hq);
        let r_lift = tp.ref_thm_concl(h.lin_to_quad_z32, schema);
        let inst = tp.inst_term(r_lift, vec![(0, ft, lam)]);
        return Ok(tp.mp(&h.logic, inst, th_lin));
    }

    match expr {
        QuadZ32Expr::QuadCanon { c0, c1, c2 } => {
            let qe = tp.arena_mut().mk_const0(C_QUAD_EVAL_Z32);
            let vc0 = tp.arena_mut().mk_fvar(0, u);
            let vc1 = tp.arena_mut().mk_fvar(1, u);
            let vc2 = tp.arena_mut().mk_fvar(2, u);
            let vx = tp.arena_mut().mk_fvar(3, u);
            let qbody = mk_app_many(tp.arena_mut(), qe, &[vc0, vc1, vc2, vx]);
            let flam = mk_lam(tp.arena_mut(), 3, u, qbody);
            let h0 = mk_c1(tp.arena_mut(), C_IN_Z32, vc0);
            let h1 = mk_c1(tp.arena_mut(), C_IN_Z32, vc1);
            let h2 = mk_c1(tp.arena_mut(), C_IN_Z32, vc2);
            let hout = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, flam);
            let i2 = mk_c_imp(tp.arena_mut(), h2, hout);
            let i1 = mk_c_imp(tp.arena_mut(), h1, i2);
            let schema = mk_c_imp(tp.arena_mut(), h0, i1);
            let r_cl = tp.ref_thm_concl(h.quad_z32_canonical, schema);
            let t0 = tp.arena_mut().intern_term(TermKind::U32Lit(*c0));
            let t1 = tp.arena_mut().intern_term(TermKind::U32Lit(*c1));
            let t2 = tp.arena_mut().intern_term(TermKind::U32Lit(*c2));
            let inst = tp.inst_term(r_cl, vec![(0, u, t0), (1, u, t1), (2, u, t2)]);
            let in0 = extract_in_z32_lit_step(tp, &h.logic, r_packed, *c0);
            let in1 = extract_in_z32_lit_step(tp, &h.logic, r_packed, *c1);
            let in2 = extract_in_z32_lit_step(tp, &h.logic, r_packed, *c2);
            Ok(tp.mp_many(&h.logic, inst, &[in0, in1, in2]))
        }
        QuadZ32Expr::Add(l, r) | QuadZ32Expr::Sub(l, r) => {
            let is_sub = matches!(expr, QuadZ32Expr::Sub(_, _));
            let op_cid = if is_sub { C_Z32_SUB } else { C_Z32_ADD };
            let cl_hash = if is_sub { h.quad_z32_sub } else { h.quad_z32_add };

            let th_l = prove_quad_z32_mem_in_tp(tp, h, r_packed, l)?;
            let th_r = prove_quad_z32_mem_in_tp(tp, h, r_packed, r)?;
            let lam_l = l.to_hol_lambda(tp.arena_mut());
            let lam_r = r.to_hol_lambda(tp.arena_mut());

            let vf = tp.arena_mut().mk_fvar(0, ft);
            let vg = tp.arena_mut().mk_fvar(1, ft);
            let vx = tp.arena_mut().mk_fvar(8, u);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let gx = tp.arena_mut().mk_app(vg, vx);
            let op_fg = mk_c2(tp.arena_mut(), op_cid, fx, gx);
            let out_lam = mk_lam(tp.arena_mut(), 8, u, op_fg);
            let hf = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, vf);
            let hg = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, vg);
            let hout = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, out_lam);
            let imp2 = mk_c_imp(tp.arena_mut(), hg, hout);
            let schema = mk_c_imp(tp.arena_mut(), hf, imp2);
            let r_cl = tp.ref_thm_concl(cl_hash, schema);
            let inst = tp.inst_term(r_cl, vec![(0, ft, lam_l), (1, ft, lam_r)]);
            let raw = tp.mp_many(&h.logic, inst, &[th_l, th_r]);

            let vx0 = tp.arena_mut().mk_fvar(0, u);
            let bl = tp.beta(lam_l, vx0);
            let br = tp.beta(lam_r, vx0);
            let c_op = tp.arena_mut().mk_const0(op_cid);
            let body_eq = tp.app2_eq(c_op, bl, br);
            let lam_eq = tp.abs(0, u, body_eq);
            let pred_eq = tp.app_eq(c_in_q, lam_eq);
            Ok(tp.eq_mp(pred_eq, raw))
        }
        QuadZ32Expr::Mul(l, r) => {
            let dl = l.classify_degree().expect("checked");
            let dr = r.classify_degree().expect("checked");
            if dl == 0 && dr == 2 {
                let QuadZ32Expr::Const(k) = l.as_ref() else {
                    return Err(DeciderError::OutOfFragment {
                        fragment: FragmentKind::QuadPolyMod32,
                        side: "expr",
                        reason: "degree-2 scaling requires literal constant on left".to_owned(),
                    });
                };
                let th_r = prove_quad_z32_mem_in_tp(tp, h, r_packed, r)?;
                let lam_r = r.to_hol_lambda(tp.arena_mut());
                let lk = tp.arena_mut().intern_term(TermKind::U32Lit(*k));

                let vk = tp.arena_mut().mk_fvar(0, u);
                let vf = tp.arena_mut().mk_fvar(1, ft);
                let vx = tp.arena_mut().mk_fvar(5, u);
                let fx = tp.arena_mut().mk_app(vf, vx);
                let kfx = mk_c2(tp.arena_mut(), C_Z32_MUL, vk, fx);
                let out_lam = mk_lam(tp.arena_mut(), 5, u, kfx);
                let hk = mk_c1(tp.arena_mut(), C_IN_Z32, vk);
                let hf = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, vf);
                let hout = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, out_lam);
                let imp2 = mk_c_imp(tp.arena_mut(), hf, hout);
                let schema = mk_c_imp(tp.arena_mut(), hk, imp2);
                let r_cl = tp.ref_thm_concl(h.quad_z32_scale, schema);
                let inst = tp.inst_term(r_cl, vec![(0, u, lk), (1, ft, lam_r)]);
                let in_k = extract_in_z32_lit_step(tp, &h.logic, r_packed, *k);
                let raw = tp.mp_many(&h.logic, inst, &[in_k, th_r]);

                let vx0 = tp.arena_mut().mk_fvar(0, u);
                let br = tp.beta(lam_r, vx0);
                let rk = tp.refl(lk);
                let c_mul = tp.arena_mut().mk_const0(C_Z32_MUL);
                let body_eq = tp.app2_eq(c_mul, rk, br);
                let lam_eq = tp.abs(0, u, body_eq);
                let pred_eq = tp.app_eq(c_in_q, lam_eq);
                Ok(tp.eq_mp(pred_eq, raw))
            } else {
                // `lin * lin -> quad` via `quad_z32_mul_lin_lin`!
                let th_l = prove_lin_z32_mem_in_tp(tp, h, r_packed, l)?;
                let th_r = prove_lin_z32_mem_in_tp(tp, h, r_packed, r)?;
                let lam_l = l.to_hol_lambda(tp.arena_mut());
                let lam_r = r.to_hol_lambda(tp.arena_mut());

                let vf = tp.arena_mut().mk_fvar(0, ft);
                let vg = tp.arena_mut().mk_fvar(1, ft);
                let vx = tp.arena_mut().mk_fvar(6, u);
                let fx = tp.arena_mut().mk_app(vf, vx);
                let gx = tp.arena_mut().mk_app(vg, vx);
                let prod = mk_c2(tp.arena_mut(), C_Z32_MUL, fx, gx);
                let out_lam = mk_lam(tp.arena_mut(), 6, u, prod);
                let hf = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, vf);
                let hg = mk_c1(tp.arena_mut(), C_IN_LIN_Z32, vg);
                let hout = mk_c1(tp.arena_mut(), C_IN_QUAD_Z32, out_lam);
                let imp2 = mk_c_imp(tp.arena_mut(), hg, hout);
                let schema = mk_c_imp(tp.arena_mut(), hf, imp2);
                let r_cl = tp.ref_thm_concl(h.quad_z32_mul_lin_lin, schema);
                let inst = tp.inst_term(r_cl, vec![(0, ft, lam_l), (1, ft, lam_r)]);
                let raw = tp.mp_many(&h.logic, inst, &[th_l, th_r]);

                let vx0 = tp.arena_mut().mk_fvar(0, u);
                let bl = tp.beta(lam_l, vx0);
                let br = tp.beta(lam_r, vx0);
                let c_mul = tp.arena_mut().mk_const0(C_Z32_MUL);
                let body_eq = tp.app2_eq(c_mul, bl, br);
                let lam_eq = tp.abs(0, u, body_eq);
                let pred_eq = tp.app_eq(c_in_q, lam_eq);
                Ok(tp.eq_mp(pred_eq, raw))
            }
        }
        _ => unreachable!(),
    }
}

/// Emits a standalone closed `.holb` proof of `⊢ C_IN_QUAD_Z32 (expr.to_hol_lambda())`.
pub fn prove_quad_poly_mod32_membership_holb(
    h: &QuadZ32DeciderHashes,
    expr: &QuadZ32Expr,
) -> Result<(Hash, Vec<u8>, usize), DeciderError> {
    expr.classify_degree()
        .map_err(|reason| DeciderError::OutOfFragment {
            fragment: FragmentKind::QuadPolyMod32,
            side: "expr",
            reason,
        })?;
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let packed_c = mk_in_z32_packed_concl(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let r_packed = tp.ref_thm_concl(h.in_z32_packed, packed_c);
    let step = prove_quad_z32_mem_in_tp(&mut tp, h, r_packed, expr)?;
    let thm_hash = hash_thm_concl(tp.arena(), step.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let ops = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    Ok((thm_hash, holb, ops))
}

/// Certified Fragment 2 (`quad_poly_mod32`) decision-procedure consumer.
///
/// 1. Validates `proc` against `Core` (soundness theorem admitted, exact hash, full `{0, 1, 2}` set).
/// 2. Runs Artifact-1 fast 3-probe decider (`decide_quad_poly_mod32_untrusted`).
/// 3. Emits a single self-contained closed `.holb` proof that:
///    - discharges `⊢ C_IN_QUAD_Z32 p` and `⊢ C_IN_QUAD_Z32 q`,
///    - discharges `⊢ C_AGREES_012_Z32 p q` on ONLY the 3 probes `{0, 1, 2}`, and
///    - instantiates `RefThm(quad_poly_mod32_sound)` + `MP` to derive `⊢ C_EQUIV_Z32 p q`!
pub fn prove_quad_poly_mod32_equiv_certified(
    core: &Core,
    h: &QuadZ32DeciderHashes,
    proc: &CertifiedDecisionProcedure,
    p: &QuadZ32Expr,
    q: &QuadZ32Expr,
) -> Result<DeciderProofArtifact, DeciderError> {
    if proc.fragment != FragmentKind::QuadPolyMod32 {
        return Err(DeciderError::SoundnessTheoremMismatch {
            fragment: FragmentKind::QuadPolyMod32,
            expected_hash: FragmentKind::QuadPolyMod32
                .expected_soundness_hash()
                .map_err(|e| DeciderError::HolError(format!("{e:?}")))?,
            actual_hash: proc.soundness_thm_hash,
        });
    }
    verify_certified_procedure_in_core(core, proc)?;
    let _canon = decide_quad_poly_mod32_untrusted(p, q)?;

    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let b = a.ty_bool();
    let u = a.ty_u32();
    let ft = a.ty_fun(u, u);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);
    let packed_c = mk_in_z32_packed_concl(&mut a);
    let sound_concl =
        mk_fragment_soundness_concl(&mut a, u, C_IN_QUAD_Z32, C_AGREES_012_Z32, C_EQUIV_Z32);
    let ag_unf_concl = {
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let lhs = mk_c2(&mut a, C_AGREES_012_Z32, vf, vg);
        let eqs: Vec<TermId> = QUAD_Z32_PROBES
            .iter()
            .map(|&x| {
                let lx = a.intern_term(TermKind::U32Lit(x));
                let fx = a.mk_app(vf, lx);
                let gx = a.mk_app(vg, lx);
                a.mk_eq_typed(u, fx, gx)
            })
            .collect();
        let rhs2 = mk_c_and(&mut a, eqs[1], eqs[2]);
        let rhs = mk_c_and(&mut a, eqs[0], rhs2);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let r_packed = tp.ref_thm_concl(h.in_z32_packed, packed_c);

    // Step 1: Discharge genuine HOL-W fragment membership proofs `⊢ IN_QUAD_Z32 p` & `q`
    let th_in_p = prove_quad_z32_mem_in_tp(&mut tp, h, r_packed, p)?;
    let th_in_q = prove_quad_z32_mem_in_tp(&mut tp, h, r_packed, q)?;

    // Step 2: Discharge `⊢ AGREES_012_Z32 p q` on ONLY the 3 probes `{0, 1, 2}`!
    let ev = QuadZ32EvalCtx::new(&mut tp, h);
    let mut probe_eqs = Vec::with_capacity(3);
    for &x in &QUAD_Z32_PROBES {
        let (sp, vp) = ev.eval_lambda_at_lit(&mut tp, p_lam, p, x);
        let (sq, vq) = ev.eval_lambda_at_lit(&mut tp, q_lam, q, x);
        if vp != vq {
            return Err(DeciderError::NotEquivalent {
                fragment: FragmentKind::QuadPolyMod32,
                counterexample_input: x,
                lhs_val: vp,
                rhs_val: vq,
            });
        }
        let sq_s = tp.sym(sq);
        probe_eqs.push(tp.trans(sp, sq_s));
    }
    let ag12 = tp.conj(&h.logic, probe_eqs[1], probe_eqs[2]);
    let ag_conj = tp.conj(&h.logic, probe_eqs[0], ag12);
    let r_ag_unf = tp.ref_thm_concl(h.agrees_012_z32_unfold, ag_unf_concl);
    let ag_unf_pq = tp.inst_term(r_ag_unf, vec![(0, ft, p_lam), (1, ft, q_lam)]);
    let th_ag = tp.eq_mp_rev(ag_unf_pq, ag_conj);

    // Step 3: Instantiate `Core`-admitted soundness theorem via `RefThm` + `MP`!
    let r_sound = tp.ref_thm_concl(proc.soundness_thm_hash, sound_concl);
    let inst = tp.forall_elim_many(&h.logic, r_sound, &[p_lam, q_lam]);
    let rhs_pair = tp.conj(&h.logic, th_in_q, th_ag);
    let hyp_all = tp.conj(&h.logic, th_in_p, rhs_pair);
    let goal = tp.mp(&h.logic, inst, hyp_all);

    let expected_thm_hash = hash_thm_concl(tp.arena(), goal.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let proof_op_count = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;

    Ok(DeciderProofArtifact {
        fragment: FragmentKind::QuadPolyMod32,
        strategy: "certified_quad_poly_mod32_newton3",
        expected_thm_hash,
        holb,
        proof_op_count,
        probes_evaluated: 3,
        cited_soundness_thm: Some(proc.soundness_thm_hash),
    })
}

/// General brute-force enumeration baseline proving `⊢ C_EQUIV_Z32 p q` by
/// exhaustive 32-case splitting (`z32_cases`) over ALL 32 elements of `Z/32Z`.
///
/// Produces the **bit-identical `thm_hash`** as `prove_quad_poly_mod32_equiv_certified`!
pub fn prove_quad_poly_mod32_equiv_brute_force(
    h: &QuadZ32DeciderHashes,
    p: &QuadZ32Expr,
    q: &QuadZ32Expr,
) -> Result<DeciderProofArtifact, DeciderError> {
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let b = a.ty_bool();
    let u = a.ty_u32();
    let ft = a.ty_fun(u, u);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);
    let cases_c = mk_z32_cases_schema(&mut a);
    let eq_unf_concl = {
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, u);
        let lhs = mk_c2(&mut a, C_EQUIV_Z32, vf, vg);
        let inx = mk_c1(&mut a, C_IN_Z32, vx);
        let px = a.mk_app(vf, vx);
        let qx = a.mk_app(vg, vx);
        let eq = a.mk_eq_typed(u, px, qx);
        let imp = mk_c_imp(&mut a, inx, eq);
        let rhs = mk_c_forall(&mut a, 2, u, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let vx = a.mk_fvar(0, u);
    let pred = {
        let px = a.mk_app(p_lam, vx);
        let qx = a.mk_app(q_lam, vx);
        let eq = a.mk_eq_typed(u, px, qx);
        mk_lam(&mut a, 0, u, eq)
    };

    let mut tp = TheoryProof::new(&mut a);
    let r_cases = tp.ref_thm_concl(h.z32_cases, cases_c);
    let ev = QuadZ32EvalCtx::new(&mut tp, h);

    let mut first_err: Option<DeciderError> = None;
    let all_p = apply_z32_cases(&mut tp, &h.logic, r_cases, pred, |tp, k| {
        let (sp, vp) = ev.eval_lambda_at_lit(tp, p_lam, p, k);
        let (sq, vq) = ev.eval_lambda_at_lit(tp, q_lam, q, k);
        if vp != vq && first_err.is_none() {
            first_err = Some(DeciderError::NotEquivalent {
                fragment: FragmentKind::QuadPolyMod32,
                counterexample_input: k,
                lhs_val: vp,
                rhs_val: vq,
            });
        }
        let sq_s = tp.sym(sq);
        tp.trans(sp, sq_s)
    });
    if let Some(err) = first_err {
        return Err(err);
    }

    let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
    let a_inx = tp.assume(in_x);
    let f_x = tp.forall_elim(&h.logic, all_p, vx);
    let app_x = tp.mp(&h.logic, f_x, a_inx);
    let bx = tp.beta(pred, vx);
    let body_x = tp.eq_mp(bx, app_x);
    let imp_x = tp.disch(&h.logic, in_x, body_x);
    let all_x = tp.forall_intro(&h.logic, 0, u, imp_x);
    let r_equ = tp.ref_thm_concl(h.equiv_z32_unfold, eq_unf_concl);
    let equ_pq = tp.inst_term(r_equ, vec![(0, ft, p_lam), (1, ft, q_lam)]);
    let goal = tp.eq_mp_rev(equ_pq, all_x);

    let expected_thm_hash = hash_thm_concl(tp.arena(), goal.concl)
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;
    let proof_op_count = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| DeciderError::HolError(format!("{e:?}")))?;

    Ok(DeciderProofArtifact {
        fragment: FragmentKind::QuadPolyMod32,
        strategy: "brute_force_enumeration_z32_32",
        expected_thm_hash,
        holb,
        proof_op_count,
        probes_evaluated: 32,
        cited_soundness_thm: None,
    })
}

/// Builds the three certified decision procedures from admitted `DeciderTheoryHashes`
/// and verifies every soundness theorem in `Core`.
pub fn build_certified_decision_procedures(
    core: &Core,
    h: &DeciderTheoryHashes,
) -> Result<Vec<CertifiedDecisionProcedure>, DeciderError> {
    let f1 = CertifiedDecisionProcedure {
        fragment: FragmentKind::XorAffineBv8,
        procedure_name: "xor_affine_bv8_basis9_decider".to_owned(),
        separating_probes: FragmentKind::XorAffineBv8.required_probes(),
        checker_wasm: emit_xor_affine_bv8_basis_checker_wasm()
            .map_err(|e| DeciderError::CoreError(format!("wasm emit f1: {e:?}")))?,
        soundness_thm_hash: h.bv8.xor_affine_bv8_sound,
        canonical_normalizer_thm_hash: Some(h.bv8.xor_affine_bv8_canon_sound),
    };
    let f2 = CertifiedDecisionProcedure {
        fragment: FragmentKind::QuadPolyMod32,
        procedure_name: "quad_poly_mod32_newton3_decider".to_owned(),
        separating_probes: FragmentKind::QuadPolyMod32.required_probes(),
        checker_wasm: emit_quad_poly_mod32_checker_wasm()
            .map_err(|e| DeciderError::CoreError(format!("wasm emit f2: {e:?}")))?,
        soundness_thm_hash: h.quad_z32.quad_poly_mod32_sound,
        canonical_normalizer_thm_hash: Some(h.quad_z32.quad_poly_mod32_canon_sound),
    };
    let f3 = CertifiedDecisionProcedure {
        fragment: FragmentKind::MaskXorBv8,
        procedure_name: "mask_xor_bv8_extremal2_decider".to_owned(),
        separating_probes: FragmentKind::MaskXorBv8.required_probes(),
        checker_wasm: emit_mask_xor_bv8_checker_wasm()
            .map_err(|e| DeciderError::CoreError(format!("wasm emit f3: {e:?}")))?,
        soundness_thm_hash: h.bv8.mask_xor_bv8_sound,
        canonical_normalizer_thm_hash: None,
    };

    for proc in [&f1, &f2, &f3] {
        verify_certified_procedure_in_core(core, proc)?;
    }
    Ok(vec![f1, f2, f3])
}

/// Admits a `DeciderProofArtifact` cleanly into `Core` under `Relationship::Theorem`
/// (reusing an existing ledger entry if the exact theorem is already present).
pub fn admit_decider_proof_artifact(
    core: &mut Core,
    art: &DeciderProofArtifact,
) -> Result<(Hash, bool), DeciderError> {
    if let Some(existing) = core
        .entries_by_thm(&art.expected_thm_hash)
        .into_iter()
        .find(|e| e.relationship == Relationship::Theorem)
    {
        return Ok((existing.thm_hash, true));
    }
    let entry = core
        .admit(&art.holb, Relationship::Theorem)
        .map_err(|e| DeciderError::CoreError(e.to_string()))?;
    if entry.thm_hash != art.expected_thm_hash {
        return Err(DeciderError::CoreError(format!(
            "admitted hash mismatch: expected {}, got {}",
            to_hex(&art.expected_thm_hash),
            to_hex(&entry.thm_hash)
        )));
    }
    Ok((entry.thm_hash, false))
}

#[cfg(test)]
mod tests {
    use super::*;
    use archive_theories::deciders::admit_decider_theories;

    #[test]
    fn certified_deciders_match_brute_force_hashes_and_beat_proof_ops() {
        let mut core = Core::in_memory();
        let h = admit_decider_theories(&mut core).expect("admit decider theories");
        let procs = build_certified_decision_procedures(&core, &h).expect("build procs");
        let f1_proc = &procs[0];
        let f2_proc = &procs[1];
        let f3_proc = &procs[2];

        // Fragment 1: XOR-affine Bit8 (Gray-code prefix XOR identity)
        let g1 = Bv8Expr::xor(Bv8Expr::var(), Bv8Expr::shr1(Bv8Expr::var()));
        let f1_lhs = Bv8Expr::xor(
            Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
            Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
        );
        let f1_rhs = Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(g1)));
        let cert1 = prove_xor_affine_bv8_equiv_certified(&core, &h.bv8, f1_proc, &f1_lhs, &f1_rhs)
            .expect("cert1");
        let bf1 = prove_bv8_equiv_brute_force(&h.bv8, &f1_lhs, &f1_rhs).expect("bf1");
        assert_eq!(cert1.expected_thm_hash, bf1.expected_thm_hash);
        assert!(
            bf1.proof_op_count > cert1.proof_op_count * 4,
            "expected >4x ProofOp savings on F1: cert={} bf={}",
            cert1.proof_op_count,
            bf1.proof_op_count
        );
        let (h1, _) = admit_decider_proof_artifact(&mut core, &cert1).expect("admit cert1");
        assert_eq!(h1, cert1.expected_thm_hash);

        // Also admit brute force in a separate fresh Core to verify bf1 .holb is valid too!
        let mut core_bf = Core::in_memory();
        let h_bf = admit_decider_theories(&mut core_bf).expect("admit bf");
        assert_eq!(h_bf.bv8.xor_affine_bv8_sound, h.bv8.xor_affine_bv8_sound);
        let (h1_bf, _) = admit_decider_proof_artifact(&mut core_bf, &bf1).expect("admit bf1");
        assert_eq!(h1_bf, h1);

        // Fragment 2: Quadratic mod 32 zero-divisor identity `16 * (x * (x - 1)) == 0 (mod 32)`
        let f2_lhs = QuadZ32Expr::mul(
            QuadZ32Expr::constant(16),
            QuadZ32Expr::mul(
                QuadZ32Expr::var(),
                QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(1)),
            ),
        );
        let f2_rhs = QuadZ32Expr::quad_canon(0, 0, 0);
        let cert2 =
            prove_quad_poly_mod32_equiv_certified(&core, &h.quad_z32, f2_proc, &f2_lhs, &f2_rhs)
                .expect("cert2");
        let bf2 =
            prove_quad_poly_mod32_equiv_brute_force(&h.quad_z32, &f2_lhs, &f2_rhs).expect("bf2");
        assert_eq!(cert2.expected_thm_hash, bf2.expected_thm_hash);
        assert!(
            bf2.proof_op_count > cert2.proof_op_count * 3,
            "expected >3x ProofOp savings on F2: cert={} bf={}",
            cert2.proof_op_count,
            bf2.proof_op_count
        );
        let (h2, _) = admit_decider_proof_artifact(&mut core, &cert2).expect("admit cert2");
        let (h2_bf, _) = admit_decider_proof_artifact(&mut core_bf, &bf2).expect("admit bf2");
        assert_eq!(h2, h2_bf);

        // Fragment 3: Mask-XOR Bit8 (2 extremal probes)
        let f3_lhs = Bv8Expr::xor(
            Bv8Expr::and_mask(
                Bv8Expr::xor(
                    Bv8Expr::and_mask(Bv8Expr::var(), 0xF3),
                    Bv8Expr::constant(0x5A),
                ),
                0x3F,
            ),
            Bv8Expr::constant(0xC3),
        );
        let f3_rhs = Bv8Expr::xor(
            Bv8Expr::and_mask(Bv8Expr::var(), 0x33),
            Bv8Expr::constant(0xD9),
        );
        let cert3 = prove_mask_xor_bv8_equiv_certified(&core, &h.bv8, f3_proc, &f3_lhs, &f3_rhs)
            .expect("cert3");
        let bf3 = prove_bv8_equiv_brute_force(&h.bv8, &f3_lhs, &f3_rhs).expect("bf3");
        assert_eq!(cert3.expected_thm_hash, bf3.expected_thm_hash);
        assert!(
            bf3.proof_op_count > cert3.proof_op_count * 10,
            "expected >10x ProofOp savings on F3: cert={} bf={}",
            cert3.proof_op_count,
            bf3.proof_op_count
        );
        let (h3, _) = admit_decider_proof_artifact(&mut core, &cert3).expect("admit cert3");
        let (h3_bf, _) = admit_decider_proof_artifact(&mut core_bf, &bf3).expect("admit bf3");
        assert_eq!(h3, h3_bf);

        // Check standalone Wasm checkers run cleanly on canonical inputs
        let wasm_f2 = emit_quad_poly_mod32_checker_wasm().expect("wasm_f2");
        assert_eq!(
            run_fragment_checker_wasm(&wasm_f2, pack_quad_z32_pair(1, 2, 3, 1, 2, 3), 10_000)
                .expect("run f2 eq")
                .0,
            VmOutcome::Ok(Some(Val::I32(1)))
        );
        assert_eq!(
            run_fragment_checker_wasm(&wasm_f2, pack_quad_z32_pair(1, 2, 3, 1, 2, 4), 10_000)
                .expect("run f2 neq")
                .0,
            VmOutcome::Ok(Some(Val::I32(0)))
        );
    }
}
