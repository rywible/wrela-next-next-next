//! Certified HOL-W decision-procedure theories and soundness theorems (PR-29).
//!
//! Strictly enforces the two-artifact separation:
//! - **Artifact 1 (untrusted):** fast Rust / DetWasm fragment deciders & proof
//!   generators live outside `archive/theories/` (`archive/provers/`, `archive/checkers/`).
//! - **Artifact 2 (`core/`-admitted HOL-W soundness theorems, THIS module):**
//!   ordinary closed `.holb` theorems admitted using ONLY `ALLOWED_FOUNDATIONAL_AXIOMS`
//!   and the existing 15 `ProofOp` variants, proving for each fragment `F`:
//!   `∀ p q. IN_FRAGMENT_F(p) ∧ IN_FRAGMENT_F(q) ∧ CHECK_COND_C(p, q) ==> EQUIV_F(p, q)`.
//!
//! Three genuinely distinct certified mathematical fragments are formalized:
//! 1. **Fragment 1 (`xor_affine_bv8`):** 8-bit GF(2) XOR-affine bit-vector maps
//!    `f(x) = A x ^ c` over `Bit8 = Bool^8` (domain size 256), decided via the
//!    minimal 9-element basis `{0, e_0, ..., e_7}` plus canonical `(A, c)`
//!    normal-form reduction (`xor_affine_bv8_sound`, `xor_affine_bv8_canon_sound`),
//!    together with formal HOL-W negative refutation theorems for the out-of-fragment
//!    impostor `x == 3` (`impostor_eq3_not_xor_affine`) and undersized basis
//!    missing `e_3` (`undersized_no_e3_not_sound`).
//! 2. **Fragment 2 (`quad_poly_mod32`):** Degree-<=2 modular polynomials over
//!    `Z/32Z` built directly on `CONST_WASM_STEP` (`I32Add`, `I32Sub`, `I32Mul`,
//!    `I32And`, `I32ShrU`; domain size 32), decided via the minimal 3-probe Newton
//!    separating set `{0, 1, 2}` plus canonical Newton-interpolation normal form
//!    (`quad_poly_mod32_sound`, `quad_poly_mod32_canon_sound`).
//! 3. **Fragment 3 (`mask_xor_bv8`):** 8-bit bitwise masked-AND-XOR maps
//!    `f(x) = (x & m) ^ c` over `Bit8` (domain size 256), decided via the minimal
//!    2-probe extremal separating set `{0x00, 0xFF}` (`mask_xor_bv8_sound`).
//!
//! Zero new `ProofOp` variants, zero new axiom bits, and zero dependency on
//! `archive-optimizers` or `archive-discovery`.

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, TermId, TermKind, TypeId, CONST_WASM_STEP,
};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, C_AND};

use crate::logic::{
    admit_logic, admit_or_reuse_def_const, mk_app2, mk_app_many, mk_c_cond, mk_c_exists,
    mk_c_false, mk_c_forall, mk_c_not, mk_c_or, mk_forall_many, mk_fst, mk_lam, mk_lam_many,
    mk_pair, mk_snd, register_logic_sigs, ty_pair, LogicHashes, Step, TheoryArena, TheoryProof,
    C_COND, C_FST, C_PAIR, C_SND,
};

// ============================================================================
// Dedicated Constant ID Block (`0x3009_0000..=0x3009_01FF`)
// ============================================================================

// Fragment 1 (`xor_affine_bv8`) & Fragment 3 (`mask_xor_bv8`) over `Bit8 = Bool^8`
pub const C_BXOR: u32 = 0x3009_0001;
pub const C_BV2_XOR: u32 = 0x3009_0002;
pub const C_BV4_XOR: u32 = 0x3009_0003;
pub const C_BV8_XOR: u32 = 0x3009_0004;
pub const C_BV2_AND: u32 = 0x3009_0005;
pub const C_BV4_AND: u32 = 0x3009_0006;
pub const C_BV8_AND: u32 = 0x3009_0007;
pub const C_BV8_SHL1: u32 = 0x3009_0008;
pub const C_BV8_SHR1: u32 = 0x3009_0009;
pub const C_BV8_ROTL1: u32 = 0x3009_000A;
pub const C_BV8_SWAP_NIBBLES: u32 = 0x3009_000B;
pub const C_BV8_EQ_CONST: u32 = 0x3009_000C;

pub const C_BV8_ZERO: u32 = 0x3009_0010;
pub const C_BV8_E0: u32 = 0x3009_0011;
pub const C_BV8_E1: u32 = 0x3009_0012;
pub const C_BV8_E2: u32 = 0x3009_0013;
pub const C_BV8_E3: u32 = 0x3009_0014;
pub const C_BV8_E4: u32 = 0x3009_0015;
pub const C_BV8_E5: u32 = 0x3009_0016;
pub const C_BV8_E6: u32 = 0x3009_0017;
pub const C_BV8_E7: u32 = 0x3009_0018;
pub const C_BV8_ALL_ONES: u32 = 0x3009_0019;

pub const C_EQUIV_BV8: u32 = 0x3009_0020;
pub const C_IN_XOR_AFFINE_BV8: u32 = 0x3009_0021;
pub const C_AGREES_XOR_BASIS_BV8: u32 = 0x3009_0022;
pub const C_XOR_AFFINE_CANON_BV8: u32 = 0x3009_0023;
pub const C_AGREES_XOR_UNDERSIZED_NO_E3: u32 = 0x3009_0024;
pub const C_IN_MASK_XOR_BV8: u32 = 0x3009_0025;
pub const C_AGREES_EXTREMAL_BV8: u32 = 0x3009_0026;

/// Ordered constant IDs for the 9 canonical GF(2)^8 basis probes `{0, e_0, ..., e_7}`.
pub const BV8_BASIS_CONSTS: [u32; 9] = [
    C_BV8_ZERO,
    C_BV8_E0,
    C_BV8_E1,
    C_BV8_E2,
    C_BV8_E3,
    C_BV8_E4,
    C_BV8_E5,
    C_BV8_E6,
    C_BV8_E7,
];

/// Concrete numeric values corresponding to `BV8_BASIS_CONSTS`.
pub const BV8_BASIS_VALUES: [u8; 9] = [0, 1, 2, 4, 8, 16, 32, 64, 128];

// Fragment 2 (`quad_poly_mod32`) over `Z/32Z` on `TY_U32` (`CONST_WASM_STEP`)
pub const C_IN_Z32: u32 = 0x3009_0100;
pub const C_Z32_ADD: u32 = 0x3009_0101;
pub const C_Z32_SUB: u32 = 0x3009_0102;
pub const C_Z32_MUL: u32 = 0x3009_0103;
pub const C_Z32_NEG: u32 = 0x3009_0104;
pub const C_Z32_SUC: u32 = 0x3009_0105;
pub const C_Z32_TRI: u32 = 0x3009_0106;
pub const C_QUAD_EVAL_Z32: u32 = 0x3009_0107;
pub const C_QUAD_INTERP_Z32: u32 = 0x3009_0108;

pub const C_EQUIV_Z32: u32 = 0x3009_0110;
pub const C_IN_LIN_Z32: u32 = 0x3009_0111;
pub const C_IN_QUAD_Z32: u32 = 0x3009_0112;
pub const C_AGREES_012_Z32: u32 = 0x3009_0113;

/// Separating probes `{0, 1, 2}` for degree-<=2 polynomials over `Z/32Z`.
pub const QUAD_Z32_PROBES: [u32; 3] = [0, 1, 2];

// ============================================================================
// Admitted Hash Catalogs
// ============================================================================

/// Admitted HOL-W theorem hashes for Fragment 1 (`xor_affine_bv8`) and
/// Fragment 3 (`mask_xor_bv8`) over `Bit8 = Bool^8`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Bv8DeciderHashes {
    pub logic: LogicHashes,

    // 1-bit XOR & AND laws
    pub bxor_def: Hash,
    pub bxor_unfold: Hash,
    pub bxor_tt: Hash,
    pub bxor_tf: Hash,
    pub bxor_ft: Hash,
    pub bxor_ff: Hash,
    pub bxor_zero_l: Hash,
    pub bxor_zero_r: Hash,
    pub bxor_self: Hash,
    pub bxor_comm: Hash,
    pub bxor_assoc: Hash,
    pub bxor_cancel_r: Hash,
    pub band_bxor_distrib: Hash,
    pub band_false_l: Hash,
    pub band_true_l: Hash,
    pub band_assoc: Hash,
    pub band_comm: Hash,

    // Bit2 / Bit4 / Bit8 defs & schematic bit-unfold theorems (1-op InstTerm evaluators!)
    pub bv2_xor_def: Hash,
    pub bv4_xor_def: Hash,
    pub bv8_xor_def: Hash,
    pub bv2_and_def: Hash,
    pub bv4_and_def: Hash,
    pub bv8_and_def: Hash,
    pub bv8_shl1_def: Hash,
    pub bv8_shr1_def: Hash,
    pub bv8_rotl1_def: Hash,
    pub bv8_swap_nibbles_def: Hash,
    pub bv8_eq_const_def: Hash,
    pub bv8_eq_const_unfold: Hash,

    pub bv8_zero_def: Hash,
    pub bv8_e_defs: [Hash; 8],
    pub bv8_all_ones_def: Hash,

    pub bv2_xor_pair: Hash,
    pub bv4_xor_pair: Hash,
    pub bv8_xor_pair: Hash,
    pub bv8_xor_unfold_bits: Hash,
    pub bv2_and_pair: Hash,
    pub bv4_and_pair: Hash,
    pub bv8_and_pair: Hash,
    pub bv8_and_unfold_bits: Hash,
    pub bv8_shl1_unfold_bits: Hash,
    pub bv8_shr1_unfold_bits: Hash,
    pub bv8_rotl1_unfold_bits: Hash,
    pub bv8_swap_nibbles_unfold_bits: Hash,

    // Algebraic Bit8 laws (lifted via Bit2 -> Bit4 -> Bit8, zero 256-case split!)
    pub bv8_xor_zero_l: Hash,
    pub bv8_xor_zero_r: Hash,
    pub bv8_xor_self: Hash,
    pub bv8_xor_comm: Hash,
    pub bv8_xor_assoc: Hash,
    pub bv8_xor_cancel_r: Hash,
    pub bv8_and_zero_l: Hash,
    pub bv8_and_ones_l: Hash,
    pub bv8_and_assoc: Hash,
    pub bv8_and_xor_distrib: Hash,
    pub bv8_shl1_xor_distrib: Hash,
    pub bv8_shr1_xor_distrib: Hash,
    pub bv8_rotl1_xor_distrib: Hash,
    pub bv8_swap_nibbles_xor_distrib: Hash,
    pub bv8_basis_decomp: Hash,

    // Fragment predicates & soundness theorems
    pub equiv_bv8_def: Hash,
    pub equiv_bv8_unfold: Hash,
    pub in_xor_affine_bv8_def: Hash,
    pub in_xor_affine_bv8_unfold: Hash,
    pub agrees_xor_basis_bv8_def: Hash,
    pub agrees_xor_basis_bv8_unfold: Hash,
    pub xor_affine_canon_bv8_def: Hash,
    pub xor_affine_canon_bv8_unfold: Hash,
    pub agrees_xor_undersized_no_e3_def: Hash,
    pub agrees_xor_undersized_no_e3_unfold: Hash,
    pub in_mask_xor_bv8_def: Hash,
    pub in_mask_xor_bv8_unfold: Hash,
    pub agrees_extremal_bv8_def: Hash,
    pub agrees_extremal_bv8_unfold: Hash,

    /// Artifact 2 Soundness Theorem (Fragment 1):
    /// `⊢ ∀ p q. (IN_XOR_AFFINE_BV8 p ∧ IN_XOR_AFFINE_BV8 q ∧ AGREES_XOR_BASIS_BV8 p q) ==> EQUIV_BV8 p q`
    pub xor_affine_bv8_sound: Hash,
    /// Canonical XOR-affine `(A, c)` normal-form soundness theorem:
    /// `⊢ ∀ p. IN_XOR_AFFINE_BV8 p ==> EQUIV_BV8 p (XOR_AFFINE_CANON_BV8 (p 0) (p e0 ^ p 0) ...)`
    pub xor_affine_bv8_canon_sound: Hash,

    // Compositional closure lemmas for `IN_XOR_AFFINE_BV8`
    pub xor_affine_id: Hash,
    pub xor_affine_const: Hash,
    pub xor_affine_xor: Hash,
    pub xor_affine_and_mask: Hash,
    pub xor_affine_shl1: Hash,
    pub xor_affine_shr1: Hash,
    pub xor_affine_rotl1: Hash,
    pub xor_affine_swap_nibbles: Hash,
    pub xor_affine_compose: Hash,

    /// Artifact 2 Soundness Theorem (Fragment 3):
    /// `⊢ ∀ p q. (IN_MASK_XOR_BV8 p ∧ IN_MASK_XOR_BV8 q ∧ AGREES_EXTREMAL_BV8 p q) ==> EQUIV_BV8 p q`
    pub mask_xor_bv8_sound: Hash,

    // Compositional closure lemmas for `IN_MASK_XOR_BV8`
    pub mask_xor_id: Hash,
    pub mask_xor_const: Hash,
    pub mask_xor_and_mask: Hash,
    pub mask_xor_xor_const: Hash,
    pub mask_xor_canonical: Hash,

    // Formal HOL-W negative-control refutation theorems!
    /// `⊢ ¬ IN_XOR_AFFINE_BV8 (\x. BV8_EQ_CONST (lit 3) x)`
    pub impostor_eq3_not_xor_affine: Hash,
    /// `⊢ ¬ (∀ p q. (IN_XOR_AFFINE_BV8 p ∧ IN_XOR_AFFINE_BV8 q ∧ AGREES_XOR_UNDERSIZED_NO_E3 p q) ==> EQUIV_BV8 p q)`
    pub undersized_no_e3_not_sound: Hash,
}

/// Admitted HOL-W theorem hashes for Fragment 2 (`quad_poly_mod32`) over `Z/32Z` (`WASM_STEP`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuadZ32DeciderHashes {
    pub logic: LogicHashes,

    pub in_z32_def: Hash,
    pub in_z32_packed: Hash,
    pub z32_cases: Hash,
    pub z32_ind: Hash,

    pub z32_add_def: Hash,
    pub z32_add_unfold: Hash,
    pub z32_sub_def: Hash,
    pub z32_sub_unfold: Hash,
    pub z32_mul_def: Hash,
    pub z32_mul_unfold: Hash,
    pub z32_neg_def: Hash,
    pub z32_neg_unfold: Hash,
    pub z32_suc_def: Hash,
    pub z32_suc_unfold: Hash,
    pub z32_tri_def: Hash,
    pub z32_tri_unfold: Hash,
    pub quad_eval_z32_def: Hash,
    pub quad_eval_z32_unfold: Hash,
    pub quad_interp_z32_def: Hash,
    pub quad_interp_z32_unfold: Hash,

    // Z/32Z commutative ring laws & triangular-number identity
    pub z32_suc_in: Hash,
    pub z32_neg_in: Hash,
    pub z32_tri_in: Hash,
    pub z32_add_zero_r: Hash,
    pub z32_add_zero_l: Hash,
    pub z32_add_suc_r: Hash,
    pub z32_add_in: Hash,
    pub z32_add_suc_l: Hash,
    pub z32_add_comm: Hash,
    pub z32_add_assoc: Hash,
    pub z32_add_neg_r: Hash,
    pub z32_sub_eq_add_neg: Hash,
    pub z32_sub_in: Hash,
    pub z32_sub_cancel_add: Hash,
    pub z32_mul_zero_r: Hash,
    pub z32_mul_zero_l: Hash,
    pub z32_mul_one_r: Hash,
    pub z32_mul_suc_r: Hash,
    pub z32_mul_in: Hash,
    pub z32_mul_suc_l: Hash,
    pub z32_mul_comm: Hash,
    pub z32_mul_distrib_l: Hash,
    pub z32_mul_distrib_r: Hash,
    pub z32_mul_assoc: Hash,
    pub z32_tri_double: Hash,

    // Fragment predicates & soundness theorems
    pub equiv_z32_def: Hash,
    pub equiv_z32_unfold: Hash,
    pub in_lin_z32_def: Hash,
    pub in_lin_z32_unfold: Hash,
    pub in_quad_z32_def: Hash,
    pub in_quad_z32_unfold: Hash,
    pub agrees_012_z32_def: Hash,
    pub agrees_012_z32_unfold: Hash,

    pub quad_interp_z32: Hash,
    /// Artifact 2 Soundness Theorem (Fragment 2):
    /// `⊢ ∀ p q. (IN_QUAD_Z32 p ∧ IN_QUAD_Z32 q ∧ AGREES_012_Z32 p q) ==> EQUIV_Z32 p q`
    pub quad_poly_mod32_sound: Hash,
    /// Canonical Newton-interpolation normal-form soundness theorem:
    /// `⊢ ∀ p. IN_QUAD_Z32 p ==> EQUIV_Z32 p (\x. QUAD_INTERP_Z32 (p 0) (p 1) (p 2) x)`
    pub quad_poly_mod32_canon_sound: Hash,

    // Compositional closure lemmas for `IN_LIN_Z32` and `IN_QUAD_Z32`
    pub lin_z32_const: Hash,
    pub lin_z32_id: Hash,
    pub lin_z32_add: Hash,
    pub lin_z32_sub: Hash,
    pub lin_z32_scale: Hash,
    pub lin_to_quad_z32: Hash,
    pub quad_z32_canonical: Hash,
    pub quad_z32_add: Hash,
    pub quad_z32_sub: Hash,
    pub quad_z32_scale: Hash,
    pub quad_z32_mul_lin_lin: Hash,
}

/// Combined catalog of all PR-29 certified decision-procedure theories.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeciderTheoryHashes {
    pub bv8: Bv8DeciderHashes,
    pub quad_z32: QuadZ32DeciderHashes,
}

// ============================================================================
// Type, Term & Signature Helpers
// ============================================================================

fn ty_bool_mut(a: &mut HolArena) -> TypeId {
    a.ty_bool()
}

pub fn ty_bit2(a: &mut HolArena) -> TypeId {
    let b = a.ty_bool();
    ty_pair(a, b, b)
}

pub fn ty_bit4(a: &mut HolArena) -> TypeId {
    let t2 = ty_bit2(a);
    ty_pair(a, t2, t2)
}

pub fn ty_bit8(a: &mut HolArena) -> TypeId {
    let t4 = ty_bit4(a);
    ty_pair(a, t4, t4)
}

pub fn mk_bool_lit(a: &mut HolArena, v: bool) -> TermId {
    if v {
        mk_c_true(a)
    } else {
        mk_c_false(a)
    }
}

pub fn mk_bv2_pair(a: &mut HolArena, b0: TermId, b1: TermId) -> TermId {
    let b = a.ty_bool();
    mk_pair(a, b, b, b0, b1)
}

pub fn mk_bv4_pair(a: &mut HolArena, lo: TermId, hi: TermId) -> TermId {
    let t2 = ty_bit2(a);
    mk_pair(a, t2, t2, lo, hi)
}

pub fn mk_bv8_pair(a: &mut HolArena, lo: TermId, hi: TermId) -> TermId {
    let t4 = ty_bit4(a);
    mk_pair(a, t4, t4, lo, hi)
}

pub fn mk_bv8_from_bits(a: &mut HolArena, bits: [TermId; 8]) -> TermId {
    let p01 = mk_bv2_pair(a, bits[0], bits[1]);
    let p23 = mk_bv2_pair(a, bits[2], bits[3]);
    let p45 = mk_bv2_pair(a, bits[4], bits[5]);
    let p67 = mk_bv2_pair(a, bits[6], bits[7]);
    let lo = mk_bv4_pair(a, p01, p23);
    let hi = mk_bv4_pair(a, p45, p67);
    mk_bv8_pair(a, lo, hi)
}

pub fn mk_bv8_lit(a: &mut HolArena, val: u8) -> TermId {
    let bits = core::array::from_fn(|i| mk_bool_lit(a, ((val >> i) & 1) != 0));
    mk_bv8_from_bits(a, bits)
}

pub fn mk_bv8_bit_extract(a: &mut HolArena, x: TermId, idx: usize) -> TermId {
    let b = a.ty_bool();
    let t2 = ty_bit2(a);
    let t4 = ty_bit4(a);
    let nib = if idx < 4 {
        mk_fst(a, t4, t4, x)
    } else {
        mk_snd(a, t4, t4, x)
    };
    let pair = if (idx & 2) == 0 {
        mk_fst(a, t2, t2, nib)
    } else {
        mk_snd(a, t2, t2, nib)
    };
    if (idx & 1) == 0 {
        mk_fst(a, b, b, pair)
    } else {
        mk_snd(a, b, b, pair)
    }
}

pub fn mk_wasm_step_u32(a: &mut HolArena, op: SymbolicAluOp, lhs: TermId, rhs: TermId) -> TermId {
    let c = a.mk_const0(CONST_WASM_STEP);
    let op_lit = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    let t1 = a.mk_app(c, op_lit);
    let t2 = a.mk_app(t1, lhs);
    a.mk_app(t2, rhs)
}

pub fn mk_c1(a: &mut HolArena, cid: u32, x: TermId) -> TermId {
    let c = a.mk_const0(cid);
    a.mk_app(c, x)
}

pub fn mk_c2(a: &mut HolArena, cid: u32, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(cid);
    mk_app2(a, c, x, y)
}

/// Registers all constant signatures for `archive/theories/src/deciders.rs`.
pub fn register_decider_sigs(arena: &mut TheoryArena) {
    register_logic_sigs(arena);
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    let t2 = ty_bit2(arena);
    let t2_bin = {
        let f = arena.ty_fun(t2, t2);
        arena.ty_fun(t2, f)
    };
    let t4 = ty_bit4(arena);
    let t4_bin = {
        let f = arena.ty_fun(t4, t4);
        arena.ty_fun(t4, f)
    };
    let t8 = ty_bit8(arena);
    let t8_un = arena.ty_fun(t8, t8);
    let t8_bin = arena.ty_fun(t8, t8_un);
    let t8_pred = arena.ty_fun(t8_un, b);
    let t8_rel = arena.ty_fun(t8_un, t8_pred);
    let mut canon_ty = t8_un;
    for _ in 0..9 {
        canon_ty = arena.ty_fun(t8, canon_ty);
    }

    arena
        .consts
        .entry(C_BXOR)
        .or_insert(ConstSig { ty_arity: 0, ty: bbb });
    arena
        .consts
        .entry(C_BV2_XOR)
        .or_insert(ConstSig { ty_arity: 0, ty: t2_bin });
    arena
        .consts
        .entry(C_BV4_XOR)
        .or_insert(ConstSig { ty_arity: 0, ty: t4_bin });
    arena
        .consts
        .entry(C_BV8_XOR)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_bin });
    arena
        .consts
        .entry(C_BV2_AND)
        .or_insert(ConstSig { ty_arity: 0, ty: t2_bin });
    arena
        .consts
        .entry(C_BV4_AND)
        .or_insert(ConstSig { ty_arity: 0, ty: t4_bin });
    arena
        .consts
        .entry(C_BV8_AND)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_bin });
    for cid in [C_BV8_SHL1, C_BV8_SHR1, C_BV8_ROTL1, C_BV8_SWAP_NIBBLES] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: t8_un });
    }
    arena
        .consts
        .entry(C_BV8_EQ_CONST)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_bin });

    for cid in [
        C_BV8_ZERO,
        C_BV8_E0,
        C_BV8_E1,
        C_BV8_E2,
        C_BV8_E3,
        C_BV8_E4,
        C_BV8_E5,
        C_BV8_E6,
        C_BV8_E7,
        C_BV8_ALL_ONES,
    ] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: t8 });
    }

    arena
        .consts
        .entry(C_EQUIV_BV8)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_rel });
    arena
        .consts
        .entry(C_IN_XOR_AFFINE_BV8)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_pred });
    arena
        .consts
        .entry(C_AGREES_XOR_BASIS_BV8)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_rel });
    arena
        .consts
        .entry(C_XOR_AFFINE_CANON_BV8)
        .or_insert(ConstSig { ty_arity: 0, ty: canon_ty });
    arena
        .consts
        .entry(C_AGREES_XOR_UNDERSIZED_NO_E3)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_rel });
    arena
        .consts
        .entry(C_IN_MASK_XOR_BV8)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_pred });
    arena
        .consts
        .entry(C_AGREES_EXTREMAL_BV8)
        .or_insert(ConstSig { ty_arity: 0, ty: t8_rel });

    // Z/32Z signatures
    let u = arena.ty_u32();
    let u_b = arena.ty_fun(u, b);
    let u_un = arena.ty_fun(u, u);
    let u_bin = arena.ty_fun(u, u_un);
    let u_4 = {
        let f2 = arena.ty_fun(u, u_bin);
        arena.ty_fun(u, f2)
    };
    let ufn_pred = arena.ty_fun(u_un, b);
    let ufn_rel = arena.ty_fun(u_un, ufn_pred);

    arena
        .consts
        .entry(C_IN_Z32)
        .or_insert(ConstSig { ty_arity: 0, ty: u_b });
    for cid in [C_Z32_ADD, C_Z32_SUB, C_Z32_MUL] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: u_bin });
    }
    for cid in [C_Z32_NEG, C_Z32_SUC, C_Z32_TRI] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: u_un });
    }
    for cid in [C_QUAD_EVAL_Z32, C_QUAD_INTERP_Z32] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: u_4 });
    }
    arena
        .consts
        .entry(C_EQUIV_Z32)
        .or_insert(ConstSig { ty_arity: 0, ty: ufn_rel });
    arena
        .consts
        .entry(C_IN_LIN_Z32)
        .or_insert(ConstSig { ty_arity: 0, ty: ufn_pred });
    arena
        .consts
        .entry(C_IN_QUAD_Z32)
        .or_insert(ConstSig { ty_arity: 0, ty: ufn_pred });
    arena
        .consts
        .entry(C_AGREES_012_Z32)
        .or_insert(ConstSig { ty_arity: 0, ty: ufn_rel });
}

fn admit_or_reuse_thm(
    core: &mut Core,
    build: impl FnOnce() -> Result<(Hash, Vec<u8>), CoreError>,
) -> Result<Hash, CoreError> {
    let (expected, holb) = build()?;
    if core
        .by_thm(&expected)
        .is_some_and(|e| e.relationship == Relationship::Theorem)
    {
        return Ok(expected);
    }
    let entry = core.admit(&holb, Relationship::Theorem)?;
    debug_assert_eq!(entry.thm_hash, expected);
    Ok(entry.thm_hash)
}

fn admit_or_reuse_unfold_eq(
    core: &mut Core,
    const_id: u32,
    def_hash: Hash,
    arg_tys_fn: impl Fn(&mut HolArena) -> Vec<TypeId>,
    build_rhs: impl Fn(&mut HolArena) -> TermId,
) -> Result<Hash, CoreError> {
    admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let rhs = build_rhs(&mut a);
        let rhs_ty = a.type_of_mut(rhs)?;
        let lhs = a.mk_const0(const_id);
        let def_concl = a.mk_eq_typed(rhs_ty, lhs, rhs);
        let arg_tys = arg_tys_fn(&mut a);
        let vars: Vec<_> = arg_tys
            .iter()
            .enumerate()
            .map(|(i, &ty)| a.mk_fvar(i as u32, ty))
            .collect();
        let mut tp = TheoryProof::new(&mut a);
        let def_step = tp.ref_thm_concl(def_hash, def_concl);
        let goal = tp.unfold_const_app(def_step, &vars);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })
}

// ============================================================================
// Definition RHS Builders
// ============================================================================

pub fn mk_bxor_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let va = a.mk_fvar(0, b);
    let vb = a.mk_fvar(1, b);
    let nb = mk_c_not(a, vb);
    let body = mk_c_cond(a, b, va, nb, vb);
    mk_lam_many(a, &[(0, b), (1, b)], body)
}

fn mk_pair_binop_rhs(a: &mut HolArena, elem_ty: TypeId, elem_op: u32) -> TermId {
    let pt = ty_pair(a, elem_ty, elem_ty);
    let vx = a.mk_fvar(0, pt);
    let vy = a.mk_fvar(1, pt);
    let lx = mk_fst(a, elem_ty, elem_ty, vx);
    let rx = mk_snd(a, elem_ty, elem_ty, vx);
    let ly = mk_fst(a, elem_ty, elem_ty, vy);
    let ry = mk_snd(a, elem_ty, elem_ty, vy);
    let fl = mk_c2(a, elem_op, lx, ly);
    let fr = mk_c2(a, elem_op, rx, ry);
    let body = mk_pair(a, elem_ty, elem_ty, fl, fr);
    mk_lam_many(a, &[(0, pt), (1, pt)], body)
}

pub fn mk_bv2_xor_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    mk_pair_binop_rhs(a, b, C_BXOR)
}

pub fn mk_bv4_xor_rhs(a: &mut HolArena) -> TermId {
    let t2 = ty_bit2(a);
    mk_pair_binop_rhs(a, t2, C_BV2_XOR)
}

pub fn mk_bv8_xor_rhs(a: &mut HolArena) -> TermId {
    let t4 = ty_bit4(a);
    mk_pair_binop_rhs(a, t4, C_BV4_XOR)
}

pub fn mk_bv2_and_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    mk_pair_binop_rhs(a, b, C_AND)
}

pub fn mk_bv4_and_rhs(a: &mut HolArena) -> TermId {
    let t2 = ty_bit2(a);
    mk_pair_binop_rhs(a, t2, C_BV2_AND)
}

pub fn mk_bv8_and_rhs(a: &mut HolArena) -> TermId {
    let t4 = ty_bit4(a);
    mk_pair_binop_rhs(a, t4, C_BV4_AND)
}

pub fn mk_bv8_shl1_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let vx = a.mk_fvar(0, t8);
    let f = mk_c_false(a);
    let bits: [TermId; 8] = [
        f,
        mk_bv8_bit_extract(a, vx, 0),
        mk_bv8_bit_extract(a, vx, 1),
        mk_bv8_bit_extract(a, vx, 2),
        mk_bv8_bit_extract(a, vx, 3),
        mk_bv8_bit_extract(a, vx, 4),
        mk_bv8_bit_extract(a, vx, 5),
        mk_bv8_bit_extract(a, vx, 6),
    ];
    let body = mk_bv8_from_bits(a, bits);
    mk_lam(a, 0, t8, body)
}

pub fn mk_bv8_shr1_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let vx = a.mk_fvar(0, t8);
    let f = mk_c_false(a);
    let bits: [TermId; 8] = [
        mk_bv8_bit_extract(a, vx, 1),
        mk_bv8_bit_extract(a, vx, 2),
        mk_bv8_bit_extract(a, vx, 3),
        mk_bv8_bit_extract(a, vx, 4),
        mk_bv8_bit_extract(a, vx, 5),
        mk_bv8_bit_extract(a, vx, 6),
        mk_bv8_bit_extract(a, vx, 7),
        f,
    ];
    let body = mk_bv8_from_bits(a, bits);
    mk_lam(a, 0, t8, body)
}

pub fn mk_bv8_rotl1_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let vx = a.mk_fvar(0, t8);
    let bits: [TermId; 8] = [
        mk_bv8_bit_extract(a, vx, 7),
        mk_bv8_bit_extract(a, vx, 0),
        mk_bv8_bit_extract(a, vx, 1),
        mk_bv8_bit_extract(a, vx, 2),
        mk_bv8_bit_extract(a, vx, 3),
        mk_bv8_bit_extract(a, vx, 4),
        mk_bv8_bit_extract(a, vx, 5),
        mk_bv8_bit_extract(a, vx, 6),
    ];
    let body = mk_bv8_from_bits(a, bits);
    mk_lam(a, 0, t8, body)
}

pub fn mk_bv8_swap_nibbles_rhs(a: &mut HolArena) -> TermId {
    let t4 = ty_bit4(a);
    let t8 = ty_bit8(a);
    let vx = a.mk_fvar(0, t8);
    let lo = mk_fst(a, t4, t4, vx);
    let hi = mk_snd(a, t4, t4, vx);
    let body = mk_bv8_pair(a, hi, lo);
    mk_lam(a, 0, t8, body)
}

pub fn mk_bv8_eq_const_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let vk = a.mk_fvar(0, t8);
    let vx = a.mk_fvar(1, t8);
    let eq = a.mk_eq_typed(t8, vx, vk);
    let e0 = a.mk_const0(C_BV8_E0);
    let z = a.mk_const0(C_BV8_ZERO);
    let body = mk_c_cond(a, t8, eq, e0, z);
    mk_lam_many(a, &[(0, t8), (1, t8)], body)
}

pub fn mk_equiv_bv8_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let fn_ty = a.ty_fun(t8, t8);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let vx = a.mk_fvar(2, t8);
    let fx = a.mk_app(vf, vx);
    let gx = a.mk_app(vg, vx);
    let eq = a.mk_eq_typed(t8, fx, gx);
    let all_x = mk_c_forall(a, 2, t8, eq);
    mk_lam_many(a, &[(0, fn_ty), (1, fn_ty)], all_x)
}

pub fn mk_in_xor_affine_bv8_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let fn_ty = a.ty_fun(t8, t8);
    let vf = a.mk_fvar(0, fn_ty);
    let vx = a.mk_fvar(1, t8);
    let vy = a.mk_fvar(2, t8);
    let xy = mk_c2(a, C_BV8_XOR, vx, vy);
    let fxy = a.mk_app(vf, xy);
    let fx = a.mk_app(vf, vx);
    let fy = a.mk_app(vf, vy);
    let z = a.mk_const0(C_BV8_ZERO);
    let f0 = a.mk_app(vf, z);
    let fx_fy = mk_c2(a, C_BV8_XOR, fx, fy);
    let rhs = mk_c2(a, C_BV8_XOR, fx_fy, f0);
    let eq = a.mk_eq_typed(t8, fxy, rhs);
    let body = mk_forall_many(a, &[(1, t8), (2, t8)], eq);
    mk_lam(a, 0, fn_ty, body)
}

fn mk_conj_right(a: &mut HolArena, items: &[TermId]) -> TermId {
    let mut iter = items.iter().rev().copied();
    let mut acc = iter.next().expect("non-empty conj");
    for item in iter {
        acc = mk_c_and(a, item, acc);
    }
    acc
}

pub fn mk_agrees_xor_basis_bv8_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let fn_ty = a.ty_fun(t8, t8);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let eqs: Vec<TermId> = BV8_BASIS_CONSTS
        .iter()
        .map(|&cid| {
            let p = a.mk_const0(cid);
            let fp = a.mk_app(vf, p);
            let gp = a.mk_app(vg, p);
            a.mk_eq_typed(t8, fp, gp)
        })
        .collect();
    let body = mk_conj_right(a, &eqs);
    mk_lam_many(a, &[(0, fn_ty), (1, fn_ty)], body)
}

pub fn mk_agrees_xor_undersized_no_e3_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let fn_ty = a.ty_fun(t8, t8);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let eqs: Vec<TermId> = BV8_BASIS_CONSTS
        .iter()
        .copied()
        .filter(|&cid| cid != C_BV8_E3)
        .map(|cid| {
            let p = a.mk_const0(cid);
            let fp = a.mk_app(vf, p);
            let gp = a.mk_app(vg, p);
            a.mk_eq_typed(t8, fp, gp)
        })
        .collect();
    let body = mk_conj_right(a, &eqs);
    mk_lam_many(a, &[(0, fn_ty), (1, fn_ty)], body)
}

pub fn mk_xor_affine_canon_bv8_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let vc = a.mk_fvar(0, t8);
    let va: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar((i + 1) as u32, t8));
    let vx = a.mk_fvar(9, t8);
    let z = a.mk_const0(C_BV8_ZERO);
    let terms: [TermId; 8] = core::array::from_fn(|i| {
        let bi = mk_bv8_bit_extract(a, vx, i);
        mk_c_cond(a, t8, bi, va[i], z)
    });
    let lo_a = mk_c2(a, C_BV8_XOR, terms[0], terms[1]);
    let lo_b = mk_c2(a, C_BV8_XOR, terms[2], terms[3]);
    let lo = mk_c2(a, C_BV8_XOR, lo_a, lo_b);
    let hi_a = mk_c2(a, C_BV8_XOR, terms[4], terms[5]);
    let hi_b = mk_c2(a, C_BV8_XOR, terms[6], terms[7]);
    let hi = mk_c2(a, C_BV8_XOR, hi_a, hi_b);
    let lin = mk_c2(a, C_BV8_XOR, lo, hi);
    let body = mk_c2(a, C_BV8_XOR, vc, lin);
    let vars: Vec<(u32, TypeId)> = (0..10).map(|i| (i, t8)).collect();
    mk_lam_many(a, &vars, body)
}

pub fn mk_in_mask_xor_bv8_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let fn_ty = a.ty_fun(t8, t8);
    let vf = a.mk_fvar(0, fn_ty);
    let vm = a.mk_fvar(1, t8);
    let vc = a.mk_fvar(2, t8);
    let vx = a.mk_fvar(3, t8);
    let fx = a.mk_app(vf, vx);
    let xm = mk_c2(a, C_BV8_AND, vx, vm);
    let rhs = mk_c2(a, C_BV8_XOR, xm, vc);
    let eq = a.mk_eq_typed(t8, fx, rhs);
    let all_x = mk_c_forall(a, 3, t8, eq);
    let ex_c = mk_c_exists(a, 2, t8, all_x);
    let ex_m = mk_c_exists(a, 1, t8, ex_c);
    mk_lam(a, 0, fn_ty, ex_m)
}

pub fn mk_agrees_extremal_bv8_rhs(a: &mut HolArena) -> TermId {
    let t8 = ty_bit8(a);
    let fn_ty = a.ty_fun(t8, t8);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let z = a.mk_const0(C_BV8_ZERO);
    let ones = a.mk_const0(C_BV8_ALL_ONES);
    let f0 = a.mk_app(vf, z);
    let g0 = a.mk_app(vg, z);
    let f1 = a.mk_app(vf, ones);
    let g1 = a.mk_app(vg, ones);
    let eq0 = a.mk_eq_typed(t8, f0, g0);
    let eq1 = a.mk_eq_typed(t8, f1, g1);
    let body = mk_c_and(a, eq0, eq1);
    mk_lam_many(a, &[(0, fn_ty), (1, fn_ty)], body)
}

// ---- Z/32Z definition RHS builders ----

fn mk_or_range(a: &mut HolArena, vx: TermId, lo: u32, hi: u32) -> TermId {
    let u = a.ty_u32();
    if lo + 1 == hi {
        let lit = a.intern_term(TermKind::U32Lit(lo));
        return a.mk_eq_typed(u, vx, lit);
    }
    let mid = (lo + hi) / 2;
    let l = mk_or_range(a, vx, lo, mid);
    let r = mk_or_range(a, vx, mid, hi);
    mk_c_or(a, l, r)
}

pub fn mk_in_z32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let body = mk_or_range(a, vx, 0, 32);
    mk_lam(a, 0, u, body)
}

pub fn mk_z32_binop_rhs(a: &mut HolArena, op: SymbolicAluOp) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let vy = a.mk_fvar(1, u);
    let raw = mk_wasm_step_u32(a, op, vx, vy);
    let mask = a.intern_term(TermKind::U32Lit(31));
    let body = mk_wasm_step_u32(a, SymbolicAluOp::I32And, raw, mask);
    mk_lam_many(a, &[(0, u), (1, u)], body)
}

pub fn mk_z32_neg_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let z = a.intern_term(TermKind::U32Lit(0));
    let raw = mk_wasm_step_u32(a, SymbolicAluOp::I32Sub, z, vx);
    let mask = a.intern_term(TermKind::U32Lit(31));
    let body = mk_wasm_step_u32(a, SymbolicAluOp::I32And, raw, mask);
    mk_lam(a, 0, u, body)
}

pub fn mk_z32_suc_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let one = a.intern_term(TermKind::U32Lit(1));
    let body = mk_c2(a, C_Z32_ADD, vx, one);
    mk_lam(a, 0, u, body)
}

pub fn mk_z32_tri_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let one = a.intern_term(TermKind::U32Lit(1));
    let mask = a.intern_term(TermKind::U32Lit(31));
    let xm1 = mk_wasm_step_u32(a, SymbolicAluOp::I32Sub, vx, one);
    let prod = mk_wasm_step_u32(a, SymbolicAluOp::I32Mul, vx, xm1);
    let half = mk_wasm_step_u32(a, SymbolicAluOp::I32ShrU, prod, one);
    let body = mk_wasm_step_u32(a, SymbolicAluOp::I32And, half, mask);
    mk_lam(a, 0, u, body)
}

pub fn mk_quad_eval_z32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vc0 = a.mk_fvar(0, u);
    let vc1 = a.mk_fvar(1, u);
    let vc2 = a.mk_fvar(2, u);
    let vx = a.mk_fvar(3, u);
    let c1x = mk_c2(a, C_Z32_MUL, vc1, vx);
    let lin = mk_c2(a, C_Z32_ADD, vc0, c1x);
    let xx = mk_c2(a, C_Z32_MUL, vx, vx);
    let c2xx = mk_c2(a, C_Z32_MUL, vc2, xx);
    let body = mk_c2(a, C_Z32_ADD, lin, c2xx);
    mk_lam_many(a, &[(0, u), (1, u), (2, u), (3, u)], body)
}

pub fn mk_quad_interp_z32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vy0 = a.mk_fvar(0, u);
    let vy1 = a.mk_fvar(1, u);
    let vy2 = a.mk_fvar(2, u);
    let vx = a.mk_fvar(3, u);
    let d1 = mk_c2(a, C_Z32_SUB, vy1, vy0);
    let y2_y1 = mk_c2(a, C_Z32_SUB, vy2, vy1);
    let d2 = mk_c2(a, C_Z32_SUB, y2_y1, d1);
    let d1x = mk_c2(a, C_Z32_MUL, d1, vx);
    let lin = mk_c2(a, C_Z32_ADD, vy0, d1x);
    let tx = mk_c1(a, C_Z32_TRI, vx);
    let d2t = mk_c2(a, C_Z32_MUL, d2, tx);
    let body = mk_c2(a, C_Z32_ADD, lin, d2t);
    mk_lam_many(a, &[(0, u), (1, u), (2, u), (3, u)], body)
}

pub fn mk_equiv_z32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let fn_ty = a.ty_fun(u, u);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let vx = a.mk_fvar(2, u);
    let in_x = mk_c1(a, C_IN_Z32, vx);
    let fx = a.mk_app(vf, vx);
    let gx = a.mk_app(vg, vx);
    let eq = a.mk_eq_typed(u, fx, gx);
    let imp = mk_c_imp(a, in_x, eq);
    let all_x = mk_c_forall(a, 2, u, imp);
    mk_lam_many(a, &[(0, fn_ty), (1, fn_ty)], all_x)
}

pub fn mk_in_lin_z32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let fn_ty = a.ty_fun(u, u);
    let vf = a.mk_fvar(0, fn_ty);
    let va0 = a.mk_fvar(1, u);
    let va1 = a.mk_fvar(2, u);
    let vx = a.mk_fvar(3, u);
    let in0 = mk_c1(a, C_IN_Z32, va0);
    let in1 = mk_c1(a, C_IN_Z32, va1);
    let inx = mk_c1(a, C_IN_Z32, vx);
    let fx = a.mk_app(vf, vx);
    let a1x = mk_c2(a, C_Z32_MUL, va1, vx);
    let rhs = mk_c2(a, C_Z32_ADD, va0, a1x);
    let eq = a.mk_eq_typed(u, fx, rhs);
    let imp = mk_c_imp(a, inx, eq);
    let all_x = mk_c_forall(a, 3, u, imp);
    let body = { let _h845 = mk_c_and(a, in1, all_x); mk_c_and(a, in0, _h845) };
    let ex1 = mk_c_exists(a, 2, u, body);
    let ex0 = mk_c_exists(a, 1, u, ex1);
    mk_lam(a, 0, fn_ty, ex0)
}

pub fn mk_in_quad_z32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let fn_ty = a.ty_fun(u, u);
    let vf = a.mk_fvar(0, fn_ty);
    let vc0 = a.mk_fvar(1, u);
    let vc1 = a.mk_fvar(2, u);
    let vc2 = a.mk_fvar(3, u);
    let vx = a.mk_fvar(4, u);
    let in0 = mk_c1(a, C_IN_Z32, vc0);
    let in1 = mk_c1(a, C_IN_Z32, vc1);
    let in2 = mk_c1(a, C_IN_Z32, vc2);
    let inx = mk_c1(a, C_IN_Z32, vx);
    let fx = a.mk_app(vf, vx);
    let qe = a.mk_const0(C_QUAD_EVAL_Z32);
    let rhs = mk_app_many(a, qe, &[vc0, vc1, vc2, vx]);
    let eq = a.mk_eq_typed(u, fx, rhs);
    let imp = mk_c_imp(a, inx, eq);
    let all_x = mk_c_forall(a, 4, u, imp);
    let body = { let _h1244 = { let _h844 = mk_c_and(a, in2, all_x); mk_c_and(a, in1, _h844) }; mk_c_and(a, in0, _h1244) };
    let ex2 = mk_c_exists(a, 3, u, body);
    let ex1 = mk_c_exists(a, 2, u, ex2);
    let ex0 = mk_c_exists(a, 1, u, ex1);
    mk_lam(a, 0, fn_ty, ex0)
}

pub fn mk_agrees_012_z32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let fn_ty = a.ty_fun(u, u);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let eqs: Vec<TermId> = QUAD_Z32_PROBES
        .iter()
        .map(|&p| {
            let lit = a.intern_term(TermKind::U32Lit(p));
            let fp = a.mk_app(vf, lit);
            let gp = a.mk_app(vg, lit);
            a.mk_eq_typed(u, fp, gp)
        })
        .collect();
    let body = mk_conj_right(a, &eqs);
    mk_lam_many(a, &[(0, fn_ty), (1, fn_ty)], body)
}

// ============================================================================
// Proof Step Helpers for `Bit8` & `Z/32Z`
// ============================================================================

fn ref_bool_and_eval(tp: &mut TheoryProof<'_>, l: &LogicHashes, a: bool, b: bool) -> Step {
    let tb = tp.arena().ty_bool();
    let la = mk_bool_lit(tp.arena_mut(), a);
    let lb = mk_bool_lit(tp.arena_mut(), b);
    let lr = mk_bool_lit(tp.arena_mut(), a && b);
    let lhs = mk_c_and(tp.arena_mut(), la, lb);
    let concl = tp.arena_mut().mk_eq_typed(tb, lhs, lr);
    let hash = match (a, b) {
        (true, true) => l.and_tt_eq,
        (true, false) => l.and_tf_eq,
        (false, true) => l.and_ft_eq,
        (false, false) => l.and_ff_eq,
    };
    tp.ref_thm_concl(hash, concl)
}

fn ref_bxor_eval(
    tp: &mut TheoryProof<'_>,
    bxor_tt: Hash,
    bxor_tf: Hash,
    bxor_ft: Hash,
    bxor_ff: Hash,
    a: bool,
    b: bool,
) -> Step {
    let tb = tp.arena().ty_bool();
    let la = mk_bool_lit(tp.arena_mut(), a);
    let lb = mk_bool_lit(tp.arena_mut(), b);
    let lr = mk_bool_lit(tp.arena_mut(), a ^ b);
    let lhs = mk_c2(tp.arena_mut(), C_BXOR, la, lb);
    let concl = tp.arena_mut().mk_eq_typed(tb, lhs, lr);
    let hash = match (a, b) {
        (true, true) => bxor_tt,
        (true, false) => bxor_tf,
        (false, true) => bxor_ft,
        (false, false) => bxor_ff,
    };
    tp.ref_thm_concl(hash, concl)
}

/// Helper: proves a universally quantified equation over 1, 2, or 3 booleans by `bool_ind`.
fn prove_bool_eq_1(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    var_id: u32,
    lhs_fn: impl Fn(&mut HolArena, TermId) -> TermId,
    rhs_fn: impl Fn(&mut HolArena, TermId) -> TermId,
    case_fn: impl Fn(&mut TheoryProof<'_>, bool) -> Step,
) -> Step {
    let b = tp.arena().ty_bool();
    let v = tp.arena_mut().mk_fvar(var_id, b);
    let l_tm = lhs_fn(tp.arena_mut(), v);
    let r_tm = rhs_fn(tp.arena_mut(), v);
    let eq = tp.arena_mut().mk_eq_typed(b, l_tm, r_tm);
    let pred = mk_lam(tp.arena_mut(), var_id, b, eq);
    let th_t = case_fn(tp, true);
    let th_f = case_fn(tp, false);
    let all = tp.bool_ind_step(l, pred, th_t, th_f);
    tp.forall_elim(l, all, v)
}

fn prove_bool_eq_2(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    v0_id: u32,
    v1_id: u32,
    lhs_fn: impl Fn(&mut HolArena, TermId, TermId) -> TermId,
    rhs_fn: impl Fn(&mut HolArena, TermId, TermId) -> TermId,
    case_fn: impl Fn(&mut TheoryProof<'_>, bool, bool) -> Step,
) -> Step {
    let b = tp.arena().ty_bool();
    let v0 = tp.arena_mut().mk_fvar(v0_id, b);
    let v1 = tp.arena_mut().mk_fvar(v1_id, b);
    let pred0 = {
        let eq = {
            let l_tm = lhs_fn(tp.arena_mut(), v0, v1);
            let r_tm = rhs_fn(tp.arena_mut(), v0, v1);
            tp.arena_mut().mk_eq_typed(b, l_tm, r_tm)
        };
        let all1 = mk_c_forall(tp.arena_mut(), v1_id, b, eq);
        mk_lam(tp.arena_mut(), v0_id, b, all1)
    };
    let build_inner = |tp: &mut TheoryProof<'_>, b0: bool| {
        let c0 = mk_bool_lit(tp.arena_mut(), b0);
        let l_tm = lhs_fn(tp.arena_mut(), c0, v1);
        let r_tm = rhs_fn(tp.arena_mut(), c0, v1);
        let eq = tp.arena_mut().mk_eq_typed(b, l_tm, r_tm);
        let p1 = mk_lam(tp.arena_mut(), v1_id, b, eq);
        let s_t = case_fn(tp, b0, true);
        let s_f = case_fn(tp, b0, false);
        tp.bool_ind_step(l, p1, s_t, s_f)
    };
    let th_t = build_inner(tp, true);
    let th_f = build_inner(tp, false);
    let all0 = tp.bool_ind_step(l, pred0, th_t, th_f);
    let s1 = tp.forall_elim(l, all0, v0);
    tp.forall_elim(l, s1, v1)
}

#[allow(clippy::too_many_arguments)]
fn prove_bool_eq_3(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    v0_id: u32,
    v1_id: u32,
    v2_id: u32,
    lhs_fn: impl Fn(&mut HolArena, TermId, TermId, TermId) -> TermId,
    rhs_fn: impl Fn(&mut HolArena, TermId, TermId, TermId) -> TermId,
    case_fn: impl Fn(&mut TheoryProof<'_>, bool, bool, bool) -> Step,
) -> Step {
    let b = tp.arena().ty_bool();
    let v0 = tp.arena_mut().mk_fvar(v0_id, b);
    let v1 = tp.arena_mut().mk_fvar(v1_id, b);
    let v2 = tp.arena_mut().mk_fvar(v2_id, b);
    let pred0 = {
        let l_tm = lhs_fn(tp.arena_mut(), v0, v1, v2);
        let r_tm = rhs_fn(tp.arena_mut(), v0, v1, v2);
        let eq = tp.arena_mut().mk_eq_typed(b, l_tm, r_tm);
        let all12 = mk_forall_many(tp.arena_mut(), &[(v1_id, b), (v2_id, b)], eq);
        mk_lam(tp.arena_mut(), v0_id, b, all12)
    };
    let build_mid = |tp: &mut TheoryProof<'_>, b0: bool| {
        let c0 = mk_bool_lit(tp.arena_mut(), b0);
        let pred1 = {
            let l_tm = lhs_fn(tp.arena_mut(), c0, v1, v2);
            let r_tm = rhs_fn(tp.arena_mut(), c0, v1, v2);
            let eq = tp.arena_mut().mk_eq_typed(b, l_tm, r_tm);
            let all2 = mk_c_forall(tp.arena_mut(), v2_id, b, eq);
            mk_lam(tp.arena_mut(), v1_id, b, all2)
        };
        let build_inner = |tp: &mut TheoryProof<'_>, b1: bool| {
            let c1 = mk_bool_lit(tp.arena_mut(), b1);
            let l_tm = lhs_fn(tp.arena_mut(), c0, c1, v2);
            let r_tm = rhs_fn(tp.arena_mut(), c0, c1, v2);
            let eq = tp.arena_mut().mk_eq_typed(b, l_tm, r_tm);
            let p2 = mk_lam(tp.arena_mut(), v2_id, b, eq);
            let s_t = case_fn(tp, b0, b1, true);
            let s_f = case_fn(tp, b0, b1, false);
            tp.bool_ind_step(l, p2, s_t, s_f)
        };
        let s1_t = build_inner(tp, true);
        let s1_f = build_inner(tp, false);
        tp.bool_ind_step(l, pred1, s1_t, s1_f)
    };
    let s0_t = build_mid(tp, true);
    let s0_f = build_mid(tp, false);
    let all0 = tp.bool_ind_step(l, pred0, s0_t, s0_f);
    let s1 = tp.forall_elim(l, all0, v0);
    let s2 = tp.forall_elim(l, s1, v1);
    tp.forall_elim(l, s2, v2)
}

/// Lifts a unary/binary/ternary `Bit2` algebraic law to `Bit4` and `Bit8` cleanly
/// using `pair_cases` + `pair_eq_iff` / `pair` congruence (ZERO 256-case splits!).
#[allow(clippy::too_many_arguments)]
fn lift_pair_bin_law(
    core: &mut Core,
    logic: &LogicHashes,
    elem_ty_fn: fn(&mut HolArena) -> TypeId,
    pair_op_cid: u32,
    pair_op_pair_hash: Hash,
    elem_op_cid: u32,
    elem_law_hash: Hash,
    kind: BinLawKind,
) -> Result<Hash, CoreError> {
    admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let ety = elem_ty_fn(&mut a);
        let pty = ty_pair(&mut a, ety, ety);
        let pair_c = a.mk_const(C_PAIR, vec![ety, ety]);

        let pair_op_schema = {
            let a0 = a.mk_fvar(0, ety);
            let a1 = a.mk_fvar(1, ety);
            let b0 = a.mk_fvar(2, ety);
            let b1 = a.mk_fvar(3, ety);
            let pa = mk_pair(&mut a, ety, ety, a0, a1);
            let pb = mk_pair(&mut a, ety, ety, b0, b1);
            let lhs = mk_c2(&mut a, pair_op_cid, pa, pb);
            let r0 = mk_c2(&mut a, elem_op_cid, a0, b0);
            let r1 = mk_c2(&mut a, elem_op_cid, a1, b1);
            let rhs = mk_pair(&mut a, ety, ety, r0, r1);
            a.mk_eq_typed(pty, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let op_p = tp.ref_thm_concl(pair_op_pair_hash, pair_op_schema);

        let inst_op_p = |tp: &mut TheoryProof<'_>, a0: TermId, a1: TermId, b0: TermId, b1: TermId| {
            tp.inst_term(op_p, vec![(0, ety, a0), (1, ety, a1), (2, ety, b0), (3, ety, b1)])
        };

        match kind {
            BinLawKind::Comm => {
                let elem_comm_schema = {
                    let va = tp.arena_mut().mk_fvar(0, ety);
                    let vb = tp.arena_mut().mk_fvar(1, ety);
                    let l = mk_c2(tp.arena_mut(), elem_op_cid, va, vb);
                    let r = mk_c2(tp.arena_mut(), elem_op_cid, vb, va);
                    tp.arena_mut().mk_eq_typed(ety, l, r)
                };
                let e_comm = tp.ref_thm_concl(elem_law_hash, elem_comm_schema);
                let vx = tp.arena_mut().mk_fvar(0, pty);
                let vy = tp.arena_mut().mk_fvar(1, pty);
                let sx = tp.pair_surj_step(logic, ety, ety, vx);
                let sy = tp.pair_surj_step(logic, ety, ety, vy);
                let (x0, x1) = (
                    mk_fst(tp.arena_mut(), ety, ety, vx),
                    mk_snd(tp.arena_mut(), ety, ety, vx),
                );
                let (y0, y1) = (
                    mk_fst(tp.arena_mut(), ety, ety, vy),
                    mk_snd(tp.arena_mut(), ety, ety, vy),
                );
                let sx_s = tp.sym(sx);
                let sy_s = tp.sym(sy);
                let op_c = tp.arena_mut().mk_const0(pair_op_cid);
                let l1 = tp.app2_eq(op_c, sx_s, sy_s);
                let l2 = inst_op_p(&mut tp, x0, x1, y0, y1);
                let c0 = tp.inst_term(e_comm, vec![(0, ety, x0), (1, ety, y0)]);
                let c1 = tp.inst_term(e_comm, vec![(0, ety, x1), (1, ety, y1)]);
                let l3 = tp.app2_eq(pair_c, c0, c1);
                let r2 = inst_op_p(&mut tp, y0, y1, x0, x1);
                let r2_s = tp.sym(r2);
                let r1 = tp.app2_eq(op_c, sy, sx);
                let goal = tp.trans_chain(&[l1, l2, l3, r2_s, r1]);
                let expected = hash_thm_concl(tp.arena(), goal.concl)?;
                Ok((expected, tp.encode_holb()?))
            }
            BinLawKind::Assoc => {
                let elem_assoc_schema = {
                    let va = tp.arena_mut().mk_fvar(0, ety);
                    let vb = tp.arena_mut().mk_fvar(1, ety);
                    let vc = tp.arena_mut().mk_fvar(2, ety);
                    let ab = mk_c2(tp.arena_mut(), elem_op_cid, va, vb);
                    let l = mk_c2(tp.arena_mut(), elem_op_cid, ab, vc);
                    let bc = mk_c2(tp.arena_mut(), elem_op_cid, vb, vc);
                    let r = mk_c2(tp.arena_mut(), elem_op_cid, va, bc);
                    tp.arena_mut().mk_eq_typed(ety, l, r)
                };
                let e_assoc = tp.ref_thm_concl(elem_law_hash, elem_assoc_schema);
                let vx = tp.arena_mut().mk_fvar(0, pty);
                let vy = tp.arena_mut().mk_fvar(1, pty);
                let vz = tp.arena_mut().mk_fvar(2, pty);
                let sx = tp.pair_surj_step(logic, ety, ety, vx);
                let sy = tp.pair_surj_step(logic, ety, ety, vy);
                let sz = tp.pair_surj_step(logic, ety, ety, vz);
                let (x0, x1) = (
                    mk_fst(tp.arena_mut(), ety, ety, vx),
                    mk_snd(tp.arena_mut(), ety, ety, vx),
                );
                let (y0, y1) = (
                    mk_fst(tp.arena_mut(), ety, ety, vy),
                    mk_snd(tp.arena_mut(), ety, ety, vy),
                );
                let (z0, z1) = (
                    mk_fst(tp.arena_mut(), ety, ety, vz),
                    mk_snd(tp.arena_mut(), ety, ety, vz),
                );
                let op_c = tp.arena_mut().mk_const0(pair_op_cid);
                let sx_s = tp.sym(sx);
                let sy_s = tp.sym(sy);
                let sz_s = tp.sym(sz);

                // LHS: (x op y) op z -> ((x0 op y0) op z0, (x1 op y1) op z1)
                let xy_s = tp.app2_eq(op_c, sx_s, sy_s);
                let xy_p = inst_op_p(&mut tp, x0, x1, y0, y1);
                let xy_eq = tp.trans(xy_s, xy_p);
                let lhs_1 = tp.app2_eq(op_c, xy_eq, sz_s);
                let xy0 = mk_c2(tp.arena_mut(), elem_op_cid, x0, y0);
                let xy1 = mk_c2(tp.arena_mut(), elem_op_cid, x1, y1);
                let lhs_2 = inst_op_p(&mut tp, xy0, xy1, z0, z1);

                // Assoc on both coordinates
                let a0 = tp.inst_term(e_assoc, vec![(0, ety, x0), (1, ety, y0), (2, ety, z0)]);
                let a1 = tp.inst_term(e_assoc, vec![(0, ety, x1), (1, ety, y1), (2, ety, z1)]);
                let mid = tp.app2_eq(pair_c, a0, a1);

                // RHS backward: (x0 op (y0 op z0), x1 op (y1 op z1)) -> x op (y op z)
                let yz0 = mk_c2(tp.arena_mut(), elem_op_cid, y0, z0);
                let yz1 = mk_c2(tp.arena_mut(), elem_op_cid, y1, z1);
                let rhs_2 = inst_op_p(&mut tp, x0, x1, yz0, yz1);
                let rhs_2_s = tp.sym(rhs_2);
                let yz_s = tp.app2_eq(op_c, sy_s, sz_s);
                let yz_p = inst_op_p(&mut tp, y0, y1, z0, z1);
                let yz_eq_s = { let _h843 = tp.trans(yz_s, yz_p); tp.sym(_h843) };
                let rhs_1 = tp.app2_eq(op_c, sx, yz_eq_s);

                let goal = tp.trans_chain(&[lhs_1, lhs_2, mid, rhs_2_s, rhs_1]);
                let expected = hash_thm_concl(tp.arena(), goal.concl)?;
                Ok((expected, tp.encode_holb()?))
            }
        }
    })
}

#[derive(Clone, Copy)]
enum BinLawKind {
    Comm,
    Assoc,
}

// ============================================================================
// Section 1: Fragment 1 (`xor_affine_bv8`) & Fragment 3 (`mask_xor_bv8`)
// ============================================================================

/// Admits all HOL-W definitions, algebraic laws, soundness theorems, closure lemmas,
/// and formal negative-control refutation theorems for Fragment 1 (`xor_affine_bv8`)
/// and Fragment 3 (`mask_xor_bv8`). Idempotent on repeated calls.
pub fn admit_bv8_decider_theory(core: &mut Core) -> Result<Bv8DeciderHashes, CoreError> {
    let logic = admit_logic(core)?;

    // ---- 1. 1-bit `BXOR` and ground/algebraic Bool laws ----
    let bxor_def = admit_or_reuse_def_const(core, C_BXOR, 0, register_decider_sigs, mk_bxor_rhs)?;
    let bxor_unfold = admit_or_reuse_unfold_eq(
        core,
        C_BXOR,
        bxor_def,
        |a| vec![a.ty_bool(), a.ty_bool()],
        mk_bxor_rhs,
    )?;

    let prove_bxor_lit = |core: &mut Core, a_val: bool, b_val: bool| -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let b = a.ty_bool();
            let bxor_unf_schema = {
                let v0 = a.mk_fvar(0, b);
                let v1 = a.mk_fvar(1, b);
                let lhs = mk_c2(&mut a, C_BXOR, v0, v1);
                let nb = mk_c_not(&mut a, v1);
                let rhs = mk_c_cond(&mut a, b, v0, nb, v1);
                a.mk_eq_typed(b, lhs, rhs)
            };
            let la = mk_bool_lit(&mut a, a_val);
            let lb = mk_bool_lit(&mut a, b_val);
            let not_t_schema = {
                let ct = mk_c_true(&mut a);
                let cf = mk_c_false(&mut a);
                let nt = mk_c_not(&mut a, ct);
                a.mk_eq_typed(b, nt, cf)
            };
            let not_f_schema = {
                let ct = mk_c_true(&mut a);
                let cf = mk_c_false(&mut a);
                let nf = mk_c_not(&mut a, cf);
                a.mk_eq_typed(b, nf, ct)
            };
            let mut tp = TheoryProof::new(&mut a);
            let unf = tp.ref_thm_concl(bxor_unfold, bxor_unf_schema);
            let s1 = tp.inst_term(unf, vec![(0, b, la), (1, b, lb)]);
            let nb = mk_c_not(tp.arena_mut(), lb);
            let goal = if a_val {
                let s2 = tp.cond_true_step(&logic, b, nb, lb);
                let s3 = if b_val {
                    tp.ref_thm_concl(logic.not_t_eq, not_t_schema)
                } else {
                    tp.ref_thm_concl(logic.not_f_eq, not_f_schema)
                };
                tp.trans_chain(&[s1, s2, s3])
            } else {
                let s2 = tp.cond_false_step(&logic, b, nb, lb);
                tp.trans(s1, s2)
            };
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let bxor_tt = prove_bxor_lit(core, true, true)?;
    let bxor_tf = prove_bxor_lit(core, true, false)?;
    let bxor_ft = prove_bxor_lit(core, false, true)?;
    let bxor_ff = prove_bxor_lit(core, false, false)?;

    let bxor_zero_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_1(
            &mut tp,
            &logic,
            0,
            |a, v| {
                let f = mk_c_false(a);
                mk_c2(a, C_BXOR, f, v)
            },
            |_, v| v,
            |tp, bv| ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, false, bv),
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let bxor_zero_r = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_1(
            &mut tp,
            &logic,
            0,
            |a, v| {
                let f = mk_c_false(a);
                mk_c2(a, C_BXOR, v, f)
            },
            |_, v| v,
            |tp, bv| ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, bv, false),
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let bxor_self = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_1(
            &mut tp,
            &logic,
            0,
            |a, v| mk_c2(a, C_BXOR, v, v),
            |a, _| mk_c_false(a),
            |tp, bv| ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, bv, bv),
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let bxor_comm = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_2(
            &mut tp,
            &logic,
            0,
            1,
            |a, x, y| mk_c2(a, C_BXOR, x, y),
            |a, x, y| mk_c2(a, C_BXOR, y, x),
            |tp, x, y| {
                let s1 = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, x, y);
                let s2 = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, y, x);
                let s2_s = tp.sym(s2);
                tp.trans(s1, s2_s)
            },
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let bxor_assoc = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_3(
            &mut tp,
            &logic,
            0,
            1,
            2,
            |a, x, y, z| {
                let xy = mk_c2(a, C_BXOR, x, y);
                mk_c2(a, C_BXOR, xy, z)
            },
            |a, x, y, z| {
                let yz = mk_c2(a, C_BXOR, y, z);
                mk_c2(a, C_BXOR, x, yz)
            },
            |tp, x, y, z| {
                let c = tp.arena_mut().mk_const0(C_BXOR);
                let lx = mk_bool_lit(tp.arena_mut(), x);
                let lz = mk_bool_lit(tp.arena_mut(), z);
                let s_xy = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, x, y);
                let rz = tp.refl(lz);
                let l1 = tp.app2_eq(c, s_xy, rz);
                let l2 = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, x ^ y, z);
                let lhs_eq = tp.trans(l1, l2);

                let s_yz = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, y, z);
                let rx = tp.refl(lx);
                let r1 = tp.app2_eq(c, rx, s_yz);
                let r2 = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, x, y ^ z);
                let rhs_eq = tp.trans(r1, r2);
                let rhs_s = tp.sym(rhs_eq);
                tp.trans(lhs_eq, rhs_s)
            },
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let bxor_cancel_r = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let vx = a.mk_fvar(0, b);
        let vy = a.mk_fvar(1, b);
        let assoc_s = {
            let v0 = a.mk_fvar(0, b);
            let v1 = a.mk_fvar(1, b);
            let v2 = a.mk_fvar(2, b);
            let l = { let _h842 = mk_c2(&mut a, C_BXOR, v0, v1); mk_c2(&mut a, C_BXOR, _h842, v2) };
            let r = { let _h841 = mk_c2(&mut a, C_BXOR, v1, v2); mk_c2(&mut a, C_BXOR, v0, _h841) };
            a.mk_eq_typed(b, l, r)
        };
        let self_s = {
            let v0 = a.mk_fvar(0, b);
            let l = mk_c2(&mut a, C_BXOR, v0, v0);
            let r = mk_c_false(&mut a);
            a.mk_eq_typed(b, l, r)
        };
        let zr_s = {
            let v0 = a.mk_fvar(0, b);
            let l = { let _h840 = mk_c_false(&mut a); mk_c2(&mut a, C_BXOR, v0, _h840) };
            a.mk_eq_typed(b, l, v0)
        };
        let mut tp = TheoryProof::new(&mut a);
        let r_assoc = tp.ref_thm_concl(bxor_assoc, assoc_s);
        let s1 = tp.inst_term(r_assoc, vec![(0, b, vx), (1, b, vy), (2, b, vy)]);
        let r_self = tp.ref_thm_concl(bxor_self, self_s);
        let s_yy = tp.inst_term(r_self, vec![(0, b, vy)]);
        let c_xor = tp.arena_mut().mk_const0(C_BXOR);
        let rx = tp.refl(vx);
        let s2 = tp.app2_eq(c_xor, rx, s_yy);
        let r_zr = tp.ref_thm_concl(bxor_zero_r, zr_s);
        let s3 = tp.inst_term(r_zr, vec![(0, b, vx)]);
        let goal = tp.trans_chain(&[s1, s2, s3]);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let band_bxor_distrib = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_3(
            &mut tp,
            &logic,
            0,
            1,
            2,
            |a, x, y, m| {
                let xy = mk_c2(a, C_BXOR, x, y);
                mk_c_and(a, xy, m)
            },
            |a, x, y, m| {
                let xm = mk_c_and(a, x, m);
                let ym = mk_c_and(a, y, m);
                mk_c2(a, C_BXOR, xm, ym)
            },
            |tp, x, y, m| {
                let c_and = tp.arena_mut().mk_const0(C_AND);
                let c_xor = tp.arena_mut().mk_const0(C_BXOR);
                let lm = mk_bool_lit(tp.arena_mut(), m);
                let s_xy = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, x, y);
                let rm = tp.refl(lm);
                let l1 = tp.app2_eq(c_and, s_xy, rm);
                let l2 = ref_bool_and_eval(tp, &logic, x ^ y, m);
                let lhs_eq = tp.trans(l1, l2);

                let s_xm = ref_bool_and_eval(tp, &logic, x, m);
                let s_ym = ref_bool_and_eval(tp, &logic, y, m);
                let r1 = tp.app2_eq(c_xor, s_xm, s_ym);
                let r2 = ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, x && m, y && m);
                let rhs_eq = tp.trans(r1, r2);
                let rhs_s = tp.sym(rhs_eq);
                tp.trans(lhs_eq, rhs_s)
            },
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let band_false_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_1(
            &mut tp,
            &logic,
            0,
            |a, v| {
                let f = mk_c_false(a);
                mk_c_and(a, f, v)
            },
            |a, _| mk_c_false(a),
            |tp, bv| ref_bool_and_eval(tp, &logic, false, bv),
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let band_true_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_1(
            &mut tp,
            &logic,
            0,
            |a, v| {
                let t = mk_c_true(a);
                mk_c_and(a, t, v)
            },
            |_, v| v,
            |tp, bv| ref_bool_and_eval(tp, &logic, true, bv),
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let band_comm = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_2(
            &mut tp,
            &logic,
            0,
            1,
            mk_c_and,
            |a, x, y| mk_c_and(a, y, x),
            |tp, x, y| {
                let s1 = ref_bool_and_eval(tp, &logic, x, y);
                let s2 = ref_bool_and_eval(tp, &logic, y, x);
                let s2_s = tp.sym(s2);
                tp.trans(s1, s2_s)
            },
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let band_assoc = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let goal = prove_bool_eq_3(
            &mut tp,
            &logic,
            0,
            1,
            2,
            |a, x, y, z| {
                let xy = mk_c_and(a, x, y);
                mk_c_and(a, xy, z)
            },
            |a, x, y, z| {
                let yz = mk_c_and(a, y, z);
                mk_c_and(a, x, yz)
            },
            |tp, x, y, z| {
                let c_and = tp.arena_mut().mk_const0(C_AND);
                let lx = mk_bool_lit(tp.arena_mut(), x);
                let lz = mk_bool_lit(tp.arena_mut(), z);
                let s_xy = ref_bool_and_eval(tp, &logic, x, y);
                let rz = tp.refl(lz);
                let l1 = tp.app2_eq(c_and, s_xy, rz);
                let l2 = ref_bool_and_eval(tp, &logic, x && y, z);
                let lhs_eq = tp.trans(l1, l2);

                let s_yz = ref_bool_and_eval(tp, &logic, y, z);
                let rx = tp.refl(lx);
                let r1 = tp.app2_eq(c_and, rx, s_yz);
                let r2 = ref_bool_and_eval(tp, &logic, x, y && z);
                let rhs_eq = tp.trans(r1, r2);
                let rhs_s = tp.sym(rhs_eq);
                tp.trans(lhs_eq, rhs_s)
            },
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 2. `Bit2`, `Bit4`, `Bit8` operations & basis constants ----
    let bv2_xor_def =
        admit_or_reuse_def_const(core, C_BV2_XOR, 0, register_decider_sigs, mk_bv2_xor_rhs)?;
    let bv4_xor_def =
        admit_or_reuse_def_const(core, C_BV4_XOR, 0, register_decider_sigs, mk_bv4_xor_rhs)?;
    let bv8_xor_def =
        admit_or_reuse_def_const(core, C_BV8_XOR, 0, register_decider_sigs, mk_bv8_xor_rhs)?;

    let bv2_and_def =
        admit_or_reuse_def_const(core, C_BV2_AND, 0, register_decider_sigs, mk_bv2_and_rhs)?;
    let bv4_and_def =
        admit_or_reuse_def_const(core, C_BV4_AND, 0, register_decider_sigs, mk_bv4_and_rhs)?;
    let bv8_and_def =
        admit_or_reuse_def_const(core, C_BV8_AND, 0, register_decider_sigs, mk_bv8_and_rhs)?;

    let bv8_shl1_def =
        admit_or_reuse_def_const(core, C_BV8_SHL1, 0, register_decider_sigs, mk_bv8_shl1_rhs)?;
    let bv8_shr1_def =
        admit_or_reuse_def_const(core, C_BV8_SHR1, 0, register_decider_sigs, mk_bv8_shr1_rhs)?;
    let bv8_rotl1_def =
        admit_or_reuse_def_const(core, C_BV8_ROTL1, 0, register_decider_sigs, mk_bv8_rotl1_rhs)?;
    let bv8_swap_nibbles_def = admit_or_reuse_def_const(
        core,
        C_BV8_SWAP_NIBBLES,
        0,
        register_decider_sigs,
        mk_bv8_swap_nibbles_rhs,
    )?;

    let bv8_zero_def = admit_or_reuse_def_const(core, C_BV8_ZERO, 0, register_decider_sigs, |a| {
        mk_bv8_lit(a, 0)
    })?;
    let mut bv8_e_defs = [[0u8; 32]; 8];
    for i in 0..8 {
        let cid = BV8_BASIS_CONSTS[i + 1];
        let val = 1u8 << i;
        bv8_e_defs[i] =
            admit_or_reuse_def_const(core, cid, 0, register_decider_sigs, move |a| {
                mk_bv8_lit(a, val)
            })?;
    }
    let bv8_all_ones_def =
        admit_or_reuse_def_const(core, C_BV8_ALL_ONES, 0, register_decider_sigs, |a| {
            mk_bv8_lit(a, 0xFF)
        })?;

    let bv8_eq_const_def = admit_or_reuse_def_const(
        core,
        C_BV8_EQ_CONST,
        0,
        register_decider_sigs,
        mk_bv8_eq_const_rhs,
    )?;
    let bv8_eq_const_unfold = admit_or_reuse_unfold_eq(
        core,
        C_BV8_EQ_CONST,
        bv8_eq_const_def,
        |a| {
            let t8 = ty_bit8(a);
            vec![t8, t8]
        },
        mk_bv8_eq_const_rhs,
    )?;

    // Helper: prove `PAIR_OP (a0, a1) (b0, b1) = (ELEM_OP a0 b0, ELEM_OP a1 b1)`
    let prove_pair_op_pair = |core: &mut Core,
                              elem_ty_fn: fn(&mut HolArena) -> TypeId,
                              pair_op_cid: u32,
                              pair_op_def: Hash,
                              elem_op_cid: u32,
                              rhs_fn: fn(&mut HolArena) -> TermId|
     -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let ety = elem_ty_fn(&mut a);
            let pty = ty_pair(&mut a, ety, ety);
            let bin_ty = {
                let f = a.ty_fun(pty, pty);
                a.ty_fun(pty, f)
            };
            let def_concl = {
                let l = a.mk_const0(pair_op_cid);
                let r = rhs_fn(&mut a);
                a.mk_eq_typed(bin_ty, l, r)
            };
            let a0 = a.mk_fvar(0, ety);
            let a1 = a.mk_fvar(1, ety);
            let b0 = a.mk_fvar(2, ety);
            let b1 = a.mk_fvar(3, ety);
            let pa = mk_pair(&mut a, ety, ety, a0, a1);
            let pb = mk_pair(&mut a, ety, ety, b0, b1);
            let e_op = a.mk_const0(elem_op_cid);
            let p_c = a.mk_const(C_PAIR, vec![ety, ety]);

            let mut tp = TheoryProof::new(&mut a);
            let def_s = tp.ref_thm_concl(pair_op_def, def_concl);
            let u = tp.unfold_const_app(def_s, &[pa, pb]);
            let f_a = tp.fst_pair_step(&logic, ety, ety, a0, a1);
            let s_a = tp.snd_pair_step(&logic, ety, ety, a0, a1);
            let f_b = tp.fst_pair_step(&logic, ety, ety, b0, b1);
            let s_b = tp.snd_pair_step(&logic, ety, ety, b0, b1);
            let e0 = tp.app2_eq(e_op, f_a, f_b);
            let e1 = tp.app2_eq(e_op, s_a, s_b);
            let pr_eq = tp.app2_eq(p_c, e0, e1);
            let goal = tp.trans(u, pr_eq);
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let bv2_xor_pair = prove_pair_op_pair(
        core,
        ty_bool_mut,
        C_BV2_XOR,
        bv2_xor_def,
        C_BXOR,
        mk_bv2_xor_rhs,
    )?;
    let bv4_xor_pair = prove_pair_op_pair(
        core,
        ty_bit2,
        C_BV4_XOR,
        bv4_xor_def,
        C_BV2_XOR,
        mk_bv4_xor_rhs,
    )?;
    let bv8_xor_pair = prove_pair_op_pair(
        core,
        ty_bit4,
        C_BV8_XOR,
        bv8_xor_def,
        C_BV4_XOR,
        mk_bv8_xor_rhs,
    )?;

    let bv2_and_pair = prove_pair_op_pair(
        core,
        ty_bool_mut,
        C_BV2_AND,
        bv2_and_def,
        C_AND,
        mk_bv2_and_rhs,
    )?;
    let bv4_and_pair = prove_pair_op_pair(
        core,
        ty_bit2,
        C_BV4_AND,
        bv4_and_def,
        C_BV2_AND,
        mk_bv4_and_rhs,
    )?;
    let bv8_and_pair = prove_pair_op_pair(
        core,
        ty_bit4,
        C_BV8_AND,
        bv8_and_def,
        C_BV4_AND,
        mk_bv8_and_rhs,
    )?;

    // Helper: prove 16-variable bit-level unfold for BV8 binary op (`BV8_XOR`, `BV8_AND`)
    let prove_bv8_bin_unfold_bits = |core: &mut Core,
                                     op8: u32,
                                     op4: u32,
                                     op2: u32,
                                     op1: u32,
                                     p8: Hash,
                                     p4: Hash,
                                     p2: Hash|
     -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let b = a.ty_bool();
            let t2 = ty_bit2(&mut a);
            let t4 = ty_bit4(&mut a);
            let t8 = ty_bit8(&mut a);
            let va: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar(i as u32, b));
            let vb: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar((i + 8) as u32, b));

            let mk_p_schema = |a: &mut HolArena, ety: TypeId, p_op: u32, e_op: u32| {
                let pty = ty_pair(a, ety, ety);
                let x0 = a.mk_fvar(0, ety);
                let x1 = a.mk_fvar(1, ety);
                let y0 = a.mk_fvar(2, ety);
                let y1 = a.mk_fvar(3, ety);
                let l = { let _h838 = mk_pair(a, ety, ety, x0, x1); let _h839 = mk_pair(a, ety, ety, y0, y1); mk_c2(a, p_op, _h838, _h839) };
                let r = { let _h836 = mk_c2(a, e_op, x0, y0); let _h837 = mk_c2(a, e_op, x1, y1); mk_pair(a, ety, ety, _h836, _h837) };
                a.mk_eq_typed(pty, l, r)
            };
            let s8 = mk_p_schema(&mut a, t4, op8, op4);
            let s4 = mk_p_schema(&mut a, t2, op4, op2);
            let s2 = mk_p_schema(&mut a, b, op2, op1);

            let a01 = mk_bv2_pair(&mut a, va[0], va[1]);
            let a23 = mk_bv2_pair(&mut a, va[2], va[3]);
            let a45 = mk_bv2_pair(&mut a, va[4], va[5]);
            let a67 = mk_bv2_pair(&mut a, va[6], va[7]);
            let alo = mk_bv4_pair(&mut a, a01, a23);
            let ahi = mk_bv4_pair(&mut a, a45, a67);
            let b01 = mk_bv2_pair(&mut a, vb[0], vb[1]);
            let b23 = mk_bv2_pair(&mut a, vb[2], vb[3]);
            let b45 = mk_bv2_pair(&mut a, vb[4], vb[5]);
            let b67 = mk_bv2_pair(&mut a, vb[6], vb[7]);
            let blo = mk_bv4_pair(&mut a, b01, b23);
            let bhi = mk_bv4_pair(&mut a, b45, b67);

            let p2_c = a.mk_const(C_PAIR, vec![t2, t2]);
            let p4_c = a.mk_const(C_PAIR, vec![t4, t4]);
            let _ = t8;

            let mut tp = TheoryProof::new(&mut a);
            let r8 = tp.ref_thm_concl(p8, s8);
            let r4 = tp.ref_thm_concl(p4, s4);
            let r2 = tp.ref_thm_concl(p2, s2);

            let step8 = tp.inst_term(r8, vec![(0, t4, alo), (1, t4, ahi), (2, t4, blo), (3, t4, bhi)]);
            let step4_lo = tp.inst_term(r4, vec![(0, t2, a01), (1, t2, a23), (2, t2, b01), (3, t2, b23)]);
            let step4_hi = tp.inst_term(r4, vec![(0, t2, a45), (1, t2, a67), (2, t2, b45), (3, t2, b67)]);

            let step2_0 = tp.inst_term(r2, vec![(0, b, va[0]), (1, b, va[1]), (2, b, vb[0]), (3, b, vb[1])]);
            let step2_1 = tp.inst_term(r2, vec![(0, b, va[2]), (1, b, va[3]), (2, b, vb[2]), (3, b, vb[3])]);
            let step2_2 = tp.inst_term(r2, vec![(0, b, va[4]), (1, b, va[5]), (2, b, vb[4]), (3, b, vb[5])]);
            let step2_3 = tp.inst_term(r2, vec![(0, b, va[6]), (1, b, va[7]), (2, b, vb[6]), (3, b, vb[7])]);

            let lo_bits = { let _h835 = tp.app2_eq(p2_c, step2_0, step2_1); tp.trans(step4_lo, _h835) };
            let hi_bits = { let _h834 = tp.app2_eq(p2_c, step2_2, step2_3); tp.trans(step4_hi, _h834) };
            let goal = { let _h833 = tp.app2_eq(p4_c, lo_bits, hi_bits); tp.trans(step8, _h833) };
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let bv8_xor_unfold_bits = prove_bv8_bin_unfold_bits(
        core,
        C_BV8_XOR,
        C_BV4_XOR,
        C_BV2_XOR,
        C_BXOR,
        bv8_xor_pair,
        bv4_xor_pair,
        bv2_xor_pair,
    )?;
    let bv8_and_unfold_bits = prove_bv8_bin_unfold_bits(
        core,
        C_BV8_AND,
        C_BV4_AND,
        C_BV2_AND,
        C_AND,
        bv8_and_pair,
        bv4_and_pair,
        bv2_and_pair,
    )?;

    // Helper: prove 8-variable bit-level unfold for unary bit-permutation/shift ops on Bit8
    let prove_bv8_bit_extract_step = |tp: &mut TheoryProof<'_>, bits: [TermId; 8], idx: usize| {
        let b = tp.arena().ty_bool();
        let t2 = ty_bit2(tp.arena_mut());
        let t4 = ty_bit4(tp.arena_mut());
        let p01 = mk_bv2_pair(tp.arena_mut(), bits[0], bits[1]);
        let p23 = mk_bv2_pair(tp.arena_mut(), bits[2], bits[3]);
        let p45 = mk_bv2_pair(tp.arena_mut(), bits[4], bits[5]);
        let p67 = mk_bv2_pair(tp.arena_mut(), bits[6], bits[7]);
        let lo = mk_bv4_pair(tp.arena_mut(), p01, p23);
        let hi = mk_bv4_pair(tp.arena_mut(), p45, p67);

        let (s_nib, pair_lo, pair_hi) = if idx < 4 {
            (tp.fst_pair_step(&logic, t4, t4, lo, hi), p01, p23)
        } else {
            (tp.snd_pair_step(&logic, t4, t4, lo, hi), p45, p67)
        };
        let (proj2_c, s_p2, bit_lo, bit_hi) = if (idx & 2) == 0 {
            let c = tp.arena_mut().mk_const(C_FST, vec![t2, t2]);
            let base = if idx < 4 { 0 } else { 4 };
            (
                c,
                tp.fst_pair_step(&logic, t2, t2, pair_lo, pair_hi),
                bits[base],
                bits[base + 1],
            )
        } else {
            let c = tp.arena_mut().mk_const(C_SND, vec![t2, t2]);
            let base = if idx < 4 { 2 } else { 6 };
            (
                c,
                tp.snd_pair_step(&logic, t2, t2, pair_lo, pair_hi),
                bits[base],
                bits[base + 1],
            )
        };
        let s_p2_full = { let _h832 = tp.app_eq(proj2_c, s_nib); tp.trans(_h832, s_p2) };
        let (proj1_c, s_b) = if (idx & 1) == 0 {
            (
                tp.arena_mut().mk_const(C_FST, vec![b, b]),
                tp.fst_pair_step(&logic, b, b, bit_lo, bit_hi),
            )
        } else {
            (
                tp.arena_mut().mk_const(C_SND, vec![b, b]),
                tp.snd_pair_step(&logic, b, b, bit_lo, bit_hi),
            )
        };
        { let _h831 = tp.app_eq(proj1_c, s_p2_full); tp.trans(_h831, s_b) }
    };

    let prove_bv8_unary_bit_unfold = |core: &mut Core,
                                      op_cid: u32,
                                      op_def: Hash,
                                      rhs_fn: fn(&mut HolArena) -> TermId,
                                      map: [Option<usize>; 8]|
     -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let b = a.ty_bool();
            let t2 = ty_bit2(&mut a);
            let t4 = ty_bit4(&mut a);
            let t8 = ty_bit8(&mut a);
            let un_ty = a.ty_fun(t8, t8);
            let def_concl = {
                let l = a.mk_const0(op_cid);
                let r = rhs_fn(&mut a);
                a.mk_eq_typed(un_ty, l, r)
            };
            let bits: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar(i as u32, b));
            let x_tm = mk_bv8_from_bits(&mut a, bits);
            let p1_c = a.mk_const(C_PAIR, vec![b, b]);
            let p2_c = a.mk_const(C_PAIR, vec![t2, t2]);
            let p4_c = a.mk_const(C_PAIR, vec![t4, t4]);
            let f = mk_c_false(&mut a);

            let mut tp = TheoryProof::new(&mut a);
            let def_s = tp.ref_thm_concl(op_def, def_concl);
            let u = tp.unfold_const_app(def_s, &[x_tm]);
            let bit_steps: [Step; 8] = core::array::from_fn(|i| match map[i] {
                Some(src) => prove_bv8_bit_extract_step(&mut tp, bits, src),
                None => tp.refl(f),
            });
            let eq01 = tp.app2_eq(p1_c, bit_steps[0], bit_steps[1]);
            let eq23 = tp.app2_eq(p1_c, bit_steps[2], bit_steps[3]);
            let eq45 = tp.app2_eq(p1_c, bit_steps[4], bit_steps[5]);
            let eq67 = tp.app2_eq(p1_c, bit_steps[6], bit_steps[7]);
            let eq_lo = tp.app2_eq(p2_c, eq01, eq23);
            let eq_hi = tp.app2_eq(p2_c, eq45, eq67);
            let eq_all = tp.app2_eq(p4_c, eq_lo, eq_hi);
            let goal = tp.trans(u, eq_all);
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let bv8_shl1_unfold_bits = prove_bv8_unary_bit_unfold(
        core,
        C_BV8_SHL1,
        bv8_shl1_def,
        mk_bv8_shl1_rhs,
        [None, Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)],
    )?;
    let bv8_shr1_unfold_bits = prove_bv8_unary_bit_unfold(
        core,
        C_BV8_SHR1,
        bv8_shr1_def,
        mk_bv8_shr1_rhs,
        [Some(1), Some(2), Some(3), Some(4), Some(5), Some(6), Some(7), None],
    )?;
    let bv8_rotl1_unfold_bits = prove_bv8_unary_bit_unfold(
        core,
        C_BV8_ROTL1,
        bv8_rotl1_def,
        mk_bv8_rotl1_rhs,
        [Some(7), Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)],
    )?;

    let bv8_swap_nibbles_unfold_bits = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t4 = ty_bit4(&mut a);
        let t8 = ty_bit8(&mut a);
        let un_ty = a.ty_fun(t8, t8);
        let def_concl = {
            let l = a.mk_const0(C_BV8_SWAP_NIBBLES);
            let r = mk_bv8_swap_nibbles_rhs(&mut a);
            a.mk_eq_typed(un_ty, l, r)
        };
        let bits: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar(i as u32, b));
        let p01 = mk_bv2_pair(&mut a, bits[0], bits[1]);
        let p23 = mk_bv2_pair(&mut a, bits[2], bits[3]);
        let p45 = mk_bv2_pair(&mut a, bits[4], bits[5]);
        let p67 = mk_bv2_pair(&mut a, bits[6], bits[7]);
        let lo = mk_bv4_pair(&mut a, p01, p23);
        let hi = mk_bv4_pair(&mut a, p45, p67);
        let x_tm = mk_bv8_pair(&mut a, lo, hi);
        let p4_c = a.mk_const(C_PAIR, vec![t4, t4]);

        let mut tp = TheoryProof::new(&mut a);
        let def_s = tp.ref_thm_concl(bv8_swap_nibbles_def, def_concl);
        let u = tp.unfold_const_app(def_s, &[x_tm]);
        let f_s = tp.fst_pair_step(&logic, t4, t4, lo, hi);
        let s_s = tp.snd_pair_step(&logic, t4, t4, lo, hi);
        let goal = { let _h830 = tp.app2_eq(p4_c, s_s, f_s); tp.trans(u, _h830) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 3. Lift algebraic Bit8 laws (ZERO 256-case splits!) ----
    let bv2_xor_comm = lift_pair_bin_law(
        core,
        &logic,
        ty_bool_mut,
        C_BV2_XOR,
        bv2_xor_pair,
        C_BXOR,
        bxor_comm,
        BinLawKind::Comm,
    )?;
    let bv4_xor_comm = lift_pair_bin_law(
        core,
        &logic,
        ty_bit2,
        C_BV4_XOR,
        bv4_xor_pair,
        C_BV2_XOR,
        bv2_xor_comm,
        BinLawKind::Comm,
    )?;
    let bv8_xor_comm = lift_pair_bin_law(
        core,
        &logic,
        ty_bit4,
        C_BV8_XOR,
        bv8_xor_pair,
        C_BV4_XOR,
        bv4_xor_comm,
        BinLawKind::Comm,
    )?;

    let bv2_xor_assoc = lift_pair_bin_law(
        core,
        &logic,
        ty_bool_mut,
        C_BV2_XOR,
        bv2_xor_pair,
        C_BXOR,
        bxor_assoc,
        BinLawKind::Assoc,
    )?;
    let bv4_xor_assoc = lift_pair_bin_law(
        core,
        &logic,
        ty_bit2,
        C_BV4_XOR,
        bv4_xor_pair,
        C_BV2_XOR,
        bv2_xor_assoc,
        BinLawKind::Assoc,
    )?;
    let bv8_xor_assoc = lift_pair_bin_law(
        core,
        &logic,
        ty_bit4,
        C_BV8_XOR,
        bv8_xor_pair,
        C_BV4_XOR,
        bv4_xor_assoc,
        BinLawKind::Assoc,
    )?;

    let bv2_and_assoc = lift_pair_bin_law(
        core,
        &logic,
        ty_bool_mut,
        C_BV2_AND,
        bv2_and_pair,
        C_AND,
        band_assoc,
        BinLawKind::Assoc,
    )?;
    let bv4_and_assoc = lift_pair_bin_law(
        core,
        &logic,
        ty_bit2,
        C_BV4_AND,
        bv4_and_pair,
        C_BV2_AND,
        bv2_and_assoc,
        BinLawKind::Assoc,
    )?;
    let bv8_and_assoc = lift_pair_bin_law(
        core,
        &logic,
        ty_bit4,
        C_BV8_AND,
        bv8_and_pair,
        C_BV4_AND,
        bv4_and_assoc,
        BinLawKind::Assoc,
    )?;

    // Helper: split any `x: Bit8` into its 8 bit projections `eq: mk_bv8_from_bits(bits(x)) = x`
    let prove_bv8_surj = |tp: &mut TheoryProof<'_>, x: TermId| -> (Step, [TermId; 8]) {
        let b = tp.arena().ty_bool();
        let t2 = ty_bit2(tp.arena_mut());
        let t4 = ty_bit4(tp.arena_mut());
        let p2_c = tp.arena_mut().mk_const(C_PAIR, vec![t2, t2]);
        let p4_c = tp.arena_mut().mk_const(C_PAIR, vec![t4, t4]);

        let lo = mk_fst(tp.arena_mut(), t4, t4, x);
        let hi = mk_snd(tp.arena_mut(), t4, t4, x);
        let p01 = mk_fst(tp.arena_mut(), t2, t2, lo);
        let p23 = mk_snd(tp.arena_mut(), t2, t2, lo);
        let p45 = mk_fst(tp.arena_mut(), t2, t2, hi);
        let p67 = mk_snd(tp.arena_mut(), t2, t2, hi);

        let bits: [TermId; 8] = core::array::from_fn(|i| mk_bv8_bit_extract(tp.arena_mut(), x, i));
        let s01 = tp.pair_surj_step(&logic, b, b, p01);
        let s23 = tp.pair_surj_step(&logic, b, b, p23);
        let s45 = tp.pair_surj_step(&logic, b, b, p45);
        let s67 = tp.pair_surj_step(&logic, b, b, p67);
        let s_lo = { let _b0 = tp.app2_eq(p2_c, s01, s23); let _b1 = tp.pair_surj_step(&logic, t2, t2, lo); tp.trans(_b0, _b1) };
        let s_hi = { let _b0 = tp.app2_eq(p2_c, s45, s67); let _b1 = tp.pair_surj_step(&logic, t2, t2, hi); tp.trans(_b0, _b1) };
        let s_all = { let _b0 = tp.app2_eq(p4_c, s_lo, s_hi); let _b1 = tp.pair_surj_step(&logic, t4, t4, x); tp.trans(_b0, _b1) };
        (s_all, bits)
    };

    let build_bv8_bin_unfold_schema = |a: &mut HolArena, op8: u32, op1: u32| {
        let b = a.ty_bool();
        let t8 = ty_bit8(a);
        let va: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar(i as u32, b));
        let vb: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar((i + 8) as u32, b));
        let xa = mk_bv8_from_bits(a, va);
        let xb = mk_bv8_from_bits(a, vb);
        let l = mk_c2(a, op8, xa, xb);
        let rb: [TermId; 8] = core::array::from_fn(|i| mk_c2(a, op1, va[i], vb[i]));
        let r = mk_bv8_from_bits(a, rb);
        a.mk_eq_typed(t8, l, r)
    };

    let inst_bv8_bits_bin = |tp: &mut TheoryProof<'_>,
                             schema_step: Step,
                             a_bits: [TermId; 8],
                             b_bits: [TermId; 8]| {
        let b = tp.arena().ty_bool();
        let mut subst = Vec::with_capacity(16);
        for (i, &t) in a_bits.iter().enumerate() {
            subst.push((i as u32, b, t));
        }
        for (i, &t) in b_bits.iter().enumerate() {
            subst.push(((i + 8) as u32, b, t));
        }
        tp.inst_term(schema_step, subst)
    };

    let lift_8_bit_eqs = |tp: &mut TheoryProof<'_>, eqs: [Step; 8]| -> Step {
        let b = tp.arena().ty_bool();
        let t2 = ty_bit2(tp.arena_mut());
        let t4 = ty_bit4(tp.arena_mut());
        let p1 = tp.arena_mut().mk_const(C_PAIR, vec![b, b]);
        let p2 = tp.arena_mut().mk_const(C_PAIR, vec![t2, t2]);
        let p4 = tp.arena_mut().mk_const(C_PAIR, vec![t4, t4]);
        let e01 = tp.app2_eq(p1, eqs[0], eqs[1]);
        let e23 = tp.app2_eq(p1, eqs[2], eqs[3]);
        let e45 = tp.app2_eq(p1, eqs[4], eqs[5]);
        let e67 = tp.app2_eq(p1, eqs[6], eqs[7]);
        let elo = tp.app2_eq(p2, e01, e23);
        let ehi = tp.app2_eq(p2, e45, e67);
        tp.app2_eq(p4, elo, ehi)
    };

    // `bv8_xor_zero_l`: `⊢ BV8_XOR BV8_ZERO x = x`
    let bv8_xor_zero_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let vx = a.mk_fvar(0, t8);
        let z_def_c = {
            let l = a.mk_const0(C_BV8_ZERO);
            let r = mk_bv8_lit(&mut a, 0);
            a.mk_eq_typed(t8, l, r)
        };
        let xor_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_XOR, C_BXOR);
        let b_zl_c = {
            let v = a.mk_fvar(0, b);
            let l = { let _h829 = mk_c_false(&mut a); mk_c2(&mut a, C_BXOR, _h829, v) };
            a.mk_eq_typed(b, l, v)
        };
        let mut tp = TheoryProof::new(&mut a);
        let d_z = tp.ref_thm_concl(bv8_zero_def, z_def_c);
        let (sx, x_bits) = prove_bv8_surj(&mut tp, vx);
        let sx_s = tp.sym(sx);
        let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
        let s1 = tp.app2_eq(c_xor, d_z, sx_s);
        let r_ub = tp.ref_thm_concl(bv8_xor_unfold_bits, xor_ub_c);
        let f = mk_c_false(tp.arena_mut());
        let s2 = inst_bv8_bits_bin(&mut tp, r_ub, [f; 8], x_bits);
        let r_zl = tp.ref_thm_concl(bxor_zero_l, b_zl_c);
        let eqs: [Step; 8] = core::array::from_fn(|i| tp.inst_term(r_zl, vec![(0, b, x_bits[i])]));
        let s3 = lift_8_bit_eqs(&mut tp, eqs);
        let goal = tp.trans_chain(&[s1, s2, s3, sx]);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `bv8_xor_zero_r`: `⊢ BV8_XOR x BV8_ZERO = x`
    let bv8_xor_zero_r = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let vx = a.mk_fvar(0, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let comm_c = {
            let v0 = a.mk_fvar(0, t8);
            let v1 = a.mk_fvar(1, t8);
            let l = mk_c2(&mut a, C_BV8_XOR, v0, v1);
            let r = mk_c2(&mut a, C_BV8_XOR, v1, v0);
            a.mk_eq_typed(t8, l, r)
        };
        let zl_c = {
            let v0 = a.mk_fvar(0, t8);
            let l = mk_c2(&mut a, C_BV8_XOR, z, v0);
            a.mk_eq_typed(t8, l, v0)
        };
        let mut tp = TheoryProof::new(&mut a);
        let rc = tp.ref_thm_concl(bv8_xor_comm, comm_c);
        let s1 = tp.inst_term(rc, vec![(0, t8, vx), (1, t8, z)]);
        let rzl = tp.ref_thm_concl(bv8_xor_zero_l, zl_c);
        let goal = tp.trans(s1, rzl);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `bv8_xor_self`: `⊢ BV8_XOR x x = BV8_ZERO`
    let bv8_xor_self = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let vx = a.mk_fvar(0, t8);
        let z_def_c = {
            let l = a.mk_const0(C_BV8_ZERO);
            let r = mk_bv8_lit(&mut a, 0);
            a.mk_eq_typed(t8, l, r)
        };
        let xor_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_XOR, C_BXOR);
        let b_self_c = {
            let v = a.mk_fvar(0, b);
            let l = mk_c2(&mut a, C_BXOR, v, v);
            let r = mk_c_false(&mut a);
            a.mk_eq_typed(b, l, r)
        };
        let mut tp = TheoryProof::new(&mut a);
        let d_z = tp.ref_thm_concl(bv8_zero_def, z_def_c);
        let d_z_s = tp.sym(d_z);
        let (sx, x_bits) = prove_bv8_surj(&mut tp, vx);
        let sx_s = tp.sym(sx);
        let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
        let s1 = tp.app2_eq(c_xor, sx_s, sx_s);
        let r_ub = tp.ref_thm_concl(bv8_xor_unfold_bits, xor_ub_c);
        let s2 = inst_bv8_bits_bin(&mut tp, r_ub, x_bits, x_bits);
        let r_self = tp.ref_thm_concl(bxor_self, b_self_c);
        let eqs: [Step; 8] = core::array::from_fn(|i| tp.inst_term(r_self, vec![(0, b, x_bits[i])]));
        let s3 = lift_8_bit_eqs(&mut tp, eqs);
        let goal = tp.trans_chain(&[s1, s2, s3, d_z_s]);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `bv8_xor_cancel_r`: `⊢ BV8_XOR (BV8_XOR x y) y = x`
    let bv8_xor_cancel_r = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let vx = a.mk_fvar(0, t8);
        let vy = a.mk_fvar(1, t8);
        let assoc_c = {
            let v0 = a.mk_fvar(0, t8);
            let v1 = a.mk_fvar(1, t8);
            let v2 = a.mk_fvar(2, t8);
            let l = { let _h828 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h828, v2) };
            let r = { let _h827 = mk_c2(&mut a, C_BV8_XOR, v1, v2); mk_c2(&mut a, C_BV8_XOR, v0, _h827) };
            a.mk_eq_typed(t8, l, r)
        };
        let self_c = {
            let v0 = a.mk_fvar(0, t8);
            let l = mk_c2(&mut a, C_BV8_XOR, v0, v0);
            let r = a.mk_const0(C_BV8_ZERO);
            a.mk_eq_typed(t8, l, r)
        };
        let zr_c = {
            let v0 = a.mk_fvar(0, t8);
            let l = { let _h826 = a.mk_const0(C_BV8_ZERO); mk_c2(&mut a, C_BV8_XOR, v0, _h826) };
            a.mk_eq_typed(t8, l, v0)
        };
        let mut tp = TheoryProof::new(&mut a);
        let r_assoc = tp.ref_thm_concl(bv8_xor_assoc, assoc_c);
        let s1 = tp.inst_term(r_assoc, vec![(0, t8, vx), (1, t8, vy), (2, t8, vy)]);
        let r_self = tp.ref_thm_concl(bv8_xor_self, self_c);
        let s_yy = tp.inst_term(r_self, vec![(0, t8, vy)]);
        let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
        let rx = tp.refl(vx);
        let s2 = tp.app2_eq(c_xor, rx, s_yy);
        let r_zr = tp.ref_thm_concl(bv8_xor_zero_r, zr_c);
        let s3 = tp.inst_term(r_zr, vec![(0, t8, vx)]);
        let goal = tp.trans_chain(&[s1, s2, s3]);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `bv8_and_zero_l`: `⊢ BV8_AND BV8_ZERO m = BV8_ZERO`
    let bv8_and_zero_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let vm = a.mk_fvar(0, t8);
        let z_def_c = {
            let l = a.mk_const0(C_BV8_ZERO);
            let r = mk_bv8_lit(&mut a, 0);
            a.mk_eq_typed(t8, l, r)
        };
        let and_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_AND, C_AND);
        let b_fl_c = {
            let v = a.mk_fvar(0, b);
            let f = mk_c_false(&mut a);
            let l = mk_c_and(&mut a, f, v);
            a.mk_eq_typed(b, l, f)
        };
        let mut tp = TheoryProof::new(&mut a);
        let d_z = tp.ref_thm_concl(bv8_zero_def, z_def_c);
        let d_z_s = tp.sym(d_z);
        let (sm, m_bits) = prove_bv8_surj(&mut tp, vm);
        let sm_s = tp.sym(sm);
        let c_and = tp.arena_mut().mk_const0(C_BV8_AND);
        let s1 = tp.app2_eq(c_and, d_z, sm_s);
        let r_ub = tp.ref_thm_concl(bv8_and_unfold_bits, and_ub_c);
        let f = mk_c_false(tp.arena_mut());
        let s2 = inst_bv8_bits_bin(&mut tp, r_ub, [f; 8], m_bits);
        let r_fl = tp.ref_thm_concl(band_false_l, b_fl_c);
        let eqs: [Step; 8] = core::array::from_fn(|i| tp.inst_term(r_fl, vec![(0, b, m_bits[i])]));
        let s3 = lift_8_bit_eqs(&mut tp, eqs);
        let goal = tp.trans_chain(&[s1, s2, s3, d_z_s]);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `bv8_and_ones_l`: `⊢ BV8_AND BV8_ALL_ONES m = m`
    let bv8_and_ones_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let vm = a.mk_fvar(0, t8);
        let ones_def_c = {
            let l = a.mk_const0(C_BV8_ALL_ONES);
            let r = mk_bv8_lit(&mut a, 0xFF);
            a.mk_eq_typed(t8, l, r)
        };
        let and_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_AND, C_AND);
        let b_tl_c = {
            let v = a.mk_fvar(0, b);
            let t = mk_c_true(&mut a);
            let l = mk_c_and(&mut a, t, v);
            a.mk_eq_typed(b, l, v)
        };
        let mut tp = TheoryProof::new(&mut a);
        let d_o = tp.ref_thm_concl(bv8_all_ones_def, ones_def_c);
        let (sm, m_bits) = prove_bv8_surj(&mut tp, vm);
        let sm_s = tp.sym(sm);
        let c_and = tp.arena_mut().mk_const0(C_BV8_AND);
        let s1 = tp.app2_eq(c_and, d_o, sm_s);
        let r_ub = tp.ref_thm_concl(bv8_and_unfold_bits, and_ub_c);
        let t = mk_c_true(tp.arena_mut());
        let s2 = inst_bv8_bits_bin(&mut tp, r_ub, [t; 8], m_bits);
        let r_tl = tp.ref_thm_concl(band_true_l, b_tl_c);
        let eqs: [Step; 8] = core::array::from_fn(|i| tp.inst_term(r_tl, vec![(0, b, m_bits[i])]));
        let s3 = lift_8_bit_eqs(&mut tp, eqs);
        let goal = tp.trans_chain(&[s1, s2, s3, sm]);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `bv8_and_xor_distrib`: `⊢ BV8_AND (BV8_XOR x y) m = BV8_XOR (BV8_AND x m) (BV8_AND y m)`
    let bv8_and_xor_distrib = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let vx = a.mk_fvar(0, t8);
        let vy = a.mk_fvar(1, t8);
        let vm = a.mk_fvar(2, t8);
        let xor_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_XOR, C_BXOR);
        let and_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_AND, C_AND);
        let dist_c = {
            let v0 = a.mk_fvar(0, b);
            let v1 = a.mk_fvar(1, b);
            let v2 = a.mk_fvar(2, b);
            let l = { let _h825 = mk_c2(&mut a, C_BXOR, v0, v1); mk_c_and(&mut a, _h825, v2) };
            let r = { let _h823 = mk_c_and(&mut a, v0, v2); let _h824 = mk_c_and(&mut a, v1, v2); mk_c2(&mut a, C_BXOR, _h823, _h824) };
            a.mk_eq_typed(b, l, r)
        };
        let mut tp = TheoryProof::new(&mut a);
        let (sx, xb) = prove_bv8_surj(&mut tp, vx);
        let (sy, yb) = prove_bv8_surj(&mut tp, vy);
        let (sm, mb) = prove_bv8_surj(&mut tp, vm);
        let sx_s = tp.sym(sx);
        let sy_s = tp.sym(sy);
        let sm_s = tp.sym(sm);
        let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
        let c_and = tp.arena_mut().mk_const0(C_BV8_AND);
        let r_xub = tp.ref_thm_concl(bv8_xor_unfold_bits, xor_ub_c);
        let r_aub = tp.ref_thm_concl(bv8_and_unfold_bits, and_ub_c);
        let r_dist = tp.ref_thm_concl(band_bxor_distrib, dist_c);

        // LHS -> bit tuple of `(xb[i] ^ yb[i]) & mb[i]`
        let xy_eq = { let _b0 = tp.app2_eq(c_xor, sx_s, sy_s); let _b1 = inst_bv8_bits_bin(&mut tp, r_xub, xb, yb); tp.trans(_b0, _b1) };
        let xyb: [TermId; 8] =
            core::array::from_fn(|i| mk_c2(tp.arena_mut(), C_BXOR, xb[i], yb[i]));
        let lhs_to_bits = { let _b0 = tp.app2_eq(c_and, xy_eq, sm_s); let _b1 = inst_bv8_bits_bin(&mut tp, r_aub, xyb, mb); tp.trans(_b0, _b1) };

        // Bitwise distributivity
        let eqs: [Step; 8] = core::array::from_fn(|i| {
            tp.inst_term(r_dist, vec![(0, b, xb[i]), (1, b, yb[i]), (2, b, mb[i])])
        });
        let mid = lift_8_bit_eqs(&mut tp, eqs);

        // RHS -> bit tuple of `(xb[i] & mb[i]) ^ (yb[i] & mb[i])`
        let xm_eq = { let _b0 = tp.app2_eq(c_and, sx_s, sm_s); let _b1 = inst_bv8_bits_bin(&mut tp, r_aub, xb, mb); tp.trans(_b0, _b1) };
        let ym_eq = { let _b0 = tp.app2_eq(c_and, sy_s, sm_s); let _b1 = inst_bv8_bits_bin(&mut tp, r_aub, yb, mb); tp.trans(_b0, _b1) };
        let xmb: [TermId; 8] =
            core::array::from_fn(|i| mk_c_and(tp.arena_mut(), xb[i], mb[i]));
        let ymb: [TermId; 8] =
            core::array::from_fn(|i| mk_c_and(tp.arena_mut(), yb[i], mb[i]));
        let rhs_to_bits = { let _b0 = tp.app2_eq(c_xor, xm_eq, ym_eq); let _b1 = inst_bv8_bits_bin(&mut tp, r_xub, xmb, ymb); tp.trans(_b0, _b1) };
        let rhs_s = tp.sym(rhs_to_bits);
        let goal = tp.trans_chain(&[lhs_to_bits, mid, rhs_s]);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // Helper: prove XOR-distributivity for unary bit-shift / bit-permutation ops on Bit8
    let prove_bv8_unary_xor_distrib = |core: &mut Core,
                                       op_cid: u32,
                                       op_unfold_bits: Hash,
                                       map: [Option<usize>; 8]|
     -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let b = a.ty_bool();
            let t8 = ty_bit8(&mut a);
            let vx = a.mk_fvar(0, t8);
            let vy = a.mk_fvar(1, t8);
            let xor_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_XOR, C_BXOR);
            let op_ub_c = {
                let vb: [TermId; 8] = core::array::from_fn(|i| a.mk_fvar(i as u32, b));
                let l = { let _h822 = mk_bv8_from_bits(&mut a, vb); mk_c1(&mut a, op_cid, _h822) };
                let f = mk_c_false(&mut a);
                let out: [TermId; 8] = core::array::from_fn(|i| match map[i] {
                    Some(src) => vb[src],
                    None => f,
                });
                let r = mk_bv8_from_bits(&mut a, out);
                a.mk_eq_typed(t8, l, r)
            };
            let mut tp = TheoryProof::new(&mut a);
            let (sx, xb) = prove_bv8_surj(&mut tp, vx);
            let (sy, yb) = prove_bv8_surj(&mut tp, vy);
            let sx_s = tp.sym(sx);
            let sy_s = tp.sym(sy);
            let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
            let c_op = tp.arena_mut().mk_const0(op_cid);
            let r_xub = tp.ref_thm_concl(bv8_xor_unfold_bits, xor_ub_c);
            let r_oub = tp.ref_thm_concl(op_unfold_bits, op_ub_c);

            let inst_op = |tp: &mut TheoryProof<'_>, bits: [TermId; 8]| {
                let subst: Vec<_> = bits.iter().enumerate().map(|(i, &t)| (i as u32, b, t)).collect();
                tp.inst_term(r_oub, subst)
            };

            let xy_eq = { let _b0 = tp.app2_eq(c_xor, sx_s, sy_s); let _b1 = inst_bv8_bits_bin(&mut tp, r_xub, xb, yb); tp.trans(_b0, _b1) };
            let xyb: [TermId; 8] =
                core::array::from_fn(|i| mk_c2(tp.arena_mut(), C_BXOR, xb[i], yb[i]));
            let lhs_to_bits = { let _h820 = tp.app_eq(c_op, xy_eq); let _h821 = inst_op(&mut tp, xyb); tp.trans(_h820, _h821) };

            let ox_eq = { let _h818 = tp.app_eq(c_op, sx_s); let _h819 = inst_op(&mut tp, xb); tp.trans(_h818, _h819) };
            let oy_eq = { let _h816 = tp.app_eq(c_op, sy_s); let _h817 = inst_op(&mut tp, yb); tp.trans(_h816, _h817) };
            let f = mk_c_false(tp.arena_mut());
            let oxb: [TermId; 8] = core::array::from_fn(|i| match map[i] {
                Some(src) => xb[src],
                None => f,
            });
            let oyb: [TermId; 8] = core::array::from_fn(|i| match map[i] {
                Some(src) => yb[src],
                None => f,
            });
            let rhs_to_bits = { let _b0 = tp.app2_eq(c_xor, ox_eq, oy_eq); let _b1 = inst_bv8_bits_bin(&mut tp, r_xub, oxb, oyb); tp.trans(_b0, _b1) };

            // Where `map[i]` is `None`, rewrite `F` to `BXOR F F` via `sym(bxor_ff)`.
            let ff_eq = ref_bxor_eval(&mut tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, false, false);
            let ff_s = tp.sym(ff_eq);
            let eqs: [Step; 8] = core::array::from_fn(|i| match map[i] {
                Some(src) => tp.refl(xyb[src]),
                None => ff_s,
            });
            let mid = lift_8_bit_eqs(&mut tp, eqs);
            let rhs_s = tp.sym(rhs_to_bits);
            let goal = tp.trans_chain(&[lhs_to_bits, mid, rhs_s]);
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let bv8_shl1_xor_distrib = prove_bv8_unary_xor_distrib(
        core,
        C_BV8_SHL1,
        bv8_shl1_unfold_bits,
        [None, Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)],
    )?;
    let bv8_shr1_xor_distrib = prove_bv8_unary_xor_distrib(
        core,
        C_BV8_SHR1,
        bv8_shr1_unfold_bits,
        [Some(1), Some(2), Some(3), Some(4), Some(5), Some(6), Some(7), None],
    )?;
    let bv8_rotl1_xor_distrib = prove_bv8_unary_xor_distrib(
        core,
        C_BV8_ROTL1,
        bv8_rotl1_unfold_bits,
        [Some(7), Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), Some(6)],
    )?;
    let bv8_swap_nibbles_xor_distrib = prove_bv8_unary_xor_distrib(
        core,
        C_BV8_SWAP_NIBBLES,
        bv8_swap_nibbles_unfold_bits,
        [Some(4), Some(5), Some(6), Some(7), Some(0), Some(1), Some(2), Some(3)],
    )?;

    // ---- 4. Basis Decomposition Theorem `bv8_basis_decomp` (NO 256-case split!) ----
    // `⊢ x = BV8_XOR (BV8_XOR (BV8_XOR c0 c1) (BV8_XOR c2 c3))
    //                (BV8_XOR (BV8_XOR c4 c5) (BV8_XOR c6 c7))`
    // where `ci = C_COND (bit_i x) BV8_Ei BV8_ZERO`!
    let bv8_basis_decomp = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let vx = a.mk_fvar(0, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let xor_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_XOR, C_BXOR);
        let z_def_c = { let _h815 = mk_bv8_lit(&mut a, 0); a.mk_eq_typed(t8, z, _h815) };
        let e_def_cs: [TermId; 8] = core::array::from_fn(|i| {
            let l = a.mk_const0(BV8_BASIS_CONSTS[i + 1]);
            let r = mk_bv8_lit(&mut a, 1u8 << i);
            a.mk_eq_typed(t8, l, r)
        });
        let b_zl_c = {
            let v = a.mk_fvar(0, b);
            { let _h1243 = { let _h814 = mk_c_false(&mut a); mk_c2(&mut a, C_BXOR, _h814, v) }; a.mk_eq_typed(b, _h1243, v) }
        };
        let b_zr_c = {
            let v = a.mk_fvar(0, b);
            { let _h1242 = { let _h813 = mk_c_false(&mut a); mk_c2(&mut a, C_BXOR, v, _h813) }; a.mk_eq_typed(b, _h1242, v) }
        };

        let mut tp = TheoryProof::new(&mut a);
        let (sx, xb) = prove_bv8_surj(&mut tp, vx);
        let d_z = tp.ref_thm_concl(bv8_zero_def, z_def_c);
        let d_es: [Step; 8] =
            core::array::from_fn(|i| tp.ref_thm_concl(bv8_e_defs[i], e_def_cs[i]));
        let r_xub = tp.ref_thm_concl(bv8_xor_unfold_bits, xor_ub_c);
        let r_zl = tp.ref_thm_concl(bxor_zero_l, b_zl_c);
        let r_zr = tp.ref_thm_concl(bxor_zero_r, b_zr_c);
        let ff_eq = ref_bxor_eval(&mut tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, false, false);
        let c_xor = tp.arena_mut().mk_const0(C_BV8_XOR);
        let f = mk_c_false(tp.arena_mut());

        // Step A: for each bit `i ∈ 0..8`, prove by `bool_ind` on `b_i` that
        // `C_COND b_i BV8_Ei BV8_ZERO = mk_bv8_from_bits([F, ..., b_i at pos i, ..., F])`!
        let mut single_bit_eqs = Vec::with_capacity(8);
        for i in 0..8 {
            let ei = tp.arena_mut().mk_const0(BV8_BASIS_CONSTS[i + 1]);
            let v = tp.arena_mut().mk_fvar(50, b);
            let pred = {
                let lhs = mk_c_cond(tp.arena_mut(), t8, v, ei, z);
                let arr: [TermId; 8] = core::array::from_fn(|k| if k == i { v } else { f });
                let rhs = mk_bv8_from_bits(tp.arena_mut(), arr);
                let eq = tp.arena_mut().mk_eq_typed(t8, lhs, rhs);
                mk_lam(tp.arena_mut(), 50, b, eq)
            };
            let th_t = { let _h812 = tp.cond_true_step(&logic, t8, ei, z); tp.trans(_h812, d_es[i]) };
            let th_f = { let _h811 = tp.cond_false_step(&logic, t8, ei, z); tp.trans(_h811, d_z) };
            let all_b = tp.bool_ind_step(&logic, pred, th_t, th_f);
            single_bit_eqs.push(tp.forall_elim(&logic, all_b, xb[i]));
        }

        // Helper: XOR two sparse bit-vectors with disjoint active coordinates `mask_a`, `mask_b`.
        let mut combine_sparse = |eq_a: Step,
                                  bits_a: [TermId; 8],
                                  mask_a: u8,
                                  eq_b: Step,
                                  bits_b: [TermId; 8],
                                  mask_b: u8|
         -> (Step, [TermId; 8], u8) {
            let s1 = tp.app2_eq(c_xor, eq_a, eq_b);
            let s2 = inst_bv8_bits_bin(&mut tp, r_xub, bits_a, bits_b);
            let bit_eqs: [Step; 8] = core::array::from_fn(|k| {
                let a_on = ((mask_a >> k) & 1) != 0;
                let b_on = ((mask_b >> k) & 1) != 0;
                match (a_on, b_on) {
                    (false, false) => ff_eq,
                    (true, false) => tp.inst_term(r_zr, vec![(0, b, bits_a[k])]),
                    (false, true) => tp.inst_term(r_zl, vec![(0, b, bits_b[k])]),
                    (true, true) => panic!("disjoint masks"),
                }
            });
            let out_bits: [TermId; 8] = core::array::from_fn(|k| {
                if ((mask_a >> k) & 1) != 0 {
                    bits_a[k]
                } else if ((mask_b >> k) & 1) != 0 {
                    bits_b[k]
                } else {
                    f
                }
            });
            let s3 = lift_8_bit_eqs(&mut tp, bit_eqs);
            (tp.trans_chain(&[s1, s2, s3]), out_bits, mask_a | mask_b)
        };

        let unit_bits = |i: usize| -> [TermId; 8] {
            core::array::from_fn(|k| if k == i { xb[i] } else { f })
        };
        let (e01, b01, m01) = combine_sparse(single_bit_eqs[0], unit_bits(0), 1 << 0, single_bit_eqs[1], unit_bits(1), 1 << 1);
        let (e23, b23, m23) = combine_sparse(single_bit_eqs[2], unit_bits(2), 1 << 2, single_bit_eqs[3], unit_bits(3), 1 << 3);
        let (e45, b45, m45) = combine_sparse(single_bit_eqs[4], unit_bits(4), 1 << 4, single_bit_eqs[5], unit_bits(5), 1 << 5);
        let (e67, b67, m67) = combine_sparse(single_bit_eqs[6], unit_bits(6), 1 << 6, single_bit_eqs[7], unit_bits(7), 1 << 7);

        let (elo, blo, mlo) = combine_sparse(e01, b01, m01, e23, b23, m23);
        let (ehi, bhi, mhi) = combine_sparse(e45, b45, m45, e67, b67, m67);
        let (eall, _, _) = combine_sparse(elo, blo, mlo, ehi, bhi, mhi);

        let all_eq_x = tp.trans(eall, sx);
        let goal = tp.sym(all_eq_x);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 5. Fragment 1 & 3 Predicates + Soundness Theorems ----
    let equiv_bv8_def =
        admit_or_reuse_def_const(core, C_EQUIV_BV8, 0, register_decider_sigs, mk_equiv_bv8_rhs)?;
    let equiv_bv8_unfold = admit_or_reuse_unfold_eq(
        core,
        C_EQUIV_BV8,
        equiv_bv8_def,
        |a| {
            let t8 = ty_bit8(a);
            let ft = a.ty_fun(t8, t8);
            vec![ft, ft]
        },
        mk_equiv_bv8_rhs,
    )?;

    let in_xor_affine_bv8_def = admit_or_reuse_def_const(
        core,
        C_IN_XOR_AFFINE_BV8,
        0,
        register_decider_sigs,
        mk_in_xor_affine_bv8_rhs,
    )?;
    let in_xor_affine_bv8_unfold = admit_or_reuse_unfold_eq(
        core,
        C_IN_XOR_AFFINE_BV8,
        in_xor_affine_bv8_def,
        |a| {
            let t8 = ty_bit8(a);
            vec![a.ty_fun(t8, t8)]
        },
        mk_in_xor_affine_bv8_rhs,
    )?;

    let agrees_xor_basis_bv8_def = admit_or_reuse_def_const(
        core,
        C_AGREES_XOR_BASIS_BV8,
        0,
        register_decider_sigs,
        mk_agrees_xor_basis_bv8_rhs,
    )?;
    let agrees_xor_basis_bv8_unfold = admit_or_reuse_unfold_eq(
        core,
        C_AGREES_XOR_BASIS_BV8,
        agrees_xor_basis_bv8_def,
        |a| {
            let t8 = ty_bit8(a);
            let ft = a.ty_fun(t8, t8);
            vec![ft, ft]
        },
        mk_agrees_xor_basis_bv8_rhs,
    )?;

    let xor_affine_canon_bv8_def = admit_or_reuse_def_const(
        core,
        C_XOR_AFFINE_CANON_BV8,
        0,
        register_decider_sigs,
        mk_xor_affine_canon_bv8_rhs,
    )?;
    let xor_affine_canon_bv8_unfold = admit_or_reuse_unfold_eq(
        core,
        C_XOR_AFFINE_CANON_BV8,
        xor_affine_canon_bv8_def,
        |a| vec![ty_bit8(a); 10],
        mk_xor_affine_canon_bv8_rhs,
    )?;

    let agrees_xor_undersized_no_e3_def = admit_or_reuse_def_const(
        core,
        C_AGREES_XOR_UNDERSIZED_NO_E3,
        0,
        register_decider_sigs,
        mk_agrees_xor_undersized_no_e3_rhs,
    )?;
    let agrees_xor_undersized_no_e3_unfold = admit_or_reuse_unfold_eq(
        core,
        C_AGREES_XOR_UNDERSIZED_NO_E3,
        agrees_xor_undersized_no_e3_def,
        |a| {
            let t8 = ty_bit8(a);
            let ft = a.ty_fun(t8, t8);
            vec![ft, ft]
        },
        mk_agrees_xor_undersized_no_e3_rhs,
    )?;

    let in_mask_xor_bv8_def = admit_or_reuse_def_const(
        core,
        C_IN_MASK_XOR_BV8,
        0,
        register_decider_sigs,
        mk_in_mask_xor_bv8_rhs,
    )?;
    let in_mask_xor_bv8_unfold = admit_or_reuse_unfold_eq(
        core,
        C_IN_MASK_XOR_BV8,
        in_mask_xor_bv8_def,
        |a| {
            let t8 = ty_bit8(a);
            vec![a.ty_fun(t8, t8)]
        },
        mk_in_mask_xor_bv8_rhs,
    )?;

    let agrees_extremal_bv8_def = admit_or_reuse_def_const(
        core,
        C_AGREES_EXTREMAL_BV8,
        0,
        register_decider_sigs,
        mk_agrees_extremal_bv8_rhs,
    )?;
    let agrees_extremal_bv8_unfold = admit_or_reuse_unfold_eq(
        core,
        C_AGREES_EXTREMAL_BV8,
        agrees_extremal_bv8_def,
        |a| {
            let t8 = ty_bit8(a);
            let ft = a.ty_fun(t8, t8);
            vec![ft, ft]
        },
        mk_agrees_extremal_bv8_rhs,
    )?;

    // Helper closures for referencing unfolded predicate schemas
    let mk_in_xor_unf_schema = |a: &mut HolArena| {
        let b = a.ty_bool();
        let t8 = ty_bit8(a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vx = a.mk_fvar(1, t8);
        let vy = a.mk_fvar(2, t8);
        let lhs = mk_c1(a, C_IN_XOR_AFFINE_BV8, vf);
        let fxy = { let _h810 = mk_c2(a, C_BV8_XOR, vx, vy); a.mk_app(vf, _h810) };
        let rhs_eq = { let _h1240 = { let _h808 = a.mk_app(vf, vx); let _h809 = a.mk_app(vf, vy); mk_c2(a, C_BV8_XOR, _h808, _h809) }; let _h1241 = { let _h807 = a.mk_const0(C_BV8_ZERO); a.mk_app(vf, _h807) }; mk_c2(a, C_BV8_XOR, _h1240, _h1241) };
        let eq = a.mk_eq_typed(t8, fxy, rhs_eq);
        let rhs = mk_forall_many(a, &[(1, t8), (2, t8)], eq);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mk_equiv_bv8_unf_schema = |a: &mut HolArena| {
        let b = a.ty_bool();
        let t8 = ty_bit8(a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, t8);
        let lhs = mk_c2(a, C_EQUIV_BV8, vf, vg);
        let eq = { let _h805 = a.mk_app(vf, vx); let _h806 = a.mk_app(vg, vx); a.mk_eq_typed(t8, _h805, _h806) };
        let rhs = mk_c_forall(a, 2, t8, eq);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mk_agrees_basis_unf_schema = |a: &mut HolArena| {
        let b = a.ty_bool();
        let t8 = ty_bit8(a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let lhs = mk_c2(a, C_AGREES_XOR_BASIS_BV8, vf, vg);
        let eqs: Vec<TermId> = BV8_BASIS_CONSTS
            .iter()
            .map(|&cid| {
                let p = a.mk_const0(cid);
                { let _h803 = a.mk_app(vf, p); let _h804 = a.mk_app(vg, p); a.mk_eq_typed(t8, _h803, _h804) }
            })
            .collect();
        let rhs = mk_conj_right(a, &eqs);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mk_basis_decomp_schema = |a: &mut HolArena| {
        let t8 = ty_bit8(a);
        let vx = a.mk_fvar(0, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let terms: [TermId; 8] = core::array::from_fn(|i| {
            let bi = mk_bv8_bit_extract(a, vx, i);
            let ei = a.mk_const0(BV8_BASIS_CONSTS[i + 1]);
            mk_c_cond(a, t8, bi, ei, z)
        });
        let lo = { let _h801 = mk_c2(a, C_BV8_XOR, terms[0], terms[1]); let _h802 = mk_c2(a, C_BV8_XOR, terms[2], terms[3]); mk_c2(a, C_BV8_XOR, _h801, _h802) };
        let hi = { let _h799 = mk_c2(a, C_BV8_XOR, terms[4], terms[5]); let _h800 = mk_c2(a, C_BV8_XOR, terms[6], terms[7]); mk_c2(a, C_BV8_XOR, _h799, _h800) };
        let rhs = mk_c2(a, C_BV8_XOR, lo, hi);
        a.mk_eq_typed(t8, vx, rhs)
    };

    // ---- 5a. Fragment 1 Soundness Theorem: `xor_affine_bv8_sound` ----
    // `⊢ ∀ p q. (IN_XOR_AFFINE_BV8 p ∧ (IN_XOR_AFFINE_BV8 q ∧ AGREES_XOR_BASIS_BV8 p q)) ==> EQUIV_BV8 p q`
    let xor_affine_bv8_sound = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vp = a.mk_fvar(0, ft);
        let vq = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let c_xor = a.mk_const0(C_BV8_XOR);

        let h_in_p = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vp);
        let h_in_q = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vq);
        let h_ag = mk_c2(&mut a, C_AGREES_XOR_BASIS_BV8, vp, vq);
        let hyp = { let _h798 = mk_c_and(&mut a, h_in_q, h_ag); mk_c_and(&mut a, h_in_p, _h798) };

        let in_unf_c = mk_in_xor_unf_schema(&mut a);
        let eq_unf_c = mk_equiv_bv8_unf_schema(&mut a);
        let ag_unf_c = mk_agrees_basis_unf_schema(&mut a);
        let dec_c = mk_basis_decomp_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyp = tp.assume(hyp);
        let th_in_p = tp.conj_l(&logic, a_hyp);
        let rest = tp.conj_r(&logic, a_hyp);
        let th_in_q = tp.conj_l(&logic, rest);
        let th_ag = tp.conj_r(&logic, rest);

        let r_in_unf = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
        let p_aff = { let _h797 = tp.inst_term(r_in_unf, vec![(0, ft, vp)]); tp.eq_mp(_h797, th_in_p) };
        let q_aff = { let _h796 = tp.inst_term(r_in_unf, vec![(0, ft, vq)]); tp.eq_mp(_h796, th_in_q) };

        let r_ag_unf = tp.ref_thm_concl(agrees_xor_basis_bv8_unfold, ag_unf_c);
        let mut ag_conj = { let _b0 = tp.inst_term(r_ag_unf, vec![(0, ft, vp), (1, ft, vq)]); tp.eq_mp(_b0, th_ag) };
        let mut ag_basis = Vec::with_capacity(9);
        for _ in 0..8 {
            ag_basis.push(tp.conj_l(&logic, ag_conj));
            ag_conj = tp.conj_r(&logic, ag_conj);
        }
        ag_basis.push(ag_conj);
        let eq_0 = ag_basis[0];

        // Combine `p u = q u` and `p v = q v` into `p (u ^ v) = q (u ^ v)`.
        let agree_xor = |tp: &mut TheoryProof<'_>, u: TermId, v: TermId, eq_u: Step, eq_v: Step| {
            let p_uv = tp.forall_elim_many(&logic, p_aff, &[u, v]);
            let q_uv = tp.forall_elim_many(&logic, q_aff, &[u, v]);
            let q_uv_s = tp.sym(q_uv);
            let rhs_eq = { let _h795 = tp.app2_eq(c_xor, eq_u, eq_v); tp.app2_eq(c_xor, _h795, eq_0) };
            tp.trans_chain(&[p_uv, rhs_eq, q_uv_s])
        };

        // For each bit `i`: `p (C_COND (bit_i x) ei 0) = q (C_COND (bit_i x) ei 0)`
        let mut leaf_eqs = Vec::with_capacity(8);
        let mut leaf_terms = Vec::with_capacity(8);
        for i in 0..8 {
            let ei = tp.arena_mut().mk_const0(BV8_BASIS_CONSTS[i + 1]);
            let bi = mk_bv8_bit_extract(tp.arena_mut(), vx, i);
            let vb = tp.arena_mut().mk_fvar(60, b);
            let pred = {
                let c = mk_c_cond(tp.arena_mut(), t8, vb, ei, z);
                let pc = tp.arena_mut().mk_app(vp, c);
                let qc = tp.arena_mut().mk_app(vq, c);
                let eq = tp.arena_mut().mk_eq_typed(t8, pc, qc);
                mk_lam(tp.arena_mut(), 60, b, eq)
            };
            let ct = tp.cond_true_step(&logic, t8, ei, z);
            let th_t = { let _h1238 = tp.app_eq(vp, ct); let _h1239 = { let _h794 = tp.app_eq(vq, ct); tp.sym(_h794) }; tp.trans_chain(&[_h1238, ag_basis[i + 1], _h1239]) };
            let cf = tp.cond_false_step(&logic, t8, ei, z);
            let th_f = { let _h1236 = tp.app_eq(vp, cf); let _h1237 = { let _h793 = tp.app_eq(vq, cf); tp.sym(_h793) }; tp.trans_chain(&[_h1236, eq_0, _h1237]) };
            let all_b = tp.bool_ind_step(&logic, pred, th_t, th_f);
            leaf_eqs.push(tp.forall_elim(&logic, all_b, bi));
            leaf_terms.push(mk_c_cond(tp.arena_mut(), t8, bi, ei, z));
        }

        let t01 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_terms[0], leaf_terms[1]);
        let t23 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_terms[2], leaf_terms[3]);
        let t45 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_terms[4], leaf_terms[5]);
        let t67 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_terms[6], leaf_terms[7]);
        let tlo = mk_c2(tp.arena_mut(), C_BV8_XOR, t01, t23);
        let thi = mk_c2(tp.arena_mut(), C_BV8_XOR, t45, t67);

        let e01 = agree_xor(&mut tp, leaf_terms[0], leaf_terms[1], leaf_eqs[0], leaf_eqs[1]);
        let e23 = agree_xor(&mut tp, leaf_terms[2], leaf_terms[3], leaf_eqs[2], leaf_eqs[3]);
        let e45 = agree_xor(&mut tp, leaf_terms[4], leaf_terms[5], leaf_eqs[4], leaf_eqs[5]);
        let e67 = agree_xor(&mut tp, leaf_terms[6], leaf_terms[7], leaf_eqs[6], leaf_eqs[7]);
        let elo = agree_xor(&mut tp, t01, t23, e01, e23);
        let ehi = agree_xor(&mut tp, t45, t67, e45, e67);
        let eall = agree_xor(&mut tp, tlo, thi, elo, ehi);

        let r_dec = tp.ref_thm_concl(bv8_basis_decomp, dec_c);
        let dec_x = tp.inst_term(r_dec, vec![(0, t8, vx)]);
        let px_eq_qx = { let _h1234 = tp.app_eq(vp, dec_x); let _h1235 = { let _h792 = tp.app_eq(vq, dec_x); tp.sym(_h792) }; tp.trans_chain(&[_h1234, eall, _h1235]) };

        let all_x = tp.forall_intro(&logic, 2, t8, px_eq_qx);
        let r_eq_unf = tp.ref_thm_concl(equiv_bv8_unfold, eq_unf_c);
        let eq_pq = { let _h791 = tp.inst_term(r_eq_unf, vec![(0, ft, vp), (1, ft, vq)]); tp.eq_mp_rev(_h791, all_x) };
        let imp = tp.disch(&logic, hyp, eq_pq);
        let goal = tp.forall_intro_many(&logic, &[(0, ft), (1, ft)], imp);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 5b. Canonical XOR-Affine Normal-Form Soundness: `xor_affine_bv8_canon_sound` ----
    // Proves `∀ p. IN_XOR_AFFINE_BV8 p ==> EQUIV_BV8 p (XOR_AFFINE_CANON_BV8 (p 0) (p e0 ^ p 0) ...)`
    // by showing `XOR_AFFINE_CANON_BV8` is in `IN_XOR_AFFINE_BV8`? Even cleaner and shorter:
    // directly rewrite `p(x)` via `bv8_basis_decomp` + `p(a ^ b) = (p(a) ^ p(b)) ^ p(0)` + XOR cancel!
    let xor_affine_bv8_canon_sound = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vp = a.mk_fvar(0, ft);
        let vx = a.mk_fvar(1, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let p0 = a.mk_app(vp, z);
        let cols: [TermId; 8] = core::array::from_fn(|i| {
            let ei = a.mk_const0(BV8_BASIS_CONSTS[i + 1]);
            let pei = a.mk_app(vp, ei);
            mk_c2(&mut a, C_BV8_XOR, pei, p0)
        });
        let canon_c = a.mk_const0(C_XOR_AFFINE_CANON_BV8);
        let mut canon_args = vec![p0];
        canon_args.extend_from_slice(&cols);
        let canon_p = mk_app_many(&mut a, canon_c, &canon_args);

        let h_in_p = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vp);
        let in_unf_c = mk_in_xor_unf_schema(&mut a);
        let eq_unf_c = mk_equiv_bv8_unf_schema(&mut a);
        let dec_c = mk_basis_decomp_schema(&mut a);
        let canon_unf_c = {
            let vars: Vec<TermId> = (0..10).map(|i| a.mk_fvar(i, t8)).collect();
            let lhs = mk_app_many(&mut a, canon_c, &vars);
            let terms: [TermId; 8] = core::array::from_fn(|i| {
                let bi = mk_bv8_bit_extract(&mut a, vars[9], i);
                mk_c_cond(&mut a, t8, bi, vars[i + 1], z)
            });
            let lo = { let _h789 = mk_c2(&mut a, C_BV8_XOR, terms[0], terms[1]); let _h790 = mk_c2(&mut a, C_BV8_XOR, terms[2], terms[3]); mk_c2(&mut a, C_BV8_XOR, _h789, _h790) };
            let hi = { let _h787 = mk_c2(&mut a, C_BV8_XOR, terms[4], terms[5]); let _h788 = mk_c2(&mut a, C_BV8_XOR, terms[6], terms[7]); mk_c2(&mut a, C_BV8_XOR, _h787, _h788) };
            let rhs = { let _h786 = mk_c2(&mut a, C_BV8_XOR, lo, hi); mk_c2(&mut a, C_BV8_XOR, vars[0], _h786) };
            a.mk_eq_typed(t8, lhs, rhs)
        };
        let assoc_c = {
            let (v0, v1, v2) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8), a.mk_fvar(2, t8));
            let l = { let _h785 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h785, v2) };
            let r = { let _h784 = mk_c2(&mut a, C_BV8_XOR, v1, v2); mk_c2(&mut a, C_BV8_XOR, v0, _h784) };
            a.mk_eq_typed(t8, l, r)
        };
        let comm_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            let l = mk_c2(&mut a, C_BV8_XOR, v0, v1);
            let r = mk_c2(&mut a, C_BV8_XOR, v1, v0);
            a.mk_eq_typed(t8, l, r)
        };
        let zr_c = {
            let v0 = a.mk_fvar(0, t8);
            { let _h783 = mk_c2(&mut a, C_BV8_XOR, v0, z); a.mk_eq_typed(t8, _h783, v0) }
        };
        let cancel_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            let l = { let _h782 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h782, v1) };
            a.mk_eq_typed(t8, l, v0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_in_p = tp.assume(h_in_p);
        let r_in_unf = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
        let p_aff = { let _h781 = tp.inst_term(r_in_unf, vec![(0, ft, vp)]); tp.eq_mp(_h781, a_in_p) };
        let r_assoc = tp.ref_thm_concl(bv8_xor_assoc, assoc_c);
        let r_comm = tp.ref_thm_concl(bv8_xor_comm, comm_c);
        let r_zr = tp.ref_thm_concl(bv8_xor_zero_r, zr_c);
        let r_cancel = tp.ref_thm_concl(bv8_xor_cancel_r, cancel_c);

        // Helper: from `p u = p0 ^ lu` and `p v = p0 ^ lv`, derive `p (u ^ v) = p0 ^ (lu ^ lv)`!
        let combine_lin = |tp: &mut TheoryProof<'_>,
                           u: TermId,
                           v: TermId,
                           lu: TermId,
                           lv: TermId,
                           eq_u: Step,
                           eq_v: Step|
         -> Step {
            let s0 = tp.forall_elim_many(&logic, p_aff, &[u, v]);
            // (p u ^ p v) ^ p0 = ((p0 ^ lu) ^ (p0 ^ lv)) ^ p0
            let rp0 = tp.refl(p0);
            let s1 = { let _h780 = tp.app2_eq(c_xor, eq_u, eq_v); tp.app2_eq(c_xor, _h780, rp0) };
            // ((p0 ^ lu) ^ (p0 ^ lv)) ^ p0
            // Step 1: assoc -> (p0 ^ lu) ^ ((p0 ^ lv) ^ p0)
            let p0_lu = mk_c2(tp.arena_mut(), C_BV8_XOR, p0, lu);
            let p0_lv = mk_c2(tp.arena_mut(), C_BV8_XOR, p0, lv);
            let s2 = tp.inst_term(r_assoc, vec![(0, t8, p0_lu), (1, t8, p0_lv), (2, t8, p0)]);
            // Step 2: (p0 ^ lv) ^ p0 = (lv ^ p0) ^ p0 = lv
            let c_p0_lv = tp.inst_term(r_comm, vec![(0, t8, p0), (1, t8, lv)]);
            let s3a = tp.app2_eq(c_xor, c_p0_lv, rp0);
            let s3b = tp.inst_term(r_cancel, vec![(0, t8, lv), (1, t8, p0)]);
            let s3_inner = tp.trans(s3a, s3b);
            let r_p0lu = tp.refl(p0_lu);
            let s3 = tp.app2_eq(c_xor, r_p0lu, s3_inner);
            // Step 3: (p0 ^ lu) ^ lv = p0 ^ (lu ^ lv)
            let s4 = tp.inst_term(r_assoc, vec![(0, t8, p0), (1, t8, lu), (2, t8, lv)]);
            tp.trans_chain(&[s0, s1, s2, s3, s4])
        };

        // Leaf `i`: `p (C_COND bi ei 0) = p0 ^ (C_COND bi (p ei ^ p0) 0)`
        let mut leaf_eqs = Vec::with_capacity(8);
        let mut leaf_in = Vec::with_capacity(8);
        let mut leaf_out = Vec::with_capacity(8);
        for i in 0..8 {
            let ei = tp.arena_mut().mk_const0(BV8_BASIS_CONSTS[i + 1]);
            let bi = mk_bv8_bit_extract(tp.arena_mut(), vx, i);
            let col_i = cols[i];
            let vb = tp.arena_mut().mk_fvar(61, b);
            let pred = {
                let cond_c = mk_c_cond(tp.arena_mut(), t8, vb, ei, z);
                let lhs = tp.arena_mut().mk_app(vp, cond_c);
                let rhs = { let _h779 = mk_c_cond(tp.arena_mut(), t8, vb, col_i, z); mk_c2(tp.arena_mut(), C_BV8_XOR, p0, _h779) };
                { let _h778 = tp.arena_mut().mk_eq_typed(t8, lhs, rhs); mk_lam(tp.arena_mut(), 61, b, _h778) }
            };
            // b = T: p ei = p0 ^ (p ei ^ p0)
            let ct1 = tp.cond_true_step(&logic, t8, ei, z);
            let ct2 = tp.cond_true_step(&logic, t8, col_i, z);
            let pei = tp.arena_mut().mk_app(vp, ei);
            let cancel_pei = tp.inst_term(r_cancel, vec![(0, t8, pei), (1, t8, p0)]);
            let comm_pei = tp.inst_term(r_comm, vec![(0, t8, p0), (1, t8, col_i)]);
            let pei_eq = { let _h776 = tp.sym(cancel_pei); let _h777 = tp.sym(comm_pei); tp.trans(_h776, _h777) };
            let rp0 = tp.refl(p0);
            let th_t = { let _h1232 = tp.app_eq(vp, ct1); let _h1233 = { let _h775 = tp.app2_eq(c_xor, rp0, ct2); tp.sym(_h775) }; tp.trans_chain(&[_h1232, pei_eq, _h1233]) };
            // b = F: p 0 = p0 ^ 0
            let cf1 = tp.cond_false_step(&logic, t8, ei, z);
            let cf2 = tp.cond_false_step(&logic, t8, col_i, z);
            let zr_p0 = tp.inst_term(r_zr, vec![(0, t8, p0)]);
            let th_f = { let _h1229 = tp.app_eq(vp, cf1); let _h1230 = tp.sym(zr_p0); let _h1231 = { let _h774 = tp.app2_eq(c_xor, rp0, cf2); tp.sym(_h774) }; tp.trans_chain(&[_h1229, _h1230, _h1231]) };
            let all_b = tp.bool_ind_step(&logic, pred, th_t, th_f);
            leaf_eqs.push(tp.forall_elim(&logic, all_b, bi));
            leaf_in.push(mk_c_cond(tp.arena_mut(), t8, bi, ei, z));
            leaf_out.push(mk_c_cond(tp.arena_mut(), t8, bi, col_i, z));
        }

        let in01 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_in[0], leaf_in[1]);
        let in23 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_in[2], leaf_in[3]);
        let in45 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_in[4], leaf_in[5]);
        let in67 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_in[6], leaf_in[7]);
        let inlo = mk_c2(tp.arena_mut(), C_BV8_XOR, in01, in23);
        let inhi = mk_c2(tp.arena_mut(), C_BV8_XOR, in45, in67);

        let out01 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_out[0], leaf_out[1]);
        let out23 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_out[2], leaf_out[3]);
        let out45 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_out[4], leaf_out[5]);
        let out67 = mk_c2(tp.arena_mut(), C_BV8_XOR, leaf_out[6], leaf_out[7]);
        let outlo = mk_c2(tp.arena_mut(), C_BV8_XOR, out01, out23);
        let outhi = mk_c2(tp.arena_mut(), C_BV8_XOR, out45, out67);

        let e01 = combine_lin(&mut tp, leaf_in[0], leaf_in[1], leaf_out[0], leaf_out[1], leaf_eqs[0], leaf_eqs[1]);
        let e23 = combine_lin(&mut tp, leaf_in[2], leaf_in[3], leaf_out[2], leaf_out[3], leaf_eqs[2], leaf_eqs[3]);
        let e45 = combine_lin(&mut tp, leaf_in[4], leaf_in[5], leaf_out[4], leaf_out[5], leaf_eqs[4], leaf_eqs[5]);
        let e67 = combine_lin(&mut tp, leaf_in[6], leaf_in[7], leaf_out[6], leaf_out[7], leaf_eqs[6], leaf_eqs[7]);
        let elo = combine_lin(&mut tp, in01, in23, out01, out23, e01, e23);
        let ehi = combine_lin(&mut tp, in45, in67, out45, out67, e45, e67);
        let eall = combine_lin(&mut tp, inlo, inhi, outlo, outhi, elo, ehi);

        let r_dec = tp.ref_thm_concl(bv8_basis_decomp, dec_c);
        let dec_x = tp.inst_term(r_dec, vec![(0, t8, vx)]);
        let r_cu = tp.ref_thm_concl(xor_affine_canon_bv8_unfold, canon_unf_c);
        let mut cu_subst = Vec::with_capacity(10);
        cu_subst.push((0, t8, p0));
        for (i, &col) in cols.iter().enumerate() {
            cu_subst.push(((i + 1) as u32, t8, col));
        }
        cu_subst.push((9, t8, vx));
        let cu_inst = tp.inst_term(r_cu, cu_subst);
        let px_eq_canon = { let _h772 = tp.app_eq(vp, dec_x); let _h773 = tp.sym(cu_inst); tp.trans_chain(&[_h772, eall, _h773]) };

        let all_x = tp.forall_intro(&logic, 1, t8, px_eq_canon);
        let r_eq_unf = tp.ref_thm_concl(equiv_bv8_unfold, eq_unf_c);
        let eq_goal = { let _h771 = tp.inst_term(r_eq_unf, vec![(0, ft, vp), (1, ft, canon_p)]); tp.eq_mp_rev(_h771, all_x) };
        let imp = tp.disch(&logic, h_in_p, eq_goal);
        let goal = tp.forall_intro(&logic, 0, ft, imp);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 6. Compositional Closure Lemmas for `IN_XOR_AFFINE_BV8` (9 schematic lemmas) ----

    // 6a. `xor_affine_id`: `⊢ IN_XOR_AFFINE_BV8 (\x. x)`
    let xor_affine_id = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vx = a.mk_fvar(1, t8);
        let vy = a.mk_fvar(2, t8);
        let id_lam = mk_lam(&mut a, 1, t8, vx);
        let z = a.mk_const0(C_BV8_ZERO);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let in_unf_c = mk_in_xor_unf_schema(&mut a);
        let zr_c = {
            let v0 = a.mk_fvar(0, t8);
            { let _h770 = mk_c2(&mut a, C_BV8_XOR, v0, z); a.mk_eq_typed(t8, _h770, v0) }
        };
        let mut tp = TheoryProof::new(&mut a);
        let xy = mk_c2(tp.arena_mut(), C_BV8_XOR, vx, vy);
        let b_xy = tp.beta(id_lam, xy);
        let b_x = tp.beta(id_lam, vx);
        let b_y = tp.beta(id_lam, vy);
        let b_0 = tp.beta(id_lam, z);
        let r_zr = tp.ref_thm_concl(bv8_xor_zero_r, zr_c);
        let s_zr = tp.inst_term(r_zr, vec![(0, t8, xy)]);
        let rhs_to_xy = { let _h1228 = { let _h769 = tp.app2_eq(c_xor, b_x, b_y); tp.app2_eq(c_xor, _h769, b_0) }; tp.trans(_h1228, s_zr) };
        let eq = { let _h768 = tp.sym(rhs_to_xy); tp.trans(b_xy, _h768) };
        let all_xy = tp.forall_intro_many(&logic, &[(1, t8), (2, t8)], eq);
        let r_in = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
        let goal = { let _h767 = tp.inst_term(r_in, vec![(0, ft, id_lam)]); tp.eq_mp_rev(_h767, all_xy) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6b. `xor_affine_const`: `⊢ IN_XOR_AFFINE_BV8 (\x. v0)`
    let xor_affine_const = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vc = a.mk_fvar(0, t8);
        let vx = a.mk_fvar(1, t8);
        let vy = a.mk_fvar(2, t8);
        let c_lam = mk_lam(&mut a, 1, t8, vc);
        let z = a.mk_const0(C_BV8_ZERO);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let in_unf_c = mk_in_xor_unf_schema(&mut a);
        let self_c = {
            let v0 = a.mk_fvar(0, t8);
            { let _h766 = mk_c2(&mut a, C_BV8_XOR, v0, v0); a.mk_eq_typed(t8, _h766, z) }
        };
        let zl_c = {
            let v0 = a.mk_fvar(0, t8);
            { let _h765 = mk_c2(&mut a, C_BV8_XOR, z, v0); a.mk_eq_typed(t8, _h765, v0) }
        };
        let mut tp = TheoryProof::new(&mut a);
        let xy = mk_c2(tp.arena_mut(), C_BV8_XOR, vx, vy);
        let b_xy = tp.beta(c_lam, xy);
        let b_x = tp.beta(c_lam, vx);
        let b_y = tp.beta(c_lam, vy);
        let b_0 = tp.beta(c_lam, z);
        let r_self = tp.ref_thm_concl(bv8_xor_self, self_c);
        let r_zl = tp.ref_thm_concl(bv8_xor_zero_l, zl_c);
        let cc_0 = tp.inst_term(r_self, vec![(0, t8, vc)]);
        let zc_c = tp.inst_term(r_zl, vec![(0, t8, vc)]);
        let rc = tp.refl(vc);
        let rhs_to_c = { let _h1226 = { let _h764 = tp.app2_eq(c_xor, b_x, b_y); tp.app2_eq(c_xor, _h764, b_0) }; let _h1227 = tp.app2_eq(c_xor, cc_0, rc); tp.trans_chain(&[_h1226, _h1227, zc_c]) };
        let eq = { let _h763 = tp.sym(rhs_to_c); tp.trans(b_xy, _h763) };
        let all_xy = tp.forall_intro_many(&logic, &[(1, t8), (2, t8)], eq);
        let r_in = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
        let goal = { let _h762 = tp.inst_term(r_in, vec![(0, ft, c_lam)]); tp.eq_mp_rev(_h762, all_xy) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6c. `xor_affine_xor`: `⊢ IN_XOR_AFFINE_BV8 v0 ==> IN_XOR_AFFINE_BV8 v1 ==> IN_XOR_AFFINE_BV8 (\x. BV8_XOR (v0 x) (v1 x))`
    let xor_affine_xor = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, t8);
        let vy = a.mk_fvar(3, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let fg_lam = { let _h1225 = { let _h760 = a.mk_app(vf, vx); let _h761 = a.mk_app(vg, vx); mk_c2(&mut a, C_BV8_XOR, _h760, _h761) }; mk_lam(&mut a, 2, t8, _h1225) };
        let h_f = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vf);
        let h_g = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vg);
        let in_unf_c = mk_in_xor_unf_schema(&mut a);
        let assoc_c = {
            let (v0, v1, v2) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8), a.mk_fvar(2, t8));
            let l = { let _h759 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h759, v2) };
            let r = { let _b0 = mk_c2(&mut a, C_BV8_XOR, v1, v2); mk_c2(&mut a, C_BV8_XOR, v0, _b0) };
            a.mk_eq_typed(t8, l, r)
        };
        let comm_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            { let _h757 = mk_c2(&mut a, C_BV8_XOR, v0, v1); let _h758 = mk_c2(&mut a, C_BV8_XOR, v1, v0); a.mk_eq_typed(t8, _h757, _h758) }
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_f = tp.assume(h_f);
        let a_g = tp.assume(h_g);
        let r_in = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
        let r_assoc = tp.ref_thm_concl(bv8_xor_assoc, assoc_c);
        let r_comm = tp.ref_thm_concl(bv8_xor_comm, comm_c);

        // Helper: 4-way XOR interchange `(a ^ b) ^ (c ^ d) = (a ^ c) ^ (b ^ d)`
        let interchange = |tp: &mut TheoryProof<'_>, a0: TermId, b0: TermId, c0: TermId, d0: TermId| {
            let ab = mk_c2(tp.arena_mut(), C_BV8_XOR, a0, b0);
            let cd = mk_c2(tp.arena_mut(), C_BV8_XOR, c0, d0);
            let bc = mk_c2(tp.arena_mut(), C_BV8_XOR, b0, c0);
            let cb = mk_c2(tp.arena_mut(), C_BV8_XOR, c0, b0);
            let bd = mk_c2(tp.arena_mut(), C_BV8_XOR, b0, d0);
            let ac = mk_c2(tp.arena_mut(), C_BV8_XOR, a0, c0);
            let ra = tp.refl(a0);
            let rd = tp.refl(d0);
            // (a ^ b) ^ (c ^ d) = a ^ (b ^ (c ^ d))
            let s1 = tp.inst_term(r_assoc, vec![(0, t8, a0), (1, t8, b0), (2, t8, cd)]);
            // b ^ (c ^ d) = (b ^ c) ^ d = (c ^ b) ^ d = c ^ (b ^ d)
            let s2a = { let _h756 = tp.inst_term(r_assoc, vec![(0, t8, b0), (1, t8, c0), (2, t8, d0)]); tp.sym(_h756) };
            let s2b = { let _h755 = tp.inst_term(r_comm, vec![(0, t8, b0), (1, t8, c0)]); tp.app2_eq(c_xor, _h755, rd) };
            let s2c = tp.inst_term(r_assoc, vec![(0, t8, c0), (1, t8, b0), (2, t8, d0)]);
            let s2 = { let _h754 = tp.trans_chain(&[s2a, s2b, s2c]); tp.app2_eq(c_xor, ra, _h754) };
            // a ^ (c ^ (b ^ d)) = (a ^ c) ^ (b ^ d)
            let s3 = { let _h753 = tp.inst_term(r_assoc, vec![(0, t8, a0), (1, t8, c0), (2, t8, bd)]); tp.sym(_h753) };
            let _ = (ab, bc, cb, ac);
            tp.trans_chain(&[s1, s2, s3])
        };

        let f_all = { let _h752 = tp.inst_term(r_in, vec![(0, ft, vf)]); tp.eq_mp(_h752, a_f) };
        let g_all = { let _b0 = tp.inst_term(r_in, vec![(0, ft, vg)]); tp.eq_mp(_b0, a_g) };
        let f_xy = tp.forall_elim_many(&logic, f_all, &[vx, vy]);
        let g_xy = tp.forall_elim_many(&logic, g_all, &[vx, vy]);

        let xy = mk_c2(tp.arena_mut(), C_BV8_XOR, vx, vy);
        let b_xy = tp.beta(fg_lam, xy);
        let b_x = tp.beta(fg_lam, vx);
        let b_y = tp.beta(fg_lam, vy);
        let b_0 = tp.beta(fg_lam, z);

        let fx = tp.arena_mut().mk_app(vf, vx);
        let fy = tp.arena_mut().mk_app(vf, vy);
        let f0 = tp.arena_mut().mk_app(vf, z);
        let gx = tp.arena_mut().mk_app(vg, vx);
        let gy = tp.arena_mut().mk_app(vg, vy);
        let g0 = tp.arena_mut().mk_app(vg, z);
        let fxfy = mk_c2(tp.arena_mut(), C_BV8_XOR, fx, fy);
        let gxgy = mk_c2(tp.arena_mut(), C_BV8_XOR, gx, gy);
        let f0g0 = mk_c2(tp.arena_mut(), C_BV8_XOR, f0, g0);

        let lhs_1 = { let _h751 = tp.app2_eq(c_xor, f_xy, g_xy); tp.trans(b_xy, _h751) };
        let lhs_2 = interchange(&mut tp, fxfy, f0, gxgy, g0);
        let lhs_3 = { let _h749 = interchange(&mut tp, fx, fy, gx, gy); let _h750 = tp.refl(f0g0); tp.app2_eq(c_xor, _h749, _h750) };
        let rhs_to_mid = { let _h748 = tp.app2_eq(c_xor, b_x, b_y); tp.app2_eq(c_xor, _h748, b_0) };
        let eq = { let _h747 = tp.sym(rhs_to_mid); tp.trans_chain(&[lhs_1, lhs_2, lhs_3, _h747]) };

        let all_xy = tp.forall_intro_many(&logic, &[(2, t8), (3, t8)], eq);
        let mem = { let _h746 = tp.inst_term(r_in, vec![(0, ft, fg_lam)]); tp.eq_mp_rev(_h746, all_xy) };
        let goal = tp.disch_many(&logic, &[h_f, h_g], mem);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // Helper: prove closure of `IN_XOR_AFFINE_BV8` under any XOR-distributive unary op
    // (or `and_mask` with parameter `v1 : Bit8`)!
    let prove_linear_post_closure = |core: &mut Core,
                                     has_param: bool,
                                     apply_op: fn(&mut HolArena, TermId, TermId) -> TermId,
                                     dist_hash: Hash|
     -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let t8 = ty_bit8(&mut a);
            let ft = a.ty_fun(t8, t8);
            let vf = a.mk_fvar(0, ft);
            let vm = a.mk_fvar(1, t8);
            let vx = a.mk_fvar(2, t8);
            let vy = a.mk_fvar(3, t8);
            let z = a.mk_const0(C_BV8_ZERO);
            let c_xor = a.mk_const0(C_BV8_XOR);
            let out_lam = { let _h1224 = { let _h745 = a.mk_app(vf, vx); apply_op(&mut a, _h745, vm) }; mk_lam(&mut a, 2, t8, _h1224) };
            let h_f = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vf);
            let in_unf_c = mk_in_xor_unf_schema(&mut a);
            let dist_c = {
                let v0 = a.mk_fvar(0, t8);
                let v1 = a.mk_fvar(1, t8);
                let v2 = a.mk_fvar(2, t8);
                let l = { let _h744 = mk_c2(&mut a, C_BV8_XOR, v0, v1); apply_op(&mut a, _h744, v2) };
                let r = { let _b0 = apply_op(&mut a, v0, v2); let _b1 = apply_op(&mut a, v1, v2); mk_c2(&mut a, C_BV8_XOR, _b0, _b1) };
                a.mk_eq_typed(t8, l, r)
            };

            let mut tp = TheoryProof::new(&mut a);
            let a_f = tp.assume(h_f);
            let r_in = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
            let r_dist = tp.ref_thm_concl(dist_hash, dist_c);
            let inst_dist = |tp: &mut TheoryProof<'_>, u: TermId, v: TermId| {
                if has_param {
                    tp.inst_term(r_dist, vec![(0, t8, u), (1, t8, v), (2, t8, vm)])
                } else {
                    tp.inst_term(r_dist, vec![(0, t8, u), (1, t8, v)])
                }
            };
            let app_op_eq = |tp: &mut TheoryProof<'_>, eq: Step| {
                let ctx = {
                    let vt = tp.arena_mut().mk_fvar(70, t8);
                    { let _h743 = apply_op(tp.arena_mut(), vt, vm); mk_lam(tp.arena_mut(), 70, t8, _h743) }
                };
                tp.rewrite_ctx(ctx, eq)
            };

            let f_all = { let _h742 = tp.inst_term(r_in, vec![(0, ft, vf)]); tp.eq_mp(_h742, a_f) };
            let f_xy = tp.forall_elim_many(&logic, f_all, &[vx, vy]);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let fy = tp.arena_mut().mk_app(vf, vy);
            let f0 = tp.arena_mut().mk_app(vf, z);
            let fxfy = mk_c2(tp.arena_mut(), C_BV8_XOR, fx, fy);

            let xy = mk_c2(tp.arena_mut(), C_BV8_XOR, vx, vy);
            let b_xy = tp.beta(out_lam, xy);
            let b_x = tp.beta(out_lam, vx);
            let b_y = tp.beta(out_lam, vy);
            let b_0 = tp.beta(out_lam, z);

            let s1 = { let _h741 = app_op_eq(&mut tp, f_xy); tp.trans(b_xy, _h741) };
            let s2 = inst_dist(&mut tp, fxfy, f0);
            let op_f0 = apply_op(tp.arena_mut(), f0, vm);
            let s3 = { let _h739 = inst_dist(&mut tp, fx, fy); let _h740 = tp.refl(op_f0); tp.app2_eq(c_xor, _h739, _h740) };
            let rhs_to_mid = { let _h738 = tp.app2_eq(c_xor, b_x, b_y); tp.app2_eq(c_xor, _h738, b_0) };
            let eq = { let _h737 = tp.sym(rhs_to_mid); tp.trans_chain(&[s1, s2, s3, _h737]) };

            let all_xy = tp.forall_intro_many(&logic, &[(2, t8), (3, t8)], eq);
            let mem = { let _h736 = tp.inst_term(r_in, vec![(0, ft, out_lam)]); tp.eq_mp_rev(_h736, all_xy) };
            let goal = tp.disch(&logic, h_f, mem);
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let xor_affine_and_mask = prove_linear_post_closure(
        core,
        true,
        |a, t, m| mk_c2(a, C_BV8_AND, t, m),
        bv8_and_xor_distrib,
    )?;
    let xor_affine_shl1 = prove_linear_post_closure(
        core,
        false,
        |a, t, _| mk_c1(a, C_BV8_SHL1, t),
        bv8_shl1_xor_distrib,
    )?;
    let xor_affine_shr1 = prove_linear_post_closure(
        core,
        false,
        |a, t, _| mk_c1(a, C_BV8_SHR1, t),
        bv8_shr1_xor_distrib,
    )?;
    let xor_affine_rotl1 = prove_linear_post_closure(
        core,
        false,
        |a, t, _| mk_c1(a, C_BV8_ROTL1, t),
        bv8_rotl1_xor_distrib,
    )?;
    let xor_affine_swap_nibbles = prove_linear_post_closure(
        core,
        false,
        |a, t, _| mk_c1(a, C_BV8_SWAP_NIBBLES, t),
        bv8_swap_nibbles_xor_distrib,
    )?;

    // 6i. `xor_affine_compose`: `⊢ IN_XOR_AFFINE_BV8 v0 ==> IN_XOR_AFFINE_BV8 v1 ==> IN_XOR_AFFINE_BV8 (\x. v0 (v1 x))`
    let xor_affine_compose = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, t8);
        let vy = a.mk_fvar(3, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let comp_lam = { let _h1223 = { let _h735 = a.mk_app(vg, vx); a.mk_app(vf, _h735) }; mk_lam(&mut a, 2, t8, _h1223) };
        let h_f = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vf);
        let h_g = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vg);
        let in_unf_c = mk_in_xor_unf_schema(&mut a);
        let assoc_c = {
            let (v0, v1, v2) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8), a.mk_fvar(2, t8));
            let l = { let _h734 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h734, v2) };
            let r = { let _b0 = mk_c2(&mut a, C_BV8_XOR, v1, v2); mk_c2(&mut a, C_BV8_XOR, v0, _b0) };
            a.mk_eq_typed(t8, l, r)
        };
        let comm_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            { let _h732 = mk_c2(&mut a, C_BV8_XOR, v0, v1); let _h733 = mk_c2(&mut a, C_BV8_XOR, v1, v0); a.mk_eq_typed(t8, _h732, _h733) }
        };
        let cancel_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            let l = { let _h731 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h731, v1) };
            a.mk_eq_typed(t8, l, v0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_f = tp.assume(h_f);
        let a_g = tp.assume(h_g);
        let r_in = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
        let r_assoc = tp.ref_thm_concl(bv8_xor_assoc, assoc_c);
        let r_comm = tp.ref_thm_concl(bv8_xor_comm, comm_c);
        let r_cancel = tp.ref_thm_concl(bv8_xor_cancel_r, cancel_c);

        let f_all = { let _h730 = tp.inst_term(r_in, vec![(0, ft, vf)]); tp.eq_mp(_h730, a_f) };
        let g_all = { let _b0 = tp.inst_term(r_in, vec![(0, ft, vg)]); tp.eq_mp(_b0, a_g) };
        let gx = tp.arena_mut().mk_app(vg, vx);
        let gy = tp.arena_mut().mk_app(vg, vy);
        let g0 = tp.arena_mut().mk_app(vg, z);
        let gxgy = mk_c2(tp.arena_mut(), C_BV8_XOR, gx, gy);
        let fgx = tp.arena_mut().mk_app(vf, gx);
        let fgy = tp.arena_mut().mk_app(vf, gy);
        let fg0 = tp.arena_mut().mk_app(vf, g0);
        let f0 = tp.arena_mut().mk_app(vf, z);
        let fgx_fgy = mk_c2(tp.arena_mut(), C_BV8_XOR, fgx, fgy);

        let xy = mk_c2(tp.arena_mut(), C_BV8_XOR, vx, vy);
        let b_xy = tp.beta(comp_lam, xy);
        let b_x = tp.beta(comp_lam, vx);
        let b_y = tp.beta(comp_lam, vy);
        let b_0 = tp.beta(comp_lam, z);

        // f(g(x^y)) = f((g x ^ g y) ^ g 0)
        //           = (f(g x ^ g y) ^ f(g 0)) ^ f 0
        //           = (((f(g x) ^ f(g y)) ^ f 0) ^ f(g 0)) ^ f 0
        //           = (f(g x) ^ f(g y)) ^ f(g 0)
        let g_xy = tp.forall_elim_many(&logic, g_all, &[vx, vy]);
        let s1 = { let _h729 = tp.app_eq(vf, g_xy); tp.trans(b_xy, _h729) };
        let s2 = tp.forall_elim_many(&logic, f_all, &[gxgy, g0]);
        let s3_inner = tp.forall_elim_many(&logic, f_all, &[gx, gy]);
        let s3 = { let _h1221 = { let _h728 = tp.refl(fg0); tp.app2_eq(c_xor, s3_inner, _h728) }; let _h1222 = tp.refl(f0); tp.app2_eq(c_xor, _h1221, _h1222) };
        // ((A ^ f0) ^ fg0) ^ f0 = (A ^ (f0 ^ fg0)) ^ f0 = (A ^ (fg0 ^ f0)) ^ f0
        // = ((A ^ fg0) ^ f0) ^ f0 = A ^ fg0
        let a_f0 = mk_c2(tp.arena_mut(), C_BV8_XOR, fgx_fgy, f0);
        let _ = a_f0;
        let s4a = tp.inst_term(r_assoc, vec![(0, t8, fgx_fgy), (1, t8, f0), (2, t8, fg0)]);
        let s4b = { let _h726 = tp.refl(fgx_fgy); let _h727 = tp.inst_term(r_comm, vec![(0, t8, f0), (1, t8, fg0)]); tp.app2_eq(c_xor, _h726, _h727) };
        let s4c = { let _h725 = tp.inst_term(r_assoc, vec![(0, t8, fgx_fgy), (1, t8, fg0), (2, t8, f0)]); tp.sym(_h725) };
        let s4 = { let _h723 = tp.trans_chain(&[s4a, s4b, s4c]); let _h724 = tp.refl(f0); tp.app2_eq(c_xor, _h723, _h724) };
        let a_fg0 = mk_c2(tp.arena_mut(), C_BV8_XOR, fgx_fgy, fg0);
        let s5 = tp.inst_term(r_cancel, vec![(0, t8, a_fg0), (1, t8, f0)]);
        let rhs_to_mid = { let _h722 = tp.app2_eq(c_xor, b_x, b_y); tp.app2_eq(c_xor, _h722, b_0) };
        let eq = { let _b0 = tp.sym(rhs_to_mid); tp.trans_chain(&[s1, s2, s3, s4, s5, _b0]) };

        let all_xy = tp.forall_intro_many(&logic, &[(2, t8), (3, t8)], eq);
        let mem = { let _h721 = tp.inst_term(r_in, vec![(0, ft, comp_lam)]); tp.eq_mp_rev(_h721, all_xy) };
        let goal = tp.disch_many(&logic, &[h_f, h_g], mem);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 7. Fragment 3 (`mask_xor_bv8`) Soundness Theorem & Closure Lemmas ----
    let mk_in_mask_unf_schema = |a: &mut HolArena| {
        let b = a.ty_bool();
        let t8 = ty_bit8(a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vm = a.mk_fvar(1, t8);
        let vc = a.mk_fvar(2, t8);
        let vx = a.mk_fvar(3, t8);
        let lhs = mk_c1(a, C_IN_MASK_XOR_BV8, vf);
        let eq = { let _h1219 = a.mk_app(vf, vx); let _h1220 = { let _h720 = mk_c2(a, C_BV8_AND, vx, vm); mk_c2(a, C_BV8_XOR, _h720, vc) }; a.mk_eq_typed(t8, _h1219, _h1220) };
        let rhs = { let _h1218 = { let _h719 = mk_c_forall(a, 3, t8, eq); mk_c_exists(a, 2, t8, _h719) }; mk_c_exists(a, 1, t8, _h1218) };
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mk_agrees_ext_unf_schema = |a: &mut HolArena| {
        let b = a.ty_bool();
        let t8 = ty_bit8(a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let z = a.mk_const0(C_BV8_ZERO);
        let o = a.mk_const0(C_BV8_ALL_ONES);
        let lhs = mk_c2(a, C_AGREES_EXTREMAL_BV8, vf, vg);
        let rhs = { let _b0 = { let _h717 = a.mk_app(vf, z); let _h718 = a.mk_app(vg, z); a.mk_eq_typed(t8, _h717, _h718) }; let _b1 = { let _b0 = a.mk_app(vf, o); let _b1 = a.mk_app(vg, o); a.mk_eq_typed(t8, _b0, _b1) }; mk_c_and(
            a, _b0, _b1) };
        a.mk_eq_typed(b, lhs, rhs)
    };

    // `mask_xor_bv8_sound`:
    // `⊢ ∀ p q. (IN_MASK_XOR_BV8 p ∧ (IN_MASK_XOR_BV8 q ∧ AGREES_EXTREMAL_BV8 p q)) ==> EQUIV_BV8 p q`
    let mask_xor_bv8_sound = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vp = a.mk_fvar(0, ft);
        let vq = a.mk_fvar(1, ft);
        let vm1 = a.mk_fvar(2, t8);
        let vc1 = a.mk_fvar(3, t8);
        let vm2 = a.mk_fvar(4, t8);
        let vc2 = a.mk_fvar(5, t8);
        let vx = a.mk_fvar(6, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let o = a.mk_const0(C_BV8_ALL_ONES);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let c_and = a.mk_const0(C_BV8_AND);

        let h_in_p = mk_c1(&mut a, C_IN_MASK_XOR_BV8, vp);
        let h_in_q = mk_c1(&mut a, C_IN_MASK_XOR_BV8, vq);
        let h_ag = mk_c2(&mut a, C_AGREES_EXTREMAL_BV8, vp, vq);
        let hyp = { let _h716 = mk_c_and(&mut a, h_in_q, h_ag); mk_c_and(&mut a, h_in_p, _h716) };

        let in_m_c = mk_in_mask_unf_schema(&mut a);
        let ag_e_c = mk_agrees_ext_unf_schema(&mut a);
        let eq_u_c = mk_equiv_bv8_unf_schema(&mut a);
        let and_zl_c = {
            let v = a.mk_fvar(0, t8);
            { let _h715 = mk_c2(&mut a, C_BV8_AND, z, v); a.mk_eq_typed(t8, _h715, z) }
        };
        let and_ol_c = {
            let v = a.mk_fvar(0, t8);
            { let _h714 = mk_c2(&mut a, C_BV8_AND, o, v); a.mk_eq_typed(t8, _h714, v) }
        };
        let xor_zl_c = {
            let v = a.mk_fvar(0, t8);
            { let _h713 = mk_c2(&mut a, C_BV8_XOR, z, v); a.mk_eq_typed(t8, _h713, v) }
        };
        let xor_cancel_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            { let _h1217 = { let _h712 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h712, v1) }; a.mk_eq_typed(t8, _h1217, v0) }
        };

        let hp_body = {
            let eq = { let _h710 = a.mk_app(vp, vx); let _h711 = { let _b0 = mk_c2(&mut a, C_BV8_AND, vx, vm1); mk_c2(&mut a, C_BV8_XOR, _b0, vc1) }; a.mk_eq_typed(t8, _h710, _h711) };
            mk_c_forall(&mut a, 6, t8, eq)
        };
        let hq_body = {
            let eq = { let _h708 = a.mk_app(vq, vx); let _h709 = { let _b0 = mk_c2(&mut a, C_BV8_AND, vx, vm2); mk_c2(&mut a, C_BV8_XOR, _b0, vc2) }; a.mk_eq_typed(t8, _h708, _h709) };
            mk_c_forall(&mut a, 6, t8, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_hyp = tp.assume(hyp);
        let th_p = tp.conj_l(&logic, a_hyp);
        let rest = tp.conj_r(&logic, a_hyp);
        let th_q = tp.conj_l(&logic, rest);
        let th_ag = tp.conj_r(&logic, rest);

        let r_in_m = tp.ref_thm_concl(in_mask_xor_bv8_unfold, in_m_c);
        let ex_m1 = { let _h707 = tp.inst_term(r_in_m, vec![(0, ft, vp)]); tp.eq_mp(_h707, th_p) };
        let ex_m2 = { let _b0 = tp.inst_term(r_in_m, vec![(0, ft, vq)]); tp.eq_mp(_b0, th_q) };

        let r_ag_e = tp.ref_thm_concl(agrees_extremal_bv8_unfold, ag_e_c);
        let ag_both = { let _h706 = tp.inst_term(r_ag_e, vec![(0, ft, vp), (1, ft, vq)]); tp.eq_mp(_h706, th_ag) };
        let eq_0 = tp.conj_l(&logic, ag_both);
        let eq_o = tp.conj_r(&logic, ag_both);

        let r_azl = tp.ref_thm_concl(bv8_and_zero_l, and_zl_c);
        let r_aol = tp.ref_thm_concl(bv8_and_ones_l, and_ol_c);
        let r_xzl = tp.ref_thm_concl(bv8_xor_zero_l, xor_zl_c);
        let r_xcan = tp.ref_thm_concl(bv8_xor_cancel_r, xor_cancel_c);

        let a_hp = tp.assume(hp_body);
        let a_hq = tp.assume(hq_body);

        // Derive `p 0 = c1` and `q 0 = c2` -> `c1 = c2`
        let p0_eq_c1 = { let _h703 = tp.forall_elim(&logic, a_hp, z); let _h704 = { let _b0 = tp.inst_term(r_azl, vec![(0, t8, vm1)]); let _b1 = tp.refl(vc1); tp.app2_eq(c_xor, _b0, _b1) }; let _h705 = tp.inst_term(r_xzl, vec![(0, t8, vc1)]); tp.trans_chain(&[_h703, _h704, _h705]) };
        let q0_eq_c2 = { let _h700 = tp.forall_elim(&logic, a_hq, z); let _h701 = { let _b0 = tp.inst_term(r_azl, vec![(0, t8, vm2)]); let _b1 = tp.refl(vc2); tp.app2_eq(c_xor, _b0, _b1) }; let _h702 = tp.inst_term(r_xzl, vec![(0, t8, vc2)]); tp.trans_chain(&[_h700, _h701, _h702]) };
        let c1_eq_c2 = { let _h699 = tp.sym(p0_eq_c1); tp.trans_chain(&[_h699, eq_0, q0_eq_c2]) };

        // Derive `p 0xFF = m1 ^ c1` and `q 0xFF = m2 ^ c2` -> `m1 ^ c1 = m2 ^ c2` -> `m1 = m2`
        let po_eq_m1c1 = { let _h697 = tp.forall_elim(&logic, a_hp, o); let _h698 = { let _b0 = tp.inst_term(r_aol, vec![(0, t8, vm1)]); let _b1 = tp.refl(vc1); tp.app2_eq(c_xor, _b0, _b1) }; tp.trans(_h697, _h698) };
        let qo_eq_m2c2 = { let _h695 = tp.forall_elim(&logic, a_hq, o); let _h696 = { let _b0 = tp.inst_term(r_aol, vec![(0, t8, vm2)]); let _b1 = tp.refl(vc2); tp.app2_eq(c_xor, _b0, _b1) }; tp.trans(_h695, _h696) };
        let m1c1_eq_m2c2 = { let _h694 = tp.sym(po_eq_m1c1); tp.trans_chain(&[_h694, eq_o, qo_eq_m2c2]) };
        let m1_eq_m2 = { let _h1214 = { let _h693 = tp.inst_term(r_xcan, vec![(0, t8, vm1), (1, t8, vc1)]); tp.sym(_h693) }; let _h1215 = tp.app2_eq(c_xor, m1c1_eq_m2c2, c1_eq_c2); let _h1216 = tp.inst_term(r_xcan, vec![(0, t8, vm2), (1, t8, vc2)]); tp.trans_chain(&[_h1214, _h1215, _h1216]) };

        // Therefore `p x = (x & m1) ^ c1 = (x & m2) ^ c2 = q x`
        let px_eq_qx = { let _h1211 = tp.forall_elim(&logic, a_hp, vx); let _h1212 = { let _b0 = { let _b0 = tp.refl(vx); tp.app2_eq(c_and, _b0, m1_eq_m2) }; tp.app2_eq(c_xor, _b0, c1_eq_c2) }; let _h1213 = { let _h692 = tp.forall_elim(&logic, a_hq, vx); tp.sym(_h692) }; tp.trans_chain(&[_h1211, _h1212, _h1213]) };
        let all_x = tp.forall_intro(&logic, 6, t8, px_eq_qx);
        let r_eq_u = tp.ref_thm_concl(equiv_bv8_unfold, eq_u_c);
        let eq_pq = { let _h691 = tp.inst_term(r_eq_u, vec![(0, ft, vp), (1, ft, vq)]); tp.eq_mp_rev(_h691, all_x) };

        let ex_c2_tm = mk_c_exists(tp.arena_mut(), 5, t8, hq_body);
        let a_ex_c2 = tp.assume(ex_c2_tm);
        let d1 = tp.exists_elim(&logic, a_ex_c2, 5, t8, eq_pq);
        let d2 = tp.exists_elim(&logic, ex_m2, 4, t8, d1);
        let ex_c1_tm = mk_c_exists(tp.arena_mut(), 3, t8, hp_body);
        let a_ex_c1 = tp.assume(ex_c1_tm);
        let d3 = tp.exists_elim(&logic, a_ex_c1, 3, t8, d2);
        let d4 = tp.exists_elim(&logic, ex_m1, 2, t8, d3);

        let imp = tp.disch(&logic, hyp, d4);
        let goal = tp.forall_intro_many(&logic, &[(0, ft), (1, ft)], imp);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // Helper: wrap `∀ x. f x = (x & m_w) ^ c_w` into `IN_MASK_XOR_BV8 f`
    let intro_in_mask_xor = |tp: &mut TheoryProof<'_>,
                             r_in_m: Step,
                             f_tm: TermId,
                             m_w: TermId,
                             c_w: TermId,
                             all_x: Step| {
        let t8 = ty_bit8(tp.arena_mut());
        let ft = tp.arena_mut().ty_fun(t8, t8);
        let vx = tp.arena_mut().mk_fvar(71, t8);
        let vc = tp.arena_mut().mk_fvar(72, t8);
        let vm = tp.arena_mut().mk_fvar(73, t8);
        let pred_c = {
            let eq = { let _b0 = tp.arena_mut().mk_app(f_tm, vx); let _b1 = { let _h690 = mk_c2(tp.arena_mut(), C_BV8_AND, vx, m_w); mk_c2(tp.arena_mut(), C_BV8_XOR, _h690, vc) }; tp.arena_mut().mk_eq_typed(t8, _b0, _b1) };
            { let _h689 = mk_c_forall(tp.arena_mut(), 71, t8, eq); mk_lam(tp.arena_mut(), 72, t8, _h689) }
        };
        let ex_c = tp.exists_intro(&logic, t8, pred_c, c_w, all_x);
        let pred_m = {
            let eq = { let _b0 = tp.arena_mut().mk_app(f_tm, vx); let _b1 = { let _h688 = mk_c2(tp.arena_mut(), C_BV8_AND, vx, vm); mk_c2(tp.arena_mut(), C_BV8_XOR, _h688, vc) }; tp.arena_mut().mk_eq_typed(t8, _b0, _b1) };
            let inner = { let _h687 = mk_c_forall(tp.arena_mut(), 71, t8, eq); mk_c_exists(tp.arena_mut(), 72, t8, _h687) };
            mk_lam(tp.arena_mut(), 73, t8, inner)
        };
        let ex_m = tp.exists_intro(&logic, t8, pred_m, m_w, ex_c);
        { let _h686 = tp.inst_term(r_in_m, vec![(0, ft, f_tm)]); tp.eq_mp_rev(_h686, ex_m) }
    };

    // Closure lemmas for `IN_MASK_XOR_BV8`: `canonical`, `id`, `const`, `and_mask`, `xor_const`
    let mask_xor_canonical = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let vm = a.mk_fvar(0, t8);
        let vc = a.mk_fvar(1, t8);
        let vx = a.mk_fvar(2, t8);
        let f_lam = { let _h1210 = { let _h685 = mk_c2(&mut a, C_BV8_AND, vx, vm); mk_c2(&mut a, C_BV8_XOR, _h685, vc) }; mk_lam(&mut a, 2, t8, _h1210) };
        let in_m_c = mk_in_mask_unf_schema(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let r_in_m = tp.ref_thm_concl(in_mask_xor_bv8_unfold, in_m_c);
        let b_eq = tp.beta(f_lam, vx);
        let all_x = tp.forall_intro(&logic, 2, t8, b_eq);
        let goal = intro_in_mask_xor(&mut tp, r_in_m, f_lam, vm, vc, all_x);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // Helper: `BV8_AND x BV8_ALL_ONES = x` and `BV8_AND x BV8_ZERO = BV8_ZERO` via `bv8_and_comm`?
    // Wait: we only proved `bv8_and_ones_l` and `bv8_and_zero_l`, let's prove `bv8_and_comm` right here
    // in 3 lines using `lift_pair_bin_law`!
    let bv2_and_comm = lift_pair_bin_law(
        core,
        &logic,
        ty_bool_mut,
        C_BV2_AND,
        bv2_and_pair,
        C_AND,
        band_comm,
        BinLawKind::Comm,
    )?;
    let bv4_and_comm = lift_pair_bin_law(
        core,
        &logic,
        ty_bit2,
        C_BV4_AND,
        bv4_and_pair,
        C_BV2_AND,
        bv2_and_comm,
        BinLawKind::Comm,
    )?;
    let bv8_and_comm = lift_pair_bin_law(
        core,
        &logic,
        ty_bit4,
        C_BV8_AND,
        bv8_and_pair,
        C_BV4_AND,
        bv4_and_comm,
        BinLawKind::Comm,
    )?;

    let mask_xor_id = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let vx = a.mk_fvar(0, t8);
        let id_lam = mk_lam(&mut a, 0, t8, vx);
        let z = a.mk_const0(C_BV8_ZERO);
        let o = a.mk_const0(C_BV8_ALL_ONES);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let in_m_c = mk_in_mask_unf_schema(&mut a);
        let and_comm_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            { let _h683 = mk_c2(&mut a, C_BV8_AND, v0, v1); let _h684 = mk_c2(&mut a, C_BV8_AND, v1, v0); a.mk_eq_typed(t8, _h683, _h684) }
        };
        let and_ol_c = {
            let v = a.mk_fvar(0, t8);
            { let _h682 = mk_c2(&mut a, C_BV8_AND, o, v); a.mk_eq_typed(t8, _h682, v) }
        };
        let xor_zr_c = {
            let v = a.mk_fvar(0, t8);
            { let _h681 = mk_c2(&mut a, C_BV8_XOR, v, z); a.mk_eq_typed(t8, _h681, v) }
        };
        let mut tp = TheoryProof::new(&mut a);
        let r_in_m = tp.ref_thm_concl(in_mask_xor_bv8_unfold, in_m_c);
        let r_ac = tp.ref_thm_concl(bv8_and_comm, and_comm_c);
        let r_aol = tp.ref_thm_concl(bv8_and_ones_l, and_ol_c);
        let r_xzr = tp.ref_thm_concl(bv8_xor_zero_r, xor_zr_c);

        let b_x = tp.beta(id_lam, vx);
        let xo_eq_x = { let _b0 = tp.inst_term(r_ac, vec![(0, t8, vx), (1, t8, o)]); let _b1 = tp.inst_term(r_aol, vec![(0, t8, vx)]); tp.trans(_b0, _b1) };
        let rhs_eq_x = { let _h1208 = { let _h680 = tp.refl(z); tp.app2_eq(c_xor, xo_eq_x, _h680) }; let _h1209 = tp.inst_term(r_xzr, vec![(0, t8, vx)]); tp.trans(_h1208, _h1209) };
        let eq = { let _h679 = tp.sym(rhs_eq_x); tp.trans(b_x, _h679) };
        let all_x = tp.forall_intro(&logic, 0, t8, eq);
        let goal = intro_in_mask_xor(&mut tp, r_in_m, id_lam, o, z, all_x);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let mask_xor_const = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let vc = a.mk_fvar(0, t8);
        let vx = a.mk_fvar(1, t8);
        let c_lam = mk_lam(&mut a, 1, t8, vc);
        let z = a.mk_const0(C_BV8_ZERO);
        let c_xor = a.mk_const0(C_BV8_XOR);
        let in_m_c = mk_in_mask_unf_schema(&mut a);
        let and_comm_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            { let _h677 = mk_c2(&mut a, C_BV8_AND, v0, v1); let _h678 = mk_c2(&mut a, C_BV8_AND, v1, v0); a.mk_eq_typed(t8, _h677, _h678) }
        };
        let and_zl_c = {
            let v = a.mk_fvar(0, t8);
            { let _h676 = mk_c2(&mut a, C_BV8_AND, z, v); a.mk_eq_typed(t8, _h676, z) }
        };
        let xor_zl_c = {
            let v = a.mk_fvar(0, t8);
            { let _h675 = mk_c2(&mut a, C_BV8_XOR, z, v); a.mk_eq_typed(t8, _h675, v) }
        };
        let mut tp = TheoryProof::new(&mut a);
        let r_in_m = tp.ref_thm_concl(in_mask_xor_bv8_unfold, in_m_c);
        let r_ac = tp.ref_thm_concl(bv8_and_comm, and_comm_c);
        let r_azl = tp.ref_thm_concl(bv8_and_zero_l, and_zl_c);
        let r_xzl = tp.ref_thm_concl(bv8_xor_zero_l, xor_zl_c);

        let b_x = tp.beta(c_lam, vx);
        let xz_eq_z = { let _b0 = tp.inst_term(r_ac, vec![(0, t8, vx), (1, t8, z)]); let _b1 = tp.inst_term(r_azl, vec![(0, t8, vx)]); tp.trans(_b0, _b1) };
        let rhs_eq_c = { let _h1206 = { let _h674 = tp.refl(vc); tp.app2_eq(c_xor, xz_eq_z, _h674) }; let _h1207 = tp.inst_term(r_xzl, vec![(0, t8, vc)]); tp.trans(_h1206, _h1207) };
        let eq = { let _h673 = tp.sym(rhs_eq_c); tp.trans(b_x, _h673) };
        let all_x = tp.forall_intro(&logic, 1, t8, eq);
        let goal = intro_in_mask_xor(&mut tp, r_in_m, c_lam, z, vc, all_x);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `mask_xor_and_mask`: `⊢ IN_MASK_XOR_BV8 v0 ==> IN_MASK_XOR_BV8 (\x. BV8_AND (v0 x) v1)`
    let mask_xor_and_mask = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vk = a.mk_fvar(1, t8);
        let vm = a.mk_fvar(2, t8);
        let vc = a.mk_fvar(3, t8);
        let vx = a.mk_fvar(4, t8);
        let out_lam = { let _h1205 = { let _h672 = a.mk_app(vf, vx); mk_c2(&mut a, C_BV8_AND, _h672, vk) }; mk_lam(&mut a, 4, t8, _h1205) };
        let h_f = mk_c1(&mut a, C_IN_MASK_XOR_BV8, vf);
        let in_m_c = mk_in_mask_unf_schema(&mut a);
        let dist_c = {
            let (v0, v1, v2) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8), a.mk_fvar(2, t8));
            let l = { let _h671 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_AND, _h671, v2) };
            let r = { let _b0 = mk_c2(&mut a, C_BV8_AND, v0, v2); let _b1 = mk_c2(&mut a, C_BV8_AND, v1, v2); mk_c2(&mut a, C_BV8_XOR, _b0, _b1) };
            a.mk_eq_typed(t8, l, r)
        };
        let and_assoc_c = {
            let (v0, v1, v2) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8), a.mk_fvar(2, t8));
            let l = { let _h670 = mk_c2(&mut a, C_BV8_AND, v0, v1); mk_c2(&mut a, C_BV8_AND, _h670, v2) };
            let r = { let _b0 = mk_c2(&mut a, C_BV8_AND, v1, v2); mk_c2(&mut a, C_BV8_AND, v0, _b0) };
            a.mk_eq_typed(t8, l, r)
        };
        let hf_body = {
            let eq = { let _h1203 = a.mk_app(vf, vx); let _h1204 = { let _h669 = mk_c2(&mut a, C_BV8_AND, vx, vm); mk_c2(&mut a, C_BV8_XOR, _h669, vc) }; a.mk_eq_typed(t8, _h1203, _h1204) };
            mk_c_forall(&mut a, 4, t8, eq)
        };
        let c_and = a.mk_const0(C_BV8_AND);
        let c_xor = a.mk_const0(C_BV8_XOR);

        let mut tp = TheoryProof::new(&mut a);
        let a_f = tp.assume(h_f);
        let r_in_m = tp.ref_thm_concl(in_mask_xor_bv8_unfold, in_m_c);
        let r_dist = tp.ref_thm_concl(bv8_and_xor_distrib, dist_c);
        let r_aa = tp.ref_thm_concl(bv8_and_assoc, and_assoc_c);
        let ex_m = { let _h668 = tp.inst_term(r_in_m, vec![(0, ft, vf)]); tp.eq_mp(_h668, a_f) };
        let a_hf = tp.assume(hf_body);

        let b_x = tp.beta(out_lam, vx);
        let fx_eq = tp.forall_elim(&logic, a_hf, vx);
        let xm = mk_c2(tp.arena_mut(), C_BV8_AND, vx, vm);
        let ck = mk_c2(tp.arena_mut(), C_BV8_AND, vc, vk);
        let mk = mk_c2(tp.arena_mut(), C_BV8_AND, vm, vk);
        let eq = { let _h1200 = { let _h667 = tp.refl(vk); tp.app2_eq(c_and, fx_eq, _h667) }; let _h1201 = tp.inst_term(r_dist, vec![(0, t8, xm), (1, t8, vc), (2, t8, vk)]); let _h1202 = { let _h665 = tp.inst_term(r_aa, vec![(0, t8, vx), (1, t8, vm), (2, t8, vk)]); let _h666 = tp.refl(ck); tp.app2_eq(c_xor, _h665, _h666) }; tp.trans_chain(&[b_x, _h1200, _h1201, _h1202]) };
        let all_x = tp.forall_intro(&logic, 4, t8, eq);
        let mem = intro_in_mask_xor(&mut tp, r_in_m, out_lam, mk, ck, all_x);
        let ex_c_tm = mk_c_exists(tp.arena_mut(), 3, t8, hf_body);
        let a_ex_c = tp.assume(ex_c_tm);
        let d1 = tp.exists_elim(&logic, a_ex_c, 3, t8, mem);
        let d2 = tp.exists_elim(&logic, ex_m, 2, t8, d1);
        let goal = tp.disch(&logic, h_f, d2);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // `mask_xor_xor_const`: `⊢ IN_MASK_XOR_BV8 v0 ==> IN_MASK_XOR_BV8 (\x. BV8_XOR (v0 x) v1)`
    let mask_xor_xor_const = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vf = a.mk_fvar(0, ft);
        let vk = a.mk_fvar(1, t8);
        let vm = a.mk_fvar(2, t8);
        let vc = a.mk_fvar(3, t8);
        let vx = a.mk_fvar(4, t8);
        let out_lam = { let _h1199 = { let _h664 = a.mk_app(vf, vx); mk_c2(&mut a, C_BV8_XOR, _h664, vk) }; mk_lam(&mut a, 4, t8, _h1199) };
        let h_f = mk_c1(&mut a, C_IN_MASK_XOR_BV8, vf);
        let in_m_c = mk_in_mask_unf_schema(&mut a);
        let xor_assoc_c = {
            let (v0, v1, v2) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8), a.mk_fvar(2, t8));
            let l = { let _h663 = mk_c2(&mut a, C_BV8_XOR, v0, v1); mk_c2(&mut a, C_BV8_XOR, _h663, v2) };
            let r = { let _b0 = mk_c2(&mut a, C_BV8_XOR, v1, v2); mk_c2(&mut a, C_BV8_XOR, v0, _b0) };
            a.mk_eq_typed(t8, l, r)
        };
        let hf_body = {
            let eq = { let _h1197 = a.mk_app(vf, vx); let _h1198 = { let _h662 = mk_c2(&mut a, C_BV8_AND, vx, vm); mk_c2(&mut a, C_BV8_XOR, _h662, vc) }; a.mk_eq_typed(t8, _h1197, _h1198) };
            mk_c_forall(&mut a, 4, t8, eq)
        };
        let c_xor = a.mk_const0(C_BV8_XOR);

        let mut tp = TheoryProof::new(&mut a);
        let a_f = tp.assume(h_f);
        let r_in_m = tp.ref_thm_concl(in_mask_xor_bv8_unfold, in_m_c);
        let r_xa = tp.ref_thm_concl(bv8_xor_assoc, xor_assoc_c);
        let ex_m = { let _h661 = tp.inst_term(r_in_m, vec![(0, ft, vf)]); tp.eq_mp(_h661, a_f) };
        let a_hf = tp.assume(hf_body);

        let b_x = tp.beta(out_lam, vx);
        let fx_eq = tp.forall_elim(&logic, a_hf, vx);
        let xm = mk_c2(tp.arena_mut(), C_BV8_AND, vx, vm);
        let ck = mk_c2(tp.arena_mut(), C_BV8_XOR, vc, vk);
        let eq = { let _h1195 = { let _h660 = tp.refl(vk); tp.app2_eq(c_xor, fx_eq, _h660) }; let _h1196 = tp.inst_term(r_xa, vec![(0, t8, xm), (1, t8, vc), (2, t8, vk)]); tp.trans_chain(&[b_x, _h1195, _h1196]) };
        let all_x = tp.forall_intro(&logic, 4, t8, eq);
        let mem = intro_in_mask_xor(&mut tp, r_in_m, out_lam, vm, ck, all_x);
        let ex_c_tm = mk_c_exists(tp.arena_mut(), 3, t8, hf_body);
        let a_ex_c = tp.assume(ex_c_tm);
        let d1 = tp.exists_elim(&logic, a_ex_c, 3, t8, mem);
        let d2 = tp.exists_elim(&logic, ex_m, 2, t8, d1);
        let goal = tp.disch(&logic, h_f, d2);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 8. Formal HOL-W Negative-Control Refutation Theorems ----
    // Helper: derive `C_FALSE` from `eq_bv8: lit(a) = lit(b)` when bit `bit_idx` differs!
    let bv8_lit_neq_to_false = |tp: &mut TheoryProof<'_>, eq_bv8: Step, a_val: u8, b_val: u8| -> Step {
        let diff_bit = (0..8)
            .find(|&i| ((a_val >> i) & 1) != ((b_val >> i) & 1))
            .expect("distinct u8 values");
        let b = tp.arena().ty_bool();
        let t2 = ty_bit2(tp.arena_mut());
        let t4 = ty_bit4(tp.arena_mut());
        let pair_n = tp.pair_inj_step(&logic, t4, t4, eq_bv8);
        let eq_nib = if diff_bit < 4 {
            tp.conj_l(&logic, pair_n)
        } else {
            tp.conj_r(&logic, pair_n)
        };
        let pair_p = tp.pair_inj_step(&logic, t2, t2, eq_nib);
        let eq_p2 = if (diff_bit & 2) == 0 {
            tp.conj_l(&logic, pair_p)
        } else {
            tp.conj_r(&logic, pair_p)
        };
        let pair_b = tp.pair_inj_step(&logic, b, b, eq_p2);
        let eq_bit = if (diff_bit & 1) == 0 {
            tp.conj_l(&logic, pair_b)
        } else {
            tp.conj_r(&logic, pair_b)
        };
        let a_is_t = ((a_val >> diff_bit) & 1) != 0;
        let t_eq_f = if a_is_t { eq_bit } else { tp.sym(eq_bit) };
        let truth = tp.truth(&logic);
        tp.eq_mp(t_eq_f, truth)
    };

    // Helper: evaluate `BV8_XOR (lit a) (lit b) = lit (a ^ b)`
    let eval_bv8_bin_lits = |tp: &mut TheoryProof<'_>,
                             op_cid: u32,
                             unfold_bits_step: Step,
                             a_val: u8,
                             b_val: u8|
     -> Step {
        let a_bits: [TermId; 8] =
            core::array::from_fn(|i| mk_bool_lit(tp.arena_mut(), ((a_val >> i) & 1) != 0));
        let b_bits: [TermId; 8] =
            core::array::from_fn(|i| mk_bool_lit(tp.arena_mut(), ((b_val >> i) & 1) != 0));
        let s1 = inst_bv8_bits_bin(tp, unfold_bits_step, a_bits, b_bits);
        let bit_eqs: [Step; 8] = core::array::from_fn(|i| {
            let ba = ((a_val >> i) & 1) != 0;
            let bb = ((b_val >> i) & 1) != 0;
            if op_cid == C_BV8_XOR {
                ref_bxor_eval(tp, bxor_tt, bxor_tf, bxor_ft, bxor_ff, ba, bb)
            } else {
                ref_bool_and_eval(tp, &logic, ba, bb)
            }
        });
        let s2 = lift_8_bit_eqs(tp, bit_eqs);
        tp.trans(s1, s2)
    };

    // 8a. Formal HOL-W refutation of out-of-fragment impostor `x == 3`:
    // `⊢ ¬ IN_XOR_AFFINE_BV8 (\x. BV8_EQ_CONST (lit 3) x)`
    let impostor_eq3_not_xor_affine = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let lit3 = mk_bv8_lit(&mut a, 3);
        let lit1 = mk_bv8_lit(&mut a, 1);
        let lit2 = mk_bv8_lit(&mut a, 2);
        let lit0 = mk_bv8_lit(&mut a, 0);
        let vx = a.mk_fvar(0, t8);
        let imp_lam = { let _h659 = mk_c2(&mut a, C_BV8_EQ_CONST, lit3, vx); mk_lam(&mut a, 0, t8, _h659) };
        let h_in = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, imp_lam);
        let in_unf_c = mk_in_xor_unf_schema(&mut a);
        let eqc_unf_c = {
            let (v0, v1) = (a.mk_fvar(0, t8), a.mk_fvar(1, t8));
            let l = mk_c2(&mut a, C_BV8_EQ_CONST, v0, v1);
            let r = { let _h656 = a.mk_eq_typed(t8, v1, v0); let _h657 = a.mk_const0(C_BV8_E0); let _h658 = a.mk_const0(C_BV8_ZERO); mk_c_cond(&mut a, t8, _h656, _h657, _h658) };
            a.mk_eq_typed(t8, l, r)
        };
        let xor_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_XOR, C_BXOR);
        let z_def_c = { let _h655 = a.mk_const0(C_BV8_ZERO); a.mk_eq_typed(t8, _h655, lit0) };
        let e0_def_c = { let _h654 = a.mk_const0(C_BV8_E0); a.mk_eq_typed(t8, _h654, lit1) };
        let e1_def_c = { let _h653 = a.mk_const0(C_BV8_E1); a.mk_eq_typed(t8, _h653, lit2) };
        let c_xor = a.mk_const0(C_BV8_XOR);
        let c_cond = a.mk_const(C_COND, vec![t8]);

        let mut tp = TheoryProof::new(&mut a);
        let a_in = tp.assume(h_in);
        let r_in = tp.ref_thm_concl(in_xor_affine_bv8_unfold, in_unf_c);
        let r_eqc = tp.ref_thm_concl(bv8_eq_const_unfold, eqc_unf_c);
        let r_xub = tp.ref_thm_concl(bv8_xor_unfold_bits, xor_ub_c);
        let d_z = tp.ref_thm_concl(bv8_zero_def, z_def_c);
        let d_e0 = tp.ref_thm_concl(bv8_e_defs[0], e0_def_c);
        let d_e1 = tp.ref_thm_concl(bv8_e_defs[1], e1_def_c);
        let z_c = tp.arena_mut().mk_const0(C_BV8_ZERO);
        let e0_c = tp.arena_mut().mk_const0(C_BV8_E0);
        let e1_c = tp.arena_mut().mk_const0(C_BV8_E1);

        // Instantiate affine equation at `x = e0 (1), y = e1 (2)`:
        // `imp (e0 ^ e1) = (imp e0 ^ imp e1) ^ imp 0`
        let all_xy = { let _h652 = tp.inst_term(r_in, vec![(0, ft, imp_lam)]); tp.eq_mp(_h652, a_in) };
        let aff_12 = tp.forall_elim_many(&logic, all_xy, &[e0_c, e1_c]);

        // Helper: evaluate `imp (lit v) = lit (if v == 3 { 1 } else { 0 })`
        let eval_imp = |tp: &mut TheoryProof<'_>, v: u8| -> Step {
            let lv = mk_bv8_lit(tp.arena_mut(), v);
            let b_v = tp.beta(imp_lam, lv);
            let u_v = tp.inst_term(r_eqc, vec![(0, t8, lit3), (1, t8, lv)]);
            let cond_eq = if v == 3 {
                let eq_t = { let _h650 = tp.refl(lit3); let _h651 = tp.truth(&logic); tp.deduct(_h650, _h651) };
                let s_c = { let _h648 = tp.refl(e0_c); let _h649 = tp.refl(z_c); tp.app_many_eq(c_cond, &[eq_t, _h648, _h649]) };
                { let _h647 = tp.cond_true_step(&logic, t8, e0_c, z_c); tp.trans_chain(&[s_c, _h647, d_e0]) }
            } else {
                let eq_v3 = tp.arena_mut().mk_eq_typed(t8, lv, lit3);
                let a_eq = tp.assume(eq_v3);
                let th_f = bv8_lit_neq_to_false(tp, a_eq, v, 3);
                let f_tm = mk_c_false(tp.arena_mut());
                let a_f = tp.assume(f_tm);
                let th_eq_from_f = tp.false_elim(&logic, a_f, eq_v3);
                let f_eq = tp.deduct(th_eq_from_f, th_f);
                let s_c = { let _h644 = tp.refl(e0_c); let _h645 = tp.refl(z_c); tp.app_many_eq(c_cond, &[f_eq, _h644, _h645]) };
                { let _h643 = tp.cond_false_step(&logic, t8, e0_c, z_c); tp.trans_chain(&[s_c, _h643, d_z]) }
            };
            tp.trans_chain(&[b_v, u_v, cond_eq])
        };

        // LHS: `imp (e0 ^ e1) = imp (lit 3) = lit 1`
        let e0_xor_e1 = { let _h641 = tp.app2_eq(c_xor, d_e0, d_e1); let _h642 = eval_bv8_bin_lits(&mut tp, C_BV8_XOR, r_xub, 1, 2); tp.trans(_h641, _h642) };
        let lhs_eq_1 = { let _h639 = tp.app_eq(imp_lam, e0_xor_e1); let _h640 = eval_imp(&mut tp, 3); tp.trans(_h639, _h640) };

        // RHS: `(imp e0 ^ imp e1) ^ imp 0 = (lit 0 ^ lit 0) ^ lit 0 = lit 0`
        let imp_e0 = { let _h637 = tp.app_eq(imp_lam, d_e0); let _h638 = eval_imp(&mut tp, 1); tp.trans(_h637, _h638) };
        let imp_e1 = { let _h635 = tp.app_eq(imp_lam, d_e1); let _h636 = eval_imp(&mut tp, 2); tp.trans(_h635, _h636) };
        let imp_0 = { let _h633 = tp.app_eq(imp_lam, d_z); let _h634 = eval_imp(&mut tp, 0); tp.trans(_h633, _h634) };
        let z_xor_z = eval_bv8_bin_lits(&mut tp, C_BV8_XOR, r_xub, 0, 0);
        let rhs_eq_0 = { let _h1327 = { let _h1193 = { let _h632 = tp.app2_eq(c_xor, imp_e0, imp_e1); tp.trans(_h632, z_xor_z) }; tp.app2_eq(c_xor, _h1193, imp_0) }; tp.trans_chain(&[_h1327, z_xor_z]) };

        // Contradiction: `lit 1 = lit 0` -> `C_FALSE`!
        let one_eq_zero = { let _h631 = tp.sym(lhs_eq_1); tp.trans_chain(&[_h631, aff_12, rhs_eq_0]) };
        let th_false = bv8_lit_neq_to_false(&mut tp, one_eq_zero, 1, 0);
        let goal = tp.not_intro(&logic, h_in, th_false);
        let _ = b;
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 8b. Formal HOL-W refutation of undersized basis missing `e_3`:
    // `⊢ ¬ (∀ p q. (IN_XOR_AFFINE_BV8 p ∧ (IN_XOR_AFFINE_BV8 q ∧ AGREES_XOR_UNDERSIZED_NO_E3 p q)) ==> EQUIV_BV8 p q)`
    let undersized_no_e3_not_sound = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let b = a.ty_bool();
        let t8 = ty_bit8(&mut a);
        let ft = a.ty_fun(t8, t8);
        let vp = a.mk_fvar(0, ft);
        let vq = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, t8);
        let z = a.mk_const0(C_BV8_ZERO);
        let e3 = a.mk_const0(C_BV8_E3);
        let c_and = a.mk_const0(C_BV8_AND);

        let false_claim = {
            let h = { let _h629 = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vp); let _h630 = { let _b0 = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vq); let _b1 = mk_c2(&mut a, C_AGREES_XOR_UNDERSIZED_NO_E3, vp, vq); mk_c_and(
                    &mut a, _b0, _b1) }; mk_c_and(&mut a, _h629, _h630) };
            let imp = { let _h628 = mk_c2(&mut a, C_EQUIV_BV8, vp, vq); mk_c_imp(&mut a, h, _h628) };
            mk_forall_many(&mut a, &[(0, ft), (1, ft)], imp)
        };

        // Witness colliding pair inside `IN_XOR_AFFINE_BV8`:
        // `p_w = \x. BV8_AND ((\y. y) x) BV8_E3` and `q_w = \x. BV8_ZERO`!
        let id_lam = mk_lam(&mut a, 2, t8, vx);
        let p_w = { let _h1192 = { let _h627 = a.mk_app(id_lam, vx); mk_c2(&mut a, C_BV8_AND, _h627, e3) }; mk_lam(&mut a, 2, t8, _h1192) };
        let q_w = mk_lam(&mut a, 2, t8, z);

        let aff_id_c = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, id_lam);
        let aff_const_c = {
            let vc = a.mk_fvar(0, t8);
            { let _h626 = mk_lam(&mut a, 1, t8, vc); mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, _h626) }
        };
        let aff_and_c = {
            let vf = a.mk_fvar(0, ft);
            let vm = a.mk_fvar(1, t8);
            let lam = { let _h1191 = { let _h625 = a.mk_app(vf, vx); mk_c2(&mut a, C_BV8_AND, _h625, vm) }; mk_lam(&mut a, 2, t8, _h1191) };
            { let _h623 = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, vf); let _h624 = mk_c1(&mut a, C_IN_XOR_AFFINE_BV8, lam); mk_c_imp(&mut a, _h623, _h624) }
        };
        let ag_u_c = {
            let vf = a.mk_fvar(0, ft);
            let vg = a.mk_fvar(1, ft);
            let lhs = mk_c2(&mut a, C_AGREES_XOR_UNDERSIZED_NO_E3, vf, vg);
            let eqs: Vec<TermId> = BV8_BASIS_CONSTS
                .iter()
                .copied()
                .filter(|&cid| cid != C_BV8_E3)
                .map(|cid| {
                    let p = a.mk_const0(cid);
                    { let _h621 = a.mk_app(vf, p); let _h622 = a.mk_app(vg, p); a.mk_eq_typed(t8, _h621, _h622) }
                })
                .collect();
            { let _h620 = mk_conj_right(&mut a, &eqs); a.mk_eq_typed(b, lhs, _h620) }
        };
        let eq_u_c = mk_equiv_bv8_unf_schema(&mut a);
        let and_ub_c = build_bv8_bin_unfold_schema(&mut a, C_BV8_AND, C_AND);
        let basis_def_cs: [TermId; 9] = core::array::from_fn(|i| {
            let l = a.mk_const0(BV8_BASIS_CONSTS[i]);
            let r = mk_bv8_lit(&mut a, BV8_BASIS_VALUES[i]);
            a.mk_eq_typed(t8, l, r)
        });

        let mut tp = TheoryProof::new(&mut a);
        let a_claim = tp.assume(false_claim);
        let r_id = tp.ref_thm_concl(xor_affine_id, aff_id_c);
        let r_and_cl = tp.ref_thm_concl(xor_affine_and_mask, aff_and_c);
        let th_in_p = { let _h619 = tp.inst_term(r_and_cl, vec![(0, ft, id_lam), (1, t8, e3)]); tp.mp(&logic, _h619, r_id) };
        let r_const_cl = tp.ref_thm_concl(xor_affine_const, aff_const_c);
        let th_in_q = tp.inst_term(r_const_cl, vec![(0, t8, z)]);

        let r_aub = tp.ref_thm_concl(bv8_and_unfold_bits, and_ub_c);
        let basis_defs: [Step; 9] = core::array::from_fn(|i| {
            let h = if i == 0 { bv8_zero_def } else { bv8_e_defs[i - 1] };
            tp.ref_thm_concl(h, basis_def_cs[i])
        });
        let d_z = basis_defs[0];
        let d_e3 = basis_defs[4];

        // Prove `p_w basis[i] = q_w basis[i]` for all 8 probes `i != 4` (omitting `e3`!)
        let mut ag_steps = Vec::with_capacity(8);
        for i in 0..9 {
            if i == 4 {
                continue;
            }
            let c_p = tp.arena_mut().mk_const0(BV8_BASIS_CONSTS[i]);
            let b_p = tp.beta(p_w, c_p);
            let b_id = tp.beta(id_lam, c_p);
            let s_and = { let _h1188 = { let _h618 = tp.trans(b_id, basis_defs[i]); tp.app2_eq(c_and, _h618, d_e3) }; let _h1189 = eval_bv8_bin_lits(&mut tp, C_BV8_AND, r_aub, BV8_BASIS_VALUES[i], 8); let _h1190 = tp.sym(d_z); tp.trans_chain(&[b_p, _h1188, _h1189, _h1190]) };
            let b_q = tp.beta(q_w, c_p);
            ag_steps.push({ let _h617 = tp.sym(b_q); tp.trans(s_and, _h617) });
        }
        let mut ag_conj = *ag_steps.last().expect("non-empty");
        for &s in ag_steps[..ag_steps.len() - 1].iter().rev() {
            ag_conj = tp.conj(&logic, s, ag_conj);
        }
        let r_ag_u = tp.ref_thm_concl(agrees_xor_undersized_no_e3_unfold, ag_u_c);
        let th_ag = { let _h616 = tp.inst_term(r_ag_u, vec![(0, ft, p_w), (1, ft, q_w)]); tp.eq_mp_rev(_h616, ag_conj) };

        // Apply `false_claim` to `p_w, q_w` -> `EQUIV_BV8 p_w q_w` -> `p_w e3 = q_w e3`
        let hyp_both = { let _h615 = tp.conj(&logic, th_in_q, th_ag); tp.conj(&logic, th_in_p, _h615) };
        let inst_claim = tp.forall_elim_many(&logic, a_claim, &[p_w, q_w]);
        let eq_pq = tp.mp(&logic, inst_claim, hyp_both);
        let r_eq_u = tp.ref_thm_concl(equiv_bv8_unfold, eq_u_c);
        let all_x = { let _h614 = tp.inst_term(r_eq_u, vec![(0, ft, p_w), (1, ft, q_w)]); tp.eq_mp(_h614, eq_pq) };
        let eq_at_e3 = tp.forall_elim(&logic, all_x, e3);

        // Evaluate `p_w e3 = lit 8` and `q_w e3 = lit 0` -> `lit 8 = lit 0` -> `C_FALSE`!
        let p_e3 = { let _h1324 = tp.beta(p_w, e3); let _h1325 = { let _h1187 = { let _h613 = tp.beta(id_lam, e3); tp.trans(_h613, d_e3) }; tp.app2_eq(c_and, _h1187, d_e3) }; let _h1326 = eval_bv8_bin_lits(&mut tp, C_BV8_AND, r_aub, 8, 8); tp.trans_chain(&[_h1324, _h1325, _h1326]) };
        let q_e3 = { let _h612 = tp.beta(q_w, e3); tp.trans(_h612, d_z) };
        let eight_eq_zero = { let _h611 = tp.sym(p_e3); tp.trans_chain(&[_h611, eq_at_e3, q_e3]) };
        let th_false = bv8_lit_neq_to_false(&mut tp, eight_eq_zero, 8, 0);
        let goal = tp.not_intro(&logic, false_claim, th_false);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    Ok(Bv8DeciderHashes {
        logic,
        bxor_def,
        bxor_unfold,
        bxor_tt,
        bxor_tf,
        bxor_ft,
        bxor_ff,
        bxor_zero_l,
        bxor_zero_r,
        bxor_self,
        bxor_comm,
        bxor_assoc,
        bxor_cancel_r,
        band_bxor_distrib,
        band_false_l,
        band_true_l,
        band_assoc,
        band_comm,
        bv2_xor_def,
        bv4_xor_def,
        bv8_xor_def,
        bv2_and_def,
        bv4_and_def,
        bv8_and_def,
        bv8_shl1_def,
        bv8_shr1_def,
        bv8_rotl1_def,
        bv8_swap_nibbles_def,
        bv8_eq_const_def,
        bv8_eq_const_unfold,
        bv8_zero_def,
        bv8_e_defs,
        bv8_all_ones_def,
        bv2_xor_pair,
        bv4_xor_pair,
        bv8_xor_pair,
        bv8_xor_unfold_bits,
        bv2_and_pair,
        bv4_and_pair,
        bv8_and_pair,
        bv8_and_unfold_bits,
        bv8_shl1_unfold_bits,
        bv8_shr1_unfold_bits,
        bv8_rotl1_unfold_bits,
        bv8_swap_nibbles_unfold_bits,
        bv8_xor_zero_l,
        bv8_xor_zero_r,
        bv8_xor_self,
        bv8_xor_comm,
        bv8_xor_assoc,
        bv8_xor_cancel_r,
        bv8_and_zero_l,
        bv8_and_ones_l,
        bv8_and_assoc,
        bv8_and_xor_distrib,
        bv8_shl1_xor_distrib,
        bv8_shr1_xor_distrib,
        bv8_rotl1_xor_distrib,
        bv8_swap_nibbles_xor_distrib,
        bv8_basis_decomp,
        equiv_bv8_def,
        equiv_bv8_unfold,
        in_xor_affine_bv8_def,
        in_xor_affine_bv8_unfold,
        agrees_xor_basis_bv8_def,
        agrees_xor_basis_bv8_unfold,
        xor_affine_canon_bv8_def,
        xor_affine_canon_bv8_unfold,
        agrees_xor_undersized_no_e3_def,
        agrees_xor_undersized_no_e3_unfold,
        in_mask_xor_bv8_def,
        in_mask_xor_bv8_unfold,
        agrees_extremal_bv8_def,
        agrees_extremal_bv8_unfold,
        xor_affine_bv8_sound,
        xor_affine_bv8_canon_sound,
        xor_affine_id,
        xor_affine_const,
        xor_affine_xor,
        xor_affine_and_mask,
        xor_affine_shl1,
        xor_affine_shr1,
        xor_affine_rotl1,
        xor_affine_swap_nibbles,
        xor_affine_compose,
        mask_xor_bv8_sound,
        mask_xor_id,
        mask_xor_const,
        mask_xor_and_mask,
        mask_xor_xor_const,
        mask_xor_canonical,
        impostor_eq3_not_xor_affine,
        undersized_no_e3_not_sound,
    })
}

// ============================================================================
// Section 2: Fragment 2 (`quad_poly_mod32`) over `Z/32Z` (`CONST_WASM_STEP`)
// ============================================================================

fn alu_step_eval(tp: &mut TheoryProof<'_>, op: SymbolicAluOp, a: u32, b: u32) -> Step {
    let u = tp.arena().ty_u32();
    let ta = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let tb = tp.arena_mut().intern_term(TermKind::U32Lit(b));
    let lhs = mk_wasm_step_u32(tp.arena_mut(), op, ta, tb);
    let rhs = tp.arena_mut().intern_term(TermKind::U32Lit(op.eval(a, b)));
    let concl = tp.arena_mut().mk_eq_typed(u, lhs, rhs);
    tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval { op, a, b }),
        concl,
    )
}

fn mk_and_range_in_z32(a: &mut HolArena, lo: u32, hi: u32) -> TermId {
    if lo + 1 == hi {
        let lit = a.intern_term(TermKind::U32Lit(lo));
        return mk_c1(a, C_IN_Z32, lit);
    }
    let mid = (lo + hi) / 2;
    let l = mk_and_range_in_z32(a, lo, mid);
    let r = mk_and_range_in_z32(a, mid, hi);
    mk_c_and(a, l, r)
}

/// Extracts `⊢ C_IN_Z32 (U32Lit k)` (`k < 32`) from the balanced depth-5 conjunction
/// `in_z32_packed` in 5 `conj_l`/`conj_r` steps.
pub fn extract_in_z32_lit_step(
    tp: &mut TheoryProof<'_>,
    logic: &LogicHashes,
    packed_step: Step,
    k: u32,
) -> Step {
    assert!(k < 32, "Z/32Z literal out of range: {k}");
    let mut cur = packed_step;
    let mut lo = 0u32;
    let mut hi = 32u32;
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if k < mid {
            cur = tp.conj_l(logic, cur);
            hi = mid;
        } else {
            cur = tp.conj_r(logic, cur);
            lo = mid;
        }
    }
    cur
}

pub fn mk_in_z32_packed_concl(a: &mut HolArena) -> TermId {
    mk_and_range_in_z32(a, 0, 32)
}

pub fn mk_z32_cases_schema(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let b = a.ty_bool();
    let pty = a.ty_fun(u, b);
    let vp = a.mk_fvar(0, pty);
    let vx = a.mk_fvar(1, u);
    let body = { let _h1186 = { let _h609 = mk_c1(a, C_IN_Z32, vx); let _h610 = a.mk_app(vp, vx); mk_c_imp(a, _h609, _h610) }; mk_c_forall(a, 1, u, _h1186) };
    let mut cur = body;
    for k in (0..32u32).rev() {
        let lit = a.intern_term(TermKind::U32Lit(k));
        let pk = a.mk_app(vp, lit);
        cur = mk_c_imp(a, pk, cur);
    }
    cur
}

pub fn mk_z32_ind_schema(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let b = a.ty_bool();
    let pty = a.ty_fun(u, b);
    let vp = a.mk_fvar(0, pty);
    let vx = a.mk_fvar(1, u);
    let z = a.intern_term(TermKind::U32Lit(0));
    let p0 = a.mk_app(vp, z);
    let step_imp = { let _h1185 = { let _b0 = mk_c1(a, C_IN_Z32, vx); let _b1 = { let _b0 = a.mk_app(vp, vx); let _b1 = { let _h608 = mk_c1(a, C_Z32_SUC, vx); a.mk_app(vp, _h608) }; mk_c_imp(
                a, _b0, _b1) }; mk_c_imp(
            a, _b0, _b1) }; mk_c_forall(a, 1, u, _h1185) };
    let concl = { let _h1184 = { let _h606 = mk_c1(a, C_IN_Z32, vx); let _h607 = a.mk_app(vp, vx); mk_c_imp(a, _h606, _h607) }; mk_c_forall(a, 1, u, _h1184) };
    { let _h605 = mk_c_imp(a, step_imp, concl); mk_c_imp(a, p0, _h605) }
}

pub fn mk_z32_binop_unfold_schema(a: &mut HolArena, cid: u32, op: SymbolicAluOp) -> TermId {
    let u = a.ty_u32();
    let v0 = a.mk_fvar(0, u);
    let v1 = a.mk_fvar(1, u);
    let mask = a.intern_term(TermKind::U32Lit(31));
    let lhs = mk_c2(a, cid, v0, v1);
    let rhs = { let _h604 = mk_wasm_step_u32(a, op, v0, v1); mk_wasm_step_u32(a, SymbolicAluOp::I32And, _h604, mask) };
    a.mk_eq_typed(u, lhs, rhs)
}

/// Evaluates `C_Z32_{ADD,SUB,MUL} (U32Lit a) (U32Lit b) = U32Lit ((op.eval(a, b)) & 31)`.
pub fn eval_z32_binop_lit(
    tp: &mut TheoryProof<'_>,
    unfold_step: Step,
    op: SymbolicAluOp,
    a: u32,
    b: u32,
) -> Step {
    let u = tp.arena().ty_u32();
    let la = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let lb = tp.arena_mut().intern_term(TermKind::U32Lit(b));
    let mask = tp.arena_mut().intern_term(TermKind::U32Lit(31));
    let s1 = tp.inst_term(unfold_step, vec![(0, u, la), (1, u, lb)]);
    let raw = op.eval(a, b);
    let s_raw = alu_step_eval(tp, op, a, b);
    let and_head = {
        let c = tp.arena_mut().mk_const0(CONST_WASM_STEP);
        let op_l = tp
            .arena_mut()
            .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32And.opcode_byte())));
        tp.arena_mut().mk_app(c, op_l)
    };
    let s2 = { let _h603 = tp.refl(mask); tp.app2_eq(and_head, s_raw, _h603) };
    let s3 = alu_step_eval(tp, SymbolicAluOp::I32And, raw, 31);
    tp.trans_chain(&[s1, s2, s3])
}

/// Evaluates `C_Z32_NEG (U32Lit a) = U32Lit ((0u32.wrapping_sub(a)) & 31)`.
pub fn eval_z32_neg_lit(tp: &mut TheoryProof<'_>, neg_unfold_step: Step, a: u32) -> Step {
    let u = tp.arena().ty_u32();
    let la = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let mask = tp.arena_mut().intern_term(TermKind::U32Lit(31));
    let s1 = tp.inst_term(neg_unfold_step, vec![(0, u, la)]);
    let raw = 0u32.wrapping_sub(a);
    let s_raw = alu_step_eval(tp, SymbolicAluOp::I32Sub, 0, a);
    let and_head = {
        let c = tp.arena_mut().mk_const0(CONST_WASM_STEP);
        let op_l = tp
            .arena_mut()
            .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32And.opcode_byte())));
        tp.arena_mut().mk_app(c, op_l)
    };
    let s2 = { let _h602 = tp.refl(mask); tp.app2_eq(and_head, s_raw, _h602) };
    let s3 = alu_step_eval(tp, SymbolicAluOp::I32And, raw, 31);
    tp.trans_chain(&[s1, s2, s3])
}

/// Evaluates `C_Z32_SUC (U32Lit a) = U32Lit ((a + 1) & 31)`.
pub fn eval_z32_suc_lit(
    tp: &mut TheoryProof<'_>,
    suc_unfold_step: Step,
    add_unfold_step: Step,
    a: u32,
) -> Step {
    let u = tp.arena().ty_u32();
    let la = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let s1 = tp.inst_term(suc_unfold_step, vec![(0, u, la)]);
    let s2 = eval_z32_binop_lit(tp, add_unfold_step, SymbolicAluOp::I32Add, a, 1);
    tp.trans(s1, s2)
}

/// Evaluates `C_Z32_TRI (U32Lit a) = U32Lit (((a * (a - 1)) >> 1) & 31)`.
pub fn eval_z32_tri_lit(tp: &mut TheoryProof<'_>, tri_unfold_step: Step, a: u32) -> Step {
    let u = tp.arena().ty_u32();
    let la = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let one = tp.arena_mut().intern_term(TermKind::U32Lit(1));
    let mask = tp.arena_mut().intern_term(TermKind::U32Lit(31));
    let mk_head = |tp: &mut TheoryProof<'_>, op: SymbolicAluOp| {
        let c = tp.arena_mut().mk_const0(CONST_WASM_STEP);
        let op_l = tp
            .arena_mut()
            .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
        tp.arena_mut().mk_app(c, op_l)
    };
    let s0 = tp.inst_term(tri_unfold_step, vec![(0, u, la)]);
    let am1 = a.wrapping_sub(1);
    let prod = a.wrapping_mul(am1);
    let half = prod >> 1;
    let s_sub = alu_step_eval(tp, SymbolicAluOp::I32Sub, a, 1);
    let mul_h = mk_head(tp, SymbolicAluOp::I32Mul);
    let s_mul = { let _h1182 = { let _h601 = tp.refl(la); tp.app2_eq(mul_h, _h601, s_sub) }; let _h1183 = alu_step_eval(tp, SymbolicAluOp::I32Mul, a, am1); tp.trans(_h1182, _h1183) };
    let shr_h = mk_head(tp, SymbolicAluOp::I32ShrU);
    let s_shr = { let _h1180 = { let _h600 = tp.refl(one); tp.app2_eq(shr_h, s_mul, _h600) }; let _h1181 = alu_step_eval(tp, SymbolicAluOp::I32ShrU, prod, 1); tp.trans(_h1180, _h1181) };
    let and_h = mk_head(tp, SymbolicAluOp::I32And);
    let s_and = { let _h1178 = { let _h599 = tp.refl(mask); tp.app2_eq(and_h, s_shr, _h599) }; let _h1179 = alu_step_eval(tp, SymbolicAluOp::I32And, half, 31); tp.trans(_h1178, _h1179) };
    tp.trans(s0, s_and)
}

/// Applies `z32_cases` to a lambda predicate `pred = \x. body[x]` given 32 proofs of `body[k]`.
pub fn apply_z32_cases(
    tp: &mut TheoryProof<'_>,
    logic: &LogicHashes,
    cases_step: Step,
    pred: TermId,
    mut case_fn: impl FnMut(&mut TheoryProof<'_>, u32) -> Step,
) -> Step {
    let u = tp.arena().ty_u32();
    let b = tp.arena().ty_bool();
    let pty = tp.arena_mut().ty_fun(u, b);
    let mut cur = tp.inst_term(cases_step, vec![(0, pty, pred)]);
    for k in 0..32u32 {
        let lit = tp.arena_mut().intern_term(TermKind::U32Lit(k));
        let body_k = case_fn(tp, k);
        let pk_app = tp.arena_mut().mk_app(pred, lit);
        let pk = if body_k.concl == pk_app {
            body_k
        } else {
            let beq = tp.beta(pred, lit);
            tp.eq_mp_rev(beq, body_k)
        };
        cur = tp.mp(logic, cur, pk);
    }
    cur
}

/// Applies `z32_ind` to a lambda predicate `pred = \x. body[x]` given base `body[0]` and
/// inductive step `∀ x. IN_Z32 x ==> body[x] ==> body[Z32_SUC x]`.
fn apply_z32_ind(
    tp: &mut TheoryProof<'_>,
    logic: &LogicHashes,
    ind_step: Step,
    pred: TermId,
    base_body: Step,
    step_var_id: u32,
    build_step: impl FnOnce(&mut TheoryProof<'_>, TermId, Step, Step) -> Step,
) -> Step {
    let u = tp.arena().ty_u32();
    let b = tp.arena().ty_bool();
    let pty = tp.arena_mut().ty_fun(u, b);
    let z = tp.arena_mut().intern_term(TermKind::U32Lit(0));
    let vx = tp.arena_mut().mk_fvar(step_var_id, u);
    let inst = tp.inst_term(ind_step, vec![(0, pty, pred)]);

    let p0_app = tp.arena_mut().mk_app(pred, z);
    let p0 = if base_body.concl == p0_app {
        base_body
    } else {
        let beq = tp.beta(pred, z);
        tp.eq_mp_rev(beq, base_body)
    };
    let s1 = tp.mp(logic, inst, p0);

    let in_x_tm = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
    let px_app = tp.arena_mut().mk_app(pred, vx);
    let a_inx = tp.assume(in_x_tm);
    let a_px_app = tp.assume(px_app);
    let bx = tp.beta(pred, vx);
    let th_px_body = tp.eq_mp(bx, a_px_app);
    let th_psuc_body = build_step(tp, vx, a_inx, th_px_body);
    let suc_x = mk_c1(tp.arena_mut(), C_Z32_SUC, vx);
    let b_suc = tp.beta(pred, suc_x);
    let th_psuc_app = tp.eq_mp_rev(b_suc, th_psuc_body);
    let step_imp = tp.disch_many(logic, &[in_x_tm, px_app], th_psuc_app);
    let step_all = tp.forall_intro(logic, step_var_id, u, step_imp);
    tp.mp(logic, s1, step_all)
}

/// Admits all HOL-W definitions, ring axioms, interpolation theorem, soundness theorem
/// `quad_poly_mod32_sound`, canonical normal-form theorem `quad_poly_mod32_canon_sound`,
/// and all 11 compositional closure lemmas for Fragment 2 (`quad_poly_mod32`).
/// Idempotent on repeated calls.
pub fn admit_quad_z32_decider_theory(core: &mut Core) -> Result<QuadZ32DeciderHashes, CoreError> {
    let logic = admit_logic(core)?;

    // ---- 1. `C_IN_Z32`, `in_z32_packed`, `z32_cases`, and Z/32Z `WASM_STEP` ops ----
    let in_z32_def =
        admit_or_reuse_def_const(core, C_IN_Z32, 0, register_decider_sigs, mk_in_z32_rhs)?;

    let in_z32_packed = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let u_b = a.ty_fun(u, b);
        let def_c = { let _h597 = a.mk_const0(C_IN_Z32); let _h598 = mk_in_z32_rhs(&mut a); a.mk_eq_typed(u_b, _h597, _h598) };
        let mut tp = TheoryProof::new(&mut a);
        let d_in = tp.ref_thm_concl(in_z32_def, def_c);

        fn prove_or_membership(
            tp: &mut TheoryProof<'_>,
            logic: &LogicHashes,
            vx: TermId,
            k: u32,
            lo: u32,
            hi: u32,
        ) -> Step {
            if lo + 1 == hi {
                debug_assert_eq!(lo, k);
                return tp.refl(vx);
            }
            let mid = (lo + hi) / 2;
            if k < mid {
                let left = prove_or_membership(tp, logic, vx, k, lo, mid);
                let right_tm = mk_or_range(tp.arena_mut(), vx, mid, hi);
                tp.or_intro_l(logic, left, right_tm)
            } else {
                let left_tm = mk_or_range(tp.arena_mut(), vx, lo, mid);
                let right = prove_or_membership(tp, logic, vx, k, mid, hi);
                tp.or_intro_r(logic, left_tm, right)
            }
        }

        fn build_and_tree(
            tp: &mut TheoryProof<'_>,
            logic: &LogicHashes,
            d_in: Step,
            lo: u32,
            hi: u32,
        ) -> Step {
            if lo + 1 == hi {
                let lit = tp.arena_mut().intern_term(TermKind::U32Lit(lo));
                let unf = tp.unfold_const_app(d_in, &[lit]);
                let mem = prove_or_membership(tp, logic, lit, lo, 0, 32);
                return tp.eq_mp_rev(unf, mem);
            }
            let mid = (lo + hi) / 2;
            let l = build_and_tree(tp, logic, d_in, lo, mid);
            let r = build_and_tree(tp, logic, d_in, mid, hi);
            tp.conj(logic, l, r)
        }

        let goal = build_and_tree(&mut tp, &logic, d_in, 0, 32);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let z32_cases = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let pty = a.ty_fun(u, b);
        let vp = a.mk_fvar(0, pty);
        let vx = a.mk_fvar(1, u);
        let def_c = { let _h595 = a.mk_const0(C_IN_Z32); let _h596 = mk_in_z32_rhs(&mut a); a.mk_eq_typed(pty, _h595, _h596) };
        let in_x = mk_c1(&mut a, C_IN_Z32, vx);
        let p_hyps: Vec<TermId> = (0..32u32)
            .map(|k| {
                let lit = a.intern_term(TermKind::U32Lit(k));
                a.mk_app(vp, lit)
            })
            .collect();

        let mut tp = TheoryProof::new(&mut a);
        let d_in = tp.ref_thm_concl(in_z32_def, def_c);
        let a_inx = tp.assume(in_x);
        let unf = tp.unfold_const_app(d_in, &[vx]);
        let or_all = tp.eq_mp(unf, a_inx);
        let h_ps: Vec<Step> = p_hyps.iter().map(|&t| tp.assume(t)).collect();

        #[allow(clippy::too_many_arguments)]
        fn elim_range(
            tp: &mut TheoryProof<'_>,
            logic: &LogicHashes,
            vp: TermId,
            vx: TermId,
            h_ps: &[Step],
            lo: u32,
            hi: u32,
            th_or: Step,
        ) -> Step {
            if lo + 1 == hi {
                // `th_or` is `vx = lo`; rewrite `P lo` to `P vx`!
                let eq_sym = tp.sym(th_or);
                let p_eq = tp.app_eq(vp, eq_sym);
                return tp.eq_mp(p_eq, h_ps[lo as usize]);
            }
            let mid = (lo + hi) / 2;
            let l_tm = mk_or_range(tp.arena_mut(), vx, lo, mid);
            let r_tm = mk_or_range(tp.arena_mut(), vx, mid, hi);
            let a_l = tp.assume(l_tm);
            let px_l = elim_range(tp, logic, vp, vx, h_ps, lo, mid, a_l);
            let imp_l = tp.disch(logic, l_tm, px_l);
            let a_r = tp.assume(r_tm);
            let px_r = elim_range(tp, logic, vp, vx, h_ps, mid, hi, a_r);
            let imp_r = tp.disch(logic, r_tm, px_r);
            tp.or_elim(logic, th_or, imp_l, imp_r)
        }

        let px = elim_range(&mut tp, &logic, vp, vx, &h_ps, 0, 32, or_all);
        let all_x = { let _h594 = tp.disch(&logic, in_x, px); tp.forall_intro(&logic, 1, u, _h594) };
        let goal = tp.disch_many(&logic, &p_hyps, all_x);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let z32_add_def = admit_or_reuse_def_const(core, C_Z32_ADD, 0, register_decider_sigs, |a| {
        mk_z32_binop_rhs(a, SymbolicAluOp::I32Add)
    })?;
    let z32_add_unfold = admit_or_reuse_unfold_eq(
        core,
        C_Z32_ADD,
        z32_add_def,
        |a| vec![a.ty_u32(), a.ty_u32()],
        |a| mk_z32_binop_rhs(a, SymbolicAluOp::I32Add),
    )?;

    let z32_sub_def = admit_or_reuse_def_const(core, C_Z32_SUB, 0, register_decider_sigs, |a| {
        mk_z32_binop_rhs(a, SymbolicAluOp::I32Sub)
    })?;
    let z32_sub_unfold = admit_or_reuse_unfold_eq(
        core,
        C_Z32_SUB,
        z32_sub_def,
        |a| vec![a.ty_u32(), a.ty_u32()],
        |a| mk_z32_binop_rhs(a, SymbolicAluOp::I32Sub),
    )?;

    let z32_mul_def = admit_or_reuse_def_const(core, C_Z32_MUL, 0, register_decider_sigs, |a| {
        mk_z32_binop_rhs(a, SymbolicAluOp::I32Mul)
    })?;
    let z32_mul_unfold = admit_or_reuse_unfold_eq(
        core,
        C_Z32_MUL,
        z32_mul_def,
        |a| vec![a.ty_u32(), a.ty_u32()],
        |a| mk_z32_binop_rhs(a, SymbolicAluOp::I32Mul),
    )?;

    let z32_neg_def =
        admit_or_reuse_def_const(core, C_Z32_NEG, 0, register_decider_sigs, mk_z32_neg_rhs)?;
    let z32_neg_unfold = admit_or_reuse_unfold_eq(
        core,
        C_Z32_NEG,
        z32_neg_def,
        |a| vec![a.ty_u32()],
        mk_z32_neg_rhs,
    )?;

    let z32_suc_def =
        admit_or_reuse_def_const(core, C_Z32_SUC, 0, register_decider_sigs, mk_z32_suc_rhs)?;
    let z32_suc_unfold = admit_or_reuse_unfold_eq(
        core,
        C_Z32_SUC,
        z32_suc_def,
        |a| vec![a.ty_u32()],
        mk_z32_suc_rhs,
    )?;

    let z32_tri_def =
        admit_or_reuse_def_const(core, C_Z32_TRI, 0, register_decider_sigs, mk_z32_tri_rhs)?;
    let z32_tri_unfold = admit_or_reuse_unfold_eq(
        core,
        C_Z32_TRI,
        z32_tri_def,
        |a| vec![a.ty_u32()],
        mk_z32_tri_rhs,
    )?;

    let quad_eval_z32_def = admit_or_reuse_def_const(
        core,
        C_QUAD_EVAL_Z32,
        0,
        register_decider_sigs,
        mk_quad_eval_z32_rhs,
    )?;
    let quad_eval_z32_unfold = admit_or_reuse_unfold_eq(
        core,
        C_QUAD_EVAL_Z32,
        quad_eval_z32_def,
        |a| vec![a.ty_u32(); 4],
        mk_quad_eval_z32_rhs,
    )?;

    let quad_interp_z32_def = admit_or_reuse_def_const(
        core,
        C_QUAD_INTERP_Z32,
        0,
        register_decider_sigs,
        mk_quad_interp_z32_rhs,
    )?;
    let quad_interp_z32_unfold = admit_or_reuse_unfold_eq(
        core,
        C_QUAD_INTERP_Z32,
        quad_interp_z32_def,
        |a| vec![a.ty_u32(); 4],
        mk_quad_interp_z32_rhs,
    )?;

    // Helper schema builders for unfold rules
    let mk_suc_unf_c = |a: &mut HolArena| {
        let u = a.ty_u32();
        let v0 = a.mk_fvar(0, u);
        let one = a.intern_term(TermKind::U32Lit(1));
        { let _h592 = mk_c1(a, C_Z32_SUC, v0); let _h593 = mk_c2(a, C_Z32_ADD, v0, one); a.mk_eq_typed(u, _h592, _h593) }
    };
    let mk_neg_unf_c = |a: &mut HolArena| {
        let u = a.ty_u32();
        let v0 = a.mk_fvar(0, u);
        let z = a.intern_term(TermKind::U32Lit(0));
        let mask = a.intern_term(TermKind::U32Lit(31));
        { let _h590 = mk_c1(a, C_Z32_NEG, v0); let _h591 = { let _b0 = mk_wasm_step_u32(a, SymbolicAluOp::I32Sub, z, v0); mk_wasm_step_u32(a, SymbolicAluOp::I32And, _b0, mask) }; a.mk_eq_typed(u, _h590, _h591) }
    };
    let mk_tri_unf_c = |a: &mut HolArena| {
        let u = a.ty_u32();
        let v0 = a.mk_fvar(0, u);
        let one = a.intern_term(TermKind::U32Lit(1));
        let mask = a.intern_term(TermKind::U32Lit(31));
        let xm1 = mk_wasm_step_u32(a, SymbolicAluOp::I32Sub, v0, one);
        let prod = mk_wasm_step_u32(a, SymbolicAluOp::I32Mul, v0, xm1);
        let half = mk_wasm_step_u32(a, SymbolicAluOp::I32ShrU, prod, one);
        let rhs = mk_wasm_step_u32(a, SymbolicAluOp::I32And, half, mask);
        { let _h589 = mk_c1(a, C_Z32_TRI, v0); a.mk_eq_typed(u, _h589, rhs) }
    };

    // ---- 2. `z32_ind`: Mathematical induction on `Z/32Z` ----
    let z32_ind = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let pty = a.ty_fun(u, b);
        let vp = a.mk_fvar(0, pty);
        let vx = a.mk_fvar(1, u);
        let z = a.intern_term(TermKind::U32Lit(0));
        let h0_tm = a.mk_app(vp, z);
        let hs_tm = { let _h1347 = { let _h1322 = mk_c1(&mut a, C_IN_Z32, vx); let _h1323 = { let _h1176 = a.mk_app(vp, vx); let _h1177 = { let _h588 = mk_c1(&mut a, C_Z32_SUC, vx); a.mk_app(vp, _h588) }; mk_c_imp(&mut a, _h1176, _h1177) }; mk_c_imp(&mut a, _h1322, _h1323) }; mk_c_forall(&mut a, 1, u, _h1347) };
        let cases_c = mk_z32_cases_schema(&mut a);
        let packed_c = mk_in_z32_packed_concl(&mut a);
        let suc_c = mk_suc_unf_c(&mut a);
        let add_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_ADD, SymbolicAluOp::I32Add);

        let mut tp = TheoryProof::new(&mut a);
        let r_cases = tp.ref_thm_concl(z32_cases, cases_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
        let r_suc = tp.ref_thm_concl(z32_suc_unfold, suc_c);
        let r_add = tp.ref_thm_concl(z32_add_unfold, add_c);
        let a_h0 = tp.assume(h0_tm);
        let a_hs = tp.assume(hs_tm);

        let mut cur_p = a_h0;
        let mut p_steps = Vec::with_capacity(32);
        p_steps.push(cur_p);
        for k in 0..31u32 {
            let lit_k = tp.arena_mut().intern_term(TermKind::U32Lit(k));
            let in_k = extract_in_z32_lit_step(&mut tp, &logic, r_packed, k);
            let step_k = tp.forall_elim(&logic, a_hs, lit_k);
            let p_suc_k = tp.mp_many(&logic, step_k, &[in_k, cur_p]);
            let suc_eq = eval_z32_suc_lit(&mut tp, r_suc, r_add, k);
            cur_p = { let _h587 = tp.app_eq(vp, suc_eq); tp.eq_mp(_h587, p_suc_k) };
            p_steps.push(cur_p);
        }

        let mut cur = tp.inst_term(r_cases, vec![(0, pty, vp)]);
        for s in p_steps {
            cur = tp.mp(&logic, cur, s);
        }
        let goal = tp.disch_many(&logic, &[h0_tm, hs_tm], cur);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 3. Unary 32-case Z/32Z lemmas ----
    type Z32UnaryCaseFn = Box<dyn Fn(&mut TheoryProof<'_>, Step, Step, Step, Step, Step, Step, Step, u32) -> Step>;
    let prove_z32_unary = |core: &mut Core,
                           build_body: fn(&mut HolArena, TermId) -> TermId,
                           case_fn: Z32UnaryCaseFn|
     -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let u = a.ty_u32();
            let vx = a.mk_fvar(0, u);
            let pred = { let _h586 = build_body(&mut a, vx); mk_lam(&mut a, 0, u, _h586) };
            let cases_c = mk_z32_cases_schema(&mut a);
            let packed_c = mk_in_z32_packed_concl(&mut a);
            let add_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_ADD, SymbolicAluOp::I32Add);
            let sub_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_SUB, SymbolicAluOp::I32Sub);
            let mul_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_MUL, SymbolicAluOp::I32Mul);
            let neg_c = mk_neg_unf_c(&mut a);
            let suc_c = mk_suc_unf_c(&mut a);
            let tri_c = mk_tri_unf_c(&mut a);

            let mut tp = TheoryProof::new(&mut a);
            let r_cases = tp.ref_thm_concl(z32_cases, cases_c);
            let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
            let r_add = tp.ref_thm_concl(z32_add_unfold, add_c);
            let r_sub = tp.ref_thm_concl(z32_sub_unfold, sub_c);
            let r_mul = tp.ref_thm_concl(z32_mul_unfold, mul_c);
            let r_neg = tp.ref_thm_concl(z32_neg_unfold, neg_c);
            let r_suc = tp.ref_thm_concl(z32_suc_unfold, suc_c);
            let r_tri = tp.ref_thm_concl(z32_tri_unfold, tri_c);

            let all_p = apply_z32_cases(&mut tp, &logic, r_cases, pred, |tp, k| {
                case_fn(tp, r_packed, r_add, r_sub, r_mul, r_neg, r_suc, r_tri, k)
            });
            // Beta-normalize conclusion to `∀ x. IN_Z32 x ==> body[x]`
            let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
            let a_inx = tp.assume(in_x);
            let app_x = { let _h585 = tp.forall_elim(&logic, all_p, vx); tp.mp(&logic, _h585, a_inx) };
            let body_x = { let _h584 = tp.beta(pred, vx); tp.eq_mp(_h584, app_x) };
            let goal = { let _h583 = tp.disch(&logic, in_x, body_x); tp.forall_intro(&logic, 0, u, _h583) };
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let z32_suc_in = prove_z32_unary(
        core,
        |a, x| { let _h582 = mk_c1(a, C_Z32_SUC, x); mk_c1(a, C_IN_Z32, _h582) },
        Box::new(move |tp, r_packed, r_add, _, _, _, r_suc, _, k| {
            let eq = eval_z32_suc_lit(tp, r_suc, r_add, k);
            let res = (k + 1) & 31;
            let in_r = extract_in_z32_lit_step(tp, &logic, r_packed, res);
            let c_in = tp.arena_mut().mk_const0(C_IN_Z32);
            { let _h581 = tp.app_eq(c_in, eq); tp.eq_mp_rev(_h581, in_r) }
        }),
    )?;

    let z32_neg_in = prove_z32_unary(core, |a, x| { let _h580 = mk_c1(a, C_Z32_NEG, x); mk_c1(a, C_IN_Z32, _h580) }, Box::new(move |tp, r_packed, _, _, _, r_neg, _, _, k| {
            let eq = eval_z32_neg_lit(tp, r_neg, k);
            let res = 0u32.wrapping_sub(k) & 31;
            let in_r = extract_in_z32_lit_step(tp, &logic, r_packed, res);
            let c_in = tp.arena_mut().mk_const0(C_IN_Z32);
            { let _h579 = tp.app_eq(c_in, eq); tp.eq_mp_rev(_h579, in_r) }
        }))?;

    let z32_tri_in = prove_z32_unary(core, |a, x| { let _h578 = mk_c1(a, C_Z32_TRI, x); mk_c1(a, C_IN_Z32, _h578) }, Box::new(move |tp, r_packed, _, _, _, _, _, r_tri, k| {
            let eq = eval_z32_tri_lit(tp, r_tri, k);
            let res = (k.wrapping_mul(k.wrapping_sub(1)) >> 1) & 31;
            let in_r = extract_in_z32_lit_step(tp, &logic, r_packed, res);
            let c_in = tp.arena_mut().mk_const0(C_IN_Z32);
            { let _h577 = tp.app_eq(c_in, eq); tp.eq_mp_rev(_h577, in_r) }
        }))?;

    let z32_add_zero_r = prove_z32_unary(
        core,
        |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            let lhs = mk_c2(a, C_Z32_ADD, x, z);
            a.mk_eq_typed(u, lhs, x)
        },
        Box::new(|tp, _, r_add, _, _, _, _, _, k| {
            eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, k, 0)
        }),
    )?;

    let z32_add_zero_l = prove_z32_unary(
        core,
        |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h576 = mk_c2(a, C_Z32_ADD, z, x); a.mk_eq_typed(u, _h576, x) }
        },
        Box::new(|tp, _, r_add, _, _, _, _, _, k| {
            eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, 0, k)
        }),
    )?;

    let z32_add_neg_r = prove_z32_unary(
        core,
        |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h1175 = { let _h575 = mk_c1(a, C_Z32_NEG, x); mk_c2(a, C_Z32_ADD, x, _h575) }; a.mk_eq_typed(u, _h1175, z) }
        },
        Box::new(|tp, _, r_add, _, _, r_neg, _, _, k| {
            let lk = tp.arena_mut().intern_term(TermKind::U32Lit(k));
            let s_neg = eval_z32_neg_lit(tp, r_neg, k);
            let nk = 0u32.wrapping_sub(k) & 31;
            let c_add = tp.arena_mut().mk_const0(C_Z32_ADD);
            let s1 = { let _h574 = tp.refl(lk); tp.app2_eq(c_add, _h574, s_neg) };
            let s2 = eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, k, nk);
            tp.trans(s1, s2)
        }),
    )?;

    let z32_mul_zero_r = prove_z32_unary(
        core,
        |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h573 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h573, z) }
        },
        Box::new(|tp, _, _, _, r_mul, _, _, _, k| {
            eval_z32_binop_lit(tp, r_mul, SymbolicAluOp::I32Mul, k, 0)
        }),
    )?;

    let z32_mul_zero_l = prove_z32_unary(
        core,
        |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h572 = mk_c2(a, C_Z32_MUL, z, x); a.mk_eq_typed(u, _h572, z) }
        },
        Box::new(|tp, _, _, _, r_mul, _, _, _, k| {
            eval_z32_binop_lit(tp, r_mul, SymbolicAluOp::I32Mul, 0, k)
        }),
    )?;

    let z32_mul_one_r = prove_z32_unary(
        core,
        |a, x| {
            let u = a.ty_u32();
            let one = a.intern_term(TermKind::U32Lit(1));
            { let _h571 = mk_c2(a, C_Z32_MUL, x, one); a.mk_eq_typed(u, _h571, x) }
        },
        Box::new(|tp, _, _, _, r_mul, _, _, _, k| {
            eval_z32_binop_lit(tp, r_mul, SymbolicAluOp::I32Mul, k, 1)
        }),
    )?;

    // `z32_tri_double`: `⊢ ∀ x. IN_Z32 x ==> Z32_ADD (Z32_MUL 2 (Z32_TRI x)) x = Z32_MUL x x`
    let z32_tri_double = prove_z32_unary(
        core,
        |a, x| {
            let u = a.ty_u32();
            let two = a.intern_term(TermKind::U32Lit(2));
            let lhs = { let _h1174 = { let _h570 = mk_c1(a, C_Z32_TRI, x); mk_c2(a, C_Z32_MUL, two, _h570) }; mk_c2(a, C_Z32_ADD, _h1174, x) };
            let rhs = mk_c2(a, C_Z32_MUL, x, x);
            a.mk_eq_typed(u, lhs, rhs)
        },
        Box::new(|tp, _, r_add, _, r_mul, _, _, r_tri, k| {
            let lk = tp.arena_mut().intern_term(TermKind::U32Lit(k));
            let two = tp.arena_mut().intern_term(TermKind::U32Lit(2));
            let c_mul = tp.arena_mut().mk_const0(C_Z32_MUL);
            let c_add = tp.arena_mut().mk_const0(C_Z32_ADD);
            let t_val = (k.wrapping_mul(k.wrapping_sub(1)) >> 1) & 31;
            let s_tri = eval_z32_tri_lit(tp, r_tri, k);
            let s_2t = { let _h1172 = { let _h569 = tp.refl(two); tp.app2_eq(c_mul, _h569, s_tri) }; let _h1173 = eval_z32_binop_lit(tp, r_mul, SymbolicAluOp::I32Mul, 2, t_val); tp.trans(_h1172, _h1173) };
            let two_t = (2 * t_val) & 31;
            let lhs_eq = { let _h1170 = { let _h568 = tp.refl(lk); tp.app2_eq(c_add, s_2t, _h568) }; let _h1171 = eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, two_t, k); tp.trans(_h1170, _h1171) };
            let rhs_eq = eval_z32_binop_lit(tp, r_mul, SymbolicAluOp::I32Mul, k, k);
            { let _h567 = tp.sym(rhs_eq); tp.trans(lhs_eq, _h567) }
        }),
    )?;

    // ---- 4. The 3 compact 32×32 base tables (`add_suc_r`, `mul_suc_r`, `sub_eq_add_neg`) ----
    type Z32BinaryLeafFn = Box<dyn Fn(&mut TheoryProof<'_>, Step, Step, Step, Step, Step, u32, u32) -> Step>;
    let prove_z32_binary_table = |core: &mut Core,
                                  build_eq: fn(&mut HolArena, TermId, TermId) -> TermId,
                                  leaf_fn: Z32BinaryLeafFn|
     -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let u = a.ty_u32();
            let va = a.mk_fvar(0, u);
            let vb = a.mk_fvar(1, u);
            let cases_c = mk_z32_cases_schema(&mut a);
            let add_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_ADD, SymbolicAluOp::I32Add);
            let sub_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_SUB, SymbolicAluOp::I32Sub);
            let mul_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_MUL, SymbolicAluOp::I32Mul);
            let neg_c = mk_neg_unf_c(&mut a);
            let suc_c = mk_suc_unf_c(&mut a);

            let outer_pred = {
                let inner = { let _h1169 = { let _h565 = mk_c1(&mut a, C_IN_Z32, vb); let _h566 = build_eq(&mut a, va, vb); mk_c_imp(&mut a, _h565, _h566) }; mk_c_forall(&mut a, 1, u, _h1169) };
                mk_lam(&mut a, 0, u, inner)
            };

            let mut tp = TheoryProof::new(&mut a);
            let r_cases = tp.ref_thm_concl(z32_cases, cases_c);
            let r_add = tp.ref_thm_concl(z32_add_unfold, add_c);
            let r_sub = tp.ref_thm_concl(z32_sub_unfold, sub_c);
            let r_mul = tp.ref_thm_concl(z32_mul_unfold, mul_c);
            let r_neg = tp.ref_thm_concl(z32_neg_unfold, neg_c);
            let r_suc = tp.ref_thm_concl(z32_suc_unfold, suc_c);

            let all_a = apply_z32_cases(&mut tp, &logic, r_cases, outer_pred, |tp, ka| {
                let la = tp.arena_mut().intern_term(TermKind::U32Lit(ka));
                let inner_pred = { let _h564 = build_eq(tp.arena_mut(), la, vb); mk_lam(tp.arena_mut(), 1, u, _h564) };
                let all_b = apply_z32_cases(tp, &logic, r_cases, inner_pred, |tp, kb| {
                    leaf_fn(tp, r_add, r_sub, r_mul, r_neg, r_suc, ka, kb)
                });
                let in_b = mk_c1(tp.arena_mut(), C_IN_Z32, vb);
                let a_inb = tp.assume(in_b);
                let pb_app = { let _h563 = tp.forall_elim(&logic, all_b, vb); tp.mp(&logic, _h563, a_inb) };
                let pb_body = { let _h562 = tp.beta(inner_pred, vb); tp.eq_mp(_h562, pb_app) };
                { let _h561 = tp.disch(&logic, in_b, pb_body); tp.forall_intro(&logic, 1, u, _h561) }
            });

            let in_a = mk_c1(tp.arena_mut(), C_IN_Z32, va);
            let a_ina = tp.assume(in_a);
            let pa_app = { let _h560 = tp.forall_elim(&logic, all_a, va); tp.mp(&logic, _h560, a_ina) };
            let pa_body = { let _h559 = tp.beta(outer_pred, va); tp.eq_mp(_h559, pa_app) };
            let goal = { let _h558 = tp.disch(&logic, in_a, pa_body); tp.forall_intro(&logic, 0, u, _h558) };
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let z32_add_suc_r = prove_z32_binary_table(
        core,
        |a, va, vb| {
            let u = a.ty_u32();
            let lhs = { let _h557 = mk_c1(a, C_Z32_SUC, vb); mk_c2(a, C_Z32_ADD, va, _h557) };
            let rhs = { let _h556 = mk_c2(a, C_Z32_ADD, va, vb); mk_c1(a, C_Z32_SUC, _h556) };
            a.mk_eq_typed(u, lhs, rhs)
        },
        Box::new(|tp, r_add, _, _, _, r_suc, ka, kb| {
            let la = tp.arena_mut().intern_term(TermKind::U32Lit(ka));
            let c_add = tp.arena_mut().mk_const0(C_Z32_ADD);
            let c_suc = tp.arena_mut().mk_const0(C_Z32_SUC);
            let s_sb = eval_z32_suc_lit(tp, r_suc, r_add, kb);
            let sb = (kb + 1) & 31;
            let lhs_eq = { let _h1167 = { let _h555 = tp.refl(la); tp.app2_eq(c_add, _h555, s_sb) }; let _h1168 = eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, ka, sb); tp.trans(_h1167, _h1168) };
            let s_ab = eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, ka, kb);
            let ab = (ka + kb) & 31;
            let rhs_eq = { let _h553 = tp.app_eq(c_suc, s_ab); let _h554 = eval_z32_suc_lit(tp, r_suc, r_add, ab); tp.trans(_h553, _h554) };
            { let _h552 = tp.sym(rhs_eq); tp.trans(lhs_eq, _h552) }
        }),
    )?;

    let z32_mul_suc_r = prove_z32_binary_table(
        core,
        |a, va, vb| {
            let u = a.ty_u32();
            let sb = mk_c1(a, C_Z32_SUC, vb);
            let lhs = mk_c2(a, C_Z32_MUL, va, sb);
            let ab = mk_c2(a, C_Z32_MUL, va, vb);
            let rhs = mk_c2(a, C_Z32_ADD, ab, va);
            a.mk_eq_typed(u, lhs, rhs)
        },
        Box::new(|tp, r_add, _, r_mul, _, r_suc, ka, kb| {
            let la = tp.arena_mut().intern_term(TermKind::U32Lit(ka));
            let c_mul = tp.arena_mut().mk_const0(C_Z32_MUL);
            let c_add = tp.arena_mut().mk_const0(C_Z32_ADD);
            let s_sb = eval_z32_suc_lit(tp, r_suc, r_add, kb);
            let sb = (kb + 1) & 31;
            let r_la = tp.refl(la);
            let m_l = tp.app2_eq(c_mul, r_la, s_sb);
            let m_r = eval_z32_binop_lit(tp, r_mul, SymbolicAluOp::I32Mul, ka, sb);
            let lhs_eq = tp.trans(m_l, m_r);
            let s_ab = eval_z32_binop_lit(tp, r_mul, SymbolicAluOp::I32Mul, ka, kb);
            let ab = (ka * kb) & 31;
            let r_la2 = tp.refl(la);
            let a_l = tp.app2_eq(c_add, s_ab, r_la2);
            let a_r = eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, ab, ka);
            let rhs_eq = tp.trans(a_l, a_r);
            let rhs_s = tp.sym(rhs_eq);
            tp.trans(lhs_eq, rhs_s)
        }),
    )?;

    let z32_sub_eq_add_neg = prove_z32_binary_table(
        core,
        |a, va, vb| {
            let u = a.ty_u32();
            let lhs = mk_c2(a, C_Z32_SUB, va, vb);
            let nb = mk_c1(a, C_Z32_NEG, vb);
            let rhs = mk_c2(a, C_Z32_ADD, va, nb);
            a.mk_eq_typed(u, lhs, rhs)
        },
        Box::new(|tp, r_add, r_sub, _, r_neg, _, ka, kb| {
            let la = tp.arena_mut().intern_term(TermKind::U32Lit(ka));
            let c_add = tp.arena_mut().mk_const0(C_Z32_ADD);
            let lhs_eq = eval_z32_binop_lit(tp, r_sub, SymbolicAluOp::I32Sub, ka, kb);
            let s_nb = eval_z32_neg_lit(tp, r_neg, kb);
            let nb = 0u32.wrapping_sub(kb) & 31;
            let r_la = tp.refl(la);
            let a_l = tp.app2_eq(c_add, r_la, s_nb);
            let a_r = eval_z32_binop_lit(tp, r_add, SymbolicAluOp::I32Add, ka, nb);
            let rhs_eq = tp.trans(a_l, a_r);
            let rhs_s = tp.sym(rhs_eq);
            tp.trans(lhs_eq, rhs_s)
        }),
    )?;

    // ---- 5. Ring laws proved purely by `z32_ind` (ZERO 1024-case splits!) ----
    let mk_z32_forall1 = |a: &mut HolArena, body_fn: fn(&mut HolArena, TermId) -> TermId| {
        let u = a.ty_u32();
        let x = a.mk_fvar(0, u);
        { let _h1166 = { let _h550 = mk_c1(a, C_IN_Z32, x); let _h551 = body_fn(a, x); mk_c_imp(a, _h550, _h551) }; mk_c_forall(a, 0, u, _h1166) }
    };
    let mk_z32_forall2 = |a: &mut HolArena, body_fn: fn(&mut HolArena, TermId, TermId) -> TermId| {
        let u = a.ty_u32();
        let x = a.mk_fvar(0, u);
        let y = a.mk_fvar(1, u);
        let inner = { let _h1165 = { let _h548 = mk_c1(a, C_IN_Z32, y); let _h549 = body_fn(a, x, y); mk_c_imp(a, _h548, _h549) }; mk_c_forall(a, 1, u, _h1165) };
        { let _h1164 = { let _h547 = mk_c1(a, C_IN_Z32, x); mk_c_imp(a, _h547, inner) }; mk_c_forall(a, 0, u, _h1164) }
    };
    let mk_z32_forall3 =
        |a: &mut HolArena, body_fn: fn(&mut HolArena, TermId, TermId, TermId) -> TermId| {
            let u = a.ty_u32();
            let x = a.mk_fvar(0, u);
            let y = a.mk_fvar(1, u);
            let z = a.mk_fvar(2, u);
            let i2 = { let _h1163 = { let _h545 = mk_c1(a, C_IN_Z32, z); let _h546 = body_fn(a, x, y, z); mk_c_imp(a, _h545, _h546) }; mk_c_forall(a, 2, u, _h1163) };
            let i1 = { let _h544 = { let _b0 = mk_c1(a, C_IN_Z32, y); mk_c_imp(a, _b0, i2) }; mk_c_forall(a, 1, u, _h544) };
            { let _h1162 = { let _h543 = mk_c1(a, C_IN_Z32, x); mk_c_imp(a, _h543, i1) }; mk_c_forall(a, 0, u, _h1162) }
        };

    let inst1 = |tp: &mut TheoryProof<'_>, th: Step, x: TermId, in_x: Step| {
        { let _h542 = tp.forall_elim(&logic, th, x); tp.mp(&logic, _h542, in_x) }
    };
    let inst2 = |tp: &mut TheoryProof<'_>, th: Step, x: TermId, in_x: Step, y: TermId, in_y: Step| {
        let s1 = { let _h541 = tp.forall_elim(&logic, th, x); tp.mp(&logic, _h541, in_x) };
        { let _h540 = tp.forall_elim(&logic, s1, y); tp.mp(&logic, _h540, in_y) }
    };
    let inst3 = |tp: &mut TheoryProof<'_>,
                 th: Step,
                 x: TermId,
                 in_x: Step,
                 y: TermId,
                 in_y: Step,
                 z: TermId,
                 in_z: Step| {
        let s1 = { let _h539 = tp.forall_elim(&logic, th, x); tp.mp(&logic, _h539, in_x) };
        let s2 = { let _h538 = tp.forall_elim(&logic, s1, y); tp.mp(&logic, _h538, in_y) };
        { let _h537 = tp.forall_elim(&logic, s2, z); tp.mp(&logic, _h537, in_z) }
    };

    // 5a. `z32_add_in`: `∀ a b. IN_Z32 a ==> IN_Z32 b ==> IN_Z32 (Z32_ADD a b)`
    let z32_add_in = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let pred = { let _h1161 = { let _h536 = mk_c2(&mut a, C_Z32_ADD, va, vb); mk_c1(&mut a, C_IN_Z32, _h536) }; mk_lam(&mut a, 1, u, _h1161) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1160 = { let _h535 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h535) }; a.mk_eq_typed(u, _h1160, x) }
        });
        let asr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1158 = { let _h534 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_ADD, x, _h534) }; let _h1159 = { let _h533 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_Z32_SUC, _h533) }; a.mk_eq_typed(u, _h1158, _h1159) }
        });
        let si_c = mk_z32_forall1(&mut a, |a, x| { let _h532 = mk_c1(a, C_Z32_SUC, x); mk_c1(a, C_IN_Z32, _h532) });
        let c_in = a.mk_const0(C_IN_Z32);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_asr = tp.ref_thm_concl(z32_add_suc_r, asr_c);
        let r_si = tp.ref_thm_concl(z32_suc_in, si_c);
        let a_ina = tp.assume(in_a);

        let base = { let _h1157 = { let _h531 = inst1(&mut tp, r_azr, va, a_ina); tp.app_eq(c_in, _h531) }; tp.eq_mp_rev(_h1157, a_ina) };
        let all_b = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 1, |tp, b_v, in_b, ih| {
            let eq = inst2(tp, r_asr, va, a_ina, b_v, in_b);
            let ab = mk_c2(tp.arena_mut(), C_Z32_ADD, va, b_v);
            let in_sab = inst1(tp, r_si, ab, ih);
            { let _h530 = tp.app_eq(c_in, eq); tp.eq_mp_rev(_h530, in_sab) }
        });
        let in_b = mk_c1(tp.arena_mut(), C_IN_Z32, vb);
        let a_inb = tp.assume(in_b);
        let body = { let _h1155 = tp.beta(pred, vb); let _h1156 = { let _h529 = tp.forall_elim(&logic, all_b, vb); tp.mp(&logic, _h529, a_inb) }; tp.eq_mp(_h1155, _h1156) };
        let inner = { let _b0 = tp.disch(&logic, in_b, body); tp.forall_intro(&logic, 1, u, _b0) };
        let goal = { let _h528 = tp.disch(&logic, in_a, inner); tp.forall_intro(&logic, 0, u, _h528) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5b. `z32_add_suc_l`: `∀ a b. IN_Z32 a ==> IN_Z32 b ==> Z32_ADD (Z32_SUC a) b = Z32_SUC (Z32_ADD a b)`
    let z32_add_suc_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let pred = { let _h1321 = { let _h1153 = { let _h527 = mk_c1(&mut a, C_Z32_SUC, va); mk_c2(&mut a, C_Z32_ADD, _h527, vb) }; let _h1154 = { let _h526 = mk_c2(&mut a, C_Z32_ADD, va, vb); mk_c1(&mut a, C_Z32_SUC, _h526) }; a.mk_eq_typed(u, _h1153, _h1154) }; mk_lam(&mut a, 1, u, _h1321) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1152 = { let _h525 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h525) }; a.mk_eq_typed(u, _h1152, x) }
        });
        let asr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1150 = { let _h524 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_ADD, x, _h524) }; let _h1151 = { let _h523 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_Z32_SUC, _h523) }; a.mk_eq_typed(u, _h1150, _h1151) }
        });
        let si_c = mk_z32_forall1(&mut a, |a, x| { let _h522 = mk_c1(a, C_Z32_SUC, x); mk_c1(a, C_IN_Z32, _h522) });
        let c_suc = a.mk_const0(C_Z32_SUC);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_asr = tp.ref_thm_concl(z32_add_suc_r, asr_c);
        let r_si = tp.ref_thm_concl(z32_suc_in, si_c);
        let a_ina = tp.assume(in_a);
        let sa = mk_c1(tp.arena_mut(), C_Z32_SUC, va);
        let in_sa = inst1(&mut tp, r_si, va, a_ina);

        let base = { let _h1319 = inst1(&mut tp, r_azr, sa, in_sa); let _h1320 = { let _h1149 = { let _h521 = inst1(&mut tp, r_azr, va, a_ina); tp.app_eq(c_suc, _h521) }; tp.sym(_h1149) }; tp.trans(_h1319, _h1320) };
        let all_b = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 1, |tp, b_v, in_b, ih| {
            let s1 = inst2(tp, r_asr, sa, in_sa, b_v, in_b);
            let s2 = tp.app_eq(c_suc, ih);
            let s3 = { let _h1148 = { let _h520 = inst2(tp, r_asr, va, a_ina, b_v, in_b); tp.app_eq(c_suc, _h520) }; tp.sym(_h1148) };
            tp.trans_chain(&[s1, s2, s3])
        });
        let in_b = mk_c1(tp.arena_mut(), C_IN_Z32, vb);
        let a_inb = tp.assume(in_b);
        let body = { let _h1146 = tp.beta(pred, vb); let _h1147 = { let _h519 = tp.forall_elim(&logic, all_b, vb); tp.mp(&logic, _h519, a_inb) }; tp.eq_mp(_h1146, _h1147) };
        let inner = { let _b0 = tp.disch(&logic, in_b, body); tp.forall_intro(&logic, 1, u, _b0) };
        let goal = { let _h518 = tp.disch(&logic, in_a, inner); tp.forall_intro(&logic, 0, u, _h518) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5c. `z32_add_comm`: `∀ a b. IN_Z32 a ==> IN_Z32 b ==> Z32_ADD a b = Z32_ADD b a`
    let z32_add_comm = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let pred = { let _h1145 = { let _h516 = mk_c2(&mut a, C_Z32_ADD, va, vb); let _h517 = mk_c2(&mut a, C_Z32_ADD, vb, va); a.mk_eq_typed(u, _h516, _h517) }; mk_lam(&mut a, 0, u, _h1145) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1144 = { let _h515 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h515) }; a.mk_eq_typed(u, _h1144, x) }
        });
        let azl_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1143 = { let _h514 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, _h514, x) }; a.mk_eq_typed(u, _h1143, x) }
        });
        let asr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1141 = { let _h513 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_ADD, x, _h513) }; let _h1142 = { let _h512 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_Z32_SUC, _h512) }; a.mk_eq_typed(u, _h1141, _h1142) }
        });
        let asl_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1139 = { let _h511 = mk_c1(a, C_Z32_SUC, x); mk_c2(a, C_Z32_ADD, _h511, y) }; let _h1140 = { let _h510 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_Z32_SUC, _h510) }; a.mk_eq_typed(u, _h1139, _h1140) }
        });
        let c_suc = a.mk_const0(C_Z32_SUC);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_azl = tp.ref_thm_concl(z32_add_zero_l, azl_c);
        let r_asr = tp.ref_thm_concl(z32_add_suc_r, asr_c);
        let r_asl = tp.ref_thm_concl(z32_add_suc_l, asl_c);
        let a_inb = tp.assume(in_b);

        let base = { let _h1137 = inst1(&mut tp, r_azl, vb, a_inb); let _h1138 = { let _h509 = inst1(&mut tp, r_azr, vb, a_inb); tp.sym(_h509) }; tp.trans(_h1137, _h1138) };
        let all_a = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 0, |tp, a_v, in_a, ih| {
            { let _h1134 = inst2(tp, r_asl, a_v, in_a, vb, a_inb); let _h1135 = tp.app_eq(c_suc, ih); let _h1136 = { let _h508 = inst2(tp, r_asr, vb, a_inb, a_v, in_a); tp.sym(_h508) }; tp.trans_chain(&[_h1134, _h1135, _h1136]) }
        });
        let in_a = mk_c1(tp.arena_mut(), C_IN_Z32, va);
        let a_ina = tp.assume(in_a);
        let body = { let _h1132 = tp.beta(pred, va); let _h1133 = { let _h507 = tp.forall_elim(&logic, all_a, va); tp.mp(&logic, _h507, a_ina) }; tp.eq_mp(_h1132, _h1133) };
        let inner = { let _b0 = tp.disch(&logic, in_b, body); tp.forall_intro(&logic, 1, u, _b0) };
        let goal = { let _h506 = tp.disch(&logic, in_a, inner); tp.forall_intro(&logic, 0, u, _h506) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5d. `z32_add_assoc`: `∀ a b c. IN_Z32 a ==> IN_Z32 b ==> IN_Z32 c ==> (a + b) + c = a + (b + c)`
    let z32_add_assoc = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let vc = a.mk_fvar(2, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let pred = { let _h1318 = { let _h1130 = { let _h505 = mk_c2(&mut a, C_Z32_ADD, va, vb); mk_c2(&mut a, C_Z32_ADD, _h505, vc) }; let _h1131 = { let _h504 = mk_c2(&mut a, C_Z32_ADD, vb, vc); mk_c2(&mut a, C_Z32_ADD, va, _h504) }; a.mk_eq_typed(u, _h1130, _h1131) }; mk_lam(&mut a, 2, u, _h1318) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1129 = { let _h503 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h503) }; a.mk_eq_typed(u, _h1129, x) }
        });
        let asr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1127 = { let _h502 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_ADD, x, _h502) }; let _h1128 = { let _h501 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_Z32_SUC, _h501) }; a.mk_eq_typed(u, _h1127, _h1128) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h500 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h500) });
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_suc = a.mk_const0(C_Z32_SUC);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_asr = tp.ref_thm_concl(z32_add_suc_r, asr_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let a_ina = tp.assume(in_a);
        let a_inb = tp.assume(in_b);
        let ab = mk_c2(tp.arena_mut(), C_Z32_ADD, va, vb);
        let in_ab = inst2(&mut tp, r_ain, va, a_ina, vb, a_inb);

        let base = { let _h1316 = inst1(&mut tp, r_azr, ab, in_ab); let _h1317 = { let _h1126 = { let _h498 = tp.refl(va); let _h499 = inst1(&mut tp, r_azr, vb, a_inb); tp.app2_eq(c_add, _h498, _h499) }; tp.sym(_h1126) }; tp.trans(_h1316, _h1317) };
        let all_c = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 2, |tp, c_v, in_c, ih| {
            let bc = mk_c2(tp.arena_mut(), C_Z32_ADD, vb, c_v);
            let in_bc = inst2(tp, r_ain, vb, a_inb, c_v, in_c);
            { let _h1312 = inst2(tp, r_asr, ab, in_ab, c_v, in_c); let _h1313 = tp.app_eq(c_suc, ih); let _h1314 = { let _h497 = inst2(tp, r_asr, va, a_ina, bc, in_bc); tp.sym(_h497) }; let _h1315 = { let _h1125 = { let _h495 = tp.refl(va); let _h496 = inst2(tp, r_asr, vb, a_inb, c_v, in_c); tp.app2_eq(c_add, _h495, _h496) }; tp.sym(_h1125) }; tp.trans_chain(&[_h1312, _h1313, _h1314, _h1315]) }
        });
        let in_c = mk_c1(tp.arena_mut(), C_IN_Z32, vc);
        let a_inc = tp.assume(in_c);
        let body = { let _h1123 = tp.beta(pred, vc); let _h1124 = { let _h494 = tp.forall_elim(&logic, all_c, vc); tp.mp(&logic, _h494, a_inc) }; tp.eq_mp(_h1123, _h1124) };
        let i2 = { let _b0 = tp.disch(&logic, in_c, body); tp.forall_intro(&logic, 2, u, _b0) };
        let i1 = { let _h493 = tp.disch(&logic, in_b, i2); tp.forall_intro(&logic, 1, u, _h493) };
        let goal = { let _h492 = tp.disch(&logic, in_a, i1); tp.forall_intro(&logic, 0, u, _h492) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5e. `z32_sub_in` & `z32_sub_cancel_add`: `∀ a b. IN_Z32 a ==> IN_Z32 b ==> Z32_SUB (Z32_ADD a b) b = a`
    let z32_sub_in = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let sub_neg_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1121 = mk_c2(a, C_Z32_SUB, x, y); let _h1122 = { let _h491 = mk_c1(a, C_Z32_NEG, y); mk_c2(a, C_Z32_ADD, x, _h491) }; a.mk_eq_typed(u, _h1121, _h1122) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h490 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h490) });
        let neg_in_c = mk_z32_forall1(&mut a, |a, x| { let _h489 = mk_c1(a, C_Z32_NEG, x); mk_c1(a, C_IN_Z32, _h489) });
        let c_in = a.mk_const0(C_IN_Z32);

        let mut tp = TheoryProof::new(&mut a);
        let r_sn = tp.ref_thm_concl(z32_sub_eq_add_neg, sub_neg_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_nin = tp.ref_thm_concl(z32_neg_in, neg_in_c);
        let a_ina = tp.assume(in_a);
        let a_inb = tp.assume(in_b);
        let nb = mk_c1(tp.arena_mut(), C_Z32_NEG, vb);
        let in_nb = inst1(&mut tp, r_nin, vb, a_inb);
        let in_anb = inst2(&mut tp, r_ain, va, a_ina, nb, in_nb);
        let eq = inst2(&mut tp, r_sn, va, a_ina, vb, a_inb);
        let body = { let _h488 = tp.app_eq(c_in, eq); tp.eq_mp_rev(_h488, in_anb) };
        let i1 = { let _h487 = tp.disch(&logic, in_b, body); tp.forall_intro(&logic, 1, u, _h487) };
        let goal = { let _h486 = tp.disch(&logic, in_a, i1); tp.forall_intro(&logic, 0, u, _h486) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let z32_sub_cancel_add = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let sub_neg_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1119 = mk_c2(a, C_Z32_SUB, x, y); let _h1120 = { let _h485 = mk_c1(a, C_Z32_NEG, y); mk_c2(a, C_Z32_ADD, x, _h485) }; a.mk_eq_typed(u, _h1119, _h1120) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h484 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h484) });
        let neg_in_c = mk_z32_forall1(&mut a, |a, x| { let _h483 = mk_c1(a, C_Z32_NEG, x); mk_c1(a, C_IN_Z32, _h483) });
        let assoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1117 = { let _h482 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_ADD, _h482, z) }; let _h1118 = { let _h481 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_ADD, x, _h481) }; a.mk_eq_typed(u, _h1117, _h1118) }
        });
        let anr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1115 = { let _h480 = mk_c1(a, C_Z32_NEG, x); mk_c2(a, C_Z32_ADD, x, _h480) }; let _h1116 = a.intern_term(TermKind::U32Lit(0)); a.mk_eq_typed(u, _h1115, _h1116) }
        });
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1114 = { let _h479 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h479) }; a.mk_eq_typed(u, _h1114, x) }
        });
        let c_add = a.mk_const0(C_Z32_ADD);

        let mut tp = TheoryProof::new(&mut a);
        let r_sn = tp.ref_thm_concl(z32_sub_eq_add_neg, sub_neg_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_nin = tp.ref_thm_concl(z32_neg_in, neg_in_c);
        let r_assoc = tp.ref_thm_concl(z32_add_assoc, assoc_c);
        let r_anr = tp.ref_thm_concl(z32_add_neg_r, anr_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let a_ina = tp.assume(in_a);
        let a_inb = tp.assume(in_b);
        let ab = mk_c2(tp.arena_mut(), C_Z32_ADD, va, vb);
        let nb = mk_c1(tp.arena_mut(), C_Z32_NEG, vb);
        let in_ab = inst2(&mut tp, r_ain, va, a_ina, vb, a_inb);
        let in_nb = inst1(&mut tp, r_nin, vb, a_inb);

        let eq = { let _h1110 = inst2(&mut tp, r_sn, ab, in_ab, vb, a_inb); let _h1111 = inst3(&mut tp, r_assoc, va, a_ina, vb, a_inb, nb, in_nb); let _h1112 = { let _h477 = tp.refl(va); let _h478 = inst1(&mut tp, r_anr, vb, a_inb); tp.app2_eq(c_add, _h477, _h478) }; let _h1113 = inst1(&mut tp, r_azr, va, a_ina); tp.trans_chain(&[_h1110, _h1111, _h1112, _h1113]) };
        let i1 = { let _h476 = tp.disch(&logic, in_b, eq); tp.forall_intro(&logic, 1, u, _h476) };
        let goal = { let _h475 = tp.disch(&logic, in_a, i1); tp.forall_intro(&logic, 0, u, _h475) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5f. `z32_mul_in`: `∀ a b. IN_Z32 a ==> IN_Z32 b ==> IN_Z32 (Z32_MUL a b)`
    let z32_mul_in = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let pred = { let _h1109 = { let _h474 = mk_c2(&mut a, C_Z32_MUL, va, vb); mk_c1(&mut a, C_IN_Z32, _h474) }; mk_lam(&mut a, 1, u, _h1109) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let packed_c = mk_in_z32_packed_concl(&mut a);
        let mzr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h473 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h473, z) }
        });
        let msr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1107 = { let _h472 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_MUL, x, _h472) }; let _h1108 = { let _h471 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_ADD, _h471, x) }; a.mk_eq_typed(u, _h1107, _h1108) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h470 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h470) });
        let c_in = a.mk_const0(C_IN_Z32);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
        let r_mzr = tp.ref_thm_concl(z32_mul_zero_r, mzr_c);
        let r_msr = tp.ref_thm_concl(z32_mul_suc_r, msr_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let a_ina = tp.assume(in_a);

        let in_0 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 0);
        let base = { let _h1106 = { let _h469 = inst1(&mut tp, r_mzr, va, a_ina); tp.app_eq(c_in, _h469) }; tp.eq_mp_rev(_h1106, in_0) };
        let all_b = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 1, |tp, b_v, in_b, ih| {
            let eq = inst2(tp, r_msr, va, a_ina, b_v, in_b);
            let ab = mk_c2(tp.arena_mut(), C_Z32_MUL, va, b_v);
            let in_rhs = inst2(tp, r_ain, ab, ih, va, a_ina);
            { let _h468 = tp.app_eq(c_in, eq); tp.eq_mp_rev(_h468, in_rhs) }
        });
        let in_b = mk_c1(tp.arena_mut(), C_IN_Z32, vb);
        let a_inb = tp.assume(in_b);
        let body = { let _h1104 = tp.beta(pred, vb); let _h1105 = { let _h467 = tp.forall_elim(&logic, all_b, vb); tp.mp(&logic, _h467, a_inb) }; tp.eq_mp(_h1104, _h1105) };
        let inner = { let _b0 = tp.disch(&logic, in_b, body); tp.forall_intro(&logic, 1, u, _b0) };
        let goal = { let _h466 = tp.disch(&logic, in_a, inner); tp.forall_intro(&logic, 0, u, _h466) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5g. `z32_mul_suc_l`: `∀ a b. IN_Z32 a ==> IN_Z32 b ==> (suc a) * b = (a * b) + b`
    let z32_mul_suc_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let pred = { let _h1311 = { let _h1102 = { let _h465 = mk_c1(&mut a, C_Z32_SUC, va); mk_c2(&mut a, C_Z32_MUL, _h465, vb) }; let _h1103 = { let _h464 = mk_c2(&mut a, C_Z32_MUL, va, vb); mk_c2(&mut a, C_Z32_ADD, _h464, vb) }; a.mk_eq_typed(u, _h1102, _h1103) }; mk_lam(&mut a, 1, u, _h1311) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let packed_c = mk_in_z32_packed_concl(&mut a);
        let si_c = mk_z32_forall1(&mut a, |a, x| { let _h463 = mk_c1(a, C_Z32_SUC, x); mk_c1(a, C_IN_Z32, _h463) });
        let mzr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h462 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h462, z) }
        });
        let msr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1100 = { let _h461 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_MUL, x, _h461) }; let _h1101 = { let _h460 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_ADD, _h460, x) }; a.mk_eq_typed(u, _h1100, _h1101) }
        });
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1099 = { let _h459 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h459) }; a.mk_eq_typed(u, _h1099, x) }
        });
        let asr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1097 = { let _h458 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_ADD, x, _h458) }; let _h1098 = { let _h457 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_Z32_SUC, _h457) }; a.mk_eq_typed(u, _h1097, _h1098) }
        });
        let acomm_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h455 = mk_c2(a, C_Z32_ADD, x, y); let _h456 = mk_c2(a, C_Z32_ADD, y, x); a.mk_eq_typed(u, _h455, _h456) }
        });
        let aassoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1095 = { let _h454 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_ADD, _h454, z) }; let _h1096 = { let _h453 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_ADD, x, _h453) }; a.mk_eq_typed(u, _h1095, _h1096) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h452 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h452) });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h451 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h451) });
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_suc = a.mk_const0(C_Z32_SUC);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
        let r_si = tp.ref_thm_concl(z32_suc_in, si_c);
        let r_mzr = tp.ref_thm_concl(z32_mul_zero_r, mzr_c);
        let r_msr = tp.ref_thm_concl(z32_mul_suc_r, msr_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_asr = tp.ref_thm_concl(z32_add_suc_r, asr_c);
        let r_acomm = tp.ref_thm_concl(z32_add_comm, acomm_c);
        let r_aassoc = tp.ref_thm_concl(z32_add_assoc, aassoc_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);
        let a_ina = tp.assume(in_a);
        let sa = mk_c1(tp.arena_mut(), C_Z32_SUC, va);
        let in_sa = inst1(&mut tp, r_si, va, a_ina);
        let z = tp.arena_mut().intern_term(TermKind::U32Lit(0));
        let in_0 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 0);

        // Base b = 0: suc(a) * 0 = 0 = 0 + 0 = (a * 0) + 0
        let rhs0 = { let _h1093 = { let _h449 = inst1(&mut tp, r_mzr, va, a_ina); let _h450 = tp.refl(z); tp.app2_eq(c_add, _h449, _h450) }; let _h1094 = inst1(&mut tp, r_azr, z, in_0); tp.trans(_h1093, _h1094) };
        let base = { let _h447 = inst1(&mut tp, r_mzr, sa, in_sa); let _h448 = tp.sym(rhs0); tp.trans(_h447, _h448) };

        // Step b -> suc(b):
        // suc(a) * suc(b) = (suc(a)*b) + suc(a) = ((a*b) + b) + suc(a)
        //   = suc(((a*b) + b) + a) = suc((a*b) + (b + a)) = suc((a*b) + (a + b))
        //   = suc(((a*b) + a) + b) = ((a*b) + a) + suc(b) = (a * suc(b)) + suc(b)
        let all_b = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 1, |tp, b_v, in_b, ih| {
            let ab = mk_c2(tp.arena_mut(), C_Z32_MUL, va, b_v);
            let in_ab = inst2(tp, r_min, va, a_ina, b_v, in_b);
            let ab_b = mk_c2(tp.arena_mut(), C_Z32_ADD, ab, b_v);
            let in_ab_b = inst2(tp, r_ain, ab, in_ab, b_v, in_b);
            let ab_a = mk_c2(tp.arena_mut(), C_Z32_ADD, ab, va);
            let in_ab_a = inst2(tp, r_ain, ab, in_ab, va, a_ina);
            let sb = mk_c1(tp.arena_mut(), C_Z32_SUC, b_v);

            let s1 = inst2(tp, r_msr, sa, in_sa, b_v, in_b);
            let s2 = { let _h446 = tp.refl(sa); tp.app2_eq(c_add, ih, _h446) };
            let s3 = inst2(tp, r_asr, ab_b, in_ab_b, va, a_ina);
            let s4a = inst3(tp, r_aassoc, ab, in_ab, b_v, in_b, va, a_ina);
            let s4b = { let _h444 = tp.refl(ab); let _h445 = inst2(tp, r_acomm, b_v, in_b, va, a_ina); tp.app2_eq(c_add, _h444, _h445) };
            let s4c = { let _h443 = inst3(tp, r_aassoc, ab, in_ab, va, a_ina, b_v, in_b); tp.sym(_h443) };
            let s4 = { let _h442 = tp.trans_chain(&[s4a, s4b, s4c]); tp.app_eq(c_suc, _h442) };
            let s5 = { let _h441 = inst2(tp, r_asr, ab_a, in_ab_a, b_v, in_b); tp.sym(_h441) };
            let s6 = { let _h1091 = { let _h440 = inst2(tp, r_msr, va, a_ina, b_v, in_b); tp.sym(_h440) }; let _h1092 = tp.refl(sb); tp.app2_eq(c_add, _h1091, _h1092) };
            tp.trans_chain(&[s1, s2, s3, s4, s5, s6])
        });
        let in_b = mk_c1(tp.arena_mut(), C_IN_Z32, vb);
        let a_inb = tp.assume(in_b);
        let body = { let _h1089 = tp.beta(pred, vb); let _h1090 = { let _h439 = tp.forall_elim(&logic, all_b, vb); tp.mp(&logic, _h439, a_inb) }; tp.eq_mp(_h1089, _h1090) };
        let inner = { let _b0 = tp.disch(&logic, in_b, body); tp.forall_intro(&logic, 1, u, _b0) };
        let goal = { let _h438 = tp.disch(&logic, in_a, inner); tp.forall_intro(&logic, 0, u, _h438) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5h. `z32_mul_comm`: `∀ a b. IN_Z32 a ==> IN_Z32 b ==> a * b = b * a`
    let z32_mul_comm = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let pred = { let _h1088 = { let _h436 = mk_c2(&mut a, C_Z32_MUL, va, vb); let _h437 = mk_c2(&mut a, C_Z32_MUL, vb, va); a.mk_eq_typed(u, _h436, _h437) }; mk_lam(&mut a, 0, u, _h1088) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let mzr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h435 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h435, z) }
        });
        let mzl_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h434 = mk_c2(a, C_Z32_MUL, z, x); a.mk_eq_typed(u, _h434, z) }
        });
        let msr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1086 = { let _h433 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_MUL, x, _h433) }; let _h1087 = { let _h432 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_ADD, _h432, x) }; a.mk_eq_typed(u, _h1086, _h1087) }
        });
        let msl_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1084 = { let _h431 = mk_c1(a, C_Z32_SUC, x); mk_c2(a, C_Z32_MUL, _h431, y) }; let _h1085 = { let _h430 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_ADD, _h430, y) }; a.mk_eq_typed(u, _h1084, _h1085) }
        });
        let c_add = a.mk_const0(C_Z32_ADD);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_mzr = tp.ref_thm_concl(z32_mul_zero_r, mzr_c);
        let r_mzl = tp.ref_thm_concl(z32_mul_zero_l, mzl_c);
        let r_msr = tp.ref_thm_concl(z32_mul_suc_r, msr_c);
        let r_msl = tp.ref_thm_concl(z32_mul_suc_l, msl_c);
        let a_inb = tp.assume(in_b);

        let base = { let _h1082 = inst1(&mut tp, r_mzl, vb, a_inb); let _h1083 = { let _h429 = inst1(&mut tp, r_mzr, vb, a_inb); tp.sym(_h429) }; tp.trans(_h1082, _h1083) };
        let all_a = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 0, |tp, a_v, in_a, ih| {
            { let _h1079 = inst2(tp, r_msl, a_v, in_a, vb, a_inb); let _h1080 = { let _h428 = tp.refl(vb); tp.app2_eq(c_add, ih, _h428) }; let _h1081 = { let _h427 = inst2(tp, r_msr, vb, a_inb, a_v, in_a); tp.sym(_h427) }; tp.trans_chain(&[_h1079, _h1080, _h1081]) }
        });
        let in_a = mk_c1(tp.arena_mut(), C_IN_Z32, va);
        let a_ina = tp.assume(in_a);
        let body = { let _h1077 = tp.beta(pred, va); let _h1078 = { let _h426 = tp.forall_elim(&logic, all_a, va); tp.mp(&logic, _h426, a_ina) }; tp.eq_mp(_h1077, _h1078) };
        let inner = { let _b0 = tp.disch(&logic, in_b, body); tp.forall_intro(&logic, 1, u, _b0) };
        let goal = { let _h425 = tp.disch(&logic, in_a, inner); tp.forall_intro(&logic, 0, u, _h425) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5i. `z32_mul_distrib_l`: `∀ a b c. IN_Z32 a ==> IN_Z32 b ==> IN_Z32 c ==> a * (b + c) = (a * b) + (a * c)`
    let z32_mul_distrib_l = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let vc = a.mk_fvar(2, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let pred = { let _h1310 = { let _h1075 = { let _h424 = mk_c2(&mut a, C_Z32_ADD, vb, vc); mk_c2(&mut a, C_Z32_MUL, va, _h424) }; let _h1076 = { let _h422 = mk_c2(&mut a, C_Z32_MUL, va, vb); let _h423 = mk_c2(&mut a, C_Z32_MUL, va, vc); mk_c2(&mut a, C_Z32_ADD, _h422, _h423) }; a.mk_eq_typed(u, _h1075, _h1076) }; mk_lam(&mut a, 2, u, _h1310) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1074 = { let _h421 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h421) }; a.mk_eq_typed(u, _h1074, x) }
        });
        let asr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1072 = { let _h420 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_ADD, x, _h420) }; let _h1073 = { let _h419 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_Z32_SUC, _h419) }; a.mk_eq_typed(u, _h1072, _h1073) }
        });
        let mzr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h418 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h418, z) }
        });
        let msr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1070 = { let _h417 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_MUL, x, _h417) }; let _h1071 = { let _h416 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_ADD, _h416, x) }; a.mk_eq_typed(u, _h1070, _h1071) }
        });
        let aassoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1068 = { let _h415 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_ADD, _h415, z) }; let _h1069 = { let _h414 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_ADD, x, _h414) }; a.mk_eq_typed(u, _h1068, _h1069) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h413 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h413) });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h412 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h412) });
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_mul = a.mk_const0(C_Z32_MUL);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_asr = tp.ref_thm_concl(z32_add_suc_r, asr_c);
        let r_mzr = tp.ref_thm_concl(z32_mul_zero_r, mzr_c);
        let r_msr = tp.ref_thm_concl(z32_mul_suc_r, msr_c);
        let r_aassoc = tp.ref_thm_concl(z32_add_assoc, aassoc_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);
        let a_ina = tp.assume(in_a);
        let a_inb = tp.assume(in_b);
        let ab = mk_c2(tp.arena_mut(), C_Z32_MUL, va, vb);
        let in_ab = inst2(&mut tp, r_min, va, a_ina, vb, a_inb);

        let base = { let _h1307 = { let _h410 = tp.refl(va); let _h411 = inst1(&mut tp, r_azr, vb, a_inb); tp.app2_eq(c_mul, _h410, _h411) }; let _h1308 = { let _h409 = inst1(&mut tp, r_azr, ab, in_ab); tp.sym(_h409) }; let _h1309 = { let _h1067 = { let _h407 = tp.refl(ab); let _h408 = inst1(&mut tp, r_mzr, va, a_ina); tp.app2_eq(c_add, _h407, _h408) }; tp.sym(_h1067) }; tp.trans_chain(&[_h1307, _h1308, _h1309]) };
        let all_c = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 2, |tp, c_v, in_c, ih| {
            let bc = mk_c2(tp.arena_mut(), C_Z32_ADD, vb, c_v);
            let in_bc = inst2(tp, r_ain, vb, a_inb, c_v, in_c);
            let ac = mk_c2(tp.arena_mut(), C_Z32_MUL, va, c_v);
            let in_ac = inst2(tp, r_min, va, a_ina, c_v, in_c);
            { let _h1302 = { let _h405 = tp.refl(va); let _h406 = inst2(tp, r_asr, vb, a_inb, c_v, in_c); tp.app2_eq(c_mul, _h405, _h406) }; let _h1303 = inst2(tp, r_msr, va, a_ina, bc, in_bc); let _h1304 = { let _h404 = tp.refl(va); tp.app2_eq(c_add, ih, _h404) }; let _h1305 = inst3(tp, r_aassoc, ab, in_ab, ac, in_ac, va, a_ina); let _h1306 = { let _h1065 = tp.refl(ab); let _h1066 = { let _h403 = inst2(tp, r_msr, va, a_ina, c_v, in_c); tp.sym(_h403) }; tp.app2_eq(c_add, _h1065, _h1066) }; tp.trans_chain(&[_h1302, _h1303, _h1304, _h1305, _h1306]) }
        });
        let in_c = mk_c1(tp.arena_mut(), C_IN_Z32, vc);
        let a_inc = tp.assume(in_c);
        let body = { let _h1063 = tp.beta(pred, vc); let _h1064 = { let _h402 = tp.forall_elim(&logic, all_c, vc); tp.mp(&logic, _h402, a_inc) }; tp.eq_mp(_h1063, _h1064) };
        let i2 = { let _b0 = tp.disch(&logic, in_c, body); tp.forall_intro(&logic, 2, u, _b0) };
        let i1 = { let _h401 = tp.disch(&logic, in_b, i2); tp.forall_intro(&logic, 1, u, _h401) };
        let goal = { let _h400 = tp.disch(&logic, in_a, i1); tp.forall_intro(&logic, 0, u, _h400) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5j. `z32_mul_distrib_r`: `∀ a b c. IN_Z32 a ==> IN_Z32 b ==> IN_Z32 c ==> (a + b) * c = (a * c) + (b * c)`
    let z32_mul_distrib_r = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let vc = a.mk_fvar(2, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let in_c = mk_c1(&mut a, C_IN_Z32, vc);
        let mcomm_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h398 = mk_c2(a, C_Z32_MUL, x, y); let _h399 = mk_c2(a, C_Z32_MUL, y, x); a.mk_eq_typed(u, _h398, _h399) }
        });
        let distl_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1061 = { let _h397 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_MUL, x, _h397) }; let _h1062 = { let _h395 = mk_c2(a, C_Z32_MUL, x, y); let _h396 = mk_c2(a, C_Z32_MUL, x, z); mk_c2(a, C_Z32_ADD, _h395, _h396) }; a.mk_eq_typed(u, _h1061, _h1062) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h394 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h394) });
        let c_add = a.mk_const0(C_Z32_ADD);

        let mut tp = TheoryProof::new(&mut a);
        let r_mc = tp.ref_thm_concl(z32_mul_comm, mcomm_c);
        let r_dl = tp.ref_thm_concl(z32_mul_distrib_l, distl_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let a_ina = tp.assume(in_a);
        let a_inb = tp.assume(in_b);
        let a_inc = tp.assume(in_c);
        let ab = mk_c2(tp.arena_mut(), C_Z32_ADD, va, vb);
        let in_ab = inst2(&mut tp, r_ain, va, a_ina, vb, a_inb);

        let eq = { let _h1058 = inst2(&mut tp, r_mc, ab, in_ab, vc, a_inc); let _h1059 = inst3(&mut tp, r_dl, vc, a_inc, va, a_ina, vb, a_inb); let _h1060 = { let _h392 = inst2(&mut tp, r_mc, vc, a_inc, va, a_ina); let _h393 = inst2(&mut tp, r_mc, vc, a_inc, vb, a_inb); tp.app2_eq(c_add, _h392, _h393) }; tp.trans_chain(&[_h1058, _h1059, _h1060]) };
        let i2 = { let _h391 = tp.disch(&logic, in_c, eq); tp.forall_intro(&logic, 2, u, _h391) };
        let i1 = { let _h390 = tp.disch(&logic, in_b, i2); tp.forall_intro(&logic, 1, u, _h390) };
        let goal = { let _h389 = tp.disch(&logic, in_a, i1); tp.forall_intro(&logic, 0, u, _h389) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5k. `z32_mul_assoc`: `∀ a b c. IN_Z32 a ==> IN_Z32 b ==> IN_Z32 c ==> (a * b) * c = a * (b * c)`
    let z32_mul_assoc = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let vc = a.mk_fvar(2, u);
        let in_a = mk_c1(&mut a, C_IN_Z32, va);
        let in_b = mk_c1(&mut a, C_IN_Z32, vb);
        let pred = { let _h1301 = { let _h1056 = { let _h388 = mk_c2(&mut a, C_Z32_MUL, va, vb); mk_c2(&mut a, C_Z32_MUL, _h388, vc) }; let _h1057 = { let _h387 = mk_c2(&mut a, C_Z32_MUL, vb, vc); mk_c2(&mut a, C_Z32_MUL, va, _h387) }; a.mk_eq_typed(u, _h1056, _h1057) }; mk_lam(&mut a, 2, u, _h1301) };
        let ind_c = mk_z32_ind_schema(&mut a);
        let mzr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h386 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h386, z) }
        });
        let msr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1054 = { let _h385 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_MUL, x, _h385) }; let _h1055 = { let _h384 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_ADD, _h384, x) }; a.mk_eq_typed(u, _h1054, _h1055) }
        });
        let distl_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1052 = { let _h383 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_MUL, x, _h383) }; let _h1053 = { let _h381 = mk_c2(a, C_Z32_MUL, x, y); let _h382 = mk_c2(a, C_Z32_MUL, x, z); mk_c2(a, C_Z32_ADD, _h381, _h382) }; a.mk_eq_typed(u, _h1052, _h1053) }
        });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h380 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h380) });
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_mul = a.mk_const0(C_Z32_MUL);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(z32_ind, ind_c);
        let r_mzr = tp.ref_thm_concl(z32_mul_zero_r, mzr_c);
        let r_msr = tp.ref_thm_concl(z32_mul_suc_r, msr_c);
        let r_dl = tp.ref_thm_concl(z32_mul_distrib_l, distl_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);
        let a_ina = tp.assume(in_a);
        let a_inb = tp.assume(in_b);
        let ab = mk_c2(tp.arena_mut(), C_Z32_MUL, va, vb);
        let in_ab = inst2(&mut tp, r_min, va, a_ina, vb, a_inb);

        let rhs0 = { let _h1050 = { let _h378 = tp.refl(va); let _h379 = inst1(&mut tp, r_mzr, vb, a_inb); tp.app2_eq(c_mul, _h378, _h379) }; let _h1051 = inst1(&mut tp, r_mzr, va, a_ina); tp.trans(_h1050, _h1051) };
        let base = { let _h376 = inst1(&mut tp, r_mzr, ab, in_ab); let _h377 = tp.sym(rhs0); tp.trans(_h376, _h377) };
        let all_c = apply_z32_ind(&mut tp, &logic, r_ind, pred, base, 2, |tp, c_v, in_c, ih| {
            let bc = mk_c2(tp.arena_mut(), C_Z32_MUL, vb, c_v);
            let in_bc = inst2(tp, r_min, vb, a_inb, c_v, in_c);
            { let _h1297 = inst2(tp, r_msr, ab, in_ab, c_v, in_c); let _h1298 = { let _h375 = tp.refl(ab); tp.app2_eq(c_add, ih, _h375) }; let _h1299 = { let _h374 = inst3(tp, r_dl, va, a_ina, bc, in_bc, vb, a_inb); tp.sym(_h374) }; let _h1300 = { let _h1048 = tp.refl(va); let _h1049 = { let _h373 = inst2(tp, r_msr, vb, a_inb, c_v, in_c); tp.sym(_h373) }; tp.app2_eq(c_mul, _h1048, _h1049) }; tp.trans_chain(&[_h1297, _h1298, _h1299, _h1300]) }
        });
        let in_c = mk_c1(tp.arena_mut(), C_IN_Z32, vc);
        let a_inc = tp.assume(in_c);
        let body = { let _h1046 = tp.beta(pred, vc); let _h1047 = { let _h372 = tp.forall_elim(&logic, all_c, vc); tp.mp(&logic, _h372, a_inc) }; tp.eq_mp(_h1046, _h1047) };
        let i2 = { let _h371 = tp.disch(&logic, in_c, body); tp.forall_intro(&logic, 2, u, _h371) };
        let i1 = { let _h370 = tp.disch(&logic, in_b, i2); tp.forall_intro(&logic, 1, u, _h370) };
        let goal = { let _h369 = tp.disch(&logic, in_a, i1); tp.forall_intro(&logic, 0, u, _h369) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 6. Fragment 2 Predicates, `quad_interp_z32`, & Soundness Theorems ----
    let equiv_z32_def =
        admit_or_reuse_def_const(core, C_EQUIV_Z32, 0, register_decider_sigs, mk_equiv_z32_rhs)?;
    let equiv_z32_unfold = admit_or_reuse_unfold_eq(
        core,
        C_EQUIV_Z32,
        equiv_z32_def,
        |a| {
            let ft = { let _h367 = a.ty_u32(); let _h368 = a.ty_u32(); a.ty_fun(_h367, _h368) };
            vec![ft, ft]
        },
        mk_equiv_z32_rhs,
    )?;

    let in_lin_z32_def =
        admit_or_reuse_def_const(core, C_IN_LIN_Z32, 0, register_decider_sigs, mk_in_lin_z32_rhs)?;
    let in_lin_z32_unfold = admit_or_reuse_unfold_eq(
        core,
        C_IN_LIN_Z32,
        in_lin_z32_def,
        |a| vec![{ let _h365 = a.ty_u32(); let _h366 = a.ty_u32(); a.ty_fun(_h365, _h366) }],
        mk_in_lin_z32_rhs,
    )?;

    let in_quad_z32_def = admit_or_reuse_def_const(
        core,
        C_IN_QUAD_Z32,
        0,
        register_decider_sigs,
        mk_in_quad_z32_rhs,
    )?;
    let in_quad_z32_unfold = admit_or_reuse_unfold_eq(
        core,
        C_IN_QUAD_Z32,
        in_quad_z32_def,
        |a| vec![{ let _h363 = a.ty_u32(); let _h364 = a.ty_u32(); a.ty_fun(_h363, _h364) }],
        mk_in_quad_z32_rhs,
    )?;

    let agrees_012_z32_def = admit_or_reuse_def_const(
        core,
        C_AGREES_012_Z32,
        0,
        register_decider_sigs,
        mk_agrees_012_z32_rhs,
    )?;
    let agrees_012_z32_unfold = admit_or_reuse_unfold_eq(
        core,
        C_AGREES_012_Z32,
        agrees_012_z32_def,
        |a| {
            let ft = { let _h361 = a.ty_u32(); let _h362 = a.ty_u32(); a.ty_fun(_h361, _h362) };
            vec![ft, ft]
        },
        mk_agrees_012_z32_rhs,
    )?;

    // 6a. `quad_interp_z32`:
    // `∀ c0 c1 c2 x. IN_Z32 c0 ==> IN_Z32 c1 ==> IN_Z32 c2 ==> IN_Z32 x ==>
    //    QUAD_EVAL_Z32 c0 c1 c2 x =
    //      QUAD_INTERP_Z32 (QUAD_EVAL_Z32 c0 c1 c2 0) (QUAD_EVAL_Z32 c0 c1 c2 1) (QUAD_EVAL_Z32 c0 c1 c2 2) x`
    let quad_interp_z32 = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let vc0 = a.mk_fvar(0, u);
        let vc1 = a.mk_fvar(1, u);
        let vc2 = a.mk_fvar(2, u);
        let vx = a.mk_fvar(3, u);
        let in0 = mk_c1(&mut a, C_IN_Z32, vc0);
        let in1 = mk_c1(&mut a, C_IN_Z32, vc1);
        let in2 = mk_c1(&mut a, C_IN_Z32, vc2);
        let inx = mk_c1(&mut a, C_IN_Z32, vx);
        let l0 = a.intern_term(TermKind::U32Lit(0));
        let l1 = a.intern_term(TermKind::U32Lit(1));
        let l2 = a.intern_term(TermKind::U32Lit(2));
        let l3 = a.intern_term(TermKind::U32Lit(3));
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_sub = a.mk_const0(C_Z32_SUB);
        let c_mul = a.mk_const0(C_Z32_MUL);
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let qi = a.mk_const0(C_QUAD_INTERP_Z32);

        let qe_unf_c = {
            let (a0, a1, a2, ax) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
            let l = mk_app_many(&mut a, qe, &[a0, a1, a2, ax]);
            let r = { let _h1044 = { let _h360 = mk_c2(&mut a, C_Z32_MUL, a1, ax); mk_c2(&mut a, C_Z32_ADD, a0, _h360) }; let _h1045 = { let _h359 = mk_c2(&mut a, C_Z32_MUL, ax, ax); mk_c2(&mut a, C_Z32_MUL, a2, _h359) }; mk_c2(&mut a, C_Z32_ADD, _h1044, _h1045) };
            a.mk_eq_typed(u, l, r)
        };
        let qi_unf_c = {
            let (a0, a1, a2, ax) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
            let l = mk_app_many(&mut a, qi, &[a0, a1, a2, ax]);
            let d1 = mk_c2(&mut a, C_Z32_SUB, a1, a0);
            let y21 = mk_c2(&mut a, C_Z32_SUB, a2, a1);
            let d2 = mk_c2(&mut a, C_Z32_SUB, y21, d1);
            let r = { let _h1042 = { let _h358 = mk_c2(&mut a, C_Z32_MUL, d1, ax); mk_c2(&mut a, C_Z32_ADD, a0, _h358) }; let _h1043 = { let _h357 = mk_c1(&mut a, C_Z32_TRI, ax); mk_c2(&mut a, C_Z32_MUL, d2, _h357) }; mk_c2(&mut a, C_Z32_ADD, _h1042, _h1043) };
            a.mk_eq_typed(u, l, r)
        };
        let packed_c = mk_in_z32_packed_concl(&mut a);
        let add_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_ADD, SymbolicAluOp::I32Add);
        let mul_c = mk_z32_binop_unfold_schema(&mut a, C_Z32_MUL, SymbolicAluOp::I32Mul);
        let suc_c = mk_suc_unf_c(&mut a);

        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1041 = { let _h356 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h356) }; a.mk_eq_typed(u, _h1041, x) }
        });
        let acomm_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h354 = mk_c2(a, C_Z32_ADD, x, y); let _h355 = mk_c2(a, C_Z32_ADD, y, x); a.mk_eq_typed(u, _h354, _h355) }
        });
        let aassoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1039 = { let _h353 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_ADD, _h353, z) }; let _h1040 = { let _h352 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_ADD, x, _h352) }; a.mk_eq_typed(u, _h1039, _h1040) }
        });
        let scancel_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1038 = { let _h351 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_SUB, _h351, y) }; a.mk_eq_typed(u, _h1038, x) }
        });
        let mzr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h350 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h350, z) }
        });
        let mor_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h1037 = { let _h349 = a.intern_term(TermKind::U32Lit(1)); mk_c2(a, C_Z32_MUL, x, _h349) }; a.mk_eq_typed(u, _h1037, x) }
        });
        let msr_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h1035 = { let _h348 = mk_c1(a, C_Z32_SUC, y); mk_c2(a, C_Z32_MUL, x, _h348) }; let _h1036 = { let _h347 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_ADD, _h347, x) }; a.mk_eq_typed(u, _h1035, _h1036) }
        });
        let mcomm_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h345 = mk_c2(a, C_Z32_MUL, x, y); let _h346 = mk_c2(a, C_Z32_MUL, y, x); a.mk_eq_typed(u, _h345, _h346) }
        });
        let distl_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1033 = { let _h344 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_MUL, x, _h344) }; let _h1034 = { let _h342 = mk_c2(a, C_Z32_MUL, x, y); let _h343 = mk_c2(a, C_Z32_MUL, x, z); mk_c2(a, C_Z32_ADD, _h342, _h343) }; a.mk_eq_typed(u, _h1033, _h1034) }
        });
        let distr_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1031 = { let _h341 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_MUL, _h341, z) }; let _h1032 = { let _h339 = mk_c2(a, C_Z32_MUL, x, z); let _h340 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_ADD, _h339, _h340) }; a.mk_eq_typed(u, _h1031, _h1032) }
        });
        let massoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h1029 = { let _h338 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_MUL, _h338, z) }; let _h1030 = { let _h337 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_MUL, x, _h337) }; a.mk_eq_typed(u, _h1029, _h1030) }
        });
        let tri_dbl_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let two = a.intern_term(TermKind::U32Lit(2));
            { let _h1295 = { let _h1028 = { let _h336 = mk_c1(a, C_Z32_TRI, x); mk_c2(a, C_Z32_MUL, two, _h336) }; mk_c2(a, C_Z32_ADD, _h1028, x) }; let _h1296 = mk_c2(a, C_Z32_MUL, x, x); a.mk_eq_typed(u, _h1295, _h1296) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h335 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h335) });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h334 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h334) });
        let tri_in_c = mk_z32_forall1(&mut a, |a, x| { let _h333 = mk_c1(a, C_Z32_TRI, x); mk_c1(a, C_IN_Z32, _h333) });

        let mut tp = TheoryProof::new(&mut a);
        let r_qe = tp.ref_thm_concl(quad_eval_z32_unfold, qe_unf_c);
        let r_qi = tp.ref_thm_concl(quad_interp_z32_unfold, qi_unf_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
        let r_add = tp.ref_thm_concl(z32_add_unfold, add_c);
        let r_mul = tp.ref_thm_concl(z32_mul_unfold, mul_c);
        let r_suc = tp.ref_thm_concl(z32_suc_unfold, suc_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_acomm = tp.ref_thm_concl(z32_add_comm, acomm_c);
        let r_aassoc = tp.ref_thm_concl(z32_add_assoc, aassoc_c);
        let r_scancel = tp.ref_thm_concl(z32_sub_cancel_add, scancel_c);
        let r_mzr = tp.ref_thm_concl(z32_mul_zero_r, mzr_c);
        let r_mor = tp.ref_thm_concl(z32_mul_one_r, mor_c);
        let r_msr = tp.ref_thm_concl(z32_mul_suc_r, msr_c);
        let r_mcomm = tp.ref_thm_concl(z32_mul_comm, mcomm_c);
        let r_dl = tp.ref_thm_concl(z32_mul_distrib_l, distl_c);
        let r_dr = tp.ref_thm_concl(z32_mul_distrib_r, distr_c);
        let r_ma = tp.ref_thm_concl(z32_mul_assoc, massoc_c);
        let r_tridbl = tp.ref_thm_concl(z32_tri_double, tri_dbl_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);
        let r_tin = tp.ref_thm_concl(z32_tri_in, tri_in_c);

        let a_in0 = tp.assume(in0);
        let a_in1 = tp.assume(in1);
        let a_in2 = tp.assume(in2);
        let a_inx = tp.assume(inx);
        let in_l1 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 1);
        let in_l2 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 2);
        let in_l3 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 3);

        // 1. `y0 = QUAD_EVAL c0 c1 c2 0 = c0`
        let qe0 = tp.inst_term(r_qe, vec![(0, u, vc0), (1, u, vc1), (2, u, vc2), (3, u, l0)]);
        let eq_00 = eval_z32_binop_lit(&mut tp, r_mul, SymbolicAluOp::I32Mul, 0, 0);
        let eq_c1_0 = inst1(&mut tp, r_mzr, vc1, a_in1);
        let eq_c2_00 = { let _h1026 = { let _h332 = tp.refl(vc2); tp.app2_eq(c_mul, _h332, eq_00) }; let _h1027 = inst1(&mut tp, r_mzr, vc2, a_in2); tp.trans(_h1026, _h1027) };
        let y0_eq_c0 = { let _h1345 = { let _h1294 = { let _h1024 = { let _h331 = tp.refl(vc0); tp.app2_eq(c_add, _h331, eq_c1_0) }; let _h1025 = inst1(&mut tp, r_azr, vc0, a_in0); tp.trans(_h1024, _h1025) }; tp.app2_eq(c_add, _h1294, eq_c2_00) }; let _h1346 = inst1(&mut tp, r_azr, vc0, a_in0); tp.trans_chain(&[qe0, _h1345, _h1346]) };

        // 2. `y1 = QUAD_EVAL c0 c1 c2 1 = (c0 + c1) + c2`
        let qe1 = tp.inst_term(r_qe, vec![(0, u, vc0), (1, u, vc1), (2, u, vc2), (3, u, l1)]);
        let eq_11 = eval_z32_binop_lit(&mut tp, r_mul, SymbolicAluOp::I32Mul, 1, 1);
        let eq_c1_1 = inst1(&mut tp, r_mor, vc1, a_in1);
        let eq_c2_11 = { let _h1022 = { let _h330 = tp.refl(vc2); tp.app2_eq(c_mul, _h330, eq_11) }; let _h1023 = inst1(&mut tp, r_mor, vc2, a_in2); tp.trans(_h1022, _h1023) };
        let y1_eq = { let _h1293 = { let _h1021 = { let _h329 = tp.refl(vc0); tp.app2_eq(c_add, _h329, eq_c1_1) }; tp.app2_eq(c_add, _h1021, eq_c2_11) }; tp.trans(qe1, _h1293) };

        // 3. `Δ1 = y1 - y0 = c1 + c2`
        let c1_c2 = mk_c2(tp.arena_mut(), C_Z32_ADD, vc1, vc2);
        let in_c1_c2 = inst2(&mut tp, r_ain, vc1, a_in1, vc2, a_in2);
        let y1_rearr = { let _h327 = inst3(&mut tp, r_aassoc, vc0, a_in0, vc1, a_in1, vc2, a_in2); let _h328 = inst2(&mut tp, r_acomm, vc0, a_in0, c1_c2, in_c1_c2); tp.trans_chain(&[y1_eq, _h327, _h328]) };
        let d1_eq = { let _h325 = tp.app2_eq(c_sub, y1_rearr, y0_eq_c0); let _h326 = inst2(&mut tp, r_scancel, c1_c2, in_c1_c2, vc0, a_in0); tp.trans(_h325, _h326) };

        // 4. `y2 = QUAD_EVAL c0 c1 c2 2 = (c0 + (c1 * 2)) + (c2 * 4)`
        let qe2 = tp.inst_term(r_qe, vec![(0, u, vc0), (1, u, vc1), (2, u, vc2), (3, u, l2)]);
        let eq_22 = eval_z32_binop_lit(&mut tp, r_mul, SymbolicAluOp::I32Mul, 2, 2);
        let y2_eq = { let _h1344 = { let _h1291 = { let _h1020 = { let _h324 = mk_c2(tp.arena_mut(), C_Z32_MUL, vc1, l2); mk_c2(tp.arena_mut(), C_Z32_ADD, vc0, _h324) }; tp.refl(_h1020) }; let _h1292 = { let _h323 = tp.refl(vc2); tp.app2_eq(c_mul, _h323, eq_22) }; tp.app2_eq(c_add, _h1291, _h1292) }; tp.trans(qe2, _h1344) };

        // Expand `c1 * 2 = c1 + c1`, `c2 * 4 = (c2 * 3) + c2`, `c2 * 3 = (c2 * 2) + c2`
        let suc1_eq_2 = eval_z32_suc_lit(&mut tp, r_suc, r_add, 1);
        let suc2_eq_3 = eval_z32_suc_lit(&mut tp, r_suc, r_add, 2);
        let suc3_eq_4 = eval_z32_suc_lit(&mut tp, r_suc, r_add, 3);
        let c1_mul_2 = { let _h1017 = { let _h321 = tp.refl(vc1); let _h322 = tp.sym(suc1_eq_2); tp.app2_eq(c_mul, _h321, _h322) }; let _h1018 = inst2(&mut tp, r_msr, vc1, a_in1, l1, in_l1); let _h1019 = { let _h319 = inst1(&mut tp, r_mor, vc1, a_in1); let _h320 = tp.refl(vc1); tp.app2_eq(c_add, _h319, _h320) }; tp.trans_chain(&[_h1017, _h1018, _h1019]) };
        let c2_mul_4 = { let _h1015 = { let _h317 = tp.refl(vc2); let _h318 = tp.sym(suc3_eq_4); tp.app2_eq(c_mul, _h317, _h318) }; let _h1016 = inst2(&mut tp, r_msr, vc2, a_in2, l3, in_l3); tp.trans(_h1015, _h1016) };
        let c2_mul_3 = { let _h1013 = { let _h315 = tp.refl(vc2); let _h316 = tp.sym(suc2_eq_3); tp.app2_eq(c_mul, _h315, _h316) }; let _h1014 = inst2(&mut tp, r_msr, vc2, a_in2, l2, in_l2); tp.trans(_h1013, _h1014) };

        // Helper: 4-way addition interchange `(A + B) + (C + D) = (A + C) + (B + D)`
        let add_interchange = |tp: &mut TheoryProof<'_>,
                               ta: TermId,
                               ina: Step,
                               tb: TermId,
                               inb: Step,
                               tc: TermId,
                               inc: Step,
                               td: TermId,
                               ind: Step| {
            let cd = mk_c2(tp.arena_mut(), C_Z32_ADD, tc, td);
            let in_cd = inst2(tp, r_ain, tc, inc, td, ind);
            let bd = mk_c2(tp.arena_mut(), C_Z32_ADD, tb, td);
            let in_bd = inst2(tp, r_ain, tb, inb, td, ind);
            let s1 = inst3(tp, r_aassoc, ta, ina, tb, inb, cd, in_cd);
            let s2a = { let _h314 = inst3(tp, r_aassoc, tb, inb, tc, inc, td, ind); tp.sym(_h314) };
            let s2b = { let _h312 = inst2(tp, r_acomm, tb, inb, tc, inc); let _h313 = tp.refl(td); tp.app2_eq(c_add, _h312, _h313) };
            let s2c = inst3(tp, r_aassoc, tc, inc, tb, inb, td, ind);
            let s2 = { let _h310 = tp.refl(ta); let _h311 = tp.trans_chain(&[s2a, s2b, s2c]); tp.app2_eq(c_add, _h310, _h311) };
            let s3 = { let _h309 = inst3(tp, r_aassoc, ta, ina, tc, inc, bd, in_bd); tp.sym(_h309) };
            tp.trans_chain(&[s1, s2, s3])
        };

        // Rearrange `y2 = (c0 + (c1 + c1)) + ((c2 * 3) + c2) = (c1 + (c2 * 3)) + ((c0 + c1) + c2)`
        let c0_c1 = mk_c2(tp.arena_mut(), C_Z32_ADD, vc0, vc1);
        let in_c0_c1 = inst2(&mut tp, r_ain, vc0, a_in0, vc1, a_in1);
        let c2_3 = mk_c2(tp.arena_mut(), C_Z32_MUL, vc2, l3);
        let in_c2_3 = inst2(&mut tp, r_min, vc2, a_in2, l3, in_l3);
        let c1_c23 = mk_c2(tp.arena_mut(), C_Z32_ADD, vc1, c2_3);
        let in_c1_c23 = inst2(&mut tp, r_ain, vc1, a_in1, c2_3, in_c2_3);
        let y1_sum = mk_c2(tp.arena_mut(), C_Z32_ADD, c0_c1, vc2);
        let in_y1_sum = inst2(&mut tp, r_ain, c0_c1, in_c0_c1, vc2, a_in2);

        let y2_rearr = { let _h1341 = { let _h1289 = { let _h1011 = { let _h308 = tp.refl(vc0); tp.app2_eq(c_add, _h308, c1_mul_2) }; let _h1012 = { let _h307 = inst3(&mut tp, r_aassoc, vc0, a_in0, vc1, a_in1, vc1, a_in1); tp.sym(_h307) }; tp.trans(_h1011, _h1012) }; let _h1290 = { let _h306 = inst2(&mut tp, r_acomm, c2_3, in_c2_3, vc2, a_in2); tp.trans(c2_mul_4, _h306) }; tp.app2_eq(c_add, _h1289, _h1290) }; let _h1342 = add_interchange(&mut tp, c0_c1, in_c0_c1, vc1, a_in1, vc2, a_in2, c2_3, in_c2_3); let _h1343 = inst2(&mut tp, r_acomm, y1_sum, in_y1_sum, c1_c23, in_c1_c23); tp.trans_chain(&[y2_eq, _h1341, _h1342, _h1343]) };

        // 5. `y2 - y1 = c1 + (c2 * 3) = (c2 * 2) + (c1 + c2)`
        let c2_2 = mk_c2(tp.arena_mut(), C_Z32_MUL, vc2, l2);
        let in_c2_2 = inst2(&mut tp, r_min, vc2, a_in2, l2, in_l2);
        let y2_sub_y1 = { let _h1004 = tp.app2_eq(c_sub, y2_rearr, y1_eq); let _h1005 = inst2(&mut tp, r_scancel, c1_c23, in_c1_c23, y1_sum, in_y1_sum); let _h1006 = { let _h305 = tp.refl(vc1); tp.app2_eq(c_add, _h305, c2_mul_3) }; let _h1007 = { let _h304 = inst3(&mut tp, r_aassoc, vc1, a_in1, c2_2, in_c2_2, vc2, a_in2); tp.sym(_h304) }; let _h1008 = { let _h302 = inst2(&mut tp, r_acomm, vc1, a_in1, c2_2, in_c2_2); let _h303 = tp.refl(vc2); tp.app2_eq(c_add, _h302, _h303) }; let _h1009 = inst3(&mut tp, r_aassoc, c2_2, in_c2_2, vc1, a_in1, vc2, a_in2); let _h1010 = inst2(&mut tp, r_acomm, c2_2, in_c2_2, c1_c2, in_c1_c2); tp.trans_chain(&[_h1004, _h1005, _h1006, _h1007, _h1008, _h1009, _h1010]) };
        // Wait: `inst2(r_acomm, c2_2, c1_c2)` gave `(c1 + c2) + (c2 * 2)`; we want `(c2 * 2) + (c1 + c2)` so cancel removes `c1 + c2`!
        let y2_sub_y1_right = { let _h301 = inst2(&mut tp, r_acomm, c1_c2, in_c1_c2, c2_2, in_c2_2); tp.trans(y2_sub_y1, _h301) };

        // 6. `Δ2 = (y2 - y1) - (y1 - y0) = c2 * 2`
        let d2_eq = { let _h299 = tp.app2_eq(c_sub, y2_sub_y1_right, d1_eq); let _h300 = inst2(&mut tp, r_scancel, c2_2, in_c2_2, c1_c2, in_c1_c2); tp.trans(_h299, _h300) };

        // 7. Substitute `y0 = c0`, `Δ1 = c1 + c2`, `Δ2 = c2 * 2` into `QUAD_INTERP y0 y1 y2 x`:
        let y0_tm = mk_app_many(tp.arena_mut(), qe, &[vc0, vc1, vc2, l0]);
        let y1_tm = mk_app_many(tp.arena_mut(), qe, &[vc0, vc1, vc2, l1]);
        let y2_tm = mk_app_many(tp.arena_mut(), qe, &[vc0, vc1, vc2, l2]);
        let qi_u = tp.inst_term(r_qi, vec![(0, u, y0_tm), (1, u, y1_tm), (2, u, y2_tm), (3, u, vx)]);
        let tx = mk_c1(tp.arena_mut(), C_Z32_TRI, vx);
        let in_tx = inst1(&mut tp, r_tin, vx, a_inx);

        let lin_part = { let _h1288 = { let _h1002 = { let _h298 = tp.refl(vx); tp.app2_eq(c_mul, d1_eq, _h298) }; let _h1003 = inst3(&mut tp, r_dr, vc1, a_in1, vc2, a_in2, vx, a_inx); tp.trans(_h1002, _h1003) }; tp.app2_eq(c_add, y0_eq_c0, _h1288) };
        let quad_part = { let _h1000 = { let _h297 = tp.refl(tx); tp.app2_eq(c_mul, d2_eq, _h297) }; let _h1001 = inst3(&mut tp, r_ma, vc2, a_in2, l2, in_l2, tx, in_tx); tp.trans(_h1000, _h1001) };

        let c1x = mk_c2(tp.arena_mut(), C_Z32_MUL, vc1, vx);
        let in_c1x = inst2(&mut tp, r_min, vc1, a_in1, vx, a_inx);
        let c2x = mk_c2(tp.arena_mut(), C_Z32_MUL, vc2, vx);
        let in_c2x = inst2(&mut tp, r_min, vc2, a_in2, vx, a_inx);
        let c0_c1x = mk_c2(tp.arena_mut(), C_Z32_ADD, vc0, c1x);
        let in_c0_c1x = inst2(&mut tp, r_ain, vc0, a_in0, c1x, in_c1x);
        let two_tx = mk_c2(tp.arena_mut(), C_Z32_MUL, l2, tx);
        let in_two_tx = inst2(&mut tp, r_min, l2, in_l2, tx, in_tx);
        let c2_2tx = mk_c2(tp.arena_mut(), C_Z32_MUL, vc2, two_tx);
        let in_c2_2tx = inst2(&mut tp, r_min, vc2, a_in2, two_tx, in_two_tx);

        // `(c0 + (c1*x + c2*x)) + c2*(2*T(x)) = (c0 + c1*x) + (c2*(2*T(x)) + c2*x) = (c0 + c1*x) + c2*(x*x)`
        let rhs_to_eval = { let _h1336 = tp.app2_eq(c_add, lin_part, quad_part); let _h1337 = { let _b0 = { let _b0 = inst3(&mut tp, r_aassoc, vc0, a_in0, c1x, in_c1x, c2x, in_c2x); tp.sym(_b0) }; let _b1 = tp.refl(c2_2tx); tp.app2_eq(c_add, _b0, _b1) }; let _h1338 = inst3(&mut tp, r_aassoc, c0_c1x, in_c0_c1x, c2x, in_c2x, c2_2tx, in_c2_2tx); let _h1339 = { let _h1286 = tp.refl(c0_c1x); let _h1287 = { let _h997 = inst2(&mut tp, r_acomm, c2x, in_c2x, c2_2tx, in_c2_2tx); let _h998 = { let _h296 = inst3(&mut tp, r_dl, vc2, a_in2, two_tx, in_two_tx, vx, a_inx); tp.sym(_h296) }; let _h999 = { let _h294 = tp.refl(vc2); let _h295 = inst1(&mut tp, r_tridbl, vx, a_inx); tp.app2_eq(c_mul, _h294, _h295) }; tp.trans_chain(&[_h997, _h998, _h999]) }; tp.app2_eq(c_add, _h1286, _h1287) }; let _h1340 = { let _h293 = tp.inst_term(r_qe, vec![(0, u, vc0), (1, u, vc1), (2, u, vc2), (3, u, vx)]); tp.sym(_h293) }; tp.trans_chain(&[qi_u, _h1336, _h1337, _h1338, _h1339, _h1340]) };

        let _ = r_mcomm;
        let eq = tp.sym(rhs_to_eval);
        let g3 = { let _h292 = tp.disch(&logic, inx, eq); tp.forall_intro(&logic, 3, u, _h292) };
        let g2 = { let _h291 = tp.disch(&logic, in2, g3); tp.forall_intro(&logic, 2, u, _h291) };
        let g1 = { let _h290 = tp.disch(&logic, in1, g2); tp.forall_intro(&logic, 1, u, _h290) };
        let goal = { let _h289 = tp.disch(&logic, in0, g1); tp.forall_intro(&logic, 0, u, _h289) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // Helper schemas for Fragment 2 predicates
    let mk_equiv_z32_unf_c = |a: &mut HolArena| {
        let b = a.ty_bool();
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let (vf, vg, vx) = (a.mk_fvar(0, ft), a.mk_fvar(1, ft), a.mk_fvar(2, u));
        let lhs = mk_c2(a, C_EQUIV_Z32, vf, vg);
        let rhs = { let _h1285 = { let _h995 = mk_c1(a, C_IN_Z32, vx); let _h996 = { let _h287 = a.mk_app(vf, vx); let _h288 = a.mk_app(vg, vx); a.mk_eq_typed(u, _h287, _h288) }; mk_c_imp(a, _h995, _h996) }; mk_c_forall(a, 2, u, _h1285) };
        a.mk_eq_typed(b, lhs, rhs)
    };
    let mk_in_lin_z32_unf_c = |a: &mut HolArena| {
        let b = a.ty_bool();
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let (vf, a0, a1, vx) = (
            a.mk_fvar(0, ft),
            a.mk_fvar(1, u),
            a.mk_fvar(2, u),
            a.mk_fvar(3, u),
        );
        let lhs = mk_c1(a, C_IN_LIN_Z32, vf);
        let all_x = { let _h1284 = { let _h993 = mk_c1(a, C_IN_Z32, vx); let _h994 = { let _b0 = a.mk_app(vf, vx); let _b1 = { let _h286 = mk_c2(a, C_Z32_MUL, a1, vx); mk_c2(a, C_Z32_ADD, a0, _h286) }; a.mk_eq_typed(u, _b0, _b1) }; mk_c_imp(a, _h993, _h994) }; mk_c_forall(a, 3, u, _h1284) };
        let body = { let _h991 = mk_c1(a, C_IN_Z32, a0); let _h992 = { let _h285 = mk_c1(a, C_IN_Z32, a1); mk_c_and(a, _h285, all_x) }; mk_c_and(a, _h991, _h992) };
        let rhs = { let _h284 = mk_c_exists(a, 2, u, body); mk_c_exists(a, 1, u, _h284) };
        a.mk_eq_typed(b, lhs, rhs)
    };
    let mk_in_quad_z32_unf_c = |a: &mut HolArena| {
        let b = a.ty_bool();
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let (vf, c0, c1, c2, vx) = (
            a.mk_fvar(0, ft),
            a.mk_fvar(1, u),
            a.mk_fvar(2, u),
            a.mk_fvar(3, u),
            a.mk_fvar(4, u),
        );
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let lhs = mk_c1(a, C_IN_QUAD_Z32, vf);
        let all_x = { let _h1283 = { let _h989 = mk_c1(a, C_IN_Z32, vx); let _h990 = { let _h282 = a.mk_app(vf, vx); let _h283 = mk_app_many(a, qe, &[c0, c1, c2, vx]); a.mk_eq_typed(u, _h282, _h283) }; mk_c_imp(a, _h989, _h990) }; mk_c_forall(a, 4, u, _h1283) };
        let body = { let _h1281 = mk_c1(a, C_IN_Z32, c0); let _h1282 = { let _h987 = mk_c1(a, C_IN_Z32, c1); let _h988 = { let _h281 = mk_c1(a, C_IN_Z32, c2); mk_c_and(a, _h281, all_x) }; mk_c_and(a, _h987, _h988) }; mk_c_and(a, _h1281, _h1282) };
        let rhs = { let _h986 = { let _h280 = mk_c_exists(a, 3, u, body); mk_c_exists(a, 2, u, _h280) }; mk_c_exists(a, 1, u, _h986) };
        a.mk_eq_typed(b, lhs, rhs)
    };
    let mk_agrees_012_unf_c = |a: &mut HolArena| {
        let b = a.ty_bool();
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let (vf, vg) = (a.mk_fvar(0, ft), a.mk_fvar(1, ft));
        let lhs = mk_c2(a, C_AGREES_012_Z32, vf, vg);
        let eqs: Vec<TermId> = QUAD_Z32_PROBES
            .iter()
            .map(|&p| {
                let lit = a.intern_term(TermKind::U32Lit(p));
                { let _h278 = a.mk_app(vf, lit); let _h279 = a.mk_app(vg, lit); a.mk_eq_typed(u, _h278, _h279) }
            })
            .collect();
        { let _h277 = mk_conj_right(a, &eqs); a.mk_eq_typed(b, lhs, _h277) }
    };
    let mk_quad_interp_schema = |a: &mut HolArena| {
        let u = a.ty_u32();
        let (c0, c1, c2, vx) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let qi = a.mk_const0(C_QUAD_INTERP_Z32);
        let l0 = a.intern_term(TermKind::U32Lit(0));
        let l1 = a.intern_term(TermKind::U32Lit(1));
        let l2 = a.intern_term(TermKind::U32Lit(2));
        let y0 = mk_app_many(a, qe, &[c0, c1, c2, l0]);
        let y1 = mk_app_many(a, qe, &[c0, c1, c2, l1]);
        let y2 = mk_app_many(a, qe, &[c0, c1, c2, l2]);
        let eq = { let _h275 = mk_app_many(a, qe, &[c0, c1, c2, vx]); let _h276 = mk_app_many(a, qi, &[y0, y1, y2, vx]); a.mk_eq_typed(u, _h275, _h276) };
        let g3 = { let _h985 = { let _h274 = mk_c1(a, C_IN_Z32, vx); mk_c_imp(a, _h274, eq) }; mk_c_forall(a, 3, u, _h985) };
        let g2 = { let _h984 = { let _h273 = mk_c1(a, C_IN_Z32, c2); mk_c_imp(a, _h273, g3) }; mk_c_forall(a, 2, u, _h984) };
        let g1 = { let _h983 = { let _h272 = mk_c1(a, C_IN_Z32, c1); mk_c_imp(a, _h272, g2) }; mk_c_forall(a, 1, u, _h983) };
        { let _b0 = { let _h271 = mk_c1(a, C_IN_Z32, c0); mk_c_imp(a, _h271, g1) }; mk_c_forall(a, 0, u, _b0) }
    };

    // 6b. `quad_poly_mod32_canon_sound`:
    // `⊢ ∀ p. IN_QUAD_Z32 p ==> EQUIV_Z32 p (\x. QUAD_INTERP_Z32 (p 0) (p 1) (p 2) x)`
    let quad_poly_mod32_canon_sound = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let vp = a.mk_fvar(0, ft);
        let c0 = a.mk_fvar(1, u);
        let c1 = a.mk_fvar(2, u);
        let c2 = a.mk_fvar(3, u);
        let vx = a.mk_fvar(4, u);
        let l0 = a.intern_term(TermKind::U32Lit(0));
        let l1 = a.intern_term(TermKind::U32Lit(1));
        let l2 = a.intern_term(TermKind::U32Lit(2));
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let qi = a.mk_const0(C_QUAD_INTERP_Z32);
        let p0 = a.mk_app(vp, l0);
        let p1 = a.mk_app(vp, l1);
        let p2 = a.mk_app(vp, l2);
        let interp_lam = { let _h270 = mk_app_many(&mut a, qi, &[p0, p1, p2, vx]); mk_lam(&mut a, 4, u, _h270) };
        let h_in_p = mk_c1(&mut a, C_IN_QUAD_Z32, vp);

        let in_q_c = mk_in_quad_z32_unf_c(&mut a);
        let eq_u_c = mk_equiv_z32_unf_c(&mut a);
        let interp_c = mk_quad_interp_schema(&mut a);
        let packed_c = mk_in_z32_packed_concl(&mut a);

        let body_c2 = {
            let all_x = { let _h982 = { let _b0 = mk_c1(&mut a, C_IN_Z32, vx); let _b1 = { let _h268 = a.mk_app(vp, vx); let _h269 = mk_app_many(&mut a, qe, &[c0, c1, c2, vx]); a.mk_eq_typed(u, _h268, _h269) }; mk_c_imp(
                    &mut a, _b0, _b1) }; mk_c_forall(&mut a, 4, u, _h982) };
            { let _h1279 = mk_c1(&mut a, C_IN_Z32, c0); let _h1280 = { let _h980 = mk_c1(&mut a, C_IN_Z32, c1); let _h981 = { let _h267 = mk_c1(&mut a, C_IN_Z32, c2); mk_c_and(&mut a, _h267, all_x) }; mk_c_and(&mut a, _h980, _h981) }; mk_c_and(&mut a, _h1279, _h1280) }
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_in_p = tp.assume(h_in_p);
        let r_inq = tp.ref_thm_concl(in_quad_z32_unfold, in_q_c);
        let r_equ = tp.ref_thm_concl(equiv_z32_unfold, eq_u_c);
        let r_interp = tp.ref_thm_concl(quad_interp_z32, interp_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);

        let ex0 = { let _h266 = tp.inst_term(r_inq, vec![(0, ft, vp)]); tp.eq_mp(_h266, a_in_p) };
        let a_body = tp.assume(body_c2);
        let th_in0 = tp.conj_l(&logic, a_body);
        let r1 = tp.conj_r(&logic, a_body);
        let th_in1 = tp.conj_l(&logic, r1);
        let r2 = tp.conj_r(&logic, r1);
        let th_in2 = tp.conj_l(&logic, r2);
        let th_all = tp.conj_r(&logic, r2);

        let in_l0 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 0);
        let in_l1 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 1);
        let in_l2 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 2);

        let eq_p0 = { let _h265 = inst1(&mut tp, th_all, l0, in_l0); tp.sym(_h265) };
        let eq_p1 = { let _h264 = inst1(&mut tp, th_all, l1, in_l1); tp.sym(_h264) };
        let eq_p2 = { let _h263 = inst1(&mut tp, th_all, l2, in_l2); tp.sym(_h263) };

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let px_eq_qe = inst1(&mut tp, th_all, vx, a_inx);
        let s1 = { let _h262 = tp.forall_elim(&logic, r_interp, c0); tp.mp(&logic, _h262, th_in0) };
        let s2 = { let _h261 = tp.forall_elim(&logic, s1, c1); tp.mp(&logic, _h261, th_in1) };
        let s3 = { let _h260 = tp.forall_elim(&logic, s2, c2); tp.mp(&logic, _h260, th_in2) };
        let qe_eq_qi = { let _h259 = tp.forall_elim(&logic, s3, vx); tp.mp(&logic, _h259, a_inx) };
        let qi_rew = { let _h258 = tp.refl(vx); tp.app_many_eq(qi, &[eq_p0, eq_p1, eq_p2, _h258]) };
        let b_lam = tp.beta(interp_lam, vx);
        let px_eq = { let _h257 = tp.sym(b_lam); tp.trans_chain(&[px_eq_qe, qe_eq_qi, qi_rew, _h257]) };
        let all_x = { let _h256 = tp.disch(&logic, in_x, px_eq); tp.forall_intro(&logic, 4, u, _h256) };
        let eq_goal = { let _h255 = tp.inst_term(r_equ, vec![(0, ft, vp), (1, ft, interp_lam)]); tp.eq_mp_rev(_h255, all_x) };

        let ex2_tm = mk_c_exists(tp.arena_mut(), 3, u, body_c2);
        let ex1_tm = mk_c_exists(tp.arena_mut(), 2, u, ex2_tm);
        let d2 = { let _h254 = tp.assume(ex2_tm); tp.exists_elim(&logic, _h254, 3, u, eq_goal) };
        let d1 = { let _h253 = tp.assume(ex1_tm); tp.exists_elim(&logic, _h253, 2, u, d2) };
        let d0 = tp.exists_elim(&logic, ex0, 1, u, d1);

        let goal = { let _b0 = tp.disch(&logic, h_in_p, d0); tp.forall_intro(&logic, 0, ft, _b0) };
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6c. Artifact 2 Soundness Theorem (Fragment 2): `quad_poly_mod32_sound`
    // `⊢ ∀ p q. (IN_QUAD_Z32 p ∧ (IN_QUAD_Z32 q ∧ AGREES_012_Z32 p q)) ==> EQUIV_Z32 p q`
    let quad_poly_mod32_sound = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let vp = a.mk_fvar(0, ft);
        let vq = a.mk_fvar(1, ft);
        let vx = a.mk_fvar(2, u);
        let l0 = a.intern_term(TermKind::U32Lit(0));
        let l1 = a.intern_term(TermKind::U32Lit(1));
        let l2 = a.intern_term(TermKind::U32Lit(2));
        let qi = a.mk_const0(C_QUAD_INTERP_Z32);

        let h_in_p = mk_c1(&mut a, C_IN_QUAD_Z32, vp);
        let h_in_q = mk_c1(&mut a, C_IN_QUAD_Z32, vq);
        let h_ag = mk_c2(&mut a, C_AGREES_012_Z32, vp, vq);
        let hyp = { let _h252 = mk_c_and(&mut a, h_in_q, h_ag); mk_c_and(&mut a, h_in_p, _h252) };

        let canon_c = {
            let vf = a.mk_fvar(0, ft);
            let vy = a.mk_fvar(4, u);
            let ilam = { let _h979 = { let _h249 = a.mk_app(vf, l0); let _h250 = a.mk_app(vf, l1); let _h251 = a.mk_app(vf, l2); mk_app_many(&mut a, qi, &[_h249, _h250, _h251, vy]) }; mk_lam(&mut a, 4, u, _h979) };
            { let _h978 = { let _h247 = mk_c1(&mut a, C_IN_QUAD_Z32, vf); let _h248 = mk_c2(&mut a, C_EQUIV_Z32, vf, ilam); mk_c_imp(&mut a, _h247, _h248) }; mk_c_forall(&mut a, 0, ft, _h978) }
        };
        let eq_u_c = mk_equiv_z32_unf_c(&mut a);
        let ag_u_c = mk_agrees_012_unf_c(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyp = tp.assume(hyp);
        let th_p = tp.conj_l(&logic, a_hyp);
        let rest = tp.conj_r(&logic, a_hyp);
        let th_q = tp.conj_l(&logic, rest);
        let th_ag = tp.conj_r(&logic, rest);

        let r_canon = tp.ref_thm_concl(quad_poly_mod32_canon_sound, canon_c);
        let r_equ = tp.ref_thm_concl(equiv_z32_unfold, eq_u_c);
        let r_agu = tp.ref_thm_concl(agrees_012_z32_unfold, ag_u_c);

        let ag_all = { let _h246 = tp.inst_term(r_agu, vec![(0, ft, vp), (1, ft, vq)]); tp.eq_mp(_h246, th_ag) };
        let eq_0 = tp.conj_l(&logic, ag_all);
        let ag_12 = tp.conj_r(&logic, ag_all);
        let eq_1 = tp.conj_l(&logic, ag_12);
        let eq_2 = tp.conj_r(&logic, ag_12);

        let p_canon = { let _h245 = tp.forall_elim(&logic, r_canon, vp); tp.mp(&logic, _h245, th_p) };
        let q_canon = { let _h244 = tp.forall_elim(&logic, r_canon, vq); tp.mp(&logic, _h244, th_q) };
        let p_ilam = {
            let p0 = tp.arena_mut().mk_app(vp, l0);
            let p1 = tp.arena_mut().mk_app(vp, l1);
            let p2 = tp.arena_mut().mk_app(vp, l2);
            let body = mk_app_many(tp.arena_mut(), qi, &[p0, p1, p2, vx]);
            mk_lam(tp.arena_mut(), 2, u, body)
        };
        let q_ilam = { let _h977 = { let _h241 = tp.arena_mut().mk_app(vq, l0); let _h242 = tp.arena_mut().mk_app(vq, l1); let _h243 = tp.arena_mut().mk_app(vq, l2); mk_app_many(tp.arena_mut(), qi, &[_h241, _h242, _h243, vx]) }; mk_lam(tp.arena_mut(), 2, u, _h977) };
        let p_all = { let _h240 = tp.inst_term(r_equ, vec![(0, ft, vp), (1, ft, p_ilam)]); tp.eq_mp(_h240, p_canon) };
        let q_all = { let _h239 = tp.inst_term(r_equ, vec![(0, ft, vq), (1, ft, q_ilam)]); tp.eq_mp(_h239, q_canon) };

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let px_eq = { let _h237 = inst1(&mut tp, p_all, vx, a_inx); let _h238 = tp.beta(p_ilam, vx); tp.trans(_h237, _h238) };
        let qx_eq = { let _h235 = inst1(&mut tp, q_all, vx, a_inx); let _h236 = tp.beta(q_ilam, vx); tp.trans(_h235, _h236) };
        let mid_eq = { let _h234 = tp.refl(vx); tp.app_many_eq(qi, &[eq_0, eq_1, eq_2, _h234]) };
        let pq_x = { let _h233 = tp.sym(qx_eq); tp.trans_chain(&[px_eq, mid_eq, _h233]) };
        let all_x = { let _h232 = tp.disch(&logic, in_x, pq_x); tp.forall_intro(&logic, 2, u, _h232) };
        let eq_pq = { let _h231 = tp.inst_term(r_equ, vec![(0, ft, vp), (1, ft, vq)]); tp.eq_mp_rev(_h231, all_x) };
        let imp = tp.disch(&logic, hyp, eq_pq);
        let goal = tp.forall_intro_many(&logic, &[(0, ft), (1, ft)], imp);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // ---- 7. Compositional Closure Lemmas for `IN_LIN_Z32` & `IN_QUAD_Z32` ----
    let intro_in_lin = |tp: &mut TheoryProof<'_>,
                        r_in_l: Step,
                        f_tm: TermId,
                        a0_w: TermId,
                        in_a0: Step,
                        a1_w: TermId,
                        in_a1: Step,
                        all_x: Step| {
        let u = tp.arena().ty_u32();
        let ft = tp.arena_mut().ty_fun(u, u);
        let vx = tp.arena_mut().mk_fvar(80, u);
        let va0 = tp.arena_mut().mk_fvar(81, u);
        let va1 = tp.arena_mut().mk_fvar(82, u);
        let conj_step = { let _h230 = tp.conj(&logic, in_a1, all_x); tp.conj(&logic, in_a0, _h230) };
        let pred_a1 = {
            let ax = {
                let inx = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
                let fx = tp.arena_mut().mk_app(f_tm, vx);
                let a1x = mk_c2(tp.arena_mut(), C_Z32_MUL, va1, vx);
                let rhs = mk_c2(tp.arena_mut(), C_Z32_ADD, a0_w, a1x);
                let eq = tp.arena_mut().mk_eq_typed(u, fx, rhs);
                let imp = mk_c_imp(tp.arena_mut(), inx, eq);
                mk_c_forall(tp.arena_mut(), 80, u, imp)
            };
            let bd = { let _h975 = mk_c1(tp.arena_mut(), C_IN_Z32, a0_w); let _h976 = { let _h228 = mk_c1(tp.arena_mut(), C_IN_Z32, va1); mk_c_and(tp.arena_mut(), _h228, ax) }; mk_c_and(tp.arena_mut(), _h975, _h976) };
            mk_lam(tp.arena_mut(), 82, u, bd)
        };
        let ex1 = tp.exists_intro(&logic, u, pred_a1, a1_w, conj_step);
        let pred_a0 = {
            let ax = { let _h1335 = { let _h1277 = mk_c1(tp.arena_mut(), C_IN_Z32, vx); let _h1278 = { let _h973 = tp.arena_mut().mk_app(f_tm, vx); let _h974 = { let _h227 = mk_c2(tp.arena_mut(), C_Z32_MUL, va1, vx); mk_c2(tp.arena_mut(), C_Z32_ADD, va0, _h227) }; tp.arena_mut().mk_eq_typed(u, _h973, _h974) }; mk_c_imp(tp.arena_mut(), _h1277, _h1278) }; mk_c_forall(tp.arena_mut(), 80, u, _h1335) };
            let bd = { let _h971 = mk_c1(tp.arena_mut(), C_IN_Z32, va0); let _h972 = { let _h226 = mk_c1(tp.arena_mut(), C_IN_Z32, va1); mk_c_and(tp.arena_mut(), _h226, ax) }; mk_c_and(tp.arena_mut(), _h971, _h972) };
            { let _h225 = mk_c_exists(tp.arena_mut(), 82, u, bd); mk_lam(tp.arena_mut(), 81, u, _h225) }
        };
        let ex0 = tp.exists_intro(&logic, u, pred_a0, a0_w, ex1);
        { let _b0 = tp.inst_term(r_in_l, vec![(0, ft, f_tm)]); tp.eq_mp_rev(_b0, ex0) }
    };

    #[allow(clippy::too_many_arguments)]
    let intro_in_quad = |tp: &mut TheoryProof<'_>,
                         r_in_q: Step,
                         f_tm: TermId,
                         c0_w: TermId,
                         in_c0: Step,
                         c1_w: TermId,
                         in_c1: Step,
                         c2_w: TermId,
                         in_c2: Step,
                         all_x: Step| {
        let u = tp.arena().ty_u32();
        let ft = tp.arena_mut().ty_fun(u, u);
        let qe = tp.arena_mut().mk_const0(C_QUAD_EVAL_Z32);
        let vx = tp.arena_mut().mk_fvar(83, u);
        let vc0 = tp.arena_mut().mk_fvar(84, u);
        let vc1 = tp.arena_mut().mk_fvar(85, u);
        let vc2 = tp.arena_mut().mk_fvar(86, u);
        let conj_step = { let _h970 = { let _h224 = tp.conj(&logic, in_c2, all_x); tp.conj(&logic, in_c1, _h224) }; tp.conj(&logic, in_c0, _h970) };
        let mk_bd = |a: &mut HolArena, t0: TermId, t1: TermId, t2: TermId| {
            let ax = { let _h1276 = { let _h968 = mk_c1(a, C_IN_Z32, vx); let _h969 = { let _h222 = a.mk_app(f_tm, vx); let _h223 = mk_app_many(a, qe, &[t0, t1, t2, vx]); a.mk_eq_typed(u, _h222, _h223) }; mk_c_imp(a, _h968, _h969) }; mk_c_forall(a, 83, u, _h1276) };
            { let _h1274 = mk_c1(a, C_IN_Z32, t0); let _h1275 = { let _h966 = mk_c1(a, C_IN_Z32, t1); let _h967 = { let _h221 = mk_c1(a, C_IN_Z32, t2); mk_c_and(a, _h221, ax) }; mk_c_and(a, _h966, _h967) }; mk_c_and(a, _h1274, _h1275) }
        };
        let p2 = {
            let bd = mk_bd(tp.arena_mut(), c0_w, c1_w, vc2);
            mk_lam(tp.arena_mut(), 86, u, bd)
        };
        let ex2 = tp.exists_intro(&logic, u, p2, c2_w, conj_step);
        let p1 = {
            let bd = mk_bd(tp.arena_mut(), c0_w, vc1, vc2);
            { let _h220 = mk_c_exists(tp.arena_mut(), 86, u, bd); mk_lam(tp.arena_mut(), 85, u, _h220) }
        };
        let ex1 = tp.exists_intro(&logic, u, p1, c1_w, ex2);
        let p0 = {
            let bd = mk_bd(tp.arena_mut(), vc0, vc1, vc2);
            { let _h965 = { let _h219 = mk_c_exists(tp.arena_mut(), 86, u, bd); mk_c_exists(tp.arena_mut(), 85, u, _h219) }; mk_lam(tp.arena_mut(), 84, u, _h965) }
        };
        let ex0 = tp.exists_intro(&logic, u, p0, c0_w, ex1);
        { let _h218 = tp.inst_term(r_in_q, vec![(0, ft, f_tm)]); tp.eq_mp_rev(_h218, ex0) }
    };

    // 7a. `lin_z32_const`: `⊢ IN_Z32 v0 ==> IN_LIN_Z32 (\x. v0)`
    let lin_z32_const = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let vc = a.mk_fvar(0, u);
        let vx = a.mk_fvar(1, u);
        let c_lam = mk_lam(&mut a, 1, u, vc);
        let in_c = mk_c1(&mut a, C_IN_Z32, vc);
        let z = a.intern_term(TermKind::U32Lit(0));
        let in_l_c = mk_in_lin_z32_unf_c(&mut a);
        let packed_c = mk_in_z32_packed_concl(&mut a);
        let mzl_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h217 = mk_c2(a, C_Z32_MUL, z, x); a.mk_eq_typed(u, _h217, z) }
        });
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h964 = { let _h216 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h216) }; a.mk_eq_typed(u, _h964, x) }
        });
        let c_add = a.mk_const0(C_Z32_ADD);

        let mut tp = TheoryProof::new(&mut a);
        let a_inc = tp.assume(in_c);
        let r_inl = tp.ref_thm_concl(in_lin_z32_unfold, in_l_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
        let r_mzl = tp.ref_thm_concl(z32_mul_zero_l, mzl_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let in_0 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 0);

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let rhs_eq_c = { let _h962 = { let _h214 = tp.refl(vc); let _h215 = inst1(&mut tp, r_mzl, vx, a_inx); tp.app2_eq(c_add, _h214, _h215) }; let _h963 = inst1(&mut tp, r_azr, vc, a_inc); tp.trans(_h962, _h963) };
        let eq = { let _h212 = tp.beta(c_lam, vx); let _h213 = tp.sym(rhs_eq_c); tp.trans(_h212, _h213) };
        let all_x = { let _h211 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 1, u, _h211) };
        let mem = intro_in_lin(&mut tp, r_inl, c_lam, vc, a_inc, z, in_0, all_x);
        let goal = tp.disch(&logic, in_c, mem);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 7b. `lin_z32_id`: `⊢ IN_LIN_Z32 (\x. x)`
    let lin_z32_id = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let id_lam = mk_lam(&mut a, 0, u, vx);
        let z = a.intern_term(TermKind::U32Lit(0));
        let one = a.intern_term(TermKind::U32Lit(1));
        let in_l_c = mk_in_lin_z32_unf_c(&mut a);
        let packed_c = mk_in_z32_packed_concl(&mut a);
        let mcomm_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h209 = mk_c2(a, C_Z32_MUL, x, y); let _h210 = mk_c2(a, C_Z32_MUL, y, x); a.mk_eq_typed(u, _h209, _h210) }
        });
        let mor_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h961 = { let _h208 = a.intern_term(TermKind::U32Lit(1)); mk_c2(a, C_Z32_MUL, x, _h208) }; a.mk_eq_typed(u, _h961, x) }
        });
        let azl_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _h960 = { let _h207 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, _h207, x) }; a.mk_eq_typed(u, _h960, x) }
        });
        let c_add = a.mk_const0(C_Z32_ADD);

        let mut tp = TheoryProof::new(&mut a);
        let r_inl = tp.ref_thm_concl(in_lin_z32_unfold, in_l_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
        let r_mc = tp.ref_thm_concl(z32_mul_comm, mcomm_c);
        let r_mor = tp.ref_thm_concl(z32_mul_one_r, mor_c);
        let r_azl = tp.ref_thm_concl(z32_add_zero_l, azl_c);
        let in_0 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 0);
        let in_1 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 1);

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let one_x = { let _h205 = inst2(&mut tp, r_mc, one, in_1, vx, a_inx); let _h206 = inst1(&mut tp, r_mor, vx, a_inx); tp.trans(_h205, _h206) };
        let rhs_eq_x = { let _b0 = { let _h204 = tp.refl(z); tp.app2_eq(c_add, _h204, one_x) }; let _b1 = inst1(&mut tp, r_azl, vx, a_inx); tp.trans(_b0, _b1) };
        let eq = { let _h202 = tp.beta(id_lam, vx); let _h203 = tp.sym(rhs_eq_x); tp.trans(_h202, _h203) };
        let all_x = { let _h201 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 0, u, _h201) };
        let goal = intro_in_lin(&mut tp, r_inl, id_lam, z, in_0, one, in_1, all_x);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // Helper: prove `lin_z32_add` and `lin_z32_sub` (parameterized by `is_sub`)
    let prove_lin_add_or_sub = |core: &mut Core, is_sub: bool| -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let u = a.ty_u32();
            let ft = a.ty_fun(u, u);
            let vf = a.mk_fvar(0, ft);
            let vg = a.mk_fvar(1, ft);
            let (a0, a1, b0, b1, vx) = (
                a.mk_fvar(2, u),
                a.mk_fvar(3, u),
                a.mk_fvar(4, u),
                a.mk_fvar(5, u),
                a.mk_fvar(6, u),
            );
            let op_cid = if is_sub { C_Z32_SUB } else { C_Z32_ADD };
            let out_lam = { let _h959 = { let _h199 = a.mk_app(vf, vx); let _h200 = a.mk_app(vg, vx); mk_c2(&mut a, op_cid, _h199, _h200) }; mk_lam(&mut a, 6, u, _h959) };
            let h_f = mk_c1(&mut a, C_IN_LIN_Z32, vf);
            let h_g = mk_c1(&mut a, C_IN_LIN_Z32, vg);

            let in_l_c = mk_in_lin_z32_unf_c(&mut a);
            let acomm_c = mk_z32_forall2(&mut a, |a, x, y| {
                let u = a.ty_u32();
                { let _h197 = mk_c2(a, C_Z32_ADD, x, y); let _h198 = mk_c2(a, C_Z32_ADD, y, x); a.mk_eq_typed(u, _h197, _h198) }
            });
            let aassoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
                let u = a.ty_u32();
                { let _h957 = { let _h196 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_ADD, _h196, z) }; let _h958 = { let _h195 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_ADD, x, _h195) }; a.mk_eq_typed(u, _h957, _h958) }
            });
            let distr_c = mk_z32_forall3(&mut a, |a, x, y, z| {
                let u = a.ty_u32();
                { let _h955 = { let _h194 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_MUL, _h194, z) }; let _h956 = { let _h192 = mk_c2(a, C_Z32_MUL, x, z); let _h193 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_ADD, _h192, _h193) }; a.mk_eq_typed(u, _h955, _h956) }
            });
            let sub_neg_c = mk_z32_forall2(&mut a, |a, x, y| {
                let u = a.ty_u32();
                { let _h953 = mk_c2(a, C_Z32_SUB, x, y); let _h954 = { let _h191 = mk_c1(a, C_Z32_NEG, y); mk_c2(a, C_Z32_ADD, x, _h191) }; a.mk_eq_typed(u, _h953, _h954) }
            });
            let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h190 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h190) });
            let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h189 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h189) });
            let neg_in_c = mk_z32_forall1(&mut a, |a, x| { let _h188 = mk_c1(a, C_Z32_NEG, x); mk_c1(a, C_IN_Z32, _h188) });
            let sub_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h187 = mk_c2(a, C_Z32_SUB, x, y); mk_c1(a, C_IN_Z32, _h187) });
            let packed_c = mk_in_z32_packed_concl(&mut a);
            let mcomm_c = mk_z32_forall2(&mut a, |a, x, y| {
                let u = a.ty_u32();
                { let _h185 = mk_c2(a, C_Z32_MUL, x, y); let _h186 = mk_c2(a, C_Z32_MUL, y, x); a.mk_eq_typed(u, _h185, _h186) }
            });
            let massoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
                let u = a.ty_u32();
                { let _h951 = { let _h184 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_MUL, _h184, z) }; let _h952 = { let _h183 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_MUL, x, _h183) }; a.mk_eq_typed(u, _h951, _h952) }
            });
            let distl_c = mk_z32_forall3(&mut a, |a, x, y, z| {
                let u = a.ty_u32();
                { let _h949 = { let _h182 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_MUL, x, _h182) }; let _h950 = { let _h180 = mk_c2(a, C_Z32_MUL, x, y); let _h181 = mk_c2(a, C_Z32_MUL, x, z); mk_c2(a, C_Z32_ADD, _h180, _h181) }; a.mk_eq_typed(u, _h949, _h950) }
            });
            let anr_c = mk_z32_forall1(&mut a, |a, x| {
                let u = a.ty_u32();
                { let _h947 = { let _h179 = mk_c1(a, C_Z32_NEG, x); mk_c2(a, C_Z32_ADD, x, _h179) }; let _h948 = a.intern_term(TermKind::U32Lit(0)); a.mk_eq_typed(u, _h947, _h948) }
            });
            let azr_c = mk_z32_forall1(&mut a, |a, x| {
                let u = a.ty_u32();
                { let _h946 = { let _h178 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h178) }; a.mk_eq_typed(u, _h946, x) }
            });
            let mzl_c = mk_z32_forall1(&mut a, |a, x| {
                let u = a.ty_u32();
                let z = a.intern_term(TermKind::U32Lit(0));
                { let _h177 = mk_c2(a, C_Z32_MUL, z, x); a.mk_eq_typed(u, _h177, z) }
            });
            let mzr_c = mk_z32_forall1(&mut a, |a, x| {
                let u = a.ty_u32();
                let z = a.intern_term(TermKind::U32Lit(0));
                { let _h176 = mk_c2(a, C_Z32_MUL, x, z); a.mk_eq_typed(u, _h176, z) }
            });
            let scancel_c = mk_z32_forall2(&mut a, |a, x, y| {
                let u = a.ty_u32();
                { let _h945 = { let _h175 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_SUB, _h175, y) }; a.mk_eq_typed(u, _h945, x) }
            });
            let azl_c = mk_z32_forall1(&mut a, |a, x| {
                let u = a.ty_u32();
                { let _h944 = { let _h174 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, _h174, x) }; a.mk_eq_typed(u, _h944, x) }
            });

            let mk_lin_body = |a: &mut HolArena, f: TermId, c0: TermId, c1: TermId| {
                let all_x = { let _h943 = { let _b0 = mk_c1(a, C_IN_Z32, vx); let _b1 = { let _b0 = a.mk_app(f, vx); let _b1 = { let _h173 = mk_c2(a, C_Z32_MUL, c1, vx); mk_c2(a, C_Z32_ADD, c0, _h173) }; a.mk_eq_typed(u, _b0, _b1) }; mk_c_imp(
                        a, _b0, _b1) }; mk_c_forall(a, 6, u, _h943) };
                { let _h941 = mk_c1(a, C_IN_Z32, c0); let _h942 = { let _h172 = mk_c1(a, C_IN_Z32, c1); mk_c_and(a, _h172, all_x) }; mk_c_and(a, _h941, _h942) }
            };
            let hf_body = mk_lin_body(&mut a, vf, a0, a1);
            let hg_body = mk_lin_body(&mut a, vg, b0, b1);
            let c_add = a.mk_const0(C_Z32_ADD);
            let c_sub = a.mk_const0(C_Z32_SUB);

            let mut tp = TheoryProof::new(&mut a);
            let a_hf = tp.assume(h_f);
            let a_hg = tp.assume(h_g);
            let r_inl = tp.ref_thm_concl(in_lin_z32_unfold, in_l_c);
            let r_acomm = tp.ref_thm_concl(z32_add_comm, acomm_c);
            let r_aassoc = tp.ref_thm_concl(z32_add_assoc, aassoc_c);
            let r_dr = tp.ref_thm_concl(z32_mul_distrib_r, distr_c);
            let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
            let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);

            let ex_f = { let _h171 = tp.inst_term(r_inl, vec![(0, ft, vf)]); tp.eq_mp(_h171, a_hf) };
            let ex_g = { let _h170 = tp.inst_term(r_inl, vec![(0, ft, vg)]); tp.eq_mp(_h170, a_hg) };
            let bf = tp.assume(hf_body);
            let th_ina0 = tp.conj_l(&logic, bf);
            let rf1 = tp.conj_r(&logic, bf);
            let th_ina1 = tp.conj_l(&logic, rf1);
            let f_all = tp.conj_r(&logic, rf1);

            let bg = tp.assume(hg_body);
            let th_inb0 = tp.conj_l(&logic, bg);
            let rg1 = tp.conj_r(&logic, bg);
            let th_inb1 = tp.conj_l(&logic, rg1);
            let g_all = tp.conj_r(&logic, rg1);

            // Interchange `(A + B) + (C + D) = (A + C) + (B + D)`
            let add_interchange = |tp: &mut TheoryProof<'_>,
                                   ta: TermId,
                                   ina: Step,
                                   tb: TermId,
                                   inb: Step,
                                   tc: TermId,
                                   inc: Step,
                                   td: TermId,
                                   ind: Step| {
                let cd = mk_c2(tp.arena_mut(), C_Z32_ADD, tc, td);
                let in_cd = inst2(tp, r_ain, tc, inc, td, ind);
                let bd = mk_c2(tp.arena_mut(), C_Z32_ADD, tb, td);
                let in_bd = inst2(tp, r_ain, tb, inb, td, ind);
                let s1 = inst3(tp, r_aassoc, ta, ina, tb, inb, cd, in_cd);
                let s2a = { let _h169 = inst3(tp, r_aassoc, tb, inb, tc, inc, td, ind); tp.sym(_h169) };
                let s2b = { let _h167 = inst2(tp, r_acomm, tb, inb, tc, inc); let _h168 = tp.refl(td); tp.app2_eq(c_add, _h167, _h168) };
                let s2c = inst3(tp, r_aassoc, tc, inc, tb, inb, td, ind);
                let s2 = { let _h165 = tp.refl(ta); let _h166 = tp.trans_chain(&[s2a, s2b, s2c]); tp.app2_eq(c_add, _h165, _h166) };
                let s3 = { let _h164 = inst3(tp, r_aassoc, ta, ina, tc, inc, bd, in_bd); tp.sym(_h164) };
                tp.trans_chain(&[s1, s2, s3])
            };

            let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
            let a_inx = tp.assume(in_x);
            let fx_eq = inst1(&mut tp, f_all, vx, a_inx);
            let gx_eq = inst1(&mut tp, g_all, vx, a_inx);
            let a1x = mk_c2(tp.arena_mut(), C_Z32_MUL, a1, vx);
            let in_a1x = inst2(&mut tp, r_min, a1, th_ina1, vx, a_inx);
            let b1x = mk_c2(tp.arena_mut(), C_Z32_MUL, b1, vx);
            let in_b1x = inst2(&mut tp, r_min, b1, th_inb1, vx, a_inx);

            let (w0, in_w0, w1, in_w1, eq) = if !is_sub {
                let w0 = mk_c2(tp.arena_mut(), C_Z32_ADD, a0, b0);
                let in_w0 = inst2(&mut tp, r_ain, a0, th_ina0, b0, th_inb0);
                let w1 = mk_c2(tp.arena_mut(), C_Z32_ADD, a1, b1);
                let in_w1 = inst2(&mut tp, r_ain, a1, th_ina1, b1, th_inb1);
                let eq = { let _h1270 = tp.beta(out_lam, vx); let _h1271 = tp.app2_eq(c_add, fx_eq, gx_eq); let _h1272 = add_interchange(&mut tp, a0, th_ina0, a1x, in_a1x, b0, th_inb0, b1x, in_b1x); let _h1273 = { let _h939 = tp.refl(w0); let _h940 = { let _h163 = inst3(&mut tp, r_dr, a1, th_ina1, b1, th_inb1, vx, a_inx); tp.sym(_h163) }; tp.app2_eq(c_add, _h939, _h940) }; tp.trans_chain(&[_h1270, _h1271, _h1272, _h1273]) };
                let _ = (sub_neg_c, neg_in_c, sub_in_c, packed_c, mcomm_c, massoc_c, distl_c, anr_c, azr_c, mzl_c, mzr_c, scancel_c, azl_c, c_sub);
                (w0, in_w0, w1, in_w1, eq)
            } else {
                // For subtraction: `f x - g x = ((a0 - b0) + (a1 - b1)*x)`
                // Prove `((a0 - b0) + (a1 - b1)*x) + (b0 + b1*x) = a0 + a1*x`, then apply `z32_sub_cancel_add`!
                let r_sin = tp.ref_thm_concl(z32_sub_in, sub_in_c);
                let r_scancel = tp.ref_thm_concl(z32_sub_cancel_add, scancel_c);
                let r_sn = tp.ref_thm_concl(z32_sub_eq_add_neg, sub_neg_c);
                let r_nin = tp.ref_thm_concl(z32_neg_in, neg_in_c);
                let r_anr = tp.ref_thm_concl(z32_add_neg_r, anr_c);
                let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);

                // Helper: `(u - v) + v = u`
                let sub_add_cancel = |tp: &mut TheoryProof<'_>, tu: TermId, inu: Step, tv: TermId, inv: Step| {
                    let nv = mk_c1(tp.arena_mut(), C_Z32_NEG, tv);
                    let in_nv = inst1(tp, r_nin, tv, inv);
                    { let _h1266 = { let _h161 = inst2(tp, r_sn, tu, inu, tv, inv); let _h162 = tp.refl(tv); tp.app2_eq(c_add, _h161, _h162) }; let _h1267 = inst3(tp, r_aassoc, tu, inu, nv, in_nv, tv, inv); let _h1268 = { let _h937 = tp.refl(tu); let _h938 = { let _h159 = inst2(tp, r_acomm, nv, in_nv, tv, inv); let _h160 = inst1(tp, r_anr, tv, inv); tp.trans(_h159, _h160) }; tp.app2_eq(c_add, _h937, _h938) }; let _h1269 = inst1(tp, r_azr, tu, inu); tp.trans_chain(&[_h1266, _h1267, _h1268, _h1269]) }
                };

                let w0 = mk_c2(tp.arena_mut(), C_Z32_SUB, a0, b0);
                let in_w0 = inst2(&mut tp, r_sin, a0, th_ina0, b0, th_inb0);
                let w1 = mk_c2(tp.arena_mut(), C_Z32_SUB, a1, b1);
                let in_w1 = inst2(&mut tp, r_sin, a1, th_ina1, b1, th_inb1);
                let w1x = mk_c2(tp.arena_mut(), C_Z32_MUL, w1, vx);
                let in_w1x = inst2(&mut tp, r_min, w1, in_w1, vx, a_inx);
                let target_rhs = mk_c2(tp.arena_mut(), C_Z32_ADD, w0, w1x);
                let in_target = inst2(&mut tp, r_ain, w0, in_w0, w1x, in_w1x);
                let g_rhs = mk_c2(tp.arena_mut(), C_Z32_ADD, b0, b1x);
                let in_grhs = inst2(&mut tp, r_ain, b0, th_inb0, b1x, in_b1x);

                // `target_rhs + g_rhs = a0 + a1*x`
                let sum_eq_f = { let _h1264 = add_interchange(&mut tp, w0, in_w0, w1x, in_w1x, b0, th_inb0, b1x, in_b1x); let _h1265 = { let _b0 = sub_add_cancel(&mut tp, a0, th_ina0, b0, th_inb0); let _b1 = { let _h935 = { let _h158 = inst3(&mut tp, r_dr, w1, in_w1, b1, th_inb1, vx, a_inx); tp.sym(_h158) }; let _h936 = { let _h155 = tp.arena_mut().mk_const0(C_Z32_MUL); let _h156 = sub_add_cancel(&mut tp, a1, th_ina1, b1, th_inb1); let _h157 = tp.refl(vx); tp.app2_eq(_h155, _h156, _h157) }; tp.trans(_h935, _h936) }; tp.app2_eq(c_add, _b0, _b1) }; tp.trans_chain(&[_h1264, _h1265]) };
                let eq = { let _h931 = tp.beta(out_lam, vx); let _h932 = tp.app2_eq(c_sub, fx_eq, gx_eq); let _h933 = { let _h153 = tp.sym(sum_eq_f); let _h154 = tp.refl(g_rhs); tp.app2_eq(c_sub, _h153, _h154) }; let _h934 = inst2(&mut tp, r_scancel, target_rhs, in_target, g_rhs, in_grhs); tp.trans_chain(&[_h931, _h932, _h933, _h934]) };
                let _ = (packed_c, mcomm_c, massoc_c, distl_c, mzl_c, mzr_c, azl_c);
                (w0, in_w0, w1, in_w1, eq)
            };

            let all_x = { let _h152 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 6, u, _h152) };
            let mem = intro_in_lin(&mut tp, r_inl, out_lam, w0, in_w0, w1, in_w1, all_x);
            let ex_g1 = mk_c_exists(tp.arena_mut(), 5, u, hg_body);
            let dg1 = { let _h151 = tp.assume(ex_g1); tp.exists_elim(&logic, _h151, 5, u, mem) };
            let dg0 = tp.exists_elim(&logic, ex_g, 4, u, dg1);
            let ex_f1 = mk_c_exists(tp.arena_mut(), 3, u, hf_body);
            let df1 = { let _h150 = tp.assume(ex_f1); tp.exists_elim(&logic, _h150, 3, u, dg0) };
            let df0 = tp.exists_elim(&logic, ex_f, 2, u, df1);
            let goal = tp.disch_many(&logic, &[h_f, h_g], df0);
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let lin_z32_add = prove_lin_add_or_sub(core, false)?;
    let lin_z32_sub = prove_lin_add_or_sub(core, true)?;

    // 7c. `lin_z32_scale`: `⊢ IN_Z32 v0 ==> IN_LIN_Z32 v1 ==> IN_LIN_Z32 (\x. Z32_MUL v0 (v1 x))`
    let lin_z32_scale = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let vk = a.mk_fvar(0, u);
        let vf = a.mk_fvar(1, ft);
        let (a0, a1, vx) = (a.mk_fvar(2, u), a.mk_fvar(3, u), a.mk_fvar(4, u));
        let out_lam = { let _h930 = { let _h149 = a.mk_app(vf, vx); mk_c2(&mut a, C_Z32_MUL, vk, _h149) }; mk_lam(&mut a, 4, u, _h930) };
        let h_k = mk_c1(&mut a, C_IN_Z32, vk);
        let h_f = mk_c1(&mut a, C_IN_LIN_Z32, vf);
        let in_l_c = mk_in_lin_z32_unf_c(&mut a);
        let distl_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h928 = { let _h148 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_MUL, x, _h148) }; let _h929 = { let _h146 = mk_c2(a, C_Z32_MUL, x, y); let _h147 = mk_c2(a, C_Z32_MUL, x, z); mk_c2(a, C_Z32_ADD, _h146, _h147) }; a.mk_eq_typed(u, _h928, _h929) }
        });
        let massoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h926 = { let _h145 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_MUL, _h145, z) }; let _h927 = { let _h144 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_MUL, x, _h144) }; a.mk_eq_typed(u, _h926, _h927) }
        });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h143 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h143) });
        let hf_body = {
            let all_x = { let _b0 = { let _b0 = mk_c1(&mut a, C_IN_Z32, vx); let _b1 = { let _b0 = a.mk_app(vf, vx); let _b1 = { let _h142 = mk_c2(&mut a, C_Z32_MUL, a1, vx); mk_c2(&mut a, C_Z32_ADD, a0, _h142) }; a.mk_eq_typed(u, _b0, _b1) }; mk_c_imp(
                    &mut a, _b0, _b1) }; mk_c_forall(&mut a, 4, u, _b0) };
            { let _h924 = mk_c1(&mut a, C_IN_Z32, a0); let _h925 = { let _h141 = mk_c1(&mut a, C_IN_Z32, a1); mk_c_and(&mut a, _h141, all_x) }; mk_c_and(&mut a, _h924, _h925) }
        };
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_mul = a.mk_const0(C_Z32_MUL);

        let mut tp = TheoryProof::new(&mut a);
        let a_hk = tp.assume(h_k);
        let a_hf = tp.assume(h_f);
        let r_inl = tp.ref_thm_concl(in_lin_z32_unfold, in_l_c);
        let r_dl = tp.ref_thm_concl(z32_mul_distrib_l, distl_c);
        let r_ma = tp.ref_thm_concl(z32_mul_assoc, massoc_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);

        let ex_f = { let _h140 = tp.inst_term(r_inl, vec![(0, ft, vf)]); tp.eq_mp(_h140, a_hf) };
        let bf = tp.assume(hf_body);
        let th_ina0 = tp.conj_l(&logic, bf);
        let rf1 = tp.conj_r(&logic, bf);
        let th_ina1 = tp.conj_l(&logic, rf1);
        let f_all = tp.conj_r(&logic, rf1);

        let w0 = mk_c2(tp.arena_mut(), C_Z32_MUL, vk, a0);
        let in_w0 = inst2(&mut tp, r_min, vk, a_hk, a0, th_ina0);
        let w1 = mk_c2(tp.arena_mut(), C_Z32_MUL, vk, a1);
        let in_w1 = inst2(&mut tp, r_min, vk, a_hk, a1, th_ina1);

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let a1x = mk_c2(tp.arena_mut(), C_Z32_MUL, a1, vx);
        let in_a1x = inst2(&mut tp, r_min, a1, th_ina1, vx, a_inx);
        let eq = { let _h1260 = tp.beta(out_lam, vx); let _h1261 = { let _h138 = tp.refl(vk); let _h139 = inst1(&mut tp, f_all, vx, a_inx); tp.app2_eq(c_mul, _h138, _h139) }; let _h1262 = inst3(&mut tp, r_dl, vk, a_hk, a0, th_ina0, a1x, in_a1x); let _h1263 = { let _h922 = tp.refl(w0); let _h923 = { let _h137 = inst3(&mut tp, r_ma, vk, a_hk, a1, th_ina1, vx, a_inx); tp.sym(_h137) }; tp.app2_eq(c_add, _h922, _h923) }; tp.trans_chain(&[_h1260, _h1261, _h1262, _h1263]) };
        let all_x = { let _h136 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 4, u, _h136) };
        let mem = intro_in_lin(&mut tp, r_inl, out_lam, w0, in_w0, w1, in_w1, all_x);
        let ex_f1 = mk_c_exists(tp.arena_mut(), 3, u, hf_body);
        let df1 = { let _h135 = tp.assume(ex_f1); tp.exists_elim(&logic, _h135, 3, u, mem) };
        let df0 = tp.exists_elim(&logic, ex_f, 2, u, df1);
        let goal = tp.disch_many(&logic, &[h_k, h_f], df0);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 7d. `lin_to_quad_z32`: `⊢ IN_LIN_Z32 v0 ==> IN_QUAD_Z32 v0`
    let lin_to_quad_z32 = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let vf = a.mk_fvar(0, ft);
        let (a0, a1, vx) = (a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
        let z = a.intern_term(TermKind::U32Lit(0));
        let h_f = mk_c1(&mut a, C_IN_LIN_Z32, vf);
        let in_l_c = mk_in_lin_z32_unf_c(&mut a);
        let in_q_c = mk_in_quad_z32_unf_c(&mut a);
        let packed_c = mk_in_z32_packed_concl(&mut a);
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let qe_unf_c = {
            let (c0, c1, c2, y) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
            let l = mk_app_many(&mut a, qe, &[c0, c1, c2, y]);
            let r = { let _h920 = { let _h134 = mk_c2(&mut a, C_Z32_MUL, c1, y); mk_c2(&mut a, C_Z32_ADD, c0, _h134) }; let _h921 = { let _h133 = mk_c2(&mut a, C_Z32_MUL, y, y); mk_c2(&mut a, C_Z32_MUL, c2, _h133) }; mk_c2(&mut a, C_Z32_ADD, _h920, _h921) };
            a.mk_eq_typed(u, l, r)
        };
        let mzl_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            let z = a.intern_term(TermKind::U32Lit(0));
            { let _h132 = mk_c2(a, C_Z32_MUL, z, x); a.mk_eq_typed(u, _h132, z) }
        });
        let azr_c = mk_z32_forall1(&mut a, |a, x| {
            let u = a.ty_u32();
            { let _b0 = { let _h131 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h131) }; a.mk_eq_typed(u, _b0, x) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _b0 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _b0) });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h130 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h130) });
        let hf_body = {
            let all_x = { let _b0 = { let _b0 = mk_c1(&mut a, C_IN_Z32, vx); let _b1 = { let _b0 = a.mk_app(vf, vx); let _b1 = { let _h129 = mk_c2(&mut a, C_Z32_MUL, a1, vx); mk_c2(&mut a, C_Z32_ADD, a0, _h129) }; a.mk_eq_typed(u, _b0, _b1) }; mk_c_imp(
                    &mut a, _b0, _b1) }; mk_c_forall(&mut a, 3, u, _b0) };
            { let _h918 = mk_c1(&mut a, C_IN_Z32, a0); let _h919 = { let _h128 = mk_c1(&mut a, C_IN_Z32, a1); mk_c_and(&mut a, _h128, all_x) }; mk_c_and(&mut a, _h918, _h919) }
        };
        let c_add = a.mk_const0(C_Z32_ADD);

        let mut tp = TheoryProof::new(&mut a);
        let a_hf = tp.assume(h_f);
        let r_inl = tp.ref_thm_concl(in_lin_z32_unfold, in_l_c);
        let r_inq = tp.ref_thm_concl(in_quad_z32_unfold, in_q_c);
        let r_packed = tp.ref_thm_concl(in_z32_packed, packed_c);
        let r_qe = tp.ref_thm_concl(quad_eval_z32_unfold, qe_unf_c);
        let r_mzl = tp.ref_thm_concl(z32_mul_zero_l, mzl_c);
        let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);
        let in_0 = extract_in_z32_lit_step(&mut tp, &logic, r_packed, 0);

        let ex_f = { let _h127 = tp.inst_term(r_inl, vec![(0, ft, vf)]); tp.eq_mp(_h127, a_hf) };
        let bf = tp.assume(hf_body);
        let th_ina0 = tp.conj_l(&logic, bf);
        let rf1 = tp.conj_r(&logic, bf);
        let th_ina1 = tp.conj_l(&logic, rf1);
        let f_all = tp.conj_r(&logic, rf1);

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let a1x = mk_c2(tp.arena_mut(), C_Z32_MUL, a1, vx);
        let in_a1x = inst2(&mut tp, r_min, a1, th_ina1, vx, a_inx);
        let lin_tm = mk_c2(tp.arena_mut(), C_Z32_ADD, a0, a1x);
        let in_lin = inst2(&mut tp, r_ain, a0, th_ina0, a1x, in_a1x);
        let xx = mk_c2(tp.arena_mut(), C_Z32_MUL, vx, vx);
        let in_xx = inst2(&mut tp, r_min, vx, a_inx, vx, a_inx);

        let qe_eq_lin = { let _h915 = tp.inst_term(r_qe, vec![(0, u, a0), (1, u, a1), (2, u, z), (3, u, vx)]); let _h916 = { let _h125 = tp.refl(lin_tm); let _h126 = inst1(&mut tp, r_mzl, xx, in_xx); tp.app2_eq(c_add, _h125, _h126) }; let _h917 = inst1(&mut tp, r_azr, lin_tm, in_lin); tp.trans_chain(&[_h915, _h916, _h917]) };
        let eq = { let _h123 = inst1(&mut tp, f_all, vx, a_inx); let _h124 = tp.sym(qe_eq_lin); tp.trans(_h123, _h124) };
        let all_x = { let _h122 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 3, u, _h122) };
        let mem = intro_in_quad(&mut tp, r_inq, vf, a0, th_ina0, a1, th_ina1, z, in_0, all_x);
        let ex_f1 = mk_c_exists(tp.arena_mut(), 2, u, hf_body);
        let df1 = { let _h121 = tp.assume(ex_f1); tp.exists_elim(&logic, _h121, 2, u, mem) };
        let df0 = tp.exists_elim(&logic, ex_f, 1, u, df1);
        let goal = tp.disch(&logic, h_f, df0);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 7e. `quad_z32_canonical`: `⊢ IN_Z32 v0 ==> IN_Z32 v1 ==> IN_Z32 v2 ==> IN_QUAD_Z32 (\x. QUAD_EVAL_Z32 v0 v1 v2 x)`
    let quad_z32_canonical = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let (c0, c1, c2, vx) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let f_lam = { let _h120 = mk_app_many(&mut a, qe, &[c0, c1, c2, vx]); mk_lam(&mut a, 3, u, _h120) };
        let h0 = mk_c1(&mut a, C_IN_Z32, c0);
        let h1 = mk_c1(&mut a, C_IN_Z32, c1);
        let h2 = mk_c1(&mut a, C_IN_Z32, c2);
        let in_q_c = mk_in_quad_z32_unf_c(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let r_inq = tp.ref_thm_concl(in_quad_z32_unfold, in_q_c);
        let a0 = tp.assume(h0);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let bx = tp.beta(f_lam, vx);
        let all_x = { let _h119 = tp.disch(&logic, in_x, bx); tp.forall_intro(&logic, 3, u, _h119) };
        let mem = intro_in_quad(&mut tp, r_inq, f_lam, c0, a0, c1, a1, c2, a2, all_x);
        let goal = tp.disch_many(&logic, &[h0, h1, h2], mem);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 7f & 7g. `quad_z32_add` & `quad_z32_sub`
    let prove_quad_add_or_sub = |core: &mut Core, is_sub: bool| -> Result<Hash, CoreError> {
        admit_or_reuse_thm(core, || {
            let mut a = TheoryArena::new();
            register_decider_sigs(&mut a);
            let u = a.ty_u32();
            let ft = a.ty_fun(u, u);
            let vf = a.mk_fvar(0, ft);
            let vg = a.mk_fvar(1, ft);
            let (c0, c1, c2, d0, d1, d2, vx) = (
                a.mk_fvar(2, u),
                a.mk_fvar(3, u),
                a.mk_fvar(4, u),
                a.mk_fvar(5, u),
                a.mk_fvar(6, u),
                a.mk_fvar(7, u),
                a.mk_fvar(8, u),
            );
            let op_cid = if is_sub { C_Z32_SUB } else { C_Z32_ADD };
            let out_lam = { let _h914 = { let _h117 = a.mk_app(vf, vx); let _h118 = a.mk_app(vg, vx); mk_c2(&mut a, op_cid, _h117, _h118) }; mk_lam(&mut a, 8, u, _h914) };
            let h_f = mk_c1(&mut a, C_IN_QUAD_Z32, vf);
            let h_g = mk_c1(&mut a, C_IN_QUAD_Z32, vg);
            let qe = a.mk_const0(C_QUAD_EVAL_Z32);
            let qe_unf_c = {
                let (a0, a1, a2, y) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
                let l = mk_app_many(&mut a, qe, &[a0, a1, a2, y]);
                let r = { let _h912 = { let _h116 = mk_c2(&mut a, C_Z32_MUL, a1, y); mk_c2(&mut a, C_Z32_ADD, a0, _h116) }; let _h913 = { let _h115 = mk_c2(&mut a, C_Z32_MUL, y, y); mk_c2(&mut a, C_Z32_MUL, a2, _h115) }; mk_c2(&mut a, C_Z32_ADD, _h912, _h913) };
                a.mk_eq_typed(u, l, r)
            };
            let in_q_c = mk_in_quad_z32_unf_c(&mut a);
            let acomm_c = mk_z32_forall2(&mut a, |a, x, y| {
                let u = a.ty_u32();
                { let _h113 = mk_c2(a, C_Z32_ADD, x, y); let _h114 = mk_c2(a, C_Z32_ADD, y, x); a.mk_eq_typed(u, _h113, _h114) }
            });
            let aassoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
                let u = a.ty_u32();
                { let _h910 = { let _h112 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_ADD, _h112, z) }; let _h911 = { let _h111 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_ADD, x, _h111) }; a.mk_eq_typed(u, _h910, _h911) }
            });
            let distr_c = mk_z32_forall3(&mut a, |a, x, y, z| {
                let u = a.ty_u32();
                { let _h908 = { let _h110 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_MUL, _h110, z) }; let _h909 = { let _h108 = mk_c2(a, C_Z32_MUL, x, z); let _h109 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_ADD, _h108, _h109) }; a.mk_eq_typed(u, _h908, _h909) }
            });
            let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h107 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h107) });
            let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h106 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h106) });
            let sub_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h105 = mk_c2(a, C_Z32_SUB, x, y); mk_c1(a, C_IN_Z32, _h105) });
            let sub_neg_c = mk_z32_forall2(&mut a, |a, x, y| {
                let u = a.ty_u32();
                { let _b0 = mk_c2(a, C_Z32_SUB, x, y); let _b1 = { let _h104 = mk_c1(a, C_Z32_NEG, y); mk_c2(a, C_Z32_ADD, x, _h104) }; a.mk_eq_typed(u, _b0, _b1) }
            });
            let neg_in_c = mk_z32_forall1(&mut a, |a, x| { let _b0 = mk_c1(a, C_Z32_NEG, x); mk_c1(a, C_IN_Z32, _b0) });
            let anr_c = mk_z32_forall1(&mut a, |a, x| {
                let u = a.ty_u32();
                { let _h102 = { let _b0 = mk_c1(a, C_Z32_NEG, x); mk_c2(a, C_Z32_ADD, x, _b0) }; let _h103 = a.intern_term(TermKind::U32Lit(0)); a.mk_eq_typed(u, _h102, _h103) }
            });
            let azr_c = mk_z32_forall1(&mut a, |a, x| {
                let u = a.ty_u32();
                { let _h907 = { let _h101 = a.intern_term(TermKind::U32Lit(0)); mk_c2(a, C_Z32_ADD, x, _h101) }; a.mk_eq_typed(u, _h907, x) }
            });
            let scancel_c = mk_z32_forall2(&mut a, |a, x, y| {
                let u = a.ty_u32();
                { let _h906 = { let _h100 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_SUB, _h100, y) }; a.mk_eq_typed(u, _h906, x) }
            });

            let mk_q_body = |a: &mut HolArena, f: TermId, k0: TermId, k1: TermId, k2: TermId| {
                let ax = { let _h1259 = { let _h904 = mk_c1(a, C_IN_Z32, vx); let _h905 = { let _h98 = a.mk_app(f, vx); let _h99 = mk_app_many(a, qe, &[k0, k1, k2, vx]); a.mk_eq_typed(u, _h98, _h99) }; mk_c_imp(a, _h904, _h905) }; mk_c_forall(a, 8, u, _h1259) };
                { let _h1257 = mk_c1(a, C_IN_Z32, k0); let _h1258 = { let _h902 = mk_c1(a, C_IN_Z32, k1); let _h903 = { let _h97 = mk_c1(a, C_IN_Z32, k2); mk_c_and(a, _h97, ax) }; mk_c_and(a, _h902, _h903) }; mk_c_and(a, _h1257, _h1258) }
            };
            let hf_body = mk_q_body(&mut a, vf, c0, c1, c2);
            let hg_body = mk_q_body(&mut a, vg, d0, d1, d2);
            let c_add = a.mk_const0(C_Z32_ADD);
            let c_sub = a.mk_const0(C_Z32_SUB);
            let c_mul = a.mk_const0(C_Z32_MUL);

            let mut tp = TheoryProof::new(&mut a);
            let a_hf = tp.assume(h_f);
            let a_hg = tp.assume(h_g);
            let r_inq = tp.ref_thm_concl(in_quad_z32_unfold, in_q_c);
            let r_qe = tp.ref_thm_concl(quad_eval_z32_unfold, qe_unf_c);
            let r_acomm = tp.ref_thm_concl(z32_add_comm, acomm_c);
            let r_aassoc = tp.ref_thm_concl(z32_add_assoc, aassoc_c);
            let r_dr = tp.ref_thm_concl(z32_mul_distrib_r, distr_c);
            let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
            let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);

            let ex_f = { let _h96 = tp.inst_term(r_inq, vec![(0, ft, vf)]); tp.eq_mp(_h96, a_hf) };
            let ex_g = { let _h95 = tp.inst_term(r_inq, vec![(0, ft, vg)]); tp.eq_mp(_h95, a_hg) };

            let bf = tp.assume(hf_body);
            let th_inc0 = tp.conj_l(&logic, bf);
            let rf1 = tp.conj_r(&logic, bf);
            let th_inc1 = tp.conj_l(&logic, rf1);
            let rf2 = tp.conj_r(&logic, rf1);
            let th_inc2 = tp.conj_l(&logic, rf2);
            let f_all = tp.conj_r(&logic, rf2);

            let bg = tp.assume(hg_body);
            let th_ind0 = tp.conj_l(&logic, bg);
            let rg1 = tp.conj_r(&logic, bg);
            let th_ind1 = tp.conj_l(&logic, rg1);
            let rg2 = tp.conj_r(&logic, rg1);
            let th_ind2 = tp.conj_l(&logic, rg2);
            let g_all = tp.conj_r(&logic, rg2);

            let add_interchange = |tp: &mut TheoryProof<'_>,
                                   ta: TermId,
                                   ina: Step,
                                   tb: TermId,
                                   inb: Step,
                                   tc: TermId,
                                   inc: Step,
                                   td: TermId,
                                   ind: Step| {
                let cd = mk_c2(tp.arena_mut(), C_Z32_ADD, tc, td);
                let in_cd = inst2(tp, r_ain, tc, inc, td, ind);
                let bd = mk_c2(tp.arena_mut(), C_Z32_ADD, tb, td);
                let in_bd = inst2(tp, r_ain, tb, inb, td, ind);
                let s1 = inst3(tp, r_aassoc, ta, ina, tb, inb, cd, in_cd);
                let s2a = { let _h94 = inst3(tp, r_aassoc, tb, inb, tc, inc, td, ind); tp.sym(_h94) };
                let s2b = { let _h92 = inst2(tp, r_acomm, tb, inb, tc, inc); let _h93 = tp.refl(td); tp.app2_eq(c_add, _h92, _h93) };
                let s2c = inst3(tp, r_aassoc, tc, inc, tb, inb, td, ind);
                let s2 = { let _h90 = tp.refl(ta); let _h91 = tp.trans_chain(&[s2a, s2b, s2c]); tp.app2_eq(c_add, _h90, _h91) };
                let s3 = { let _h89 = inst3(tp, r_aassoc, ta, ina, tc, inc, bd, in_bd); tp.sym(_h89) };
                tp.trans_chain(&[s1, s2, s3])
            };

            // Helper: `QUAD_EVAL u0 u1 u2 x + QUAD_EVAL v0 v1 v2 x = QUAD_EVAL (u0+v0) (u1+v1) (u2+v2) x`
            #[allow(clippy::too_many_arguments)]
            let quad_sum_eq = |tp: &mut TheoryProof<'_>,
                               u0: TermId,
                               inu0: Step,
                               u1: TermId,
                               inu1: Step,
                               u2: TermId,
                               inu2: Step,
                               v0: TermId,
                               inv0: Step,
                               v1: TermId,
                               inv1: Step,
                               v2: TermId,
                               inv2: Step,
                               a_inx: Step| {
                let xx = mk_c2(tp.arena_mut(), C_Z32_MUL, vx, vx);
                let in_xx = inst2(tp, r_min, vx, a_inx, vx, a_inx);
                let u1x = mk_c2(tp.arena_mut(), C_Z32_MUL, u1, vx);
                let in_u1x = inst2(tp, r_min, u1, inu1, vx, a_inx);
                let v1x = mk_c2(tp.arena_mut(), C_Z32_MUL, v1, vx);
                let in_v1x = inst2(tp, r_min, v1, inv1, vx, a_inx);
                let u2xx = mk_c2(tp.arena_mut(), C_Z32_MUL, u2, xx);
                let in_u2xx = inst2(tp, r_min, u2, inu2, xx, in_xx);
                let v2xx = mk_c2(tp.arena_mut(), C_Z32_MUL, v2, xx);
                let in_v2xx = inst2(tp, r_min, v2, inv2, xx, in_xx);
                let ulin = mk_c2(tp.arena_mut(), C_Z32_ADD, u0, u1x);
                let in_ulin = inst2(tp, r_ain, u0, inu0, u1x, in_u1x);
                let vlin = mk_c2(tp.arena_mut(), C_Z32_ADD, v0, v1x);
                let in_vlin = inst2(tp, r_ain, v0, inv0, v1x, in_v1x);

                let qeu = tp.inst_term(r_qe, vec![(0, u, u0), (1, u, u1), (2, u, u2), (3, u, vx)]);
                let qev = tp.inst_term(r_qe, vec![(0, u, v0), (1, u, v1), (2, u, v2), (3, u, vx)]);
                let s0 = tp.app2_eq(c_add, qeu, qev);
                let s1 = add_interchange(tp, ulin, in_ulin, u2xx, in_u2xx, vlin, in_vlin, v2xx, in_v2xx);
                let lin_eq = { let _h900 = add_interchange(tp, u0, inu0, u1x, in_u1x, v0, inv0, v1x, in_v1x); let _h901 = { let _b0 = { let _h88 = mk_c2(tp.arena_mut(), C_Z32_ADD, u0, v0); tp.refl(_h88) }; let _b1 = { let _h87 = inst3(tp, r_dr, u1, inu1, v1, inv1, vx, a_inx); tp.sym(_h87) }; tp.app2_eq(c_add, _b0, _b1) }; tp.trans(_h900, _h901) };
                let q_eq = { let _h86 = inst3(tp, r_dr, u2, inu2, v2, inv2, xx, in_xx); tp.sym(_h86) };
                let s2 = tp.app2_eq(c_add, lin_eq, q_eq);
                let w0 = mk_c2(tp.arena_mut(), C_Z32_ADD, u0, v0);
                let w1 = mk_c2(tp.arena_mut(), C_Z32_ADD, u1, v1);
                let w2 = mk_c2(tp.arena_mut(), C_Z32_ADD, u2, v2);
                let qew = tp.inst_term(r_qe, vec![(0, u, w0), (1, u, w1), (2, u, w2), (3, u, vx)]);
                { let _h85 = tp.sym(qew); tp.trans_chain(&[s0, s1, s2, _h85]) }
            };

            let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
            let a_inx = tp.assume(in_x);
            let fx_eq = inst1(&mut tp, f_all, vx, a_inx);
            let gx_eq = inst1(&mut tp, g_all, vx, a_inx);

            let (w0, in_w0, w1, in_w1, w2, in_w2, eq) = if !is_sub {
                let w0 = mk_c2(tp.arena_mut(), C_Z32_ADD, c0, d0);
                let in_w0 = inst2(&mut tp, r_ain, c0, th_inc0, d0, th_ind0);
                let w1 = mk_c2(tp.arena_mut(), C_Z32_ADD, c1, d1);
                let in_w1 = inst2(&mut tp, r_ain, c1, th_inc1, d1, th_ind1);
                let w2 = mk_c2(tp.arena_mut(), C_Z32_ADD, c2, d2);
                let in_w2 = inst2(&mut tp, r_ain, c2, th_inc2, d2, th_ind2);
                let qsum = quad_sum_eq(
                    &mut tp, c0, th_inc0, c1, th_inc1, c2, th_inc2, d0, th_ind0, d1, th_ind1, d2,
                    th_ind2, a_inx,
                );
                let eq = { let _h83 = tp.beta(out_lam, vx); let _h84 = tp.app2_eq(c_add, fx_eq, gx_eq); tp.trans_chain(&[_h83, _h84, qsum]) };
                let _ = (sub_in_c, sub_neg_c, neg_in_c, anr_c, azr_c, scancel_c, c_sub, c_mul);
                (w0, in_w0, w1, in_w1, w2, in_w2, eq)
            } else {
                let r_sin = tp.ref_thm_concl(z32_sub_in, sub_in_c);
                let r_sn = tp.ref_thm_concl(z32_sub_eq_add_neg, sub_neg_c);
                let r_nin = tp.ref_thm_concl(z32_neg_in, neg_in_c);
                let r_anr = tp.ref_thm_concl(z32_add_neg_r, anr_c);
                let r_azr = tp.ref_thm_concl(z32_add_zero_r, azr_c);
                let r_scancel = tp.ref_thm_concl(z32_sub_cancel_add, scancel_c);
                let sub_add_cancel = |tp: &mut TheoryProof<'_>, tu: TermId, inu: Step, tv: TermId, inv: Step| {
                    let nv = mk_c1(tp.arena_mut(), C_Z32_NEG, tv);
                    let in_nv = inst1(tp, r_nin, tv, inv);
                    { let _h1253 = { let _h81 = inst2(tp, r_sn, tu, inu, tv, inv); let _h82 = tp.refl(tv); tp.app2_eq(c_add, _h81, _h82) }; let _h1254 = inst3(tp, r_aassoc, tu, inu, nv, in_nv, tv, inv); let _h1255 = { let _h898 = tp.refl(tu); let _h899 = { let _h79 = inst2(tp, r_acomm, nv, in_nv, tv, inv); let _h80 = inst1(tp, r_anr, tv, inv); tp.trans(_h79, _h80) }; tp.app2_eq(c_add, _h898, _h899) }; let _h1256 = inst1(tp, r_azr, tu, inu); tp.trans_chain(&[_h1253, _h1254, _h1255, _h1256]) }
                };
                let w0 = mk_c2(tp.arena_mut(), C_Z32_SUB, c0, d0);
                let in_w0 = inst2(&mut tp, r_sin, c0, th_inc0, d0, th_ind0);
                let w1 = mk_c2(tp.arena_mut(), C_Z32_SUB, c1, d1);
                let in_w1 = inst2(&mut tp, r_sin, c1, th_inc1, d1, th_ind1);
                let w2 = mk_c2(tp.arena_mut(), C_Z32_SUB, c2, d2);
                let in_w2 = inst2(&mut tp, r_sin, c2, th_inc2, d2, th_ind2);

                let qsum = quad_sum_eq(
                    &mut tp, w0, in_w0, w1, in_w1, w2, in_w2, d0, th_ind0, d1, th_ind1, d2,
                    th_ind2, a_inx,
                );
                let cancel_args = { let _h75 = sub_add_cancel(&mut tp, c0, th_inc0, d0, th_ind0); let _h76 = sub_add_cancel(&mut tp, c1, th_inc1, d1, th_ind1); let _h77 = sub_add_cancel(&mut tp, c2, th_inc2, d2, th_ind2); let _h78 = tp.refl(vx); tp.app_many_eq(qe, &[_h75, _h76, _h77, _h78]) };
                let qew_plus_qed_eq_qec = tp.trans(qsum, cancel_args);

                // Prove `IN_Z32 (QUAD_EVAL w0 w1 w2 x)` and `IN_Z32 (QUAD_EVAL d0 d1 d2 x)`
                let prove_in_qe = |tp: &mut TheoryProof<'_>,
                                   k0: TermId,
                                   ink0: Step,
                                   k1: TermId,
                                   ink1: Step,
                                   k2: TermId,
                                   ink2: Step| {
                    let xx = mk_c2(tp.arena_mut(), C_Z32_MUL, vx, vx);
                    let in_xx = inst2(tp, r_min, vx, a_inx, vx, a_inx);
                    let k1x = mk_c2(tp.arena_mut(), C_Z32_MUL, k1, vx);
                    let in_k1x = inst2(tp, r_min, k1, ink1, vx, a_inx);
                    let klin = mk_c2(tp.arena_mut(), C_Z32_ADD, k0, k1x);
                    let in_klin = inst2(tp, r_ain, k0, ink0, k1x, in_k1x);
                    let k2xx = mk_c2(tp.arena_mut(), C_Z32_MUL, k2, xx);
                    let in_k2xx = inst2(tp, r_min, k2, ink2, xx, in_xx);
                    let in_sum = inst2(tp, r_ain, klin, in_klin, k2xx, in_k2xx);
                    let qeu = tp.inst_term(r_qe, vec![(0, u, k0), (1, u, k1), (2, u, k2), (3, u, vx)]);
                    let c_in = tp.arena_mut().mk_const0(C_IN_Z32);
                    { let _h74 = tp.app_eq(c_in, qeu); tp.eq_mp_rev(_h74, in_sum) }
                };
                let qew_tm = mk_app_many(tp.arena_mut(), qe, &[w0, w1, w2, vx]);
                let qed_tm = mk_app_many(tp.arena_mut(), qe, &[d0, d1, d2, vx]);
                let in_qew = prove_in_qe(&mut tp, w0, in_w0, w1, in_w1, w2, in_w2);
                let in_qed = prove_in_qe(&mut tp, d0, th_ind0, d1, th_ind1, d2, th_ind2);

                let eq = { let _h894 = tp.beta(out_lam, vx); let _h895 = tp.app2_eq(c_sub, fx_eq, gx_eq); let _h896 = { let _h72 = tp.sym(qew_plus_qed_eq_qec); let _h73 = tp.refl(qed_tm); tp.app2_eq(c_sub, _h72, _h73) }; let _h897 = inst2(&mut tp, r_scancel, qew_tm, in_qew, qed_tm, in_qed); tp.trans_chain(&[_h894, _h895, _h896, _h897]) };
                let _ = c_mul;
                (w0, in_w0, w1, in_w1, w2, in_w2, eq)
            };

            let all_x = { let _h71 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 8, u, _h71) };
            let mem = intro_in_quad(&mut tp, r_inq, out_lam, w0, in_w0, w1, in_w1, w2, in_w2, all_x);
            let ex_g2 = mk_c_exists(tp.arena_mut(), 7, u, hg_body);
            let ex_g1 = mk_c_exists(tp.arena_mut(), 6, u, ex_g2);
            let dg2 = { let _h70 = tp.assume(ex_g2); tp.exists_elim(&logic, _h70, 7, u, mem) };
            let dg1 = { let _h69 = tp.assume(ex_g1); tp.exists_elim(&logic, _h69, 6, u, dg2) };
            let dg0 = tp.exists_elim(&logic, ex_g, 5, u, dg1);
            let ex_f2 = mk_c_exists(tp.arena_mut(), 4, u, hf_body);
            let ex_f1 = mk_c_exists(tp.arena_mut(), 3, u, ex_f2);
            let df2 = { let _h68 = tp.assume(ex_f2); tp.exists_elim(&logic, _h68, 4, u, dg0) };
            let df1 = { let _h67 = tp.assume(ex_f1); tp.exists_elim(&logic, _h67, 3, u, df2) };
            let df0 = tp.exists_elim(&logic, ex_f, 2, u, df1);
            let goal = tp.disch_many(&logic, &[h_f, h_g], df0);
            let expected = hash_thm_concl(tp.arena(), goal.concl)?;
            Ok((expected, tp.encode_holb()?))
        })
    };

    let quad_z32_add = prove_quad_add_or_sub(core, false)?;
    let quad_z32_sub = prove_quad_add_or_sub(core, true)?;

    // 7h. `quad_z32_scale`: `⊢ IN_Z32 v0 ==> IN_QUAD_Z32 v1 ==> IN_QUAD_Z32 (\x. Z32_MUL v0 (v1 x))`
    let quad_z32_scale = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let vk = a.mk_fvar(0, u);
        let vf = a.mk_fvar(1, ft);
        let (c0, c1, c2, vx) = (a.mk_fvar(2, u), a.mk_fvar(3, u), a.mk_fvar(4, u), a.mk_fvar(5, u));
        let out_lam = { let _h893 = { let _h66 = a.mk_app(vf, vx); mk_c2(&mut a, C_Z32_MUL, vk, _h66) }; mk_lam(&mut a, 5, u, _h893) };
        let h_k = mk_c1(&mut a, C_IN_Z32, vk);
        let h_f = mk_c1(&mut a, C_IN_QUAD_Z32, vf);
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let qe_unf_c = {
            let (a0, a1, a2, y) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
            let l = mk_app_many(&mut a, qe, &[a0, a1, a2, y]);
            let r = { let _h891 = { let _h65 = mk_c2(&mut a, C_Z32_MUL, a1, y); mk_c2(&mut a, C_Z32_ADD, a0, _h65) }; let _h892 = { let _h64 = mk_c2(&mut a, C_Z32_MUL, y, y); mk_c2(&mut a, C_Z32_MUL, a2, _h64) }; mk_c2(&mut a, C_Z32_ADD, _h891, _h892) };
            a.mk_eq_typed(u, l, r)
        };
        let in_q_c = mk_in_quad_z32_unf_c(&mut a);
        let distl_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h889 = { let _h63 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_MUL, x, _h63) }; let _h890 = { let _h61 = mk_c2(a, C_Z32_MUL, x, y); let _h62 = mk_c2(a, C_Z32_MUL, x, z); mk_c2(a, C_Z32_ADD, _h61, _h62) }; a.mk_eq_typed(u, _h889, _h890) }
        });
        let massoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h887 = { let _h60 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_MUL, _h60, z) }; let _h888 = { let _h59 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_MUL, x, _h59) }; a.mk_eq_typed(u, _h887, _h888) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h58 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h58) });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h57 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h57) });
        let hf_body = {
            let ax = { let _b0 = { let _h885 = mk_c1(&mut a, C_IN_Z32, vx); let _h886 = { let _h55 = a.mk_app(vf, vx); let _h56 = mk_app_many(&mut a, qe, &[c0, c1, c2, vx]); a.mk_eq_typed(u, _h55, _h56) }; mk_c_imp(&mut a, _h885, _h886) }; mk_c_forall(
                &mut a, 5, u, _b0) };
            { let _h1251 = mk_c1(&mut a, C_IN_Z32, c0); let _h1252 = { let _h883 = mk_c1(&mut a, C_IN_Z32, c1); let _h884 = { let _h54 = mk_c1(&mut a, C_IN_Z32, c2); mk_c_and(&mut a, _h54, ax) }; mk_c_and(&mut a, _h883, _h884) }; mk_c_and(&mut a, _h1251, _h1252) }
        };
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_mul = a.mk_const0(C_Z32_MUL);

        let mut tp = TheoryProof::new(&mut a);
        let a_hk = tp.assume(h_k);
        let a_hf = tp.assume(h_f);
        let r_inq = tp.ref_thm_concl(in_quad_z32_unfold, in_q_c);
        let r_qe = tp.ref_thm_concl(quad_eval_z32_unfold, qe_unf_c);
        let r_dl = tp.ref_thm_concl(z32_mul_distrib_l, distl_c);
        let r_ma = tp.ref_thm_concl(z32_mul_assoc, massoc_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);

        let ex_f = { let _h53 = tp.inst_term(r_inq, vec![(0, ft, vf)]); tp.eq_mp(_h53, a_hf) };
        let bf = tp.assume(hf_body);
        let th_inc0 = tp.conj_l(&logic, bf);
        let rf1 = tp.conj_r(&logic, bf);
        let th_inc1 = tp.conj_l(&logic, rf1);
        let rf2 = tp.conj_r(&logic, rf1);
        let th_inc2 = tp.conj_l(&logic, rf2);
        let f_all = tp.conj_r(&logic, rf2);

        let w0 = mk_c2(tp.arena_mut(), C_Z32_MUL, vk, c0);
        let in_w0 = inst2(&mut tp, r_min, vk, a_hk, c0, th_inc0);
        let w1 = mk_c2(tp.arena_mut(), C_Z32_MUL, vk, c1);
        let in_w1 = inst2(&mut tp, r_min, vk, a_hk, c1, th_inc1);
        let w2 = mk_c2(tp.arena_mut(), C_Z32_MUL, vk, c2);
        let in_w2 = inst2(&mut tp, r_min, vk, a_hk, c2, th_inc2);

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let xx = mk_c2(tp.arena_mut(), C_Z32_MUL, vx, vx);
        let in_xx = inst2(&mut tp, r_min, vx, a_inx, vx, a_inx);
        let c1x = mk_c2(tp.arena_mut(), C_Z32_MUL, c1, vx);
        let in_c1x = inst2(&mut tp, r_min, c1, th_inc1, vx, a_inx);
        let lin = mk_c2(tp.arena_mut(), C_Z32_ADD, c0, c1x);
        let in_lin = inst2(&mut tp, r_ain, c0, th_inc0, c1x, in_c1x);
        let c2xx = mk_c2(tp.arena_mut(), C_Z32_MUL, c2, xx);
        let in_c2xx = inst2(&mut tp, r_min, c2, th_inc2, xx, in_xx);

        let eq = { let _h1348 = tp.beta(out_lam, vx); let _h1349 = { let _h51 = tp.refl(vk); let _h52 = { let _b0 = inst1(&mut tp, f_all, vx, a_inx); let _b1 = tp.inst_term(r_qe, vec![(0, u, c0), (1, u, c1), (2, u, c2), (3, u, vx)]); tp.trans(_b0, _b1) }; tp.app2_eq(c_mul, _h51, _h52) }; let _h1350 = inst3(&mut tp, r_dl, vk, a_hk, lin, in_lin, c2xx, in_c2xx); let _h1351 = { let _h1333 = { let _h1249 = inst3(&mut tp, r_dl, vk, a_hk, c0, th_inc0, c1x, in_c1x); let _h1250 = { let _h881 = tp.refl(w0); let _h882 = { let _h50 = inst3(&mut tp, r_ma, vk, a_hk, c1, th_inc1, vx, a_inx); tp.sym(_h50) }; tp.app2_eq(c_add, _h881, _h882) }; tp.trans(_h1249, _h1250) }; let _h1334 = { let _h49 = inst3(&mut tp, r_ma, vk, a_hk, c2, th_inc2, xx, in_xx); tp.sym(_h49) }; tp.app2_eq(c_add, _h1333, _h1334) }; let _h1352 = { let _h48 = tp.inst_term(r_qe, vec![(0, u, w0), (1, u, w1), (2, u, w2), (3, u, vx)]); tp.sym(_h48) }; tp.trans_chain(&[_h1348, _h1349, _h1350, _h1351, _h1352]) };

        let all_x = { let _h47 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 5, u, _h47) };
        let mem = intro_in_quad(&mut tp, r_inq, out_lam, w0, in_w0, w1, in_w1, w2, in_w2, all_x);
        let ex_f2 = mk_c_exists(tp.arena_mut(), 4, u, hf_body);
        let ex_f1 = mk_c_exists(tp.arena_mut(), 3, u, ex_f2);
        let df2 = { let _h46 = tp.assume(ex_f2); tp.exists_elim(&logic, _h46, 4, u, mem) };
        let df1 = { let _h45 = tp.assume(ex_f1); tp.exists_elim(&logic, _h45, 3, u, df2) };
        let df0 = tp.exists_elim(&logic, ex_f, 2, u, df1);
        let goal = tp.disch_many(&logic, &[h_k, h_f], df0);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 7i. `quad_z32_mul_lin_lin`: `⊢ IN_LIN_Z32 v0 ==> IN_LIN_Z32 v1 ==> IN_QUAD_Z32 (\x. Z32_MUL (v0 x) (v1 x))`
    let quad_z32_mul_lin_lin = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_decider_sigs(&mut a);
        let u = a.ty_u32();
        let ft = a.ty_fun(u, u);
        let vf = a.mk_fvar(0, ft);
        let vg = a.mk_fvar(1, ft);
        let (a0, a1, b0, b1, vx) = (
            a.mk_fvar(2, u),
            a.mk_fvar(3, u),
            a.mk_fvar(4, u),
            a.mk_fvar(5, u),
            a.mk_fvar(6, u),
        );
        let out_lam = { let _h880 = { let _h43 = a.mk_app(vf, vx); let _h44 = a.mk_app(vg, vx); mk_c2(&mut a, C_Z32_MUL, _h43, _h44) }; mk_lam(&mut a, 6, u, _h880) };
        let h_f = mk_c1(&mut a, C_IN_LIN_Z32, vf);
        let h_g = mk_c1(&mut a, C_IN_LIN_Z32, vg);
        let qe = a.mk_const0(C_QUAD_EVAL_Z32);
        let qe_unf_c = {
            let (c0, c1, c2, y) = (a.mk_fvar(0, u), a.mk_fvar(1, u), a.mk_fvar(2, u), a.mk_fvar(3, u));
            let l = mk_app_many(&mut a, qe, &[c0, c1, c2, y]);
            let r = { let _h878 = { let _h42 = mk_c2(&mut a, C_Z32_MUL, c1, y); mk_c2(&mut a, C_Z32_ADD, c0, _h42) }; let _h879 = { let _h41 = mk_c2(&mut a, C_Z32_MUL, y, y); mk_c2(&mut a, C_Z32_MUL, c2, _h41) }; mk_c2(&mut a, C_Z32_ADD, _h878, _h879) };
            a.mk_eq_typed(u, l, r)
        };
        let in_l_c = mk_in_lin_z32_unf_c(&mut a);
        let in_q_c = mk_in_quad_z32_unf_c(&mut a);
        let aassoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h876 = { let _h40 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_ADD, _h40, z) }; let _h877 = { let _h39 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_ADD, x, _h39) }; a.mk_eq_typed(u, _h876, _h877) }
        });
        let mcomm_c = mk_z32_forall2(&mut a, |a, x, y| {
            let u = a.ty_u32();
            { let _h37 = mk_c2(a, C_Z32_MUL, x, y); let _h38 = mk_c2(a, C_Z32_MUL, y, x); a.mk_eq_typed(u, _h37, _h38) }
        });
        let massoc_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h874 = { let _h36 = mk_c2(a, C_Z32_MUL, x, y); mk_c2(a, C_Z32_MUL, _h36, z) }; let _h875 = { let _h35 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_MUL, x, _h35) }; a.mk_eq_typed(u, _h874, _h875) }
        });
        let distl_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h872 = { let _h34 = mk_c2(a, C_Z32_ADD, y, z); mk_c2(a, C_Z32_MUL, x, _h34) }; let _h873 = { let _h32 = mk_c2(a, C_Z32_MUL, x, y); let _h33 = mk_c2(a, C_Z32_MUL, x, z); mk_c2(a, C_Z32_ADD, _h32, _h33) }; a.mk_eq_typed(u, _h872, _h873) }
        });
        let distr_c = mk_z32_forall3(&mut a, |a, x, y, z| {
            let u = a.ty_u32();
            { let _h870 = { let _h31 = mk_c2(a, C_Z32_ADD, x, y); mk_c2(a, C_Z32_MUL, _h31, z) }; let _h871 = { let _h29 = mk_c2(a, C_Z32_MUL, x, z); let _h30 = mk_c2(a, C_Z32_MUL, y, z); mk_c2(a, C_Z32_ADD, _h29, _h30) }; a.mk_eq_typed(u, _h870, _h871) }
        });
        let add_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h28 = mk_c2(a, C_Z32_ADD, x, y); mk_c1(a, C_IN_Z32, _h28) });
        let mul_in_c = mk_z32_forall2(&mut a, |a, x, y| { let _h27 = mk_c2(a, C_Z32_MUL, x, y); mk_c1(a, C_IN_Z32, _h27) });
        let mk_lin_body = |a: &mut HolArena, f: TermId, k0: TermId, k1: TermId| {
            let ax = { let _b0 = { let _b0 = mk_c1(a, C_IN_Z32, vx); let _b1 = { let _b0 = a.mk_app(f, vx); let _b1 = { let _h26 = mk_c2(a, C_Z32_MUL, k1, vx); mk_c2(a, C_Z32_ADD, k0, _h26) }; a.mk_eq_typed(u, _b0, _b1) }; mk_c_imp(a, _b0, _b1) }; mk_c_forall(a, 6, u, _b0) };
            { let _h868 = mk_c1(a, C_IN_Z32, k0); let _h869 = { let _h25 = mk_c1(a, C_IN_Z32, k1); mk_c_and(a, _h25, ax) }; mk_c_and(a, _h868, _h869) }
        };
        let hf_body = mk_lin_body(&mut a, vf, a0, a1);
        let hg_body = mk_lin_body(&mut a, vg, b0, b1);
        let c_add = a.mk_const0(C_Z32_ADD);
        let c_mul = a.mk_const0(C_Z32_MUL);

        let mut tp = TheoryProof::new(&mut a);
        let a_hf = tp.assume(h_f);
        let a_hg = tp.assume(h_g);
        let r_inl = tp.ref_thm_concl(in_lin_z32_unfold, in_l_c);
        let r_inq = tp.ref_thm_concl(in_quad_z32_unfold, in_q_c);
        let r_qe = tp.ref_thm_concl(quad_eval_z32_unfold, qe_unf_c);
        let r_aassoc = tp.ref_thm_concl(z32_add_assoc, aassoc_c);
        let r_mc = tp.ref_thm_concl(z32_mul_comm, mcomm_c);
        let r_ma = tp.ref_thm_concl(z32_mul_assoc, massoc_c);
        let r_dl = tp.ref_thm_concl(z32_mul_distrib_l, distl_c);
        let r_dr = tp.ref_thm_concl(z32_mul_distrib_r, distr_c);
        let r_ain = tp.ref_thm_concl(z32_add_in, add_in_c);
        let r_min = tp.ref_thm_concl(z32_mul_in, mul_in_c);

        let ex_f = { let _h24 = tp.inst_term(r_inl, vec![(0, ft, vf)]); tp.eq_mp(_h24, a_hf) };
        let ex_g = { let _h23 = tp.inst_term(r_inl, vec![(0, ft, vg)]); tp.eq_mp(_h23, a_hg) };
        let bf = tp.assume(hf_body);
        let th_ina0 = tp.conj_l(&logic, bf);
        let rf1 = tp.conj_r(&logic, bf);
        let th_ina1 = tp.conj_l(&logic, rf1);
        let f_all = tp.conj_r(&logic, rf1);

        let bg = tp.assume(hg_body);
        let th_inb0 = tp.conj_l(&logic, bg);
        let rg1 = tp.conj_r(&logic, bg);
        let th_inb1 = tp.conj_l(&logic, rg1);
        let g_all = tp.conj_r(&logic, rg1);

        // Witnesses: `w0 = a0*b0`, `w1 = a0*b1 + a1*b0`, `w2 = a1*b1`
        let w0 = mk_c2(tp.arena_mut(), C_Z32_MUL, a0, b0);
        let in_w0 = inst2(&mut tp, r_min, a0, th_ina0, b0, th_inb0);
        let a0b1 = mk_c2(tp.arena_mut(), C_Z32_MUL, a0, b1);
        let in_a0b1 = inst2(&mut tp, r_min, a0, th_ina0, b1, th_inb1);
        let a1b0 = mk_c2(tp.arena_mut(), C_Z32_MUL, a1, b0);
        let in_a1b0 = inst2(&mut tp, r_min, a1, th_ina1, b0, th_inb0);
        let w1 = mk_c2(tp.arena_mut(), C_Z32_ADD, a0b1, a1b0);
        let in_w1 = inst2(&mut tp, r_ain, a0b1, in_a0b1, a1b0, in_a1b0);
        let w2 = mk_c2(tp.arena_mut(), C_Z32_MUL, a1, b1);
        let in_w2 = inst2(&mut tp, r_min, a1, th_ina1, b1, th_inb1);

        let in_x = mk_c1(tp.arena_mut(), C_IN_Z32, vx);
        let a_inx = tp.assume(in_x);
        let a1x = mk_c2(tp.arena_mut(), C_Z32_MUL, a1, vx);
        let in_a1x = inst2(&mut tp, r_min, a1, th_ina1, vx, a_inx);
        let b1x = mk_c2(tp.arena_mut(), C_Z32_MUL, b1, vx);
        let in_b1x = inst2(&mut tp, r_min, b1, th_inb1, vx, a_inx);
        let g_lin = mk_c2(tp.arena_mut(), C_Z32_ADD, b0, b1x);
        let in_glin = inst2(&mut tp, r_ain, b0, th_inb0, b1x, in_b1x);

        // Term 1: `a0 * (b0 + b1*x) = a0*b0 + (a0*b1)*x`
        let term1 = { let _h1247 = inst3(&mut tp, r_dl, a0, th_ina0, b0, th_inb0, b1x, in_b1x); let _h1248 = { let _h866 = tp.refl(w0); let _h867 = { let _h22 = inst3(&mut tp, r_ma, a0, th_ina0, b1, th_inb1, vx, a_inx); tp.sym(_h22) }; tp.app2_eq(c_add, _h866, _h867) }; tp.trans(_h1247, _h1248) };
        // Term 2a: `(a1*x) * b0 = (a1*b0) * x`
        let t2a = { let _h863 = inst3(&mut tp, r_ma, a1, th_ina1, vx, a_inx, b0, th_inb0); let _h864 = { let _h20 = tp.refl(a1); let _h21 = inst2(&mut tp, r_mc, vx, a_inx, b0, th_inb0); tp.app2_eq(c_mul, _h20, _h21) }; let _h865 = { let _h19 = inst3(&mut tp, r_ma, a1, th_ina1, b0, th_inb0, vx, a_inx); tp.sym(_h19) }; tp.trans_chain(&[_h863, _h864, _h865]) };
        // Term 2b: `(a1*x) * (b1*x) = (a1*b1) * (x*x)`
        let xb1 = mk_c2(tp.arena_mut(), C_Z32_MUL, vx, b1);
        let in_xb1 = inst2(&mut tp, r_min, vx, a_inx, b1, th_inb1);
        let b1x_inner = { let _h860 = { let _h18 = inst3(&mut tp, r_ma, vx, a_inx, b1, th_inb1, vx, a_inx); tp.sym(_h18) }; let _h861 = { let _h16 = inst2(&mut tp, r_mc, vx, a_inx, b1, th_inb1); let _h17 = tp.refl(vx); tp.app2_eq(c_mul, _h16, _h17) }; let _h862 = inst3(&mut tp, r_ma, b1, th_inb1, vx, a_inx, vx, a_inx); tp.trans_chain(&[_h860, _h861, _h862]) };
        let _ = (xb1, in_xb1);
        let xx = mk_c2(tp.arena_mut(), C_Z32_MUL, vx, vx);
        let in_xx = inst2(&mut tp, r_min, vx, a_inx, vx, a_inx);
        let t2b = { let _h857 = inst3(&mut tp, r_ma, a1, th_ina1, vx, a_inx, b1x, in_b1x); let _h858 = { let _h15 = tp.refl(a1); tp.app2_eq(c_mul, _h15, b1x_inner) }; let _h859 = { let _h14 = inst3(&mut tp, r_ma, a1, th_ina1, b1, th_inb1, xx, in_xx); tp.sym(_h14) }; tp.trans_chain(&[_h857, _h858, _h859]) };
        let term2 = { let _h12 = inst3(&mut tp, r_dl, a1x, in_a1x, b0, th_inb0, b1x, in_b1x); let _h13 = tp.app2_eq(c_add, t2a, t2b); tp.trans(_h12, _h13) };

        let a0b1_x = mk_c2(tp.arena_mut(), C_Z32_MUL, a0b1, vx);
        let in_a0b1_x = inst2(&mut tp, r_min, a0b1, in_a0b1, vx, a_inx);
        let a1b0_x = mk_c2(tp.arena_mut(), C_Z32_MUL, a1b0, vx);
        let in_a1b0_x = inst2(&mut tp, r_min, a1b0, in_a1b0, vx, a_inx);
        let w2_xx = mk_c2(tp.arena_mut(), C_Z32_MUL, w2, xx);
        let in_w2_xx = inst2(&mut tp, r_min, w2, in_w2, xx, in_xx);
        let t2_sum = mk_c2(tp.arena_mut(), C_Z32_ADD, a1b0_x, w2_xx);
        let in_t2_sum = inst2(&mut tp, r_ain, a1b0_x, in_a1b0_x, w2_xx, in_w2_xx);
        let mid_sum = mk_c2(tp.arena_mut(), C_Z32_ADD, a0b1_x, a1b0_x);
        let in_mid_sum = inst2(&mut tp, r_ain, a0b1_x, in_a0b1_x, a1b0_x, in_a1b0_x);

        // `(w0 + a0b1*x) + (a1b0*x + w2*xx) = (w0 + (a0b1 + a1b0)*x) + w2*xx`
        let reassoc = { let _h1329 = inst3(&mut tp, r_aassoc, w0, in_w0, a0b1_x, in_a0b1_x, t2_sum, in_t2_sum); let _h1330 = { let _h855 = tp.refl(w0); let _h856 = { let _h11 = inst3(&mut tp, r_aassoc, a0b1_x, in_a0b1_x, a1b0_x, in_a1b0_x, w2_xx, in_w2_xx); tp.sym(_h11) }; tp.app2_eq(c_add, _h855, _h856) }; let _h1331 = { let _h10 = inst3(&mut tp, r_aassoc, w0, in_w0, mid_sum, in_mid_sum, w2_xx, in_w2_xx); tp.sym(_h10) }; let _h1332 = { let _h1245 = { let _h853 = tp.refl(w0); let _h854 = { let _h9 = inst3(&mut tp, r_dr, a0b1, in_a0b1, a1b0, in_a1b0, vx, a_inx); tp.sym(_h9) }; tp.app2_eq(c_add, _h853, _h854) }; let _h1246 = tp.refl(w2_xx); tp.app2_eq(c_add, _h1245, _h1246) }; tp.trans_chain(&[_h1329, _h1330, _h1331, _h1332]) };

        let eq = { let _h848 = tp.beta(out_lam, vx); let _h849 = { let _h7 = inst1(&mut tp, f_all, vx, a_inx); let _h8 = inst1(&mut tp, g_all, vx, a_inx); tp.app2_eq(c_mul, _h7, _h8) }; let _h850 = inst3(&mut tp, r_dr, a0, th_ina0, a1x, in_a1x, g_lin, in_glin); let _h851 = tp.app2_eq(c_add, term1, term2); let _h852 = { let _h6 = tp.inst_term(r_qe, vec![(0, u, w0), (1, u, w1), (2, u, w2), (3, u, vx)]); tp.sym(_h6) }; tp.trans_chain(&[_h848, _h849, _h850, _h851, reassoc, _h852]) };

        let all_x = { let _h5 = tp.disch(&logic, in_x, eq); tp.forall_intro(&logic, 6, u, _h5) };
        let mem = intro_in_quad(&mut tp, r_inq, out_lam, w0, in_w0, w1, in_w1, w2, in_w2, all_x);
        let ex_g1 = mk_c_exists(tp.arena_mut(), 5, u, hg_body);
        let dg1 = { let _h4 = tp.assume(ex_g1); tp.exists_elim(&logic, _h4, 5, u, mem) };
        let dg0 = tp.exists_elim(&logic, ex_g, 4, u, dg1);
        let ex_f1 = mk_c_exists(tp.arena_mut(), 3, u, hf_body);
        let df1 = { let _h3 = tp.assume(ex_f1); tp.exists_elim(&logic, _h3, 3, u, dg0) };
        let df0 = tp.exists_elim(&logic, ex_f, 2, u, df1);
        let goal = tp.disch_many(&logic, &[h_f, h_g], df0);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    Ok(QuadZ32DeciderHashes {
        logic,
        in_z32_def,
        in_z32_packed,
        z32_cases,
        z32_ind,
        z32_add_def,
        z32_add_unfold,
        z32_sub_def,
        z32_sub_unfold,
        z32_mul_def,
        z32_mul_unfold,
        z32_neg_def,
        z32_neg_unfold,
        z32_suc_def,
        z32_suc_unfold,
        z32_tri_def,
        z32_tri_unfold,
        quad_eval_z32_def,
        quad_eval_z32_unfold,
        quad_interp_z32_def,
        quad_interp_z32_unfold,
        z32_suc_in,
        z32_neg_in,
        z32_tri_in,
        z32_add_zero_r,
        z32_add_zero_l,
        z32_add_suc_r,
        z32_add_in,
        z32_add_suc_l,
        z32_add_comm,
        z32_add_assoc,
        z32_add_neg_r,
        z32_sub_eq_add_neg,
        z32_sub_in,
        z32_sub_cancel_add,
        z32_mul_zero_r,
        z32_mul_zero_l,
        z32_mul_one_r,
        z32_mul_suc_r,
        z32_mul_in,
        z32_mul_suc_l,
        z32_mul_comm,
        z32_mul_distrib_l,
        z32_mul_distrib_r,
        z32_mul_assoc,
        z32_tri_double,
        equiv_z32_def,
        equiv_z32_unfold,
        in_lin_z32_def,
        in_lin_z32_unfold,
        in_quad_z32_def,
        in_quad_z32_unfold,
        agrees_012_z32_def,
        agrees_012_z32_unfold,
        quad_interp_z32,
        quad_poly_mod32_sound,
        quad_poly_mod32_canon_sound,
        lin_z32_const,
        lin_z32_id,
        lin_z32_add,
        lin_z32_sub,
        lin_z32_scale,
        lin_to_quad_z32,
        quad_z32_canonical,
        quad_z32_add,
        quad_z32_sub,
        quad_z32_scale,
        quad_z32_mul_lin_lin,
    })
}

// ============================================================================
// Section 3: Combined Entry Point & Expected Soundness Conclusion Hashes
// ============================================================================

/// Admits all PR-29 certified decision-procedure theories (Fragment 1 `xor_affine_bv8`,
/// Fragment 2 `quad_poly_mod32`, and Fragment 3 `mask_xor_bv8`) idempotently into `Core`.
pub fn admit_decider_theories(core: &mut Core) -> Result<DeciderTheoryHashes, CoreError> {
    let bv8 = admit_bv8_decider_theory(core)?;
    let quad_z32 = admit_quad_z32_decider_theory(core)?;
    Ok(DeciderTheoryHashes { bv8, quad_z32 })
}

/// Canonical conclusion term for a soundness theorem of shape:
/// `∀ p q : dom_ty -> dom_ty. (IN_F p ∧ (IN_F q ∧ CHECK_C p q)) ==> EQUIV_F p q`.
pub fn mk_fragment_soundness_concl(
    a: &mut HolArena,
    dom_ty: TypeId,
    in_frag_cid: u32,
    check_cond_cid: u32,
    equiv_cid: u32,
) -> TermId {
    let ft = a.ty_fun(dom_ty, dom_ty);
    let vp = a.mk_fvar(0, ft);
    let vq = a.mk_fvar(1, ft);
    let hyp = { let _h846 = mk_c1(a, in_frag_cid, vp); let _h847 = { let _h1 = mk_c1(a, in_frag_cid, vq); let _h2 = mk_c2(a, check_cond_cid, vp, vq); mk_c_and(a, _h1, _h2) }; mk_c_and(a, _h846, _h847) };
    let imp = { let _h0 = mk_c2(a, equiv_cid, vp, vq); mk_c_imp(a, hyp, _h0) };
    mk_forall_many(a, &[(0, ft), (1, ft)], imp)
}

/// Computes the exact expected canonical conclusion hash for Fragment 1's soundness theorem.
pub fn expected_xor_affine_bv8_sound_hash() -> Result<Hash, holw_core::hol::HolError> {
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let t8 = ty_bit8(&mut a);
    let concl = mk_fragment_soundness_concl(
        &mut a,
        t8,
        C_IN_XOR_AFFINE_BV8,
        C_AGREES_XOR_BASIS_BV8,
        C_EQUIV_BV8,
    );
    hash_thm_concl(&a, concl)
}

/// Computes the exact expected canonical conclusion hash for Fragment 2's soundness theorem.
pub fn expected_quad_poly_mod32_sound_hash() -> Result<Hash, holw_core::hol::HolError> {
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let u = a.ty_u32();
    let concl =
        mk_fragment_soundness_concl(&mut a, u, C_IN_QUAD_Z32, C_AGREES_012_Z32, C_EQUIV_Z32);
    hash_thm_concl(&a, concl)
}

/// Computes the exact expected canonical conclusion hash for Fragment 3's soundness theorem.
pub fn expected_mask_xor_bv8_sound_hash() -> Result<Hash, holw_core::hol::HolError> {
    let mut a = TheoryArena::new();
    register_decider_sigs(&mut a);
    let t8 = ty_bit8(&mut a);
    let concl = mk_fragment_soundness_concl(
        &mut a,
        t8,
        C_IN_MASK_XOR_BV8,
        C_AGREES_EXTREMAL_BV8,
        C_EQUIV_BV8,
    );
    hash_thm_concl(&a, concl)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use super::{
        admit_decider_theories, expected_mask_xor_bv8_sound_hash,
        expected_quad_poly_mod32_sound_hash, expected_xor_affine_bv8_sound_hash,
    };

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn decider_theories_admit_idempotently_and_replay_from_genesis() {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_theories_deciders_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);

        let mut core = Core::open(&dir).expect("open cas");
        let h1 = admit_decider_theories(&mut core).expect("admit decider theories");
        let h2 = admit_decider_theories(&mut core).expect("idempotent decider theories");
        assert_eq!(h1, h2);

        assert_eq!(
            h1.bv8.xor_affine_bv8_sound,
            expected_xor_affine_bv8_sound_hash().expect("hash f1")
        );
        assert_eq!(
            h1.quad_z32.quad_poly_mod32_sound,
            expected_quad_poly_mod32_sound_hash().expect("hash f2")
        );
        assert_eq!(
            h1.bv8.mask_xor_bv8_sound,
            expected_mask_xor_bv8_sound_hash().expect("hash f3")
        );

        for entry in core.entries() {
            assert_eq!(
                entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
                0,
                "entry {} used forbidden axioms 0x{:x}",
                entry.entry_id,
                entry.used_axioms
            );
            let thm = core
                .kernel()
                .get_thm(&entry.thm_hash)
                .expect("theorem present");
            assert!(
                thm.hyps.is_empty(),
                "entry {} has open hypotheses",
                entry.entry_id
            );
        }

        let replayed = Core::replay(&dir).expect("replay decider theories from genesis");
        assert_eq!(replayed.entries().len(), core.entries().len());
        assert!(replayed.by_thm(&h1.bv8.xor_affine_bv8_sound).is_some());
        assert!(replayed.by_thm(&h1.bv8.xor_affine_bv8_canon_sound).is_some());
        assert!(replayed.by_thm(&h1.bv8.mask_xor_bv8_sound).is_some());
        assert!(replayed.by_thm(&h1.bv8.impostor_eq3_not_xor_affine).is_some());
        assert!(replayed.by_thm(&h1.bv8.undersized_no_e3_not_sound).is_some());
        assert!(replayed.by_thm(&h1.quad_z32.quad_poly_mod32_sound).is_some());
        assert!(replayed.by_thm(&h1.quad_z32.quad_poly_mod32_canon_sound).is_some());

        let _ = fs::remove_dir_all(&dir);
    }
}
