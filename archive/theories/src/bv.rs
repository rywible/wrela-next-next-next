//! Pure `0x07` fixed-width bitvectors (`Bv8`, `Bv32`, `Bv64`, `Bv128`),
//! modular arithmetic, bitwise operations, comparisons, little-endian byte
//! pack/unpack (`u32_to_le4`, `le4_to_u32`, `u64_to_le8`, `le8_to_u64`),
//! and categorical uniqueness of `Bv32` up to ring-and-order isomorphism
//! (`archive/theories/src/bv.rs`, ID block `0x3013_xxxx`).
//!
//! Every type is constructed via witnessed `DefType` over `Nat`, every
//! operation via conservative `DefConst`, and every theorem replays with
//! `used_axioms <= 0x07` and zero panicking constructs in non-test code.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId, CONST_CHOICE};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, C_AND};

use crate::godel_switch::{
    mk_nat_add, mk_nat_bit0, mk_nat_bit1, mk_nat_div, mk_nat_le, mk_nat_lt, mk_nat_mod,
    mk_nat_mul, mk_nat_numeral, mk_nat_rec, mk_nat_sub, NatArithHashes, C_NAT_ADD, C_NAT_LE,
    C_NAT_LT, C_NAT_MOD, C_NAT_MUL,
};
use crate::logic::{
    dest_app, mk_app2, mk_c_cond, mk_c_exists, mk_c_forall, mk_c_not, mk_c_or, mk_fst, mk_lam,
    mk_lam_many, mk_pair, mk_snd, ty_pair, Step, TheoryArena, TypeBijectionHashes, C_OR, C_PAIR,
};
use crate::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat, C_NAT_SUC};
use crate::proof_combinators::{
    admit_def_const_safe, admit_factored_thm, admit_proof_combinators, admit_subtype_def_type,
    admit_unfold_safe, register_proof_combinator_sigs, CombError, CombProof, ProofCombinatorHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3013_0000..=0x3013_FFFF`)
// ============================================================================

pub const C_NAT_POW2: u32 = 0x3013_0001;
pub const C_NAT_BIT_AT: u32 = 0x3013_0002;
pub const C_NAT_BITWISE: u32 = 0x3013_0003;
pub const C_BOOL_XOR: u32 = 0x3013_0004;
pub const C_ITER_STEP: u32 = 0x3013_0005;

pub const C_BV8_MOD: u32 = 0x3013_0008;
pub const C_BV32_MOD: u32 = 0x3013_0009;
pub const C_BV64_MOD: u32 = 0x3013_000A;
pub const C_BV128_MOD: u32 = 0x3013_000B;

// Bv8 (byte)
pub const TY_BV8: u32 = 0x3013_0010;
pub const C_IS_BV8_REP: u32 = 0x3013_0011;
pub const C_ABS_BV8: u32 = 0x3013_0012;
pub const C_REP_BV8: u32 = 0x3013_0013;
pub const C_BV8_OF_NAT: u32 = 0x3013_0014;
pub const C_BV8_ZERO: u32 = 0x3013_0015;
pub const C_BV8_ONE: u32 = 0x3013_0016;
pub const C_BV8_ADD: u32 = 0x3013_0017;
pub const C_BV8_SUB: u32 = 0x3013_0018;
pub const C_BV8_MUL: u32 = 0x3013_0019;
pub const C_BV8_DIVU: u32 = 0x3013_001A;
pub const C_BV8_MODU: u32 = 0x3013_001B;
pub const C_BV8_AND: u32 = 0x3013_001C;
pub const C_BV8_OR: u32 = 0x3013_001D;
pub const C_BV8_XOR: u32 = 0x3013_001E;
pub const C_BV8_SHL: u32 = 0x3013_001F;
pub const C_BV8_SHRU: u32 = 0x3013_0020;
pub const C_BV8_EQ: u32 = 0x3013_0021;
pub const C_BV8_LTU: u32 = 0x3013_0022;

// Bv32
pub const TY_BV32: u32 = 0x3013_0030;
pub const C_IS_BV32_REP: u32 = 0x3013_0031;
pub const C_ABS_BV32: u32 = 0x3013_0032;
pub const C_REP_BV32: u32 = 0x3013_0033;
pub const C_BV32_OF_NAT: u32 = 0x3013_0034;
pub const C_BV32_ZERO: u32 = 0x3013_0035;
pub const C_BV32_ONE: u32 = 0x3013_0036;
pub const C_BV32_SUC: u32 = 0x3013_0037;
pub const C_BV32_ADD: u32 = 0x3013_0038;
pub const C_BV32_SUB: u32 = 0x3013_0039;
pub const C_BV32_MUL: u32 = 0x3013_003A;
pub const C_BV32_DIVU: u32 = 0x3013_003B;
pub const C_BV32_MODU: u32 = 0x3013_003C;
pub const C_BV32_AND: u32 = 0x3013_003D;
pub const C_BV32_OR: u32 = 0x3013_003E;
pub const C_BV32_XOR: u32 = 0x3013_003F;
pub const C_BV32_SHL: u32 = 0x3013_0040;
pub const C_BV32_SHRU: u32 = 0x3013_0041;
pub const C_BV32_EQ: u32 = 0x3013_0042;
pub const C_BV32_LTU: u32 = 0x3013_0043;

// Bv64
pub const TY_BV64: u32 = 0x3013_0050;
pub const C_IS_BV64_REP: u32 = 0x3013_0051;
pub const C_ABS_BV64: u32 = 0x3013_0052;
pub const C_REP_BV64: u32 = 0x3013_0053;
pub const C_BV64_OF_NAT: u32 = 0x3013_0054;
pub const C_BV64_ZERO: u32 = 0x3013_0055;
pub const C_BV64_ONE: u32 = 0x3013_0056;
pub const C_BV64_ADD: u32 = 0x3013_0057;
pub const C_BV64_SUB: u32 = 0x3013_0058;
pub const C_BV64_MUL: u32 = 0x3013_0059;
pub const C_BV64_DIVU: u32 = 0x3013_005A;
pub const C_BV64_MODU: u32 = 0x3013_005B;
pub const C_BV64_AND: u32 = 0x3013_005C;
pub const C_BV64_OR: u32 = 0x3013_005D;
pub const C_BV64_XOR: u32 = 0x3013_005E;
pub const C_BV64_SHL: u32 = 0x3013_005F;
pub const C_BV64_SHRU: u32 = 0x3013_0060;
pub const C_BV64_EQ: u32 = 0x3013_0061;
pub const C_BV64_LTU: u32 = 0x3013_0062;

// Bv128
pub const TY_BV128: u32 = 0x3013_0070;
pub const C_IS_BV128_REP: u32 = 0x3013_0071;
pub const C_ABS_BV128: u32 = 0x3013_0072;
pub const C_REP_BV128: u32 = 0x3013_0073;
pub const C_BV128_OF_NAT: u32 = 0x3013_0074;
pub const C_BV128_ZERO: u32 = 0x3013_0075;
pub const C_BV128_ONE: u32 = 0x3013_0076;
pub const C_BV128_ADD: u32 = 0x3013_0077;
pub const C_BV128_SUB: u32 = 0x3013_0078;
pub const C_BV128_MUL: u32 = 0x3013_0079;
pub const C_BV128_DIVU: u32 = 0x3013_007A;
pub const C_BV128_MODU: u32 = 0x3013_007B;
pub const C_BV128_AND: u32 = 0x3013_007C;
pub const C_BV128_OR: u32 = 0x3013_007D;
pub const C_BV128_XOR: u32 = 0x3013_007E;
pub const C_BV128_SHL: u32 = 0x3013_007F;
pub const C_BV128_SHRU: u32 = 0x3013_0080;
pub const C_BV128_EQ: u32 = 0x3013_0081;
pub const C_BV128_LTU: u32 = 0x3013_0082;

// Little-endian byte pack/unpack
pub const C_U32_TO_LE4: u32 = 0x3013_0090;
pub const C_LE4_TO_U32: u32 = 0x3013_0091;
pub const C_U64_TO_LE8: u32 = 0x3013_0092;
pub const C_LE8_TO_U64: u32 = 0x3013_0093;

// Categorical Bv32 model characterization
pub const C_IS_BV32_MODEL: u32 = 0x3013_00A0;

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BvWidthHashes {
    pub mod_def: Hash,
    pub mod_pos: Hash,
    pub is_rep_def: Hash,
    pub is_rep_unfold: Hash,
    pub bij: TypeBijectionHashes,
    pub of_nat_def: Hash,
    pub of_nat_unfold: Hash,
    pub zero_def: Hash,
    pub one_def: Hash,
    pub add_def: Hash,
    pub add_unfold: Hash,
    pub sub_def: Hash,
    pub sub_unfold: Hash,
    pub mul_def: Hash,
    pub mul_unfold: Hash,
    pub divu_def: Hash,
    pub divu_unfold: Hash,
    pub modu_def: Hash,
    pub modu_unfold: Hash,
    pub and_def: Hash,
    pub and_unfold: Hash,
    pub or_def: Hash,
    pub or_unfold: Hash,
    pub xor_def: Hash,
    pub xor_unfold: Hash,
    pub shl_def: Hash,
    pub shl_unfold: Hash,
    pub shru_def: Hash,
    pub shru_unfold: Hash,
    pub eq_def: Hash,
    pub eq_unfold: Hash,
    pub ltu_def: Hash,
    pub ltu_unfold: Hash,

    // Proved algebraic & shift identities
    pub rep_lt_mod: Hash,
    pub rep_of_nat: Hash,
    pub of_nat_rep: Hash,
    pub rep_zero: Hash,
    pub add_comm: Hash,
    pub add_zero_r: Hash,
    pub add_assoc: Hash,
    pub sub_add_cancel: Hash,
    pub add_sub_cancel: Hash,
    pub mul_comm: Hash,
    pub mul_one_r: Hash,
    pub mul_assoc: Hash,
    pub shl_mask: Hash,
    pub shru_mask: Hash,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BvTheoryHashes {
    pub pc: ProofCombinatorHashes,

    pub pow2_def: Hash,
    pub pow2_unfold: Hash,
    pub pow2_zero: Hash,
    pub pow2_suc: Hash,
    pub pow2_pos: Hash,
    pub pow2_add: Hash,
    pub nat_lt_pow2: Hash,
    pub bit_at_def: Hash,
    pub bit_at_unfold: Hash,
    pub bool_xor_def: Hash,
    pub bool_xor_unfold: Hash,
    pub nat_bitwise_def: Hash,
    pub nat_bitwise_unfold: Hash,
    pub iter_step_def: Hash,
    pub iter_step_unfold: Hash,
    pub iter_step_zero: Hash,
    pub iter_step_suc: Hash,

    pub nat_mod_mod: Hash,
    pub nat_mod_add_l: Hash,
    pub nat_mod_add_r: Hash,
    pub nat_mod_add_self: Hash,
    pub nat_div_lt_of_lt_mul: Hash,
    pub nat_mul_add_lt: Hash,
    pub bv32_mod_eq_b4: Hash,
    pub bv64_mod_eq_u32_sq: Hash,

    pub bv8: BvWidthHashes,
    pub bv32: BvWidthHashes,
    pub bv64: BvWidthHashes,
    pub bv128: BvWidthHashes,

    // Bv32 successor & categorical uniqueness up to isomorphism
    pub bv32_suc_def: Hash,
    pub bv32_suc_unfold: Hash,
    pub bv32_iter_step_eq_of_nat: Hash,
    pub is_bv32_model_def: Hash,
    pub is_bv32_model_unfold: Hash,
    pub bv32_is_model: Hash,
    pub bv32_unique_up_to_iso: Hash,

    // Little-endian byte pack/unpack defs & round-trips
    pub u32_to_le4_def: Hash,
    pub u32_to_le4_unfold: Hash,
    pub le4_to_u32_def: Hash,
    pub le4_to_u32_unfold: Hash,
    pub u64_to_le8_def: Hash,
    pub u64_to_le8_unfold: Hash,
    pub le8_to_u64_def: Hash,
    pub le8_to_u64_unfold: Hash,
    pub le4_to_u32_u32_to_le4: Hash,
    pub u32_to_le4_le4_to_u32: Hash,
    pub le8_to_u64_u64_to_le8: Hash,
    pub u64_to_le8_le8_to_u64: Hash,
}

// ============================================================================
// Width Descriptor Table
// ============================================================================

#[derive(Clone, Copy)]
struct WidthIds {
    bits: u32,
    mod_c: u32,
    ty_id: u32,
    is_rep: u32,
    abs_id: u32,
    rep_id: u32,
    of_nat: u32,
    zero: u32,
    one: u32,
    add: u32,
    sub: u32,
    mul: u32,
    divu: u32,
    modu: u32,
    and: u32,
    or: u32,
    xor: u32,
    shl: u32,
    shru: u32,
    eq: u32,
    ltu: u32,
}

const W_BV8: WidthIds = WidthIds {
    bits: 8,
    mod_c: C_BV8_MOD,
    ty_id: TY_BV8,
    is_rep: C_IS_BV8_REP,
    abs_id: C_ABS_BV8,
    rep_id: C_REP_BV8,
    of_nat: C_BV8_OF_NAT,
    zero: C_BV8_ZERO,
    one: C_BV8_ONE,
    add: C_BV8_ADD,
    sub: C_BV8_SUB,
    mul: C_BV8_MUL,
    divu: C_BV8_DIVU,
    modu: C_BV8_MODU,
    and: C_BV8_AND,
    or: C_BV8_OR,
    xor: C_BV8_XOR,
    shl: C_BV8_SHL,
    shru: C_BV8_SHRU,
    eq: C_BV8_EQ,
    ltu: C_BV8_LTU,
};

const W_BV32: WidthIds = WidthIds {
    bits: 32,
    mod_c: C_BV32_MOD,
    ty_id: TY_BV32,
    is_rep: C_IS_BV32_REP,
    abs_id: C_ABS_BV32,
    rep_id: C_REP_BV32,
    of_nat: C_BV32_OF_NAT,
    zero: C_BV32_ZERO,
    one: C_BV32_ONE,
    add: C_BV32_ADD,
    sub: C_BV32_SUB,
    mul: C_BV32_MUL,
    divu: C_BV32_DIVU,
    modu: C_BV32_MODU,
    and: C_BV32_AND,
    or: C_BV32_OR,
    xor: C_BV32_XOR,
    shl: C_BV32_SHL,
    shru: C_BV32_SHRU,
    eq: C_BV32_EQ,
    ltu: C_BV32_LTU,
};

const W_BV64: WidthIds = WidthIds {
    bits: 64,
    mod_c: C_BV64_MOD,
    ty_id: TY_BV64,
    is_rep: C_IS_BV64_REP,
    abs_id: C_ABS_BV64,
    rep_id: C_REP_BV64,
    of_nat: C_BV64_OF_NAT,
    zero: C_BV64_ZERO,
    one: C_BV64_ONE,
    add: C_BV64_ADD,
    sub: C_BV64_SUB,
    mul: C_BV64_MUL,
    divu: C_BV64_DIVU,
    modu: C_BV64_MODU,
    and: C_BV64_AND,
    or: C_BV64_OR,
    xor: C_BV64_XOR,
    shl: C_BV64_SHL,
    shru: C_BV64_SHRU,
    eq: C_BV64_EQ,
    ltu: C_BV64_LTU,
};

const W_BV128: WidthIds = WidthIds {
    bits: 128,
    mod_c: C_BV128_MOD,
    ty_id: TY_BV128,
    is_rep: C_IS_BV128_REP,
    abs_id: C_ABS_BV128,
    rep_id: C_REP_BV128,
    of_nat: C_BV128_OF_NAT,
    zero: C_BV128_ZERO,
    one: C_BV128_ONE,
    add: C_BV128_ADD,
    sub: C_BV128_SUB,
    mul: C_BV128_MUL,
    divu: C_BV128_DIVU,
    modu: C_BV128_MODU,
    and: C_BV128_AND,
    or: C_BV128_OR,
    xor: C_BV128_XOR,
    shl: C_BV128_SHL,
    shru: C_BV128_SHRU,
    eq: C_BV128_EQ,
    ltu: C_BV128_LTU,
};

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_bv8(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_BV8, Vec::new())
}
pub fn ty_bv32(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_BV32, Vec::new())
}
pub fn ty_bv64(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_BV64, Vec::new())
}
pub fn ty_bv128(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_BV128, Vec::new())
}
pub fn ty_byte4(a: &mut HolArena) -> TypeId {
    let b8 = ty_bv8(a);
    let p2 = ty_pair(a, b8, b8);
    let p3 = ty_pair(a, b8, p2);
    ty_pair(a, b8, p3)
}
pub fn ty_byte8(a: &mut HolArena) -> TypeId {
    let b4 = ty_byte4(a);
    ty_pair(a, b4, b4)
}

pub fn mk_nat_pow2(a: &mut HolArena, k: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_POW2);
    a.mk_app(c, k)
}
pub fn mk_iter_step(a: &mut HolArena, ty: TypeId, z: TermId, s: TermId, n: TermId) -> TermId {
    let c = a.mk_const(C_ITER_STEP, vec![ty]);
    let cz = a.mk_app(c, z);
    let czs = a.mk_app(cz, s);
    a.mk_app(czs, n)
}
pub fn mk_bv8_of_nat(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_BV8_OF_NAT);
    a.mk_app(c, n)
}
pub fn mk_bv8_rep(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_REP_BV8);
    a.mk_app(c, x)
}
pub fn mk_bv8_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_BV8_ZERO)
}
pub fn mk_bv32_of_nat(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_BV32_OF_NAT);
    a.mk_app(c, n)
}
pub fn mk_bv32_rep(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_REP_BV32);
    a.mk_app(c, x)
}
pub fn mk_bv32_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_BV32_ZERO)
}
pub fn mk_bv32_suc(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_BV32_SUC);
    a.mk_app(c, x)
}
pub fn mk_bv32_add(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV32_ADD);
    mk_app2(a, c, x, y)
}
pub fn mk_bv32_mul(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV32_MUL);
    mk_app2(a, c, x, y)
}
pub fn mk_bv64_of_nat(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_OF_NAT);
    a.mk_app(c, n)
}
pub fn mk_bv64_rep(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_REP_BV64);
    a.mk_app(c, x)
}
pub fn mk_u32_to_le4(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_U32_TO_LE4);
    a.mk_app(c, x)
}
pub fn mk_le4_to_u32(a: &mut HolArena, t: TermId) -> TermId {
    let c = a.mk_const0(C_LE4_TO_U32);
    a.mk_app(c, t)
}
pub fn mk_u64_to_le8(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_U64_TO_LE8);
    a.mk_app(c, x)
}
pub fn mk_le8_to_u64(a: &mut HolArena, t: TermId) -> TermId {
    let c = a.mk_const0(C_LE8_TO_U64);
    a.mk_app(c, t)
}

fn register_width_sigs(a: &mut TheoryArena, w: WidthIds) {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    a.consts
        .entry(w.mod_c)
        .or_insert(ConstSig { ty_arity: 0, ty: nat });
    a.type_arities.entry(w.ty_id).or_insert(0);
    let bty = a.ty_app(w.ty_id, Vec::new());
    let nb = a.ty_fun(nat, b);
    let n_bty = a.ty_fun(nat, bty);
    let bty_n = a.ty_fun(bty, nat);
    let bty_bty = a.ty_fun(bty, bty);
    let bin_ty = a.ty_fun(bty, bty_bty);
    let cmp_ty = {
        let t = a.ty_fun(bty, b);
        a.ty_fun(bty, t)
    };
    a.consts
        .entry(w.is_rep)
        .or_insert(ConstSig { ty_arity: 0, ty: nb });
    a.consts
        .entry(w.abs_id)
        .or_insert(ConstSig { ty_arity: 0, ty: n_bty });
    a.consts
        .entry(w.rep_id)
        .or_insert(ConstSig { ty_arity: 0, ty: bty_n });
    a.consts
        .entry(w.of_nat)
        .or_insert(ConstSig { ty_arity: 0, ty: n_bty });
    a.consts
        .entry(w.zero)
        .or_insert(ConstSig { ty_arity: 0, ty: bty });
    a.consts
        .entry(w.one)
        .or_insert(ConstSig { ty_arity: 0, ty: bty });
    for cid in [
        w.add, w.sub, w.mul, w.divu, w.modu, w.and, w.or, w.xor, w.shl, w.shru,
    ] {
        a.consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: bin_ty });
    }
    a.consts
        .entry(w.eq)
        .or_insert(ConstSig { ty_arity: 0, ty: cmp_ty });
    a.consts
        .entry(w.ltu)
        .or_insert(ConstSig { ty_arity: 0, ty: cmp_ty });
}

pub fn register_bv_sigs(a: &mut TheoryArena) {
    register_proof_combinator_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let tv0 = a.ty_var(0);
    let n_n = a.ty_fun(nat, nat);
    let n_b = a.ty_fun(nat, b);
    let n_n_b = a.ty_fun(nat, n_b);
    let bb = a.ty_fun(b, b);
    let bbb = a.ty_fun(b, bb);
    let bw_ty = {
        let t1 = a.ty_fun(nat, nat);
        let t2 = a.ty_fun(nat, t1);
        let t3 = a.ty_fun(nat, t2);
        a.ty_fun(bbb, t3)
    };
    let iter_ty = {
        let a_a = a.ty_fun(tv0, tv0);
        let n_a = a.ty_fun(nat, tv0);
        let f_na = a.ty_fun(a_a, n_a);
        a.ty_fun(tv0, f_na)
    };

    a.consts
        .entry(C_NAT_POW2)
        .or_insert(ConstSig { ty_arity: 0, ty: n_n });
    a.consts
        .entry(C_NAT_BIT_AT)
        .or_insert(ConstSig { ty_arity: 0, ty: n_n_b });
    a.consts
        .entry(C_BOOL_XOR)
        .or_insert(ConstSig { ty_arity: 0, ty: bbb });
    a.consts
        .entry(C_NAT_BITWISE)
        .or_insert(ConstSig { ty_arity: 0, ty: bw_ty });
    a.consts
        .entry(C_ITER_STEP)
        .or_insert(ConstSig { ty_arity: 1, ty: iter_ty });

    register_width_sigs(a, W_BV8);
    register_width_sigs(a, W_BV32);
    register_width_sigs(a, W_BV64);
    register_width_sigs(a, W_BV128);

    let t32 = ty_bv32(a);
    let t32_32 = a.ty_fun(t32, t32);
    a.consts
        .entry(C_BV32_SUC)
        .or_insert(ConstSig { ty_arity: 0, ty: t32_32 });

    let t64 = ty_bv64(a);
    let b4 = ty_byte4(a);
    let b8 = ty_byte8(a);
    let u32_b4 = a.ty_fun(t32, b4);
    let b4_u32 = a.ty_fun(b4, t32);
    let u64_b8 = a.ty_fun(t64, b8);
    let b8_u64 = a.ty_fun(b8, t64);
    a.consts
        .entry(C_U32_TO_LE4)
        .or_insert(ConstSig { ty_arity: 0, ty: u32_b4 });
    a.consts
        .entry(C_LE4_TO_U32)
        .or_insert(ConstSig { ty_arity: 0, ty: b4_u32 });
    a.consts
        .entry(C_U64_TO_LE8)
        .or_insert(ConstSig { ty_arity: 0, ty: u64_b8 });
    a.consts
        .entry(C_LE8_TO_U64)
        .or_insert(ConstSig { ty_arity: 0, ty: b8_u64 });

    let a_a = a.ty_fun(tv0, tv0);
    let a_a_a = a.ty_fun(tv0, a_a);
    let a_b = a.ty_fun(tv0, b);
    let a_a_b = a.ty_fun(tv0, a_b);
    let mod_ty = {
        let t1 = a.ty_fun(a_a_b, b);
        let t2 = a.ty_fun(a_a_a, t1);
        let t3 = a.ty_fun(a_a_a, t2);
        let t4 = a.ty_fun(a_a, t3);
        a.ty_fun(tv0, t4)
    };
    a.consts
        .entry(C_IS_BV32_MODEL)
        .or_insert(ConstSig { ty_arity: 1, ty: mod_ty });
}

// ============================================================================
// Private Definition RHS Builders
// ============================================================================

fn mk_pow2_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let nat = ty_nat(a);
    let vk = a.mk_fvar(0, nat);
    let _vi = a.mk_fvar(1, nat);
    let vr = a.mk_fvar(2, nat);
    let nz = mk_nat_zero(a);
    let one = mk_nat_suc(a, nz);
    let b0r = mk_nat_bit0(a, vr);
    let step = mk_lam_many(a, &[(1, nat), (2, nat)], b0r);
    let body = mk_nat_rec(a, nat, one, step, vk);
    Ok(mk_lam(a, 0, nat, body))
}

fn mk_bit_at_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let nat = ty_nat(a);
    let vn = a.mk_fvar(0, nat);
    let vi = a.mk_fvar(1, nat);
    let nz = mk_nat_zero(a);
    let one = mk_nat_suc(a, nz);
    let two = mk_nat_suc(a, one);
    let p2i = mk_nat_pow2(a, vi);
    let shifted = mk_nat_div(a, vn, p2i);
    let bit = mk_nat_mod(a, shifted, two);
    let body = a.mk_eq_typed(nat, bit, one);
    Ok(mk_lam_many(a, &[(0, nat), (1, nat)], body))
}

fn mk_bool_xor_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let vp = a.mk_fvar(0, b);
    let vq = a.mk_fvar(1, b);
    let eq = a.mk_eq_typed(b, vp, vq);
    let body = mk_c_not(a, eq);
    Ok(mk_lam_many(a, &[(0, b), (1, b)], body))
}

fn mk_nat_bitwise_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let bb = a.ty_fun(b, b);
    let bbb = a.ty_fun(b, bb);
    let nat = ty_nat(a);
    let vop = a.mk_fvar(0, bbb);
    let vw = a.mk_fvar(1, nat);
    let va = a.mk_fvar(2, nat);
    let vb = a.mk_fvar(3, nat);
    let vi = a.mk_fvar(4, nat);
    let vacc = a.mk_fvar(5, nat);
    let nz = mk_nat_zero(a);
    let bit_c = a.mk_const0(C_NAT_BIT_AT);
    let ba = mk_app2(a, bit_c, va, vi);
    let bb_i = mk_app2(a, bit_c, vb, vi);
    let bres = mk_app2(a, vop, ba, bb_i);
    let p2i = mk_nat_pow2(a, vi);
    let contrib = mk_c_cond(a, nat, bres, p2i, nz);
    let next = mk_nat_add(a, vacc, contrib);
    let step = mk_lam_many(a, &[(4, nat), (5, nat)], next);
    let body = mk_nat_rec(a, nat, nz, step, vw);
    Ok(mk_lam_many(
        a,
        &[(0, bbb), (1, nat), (2, nat), (3, nat)],
        body,
    ))
}

fn mk_iter_step_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let tv0 = a.ty_var(0);
    let nat = ty_nat(a);
    let fty = a.ty_fun(tv0, tv0);
    let vz = a.mk_fvar(0, tv0);
    let vs = a.mk_fvar(1, fty);
    let vn = a.mk_fvar(2, nat);
    let _vk = a.mk_fvar(3, nat);
    let vx = a.mk_fvar(4, tv0);
    let sx = a.mk_app(vs, vx);
    let step = mk_lam_many(a, &[(3, nat), (4, tv0)], sx);
    let body = mk_nat_rec(a, tv0, vz, step, vn);
    Ok(mk_lam_many(a, &[(0, tv0), (1, fty), (2, nat)], body))
}

fn mk_u32_to_le4_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let t32 = ty_bv32(a);
    let b8 = ty_bv8(a);
    let p2 = ty_pair(a, b8, b8);
    let p3 = ty_pair(a, b8, p2);
    let vx = a.mk_fvar(0, t32);
    let b_mod = a.mk_const0(C_BV8_MOD);
    let v = mk_bv32_rep(a, vx);
    let q1 = mk_nat_div(a, v, b_mod);
    let q2 = mk_nat_div(a, q1, b_mod);
    let q3 = mk_nat_div(a, q2, b_mod);
    let b0 = mk_bv8_of_nat(a, v);
    let b1 = mk_bv8_of_nat(a, q1);
    let b2 = mk_bv8_of_nat(a, q2);
    let b3 = mk_bv8_of_nat(a, q3);
    let t23 = mk_pair(a, b8, b8, b2, b3);
    let t123 = mk_pair(a, b8, p2, b1, t23);
    let body = mk_pair(a, b8, p3, b0, t123);
    Ok(mk_lam(a, 0, t32, body))
}

fn mk_le4_to_u32_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b8 = ty_bv8(a);
    let p2 = ty_pair(a, b8, b8);
    let p3 = ty_pair(a, b8, p2);
    let b4 = ty_byte4(a);
    let vt = a.mk_fvar(0, b4);
    let b_mod = a.mk_const0(C_BV8_MOD);
    let __h1 = mk_fst(a, b8, p3, vt);
    let b0 = mk_bv8_rep(a, __h1);
    let t1 = mk_snd(a, b8, p3, vt);
    let __h2 = mk_fst(a, b8, p2, t1);
    let b1 = mk_bv8_rep(a, __h2);
    let t2 = mk_snd(a, b8, p2, t1);
    let __h3 = mk_fst(a, b8, b8, t2);
    let b2 = mk_bv8_rep(a, __h3);
    let __h4 = mk_snd(a, b8, b8, t2);
    let b3 = mk_bv8_rep(a, __h4);
    let __h5 = mk_nat_mul(a, b3, b_mod);
    let e2 = mk_nat_add(a, b2, __h5);
    let __h6 = mk_nat_mul(a, e2, b_mod);
    let e1 = mk_nat_add(a, b1, __h6);
    let __h7 = mk_nat_mul(a, e1, b_mod);
    let e0 = mk_nat_add(a, b0, __h7);
    let body = mk_bv32_of_nat(a, e0);
    Ok(mk_lam(a, 0, b4, body))
}

fn mk_u64_to_le8_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let t64 = ty_bv64(a);
    let b4 = ty_byte4(a);
    let vx = a.mk_fvar(0, t64);
    let m32 = a.mk_const0(C_BV32_MOD);
    let v = mk_bv64_rep(a, vx);
    let __h8 = mk_bv32_of_nat(a, v);
    let lo = mk_u32_to_le4(a, __h8);
    let __h9 = mk_nat_div(a, v, m32);
    let __h10 = mk_bv32_of_nat(a, __h9);
    let hi = mk_u32_to_le4(a, __h10);
    let body = mk_pair(a, b4, b4, lo, hi);
    Ok(mk_lam(a, 0, t64, body))
}

fn mk_le8_to_u64_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b4 = ty_byte4(a);
    let b8 = ty_byte8(a);
    let vt = a.mk_fvar(0, b8);
    let m32 = a.mk_const0(C_BV32_MOD);
    let __h11 = mk_fst(a, b4, b4, vt);
    let __h12 = mk_le4_to_u32(a, __h11);
    let lo = mk_bv32_rep(a, __h12);
    let __h13 = mk_snd(a, b4, b4, vt);
    let __h14 = mk_le4_to_u32(a, __h13);
    let hi = mk_bv32_rep(a, __h14);
    let __h15 = mk_nat_mul(a, hi, m32);
    let val = mk_nat_add(a, lo, __h15);
    let body = mk_bv64_of_nat(a, val);
    Ok(mk_lam(a, 0, b8, body))
}

fn mk_is_bv32_model_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let tv0 = a.ty_var(0);
    let a_a = a.ty_fun(tv0, tv0);
    let a_a_a = a.ty_fun(tv0, a_a);
    let a_b = a.ty_fun(tv0, b);
    let a_a_b = a.ty_fun(tv0, a_b);

    let vz = a.mk_fvar(0, tv0);
    let vs = a.mk_fvar(1, a_a);
    let vadd = a.mk_fvar(2, a_a_a);
    let vmul = a.mk_fvar(3, a_a_a);
    let vlt = a.mk_fvar(4, a_a_b);

    let vx = a.mk_fvar(5, tv0);
    let vy = a.mk_fvar(6, tv0);
    let vm = a.mk_fvar(7, nat);
    let vn = a.mk_fvar(8, nat);
    let m32 = a.mk_const0(C_BV32_MOD);

    let c1 = {
        let lt = mk_nat_lt(a, vn, m32);
        let it = mk_iter_step(a, tv0, vz, vs, vn);
        let eq = a.mk_eq_typed(tv0, it, vx);
        let __h16 = mk_c_and(a, lt, eq);
        let ex = mk_c_exists(a, 8, nat, __h16);
        mk_c_forall(a, 5, tv0, ex)
    };
    let c2 = {
        let ltm = mk_nat_lt(a, vm, m32);
        let ltn = mk_nat_lt(a, vn, m32);
        let itm = mk_iter_step(a, tv0, vz, vs, vm);
        let itn = mk_iter_step(a, tv0, vz, vs, vn);
        let eq_it = a.mk_eq_typed(tv0, itm, itn);
        let eq_mn = a.mk_eq_typed(nat, vm, vn);
        let __h17 = mk_c_imp(a, eq_it, eq_mn);
        let __h18 = mk_c_imp(a, ltn, __h17);
        let imp = mk_c_imp(a, ltm, __h18);
        let __h19 = mk_c_forall(a, 8, nat, imp);
        mk_c_forall(a, 7, nat, __h19)
    };
    let c3 = {
        let itm = mk_iter_step(a, tv0, vz, vs, m32);
        a.mk_eq_typed(tv0, itm, vz)
    };
    let c4 = {
        let axz = mk_app2(a, vadd, vx, vz);
        let __h20 = a.mk_eq_typed(tv0, axz, vx);
        let p1 = mk_c_forall(a, 5, tv0, __h20);
        let sy = a.mk_app(vs, vy);
        let axsy = mk_app2(a, vadd, vx, sy);
        let __h21 = mk_app2(a, vadd, vx, vy);
        let s_axy = a.mk_app(vs, __h21);
        let __h22 = a.mk_eq_typed(tv0, axsy, s_axy);
        let __h23 = mk_c_forall(a, 6, tv0, __h22);
        let p2 = mk_c_forall(
            a,
            5,
            tv0,
            __h23,
        );
        mk_c_and(a, p1, p2)
    };
    let c5 = {
        let mxz = mk_app2(a, vmul, vx, vz);
        let __h24 = a.mk_eq_typed(tv0, mxz, vz);
        let p1 = mk_c_forall(a, 5, tv0, __h24);
        let sy = a.mk_app(vs, vy);
        let mxsy = mk_app2(a, vmul, vx, sy);
        let mxy = mk_app2(a, vmul, vx, vy);
        let rhs = mk_app2(a, vadd, mxy, vx);
        let __h25 = a.mk_eq_typed(tv0, mxsy, rhs);
        let __h26 = mk_c_forall(a, 6, tv0, __h25);
        let p2 = mk_c_forall(
            a,
            5,
            tv0,
            __h26,
        );
        mk_c_and(a, p1, p2)
    };
    let c6 = {
        let ltm = mk_nat_lt(a, vm, m32);
        let ltn = mk_nat_lt(a, vn, m32);
        let itm = mk_iter_step(a, tv0, vz, vs, vm);
        let itn = mk_iter_step(a, tv0, vz, vs, vn);
        let l_cmp = mk_app2(a, vlt, itm, itn);
        let r_cmp = mk_nat_lt(a, vm, vn);
        let eq_c = a.mk_eq_typed(b, l_cmp, r_cmp);
        let __h27 = mk_c_imp(a, ltn, eq_c);
        let imp = mk_c_imp(a, ltm, __h27);
        let __h28 = mk_c_forall(a, 8, nat, imp);
        mk_c_forall(a, 7, nat, __h28)
    };

    let __h29 = mk_c_and(a, c5, c6);
    let __h30 = mk_c_and(a, c4, __h29);
    let __h31 = mk_c_and(a, c3, __h30);
    let __h32 = mk_c_and(a, c2, __h31);
    let body = mk_c_and(
        a,
        c1,
        __h32,
    );
    Ok(mk_lam_many(
        a,
        &[(0, tv0), (1, a_a), (2, a_a_a), (3, a_a_a), (4, a_a_b)],
        body,
    ))
}

// ============================================================================
// Binary Numeral Addition Evaluator (`O(log n)` ProofOps)
// ============================================================================

fn prove_bin_suc(cp: &mut CombProof<'_>, na: &NatArithHashes, n: u128) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let nz = mk_nat_zero(cp.arena_mut());
    if n == 0 {
        let __h33 = mk_nat_suc(cp.arena_mut(), nz);
        let __h34 = mk_nat_bit1(cp.arena_mut(), nz);
        let s = cp.arena_mut().mk_eq_typed(
            nat,
            __h33,
            __h34,
        );
        return Ok(cp.ref_thm(na.nat_suc_zero, s));
    }
    let half = mk_nat_numeral(cp.arena_mut(), n >> 1);
    if (n & 1) == 0 {
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let __h35 = mk_nat_bit0(cp.arena_mut(), v0);
        let __h36 = mk_nat_suc(cp.arena_mut(), __h35);
        let __h37 = mk_nat_bit1(cp.arena_mut(), v0);
        let s = cp.arena_mut().mk_eq_typed(
            nat,
            __h36,
            __h37,
        );
        cp.use_lemma(na.nat_suc_b0, s, vec![], vec![(0, nat, half)])
    } else {
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let __h38 = mk_nat_bit1(cp.arena_mut(), v0);
        let __h39 = mk_nat_suc(cp.arena_mut(), v0);
        let __h40 = mk_nat_suc(cp.arena_mut(), __h38);
        let __h41 = mk_nat_bit0(cp.arena_mut(), __h39);
        let s = cp.arena_mut().mk_eq_typed(
            nat,
            __h40,
            __h41,
        );
        let step1 = cp.use_lemma(na.nat_suc_b1, s, vec![], vec![(0, nat, half)])?;
        let rec = prove_bin_suc(cp, na, n >> 1)?;
        let b0_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_BIT0);
        let step2 = cp.app_eq(b0_c, rec)?;
        cp.trans(step1, step2)
    }
}

fn prove_bin_add(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    a: u128,
    b_val: u128,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    if a == 0 {
        let tb = mk_nat_numeral(cp.arena_mut(), b_val);
        return Ok(cp.nat_add_zero_l(na, tb));
    }
    if b_val == 0 {
        let ta = mk_nat_numeral(cp.arena_mut(), a);
        return Ok(cp.nat_add_zero_r(na, ta));
    }
    let ha = mk_nat_numeral(cp.arena_mut(), a >> 1);
    let hb = mk_nat_numeral(cp.arena_mut(), b_val >> 1);
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let v1 = cp.arena_mut().mk_fvar(1, nat);
    let b0_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_BIT0);
    let b1_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_BIT1);
    let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);

    match (a & 1, b_val & 1) {
        (0, 0) => {
            let __h42 = mk_nat_bit0(cp.arena_mut(), v0);
            let __h43 = mk_nat_bit0(cp.arena_mut(), v1);
            let __h44 = mk_nat_add(cp.arena_mut(), v0, v1);
            let __h45 = mk_nat_add(
                    cp.arena_mut(),
                    __h42,
                    __h43,
                );
            let __h46 = mk_nat_bit0(cp.arena_mut(), __h44);
            let s = cp.arena_mut().mk_eq_typed(
                nat,
                __h45,
                __h46,
            );
            let t1 = cp.use_lemma(na.nat_add_b0_b0, s, vec![], vec![(0, nat, ha), (1, nat, hb)])?;
            let rec = prove_bin_add(cp, na, a >> 1, b_val >> 1)?;
            let t2 = cp.app_eq(b0_c, rec)?;
            cp.trans(t1, t2)
        }
        (0, 1) => {
            let __h47 = mk_nat_bit0(cp.arena_mut(), v0);
            let __h48 = mk_nat_bit1(cp.arena_mut(), v1);
            let __h49 = mk_nat_add(cp.arena_mut(), v0, v1);
            let __h50 = mk_nat_add(
                    cp.arena_mut(),
                    __h47,
                    __h48,
                );
            let __h51 = mk_nat_bit1(cp.arena_mut(), __h49);
            let s = cp.arena_mut().mk_eq_typed(
                nat,
                __h50,
                __h51,
            );
            let t1 = cp.use_lemma(na.nat_add_b0_b1, s, vec![], vec![(0, nat, ha), (1, nat, hb)])?;
            let rec = prove_bin_add(cp, na, a >> 1, b_val >> 1)?;
            let t2 = cp.app_eq(b1_c, rec)?;
            cp.trans(t1, t2)
        }
        (1, 0) => {
            let __h52 = mk_nat_bit1(cp.arena_mut(), v0);
            let __h53 = mk_nat_bit0(cp.arena_mut(), v1);
            let __h54 = mk_nat_add(cp.arena_mut(), v0, v1);
            let __h55 = mk_nat_add(
                    cp.arena_mut(),
                    __h52,
                    __h53,
                );
            let __h56 = mk_nat_bit1(cp.arena_mut(), __h54);
            let s = cp.arena_mut().mk_eq_typed(
                nat,
                __h55,
                __h56,
            );
            let t1 = cp.use_lemma(na.nat_add_b1_b0, s, vec![], vec![(0, nat, ha), (1, nat, hb)])?;
            let rec = prove_bin_add(cp, na, a >> 1, b_val >> 1)?;
            let t2 = cp.app_eq(b1_c, rec)?;
            cp.trans(t1, t2)
        }
        _ => {
            let __h57 = mk_nat_bit1(cp.arena_mut(), v0);
            let __h58 = mk_nat_bit1(cp.arena_mut(), v1);
            let __h59 = mk_nat_add(cp.arena_mut(), v0, v1);
            let __h60 = mk_nat_suc(cp.arena_mut(), __h59);
            let __h61 = mk_nat_add(
                    cp.arena_mut(),
                    __h57,
                    __h58,
                );
            let __h62 = mk_nat_bit0(
                    cp.arena_mut(),
                    __h60,
                );
            let s = cp.arena_mut().mk_eq_typed(
                nat,
                __h61,
                __h62,
            );
            let t1 = cp.use_lemma(na.nat_add_b1_b1, s, vec![], vec![(0, nat, ha), (1, nat, hb)])?;
            let rec = prove_bin_add(cp, na, a >> 1, b_val >> 1)?;
            let s_rec = cp.app_eq(suc_c, rec)?;
            let s_eval = prove_bin_suc(cp, na, (a >> 1) + (b_val >> 1))?;
            let inner = cp.trans(s_rec, s_eval)?;
            let t2 = cp.app_eq(b0_c, inner)?;
            cp.trans(t1, t2)
        }
    }
}

// ============================================================================
// Modular Helper Ref-Instantiators
// ============================================================================

struct ModHelpers {
    pow2_pos: Hash,
    nat_lt_pow2: Hash,
    nat_mod_mod: Hash,
    nat_mod_add_l: Hash,
    nat_mod_add_r: Hash,
    nat_mod_add_self: Hash,
}

fn ref_pow2_pos(cp: &mut CombProof<'_>, pow2_pos: Hash, k: TermId) -> Step {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let nz = mk_nat_zero(cp.arena_mut());
    let p2 = mk_nat_pow2(cp.arena_mut(), v0);
    let s = mk_nat_lt(cp.arena_mut(), nz, p2);
    let r = cp.ref_thm(pow2_pos, s);
    cp.inst_term(r, vec![(0, nat, k)])
}

fn ref_pow2_add(cp: &mut CombProof<'_>, pow2_add: Hash, a: TermId, b_tm: TermId) -> Step {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let v1 = cp.arena_mut().mk_fvar(1, nat);
    let sum = mk_nat_add(cp.arena_mut(), v0, v1);
    let lhs = mk_nat_pow2(cp.arena_mut(), sum);
    let p0 = mk_nat_pow2(cp.arena_mut(), v0);
    let p1 = mk_nat_pow2(cp.arena_mut(), v1);
    let rhs = mk_nat_mul(cp.arena_mut(), p0, p1);
    let s = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = cp.ref_thm(pow2_add, s);
    cp.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)])
}

fn ref_nat_lt_pow2(cp: &mut CombProof<'_>, nat_lt_pow2: Hash, k: TermId) -> Step {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let p2 = mk_nat_pow2(cp.arena_mut(), v0);
    let s = mk_nat_lt(cp.arena_mut(), v0, p2);
    let r = cp.ref_thm(nat_lt_pow2, s);
    cp.inst_term(r, vec![(0, nat, k)])
}

fn ref_mod_mod(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    h: Hash,
    a: TermId,
    m: TermId,
    th_pos: Step,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let v1 = cp.arena_mut().mk_fvar(1, nat);
    let nz = mk_nat_zero(cp.arena_mut());
    let hp = mk_nat_lt(cp.arena_mut(), nz, v1);
    let m0 = mk_nat_mod(cp.arena_mut(), v0, v1);
    let mm0 = mk_nat_mod(cp.arena_mut(), m0, v1);
    let eq = cp.arena_mut().mk_eq_typed(nat, mm0, m0);
    let s = mk_c_imp(cp.arena_mut(), hp, eq);
    let i = cp.use_lemma(h, s, vec![], vec![(0, nat, a), (1, nat, m)])?;
    cp.mp(&pc.na.nl.logic, i, th_pos)
}

#[allow(clippy::too_many_arguments)]
fn ref_mod_add_side(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    h: Hash,
    is_left: bool,
    a: TermId,
    b_tm: TermId,
    m: TermId,
    th_pos: Step,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let v1 = cp.arena_mut().mk_fvar(1, nat);
    let v2 = cp.arena_mut().mk_fvar(2, nat);
    let nz = mk_nat_zero(cp.arena_mut());
    let hp = mk_nat_lt(cp.arena_mut(), nz, v2);
    let lhs = if is_left {
        let m0 = mk_nat_mod(cp.arena_mut(), v0, v2);
        let s1 = mk_nat_add(cp.arena_mut(), m0, v1);
        mk_nat_mod(cp.arena_mut(), s1, v2)
    } else {
        let m1 = mk_nat_mod(cp.arena_mut(), v1, v2);
        let s1 = mk_nat_add(cp.arena_mut(), v0, m1);
        mk_nat_mod(cp.arena_mut(), s1, v2)
    };
    let s01 = mk_nat_add(cp.arena_mut(), v0, v1);
    let rhs = mk_nat_mod(cp.arena_mut(), s01, v2);
    let eq = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let s = mk_c_imp(cp.arena_mut(), hp, eq);
    let i = cp.use_lemma(h, s, vec![], vec![(0, nat, a), (1, nat, b_tm), (2, nat, m)])?;
    cp.mp(&pc.na.nl.logic, i, th_pos)
}

fn ref_mod_add_self(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    h: Hash,
    a: TermId,
    m: TermId,
    th_pos: Step,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let v1 = cp.arena_mut().mk_fvar(1, nat);
    let nz = mk_nat_zero(cp.arena_mut());
    let hp = mk_nat_lt(cp.arena_mut(), nz, v1);
    let sum = mk_nat_add(cp.arena_mut(), v0, v1);
    let lhs = mk_nat_mod(cp.arena_mut(), sum, v1);
    let rhs = mk_nat_mod(cp.arena_mut(), v0, v1);
    let eq = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let s = mk_c_imp(cp.arena_mut(), hp, eq);
    let i = cp.use_lemma(h, s, vec![], vec![(0, nat, a), (1, nat, m)])?;
    cp.mp(&pc.na.nl.logic, i, th_pos)
}

// ============================================================================
// Generic Bitvector Width Admission (`Bv8`, `Bv32`, `Bv64`, `Bv128`)
// ============================================================================

fn admit_bv_width(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    mh: &ModHelpers,
    w: WidthIds,
) -> Result<BvWidthHashes, CombError> {
    let na = &pc.na;
    let l = &na.nl.logic;

    let mod_def = admit_def_const_safe(core, w.mod_c, 0, register_bv_sigs, |a| {
        let bits_tm = mk_nat_numeral(a, u128::from(w.bits));
        Ok(mk_nat_pow2(a, bits_tm))
    })?;
    let mod_pos = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let bits_tm = mk_nat_numeral(cp.arena_mut(), u128::from(w.bits));
        let p2_b = mk_nat_pow2(cp.arena_mut(), bits_tm);
        let mod_tm = cp.arena_mut().mk_const0(w.mod_c);
        let m_def_s = cp.arena_mut().mk_eq_typed(nat, mod_tm, p2_b);
        let m_def = cp.ref_thm(mod_def, m_def_s);
        let p_pos = ref_pow2_pos(cp, mh.pow2_pos, bits_tm);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let r_nz = cp.refl(nz)?;
        let eq = cp.app2_eq(lt_c, r_nz, m_def)?;
        cp.eq_mp_rev(eq, p_pos)
    })?;

    let mk_is_rep_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let m = a.mk_const0(w.mod_c);
        let body = mk_nat_lt(a, vn, m);
        Ok(mk_lam(a, 0, nat, body))
    };
    let is_rep_def = admit_def_const_safe(core, w.is_rep, 0, register_bv_sigs, mk_is_rep_rhs)?;
    let is_rep_unfold = admit_unfold_safe(
        core,
        w.is_rep,
        0,
        is_rep_def,
        |a| vec![ty_nat(a)],
        register_bv_sigs,
        mk_is_rep_rhs,
    )?;

    let bij = admit_subtype_def_type(
        core,
        l,
        w.ty_id,
        0,
        w.abs_id,
        w.rep_id,
        register_bv_sigs,
        |a| Ok((a.mk_const0(w.is_rep), ty_nat(a))),
        |cp| {
            let b = cp.arena().ty_bool();
            let nat = ty_nat(cp.arena_mut());
            let nz = mk_nat_zero(cp.arena_mut());
            let m = cp.arena_mut().mk_const0(w.mod_c);
            let __h63 = mk_nat_lt(cp.arena_mut(), nz, m);
            let th_pos = cp.ref_thm(mod_pos, __h63);
            let is_c = cp.arena_mut().mk_const0(w.is_rep);
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let u_s = {
                let lhs = cp.arena_mut().mk_app(is_c, v0);
                let rhs = mk_nat_lt(cp.arena_mut(), v0, m);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(is_rep_unfold, u_s, vec![], vec![(0, nat, nz)])?;
            cp.eq_mp_rev(u, th_pos)
        },
    )?;

    let mk_of_nat_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let m = a.mk_const0(w.mod_c);
        let abs_c = a.mk_const0(w.abs_id);
        let mn = mk_nat_mod(a, vn, m);
        let __h64 = a.mk_app(abs_c, mn);
        Ok(mk_lam(a, 0, nat, __h64))
    };
    let of_nat_def = admit_def_const_safe(core, w.of_nat, 0, register_bv_sigs, mk_of_nat_rhs)?;
    let of_nat_unfold = admit_unfold_safe(
        core,
        w.of_nat,
        0,
        of_nat_def,
        |a| vec![ty_nat(a)],
        register_bv_sigs,
        mk_of_nat_rhs,
    )?;

    let zero_def = admit_def_const_safe(core, w.zero, 0, register_bv_sigs, |a| {
        let c = a.mk_const0(w.of_nat);
        let nz = mk_nat_zero(a);
        Ok(a.mk_app(c, nz))
    })?;
    let one_def = admit_def_const_safe(core, w.one, 0, register_bv_sigs, |a| {
        let c = a.mk_const0(w.of_nat);
        let nz = mk_nat_zero(a);
        let one = mk_nat_suc(a, nz);
        Ok(a.mk_app(c, one))
    })?;

    let mk_bin_rhs = |a: &mut HolArena,
                      body_fn: &dyn Fn(&mut HolArena, TermId, TermId) -> TermId|
     -> Result<TermId, CombError> {
        let bty = a.ty_app(w.ty_id, Vec::new());
        let vx = a.mk_fvar(0, bty);
        let vy = a.mk_fvar(1, bty);
        let rep_c = a.mk_const0(w.rep_id);
        let rx = a.mk_app(rep_c, vx);
        let ry = a.mk_app(rep_c, vy);
        let body = body_fn(a, rx, ry);
        Ok(mk_lam_many(a, &[(0, bty), (1, bty)], body))
    };
    let arg_tys_2 = |a: &mut HolArena| {
        let bty = a.ty_app(w.ty_id, Vec::new());
        vec![bty, bty]
    };

    let add_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let __h65 = mk_nat_add(a, rx, ry);
            a.mk_app(of, __h65)
        })
    };
    let sub_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let m = a.mk_const0(w.mod_c);
            let __h68 = mk_nat_sub(a, m, ry);
            let __h69 = mk_nat_add(a, rx, __h68);
            a.mk_app(of, __h69)
        })
    };
    let mul_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let __h72 = mk_nat_mul(a, rx, ry);
            a.mk_app(of, __h72)
        })
    };
    let divu_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let __h75 = mk_nat_div(a, rx, ry);
            a.mk_app(of, __h75)
        })
    };
    let modu_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let __h78 = mk_nat_mod(a, rx, ry);
            a.mk_app(of, __h78)
        })
    };
    let and_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let bw = a.mk_const0(C_NAT_BITWISE);
            let op = a.mk_const0(C_AND);
            let bits = mk_nat_numeral(a, u128::from(w.bits));
            let t1 = mk_app2(a, bw, op, bits);
            let __h81 = mk_app2(a, t1, rx, ry);
            a.mk_app(of, __h81)
        })
    };
    let or_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let bw = a.mk_const0(C_NAT_BITWISE);
            let op = a.mk_const0(C_OR);
            let bits = mk_nat_numeral(a, u128::from(w.bits));
            let t1 = mk_app2(a, bw, op, bits);
            let __h84 = mk_app2(a, t1, rx, ry);
            a.mk_app(of, __h84)
        })
    };
    let xor_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let bw = a.mk_const0(C_NAT_BITWISE);
            let op = a.mk_const0(C_BOOL_XOR);
            let bits = mk_nat_numeral(a, u128::from(w.bits));
            let t1 = mk_app2(a, bw, op, bits);
            let __h87 = mk_app2(a, t1, rx, ry);
            a.mk_app(of, __h87)
        })
    };
    let shl_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let bits = mk_nat_numeral(a, u128::from(w.bits));
            let sh = mk_nat_mod(a, ry, bits);
            let p2 = mk_nat_pow2(a, sh);
            let __h90 = mk_nat_mul(a, rx, p2);
            a.mk_app(of, __h90)
        })
    };
    let shru_rhs = |a: &mut HolArena| {
        mk_bin_rhs(a, &|a, rx, ry| {
            let of = a.mk_const0(w.of_nat);
            let bits = mk_nat_numeral(a, u128::from(w.bits));
            let sh = mk_nat_mod(a, ry, bits);
            let p2 = mk_nat_pow2(a, sh);
            let __h93 = mk_nat_div(a, rx, p2);
            a.mk_app(of, __h93)
        })
    };
    let eq_rhs = |a: &mut HolArena| {
        let bty = a.ty_app(w.ty_id, Vec::new());
        let vx = a.mk_fvar(0, bty);
        let vy = a.mk_fvar(1, bty);
        let body = a.mk_eq_typed(bty, vx, vy);
        Ok(mk_lam_many(a, &[(0, bty), (1, bty)], body))
    };
    let ltu_rhs = |a: &mut HolArena| mk_bin_rhs(a, &mk_nat_lt);

    let add_def = admit_def_const_safe(core, w.add, 0, register_bv_sigs, add_rhs)?;
    let add_unfold =
        admit_unfold_safe(core, w.add, 0, add_def, arg_tys_2, register_bv_sigs, add_rhs)?;
    let sub_def = admit_def_const_safe(core, w.sub, 0, register_bv_sigs, sub_rhs)?;
    let sub_unfold =
        admit_unfold_safe(core, w.sub, 0, sub_def, arg_tys_2, register_bv_sigs, sub_rhs)?;
    let mul_def = admit_def_const_safe(core, w.mul, 0, register_bv_sigs, mul_rhs)?;
    let mul_unfold =
        admit_unfold_safe(core, w.mul, 0, mul_def, arg_tys_2, register_bv_sigs, mul_rhs)?;
    let divu_def = admit_def_const_safe(core, w.divu, 0, register_bv_sigs, divu_rhs)?;
    let divu_unfold =
        admit_unfold_safe(core, w.divu, 0, divu_def, arg_tys_2, register_bv_sigs, divu_rhs)?;
    let modu_def = admit_def_const_safe(core, w.modu, 0, register_bv_sigs, modu_rhs)?;
    let modu_unfold =
        admit_unfold_safe(core, w.modu, 0, modu_def, arg_tys_2, register_bv_sigs, modu_rhs)?;
    let and_def = admit_def_const_safe(core, w.and, 0, register_bv_sigs, and_rhs)?;
    let and_unfold =
        admit_unfold_safe(core, w.and, 0, and_def, arg_tys_2, register_bv_sigs, and_rhs)?;
    let or_def = admit_def_const_safe(core, w.or, 0, register_bv_sigs, or_rhs)?;
    let or_unfold =
        admit_unfold_safe(core, w.or, 0, or_def, arg_tys_2, register_bv_sigs, or_rhs)?;
    let xor_def = admit_def_const_safe(core, w.xor, 0, register_bv_sigs, xor_rhs)?;
    let xor_unfold =
        admit_unfold_safe(core, w.xor, 0, xor_def, arg_tys_2, register_bv_sigs, xor_rhs)?;
    let shl_def = admit_def_const_safe(core, w.shl, 0, register_bv_sigs, shl_rhs)?;
    let shl_unfold =
        admit_unfold_safe(core, w.shl, 0, shl_def, arg_tys_2, register_bv_sigs, shl_rhs)?;
    let shru_def = admit_def_const_safe(core, w.shru, 0, register_bv_sigs, shru_rhs)?;
    let shru_unfold =
        admit_unfold_safe(core, w.shru, 0, shru_def, arg_tys_2, register_bv_sigs, shru_rhs)?;
    let eq_def = admit_def_const_safe(core, w.eq, 0, register_bv_sigs, eq_rhs)?;
    let eq_unfold =
        admit_unfold_safe(core, w.eq, 0, eq_def, arg_tys_2, register_bv_sigs, eq_rhs)?;
    let ltu_def = admit_def_const_safe(core, w.ltu, 0, register_bv_sigs, ltu_rhs)?;
    let ltu_unfold =
        admit_unfold_safe(core, w.ltu, 0, ltu_def, arg_tys_2, register_bv_sigs, ltu_rhs)?;

    // `rep_lt_mod`: `REP x < MOD_W`
    let rep_lt_mod = admit_factored_thm(core, register_bv_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let is_c = cp.arena_mut().mk_const0(w.is_rep);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let __h96 = cp.arena_mut().mk_app(is_c, rx);
        let rp = cp.ref_thm(bij.rep_prop, __h96);
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let __h97 = cp.arena_mut().mk_app(is_c, v0);
        let __h98 = mk_nat_lt(cp.arena_mut(), v0, m);
        let u_s = cp.arena_mut().mk_eq_typed(
            b,
            __h97,
            __h98,
        );
        let u = cp.use_lemma(is_rep_unfold, u_s, vec![], vec![(0, nat, rx)])?;
        cp.eq_mp(u, rp)
    })?;

    // `rep_of_nat`: `REP (OF_NAT n) = MOD n MOD_W`
    let rep_of_nat = admit_factored_thm(core, register_bv_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let abs_c = cp.arena_mut().mk_const0(w.abs_id);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let is_c = cp.arena_mut().mk_const0(w.is_rep);
        let mn = mk_nat_mod(cp.arena_mut(), vn, m);

        let __h99 = cp.arena_mut().mk_app(of_c, vn);
        let __h100 = cp.arena_mut().mk_app(abs_c, mn);
        let of_u_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h99,
            __h100,
        );
        let of_u = cp.ref_thm(of_nat_unfold, of_u_s);
        let s1 = cp.app_eq(rep_c, of_u)?;

        let nz = mk_nat_zero(cp.arena_mut());
        let __h101 = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(mod_pos, __h101);
        let mn_lt = cp.nat_mod_lt(na, vn, m, th_pos)?;
        let __h102 = cp.arena_mut().mk_app(is_c, vn);
        let __h103 = mk_nat_lt(cp.arena_mut(), vn, m);
        let u_s = cp.arena_mut().mk_eq_typed(
            b,
            __h102,
            __h103,
        );
        let u = cp.use_lemma(is_rep_unfold, u_s, vec![], vec![(0, nat, mn)])?;
        let is_mn = cp.eq_mp_rev(u, mn_lt)?;

        let ra_s = {
            let lhs = cp.arena_mut().mk_app(is_c, vn);
            let an = cp.arena_mut().mk_app(abs_c, vn);
            let ran = cp.arena_mut().mk_app(rep_c, an);
            let rhs = cp.arena_mut().mk_eq_typed(nat, ran, vn);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let ra = cp.use_lemma(bij.rep_abs, ra_s, vec![], vec![(0, nat, mn)])?;
        let s2 = cp.eq_mp(ra, is_mn)?;
        cp.trans(s1, s2)
    })?;

    // `of_nat_rep`: `OF_NAT (REP x) = x`
    let of_nat_rep = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let abs_c = cp.arena_mut().mk_const0(w.abs_id);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let rx = cp.arena_mut().mk_app(rep_c, vx);

        let of_u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let lhs = cp.arena_mut().mk_app(of_c, v0);
            let __h104 = mk_nat_mod(cp.arena_mut(), v0, m);
            let rhs = cp.arena_mut().mk_app(abs_c, __h104);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let s1 = cp.use_lemma(of_nat_unfold, of_u_s, vec![], vec![(0, nat, rx)])?;
        let __h105 = mk_nat_lt(cp.arena_mut(), rx, m);
        let rx_lt = cp.ref_thm(rep_lt_mod, __h105);
        let mod_rx = cp.nat_mod_of_lt(na, rx, m, rx_lt)?;
        let s2 = cp.app_eq(abs_c, mod_rx)?;
        let __h106 = cp.arena_mut().mk_app(abs_c, rx);
        let ar_s = cp.arena_mut().mk_eq_typed(bty, __h106, vx);
        let s3 = cp.ref_thm(bij.abs_rep, ar_s);
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // `rep_zero`: `REP ZERO = 0`
    let rep_zero = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let nz = mk_nat_zero(cp.arena_mut());
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let z_tm = cp.arena_mut().mk_const0(w.zero);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);

        let __h107 = cp.arena_mut().mk_app(of_c, nz);
        let zd_s = cp.arena_mut().mk_eq_typed(bty, z_tm, __h107);
        let zd = cp.ref_thm(zero_def, zd_s);
        let s1 = cp.app_eq(rep_c, zd)?;
        let ro_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let __h108 = cp.arena_mut().mk_app(of_c, v0);
            let lhs = cp.arena_mut().mk_app(rep_c, __h108);
            let rhs = mk_nat_mod(cp.arena_mut(), v0, m);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let s2 = cp.use_lemma(rep_of_nat, ro_s, vec![], vec![(0, nat, nz)])?;
        let __h109 = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(mod_pos, __h109);
        let s3 = cp.nat_mod_of_lt(na, nz, m, th_pos)?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    let ref_rep_of_nat = |cp: &mut CombProof<'_>, n_tm: TermId| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let __h110 = cp.arena_mut().mk_app(of_c, v0);
        let __h111 = cp.arena_mut().mk_app(rep_c, __h110);
        let __h112 = mk_nat_mod(cp.arena_mut(), v0, m);
        let s = cp.arena_mut().mk_eq_typed(
            nat,
            __h111,
            __h112,
        );
        cp.use_lemma(rep_of_nat, s, vec![], vec![(0, nat, n_tm)])
    };
    let ref_of_nat_rep = |cp: &mut CombProof<'_>, x_tm: TermId| -> Result<Step, CombError> {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let v0 = cp.arena_mut().mk_fvar(0, bty);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let __h113 = cp.arena_mut().mk_app(rep_c, v0);
        let __h114 = cp.arena_mut().mk_app(of_c, __h113);
        let s = cp.arena_mut().mk_eq_typed(
            bty,
            __h114,
            v0,
        );
        cp.use_lemma(of_nat_rep, s, vec![], vec![(0, bty, x_tm)])
    };
    let ref_of_nat_eq_from_mod = |cp: &mut CombProof<'_>, mod_eq: Step| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (_, ml, mr) = cp.arena().dest_eq(mod_eq.concl)?;
        let (fl, _) = dest_app(cp.arena(), ml)?;
        let (_, nl) = dest_app(cp.arena(), fl)?;
        let (fr, _) = dest_app(cp.arena(), mr)?;
        let (_, nr) = dest_app(cp.arena(), fr)?;
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let abs_c = cp.arena_mut().mk_const0(w.abs_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let of_u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let lhs = cp.arena_mut().mk_app(of_c, v0);
            let __h115 = mk_nat_mod(cp.arena_mut(), v0, m);
            let rhs = cp.arena_mut().mk_app(abs_c, __h115);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let ul = cp.use_lemma(of_nat_unfold, of_u_s, vec![], vec![(0, nat, nl)])?;
        let ur = cp.use_lemma(of_nat_unfold, of_u_s, vec![], vec![(0, nat, nr)])?;
        let ur_s = cp.sym(ur)?;
        let abs_eq = cp.app_eq(abs_c, mod_eq)?;
        cp.trans_chain(&[ul, abs_eq, ur_s])
    };

    let add_comm = admit_factored_thm(core, register_bv_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let __h116 = mk_nat_add(cp.arena_mut(), rx, ry);
        let __h117 = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let __h118 = cp.arena_mut().mk_app(of_c, __h116);
        let u_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h117,
            __h118,
        );
        let u1 = cp.ref_thm(add_unfold, u_s);
        let u2 = cp.inst_term(u1, vec![(0, bty, vy), (1, bty, vx)]);
        let u2_s = cp.sym(u2)?;
        let __h119 = cp.nat_add_comm(na, rx, ry);
        let mid = cp.app_eq(of_c, __h119)?;
        cp.trans_chain(&[u1, mid, u2_s])
    })?;

    let add_zero_r = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let z_tm = cp.arena_mut().mk_const0(w.zero);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let __h120 = mk_nat_add(cp.arena_mut(), rx, ry);
        let __h121 = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let __h122 = cp.arena_mut().mk_app(of_c, __h120);
        let u_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h121,
            __h122,
        );
        let u = cp.use_lemma(add_unfold, u_s, vec![], vec![(0, bty, vx), (1, bty, z_tm)])?;
        let nz = mk_nat_zero(cp.arena_mut());
        let __h123 = cp.arena_mut().mk_app(rep_c, z_tm);
        let __h124 = cp.arena_mut()
                .mk_eq_typed(nat, __h123, nz);
        let rz = cp.ref_thm(
            rep_zero,
            __h124,
        );
        let nadd_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let r_rx = cp.refl(rx)?;
        let __h125 = cp.app2_eq(nadd_c, r_rx, rz)?;
        let __h126 = cp.nat_add_zero_r(na, rx);
        let sum_eq = cp.trans(__h125, __h126)?;
        let mid = cp.app_eq(of_c, sum_eq)?;
        let fin = ref_of_nat_rep(cp, vx)?;
        cp.trans_chain(&[u, mid, fin])
    })?;

    let add_assoc = admit_factored_thm(core, register_bv_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let vz = cp.arena_mut().mk_fvar(2, bty);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let nadd_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let rz = cp.arena_mut().mk_app(rep_c, vz);
        let axy = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let ayz = mk_app2(cp.arena_mut(), add_c, vy, vz);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h127 = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(mod_pos, __h127);

        let __h128 = mk_nat_add(cp.arena_mut(), rx, ry);
        let __h129 = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let __h130 = cp.arena_mut().mk_app(of_c, __h128);
        let u_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h129,
            __h130,
        );
        let u_l = cp.use_lemma(add_unfold, u_s, vec![], vec![(0, bty, axy), (1, bty, vz)])?;
        let u_xy = cp.ref_thm(add_unfold, u_s);
        let __h131 = mk_nat_add(cp.arena_mut(), rx, ry);
        let __h132 = cp.app_eq(rep_c, u_xy)?;
        let __h133 = ref_rep_of_nat(cp, __h131)?;
        let rep_axy = cp.trans(
            __h132,
            __h133,
        )?;
        let r_rz = cp.refl(rz)?;
        let __h134 = cp.app2_eq(nadd_c, rep_axy, r_rz)?;
        let l_step = cp.app_eq(of_c, __h134)?;

        let u_r = cp.use_lemma(add_unfold, u_s, vec![], vec![(0, bty, vx), (1, bty, ayz)])?;
        let u_yz = cp.use_lemma(add_unfold, u_s, vec![], vec![(0, bty, vy), (1, bty, vz)])?;
        let __h135 = mk_nat_add(cp.arena_mut(), ry, rz);
        let __h136 = cp.app_eq(rep_c, u_yz)?;
        let __h137 = ref_rep_of_nat(cp, __h135)?;
        let rep_ayz = cp.trans(
            __h136,
            __h137,
        )?;
        let r_rx = cp.refl(rx)?;
        let __h138 = cp.app2_eq(nadd_c, r_rx, rep_ayz)?;
        let r_step = cp.app_eq(of_c, __h138)?;

        let __h139 = mk_nat_add(cp.arena_mut(), rx, ry);
        let ml = ref_mod_add_side(
            cp,
            pc,
            mh.nat_mod_add_l,
            true,
            __h139,
            rz,
            m,
            th_pos,
        )?;
        let r_m = cp.refl(m)?;
        let __h140 = cp.nat_add_assoc(na, rx, ry, rz);
        let m_asc = cp.app2_eq(nmod_c, __h140, r_m)?;
        let __h141 = mk_nat_add(cp.arena_mut(), ry, rz);
        let mr = ref_mod_add_side(
            cp,
            pc,
            mh.nat_mod_add_r,
            false,
            rx,
            __h141,
            m,
            th_pos,
        )?;
        let mr_s = cp.sym(mr)?;
        let mod_eq = cp.trans_chain(&[ml, m_asc, mr_s])?;
        let mid = ref_of_nat_eq_from_mod(cp, mod_eq)?;
        let r_step_s = cp.sym(r_step)?;
        let u_r_s = cp.sym(u_r)?;
        cp.trans_chain(&[u_l, l_step, mid, r_step_s, u_r_s])
    })?;

    let sub_add_cancel = admit_factored_thm(core, register_bv_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let sub_c = cp.arena_mut().mk_const0(w.sub);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let nadd_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let comp = mk_nat_sub(cp.arena_mut(), m, ry);
        let axy = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h142 = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(mod_pos, __h142);

        let __h143 = mk_nat_add(cp.arena_mut(), rx, comp);
        let __h144 = mk_app2(cp.arena_mut(), sub_c, vx, vy);
        let __h145 = cp.arena_mut().mk_app(of_c, __h143);
        let su_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h144,
            __h145,
        );
        let u_sub = cp.use_lemma(sub_unfold, su_s, vec![], vec![(0, bty, axy), (1, bty, vy)])?;
        let __h146 = mk_nat_add(cp.arena_mut(), rx, ry);
        let __h147 = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let __h148 = cp.arena_mut().mk_app(of_c, __h146);
        let au_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h147,
            __h148,
        );
        let u_add = cp.ref_thm(add_unfold, au_s);
        let __h149 = mk_nat_add(cp.arena_mut(), rx, ry);
        let __h150 = cp.app_eq(rep_c, u_add)?;
        let __h151 = ref_rep_of_nat(cp, __h149)?;
        let rep_axy = cp.trans(
            __h150,
            __h151,
        )?;
        let r_comp = cp.refl(comp)?;
        let __h152 = cp.app2_eq(nadd_c, rep_axy, r_comp)?;
        let s_in = cp.app_eq(of_c, __h152)?;

        let __h153 = mk_nat_add(cp.arena_mut(), rx, ry);
        let ml = ref_mod_add_side(
            cp,
            pc,
            mh.nat_mod_add_l,
            true,
            __h153,
            comp,
            m,
            th_pos,
        )?;
        let __h154 = mk_nat_lt(cp.arena_mut(), rx, m);
        let ry_lt = cp.use_lemma(
            rep_lt_mod,
            __h154,
            vec![],
            vec![(0, bty, vy)],
        )?;
        let ry_le_m = {
            let __h155 = cp.nat_lt_unfold(na, ry, m);
            let le_sry_m = cp.eq_mp(__h155, ry_lt)?;
            let __h156 = cp.nat_le_refl(na, ry);
            let le_r_sr = cp.nat_le_suc_r(na, ry, ry, __h156)?;
            let __h157 = mk_nat_suc(cp.arena_mut(), ry);
            cp.nat_le_trans(na, ry, __h157, m, le_r_sr, le_sry_m)?
        };
        let comp_add_ry = cp.nat_sub_add_right(na, m, ry, ry_le_m)?;
        let __h158 = cp.nat_add_comm(na, ry, comp);
        let ry_add_comp = cp.trans(__h158, comp_add_ry)?;
        let r_rx = cp.refl(rx)?;
        let __h159 = cp.nat_add_assoc(na, rx, ry, comp);
        let __h160 = cp.app2_eq(nadd_c, r_rx, ry_add_comp)?;
        let sum_eq = cp.trans(
            __h159,
            __h160,
        )?;
        let r_m = cp.refl(m)?;
        let m_eq1 = cp.app2_eq(nmod_c, sum_eq, r_m)?;
        let m_self = ref_mod_add_self(cp, pc, mh.nat_mod_add_self, rx, m, th_pos)?;
        let mod_eq = cp.trans_chain(&[ml, m_eq1, m_self])?;
        let of_eq = ref_of_nat_eq_from_mod(cp, mod_eq)?;
        let fin = ref_of_nat_rep(cp, vx)?;
        cp.trans_chain(&[u_sub, s_in, of_eq, fin])
    })?;

    let add_sub_cancel = admit_factored_thm(core, register_bv_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let sub_c = cp.arena_mut().mk_const0(w.sub);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let nadd_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let comp = mk_nat_sub(cp.arena_mut(), m, ry);
        let sxy = mk_app2(cp.arena_mut(), sub_c, vx, vy);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h161 = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(mod_pos, __h161);

        let __h162 = mk_nat_add(cp.arena_mut(), rx, ry);
        let __h163 = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let __h164 = cp.arena_mut().mk_app(of_c, __h162);
        let au_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h163,
            __h164,
        );
        let u_add = cp.use_lemma(add_unfold, au_s, vec![], vec![(0, bty, sxy), (1, bty, vy)])?;
        let __h165 = mk_nat_add(cp.arena_mut(), rx, comp);
        let __h166 = mk_app2(cp.arena_mut(), sub_c, vx, vy);
        let __h167 = cp.arena_mut().mk_app(of_c, __h165);
        let su_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h166,
            __h167,
        );
        let u_sub = cp.ref_thm(sub_unfold, su_s);
        let __h168 = mk_nat_add(cp.arena_mut(), rx, comp);
        let __h169 = cp.app_eq(rep_c, u_sub)?;
        let __h170 = ref_rep_of_nat(cp, __h168)?;
        let rep_sxy = cp.trans(
            __h169,
            __h170,
        )?;
        let r_ry = cp.refl(ry)?;
        let __h171 = cp.app2_eq(nadd_c, rep_sxy, r_ry)?;
        let s_in = cp.app_eq(of_c, __h171)?;

        let __h172 = mk_nat_add(cp.arena_mut(), rx, comp);
        let ml = ref_mod_add_side(
            cp,
            pc,
            mh.nat_mod_add_l,
            true,
            __h172,
            ry,
            m,
            th_pos,
        )?;
        let __h173 = mk_nat_lt(cp.arena_mut(), rx, m);
        let ry_lt = cp.use_lemma(
            rep_lt_mod,
            __h173,
            vec![],
            vec![(0, bty, vy)],
        )?;
        let ry_le_m = {
            let __h174 = cp.nat_lt_unfold(na, ry, m);
            let le_sry_m = cp.eq_mp(__h174, ry_lt)?;
            let __h175 = cp.nat_le_refl(na, ry);
            let le_r_sr = cp.nat_le_suc_r(na, ry, ry, __h175)?;
            let __h176 = mk_nat_suc(cp.arena_mut(), ry);
            cp.nat_le_trans(na, ry, __h176, m, le_r_sr, le_sry_m)?
        };
        let comp_add_ry = cp.nat_sub_add_right(na, m, ry, ry_le_m)?;
        let r_rx = cp.refl(rx)?;
        let __h177 = cp.nat_add_assoc(na, rx, comp, ry);
        let __h178 = cp.app2_eq(nadd_c, r_rx, comp_add_ry)?;
        let sum_eq = cp.trans(
            __h177,
            __h178,
        )?;
        let r_m = cp.refl(m)?;
        let m_eq1 = cp.app2_eq(nmod_c, sum_eq, r_m)?;
        let m_self = ref_mod_add_self(cp, pc, mh.nat_mod_add_self, rx, m, th_pos)?;
        let mod_eq = cp.trans_chain(&[ml, m_eq1, m_self])?;
        let of_eq = ref_of_nat_eq_from_mod(cp, mod_eq)?;
        let fin = ref_of_nat_rep(cp, vx)?;
        cp.trans_chain(&[u_add, s_in, of_eq, fin])
    })?;

    let mul_comm = admit_factored_thm(core, register_bv_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let __h179 = mk_nat_mul(cp.arena_mut(), rx, ry);
        let __h180 = mk_app2(cp.arena_mut(), mul_c, vx, vy);
        let __h181 = cp.arena_mut().mk_app(of_c, __h179);
        let u_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h180,
            __h181,
        );
        let u1 = cp.ref_thm(mul_unfold, u_s);
        let u2 = cp.inst_term(u1, vec![(0, bty, vy), (1, bty, vx)]);
        let u2_s = cp.sym(u2)?;
        let __h182 = cp.nat_mul_comm(na, rx, ry);
        let mid = cp.app_eq(of_c, __h182)?;
        cp.trans_chain(&[u1, mid, u2_s])
    })?;

    let mul_one_r = admit_factored_thm(core, register_bv_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let one_tm = cp.arena_mut().mk_const0(w.one);
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let nmul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let nz = mk_nat_zero(cp.arena_mut());
        let n_one = mk_nat_suc(cp.arena_mut(), nz);
        let __h183 = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(mod_pos, __h183);

        let __h184 = mk_nat_mul(cp.arena_mut(), rx, ry);
        let __h185 = mk_app2(cp.arena_mut(), mul_c, vx, vy);
        let __h186 = cp.arena_mut().mk_app(of_c, __h184);
        let u_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h185,
            __h186,
        );
        let u = cp.use_lemma(mul_unfold, u_s, vec![], vec![(0, bty, vx), (1, bty, one_tm)])?;
        let __h187 = cp.arena_mut().mk_app(of_c, n_one);
        let od_s = cp.arena_mut().mk_eq_typed(bty, one_tm, __h187);
        let od = cp.ref_thm(one_def, od_s);
        let __h188 = cp.app_eq(rep_c, od)?;
        let __h189 = ref_rep_of_nat(cp, n_one)?;
        let rep_one = cp.trans(__h188, __h189)?;
        let r_rx = cp.refl(rx)?;
        let __h190 = cp.app2_eq(nmul_c, r_rx, rep_one)?;
        let s1 = cp.app_eq(of_c, __h190)?;

        let mod_one = mk_nat_mod(cp.arena_mut(), n_one, m);
        let r_m = cp.refl(m)?;
        let __h191 = cp.nat_mul_comm(na, rx, mod_one);
        let c1 = cp.app2_eq(nmod_c, __h191, r_m)?;
        let mm1 = ref_mod_mod(cp, pc, mh.nat_mod_mod, n_one, m, th_pos)?;
        let c2 = cp.nat_mod_mul_compat(na, m, mod_one, n_one, rx, th_pos, mm1)?;
        let __h192 = cp.nat_mul_comm(na, n_one, rx);
        let c3 = cp.app2_eq(nmod_c, __h192, r_m)?;
        let __h193 = cp.nat_mul_one_r(na, rx);
        let c4 = cp.app2_eq(nmod_c, __h193, r_m)?;
        let mod_eq = cp.trans_chain(&[c1, c2, c3, c4])?;
        let of_eq = ref_of_nat_eq_from_mod(cp, mod_eq)?;
        let fin = ref_of_nat_rep(cp, vx)?;
        cp.trans_chain(&[u, s1, of_eq, fin])
    })?;

    let mul_assoc = admit_factored_thm(core, register_bv_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let vy = cp.arena_mut().mk_fvar(1, bty);
        let vz = cp.arena_mut().mk_fvar(2, bty);
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let nmul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let rz = cp.arena_mut().mk_app(rep_c, vz);
        let mxy = mk_app2(cp.arena_mut(), mul_c, vx, vy);
        let myz = mk_app2(cp.arena_mut(), mul_c, vy, vz);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h194 = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(mod_pos, __h194);

        let __h195 = mk_nat_mul(cp.arena_mut(), rx, ry);
        let __h196 = mk_app2(cp.arena_mut(), mul_c, vx, vy);
        let __h197 = cp.arena_mut().mk_app(of_c, __h195);
        let u_s = cp.arena_mut().mk_eq_typed(
            bty,
            __h196,
            __h197,
        );
        let u_l = cp.use_lemma(mul_unfold, u_s, vec![], vec![(0, bty, mxy), (1, bty, vz)])?;
        let u_xy = cp.ref_thm(mul_unfold, u_s);
        let __h198 = mk_nat_mul(cp.arena_mut(), rx, ry);
        let __h199 = cp.app_eq(rep_c, u_xy)?;
        let __h200 = ref_rep_of_nat(cp, __h198)?;
        let rep_mxy = cp.trans(
            __h199,
            __h200,
        )?;
        let r_rz = cp.refl(rz)?;
        let __h201 = cp.app2_eq(nmul_c, rep_mxy, r_rz)?;
        let l_step = cp.app_eq(of_c, __h201)?;

        let u_r = cp.use_lemma(mul_unfold, u_s, vec![], vec![(0, bty, vx), (1, bty, myz)])?;
        let u_yz = cp.use_lemma(mul_unfold, u_s, vec![], vec![(0, bty, vy), (1, bty, vz)])?;
        let __h202 = mk_nat_mul(cp.arena_mut(), ry, rz);
        let __h203 = cp.app_eq(rep_c, u_yz)?;
        let __h204 = ref_rep_of_nat(cp, __h202)?;
        let rep_myz = cp.trans(
            __h203,
            __h204,
        )?;
        let r_rx = cp.refl(rx)?;
        let __h205 = cp.app2_eq(nmul_c, r_rx, rep_myz)?;
        let r_step = cp.app_eq(of_c, __h205)?;

        let p_xy = mk_nat_mul(cp.arena_mut(), rx, ry);
        let p_yz = mk_nat_mul(cp.arena_mut(), ry, rz);
        let mod_xy = mk_nat_mod(cp.arena_mut(), p_xy, m);
        let mod_yz = mk_nat_mod(cp.arena_mut(), p_yz, m);
        let mm_xy = ref_mod_mod(cp, pc, mh.nat_mod_mod, p_xy, m, th_pos)?;
        let c1 = cp.nat_mod_mul_compat(na, m, mod_xy, p_xy, rz, th_pos, mm_xy)?;
        let r_m = cp.refl(m)?;
        let __h206 = cp.nat_mul_assoc(na, rx, ry, rz);
        let c2 = cp.app2_eq(nmod_c, __h206, r_m)?;
        let __h207 = cp.nat_mul_comm(na, rx, p_yz);
        let c3 = cp.app2_eq(nmod_c, __h207, r_m)?;
        let mm_yz = ref_mod_mod(cp, pc, mh.nat_mod_mod, p_yz, m, th_pos)?;
        let mm_yz_s = cp.sym(mm_yz)?;
        let c4 = cp.nat_mod_mul_compat(na, m, p_yz, mod_yz, rx, th_pos, mm_yz_s)?;
        let __h208 = cp.nat_mul_comm(na, mod_yz, rx);
        let c5 = cp.app2_eq(nmod_c, __h208, r_m)?;
        let mod_eq = cp.trans_chain(&[c1, c2, c3, c4, c5])?;
        let mid = ref_of_nat_eq_from_mod(cp, mod_eq)?;
        let r_step_s = cp.sym(r_step)?;
        let u_r_s = cp.sym(u_r)?;
        cp.trans_chain(&[u_l, l_step, mid, r_step_s, u_r_s])
    })?;

    // Shift masking: `SH x y = SH x (OF_NAT (MOD (REP y) bits))`
    let prove_shift_mask = |core: &mut Core,
                            shift_c: u32,
                            shift_unfold: Hash,
                            is_shl: bool|
     -> Result<Hash, CombError> {
        admit_factored_thm(core, register_bv_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
            let vx = cp.arena_mut().mk_fvar(0, bty);
            let vy = cp.arena_mut().mk_fvar(1, bty);
            let sc = cp.arena_mut().mk_const0(shift_c);
            let of_c = cp.arena_mut().mk_const0(w.of_nat);
            let rep_c = cp.arena_mut().mk_const0(w.rep_id);
            let m = cp.arena_mut().mk_const0(w.mod_c);
            let rx = cp.arena_mut().mk_app(rep_c, vx);
            let ry = cp.arena_mut().mk_app(rep_c, vy);
            let bits = mk_nat_numeral(cp.arena_mut(), u128::from(w.bits));
            let sh = mk_nat_mod(cp.arena_mut(), ry, bits);
            let y_masked = cp.arena_mut().mk_app(of_c, sh);

            let u_s = {
                let lhs = mk_app2(cp.arena_mut(), sc, vx, vy);
                let p2 = mk_nat_pow2(cp.arena_mut(), sh);
                let inner = if is_shl {
                    mk_nat_mul(cp.arena_mut(), rx, p2)
                } else {
                    mk_nat_div(cp.arena_mut(), rx, p2)
                };
                let rhs = cp.arena_mut().mk_app(of_c, inner);
                cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
            };
            let u1 = cp.ref_thm(shift_unfold, u_s);
            let u2 = cp.use_lemma(
                shift_unfold,
                u_s,
                vec![],
                vec![(0, bty, vx), (1, bty, y_masked)],
            )?;

            // Show `MOD (REP (OF_NAT sh)) bits = sh`:
            let bits_pos = cp.prove_nat_numeral_pos(pc, u128::from(w.bits))?;
            let sh_lt_bits = cp.nat_mod_lt(na, ry, bits, bits_pos)?;
            let bits_lt_p2 = ref_nat_lt_pow2(cp, mh.nat_lt_pow2, bits);
            let p2_b = mk_nat_pow2(cp.arena_mut(), bits);
            let __h209 = cp.arena_mut().mk_eq_typed(nat, m, p2_b);
            let m_def = cp.ref_thm(mod_def, __h209);
            let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
            let __h210 = cp.refl(bits)?;
            let __h211 = cp.app2_eq(lt_c, __h210, m_def)?;
            let bits_lt_m = cp.eq_mp_rev(__h211, bits_lt_p2)?;
            let sh_lt_m = cp.nat_lt_trans(na, sh, bits, m, sh_lt_bits, bits_lt_m)?;

            let __h212 = ref_rep_of_nat(cp, sh)?;
            let __h213 = cp.nat_mod_of_lt(na, sh, m, sh_lt_m)?;
            let rep_ym = cp.trans(__h212, __h213)?;
            let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
            let __h214 = cp.refl(bits)?;
            let __h215 = cp.app2_eq(nmod_c, rep_ym, __h214)?;
            let __h216 = cp.nat_mod_of_lt(na, sh, bits, sh_lt_bits)?;
            let mod_ym = cp.trans(
                __h215,
                __h216,
            )?;
            let pow2_c = cp.arena_mut().mk_const0(C_NAT_POW2);
            let p2_eq = cp.app_eq(pow2_c, mod_ym)?;
            let op_c = cp.arena_mut().mk_const0(if is_shl {
                C_NAT_MUL
            } else {
                crate::godel_switch::C_NAT_DIV
            });
            let __h217 = cp.refl(rx)?;
            let inner_eq = cp.app2_eq(op_c, __h217, p2_eq)?;
            let rhs_eq = cp.app_eq(of_c, inner_eq)?;
            let rhs_eq_s = cp.sym(rhs_eq)?;
            let u2_s = cp.sym(u2)?;
            cp.trans_chain(&[u1, rhs_eq_s, u2_s])
        })
    };

    let shl_mask = prove_shift_mask(core, w.shl, shl_unfold, true)?;
    let shru_mask = prove_shift_mask(core, w.shru, shru_unfold, false)?;

    Ok(BvWidthHashes {
        mod_def,
        mod_pos,
        is_rep_def,
        is_rep_unfold,
        bij,
        of_nat_def,
        of_nat_unfold,
        zero_def,
        one_def,
        add_def,
        add_unfold,
        sub_def,
        sub_unfold,
        mul_def,
        mul_unfold,
        divu_def,
        divu_unfold,
        modu_def,
        modu_unfold,
        and_def,
        and_unfold,
        or_def,
        or_unfold,
        xor_def,
        xor_unfold,
        shl_def,
        shl_unfold,
        shru_def,
        shru_unfold,
        eq_def,
        eq_unfold,
        ltu_def,
        ltu_unfold,
        rep_lt_mod,
        rep_of_nat,
        of_nat_rep,
        rep_zero,
        add_comm,
        add_zero_r,
        add_assoc,
        sub_add_cancel,
        add_sub_cancel,
        mul_comm,
        mul_one_r,
        mul_assoc,
        shl_mask,
        shru_mask,
    })
}

// ============================================================================
// Admitting the Complete `0x07` Bitvector Library (`admit_bv_theory`)
// ============================================================================

pub fn admit_bv_theory(core: &mut Core) -> Result<BvTheoryHashes, CombError> {
    let pc = admit_proof_combinators(core)?;
    admit_bv_theory_with_pc(core, pc)
}

pub fn admit_bv_theory_with_pc(
    core: &mut Core,
    pc: ProofCombinatorHashes,
) -> Result<BvTheoryHashes, CombError> {
    let na = pc.na;
    let l = na.nl.logic;

    // 1. Core `Nat` power-of-2, bitwise, and iteration definitions
    let pow2_def = admit_def_const_safe(core, C_NAT_POW2, 0, register_bv_sigs, mk_pow2_rhs)?;
    let pow2_unfold = admit_unfold_safe(
        core,
        C_NAT_POW2,
        0,
        pow2_def,
        |a| vec![ty_nat(a)],
        register_bv_sigs,
        mk_pow2_rhs,
    )?;
    let bit_at_def = admit_def_const_safe(core, C_NAT_BIT_AT, 0, register_bv_sigs, mk_bit_at_rhs)?;
    let bit_at_unfold = admit_unfold_safe(
        core,
        C_NAT_BIT_AT,
        0,
        bit_at_def,
        |a| {
            let n = ty_nat(a);
            vec![n, n]
        },
        register_bv_sigs,
        mk_bit_at_rhs,
    )?;
    let bool_xor_def =
        admit_def_const_safe(core, C_BOOL_XOR, 0, register_bv_sigs, mk_bool_xor_rhs)?;
    let bool_xor_unfold = admit_unfold_safe(
        core,
        C_BOOL_XOR,
        0,
        bool_xor_def,
        |a| {
            let b = a.ty_bool();
            vec![b, b]
        },
        register_bv_sigs,
        mk_bool_xor_rhs,
    )?;
    let nat_bitwise_def =
        admit_def_const_safe(core, C_NAT_BITWISE, 0, register_bv_sigs, mk_nat_bitwise_rhs)?;
    let nat_bitwise_unfold = admit_unfold_safe(
        core,
        C_NAT_BITWISE,
        0,
        nat_bitwise_def,
        |a| {
            let b = a.ty_bool();
            let bb = a.ty_fun(b, b);
            let bbb = a.ty_fun(b, bb);
            let n = ty_nat(a);
            vec![bbb, n, n, n]
        },
        register_bv_sigs,
        mk_nat_bitwise_rhs,
    )?;
    let iter_step_def =
        admit_def_const_safe(core, C_ITER_STEP, 1, register_bv_sigs, mk_iter_step_rhs)?;
    let iter_step_unfold = admit_unfold_safe(
        core,
        C_ITER_STEP,
        1,
        iter_step_def,
        |a| {
            let tv0 = a.ty_var(0);
            let fty = a.ty_fun(tv0, tv0);
            vec![tv0, fty, ty_nat(a)]
        },
        register_bv_sigs,
        mk_iter_step_rhs,
    )?;

    // `pow2_zero`: `POW2 0 = S 0`
    let pow2_zero = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let vr = cp.arena_mut().mk_fvar(2, nat);
        let __h218 = mk_nat_bit0(cp.arena_mut(), vr);
        let step = mk_lam_many(cp.arena_mut(), &[(1, nat), (2, nat)], __h218);
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let __h219 = mk_nat_pow2(cp.arena_mut(), v0);
        let __h220 = mk_nat_rec(cp.arena_mut(), nat, one, step, v0);
        let u_s = cp.arena_mut().mk_eq_typed(
            nat,
            __h219,
            __h220,
        );
        let u = cp.use_lemma(pow2_unfold, u_s, vec![], vec![(0, nat, nz)])?;
        let rz = cp.nat_rec_zero(&na, nat, one, step)?;
        cp.trans(u, rz)
    })?;

    // `pow2_suc`: `POW2 (S k) = BIT0 (POW2 k)`
    let pow2_suc = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vk = cp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let vr = cp.arena_mut().mk_fvar(2, nat);
        let __h221 = mk_nat_bit0(cp.arena_mut(), vr);
        let step = mk_lam_many(cp.arena_mut(), &[(1, nat), (2, nat)], __h221);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let __h222 = mk_nat_pow2(cp.arena_mut(), vk);
        let __h223 = mk_nat_rec(cp.arena_mut(), nat, one, step, vk);
        let u_s = cp.arena_mut().mk_eq_typed(
            nat,
            __h222,
            __h223,
        );
        let u1 = cp.use_lemma(pow2_unfold, u_s, vec![], vec![(0, nat, sk)])?;
        let rs = cp.nat_rec_suc(&na, nat, one, step, vk)?;
        let rec_k = mk_nat_rec(cp.arena_mut(), nat, one, step, vk);
        let b = cp.beta_reduce_n(step, &[vk, rec_k])?;
        let u0 = cp.ref_thm(pow2_unfold, u_s);
        let b0_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_BIT0);
        let u0_s = cp.sym(u0)?;
        let fin = cp.app_eq(b0_c, u0_s)?;
        cp.trans_chain(&[u1, rs, b, fin])
    })?;

    // `pow2_pos`: `0 < POW2 k`
    let pow2_pos = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let __h224 = mk_nat_pow2(cp.arena_mut(), vn);
        let __h225 = mk_nat_lt(cp.arena_mut(), nz, __h224);
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h225,
        );
        let base = {
            let z_lt_1 = cp.nat_zero_lt_suc(&pc, nz);
            let __h226 = mk_nat_pow2(cp.arena_mut(), nz);
            let __h227 = cp.arena_mut()
                    .mk_eq_typed(nat, __h226, one);
            let p0 = cp.ref_thm(
                pow2_zero,
                __h227,
            );
            let __h228 = cp.refl(nz)?;
            let __h229 = cp.app2_eq(lt_c, __h228, p0)?;
            cp.eq_mp_rev(__h229, z_lt_1)?
        };
        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h230 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h230, a_pk)?;
        let p2k = mk_nat_pow2(cp.arena_mut(), vk);
        let le_k_kk = cp.nat_le_add_r(&na, p2k, p2k);
        let __h231 = mk_nat_add(cp.arena_mut(), p2k, p2k);
        let z_lt_kk = cp.nat_lt_le_trans(&na, nz, p2k, __h231, ih, le_k_kk)?;
        let b0_u = cp.nat_bit0_unfold(&na, p2k);
        let ps_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h232 = mk_nat_suc(cp.arena_mut(), z);
            let __h233 = mk_nat_pow2(cp.arena_mut(), z);
            let __h234 = mk_nat_pow2(cp.arena_mut(), __h232);
            let __h235 = mk_nat_bit0(cp.arena_mut(), __h233);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h234,
                __h235,
            )
        };
        let ps = cp.use_lemma(pow2_suc, ps_s, vec![], vec![(0, nat, vk)])?;
        let p2sk_eq = cp.trans(ps, b0_u)?;
        let __h236 = cp.refl(nz)?;
        let __h237 = cp.app2_eq(lt_c, __h236, p2sk_eq)?;
        let z_lt_p2sk = cp.eq_mp_rev(__h237, z_lt_kk)?;
        let __h238 = cp.beta(pred, sk)?;
        let psk_app = cp.eq_mp_rev(__h238, z_lt_p2sk)?;
        let __h239 = cp.disch(&l, pk_app, psk_app)?;
        let step = cp.forall_intro(&l, 10, nat, __h239)?;
        let all = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all, vn)
    })?;

    // `pow2_add`: `POW2 (a + b) = POW2 a * POW2 b`
    let pow2_add = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let pow2_c = cp.arena_mut().mk_const0(C_NAT_POW2);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);

        let __h240 = mk_nat_add(cp.arena_mut(), va, vb);
        let __h241 = mk_nat_pow2(cp.arena_mut(), va);
        let __h242 = mk_nat_pow2(cp.arena_mut(), vb);
        let __h243 = mk_nat_pow2(cp.arena_mut(), __h240);
        let __h244 = mk_nat_mul(
                    cp.arena_mut(),
                    __h241,
                    __h242,
                );
        let __h245 = cp.arena_mut().mk_eq_typed(
                nat,
                __h243,
                __h244,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h245,
        );
        let p2b = mk_nat_pow2(cp.arena_mut(), vb);
        let __h246 = mk_nat_pow2(cp.arena_mut(), nz);
        let __h247 = cp.arena_mut()
                .mk_eq_typed(nat, __h246, one);
        let p0_eq = cp.ref_thm(
            pow2_zero,
            __h247,
        );
        let base = {
            let __h248 = cp.nat_add_zero_l(&na, vb);
            let t1 = cp.app_eq(pow2_c, __h248)?;
            let __h249 = cp.nat_mul_one_r(&na, p2b);
            let t2 = cp.sym(__h249)?;
            let t3 = cp.nat_mul_comm(&na, p2b, one);
            let __h250 = cp.sym(p0_eq)?;
            let __h251 = cp.refl(p2b)?;
            let t4 = cp.app2_eq(mul_c, __h250, __h251)?;
            cp.trans_chain(&[t1, t2, t3, t4])?
        };

        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h252 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h252, a_pk)?;
        let ps_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h253 = mk_nat_suc(cp.arena_mut(), z);
            let __h254 = mk_nat_pow2(cp.arena_mut(), z);
            let __h255 = mk_nat_pow2(cp.arena_mut(), __h253);
            let __h256 = mk_nat_bit0(cp.arena_mut(), __h254);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h255,
                __h256,
            )
        };
        let p2k = mk_nat_pow2(cp.arena_mut(), vk);
        let kb = mk_nat_add(cp.arena_mut(), vk, vb);
        let __h257 = cp.nat_add_suc_l(&na, vk, vb);
        let t1 = cp.app_eq(pow2_c, __h257)?;
        let t2 = cp.use_lemma(pow2_suc, ps_s, vec![], vec![(0, nat, kb)])?;
        let __h258 = mk_nat_pow2(cp.arena_mut(), kb);
        let t3 = cp.nat_bit0_unfold(&na, __h258);
        let t4 = cp.app2_eq(add_c, ih, ih)?;
        let __h259 = cp.nat_mul_distrib_l(&na, p2k, p2k, p2b);
        let t5 = cp.sym(__h259)?;
        let __h260 = cp.nat_bit0_unfold(&na, p2k);
        let __h261 = cp.sym(__h260)?;
        let __h262 = cp.refl(p2b)?;
        let t6 = cp.app2_eq(mul_c, __h261, __h262)?;
        let __h263 = cp.use_lemma(pow2_suc, ps_s, vec![], vec![(0, nat, vk)])?;
        let __h264 = cp.sym(__h263)?;
        let __h265 = cp.refl(p2b)?;
        let t7 = cp.app2_eq(
            mul_c,
            __h264,
            __h265,
        )?;
        let res = cp.trans_chain(&[t1, t2, t3, t4, t5, t6, t7])?;
        let __h266 = cp.beta(pred, sk)?;
        let psk_app = cp.eq_mp_rev(__h266, res)?;
        let __h267 = cp.disch(&l, pk_app, psk_app)?;
        let step = cp.forall_intro(&l, 10, nat, __h267)?;
        let all = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all, va)
    })?;

    // `nat_lt_pow2`: `k < POW2 k`
    let nat_lt_pow2 = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);

        let __h268 = mk_nat_pow2(cp.arena_mut(), vn);
        let __h269 = mk_nat_lt(cp.arena_mut(), vn, __h268);
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h269,
        );
        let base = ref_pow2_pos(cp, pow2_pos, nz);

        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h270 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h270, a_pk)?;
        let p2k = mk_nat_pow2(cp.arena_mut(), vk);
        let __h271 = cp.nat_lt_unfold(&na, vk, p2k);
        let le_sk_p2k = cp.eq_mp(__h271, ih)?;
        let z_lt_p2k = ref_pow2_pos(cp, pow2_pos, vk);
        let __h272 = cp.nat_lt_unfold(&na, nz, p2k);
        let le_1_p2k = cp.eq_mp(__h272, z_lt_p2k)?;
        let le_1p_pp = cp.nat_add_le_add_r(&na, one, p2k, p2k, le_1_p2k)?;
        let __h273 = cp.nat_add_zero_l(&na, p2k);
        let __h274 = cp.nat_add_suc_l(&na, nz, p2k);
        let __h275 = cp.app_eq(suc_c, __h273)?;
        let one_p2k_eq = cp.trans(
            __h274,
            __h275,
        )?;
        let p2k_sum = mk_nat_add(cp.arena_mut(), p2k, p2k);
        let __h276 = cp.refl(p2k_sum)?;
        let __h277 = cp.app2_eq(le_c, one_p2k_eq, __h276)?;
        let le_sp_pp = cp.eq_mp(__h277, le_1p_pp)?;
        let __h278 = cp.nat_lt_unfold(&na, p2k, p2k_sum);
        let p2k_lt_sum = cp.eq_mp_rev(__h278, le_sp_pp)?;
        let sk_lt_sum = cp.nat_le_lt_trans(&na, sk, p2k, p2k_sum, le_sk_p2k, p2k_lt_sum)?;
        let ps_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h279 = mk_nat_suc(cp.arena_mut(), z);
            let __h280 = mk_nat_pow2(cp.arena_mut(), z);
            let __h281 = mk_nat_pow2(cp.arena_mut(), __h279);
            let __h282 = mk_nat_bit0(cp.arena_mut(), __h280);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h281,
                __h282,
            )
        };
        let __h283 = cp.use_lemma(pow2_suc, ps_s, vec![], vec![(0, nat, vk)])?;
        let __h284 = cp.nat_bit0_unfold(&na, p2k);
        let p2sk_eq = cp.trans(
            __h283,
            __h284,
        )?;
        let __h285 = cp.refl(sk)?;
        let __h286 = cp.app2_eq(lt_c, __h285, p2sk_eq)?;
        let sk_lt_p2sk = cp.eq_mp_rev(__h286, sk_lt_sum)?;
        let __h287 = cp.beta(pred, sk)?;
        let psk_app = cp.eq_mp_rev(__h287, sk_lt_p2sk)?;
        let __h288 = cp.disch(&l, pk_app, psk_app)?;
        let step = cp.forall_intro(&l, 10, nat, __h288)?;
        let all = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all, vn)
    })?;

    // `iter_step_zero` & `iter_step_suc`
    let iter_step_zero = admit_factored_thm(core, register_bv_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let nat = ty_nat(cp.arena_mut());
        let fty = cp.arena_mut().ty_fun(tv0, tv0);
        let vz = cp.arena_mut().mk_fvar(0, tv0);
        let vs = cp.arena_mut().mk_fvar(1, fty);
        let vn = cp.arena_mut().mk_fvar(2, nat);
        let vx = cp.arena_mut().mk_fvar(4, tv0);
        let __h289 = cp.arena_mut().mk_app(vs, vx);
        let step = mk_lam_many(cp.arena_mut(), &[(3, nat), (4, tv0)], __h289);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h290 = mk_iter_step(cp.arena_mut(), tv0, vz, vs, vn);
        let __h291 = mk_nat_rec(cp.arena_mut(), tv0, vz, step, vn);
        let u_s = cp.arena_mut().mk_eq_typed(
            tv0,
            __h290,
            __h291,
        );
        let u = cp.use_lemma(iter_step_unfold, u_s, vec![], vec![(2, nat, nz)])?;
        let rz = cp.nat_rec_zero(&na, tv0, vz, step)?;
        cp.trans(u, rz)
    })?;

    let iter_step_suc = admit_factored_thm(core, register_bv_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let nat = ty_nat(cp.arena_mut());
        let fty = cp.arena_mut().ty_fun(tv0, tv0);
        let vz = cp.arena_mut().mk_fvar(0, tv0);
        let vs = cp.arena_mut().mk_fvar(1, fty);
        let vn = cp.arena_mut().mk_fvar(2, nat);
        let vx = cp.arena_mut().mk_fvar(4, tv0);
        let __h292 = cp.arena_mut().mk_app(vs, vx);
        let step = mk_lam_many(cp.arena_mut(), &[(3, nat), (4, tv0)], __h292);
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let __h293 = mk_iter_step(cp.arena_mut(), tv0, vz, vs, vn);
        let __h294 = mk_nat_rec(cp.arena_mut(), tv0, vz, step, vn);
        let u_s = cp.arena_mut().mk_eq_typed(
            tv0,
            __h293,
            __h294,
        );
        let u1 = cp.use_lemma(iter_step_unfold, u_s, vec![], vec![(2, nat, sn)])?;
        let rs = cp.nat_rec_suc(&na, tv0, vz, step, vn)?;
        let rec_n = mk_nat_rec(cp.arena_mut(), tv0, vz, step, vn);
        let b = cp.beta_reduce_n(step, &[vn, rec_n])?;
        let u0 = cp.ref_thm(iter_step_unfold, u_s);
        let __h295 = cp.sym(u0)?;
        let fin = cp.app_eq(vs, __h295)?;
        cp.trans_chain(&[u1, rs, b, fin])
    })?;

    // 2. Modular & division `Nat` lemmas
    let nat_mod_mod = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vm = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hp = mk_nat_lt(cp.arena_mut(), nz, vm);
        let a_p = cp.assume(hp);
        let m_lt = cp.nat_mod_lt(&na, va, vm, a_p)?;
        let __h296 = mk_nat_mod(cp.arena_mut(), va, vm);
        let eq = cp.nat_mod_of_lt(&na, __h296, vm, m_lt)?;
        cp.disch(&l, hp, eq)
    })?;

    // `nat_mod_add_l`: `(0 < m) -> MOD (MOD a m + b) m = MOD (a + b) m`
    let nat_mod_add_l = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let vm = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hp = mk_nat_lt(cp.arena_mut(), nz, vm);
        let a_p = cp.assume(hp);
        let sp_a = cp.nat_div_mod_spec(&na, va, vm, a_p)?;
        let a_eq = cp.conj_r(&l, sp_a)?;
        let da = mk_nat_div(cp.arena_mut(), va, vm);
        let ma = mk_nat_mod(cp.arena_mut(), va, vm);
        let mab = mk_nat_add(cp.arena_mut(), ma, vb);
        let sp_mab = cp.nat_div_mod_spec(&na, mab, vm, a_p)?;
        let r_lt = cp.conj_l(&l, sp_mab)?;
        let mab_eq = cp.conj_r(&l, sp_mab)?;
        let q2 = mk_nat_div(cp.arena_mut(), mab, vm);
        let r2 = mk_nat_mod(cp.arena_mut(), mab, vm);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let dam = mk_nat_mul(cp.arena_mut(), da, vm);
        let q2m = mk_nat_mul(cp.arena_mut(), q2, vm);
        let ab = mk_nat_add(cp.arena_mut(), va, vb);
        let __h297 = cp.refl(vb)?;
        let t1 = cp.app2_eq(add_c, a_eq, __h297)?;
        let t2 = cp.nat_add_assoc(&na, dam, ma, vb);
        let __h298 = cp.refl(dam)?;
        let t3 = cp.app2_eq(add_c, __h298, mab_eq)?;
        let __h299 = cp.nat_add_assoc(&na, dam, q2m, r2);
        let t4 = cp.sym(__h299)?;
        let __h300 = cp.nat_mul_distrib_l(&na, da, q2, vm);
        let __h301 = cp.sym(__h300)?;
        let __h302 = cp.refl(r2)?;
        let t5 = cp.app2_eq(add_c, __h301, __h302)?;
        let ab_eq = cp.trans_chain(&[t1, t2, t3, t4, t5])?;
        let __h303 = mk_nat_add(cp.arena_mut(), da, q2);
        let u = cp.nat_div_mod_unique(
            &na,
            ab,
            vm,
            __h303,
            r2,
            a_p,
            r_lt,
            ab_eq,
        )?;
        let __h304 = cp.conj_r(&l, u)?;
        let res = cp.sym(__h304)?;
        cp.disch(&l, hp, res)
    })?;

    // `nat_mod_add_r`: `(0 < m) -> MOD (a + MOD b m) m = MOD (a + b) m`
    let nat_mod_add_r = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let vm = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hp = mk_nat_lt(cp.arena_mut(), nz, vm);
        let a_p = cp.assume(hp);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let mb = mk_nat_mod(cp.arena_mut(), vb, vm);
        let r_m = cp.refl(vm)?;
        let __h305 = cp.nat_add_comm(&na, va, mb);
        let t1 = cp.app2_eq(nmod_c, __h305, r_m)?;
        let t2 = ref_mod_add_side(cp, &pc, nat_mod_add_l, true, vb, va, vm, a_p)?;
        let __h306 = cp.nat_add_comm(&na, vb, va);
        let t3 = cp.app2_eq(nmod_c, __h306, r_m)?;
        let eq = cp.trans_chain(&[t1, t2, t3])?;
        cp.disch(&l, hp, eq)
    })?;

    // `nat_mod_add_self`: `(0 < m) -> MOD (a + m) m = MOD a m`
    let nat_mod_add_self = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vm = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let hp = mk_nat_lt(cp.arena_mut(), nz, vm);
        let a_p = cp.assume(hp);
        let sp = cp.nat_div_mod_spec(&na, va, vm, a_p)?;
        let r_lt = cp.conj_l(&l, sp)?;
        let a_eq = cp.conj_r(&l, sp)?;
        let da = mk_nat_div(cp.arena_mut(), va, vm);
        let ma = mk_nat_mod(cp.arena_mut(), va, vm);
        let dam = mk_nat_mul(cp.arena_mut(), da, vm);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let am = mk_nat_add(cp.arena_mut(), va, vm);
        // a + m = (da * m + ma) + m = da * m + (ma + m) = da * m + (m + ma) = (da * m + m) + ma = (da * m + 1 * m) + ma = (da + 1) * m + ma
        let __h307 = cp.refl(vm)?;
        let t1 = cp.app2_eq(add_c, a_eq, __h307)?;
        let t2 = cp.nat_add_assoc(&na, dam, ma, vm);
        let __h308 = cp.refl(dam)?;
        let __h309 = cp.nat_add_comm(&na, ma, vm);
        let t3 = cp.app2_eq(add_c, __h308, __h309)?;
        let __h310 = cp.nat_add_assoc(&na, dam, vm, ma);
        let t4 = cp.sym(__h310)?;
        let __h311 = cp.nat_mul_one_r(&na, vm);
        let __h312 = cp.sym(__h311)?;
        let __h313 = cp.nat_mul_comm(&na, vm, one);
        let m_eq_1m = cp.trans(__h312, __h313)?;
        let __h314 = cp.refl(dam)?;
        let __h315 = cp.app2_eq(add_c, __h314, m_eq_1m)?;
        let __h316 = cp.refl(ma)?;
        let t5 = cp.app2_eq(add_c, __h315, __h316)?;
        let __h317 = cp.nat_mul_distrib_l(&na, da, one, vm);
        let __h318 = cp.sym(__h317)?;
        let __h319 = cp.refl(ma)?;
        let t6 = cp.app2_eq(add_c, __h318, __h319)?;
        let full = cp.trans_chain(&[t1, t2, t3, t4, t5, t6])?;
        let __h320 = mk_nat_add(cp.arena_mut(), da, one);
        let u = cp.nat_div_mod_unique(
            &na,
            am,
            vm,
            __h320,
            ma,
            a_p,
            r_lt,
            full,
        )?;
        let res = cp.conj_r(&l, u)?;
        cp.disch(&l, hp, res)
    })?;

    // `nat_div_lt_of_lt_mul`: `(0 < b) -> (a < c * b) -> (DIV a b < c)`
    let nat_div_lt_of_lt_mul = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let vc = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let h1 = mk_nat_lt(cp.arena_mut(), nz, vb);
        let __h321 = mk_nat_mul(cp.arena_mut(), vc, vb);
        let h2 = mk_nat_lt(cp.arena_mut(), va, __h321);
        let a1 = cp.assume(h1);
        let a2 = cp.assume(h2);
        let dab = mk_nat_div(cp.arena_mut(), va, vb);
        let le_cd = mk_nat_le(cp.arena_mut(), vc, dab);
        let a_le = cp.assume(le_cd);
        let cb = mk_nat_mul(cp.arena_mut(), vc, vb);
        let dabb = mk_nat_mul(cp.arena_mut(), dab, vb);
        let le_cb_dabb = cp.nat_mul_le_mul_r(&na, vc, dab, vb, a_le)?;
        let le_dabb_a = cp.nat_div_mul_le(&na, va, vb, a1)?;
        let le_cb_a = cp.nat_le_trans(&na, cb, dabb, va, le_cb_dabb, le_dabb_a)?;
        let lt_aa = cp.nat_lt_le_trans(&na, va, cb, va, a2, le_cb_a)?;
        let irr = cp.nat_lt_irrefl(&na, va);
        let th_f = cp.not_elim(&l, irr, lt_aa)?;
        let not_le = cp.not_intro(&l, le_cd, th_f)?;
        let __h322 = cp.nat_not_le_iff_lt(&na, vc, dab);
        let lt_dc = cp.eq_mp(__h322, not_le)?;
        cp.disch_many(&l, &[h1, h2], lt_dc)
    })?;

    // `nat_mul_add_lt`: `(r < b) -> (q < c) -> (r + q * b < c * b)`
    let nat_mul_add_lt = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vr = cp.arena_mut().mk_fvar(0, nat);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let vq = cp.arena_mut().mk_fvar(2, nat);
        let vc = cp.arena_mut().mk_fvar(3, nat);
        let h1 = mk_nat_lt(cp.arena_mut(), vr, vb);
        let h2 = mk_nat_lt(cp.arena_mut(), vq, vc);
        let a1 = cp.assume(h1);
        let a2 = cp.assume(h2);
        let qb = mk_nat_mul(cp.arena_mut(), vq, vb);
        let sq = mk_nat_suc(cp.arena_mut(), vq);
        let sqb = mk_nat_mul(cp.arena_mut(), sq, vb);
        let cb = mk_nat_mul(cp.arena_mut(), vc, vb);
        let sr = mk_nat_suc(cp.arena_mut(), vr);
        // S r <= b => S r + qb <= b + qb => S (r + qb) <= (S q) * b <= c * b
        let __h323 = cp.nat_lt_unfold(&na, vr, vb);
        let le_sr_b = cp.eq_mp(__h323, a1)?;
        let le_srqb_bqb = cp.nat_add_le_add_r(&na, sr, vb, qb, le_sr_b)?;
        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let lhs_eq = cp.nat_add_suc_l(&na, vr, qb);
        let __h324 = cp.nat_mul_suc_l(&na, vq, vb);
        let rhs_eq = cp.sym(__h324)?;
        let __h325 = cp.app2_eq(le_c, lhs_eq, rhs_eq)?;
        let le_s_rqb_sqb = cp.eq_mp(__h325, le_srqb_bqb)?;
        let __h326 = cp.nat_lt_unfold(&na, vq, vc);
        let le_sq_c = cp.eq_mp(__h326, a2)?;
        let le_sqb_cb = cp.nat_mul_le_mul_r(&na, sq, vc, vb, le_sq_c)?;
        let __h327 = mk_nat_add(cp.arena_mut(), vr, qb);
        let __h328 = mk_nat_suc(cp.arena_mut(), __h327);
        let le_s_rqb_cb = cp.nat_le_trans(
            &na,
            __h328,
            sqb,
            cb,
            le_s_rqb_sqb,
            le_sqb_cb,
        )?;
        let __h329 = mk_nat_add(cp.arena_mut(), vr, qb);
        let __h330 = cp.nat_lt_unfold(&na, __h329, cb);
        let lt_res = cp.eq_mp_rev(
            __h330,
            le_s_rqb_cb,
        )?;
        cp.disch_many(&l, &[h1, h2], lt_res)
    })?;

    let mh = ModHelpers {
        pow2_pos,
        nat_lt_pow2,
        nat_mod_mod,
        nat_mod_add_l,
        nat_mod_add_r,
        nat_mod_add_self,
    };

    // 3. Admit all 4 fixed-width bitvector types & algebras
    let bv8 = admit_bv_width(core, &pc, &mh, W_BV8)?;
    let bv32 = admit_bv_width(core, &pc, &mh, W_BV32)?;
    let bv64 = admit_bv_width(core, &pc, &mh, W_BV64)?;
    let bv128 = admit_bv_width(core, &pc, &mh, W_BV128)?;

    // Modulus factorization lemmas: `BV32_MOD = ((B * B) * B) * B` and `BV64_MOD = BV32_MOD * BV32_MOD`
    let bv32_mod_eq_b4 = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let m8 = cp.arena_mut().mk_const0(C_BV8_MOD);
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
        let n16 = mk_nat_numeral(cp.arena_mut(), 16);
        let n24 = mk_nat_numeral(cp.arena_mut(), 24);
        let n32 = mk_nat_numeral(cp.arena_mut(), 32);
        let pow2_c = cp.arena_mut().mk_const0(C_NAT_POW2);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);

        let __h331 = mk_nat_pow2(cp.arena_mut(), n8);
        let __h332 = cp.arena_mut().mk_eq_typed(nat, m8, __h331);
        let d8 = cp.ref_thm(bv8.mod_def, __h332);
        let __h333 = mk_nat_pow2(cp.arena_mut(), n32);
        let __h334 = cp.arena_mut().mk_eq_typed(nat, m32, __h333);
        let d32 = cp.ref_thm(bv32.mod_def, __h334);
        let d8_s = cp.sym(d8)?;

        // pow2 32 = pow2 (24 + 8) = pow2 24 * pow2 8
        let __h335 = prove_bin_add(cp, &na, 24, 8)?;
        let a24_8 = cp.sym(__h335)?;
        let __h336 = cp.app_eq(pow2_c, a24_8)?;
        let __h337 = ref_pow2_add(cp, pow2_add, n24, n8);
        let s1 = cp.trans(__h336, __h337)?;
        let __h338 = prove_bin_add(cp, &na, 16, 8)?;
        let a16_8 = cp.sym(__h338)?;
        let __h339 = cp.app_eq(pow2_c, a16_8)?;
        let __h340 = ref_pow2_add(cp, pow2_add, n16, n8);
        let p24 = cp.trans(__h339, __h340)?;
        let __h341 = prove_bin_add(cp, &na, 8, 8)?;
        let a8_8 = cp.sym(__h341)?;
        let __h342 = cp.app_eq(pow2_c, a8_8)?;
        let __h343 = ref_pow2_add(cp, pow2_add, n8, n8);
        let p16 = cp.trans(__h342, __h343)?;
        let __h344 = cp.app2_eq(mul_c, d8_s, d8_s)?;
        let p16_b = cp.trans(p16, __h344)?;
        let __h345 = cp.app2_eq(mul_c, p16_b, d8_s)?;
        let p24_b = cp.trans(p24, __h345)?;
        let __h346 = cp.app2_eq(mul_c, p24_b, d8_s)?;
        let p32_b = cp.trans(s1, __h346)?;
        cp.trans(d32, p32_b)
    })?;

    let bv64_mod_eq_u32_sq = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let m64 = cp.arena_mut().mk_const0(C_BV64_MOD);
        let n32 = mk_nat_numeral(cp.arena_mut(), 32);
        let n64 = mk_nat_numeral(cp.arena_mut(), 64);
        let pow2_c = cp.arena_mut().mk_const0(C_NAT_POW2);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);

        let __h347 = mk_nat_pow2(cp.arena_mut(), n32);
        let __h348 = cp.arena_mut().mk_eq_typed(nat, m32, __h347);
        let d32 = cp.ref_thm(bv32.mod_def, __h348);
        let __h349 = mk_nat_pow2(cp.arena_mut(), n64);
        let __h350 = cp.arena_mut().mk_eq_typed(nat, m64, __h349);
        let d64 = cp.ref_thm(bv64.mod_def, __h350);
        let d32_s = cp.sym(d32)?;
        let __h351 = prove_bin_add(cp, &na, 32, 32)?;
        let a32_32 = cp.sym(__h351)?;
        let __h352 = cp.app_eq(pow2_c, a32_32)?;
        let __h353 = ref_pow2_add(cp, pow2_add, n32, n32);
        let s1 = cp.trans(__h352, __h353)?;
        let s2 = cp.app2_eq(mul_c, d32_s, d32_s)?;
        cp.trans_chain(&[d64, s1, s2])
    })?;

    // 4. Little-endian byte serialization definitions & round-trips
    let u32_to_le4_def =
        admit_def_const_safe(core, C_U32_TO_LE4, 0, register_bv_sigs, mk_u32_to_le4_rhs)?;
    let u32_to_le4_unfold = admit_unfold_safe(
        core,
        C_U32_TO_LE4,
        0,
        u32_to_le4_def,
        |a| vec![ty_bv32(a)],
        register_bv_sigs,
        mk_u32_to_le4_rhs,
    )?;
    let le4_to_u32_def =
        admit_def_const_safe(core, C_LE4_TO_U32, 0, register_bv_sigs, mk_le4_to_u32_rhs)?;
    let le4_to_u32_unfold = admit_unfold_safe(
        core,
        C_LE4_TO_U32,
        0,
        le4_to_u32_def,
        |a| vec![ty_byte4(a)],
        register_bv_sigs,
        mk_le4_to_u32_rhs,
    )?;
    let u64_to_le8_def =
        admit_def_const_safe(core, C_U64_TO_LE8, 0, register_bv_sigs, mk_u64_to_le8_rhs)?;
    let u64_to_le8_unfold = admit_unfold_safe(
        core,
        C_U64_TO_LE8,
        0,
        u64_to_le8_def,
        |a| vec![ty_bv64(a)],
        register_bv_sigs,
        mk_u64_to_le8_rhs,
    )?;
    let le8_to_u64_def =
        admit_def_const_safe(core, C_LE8_TO_U64, 0, register_bv_sigs, mk_le8_to_u64_rhs)?;
    let le8_to_u64_unfold = admit_unfold_safe(
        core,
        C_LE8_TO_U64,
        0,
        le8_to_u64_def,
        |a| vec![ty_byte8(a)],
        register_bv_sigs,
        mk_le8_to_u64_rhs,
    )?;

    // `le4_to_u32_u32_to_le4`: `LE4_TO_U32 (U32_TO_LE4 x) = x`
    let le4_to_u32_u32_to_le4 = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let p2 = ty_pair(cp.arena_mut(), b8, b8);
        let p3 = ty_pair(cp.arena_mut(), b8, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let t32 = ty_bv32(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, t32);
        let b_mod = cp.arena_mut().mk_const0(C_BV8_MOD);
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h354 = mk_nat_lt(cp.arena_mut(), nz, b_mod);
        let b_pos = cp.ref_thm(bv8.mod_pos, __h354);

        let v = mk_bv32_rep(cp.arena_mut(), vx);
        let q1 = mk_nat_div(cp.arena_mut(), v, b_mod);
        let q2 = mk_nat_div(cp.arena_mut(), q1, b_mod);
        let q3 = mk_nat_div(cp.arena_mut(), q2, b_mod);
        let tb0 = mk_bv8_of_nat(cp.arena_mut(), v);
        let tb1 = mk_bv8_of_nat(cp.arena_mut(), q1);
        let tb2 = mk_bv8_of_nat(cp.arena_mut(), q2);
        let tb3 = mk_bv8_of_nat(cp.arena_mut(), q3);
        let t23 = mk_pair(cp.arena_mut(), b8, b8, tb2, tb3);
        let t123 = mk_pair(cp.arena_mut(), b8, p2, tb1, t23);
        let t0123 = mk_pair(cp.arena_mut(), b8, p3, tb0, t123);

        // Step 1: unfold U32_TO_LE4 x and LE4_TO_U32
        let u32_u = {
            let __h355 = mk_u32_to_le4(cp.arena_mut(), vx);
            let s = cp.arena_mut().mk_eq_typed(b4, __h355, t0123);
            cp.ref_thm(u32_to_le4_unfold, s)
        };
        let le4_c = cp.arena_mut().mk_const0(C_LE4_TO_U32);
        let s_app = cp.app_eq(le4_c, u32_u)?;
        let le4_u = {
            let vt = cp.arena_mut().mk_fvar(0, b4);
            let __h356 = mk_fst(cp.arena_mut(), b8, p3, vt);
            let r0 = mk_bv8_rep(cp.arena_mut(), __h356);
            let s1 = mk_snd(cp.arena_mut(), b8, p3, vt);
            let __h357 = mk_fst(cp.arena_mut(), b8, p2, s1);
            let r1 = mk_bv8_rep(cp.arena_mut(), __h357);
            let s2 = mk_snd(cp.arena_mut(), b8, p2, s1);
            let __h358 = mk_fst(cp.arena_mut(), b8, b8, s2);
            let r2 = mk_bv8_rep(cp.arena_mut(), __h358);
            let __h359 = mk_snd(cp.arena_mut(), b8, b8, s2);
            let r3 = mk_bv8_rep(cp.arena_mut(), __h359);
            let __h360 = mk_nat_mul(cp.arena_mut(), r3, b_mod);
            let e2 = mk_nat_add(cp.arena_mut(), r2, __h360);
            let __h361 = mk_nat_mul(cp.arena_mut(), e2, b_mod);
            let e1 = mk_nat_add(cp.arena_mut(), r1, __h361);
            let __h362 = mk_nat_mul(cp.arena_mut(), e1, b_mod);
            let e0 = mk_nat_add(cp.arena_mut(), r0, __h362);
            let __h363 = mk_le4_to_u32(cp.arena_mut(), vt);
            let __h364 = mk_bv32_of_nat(cp.arena_mut(), e0);
            let s = cp.arena_mut().mk_eq_typed(
                t32,
                __h363,
                __h364,
            );
            cp.use_lemma(le4_to_u32_unfold, s, vec![], vec![(0, b4, t0123)])?
        };

        // Project each byte out of t0123 and reduce REP_BV8 (BV8_OF_NAT _) = MOD _ B
        let rep8_c = cp.arena_mut().mk_const0(C_REP_BV8);
        let fst_b_p2 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![b8, p2]);
        let snd_b_p2 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![b8, p2]);
        let fst_b_b = cp.arena_mut().mk_const(crate::logic::C_FST, vec![b8, b8]);
        let snd_b_b = cp.arena_mut().mk_const(crate::logic::C_SND, vec![b8, b8]);
        let ro8_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let __h365 = mk_bv8_of_nat(cp.arena_mut(), v0);
            let __h366 = mk_bv8_rep(cp.arena_mut(), __h365);
            let __h367 = mk_nat_mod(cp.arena_mut(), v0, b_mod);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h366,
                __h367,
            )
        };
        let p_b0 = cp.fst_pair(&l, b8, p3, tb0, t123)?;
        let p_t1 = cp.snd_pair(&l, b8, p3, tb0, t123)?;
        let __h368 = cp.app_eq(fst_b_p2, p_t1)?;
        let __h369 = cp.fst_pair(&l, b8, p2, tb1, t23)?;
        let p_b1 = cp.trans(__h368, __h369)?;
        let __h370 = cp.app_eq(snd_b_p2, p_t1)?;
        let __h371 = cp.snd_pair(&l, b8, p2, tb1, t23)?;
        let p_t2 = cp.trans(__h370, __h371)?;
        let __h372 = cp.app_eq(fst_b_b, p_t2)?;
        let __h373 = cp.fst_pair(&l, b8, b8, tb2, tb3)?;
        let p_b2 = cp.trans(__h372, __h373)?;
        let __h374 = cp.app_eq(snd_b_b, p_t2)?;
        let __h375 = cp.snd_pair(&l, b8, b8, tb2, tb3)?;
        let p_b3 = cp.trans(__h374, __h375)?;

        let __h376 = cp.app_eq(rep8_c, p_b0)?;
        let __h377 = cp.use_lemma(bv8.rep_of_nat, ro8_s, vec![], vec![(0, nat, v)])?;
        let rb0 = cp.trans(__h376, __h377)?;
        let __h378 = cp.app_eq(rep8_c, p_b1)?;
        let __h379 = cp.use_lemma(bv8.rep_of_nat, ro8_s, vec![], vec![(0, nat, q1)])?;
        let rb1 = cp.trans(__h378, __h379)?;
        let __h380 = cp.app_eq(rep8_c, p_b2)?;
        let __h381 = cp.use_lemma(bv8.rep_of_nat, ro8_s, vec![], vec![(0, nat, q2)])?;
        let rb2 = cp.trans(__h380, __h381)?;
        let __h382 = cp.app_eq(rep8_c, p_b3)?;
        let __h383 = cp.use_lemma(bv8.rep_of_nat, ro8_s, vec![], vec![(0, nat, q3)])?;
        let rb3_mod = cp.trans(__h382, __h383)?;

        // Show q3 < B using bv32_mod_eq_b4 and 3 applications of nat_div_lt_of_lt_mul
        let b2 = mk_nat_mul(cp.arena_mut(), b_mod, b_mod);
        let b3_pow = mk_nat_mul(cp.arena_mut(), b2, b_mod);
        let b4_pow = mk_nat_mul(cp.arena_mut(), b3_pow, b_mod);
        let __h384 = mk_nat_lt(cp.arena_mut(), v, m32);
        let v_lt_m32 = cp.ref_thm(bv32.rep_lt_mod, __h384);
        let __h385 = cp.arena_mut().mk_eq_typed(nat, m32, b4_pow);
        let m32_eq = cp.ref_thm(bv32_mod_eq_b4, __h385);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let __h386 = cp.refl(v)?;
        let __h387 = cp.app2_eq(lt_c, __h386, m32_eq)?;
        let v_lt_b4 = cp.eq_mp(__h387, v_lt_m32)?;

        let div_lt_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let v2 = cp.arena_mut().mk_fvar(2, nat);
            let h1 = mk_nat_lt(cp.arena_mut(), nz, v1);
            let __h388 = mk_nat_mul(cp.arena_mut(), v2, v1);
            let h2 = mk_nat_lt(cp.arena_mut(), v0, __h388);
            let __h389 = mk_nat_div(cp.arena_mut(), v0, v1);
            let c = mk_nat_lt(cp.arena_mut(), __h389, v2);
            let __h390 = mk_c_imp(cp.arena_mut(), h2, c);
            mk_c_imp(cp.arena_mut(), h1, __h390)
        };
        let __h391 = cp.use_lemma(nat_div_lt_of_lt_mul, div_lt_s, vec![], vec![(0, nat, v), (1, nat, b_mod), (2, nat, b3_pow)])?;
        let q1_lt_b3 = cp.mp_many(
            &l,
            __h391,
            &[b_pos, v_lt_b4],
        )?;
        let __h392 = cp.use_lemma(nat_div_lt_of_lt_mul, div_lt_s, vec![], vec![(0, nat, q1), (1, nat, b_mod), (2, nat, b2)])?;
        let q2_lt_b2 = cp.mp_many(
            &l,
            __h392,
            &[b_pos, q1_lt_b3],
        )?;
        let __h393 = cp.use_lemma(nat_div_lt_of_lt_mul, div_lt_s, vec![], vec![(0, nat, q2), (1, nat, b_mod), (2, nat, b_mod)])?;
        let q3_lt_b = cp.mp_many(
            &l,
            __h393,
            &[b_pos, q2_lt_b2],
        )?;
        let __h394 = cp.nat_mod_of_lt(&na, q3, b_mod, q3_lt_b)?;
        let rb3 = cp.trans(rb3_mod, __h394)?;

        // Reassemble Horner sum back to v:
        // b2 + q3 * B = q3 * B + b2 = q2; b1 + q2 * B = q1; b0 + q1 * B = v
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let __h395 = cp.nat_div_mod_spec(&na, q2, b_mod, b_pos)?;
        let sp_q2 = cp.conj_r(&l, __h395)?;
        let __h396 = cp.nat_div_mod_spec(&na, q1, b_mod, b_pos)?;
        let sp_q1 = cp.conj_r(&l, __h396)?;
        let __h397 = cp.nat_div_mod_spec(&na, v, b_mod, b_pos)?;
        let sp_v = cp.conj_r(&l, __h397)?;

        let r_b = cp.refl(b_mod)?;
        let m2 = mk_nat_mod(cp.arena_mut(), q2, b_mod);
        let m1 = mk_nat_mod(cp.arena_mut(), q1, b_mod);
        let m0 = mk_nat_mod(cp.arena_mut(), v, b_mod);

        let __h398 = cp.app2_eq(mul_c, rb3, r_b)?;
        let __h399 = mk_nat_mul(cp.arena_mut(), q3, b_mod);
        let __h400 = cp.app2_eq(add_c, rb2, __h398)?;
        let __h401 = cp.nat_add_comm(&na, m2, __h399);
        let __h402 = cp.sym(sp_q2)?;
        let e2_eq_q2 = cp.trans_chain(&[
            __h400,
            __h401,
            __h402,
        ])?;
        let __h403 = cp.app2_eq(mul_c, e2_eq_q2, r_b)?;
        let __h404 = mk_nat_mul(cp.arena_mut(), q2, b_mod);
        let __h405 = cp.app2_eq(add_c, rb1, __h403)?;
        let __h406 = cp.nat_add_comm(&na, m1, __h404);
        let __h407 = cp.sym(sp_q1)?;
        let e1_eq_q1 = cp.trans_chain(&[
            __h405,
            __h406,
            __h407,
        ])?;
        let __h408 = cp.app2_eq(mul_c, e1_eq_q1, r_b)?;
        let __h409 = mk_nat_mul(cp.arena_mut(), q1, b_mod);
        let __h410 = cp.app2_eq(add_c, rb0, __h408)?;
        let __h411 = cp.nat_add_comm(&na, m0, __h409);
        let __h412 = cp.sym(sp_v)?;
        let e0_eq_v = cp.trans_chain(&[
            __h410,
            __h411,
            __h412,
        ])?;

        let of32_c = cp.arena_mut().mk_const0(C_BV32_OF_NAT);
        let s_of = cp.app_eq(of32_c, e0_eq_v)?;
        let __h413 = mk_bv32_of_nat(cp.arena_mut(), v);
        let __h414 = cp.arena_mut()
                .mk_eq_typed(t32, __h413, vx);
        let fin = cp.ref_thm(
            bv32.of_nat_rep,
            __h414,
        );
        cp.trans_chain(&[s_app, le4_u, s_of, fin])
    })?;

    // `u32_to_le4_le4_to_u32`: `U32_TO_LE4 (LE4_TO_U32 t) = t`
    let u32_to_le4_le4_to_u32 = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let p2 = ty_pair(cp.arena_mut(), b8, b8);
        let p3 = ty_pair(cp.arena_mut(), b8, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let t32 = ty_bv32(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, b4);
        let b_mod = cp.arena_mut().mk_const0(C_BV8_MOD);
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h415 = mk_nat_lt(cp.arena_mut(), nz, b_mod);
        let b_pos = cp.ref_thm(bv8.mod_pos, __h415);

        let c0 = mk_fst(cp.arena_mut(), b8, p3, vt);
        let t1 = mk_snd(cp.arena_mut(), b8, p3, vt);
        let c1 = mk_fst(cp.arena_mut(), b8, p2, t1);
        let t2 = mk_snd(cp.arena_mut(), b8, p2, t1);
        let c2 = mk_fst(cp.arena_mut(), b8, b8, t2);
        let c3 = mk_snd(cp.arena_mut(), b8, b8, t2);
        let r0 = mk_bv8_rep(cp.arena_mut(), c0);
        let r1 = mk_bv8_rep(cp.arena_mut(), c1);
        let r2 = mk_bv8_rep(cp.arena_mut(), c2);
        let r3 = mk_bv8_rep(cp.arena_mut(), c3);
        let __h416 = mk_nat_mul(cp.arena_mut(), r3, b_mod);
        let e2 = mk_nat_add(cp.arena_mut(), r2, __h416);
        let __h417 = mk_nat_mul(cp.arena_mut(), e2, b_mod);
        let e1 = mk_nat_add(cp.arena_mut(), r1, __h417);
        let __h418 = mk_nat_mul(cp.arena_mut(), e1, b_mod);
        let e0 = mk_nat_add(cp.arena_mut(), r0, __h418);

        let lt8_s = {
            let z = cp.arena_mut().mk_fvar(0, b8);
            let __h419 = mk_bv8_rep(cp.arena_mut(), z);
            mk_nat_lt(cp.arena_mut(), __h419, b_mod)
        };
        let r0_lt = cp.use_lemma(bv8.rep_lt_mod, lt8_s, vec![], vec![(0, b8, c0)])?;
        let r1_lt = cp.use_lemma(bv8.rep_lt_mod, lt8_s, vec![], vec![(0, b8, c1)])?;
        let r2_lt = cp.use_lemma(bv8.rep_lt_mod, lt8_s, vec![], vec![(0, b8, c2)])?;
        let r3_lt = cp.use_lemma(bv8.rep_lt_mod, lt8_s, vec![], vec![(0, b8, c3)])?;

        let b2 = mk_nat_mul(cp.arena_mut(), b_mod, b_mod);
        let b3_pow = mk_nat_mul(cp.arena_mut(), b2, b_mod);
        let b4_pow = mk_nat_mul(cp.arena_mut(), b3_pow, b_mod);
        let mul_add_lt_s = {
            let vr = cp.arena_mut().mk_fvar(0, nat);
            let vb = cp.arena_mut().mk_fvar(1, nat);
            let vq = cp.arena_mut().mk_fvar(2, nat);
            let vc = cp.arena_mut().mk_fvar(3, nat);
            let h1 = mk_nat_lt(cp.arena_mut(), vr, vb);
            let h2 = mk_nat_lt(cp.arena_mut(), vq, vc);
            let __h420 = mk_nat_mul(cp.arena_mut(), vq, vb);
            let __h421 = mk_nat_add(cp.arena_mut(), vr, __h420);
            let __h422 = mk_nat_mul(cp.arena_mut(), vc, vb);
            let c = mk_nat_lt(
                cp.arena_mut(),
                __h421,
                __h422,
            );
            let __h423 = mk_c_imp(cp.arena_mut(), h2, c);
            mk_c_imp(cp.arena_mut(), h1, __h423)
        };
        let __h424 = cp.use_lemma(nat_mul_add_lt, mul_add_lt_s, vec![], vec![(0, nat, r2), (1, nat, b_mod), (2, nat, r3), (3, nat, b_mod)])?;
        let e2_lt = cp.mp_many(
            &l,
            __h424,
            &[r2_lt, r3_lt],
        )?;
        let __h425 = cp.use_lemma(nat_mul_add_lt, mul_add_lt_s, vec![], vec![(0, nat, r1), (1, nat, b_mod), (2, nat, e2), (3, nat, b2)])?;
        let e1_lt = cp.mp_many(
            &l,
            __h425,
            &[r1_lt, e2_lt],
        )?;
        let __h426 = cp.use_lemma(nat_mul_add_lt, mul_add_lt_s, vec![], vec![(0, nat, r0), (1, nat, b_mod), (2, nat, e1), (3, nat, b3_pow)])?;
        let e0_lt_b4 = cp.mp_many(
            &l,
            __h426,
            &[r0_lt, e1_lt],
        )?;
        let __h427 = cp.arena_mut().mk_eq_typed(nat, m32, b4_pow);
        let m32_eq = cp.ref_thm(bv32_mod_eq_b4, __h427);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let __h428 = cp.refl(e0)?;
        let __h429 = cp.app2_eq(lt_c, __h428, m32_eq)?;
        let e0_lt_m32 = cp.eq_mp_rev(__h429, e0_lt_b4)?;

        // REP_BV32 (LE4_TO_U32 t) = e0
        let x_tm = mk_le4_to_u32(cp.arena_mut(), vt);
        let __h430 = mk_bv32_of_nat(cp.arena_mut(), e0);
        let __h431 = cp.arena_mut()
                .mk_eq_typed(t32, x_tm, __h430);
        let le4_u = cp.ref_thm(
            le4_to_u32_unfold,
            __h431,
        );
        let rep32_c = cp.arena_mut().mk_const0(C_REP_BV32);
        let ro32_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let __h432 = mk_bv32_of_nat(cp.arena_mut(), v0);
            let __h433 = mk_bv32_rep(cp.arena_mut(), __h432);
            let __h434 = mk_nat_mod(cp.arena_mut(), v0, m32);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h433,
                __h434,
            )
        };
        let __h435 = cp.app_eq(rep32_c, le4_u)?;
        let __h436 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, e0)])?;
        let __h437 = cp.nat_mod_of_lt(&na, e0, m32, e0_lt_m32)?;
        let rep_x_eq = cp.trans_chain(&[
            __h435,
            __h436,
            __h437,
        ])?;

        // Extract DIV and MOD at each level via nat_div_mod_unique
        let __h438 = mk_nat_mul(cp.arena_mut(), e1, b_mod);
        let __h439 = cp.nat_add_comm(&na, r0, __h438);
        let u0 = cp.nat_div_mod_unique(
            &na,
            e0,
            b_mod,
            e1,
            r0,
            b_pos,
            r0_lt,
            __h439,
        )?;
        let div_e0 = cp.conj_l(&l, u0)?;
        let __h440 = mk_nat_mul(cp.arena_mut(), e2, b_mod);
        let __h441 = cp.nat_add_comm(&na, r1, __h440);
        let u1 = cp.nat_div_mod_unique(
            &na,
            e1,
            b_mod,
            e2,
            r1,
            b_pos,
            r1_lt,
            __h441,
        )?;
        let div_e1 = cp.conj_l(&l, u1)?;
        let __h442 = mk_nat_mul(cp.arena_mut(), r3, b_mod);
        let __h443 = cp.nat_add_comm(&na, r2, __h442);
        let u2 = cp.nat_div_mod_unique(
            &na,
            e2,
            b_mod,
            r3,
            r2,
            b_pos,
            r2_lt,
            __h443,
        )?;
        let div_e2 = cp.conj_l(&l, u2)?;

        let div_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_DIV);
        let of8_c = cp.arena_mut().mk_const0(C_BV8_OF_NAT);
        let r_b = cp.refl(b_mod)?;
        let __h444 = cp.app2_eq(div_c, rep_x_eq, r_b)?;
        let q1_eq = cp.trans(__h444, div_e0)?;
        let __h445 = cp.app2_eq(div_c, q1_eq, r_b)?;
        let q2_eq = cp.trans(__h445, div_e1)?;
        let __h446 = cp.app2_eq(div_c, q2_eq, r_b)?;
        let q3_eq = cp.trans(__h446, div_e2)?;

        let of8_rep_s = {
            let z = cp.arena_mut().mk_fvar(0, b8);
            let __h447 = mk_bv8_rep(cp.arena_mut(), z);
            let __h448 = mk_bv8_of_nat(cp.arena_mut(), __h447);
            cp.arena_mut().mk_eq_typed(b8, __h448, z)
        };
        let of8_u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let __h449 = cp.arena_mut().mk_const0(C_ABS_BV8);
            let __h450 = mk_nat_mod(cp.arena_mut(), v0, b_mod);
            let __h451 = mk_bv8_of_nat(cp.arena_mut(), v0);
            let __h452 = cp.arena_mut().mk_app(__h449, __h450);
            cp.arena_mut().mk_eq_typed(
                b8,
                __h451,
                __h452,
            )
        };
        let abs8_c = cp.arena_mut().mk_const0(C_ABS_BV8);
        let of8_from_mod = |cp: &mut CombProof<'_>, n_tm: TermId, c_tm: TermId, mod_eq: Step| -> Result<Step, CombError> {
            let u_n = cp.use_lemma(bv8.of_nat_unfold, of8_u_s, vec![], vec![(0, nat, n_tm)])?;
            let r_tm = mk_bv8_rep(cp.arena_mut(), c_tm);
            let lt_r = cp.use_lemma(bv8.rep_lt_mod, lt8_s, vec![], vec![(0, b8, c_tm)])?;
            let u_r = cp.use_lemma(bv8.of_nat_unfold, of8_u_s, vec![], vec![(0, nat, r_tm)])?;
            let m_r = cp.nat_mod_of_lt(&na, r_tm, b_mod, lt_r)?;
            let __h453 = cp.sym(m_r)?;
            let mod_full = cp.trans(mod_eq, __h453)?;
            let step_abs = cp.app_eq(abs8_c, mod_full)?;
            let fin = cp.use_lemma(bv8.of_nat_rep, of8_rep_s, vec![], vec![(0, b8, c_tm)])?;
            let __h454 = cp.sym(u_r)?;
            cp.trans_chain(&[u_n, step_abs, __h454, fin])
        };

        let __h455 = cp.conj_r(&l, u0)?;
        let __h456 = cp.app_eq(of8_c, rep_x_eq)?;
        let __h457 = of8_from_mod(cp, e0, c0, __h455)?;
        let b0_eq = cp.trans(
            __h456,
            __h457,
        )?;
        let __h458 = cp.conj_r(&l, u1)?;
        let __h459 = cp.app_eq(of8_c, q1_eq)?;
        let __h460 = of8_from_mod(cp, e1, c1, __h458)?;
        let b1_eq = cp.trans(
            __h459,
            __h460,
        )?;
        let __h461 = cp.conj_r(&l, u2)?;
        let __h462 = cp.app_eq(of8_c, q2_eq)?;
        let __h463 = of8_from_mod(cp, e2, c2, __h461)?;
        let b2_eq = cp.trans(
            __h462,
            __h463,
        )?;
        let __h464 = cp.app_eq(of8_c, q3_eq)?;
        let __h465 = cp.use_lemma(bv8.of_nat_rep, of8_rep_s, vec![], vec![(0, b8, c3)])?;
        let b3_eq = cp.trans(
            __h464,
            __h465,
        )?;

        // Reconstruct pair equalities and collapse with pair_surj
        let p_bb = cp.arena_mut().mk_const(C_PAIR, vec![b8, b8]);
        let p_bp2 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p2]);
        let p_bp3 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p3]);
        let __h466 = cp.app2_eq(p_bb, b2_eq, b3_eq)?;
        let __h467 = cp.pair_surj(&l, b8, b8, t2)?;
        let s23 = cp.trans(__h466, __h467)?;
        let __h468 = cp.app2_eq(p_bp2, b1_eq, s23)?;
        let __h469 = cp.pair_surj(&l, b8, p2, t1)?;
        let s123 = cp.trans(__h468, __h469)?;
        let __h470 = cp.app2_eq(p_bp3, b0_eq, s123)?;
        let __h471 = cp.pair_surj(&l, b8, p3, vt)?;
        let s0123 = cp.trans(__h470, __h471)?;

        let u32_u = {
            let z = cp.arena_mut().mk_fvar(0, t32);
            let vz = mk_bv32_rep(cp.arena_mut(), z);
            let zq1 = mk_nat_div(cp.arena_mut(), vz, b_mod);
            let zq2 = mk_nat_div(cp.arena_mut(), zq1, b_mod);
            let zq3 = mk_nat_div(cp.arena_mut(), zq2, b_mod);
            let __h472 = mk_bv8_of_nat(cp.arena_mut(), zq2);
            let __h473 = mk_bv8_of_nat(cp.arena_mut(), zq3);
            let __h474 = mk_bv8_of_nat(cp.arena_mut(), zq1);
            let __h475 = mk_pair(
                        cp.arena_mut(),
                        b8,
                        b8,
                        __h472,
                        __h473,
                    );
            let __h476 = mk_bv8_of_nat(cp.arena_mut(), vz);
            let __h477 = mk_pair(
                    cp.arena_mut(),
                    b8,
                    p2,
                    __h474,
                    __h475,
                );
            let rhs = mk_pair(
                cp.arena_mut(),
                b8,
                p3,
                __h476,
                __h477,
            );
            let __h478 = mk_u32_to_le4(cp.arena_mut(), z);
            let s = cp.arena_mut().mk_eq_typed(b4, __h478, rhs);
            cp.use_lemma(u32_to_le4_unfold, s, vec![], vec![(0, t32, x_tm)])?
        };
        cp.trans(u32_u, s0123)
    })?;

    // `le8_to_u64_u64_to_le8`: `LE8_TO_U64 (U64_TO_LE8 x) = x`
    let le8_to_u64_u64_to_le8 = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b8 = ty_byte8(cp.arena_mut());
        let t32 = ty_bv32(cp.arena_mut());
        let t64 = ty_bv64(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, t64);
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let m64 = cp.arena_mut().mk_const0(C_BV64_MOD);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h479 = mk_nat_lt(cp.arena_mut(), nz, m32);
        let m32_pos = cp.ref_thm(bv32.mod_pos, __h479);

        let v = mk_bv64_rep(cp.arena_mut(), vx);
        let q = mk_nat_div(cp.arena_mut(), v, m32);
        let lo32 = mk_bv32_of_nat(cp.arena_mut(), v);
        let hi32 = mk_bv32_of_nat(cp.arena_mut(), q);
        let lo4 = mk_u32_to_le4(cp.arena_mut(), lo32);
        let hi4 = mk_u32_to_le4(cp.arena_mut(), hi32);
        let p_lh = mk_pair(cp.arena_mut(), b4, b4, lo4, hi4);

        let __h480 = mk_u64_to_le8(cp.arena_mut(), vx);
        let __h481 = cp.arena_mut().mk_eq_typed(b8, __h480, p_lh);
        let u64_u = cp.ref_thm(
            u64_to_le8_unfold,
            __h481,
        );
        let le8_c = cp.arena_mut().mk_const0(C_LE8_TO_U64);
        let s1 = cp.app_eq(le8_c, u64_u)?;
        let le8_u = {
            let vt = cp.arena_mut().mk_fvar(0, b8);
            let __h482 = mk_fst(cp.arena_mut(), b4, b4, vt);
            let __h483 = mk_le4_to_u32(cp.arena_mut(), __h482);
            let rlo = mk_bv32_rep(cp.arena_mut(), __h483);
            let __h484 = mk_snd(cp.arena_mut(), b4, b4, vt);
            let __h485 = mk_le4_to_u32(cp.arena_mut(), __h484);
            let rhi = mk_bv32_rep(cp.arena_mut(), __h485);
            let __h486 = mk_nat_mul(cp.arena_mut(), rhi, m32);
            let __h487 = mk_nat_add(cp.arena_mut(), rlo, __h486);
            let rhs = mk_bv64_of_nat(cp.arena_mut(), __h487);
            let __h488 = mk_le8_to_u64(cp.arena_mut(), vt);
            let s = cp.arena_mut().mk_eq_typed(t64, __h488, rhs);
            cp.use_lemma(le8_to_u64_unfold, s, vec![], vec![(0, b8, p_lh)])?
        };

        let le4_c = cp.arena_mut().mk_const0(C_LE4_TO_U32);
        let rep32_c = cp.arena_mut().mk_const0(C_REP_BV32);
        let rt32_s = {
            let z = cp.arena_mut().mk_fvar(0, t32);
            let __h489 = mk_u32_to_le4(cp.arena_mut(), z);
            let __h490 = mk_le4_to_u32(cp.arena_mut(), __h489);
            cp.arena_mut().mk_eq_typed(t32, __h490, z)
        };
        let ro32_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h491 = mk_bv32_of_nat(cp.arena_mut(), z);
            let __h492 = mk_bv32_rep(cp.arena_mut(), __h491);
            let __h493 = mk_nat_mod(cp.arena_mut(), z, m32);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h492,
                __h493,
            )
        };
        let __h494 = cp.fst_pair(&l, b4, b4, lo4, hi4)?;
        let __h495 = cp.app_eq(le4_c, __h494)?;
        let __h496 = cp.use_lemma(le4_to_u32_u32_to_le4, rt32_s, vec![], vec![(0, t32, lo32)])?;
        let __h497 = cp.app_eq(rep32_c, __h495)?;
        let __h498 = cp.app_eq(rep32_c, __h496)?;
        let __h499 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, v)])?;
        let lo_eq = cp.trans_chain(&[
            __h497,
            __h498,
            __h499,
        ])?;
        let __h500 = cp.snd_pair(&l, b4, b4, lo4, hi4)?;
        let __h501 = cp.app_eq(le4_c, __h500)?;
        let __h502 = cp.use_lemma(le4_to_u32_u32_to_le4, rt32_s, vec![], vec![(0, t32, hi32)])?;
        let __h503 = cp.app_eq(rep32_c, __h501)?;
        let __h504 = cp.app_eq(rep32_c, __h502)?;
        let __h505 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, q)])?;
        let hi_mod_eq = cp.trans_chain(&[
            __h503,
            __h504,
            __h505,
        ])?;

        // q < m32 since v < m64 = m32 * m32
        let __h506 = mk_nat_lt(cp.arena_mut(), v, m64);
        let v_lt_m64 = cp.ref_thm(bv64.rep_lt_mod, __h506);
        let __h507 = mk_nat_mul(cp.arena_mut(), m32, m32);
        let __h508 = cp.arena_mut().mk_eq_typed(nat, m64, __h507);
        let m64_eq = cp.ref_thm(
            bv64_mod_eq_u32_sq,
            __h508,
        );
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let __h509 = cp.refl(v)?;
        let __h510 = cp.app2_eq(lt_c, __h509, m64_eq)?;
        let v_lt_sq = cp.eq_mp(__h510, v_lt_m64)?;
        let div_lt_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let v2 = cp.arena_mut().mk_fvar(2, nat);
            let h1 = mk_nat_lt(cp.arena_mut(), nz, v1);
            let __h511 = mk_nat_mul(cp.arena_mut(), v2, v1);
            let h2 = mk_nat_lt(cp.arena_mut(), v0, __h511);
            let __h512 = mk_nat_div(cp.arena_mut(), v0, v1);
            let c = mk_nat_lt(cp.arena_mut(), __h512, v2);
            let __h513 = mk_c_imp(cp.arena_mut(), h2, c);
            mk_c_imp(cp.arena_mut(), h1, __h513)
        };
        let __h514 = cp.use_lemma(nat_div_lt_of_lt_mul, div_lt_s, vec![], vec![(0, nat, v), (1, nat, m32), (2, nat, m32)])?;
        let q_lt_m32 = cp.mp_many(
            &l,
            __h514,
            &[m32_pos, v_lt_sq],
        )?;
        let __h515 = cp.nat_mod_of_lt(&na, q, m32, q_lt_m32)?;
        let hi_eq = cp.trans(hi_mod_eq, __h515)?;

        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let __h516 = cp.nat_div_mod_spec(&na, v, m32, m32_pos)?;
        let sp_v = cp.conj_r(&l, __h516)?;
        let __h517 = cp.refl(m32)?;
        let __h518 = cp.app2_eq(mul_c, hi_eq, __h517)?;
        let __h519 = mk_nat_mod(cp.arena_mut(), v, m32);
        let __h520 = mk_nat_mul(cp.arena_mut(), q, m32);
        let __h521 = cp.app2_eq(add_c, lo_eq, __h518)?;
        let __h522 = cp.nat_add_comm(&na, __h519, __h520);
        let __h523 = cp.sym(sp_v)?;
        let sum_eq = cp.trans_chain(&[
            __h521,
            __h522,
            __h523,
        ])?;
        let of64_c = cp.arena_mut().mk_const0(C_BV64_OF_NAT);
        let __h524 = mk_bv64_of_nat(cp.arena_mut(), v);
        let __h525 = cp.arena_mut()
                .mk_eq_typed(t64, __h524, vx);
        let fin = cp.ref_thm(
            bv64.of_nat_rep,
            __h525,
        );
        let __h526 = cp.app_eq(of64_c, sum_eq)?;
        cp.trans_chain(&[s1, le8_u, __h526, fin])
    })?;

    // `u64_to_le8_le8_to_u64`: `U64_TO_LE8 (LE8_TO_U64 t) = t`
    let u64_to_le8_le8_to_u64 = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b8 = ty_byte8(cp.arena_mut());
        let t32 = ty_bv32(cp.arena_mut());
        let t64 = ty_bv64(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, b8);
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let m64 = cp.arena_mut().mk_const0(C_BV64_MOD);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h527 = mk_nat_lt(cp.arena_mut(), nz, m32);
        let m32_pos = cp.ref_thm(bv32.mod_pos, __h527);

        let f_t = mk_fst(cp.arena_mut(), b4, b4, vt);
        let s_t = mk_snd(cp.arena_mut(), b4, b4, vt);
        let u_lo = mk_le4_to_u32(cp.arena_mut(), f_t);
        let u_hi = mk_le4_to_u32(cp.arena_mut(), s_t);
        let r_lo = mk_bv32_rep(cp.arena_mut(), u_lo);
        let r_hi = mk_bv32_rep(cp.arena_mut(), u_hi);
        let __h528 = mk_nat_mul(cp.arena_mut(), r_hi, m32);
        let val = mk_nat_add(cp.arena_mut(), r_lo, __h528);

        let lt32_s = {
            let z = cp.arena_mut().mk_fvar(0, t32);
            let __h529 = mk_bv32_rep(cp.arena_mut(), z);
            mk_nat_lt(cp.arena_mut(), __h529, m32)
        };
        let rlo_lt = cp.use_lemma(bv32.rep_lt_mod, lt32_s, vec![], vec![(0, t32, u_lo)])?;
        let rhi_lt = cp.use_lemma(bv32.rep_lt_mod, lt32_s, vec![], vec![(0, t32, u_hi)])?;
        let mul_add_lt_s = {
            let vr = cp.arena_mut().mk_fvar(0, nat);
            let vb = cp.arena_mut().mk_fvar(1, nat);
            let vq = cp.arena_mut().mk_fvar(2, nat);
            let vc = cp.arena_mut().mk_fvar(3, nat);
            let h1 = mk_nat_lt(cp.arena_mut(), vr, vb);
            let h2 = mk_nat_lt(cp.arena_mut(), vq, vc);
            let __h530 = mk_nat_mul(cp.arena_mut(), vq, vb);
            let __h531 = mk_nat_add(cp.arena_mut(), vr, __h530);
            let __h532 = mk_nat_mul(cp.arena_mut(), vc, vb);
            let c = mk_nat_lt(
                cp.arena_mut(),
                __h531,
                __h532,
            );
            let __h533 = mk_c_imp(cp.arena_mut(), h2, c);
            mk_c_imp(cp.arena_mut(), h1, __h533)
        };
        let __h534 = cp.use_lemma(nat_mul_add_lt, mul_add_lt_s, vec![], vec![(0, nat, r_lo), (1, nat, m32), (2, nat, r_hi), (3, nat, m32)])?;
        let val_lt_sq = cp.mp_many(
            &l,
            __h534,
            &[rlo_lt, rhi_lt],
        )?;
        let __h535 = mk_nat_mul(cp.arena_mut(), m32, m32);
        let __h536 = cp.arena_mut().mk_eq_typed(nat, m64, __h535);
        let m64_eq = cp.ref_thm(
            bv64_mod_eq_u32_sq,
            __h536,
        );
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let __h537 = cp.refl(val)?;
        let __h538 = cp.app2_eq(lt_c, __h537, m64_eq)?;
        let val_lt_m64 = cp.eq_mp_rev(__h538, val_lt_sq)?;

        let x_tm = mk_le8_to_u64(cp.arena_mut(), vt);
        let __h539 = mk_bv64_of_nat(cp.arena_mut(), val);
        let __h540 = cp.arena_mut()
                .mk_eq_typed(t64, x_tm, __h539);
        let le8_u = cp.ref_thm(
            le8_to_u64_unfold,
            __h540,
        );
        let rep64_c = cp.arena_mut().mk_const0(C_REP_BV64);
        let ro64_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h541 = mk_bv64_of_nat(cp.arena_mut(), z);
            let __h542 = mk_bv64_rep(cp.arena_mut(), __h541);
            let __h543 = mk_nat_mod(cp.arena_mut(), z, m64);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h542,
                __h543,
            )
        };
        let __h544 = cp.app_eq(rep64_c, le8_u)?;
        let __h545 = cp.use_lemma(bv64.rep_of_nat, ro64_s, vec![], vec![(0, nat, val)])?;
        let __h546 = cp.nat_mod_of_lt(&na, val, m64, val_lt_m64)?;
        let rep_x = cp.trans_chain(&[
            __h544,
            __h545,
            __h546,
        ])?;

        let __h547 = mk_nat_mul(cp.arena_mut(), r_hi, m32);
        let __h548 = cp.nat_add_comm(&na, r_lo, __h547);
        let u_dm = cp.nat_div_mod_unique(
            &na,
            val,
            m32,
            r_hi,
            r_lo,
            m32_pos,
            rlo_lt,
            __h548,
        )?;
        let div_val = cp.conj_l(&l, u_dm)?;
        let mod_val = cp.conj_r(&l, u_dm)?;

        let of32_c = cp.arena_mut().mk_const0(C_BV32_OF_NAT);
        let abs32_c = cp.arena_mut().mk_const0(C_ABS_BV32);
        let div_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_DIV);
        let u32_le4_c = cp.arena_mut().mk_const0(C_U32_TO_LE4);

        let of32_u_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h549 = mk_nat_mod(cp.arena_mut(), z, m32);
            let __h550 = mk_bv32_of_nat(cp.arena_mut(), z);
            let __h551 = cp.arena_mut().mk_app(abs32_c, __h549);
            cp.arena_mut().mk_eq_typed(
                t32,
                __h550,
                __h551,
            )
        };
        let of32_rep_s = {
            let z = cp.arena_mut().mk_fvar(0, t32);
            let __h552 = mk_bv32_rep(cp.arena_mut(), z);
            let __h553 = mk_bv32_of_nat(cp.arena_mut(), __h552);
            cp.arena_mut().mk_eq_typed(t32, __h553, z)
        };
        let rt_b4_s = {
            let z = cp.arena_mut().mk_fvar(0, b4);
            let __h554 = mk_le4_to_u32(cp.arena_mut(), z);
            let __h555 = mk_u32_to_le4(cp.arena_mut(), __h554);
            cp.arena_mut().mk_eq_typed(b4, __h555, z)
        };

        // lo component: U32_TO_LE4 (BV32_OF_NAT (REP x)) = f_t
        let __h556 = cp.nat_mod_of_lt(&na, r_lo, m32, rlo_lt)?;
        let __h557 = cp.sym(__h556)?;
        let __h558 = cp.trans(mod_val, __h557)?;
        let __h559 = cp.use_lemma(bv32.of_nat_unfold, of32_u_s, vec![], vec![(0, nat, r_lo)])?;
        let __h560 = cp.app_eq(of32_c, rep_x)?;
        let __h561 = cp.use_lemma(bv32.of_nat_unfold, of32_u_s, vec![], vec![(0, nat, val)])?;
        let __h562 = cp.app_eq(abs32_c, __h558)?;
        let __h563 = cp.sym(__h559)?;
        let __h564 = cp.use_lemma(bv32.of_nat_rep, of32_rep_s, vec![], vec![(0, t32, u_lo)])?;
        let lo_u32_eq = cp.trans_chain(&[
            __h560,
            __h561,
            __h562,
            __h563,
            __h564,
        ])?;
        let __h565 = cp.app_eq(u32_le4_c, lo_u32_eq)?;
        let __h566 = cp.use_lemma(u32_to_le4_le4_to_u32, rt_b4_s, vec![], vec![(0, b4, f_t)])?;
        let lo_b4_eq = cp.trans(
            __h565,
            __h566,
        )?;

        // hi component: U32_TO_LE4 (BV32_OF_NAT (DIV (REP x) M32)) = s_t
        let __h567 = cp.refl(m32)?;
        let __h568 = cp.app2_eq(div_c, rep_x, __h567)?;
        let q_eq = cp.trans(__h568, div_val)?;
        let __h569 = cp.app_eq(of32_c, q_eq)?;
        let __h570 = cp.use_lemma(bv32.of_nat_rep, of32_rep_s, vec![], vec![(0, t32, u_hi)])?;
        let hi_u32_eq = cp.trans(
            __h569,
            __h570,
        )?;
        let __h571 = cp.app_eq(u32_le4_c, hi_u32_eq)?;
        let __h572 = cp.use_lemma(u32_to_le4_le4_to_u32, rt_b4_s, vec![], vec![(0, b4, s_t)])?;
        let hi_b4_eq = cp.trans(
            __h571,
            __h572,
        )?;

        let p_b4 = cp.arena_mut().mk_const(C_PAIR, vec![b4, b4]);
        let __h573 = cp.app2_eq(p_b4, lo_b4_eq, hi_b4_eq)?;
        let __h574 = cp.pair_surj(&l, b4, b4, vt)?;
        let pair_eq = cp.trans(__h573, __h574)?;
        let u64_u = {
            let z = cp.arena_mut().mk_fvar(0, t64);
            let rz = mk_bv64_rep(cp.arena_mut(), z);
            let __h575 = mk_bv32_of_nat(cp.arena_mut(), rz);
            let __h576 = mk_nat_div(cp.arena_mut(), rz, m32);
            let __h577 = mk_bv32_of_nat(cp.arena_mut(), __h576);
            let __h578 = mk_u32_to_le4(cp.arena_mut(), __h575);
            let __h579 = mk_u32_to_le4(cp.arena_mut(), __h577);
            let rhs = mk_pair(
                cp.arena_mut(),
                b4,
                b4,
                __h578,
                __h579,
            );
            let __h580 = mk_u64_to_le8(cp.arena_mut(), z);
            let s = cp.arena_mut().mk_eq_typed(b8, __h580, rhs);
            cp.use_lemma(u64_to_le8_unfold, s, vec![], vec![(0, t64, x_tm)])?
        };
        cp.trans(u64_u, pair_eq)
    })?;

    // 5. `Bv32` Successor, Model Theorem, and Categorical Uniqueness up to Isomorphism
    let mk_bv32_suc_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let t32 = ty_bv32(a);
        let vx = a.mk_fvar(0, t32);
        let __h581 = mk_bv32_rep(a, vx);
        let __h582 = mk_nat_suc(a, __h581);
        let body = mk_bv32_of_nat(a, __h582);
        Ok(mk_lam(a, 0, t32, body))
    };
    let bv32_suc_def = admit_def_const_safe(core, C_BV32_SUC, 0, register_bv_sigs, mk_bv32_suc_rhs)?;
    let bv32_suc_unfold = admit_unfold_safe(
        core,
        C_BV32_SUC,
        0,
        bv32_suc_def,
        |a| vec![ty_bv32(a)],
        register_bv_sigs,
        mk_bv32_suc_rhs,
    )?;

    // `bv32_iter_step_eq_of_nat`: `ITER_STEP BV32_ZERO BV32_SUC n = BV32_OF_NAT n`
    let bv32_iter_step_eq_of_nat = admit_factored_thm(core, register_bv_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let t32 = ty_bv32(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let z32 = mk_bv32_zero(cp.arena_mut());
        let s32 = cp.arena_mut().mk_const0(C_BV32_SUC);
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let of32_c = cp.arena_mut().mk_const0(C_BV32_OF_NAT);
        let abs32_c = cp.arena_mut().mk_const0(C_ABS_BV32);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let __h583 = mk_nat_lt(cp.arena_mut(), nz, m32);
        let m32_pos = cp.ref_thm(bv32.mod_pos, __h583);

        let __h584 = mk_iter_step(cp.arena_mut(), t32, z32, s32, vn);
        let __h585 = mk_bv32_of_nat(cp.arena_mut(), vn);
        let __h586 = cp.arena_mut().mk_eq_typed(
                t32,
                __h584,
                __h585,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h586,
        );
        let base = {
            let tv0 = cp.arena_mut().ty_var(0);
            let fty = cp.arena_mut().ty_fun(tv0, tv0);
            let iz_s = {
                let zz = cp.arena_mut().mk_fvar(0, tv0);
                let zs = cp.arena_mut().mk_fvar(1, fty);
                let __h587 = mk_iter_step(cp.arena_mut(), tv0, zz, zs, nz);
                cp.arena_mut()
                    .mk_eq_typed(tv0, __h587, zz)
            };
            let t32_32 = cp.arena_mut().ty_fun(t32, t32);
            let iz = cp.use_lemma(
                iter_step_zero,
                iz_s,
                vec![(0, t32)],
                vec![(0, t32, z32), (1, t32_32, s32)],
            )?;
            let __h588 = mk_bv32_of_nat(cp.arena_mut(), nz);
            let __h589 = cp.arena_mut()
                    .mk_eq_typed(t32, z32, __h588);
            let zd = cp.ref_thm(
                bv32.zero_def,
                __h589,
            );
            cp.trans(iz, zd)?
        };

        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h590 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h590, a_pk)?;

        let is_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let fty = cp.arena_mut().ty_fun(tv0, tv0);
            let zz = cp.arena_mut().mk_fvar(0, tv0);
            let zs = cp.arena_mut().mk_fvar(1, fty);
            let zn = cp.arena_mut().mk_fvar(2, nat);
            let __h591 = mk_nat_suc(cp.arena_mut(), zn);
            let lhs = mk_iter_step(cp.arena_mut(), tv0, zz, zs, __h591);
            let __h592 = mk_iter_step(cp.arena_mut(), tv0, zz, zs, zn);
            let rhs = cp.arena_mut().mk_app(zs, __h592);
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let t32_32 = cp.arena_mut().ty_fun(t32, t32);
        let t1 = cp.use_lemma(
            iter_step_suc,
            is_s,
            vec![(0, t32)],
            vec![(0, t32, z32), (1, t32_32, s32), (2, nat, vk)],
        )?;
        let t2 = cp.app_eq(s32, ih)?;
        let suc_u_s = {
            let zx = cp.arena_mut().mk_fvar(0, t32);
            let __h593 = mk_bv32_rep(cp.arena_mut(), zx);
            let __h594 = mk_nat_suc(cp.arena_mut(), __h593);
            let __h595 = mk_bv32_suc(cp.arena_mut(), zx);
            let __h596 = mk_bv32_of_nat(cp.arena_mut(), __h594);
            cp.arena_mut().mk_eq_typed(
                t32,
                __h595,
                __h596,
            )
        };
        let __h597 = vec![(0, t32, mk_bv32_of_nat(cp.arena_mut(), vk))];
        let t3 = cp.use_lemma(
            bv32_suc_unfold,
            suc_u_s,
            vec![],
            __h597,
        )?;
        let ro32_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h598 = mk_bv32_of_nat(cp.arena_mut(), z);
            let __h599 = mk_bv32_rep(cp.arena_mut(), __h598);
            let __h600 = mk_nat_mod(cp.arena_mut(), z, m32);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h599,
                __h600,
            )
        };
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let __h601 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, vk)])?;
        let __h602 = cp.app_eq(suc_c, __h601)?;
        let t4 = cp.app_eq(
            of32_c,
            __h602,
        )?;
        // OF_NAT (S (MOD k M)) = OF_NAT (S k) via MOD (MOD k M + 1) M = MOD (k + 1) M
        let mk_m = mk_nat_mod(cp.arena_mut(), vk, m32);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let __h603 = cp.nat_add_zero_r(&na, mk_m);
        let __h604 = cp.nat_add_suc_r(&na, mk_m, nz);
        let __h605 = cp.app_eq(suc_c, __h603)?;
        let __h606 = cp.trans(__h604, __h605)?;
        let s_mk_eq = cp.sym(__h606)?;
        let __h607 = cp.nat_add_zero_r(&na, vk);
        let __h608 = cp.nat_add_suc_r(&na, vk, nz);
        let __h609 = cp.app_eq(suc_c, __h607)?;
        let s_k_eq = cp.trans(__h608, __h609)?;
        let r_m = cp.refl(m32)?;
        let __h610 = cp.app2_eq(nmod_c, s_mk_eq, r_m)?;
        let __h611 = ref_mod_add_side(cp, &pc, nat_mod_add_l, true, vk, one, m32, m32_pos)?;
        let __h612 = cp.app2_eq(nmod_c, s_k_eq, r_m)?;
        let mod_eq = cp.trans_chain(&[
            __h610,
            __h611,
            __h612,
        ])?;
        let of32_u_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h613 = mk_nat_mod(cp.arena_mut(), z, m32);
            let __h614 = mk_bv32_of_nat(cp.arena_mut(), z);
            let __h615 = cp.arena_mut().mk_app(abs32_c, __h613);
            cp.arena_mut().mk_eq_typed(
                t32,
                __h614,
                __h615,
            )
        };
        let __h616 = vec![(0, nat, mk_nat_suc(cp.arena_mut(), mk_m))];
        let __h617 = cp.use_lemma(bv32.of_nat_unfold, of32_u_s, vec![], vec![(0, nat, sk)])?;
        let __h618 = cp.use_lemma(bv32.of_nat_unfold, of32_u_s, vec![], __h616)?;
        let __h619 = cp.app_eq(abs32_c, mod_eq)?;
        let __h620 = cp.sym(__h617)?;
        let t5 = cp.trans_chain(&[
            __h618,
            __h619,
            __h620,
        ])?;

        let res = cp.trans_chain(&[t1, t2, t3, t4, t5])?;
        let __h621 = cp.beta(pred, sk)?;
        let psk_app = cp.eq_mp_rev(__h621, res)?;
        let __h622 = cp.disch(&l, pk_app, psk_app)?;
        let step = cp.forall_intro(&l, 10, nat, __h622)?;
        let all = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all, vn)
    })?;

    let is_bv32_model_def = admit_def_const_safe(
        core,
        C_IS_BV32_MODEL,
        1,
        register_bv_sigs,
        mk_is_bv32_model_rhs,
    )?;
    let is_bv32_model_unfold = admit_unfold_safe(
        core,
        C_IS_BV32_MODEL,
        1,
        is_bv32_model_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let a_a = a.ty_fun(tv0, tv0);
            let a_a_a = a.ty_fun(tv0, a_a);
            let a_b = a.ty_fun(tv0, b);
            let a_a_b = a.ty_fun(tv0, a_b);
            vec![tv0, a_a, a_a_a, a_a_a, a_a_b]
        },
        register_bv_sigs,
        mk_is_bv32_model_rhs,
    )?;

    // Helper: unfold schema for `IS_BV32_MODEL`
    let mk_model_unf_schema = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let a_a = a.ty_fun(tv0, tv0);
        let a_a_a = a.ty_fun(tv0, a_a);
        let a_b = a.ty_fun(tv0, b);
        let a_a_b = a.ty_fun(tv0, a_b);
        let vz = a.mk_fvar(0, tv0);
        let vs = a.mk_fvar(1, a_a);
        let vadd = a.mk_fvar(2, a_a_a);
        let vmul = a.mk_fvar(3, a_a_a);
        let vlt = a.mk_fvar(4, a_a_b);
        let c = a.mk_const(C_IS_BV32_MODEL, vec![tv0]);
        let lhs = crate::logic::mk_app_many(a, c, &[vz, vs, vadd, vmul, vlt]);
        let vx = a.mk_fvar(5, tv0);
        let vy = a.mk_fvar(6, tv0);
        let vm = a.mk_fvar(7, nat);
        let vn = a.mk_fvar(8, nat);
        let m32 = a.mk_const0(C_BV32_MOD);
        let c1 = {
            let lt = mk_nat_lt(a, vn, m32);
            let it = mk_iter_step(a, tv0, vz, vs, vn);
            let eq = a.mk_eq_typed(tv0, it, vx);
            let __h623 = mk_c_and(a, lt, eq);
            let __h624 = mk_c_exists(a, 8, nat, __h623);
            mk_c_forall(a, 5, tv0, __h624)
        };
        let c2 = {
            let ltm = mk_nat_lt(a, vm, m32);
            let ltn = mk_nat_lt(a, vn, m32);
            let itm = mk_iter_step(a, tv0, vz, vs, vm);
            let itn = mk_iter_step(a, tv0, vz, vs, vn);
            let eq_it = a.mk_eq_typed(tv0, itm, itn);
            let eq_mn = a.mk_eq_typed(nat, vm, vn);
            let __h625 = mk_c_imp(a, eq_it, eq_mn);
            let __h626 = mk_c_imp(a, ltn, __h625);
            let __h627 = mk_c_imp(a, ltm, __h626);
            let __h628 = mk_c_forall(a, 8, nat, __h627);
            mk_c_forall(
                a,
                7,
                nat,
                __h628,
            )
        };
        let __h629 = mk_iter_step(a, tv0, vz, vs, m32);
        let c3 = a.mk_eq_typed(tv0, __h629, vz);
        let c4 = {
            let __h630 = mk_app2(a, vadd, vx, vz);
            let __h631 = a.mk_eq_typed(tv0, __h630, vx);
            let p1 = mk_c_forall(a, 5, tv0, __h631);
            let sy = a.mk_app(vs, vy);
            let __h632 = mk_app2(a, vadd, vx, vy);
            let __h633 = mk_app2(a, vadd, vx, sy);
            let __h634 = a.mk_app(vs, __h632);
            let __h635 = a.mk_eq_typed(tv0, __h633, __h634);
            let __h636 = mk_c_forall(
                    a,
                    6,
                    tv0,
                    __h635,
                );
            let p2 = mk_c_forall(
                a,
                5,
                tv0,
                __h636,
            );
            mk_c_and(a, p1, p2)
        };
        let c5 = {
            let __h637 = mk_app2(a, vmul, vx, vz);
            let __h638 = a.mk_eq_typed(tv0, __h637, vz);
            let p1 = mk_c_forall(a, 5, tv0, __h638);
            let sy = a.mk_app(vs, vy);
            let __h639 = mk_app2(a, vmul, vx, vy);
            let __h640 = mk_app2(a, vmul, vx, sy);
            let __h641 = mk_app2(a, vadd, __h639, vx);
            let __h642 = a.mk_eq_typed(
                        tv0,
                        __h640,
                        __h641,
                    );
            let __h643 = mk_c_forall(
                    a,
                    6,
                    tv0,
                    __h642,
                );
            let p2 = mk_c_forall(
                a,
                5,
                tv0,
                __h643,
            );
            mk_c_and(a, p1, p2)
        };
        let c6 = {
            let ltm = mk_nat_lt(a, vm, m32);
            let ltn = mk_nat_lt(a, vn, m32);
            let itm = mk_iter_step(a, tv0, vz, vs, vm);
            let itn = mk_iter_step(a, tv0, vz, vs, vn);
            let __h644 = mk_app2(a, vlt, itm, itn);
            let __h645 = mk_nat_lt(a, vm, vn);
            let eq_c = a.mk_eq_typed(b, __h644, __h645);
            let __h646 = mk_c_imp(a, ltn, eq_c);
            let __h647 = mk_c_imp(a, ltm, __h646);
            let __h648 = mk_c_forall(a, 8, nat, __h647);
            mk_c_forall(a, 7, nat, __h648)
        };
        let __h649 = mk_c_and(a, c5, c6);
        let __h650 = mk_c_and(a, c4, __h649);
        let __h651 = mk_c_and(a, c3, __h650);
        let __h652 = mk_c_and(a, c2, __h651);
        let rhs = mk_c_and(
            a,
            c1,
            __h652,
        );
        Ok(a.mk_eq_typed(b, lhs, rhs))
    };

    // `bv32_is_model`: `IS_BV32_MODEL BV32_ZERO BV32_SUC BV32_ADD BV32_MUL BV32_LTU`
    let bv32_is_model = admit_factored_thm(core, register_bv_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let t32 = ty_bv32(cp.arena_mut());
        let t32_32 = cp.arena_mut().ty_fun(t32, t32);
        let t32_bin = cp.arena_mut().ty_fun(t32, t32_32);
        let t32_cmp = {
            let t = cp.arena_mut().ty_fun(t32, b);
            cp.arena_mut().ty_fun(t32, t)
        };
        let z32 = mk_bv32_zero(cp.arena_mut());
        let s32 = cp.arena_mut().mk_const0(C_BV32_SUC);
        let add32 = cp.arena_mut().mk_const0(C_BV32_ADD);
        let mul32 = cp.arena_mut().mk_const0(C_BV32_MUL);
        let ltu32 = cp.arena_mut().mk_const0(C_BV32_LTU);
        let of32_c = cp.arena_mut().mk_const0(C_BV32_OF_NAT);
        let rep32_c = cp.arena_mut().mk_const0(C_REP_BV32);
        let abs32_c = cp.arena_mut().mk_const0(C_ABS_BV32);
        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let __h653 = mk_nat_lt(cp.arena_mut(), nz, m32);
        let m32_pos = cp.ref_thm(bv32.mod_pos, __h653);

        let iter_of_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h654 = mk_iter_step(cp.arena_mut(), t32, z32, s32, z);
            let __h655 = mk_bv32_of_nat(cp.arena_mut(), z);
            cp.arena_mut().mk_eq_typed(
                t32,
                __h654,
                __h655,
            )
        };
        let ro32_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h656 = mk_bv32_of_nat(cp.arena_mut(), z);
            let __h657 = mk_bv32_rep(cp.arena_mut(), __h656);
            let __h658 = mk_nat_mod(cp.arena_mut(), z, m32);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h657,
                __h658,
            )
        };
        let of32_u_s = {
            let z = cp.arena_mut().mk_fvar(0, nat);
            let __h659 = mk_nat_mod(cp.arena_mut(), z, m32);
            let __h660 = mk_bv32_of_nat(cp.arena_mut(), z);
            let __h661 = cp.arena_mut().mk_app(abs32_c, __h659);
            cp.arena_mut().mk_eq_typed(
                t32,
                __h660,
                __h661,
            )
        };

        let vx = cp.arena_mut().mk_fvar(5, t32);
        let vy = cp.arena_mut().mk_fvar(6, t32);
        let vm = cp.arena_mut().mk_fvar(7, nat);
        let vn = cp.arena_mut().mk_fvar(8, nat);

        // c1: ∀x. ∃n. n < M ∧ iter n = x
        let th_c1 = {
            let rx = mk_bv32_rep(cp.arena_mut(), vx);
            let __h662 = cp.arena_mut().mk_fvar(0, t32);
            let __h663 = mk_bv32_rep(cp.arena_mut(), __h662);
            let __h664 = mk_nat_lt(cp.arena_mut(), __h663, m32);
            let lt_rx = cp.use_lemma(
                bv32.rep_lt_mod,
                __h664,
                vec![],
                vec![(0, t32, vx)],
            )?;
            let __h665 = cp.arena_mut().mk_fvar(0, t32);
            let __h666 = mk_bv32_rep(cp.arena_mut(), __h665);
            let __h667 = mk_bv32_of_nat(cp.arena_mut(), __h666);
            let __h668 = cp.arena_mut().mk_fvar(0, t32);
            let __h669 = cp.arena_mut().mk_eq_typed(
                        t32,
                        __h667,
                        __h668,
                    );
            let __h670 = cp.use_lemma(bv32_iter_step_eq_of_nat, iter_of_s, vec![], vec![(0, nat, rx)])?;
            let __h671 = cp.use_lemma(
                    bv32.of_nat_rep,
                    __h669,
                    vec![],
                    vec![(0, t32, vx)],
                )?;
            let it_rx = cp.trans(
                __h670,
                __h671,
            )?;
            let both = cp.conj(&l, lt_rx, it_rx)?;
            let pred = {
                let lt = mk_nat_lt(cp.arena_mut(), vn, m32);
                let __h672 = mk_iter_step(cp.arena_mut(), t32, z32, s32, vn);
                let eq = cp.arena_mut().mk_eq_typed(
                    t32,
                    __h672,
                    vx,
                );
                let __h673 = mk_c_and(cp.arena_mut(), lt, eq);
                mk_lam(cp.arena_mut(), 8, nat, __h673)
            };
            let ex = cp.exists_intro(&l, nat, pred, rx, both)?;
            cp.forall_intro(&l, 5, t32, ex)?
        };

        // c2: ∀m n. m < M ==> n < M ==> iter m = iter n ==> m = n
        let th_c2 = {
            let ltm = mk_nat_lt(cp.arena_mut(), vm, m32);
            let ltn = mk_nat_lt(cp.arena_mut(), vn, m32);
            let itm = mk_iter_step(cp.arena_mut(), t32, z32, s32, vm);
            let itn = mk_iter_step(cp.arena_mut(), t32, z32, s32, vn);
            let eq_it = cp.arena_mut().mk_eq_typed(t32, itm, itn);
            let a_ltm = cp.assume(ltm);
            let a_ltn = cp.assume(ltn);
            let a_eq = cp.assume(eq_it);
            let __h674 = cp.use_lemma(bv32_iter_step_eq_of_nat, iter_of_s, vec![], vec![(0, nat, vm)])?;
            let __h675 = cp.app_eq(rep32_c, __h674)?;
            let __h676 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, vm)])?;
            let __h677 = cp.nat_mod_of_lt(&na, vm, m32, a_ltm)?;
            let rep_m = cp.trans_chain(&[
                __h675,
                __h676,
                __h677,
            ])?;
            let __h678 = cp.use_lemma(bv32_iter_step_eq_of_nat, iter_of_s, vec![], vec![(0, nat, vn)])?;
            let __h679 = cp.app_eq(rep32_c, __h678)?;
            let __h680 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, vn)])?;
            let __h681 = cp.nat_mod_of_lt(&na, vn, m32, a_ltn)?;
            let rep_n = cp.trans_chain(&[
                __h679,
                __h680,
                __h681,
            ])?;
            let __h682 = cp.sym(rep_m)?;
            let __h683 = cp.app_eq(rep32_c, a_eq)?;
            let eq_mn = cp.trans_chain(&[__h682, __h683, rep_n])?;
            let imp = cp.disch_many(&l, &[ltm, ltn, eq_it], eq_mn)?;
            cp.forall_intro_many(&l, &[(7, nat), (8, nat)], imp)?
        };

        // c3: iter M = BV32_ZERO
        let th_c3 = {
            let t1 = cp.use_lemma(bv32_iter_step_eq_of_nat, iter_of_s, vec![], vec![(0, nat, m32)])?;
            // MOD M M = MOD (0 + M) M = MOD 0 M
            let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
            let __h684 = cp.nat_add_zero_l(&na, m32);
            let __h685 = cp.sym(__h684)?;
            let __h686 = cp.refl(m32)?;
            let __h687 = cp.app2_eq(nmod_c, __h685, __h686)?;
            let __h688 = ref_mod_add_self(cp, &pc, nat_mod_add_self, nz, m32, m32_pos)?;
            let mod_mm = cp.trans(
                __h687,
                __h688,
            )?;
            let __h689 = cp.use_lemma(bv32.of_nat_unfold, of32_u_s, vec![], vec![(0, nat, nz)])?;
            let __h690 = mk_bv32_of_nat(cp.arena_mut(), nz);
            let __h691 = cp.arena_mut()
                        .mk_eq_typed(t32, z32, __h690);
            let __h692 = cp.ref_thm(
                    bv32.zero_def,
                    __h691,
                );
            let __h693 = cp.use_lemma(bv32.of_nat_unfold, of32_u_s, vec![], vec![(0, nat, m32)])?;
            let __h694 = cp.app_eq(abs32_c, mod_mm)?;
            let __h695 = cp.sym(__h689)?;
            let __h696 = cp.sym(__h692)?;
            let t2 = cp.trans_chain(&[
                __h693,
                __h694,
                __h695,
                __h696,
            ])?;
            cp.trans(t1, t2)?
        };

        // c4: (∀x. add x 0 = x) ∧ (∀x y. add x (suc y) = suc (add x y))
        let th_c4 = {
            let p1 = {
                let az_s = {
                    let z = cp.arena_mut().mk_fvar(0, t32);
                    let __h697 = mk_bv32_add(cp.arena_mut(), z, z32);
                    cp.arena_mut()
                        .mk_eq_typed(t32, __h697, z)
                };
                let az = cp.use_lemma(bv32.add_zero_r, az_s, vec![], vec![(0, t32, vx)])?;
                cp.forall_intro(&l, 5, t32, az)?
            };
            let p2 = {
                let rx = mk_bv32_rep(cp.arena_mut(), vx);
                let ry = mk_bv32_rep(cp.arena_mut(), vy);
                let add_u_s = {
                    let a0 = cp.arena_mut().mk_fvar(0, t32);
                    let a1 = cp.arena_mut().mk_fvar(1, t32);
                    let __h698 = mk_bv32_rep(cp.arena_mut(), a0);
                    let __h699 = mk_bv32_rep(cp.arena_mut(), a1);
                    let __h700 = mk_nat_add(cp.arena_mut(), __h698, __h699);
                    let __h701 = mk_bv32_add(cp.arena_mut(), a0, a1);
                    let __h702 = mk_bv32_of_nat(cp.arena_mut(), __h700);
                    cp.arena_mut().mk_eq_typed(
                        t32,
                        __h701,
                        __h702,
                    )
                };
                let suc_u_s = {
                    let a0 = cp.arena_mut().mk_fvar(0, t32);
                    let __h703 = mk_bv32_rep(cp.arena_mut(), a0);
                    let __h704 = mk_nat_suc(cp.arena_mut(), __h703);
                    let __h705 = mk_bv32_suc(cp.arena_mut(), a0);
                    let __h706 = mk_bv32_of_nat(cp.arena_mut(), __h704);
                    cp.arena_mut().mk_eq_typed(
                        t32,
                        __h705,
                        __h706,
                    )
                };
                let sy = mk_bv32_suc(cp.arena_mut(), vy);
                let axy = mk_bv32_add(cp.arena_mut(), vx, vy);
                let nadd_c = cp.arena_mut().mk_const0(C_NAT_ADD);
                let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
                let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
                let r_m = cp.refl(m32)?;

                // LHS: add x (suc y) = of_nat (rx + MOD (S ry) M)
                let u_lhs = cp.use_lemma(bv32.add_unfold, add_u_s, vec![], vec![(0, t32, vx), (1, t32, sy)])?;
                let __h707 = cp.use_lemma(bv32_suc_unfold, suc_u_s, vec![], vec![(0, t32, vy)])?;
                let __h708 = vec![(0, nat, mk_nat_suc(cp.arena_mut(), ry))];
                let __h709 = cp.app_eq(rep32_c, __h707)?;
                let __h710 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], __h708)?;
                let rep_sy = cp.trans(
                    __h709,
                    __h710,
                )?;
                let __h711 = cp.refl(rx)?;
                let __h712 = cp.app2_eq(nadd_c, __h711, rep_sy)?;
                let __h713 = cp.app_eq(of32_c, __h712)?;
                let lhs_1 = cp.trans(u_lhs, __h713)?;

                // RHS: suc (add x y) = of_nat (S (MOD (rx + ry) M))
                let u_rhs = cp.use_lemma(bv32_suc_unfold, suc_u_s, vec![], vec![(0, t32, axy)])?;
                let __h714 = cp.use_lemma(bv32.add_unfold, add_u_s, vec![], vec![(0, t32, vx), (1, t32, vy)])?;
                let __h715 = vec![(0, nat, mk_nat_add(cp.arena_mut(), rx, ry))];
                let __h716 = cp.app_eq(rep32_c, __h714)?;
                let __h717 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], __h715)?;
                let rep_axy = cp.trans(
                    __h716,
                    __h717,
                )?;
                let __h718 = cp.app_eq(suc_c, rep_axy)?;
                let __h719 = cp.app_eq(of32_c, __h718)?;
                let rhs_1 = cp.trans(u_rhs, __h719)?;

                // Both reduce to MOD (S (rx + ry)) M:
                let __h720 = mk_nat_suc(cp.arena_mut(), ry);
                let __h721 = cp.nat_add_suc_r(&na, rx, ry);
                let __h722 = ref_mod_add_side(cp, &pc, nat_mod_add_r, false, rx, __h720, m32, m32_pos)?;
                let __h723 = cp.app2_eq(nmod_c, __h721, r_m)?;
                let lhs_mod = cp.trans(
                    __h722,
                    __h723,
                )?;
                let __h724 = mk_nat_add(cp.arena_mut(), rx, ry);
                let m_rxy = mk_nat_mod(cp.arena_mut(), __h724, m32);
                let __h725 = cp.nat_add_zero_r(&na, m_rxy);
                let __h726 = cp.nat_add_suc_r(&na, m_rxy, nz);
                let __h727 = cp.app_eq(suc_c, __h725)?;
                let __h728 = cp.trans(__h726, __h727)?;
                let s_m_eq = cp.sym(__h728)?;
                let __h729 = mk_nat_add(cp.arena_mut(), rx, ry);
                let __h730 = mk_nat_add(cp.arena_mut(), rx, ry);
                let __h731 = cp.nat_add_zero_r(&na, __h730);
                let __h732 = cp.nat_add_suc_r(&na, __h729, nz);
                let __h733 = cp.app_eq(suc_c, __h731)?;
                let s_rxy_eq = cp.trans(
                    __h732,
                    __h733,
                )?;
                let __h734 = mk_nat_add(cp.arena_mut(), rx, ry);
                let __h735 = cp.app2_eq(nmod_c, s_m_eq, r_m)?;
                let __h736 = ref_mod_add_side(cp, &pc, nat_mod_add_l, true, __h734, one, m32, m32_pos)?;
                let __h737 = cp.app2_eq(nmod_c, s_rxy_eq, r_m)?;
                let rhs_mod = cp.trans_chain(&[
                    __h735,
                    __h736,
                    __h737,
                ])?;

                let __h738 = mk_nat_suc(cp.arena_mut(), ry);
                let __h739 = mk_nat_mod(cp.arena_mut(), __h738, m32);
                let __h740 = vec![(0, nat, mk_nat_add(cp.arena_mut(), rx, __h739))];
                let __h741 = cp.sym(rhs_mod)?;
                let __h742 = cp.trans(lhs_mod, __h741)?;
                let __h743 = vec![(0, nat, mk_nat_suc(cp.arena_mut(), m_rxy))];
                let __h744 = cp.use_lemma(
                        bv32.of_nat_unfold,
                        of32_u_s,
                        vec![],
                        __h743,
                    )?;
                let __h745 = cp.use_lemma(
                        bv32.of_nat_unfold,
                        of32_u_s,
                        vec![],
                        __h740,
                    )?;
                let __h746 = cp.app_eq(abs32_c, __h742)?;
                let __h747 = cp.sym(__h744)?;
                let mid = cp.trans_chain(&[
                    __h745,
                    __h746,
                    __h747,
                ])?;
                let __h748 = cp.sym(rhs_1)?;
                let eq = cp.trans_chain(&[lhs_1, mid, __h748])?;
                cp.forall_intro_many(&l, &[(5, t32), (6, t32)], eq)?
            };
            cp.conj(&l, p1, p2)?
        };

        // c5: (∀x. mul x 0 = 0) ∧ (∀x y. mul x (suc y) = add (mul x y) x)
        let th_c5 = {
            let rx = mk_bv32_rep(cp.arena_mut(), vx);
            let ry = mk_bv32_rep(cp.arena_mut(), vy);
            let mul_u_s = {
                let a0 = cp.arena_mut().mk_fvar(0, t32);
                let a1 = cp.arena_mut().mk_fvar(1, t32);
                let __h749 = mk_bv32_rep(cp.arena_mut(), a0);
                let __h750 = mk_bv32_rep(cp.arena_mut(), a1);
                let __h751 = mk_nat_mul(cp.arena_mut(), __h749, __h750);
                let __h752 = mk_bv32_mul(cp.arena_mut(), a0, a1);
                let __h753 = mk_bv32_of_nat(cp.arena_mut(), __h751);
                cp.arena_mut().mk_eq_typed(
                    t32,
                    __h752,
                    __h753,
                )
            };
            let add_u_s = {
                let a0 = cp.arena_mut().mk_fvar(0, t32);
                let a1 = cp.arena_mut().mk_fvar(1, t32);
                let __h754 = mk_bv32_rep(cp.arena_mut(), a0);
                let __h755 = mk_bv32_rep(cp.arena_mut(), a1);
                let __h756 = mk_nat_add(cp.arena_mut(), __h754, __h755);
                let __h757 = mk_bv32_add(cp.arena_mut(), a0, a1);
                let __h758 = mk_bv32_of_nat(cp.arena_mut(), __h756);
                cp.arena_mut().mk_eq_typed(
                    t32,
                    __h757,
                    __h758,
                )
            };
            let suc_u_s = {
                let a0 = cp.arena_mut().mk_fvar(0, t32);
                let __h759 = mk_bv32_rep(cp.arena_mut(), a0);
                let __h760 = mk_nat_suc(cp.arena_mut(), __h759);
                let __h761 = mk_bv32_suc(cp.arena_mut(), a0);
                let __h762 = mk_bv32_of_nat(cp.arena_mut(), __h760);
                cp.arena_mut().mk_eq_typed(
                    t32,
                    __h761,
                    __h762,
                )
            };
            let p1 = {
                let u = cp.use_lemma(bv32.mul_unfold, mul_u_s, vec![], vec![(0, t32, vx), (1, t32, z32)])?;
                let __h763 = mk_bv32_rep(cp.arena_mut(), z32);
                let __h764 = cp.arena_mut().mk_eq_typed(nat, __h763, nz);
                let rz = cp.ref_thm(
                    bv32.rep_zero,
                    __h764,
                );
                let nmul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
                let __h765 = cp.refl(rx)?;
                let __h766 = cp.app2_eq(nmul_c, __h765, rz)?;
                let __h767 = cp.nat_mul_zero_r(&na, rx);
                let m0 = cp.trans(__h766, __h767)?;
                let __h768 = mk_bv32_of_nat(cp.arena_mut(), nz);
                let __h769 = cp.arena_mut().mk_eq_typed(t32, z32, __h768);
                let zd = cp.ref_thm(
                    bv32.zero_def,
                    __h769,
                );
                let __h770 = cp.app_eq(of32_c, m0)?;
                let __h771 = cp.sym(zd)?;
                let eq = cp.trans_chain(&[u, __h770, __h771])?;
                cp.forall_intro(&l, 5, t32, eq)?
            };
            let p2 = {
                let sy = mk_bv32_suc(cp.arena_mut(), vy);
                let mxy = mk_bv32_mul(cp.arena_mut(), vx, vy);
                let nmul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
                let nadd_c = cp.arena_mut().mk_const0(C_NAT_ADD);
                let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
                let r_m = cp.refl(m32)?;

                let u_lhs = cp.use_lemma(bv32.mul_unfold, mul_u_s, vec![], vec![(0, t32, vx), (1, t32, sy)])?;
                let __h772 = cp.use_lemma(bv32_suc_unfold, suc_u_s, vec![], vec![(0, t32, vy)])?;
                let __h773 = vec![(0, nat, mk_nat_suc(cp.arena_mut(), ry))];
                let __h774 = cp.app_eq(rep32_c, __h772)?;
                let __h775 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], __h773)?;
                let rep_sy = cp.trans(
                    __h774,
                    __h775,
                )?;
                let __h776 = cp.refl(rx)?;
                let __h777 = cp.app2_eq(nmul_c, __h776, rep_sy)?;
                let __h778 = cp.app_eq(of32_c, __h777)?;
                let lhs_1 = cp.trans(u_lhs, __h778)?;

                let u_rhs = cp.use_lemma(bv32.add_unfold, add_u_s, vec![], vec![(0, t32, mxy), (1, t32, vx)])?;
                let __h779 = cp.use_lemma(bv32.mul_unfold, mul_u_s, vec![], vec![(0, t32, vx), (1, t32, vy)])?;
                let __h780 = vec![(0, nat, mk_nat_mul(cp.arena_mut(), rx, ry))];
                let __h781 = cp.app_eq(rep32_c, __h779)?;
                let __h782 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], __h780)?;
                let rep_mxy = cp.trans(
                    __h781,
                    __h782,
                )?;
                let __h783 = cp.refl(rx)?;
                let __h784 = cp.app2_eq(nadd_c, rep_mxy, __h783)?;
                let __h785 = cp.app_eq(of32_c, __h784)?;
                let rhs_1 = cp.trans(u_rhs, __h785)?;

                // Both reduce to MOD (rx * ry + rx) M
                let sry = mk_nat_suc(cp.arena_mut(), ry);
                let mod_sry = mk_nat_mod(cp.arena_mut(), sry, m32);
                let mm_sry = ref_mod_mod(cp, &pc, nat_mod_mod, sry, m32, m32_pos)?;
                let __h786 = cp.nat_mul_comm(&na, rx, mod_sry);
                let __h787 = cp.nat_mul_comm(&na, sry, rx);
                let __h788 = cp.nat_mul_suc_r(&na, rx, ry);
                let __h789 = mk_nat_mul(cp.arena_mut(), rx, ry);
                let __h790 = cp.nat_add_comm(&na, rx, __h789);
                let __h791 = cp.app2_eq(nmod_c, __h786, r_m)?;
                let __h792 = cp.nat_mod_mul_compat(&na, m32, mod_sry, sry, rx, m32_pos, mm_sry)?;
                let __h793 = cp.app2_eq(nmod_c, __h787, r_m)?;
                let __h794 = cp.app2_eq(nmod_c, __h788, r_m)?;
                let __h795 = cp.app2_eq(nmod_c, __h790, r_m)?;
                let lhs_mod = cp.trans_chain(&[
                    __h791,
                    __h792,
                    __h793,
                    __h794,
                    __h795,
                ])?;
                let __h796 = mk_nat_mul(cp.arena_mut(), rx, ry);
                let rhs_mod = ref_mod_add_side(
                    cp,
                    &pc,
                    nat_mod_add_l,
                    true,
                    __h796,
                    rx,
                    m32,
                    m32_pos,
                )?;
                let __h797 = vec![(0, nat, mk_nat_mul(cp.arena_mut(), rx, mod_sry))];
                let __h798 = cp.sym(rhs_mod)?;
                let __h799 = cp.trans(lhs_mod, __h798)?;
                let __h800 = mk_nat_mul(cp.arena_mut(), rx, ry);
                let __h801 = mk_nat_mod(cp.arena_mut(), __h800, m32);
                let __h802 = vec![(0, nat, mk_nat_add(cp.arena_mut(), __h801, rx))];
                let __h803 = cp.use_lemma(
                        bv32.of_nat_unfold,
                        of32_u_s,
                        vec![],
                        __h802,
                    )?;
                let __h804 = cp.use_lemma(bv32.of_nat_unfold, of32_u_s, vec![], __h797)?;
                let __h805 = cp.app_eq(abs32_c, __h799)?;
                let __h806 = cp.sym(__h803)?;
                let mid = cp.trans_chain(&[
                    __h804,
                    __h805,
                    __h806,
                ])?;
                let __h807 = cp.sym(rhs_1)?;
                let eq = cp.trans_chain(&[lhs_1, mid, __h807])?;
                cp.forall_intro_many(&l, &[(5, t32), (6, t32)], eq)?
            };
            cp.conj(&l, p1, p2)?
        };

        // c6: ∀m n. m < M ==> n < M ==> (LTU (iter m) (iter n) = (m < n))
        let th_c6 = {
            let ltm = mk_nat_lt(cp.arena_mut(), vm, m32);
            let ltn = mk_nat_lt(cp.arena_mut(), vn, m32);
            let itm = mk_iter_step(cp.arena_mut(), t32, z32, s32, vm);
            let itn = mk_iter_step(cp.arena_mut(), t32, z32, s32, vn);
            let a_ltm = cp.assume(ltm);
            let a_ltn = cp.assume(ltn);
            let ltu_u_s = {
                let a0 = cp.arena_mut().mk_fvar(0, t32);
                let a1 = cp.arena_mut().mk_fvar(1, t32);
                let __h808 = mk_bv32_rep(cp.arena_mut(), a0);
                let __h809 = mk_bv32_rep(cp.arena_mut(), a1);
                let __h810 = mk_app2(cp.arena_mut(), ltu32, a0, a1);
                let __h811 = mk_nat_lt(cp.arena_mut(), __h808, __h809);
                cp.arena_mut().mk_eq_typed(
                    b,
                    __h810,
                    __h811,
                )
            };
            let u = cp.use_lemma(bv32.ltu_unfold, ltu_u_s, vec![], vec![(0, t32, itm), (1, t32, itn)])?;
            let __h812 = cp.use_lemma(bv32_iter_step_eq_of_nat, iter_of_s, vec![], vec![(0, nat, vm)])?;
            let __h813 = cp.app_eq(rep32_c, __h812)?;
            let __h814 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, vm)])?;
            let __h815 = cp.nat_mod_of_lt(&na, vm, m32, a_ltm)?;
            let rep_m = cp.trans_chain(&[
                __h813,
                __h814,
                __h815,
            ])?;
            let __h816 = cp.use_lemma(bv32_iter_step_eq_of_nat, iter_of_s, vec![], vec![(0, nat, vn)])?;
            let __h817 = cp.app_eq(rep32_c, __h816)?;
            let __h818 = cp.use_lemma(bv32.rep_of_nat, ro32_s, vec![], vec![(0, nat, vn)])?;
            let __h819 = cp.nat_mod_of_lt(&na, vn, m32, a_ltn)?;
            let rep_n = cp.trans_chain(&[
                __h817,
                __h818,
                __h819,
            ])?;
            let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
            let __h820 = cp.app2_eq(lt_c, rep_m, rep_n)?;
            let eq = cp.trans(u, __h820)?;
            let imp = cp.disch_many(&l, &[ltm, ltn], eq)?;
            cp.forall_intro_many(&l, &[(7, nat), (8, nat)], imp)?
        };

        let __h821 = cp.conj(&l, th_c5, th_c6)?;
        let __h822 = cp.conj(&l, th_c4, __h821)?;
        let __h823 = cp.conj(&l, th_c3, __h822)?;
        let __h824 = cp.conj(
                &l,
                th_c2,
                __h823,
            )?;
        let body_th = cp.conj(
            &l,
            th_c1,
            __h824,
        )?;
        let unf_s = mk_model_unf_schema(cp.arena_mut())?;
        let unf = cp.use_lemma(
            is_bv32_model_unfold,
            unf_s,
            vec![(0, t32)],
            vec![
                (0, t32, z32),
                (1, t32_32, s32),
                (2, t32_bin, add32),
                (3, t32_bin, mul32),
                (4, t32_cmp, ltu32),
            ],
        )?;
        cp.eq_mp_rev(unf, body_th)
    })?;

    // `bv32_unique_up_to_iso`:
    // Polymorphic over `'0` and `'1`: any two models of `IS_BV32_MODEL` are
    // related by mutually inverse bijections `(f : '0 -> '1, g : '1 -> '0)`
    // preserving `0`, `succ`, `add`, `mul`, and `<`!
    let bv32_unique_up_to_iso = admit_factored_thm(core, register_bv_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let a_a = cp.arena_mut().ty_fun(tv0, tv0);
        let a_bin = cp.arena_mut().ty_fun(tv0, a_a);
        let a_cmp = {
            let t = cp.arena_mut().ty_fun(tv0, b);
            cp.arena_mut().ty_fun(tv0, t)
        };
        let b_b = cp.arena_mut().ty_fun(tv1, tv1);
        let b_bin = cp.arena_mut().ty_fun(tv1, b_b);
        let b_cmp = {
            let t = cp.arena_mut().ty_fun(tv1, b);
            cp.arena_mut().ty_fun(tv1, t)
        };
        let f_ty = cp.arena_mut().ty_fun(tv0, tv1);
        let g_ty = cp.arena_mut().ty_fun(tv1, tv0);

        let vz1 = cp.arena_mut().mk_fvar(0, tv0);
        let vs1 = cp.arena_mut().mk_fvar(1, a_a);
        let vadd1 = cp.arena_mut().mk_fvar(2, a_bin);
        let vmul1 = cp.arena_mut().mk_fvar(3, a_bin);
        let vlt1 = cp.arena_mut().mk_fvar(4, a_cmp);

        let vz2 = cp.arena_mut().mk_fvar(10, tv1);
        let vs2 = cp.arena_mut().mk_fvar(11, b_b);
        let vadd2 = cp.arena_mut().mk_fvar(12, b_bin);
        let vmul2 = cp.arena_mut().mk_fvar(13, b_bin);
        let vlt2 = cp.arena_mut().mk_fvar(14, b_cmp);

        let m32 = cp.arena_mut().mk_const0(C_BV32_MOD);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h825 = mk_nat_lt(cp.arena_mut(), nz, m32);
        let m32_pos = cp.ref_thm(bv32.mod_pos, __h825);

        let __h826 = cp.arena_mut().mk_const(C_IS_BV32_MODEL, vec![tv0]);
        let hm1 = crate::logic::mk_app_many(
            cp.arena_mut(),
            __h826,
            &[vz1, vs1, vadd1, vmul1, vlt1],
        );
        let __h827 = cp.arena_mut().mk_const(C_IS_BV32_MODEL, vec![tv1]);
        let hm2 = crate::logic::mk_app_many(
            cp.arena_mut(),
            __h827,
            &[vz2, vs2, vadd2, vmul2, vlt2],
        );
        let a_m1 = cp.assume(hm1);
        let a_m2 = cp.assume(hm2);

        let unf_s = mk_model_unf_schema(cp.arena_mut())?;
        let __h828 = cp.use_lemma(
                is_bv32_model_unfold,
                unf_s,
                vec![(0, tv0)],
                vec![
                    (0, tv0, vz1),
                    (1, a_a, vs1),
                    (2, a_bin, vadd1),
                    (3, a_bin, vmul1),
                    (4, a_cmp, vlt1),
                ],
            )?;
        let m1_body = cp.eq_mp(
            __h828,
            a_m1,
        )?;
        let __h829 = cp.use_lemma(
                is_bv32_model_unfold,
                unf_s,
                vec![(0, tv1)],
                vec![
                    (0, tv1, vz2),
                    (1, b_b, vs2),
                    (2, b_bin, vadd2),
                    (3, b_bin, vmul2),
                    (4, b_cmp, vlt2),
                ],
            )?;
        let m2_body = cp.eq_mp(
            __h829,
            a_m2,
        )?;

        // Destructure both models
        let unpack = |cp: &mut CombProof<'_>, mb: Step| -> Result<[Step; 6], CombError> {
            let c1 = cp.conj_l(&l, mb)?;
            let r1 = cp.conj_r(&l, mb)?;
            let c2 = cp.conj_l(&l, r1)?;
            let r2 = cp.conj_r(&l, r1)?;
            let c3 = cp.conj_l(&l, r2)?;
            let r3 = cp.conj_r(&l, r2)?;
            let c4 = cp.conj_l(&l, r3)?;
            let r4 = cp.conj_r(&l, r3)?;
            let c5 = cp.conj_l(&l, r4)?;
            let c6 = cp.conj_r(&l, r4)?;
            Ok([c1, c2, c3, c4, c5, c6])
        };
        let [m1_surj, m1_inj, m1_per, m1_add, m1_mul, m1_lt] = unpack(cp, m1_body)?;
        let [m2_surj, m2_inj, m2_per, m2_add, m2_mul, m2_lt] = unpack(cp, m2_body)?;

        // Helper: for any model, derive:
        // (1) iter_add: ∀m n. iter (m + n) = add (iter m) (iter n)
        // (2) iter_mod: ∀n. iter (MOD n M) = iter n
        // (3) iter_mul: ∀m n. iter (m * n) = mul (iter m) (iter n)
        let iter_zero_s = {
            let t = cp.arena_mut().ty_var(0);
            let ft = cp.arena_mut().ty_fun(t, t);
            let zz = cp.arena_mut().mk_fvar(0, t);
            let zs = cp.arena_mut().mk_fvar(1, ft);
            let __h830 = mk_iter_step(cp.arena_mut(), t, zz, zs, nz);
            cp.arena_mut()
                .mk_eq_typed(t, __h830, zz)
        };
        let iter_suc_s = {
            let t = cp.arena_mut().ty_var(0);
            let ft = cp.arena_mut().ty_fun(t, t);
            let zz = cp.arena_mut().mk_fvar(0, t);
            let zs = cp.arena_mut().mk_fvar(1, ft);
            let zn = cp.arena_mut().mk_fvar(2, nat);
            let __h831 = mk_nat_suc(cp.arena_mut(), zn);
            let __h832 = mk_iter_step(cp.arena_mut(), t, zz, zs, zn);
            let __h833 = mk_iter_step(cp.arena_mut(), t, zz, zs, __h831);
            let __h834 = cp.arena_mut().mk_app(zs, __h832);
            cp.arena_mut().mk_eq_typed(
                t,
                __h833,
                __h834,
            )
        };

        let derive_model_hom = |cp: &mut CombProof<'_>,
                                ty: TypeId,
                                z_tm: TermId,
                                s_tm: TermId,
                                add_tm: TermId,
                                mul_tm: TermId,
                                per_th: Step,
                                add_th: Step,
                                mul_th: Step|
         -> Result<(Step, Step, Step), CombError> {
            let fty = cp.arena_mut().ty_fun(ty, ty);
            let add_z = cp.conj_l(&l, add_th)?;
            let add_s = cp.conj_r(&l, add_th)?;
            let mul_z = cp.conj_l(&l, mul_th)?;
            let mul_s = cp.conj_r(&l, mul_th)?;
            let vm = cp.arena_mut().mk_fvar(30, nat);
            let vn = cp.arena_mut().mk_fvar(31, nat);

            // (1) ∀m n. iter (m + n) = add (iter m) (iter n)
            let iter_add_all = {
                let it_m = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, vm);
                let __h835 = mk_nat_add(cp.arena_mut(), vm, vn);
                let __h836 = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, vn);
                let __h837 = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, __h835);
                let __h838 = mk_app2(cp.arena_mut(), add_tm, it_m, __h836);
                let __h839 = cp.arena_mut().mk_eq_typed(
                        ty,
                        __h837,
                        __h838,
                    );
                let pred = mk_lam(
                    cp.arena_mut(),
                    31,
                    nat,
                    __h839,
                );
                let it_c = {
                    let c = cp.arena_mut().mk_const(C_ITER_STEP, vec![ty]);
                    mk_app2(cp.arena_mut(), c, z_tm, s_tm)
                };
                let iz = cp.use_lemma(iter_step_zero, iter_zero_s, vec![(0, ty)], vec![(0, ty, z_tm), (1, fty, s_tm)])?;
                let __h840 = cp.nat_add_zero_r(&na, vm);
                let __h841 = cp.forall_elim(&l, add_z, it_m)?;
                let __h842 = cp.refl(it_m)?;
                let __h843 = cp.sym(iz)?;
                let __h844 = cp.app_eq(it_c, __h840)?;
                let __h845 = cp.sym(__h841)?;
                let __h846 = cp.app2_eq(add_tm, __h842, __h843)?;
                let base = cp.trans_chain(&[
                    __h844,
                    __h845,
                    __h846,
                ])?;

                let vk = cp.arena_mut().mk_fvar(32, nat);
                let sk = mk_nat_suc(cp.arena_mut(), vk);
                let pk_app = cp.arena_mut().mk_app(pred, vk);
                let a_pk = cp.assume(pk_app);
                let __h847 = cp.beta(pred, vk)?;
                let ih = cp.eq_mp(__h847, a_pk)?;
                let it_k = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, vk);
                let __h848 = vec![(0, ty, z_tm), (1, fty, s_tm), (2, nat, mk_nat_add(cp.arena_mut(), vm, vk))];
                let is_mk = cp.use_lemma(
                    iter_step_suc,
                    iter_suc_s,
                    vec![(0, ty)],
                    __h848,
                )?;
                let is_k = cp.use_lemma(
                    iter_step_suc,
                    iter_suc_s,
                    vec![(0, ty)],
                    vec![(0, ty, z_tm), (1, fty, s_tm), (2, nat, vk)],
                )?;
                let __h849 = cp.nat_add_suc_r(&na, vm, vk);
                let __h850 = cp.forall_elim_many(&l, add_s, &[it_m, it_k])?;
                let __h851 = cp.refl(it_m)?;
                let __h852 = cp.sym(is_k)?;
                let __h853 = cp.app_eq(it_c, __h849)?;
                let __h854 = cp.app_eq(s_tm, ih)?;
                let __h855 = cp.sym(__h850)?;
                let __h856 = cp.app2_eq(add_tm, __h851, __h852)?;
                let res = cp.trans_chain(&[
                    __h853,
                    is_mk,
                    __h854,
                    __h855,
                    __h856,
                ])?;
                let __h857 = cp.beta(pred, sk)?;
                let psk_app = cp.eq_mp_rev(__h857, res)?;
                let __h858 = cp.disch(&l, pk_app, psk_app)?;
                let step = cp.forall_intro(&l, 32, nat, __h858)?;
                let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
                let body_n = cp.forall_elim(&l, all_n, vn)?;
                cp.forall_intro_many(&l, &[(30, nat), (31, nat)], body_n)?
            };

            // (2) ∀n. iter (MOD n M) = iter n
            let iter_mod_all = {
                let it_c = {
                    let c = cp.arena_mut().mk_const(C_ITER_STEP, vec![ty]);
                    mk_app2(cp.arena_mut(), c, z_tm, s_tm)
                };
                // First ∀q r. iter (q * M + r) = iter r by induction on q
                let vq = cp.arena_mut().mk_fvar(33, nat);
                let vr = cp.arena_mut().mk_fvar(34, nat);
                let __h859 = mk_nat_mul(cp.arena_mut(), vq, m32);
                let __h860 = mk_nat_add(cp.arena_mut(), __h859, vr);
                let __h861 = mk_iter_step(
                            cp.arena_mut(),
                            ty,
                            z_tm,
                            s_tm,
                            __h860,
                        );
                let __h862 = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, vr);
                let __h863 = cp.arena_mut().mk_eq_typed(
                        ty,
                        __h861,
                        __h862,
                    );
                let pred_q = mk_lam(
                    cp.arena_mut(),
                    33,
                    nat,
                    __h863,
                );
                let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
                let __h864 = cp.nat_mul_zero_l(&na, m32);
                let __h865 = cp.refl(vr)?;
                let __h866 = cp.app2_eq(add_c, __h864, __h865)?;
                let __h867 = cp.nat_add_zero_l(&na, vr);
                let __h868 = cp.trans(
                        __h866,
                        __h867,
                    )?;
                let base_q = cp.app_eq(
                    it_c,
                    __h868,
                )?;
                let vk = cp.arena_mut().mk_fvar(35, nat);
                let sk = mk_nat_suc(cp.arena_mut(), vk);
                let pk_app = cp.arena_mut().mk_app(pred_q, vk);
                let a_pk = cp.assume(pk_app);
                let __h869 = cp.beta(pred_q, vk)?;
                let ih = cp.eq_mp(__h869, a_pk)?;
                let km = mk_nat_mul(cp.arena_mut(), vk, m32);
                let kmr = mk_nat_add(cp.arena_mut(), km, vr);
                // (S k) * M + r = (M + k * M) + r = M + (k * M + r) = (k * M + r) + M
                let __h870 = cp.nat_mul_suc_l(&na, vk, m32);
                let __h871 = cp.refl(vr)?;
                let __h872 = cp.app2_eq(add_c, __h870, __h871)?;
                let __h873 = cp.nat_add_assoc(&na, m32, km, vr);
                let __h874 = cp.nat_add_comm(&na, m32, kmr);
                let idx_eq = cp.trans_chain(&[
                    __h872,
                    __h873,
                    __h874,
                ])?;
                let it_kmr = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, kmr);
                let __h875 = cp.refl(it_kmr)?;
                let __h876 = cp.app_eq(it_c, idx_eq)?;
                let __h877 = cp.forall_elim_many(&l, iter_add_all, &[kmr, m32])?;
                let __h878 = cp.app2_eq(add_tm, __h875, per_th)?;
                let __h879 = cp.forall_elim(&l, add_z, it_kmr)?;
                let res_q = cp.trans_chain(&[
                    __h876,
                    __h877,
                    __h878,
                    __h879,
                    ih,
                ])?;
                let __h880 = cp.beta(pred_q, sk)?;
                let psk_app = cp.eq_mp_rev(__h880, res_q)?;
                let __h881 = cp.disch(&l, pk_app, psk_app)?;
                let step_q = cp.forall_intro(&l, 35, nat, __h881)?;
                let all_q = cp.nat_ind(&na.nl, pred_q, base_q, step_q)?;
                let __h882 = cp.forall_elim(&l, all_q, vq)?;
                let body_q = cp.forall_intro(&l, 34, nat, __h882)?;
                let all_qr = cp.forall_intro(&l, 33, nat, body_q)?;

                let __h883 = cp.nat_div_mod_spec(&na, vn, m32, m32_pos)?;
                let sp = cp.conj_r(&l, __h883)?;
                let __h884 = mk_nat_div(cp.arena_mut(), vn, m32);
                let __h885 = mk_nat_mod(cp.arena_mut(), vn, m32);
                let __h886 = cp.app_eq(it_c, sp)?;
                let __h887 = cp.forall_elim_many(
                        &l,
                        all_qr,
                        &[__h884, __h885],
                    )?;
                let __h888 = cp.trans(
                    __h886,
                    __h887,
                )?;
                let eq_mod = cp.sym(__h888)?;
                cp.forall_intro(&l, 31, nat, eq_mod)?
            };

            // (3) ∀m n. iter (m * n) = mul (iter m) (iter n)
            let iter_mul_all = {
                let it_m = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, vm);
                let __h889 = mk_nat_mul(cp.arena_mut(), vm, vn);
                let __h890 = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, vn);
                let __h891 = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, __h889);
                let __h892 = mk_app2(cp.arena_mut(), mul_tm, it_m, __h890);
                let __h893 = cp.arena_mut().mk_eq_typed(
                        ty,
                        __h891,
                        __h892,
                    );
                let pred = mk_lam(
                    cp.arena_mut(),
                    31,
                    nat,
                    __h893,
                );
                let it_c = {
                    let c = cp.arena_mut().mk_const(C_ITER_STEP, vec![ty]);
                    mk_app2(cp.arena_mut(), c, z_tm, s_tm)
                };
                let iz = cp.use_lemma(iter_step_zero, iter_zero_s, vec![(0, ty)], vec![(0, ty, z_tm), (1, fty, s_tm)])?;
                let __h894 = cp.nat_mul_zero_r(&na, vm);
                let __h895 = cp.forall_elim(&l, mul_z, it_m)?;
                let __h896 = cp.refl(it_m)?;
                let __h897 = cp.sym(iz)?;
                let __h898 = cp.app_eq(it_c, __h894)?;
                let __h899 = cp.sym(__h895)?;
                let __h900 = cp.app2_eq(mul_tm, __h896, __h897)?;
                let base = cp.trans_chain(&[
                    __h898,
                    iz,
                    __h899,
                    __h900,
                ])?;
                let vk = cp.arena_mut().mk_fvar(36, nat);
                let sk = mk_nat_suc(cp.arena_mut(), vk);
                let pk_app = cp.arena_mut().mk_app(pred, vk);
                let a_pk = cp.assume(pk_app);
                let __h901 = cp.beta(pred, vk)?;
                let ih = cp.eq_mp(__h901, a_pk)?;
                let it_k = mk_iter_step(cp.arena_mut(), ty, z_tm, s_tm, vk);
                let is_k = cp.use_lemma(
                    iter_step_suc,
                    iter_suc_s,
                    vec![(0, ty)],
                    vec![(0, ty, z_tm), (1, fty, s_tm), (2, nat, vk)],
                )?;
                let mk_prod = mk_nat_mul(cp.arena_mut(), vm, vk);
                let __h902 = cp.nat_mul_suc_r(&na, vm, vk);
                let __h903 = cp.nat_add_comm(&na, vm, mk_prod);
                let __h904 = cp.trans(__h902, __h903)?;
                let __h905 = cp.refl(it_m)?;
                let __h906 = cp.forall_elim_many(&l, mul_s, &[it_m, it_k])?;
                let __h907 = cp.refl(it_m)?;
                let __h908 = cp.sym(is_k)?;
                let __h909 = cp.app_eq(it_c, __h904)?;
                let __h910 = cp.forall_elim_many(&l, iter_add_all, &[mk_prod, vm])?;
                let __h911 = cp.app2_eq(add_tm, ih, __h905)?;
                let __h912 = cp.sym(__h906)?;
                let __h913 = cp.app2_eq(mul_tm, __h907, __h908)?;
                let res = cp.trans_chain(&[
                    __h909,
                    __h910,
                    __h911,
                    __h912,
                    __h913,
                ])?;
                let __h914 = cp.beta(pred, sk)?;
                let psk_app = cp.eq_mp_rev(__h914, res)?;
                let __h915 = cp.disch(&l, pk_app, psk_app)?;
                let step = cp.forall_intro(&l, 36, nat, __h915)?;
                let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
                let body_n = cp.forall_elim(&l, all_n, vn)?;
                cp.forall_intro_many(&l, &[(30, nat), (31, nat)], body_n)?
            };

            Ok((iter_add_all, iter_mod_all, iter_mul_all))
        };

        let (m1_it_add, m1_it_mod, m1_it_mul) =
            derive_model_hom(cp, tv0, vz1, vs1, vadd1, vmul1, m1_per, m1_add, m1_mul)?;
        let (m2_it_add, m2_it_mod, m2_it_mul) =
            derive_model_hom(cp, tv1, vz2, vs2, vadd2, vmul2, m2_per, m2_add, m2_mul)?;

        // Define canonical isomorphism witnesses:
        // f_wit := λx:'0. iter2 (CHOICE (λn. n < M ∧ iter1 n = x))
        // g_wit := λy:'1. iter1 (CHOICE (λn. n < M ∧ iter2 n = y))
        let vx = cp.arena_mut().mk_fvar(40, tv0);
        let vy = cp.arena_mut().mk_fvar(41, tv1);
        let vn_ch = cp.arena_mut().mk_fvar(42, nat);
        let ch_nat = cp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);

        let mk_idx = |a: &mut HolArena, ty: TypeId, z: TermId, s: TermId, elem: TermId| -> TermId {
            let __h916 = mk_iter_step(a, ty, z, s, vn_ch);
            let __h917 = mk_nat_lt(a, vn_ch, m32);
            let __h918 = a.mk_eq_typed(ty, __h916, elem);
            let __h919 = mk_c_and(
                    a,
                    __h917,
                    __h918,
                );
            let p = mk_lam(
                a,
                42,
                nat,
                __h919,
            );
            a.mk_app(ch_nat, p)
        };
        let f_wit = {
            let idx = mk_idx(cp.arena_mut(), tv0, vz1, vs1, vx);
            let __h920 = mk_iter_step(cp.arena_mut(), tv1, vz2, vs2, idx);
            mk_lam(cp.arena_mut(), 40, tv0, __h920)
        };
        let g_wit = {
            let idx = mk_idx(cp.arena_mut(), tv1, vz2, vs2, vy);
            let __h921 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, idx);
            mk_lam(cp.arena_mut(), 41, tv1, __h921)
        };

        // Key lemma: ∀n. f_wit (iter1 n) = iter2 n  AND  ∀n. g_wit (iter2 n) = iter1 n
        let prove_map_iter = |cp: &mut CombProof<'_>,
                              ty_src: TypeId,
                              z_s: TermId,
                              s_s: TermId,
                              inj_s: Step,
                              mod_s: Step,
                              ty_dst: TypeId,
                              z_d: TermId,
                              s_d: TermId,
                              mod_d: Step,
                              map_lam: TermId|
         -> Result<Step, CombError> {
            let vk = cp.arena_mut().mk_fvar(45, nat);
            let r = mk_nat_mod(cp.arena_mut(), vk, m32);
            let r_lt = cp.nat_mod_lt(&na, vk, m32, m32_pos)?;
            let it_s_k = mk_iter_step(cp.arena_mut(), ty_src, z_s, s_s, vk);
            let it_s_r = mk_iter_step(cp.arena_mut(), ty_src, z_s, s_s, r);
            let eq_sr = cp.forall_elim(&l, mod_s, vk)?; // iter_s r = iter_s k
            let __h922 = mk_iter_step(cp.arena_mut(), ty_src, z_s, s_s, vn_ch);
            let __h923 = mk_nat_lt(cp.arena_mut(), vn_ch, m32);
            let __h924 = cp.arena_mut()
                        .mk_eq_typed(ty_src, __h922, it_s_k);
            let __h925 = mk_c_and(
                    cp.arena_mut(),
                    __h923,
                    __h924,
                );
            let pred_n = mk_lam(
                cp.arena_mut(),
                42,
                nat,
                __h925,
            );
            let wit_prop = cp.conj(&l, r_lt, eq_sr)?;
            let __h926 = cp.beta(pred_n, r)?;
            let wit_app = cp.eq_mp_rev(__h926, wit_prop)?;
            let __h927 = cp.choice_inst(&l, nat, pred_n, r)?;
            let ch_prop_app = cp.mp(&l, __h927, wit_app)?;
            let ch_tm = cp.arena_mut().mk_app(ch_nat, pred_n);
            let __h928 = cp.beta(pred_n, ch_tm)?;
            let ch_prop = cp.eq_mp(__h928, ch_prop_app)?;
            let ch_lt = cp.conj_l(&l, ch_prop)?;
            let ch_eq_k = cp.conj_r(&l, ch_prop)?;
            let __h929 = cp.sym(eq_sr)?;
            let ch_eq_r = cp.trans(ch_eq_k, __h929)?;
            let __h930 = cp.forall_elim_many(&l, inj_s, &[ch_tm, r])?;
            let ch_is_r = cp.mp_many(
                &l,
                __h930,
                &[ch_lt, r_lt, ch_eq_r],
            )?;
            let it_d_c = {
                let c = cp.arena_mut().mk_const(C_ITER_STEP, vec![ty_dst]);
                mk_app2(cp.arena_mut(), c, z_d, s_d)
            };
            let __h931 = cp.beta(map_lam, it_s_k)?;
            let __h932 = cp.app_eq(it_d_c, ch_is_r)?;
            let __h933 = cp.forall_elim(&l, mod_d, vk)?;
            let eq = cp.trans_chain(&[
                __h931,
                __h932,
                __h933,
            ])?;
            let _ = it_s_r;
            cp.forall_intro(&l, 45, nat, eq)
        };

        let f_on_iter = prove_map_iter(
            cp, tv0, vz1, vs1, m1_inj, m1_it_mod, tv1, vz2, vs2, m2_it_mod, f_wit,
        )?;
        let g_on_iter = prove_map_iter(
            cp, tv1, vz2, vs2, m2_inj, m2_it_mod, tv0, vz1, vs1, m1_it_mod, g_wit,
        )?;

        // Now discharge all 7 isomorphism clauses cleanly!
        let vx1 = cp.arena_mut().mk_fvar(50, tv0);
        let vx2 = cp.arena_mut().mk_fvar(51, tv0);
        let vy1 = cp.arena_mut().mk_fvar(52, tv1);
        let vn1 = cp.arena_mut().mk_fvar(53, nat);
        let vn2 = cp.arena_mut().mk_fvar(54, nat);

        // 1. ∀x. g (f x) = x
        let p_gf = {
            let ex = cp.forall_elim(&l, m1_surj, vx1)?;
            let __h934 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn1);
            let __h935 = mk_nat_lt(cp.arena_mut(), vn1, m32);
            let __h936 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h934, vx1);
            let h_n = mk_c_and(
                cp.arena_mut(),
                __h935,
                __h936,
            );
            let a_n = cp.assume(h_n);
            let eq_x = cp.conj_r(&l, a_n)?;
            let __h937 = cp.sym(eq_x)?;
            let __h938 = cp.app_eq(f_wit, __h937)?;
            let __h939 = cp.forall_elim(&l, f_on_iter, vn1)?;
            let __h940 = cp.app_eq(g_wit, __h938)?;
            let __h941 = cp.app_eq(g_wit, __h939)?;
            let __h942 = cp.forall_elim(&l, g_on_iter, vn1)?;
            let eq_gfx = cp.trans_chain(&[
                __h940,
                __h941,
                __h942,
                eq_x,
            ])?;
            let el = cp.exists_elim(&l, ex, 53, nat, eq_gfx)?;
            cp.forall_intro(&l, 50, tv0, el)?
        };

        // 2. ∀y. f (g y) = y
        let p_fg = {
            let ex = cp.forall_elim(&l, m2_surj, vy1)?;
            let __h943 = mk_iter_step(cp.arena_mut(), tv1, vz2, vs2, vn1);
            let __h944 = mk_nat_lt(cp.arena_mut(), vn1, m32);
            let __h945 = cp.arena_mut()
                    .mk_eq_typed(tv1, __h943, vy1);
            let h_n = mk_c_and(
                cp.arena_mut(),
                __h944,
                __h945,
            );
            let a_n = cp.assume(h_n);
            let eq_y = cp.conj_r(&l, a_n)?;
            let __h946 = cp.sym(eq_y)?;
            let __h947 = cp.app_eq(g_wit, __h946)?;
            let __h948 = cp.forall_elim(&l, g_on_iter, vn1)?;
            let __h949 = cp.app_eq(f_wit, __h947)?;
            let __h950 = cp.app_eq(f_wit, __h948)?;
            let __h951 = cp.forall_elim(&l, f_on_iter, vn1)?;
            let eq_fgy = cp.trans_chain(&[
                __h949,
                __h950,
                __h951,
                eq_y,
            ])?;
            let el = cp.exists_elim(&l, ex, 53, nat, eq_fgy)?;
            cp.forall_intro(&l, 52, tv1, el)?
        };

        // 3. f z1 = z2
        let p_zero = {
            let iz1 = cp.use_lemma(iter_step_zero, iter_zero_s, vec![(0, tv0)], vec![(0, tv0, vz1), (1, a_a, vs1)])?;
            let iz2 = cp.use_lemma(iter_step_zero, iter_zero_s, vec![(0, tv1)], vec![(0, tv1, vz2), (1, b_b, vs2)])?;
            let __h952 = cp.sym(iz1)?;
            let __h953 = cp.app_eq(f_wit, __h952)?;
            let __h954 = cp.forall_elim(&l, f_on_iter, nz)?;
            cp.trans_chain(&[
                __h953,
                __h954,
                iz2,
            ])?
        };

        // 4. ∀x. f (s1 x) = s2 (f x)
        let p_suc = {
            let ex = cp.forall_elim(&l, m1_surj, vx1)?;
            let __h955 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn1);
            let __h956 = mk_nat_lt(cp.arena_mut(), vn1, m32);
            let __h957 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h955, vx1);
            let h_n = mk_c_and(
                cp.arena_mut(),
                __h956,
                __h957,
            );
            let a_n = cp.assume(h_n);
            let eq_x = cp.conj_r(&l, a_n)?;
            let is1 = cp.use_lemma(iter_step_suc, iter_suc_s, vec![(0, tv0)], vec![(0, tv0, vz1), (1, a_a, vs1), (2, nat, vn1)])?;
            let is2 = cp.use_lemma(iter_step_suc, iter_suc_s, vec![(0, tv1)], vec![(0, tv1, vz2), (1, b_b, vs2), (2, nat, vn1)])?;
            let __h958 = cp.sym(eq_x)?;
            let __h959 = cp.app_eq(vs1, __h958)?;
            let __h960 = cp.sym(is1)?;
            let __h961 = mk_nat_suc(cp.arena_mut(), vn1);
            let __h962 = cp.forall_elim(&l, f_on_iter, vn1)?;
            let __h963 = cp.sym(__h962)?;
            let __h964 = cp.app_eq(f_wit, eq_x)?;
            let __h965 = cp.app_eq(f_wit, __h959)?;
            let __h966 = cp.app_eq(f_wit, __h960)?;
            let __h967 = cp.forall_elim(&l, f_on_iter, __h961)?;
            let __h968 = cp.app_eq(vs2, __h963)?;
            let __h969 = cp.app_eq(vs2, __h964)?;
            let eq_s = cp.trans_chain(&[
                __h965,
                __h966,
                __h967,
                is2,
                __h968,
                __h969,
            ])?;
            let el = cp.exists_elim(&l, ex, 53, nat, eq_s)?;
            cp.forall_intro(&l, 50, tv0, el)?
        };

        // 5. ∀x y. f (add1 x y) = add2 (f x) (f y)
        let p_add = {
            let ex1 = cp.forall_elim(&l, m1_surj, vx1)?;
            let ex2 = cp.forall_elim(&l, m1_surj, vx2)?;
            let __h970 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn1);
            let __h971 = mk_nat_lt(cp.arena_mut(), vn1, m32);
            let __h972 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h970, vx1);
            let h1 = mk_c_and(
                cp.arena_mut(),
                __h971,
                __h972,
            );
            let __h973 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn2);
            let __h974 = mk_nat_lt(cp.arena_mut(), vn2, m32);
            let __h975 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h973, vx2);
            let h2 = mk_c_and(
                cp.arena_mut(),
                __h974,
                __h975,
            );
            let __h976 = cp.assume(h1);
            let eq1 = cp.conj_r(&l, __h976)?;
            let __h977 = cp.assume(h2);
            let eq2 = cp.conj_r(&l, __h977)?;
            let __h978 = cp.sym(eq1)?;
            let __h979 = cp.sym(eq2)?;
            let __h980 = cp.app2_eq(vadd1, __h978, __h979)?;
            let __h981 = cp.forall_elim_many(&l, m1_it_add, &[vn1, vn2])?;
            let __h982 = cp.sym(__h981)?;
            let __h983 = mk_nat_add(cp.arena_mut(), vn1, vn2);
            let __h984 = cp.forall_elim(&l, f_on_iter, vn1)?;
            let __h985 = cp.sym(__h984)?;
            let __h986 = cp.app_eq(f_wit, eq1)?;
            let __h987 = cp.forall_elim(&l, f_on_iter, vn2)?;
            let __h988 = cp.sym(__h987)?;
            let __h989 = cp.app_eq(f_wit, eq2)?;
            let __h990 = cp.trans(__h985, __h986)?;
            let __h991 = cp.trans(__h988, __h989)?;
            let __h992 = cp.app_eq(f_wit, __h980)?;
            let __h993 = cp.app_eq(f_wit, __h982)?;
            let __h994 = cp.forall_elim(&l, f_on_iter, __h983)?;
            let __h995 = cp.forall_elim_many(&l, m2_it_add, &[vn1, vn2])?;
            let __h996 = cp.app2_eq(
                    vadd2,
                    __h990,
                    __h991,
                )?;
            let eq_a = cp.trans_chain(&[
                __h992,
                __h993,
                __h994,
                __h995,
                __h996,
            ])?;
            let el2 = cp.exists_elim(&l, ex2, 54, nat, eq_a)?;
            let el1 = cp.exists_elim(&l, ex1, 53, nat, el2)?;
            cp.forall_intro_many(&l, &[(50, tv0), (51, tv0)], el1)?
        };

        // 6. ∀x y. f (mul1 x y) = mul2 (f x) (f y)
        let p_mul = {
            let ex1 = cp.forall_elim(&l, m1_surj, vx1)?;
            let ex2 = cp.forall_elim(&l, m1_surj, vx2)?;
            let __h997 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn1);
            let __h998 = mk_nat_lt(cp.arena_mut(), vn1, m32);
            let __h999 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h997, vx1);
            let h1 = mk_c_and(
                cp.arena_mut(),
                __h998,
                __h999,
            );
            let __h1000 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn2);
            let __h1001 = mk_nat_lt(cp.arena_mut(), vn2, m32);
            let __h1002 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h1000, vx2);
            let h2 = mk_c_and(
                cp.arena_mut(),
                __h1001,
                __h1002,
            );
            let __h1003 = cp.assume(h1);
            let eq1 = cp.conj_r(&l, __h1003)?;
            let __h1004 = cp.assume(h2);
            let eq2 = cp.conj_r(&l, __h1004)?;
            let __h1005 = cp.sym(eq1)?;
            let __h1006 = cp.sym(eq2)?;
            let __h1007 = cp.app2_eq(vmul1, __h1005, __h1006)?;
            let __h1008 = cp.forall_elim_many(&l, m1_it_mul, &[vn1, vn2])?;
            let __h1009 = cp.sym(__h1008)?;
            let __h1010 = mk_nat_mul(cp.arena_mut(), vn1, vn2);
            let __h1011 = cp.forall_elim(&l, f_on_iter, vn1)?;
            let __h1012 = cp.sym(__h1011)?;
            let __h1013 = cp.app_eq(f_wit, eq1)?;
            let __h1014 = cp.forall_elim(&l, f_on_iter, vn2)?;
            let __h1015 = cp.sym(__h1014)?;
            let __h1016 = cp.app_eq(f_wit, eq2)?;
            let __h1017 = cp.trans(__h1012, __h1013)?;
            let __h1018 = cp.trans(__h1015, __h1016)?;
            let __h1019 = cp.app_eq(f_wit, __h1007)?;
            let __h1020 = cp.app_eq(f_wit, __h1009)?;
            let __h1021 = cp.forall_elim(&l, f_on_iter, __h1010)?;
            let __h1022 = cp.forall_elim_many(&l, m2_it_mul, &[vn1, vn2])?;
            let __h1023 = cp.app2_eq(
                    vmul2,
                    __h1017,
                    __h1018,
                )?;
            let eq_m = cp.trans_chain(&[
                __h1019,
                __h1020,
                __h1021,
                __h1022,
                __h1023,
            ])?;
            let el2 = cp.exists_elim(&l, ex2, 54, nat, eq_m)?;
            let el1 = cp.exists_elim(&l, ex1, 53, nat, el2)?;
            cp.forall_intro_many(&l, &[(50, tv0), (51, tv0)], el1)?
        };

        // 7. ∀x y. lt2 (f x) (f y) = lt1 x y
        let p_lt = {
            let ex1 = cp.forall_elim(&l, m1_surj, vx1)?;
            let ex2 = cp.forall_elim(&l, m1_surj, vx2)?;
            let __h1024 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn1);
            let __h1025 = mk_nat_lt(cp.arena_mut(), vn1, m32);
            let __h1026 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h1024, vx1);
            let h1 = mk_c_and(
                cp.arena_mut(),
                __h1025,
                __h1026,
            );
            let __h1027 = mk_iter_step(cp.arena_mut(), tv0, vz1, vs1, vn2);
            let __h1028 = mk_nat_lt(cp.arena_mut(), vn2, m32);
            let __h1029 = cp.arena_mut()
                    .mk_eq_typed(tv0, __h1027, vx2);
            let h2 = mk_c_and(
                cp.arena_mut(),
                __h1028,
                __h1029,
            );
            let a1 = cp.assume(h1);
            let a2 = cp.assume(h2);
            let lt1_n = cp.conj_l(&l, a1)?;
            let eq1 = cp.conj_r(&l, a1)?;
            let lt2_n = cp.conj_l(&l, a2)?;
            let eq2 = cp.conj_r(&l, a2)?;
            let __h1030 = cp.forall_elim_many(&l, m2_lt, &[vn1, vn2])?;
            let l2_eq = cp.mp_many(&l, __h1030, &[lt1_n, lt2_n])?;
            let __h1031 = cp.forall_elim_many(&l, m1_lt, &[vn1, vn2])?;
            let l1_eq = cp.mp_many(&l, __h1031, &[lt1_n, lt2_n])?;
            let __h1032 = cp.sym(eq1)?;
            let __h1033 = cp.app_eq(f_wit, __h1032)?;
            let __h1034 = cp.forall_elim(&l, f_on_iter, vn1)?;
            let __h1035 = cp.sym(eq2)?;
            let __h1036 = cp.app_eq(f_wit, __h1035)?;
            let __h1037 = cp.forall_elim(&l, f_on_iter, vn2)?;
            let __h1038 = cp.trans(__h1033, __h1034)?;
            let __h1039 = cp.trans(__h1036, __h1037)?;
            let __h1040 = cp.app2_eq(
                    vlt2,
                    __h1038,
                    __h1039,
                )?;
            let __h1041 = cp.sym(l1_eq)?;
            let __h1042 = cp.app2_eq(vlt1, eq1, eq2)?;
            let eq_l = cp.trans_chain(&[
                __h1040,
                l2_eq,
                __h1041,
                __h1042,
            ])?;
            let el2 = cp.exists_elim(&l, ex2, 54, nat, eq_l)?;
            let el1 = cp.exists_elim(&l, ex1, 53, nat, el2)?;
            cp.forall_intro_many(&l, &[(50, tv0), (51, tv0)], el1)?
        };

        let __h1043 = cp.conj(&l, p_mul, p_lt)?;
        let __h1044 = cp.conj(&l, p_add, __h1043)?;
        let __h1045 = cp.conj(&l, p_suc, __h1044)?;
        let __h1046 = cp.conj(
                    &l,
                    p_zero,
                    __h1045,
                )?;
        let __h1047 = cp.conj(
                &l,
                p_fg,
                __h1046,
            )?;
        let all_iso = cp.conj(
            &l,
            p_gf,
            __h1047,
        )?;

        // Existentially introduce g_wit, then f_wit
        let vf_var = cp.arena_mut().mk_fvar(60, f_ty);
        let vg_var = cp.arena_mut().mk_fvar(61, g_ty);
        let mk_iso_body = |a: &mut HolArena, fm: TermId, gm: TermId| -> TermId {
            let __h1048 = a.mk_app(fm, vx1);
            let __h1049 = a.mk_app(gm, __h1048);
            let __h1050 = a.mk_eq_typed(tv0, __h1049, vx1);
            let c_gf = mk_c_forall(
                a,
                50,
                tv0,
                __h1050,
            );
            let __h1051 = a.mk_app(gm, vy1);
            let __h1052 = a.mk_app(fm, __h1051);
            let __h1053 = a.mk_eq_typed(tv1, __h1052, vy1);
            let c_fg = mk_c_forall(
                a,
                52,
                tv1,
                __h1053,
            );
            let __h1054 = a.mk_app(fm, vz1);
            let c_z = a.mk_eq_typed(tv1, __h1054, vz2);
            let __h1055 = a.mk_app(vs1, vx1);
            let __h1056 = a.mk_app(fm, vx1);
            let __h1057 = a.mk_app(fm, __h1055);
            let __h1058 = a.mk_app(vs2, __h1056);
            let __h1059 = a.mk_eq_typed(tv1, __h1057, __h1058);
            let c_s = mk_c_forall(
                a,
                50,
                tv0,
                __h1059,
            );
            let __h1060 = mk_app2(a, vadd1, vx1, vx2);
            let __h1061 = a.mk_app(fm, vx1);
            let __h1062 = a.mk_app(fm, vx2);
            let __h1063 = a.mk_app(fm, __h1060);
            let __h1064 = mk_app2(a, vadd2, __h1061, __h1062);
            let __h1065 = a.mk_eq_typed(
                        tv1,
                        __h1063,
                        __h1064,
                    );
            let __h1066 = mk_c_forall(
                    a,
                    51,
                    tv0,
                    __h1065,
                );
            let c_a = mk_c_forall(
                a,
                50,
                tv0,
                __h1066,
            );
            let __h1067 = mk_app2(a, vmul1, vx1, vx2);
            let __h1068 = a.mk_app(fm, vx1);
            let __h1069 = a.mk_app(fm, vx2);
            let __h1070 = a.mk_app(fm, __h1067);
            let __h1071 = mk_app2(a, vmul2, __h1068, __h1069);
            let __h1072 = a.mk_eq_typed(
                        tv1,
                        __h1070,
                        __h1071,
                    );
            let __h1073 = mk_c_forall(
                    a,
                    51,
                    tv0,
                    __h1072,
                );
            let c_m = mk_c_forall(
                a,
                50,
                tv0,
                __h1073,
            );
            let __h1074 = a.mk_app(fm, vx1);
            let __h1075 = a.mk_app(fm, vx2);
            let __h1076 = mk_app2(a, vlt2, __h1074, __h1075);
            let __h1077 = mk_app2(a, vlt1, vx1, vx2);
            let __h1078 = a.mk_eq_typed(
                        b,
                        __h1076,
                        __h1077,
                    );
            let __h1079 = mk_c_forall(
                    a,
                    51,
                    tv0,
                    __h1078,
                );
            let c_l = mk_c_forall(
                a,
                50,
                tv0,
                __h1079,
            );
            let __h1080 = mk_c_and(a, c_m, c_l);
            let __h1081 = mk_c_and(a, c_a, __h1080);
            let __h1082 = mk_c_and(a, c_s, __h1081);
            let __h1083 = mk_c_and(a, c_z, __h1082);
            let __h1084 = mk_c_and(
                    a,
                    c_fg,
                    __h1083,
                );
            mk_c_and(
                a,
                c_gf,
                __h1084,
            )
        };
        let pred_g = {
            let body = mk_iso_body(cp.arena_mut(), f_wit, vg_var);
            mk_lam(cp.arena_mut(), 61, g_ty, body)
        };
        let ex_g = cp.exists_intro(&l, g_ty, pred_g, g_wit, all_iso)?;
        let pred_f = {
            let body = mk_iso_body(cp.arena_mut(), vf_var, vg_var);
            let ex_inner = mk_c_exists(cp.arena_mut(), 61, g_ty, body);
            mk_lam(cp.arena_mut(), 60, f_ty, ex_inner)
        };
        let ex_fg = cp.exists_intro(&l, f_ty, pred_f, f_wit, ex_g)?;
        cp.disch_many(&l, &[hm1, hm2], ex_fg)
    })?;

    Ok(BvTheoryHashes {
        pc,
        pow2_def,
        pow2_unfold,
        pow2_zero,
        pow2_suc,
        pow2_pos,
        pow2_add,
        nat_lt_pow2,
        bit_at_def,
        bit_at_unfold,
        bool_xor_def,
        bool_xor_unfold,
        nat_bitwise_def,
        nat_bitwise_unfold,
        iter_step_def,
        iter_step_unfold,
        iter_step_zero,
        iter_step_suc,
        nat_mod_mod,
        nat_mod_add_l,
        nat_mod_add_r,
        nat_mod_add_self,
        nat_div_lt_of_lt_mul,
        nat_mul_add_lt,
        bv32_mod_eq_b4,
        bv64_mod_eq_u32_sq,
        bv8,
        bv32,
        bv64,
        bv128,
        bv32_suc_def,
        bv32_suc_unfold,
        bv32_iter_step_eq_of_nat,
        is_bv32_model_def,
        is_bv32_model_unfold,
        bv32_is_model,
        bv32_unique_up_to_iso,
        u32_to_le4_def,
        u32_to_le4_unfold,
        le4_to_u32_def,
        le4_to_u32_unfold,
        u64_to_le8_def,
        u64_to_le8_unfold,
        le8_to_u64_def,
        le8_to_u64_unfold,
        le4_to_u32_u32_to_le4,
        u32_to_le4_le4_to_u32,
        le8_to_u64_u64_to_le8,
        u64_to_le8_le8_to_u64,
    })
}

#[allow(dead_code)]
fn _keep_bv_imports_used() {
    let _ = (mk_c_or, mk_c_cond);
}
