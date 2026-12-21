//! Pure `0x07` total linear memory model (`LinMem`), little-endian byte/word
//! loads and stores (`u8`, `u32`, `u64`), bounded page growth, and proved
//! read-after-write, disjoint-address frame, and growth-preservation theorems
//! (`archive/theories/src/linmem.rs`, ID block `0x3014_xxxx`).
//!
//! Every type is constructed via witnessed `DefType`, every operation via
//! conservative `DefConst`, and every theorem replays with `used_axioms <= 0x07`
//! and zero panicking constructs in non-test code.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::mk_c_imp;

use crate::bv::{
    admit_bv_theory, mk_bv8_zero, mk_le4_to_u32, mk_le8_to_u64, mk_nat_pow2, mk_u32_to_le4,
    mk_u64_to_le8, register_bv_sigs, ty_bv32, ty_bv64, ty_bv8, ty_byte4, ty_byte8, BvTheoryHashes,
    C_LE4_TO_U32, C_LE8_TO_U64,
};
use crate::godel_switch::{
    mk_nat_add, mk_nat_le, mk_nat_lt, mk_nat_mul, mk_nat_numeral, NatArithHashes, C_NAT_ADD,
    C_NAT_LE,
};
use crate::logic::{
    mk_app2, mk_app3, mk_c_cond, mk_c_not, mk_c_or, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd,
    Step, TheoryArena, C_COND, C_PAIR,
};
use crate::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat, C_NAT_SUC};
use crate::proof_combinators::{
    admit_def_const_safe, admit_factored_thm, admit_record_def_type, admit_unfold_safe, ty_fun_many,
    CombError, CombProof, RecordDefTypeHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3014_0000..=0x3014_FFFF`)
// ============================================================================

pub const TY_LINMEM: u32 = 0x3014_0001;
pub const C_ABS_LINMEM: u32 = 0x3014_0002;
pub const C_REP_LINMEM: u32 = 0x3014_0003;
pub const C_MK_LINMEM: u32 = 0x3014_0004;
pub const C_MEM_BYTES: u32 = 0x3014_0005;
pub const C_MEM_LEN: u32 = 0x3014_0006;
pub const C_MEM_MAX_PAGES: u32 = 0x3014_0007;
pub const C_PAGE_SIZE: u32 = 0x3014_0008;

pub const C_MEM_LOAD_U8: u32 = 0x3014_0010;
pub const C_MEM_LOAD_LE4: u32 = 0x3014_0011;
pub const C_MEM_LOAD_U32_LE: u32 = 0x3014_0012;
pub const C_MEM_LOAD_U64_LE: u32 = 0x3014_0013;
pub const C_MEM_STORE_U8: u32 = 0x3014_0014;
pub const C_MEM_STORE_LE4: u32 = 0x3014_0015;
pub const C_MEM_STORE_U32_LE: u32 = 0x3014_0016;
pub const C_MEM_STORE_U64_LE: u32 = 0x3014_0017;
pub const C_MEM_GROW_BOUNDED: u32 = 0x3014_0018;

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinMemHashes {
    pub bv: BvTheoryHashes,
    pub rec: RecordDefTypeHashes,
    pub page_size_def: Hash,
    pub page_size_pos: Hash,

    pub mem_load_u8_def: Hash,
    pub mem_load_u8_unfold: Hash,
    pub mem_load_le4_def: Hash,
    pub mem_load_le4_unfold: Hash,
    pub mem_load_u32_le_def: Hash,
    pub mem_load_u32_le_unfold: Hash,
    pub mem_load_u64_le_def: Hash,
    pub mem_load_u64_le_unfold: Hash,

    pub mem_store_u8_def: Hash,
    pub mem_store_u8_unfold: Hash,
    pub mem_store_le4_def: Hash,
    pub mem_store_le4_unfold: Hash,
    pub mem_store_u32_le_def: Hash,
    pub mem_store_u32_le_unfold: Hash,
    pub mem_store_u64_le_def: Hash,
    pub mem_store_u64_le_unfold: Hash,
    pub mem_grow_bounded_def: Hash,
    pub mem_grow_bounded_unfold: Hash,

    // Read-after-write, disjoint-address frame, and growth-preservation theorems
    pub mem_load_store_u8_same: Hash,
    pub mem_load_store_u8_diff: Hash,
    pub mem_store_u8_preserves_len: Hash,
    pub mem_store_u8_preserves_max_pages: Hash,

    pub mem_load_store_le4_same: Hash,
    pub mem_load_store_le4_disjoint_u8: Hash,
    pub mem_load_store_le4_disjoint: Hash,
    pub mem_store_le4_preserves_len: Hash,

    pub mem_load_store_u32_same: Hash,
    pub mem_load_store_u32_disjoint: Hash,
    pub mem_store_u32_preserves_len: Hash,

    pub mem_load_store_u64_same: Hash,
    pub mem_load_store_u64_disjoint: Hash,
    pub mem_store_u64_preserves_len: Hash,

    pub mem_grow_preserves_u8_in_bounds: Hash,
    pub mem_grow_zero_init: Hash,
    pub mem_grow_preserves_le4_in_bounds: Hash,
    pub mem_grow_preserves_u32_in_bounds: Hash,
    pub mem_grow_preserves_u64_in_bounds: Hash,
    pub mem_grow_len_bounded: Hash,
    pub mem_grow_preserves_max_pages: Hash,
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_linmem(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_LINMEM, Vec::new())
}

pub fn mk_linmem(a: &mut HolArena, bytes: TermId, len: TermId, max_pages: TermId) -> TermId {
    let c = a.mk_const0(C_MK_LINMEM);
    mk_app3(a, c, bytes, len, max_pages)
}

pub fn mk_mem_bytes(a: &mut HolArena, m: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_BYTES);
    a.mk_app(c, m)
}

pub fn mk_mem_len(a: &mut HolArena, m: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LEN);
    a.mk_app(c, m)
}

pub fn mk_mem_max_pages(a: &mut HolArena, m: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_MAX_PAGES);
    a.mk_app(c, m)
}

pub fn mk_page_size(a: &mut HolArena) -> TermId {
    a.mk_const0(C_PAGE_SIZE)
}

pub fn mk_mem_load_u8(a: &mut HolArena, m: TermId, addr: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LOAD_U8);
    mk_app2(a, c, m, addr)
}

pub fn mk_mem_load_le4(a: &mut HolArena, m: TermId, addr: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LOAD_LE4);
    mk_app2(a, c, m, addr)
}

pub fn mk_mem_load_u32_le(a: &mut HolArena, m: TermId, addr: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LOAD_U32_LE);
    mk_app2(a, c, m, addr)
}

pub fn mk_mem_load_u64_le(a: &mut HolArena, m: TermId, addr: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LOAD_U64_LE);
    mk_app2(a, c, m, addr)
}

pub fn mk_mem_store_u8(a: &mut HolArena, m: TermId, addr: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_STORE_U8);
    mk_app3(a, c, m, addr, v)
}

pub fn mk_mem_store_le4(a: &mut HolArena, m: TermId, addr: TermId, t4: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_STORE_LE4);
    mk_app3(a, c, m, addr, t4)
}

pub fn mk_mem_store_u32_le(a: &mut HolArena, m: TermId, addr: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_STORE_U32_LE);
    mk_app3(a, c, m, addr, v)
}

pub fn mk_mem_store_u64_le(a: &mut HolArena, m: TermId, addr: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_STORE_U64_LE);
    mk_app3(a, c, m, addr, v)
}

pub fn mk_mem_grow_bounded(a: &mut HolArena, m: TermId, delta_pages: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_GROW_BOUNDED);
    mk_app2(a, c, m, delta_pages)
}

fn mk_suc_pow(a: &mut HolArena, x: TermId, k: u32) -> TermId {
    let mut cur = x;
    for _ in 0..k {
        cur = mk_nat_suc(a, cur);
    }
    cur
}

pub fn register_linmem_sigs(a: &mut TheoryArena) {
    register_bv_sigs(a);
    let nat = ty_nat(a);
    let b8 = ty_bv8(a);
    let b32 = ty_bv32(a);
    let b64 = ty_bv64(a);
    let byte4 = ty_byte4(a);
    let bytes_ty = a.ty_fun(nat, b8);
    let fields = [bytes_ty, nat, nat];
    let rep_ty = {
        let p2 = crate::logic::ty_pair(a, nat, nat);
        crate::logic::ty_pair(a, bytes_ty, p2)
    };

    a.type_arities.entry(TY_LINMEM).or_insert(0);
    let mty = ty_linmem(a);

    let abs_ty = a.ty_fun(rep_ty, mty);
    let rep_fn_ty = a.ty_fun(mty, rep_ty);
    let mk_ty = ty_fun_many(a, &fields, mty);
    let bytes_proj_ty = a.ty_fun(mty, bytes_ty);
    let len_proj_ty = a.ty_fun(mty, nat);

    a.consts
        .entry(C_ABS_LINMEM)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
    a.consts
        .entry(C_REP_LINMEM)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_fn_ty });
    a.consts
        .entry(C_MK_LINMEM)
        .or_insert(ConstSig { ty_arity: 0, ty: mk_ty });
    a.consts
        .entry(C_MEM_BYTES)
        .or_insert(ConstSig { ty_arity: 0, ty: bytes_proj_ty });
    a.consts
        .entry(C_MEM_LEN)
        .or_insert(ConstSig { ty_arity: 0, ty: len_proj_ty });
    a.consts
        .entry(C_MEM_MAX_PAGES)
        .or_insert(ConstSig { ty_arity: 0, ty: len_proj_ty });
    a.consts
        .entry(C_PAGE_SIZE)
        .or_insert(ConstSig { ty_arity: 0, ty: nat });

    let load_u8_ty = ty_fun_many(a, &[mty, nat], b8);
    let load_le4_ty = ty_fun_many(a, &[mty, nat], byte4);
    let load_u32_ty = ty_fun_many(a, &[mty, nat], b32);
    let load_u64_ty = ty_fun_many(a, &[mty, nat], b64);
    let store_u8_ty = ty_fun_many(a, &[mty, nat, b8], mty);
    let store_le4_ty = ty_fun_many(a, &[mty, nat, byte4], mty);
    let store_u32_ty = ty_fun_many(a, &[mty, nat, b32], mty);
    let store_u64_ty = ty_fun_many(a, &[mty, nat, b64], mty);
    let grow_ty = ty_fun_many(a, &[mty, nat], mty);

    a.consts
        .entry(C_MEM_LOAD_U8)
        .or_insert(ConstSig { ty_arity: 0, ty: load_u8_ty });
    a.consts
        .entry(C_MEM_LOAD_LE4)
        .or_insert(ConstSig { ty_arity: 0, ty: load_le4_ty });
    a.consts
        .entry(C_MEM_LOAD_U32_LE)
        .or_insert(ConstSig { ty_arity: 0, ty: load_u32_ty });
    a.consts
        .entry(C_MEM_LOAD_U64_LE)
        .or_insert(ConstSig { ty_arity: 0, ty: load_u64_ty });
    a.consts
        .entry(C_MEM_STORE_U8)
        .or_insert(ConstSig { ty_arity: 0, ty: store_u8_ty });
    a.consts
        .entry(C_MEM_STORE_LE4)
        .or_insert(ConstSig { ty_arity: 0, ty: store_le4_ty });
    a.consts
        .entry(C_MEM_STORE_U32_LE)
        .or_insert(ConstSig { ty_arity: 0, ty: store_u32_ty });
    a.consts
        .entry(C_MEM_STORE_U64_LE)
        .or_insert(ConstSig { ty_arity: 0, ty: store_u64_ty });
    a.consts
        .entry(C_MEM_GROW_BOUNDED)
        .or_insert(ConstSig { ty_arity: 0, ty: grow_ty });
}

// ============================================================================
// Internal Proof Helpers
// ============================================================================

/// Prove `⊢ a <= S^k a` for any `k >= 0`.
fn prove_le_suc_pow(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    k: u32,
) -> Result<Step, CombError> {
    let mut cur = cp.nat_le_refl(na, a);
    let mut rhs = a;
    for _ in 0..k {
        cur = cp.nat_le_suc_r(na, a, rhs, cur)?;
        rhs = mk_nat_suc(cp.arena_mut(), rhs);
    }
    Ok(cur)
}

/// Prove `⊢ a < S^k a` for any `k >= 1`.
fn prove_lt_suc_pow(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    k: u32,
) -> Result<Step, CombError> {
    if k == 0 {
        return Err(CombError::Rule("prove_lt_suc_pow requires k >= 1"));
    }
    let sa = mk_nat_suc(cp.arena_mut(), a);
    let le_sa = prove_le_suc_pow(cp, na, sa, k - 1)?;
    let sk = mk_suc_pow(cp.arena_mut(), a, k);
    let lt_unf = cp.nat_lt_unfold(na, a, sk);
    cp.eq_mp_rev(lt_unf, le_sa)
}

/// From `th_neq : ¬(x = y)`, derive `⊢ ¬(y = x)`.
fn prove_neq_sym(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    ty: TypeId,
    x: TermId,
    y: TermId,
    th_neq: Step,
) -> Result<Step, CombError> {
    let l = &na.nl.logic;
    let yx = cp.arena_mut().mk_eq_typed(ty, y, x);
    let a_yx = cp.assume(yx);
    let xy = cp.sym(a_yx)?;
    let f = cp.not_elim(l, th_neq, xy)?;
    cp.not_intro(l, yx, f)
}

/// Prove `⊢ x + mk_nat_numeral(k) = S^k x`.
fn prove_add_numeral_eq_suc_pow(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    x: TermId,
    k: u32,
) -> Result<Step, CombError> {
    let num_eq = cp.prove_numeral_eq_unary(na, k)?;
    let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
    let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
    let __h1 = cp.refl(x)?;
    let s1 = cp.app2_eq(add_c, __h1, num_eq)?;

    // Prove `x + S^k 0 = S^k x` by induction on `k` at Rust level
    let mut cur = cp.nat_add_zero_r(na, x); // x + 0 = x
    let mut rhs_arg = mk_nat_zero(cp.arena_mut());
    for _ in 0..k {
        let step_suc = cp.nat_add_suc_r(na, x, rhs_arg);
        let lift = cp.app_eq(suc_c, cur)?;
        cur = cp.trans(step_suc, lift)?;
        rhs_arg = mk_nat_suc(cp.arena_mut(), rhs_arg);
    }
    cp.trans(s1, cur)
}

/// From `th_le : S^k a <= b` and `j < k`, derive `⊢ S^j a < b`.
fn prove_lt_from_suc_pow_le(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    j: u32,
    k: u32,
    th_le: Step,
) -> Result<Step, CombError> {
    if j >= k {
        return Err(CombError::Rule("prove_lt_from_suc_pow_le requires j < k"));
    }
    let sj = mk_suc_pow(cp.arena_mut(), a, j);
    let sjp1 = mk_nat_suc(cp.arena_mut(), sj);
    let sk = mk_suc_pow(cp.arena_mut(), a, k);
    let le1 = prove_le_suc_pow(cp, na, sjp1, k - (j + 1))?;
    let le2 = cp.nat_le_trans(na, sjp1, sk, b, le1, th_le)?;
    let lt_unf = cp.nat_lt_unfold(na, sj, b);
    cp.eq_mp_rev(lt_unf, le2)
}

// ============================================================================
// Main Admission Entry Point
// ============================================================================

/// Admits the complete pure `0x07` `LinMem` linear memory theory, little-endian
/// `u8`/`u32`/`u64` loads and stores, bounded page growth, and all proved
/// read-after-write, frame, and growth-preservation theorems.
pub fn admit_linmem_theory(core: &mut Core) -> Result<LinMemHashes, CombError> {
    let bv = admit_bv_theory(core)?;
    admit_linmem_theory_with_bv(core, bv)
}

pub fn admit_linmem_theory_with_bv(
    core: &mut Core,
    bv: BvTheoryHashes,
) -> Result<LinMemHashes, CombError> {
    let na = bv.pc.na;
    let l = na.nl.logic;

    // 1. Witnessed record DefType: `LinMem = (bytes: Nat -> Bv8, len: Nat, max_pages: Nat)`
    let rec = admit_record_def_type(
        core,
        &l,
        TY_LINMEM,
        C_ABS_LINMEM,
        C_REP_LINMEM,
        C_MK_LINMEM,
        &[C_MEM_BYTES, C_MEM_LEN, C_MEM_MAX_PAGES],
        register_bv_sigs,
        |a| {
            let nat = ty_nat(a);
            let b8 = ty_bv8(a);
            let bytes_ty = a.ty_fun(nat, b8);
            vec![bytes_ty, nat, nat]
        },
    )?;

    // 2. `C_PAGE_SIZE := NAT_POW2 16` (65536 bytes) and `0 < PAGE_SIZE`
    let page_size_def = admit_def_const_safe(core, C_PAGE_SIZE, 0, register_linmem_sigs, |a| {
        let n16 = mk_nat_numeral(a, 16);
        Ok(mk_nat_pow2(a, n16))
    })?;

    let page_size_pos = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let n16 = mk_nat_numeral(cp.arena_mut(), 16);
        let p16 = mk_nat_pow2(cp.arena_mut(), n16);
        let ps = mk_page_size(cp.arena_mut());
        let __h2 = cp.arena_mut().mk_eq_typed(nat, ps, p16);
        let def = cp.ref_thm(page_size_def, __h2);
        let ppos_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let __h3 = mk_nat_pow2(cp.arena_mut(), v0);
            mk_nat_lt(cp.arena_mut(), nz, __h3)
        };
        let pos_p16 = cp.use_lemma(bv.pow2_pos, ppos_s, vec![], vec![(0, nat, n16)])?;
        let lt_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_LT);
        let __h4 = cp.refl(nz)?;
        let eq = cp.app2_eq(lt_c, __h4, def)?;
        cp.eq_mp_rev(eq, pos_p16)
    })?;

    // 3. Conservative Load Definitions
    let mk_load_u8_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let __h5 = mk_mem_bytes(a, vm);
        let body = a.mk_app(__h5, va);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat)], body))
    };
    let mem_load_u8_def =
        admit_def_const_safe(core, C_MEM_LOAD_U8, 0, register_linmem_sigs, mk_load_u8_rhs)?;
    let mem_load_u8_unfold = admit_unfold_safe(
        core,
        C_MEM_LOAD_U8,
        0,
        mem_load_u8_def,
        |a| vec![ty_linmem(a), ty_nat(a)],
        register_linmem_sigs,
        mk_load_u8_rhs,
    )?;

    let mk_load_le4_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b8 = ty_bv8(a);
        let p2 = crate::logic::ty_pair(a, b8, b8);
        let p3 = crate::logic::ty_pair(a, b8, p2);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let a1 = mk_nat_suc(a, va);
        let a2 = mk_nat_suc(a, a1);
        let a3 = mk_nat_suc(a, a2);
        let b0 = mk_mem_load_u8(a, vm, va);
        let b1 = mk_mem_load_u8(a, vm, a1);
        let b2 = mk_mem_load_u8(a, vm, a2);
        let b3 = mk_mem_load_u8(a, vm, a3);
        let __h6 = mk_pair(a, b8, b8, b2, b3);
        let __h7 = mk_pair(a, b8, p2, b1, __h6);
        let body = mk_pair(a, b8, p3, b0, __h7);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat)], body))
    };
    let mem_load_le4_def =
        admit_def_const_safe(core, C_MEM_LOAD_LE4, 0, register_linmem_sigs, mk_load_le4_rhs)?;
    let mem_load_le4_unfold = admit_unfold_safe(
        core,
        C_MEM_LOAD_LE4,
        0,
        mem_load_le4_def,
        |a| vec![ty_linmem(a), ty_nat(a)],
        register_linmem_sigs,
        mk_load_le4_rhs,
    )?;

    let mk_load_u32_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let __h8 = mk_mem_load_le4(a, vm, va);
        let body = mk_le4_to_u32(a, __h8);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat)], body))
    };
    let mem_load_u32_le_def =
        admit_def_const_safe(core, C_MEM_LOAD_U32_LE, 0, register_linmem_sigs, mk_load_u32_rhs)?;
    let mem_load_u32_le_unfold = admit_unfold_safe(
        core,
        C_MEM_LOAD_U32_LE,
        0,
        mem_load_u32_le_def,
        |a| vec![ty_linmem(a), ty_nat(a)],
        register_linmem_sigs,
        mk_load_u32_rhs,
    )?;

    let mk_load_u64_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b4 = ty_byte4(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let va4 = mk_suc_pow(a, va, 4);
        let lo = mk_mem_load_le4(a, vm, va);
        let hi = mk_mem_load_le4(a, vm, va4);
        let __h9 = mk_pair(a, b4, b4, lo, hi);
        let body = mk_le8_to_u64(a, __h9);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat)], body))
    };
    let mem_load_u64_le_def =
        admit_def_const_safe(core, C_MEM_LOAD_U64_LE, 0, register_linmem_sigs, mk_load_u64_rhs)?;
    let mem_load_u64_le_unfold = admit_unfold_safe(
        core,
        C_MEM_LOAD_U64_LE,
        0,
        mem_load_u64_le_def,
        |a| vec![ty_linmem(a), ty_nat(a)],
        register_linmem_sigs,
        mk_load_u64_rhs,
    )?;

    // 4. Conservative Store & Bounded-Growth Definitions
    let mk_store_u8_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b8 = ty_bv8(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, b8);
        let vi = a.mk_fvar(3, nat);
        let cond_eq = a.mk_eq_typed(nat, vi, va);
        let __h10 = mk_mem_bytes(a, vm);
        let old_b = a.mk_app(__h10, vi);
        let __h11 = mk_c_cond(a, b8, cond_eq, vv, old_b);
        let new_bytes = mk_lam(a, 3, nat, __h11);
        let __h12 = mk_mem_len(a, vm);
        let __h13 = mk_mem_max_pages(a, vm);
        let body = mk_linmem(a, new_bytes, __h12, __h13);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat), (2, b8)], body))
    };
    let mem_store_u8_def =
        admit_def_const_safe(core, C_MEM_STORE_U8, 0, register_linmem_sigs, mk_store_u8_rhs)?;
    let mem_store_u8_unfold = admit_unfold_safe(
        core,
        C_MEM_STORE_U8,
        0,
        mem_store_u8_def,
        |a| vec![ty_linmem(a), ty_nat(a), ty_bv8(a)],
        register_linmem_sigs,
        mk_store_u8_rhs,
    )?;

    let mk_store_le4_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b8 = ty_bv8(a);
        let p2 = crate::logic::ty_pair(a, b8, b8);
        let p3 = crate::logic::ty_pair(a, b8, p2);
        let b4 = ty_byte4(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let vt = a.mk_fvar(2, b4);
        let c0 = mk_fst(a, b8, p3, vt);
        let t1 = mk_snd(a, b8, p3, vt);
        let c1 = mk_fst(a, b8, p2, t1);
        let t2 = mk_snd(a, b8, p2, t1);
        let c2 = mk_fst(a, b8, b8, t2);
        let c3 = mk_snd(a, b8, b8, t2);
        let a1 = mk_nat_suc(a, va);
        let a2 = mk_nat_suc(a, a1);
        let a3 = mk_nat_suc(a, a2);
        let m1 = mk_mem_store_u8(a, vm, va, c0);
        let m2 = mk_mem_store_u8(a, m1, a1, c1);
        let m3 = mk_mem_store_u8(a, m2, a2, c2);
        let m4 = mk_mem_store_u8(a, m3, a3, c3);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat), (2, b4)], m4))
    };
    let mem_store_le4_def =
        admit_def_const_safe(core, C_MEM_STORE_LE4, 0, register_linmem_sigs, mk_store_le4_rhs)?;
    let mem_store_le4_unfold = admit_unfold_safe(
        core,
        C_MEM_STORE_LE4,
        0,
        mem_store_le4_def,
        |a| vec![ty_linmem(a), ty_nat(a), ty_byte4(a)],
        register_linmem_sigs,
        mk_store_le4_rhs,
    )?;

    let mk_store_u32_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b32 = ty_bv32(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, b32);
        let __h14 = mk_u32_to_le4(a, vv);
        let body = mk_mem_store_le4(a, vm, va, __h14);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat), (2, b32)], body))
    };
    let mem_store_u32_le_def =
        admit_def_const_safe(core, C_MEM_STORE_U32_LE, 0, register_linmem_sigs, mk_store_u32_rhs)?;
    let mem_store_u32_le_unfold = admit_unfold_safe(
        core,
        C_MEM_STORE_U32_LE,
        0,
        mem_store_u32_le_def,
        |a| vec![ty_linmem(a), ty_nat(a), ty_bv32(a)],
        register_linmem_sigs,
        mk_store_u32_rhs,
    )?;

    let mk_store_u64_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b4 = ty_byte4(a);
        let b64 = ty_bv64(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, b64);
        let le8 = mk_u64_to_le8(a, vv);
        let lo4 = mk_fst(a, b4, b4, le8);
        let hi4 = mk_snd(a, b4, b4, le8);
        let va4 = mk_suc_pow(a, va, 4);
        let m1 = mk_mem_store_le4(a, vm, va, lo4);
        let m2 = mk_mem_store_le4(a, m1, va4, hi4);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat), (2, b64)], m2))
    };
    let mem_store_u64_le_def =
        admit_def_const_safe(core, C_MEM_STORE_U64_LE, 0, register_linmem_sigs, mk_store_u64_rhs)?;
    let mem_store_u64_le_unfold = admit_unfold_safe(
        core,
        C_MEM_STORE_U64_LE,
        0,
        mem_store_u64_le_def,
        |a| vec![ty_linmem(a), ty_nat(a), ty_bv64(a)],
        register_linmem_sigs,
        mk_store_u64_rhs,
    )?;

    let mk_grow_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b8 = ty_bv8(a);
        let vm = a.mk_fvar(0, mty);
        let vd = a.mk_fvar(1, nat);
        let vi = a.mk_fvar(2, nat);
        let ps = mk_page_size(a);
        let cur_len = mk_mem_len(a, vm);
        let max_p = mk_mem_max_pages(a, vm);
        let __h15 = mk_nat_mul(a, vd, ps);
        let new_len = mk_nat_add(a, cur_len, __h15);
        let cap = mk_nat_mul(a, max_p, ps);
        let ok = mk_nat_le(a, new_len, cap);
        let __h16 = mk_mem_bytes(a, vm);
        let old_b = a.mk_app(__h16, vi);
        let __h17 = mk_nat_lt(a, vi, cur_len);
        let __h18 = mk_bv8_zero(a);
        let __h19 = mk_c_cond(a, b8, __h17, old_b, __h18);
        let new_bytes = mk_lam(
            a,
            2,
            nat,
            __h19,
        );
        let grown = mk_linmem(a, new_bytes, new_len, max_p);
        let body = mk_c_cond(a, mty, ok, grown, vm);
        Ok(mk_lam_many(a, &[(0, mty), (1, nat)], body))
    };
    let mem_grow_bounded_def =
        admit_def_const_safe(core, C_MEM_GROW_BOUNDED, 0, register_linmem_sigs, mk_grow_rhs)?;
    let mem_grow_bounded_unfold = admit_unfold_safe(
        core,
        C_MEM_GROW_BOUNDED,
        0,
        mem_grow_bounded_def,
        |a| vec![ty_linmem(a), ty_nat(a)],
        register_linmem_sigs,
        mk_grow_rhs,
    )?;

    // Helper schema builders
    let build_proj_mk_schema = |a: &mut HolArena, idx: usize| -> TermId {
        let nat = ty_nat(a);
        let b8 = ty_bv8(a);
        let bytes_ty = a.ty_fun(nat, b8);
        let vf = a.mk_fvar(0, bytes_ty);
        let vl = a.mk_fvar(1, nat);
        let vp = a.mk_fvar(2, nat);
        let mk = mk_linmem(a, vf, vl, vp);
        match idx {
            0 => {
                let lhs = mk_mem_bytes(a, mk);
                a.mk_eq_typed(bytes_ty, lhs, vf)
            }
            1 => {
                let lhs = mk_mem_len(a, mk);
                a.mk_eq_typed(nat, lhs, vl)
            }
            _ => {
                let lhs = mk_mem_max_pages(a, mk);
                a.mk_eq_typed(nat, lhs, vp)
            }
        }
    };

    // 5. Byte Read-After-Write, Frame, and Metadata Preservation Theorems
    // `mem_load_store_u8_same`: `mem_load_u8 (mem_store_u8 m a v) a = v`
    let mem_load_store_u8_same = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let bytes_ty = cp.arena_mut().ty_fun(nat, b8);
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b8);
        let vi = cp.arena_mut().mk_fvar(3, nat);

        let st = mk_mem_store_u8(cp.arena_mut(), vm, va, vv);
        let __h23 = mk_mem_bytes(cp.arena_mut(), vm);
        let __h24 = cp.arena_mut().mk_eq_typed(nat, vi, va);
        let __h25 = cp.arena_mut().mk_app(__h23, vi);
        let __h26 = mk_c_cond(
                cp.arena_mut(),
                b8,
                __h24,
                vv,
                __h25,
            );
        let new_bytes = mk_lam(
            cp.arena_mut(),
            3,
            nat,
            __h26,
        );
        let ml = mk_mem_len(cp.arena_mut(), vm);
        let mp = mk_mem_max_pages(cp.arena_mut(), vm);
        let st_rhs = mk_linmem(cp.arena_mut(), new_bytes, ml, mp);

        let lu_s = {
            let m0 = cp.arena_mut().mk_fvar(0, mty);
            let a0 = cp.arena_mut().mk_fvar(1, nat);
            let __h27 = mk_mem_bytes(cp.arena_mut(), m0);
            let __h28 = mk_mem_load_u8(cp.arena_mut(), m0, a0);
            let __h29 = cp.arena_mut().mk_app(__h27, a0);
            cp.arena_mut().mk_eq_typed(
                b8,
                __h28,
                __h29,
            )
        };
        let s_lu = cp.use_lemma(mem_load_u8_unfold, lu_s, vec![], vec![(0, mty, st), (1, nat, va)])?;
        let __h30 = cp.arena_mut().mk_eq_typed(mty, st, st_rhs);
        let s_su = cp.ref_thm(
            mem_store_u8_unfold,
            __h30,
        );
        let bytes_c = cp.arena_mut().mk_const0(C_MEM_BYTES);
        let __h31 = cp.app_eq(bytes_c, s_su)?;
        let __h32 = cp.refl(va)?;
        let s_b1 = cp.mk_comb(__h31, __h32)?;
        let proj0_s = build_proj_mk_schema(cp.arena_mut(), 0);
        let s_p0 = cp.use_lemma(
            rec.proj_mk[0],
            proj0_s,
            vec![],
            vec![(0, bytes_ty, new_bytes), (1, nat, ml), (2, nat, mp)],
        )?;
        let __h33 = cp.refl(va)?;
        let s_b2 = cp.mk_comb(s_p0, __h33)?;
        let s_beta = cp.beta(new_bytes, va)?;
        let __h34 = cp.refl(va)?;
        let aa_eq_t = cp.eq_to_true(&l, __h34);
        let __h35 = mk_mem_bytes(cp.arena_mut(), vm);
        let old_a = cp.arena_mut().mk_app(__h35, va);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![b8]);
        let __h36 = cp.refl(vv)?;
        let __h37 = cp.refl(old_a)?;
        let s_c1 = cp.app_many_eq(cond_c, &[aa_eq_t, __h36, __h37])?;
        let s_c2 = cp.cond_true(&l, b8, vv, old_a)?;
        cp.trans_chain(&[s_lu, s_b1, s_b2, s_beta, s_c1, s_c2])
    })?;

    // `mem_load_store_u8_diff`: `¬(b = a) ==> mem_load_u8 (mem_store_u8 m a v) b = mem_load_u8 m b`
    let mem_load_store_u8_diff = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let bytes_ty = cp.arena_mut().ty_fun(nat, b8);
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b8);
        let vb = cp.arena_mut().mk_fvar(3, nat);
        let vi = cp.arena_mut().mk_fvar(4, nat);

        let __h38 = cp.arena_mut().mk_eq_typed(nat, vb, va);
        let hyp = mk_c_not(cp.arena_mut(), __h38);
        let a_hyp = cp.assume(hyp);
        let ba_eq_f = cp.not_to_eq_false(&l, a_hyp)?;

        let st = mk_mem_store_u8(cp.arena_mut(), vm, va, vv);
        let __h39 = mk_mem_bytes(cp.arena_mut(), vm);
        let __h40 = cp.arena_mut().mk_eq_typed(nat, vi, va);
        let __h41 = cp.arena_mut().mk_app(__h39, vi);
        let __h42 = mk_c_cond(
                cp.arena_mut(),
                b8,
                __h40,
                vv,
                __h41,
            );
        let new_bytes = mk_lam(
            cp.arena_mut(),
            4,
            nat,
            __h42,
        );
        let ml = mk_mem_len(cp.arena_mut(), vm);
        let mp = mk_mem_max_pages(cp.arena_mut(), vm);
        let st_rhs = mk_linmem(cp.arena_mut(), new_bytes, ml, mp);

        let lu_s = {
            let m0 = cp.arena_mut().mk_fvar(0, mty);
            let a0 = cp.arena_mut().mk_fvar(1, nat);
            let __h43 = mk_mem_bytes(cp.arena_mut(), m0);
            let __h44 = mk_mem_load_u8(cp.arena_mut(), m0, a0);
            let __h45 = cp.arena_mut().mk_app(__h43, a0);
            cp.arena_mut().mk_eq_typed(
                b8,
                __h44,
                __h45,
            )
        };
        let s_lu = cp.use_lemma(mem_load_u8_unfold, lu_s, vec![], vec![(0, mty, st), (1, nat, vb)])?;
        let __h46 = cp.arena_mut().mk_eq_typed(mty, st, st_rhs);
        let s_su = cp.ref_thm(
            mem_store_u8_unfold,
            __h46,
        );
        let bytes_c = cp.arena_mut().mk_const0(C_MEM_BYTES);
        let __h47 = cp.app_eq(bytes_c, s_su)?;
        let __h48 = cp.refl(vb)?;
        let s_b1 = cp.mk_comb(__h47, __h48)?;
        let proj0_s = build_proj_mk_schema(cp.arena_mut(), 0);
        let s_p0 = cp.use_lemma(
            rec.proj_mk[0],
            proj0_s,
            vec![],
            vec![(0, bytes_ty, new_bytes), (1, nat, ml), (2, nat, mp)],
        )?;
        let __h49 = cp.refl(vb)?;
        let s_b2 = cp.mk_comb(s_p0, __h49)?;
        let s_beta = cp.beta(new_bytes, vb)?;
        let __h50 = mk_mem_bytes(cp.arena_mut(), vm);
        let old_b = cp.arena_mut().mk_app(__h50, vb);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![b8]);
        let __h51 = cp.refl(vv)?;
        let __h52 = cp.refl(old_b)?;
        let s_c1 = cp.app_many_eq(cond_c, &[ba_eq_f, __h51, __h52])?;
        let s_c2 = cp.cond_false(&l, b8, vv, old_b)?;
        let s_lu_m = cp.use_lemma(mem_load_u8_unfold, lu_s, vec![], vec![(0, mty, vm), (1, nat, vb)])?;
        let __h53 = cp.sym(s_lu_m)?;
        let eq = cp.trans_chain(&[s_lu, s_b1, s_b2, s_beta, s_c1, s_c2, __h53])?;
        cp.disch(&l, hyp, eq)
    })?;

    // `mem_store_u8_preserves_len` & `mem_store_u8_preserves_max_pages`
    let prove_store_u8_meta = |core: &mut Core, idx: usize, proj_c_id: u32| -> Result<Hash, CombError> {
        admit_factored_thm(core, register_linmem_sigs, |cp| {
            let mty = ty_linmem(cp.arena_mut());
            let nat = ty_nat(cp.arena_mut());
            let b8 = ty_bv8(cp.arena_mut());
            let bytes_ty = cp.arena_mut().ty_fun(nat, b8);
            let vm = cp.arena_mut().mk_fvar(0, mty);
            let va = cp.arena_mut().mk_fvar(1, nat);
            let vv = cp.arena_mut().mk_fvar(2, b8);
            let vi = cp.arena_mut().mk_fvar(3, nat);
            let st = mk_mem_store_u8(cp.arena_mut(), vm, va, vv);
            let __h54 = mk_mem_bytes(cp.arena_mut(), vm);
            let __h55 = cp.arena_mut().mk_eq_typed(nat, vi, va);
            let __h56 = cp.arena_mut().mk_app(__h54, vi);
            let __h57 = mk_c_cond(
                    cp.arena_mut(),
                    b8,
                    __h55,
                    vv,
                    __h56,
                );
            let new_bytes = mk_lam(
                cp.arena_mut(),
                3,
                nat,
                __h57,
            );
            let ml = mk_mem_len(cp.arena_mut(), vm);
            let mp = mk_mem_max_pages(cp.arena_mut(), vm);
            let st_rhs = mk_linmem(cp.arena_mut(), new_bytes, ml, mp);
            let __h58 = cp.arena_mut().mk_eq_typed(mty, st, st_rhs);
            let s_su = cp.ref_thm(
                mem_store_u8_unfold,
                __h58,
            );
            let pc = cp.arena_mut().mk_const0(proj_c_id);
            let s1 = cp.app_eq(pc, s_su)?;
            let ps = build_proj_mk_schema(cp.arena_mut(), idx);
            let s2 = cp.use_lemma(
                rec.proj_mk[idx],
                ps,
                vec![],
                vec![(0, bytes_ty, new_bytes), (1, nat, ml), (2, nat, mp)],
            )?;
            cp.trans(s1, s2)
        })
    };
    let mem_store_u8_preserves_len = prove_store_u8_meta(core, 1, C_MEM_LEN)?;
    let mem_store_u8_preserves_max_pages = prove_store_u8_meta(core, 2, C_MEM_MAX_PAGES)?;

    // 6. 4-byte LE Block Theorems (`le4`)
    let build_u8_same_schema = |a: &mut HolArena| -> TermId {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b8 = ty_bv8(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, b8);
        let __h59 = mk_mem_store_u8(a, vm, va, vv);
        let __h60 = mk_mem_load_u8(a, __h59, va);
        a.mk_eq_typed(b8, __h60, vv)
    };
    let build_u8_diff_schema = |a: &mut HolArena| -> TermId {
        let mty = ty_linmem(a);
        let nat = ty_nat(a);
        let b8 = ty_bv8(a);
        let vm = a.mk_fvar(0, mty);
        let va = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, b8);
        let vb = a.mk_fvar(3, nat);
        let __h61 = a.mk_eq_typed(nat, vb, va);
        let h = mk_c_not(a, __h61);
        let __h62 = mk_mem_store_u8(a, vm, va, vv);
        let __h63 = mk_mem_load_u8(a, __h62, vb);
        let __h64 = mk_mem_load_u8(a, vm, vb);
        let c = a.mk_eq_typed(
            b8,
            __h63,
            __h64,
        );
        mk_c_imp(a, h, c)
    };

    // `mem_load_store_le4_same`: `mem_load_le4 (mem_store_le4 m a t4) a = t4`
    let mem_load_store_le4_same = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let p2 = crate::logic::ty_pair(cp.arena_mut(), b8, b8);
        let p3 = crate::logic::ty_pair(cp.arena_mut(), b8, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vt = cp.arena_mut().mk_fvar(2, b4);

        let c0 = mk_fst(cp.arena_mut(), b8, p3, vt);
        let t1 = mk_snd(cp.arena_mut(), b8, p3, vt);
        let c1 = mk_fst(cp.arena_mut(), b8, p2, t1);
        let t2 = mk_snd(cp.arena_mut(), b8, p2, t1);
        let c2 = mk_fst(cp.arena_mut(), b8, b8, t2);
        let c3 = mk_snd(cp.arena_mut(), b8, b8, t2);
        let a0 = va;
        let a1 = mk_nat_suc(cp.arena_mut(), a0);
        let a2 = mk_nat_suc(cp.arena_mut(), a1);
        let a3 = mk_nat_suc(cp.arena_mut(), a2);
        let m1 = mk_mem_store_u8(cp.arena_mut(), vm, a0, c0);
        let m2 = mk_mem_store_u8(cp.arena_mut(), m1, a1, c1);
        let m3 = mk_mem_store_u8(cp.arena_mut(), m2, a2, c2);
        let m4 = mk_mem_store_u8(cp.arena_mut(), m3, a3, c3);
        let st = mk_mem_store_le4(cp.arena_mut(), vm, va, vt);

        let __h65 = cp.arena_mut().mk_eq_typed(mty, st, m4);
        let st_eq = cp.ref_thm(mem_store_le4_unfold, __h65);
        let l4_c = cp.arena_mut().mk_const0(C_MEM_LOAD_LE4);
        let __h66 = cp.refl(va)?;
        let s_l4_1 = cp.app2_eq(l4_c, st_eq, __h66)?;
        let l4_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xa1 = mk_nat_suc(cp.arena_mut(), xa);
            let xa2 = mk_nat_suc(cp.arena_mut(), xa1);
            let xa3 = mk_nat_suc(cp.arena_mut(), xa2);
            let __h67 = mk_mem_load_u8(cp.arena_mut(), xm, xa2);
            let __h68 = mk_mem_load_u8(cp.arena_mut(), xm, xa3);
            let __h69 = mk_mem_load_u8(cp.arena_mut(), xm, xa1);
            let __h70 = mk_pair(
                        cp.arena_mut(),
                        b8,
                        b8,
                        __h67,
                        __h68,
                    );
            let __h71 = mk_mem_load_u8(cp.arena_mut(), xm, xa);
            let __h72 = mk_pair(
                    cp.arena_mut(),
                    b8,
                    p2,
                    __h69,
                    __h70,
                );
            let rhs = mk_pair(
                cp.arena_mut(),
                b8,
                p3,
                __h71,
                __h72,
            );
            let __h73 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            cp.arena_mut().mk_eq_typed(b4, __h73, rhs)
        };
        let s_l4_2 = cp.use_lemma(mem_load_le4_unfold, l4_u_s, vec![], vec![(0, mty, m4), (1, nat, va)])?;

        let same_s = build_u8_same_schema(cp.arena_mut());
        let diff_s = build_u8_diff_schema(cp.arena_mut());

        // Distinctness proofs `¬(ai = aj)` for `i < j`:
        let __h74 = prove_lt_suc_pow(cp, &na, a0, 1)?;
        let neq_01 = cp.nat_lt_neq(&na, a0, a1, __h74)?;
        let __h75 = prove_lt_suc_pow(cp, &na, a0, 2)?;
        let neq_02 = cp.nat_lt_neq(&na, a0, a2, __h75)?;
        let __h76 = prove_lt_suc_pow(cp, &na, a0, 3)?;
        let neq_03 = cp.nat_lt_neq(&na, a0, a3, __h76)?;
        let __h77 = prove_lt_suc_pow(cp, &na, a1, 1)?;
        let neq_12 = cp.nat_lt_neq(&na, a1, a2, __h77)?;
        let __h78 = prove_lt_suc_pow(cp, &na, a1, 2)?;
        let neq_13 = cp.nat_lt_neq(&na, a1, a3, __h78)?;
        let __h79 = prove_lt_suc_pow(cp, &na, a2, 1)?;
        let neq_23 = cp.nat_lt_neq(&na, a2, a3, __h79)?;

        let peel = |cp: &mut CombProof<'_>, m: TermId, wa: TermId, wv: TermId, ra: TermId, neq: Step| -> Result<Step, CombError> {
            let inst = cp.use_lemma(
                mem_load_store_u8_diff,
                diff_s,
                vec![],
                vec![(0, mty, m), (1, nat, wa), (2, b8, wv), (3, nat, ra)],
            )?;
            cp.mp(&l, inst, neq)
        };
        let hit = |cp: &mut CombProof<'_>, m: TermId, wa: TermId, wv: TermId| -> Result<Step, CombError> {
            cp.use_lemma(
                mem_load_store_u8_same,
                same_s,
                vec![],
                vec![(0, mty, m), (1, nat, wa), (2, b8, wv)],
            )
        };

        let eq_b3 = hit(cp, m3, a3, c3)?;
        let __h80 = peel(cp, m3, a3, c3, a2, neq_23)?;
        let __h81 = hit(cp, m2, a2, c2)?;
        let eq_b2 = cp.trans(__h80, __h81)?;
        let __h82 = peel(cp, m3, a3, c3, a1, neq_13)?;
        let __h83 = peel(cp, m2, a2, c2, a1, neq_12)?;
        let __h84 = hit(cp, m1, a1, c1)?;
        let eq_b1 = cp.trans_chain(&[
            __h82,
            __h83,
            __h84,
        ])?;
        let __h85 = peel(cp, m3, a3, c3, a0, neq_03)?;
        let __h86 = peel(cp, m2, a2, c2, a0, neq_02)?;
        let __h87 = peel(cp, m1, a1, c1, a0, neq_01)?;
        let __h88 = hit(cp, vm, a0, c0)?;
        let eq_b0 = cp.trans_chain(&[
            __h85,
            __h86,
            __h87,
            __h88,
        ])?;

        let p_bb = cp.arena_mut().mk_const(C_PAIR, vec![b8, b8]);
        let p_bp2 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p2]);
        let p_bp3 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p3]);
        let __h89 = cp.app2_eq(p_bb, eq_b2, eq_b3)?;
        let __h90 = cp.pair_surj(&l, b8, b8, t2)?;
        let s23 = cp.trans(__h89, __h90)?;
        let __h91 = cp.app2_eq(p_bp2, eq_b1, s23)?;
        let __h92 = cp.pair_surj(&l, b8, p2, t1)?;
        let s123 = cp.trans(__h91, __h92)?;
        let __h93 = cp.app2_eq(p_bp3, eq_b0, s123)?;
        let __h94 = cp.pair_surj(&l, b8, p3, vt)?;
        let s0123 = cp.trans(__h93, __h94)?;
        cp.trans_chain(&[s_l4_1, s_l4_2, s0123])
    })?;

    // `mem_load_store_le4_disjoint_u8`:
    // `(b < a ∨ S^4 a <= b) ==> mem_load_u8 (mem_store_le4 m a t4) b = mem_load_u8 m b`
    let mem_load_store_le4_disjoint_u8 = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let p2 = crate::logic::ty_pair(cp.arena_mut(), b8, b8);
        let p3 = crate::logic::ty_pair(cp.arena_mut(), b8, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vt = cp.arena_mut().mk_fvar(2, b4);
        let vb = cp.arena_mut().mk_fvar(3, nat);

        let c0 = mk_fst(cp.arena_mut(), b8, p3, vt);
        let t1 = mk_snd(cp.arena_mut(), b8, p3, vt);
        let c1 = mk_fst(cp.arena_mut(), b8, p2, t1);
        let t2 = mk_snd(cp.arena_mut(), b8, p2, t1);
        let c2 = mk_fst(cp.arena_mut(), b8, b8, t2);
        let c3 = mk_snd(cp.arena_mut(), b8, b8, t2);
        let a0 = va;
        let a1 = mk_nat_suc(cp.arena_mut(), a0);
        let a2 = mk_nat_suc(cp.arena_mut(), a1);
        let a3 = mk_nat_suc(cp.arena_mut(), a2);
        let a4 = mk_nat_suc(cp.arena_mut(), a3);
        let m1 = mk_mem_store_u8(cp.arena_mut(), vm, a0, c0);
        let m2 = mk_mem_store_u8(cp.arena_mut(), m1, a1, c1);
        let m3 = mk_mem_store_u8(cp.arena_mut(), m2, a2, c2);
        let m4 = mk_mem_store_u8(cp.arena_mut(), m3, a3, c3);
        let st = mk_mem_store_le4(cp.arena_mut(), vm, va, vt);

        let h_left = mk_nat_lt(cp.arena_mut(), vb, va);
        let h_right = mk_nat_le(cp.arena_mut(), a4, vb);
        let hyp = mk_c_or(cp.arena_mut(), h_left, h_right);
        let a_hyp = cp.assume(hyp);

        let diff_s = build_u8_diff_schema(cp.arena_mut());
        let lu8_c = cp.arena_mut().mk_const0(C_MEM_LOAD_U8);
        let __h95 = cp.arena_mut().mk_eq_typed(mty, st, m4);
        let st_eq = cp.ref_thm(mem_store_le4_unfold, __h95);
        let __h96 = cp.refl(vb)?;
        let start_eq = cp.app2_eq(lu8_c, st_eq, __h96)?;

        let prove_from_neqs = |cp: &mut CombProof<'_>, neqs: [Step; 4]| -> Result<Step, CombError> {
            let __h97 = cp.use_lemma(mem_load_store_u8_diff, diff_s, vec![], vec![(0, mty, m3), (1, nat, a3), (2, b8, c3), (3, nat, vb)])?;
            let p3_s = cp.mp(
                &l,
                __h97,
                neqs[3],
            )?;
            let __h98 = cp.use_lemma(mem_load_store_u8_diff, diff_s, vec![], vec![(0, mty, m2), (1, nat, a2), (2, b8, c2), (3, nat, vb)])?;
            let p2_s = cp.mp(
                &l,
                __h98,
                neqs[2],
            )?;
            let __h99 = cp.use_lemma(mem_load_store_u8_diff, diff_s, vec![], vec![(0, mty, m1), (1, nat, a1), (2, b8, c1), (3, nat, vb)])?;
            let p1_s = cp.mp(
                &l,
                __h99,
                neqs[1],
            )?;
            let __h100 = cp.use_lemma(mem_load_store_u8_diff, diff_s, vec![], vec![(0, mty, vm), (1, nat, a0), (2, b8, c0), (3, nat, vb)])?;
            let p0_s = cp.mp(
                &l,
                __h100,
                neqs[0],
            )?;
            cp.trans_chain(&[start_eq, p3_s, p2_s, p1_s, p0_s])
        };

        // Branch 1: b < a ==> b < a+j ==> ¬(b = a+j)
        let br_left = {
            let a_l = cp.assume(h_left);
            let mut neqs = Vec::with_capacity(4);
            for j in 0..4u32 {
                let aj = mk_suc_pow(cp.arena_mut(), va, j);
                let le_a_aj = prove_le_suc_pow(cp, &na, va, j)?;
                let lt_b_aj = cp.nat_lt_le_trans(&na, vb, va, aj, a_l, le_a_aj)?;
                neqs.push(cp.nat_lt_neq(&na, vb, aj, lt_b_aj)?);
            }
            let eq = prove_from_neqs(cp, [neqs[0], neqs[1], neqs[2], neqs[3]])?;
            cp.disch(&l, h_left, eq)?
        };

        // Branch 2: S^4 a <= b ==> a+j < b ==> ¬(b = a+j)
        let br_right = {
            let a_r = cp.assume(h_right);
            let mut neqs = Vec::with_capacity(4);
            for j in 0..4u32 {
                let aj = mk_suc_pow(cp.arena_mut(), va, j);
                let lt_aj_b = prove_lt_from_suc_pow_le(cp, &na, va, vb, j, 4, a_r)?;
                let neq_aj_b = cp.nat_lt_neq(&na, aj, vb, lt_aj_b)?;
                neqs.push(prove_neq_sym(cp, &na, nat, aj, vb, neq_aj_b)?);
            }
            let eq = prove_from_neqs(cp, [neqs[0], neqs[1], neqs[2], neqs[3]])?;
            cp.disch(&l, h_right, eq)?
        };

        let res = cp.or_elim(&l, a_hyp, br_left, br_right)?;
        cp.disch(&l, hyp, res)
    })?;

    // `mem_load_store_le4_disjoint`:
    // `(S^4 b <= a ∨ S^4 a <= b) ==> mem_load_le4 (mem_store_le4 m a t4) b = mem_load_le4 m b`
    let mem_load_store_le4_disjoint = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let p2 = crate::logic::ty_pair(cp.arena_mut(), b8, b8);
        let p3 = crate::logic::ty_pair(cp.arena_mut(), b8, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vt = cp.arena_mut().mk_fvar(2, b4);
        let vb = cp.arena_mut().mk_fvar(3, nat);

        let a4 = mk_suc_pow(cp.arena_mut(), va, 4);
        let b4_addr = mk_suc_pow(cp.arena_mut(), vb, 4);
        let h_l = mk_nat_le(cp.arena_mut(), b4_addr, va);
        let h_r = mk_nat_le(cp.arena_mut(), a4, vb);
        let hyp = mk_c_or(cp.arena_mut(), h_l, h_r);
        let a_hyp = cp.assume(hyp);
        let st = mk_mem_store_le4(cp.arena_mut(), vm, va, vt);

        let disj_u8_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h101 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h102 = mk_nat_lt(cp.arena_mut(), xb, xa);
            let __h103 = mk_nat_le(cp.arena_mut(), __h101, xb);
            let h = mk_c_or(
                cp.arena_mut(),
                __h102,
                __h103,
            );
            let __h104 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h105 = mk_mem_load_u8(cp.arena_mut(), __h104, xb);
            let __h106 = mk_mem_load_u8(cp.arena_mut(), xm, xb);
            let c = cp.arena_mut().mk_eq_typed(
                b8,
                __h105,
                __h106,
            );
            mk_c_imp(cp.arena_mut(), h, c)
        };
        let l4_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xa1 = mk_nat_suc(cp.arena_mut(), xa);
            let xa2 = mk_nat_suc(cp.arena_mut(), xa1);
            let xa3 = mk_nat_suc(cp.arena_mut(), xa2);
            let __h107 = mk_mem_load_u8(cp.arena_mut(), xm, xa2);
            let __h108 = mk_mem_load_u8(cp.arena_mut(), xm, xa3);
            let __h109 = mk_mem_load_u8(cp.arena_mut(), xm, xa1);
            let __h110 = mk_pair(
                        cp.arena_mut(),
                        b8,
                        b8,
                        __h107,
                        __h108,
                    );
            let __h111 = mk_mem_load_u8(cp.arena_mut(), xm, xa);
            let __h112 = mk_pair(
                    cp.arena_mut(),
                    b8,
                    p2,
                    __h109,
                    __h110,
                );
            let rhs = mk_pair(
                cp.arena_mut(),
                b8,
                p3,
                __h111,
                __h112,
            );
            let __h113 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            cp.arena_mut().mk_eq_typed(b4, __h113, rhs)
        };

        let mut byte_eqs = Vec::with_capacity(4);
        for j in 0..4u32 {
            let bj = mk_suc_pow(cp.arena_mut(), vb, j);
            let br_l = {
                let al = cp.assume(h_l);
                let lt_bj_a = prove_lt_from_suc_pow_le(cp, &na, vb, va, j, 4, al)?;
                let __h114 = mk_nat_le(cp.arena_mut(), a4, bj);
                let dis = cp.or_intro_l(&l, lt_bj_a, __h114)?;
                cp.disch(&l, h_l, dis)?
            };
            let br_r = {
                let ar = cp.assume(h_r);
                let le_b_bj = prove_le_suc_pow(cp, &na, vb, j)?;
                let le_a4_bj = cp.nat_le_trans(&na, a4, vb, bj, ar, le_b_bj)?;
                let __h115 = mk_nat_lt(cp.arena_mut(), bj, va);
                let dis = cp.or_intro_r(&l, __h115, le_a4_bj)?;
                cp.disch(&l, h_r, dis)?
            };
            let disj_bj = cp.or_elim(&l, a_hyp, br_l, br_r)?;
            let inst = cp.use_lemma(
                mem_load_store_le4_disjoint_u8,
                disj_u8_s,
                vec![],
                vec![(0, mty, vm), (1, nat, va), (2, b4, vt), (3, nat, bj)],
            )?;
            byte_eqs.push(cp.mp(&l, inst, disj_bj)?);
        }

        let p_bb = cp.arena_mut().mk_const(C_PAIR, vec![b8, b8]);
        let p_bp2 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p2]);
        let p_bp3 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p3]);
        let s23 = cp.app2_eq(p_bb, byte_eqs[2], byte_eqs[3])?;
        let s123 = cp.app2_eq(p_bp2, byte_eqs[1], s23)?;
        let s0123 = cp.app2_eq(p_bp3, byte_eqs[0], s123)?;
        let u_st = cp.use_lemma(mem_load_le4_unfold, l4_u_s, vec![], vec![(0, mty, st), (1, nat, vb)])?;
        let u_m = cp.use_lemma(mem_load_le4_unfold, l4_u_s, vec![], vec![(0, mty, vm), (1, nat, vb)])?;
        let __h116 = cp.sym(u_m)?;
        let eq = cp.trans_chain(&[u_st, s0123, __h116])?;
        cp.disch(&l, hyp, eq)
    })?;

    // `mem_store_le4_preserves_len`: `mem_len (mem_store_le4 m a t4) = mem_len m`
    let mem_store_le4_preserves_len = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let p2 = crate::logic::ty_pair(cp.arena_mut(), b8, b8);
        let p3 = crate::logic::ty_pair(cp.arena_mut(), b8, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vt = cp.arena_mut().mk_fvar(2, b4);

        let c0 = mk_fst(cp.arena_mut(), b8, p3, vt);
        let t1 = mk_snd(cp.arena_mut(), b8, p3, vt);
        let c1 = mk_fst(cp.arena_mut(), b8, p2, t1);
        let t2 = mk_snd(cp.arena_mut(), b8, p2, t1);
        let c2 = mk_fst(cp.arena_mut(), b8, b8, t2);
        let c3 = mk_snd(cp.arena_mut(), b8, b8, t2);
        let a1 = mk_nat_suc(cp.arena_mut(), va);
        let a2 = mk_nat_suc(cp.arena_mut(), a1);
        let a3 = mk_nat_suc(cp.arena_mut(), a2);
        let m1 = mk_mem_store_u8(cp.arena_mut(), vm, va, c0);
        let m2 = mk_mem_store_u8(cp.arena_mut(), m1, a1, c1);
        let m3 = mk_mem_store_u8(cp.arena_mut(), m2, a2, c2);
        let m4 = mk_mem_store_u8(cp.arena_mut(), m3, a3, c3);
        let st = mk_mem_store_le4(cp.arena_mut(), vm, va, vt);

        let len_c = cp.arena_mut().mk_const0(C_MEM_LEN);
        let __h117 = cp.arena_mut().mk_eq_typed(mty, st, m4);
        let __h118 = cp.ref_thm(mem_store_le4_unfold, __h117);
        let s0 = cp.app_eq(len_c, __h118)?;
        let u8_len_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xv = cp.arena_mut().mk_fvar(2, b8);
            let __h119 = mk_mem_store_u8(cp.arena_mut(), xm, xa, xv);
            let __h120 = mk_mem_len(cp.arena_mut(), __h119);
            let __h121 = mk_mem_len(cp.arena_mut(), xm);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h120,
                __h121,
            )
        };
        let s1 = cp.use_lemma(mem_store_u8_preserves_len, u8_len_s, vec![], vec![(0, mty, m3), (1, nat, a3), (2, b8, c3)])?;
        let s2 = cp.use_lemma(mem_store_u8_preserves_len, u8_len_s, vec![], vec![(0, mty, m2), (1, nat, a2), (2, b8, c2)])?;
        let s3 = cp.use_lemma(mem_store_u8_preserves_len, u8_len_s, vec![], vec![(0, mty, m1), (1, nat, a1), (2, b8, c1)])?;
        let s4 = cp.use_lemma(mem_store_u8_preserves_len, u8_len_s, vec![], vec![(0, mty, vm), (1, nat, va), (2, b8, c0)])?;
        cp.trans_chain(&[s0, s1, s2, s3, s4])
    })?;

    // 7. `u32` Little-Endian Read-After-Write, Frame, and Length Preservation
    // `mem_load_store_u32_same`: `mem_load_u32_le (mem_store_u32_le m a v) a = v`
    let mem_load_store_u32_same = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b32 = ty_bv32(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b32);

        let st32 = mk_mem_store_u32_le(cp.arena_mut(), vm, va, vv);
        let le4_v = mk_u32_to_le4(cp.arena_mut(), vv);
        let st4 = mk_mem_store_le4(cp.arena_mut(), vm, va, le4_v);

        let l32_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let __h122 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let __h123 = mk_mem_load_u32_le(cp.arena_mut(), xm, xa);
            let __h124 = mk_le4_to_u32(cp.arena_mut(), __h122);
            cp.arena_mut().mk_eq_typed(
                b32,
                __h123,
                __h124,
            )
        };
        let s1 = cp.use_lemma(mem_load_u32_le_unfold, l32_u_s, vec![], vec![(0, mty, st32), (1, nat, va)])?;
        let __h125 = cp.arena_mut().mk_eq_typed(mty, st32, st4);
        let s_st = cp.ref_thm(
            mem_store_u32_le_unfold,
            __h125,
        );
        let le4_c = cp.arena_mut().mk_const0(C_LE4_TO_U32);
        let l4_c = cp.arena_mut().mk_const0(C_MEM_LOAD_LE4);
        let __h126 = cp.refl(va)?;
        let __h127 = cp.app2_eq(l4_c, s_st, __h126)?;
        let s2 = cp.app_eq(le4_c, __h127)?;
        let le4_same_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let __h128 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h129 = mk_mem_load_le4(cp.arena_mut(), __h128, xa);
            cp.arena_mut().mk_eq_typed(
                b4,
                __h129,
                xt,
            )
        };
        let __h130 = cp.use_lemma(mem_load_store_le4_same, le4_same_s, vec![], vec![(0, mty, vm), (1, nat, va), (2, b4, le4_v)])?;
        let s3 = cp.app_eq(
            le4_c,
            __h130,
        )?;
        let rt32_s = {
            let z = cp.arena_mut().mk_fvar(0, b32);
            let __h131 = mk_u32_to_le4(cp.arena_mut(), z);
            let __h132 = mk_le4_to_u32(cp.arena_mut(), __h131);
            cp.arena_mut().mk_eq_typed(b32, __h132, z)
        };
        let s4 = cp.use_lemma(bv.le4_to_u32_u32_to_le4, rt32_s, vec![], vec![(0, b32, vv)])?;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // `mem_load_store_u32_disjoint`:
    // `(b + 4 <= a ∨ a + 4 <= b) ==> mem_load_u32_le (mem_store_u32_le m a v) b = mem_load_u32_le m b`
    let mem_load_store_u32_disjoint = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b32 = ty_bv32(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b32);
        let vb = cp.arena_mut().mk_fvar(3, nat);

        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let __h133 = mk_nat_add(cp.arena_mut(), vb, n4);
        let h_l = mk_nat_le(cp.arena_mut(), __h133, va);
        let __h134 = mk_nat_add(cp.arena_mut(), va, n4);
        let h_r = mk_nat_le(cp.arena_mut(), __h134, vb);
        let hyp = mk_c_or(cp.arena_mut(), h_l, h_r);
        let a_hyp = cp.assume(hyp);

        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let b4_s = mk_suc_pow(cp.arena_mut(), vb, 4);
        let a4_s = mk_suc_pow(cp.arena_mut(), va, 4);
        let b4_eq = prove_add_numeral_eq_suc_pow(cp, &na, vb, 4)?;
        let a4_eq = prove_add_numeral_eq_suc_pow(cp, &na, va, 4)?;
        let br_l = {
            let al = cp.assume(h_l);
            let __h135 = cp.refl(va)?;
            let __h136 = cp.app2_eq(le_c, b4_eq, __h135)?;
            let s_le = cp.eq_mp(__h136, al)?;
            let __h137 = mk_nat_le(cp.arena_mut(), a4_s, vb);
            let d = cp.or_intro_l(&l, s_le, __h137)?;
            cp.disch(&l, h_l, d)?
        };
        let br_r = {
            let ar = cp.assume(h_r);
            let __h138 = cp.refl(vb)?;
            let __h139 = cp.app2_eq(le_c, a4_eq, __h138)?;
            let s_le = cp.eq_mp(__h139, ar)?;
            let __h140 = mk_nat_le(cp.arena_mut(), b4_s, va);
            let d = cp.or_intro_r(&l, __h140, s_le)?;
            cp.disch(&l, h_r, d)?
        };
        let disj_suc = cp.or_elim(&l, a_hyp, br_l, br_r)?;

        let st32 = mk_mem_store_u32_le(cp.arena_mut(), vm, va, vv);
        let le4_v = mk_u32_to_le4(cp.arena_mut(), vv);
        let st4 = mk_mem_store_le4(cp.arena_mut(), vm, va, le4_v);
        let l32_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let __h141 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let __h142 = mk_mem_load_u32_le(cp.arena_mut(), xm, xa);
            let __h143 = mk_le4_to_u32(cp.arena_mut(), __h141);
            cp.arena_mut().mk_eq_typed(
                b32,
                __h142,
                __h143,
            )
        };
        let le4_disj_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h144 = mk_suc_pow(cp.arena_mut(), xb, 4);
            let __h145 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h146 = mk_nat_le(cp.arena_mut(), __h144, xa);
            let __h147 = mk_nat_le(cp.arena_mut(), __h145, xb);
            let h = mk_c_or(
                cp.arena_mut(),
                __h146,
                __h147,
            );
            let __h148 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h149 = mk_mem_load_le4(cp.arena_mut(), __h148, xb);
            let __h150 = mk_mem_load_le4(cp.arena_mut(), xm, xb);
            let c = cp.arena_mut().mk_eq_typed(
                b4,
                __h149,
                __h150,
            );
            mk_c_imp(cp.arena_mut(), h, c)
        };

        let s1 = cp.use_lemma(mem_load_u32_le_unfold, l32_u_s, vec![], vec![(0, mty, st32), (1, nat, vb)])?;
        let __h151 = cp.arena_mut().mk_eq_typed(mty, st32, st4);
        let s_st = cp.ref_thm(mem_store_u32_le_unfold, __h151);
        let le4_c = cp.arena_mut().mk_const0(C_LE4_TO_U32);
        let l4_c = cp.arena_mut().mk_const0(C_MEM_LOAD_LE4);
        let __h152 = cp.refl(vb)?;
        let __h153 = cp.app2_eq(l4_c, s_st, __h152)?;
        let s2 = cp.app_eq(le4_c, __h153)?;
        let __h154 = cp.use_lemma(
                    mem_load_store_le4_disjoint,
                    le4_disj_s,
                    vec![],
                    vec![(0, mty, vm), (1, nat, va), (2, b4, le4_v), (3, nat, vb)],
                )?;
        let __h155 = cp.mp(
                &l,
                __h154,
                disj_suc,
            )?;
        let s3 = cp.app_eq(
            le4_c,
            __h155,
        )?;
        let __h156 = cp.use_lemma(mem_load_u32_le_unfold, l32_u_s, vec![], vec![(0, mty, vm), (1, nat, vb)])?;
        let s4 = cp.sym(__h156)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4])?;
        cp.disch(&l, hyp, eq)
    })?;

    let mem_store_u32_preserves_len = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b32 = ty_bv32(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b32);
        let st32 = mk_mem_store_u32_le(cp.arena_mut(), vm, va, vv);
        let le4_v = mk_u32_to_le4(cp.arena_mut(), vv);
        let st4 = mk_mem_store_le4(cp.arena_mut(), vm, va, le4_v);
        let len_c = cp.arena_mut().mk_const0(C_MEM_LEN);
        let __h157 = cp.arena_mut().mk_eq_typed(mty, st32, st4);
        let __h158 = cp.ref_thm(mem_store_u32_le_unfold, __h157);
        let s1 = cp.app_eq(len_c, __h158)?;
        let le4_len_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let __h159 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h160 = mk_mem_len(cp.arena_mut(), __h159);
            let __h161 = mk_mem_len(cp.arena_mut(), xm);
            cp.arena_mut().mk_eq_typed(
                nat,
                __h160,
                __h161,
            )
        };
        let s2 = cp.use_lemma(mem_store_le4_preserves_len, le4_len_s, vec![], vec![(0, mty, vm), (1, nat, va), (2, b4, le4_v)])?;
        cp.trans(s1, s2)
    })?;

    // 8. `u64` Little-Endian Read-After-Write, Frame, and Length Preservation
    let mem_load_store_u64_same = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b8_ty = ty_byte8(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b64);

        let le8_v = mk_u64_to_le8(cp.arena_mut(), vv);
        let lo4 = mk_fst(cp.arena_mut(), b4, b4, le8_v);
        let hi4 = mk_snd(cp.arena_mut(), b4, b4, le8_v);
        let va4 = mk_suc_pow(cp.arena_mut(), va, 4);
        let m1 = mk_mem_store_le4(cp.arena_mut(), vm, va, lo4);
        let m2 = mk_mem_store_le4(cp.arena_mut(), m1, va4, hi4);
        let st64 = mk_mem_store_u64_le(cp.arena_mut(), vm, va, vv);

        let l64_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xa4 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h162 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let __h163 = mk_mem_load_le4(cp.arena_mut(), xm, xa4);
            let pr = mk_pair(cp.arena_mut(), b4, b4, __h162, __h163);
            let __h164 = mk_mem_load_u64_le(cp.arena_mut(), xm, xa);
            let __h165 = mk_le8_to_u64(cp.arena_mut(), pr);
            cp.arena_mut().mk_eq_typed(b64, __h164, __h165)
        };
        let le4_same_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let __h166 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h167 = mk_mem_load_le4(cp.arena_mut(), __h166, xa);
            cp.arena_mut().mk_eq_typed(b4, __h167, xt)
        };
        let le4_disj_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h168 = mk_suc_pow(cp.arena_mut(), xb, 4);
            let __h169 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h170 = mk_nat_le(cp.arena_mut(), __h168, xa);
            let __h171 = mk_nat_le(cp.arena_mut(), __h169, xb);
            let h = mk_c_or(
                cp.arena_mut(),
                __h170,
                __h171,
            );
            let __h172 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h173 = mk_mem_load_le4(cp.arena_mut(), __h172, xb);
            let __h174 = mk_mem_load_le4(cp.arena_mut(), xm, xb);
            let c = cp.arena_mut().mk_eq_typed(
                b4,
                __h173,
                __h174,
            );
            mk_c_imp(cp.arena_mut(), h, c)
        };

        let __h175 = cp.arena_mut().mk_eq_typed(mty, st64, m2);
        let s_st = cp.ref_thm(mem_store_u64_le_unfold, __h175);
        let l64_c = cp.arena_mut().mk_const0(C_MEM_LOAD_U64_LE);
        let __h176 = cp.refl(va)?;
        let s1 = cp.app2_eq(l64_c, s_st, __h176)?;
        let s2 = cp.use_lemma(mem_load_u64_le_unfold, l64_u_s, vec![], vec![(0, mty, m2), (1, nat, va)])?;

        // Low half: `load_le4 m2 a = load_le4 m1 a = lo4` (since `S^4 a <= S^4 a`)
        let va8 = mk_suc_pow(cp.arena_mut(), va4, 4);
        let __h177 = cp.nat_le_refl(&na, va4);
        let __h178 = mk_nat_le(cp.arena_mut(), va8, va);
        let disj_lo = cp.or_intro_l(&l, __h177, __h178)?;
        let __h179 = cp.use_lemma(mem_load_store_le4_disjoint, le4_disj_s, vec![], vec![(0, mty, m1), (1, nat, va4), (2, b4, hi4), (3, nat, va)])?;
        let __h180 = cp.mp(
                &l,
                __h179,
                disj_lo,
            )?;
        let __h181 = cp.use_lemma(mem_load_store_le4_same, le4_same_s, vec![], vec![(0, mty, vm), (1, nat, va), (2, b4, lo4)])?;
        let lo_eq = cp.trans(
            __h180,
            __h181,
        )?;
        // High half: `load_le4 m2 (S^4 a) = hi4`
        let hi_eq = cp.use_lemma(mem_load_store_le4_same, le4_same_s, vec![], vec![(0, mty, m1), (1, nat, va4), (2, b4, hi4)])?;

        let p_b4 = cp.arena_mut().mk_const(C_PAIR, vec![b4, b4]);
        let __h182 = cp.app2_eq(p_b4, lo_eq, hi_eq)?;
        let __h183 = cp.pair_surj(&l, b4, b4, le8_v)?;
        let pair_eq = cp.trans(__h182, __h183)?;
        let le8_c = cp.arena_mut().mk_const0(C_LE8_TO_U64);
        let s3 = cp.app_eq(le8_c, pair_eq)?;
        let rt64_s = {
            let z = cp.arena_mut().mk_fvar(0, b64);
            let __h184 = mk_u64_to_le8(cp.arena_mut(), z);
            let __h185 = mk_le8_to_u64(cp.arena_mut(), __h184);
            cp.arena_mut().mk_eq_typed(b64, __h185, z)
        };
        let s4 = cp.use_lemma(bv.le8_to_u64_u64_to_le8, rt64_s, vec![], vec![(0, b64, vv)])?;
        let _ = b8_ty;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // `mem_load_store_u64_disjoint`:
    // `(b + 8 <= a ∨ a + 8 <= b) ==> mem_load_u64_le (mem_store_u64_le m a v) b = mem_load_u64_le m b`
    let mem_load_store_u64_disjoint = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b64);
        let vb = cp.arena_mut().mk_fvar(3, nat);

        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
        let __h186 = mk_nat_add(cp.arena_mut(), vb, n8);
        let h_l = mk_nat_le(cp.arena_mut(), __h186, va);
        let __h187 = mk_nat_add(cp.arena_mut(), va, n8);
        let h_r = mk_nat_le(cp.arena_mut(), __h187, vb);
        let hyp = mk_c_or(cp.arena_mut(), h_l, h_r);
        let a_hyp = cp.assume(hyp);

        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let va4 = mk_suc_pow(cp.arena_mut(), va, 4);
        let va8 = mk_suc_pow(cp.arena_mut(), va, 8);
        let vb4 = mk_suc_pow(cp.arena_mut(), vb, 4);
        let vb8 = mk_suc_pow(cp.arena_mut(), vb, 8);
        let b8_eq = prove_add_numeral_eq_suc_pow(cp, &na, vb, 8)?;
        let a8_eq = prove_add_numeral_eq_suc_pow(cp, &na, va, 8)?;

        let le8_v = mk_u64_to_le8(cp.arena_mut(), vv);
        let lo4 = mk_fst(cp.arena_mut(), b4, b4, le8_v);
        let hi4 = mk_snd(cp.arena_mut(), b4, b4, le8_v);
        let m1 = mk_mem_store_le4(cp.arena_mut(), vm, va, lo4);
        let m2 = mk_mem_store_le4(cp.arena_mut(), m1, va4, hi4);
        let st64 = mk_mem_store_u64_le(cp.arena_mut(), vm, va, vv);

        let le4_disj_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h188 = mk_suc_pow(cp.arena_mut(), xb, 4);
            let __h189 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h190 = mk_nat_le(cp.arena_mut(), __h188, xa);
            let __h191 = mk_nat_le(cp.arena_mut(), __h189, xb);
            let h = mk_c_or(
                cp.arena_mut(),
                __h190,
                __h191,
            );
            let __h192 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h193 = mk_mem_load_le4(cp.arena_mut(), __h192, xb);
            let __h194 = mk_mem_load_le4(cp.arena_mut(), xm, xb);
            let c = cp.arena_mut().mk_eq_typed(
                b4,
                __h193,
                __h194,
            );
            mk_c_imp(cp.arena_mut(), h, c)
        };

        // Helper: derive `(S^4 read_addr <= write_addr ∨ S^4 write_addr <= read_addr)` from `a_hyp`
        // for any pair `(write_addr ∈ {a, a+4}, read_addr ∈ {b, b+4})`.
        let prove_pair_disj = |cp: &mut CombProof<'_>, w_off: u32, r_off: u32| -> Result<Step, CombError> {
            let w_addr = mk_suc_pow(cp.arena_mut(), va, w_off);
            let r_addr = mk_suc_pow(cp.arena_mut(), vb, r_off);
            let r_p4 = mk_suc_pow(cp.arena_mut(), r_addr, 4);
            let w_p4 = mk_suc_pow(cp.arena_mut(), w_addr, 4);
            // Left branch: b+8 <= a  ==>  r_addr+4 <= b+8 <= a <= w_addr
            let br_l = {
                let al = cp.assume(h_l);
                let __h195 = cp.refl(va)?;
                let __h196 = cp.app2_eq(le_c, b8_eq, __h195)?;
                let b8_le_a = cp.eq_mp(__h196, al)?;
                let rp4_le_b8 = prove_le_suc_pow(cp, &na, r_p4, 8 - (r_off + 4))?;
                let a_le_w = prove_le_suc_pow(cp, &na, va, w_off)?;
                let rp4_le_a = cp.nat_le_trans(&na, r_p4, vb8, va, rp4_le_b8, b8_le_a)?;
                let rp4_le_w = cp.nat_le_trans(&na, r_p4, va, w_addr, rp4_le_a, a_le_w)?;
                let __h197 = mk_nat_le(cp.arena_mut(), w_p4, r_addr);
                let d = cp.or_intro_l(&l, rp4_le_w, __h197)?;
                cp.disch(&l, h_l, d)?
            };
            // Right branch: a+8 <= b  ==>  w_addr+4 <= a+8 <= b <= r_addr
            let br_r = {
                let ar = cp.assume(h_r);
                let __h198 = cp.refl(vb)?;
                let __h199 = cp.app2_eq(le_c, a8_eq, __h198)?;
                let a8_le_b = cp.eq_mp(__h199, ar)?;
                let wp4_le_a8 = prove_le_suc_pow(cp, &na, w_p4, 8 - (w_off + 4))?;
                let b_le_r = prove_le_suc_pow(cp, &na, vb, r_off)?;
                let wp4_le_b = cp.nat_le_trans(&na, w_p4, va8, vb, wp4_le_a8, a8_le_b)?;
                let wp4_le_r = cp.nat_le_trans(&na, w_p4, vb, r_addr, wp4_le_b, b_le_r)?;
                let __h200 = mk_nat_le(cp.arena_mut(), r_p4, w_addr);
                let d = cp.or_intro_r(&l, __h200, wp4_le_r)?;
                cp.disch(&l, h_r, d)?
            };
            cp.or_elim(&l, a_hyp, br_l, br_r)
        };

        let d_hi_lo = prove_pair_disj(cp, 4, 0)?;
        let d_lo_lo = prove_pair_disj(cp, 0, 0)?;
        let d_hi_hi = prove_pair_disj(cp, 4, 4)?;
        let d_lo_hi = prove_pair_disj(cp, 0, 4)?;

        let __h201 = cp.use_lemma(mem_load_store_le4_disjoint, le4_disj_s, vec![], vec![(0, mty, m1), (1, nat, va4), (2, b4, hi4), (3, nat, vb)])?;
        let __h202 = cp.use_lemma(mem_load_store_le4_disjoint, le4_disj_s, vec![], vec![(0, mty, vm), (1, nat, va), (2, b4, lo4), (3, nat, vb)])?;
        let __h203 = cp.mp(&l, __h201, d_hi_lo)?;
        let __h204 = cp.mp(&l, __h202, d_lo_lo)?;
        let lo_eq = cp.trans(
            __h203,
            __h204,
        )?;
        let __h205 = cp.use_lemma(mem_load_store_le4_disjoint, le4_disj_s, vec![], vec![(0, mty, m1), (1, nat, va4), (2, b4, hi4), (3, nat, vb4)])?;
        let __h206 = cp.use_lemma(mem_load_store_le4_disjoint, le4_disj_s, vec![], vec![(0, mty, vm), (1, nat, va), (2, b4, lo4), (3, nat, vb4)])?;
        let __h207 = cp.mp(&l, __h205, d_hi_hi)?;
        let __h208 = cp.mp(&l, __h206, d_lo_hi)?;
        let hi_eq = cp.trans(
            __h207,
            __h208,
        )?;

        let l64_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xa4 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h209 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let __h210 = mk_mem_load_le4(cp.arena_mut(), xm, xa4);
            let pr = mk_pair(cp.arena_mut(), b4, b4, __h209, __h210);
            let __h211 = mk_mem_load_u64_le(cp.arena_mut(), xm, xa);
            let __h212 = mk_le8_to_u64(cp.arena_mut(), pr);
            cp.arena_mut().mk_eq_typed(b64, __h211, __h212)
        };
        let __h213 = cp.arena_mut().mk_eq_typed(mty, st64, m2);
        let s_st = cp.ref_thm(mem_store_u64_le_unfold, __h213);
        let l64_c = cp.arena_mut().mk_const0(C_MEM_LOAD_U64_LE);
        let __h214 = cp.refl(vb)?;
        let s1 = cp.app2_eq(l64_c, s_st, __h214)?;
        let s2 = cp.use_lemma(mem_load_u64_le_unfold, l64_u_s, vec![], vec![(0, mty, m2), (1, nat, vb)])?;
        let p_b4 = cp.arena_mut().mk_const(C_PAIR, vec![b4, b4]);
        let le8_c = cp.arena_mut().mk_const0(C_LE8_TO_U64);
        let __h215 = cp.app2_eq(p_b4, lo_eq, hi_eq)?;
        let s3 = cp.app_eq(le8_c, __h215)?;
        let __h216 = cp.use_lemma(mem_load_u64_le_unfold, l64_u_s, vec![], vec![(0, mty, vm), (1, nat, vb)])?;
        let s4 = cp.sym(__h216)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4])?;
        cp.disch(&l, hyp, eq)
    })?;

    let mem_store_u64_preserves_len = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, b64);
        let le8_v = mk_u64_to_le8(cp.arena_mut(), vv);
        let lo4 = mk_fst(cp.arena_mut(), b4, b4, le8_v);
        let hi4 = mk_snd(cp.arena_mut(), b4, b4, le8_v);
        let va4 = mk_suc_pow(cp.arena_mut(), va, 4);
        let m1 = mk_mem_store_le4(cp.arena_mut(), vm, va, lo4);
        let m2 = mk_mem_store_le4(cp.arena_mut(), m1, va4, hi4);
        let st64 = mk_mem_store_u64_le(cp.arena_mut(), vm, va, vv);
        let len_c = cp.arena_mut().mk_const0(C_MEM_LEN);
        let __h217 = cp.arena_mut().mk_eq_typed(mty, st64, m2);
        let __h218 = cp.ref_thm(mem_store_u64_le_unfold, __h217);
        let s1 = cp.app_eq(len_c, __h218)?;
        let le4_len_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xt = cp.arena_mut().mk_fvar(2, b4);
            let __h219 = mk_mem_store_le4(cp.arena_mut(), xm, xa, xt);
            let __h220 = mk_mem_len(cp.arena_mut(), __h219);
            let __h221 = mk_mem_len(cp.arena_mut(), xm);
            cp.arena_mut().mk_eq_typed(nat, __h220, __h221)
        };
        let s2 = cp.use_lemma(mem_store_le4_preserves_len, le4_len_s, vec![], vec![(0, mty, m1), (1, nat, va4), (2, b4, hi4)])?;
        let s3 = cp.use_lemma(mem_store_le4_preserves_len, le4_len_s, vec![], vec![(0, mty, vm), (1, nat, va), (2, b4, lo4)])?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // 9. Bounded Page Growth Theorems (`mem_grow_bounded`)
    // `mem_grow_preserves_u8_in_bounds`:
    // `i < mem_len m ==> mem_load_u8 (mem_grow_bounded m d) i = mem_load_u8 m i`
    let mem_grow_preserves_u8_in_bounds = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let bytes_ty = cp.arena_mut().ty_fun(nat, b8);
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let vd = cp.arena_mut().mk_fvar(1, nat);
        let vi = cp.arena_mut().mk_fvar(2, nat);
        let vj = cp.arena_mut().mk_fvar(3, nat);

        let ps = mk_page_size(cp.arena_mut());
        let cur_len = mk_mem_len(cp.arena_mut(), vm);
        let max_p = mk_mem_max_pages(cp.arena_mut(), vm);
        let __h222 = mk_nat_mul(cp.arena_mut(), vd, ps);
        let new_len = mk_nat_add(cp.arena_mut(), cur_len, __h222);
        let cap = mk_nat_mul(cp.arena_mut(), max_p, ps);
        let ok = mk_nat_le(cp.arena_mut(), new_len, cap);
        let __h223 = mk_mem_bytes(cp.arena_mut(), vm);
        let old_j = cp.arena_mut().mk_app(__h223, vj);
        let __h224 = mk_nat_lt(cp.arena_mut(), vj, cur_len);
        let __h225 = mk_bv8_zero(cp.arena_mut());
        let __h226 = mk_c_cond(cp.arena_mut(), b8, __h224, old_j, __h225);
        let new_bytes = mk_lam(
            cp.arena_mut(),
            3,
            nat,
            __h226,
        );
        let grown = mk_linmem(cp.arena_mut(), new_bytes, new_len, max_p);
        let grow_tm = mk_mem_grow_bounded(cp.arena_mut(), vm, vd);
        let grow_rhs = mk_c_cond(cp.arena_mut(), mty, ok, grown, vm);

        let hyp = mk_nat_lt(cp.arena_mut(), vi, cur_len);
        let a_hyp = cp.assume(hyp);

        let lu_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let __h227 = mk_mem_bytes(cp.arena_mut(), xm);
            let __h228 = mk_mem_load_u8(cp.arena_mut(), xm, xa);
            let __h229 = cp.arena_mut().mk_app(__h227, xa);
            cp.arena_mut().mk_eq_typed(b8, __h228, __h229)
        };
        let __h230 = cp.arena_mut().mk_eq_typed(mty, grow_tm, grow_rhs);
        let grow_u = cp.ref_thm(mem_grow_bounded_unfold, __h230);
        let lu8_c = cp.arena_mut().mk_const0(C_MEM_LOAD_U8);
        let cond_m = cp.arena_mut().mk_const(C_COND, vec![mty]);
        let cond_b8 = cp.arena_mut().mk_const(C_COND, vec![b8]);
        let ct = holw_sdk::mk_c_true(cp.arena_mut());
        let cf = crate::logic::mk_c_false(cp.arena_mut());
        let ok_t = cp.arena_mut().mk_eq_typed(b, ok, ct);
        let ok_f = cp.arena_mut().mk_eq_typed(b, ok, cf);
        let cases = cp.bool_cases(&l, ok);

        let br_t = {
            let a_t = cp.assume(ok_t);
            let __h231 = cp.refl(grown)?;
            let __h232 = cp.refl(vm)?;
            let __h233 = cp.app_many_eq(cond_m, &[a_t, __h231, __h232])?;
            let __h234 = cp.cond_true(&l, mty, grown, vm)?;
            let grow_eq_grown = cp.trans_chain(&[
                grow_u,
                __h233,
                __h234,
            ])?;
            let __h235 = cp.refl(vi)?;
            let s1 = cp.app2_eq(lu8_c, grow_eq_grown, __h235)?;
            let s2 = cp.use_lemma(mem_load_u8_unfold, lu_s, vec![], vec![(0, mty, grown), (1, nat, vi)])?;
            let p0_s = build_proj_mk_schema(cp.arena_mut(), 0);
            let __h236 = cp.use_lemma(rec.proj_mk[0], p0_s, vec![], vec![(0, bytes_ty, new_bytes), (1, nat, new_len), (2, nat, max_p)])?;
            let __h237 = cp.refl(vi)?;
            let s3 = cp.mk_comb(
                __h236,
                __h237,
            )?;
            let s4 = cp.beta(new_bytes, vi)?;
            let hyp_t = cp.eq_to_true(&l, a_hyp);
            let __h238 = mk_mem_bytes(cp.arena_mut(), vm);
            let old_i = cp.arena_mut().mk_app(__h238, vi);
            let z8 = mk_bv8_zero(cp.arena_mut());
            let __h239 = cp.refl(old_i)?;
            let __h240 = cp.refl(z8)?;
            let s5 = cp.app_many_eq(cond_b8, &[hyp_t, __h239, __h240])?;
            let s6 = cp.cond_true(&l, b8, old_i, z8)?;
            let __h241 = cp.use_lemma(mem_load_u8_unfold, lu_s, vec![], vec![(0, mty, vm), (1, nat, vi)])?;
            let s7 = cp.sym(__h241)?;
            let eq = cp.trans_chain(&[s1, s2, s3, s4, s5, s6, s7])?;
            cp.disch(&l, ok_t, eq)?
        };
        let br_f = {
            let a_f = cp.assume(ok_f);
            let __h242 = cp.refl(grown)?;
            let __h243 = cp.refl(vm)?;
            let __h244 = cp.app_many_eq(cond_m, &[a_f, __h242, __h243])?;
            let __h245 = cp.cond_false(&l, mty, grown, vm)?;
            let grow_eq_m = cp.trans_chain(&[
                grow_u,
                __h244,
                __h245,
            ])?;
            let __h246 = cp.refl(vi)?;
            let eq = cp.app2_eq(lu8_c, grow_eq_m, __h246)?;
            cp.disch(&l, ok_f, eq)?
        };
        let res = cp.or_elim(&l, cases, br_t, br_f)?;
        cp.disch(&l, hyp, res)
    })?;

    // `mem_grow_zero_init`:
    // `(mem_len m + d * PAGE_SIZE <= mem_max_pages m * PAGE_SIZE) ==> (mem_len m <= i) ==> mem_load_u8 (mem_grow_bounded m d) i = BV8_ZERO`
    let mem_grow_zero_init = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let bytes_ty = cp.arena_mut().ty_fun(nat, b8);
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let vd = cp.arena_mut().mk_fvar(1, nat);
        let vi = cp.arena_mut().mk_fvar(2, nat);
        let vj = cp.arena_mut().mk_fvar(3, nat);

        let ps = mk_page_size(cp.arena_mut());
        let cur_len = mk_mem_len(cp.arena_mut(), vm);
        let max_p = mk_mem_max_pages(cp.arena_mut(), vm);
        let __h247 = mk_nat_mul(cp.arena_mut(), vd, ps);
        let new_len = mk_nat_add(cp.arena_mut(), cur_len, __h247);
        let cap = mk_nat_mul(cp.arena_mut(), max_p, ps);
        let ok = mk_nat_le(cp.arena_mut(), new_len, cap);
        let h_ge = mk_nat_le(cp.arena_mut(), cur_len, vi);
        let a_ok = cp.assume(ok);
        let a_ge = cp.assume(h_ge);

        let __h248 = mk_mem_bytes(cp.arena_mut(), vm);
        let old_j = cp.arena_mut().mk_app(__h248, vj);
        let __h249 = mk_nat_lt(cp.arena_mut(), vj, cur_len);
        let __h250 = mk_bv8_zero(cp.arena_mut());
        let __h251 = mk_c_cond(cp.arena_mut(), b8, __h249, old_j, __h250);
        let new_bytes = mk_lam(
            cp.arena_mut(),
            3,
            nat,
            __h251,
        );
        let grown = mk_linmem(cp.arena_mut(), new_bytes, new_len, max_p);
        let grow_tm = mk_mem_grow_bounded(cp.arena_mut(), vm, vd);
        let grow_rhs = mk_c_cond(cp.arena_mut(), mty, ok, grown, vm);

        let lu_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let __h252 = mk_mem_bytes(cp.arena_mut(), xm);
            let __h253 = mk_mem_load_u8(cp.arena_mut(), xm, xa);
            let __h254 = cp.arena_mut().mk_app(__h252, xa);
            cp.arena_mut().mk_eq_typed(b8, __h253, __h254)
        };
        let cond_m = cp.arena_mut().mk_const(C_COND, vec![mty]);
        let cond_b8 = cp.arena_mut().mk_const(C_COND, vec![b8]);
        let lu8_c = cp.arena_mut().mk_const0(C_MEM_LOAD_U8);
        let __h255 = cp.arena_mut().mk_eq_typed(mty, grow_tm, grow_rhs);
        let grow_u = cp.ref_thm(mem_grow_bounded_unfold, __h255);
        let __h256 = cp.eq_to_true(&l, a_ok);
        let __h257 = cp.refl(grown)?;
        let __h258 = cp.refl(vm)?;
        let __h259 = cp.app_many_eq(cond_m, &[__h256, __h257, __h258])?;
        let __h260 = cp.cond_true(&l, mty, grown, vm)?;
        let grow_eq_grown = cp.trans_chain(&[
            grow_u,
            __h259,
            __h260,
        ])?;
        let __h261 = cp.refl(vi)?;
        let s1 = cp.app2_eq(lu8_c, grow_eq_grown, __h261)?;
        let s2 = cp.use_lemma(mem_load_u8_unfold, lu_s, vec![], vec![(0, mty, grown), (1, nat, vi)])?;
        let p0_s = build_proj_mk_schema(cp.arena_mut(), 0);
        let __h262 = cp.use_lemma(rec.proj_mk[0], p0_s, vec![], vec![(0, bytes_ty, new_bytes), (1, nat, new_len), (2, nat, max_p)])?;
        let __h263 = cp.refl(vi)?;
        let s3 = cp.mk_comb(
            __h262,
            __h263,
        )?;
        let s4 = cp.beta(new_bytes, vi)?;

        // Derive `¬(i < cur_len)` from `cur_len <= i`
        let lt_tm = mk_nat_lt(cp.arena_mut(), vi, cur_len);
        let a_lt = cp.assume(lt_tm);
        let lt_ii = cp.nat_lt_le_trans(&na, vi, cur_len, vi, a_lt, a_ge)?;
        let __h264 = cp.nat_lt_irrefl(&na, vi);
        let f_tm = cp.not_elim(&l, __h264, lt_ii)?;
        let not_lt = cp.not_intro(&l, lt_tm, f_tm)?;
        let lt_eq_f = cp.not_to_eq_false(&l, not_lt)?;

        let __h265 = mk_mem_bytes(cp.arena_mut(), vm);
        let old_i = cp.arena_mut().mk_app(__h265, vi);
        let z8 = mk_bv8_zero(cp.arena_mut());
        let __h266 = cp.refl(old_i)?;
        let __h267 = cp.refl(z8)?;
        let s5 = cp.app_many_eq(cond_b8, &[lt_eq_f, __h266, __h267])?;
        let s6 = cp.cond_false(&l, b8, old_i, z8)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4, s5, s6])?;
        cp.disch_many(&l, &[ok, h_ge], eq)
    })?;

    // `mem_grow_preserves_le4_in_bounds`:
    // `S^4 a <= mem_len m ==> mem_load_le4 (mem_grow_bounded m d) a = mem_load_le4 m a`
    let mem_grow_preserves_le4_in_bounds = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let p2 = crate::logic::ty_pair(cp.arena_mut(), b8, b8);
        let p3 = crate::logic::ty_pair(cp.arena_mut(), b8, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let vd = cp.arena_mut().mk_fvar(1, nat);
        let va = cp.arena_mut().mk_fvar(2, nat);
        let cur_len = mk_mem_len(cp.arena_mut(), vm);
        let a4 = mk_suc_pow(cp.arena_mut(), va, 4);
        let hyp = mk_nat_le(cp.arena_mut(), a4, cur_len);
        let a_hyp = cp.assume(hyp);
        let gm = mk_mem_grow_bounded(cp.arena_mut(), vm, vd);

        let g_u8_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xd = cp.arena_mut().mk_fvar(1, nat);
            let xi = cp.arena_mut().mk_fvar(2, nat);
            let __h268 = mk_mem_len(cp.arena_mut(), xm);
            let h = mk_nat_lt(cp.arena_mut(), xi, __h268);
            let __h269 = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let __h270 = mk_mem_load_u8(cp.arena_mut(), __h269, xi);
            let __h271 = mk_mem_load_u8(cp.arena_mut(), xm, xi);
            let c = cp.arena_mut().mk_eq_typed(b8, __h270, __h271);
            mk_c_imp(cp.arena_mut(), h, c)
        };
        let mut eqs = Vec::with_capacity(4);
        for j in 0..4u32 {
            let aj = mk_suc_pow(cp.arena_mut(), va, j);
            let lt_aj = prove_lt_from_suc_pow_le(cp, &na, va, cur_len, j, 4, a_hyp)?;
            let inst = cp.use_lemma(mem_grow_preserves_u8_in_bounds, g_u8_s, vec![], vec![(0, mty, vm), (1, nat, vd), (2, nat, aj)])?;
            eqs.push(cp.mp(&l, inst, lt_aj)?);
        }
        let l4_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xa1 = mk_nat_suc(cp.arena_mut(), xa);
            let xa2 = mk_nat_suc(cp.arena_mut(), xa1);
            let xa3 = mk_nat_suc(cp.arena_mut(), xa2);
            let __h272 = mk_mem_load_u8(cp.arena_mut(), xm, xa2);
            let __h273 = mk_mem_load_u8(cp.arena_mut(), xm, xa3);
            let __h274 = mk_mem_load_u8(cp.arena_mut(), xm, xa1);
            let __h275 = mk_pair(cp.arena_mut(), b8, b8, __h272, __h273);
            let __h276 = mk_mem_load_u8(cp.arena_mut(), xm, xa);
            let __h277 = mk_pair(
                    cp.arena_mut(),
                    b8,
                    p2,
                    __h274,
                    __h275,
                );
            let rhs = mk_pair(
                cp.arena_mut(),
                b8,
                p3,
                __h276,
                __h277,
            );
            let __h278 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            cp.arena_mut().mk_eq_typed(b4, __h278, rhs)
        };
        let p_bb = cp.arena_mut().mk_const(C_PAIR, vec![b8, b8]);
        let p_bp2 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p2]);
        let p_bp3 = cp.arena_mut().mk_const(C_PAIR, vec![b8, p3]);
        let s23 = cp.app2_eq(p_bb, eqs[2], eqs[3])?;
        let s123 = cp.app2_eq(p_bp2, eqs[1], s23)?;
        let s0123 = cp.app2_eq(p_bp3, eqs[0], s123)?;
        let u_g = cp.use_lemma(mem_load_le4_unfold, l4_u_s, vec![], vec![(0, mty, gm), (1, nat, va)])?;
        let u_m = cp.use_lemma(mem_load_le4_unfold, l4_u_s, vec![], vec![(0, mty, vm), (1, nat, va)])?;
        let __h279 = cp.sym(u_m)?;
        let eq = cp.trans_chain(&[u_g, s0123, __h279])?;
        cp.disch(&l, hyp, eq)
    })?;

    // `mem_grow_preserves_u32_in_bounds`:
    // `a + 4 <= mem_len m ==> mem_load_u32_le (mem_grow_bounded m d) a = mem_load_u32_le m a`
    let mem_grow_preserves_u32_in_bounds = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b32 = ty_bv32(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let vd = cp.arena_mut().mk_fvar(1, nat);
        let va = cp.arena_mut().mk_fvar(2, nat);
        let cur_len = mk_mem_len(cp.arena_mut(), vm);
        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let __h280 = mk_nat_add(cp.arena_mut(), va, n4);
        let hyp = mk_nat_le(cp.arena_mut(), __h280, cur_len);
        let a_hyp = cp.assume(hyp);
        let gm = mk_mem_grow_bounded(cp.arena_mut(), vm, vd);

        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let __h281 = prove_add_numeral_eq_suc_pow(cp, &na, va, 4)?;
        let __h282 = cp.refl(cur_len)?;
        let __h283 = cp.app2_eq(le_c, __h281, __h282)?;
        let a4_le = cp.eq_mp(__h283, a_hyp)?;
        let g_le4_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xd = cp.arena_mut().mk_fvar(1, nat);
            let xa = cp.arena_mut().mk_fvar(2, nat);
            let __h284 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h285 = mk_mem_len(cp.arena_mut(), xm);
            let h = mk_nat_le(cp.arena_mut(), __h284, __h285);
            let __h286 = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let __h287 = mk_mem_load_le4(cp.arena_mut(), __h286, xa);
            let __h288 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let c = cp.arena_mut().mk_eq_typed(b4, __h287, __h288);
            mk_c_imp(cp.arena_mut(), h, c)
        };
        let __h289 = cp.use_lemma(mem_grow_preserves_le4_in_bounds, g_le4_s, vec![], vec![(0, mty, vm), (1, nat, vd), (2, nat, va)])?;
        let eq4 = cp.mp(&l, __h289, a4_le)?;
        let l32_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let __h290 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let __h291 = mk_mem_load_u32_le(cp.arena_mut(), xm, xa);
            let __h292 = mk_le4_to_u32(cp.arena_mut(), __h290);
            cp.arena_mut().mk_eq_typed(b32, __h291, __h292)
        };
        let le4_c = cp.arena_mut().mk_const0(C_LE4_TO_U32);
        let __h293 = cp.use_lemma(mem_load_u32_le_unfold, l32_u_s, vec![], vec![(0, mty, vm), (1, nat, va)])?;
        let __h294 = cp.use_lemma(mem_load_u32_le_unfold, l32_u_s, vec![], vec![(0, mty, gm), (1, nat, va)])?;
        let __h295 = cp.app_eq(le4_c, eq4)?;
        let __h296 = cp.sym(__h293)?;
        let eq = cp.trans_chain(&[
            __h294,
            __h295,
            __h296,
        ])?;
        cp.disch(&l, hyp, eq)
    })?;

    // `mem_grow_preserves_u64_in_bounds`:
    // `a + 8 <= mem_len m ==> mem_load_u64_le (mem_grow_bounded m d) a = mem_load_u64_le m a`
    let mem_grow_preserves_u64_in_bounds = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let vd = cp.arena_mut().mk_fvar(1, nat);
        let va = cp.arena_mut().mk_fvar(2, nat);
        let cur_len = mk_mem_len(cp.arena_mut(), vm);
        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
        let __h297 = mk_nat_add(cp.arena_mut(), va, n8);
        let hyp = mk_nat_le(cp.arena_mut(), __h297, cur_len);
        let a_hyp = cp.assume(hyp);
        let gm = mk_mem_grow_bounded(cp.arena_mut(), vm, vd);

        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let va4 = mk_suc_pow(cp.arena_mut(), va, 4);
        let va8 = mk_suc_pow(cp.arena_mut(), va, 8);
        let __h298 = prove_add_numeral_eq_suc_pow(cp, &na, va, 8)?;
        let __h299 = cp.refl(cur_len)?;
        let __h300 = cp.app2_eq(le_c, __h298, __h299)?;
        let a8_le = cp.eq_mp(__h300, a_hyp)?;
        let __h301 = prove_le_suc_pow(cp, &na, va4, 4)?;
        let a4_le = cp.nat_le_trans(&na, va4, va8, cur_len, __h301, a8_le)?;

        let g_le4_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xd = cp.arena_mut().mk_fvar(1, nat);
            let xa = cp.arena_mut().mk_fvar(2, nat);
            let __h302 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h303 = mk_mem_len(cp.arena_mut(), xm);
            let h = mk_nat_le(cp.arena_mut(), __h302, __h303);
            let __h304 = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let __h305 = mk_mem_load_le4(cp.arena_mut(), __h304, xa);
            let __h306 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let c = cp.arena_mut().mk_eq_typed(b4, __h305, __h306);
            mk_c_imp(cp.arena_mut(), h, c)
        };
        let __h307 = cp.use_lemma(mem_grow_preserves_le4_in_bounds, g_le4_s, vec![], vec![(0, mty, vm), (1, nat, vd), (2, nat, va)])?;
        let eq_lo = cp.mp(&l, __h307, a4_le)?;
        let __h308 = cp.use_lemma(mem_grow_preserves_le4_in_bounds, g_le4_s, vec![], vec![(0, mty, vm), (1, nat, vd), (2, nat, va4)])?;
        let eq_hi = cp.mp(&l, __h308, a8_le)?;

        let l64_u_s = {
            let xm = cp.arena_mut().mk_fvar(0, mty);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xa4 = mk_suc_pow(cp.arena_mut(), xa, 4);
            let __h309 = mk_mem_load_le4(cp.arena_mut(), xm, xa);
            let __h310 = mk_mem_load_le4(cp.arena_mut(), xm, xa4);
            let pr = mk_pair(cp.arena_mut(), b4, b4, __h309, __h310);
            let __h311 = mk_mem_load_u64_le(cp.arena_mut(), xm, xa);
            let __h312 = mk_le8_to_u64(cp.arena_mut(), pr);
            cp.arena_mut().mk_eq_typed(b64, __h311, __h312)
        };
        let p_b4 = cp.arena_mut().mk_const(C_PAIR, vec![b4, b4]);
        let le8_c = cp.arena_mut().mk_const0(C_LE8_TO_U64);
        let __h313 = cp.app2_eq(p_b4, eq_lo, eq_hi)?;
        let __h314 = cp.use_lemma(mem_load_u64_le_unfold, l64_u_s, vec![], vec![(0, mty, vm), (1, nat, va)])?;
        let __h315 = cp.use_lemma(mem_load_u64_le_unfold, l64_u_s, vec![], vec![(0, mty, gm), (1, nat, va)])?;
        let __h316 = cp.app_eq(le8_c, __h313)?;
        let __h317 = cp.sym(__h314)?;
        let eq = cp.trans_chain(&[
            __h315,
            __h316,
            __h317,
        ])?;
        cp.disch(&l, hyp, eq)
    })?;

    // `mem_grow_len_bounded`:
    // `mem_len m <= mem_max_pages m * PAGE_SIZE ==> mem_len (mem_grow_bounded m d) <= mem_max_pages m * PAGE_SIZE`
    let mem_grow_len_bounded = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let bytes_ty = cp.arena_mut().ty_fun(nat, b8);
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let vd = cp.arena_mut().mk_fvar(1, nat);
        let vj = cp.arena_mut().mk_fvar(2, nat);

        let ps = mk_page_size(cp.arena_mut());
        let cur_len = mk_mem_len(cp.arena_mut(), vm);
        let max_p = mk_mem_max_pages(cp.arena_mut(), vm);
        let __h318 = mk_nat_mul(cp.arena_mut(), vd, ps);
        let new_len = mk_nat_add(cp.arena_mut(), cur_len, __h318);
        let cap = mk_nat_mul(cp.arena_mut(), max_p, ps);
        let ok = mk_nat_le(cp.arena_mut(), new_len, cap);
        let hyp = mk_nat_le(cp.arena_mut(), cur_len, cap);
        let a_hyp = cp.assume(hyp);

        let __h319 = mk_mem_bytes(cp.arena_mut(), vm);
        let old_j = cp.arena_mut().mk_app(__h319, vj);
        let __h320 = mk_nat_lt(cp.arena_mut(), vj, cur_len);
        let __h321 = mk_bv8_zero(cp.arena_mut());
        let __h322 = mk_c_cond(cp.arena_mut(), b8, __h320, old_j, __h321);
        let new_bytes = mk_lam(
            cp.arena_mut(),
            2,
            nat,
            __h322,
        );
        let grown = mk_linmem(cp.arena_mut(), new_bytes, new_len, max_p);
        let grow_tm = mk_mem_grow_bounded(cp.arena_mut(), vm, vd);
        let grow_rhs = mk_c_cond(cp.arena_mut(), mty, ok, grown, vm);
        let __h323 = cp.arena_mut().mk_eq_typed(mty, grow_tm, grow_rhs);
        let grow_u = cp.ref_thm(mem_grow_bounded_unfold, __h323);

        let ct = holw_sdk::mk_c_true(cp.arena_mut());
        let cf = crate::logic::mk_c_false(cp.arena_mut());
        let ok_t = cp.arena_mut().mk_eq_typed(b, ok, ct);
        let ok_f = cp.arena_mut().mk_eq_typed(b, ok, cf);
        let cases = cp.bool_cases(&l, ok);
        let cond_m = cp.arena_mut().mk_const(C_COND, vec![mty]);
        let len_c = cp.arena_mut().mk_const0(C_MEM_LEN);
        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);

        let br_t = {
            let a_t = cp.assume(ok_t);
            let __h324 = cp.truth(&l);
            let ok_holds = cp.eq_mp_rev(a_t, __h324)?;
            let __h325 = cp.refl(grown)?;
            let __h326 = cp.refl(vm)?;
            let __h327 = cp.app_many_eq(cond_m, &[a_t, __h325, __h326])?;
            let __h328 = cp.cond_true(&l, mty, grown, vm)?;
            let g_eq = cp.trans_chain(&[
                grow_u,
                __h327,
                __h328,
            ])?;
            let p1_s = build_proj_mk_schema(cp.arena_mut(), 1);
            let __h329 = cp.app_eq(len_c, g_eq)?;
            let __h330 = cp.use_lemma(rec.proj_mk[1], p1_s, vec![], vec![(0, bytes_ty, new_bytes), (1, nat, new_len), (2, nat, max_p)])?;
            let len_eq = cp.trans(
                __h329,
                __h330,
            )?;
            let __h331 = cp.refl(cap)?;
            let __h332 = cp.app2_eq(le_c, len_eq, __h331)?;
            let res = cp.eq_mp_rev(__h332, ok_holds)?;
            cp.disch(&l, ok_t, res)?
        };
        let br_f = {
            let a_f = cp.assume(ok_f);
            let __h333 = cp.refl(grown)?;
            let __h334 = cp.refl(vm)?;
            let __h335 = cp.app_many_eq(cond_m, &[a_f, __h333, __h334])?;
            let __h336 = cp.cond_false(&l, mty, grown, vm)?;
            let g_eq = cp.trans_chain(&[
                grow_u,
                __h335,
                __h336,
            ])?;
            let len_eq = cp.app_eq(len_c, g_eq)?;
            let __h337 = cp.refl(cap)?;
            let __h338 = cp.app2_eq(le_c, len_eq, __h337)?;
            let res = cp.eq_mp_rev(__h338, a_hyp)?;
            cp.disch(&l, ok_f, res)?
        };
        let res = cp.or_elim(&l, cases, br_t, br_f)?;
        cp.disch(&l, hyp, res)
    })?;

    // `mem_grow_preserves_max_pages`: `mem_max_pages (mem_grow_bounded m d) = mem_max_pages m`
    let mem_grow_preserves_max_pages = admit_factored_thm(core, register_linmem_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let mty = ty_linmem(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let bytes_ty = cp.arena_mut().ty_fun(nat, b8);
        let vm = cp.arena_mut().mk_fvar(0, mty);
        let vd = cp.arena_mut().mk_fvar(1, nat);
        let vj = cp.arena_mut().mk_fvar(2, nat);

        let ps = mk_page_size(cp.arena_mut());
        let cur_len = mk_mem_len(cp.arena_mut(), vm);
        let max_p = mk_mem_max_pages(cp.arena_mut(), vm);
        let __h339 = mk_nat_mul(cp.arena_mut(), vd, ps);
        let new_len = mk_nat_add(cp.arena_mut(), cur_len, __h339);
        let cap = mk_nat_mul(cp.arena_mut(), max_p, ps);
        let ok = mk_nat_le(cp.arena_mut(), new_len, cap);

        let __h340 = mk_mem_bytes(cp.arena_mut(), vm);
        let old_j = cp.arena_mut().mk_app(__h340, vj);
        let __h341 = mk_nat_lt(cp.arena_mut(), vj, cur_len);
        let __h342 = mk_bv8_zero(cp.arena_mut());
        let __h343 = mk_c_cond(cp.arena_mut(), b8, __h341, old_j, __h342);
        let new_bytes = mk_lam(
            cp.arena_mut(),
            2,
            nat,
            __h343,
        );
        let grown = mk_linmem(cp.arena_mut(), new_bytes, new_len, max_p);
        let grow_tm = mk_mem_grow_bounded(cp.arena_mut(), vm, vd);
        let grow_rhs = mk_c_cond(cp.arena_mut(), mty, ok, grown, vm);
        let __h344 = cp.arena_mut().mk_eq_typed(mty, grow_tm, grow_rhs);
        let grow_u = cp.ref_thm(mem_grow_bounded_unfold, __h344);

        let ct = holw_sdk::mk_c_true(cp.arena_mut());
        let cf = crate::logic::mk_c_false(cp.arena_mut());
        let ok_t = cp.arena_mut().mk_eq_typed(b, ok, ct);
        let ok_f = cp.arena_mut().mk_eq_typed(b, ok, cf);
        let cases = cp.bool_cases(&l, ok);
        let cond_m = cp.arena_mut().mk_const(C_COND, vec![mty]);
        let mp_c = cp.arena_mut().mk_const0(C_MEM_MAX_PAGES);

        let br_t = {
            let a_t = cp.assume(ok_t);
            let __h345 = cp.refl(grown)?;
            let __h346 = cp.refl(vm)?;
            let __h347 = cp.app_many_eq(cond_m, &[a_t, __h345, __h346])?;
            let __h348 = cp.cond_true(&l, mty, grown, vm)?;
            let g_eq = cp.trans_chain(&[
                grow_u,
                __h347,
                __h348,
            ])?;
            let p2_s = build_proj_mk_schema(cp.arena_mut(), 2);
            let __h349 = cp.app_eq(mp_c, g_eq)?;
            let __h350 = cp.use_lemma(rec.proj_mk[2], p2_s, vec![], vec![(0, bytes_ty, new_bytes), (1, nat, new_len), (2, nat, max_p)])?;
            let eq = cp.trans(
                __h349,
                __h350,
            )?;
            cp.disch(&l, ok_t, eq)?
        };
        let br_f = {
            let a_f = cp.assume(ok_f);
            let __h351 = cp.refl(grown)?;
            let __h352 = cp.refl(vm)?;
            let __h353 = cp.app_many_eq(cond_m, &[a_f, __h351, __h352])?;
            let __h354 = cp.cond_false(&l, mty, grown, vm)?;
            let g_eq = cp.trans_chain(&[
                grow_u,
                __h353,
                __h354,
            ])?;
            let eq = cp.app_eq(mp_c, g_eq)?;
            cp.disch(&l, ok_f, eq)?
        };
        cp.or_elim(&l, cases, br_t, br_f)
    })?;

    Ok(LinMemHashes {
        bv,
        rec,
        page_size_def,
        page_size_pos,
        mem_load_u8_def,
        mem_load_u8_unfold,
        mem_load_le4_def,
        mem_load_le4_unfold,
        mem_load_u32_le_def,
        mem_load_u32_le_unfold,
        mem_load_u64_le_def,
        mem_load_u64_le_unfold,
        mem_store_u8_def,
        mem_store_u8_unfold,
        mem_store_le4_def,
        mem_store_le4_unfold,
        mem_store_u32_le_def,
        mem_store_u32_le_unfold,
        mem_store_u64_le_def,
        mem_store_u64_le_unfold,
        mem_grow_bounded_def,
        mem_grow_bounded_unfold,
        mem_load_store_u8_same,
        mem_load_store_u8_diff,
        mem_store_u8_preserves_len,
        mem_store_u8_preserves_max_pages,
        mem_load_store_le4_same,
        mem_load_store_le4_disjoint_u8,
        mem_load_store_le4_disjoint,
        mem_store_le4_preserves_len,
        mem_load_store_u32_same,
        mem_load_store_u32_disjoint,
        mem_store_u32_preserves_len,
        mem_load_store_u64_same,
        mem_load_store_u64_disjoint,
        mem_store_u64_preserves_len,
        mem_grow_preserves_u8_in_bounds,
        mem_grow_zero_init,
        mem_grow_preserves_le4_in_bounds,
        mem_grow_preserves_u32_in_bounds,
        mem_grow_preserves_u64_in_bounds,
        mem_grow_len_bounded,
        mem_grow_preserves_max_pages,
    })
}
