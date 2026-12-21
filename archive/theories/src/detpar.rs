//! Pure `0x07` `DetParVm` bulk-parallel combinators (`par_map`, `par_reduce`,
//! `par_scan`, `par_scatter_reduce`) and parametric lowering equivalence proofs
//! (`archive/theories/src/detpar.rs`, ID block `0x3015_xxxx`).
//!
//! Proves (strictly `used_axioms <= 0x07`, zero shared-memory race axioms):
//! 1. SIMD strip-mining + scalar tail equivalence for all lane widths `W >= 1`.
//! 2. Disjoint CPU slice partitioning + associative partial-reduce merge for all
//!    core counts `C >= 1`.
//! 3. GPU grid-stride bijection `(tid, iter) <-> tid + iter * T` and map/reduce
//!    equivalence for all `T >= 1`.
//! 4. Sequential loop equivalence for `par_map`, `par_reduce`, `par_scan`, and
//!    deterministic `par_scatter_reduce`.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::bv::{admit_bv_theory, BvTheoryHashes};
use crate::godel_switch::{
    mk_nat_add, mk_nat_div, mk_nat_le, mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_rec, mk_nat_sub,
    mk_none, mk_opt_case, mk_some, ty_option, NatArithHashes, C_NAT_ADD, C_NAT_LE, C_NAT_LT,
    C_NAT_MUL, C_OPT_CASE, C_SOME,
};
use crate::logic::{
    mk_app2, mk_app_many, mk_c_cond, mk_c_exists, mk_c_false, mk_c_forall, mk_c_not, mk_fst,
    mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, Step, TheoryArena, C_COND, C_FST, C_PAIR, C_SND,
};
use crate::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat, C_NAT_SUC};
use crate::proof_combinators::{
    admit_def_const_safe, admit_factored_thm, admit_unfold_safe, ty_fun_many, CombError, CombProof,
};

// ============================================================================
// Dedicated Constant ID Block (`0x3015_0000..=0x3015_FFFF`)
// ============================================================================

pub const C_IS_MONOID: u32 = 0x3015_0001;
pub const C_IS_COMM_MONOID: u32 = 0x3015_0002;
pub const C_RANGE_REDUCE: u32 = 0x3015_0003;
pub const C_PAR_MAP: u32 = 0x3015_0004;
pub const C_PAR_REDUCE: u32 = 0x3015_0005;
pub const C_PAR_SCAN: u32 = 0x3015_0006;
pub const C_PAR_SCATTER_REDUCE: u32 = 0x3015_0007;

// SIMD strip-mining + scalar tail
pub const C_SIMD_MAP: u32 = 0x3015_0010;
pub const C_SIMD_REDUCE: u32 = 0x3015_0011;

// Disjoint CPU slice partitioning
pub const C_CPU_SLICE_BOUND: u32 = 0x3015_0020;
pub const C_CPU_SLICE_LEN: u32 = 0x3015_0021;
pub const C_CPU_SLICES_REDUCE: u32 = 0x3015_0022;

// GPU grid-stride bijection & lowering
pub const C_GRID_TO_IDX: u32 = 0x3015_0030;
pub const C_IDX_TO_TID: u32 = 0x3015_0031;
pub const C_IDX_TO_ITER: u32 = 0x3015_0032;
pub const C_GPU_GRID_STRIDE_MAP: u32 = 0x3015_0033;
pub const C_GPU_THREAD_REDUCE: u32 = 0x3015_0034;
pub const C_GPU_GRID_STRIDE_REDUCE: u32 = 0x3015_0035;

// Sequential reference loops
pub const C_SEQ_MAP_LOOP: u32 = 0x3015_0040;
pub const C_SEQ_REDUCE_LOOP: u32 = 0x3015_0041;
pub const C_SEQ_SCAN_STATE: u32 = 0x3015_0042;
pub const C_SEQ_SCAN_LOOP: u32 = 0x3015_0043;
pub const C_SEQ_SCATTER_LOOP: u32 = 0x3015_0044;

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DetParHashes {
    pub bv: BvTheoryHashes,

    // Definitions & unfolds
    pub is_monoid_def: Hash,
    pub is_monoid_unfold: Hash,
    pub is_comm_monoid_def: Hash,
    pub is_comm_monoid_unfold: Hash,
    pub range_reduce_def: Hash,
    pub range_reduce_unfold: Hash,
    pub par_map_def: Hash,
    pub par_map_unfold: Hash,
    pub par_reduce_def: Hash,
    pub par_reduce_unfold: Hash,
    pub par_scan_def: Hash,
    pub par_scan_unfold: Hash,
    pub par_scatter_reduce_def: Hash,
    pub par_scatter_reduce_unfold: Hash,

    pub simd_map_def: Hash,
    pub simd_map_unfold: Hash,
    pub simd_reduce_def: Hash,
    pub simd_reduce_unfold: Hash,

    pub cpu_slice_bound_def: Hash,
    pub cpu_slice_bound_unfold: Hash,
    pub cpu_slice_len_def: Hash,
    pub cpu_slice_len_unfold: Hash,
    pub cpu_slices_reduce_def: Hash,
    pub cpu_slices_reduce_unfold: Hash,

    pub grid_to_idx_def: Hash,
    pub grid_to_idx_unfold: Hash,
    pub idx_to_tid_def: Hash,
    pub idx_to_tid_unfold: Hash,
    pub idx_to_iter_def: Hash,
    pub idx_to_iter_unfold: Hash,
    pub gpu_grid_stride_map_def: Hash,
    pub gpu_grid_stride_map_unfold: Hash,
    pub gpu_thread_reduce_def: Hash,
    pub gpu_thread_reduce_unfold: Hash,
    pub gpu_grid_stride_reduce_def: Hash,
    pub gpu_grid_stride_reduce_unfold: Hash,

    pub seq_map_loop_def: Hash,
    pub seq_map_loop_unfold: Hash,
    pub seq_reduce_loop_def: Hash,
    pub seq_reduce_loop_unfold: Hash,
    pub seq_scan_state_def: Hash,
    pub seq_scan_state_unfold: Hash,
    pub seq_scan_loop_def: Hash,
    pub seq_scan_loop_unfold: Hash,
    pub seq_scatter_loop_def: Hash,
    pub seq_scatter_loop_unfold: Hash,

    // Helper Nat & Range-Reduce theorems
    pub nat_not_lt_zero: Hash,
    pub nat_lt_suc_iff_of_neq: Hash,
    pub nat_lt_suc_div_mul: Hash,
    pub nat_div_mono: Hash,

    pub range_reduce_zero: Hash,
    pub range_reduce_suc: Hash,
    pub range_reduce_congr: Hash,
    pub range_reduce_split: Hash,
    pub range_reduce_const_init: Hash,
    pub range_reduce_point_update: Hash,

    // 1. SIMD strip-mining + scalar tail equivalence (`W >= 1`)
    pub simd_partition_eq: Hash,
    pub range_reduce_strips: Hash,
    pub simd_map_equiv: Hash,
    pub simd_reduce_equiv: Hash,

    // 2. Disjoint CPU slice partitioning + associative merge (`C >= 1`)
    pub cpu_slice_bound_zero: Hash,
    pub cpu_slice_bound_full: Hash,
    pub cpu_slice_bound_mono: Hash,
    pub cpu_slices_disjoint: Hash,
    pub cpu_slices_cover: Hash,
    pub cpu_slices_reduce_equiv: Hash,

    // 3. GPU grid-stride bijection + map/reduce equivalence (`T >= 1`)
    pub grid_stride_left_inv: Hash,
    pub grid_stride_right_inv: Hash,
    pub grid_stride_tid_lt: Hash,
    pub grid_stride_inj: Hash,
    pub gpu_grid_stride_map_equiv: Hash,
    pub gpu_grid_stride_reduce_prefix: Hash,
    pub gpu_grid_stride_reduce_equiv: Hash,

    // 4. Sequential loop equivalence for all 4 combinators
    pub seq_map_loop_equiv: Hash,
    pub seq_reduce_loop_equiv: Hash,
    pub seq_scan_state_inv: Hash,
    pub seq_scan_loop_equiv: Hash,
    pub seq_scatter_reduce_equiv: Hash,
    pub par_scatter_reduce_split: Hash,
}

// ============================================================================
// Term Constructors & Signature Registration
// ============================================================================

pub fn mk_is_monoid(a: &mut HolArena, ty: TypeId, init: TermId, op: TermId) -> TermId {
    let c = a.mk_const(C_IS_MONOID, vec![ty]);
    mk_app2(a, c, init, op)
}

pub fn mk_is_comm_monoid(a: &mut HolArena, ty: TypeId, init: TermId, op: TermId) -> TermId {
    let c = a.mk_const(C_IS_COMM_MONOID, vec![ty]);
    mk_app2(a, c, init, op)
}

pub fn mk_range_reduce(
    a: &mut HolArena,
    ty: TypeId,
    start: TermId,
    len: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_RANGE_REDUCE, vec![ty]);
    mk_app_many(a, c, &[start, len, init, op, f])
}

pub fn mk_par_map(a: &mut HolArena, ty: TypeId, n: TermId, f: TermId) -> TermId {
    let c = a.mk_const(C_PAR_MAP, vec![ty]);
    mk_app2(a, c, n, f)
}

pub fn mk_par_reduce(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_PAR_REDUCE, vec![ty]);
    mk_app_many(a, c, &[n, init, op, f])
}

pub fn mk_par_scan(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_PAR_SCAN, vec![ty]);
    mk_app_many(a, c, &[n, init, op, f])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_par_scatter_reduce(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    m: TermId,
    init: TermId,
    op: TermId,
    idx: TermId,
    val: TermId,
) -> TermId {
    let c = a.mk_const(C_PAR_SCATTER_REDUCE, vec![ty]);
    mk_app_many(a, c, &[n, m, init, op, idx, val])
}

pub fn mk_simd_map(a: &mut HolArena, ty: TypeId, n: TermId, w: TermId, f: TermId) -> TermId {
    let c = a.mk_const(C_SIMD_MAP, vec![ty]);
    mk_app_many(a, c, &[n, w, f])
}

pub fn mk_simd_reduce(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    w: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_SIMD_REDUCE, vec![ty]);
    mk_app_many(a, c, &[n, w, init, op, f])
}

pub fn mk_cpu_slice_bound(a: &mut HolArena, n: TermId, cores: TermId, k: TermId) -> TermId {
    let c = a.mk_const0(C_CPU_SLICE_BOUND);
    mk_app_many(a, c, &[n, cores, k])
}

pub fn mk_cpu_slice_len(a: &mut HolArena, n: TermId, cores: TermId, k: TermId) -> TermId {
    let c = a.mk_const0(C_CPU_SLICE_LEN);
    mk_app_many(a, c, &[n, cores, k])
}

pub fn mk_cpu_slices_reduce(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    cores: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_CPU_SLICES_REDUCE, vec![ty]);
    mk_app_many(a, c, &[n, cores, init, op, f])
}

pub fn mk_grid_to_idx(a: &mut HolArena, t: TermId, tid: TermId, iter: TermId) -> TermId {
    let c = a.mk_const0(C_GRID_TO_IDX);
    mk_app_many(a, c, &[t, tid, iter])
}

pub fn mk_idx_to_tid(a: &mut HolArena, t: TermId, i: TermId) -> TermId {
    let c = a.mk_const0(C_IDX_TO_TID);
    mk_app2(a, c, t, i)
}

pub fn mk_idx_to_iter(a: &mut HolArena, t: TermId, i: TermId) -> TermId {
    let c = a.mk_const0(C_IDX_TO_ITER);
    mk_app2(a, c, t, i)
}

pub fn mk_gpu_grid_stride_map(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    t: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_GPU_GRID_STRIDE_MAP, vec![ty]);
    mk_app_many(a, c, &[n, t, f])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_gpu_thread_reduce(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    t: TermId,
    k: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
    tid: TermId,
) -> TermId {
    let c = a.mk_const(C_GPU_THREAD_REDUCE, vec![ty]);
    mk_app_many(a, c, &[n, t, k, init, op, f, tid])
}

pub fn mk_gpu_grid_stride_reduce(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    t: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_GPU_GRID_STRIDE_REDUCE, vec![ty]);
    mk_app_many(a, c, &[n, t, init, op, f])
}

pub fn mk_seq_map_loop(a: &mut HolArena, ty: TypeId, n: TermId, f: TermId) -> TermId {
    let c = a.mk_const(C_SEQ_MAP_LOOP, vec![ty]);
    mk_app2(a, c, n, f)
}

pub fn mk_seq_reduce_loop(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_SEQ_REDUCE_LOOP, vec![ty]);
    mk_app_many(a, c, &[n, init, op, f])
}

pub fn mk_seq_scan_state(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_SEQ_SCAN_STATE, vec![ty]);
    mk_app_many(a, c, &[n, init, op, f])
}

pub fn mk_seq_scan_loop(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    init: TermId,
    op: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_SEQ_SCAN_LOOP, vec![ty]);
    mk_app_many(a, c, &[n, init, op, f])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_seq_scatter_loop(
    a: &mut HolArena,
    ty: TypeId,
    n: TermId,
    m: TermId,
    init: TermId,
    op: TermId,
    idx: TermId,
    val: TermId,
) -> TermId {
    let c = a.mk_const(C_SEQ_SCATTER_LOOP, vec![ty]);
    mk_app_many(a, c, &[n, m, init, op, idx, val])
}

pub fn register_detpar_sigs(a: &mut TheoryArena) {
    crate::bv::register_bv_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let tv0 = a.ty_var(0);
    let opt0 = ty_option(a, tv0);
    let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
    let fn_ty = a.ty_fun(nat, tv0);
    let idx_ty = a.ty_fun(nat, nat);
    let buf_ty = a.ty_fun(nat, opt0);
    let scan_st_ty = ty_pair(a, tv0, buf_ty);

    let mon_ty = ty_fun_many(a, &[tv0, op_ty], b);
    let rr_ty = ty_fun_many(a, &[nat, nat, tv0, op_ty, fn_ty], tv0);
    let pmap_ty = ty_fun_many(a, &[nat, fn_ty], buf_ty);
    let pred_ty = ty_fun_many(a, &[nat, tv0, op_ty, fn_ty], tv0);
    let pscan_ty = ty_fun_many(a, &[nat, tv0, op_ty, fn_ty], buf_ty);
    let pscat_ty = ty_fun_many(a, &[nat, nat, tv0, op_ty, idx_ty, fn_ty], buf_ty);

    let simd_map_ty = ty_fun_many(a, &[nat, nat, fn_ty], buf_ty);
    let simd_red_ty = ty_fun_many(a, &[nat, nat, tv0, op_ty, fn_ty], tv0);
    let nnn_n = ty_fun_many(a, &[nat, nat, nat], nat);
    let nn_n = ty_fun_many(a, &[nat, nat], nat);
    let gpu_thr_ty = ty_fun_many(a, &[nat, nat, nat, tv0, op_ty, fn_ty, nat], tv0);
    let scan_st_fn_ty = ty_fun_many(a, &[nat, tv0, op_ty, fn_ty], scan_st_ty);

    a.consts.entry(C_IS_MONOID).or_insert(ConstSig { ty_arity: 1, ty: mon_ty });
    a.consts.entry(C_IS_COMM_MONOID).or_insert(ConstSig { ty_arity: 1, ty: mon_ty });
    a.consts.entry(C_RANGE_REDUCE).or_insert(ConstSig { ty_arity: 1, ty: rr_ty });
    a.consts.entry(C_PAR_MAP).or_insert(ConstSig { ty_arity: 1, ty: pmap_ty });
    a.consts.entry(C_PAR_REDUCE).or_insert(ConstSig { ty_arity: 1, ty: pred_ty });
    a.consts.entry(C_PAR_SCAN).or_insert(ConstSig { ty_arity: 1, ty: pscan_ty });
    a.consts.entry(C_PAR_SCATTER_REDUCE).or_insert(ConstSig { ty_arity: 1, ty: pscat_ty });

    a.consts.entry(C_SIMD_MAP).or_insert(ConstSig { ty_arity: 1, ty: simd_map_ty });
    a.consts.entry(C_SIMD_REDUCE).or_insert(ConstSig { ty_arity: 1, ty: simd_red_ty });

    a.consts.entry(C_CPU_SLICE_BOUND).or_insert(ConstSig { ty_arity: 0, ty: nnn_n });
    a.consts.entry(C_CPU_SLICE_LEN).or_insert(ConstSig { ty_arity: 0, ty: nnn_n });
    a.consts.entry(C_CPU_SLICES_REDUCE).or_insert(ConstSig { ty_arity: 1, ty: simd_red_ty });

    a.consts.entry(C_GRID_TO_IDX).or_insert(ConstSig { ty_arity: 0, ty: nnn_n });
    a.consts.entry(C_IDX_TO_TID).or_insert(ConstSig { ty_arity: 0, ty: nn_n });
    a.consts.entry(C_IDX_TO_ITER).or_insert(ConstSig { ty_arity: 0, ty: nn_n });
    a.consts.entry(C_GPU_GRID_STRIDE_MAP).or_insert(ConstSig { ty_arity: 1, ty: simd_map_ty });
    a.consts.entry(C_GPU_THREAD_REDUCE).or_insert(ConstSig { ty_arity: 1, ty: gpu_thr_ty });
    a.consts.entry(C_GPU_GRID_STRIDE_REDUCE).or_insert(ConstSig { ty_arity: 1, ty: simd_red_ty });

    a.consts.entry(C_SEQ_MAP_LOOP).or_insert(ConstSig { ty_arity: 1, ty: pmap_ty });
    a.consts.entry(C_SEQ_REDUCE_LOOP).or_insert(ConstSig { ty_arity: 1, ty: pred_ty });
    a.consts.entry(C_SEQ_SCAN_STATE).or_insert(ConstSig { ty_arity: 1, ty: scan_st_fn_ty });
    a.consts.entry(C_SEQ_SCAN_LOOP).or_insert(ConstSig { ty_arity: 1, ty: pscan_ty });
    a.consts.entry(C_SEQ_SCATTER_LOOP).or_insert(ConstSig { ty_arity: 1, ty: pscat_ty });
}

// ============================================================================
// Internal Proof Helpers
// ============================================================================

fn build_monoid_body(a: &mut HolArena, ty: TypeId, init: TermId, op: TermId) -> TermId {
    let vx = a.mk_fvar(90, ty);
    let vy = a.mk_fvar(91, ty);
    let vz = a.mk_fvar(92, ty);
    let __h1 = mk_app2(a, op, init, vx);
    let __h2 = a.mk_eq_typed(ty, __h1, vx);
    let lid = mk_c_forall(a, 90, ty, __h2);
    let __h3 = mk_app2(a, op, vx, init);
    let __h4 = a.mk_eq_typed(ty, __h3, vx);
    let rid = mk_c_forall(a, 90, ty, __h4);
    let __h5 = mk_app2(a, op, vx, vy);
    let __h6 = mk_app2(a, op, vy, vz);
    let __h7 = mk_app2(a, op, __h5, vz);
    let __h8 = mk_app2(a, op, vx, __h6);
    let __h9 = a.mk_eq_typed(
                    ty,
                    __h7,
                    __h8,
                );
    let __h10 = mk_c_forall(
                a,
                92,
                ty,
                __h9,
            );
    let __h11 = mk_c_forall(
            a,
            91,
            ty,
            __h10,
        );
    let assoc = mk_c_forall(
        a,
        90,
        ty,
        __h11,
    );
    let __h12 = mk_c_and(a, rid, assoc);
    mk_c_and(a, lid, __h12)
}

fn build_comm_body(a: &mut HolArena, ty: TypeId, op: TermId) -> TermId {
    let vx = a.mk_fvar(90, ty);
    let vy = a.mk_fvar(91, ty);
    let __h13 = mk_app2(a, op, vx, vy);
    let __h14 = mk_app2(a, op, vy, vx);
    let __h15 = a.mk_eq_typed(ty, __h13, __h14);
    let __h16 = mk_c_forall(
            a,
            91,
            ty,
            __h15,
        );
    mk_c_forall(
        a,
        90,
        ty,
        __h16,
    )
}

/// Unpack `th_mon : IS_MONOID init op` into `(∀x. op init x = x, ∀x. op x init = x, ∀x y z. op (op x y) z = op x (op y z))`.
fn unpack_monoid(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    is_monoid_unfold: Hash,
    ty: TypeId,
    init: TermId,
    op: TermId,
    th_mon: Step,
) -> Result<(Step, Step, Step), CombError> {
    let l = &na.nl.logic;
    let b = cp.arena().ty_bool();
    let tv0 = cp.arena_mut().ty_var(0);
    let op_ty0 = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
    let schema = {
        let vi = cp.arena_mut().mk_fvar(0, tv0);
        let vo = cp.arena_mut().mk_fvar(1, op_ty0);
        let rhs = build_monoid_body(cp.arena_mut(), tv0, vi, vo);
        let __h17 = mk_is_monoid(cp.arena_mut(), tv0, vi, vo);
        cp.arena_mut().mk_eq_typed(b, __h17, rhs)
    };
    let op_ty = ty_fun_many(cp.arena_mut(), &[ty, ty], ty);
    let unf = cp.use_lemma(
        is_monoid_unfold,
        schema,
        vec![(0, ty)],
        vec![(0, ty, init), (1, op_ty, op)],
    )?;
    let conj = cp.eq_mp(unf, th_mon)?;
    let lid = cp.conj_l(l, conj)?;
    let rest = cp.conj_r(l, conj)?;
    let rid = cp.conj_l(l, rest)?;
    let assoc = cp.conj_r(l, rest)?;
    Ok((lid, rid, assoc))
}

/// Unpack `th_cmon : IS_COMM_MONOID init op` into `(IS_MONOID init op, ∀x y. op x y = op y x)`.
fn unpack_comm_monoid(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    is_comm_monoid_unfold: Hash,
    ty: TypeId,
    init: TermId,
    op: TermId,
    th_cmon: Step,
) -> Result<(Step, Step), CombError> {
    let l = &na.nl.logic;
    let b = cp.arena().ty_bool();
    let tv0 = cp.arena_mut().ty_var(0);
    let op_ty0 = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
    let schema = {
        let vi = cp.arena_mut().mk_fvar(0, tv0);
        let vo = cp.arena_mut().mk_fvar(1, op_ty0);
        let __h18 = mk_is_monoid(cp.arena_mut(), tv0, vi, vo);
        let __h19 = build_comm_body(cp.arena_mut(), tv0, vo);
        let rhs = mk_c_and(
            cp.arena_mut(),
            __h18,
            __h19,
        );
        let __h20 = mk_is_comm_monoid(cp.arena_mut(), tv0, vi, vo);
        cp.arena_mut().mk_eq_typed(b, __h20, rhs)
    };
    let op_ty = ty_fun_many(cp.arena_mut(), &[ty, ty], ty);
    let unf = cp.use_lemma(
        is_comm_monoid_unfold,
        schema,
        vec![(0, ty)],
        vec![(0, ty, init), (1, op_ty, op)],
    )?;
    let conj = cp.eq_mp(unf, th_cmon)?;
    Ok((cp.conj_l(l, conj)?, cp.conj_r(l, conj)?))
}

// ============================================================================
// Main Admission Entry Point
// ============================================================================

/// Admits the complete pure `0x07` `DetParVm` theory (`par_map`, `par_reduce`,
/// `par_scan`, `par_scatter_reduce`) together with parametric SIMD, CPU-slice,
/// GPU grid-stride, and sequential-loop equivalence proofs.
#[allow(clippy::too_many_lines)]
pub fn admit_detpar_theory(core: &mut Core) -> Result<DetParHashes, CombError> {
    let bv = admit_bv_theory(core)?;
    admit_detpar_theory_with_bv(core, bv)
}

#[allow(clippy::too_many_lines)]
pub fn admit_detpar_theory_with_bv(
    core: &mut Core,
    bv: BvTheoryHashes,
) -> Result<DetParHashes, CombError> {
    let na = bv.pc.na;
    let l = na.nl.logic;

    // ------------------------------------------------------------------------
    // 1. Conservative Definitions (`DefConst` + `unfold`)
    // ------------------------------------------------------------------------
    let mk_is_monoid_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let vi = a.mk_fvar(0, tv0);
        let vo = a.mk_fvar(1, op_ty);
        let body = build_monoid_body(a, tv0, vi, vo);
        Ok(mk_lam_many(a, &[(0, tv0), (1, op_ty)], body))
    };
    let is_monoid_def = admit_def_const_safe(core, C_IS_MONOID, 1, register_detpar_sigs, mk_is_monoid_rhs)?;
    let is_monoid_unfold = admit_unfold_safe(
        core,
        C_IS_MONOID,
        1,
        is_monoid_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_fun_many(a, &[tv0, tv0], tv0)]
        },
        register_detpar_sigs,
        mk_is_monoid_rhs,
    )?;

    let mk_is_comm_monoid_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let vi = a.mk_fvar(0, tv0);
        let vo = a.mk_fvar(1, op_ty);
        let __h21 = mk_is_monoid(a, tv0, vi, vo);
        let __h22 = build_comm_body(a, tv0, vo);
        let body = mk_c_and(a, __h21, __h22);
        Ok(mk_lam_many(a, &[(0, tv0), (1, op_ty)], body))
    };
    let is_comm_monoid_def = admit_def_const_safe(
        core,
        C_IS_COMM_MONOID,
        1,
        register_detpar_sigs,
        mk_is_comm_monoid_rhs,
    )?;
    let is_comm_monoid_unfold = admit_unfold_safe(
        core,
        C_IS_COMM_MONOID,
        1,
        is_comm_monoid_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_fun_many(a, &[tv0, tv0], tv0)]
        },
        register_detpar_sigs,
        mk_is_comm_monoid_rhs,
    )?;

    let mk_range_reduce_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vs = a.mk_fvar(0, nat);
        let vlen = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vf = a.mk_fvar(4, fn_ty);
        let vk = a.mk_fvar(5, nat);
        let vacc = a.mk_fvar(6, tv0);
        let __h23 = mk_nat_add(a, vs, vk);
        let __h24 = a.mk_app(vf, __h23);
        let __h25 = mk_app2(a, vop, vacc, __h24);
        let step_lam = mk_lam_many(
            a,
            &[(5, nat), (6, tv0)],
            __h25,
        );
        let body = mk_nat_rec(a, tv0, vinit, step_lam, vlen);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, tv0), (3, op_ty), (4, fn_ty)], body))
    };
    let range_reduce_def = admit_def_const_safe(
        core,
        C_RANGE_REDUCE,
        1,
        register_detpar_sigs,
        mk_range_reduce_rhs,
    )?;
    let range_reduce_unfold = admit_unfold_safe(
        core,
        C_RANGE_REDUCE,
        1,
        range_reduce_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_range_reduce_rhs,
    )?;

    let mk_par_map_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, fn_ty);
        let vi = a.mk_fvar(2, nat);
        let __h26 = a.mk_app(vf, vi);
        let __h27 = mk_nat_lt(a, vi, vn);
        let __h28 = mk_some(a, tv0, __h26);
        let __h29 = mk_none(a, tv0);
        let body = mk_c_cond(
            a,
            opt0,
            __h27,
            __h28,
            __h29,
        );
        Ok(mk_lam_many(a, &[(0, nat), (1, fn_ty), (2, nat)], body))
    };
    let par_map_def = admit_def_const_safe(core, C_PAR_MAP, 1, register_detpar_sigs, mk_par_map_rhs)?;
    let par_map_unfold = admit_unfold_safe(
        core,
        C_PAR_MAP,
        1,
        par_map_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, a.ty_fun(nat, tv0), nat]
        },
        register_detpar_sigs,
        mk_par_map_rhs,
    )?;

    let mk_par_reduce_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vinit = a.mk_fvar(1, tv0);
        let vop = a.mk_fvar(2, op_ty);
        let vf = a.mk_fvar(3, fn_ty);
        let nz = mk_nat_zero(a);
        let body = mk_range_reduce(a, tv0, nz, vn, vinit, vop, vf);
        Ok(mk_lam_many(a, &[(0, nat), (1, tv0), (2, op_ty), (3, fn_ty)], body))
    };
    let par_reduce_def = admit_def_const_safe(core, C_PAR_REDUCE, 1, register_detpar_sigs, mk_par_reduce_rhs)?;
    let par_reduce_unfold = admit_unfold_safe(
        core,
        C_PAR_REDUCE,
        1,
        par_reduce_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_par_reduce_rhs,
    )?;

    let mk_par_scan_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vinit = a.mk_fvar(1, tv0);
        let vop = a.mk_fvar(2, op_ty);
        let vf = a.mk_fvar(3, fn_ty);
        let vi = a.mk_fvar(4, nat);
        let __h30 = mk_par_reduce(a, tv0, vi, vinit, vop, vf);
        let __h31 = mk_nat_lt(a, vi, vn);
        let __h32 = mk_some(a, tv0, __h30);
        let __h33 = mk_none(a, tv0);
        let body = mk_c_cond(
            a,
            opt0,
            __h31,
            __h32,
            __h33,
        );
        Ok(mk_lam_many(a, &[(0, nat), (1, tv0), (2, op_ty), (3, fn_ty), (4, nat)], body))
    };
    let par_scan_def = admit_def_const_safe(core, C_PAR_SCAN, 1, register_detpar_sigs, mk_par_scan_rhs)?;
    let par_scan_unfold = admit_unfold_safe(
        core,
        C_PAR_SCAN,
        1,
        par_scan_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0), nat]
        },
        register_detpar_sigs,
        mk_par_scan_rhs,
    )?;

    let mk_par_scatter_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let idx_ty = a.ty_fun(nat, nat);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vm = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vidx = a.mk_fvar(4, idx_ty);
        let vval = a.mk_fvar(5, fn_ty);
        let vb = a.mk_fvar(6, nat);
        let vi = a.mk_fvar(7, nat);
        let __h34 = a.mk_app(vidx, vi);
        let __h35 = a.mk_eq_typed(nat, __h34, vb);
        let __h36 = a.mk_app(vval, vi);
        let __h37 = mk_c_cond(
                a,
                tv0,
                __h35,
                __h36,
                vinit,
            );
        let masked = mk_lam(
            a,
            7,
            nat,
            __h37,
        );
        let __h38 = mk_par_reduce(a, tv0, vn, vinit, vop, masked);
        let __h39 = mk_nat_lt(a, vb, vm);
        let __h40 = mk_some(a, tv0, __h38);
        let __h41 = mk_none(a, tv0);
        let body = mk_c_cond(
            a,
            opt0,
            __h39,
            __h40,
            __h41,
        );
        Ok(mk_lam_many(
            a,
            &[(0, nat), (1, nat), (2, tv0), (3, op_ty), (4, idx_ty), (5, fn_ty), (6, nat)],
            body,
        ))
    };
    let par_scatter_reduce_def = admit_def_const_safe(
        core,
        C_PAR_SCATTER_REDUCE,
        1,
        register_detpar_sigs,
        mk_par_scatter_rhs,
    )?;
    let par_scatter_reduce_unfold = admit_unfold_safe(
        core,
        C_PAR_SCATTER_REDUCE,
        1,
        par_scatter_reduce_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![
                nat,
                nat,
                tv0,
                ty_fun_many(a, &[tv0, tv0], tv0),
                a.ty_fun(nat, nat),
                a.ty_fun(nat, tv0),
                nat,
            ]
        },
        register_detpar_sigs,
        mk_par_scatter_rhs,
    )?;

    // SIMD lowering definitions
    let mk_simd_map_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vw = a.mk_fvar(1, nat);
        let vf = a.mk_fvar(2, fn_ty);
        let vi = a.mk_fvar(3, nat);
        let __h42 = mk_nat_div(a, vn, vw);
        let vec_end = mk_nat_mul(a, __h42, vw);
        let __h43 = mk_nat_mod(a, vn, vw);
        let full_end = mk_nat_add(a, vec_end, __h43);
        let __h44 = mk_nat_div(a, vi, vw);
        let __h45 = mk_nat_mul(a, __h44, vw);
        let __h46 = mk_nat_mod(a, vi, vw);
        let lane_idx = mk_nat_add(a, __h45, __h46);
        let __h47 = a.mk_app(vf, vi);
        let __h48 = mk_nat_lt(a, vi, full_end);
        let __h49 = mk_some(a, tv0, __h47);
        let __h50 = mk_none(a, tv0);
        let tail_branch = mk_c_cond(
            a,
            opt0,
            __h48,
            __h49,
            __h50,
        );
        let __h51 = a.mk_app(vf, lane_idx);
        let __h52 = mk_nat_lt(a, vi, vec_end);
        let __h53 = mk_some(a, tv0, __h51);
        let body = mk_c_cond(
            a,
            opt0,
            __h52,
            __h53,
            tail_branch,
        );
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, fn_ty), (3, nat)], body))
    };
    let simd_map_def = admit_def_const_safe(core, C_SIMD_MAP, 1, register_detpar_sigs, mk_simd_map_rhs)?;
    let simd_map_unfold = admit_unfold_safe(
        core,
        C_SIMD_MAP,
        1,
        simd_map_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, a.ty_fun(nat, tv0), nat]
        },
        register_detpar_sigs,
        mk_simd_map_rhs,
    )?;

    let mk_simd_reduce_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vw = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vf = a.mk_fvar(4, fn_ty);
        let vc = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(a);
        let q = mk_nat_div(a, vn, vw);
        let r = mk_nat_mod(a, vn, vw);
        let __h54 = mk_nat_mul(a, vc, vw);
        let __h55 = mk_range_reduce(a, tv0, __h54, vw, vinit, vop, vf);
        let chunk_fn = mk_lam(
            a,
            5,
            nat,
            __h55,
        );
        let main_red = mk_range_reduce(a, tv0, nz, q, vinit, vop, chunk_fn);
        let __h56 = mk_nat_mul(a, q, vw);
        let tail_red = mk_range_reduce(a, tv0, __h56, r, vinit, vop, vf);
        let body = mk_app2(a, vop, main_red, tail_red);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, tv0), (3, op_ty), (4, fn_ty)], body))
    };
    let simd_reduce_def = admit_def_const_safe(core, C_SIMD_REDUCE, 1, register_detpar_sigs, mk_simd_reduce_rhs)?;
    let simd_reduce_unfold = admit_unfold_safe(
        core,
        C_SIMD_REDUCE,
        1,
        simd_reduce_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_simd_reduce_rhs,
    )?;

    // CPU slice lowering definitions
    let mk_cpu_bound_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let vc = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(2, nat);
        let __h57 = mk_nat_mul(a, vk, vn);
        let body = mk_nat_div(a, __h57, vc);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, nat)], body))
    };
    let cpu_slice_bound_def = admit_def_const_safe(
        core,
        C_CPU_SLICE_BOUND,
        0,
        register_detpar_sigs,
        mk_cpu_bound_rhs,
    )?;
    let cpu_slice_bound_unfold = admit_unfold_safe(
        core,
        C_CPU_SLICE_BOUND,
        0,
        cpu_slice_bound_def,
        |a| {
            let nat = ty_nat(a);
            vec![nat, nat, nat]
        },
        register_detpar_sigs,
        mk_cpu_bound_rhs,
    )?;

    let mk_cpu_len_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let vc = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(2, nat);
        let __h58 = mk_nat_suc(a, vk);
        let hi = mk_cpu_slice_bound(a, vn, vc, __h58);
        let lo = mk_cpu_slice_bound(a, vn, vc, vk);
        let body = mk_nat_sub(a, hi, lo);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, nat)], body))
    };
    let cpu_slice_len_def = admit_def_const_safe(
        core,
        C_CPU_SLICE_LEN,
        0,
        register_detpar_sigs,
        mk_cpu_len_rhs,
    )?;
    let cpu_slice_len_unfold = admit_unfold_safe(
        core,
        C_CPU_SLICE_LEN,
        0,
        cpu_slice_len_def,
        |a| {
            let nat = ty_nat(a);
            vec![nat, nat, nat]
        },
        register_detpar_sigs,
        mk_cpu_len_rhs,
    )?;

    let mk_cpu_slices_red_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vc = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vf = a.mk_fvar(4, fn_ty);
        let vk = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(a);
        let __h59 = mk_cpu_slice_bound(a, vn, vc, vk);
        let __h60 = mk_cpu_slice_len(a, vn, vc, vk);
        let __h61 = mk_range_reduce(
                a,
                tv0,
                __h59,
                __h60,
                vinit,
                vop,
                vf,
            );
        let slice_fn = mk_lam(
            a,
            5,
            nat,
            __h61,
        );
        let body = mk_range_reduce(a, tv0, nz, vc, vinit, vop, slice_fn);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, tv0), (3, op_ty), (4, fn_ty)], body))
    };
    let cpu_slices_reduce_def = admit_def_const_safe(
        core,
        C_CPU_SLICES_REDUCE,
        1,
        register_detpar_sigs,
        mk_cpu_slices_red_rhs,
    )?;
    let cpu_slices_reduce_unfold = admit_unfold_safe(
        core,
        C_CPU_SLICES_REDUCE,
        1,
        cpu_slices_reduce_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_cpu_slices_red_rhs,
    )?;

    // GPU grid-stride bijection & lowering definitions
    let mk_grid_to_idx_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vt = a.mk_fvar(0, nat);
        let vtid = a.mk_fvar(1, nat);
        let viter = a.mk_fvar(2, nat);
        let __h62 = mk_nat_mul(a, viter, vt);
        let body = mk_nat_add(a, vtid, __h62);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, nat)], body))
    };
    let grid_to_idx_def = admit_def_const_safe(
        core,
        C_GRID_TO_IDX,
        0,
        register_detpar_sigs,
        mk_grid_to_idx_rhs,
    )?;
    let grid_to_idx_unfold = admit_unfold_safe(
        core,
        C_GRID_TO_IDX,
        0,
        grid_to_idx_def,
        |a| {
            let nat = ty_nat(a);
            vec![nat, nat, nat]
        },
        register_detpar_sigs,
        mk_grid_to_idx_rhs,
    )?;

    let mk_idx_to_tid_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vt = a.mk_fvar(0, nat);
        let vi = a.mk_fvar(1, nat);
        let body = mk_nat_mod(a, vi, vt);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat)], body))
    };
    let idx_to_tid_def = admit_def_const_safe(core, C_IDX_TO_TID, 0, register_detpar_sigs, mk_idx_to_tid_rhs)?;
    let idx_to_tid_unfold = admit_unfold_safe(
        core,
        C_IDX_TO_TID,
        0,
        idx_to_tid_def,
        |a| {
            let nat = ty_nat(a);
            vec![nat, nat]
        },
        register_detpar_sigs,
        mk_idx_to_tid_rhs,
    )?;

    let mk_idx_to_iter_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vt = a.mk_fvar(0, nat);
        let vi = a.mk_fvar(1, nat);
        let body = mk_nat_div(a, vi, vt);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat)], body))
    };
    let idx_to_iter_def = admit_def_const_safe(core, C_IDX_TO_ITER, 0, register_detpar_sigs, mk_idx_to_iter_rhs)?;
    let idx_to_iter_unfold = admit_unfold_safe(
        core,
        C_IDX_TO_ITER,
        0,
        idx_to_iter_def,
        |a| {
            let nat = ty_nat(a);
            vec![nat, nat]
        },
        register_detpar_sigs,
        mk_idx_to_iter_rhs,
    )?;

    let mk_gpu_map_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vt = a.mk_fvar(1, nat);
        let vf = a.mk_fvar(2, fn_ty);
        let vi = a.mk_fvar(3, nat);
        let __h63 = mk_idx_to_tid(a, vt, vi);
        let __h64 = mk_idx_to_iter(a, vt, vi);
        let g = mk_grid_to_idx(a, vt, __h63, __h64);
        let __h65 = a.mk_app(vf, g);
        let __h66 = mk_nat_lt(a, g, vn);
        let __h67 = mk_some(a, tv0, __h65);
        let __h68 = mk_none(a, tv0);
        let body = mk_c_cond(
            a,
            opt0,
            __h66,
            __h67,
            __h68,
        );
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, fn_ty), (3, nat)], body))
    };
    let gpu_grid_stride_map_def = admit_def_const_safe(
        core,
        C_GPU_GRID_STRIDE_MAP,
        1,
        register_detpar_sigs,
        mk_gpu_map_rhs,
    )?;
    let gpu_grid_stride_map_unfold = admit_unfold_safe(
        core,
        C_GPU_GRID_STRIDE_MAP,
        1,
        gpu_grid_stride_map_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, a.ty_fun(nat, tv0), nat]
        },
        register_detpar_sigs,
        mk_gpu_map_rhs,
    )?;

    let mk_gpu_thr_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vt = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(2, nat);
        let vinit = a.mk_fvar(3, tv0);
        let vop = a.mk_fvar(4, op_ty);
        let vf = a.mk_fvar(5, fn_ty);
        let vtid = a.mk_fvar(6, nat);
        let viter = a.mk_fvar(7, nat);
        let nz = mk_nat_zero(a);
        let g = mk_grid_to_idx(a, vt, vtid, viter);
        let __h69 = mk_nat_lt(a, g, vn);
        let __h70 = a.mk_app(vf, g);
        let __h71 = mk_c_cond(a, tv0, __h69, __h70, vinit);
        let elem = mk_lam(
            a,
            7,
            nat,
            __h71,
        );
        let body = mk_range_reduce(a, tv0, nz, vk, vinit, vop, elem);
        Ok(mk_lam_many(
            a,
            &[(0, nat), (1, nat), (2, nat), (3, tv0), (4, op_ty), (5, fn_ty), (6, nat)],
            body,
        ))
    };
    let gpu_thread_reduce_def = admit_def_const_safe(
        core,
        C_GPU_THREAD_REDUCE,
        1,
        register_detpar_sigs,
        mk_gpu_thr_rhs,
    )?;
    let gpu_thread_reduce_unfold = admit_unfold_safe(
        core,
        C_GPU_THREAD_REDUCE,
        1,
        gpu_thread_reduce_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0), nat]
        },
        register_detpar_sigs,
        mk_gpu_thr_rhs,
    )?;

    let mk_gpu_red_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vt = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vf = a.mk_fvar(4, fn_ty);
        let vtid = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(a);
        let __h72 = mk_nat_div(a, vn, vt);
        let iters = mk_nat_suc(a, __h72);
        let __h73 = mk_gpu_thread_reduce(a, tv0, vn, vt, iters, vinit, vop, vf, vtid);
        let thr_fn = mk_lam(
            a,
            5,
            nat,
            __h73,
        );
        let body = mk_range_reduce(a, tv0, nz, vt, vinit, vop, thr_fn);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, tv0), (3, op_ty), (4, fn_ty)], body))
    };
    let gpu_grid_stride_reduce_def = admit_def_const_safe(
        core,
        C_GPU_GRID_STRIDE_REDUCE,
        1,
        register_detpar_sigs,
        mk_gpu_red_rhs,
    )?;
    let gpu_grid_stride_reduce_unfold = admit_unfold_safe(
        core,
        C_GPU_GRID_STRIDE_REDUCE,
        1,
        gpu_grid_stride_reduce_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_gpu_red_rhs,
    )?;

    // Sequential reference loop definitions
    let mk_seq_map_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let buf_ty = a.ty_fun(nat, opt0);
        let vn = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, fn_ty);
        let vk = a.mk_fvar(2, nat);
        let vbuf = a.mk_fvar(3, buf_ty);
        let vi = a.mk_fvar(4, nat);
        let __h74 = mk_none(a, tv0);
        let empty_buf = mk_lam(a, 4, nat, __h74);
        let __h75 = a.mk_app(vf, vk);
        let __h76 = a.mk_eq_typed(nat, vi, vk);
        let __h77 = mk_some(a, tv0, __h75);
        let __h78 = a.mk_app(vbuf, vi);
        let __h79 = mk_c_cond(
                a,
                opt0,
                __h76,
                __h77,
                __h78,
            );
        let step_buf = mk_lam_many(
            a,
            &[(2, nat), (3, buf_ty), (4, nat)],
            __h79,
        );
        let body = mk_nat_rec(a, buf_ty, empty_buf, step_buf, vn);
        Ok(mk_lam_many(a, &[(0, nat), (1, fn_ty)], body))
    };
    let seq_map_loop_def = admit_def_const_safe(core, C_SEQ_MAP_LOOP, 1, register_detpar_sigs, mk_seq_map_rhs)?;
    let seq_map_loop_unfold = admit_unfold_safe(
        core,
        C_SEQ_MAP_LOOP,
        1,
        seq_map_loop_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_seq_map_rhs,
    )?;

    let mk_seq_red_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vn = a.mk_fvar(0, nat);
        let vinit = a.mk_fvar(1, tv0);
        let vop = a.mk_fvar(2, op_ty);
        let vf = a.mk_fvar(3, fn_ty);
        let vk = a.mk_fvar(4, nat);
        let vacc = a.mk_fvar(5, tv0);
        let __h80 = a.mk_app(vf, vk);
        let __h81 = mk_app2(a, vop, vacc, __h80);
        let step_lam = mk_lam_many(a, &[(4, nat), (5, tv0)], __h81);
        let body = mk_nat_rec(a, tv0, vinit, step_lam, vn);
        Ok(mk_lam_many(a, &[(0, nat), (1, tv0), (2, op_ty), (3, fn_ty)], body))
    };
    let seq_reduce_loop_def = admit_def_const_safe(
        core,
        C_SEQ_REDUCE_LOOP,
        1,
        register_detpar_sigs,
        mk_seq_red_rhs,
    )?;
    let seq_reduce_loop_unfold = admit_unfold_safe(
        core,
        C_SEQ_REDUCE_LOOP,
        1,
        seq_reduce_loop_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_seq_red_rhs,
    )?;

    let mk_seq_scan_state_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let buf_ty = a.ty_fun(nat, opt0);
        let st_ty = ty_pair(a, tv0, buf_ty);
        let vn = a.mk_fvar(0, nat);
        let vinit = a.mk_fvar(1, tv0);
        let vop = a.mk_fvar(2, op_ty);
        let vf = a.mk_fvar(3, fn_ty);
        let vk = a.mk_fvar(4, nat);
        let vst = a.mk_fvar(5, st_ty);
        let vi = a.mk_fvar(6, nat);
        let __h82 = mk_none(a, tv0);
        let empty_buf = mk_lam(a, 6, nat, __h82);
        let init_st = mk_pair(a, tv0, buf_ty, vinit, empty_buf);
        let cur_acc = mk_fst(a, tv0, buf_ty, vst);
        let cur_buf = mk_snd(a, tv0, buf_ty, vst);
        let __h83 = a.mk_app(vf, vk);
        let next_acc = mk_app2(a, vop, cur_acc, __h83);
        let __h84 = a.mk_eq_typed(nat, vi, vk);
        let __h85 = mk_some(a, tv0, cur_acc);
        let __h86 = a.mk_app(cur_buf, vi);
        let __h87 = mk_c_cond(
                a,
                opt0,
                __h84,
                __h85,
                __h86,
            );
        let next_buf = mk_lam(
            a,
            6,
            nat,
            __h87,
        );
        let __h88 = mk_pair(a, tv0, buf_ty, next_acc, next_buf);
        let step_lam = mk_lam_many(a, &[(4, nat), (5, st_ty)], __h88);
        let body = mk_nat_rec(a, st_ty, init_st, step_lam, vn);
        Ok(mk_lam_many(a, &[(0, nat), (1, tv0), (2, op_ty), (3, fn_ty)], body))
    };
    let seq_scan_state_def = admit_def_const_safe(
        core,
        C_SEQ_SCAN_STATE,
        1,
        register_detpar_sigs,
        mk_seq_scan_state_rhs,
    )?;
    let seq_scan_state_unfold = admit_unfold_safe(
        core,
        C_SEQ_SCAN_STATE,
        1,
        seq_scan_state_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_seq_scan_state_rhs,
    )?;

    let mk_seq_scan_loop_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let buf_ty = a.ty_fun(nat, opt0);
        let vn = a.mk_fvar(0, nat);
        let vinit = a.mk_fvar(1, tv0);
        let vop = a.mk_fvar(2, op_ty);
        let vf = a.mk_fvar(3, fn_ty);
        let __h89 = mk_seq_scan_state(a, tv0, vn, vinit, vop, vf);
        let body = mk_snd(a, tv0, buf_ty, __h89);
        Ok(mk_lam_many(a, &[(0, nat), (1, tv0), (2, op_ty), (3, fn_ty)], body))
    };
    let seq_scan_loop_def = admit_def_const_safe(
        core,
        C_SEQ_SCAN_LOOP,
        1,
        register_detpar_sigs,
        mk_seq_scan_loop_rhs,
    )?;
    let seq_scan_loop_unfold = admit_unfold_safe(
        core,
        C_SEQ_SCAN_LOOP,
        1,
        seq_scan_loop_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_seq_scan_loop_rhs,
    )?;

    let mk_seq_scatter_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let opt0 = ty_option(a, tv0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let idx_ty = a.ty_fun(nat, nat);
        let fn_ty = a.ty_fun(nat, tv0);
        let buf_ty = a.ty_fun(nat, opt0);
        let vn = a.mk_fvar(0, nat);
        let vm = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vidx = a.mk_fvar(4, idx_ty);
        let vval = a.mk_fvar(5, fn_ty);
        let vk = a.mk_fvar(6, nat);
        let vbuf = a.mk_fvar(7, buf_ty);
        let vb = a.mk_fvar(8, nat);
        let vx = a.mk_fvar(9, tv0);
        let id_lam = mk_lam(a, 9, tv0, vx);
        let __h90 = mk_nat_lt(a, vb, vm);
        let __h91 = mk_some(a, tv0, vinit);
        let __h92 = mk_none(a, tv0);
        let __h93 = mk_c_cond(a, opt0, __h90, __h91, __h92);
        let init_buf = mk_lam(
            a,
            8,
            nat,
            __h93,
        );
        let cur_b = a.mk_app(vbuf, vb);
        let cur_val = mk_opt_case(a, tv0, tv0, cur_b, vinit, id_lam);
        let __h94 = a.mk_app(vval, vk);
        let __h95 = mk_app2(a, vop, cur_val, __h94);
        let updated = mk_some(a, tv0, __h95);
        let __h96 = a.mk_app(vidx, vk);
        let __h97 = a.mk_eq_typed(nat, __h96, vb);
        let __h98 = mk_nat_lt(a, vb, vm);
        let __h99 = mk_c_cond(a, opt0, __h97, updated, cur_b);
        let __h100 = mk_none(a, tv0);
        let __h101 = mk_c_cond(
                a,
                opt0,
                __h98,
                __h99,
                __h100,
            );
        let step_buf = mk_lam_many(
            a,
            &[(6, nat), (7, buf_ty), (8, nat)],
            __h101,
        );
        let body = mk_nat_rec(a, buf_ty, init_buf, step_buf, vn);
        Ok(mk_lam_many(
            a,
            &[(0, nat), (1, nat), (2, tv0), (3, op_ty), (4, idx_ty), (5, fn_ty)],
            body,
        ))
    };
    let seq_scatter_loop_def = admit_def_const_safe(
        core,
        C_SEQ_SCATTER_LOOP,
        1,
        register_detpar_sigs,
        mk_seq_scatter_rhs,
    )?;
    let seq_scatter_loop_unfold = admit_unfold_safe(
        core,
        C_SEQ_SCATTER_LOOP,
        1,
        seq_scatter_loop_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, tv0, ty_fun_many(a, &[tv0, tv0], tv0), a.ty_fun(nat, nat), a.ty_fun(nat, tv0)]
        },
        register_detpar_sigs,
        mk_seq_scatter_rhs,
    )?;

    // ------------------------------------------------------------------------
    // 2. Helper Nat Lemmas
    // ------------------------------------------------------------------------
    // `nat_not_lt_zero`: `¬(a < 0)`
    let nat_not_lt_zero = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let sa = mk_nat_suc(cp.arena_mut(), va);
        let hyp = mk_nat_lt(cp.arena_mut(), va, nz);
        let a_hyp = cp.assume(hyp);
        let __h102 = cp.nat_lt_unfold(&na, va, nz);
        let sa_le_z = cp.eq_mp(__h102, a_hyp)?;
        let __h103 = cp.nat_le_zero_iff(&na, sa);
        let sa_eq_z = cp.eq_mp(__h103, sa_le_z)?;
        let __h104 = cp.nat_suc_neq_zero(&na.nl, va);
        let f = cp.not_elim(&l, __h104, sa_eq_z)?;
        cp.not_intro(&l, hyp, f)
    })?;

    // `nat_lt_suc_iff_of_neq`: `¬(x = m) ==> (x < S m) = (x < m)`
    let nat_lt_suc_iff_of_neq = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, nat);
        let vm = cp.arena_mut().mk_fvar(1, nat);
        let vd = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let sm = mk_nat_suc(cp.arena_mut(), vm);

        let __h105 = cp.arena_mut().mk_eq_typed(nat, vx, vm);
        let h_neq = mk_c_not(cp.arena_mut(), __h105);
        let a_neq = cp.assume(h_neq);

        // Forward: `x < S m ==> x < m`
        let h_lts = mk_nat_lt(cp.arena_mut(), vx, sm);
        let a_lts = cp.assume(h_lts);
        let __h106 = cp.nat_lt_succ_le(&na, vx, vm);
        let x_le_m = cp.eq_mp(__h106, a_lts)?;
        let __h107 = cp.nat_le_unfold(&na, vx, vm);
        let ex_d = cp.eq_mp(__h107, x_le_m)?;
        let __h108 = mk_nat_add(cp.arena_mut(), vx, vd);
        let __h109 = cp.arena_mut().mk_eq_typed(nat, __h108, vm);
        let __h110 = mk_nat_lt(cp.arena_mut(), vx, vm);
        let __h111 = mk_c_imp(
                cp.arena_mut(),
                __h109,
                __h110,
            );
        let pred_d = mk_lam(
            cp.arena_mut(),
            2,
            nat,
            __h111,
        );
        let base_d = {
            let __h112 = mk_nat_add(cp.arena_mut(), vx, nz);
            let hz = cp.arena_mut().mk_eq_typed(nat, __h112, vm);
            let az = cp.assume(hz);
            let __h113 = cp.nat_add_zero_r(&na, vx);
            let __h114 = cp.sym(__h113)?;
            let x_eq_m = cp.trans(__h114, az)?;
            let f = cp.not_elim(&l, a_neq, x_eq_m)?;
            let __h115 = mk_nat_lt(cp.arena_mut(), vx, vm);
            let lt_xm = cp.false_elim(&l, f, __h115)?;
            cp.disch(&l, hz, lt_xm)?
        };
        let step_d = {
            let vk = cp.arena_mut().mk_fvar(10, nat);
            let sk = mk_nat_suc(cp.arena_mut(), vk);
            let pk_app = cp.arena_mut().mk_app(pred_d, vk);
            let __h116 = mk_nat_add(cp.arena_mut(), vx, sk);
            let hs = cp.arena_mut().mk_eq_typed(nat, __h116, vm);
            let a_hs = cp.assume(hs);
            let lt_xm = cp.nat_lt_from_add_suc(&na, vx, vm, vk, a_hs)?;
            let imp_sk = cp.disch(&l, hs, lt_xm)?;
            let __h117 = cp.beta(pred_d, sk)?;
            let psk = cp.eq_mp_rev(__h117, imp_sk)?;
            let __h118 = cp.disch(&l, pk_app, psk)?;
            cp.forall_intro(&l, 10, nat, __h118)?
        };
        let all_d = cp.nat_ind(&na.nl, pred_d, base_d, step_d)?;
        let d_imp = cp.forall_elim(&l, all_d, vd)?;
        let __h119 = mk_nat_add(cp.arena_mut(), vx, vd);
        let eq_xd = cp.arena_mut().mk_eq_typed(nat, __h119, vm);
        let __h120 = cp.assume(eq_xd);
        let lt_xm_from_d = cp.mp(&l, d_imp, __h120)?;
        let fwd = cp.exists_elim(&l, ex_d, 2, nat, lt_xm_from_d)?;

        // Backward: `x < m ==> x < S m`
        let h_lt = mk_nat_lt(cp.arena_mut(), vx, vm);
        let a_lt = cp.assume(h_lt);
        let __h121 = cp.nat_le_refl(&na, vm);
        let m_le_sm = cp.nat_le_suc_r(&na, vm, vm, __h121)?;
        let bwd = cp.nat_lt_le_trans(&na, vx, vm, sm, a_lt, m_le_sm)?;

        let iff = cp.deduct(bwd, fwd);
        cp.disch(&l, h_neq, iff)
    })?;

    // `nat_lt_suc_div_mul`: `0 < b ==> a < S (DIV a b) * b`
    let nat_lt_suc_div_mul = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp = mk_nat_lt(cp.arena_mut(), nz, vb);
        let a_hyp = cp.assume(hyp);
        let spec = cp.nat_div_mod_spec(&na, va, vb, a_hyp)?;
        let r_lt_b = cp.conj_l(&l, spec)?;
        let a_eq = cp.conj_r(&l, spec)?;
        let q = mk_nat_div(cp.arena_mut(), va, vb);
        let r = mk_nat_mod(cp.arena_mut(), va, vb);
        let qb = mk_nat_mul(cp.arena_mut(), q, vb);
        let sr = mk_nat_suc(cp.arena_mut(), r);
        let __h122 = cp.nat_lt_unfold(&na, r, vb);
        let sr_le_b = cp.eq_mp(__h122, r_lt_b)?;
        let sr_qb_le = cp.nat_add_le_add_r(&na, sr, vb, qb, sr_le_b)?;
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let __h123 = cp.nat_add_suc_r(&na, qb, r);
        let __h124 = cp.app_eq(suc_c, a_eq)?;
        let __h125 = cp.sym(__h123)?;
        let __h126 = cp.nat_add_comm(&na, qb, sr);
        let sa_eq = cp.trans_chain(&[
            __h124,
            __h125,
            __h126,
        ])?;
        let __h127 = cp.nat_mul_suc_l(&na, q, vb);
        let rhs_eq = cp.sym(__h127)?;
        let __h128 = cp.sym(sa_eq)?;
        let __h129 = cp.app2_eq(le_c, __h128, rhs_eq)?;
        let sa_le_sqb = cp.eq_mp(__h129, sr_qb_le)?;
        let __h130 = mk_nat_suc(cp.arena_mut(), q);
        let __h131 = mk_nat_mul(cp.arena_mut(), __h130, vb);
        let __h132 = cp.nat_lt_unfold(&na, va, __h131);
        let lt_res = cp.eq_mp_rev(__h132, sa_le_sqb)?;
        cp.disch(&l, hyp, lt_res)
    })?;

    // `nat_div_mono`: `0 < c ==> a <= b ==> DIV a c <= DIV b c`
    let nat_div_mono = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let vc = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vc);
        let h_le = mk_nat_le(cp.arena_mut(), va, vb);
        let a_pos = cp.assume(h_pos);
        let a_le = cp.assume(h_le);

        let qa = mk_nat_div(cp.arena_mut(), va, vc);
        let qb = mk_nat_div(cp.arena_mut(), vb, vc);
        let goal = mk_nat_le(cp.arena_mut(), qa, qb);
        let em = cp.excluded_middle(&l, goal);
        let __h133 = cp.assume(goal);
        let br_yes = cp.disch(&l, goal, __h133)?;
        let br_no = {
            let ngoal = mk_c_not(cp.arena_mut(), goal);
            let a_no = cp.assume(ngoal);
            let __h134 = cp.nat_not_le_iff_lt(&na, qa, qb);
            let qb_lt_qa = cp.eq_mp(__h134, a_no)?;
            let sqb = mk_nat_suc(cp.arena_mut(), qb);
            let __h135 = cp.nat_lt_unfold(&na, qb, qa);
            let sqb_le_qa = cp.eq_mp(__h135, qb_lt_qa)?;
            let sqb_c = mk_nat_mul(cp.arena_mut(), sqb, vc);
            let qa_c = mk_nat_mul(cp.arena_mut(), qa, vc);
            let s1 = cp.nat_mul_le_mul_r(&na, sqb, qa, vc, sqb_le_qa)?;
            let s2 = cp.nat_div_mul_le(&na, va, vc, a_pos)?;
            let s3 = cp.nat_le_trans(&na, sqb_c, qa_c, va, s1, s2)?;
            let sqb_c_le_b = cp.nat_le_trans(&na, sqb_c, va, vb, s3, a_le)?;
            let lsdm_s = {
                let xa = cp.arena_mut().mk_fvar(0, nat);
                let xb = cp.arena_mut().mk_fvar(1, nat);
                let __h136 = mk_nat_div(cp.arena_mut(), xa, xb);
                let __h137 = mk_nat_suc(cp.arena_mut(), __h136);
                let __h138 = mk_nat_mul(cp.arena_mut(), __h137, xb);
                let __h139 = mk_nat_lt(cp.arena_mut(), nz, xb);
                let __h140 = mk_nat_lt(cp.arena_mut(), xa, __h138);
                mk_c_imp(
                    cp.arena_mut(),
                    __h139,
                    __h140,
                )
            };
            let __h141 = cp.use_lemma(nat_lt_suc_div_mul, lsdm_s, vec![], vec![(0, nat, vb), (1, nat, vc)])?;
            let b_lt_sqbc = cp.mp(
                &l,
                __h141,
                a_pos,
            )?;
            let b_lt_b = cp.nat_lt_le_trans(&na, vb, sqb_c, vb, b_lt_sqbc, sqb_c_le_b)?;
            let __h142 = cp.nat_lt_irrefl(&na, vb);
            let f = cp.not_elim(&l, __h142, b_lt_b)?;
            let __h143 = cp.false_elim(&l, f, goal)?;
            cp.disch(&l, ngoal, __h143)?
        };
        let res = cp.or_elim(&l, em, br_yes, br_no)?;
        cp.disch_many(&l, &[h_pos, h_le], res)
    })?;

    // ------------------------------------------------------------------------
    // 3. Core `RANGE_REDUCE` Algebraic Lemmas
    // ------------------------------------------------------------------------
    let build_rr_unfold_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vs = a.mk_fvar(0, nat);
        let vlen = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vf = a.mk_fvar(4, fn_ty);
        let vk = a.mk_fvar(5, nat);
        let vacc = a.mk_fvar(6, tv0);
        let __h144 = mk_nat_add(a, vs, vk);
        let __h145 = a.mk_app(vf, __h144);
        let __h146 = mk_app2(a, vop, vacc, __h145);
        let step_lam = mk_lam_many(a, &[(5, nat), (6, tv0)], __h146);
        let __h147 = mk_range_reduce(a, tv0, vs, vlen, vinit, vop, vf);
        let __h148 = mk_nat_rec(a, tv0, vinit, step_lam, vlen);
        a.mk_eq_typed(tv0, __h147, __h148)
    };

    // `range_reduce_zero`: `RANGE_REDUCE s 0 init op f = init`
    let range_reduce_zero = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vk = cp.arena_mut().mk_fvar(5, nat);
        let vacc = cp.arena_mut().mk_fvar(6, tv0);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h149 = mk_nat_add(cp.arena_mut(), vs, vk);
        let __h150 = cp.arena_mut().mk_app(vf, __h149);
        let __h151 = mk_app2(cp.arena_mut(), vop, vacc, __h150);
        let step_lam = mk_lam_many(cp.arena_mut(), &[(5, nat), (6, tv0)], __h151);
        let u_s = build_rr_unfold_s(cp.arena_mut());
        let u = cp.use_lemma(range_reduce_unfold, u_s, vec![], vec![(1, nat, nz)])?;
        let r0 = cp.nat_rec_zero(&na, tv0, vinit, step_lam)?;
        cp.trans(u, r0)
    })?;

    // `range_reduce_suc`: `RANGE_REDUCE s (S n) init op f = op (RANGE_REDUCE s n init op f) (f (s + n))`
    let range_reduce_suc = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vk = cp.arena_mut().mk_fvar(5, nat);
        let vacc = cp.arena_mut().mk_fvar(6, tv0);
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let __h152 = mk_nat_add(cp.arena_mut(), vs, vk);
        let __h153 = cp.arena_mut().mk_app(vf, __h152);
        let __h154 = mk_app2(cp.arena_mut(), vop, vacc, __h153);
        let step_lam = mk_lam_many(cp.arena_mut(), &[(5, nat), (6, tv0)], __h154);
        let rec_n = mk_nat_rec(cp.arena_mut(), tv0, vinit, step_lam, vn);
        let u_s = build_rr_unfold_s(cp.arena_mut());
        let u_sn = cp.use_lemma(range_reduce_unfold, u_s, vec![], vec![(1, nat, sn)])?;
        let rs = cp.nat_rec_suc(&na, tv0, vinit, step_lam, vn)?;
        let b = cp.beta_reduce_n(step_lam, &[vn, rec_n])?;
        let u_n = cp.ref_thm(range_reduce_unfold, u_s);
        let __h155 = mk_nat_add(cp.arena_mut(), vs, vn);
        let f_sn = cp.arena_mut().mk_app(vf, __h155);
        let __h156 = cp.sym(u_n)?;
        let __h157 = cp.refl(f_sn)?;
        let op_un = cp.app2_eq(vop, __h156, __h157)?;
        cp.trans_chain(&[u_sn, rs, b, op_un])
    })?;

    let build_rr_zero_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vs = a.mk_fvar(0, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vf = a.mk_fvar(4, fn_ty);
        let nz = mk_nat_zero(a);
        let __h158 = mk_range_reduce(a, tv0, vs, nz, vinit, vop, vf);
        a.mk_eq_typed(tv0, __h158, vinit)
    };
    let build_rr_suc_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let op_ty = ty_fun_many(a, &[tv0, tv0], tv0);
        let fn_ty = a.ty_fun(nat, tv0);
        let vs = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vinit = a.mk_fvar(2, tv0);
        let vop = a.mk_fvar(3, op_ty);
        let vf = a.mk_fvar(4, fn_ty);
        let __h159 = mk_nat_suc(a, vn);
        let __h160 = mk_nat_add(a, vs, vn);
        let __h161 = mk_range_reduce(a, tv0, vs, vn, vinit, vop, vf);
        let __h162 = a.mk_app(vf, __h160);
        let __h163 = mk_range_reduce(a, tv0, vs, __h159, vinit, vop, vf);
        let __h164 = mk_app2(a, vop, __h161, __h162);
        a.mk_eq_typed(
            tv0,
            __h163,
            __h164,
        )
    };

    // `range_reduce_congr`: `(∀k. k < n ==> f (s + k) = g (s + k)) ==> RANGE_REDUCE s n init op f = RANGE_REDUCE s n init op g`
    let range_reduce_congr = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vg = cp.arena_mut().mk_fvar(5, fn_ty);
        let vk = cp.arena_mut().mk_fvar(6, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let mk_h_eq = |a: &mut HolArena, bound: TermId| -> TermId {
            let __h165 = mk_nat_add(a, vs, vk);
            let __h166 = mk_nat_add(a, vs, vk);
            let __h167 = a.mk_app(vf, __h165);
            let __h168 = a.mk_app(vg, __h166);
            let __h169 = mk_nat_lt(a, vk, bound);
            let __h170 = a.mk_eq_typed(tv0, __h167, __h168);
            let __h171 = mk_c_imp(
                    a,
                    __h169,
                    __h170,
                );
            mk_c_forall(
                a,
                6,
                nat,
                __h171,
            )
        };
        let __h172 = mk_range_reduce(cp.arena_mut(), tv0, vs, vn, vinit, vop, vf);
        let __h173 = mk_range_reduce(cp.arena_mut(), tv0, vs, vn, vinit, vop, vg);
        let __h174 = mk_h_eq(cp.arena_mut(), vn);
        let __h175 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h172,
                    __h173,
                );
        let __h176 = mk_c_imp(
                cp.arena_mut(),
                __h174,
                __h175,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            1,
            nat,
            __h176,
        );

        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let base = {
            let h0 = mk_h_eq(cp.arena_mut(), nz);
            let __h177 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, vs), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vg)])?;
            let __h178 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, vs), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
            let __h179 = cp.sym(__h177)?;
            let eq0 = cp.trans(
                __h178,
                __h179,
            )?;
            cp.disch(&l, h0, eq0)?
        };
        let vm = cp.arena_mut().mk_fvar(10, nat);
        let sm = mk_nat_suc(cp.arena_mut(), vm);
        let pm_app = cp.arena_mut().mk_app(pred, vm);
        let a_pm = cp.assume(pm_app);
        let __h180 = cp.beta(pred, vm)?;
        let ih = cp.eq_mp(__h180, a_pm)?;
        let h_sm = mk_h_eq(cp.arena_mut(), sm);
        let a_hsm = cp.assume(h_sm);
        // Derive `h_m` from `h_sm`
        let h_m_pf = {
            let h_km = mk_nat_lt(cp.arena_mut(), vk, vm);
            let a_km = cp.assume(h_km);
            let __h181 = cp.nat_le_refl(&na, vm);
            let __h182 = cp.nat_le_suc_r(&na, vm, vm, __h181)?;
            let lt_ksm = cp.nat_lt_le_trans(&na, vk, vm, sm, a_km, __h182)?;
            let __h183 = cp.forall_elim(&l, a_hsm, vk)?;
            let eq_k = cp.mp(&l, __h183, lt_ksm)?;
            let __h184 = cp.disch(&l, h_km, eq_k)?;
            cp.forall_intro(&l, 6, nat, __h184)?
        };
        let ih_eq = cp.mp(&l, ih, h_m_pf)?;
        let __h185 = cp.nat_lt_succ_le(&na, vm, vm);
        let __h186 = cp.nat_le_refl(&na, vm);
        let m_lt_sm = cp.eq_mp_rev(__h185, __h186)?;
        let __h187 = cp.forall_elim(&l, a_hsm, vm)?;
        let eq_at_m = cp.mp(&l, __h187, m_lt_sm)?;
        let __h188 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, vs), (1, nat, vm), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vg)])?;
        let __h189 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, vs), (1, nat, vm), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h190 = cp.app2_eq(vop, ih_eq, eq_at_m)?;
        let __h191 = cp.sym(__h188)?;
        let eq_sm = cp.trans_chain(&[
            __h189,
            __h190,
            __h191,
        ])?;
        let __h192 = cp.beta(pred, sm)?;
        let __h193 = cp.disch(&l, h_sm, eq_sm)?;
        let psm = cp.eq_mp_rev(__h192, __h193)?;
        let __h194 = cp.disch(&l, pm_app, psm)?;
        let step = cp.forall_intro(&l, 10, nat, __h194)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all_n, vn)
    })?;

    // `range_reduce_split`:
    // `IS_MONOID init op ==> RANGE_REDUCE s (a + b) init op f = op (RANGE_REDUCE s a init op f) (RANGE_REDUCE (s + a) b init op f)`
    let range_reduce_split = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vb = cp.arena_mut().mk_fvar(2, nat);
        let vinit = cp.arena_mut().mk_fvar(3, tv0);
        let vop = cp.arena_mut().mk_fvar(4, op_ty);
        let vf = cp.arena_mut().mk_fvar(5, fn_ty);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_mon = mk_is_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_mon = cp.assume(h_mon);
        let (_, rid, assoc) = unpack_monoid(cp, &na, is_monoid_unfold, tv0, vinit, vop, a_mon)?;

        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let sa = mk_nat_add(cp.arena_mut(), vs, va);
        let rr_sa = mk_range_reduce(cp.arena_mut(), tv0, vs, va, vinit, vop, vf);
        let rr_c = cp.arena_mut().mk_const(C_RANGE_REDUCE, vec![tv0]);

        let __h195 = mk_nat_add(cp.arena_mut(), va, vb);
        let __h196 = mk_range_reduce(cp.arena_mut(), tv0, sa, vb, vinit, vop, vf);
        let __h197 = mk_range_reduce(cp.arena_mut(), tv0, vs, __h195, vinit, vop, vf);
        let __h198 = mk_app2(cp.arena_mut(), vop, rr_sa, __h196);
        let __h199 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h197,
                __h198,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            2,
            nat,
            __h199,
        );
        let __h200 = cp.refl(vs)?;
        let __h201 = cp.nat_add_zero_r(&na, va);
        let __h202 = cp.refl(vinit)?;
        let __h203 = cp.refl(vop)?;
        let __h204 = cp.refl(vf)?;
        let __h205 = cp.forall_elim(&l, rid, rr_sa)?;
        let __h206 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, sa), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h207 = cp.refl(rr_sa)?;
        let __h208 = cp.sym(__h206)?;
        let __h209 = cp.app_many_eq(rr_c, &[__h200, __h201, __h202, __h203, __h204])?;
        let __h210 = cp.sym(__h205)?;
        let __h211 = cp.app2_eq(
                vop,
                __h207,
                __h208,
            )?;
        let base = cp.trans_chain(&[
            __h209,
            __h210,
            __h211,
        ])?;

        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h212 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h212, a_pk)?;
        let ak = mk_nat_add(cp.arena_mut(), va, vk);
        let rr_right_k = mk_range_reduce(cp.arena_mut(), tv0, sa, vk, vinit, vop, vf);
        let __h213 = mk_nat_add(cp.arena_mut(), sa, vk);
        let f_sak = cp.arena_mut().mk_app(vf, __h213);
        let __h214 = cp.refl(vs)?;
        let __h215 = cp.nat_add_suc_r(&na, va, vk);
        let __h216 = cp.refl(vinit)?;
        let __h217 = cp.refl(vop)?;
        let __h218 = cp.refl(vf)?;
        let __h219 = cp.nat_add_assoc(&na, vs, va, vk);
        let __h220 = cp.sym(__h219)?;
        let __h221 = cp.app_eq(vf, __h220)?;
        let __h222 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, sa), (1, nat, vk), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h223 = cp.refl(rr_sa)?;
        let __h224 = cp.sym(__h222)?;
        let __h225 = cp.app_many_eq(rr_c, &[__h214, __h215, __h216, __h217, __h218])?;
        let __h226 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, vs), (1, nat, ak), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h227 = cp.app2_eq(vop, ih, __h221)?;
        let __h228 = cp.forall_elim_many(&l, assoc, &[rr_sa, rr_right_k, f_sak])?;
        let __h229 = cp.app2_eq(
                vop,
                __h223,
                __h224,
            )?;
        let res = cp.trans_chain(&[
            __h225,
            __h226,
            __h227,
            __h228,
            __h229,
        ])?;
        let __h230 = cp.beta(pred, sk)?;
        let psk = cp.eq_mp_rev(__h230, res)?;
        let __h231 = cp.disch(&l, pk_app, psk)?;
        let step = cp.forall_intro(&l, 10, nat, __h231)?;
        let all_b = cp.nat_ind(&na.nl, pred, base, step)?;
        let eq = cp.forall_elim(&l, all_b, vb)?;
        let _ = nz;
        cp.disch(&l, h_mon, eq)
    })?;

    // `range_reduce_const_init`:
    // `IS_MONOID init op ==> (∀k. k < n ==> f (s + k) = init) ==> RANGE_REDUCE s n init op f = init`
    let range_reduce_const_init = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vk = cp.arena_mut().mk_fvar(5, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_mon = mk_is_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_mon = cp.assume(h_mon);
        let (_, rid, _) = unpack_monoid(cp, &na, is_monoid_unfold, tv0, vinit, vop, a_mon)?;

        let mk_h_all = |a: &mut HolArena, bound: TermId| -> TermId {
            let __h232 = mk_nat_add(a, vs, vk);
            let __h233 = a.mk_app(vf, __h232);
            let __h234 = mk_nat_lt(a, vk, bound);
            let __h235 = a.mk_eq_typed(tv0, __h233, vinit);
            let __h236 = mk_c_imp(a, __h234, __h235);
            mk_c_forall(
                a,
                5,
                nat,
                __h236,
            )
        };
        let __h237 = mk_range_reduce(cp.arena_mut(), tv0, vs, vn, vinit, vop, vf);
        let __h238 = mk_h_all(cp.arena_mut(), vn);
        let __h239 = cp.arena_mut().mk_eq_typed(tv0, __h237, vinit);
        let __h240 = mk_c_imp(
                cp.arena_mut(),
                __h238,
                __h239,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            1,
            nat,
            __h240,
        );
        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let __h241 = mk_h_all(cp.arena_mut(), nz);
        let __h242 = cp.ref_thm(range_reduce_zero, z_s);
        let base = cp.disch(&l, __h241, __h242)?;
        let vm = cp.arena_mut().mk_fvar(10, nat);
        let sm = mk_nat_suc(cp.arena_mut(), vm);
        let pm_app = cp.arena_mut().mk_app(pred, vm);
        let __h243 = cp.beta(pred, vm)?;
        let __h244 = cp.assume(pm_app);
        let ih = cp.eq_mp(__h243, __h244)?;
        let h_sm = mk_h_all(cp.arena_mut(), sm);
        let a_hsm = cp.assume(h_sm);
        let h_m_pf = {
            let h_km = mk_nat_lt(cp.arena_mut(), vk, vm);
            let __h245 = cp.nat_le_refl(&na, vm);
            let __h246 = cp.assume(h_km);
            let __h247 = cp.nat_le_suc_r(&na, vm, vm, __h245)?;
            let lt_ksm = cp.nat_lt_le_trans(&na, vk, vm, sm, __h246, __h247)?;
            let __h248 = cp.forall_elim(&l, a_hsm, vk)?;
            let __h249 = cp.mp(&l, __h248, lt_ksm)?;
            let __h250 = cp.disch(&l, h_km, __h249)?;
            cp.forall_intro(&l, 5, nat, __h250)?
        };
        let ih_eq = cp.mp(&l, ih, h_m_pf)?;
        let __h251 = cp.nat_lt_succ_le(&na, vm, vm);
        let __h252 = cp.nat_le_refl(&na, vm);
        let m_lt_sm = cp.eq_mp_rev(__h251, __h252)?;
        let __h253 = cp.forall_elim(&l, a_hsm, vm)?;
        let eq_m = cp.mp(&l, __h253, m_lt_sm)?;
        let __h254 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(1, nat, vm)])?;
        let __h255 = cp.app2_eq(vop, ih_eq, eq_m)?;
        let __h256 = cp.forall_elim(&l, rid, vinit)?;
        let eq_sm = cp.trans_chain(&[
            __h254,
            __h255,
            __h256,
        ])?;
        let __h257 = cp.beta(pred, sm)?;
        let __h258 = cp.disch(&l, h_sm, eq_sm)?;
        let psk = cp.eq_mp_rev(__h257, __h258)?;
        let __h259 = cp.disch(&l, pm_app, psk)?;
        let step = cp.forall_intro(&l, 10, nat, __h259)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        let imp = cp.forall_elim(&l, all_n, vn)?;
        cp.disch(&l, h_mon, imp)
    })?;

    // `range_reduce_point_update`:
    // `IS_COMM_MONOID init op ==> j < n ==> g (s + j) = op (f (s + j)) v ==> (∀k. k < n ==> ¬(k = j) ==> g (s + k) = f (s + k)) ==> RANGE_REDUCE s n init op g = op (RANGE_REDUCE s n init op f) v`
    let range_reduce_point_update = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let vj = cp.arena_mut().mk_fvar(2, nat);
        let vinit = cp.arena_mut().mk_fvar(3, tv0);
        let vop = cp.arena_mut().mk_fvar(4, op_ty);
        let vf = cp.arena_mut().mk_fvar(5, fn_ty);
        let vg = cp.arena_mut().mk_fvar(6, fn_ty);
        let vv = cp.arena_mut().mk_fvar(7, tv0);
        let vk = cp.arena_mut().mk_fvar(8, nat);

        let h_cmon = mk_is_comm_monoid(cp.arena_mut(), tv0, vinit, vop);
        let h_jlt = mk_nat_lt(cp.arena_mut(), vj, vn);
        let __h260 = mk_nat_add(cp.arena_mut(), vs, vj);
        let __h261 = mk_nat_add(cp.arena_mut(), vs, vj);
        let __h262 = cp.arena_mut().mk_app(vf, __h261);
        let __h263 = cp.arena_mut().mk_app(vg, __h260);
        let __h264 = mk_app2(cp.arena_mut(), vop, __h262, vv);
        let h_atj = cp.arena_mut().mk_eq_typed(
            tv0,
            __h263,
            __h264,
        );
        let __h265 = cp.arena_mut().mk_eq_typed(nat, vk, vj);
        let __h266 = mk_nat_add(cp.arena_mut(), vs, vk);
        let __h267 = mk_nat_add(cp.arena_mut(), vs, vk);
        let __h268 = cp.arena_mut().mk_app(vg, __h266);
        let __h269 = cp.arena_mut().mk_app(vf, __h267);
        let __h270 = mk_c_not(cp.arena_mut(), __h265);
        let __h271 = cp.arena_mut().mk_eq_typed(
                        tv0,
                        __h268,
                        __h269,
                    );
        let __h272 = mk_nat_lt(cp.arena_mut(), vk, vn);
        let __h273 = mk_c_imp(
                    cp.arena_mut(),
                    __h270,
                    __h271,
                );
        let __h274 = mk_c_imp(
                cp.arena_mut(),
                __h272,
                __h273,
            );
        let h_other = mk_c_forall(
            cp.arena_mut(),
            8,
            nat,
            __h274,
        );

        let a_cmon = cp.assume(h_cmon);
        let a_jlt = cp.assume(h_jlt);
        let a_atj = cp.assume(h_atj);
        let a_other = cp.assume(h_other);
        let (th_mon, th_comm) = unpack_comm_monoid(cp, &na, is_comm_monoid_unfold, tv0, vinit, vop, a_cmon)?;
        let (_, _, th_assoc) = unpack_monoid(cp, &na, is_monoid_unfold, tv0, vinit, vop, th_mon)?;

        let sj = mk_nat_suc(cp.arena_mut(), vj);
        let __h275 = cp.nat_lt_unfold(&na, vj, vn);
        let sj_le_n = cp.eq_mp(__h275, a_jlt)?;
        let __h276 = cp.nat_le_unfold(&na, sj, vn);
        let ex_d = cp.eq_mp(__h276, sj_le_n)?;
        let vd = cp.arena_mut().mk_fvar(15, nat);
        let __h277 = mk_nat_add(cp.arena_mut(), sj, vd);
        let h_d = cp.arena_mut().mk_eq_typed(nat, __h277, vn);
        let a_d = cp.assume(h_d);

        let rr_c = cp.arena_mut().mk_const(C_RANGE_REDUCE, vec![tv0]);
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let split_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xb = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let __h278 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h279 = mk_nat_add(cp.arena_mut(), xs, xa);
            let __h280 = mk_range_reduce(cp.arena_mut(), tv0, xs, xa, xi, xo, xf);
            let __h281 = mk_range_reduce(cp.arena_mut(), tv0, __h279, xb, xi, xo, xf);
            let __h282 = mk_range_reduce(cp.arena_mut(), tv0, xs, __h278, xi, xo, xf);
            let __h283 = mk_app2(
                        cp.arena_mut(),
                        xo,
                        __h280,
                        __h281,
                    );
            let __h284 = mk_is_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h285 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h282,
                    __h283,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h284,
                __h285,
            )
        };
        let congr_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xn = cp.arena_mut().mk_fvar(1, nat);
            let xi = cp.arena_mut().mk_fvar(2, tv0);
            let xo = cp.arena_mut().mk_fvar(3, op_ty);
            let xf = cp.arena_mut().mk_fvar(4, fn_ty);
            let xg = cp.arena_mut().mk_fvar(5, fn_ty);
            let xk = cp.arena_mut().mk_fvar(6, nat);
            let __h286 = mk_nat_add(cp.arena_mut(), xs, xk);
            let __h287 = mk_nat_add(cp.arena_mut(), xs, xk);
            let __h288 = cp.arena_mut().mk_app(xf, __h286);
            let __h289 = cp.arena_mut().mk_app(xg, __h287);
            let __h290 = mk_nat_lt(cp.arena_mut(), xk, xn);
            let __h291 = cp.arena_mut().mk_eq_typed(
                        tv0,
                        __h288,
                        __h289,
                    );
            let __h292 = mk_c_imp(
                    cp.arena_mut(),
                    __h290,
                    __h291,
                );
            let h = mk_c_forall(
                cp.arena_mut(),
                6,
                nat,
                __h292,
            );
            let __h293 = mk_range_reduce(cp.arena_mut(), tv0, xs, xn, xi, xo, xf);
            let __h294 = mk_range_reduce(cp.arena_mut(), tv0, xs, xn, xi, xo, xg);
            let __h295 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h293,
                    __h294,
                );
            mk_c_imp(
                cp.arena_mut(),
                h,
                __h295,
            )
        };

        // Left part `0..j`: g agrees with f
        let left_eq = {
            let xk = cp.arena_mut().mk_fvar(20, nat);
            let h_kj = mk_nat_lt(cp.arena_mut(), xk, vj);
            let a_kj = cp.assume(h_kj);
            let k_lt_n = cp.nat_lt_trans(&na, xk, vj, vn, a_kj, a_jlt)?;
            let k_neq_j = cp.nat_lt_neq(&na, xk, vj, a_kj)?;
            let __h296 = cp.forall_elim(&l, a_other, xk)?;
            let eq_k = cp.mp_many(&l, __h296, &[k_lt_n, k_neq_j])?;
            let __h297 = cp.disch(&l, h_kj, eq_k)?;
            let all_k = cp.forall_intro(&l, 20, nat, __h297)?;
            let __h298 = cp.use_lemma(range_reduce_congr, congr_s, vec![], vec![(0, nat, vs), (1, nat, vj), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vg), (5, fn_ty, vf)])?;
            cp.mp(
                &l,
                __h298,
                all_k,
            )?
        };

        // Right part `(s + S j)..d`: g agrees with f
        let s_sj = mk_nat_add(cp.arena_mut(), vs, sj);
        let right_eq = {
            let xk = cp.arena_mut().mk_fvar(21, nat);
            let h_kd = mk_nat_lt(cp.arena_mut(), xk, vd);
            let a_kd = cp.assume(h_kd);
            let sj_k = mk_nat_add(cp.arena_mut(), sj, xk);
            // `sj + xk < sj + d = n`:
            let sxk = mk_nat_suc(cp.arena_mut(), xk);
            let __h299 = cp.nat_lt_unfold(&na, xk, vd);
            let sxk_le_d = cp.eq_mp(__h299, a_kd)?;
            let le1 = cp.nat_add_le_add_r(&na, sxk, vd, sj, sxk_le_d)?;
            let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
            let __h300 = cp.nat_add_comm(&na, sxk, sj);
            let __h301 = cp.nat_add_suc_r(&na, sj, xk);
            let lhs_eq = cp.trans_chain(&[
                __h300,
                __h301,
            ])?;
            let __h302 = cp.nat_add_comm(&na, vd, sj);
            let rhs_eq = cp.trans(__h302, a_d)?;
            let __h303 = cp.app2_eq(le_c, lhs_eq, rhs_eq)?;
            let ssjk_le_n = cp.eq_mp(__h303, le1)?;
            let __h304 = cp.nat_lt_unfold(&na, sj_k, vn);
            let sjk_lt_n = cp.eq_mp_rev(__h304, ssjk_le_n)?;
            // `¬(sj + xk = j)`: since `j < S j <= sj + xk`
            let __h305 = cp.nat_lt_succ_le(&na, vj, vj);
            let __h306 = cp.nat_le_refl(&na, vj);
            let j_lt_sj = cp.eq_mp_rev(__h305, __h306)?;
            let __h307 = cp.nat_le_add_r(&na, sj, xk);
            let j_lt_sjk = cp.nat_lt_le_trans(&na, vj, sj, sj_k, j_lt_sj, __h307)?;
            let j_neq_sjk = cp.nat_lt_neq(&na, vj, sj_k, j_lt_sjk)?;
            let sjk_neq_j = {
                let eq_tm = cp.arena_mut().mk_eq_typed(nat, sj_k, vj);
                let __h308 = cp.assume(eq_tm);
                let __h309 = cp.sym(__h308)?;
                let f = cp.not_elim(&l, j_neq_sjk, __h309)?;
                cp.not_intro(&l, eq_tm, f)?
            };
            let __h310 = cp.forall_elim(&l, a_other, sj_k)?;
            let eq_sjk = cp.mp_many(&l, __h310, &[sjk_lt_n, sjk_neq_j])?;
            let assoc_idx = cp.nat_add_assoc(&na, vs, sj, xk);
            let __h311 = cp.sym(assoc_idx)?;
            let __h312 = cp.app_eq(vg, assoc_idx)?;
            let __h313 = cp.app_eq(vf, __h311)?;
            let eq_k = cp.trans_chain(&[
                __h312,
                eq_sjk,
                __h313,
            ])?;
            let __h314 = cp.disch(&l, h_kd, eq_k)?;
            let all_k = cp.forall_intro(&l, 21, nat, __h314)?;
            let __h315 = cp.use_lemma(range_reduce_congr, congr_s, vec![], vec![(0, nat, s_sj), (1, nat, vd), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vg), (5, fn_ty, vf)])?;
            cp.mp(
                &l,
                __h315,
                all_k,
            )?
        };

        let term_a = mk_range_reduce(cp.arena_mut(), tv0, vs, vj, vinit, vop, vf);
        let __h316 = mk_nat_add(cp.arena_mut(), vs, vj);
        let term_b = cp.arena_mut().mk_app(vf, __h316);
        let term_c = mk_range_reduce(cp.arena_mut(), tv0, s_sj, vd, vinit, vop, vf);
        let ab = mk_app2(cp.arena_mut(), vop, term_a, term_b);

        let __h317 = cp.use_lemma(range_reduce_split, split_s, vec![], vec![(0, nat, vs), (1, nat, sj), (2, nat, vd), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vg)])?;
        let split_g = cp.mp(
            &l,
            __h317,
            th_mon,
        )?;
        let __h318 = cp.use_lemma(range_reduce_split, split_s, vec![], vec![(0, nat, vs), (1, nat, sj), (2, nat, vd), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf)])?;
        let split_f = cp.mp(
            &l,
            __h318,
            th_mon,
        )?;
        let suc_g = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, vs), (1, nat, vj), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vg)])?;
        let suc_f = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, vs), (1, nat, vj), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;

        let __h319 = cp.refl(vs)?;
        let __h320 = cp.sym(a_d)?;
        let __h321 = cp.refl(vinit)?;
        let __h322 = cp.refl(vop)?;
        let __h323 = cp.refl(vg)?;
        let __h324 = cp.app2_eq(vop, left_eq, a_atj)?;
        let __h325 = cp.trans(suc_g, __h324)?;
        let __h326 = cp.forall_elim_many(&l, th_assoc, &[term_a, term_b, vv])?;
        let __h327 = cp.sym(__h326)?;
        let __h328 = cp.refl(term_c)?;
        let __h329 = cp.refl(ab)?;
        let __h330 = cp.forall_elim_many(&l, th_comm, &[vv, term_c])?;
        let __h331 = cp.forall_elim_many(&l, th_assoc, &[ab, term_c, vv])?;
        let __h332 = cp.sym(suc_f)?;
        let __h333 = cp.refl(term_c)?;
        let __h334 = cp.refl(vs)?;
        let __h335 = cp.refl(vinit)?;
        let __h336 = cp.refl(vop)?;
        let __h337 = cp.refl(vf)?;
        let __h338 = cp.app2_eq(vop, __h332, __h333)?;
        let __h339 = cp.sym(split_f)?;
        let __h340 = cp.app_many_eq(rr_c, &[__h334, a_d, __h335, __h336, __h337])?;
        let __h341 = cp.trans_chain(&[
                    __h338,
                    __h339,
                    __h340,
                ])?;
        let __h342 = cp.refl(vv)?;
        let __h343 = cp.app_many_eq(rr_c, &[__h319, __h320, __h321, __h322, __h323])?;
        let __h344 = cp.app2_eq(vop, __h325, right_eq)?;
        let __h345 = cp.app2_eq(vop, __h327, __h328)?;
        let __h346 = cp.forall_elim_many(&l, th_assoc, &[ab, vv, term_c])?;
        let __h347 = cp.app2_eq(vop, __h329, __h330)?;
        let __h348 = cp.sym(__h331)?;
        let __h349 = cp.app2_eq(
                vop,
                __h341,
                __h342,
            )?;
        let lhs_to_abc = cp.trans_chain(&[
            __h343,
            split_g,
            __h344,
            // op (op A (op B v)) C -> op (op (op A B) v) C -> op (op A B) (op v C) -> op (op A B) (op C v) -> op (op (op A B) C) v
            __h345,
            __h346,
            __h347,
            __h348,
            __h349,
        ])?;
        let res = cp.exists_elim(&l, ex_d, 15, nat, lhs_to_abc)?;
        cp.disch_many(&l, &[h_cmon, h_jlt, h_atj, h_other], res)
    })?;

    // ------------------------------------------------------------------------
    // 4. SIMD Strip-Mining + Scalar Tail Equivalence (`0 < W`)
    // ------------------------------------------------------------------------
    // `simd_partition_eq`: `0 < W ==> N = (DIV N W) * W + (MOD N W)`
    let simd_partition_eq = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vw = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp = mk_nat_lt(cp.arena_mut(), nz, vw);
        let __h350 = cp.assume(hyp);
        let spec = cp.nat_div_mod_spec(&na, vn, vw, __h350)?;
        let __h351 = cp.conj_r(&l, spec)?;
        cp.disch(&l, hyp, __h351)
    })?;

    // `range_reduce_strips`:
    // `IS_MONOID init op ==> RANGE_REDUCE 0 q init op (λc. RANGE_REDUCE (c * W) W init op f) = RANGE_REDUCE 0 (q * W) init op f`
    let range_reduce_strips = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vq = cp.arena_mut().mk_fvar(0, nat);
        let vw = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vc = cp.arena_mut().mk_fvar(5, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_mon = mk_is_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_mon = cp.assume(h_mon);
        let __h352 = mk_nat_mul(cp.arena_mut(), vc, vw);
        let __h353 = mk_range_reduce(cp.arena_mut(), tv0, __h352, vw, vinit, vop, vf);
        let chunk_fn = mk_lam(
            cp.arena_mut(),
            5,
            nat,
            __h353,
        );
        let rr_c = cp.arena_mut().mk_const(C_RANGE_REDUCE, vec![tv0]);
        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let split_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xb = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let __h354 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h355 = mk_nat_add(cp.arena_mut(), xs, xa);
            let __h356 = mk_range_reduce(cp.arena_mut(), tv0, xs, xa, xi, xo, xf);
            let __h357 = mk_range_reduce(cp.arena_mut(), tv0, __h355, xb, xi, xo, xf);
            let __h358 = mk_range_reduce(cp.arena_mut(), tv0, xs, __h354, xi, xo, xf);
            let __h359 = mk_app2(
                        cp.arena_mut(),
                        xo,
                        __h356,
                        __h357,
                    );
            let __h360 = mk_is_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h361 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h358,
                    __h359,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h360,
                __h361,
            )
        };

        let __h362 = mk_nat_mul(cp.arena_mut(), vq, vw);
        let __h363 = mk_range_reduce(cp.arena_mut(), tv0, nz, vq, vinit, vop, chunk_fn);
        let __h364 = mk_range_reduce(cp.arena_mut(), tv0, nz, __h362, vinit, vop, vf);
        let __h365 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h363,
                __h364,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h365,
        );
        let __h366 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h367 = cp.nat_mul_zero_l(&na, vw);
        let __h368 = cp.refl(nz)?;
        let __h369 = cp.sym(__h367)?;
        let __h370 = cp.refl(vinit)?;
        let __h371 = cp.refl(vop)?;
        let __h372 = cp.refl(vf)?;
        let __h373 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, chunk_fn)])?;
        let __h374 = cp.sym(__h366)?;
        let __h375 = cp.app_many_eq(rr_c, &[__h368, __h369, __h370, __h371, __h372])?;
        let base = cp.trans_chain(&[
            __h373,
            __h374,
            __h375,
        ])?;
        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let __h376 = cp.beta(pred, vk)?;
        let __h377 = cp.assume(pk_app);
        let ih = cp.eq_mp(__h376, __h377)?;
        let kw = mk_nat_mul(cp.arena_mut(), vk, vw);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let __h378 = mk_nat_add(cp.arena_mut(), nz, vk);
        let __h379 = cp.nat_add_zero_l(&na, vk);
        let __h380 = cp.refl(vw)?;
        let __h381 = cp.nat_add_zero_l(&na, kw);
        let __h382 = cp.app2_eq(mul_c, __h379, __h380)?;
        let __h383 = cp.sym(__h381)?;
        let __h384 = cp.trans(
                        __h382,
                        __h383,
                    )?;
        let __h385 = cp.refl(vw)?;
        let __h386 = cp.refl(vinit)?;
        let __h387 = cp.refl(vop)?;
        let __h388 = cp.refl(vf)?;
        let __h389 = cp.beta(chunk_fn, __h378)?;
        let __h390 = cp.app_many_eq(
                rr_c,
                &[
                    __h384,
                    __h385,
                    __h386,
                    __h387,
                    __h388,
                ],
            )?;
        let chunk_k_eq = cp.trans_chain(&[
            __h389,
            __h390,
        ])?;
        let __h391 = cp.use_lemma(range_reduce_split, split_s, vec![], vec![(0, nat, nz), (1, nat, kw), (2, nat, vw), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf)])?;
        let split_kw = cp.mp(
            &l,
            __h391,
            a_mon,
        )?;
        let __h392 = cp.nat_mul_suc_l(&na, vk, vw);
        let __h393 = cp.nat_add_comm(&na, kw, vw);
        let __h394 = cp.sym(__h392)?;
        let len_eq = cp.trans(__h393, __h394)?;
        let __h395 = cp.refl(nz)?;
        let __h396 = cp.refl(vinit)?;
        let __h397 = cp.refl(vop)?;
        let __h398 = cp.refl(vf)?;
        let __h399 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, nz), (1, nat, vk), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, chunk_fn)])?;
        let __h400 = cp.app2_eq(vop, ih, chunk_k_eq)?;
        let __h401 = cp.sym(split_kw)?;
        let __h402 = cp.app_many_eq(rr_c, &[__h395, len_eq, __h396, __h397, __h398])?;
        let res = cp.trans_chain(&[
            __h399,
            __h400,
            __h401,
            __h402,
        ])?;
        let __h403 = cp.beta(pred, sk)?;
        let psk = cp.eq_mp_rev(__h403, res)?;
        let __h404 = cp.disch(&l, pk_app, psk)?;
        let step = cp.forall_intro(&l, 10, nat, __h404)?;
        let all_q = cp.nat_ind(&na.nl, pred, base, step)?;
        let eq = cp.forall_elim(&l, all_q, vq)?;
        cp.disch(&l, h_mon, eq)
    })?;

    // `simd_map_equiv`: `0 < W ==> SIMD_MAP N W f = PAR_MAP N f`
    let simd_map_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let opt0 = ty_option(cp.arena_mut(), tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vw = cp.arena_mut().mk_fvar(1, nat);
        let vf = cp.arena_mut().mk_fvar(2, fn_ty);
        let vi = cp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let hyp = mk_nat_lt(cp.arena_mut(), nz, vw);
        let a_hyp = cp.assume(hyp);
        let __h405 = cp.nat_div_mod_spec(&na, vn, vw, a_hyp)?;
        let n_eq_part = cp.conj_r(&l, __h405)?;
        let __h406 = cp.nat_div_mod_spec(&na, vi, vw, a_hyp)?;
        let i_eq_lane = cp.conj_r(&l, __h406)?;

        let __h407 = mk_nat_div(cp.arena_mut(), vn, vw);
        let vec_end = mk_nat_mul(cp.arena_mut(), __h407, vw);
        let __h408 = mk_nat_mod(cp.arena_mut(), vn, vw);
        let full_end = mk_nat_add(cp.arena_mut(), vec_end, __h408);
        let __h409 = mk_nat_div(cp.arena_mut(), vi, vw);
        let __h410 = mk_nat_mul(cp.arena_mut(), __h409, vw);
        let __h411 = mk_nat_mod(cp.arena_mut(), vi, vw);
        let lane_idx = mk_nat_add(cp.arena_mut(), __h410, __h411);
        let __h412 = cp.arena_mut().mk_app(vf, vi);
        let some_fi = mk_some(cp.arena_mut(), tv0, __h412);
        let __h413 = cp.arena_mut().mk_app(vf, lane_idx);
        let some_fl = mk_some(cp.arena_mut(), tv0, __h413);
        let none0 = mk_none(cp.arena_mut(), tv0);
        let __h414 = mk_nat_lt(cp.arena_mut(), vi, full_end);
        let tail_br = mk_c_cond(cp.arena_mut(), opt0, __h414, some_fi, none0);
        let __h415 = mk_simd_map(cp.arena_mut(), tv0, vn, vw, vf);
        let lhs_app = cp.arena_mut().mk_app(__h415, vi);

        let __h416 = mk_nat_lt(cp.arena_mut(), vi, vec_end);
        let __h417 = mk_c_cond(cp.arena_mut(), opt0, __h416, some_fl, tail_br);
        let __h418 = cp.arena_mut().mk_eq_typed(opt0, lhs_app, __h417);
        let u_simd = cp.ref_thm(
            simd_map_unfold,
            __h418,
        );
        let pm_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xf = cp.arena_mut().mk_fvar(1, fn_ty);
            let xi = cp.arena_mut().mk_fvar(2, nat);
            let __h419 = mk_par_map(cp.arena_mut(), tv0, xn, xf);
            let __h420 = cp.arena_mut().mk_app(xf, xi);
            let __h421 = mk_nat_lt(cp.arena_mut(), xi, xn);
            let __h422 = mk_some(cp.arena_mut(), tv0, __h420);
            let __h423 = cp.arena_mut().mk_app(__h419, xi);
            let __h424 = mk_c_cond(cp.arena_mut(), opt0, __h421, __h422, none0);
            cp.arena_mut().mk_eq_typed(
                opt0,
                __h423,
                __h424,
            )
        };
        let u_pm = cp.use_lemma(par_map_unfold, pm_u_s, vec![], vec![(0, nat, vn), (1, fn_ty, vf), (2, nat, vi)])?;

        let cond_o = cp.arena_mut().mk_const(C_COND, vec![opt0]);
        let some_c = cp.arena_mut().mk_const(C_SOME, vec![tv0]);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let p_vec = mk_nat_lt(cp.arena_mut(), vi, vec_end);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let p_t = cp.arena_mut().mk_eq_typed(b, p_vec, ct);
        let p_f = cp.arena_mut().mk_eq_typed(b, p_vec, cf);
        let cases = cp.bool_cases(&l, p_vec);

        let br_t = {
            let a_t = cp.assume(p_t);
            let __h425 = cp.truth(&l);
            let i_lt_ve = cp.eq_mp_rev(a_t, __h425)?;
            let ve_le_n = cp.nat_div_mul_le(&na, vn, vw, a_hyp)?;
            let i_lt_n = cp.nat_lt_le_trans(&na, vi, vec_end, vn, i_lt_ve, ve_le_n)?;
            let __h426 = cp.refl(some_fl)?;
            let __h427 = cp.refl(tail_br)?;
            let __h428 = cp.sym(i_eq_lane)?;
            let __h429 = cp.app_eq(vf, __h428)?;
            let __h430 = cp.cond_true(&l, opt0, some_fi, none0)?;
            let __h431 = cp.eq_to_true(&l, i_lt_n);
            let __h432 = cp.sym(__h431)?;
            let __h433 = cp.refl(some_fi)?;
            let __h434 = cp.refl(none0)?;
            let __h435 = cp.app_many_eq(cond_o, &[a_t, __h426, __h427])?;
            let __h436 = cp.cond_true(&l, opt0, some_fl, tail_br)?;
            let __h437 = cp.app_eq(some_c, __h429)?;
            let __h438 = cp.sym(__h430)?;
            let __h439 = cp.app_many_eq(cond_o, &[__h432, __h433, __h434])?;
            let __h440 = cp.sym(u_pm)?;
            let eq = cp.trans_chain(&[
                u_simd,
                __h435,
                __h436,
                __h437,
                __h438,
                __h439,
                __h440,
            ])?;
            cp.disch(&l, p_t, eq)?
        };
        let br_f = {
            let a_f = cp.assume(p_f);
            let __h441 = cp.refl(some_fl)?;
            let __h442 = cp.refl(tail_br)?;
            let __h443 = cp.refl(vi)?;
            let __h444 = cp.sym(n_eq_part)?;
            let __h445 = cp.app2_eq(lt_c, __h443, __h444)?;
            let __h446 = cp.refl(some_fi)?;
            let __h447 = cp.refl(none0)?;
            let __h448 = cp.app_many_eq(cond_o, &[a_f, __h441, __h442])?;
            let __h449 = cp.cond_false(&l, opt0, some_fl, tail_br)?;
            let __h450 = cp.app_many_eq(cond_o, &[__h445, __h446, __h447])?;
            let __h451 = cp.sym(u_pm)?;
            let eq = cp.trans_chain(&[
                u_simd,
                __h448,
                __h449,
                __h450,
                __h451,
            ])?;
            cp.disch(&l, p_f, eq)?
        };
        let pw = cp.or_elim(&l, cases, br_t, br_f)?;
        let __h452 = mk_simd_map(cp.arena_mut(), tv0, vn, vw, vf);
        let __h453 = mk_par_map(cp.arena_mut(), tv0, vn, vf);
        let fn_eq = cp.fun_ext_from_pointwise(
            nat,
            opt0,
            3,
            __h452,
            __h453,
            pw,
        )?;
        cp.disch(&l, hyp, fn_eq)
    })?;

    // `simd_reduce_equiv`: `0 < W ==> IS_MONOID init op ==> SIMD_REDUCE N W init op f = PAR_REDUCE N init op f`
    let simd_reduce_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vw = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vc = cp.arena_mut().mk_fvar(5, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vw);
        let h_mon = mk_is_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_pos = cp.assume(h_pos);
        let a_mon = cp.assume(h_mon);

        let q = mk_nat_div(cp.arena_mut(), vn, vw);
        let r = mk_nat_mod(cp.arena_mut(), vn, vw);
        let qw = mk_nat_mul(cp.arena_mut(), q, vw);
        let __h454 = mk_nat_mul(cp.arena_mut(), vc, vw);
        let __h455 = mk_range_reduce(cp.arena_mut(), tv0, __h454, vw, vinit, vop, vf);
        let chunk_fn = mk_lam(cp.arena_mut(), 5, nat, __h455);
        let __h456 = mk_range_reduce(cp.arena_mut(), tv0, nz, q, vinit, vop, chunk_fn);
        let __h457 = mk_range_reduce(cp.arena_mut(), tv0, qw, r, vinit, vop, vf);
        let __h458 = mk_simd_reduce(cp.arena_mut(), tv0, vn, vw, vinit, vop, vf);
        let __h459 = mk_app2(
                    cp.arena_mut(),
                    vop,
                    __h456,
                    __h457,
                );
        let __h460 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h458,
                __h459,
            );
        let u_simd = cp.ref_thm(
            simd_reduce_unfold,
            __h460,
        );
        let strips_s = {
            let xq = cp.arena_mut().mk_fvar(0, nat);
            let xw = cp.arena_mut().mk_fvar(1, nat);
            let xi = cp.arena_mut().mk_fvar(2, tv0);
            let xo = cp.arena_mut().mk_fvar(3, op_ty);
            let xf = cp.arena_mut().mk_fvar(4, fn_ty);
            let __h461 = mk_nat_mul(cp.arena_mut(), vc, xw);
            let __h462 = mk_range_reduce(cp.arena_mut(), tv0, __h461, xw, xi, xo, xf);
            let cf = mk_lam(cp.arena_mut(), 5, nat, __h462);
            let __h463 = mk_nat_mul(cp.arena_mut(), xq, xw);
            let __h464 = mk_range_reduce(cp.arena_mut(), tv0, nz, xq, xi, xo, cf);
            let __h465 = mk_range_reduce(cp.arena_mut(), tv0, nz, __h463, xi, xo, xf);
            let __h466 = mk_is_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h467 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h464,
                    __h465,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h466,
                __h467,
            )
        };
        let __h468 = cp.use_lemma(range_reduce_strips, strips_s, vec![], vec![(0, nat, q), (1, nat, vw), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let s_strips = cp.mp(
            &l,
            __h468,
            a_mon,
        )?;
        let rr_c = cp.arena_mut().mk_const(C_RANGE_REDUCE, vec![tv0]);
        let __h469 = cp.nat_add_zero_l(&na, qw);
        let __h470 = cp.sym(__h469)?;
        let __h471 = cp.refl(r)?;
        let __h472 = cp.refl(vinit)?;
        let __h473 = cp.refl(vop)?;
        let __h474 = cp.refl(vf)?;
        let s_tail = cp.app_many_eq(rr_c, &[__h470, __h471, __h472, __h473, __h474])?;
        let split_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xb = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let __h475 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h476 = mk_nat_add(cp.arena_mut(), xs, xa);
            let __h477 = mk_range_reduce(cp.arena_mut(), tv0, xs, xa, xi, xo, xf);
            let __h478 = mk_range_reduce(cp.arena_mut(), tv0, __h476, xb, xi, xo, xf);
            let __h479 = mk_range_reduce(cp.arena_mut(), tv0, xs, __h475, xi, xo, xf);
            let __h480 = mk_app2(
                        cp.arena_mut(),
                        xo,
                        __h477,
                        __h478,
                    );
            let __h481 = mk_is_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h482 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h479,
                    __h480,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h481,
                __h482,
            )
        };
        let __h483 = cp.use_lemma(range_reduce_split, split_s, vec![], vec![(0, nat, nz), (1, nat, qw), (2, nat, r), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf)])?;
        let s_split = cp.mp(
            &l,
            __h483,
            a_mon,
        )?;
        let __h484 = cp.nat_div_mod_spec(&na, vn, vw, a_pos)?;
        let n_eq = cp.conj_r(&l, __h484)?;
        let pr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xi = cp.arena_mut().mk_fvar(1, tv0);
            let xo = cp.arena_mut().mk_fvar(2, op_ty);
            let xf = cp.arena_mut().mk_fvar(3, fn_ty);
            let __h485 = mk_par_reduce(cp.arena_mut(), tv0, xn, xi, xo, xf);
            let __h486 = mk_range_reduce(cp.arena_mut(), tv0, nz, xn, xi, xo, xf);
            cp.arena_mut().mk_eq_typed(tv0, __h485, __h486)
        };
        let u_pr = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, vn), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, vf)])?;
        let __h487 = cp.refl(nz)?;
        let __h488 = cp.sym(n_eq)?;
        let __h489 = cp.refl(vinit)?;
        let __h490 = cp.refl(vop)?;
        let __h491 = cp.refl(vf)?;
        let __h492 = cp.app2_eq(vop, s_strips, s_tail)?;
        let __h493 = cp.sym(s_split)?;
        let __h494 = cp.app_many_eq(rr_c, &[__h487, __h488, __h489, __h490, __h491])?;
        let __h495 = cp.sym(u_pr)?;
        let eq = cp.trans_chain(&[
            u_simd,
            __h492,
            __h493,
            __h494,
            __h495,
        ])?;
        cp.disch_many(&l, &[h_pos, h_mon], eq)
    })?;

    // ------------------------------------------------------------------------
    // 5. Disjoint CPU Slice Partitioning + Associative Merge (`0 < C`)
    // ------------------------------------------------------------------------
    let build_cpu_bound_u_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let xn = a.mk_fvar(0, nat);
        let xc = a.mk_fvar(1, nat);
        let xk = a.mk_fvar(2, nat);
        let __h496 = mk_nat_mul(a, xk, xn);
        let __h497 = mk_cpu_slice_bound(a, xn, xc, xk);
        let __h498 = mk_nat_div(a, __h496, xc);
        a.mk_eq_typed(nat, __h497, __h498)
    };

    // `cpu_slice_bound_zero`: `0 < C ==> CPU_SLICE_BOUND N C 0 = 0`
    let cpu_slice_bound_zero = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp = mk_nat_lt(cp.arena_mut(), nz, vc);
        let a_hyp = cp.assume(hyp);
        let u_s = build_cpu_bound_u_s(cp.arena_mut());
        let u = cp.use_lemma(cpu_slice_bound_unfold, u_s, vec![], vec![(0, nat, vn), (1, nat, vc), (2, nat, nz)])?;
        let div_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_DIV);
        let __h499 = cp.nat_mul_zero_l(&na, vn);
        let __h500 = cp.refl(vc)?;
        let eq_0n = cp.app2_eq(div_c, __h499, __h500)?;
        let __h501 = mk_nat_mul(cp.arena_mut(), nz, vc);
        let __h502 = cp.nat_add_zero_r(&na, __h501);
        let __h503 = cp.nat_mul_zero_l(&na, vc);
        let __h504 = cp.trans(__h502, __h503)?;
        let z_eq = cp.sym(__h504)?;
        let __h505 = cp.nat_div_mod_unique(&na, nz, vc, nz, nz, a_hyp, a_hyp, z_eq)?;
        let d0 = cp.conj_l(&l, __h505)?;
        let __h506 = cp.trans_chain(&[u, eq_0n, d0])?;
        cp.disch(&l, hyp, __h506)
    })?;

    // `cpu_slice_bound_full`: `0 < C ==> CPU_SLICE_BOUND N C C = N`
    let cpu_slice_bound_full = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp = mk_nat_lt(cp.arena_mut(), nz, vc);
        let a_hyp = cp.assume(hyp);
        let u_s = build_cpu_bound_u_s(cp.arena_mut());
        let u = cp.use_lemma(cpu_slice_bound_unfold, u_s, vec![], vec![(0, nat, vn), (1, nat, vc), (2, nat, vc)])?;
        let __h507 = mk_nat_mul(cp.arena_mut(), vn, vc);
        let __h508 = cp.nat_add_zero_r(&na, __h507);
        let __h509 = cp.nat_mul_comm(&na, vc, vn);
        let __h510 = cp.sym(__h508)?;
        let cn_eq = cp.trans(
            __h509,
            __h510,
        )?;
        let __h511 = mk_nat_mul(cp.arena_mut(), vc, vn);
        let __h512 = cp.nat_div_mod_unique(&na, __h511, vc, vn, nz, a_hyp, a_hyp, cn_eq)?;
        let dm = cp.conj_l(&l, __h512)?;
        let __h513 = cp.trans(u, dm)?;
        cp.disch(&l, hyp, __h513)
    })?;

    // `cpu_slice_bound_mono`: `0 < C ==> k1 <= k2 ==> CPU_SLICE_BOUND N C k1 <= CPU_SLICE_BOUND N C k2`
    let cpu_slice_bound_mono = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let vk1 = cp.arena_mut().mk_fvar(2, nat);
        let vk2 = cp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vc);
        let h_le = mk_nat_le(cp.arena_mut(), vk1, vk2);
        let a_pos = cp.assume(h_pos);
        let a_le = cp.assume(h_le);

        let m_le = cp.nat_mul_le_mul_r(&na, vk1, vk2, vn, a_le)?;
        let dm_s = {
            let xa = cp.arena_mut().mk_fvar(0, nat);
            let xb = cp.arena_mut().mk_fvar(1, nat);
            let xc = cp.arena_mut().mk_fvar(2, nat);
            let __h514 = mk_nat_div(cp.arena_mut(), xa, xc);
            let __h515 = mk_nat_div(cp.arena_mut(), xb, xc);
            let __h516 = mk_nat_le(cp.arena_mut(), xa, xb);
            let __h517 = mk_nat_le(cp.arena_mut(), __h514, __h515);
            let __h518 = mk_nat_lt(cp.arena_mut(), nz, xc);
            let __h519 = mk_c_imp(cp.arena_mut(), __h516, __h517);
            mk_c_imp(
                cp.arena_mut(),
                __h518,
                __h519,
            )
        };
        let __h520 = vec![(0, nat, mk_nat_mul(cp.arena_mut(), vk1, vn)), (1, nat, mk_nat_mul(cp.arena_mut(), vk2, vn)), (2, nat, vc)];
        let __h521 = cp.use_lemma(nat_div_mono, dm_s, vec![], __h520)?;
        let d_le = cp.mp_many(
            &l,
            __h521,
            &[a_pos, m_le],
        )?;
        let u_s = build_cpu_bound_u_s(cp.arena_mut());
        let u1 = cp.use_lemma(cpu_slice_bound_unfold, u_s, vec![], vec![(0, nat, vn), (1, nat, vc), (2, nat, vk1)])?;
        let u2 = cp.use_lemma(cpu_slice_bound_unfold, u_s, vec![], vec![(0, nat, vn), (1, nat, vc), (2, nat, vk2)])?;
        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let __h522 = cp.app2_eq(le_c, u1, u2)?;
        let res = cp.eq_mp_rev(__h522, d_le)?;
        cp.disch_many(&l, &[h_pos, h_le], res)
    })?;

    // `cpu_slices_disjoint`:
    // `0 < C ==> c1 < c2 ==> (bound N C c1 <= i ∧ i < bound N C (S c1)) ==> (bound N C c2 <= j ∧ j < bound N C (S c2)) ==> ¬(i = j)`
    let cpu_slices_disjoint = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let vc1 = cp.arena_mut().mk_fvar(2, nat);
        let vc2 = cp.arena_mut().mk_fvar(3, nat);
        let vi = cp.arena_mut().mk_fvar(4, nat);
        let vj = cp.arena_mut().mk_fvar(5, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let sc1 = mk_nat_suc(cp.arena_mut(), vc1);
        let sc2 = mk_nat_suc(cp.arena_mut(), vc2);

        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vc);
        let h_c12 = mk_nat_lt(cp.arena_mut(), vc1, vc2);
        let b_c1 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vc1);
        let b_sc1 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, sc1);
        let b_c2 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vc2);
        let b_sc2 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, sc2);
        let __h523 = mk_nat_le(cp.arena_mut(), b_c1, vi);
        let __h524 = mk_nat_lt(cp.arena_mut(), vi, b_sc1);
        let h_i = mk_c_and(cp.arena_mut(), __h523, __h524);
        let __h525 = mk_nat_le(cp.arena_mut(), b_c2, vj);
        let __h526 = mk_nat_lt(cp.arena_mut(), vj, b_sc2);
        let h_j = mk_c_and(cp.arena_mut(), __h525, __h526);

        let a_pos = cp.assume(h_pos);
        let a_c12 = cp.assume(h_c12);
        let __h527 = cp.assume(h_i);
        let i_lt_bsc1 = cp.conj_r(&l, __h527)?;
        let __h528 = cp.assume(h_j);
        let bc2_le_j = cp.conj_l(&l, __h528)?;

        let __h529 = cp.nat_lt_unfold(&na, vc1, vc2);
        let sc1_le_c2 = cp.eq_mp(__h529, a_c12)?;
        let mono_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xc = cp.arena_mut().mk_fvar(1, nat);
            let x1 = cp.arena_mut().mk_fvar(2, nat);
            let x2 = cp.arena_mut().mk_fvar(3, nat);
            let __h530 = mk_cpu_slice_bound(cp.arena_mut(), xn, xc, x1);
            let __h531 = mk_cpu_slice_bound(cp.arena_mut(), xn, xc, x2);
            let __h532 = mk_nat_le(cp.arena_mut(), x1, x2);
            let __h533 = mk_nat_le(cp.arena_mut(), __h530, __h531);
            let __h534 = mk_nat_lt(cp.arena_mut(), nz, xc);
            let __h535 = mk_c_imp(cp.arena_mut(), __h532, __h533);
            mk_c_imp(
                cp.arena_mut(),
                __h534,
                __h535,
            )
        };
        let __h536 = cp.use_lemma(cpu_slice_bound_mono, mono_s, vec![], vec![(0, nat, vn), (1, nat, vc), (2, nat, sc1), (3, nat, vc2)])?;
        let bsc1_le_bc2 = cp.mp_many(
            &l,
            __h536,
            &[a_pos, sc1_le_c2],
        )?;
        let i_lt_bc2 = cp.nat_lt_le_trans(&na, vi, b_sc1, b_c2, i_lt_bsc1, bsc1_le_bc2)?;
        let i_lt_j = cp.nat_lt_le_trans(&na, vi, b_c2, vj, i_lt_bc2, bc2_le_j)?;
        let neq = cp.nat_lt_neq(&na, vi, vj, i_lt_j)?;
        cp.disch_many(&l, &[h_pos, h_c12, h_i, h_j], neq)
    })?;

    // `cpu_slices_cover`:
    // `0 < C ==> i < N ==> ∃k. k < C ∧ CPU_SLICE_BOUND N C k <= i ∧ i < CPU_SLICE_BOUND N C (S k)`
    let cpu_slices_cover = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let vi = cp.arena_mut().mk_fvar(2, nat);
        let vm = cp.arena_mut().mk_fvar(3, nat);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vc);
        let h_ilt = mk_nat_lt(cp.arena_mut(), vi, vn);
        let a_pos = cp.assume(h_pos);
        let a_ilt = cp.assume(h_ilt);

        let mk_slice_prop = |a: &mut HolArena, bound_m: TermId, k_tm: TermId| -> TermId {
            let __h537 = mk_cpu_slice_bound(a, vn, vc, k_tm);
            let __h538 = mk_nat_suc(a, k_tm);
            let __h539 = mk_cpu_slice_bound(a, vn, vc, __h538);
            let __h540 = mk_nat_le(a, __h537, vi);
            let __h541 = mk_nat_lt(a, vi, __h539);
            let __h542 = mk_nat_lt(a, k_tm, bound_m);
            let __h543 = mk_c_and(
                    a,
                    __h540,
                    __h541,
                );
            mk_c_and(
                a,
                __h542,
                __h543,
            )
        };

        // Prove by induction on `m`: `i < bound m ==> ∃k. k < m ∧ bound k <= i ∧ i < bound (S k)`
        let __h544 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vm);
        let __h545 = mk_slice_prop(cp.arena_mut(), vm, vk);
        let __h546 = mk_nat_lt(cp.arena_mut(), vi, __h544);
        let __h547 = mk_c_exists(cp.arena_mut(), 4, nat, __h545);
        let __h548 = mk_c_imp(
                cp.arena_mut(),
                __h546,
                __h547,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            3,
            nat,
            __h548,
        );
        let __h549 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, nz);
        let __h550 = mk_nat_lt(cp.arena_mut(), nz, vc);
        let __h551 = cp.arena_mut().mk_eq_typed(nat, __h549, nz);
        let bz_s = mk_c_imp(cp.arena_mut(), __h550, __h551);
        let __h552 = cp.ref_thm(cpu_slice_bound_zero, bz_s);
        let b0_eq = cp.mp(&l, __h552, a_pos)?;
        let nlt0_s = {
            let xa = cp.arena_mut().mk_fvar(0, nat);
            let __h553 = mk_nat_lt(cp.arena_mut(), xa, nz);
            mk_c_not(cp.arena_mut(), __h553)
        };
        let base = {
            let __h554 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, nz);
            let h0 = mk_nat_lt(cp.arena_mut(), vi, __h554);
            let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
            let __h555 = cp.refl(vi)?;
            let __h556 = cp.app2_eq(lt_c, __h555, b0_eq)?;
            let __h557 = cp.assume(h0);
            let i_lt_0 = cp.eq_mp(__h556, __h557)?;
            let __h558 = cp.use_lemma(nat_not_lt_zero, nlt0_s, vec![], vec![(0, nat, vi)])?;
            let f = cp.not_elim(&l, __h558, i_lt_0)?;
            let __h559 = mk_slice_prop(cp.arena_mut(), nz, vk);
            let ex0 = mk_c_exists(cp.arena_mut(), 4, nat, __h559);
            let __h560 = cp.false_elim(&l, f, ex0)?;
            cp.disch(&l, h0, __h560)?
        };
        let vj = cp.arena_mut().mk_fvar(10, nat);
        let sj = mk_nat_suc(cp.arena_mut(), vj);
        let pj_app = cp.arena_mut().mk_app(pred, vj);
        let __h561 = cp.beta(pred, vj)?;
        let __h562 = cp.assume(pj_app);
        let ih = cp.eq_mp(__h561, __h562)?;
        let b_j = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vj);
        let b_sj = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, sj);
        let h_isj = mk_nat_lt(cp.arena_mut(), vi, b_sj);
        let a_isj = cp.assume(h_isj);
        let __h563 = mk_slice_prop(cp.arena_mut(), sj, vk);
        let ex_pred_sj = mk_lam(cp.arena_mut(), 4, nat, __h563);

        let test_lt = mk_nat_lt(cp.arena_mut(), vi, b_j);
        let em = cp.excluded_middle(&l, test_lt);
        let br_lt = {
            let a_lt = cp.assume(test_lt);
            let ex_j = cp.mp(&l, ih, a_lt)?;
            let hyp_k = mk_slice_prop(cp.arena_mut(), vj, vk);
            let a_k = cp.assume(hyp_k);
            let k_lt_j = cp.conj_l(&l, a_k)?;
            let bounds = cp.conj_r(&l, a_k)?;
            let __h564 = cp.nat_le_refl(&na, vj);
            let __h565 = cp.nat_le_suc_r(&na, vj, vj, __h564)?;
            let k_lt_sj = cp.nat_lt_le_trans(&na, vk, vj, sj, k_lt_j, __h565)?;
            let __h566 = cp.conj(&l, k_lt_sj, bounds)?;
            let wit = cp.exists_intro(&l, nat, ex_pred_sj, vk, __h566)?;
            let el = cp.exists_elim(&l, ex_j, 4, nat, wit)?;
            cp.disch(&l, test_lt, el)?
        };
        let br_ge = {
            let nlt = mk_c_not(cp.arena_mut(), test_lt);
            let a_nlt = cp.assume(nlt);
            // From `¬(i < b_j)` derive `b_j <= i` via `excluded_middle(b_j <= i)` + `nat_not_le_iff_lt`
            let ge_tm = mk_nat_le(cp.arena_mut(), b_j, vi);
            let em2 = cp.excluded_middle(&l, ge_tm);
            let __h567 = cp.assume(ge_tm);
            let g_yes = cp.disch(&l, ge_tm, __h567)?;
            let g_no = {
                let nge = mk_c_not(cp.arena_mut(), ge_tm);
                let __h568 = cp.nat_not_le_iff_lt(&na, b_j, vi);
                let __h569 = cp.assume(nge);
                let i_lt_bj = cp.eq_mp(__h568, __h569)?;
                let f = cp.not_elim(&l, a_nlt, i_lt_bj)?;
                let __h570 = cp.false_elim(&l, f, ge_tm)?;
                cp.disch(&l, nge, __h570)?
            };
            let bj_le_i = cp.or_elim(&l, em2, g_yes, g_no)?;
            let __h571 = cp.nat_lt_succ_le(&na, vj, vj);
            let __h572 = cp.nat_le_refl(&na, vj);
            let j_lt_sj = cp.eq_mp_rev(__h571, __h572)?;
            let __h573 = cp.conj(&l, bj_le_i, a_isj)?;
            let __h574 = cp.conj(&l, j_lt_sj, __h573)?;
            let wit = cp.exists_intro(&l, nat, ex_pred_sj, vj, __h574)?;
            cp.disch(&l, nlt, wit)?
        };
        let ex_sj = cp.or_elim(&l, em, br_lt, br_ge)?;
        let __h575 = cp.beta(pred, sj)?;
        let __h576 = cp.disch(&l, h_isj, ex_sj)?;
        let psj = cp.eq_mp_rev(__h575, __h576)?;
        let __h577 = cp.disch(&l, pj_app, psj)?;
        let step = cp.forall_intro(&l, 10, nat, __h577)?;
        let all_m = cp.nat_ind(&na.nl, pred, base, step)?;

        // Instantiate at `m = C` using `bound N C C = N`
        let __h578 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vc);
        let __h579 = mk_nat_lt(cp.arena_mut(), nz, vc);
        let __h580 = cp.arena_mut().mk_eq_typed(nat, __h578, vn);
        let bf_s = mk_c_imp(cp.arena_mut(), __h579, __h580);
        let __h581 = cp.ref_thm(cpu_slice_bound_full, bf_s);
        let bc_eq_n = cp.mp(&l, __h581, a_pos)?;
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let __h582 = cp.refl(vi)?;
        let __h583 = cp.app2_eq(lt_c, __h582, bc_eq_n)?;
        let i_lt_bc = cp.eq_mp_rev(__h583, a_ilt)?;
        let __h584 = cp.forall_elim(&l, all_m, vc)?;
        let res = cp.mp(&l, __h584, i_lt_bc)?;
        cp.disch_many(&l, &[h_pos, h_ilt], res)
    })?;

    // `cpu_slices_reduce_equiv`:
    // `0 < C ==> IS_MONOID init op ==> CPU_SLICES_REDUCE N C init op f = PAR_REDUCE N init op f`
    let cpu_slices_reduce_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vk = cp.arena_mut().mk_fvar(5, nat);
        let vm = cp.arena_mut().mk_fvar(6, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vc);
        let h_mon = mk_is_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_pos = cp.assume(h_pos);
        let a_mon = cp.assume(h_mon);

        let __h585 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vk);
        let __h586 = mk_cpu_slice_len(cp.arena_mut(), vn, vc, vk);
        let __h587 = mk_range_reduce(
                cp.arena_mut(),
                tv0,
                __h585,
                __h586,
                vinit,
                vop,
                vf,
            );
        let slice_fn = mk_lam(
            cp.arena_mut(),
            5,
            nat,
            __h587,
        );
        let rr_c = cp.arena_mut().mk_const(C_RANGE_REDUCE, vec![tv0]);
        let bnd_c = cp.arena_mut().mk_const0(C_CPU_SLICE_BOUND);
        let len_c = cp.arena_mut().mk_const0(C_CPU_SLICE_LEN);
        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let split_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xb = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let __h588 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h589 = mk_nat_add(cp.arena_mut(), xs, xa);
            let __h590 = mk_range_reduce(cp.arena_mut(), tv0, xs, xa, xi, xo, xf);
            let __h591 = mk_range_reduce(cp.arena_mut(), tv0, __h589, xb, xi, xo, xf);
            let __h592 = mk_range_reduce(cp.arena_mut(), tv0, xs, __h588, xi, xo, xf);
            let __h593 = mk_app2(
                        cp.arena_mut(),
                        xo,
                        __h590,
                        __h591,
                    );
            let __h594 = mk_is_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h595 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h592,
                    __h593,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h594,
                __h595,
            )
        };

        // Induction on `m`: `RANGE_REDUCE 0 m init op slice_fn = RANGE_REDUCE 0 (bound N C m) init op f`
        let __h596 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vm);
        let __h597 = mk_range_reduce(cp.arena_mut(), tv0, nz, vm, vinit, vop, slice_fn);
        let __h598 = mk_range_reduce(cp.arena_mut(), tv0, nz, __h596, vinit, vop, vf);
        let __h599 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h597,
                __h598,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            6,
            nat,
            __h599,
        );
        let __h600 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, nz);
        let __h601 = mk_nat_lt(cp.arena_mut(), nz, vc);
        let __h602 = cp.arena_mut().mk_eq_typed(nat, __h600, nz);
        let bz_s = mk_c_imp(cp.arena_mut(), __h601, __h602);
        let __h603 = cp.ref_thm(cpu_slice_bound_zero, bz_s);
        let b0_eq = cp.mp(&l, __h603, a_pos)?;
        let __h604 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h605 = cp.refl(nz)?;
        let __h606 = cp.sym(b0_eq)?;
        let __h607 = cp.refl(vinit)?;
        let __h608 = cp.refl(vop)?;
        let __h609 = cp.refl(vf)?;
        let __h610 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, slice_fn)])?;
        let __h611 = cp.sym(__h604)?;
        let __h612 = cp.app_many_eq(rr_c, &[__h605, __h606, __h607, __h608, __h609])?;
        let base = cp.trans_chain(&[
            __h610,
            __h611,
            __h612,
        ])?;

        let vj = cp.arena_mut().mk_fvar(10, nat);
        let sj = mk_nat_suc(cp.arena_mut(), vj);
        let pj_app = cp.arena_mut().mk_app(pred, vj);
        let __h613 = cp.beta(pred, vj)?;
        let __h614 = cp.assume(pj_app);
        let ih = cp.eq_mp(__h613, __h614)?;
        let lo = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vj);
        let hi = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, sj);
        let slen = mk_cpu_slice_len(cp.arena_mut(), vn, vc, vj);
        let slen_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xc = cp.arena_mut().mk_fvar(1, nat);
            let xk = cp.arena_mut().mk_fvar(2, nat);
            let __h615 = mk_nat_suc(cp.arena_mut(), xk);
            let __h616 = mk_cpu_slice_bound(cp.arena_mut(), xn, xc, __h615);
            let __h617 = mk_cpu_slice_bound(cp.arena_mut(), xn, xc, xk);
            let __h618 = mk_cpu_slice_len(cp.arena_mut(), xn, xc, xk);
            let __h619 = mk_nat_sub(cp.arena_mut(), __h616, __h617);
            cp.arena_mut().mk_eq_typed(nat, __h618, __h619)
        };
        let slen_u = cp.use_lemma(cpu_slice_len_unfold, slen_u_s, vec![], vec![(0, nat, vn), (1, nat, vc), (2, nat, vj)])?;

        let mono_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xc = cp.arena_mut().mk_fvar(1, nat);
            let x1 = cp.arena_mut().mk_fvar(2, nat);
            let x2 = cp.arena_mut().mk_fvar(3, nat);
            let __h620 = mk_cpu_slice_bound(cp.arena_mut(), xn, xc, x1);
            let __h621 = mk_cpu_slice_bound(cp.arena_mut(), xn, xc, x2);
            let __h622 = mk_nat_le(cp.arena_mut(), x1, x2);
            let __h623 = mk_nat_le(cp.arena_mut(), __h620, __h621);
            let __h624 = mk_nat_lt(cp.arena_mut(), nz, xc);
            let __h625 = mk_c_imp(cp.arena_mut(), __h622, __h623);
            mk_c_imp(
                cp.arena_mut(),
                __h624,
                __h625,
            )
        };
        let __h626 = cp.nat_le_refl(&na, vj);
        let j_le_sj = cp.nat_le_suc_r(&na, vj, vj, __h626)?;
        let __h627 = cp.use_lemma(cpu_slice_bound_mono, mono_s, vec![], vec![(0, nat, vn), (1, nat, vc), (2, nat, vj), (3, nat, sj)])?;
        let lo_le_hi = cp.mp_many(
            &l,
            __h627,
            &[a_pos, j_le_sj],
        )?;
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let sub_hi_lo = mk_nat_sub(cp.arena_mut(), hi, lo);
        let __h628 = cp.refl(lo)?;
        let __h629 = cp.app2_eq(add_c, __h628, slen_u)?;
        let __h630 = cp.nat_add_comm(&na, lo, sub_hi_lo);
        let __h631 = cp.nat_sub_add_right(&na, hi, lo, lo_le_hi)?;
        let lo_plus_len_eq_hi = cp.trans_chain(&[
            __h629,
            __h630,
            __h631,
        ])?;
        let z_plus_j = cp.nat_add_zero_l(&na, vj);
        let __h632 = mk_nat_add(cp.arena_mut(), nz, vj);
        let __h633 = cp.refl(vn)?;
        let __h634 = cp.refl(vc)?;
        let __h635 = cp.nat_add_zero_l(&na, lo);
        let __h636 = cp.app_many_eq(bnd_c, &[__h633, __h634, z_plus_j])?;
        let __h637 = cp.sym(__h635)?;
        let __h638 = cp.refl(vn)?;
        let __h639 = cp.refl(vc)?;
        let __h640 = cp.trans(__h636, __h637)?;
        let __h641 = cp.app_many_eq(len_c, &[__h638, __h639, z_plus_j])?;
        let __h642 = cp.refl(vinit)?;
        let __h643 = cp.refl(vop)?;
        let __h644 = cp.refl(vf)?;
        let __h645 = cp.beta(slice_fn, __h632)?;
        let __h646 = cp.app_many_eq(
                rr_c,
                &[
                    __h640,
                    __h641,
                    __h642,
                    __h643,
                    __h644,
                ],
            )?;
        let slice_j_eq = cp.trans_chain(&[
            __h645,
            __h646,
        ])?;
        let __h647 = cp.use_lemma(range_reduce_split, split_s, vec![], vec![(0, nat, nz), (1, nat, lo), (2, nat, slen), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf)])?;
        let s_split = cp.mp(
            &l,
            __h647,
            a_mon,
        )?;
        let __h648 = cp.refl(nz)?;
        let __h649 = cp.refl(vinit)?;
        let __h650 = cp.refl(vop)?;
        let __h651 = cp.refl(vf)?;
        let __h652 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, nz), (1, nat, vj), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, slice_fn)])?;
        let __h653 = cp.app2_eq(vop, ih, slice_j_eq)?;
        let __h654 = cp.sym(s_split)?;
        let __h655 = cp.app_many_eq(rr_c, &[__h648, lo_plus_len_eq_hi, __h649, __h650, __h651])?;
        let res_j = cp.trans_chain(&[
            __h652,
            __h653,
            __h654,
            __h655,
        ])?;
        let __h656 = cp.beta(pred, sj)?;
        let psj = cp.eq_mp_rev(__h656, res_j)?;
        let __h657 = cp.disch(&l, pj_app, psj)?;
        let step = cp.forall_intro(&l, 10, nat, __h657)?;
        let all_m = cp.nat_ind(&na.nl, pred, base, step)?;

        // Instantiate at `m = C`
        let __h658 = mk_cpu_slices_reduce(cp.arena_mut(), tv0, vn, vc, vinit, vop, vf);
        let __h659 = mk_range_reduce(cp.arena_mut(), tv0, nz, vc, vinit, vop, slice_fn);
        let __h660 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h658,
                __h659,
            );
        let u_cpu = cp.ref_thm(
            cpu_slices_reduce_unfold,
            __h660,
        );
        let __h661 = mk_cpu_slice_bound(cp.arena_mut(), vn, vc, vc);
        let __h662 = mk_nat_lt(cp.arena_mut(), nz, vc);
        let __h663 = cp.arena_mut().mk_eq_typed(nat, __h661, vn);
        let bf_s = mk_c_imp(cp.arena_mut(), __h662, __h663);
        let __h664 = cp.ref_thm(cpu_slice_bound_full, bf_s);
        let bc_eq_n = cp.mp(&l, __h664, a_pos)?;
        let pr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xi = cp.arena_mut().mk_fvar(1, tv0);
            let xo = cp.arena_mut().mk_fvar(2, op_ty);
            let xf = cp.arena_mut().mk_fvar(3, fn_ty);
            let __h665 = mk_par_reduce(cp.arena_mut(), tv0, xn, xi, xo, xf);
            let __h666 = mk_range_reduce(cp.arena_mut(), tv0, nz, xn, xi, xo, xf);
            cp.arena_mut().mk_eq_typed(tv0, __h665, __h666)
        };
        let u_pr = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, vn), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, vf)])?;
        let __h667 = cp.refl(nz)?;
        let __h668 = cp.refl(vinit)?;
        let __h669 = cp.refl(vop)?;
        let __h670 = cp.refl(vf)?;
        let __h671 = cp.forall_elim(&l, all_m, vc)?;
        let __h672 = cp.app_many_eq(rr_c, &[__h667, bc_eq_n, __h668, __h669, __h670])?;
        let __h673 = cp.sym(u_pr)?;
        let eq = cp.trans_chain(&[
            u_cpu,
            __h671,
            __h672,
            __h673,
        ])?;
        cp.disch_many(&l, &[h_pos, h_mon], eq)
    })?;

    // ------------------------------------------------------------------------
    // 6. GPU Grid-Stride Bijection & Map/Reduce Equivalence (`0 < T`)
    // ------------------------------------------------------------------------
    let build_gti_u_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let xt = a.mk_fvar(0, nat);
        let xtid = a.mk_fvar(1, nat);
        let xiter = a.mk_fvar(2, nat);
        let __h674 = mk_nat_mul(a, xiter, xt);
        let __h675 = mk_grid_to_idx(a, xt, xtid, xiter);
        let __h676 = mk_nat_add(a, xtid, __h674);
        a.mk_eq_typed(nat, __h675, __h676)
    };
    let build_itt_u_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let xt = a.mk_fvar(0, nat);
        let xi = a.mk_fvar(1, nat);
        let __h677 = mk_idx_to_tid(a, xt, xi);
        let __h678 = mk_nat_mod(a, xi, xt);
        a.mk_eq_typed(nat, __h677, __h678)
    };
    let build_iti_u_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let xt = a.mk_fvar(0, nat);
        let xi = a.mk_fvar(1, nat);
        let __h679 = mk_idx_to_iter(a, xt, xi);
        let __h680 = mk_nat_div(a, xi, xt);
        a.mk_eq_typed(nat, __h679, __h680)
    };

    // `grid_stride_left_inv`: `0 < T ==> GRID_TO_IDX T (IDX_TO_TID T i) (IDX_TO_ITER T i) = i`
    let grid_stride_left_inv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, nat);
        let vi = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp = mk_nat_lt(cp.arena_mut(), nz, vt);
        let a_hyp = cp.assume(hyp);
        let tid = mk_idx_to_tid(cp.arena_mut(), vt, vi);
        let iter = mk_idx_to_iter(cp.arena_mut(), vt, vi);
        let __h681 = build_gti_u_s(cp.arena_mut());
        let u_g = cp.use_lemma(grid_to_idx_unfold, __h681, vec![], vec![(0, nat, vt), (1, nat, tid), (2, nat, iter)])?;
        let __h682 = build_itt_u_s(cp.arena_mut());
        let u_tid = cp.ref_thm(idx_to_tid_unfold, __h682);
        let __h683 = build_iti_u_s(cp.arena_mut());
        let u_iter = cp.ref_thm(idx_to_iter_unfold, __h683);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let __h684 = cp.nat_div_mod_spec(&na, vi, vt, a_hyp)?;
        let sp = cp.conj_r(&l, __h684)?;
        let __h685 = cp.refl(vt)?;
        let __h686 = cp.app2_eq(mul_c, u_iter, __h685)?;
        let __h687 = mk_nat_div(cp.arena_mut(), vi, vt);
        let __h688 = mk_nat_mod(cp.arena_mut(), vi, vt);
        let __h689 = mk_nat_mul(cp.arena_mut(), __h687, vt);
        let __h690 = cp.app2_eq(add_c, u_tid, __h686)?;
        let __h691 = cp.nat_add_comm(&na, __h688, __h689);
        let __h692 = cp.sym(sp)?;
        let eq = cp.trans_chain(&[
            u_g,
            __h690,
            __h691,
            __h692,
        ])?;
        cp.disch(&l, hyp, eq)
    })?;

    // `grid_stride_right_inv`:
    // `0 < T ==> tid < T ==> (IDX_TO_TID T (GRID_TO_IDX T tid iter) = tid ∧ IDX_TO_ITER T (GRID_TO_IDX T tid iter) = iter)`
    let grid_stride_right_inv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, nat);
        let vtid = cp.arena_mut().mk_fvar(1, nat);
        let viter = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vt);
        let h_tid = mk_nat_lt(cp.arena_mut(), vtid, vt);
        let a_pos = cp.assume(h_pos);
        let a_tid = cp.assume(h_tid);
        let g = mk_grid_to_idx(cp.arena_mut(), vt, vtid, viter);
        let __h693 = build_gti_u_s(cp.arena_mut());
        let __h694 = mk_nat_mul(cp.arena_mut(), viter, vt);
        let __h695 = cp.ref_thm(grid_to_idx_unfold, __h693);
        let __h696 = cp.nat_add_comm(&na, vtid, __h694);
        let g_eq = cp.trans(
            __h695,
            __h696,
        )?;
        let dm = cp.nat_div_mod_unique(&na, g, vt, viter, vtid, a_pos, a_tid, g_eq)?;
        let __h697 = build_itt_u_s(cp.arena_mut());
        let __h698 = cp.use_lemma(idx_to_tid_unfold, __h697, vec![], vec![(0, nat, vt), (1, nat, g)])?;
        let __h699 = cp.conj_r(&l, dm)?;
        let eq_tid = cp.trans(
            __h698,
            __h699,
        )?;
        let __h700 = build_iti_u_s(cp.arena_mut());
        let __h701 = cp.use_lemma(idx_to_iter_unfold, __h700, vec![], vec![(0, nat, vt), (1, nat, g)])?;
        let __h702 = cp.conj_l(&l, dm)?;
        let eq_iter = cp.trans(
            __h701,
            __h702,
        )?;
        let __h703 = cp.conj(&l, eq_tid, eq_iter)?;
        cp.disch_many(&l, &[h_pos, h_tid], __h703)
    })?;

    // `grid_stride_tid_lt`: `0 < T ==> IDX_TO_TID T i < T`
    let grid_stride_tid_lt = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, nat);
        let vi = cp.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp = mk_nat_lt(cp.arena_mut(), nz, vt);
        let a_hyp = cp.assume(hyp);
        let m_lt = cp.nat_mod_lt(&na, vi, vt, a_hyp)?;
        let __h704 = build_itt_u_s(cp.arena_mut());
        let u_tid = cp.ref_thm(idx_to_tid_unfold, __h704);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let __h705 = cp.refl(vt)?;
        let __h706 = cp.app2_eq(lt_c, u_tid, __h705)?;
        let res = cp.eq_mp_rev(__h706, m_lt)?;
        cp.disch(&l, hyp, res)
    })?;

    // `grid_stride_inj`:
    // `0 < T ==> tid1 < T ==> tid2 < T ==> GRID_TO_IDX T tid1 iter1 = GRID_TO_IDX T tid2 iter2 ==> (tid1 = tid2 ∧ iter1 = iter2)`
    let grid_stride_inj = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, nat);
        let vtid1 = cp.arena_mut().mk_fvar(1, nat);
        let viter1 = cp.arena_mut().mk_fvar(2, nat);
        let vtid2 = cp.arena_mut().mk_fvar(3, nat);
        let viter2 = cp.arena_mut().mk_fvar(4, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vt);
        let h_t1 = mk_nat_lt(cp.arena_mut(), vtid1, vt);
        let h_t2 = mk_nat_lt(cp.arena_mut(), vtid2, vt);
        let g1 = mk_grid_to_idx(cp.arena_mut(), vt, vtid1, viter1);
        let g2 = mk_grid_to_idx(cp.arena_mut(), vt, vtid2, viter2);
        let h_eq = cp.arena_mut().mk_eq_typed(nat, g1, g2);
        let a_pos = cp.assume(h_pos);
        let a_t1 = cp.assume(h_t1);
        let a_t2 = cp.assume(h_t2);
        let a_eq = cp.assume(h_eq);

        let rinv_s = {
            let xt = cp.arena_mut().mk_fvar(0, nat);
            let xtid = cp.arena_mut().mk_fvar(1, nat);
            let xiter = cp.arena_mut().mk_fvar(2, nat);
            let xg = mk_grid_to_idx(cp.arena_mut(), xt, xtid, xiter);
            let __h707 = mk_idx_to_tid(cp.arena_mut(), xt, xg);
            let __h708 = mk_idx_to_iter(cp.arena_mut(), xt, xg);
            let __h709 = cp.arena_mut().mk_eq_typed(nat, __h707, xtid);
            let __h710 = cp.arena_mut().mk_eq_typed(nat, __h708, xiter);
            let __h711 = mk_nat_lt(cp.arena_mut(), xtid, xt);
            let __h712 = mk_c_and(
                        cp.arena_mut(),
                        __h709,
                        __h710,
                    );
            let __h713 = mk_nat_lt(cp.arena_mut(), nz, xt);
            let __h714 = mk_c_imp(
                    cp.arena_mut(),
                    __h711,
                    __h712,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h713,
                __h714,
            )
        };
        let __h715 = cp.use_lemma(grid_stride_right_inv, rinv_s, vec![], vec![(0, nat, vt), (1, nat, vtid1), (2, nat, viter1)])?;
        let r1 = cp.mp_many(&l, __h715, &[a_pos, a_t1])?;
        let __h716 = cp.use_lemma(grid_stride_right_inv, rinv_s, vec![], vec![(0, nat, vt), (1, nat, vtid2), (2, nat, viter2)])?;
        let r2 = cp.mp_many(&l, __h716, &[a_pos, a_t2])?;
        let itt_c = cp.arena_mut().mk_const0(C_IDX_TO_TID);
        let iti_c = cp.arena_mut().mk_const0(C_IDX_TO_ITER);
        let __h717 = cp.conj_l(&l, r1)?;
        let __h718 = cp.refl(vt)?;
        let __h719 = cp.sym(__h717)?;
        let __h720 = cp.app2_eq(itt_c, __h718, a_eq)?;
        let __h721 = cp.conj_l(&l, r2)?;
        let eq_tid = cp.trans_chain(&[
            __h719,
            __h720,
            __h721,
        ])?;
        let __h722 = cp.conj_r(&l, r1)?;
        let __h723 = cp.refl(vt)?;
        let __h724 = cp.sym(__h722)?;
        let __h725 = cp.app2_eq(iti_c, __h723, a_eq)?;
        let __h726 = cp.conj_r(&l, r2)?;
        let eq_iter = cp.trans_chain(&[
            __h724,
            __h725,
            __h726,
        ])?;
        let __h727 = cp.conj(&l, eq_tid, eq_iter)?;
        cp.disch_many(&l, &[h_pos, h_t1, h_t2, h_eq], __h727)
    })?;

    // `gpu_grid_stride_map_equiv`: `0 < T ==> GPU_GRID_STRIDE_MAP N T f = PAR_MAP N f`
    let gpu_grid_stride_map_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let opt0 = ty_option(cp.arena_mut(), tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vt = cp.arena_mut().mk_fvar(1, nat);
        let vf = cp.arena_mut().mk_fvar(2, fn_ty);
        let vi = cp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp = mk_nat_lt(cp.arena_mut(), nz, vt);
        let a_hyp = cp.assume(hyp);

        let __h728 = mk_idx_to_tid(cp.arena_mut(), vt, vi);
        let __h729 = mk_idx_to_iter(cp.arena_mut(), vt, vi);
        let g = mk_grid_to_idx(cp.arena_mut(), vt, __h728, __h729);
        let linv_s = {
            let xt = cp.arena_mut().mk_fvar(0, nat);
            let xi = cp.arena_mut().mk_fvar(1, nat);
            let __h730 = mk_idx_to_tid(cp.arena_mut(), xt, xi);
            let __h731 = mk_idx_to_iter(cp.arena_mut(), xt, xi);
            let __h732 = mk_grid_to_idx(cp.arena_mut(), xt, __h730, __h731);
            let __h733 = mk_nat_lt(cp.arena_mut(), nz, xt);
            let __h734 = cp.arena_mut().mk_eq_typed(nat, __h732, xi);
            mk_c_imp(
                cp.arena_mut(),
                __h733,
                __h734,
            )
        };
        let __h735 = cp.use_lemma(grid_stride_left_inv, linv_s, vec![], vec![(0, nat, vt), (1, nat, vi)])?;
        let g_eq_i = cp.mp(&l, __h735, a_hyp)?;

        let none0 = mk_none(cp.arena_mut(), tv0);
        let __h736 = mk_gpu_grid_stride_map(cp.arena_mut(), tv0, vn, vt, vf);
        let __h737 = cp.arena_mut().mk_app(vf, g);
        let __h738 = mk_nat_lt(cp.arena_mut(), g, vn);
        let __h739 = mk_some(cp.arena_mut(), tv0, __h737);
        let __h740 = cp.arena_mut().mk_app(__h736, vi);
        let __h741 = mk_c_cond(cp.arena_mut(), opt0, __h738, __h739, none0);
        let __h742 = cp.arena_mut().mk_eq_typed(
                opt0,
                __h740,
                __h741,
            );
        let u_gpu = cp.ref_thm(
            gpu_grid_stride_map_unfold,
            __h742,
        );
        let pm_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xf = cp.arena_mut().mk_fvar(1, fn_ty);
            let xi = cp.arena_mut().mk_fvar(2, nat);
            let __h743 = mk_par_map(cp.arena_mut(), tv0, xn, xf);
            let __h744 = cp.arena_mut().mk_app(xf, xi);
            let __h745 = mk_nat_lt(cp.arena_mut(), xi, xn);
            let __h746 = mk_some(cp.arena_mut(), tv0, __h744);
            let __h747 = cp.arena_mut().mk_app(__h743, xi);
            let __h748 = mk_c_cond(cp.arena_mut(), opt0, __h745, __h746, none0);
            cp.arena_mut().mk_eq_typed(
                opt0,
                __h747,
                __h748,
            )
        };
        let u_pm = cp.use_lemma(par_map_unfold, pm_u_s, vec![], vec![(0, nat, vn), (1, fn_ty, vf), (2, nat, vi)])?;
        let cond_o = cp.arena_mut().mk_const(C_COND, vec![opt0]);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let some_c = cp.arena_mut().mk_const(C_SOME, vec![tv0]);
        let __h749 = cp.refl(vn)?;
        let __h750 = cp.app_eq(vf, g_eq_i)?;
        let __h751 = cp.app2_eq(lt_c, g_eq_i, __h749)?;
        let __h752 = cp.app_eq(some_c, __h750)?;
        let __h753 = cp.refl(none0)?;
        let __h754 = cp.app_many_eq(
                cond_o,
                &[
                    __h751,
                    __h752,
                    __h753,
                ],
            )?;
        let __h755 = cp.sym(u_pm)?;
        let pw = cp.trans_chain(&[
            u_gpu,
            __h754,
            __h755,
        ])?;
        let __h756 = mk_gpu_grid_stride_map(cp.arena_mut(), tv0, vn, vt, vf);
        let __h757 = mk_par_map(cp.arena_mut(), tv0, vn, vf);
        let fn_eq = cp.fun_ext_from_pointwise(
            nat,
            opt0,
            3,
            __h756,
            __h757,
            pw,
        )?;
        cp.disch(&l, hyp, fn_eq)
    })?;

    // `gpu_grid_stride_reduce_prefix`:
    // `0 < T ==> IS_COMM_MONOID init op ==> m <= K * T ==> RANGE_REDUCE 0 T init op (λtid. GPU_THREAD_REDUCE m T K init op f tid) = PAR_REDUCE m init op f`
    let gpu_grid_stride_reduce_prefix = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vm = cp.arena_mut().mk_fvar(0, nat);
        let vt = cp.arena_mut().mk_fvar(1, nat);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vinit = cp.arena_mut().mk_fvar(3, tv0);
        let vop = cp.arena_mut().mk_fvar(4, op_ty);
        let vf = cp.arena_mut().mk_fvar(5, fn_ty);
        let vtid = cp.arena_mut().mk_fvar(6, nat);
        let viter = cp.arena_mut().mk_fvar(7, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vt);
        let h_cmon = mk_is_comm_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_pos = cp.assume(h_pos);
        let a_cmon = cp.assume(h_cmon);
        let (th_mon, _) = unpack_comm_monoid(cp, &na, is_comm_monoid_unfold, tv0, vinit, vop, a_cmon)?;
        let (th_lid, _, _) = unpack_monoid(cp, &na, is_monoid_unfold, tv0, vinit, vop, th_mon)?;

        let mk_thr_lam = |a: &mut HolArena, bound_n: TermId| -> TermId {
            let __h758 = mk_gpu_thread_reduce(a, tv0, bound_n, vt, vk, vinit, vop, vf, vtid);
            mk_lam(a, 6, nat, __h758)
        };
        let mk_elem_lam = |a: &mut HolArena, bound_n: TermId, tid_tm: TermId| -> TermId {
            let g = mk_grid_to_idx(a, vt, tid_tm, viter);
            let __h759 = mk_nat_lt(a, g, bound_n);
            let __h760 = a.mk_app(vf, g);
            let __h761 = mk_c_cond(a, tv0, __h759, __h760, vinit);
            mk_lam(a, 7, nat, __h761)
        };

        let kt = mk_nat_mul(cp.arena_mut(), vk, vt);
        let __h762 = mk_thr_lam(cp.arena_mut(), vm);
        let __h763 = mk_range_reduce(cp.arena_mut(), tv0, nz, vt, vinit, vop, __h762);
        let __h764 = mk_par_reduce(cp.arena_mut(), tv0, vm, vinit, vop, vf);
        let __h765 = mk_nat_le(cp.arena_mut(), vm, kt);
        let __h766 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h763,
                    __h764,
                );
        let __h767 = mk_c_imp(
                cp.arena_mut(),
                __h765,
                __h766,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h767,
        );

        let thr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xt = cp.arena_mut().mk_fvar(1, nat);
            let xk = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let xtid = cp.arena_mut().mk_fvar(6, nat);
            let g = mk_grid_to_idx(cp.arena_mut(), xt, xtid, viter);
            let __h768 = mk_nat_lt(cp.arena_mut(), g, xn);
            let __h769 = cp.arena_mut().mk_app(xf, g);
            let __h770 = mk_c_cond(cp.arena_mut(), tv0, __h768, __h769, xi);
            let el = mk_lam(cp.arena_mut(), 7, nat, __h770);
            let __h771 = mk_gpu_thread_reduce(cp.arena_mut(), tv0, xn, xt, xk, xi, xo, xf, xtid);
            let __h772 = mk_range_reduce(cp.arena_mut(), tv0, nz, xk, xi, xo, el);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h771,
                __h772,
            )
        };
        let const_init_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xn = cp.arena_mut().mk_fvar(1, nat);
            let xi = cp.arena_mut().mk_fvar(2, tv0);
            let xo = cp.arena_mut().mk_fvar(3, op_ty);
            let xf = cp.arena_mut().mk_fvar(4, fn_ty);
            let xk = cp.arena_mut().mk_fvar(5, nat);
            let __h773 = mk_nat_add(cp.arena_mut(), xs, xk);
            let __h774 = cp.arena_mut().mk_app(xf, __h773);
            let __h775 = mk_nat_lt(cp.arena_mut(), xk, xn);
            let __h776 = cp.arena_mut().mk_eq_typed(tv0, __h774, xi);
            let __h777 = mk_c_imp(cp.arena_mut(), __h775, __h776);
            let h_all = mk_c_forall(
                cp.arena_mut(),
                5,
                nat,
                __h777,
            );
            let __h778 = mk_range_reduce(cp.arena_mut(), tv0, xs, xn, xi, xo, xf);
            let __h779 = cp.arena_mut().mk_eq_typed(tv0, __h778, xi);
            let __h780 = mk_is_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h781 = mk_c_imp(cp.arena_mut(), h_all, __h779);
            mk_c_imp(cp.arena_mut(), __h780, __h781)
        };
        let pr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xi = cp.arena_mut().mk_fvar(1, tv0);
            let xo = cp.arena_mut().mk_fvar(2, op_ty);
            let xf = cp.arena_mut().mk_fvar(3, fn_ty);
            let __h782 = mk_par_reduce(cp.arena_mut(), tv0, xn, xi, xo, xf);
            let __h783 = mk_range_reduce(cp.arena_mut(), tv0, nz, xn, xi, xo, xf);
            cp.arena_mut().mk_eq_typed(tv0, __h782, __h783)
        };
        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![tv0]);

        // Base `m = 0`
        let base = {
            let h0 = mk_nat_le(cp.arena_mut(), nz, kt);
            let thr0 = mk_thr_lam(cp.arena_mut(), nz);
            let nlt0_s = {
                let xa = cp.arena_mut().mk_fvar(0, nat);
                let __h784 = mk_nat_lt(cp.arena_mut(), xa, nz);
                mk_c_not(cp.arena_mut(), __h784)
            };
            let xtid = cp.arena_mut().mk_fvar(20, nat);
            let xiter = cp.arena_mut().mk_fvar(21, nat);
            let z_tid = mk_nat_add(cp.arena_mut(), nz, xtid);
            let el0 = mk_elem_lam(cp.arena_mut(), nz, z_tid);
            let inner_all = {
                let h_ik = mk_nat_lt(cp.arena_mut(), xiter, vk);
                let __h785 = mk_nat_add(cp.arena_mut(), nz, xiter);
                let g0 = mk_grid_to_idx(cp.arena_mut(), vt, z_tid, __h785);
                let fg0 = cp.arena_mut().mk_app(vf, g0);
                let __h786 = cp.use_lemma(nat_not_lt_zero, nlt0_s, vec![], vec![(0, nat, g0)])?;
                let lt_f = cp.not_to_eq_false(&l, __h786)?;
                let __h787 = mk_nat_add(cp.arena_mut(), nz, xiter);
                let __h788 = cp.refl(fg0)?;
                let __h789 = cp.refl(vinit)?;
                let __h790 = cp.beta(el0, __h787)?;
                let __h791 = cp.app_many_eq(cond_c, &[lt_f, __h788, __h789])?;
                let __h792 = cp.cond_false(&l, tv0, fg0, vinit)?;
                let eq_i = cp.trans_chain(&[
                    __h790,
                    __h791,
                    __h792,
                ])?;
                let __h793 = cp.disch(&l, h_ik, eq_i)?;
                cp.forall_intro(&l, 21, nat, __h793)?
            };
            let __h794 = cp.use_lemma(range_reduce_const_init, const_init_s, vec![], vec![(0, nat, nz), (1, nat, vk), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, el0)])?;
            let __h795 = cp.beta(thr0, z_tid)?;
            let __h796 = cp.use_lemma(gpu_thread_reduce_unfold, thr_u_s, vec![], vec![(0, nat, nz), (1, nat, vt), (2, nat, vk), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf), (6, nat, z_tid)])?;
            let __h797 = cp.mp_many(
                    &l,
                    __h794,
                    &[th_mon, inner_all],
                )?;
            let thr_eq_init = cp.trans_chain(&[
                __h795,
                __h796,
                __h797,
            ])?;
            let __h798 = mk_nat_lt(cp.arena_mut(), xtid, vt);
            let __h799 = cp.disch(&l, __h798, thr_eq_init)?;
            let outer_all = cp.forall_intro(&l, 20, nat, __h799)?;
            let __h800 = cp.use_lemma(range_reduce_const_init, const_init_s, vec![], vec![(0, nat, nz), (1, nat, vt), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, thr0)])?;
            let lhs_init = cp.mp_many(
                &l,
                __h800,
                &[th_mon, outer_all],
            )?;
            let __h801 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, nz), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, vf)])?;
            let __h802 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
            let rhs_init = cp.trans(
                __h801,
                __h802,
            )?;
            let __h803 = cp.sym(rhs_init)?;
            let __h804 = cp.trans(lhs_init, __h803)?;
            cp.disch(&l, h0, __h804)?
        };

        // Inductive step `m -> S m`
        let vm1 = cp.arena_mut().mk_fvar(10, nat);
        let sm1 = mk_nat_suc(cp.arena_mut(), vm1);
        let pm_app = cp.arena_mut().mk_app(pred, vm1);
        let __h805 = cp.beta(pred, vm1)?;
        let __h806 = cp.assume(pm_app);
        let ih_imp = cp.eq_mp(__h805, __h806)?;
        let h_sm_le = mk_nat_le(cp.arena_mut(), sm1, kt);
        let a_sm_le = cp.assume(h_sm_le);
        let __h807 = cp.nat_le_refl(&na, vm1);
        let __h808 = cp.nat_le_suc_r(&na, vm1, vm1, __h807)?;
        let m1_le_kt = cp.nat_le_trans(&na, vm1, sm1, kt, __h808, a_sm_le)?;
        let ih_eq = cp.mp(&l, ih_imp, m1_le_kt)?;

        // Decompose `m1 = r + q * T` with `r < T` and `q < K`
        let sp = cp.nat_div_mod_spec(&na, vm1, vt, a_pos)?;
        let r = mk_nat_mod(cp.arena_mut(), vm1, vt);
        let q = mk_nat_div(cp.arena_mut(), vm1, vt);
        let r_lt_t = cp.conj_l(&l, sp)?;
        let m1_eq_qt_r = cp.conj_r(&l, sp)?;
        let __h809 = cp.nat_lt_unfold(&na, vm1, kt);
        let m1_lt_kt = cp.eq_mp_rev(__h809, a_sm_le)?;
        let div_lt_s = {
            let xa = cp.arena_mut().mk_fvar(0, nat);
            let xb = cp.arena_mut().mk_fvar(1, nat);
            let xc = cp.arena_mut().mk_fvar(2, nat);
            let __h810 = mk_nat_mul(cp.arena_mut(), xc, xb);
            let __h811 = mk_nat_div(cp.arena_mut(), xa, xb);
            let __h812 = mk_nat_lt(cp.arena_mut(), xa, __h810);
            let __h813 = mk_nat_lt(cp.arena_mut(), __h811, xc);
            let __h814 = mk_nat_lt(cp.arena_mut(), nz, xb);
            let __h815 = mk_c_imp(cp.arena_mut(), __h812, __h813);
            mk_c_imp(cp.arena_mut(), __h814, __h815)
        };
        let __h816 = cp.use_lemma(bv.nat_div_lt_of_lt_mul, div_lt_s, vec![], vec![(0, nat, vm1), (1, nat, vt), (2, nat, vk)])?;
        let q_lt_k = cp.mp_many(&l, __h816, &[a_pos, m1_lt_kt])?;

        // `GRID_TO_IDX T r q = m1`
        let __h817 = build_gti_u_s(cp.arena_mut());
        let __h818 = mk_nat_mul(cp.arena_mut(), q, vt);
        let __h819 = cp.use_lemma(grid_to_idx_unfold, __h817, vec![], vec![(0, nat, vt), (1, nat, r), (2, nat, q)])?;
        let __h820 = cp.nat_add_comm(&na, r, __h818);
        let __h821 = cp.sym(m1_eq_qt_r)?;
        let g_rq_eq_m1 = cp.trans_chain(&[
            __h819,
            __h820,
            __h821,
        ])?;

        let thr_old = mk_thr_lam(cp.arena_mut(), vm1);
        let thr_new = mk_thr_lam(cp.arena_mut(), sm1);
        let fm1 = cp.arena_mut().mk_app(vf, vm1);

        let lt_suc_neq_s = {
            let xx = cp.arena_mut().mk_fvar(0, nat);
            let xm = cp.arena_mut().mk_fvar(1, nat);
            let __h822 = cp.arena_mut().mk_eq_typed(nat, xx, xm);
            let __h823 = mk_nat_suc(cp.arena_mut(), xm);
            let __h824 = cp.arena().ty_bool();
            let __h825 = mk_nat_lt(cp.arena_mut(), xx, __h823);
            let __h826 = mk_nat_lt(cp.arena_mut(), xx, xm);
            let __h827 = mk_c_not(cp.arena_mut(), __h822);
            let __h828 = cp.arena_mut().mk_eq_typed(__h824, __h825, __h826);
            mk_c_imp(
                cp.arena_mut(),
                __h827,
                __h828,
            )
        };
        let inj_s = {
            let xt = cp.arena_mut().mk_fvar(0, nat);
            let x1 = cp.arena_mut().mk_fvar(1, nat);
            let y1 = cp.arena_mut().mk_fvar(2, nat);
            let x2 = cp.arena_mut().mk_fvar(3, nat);
            let y2 = cp.arena_mut().mk_fvar(4, nat);
            let __h829 = mk_grid_to_idx(cp.arena_mut(), xt, x1, y1);
            let __h830 = mk_grid_to_idx(cp.arena_mut(), xt, x2, y2);
            let __h831 = cp.arena_mut().mk_eq_typed(nat, x1, x2);
            let __h832 = cp.arena_mut().mk_eq_typed(nat, y1, y2);
            let __h833 = cp.arena_mut().mk_eq_typed(nat, __h829, __h830);
            let __h834 = mk_c_and(cp.arena_mut(), __h831, __h832);
            let __h835 = mk_nat_lt(cp.arena_mut(), x2, xt);
            let __h836 = mk_c_imp(
                            cp.arena_mut(),
                            __h833,
                            __h834,
                        );
            let __h837 = mk_nat_lt(cp.arena_mut(), x1, xt);
            let __h838 = mk_c_imp(
                        cp.arena_mut(),
                        __h835,
                        __h836,
                    );
            let __h839 = mk_nat_lt(cp.arena_mut(), nz, xt);
            let __h840 = mk_c_imp(
                    cp.arena_mut(),
                    __h837,
                    __h838,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h839,
                __h840,
            )
        };
        let pu_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xn = cp.arena_mut().mk_fvar(1, nat);
            let xj = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let xg = cp.arena_mut().mk_fvar(6, fn_ty);
            let xv = cp.arena_mut().mk_fvar(7, tv0);
            let xk = cp.arena_mut().mk_fvar(8, nat);
            let h1 = mk_is_comm_monoid(cp.arena_mut(), tv0, xi, xo);
            let h2 = mk_nat_lt(cp.arena_mut(), xj, xn);
            let __h841 = mk_nat_add(cp.arena_mut(), xs, xj);
            let __h842 = mk_nat_add(cp.arena_mut(), xs, xj);
            let __h843 = cp.arena_mut().mk_app(xf, __h842);
            let __h844 = cp.arena_mut().mk_app(xg, __h841);
            let __h845 = mk_app2(cp.arena_mut(), xo, __h843, xv);
            let h3 = cp.arena_mut().mk_eq_typed(tv0, __h844, __h845);
            let __h846 = cp.arena_mut().mk_eq_typed(nat, xk, xj);
            let __h847 = mk_nat_add(cp.arena_mut(), xs, xk);
            let __h848 = mk_nat_add(cp.arena_mut(), xs, xk);
            let __h849 = cp.arena_mut().mk_app(xg, __h847);
            let __h850 = cp.arena_mut().mk_app(xf, __h848);
            let __h851 = mk_c_not(cp.arena_mut(), __h846);
            let __h852 = cp.arena_mut().mk_eq_typed(tv0, __h849, __h850);
            let __h853 = mk_nat_lt(cp.arena_mut(), xk, xn);
            let __h854 = mk_c_imp(
                        cp.arena_mut(),
                        __h851,
                        __h852,
                    );
            let __h855 = mk_c_imp(
                    cp.arena_mut(),
                    __h853,
                    __h854,
                );
            let h4 = mk_c_forall(
                cp.arena_mut(),
                8,
                nat,
                __h855,
            );
            let __h856 = mk_range_reduce(cp.arena_mut(), tv0, xs, xn, xi, xo, xf);
            let __h857 = mk_range_reduce(cp.arena_mut(), tv0, xs, xn, xi, xo, xg);
            let __h858 = mk_app2(cp.arena_mut(), xo, __h856, xv);
            let c = cp.arena_mut().mk_eq_typed(tv0, __h857, __h858);
            let __h859 = mk_c_imp(cp.arena_mut(), h4, c);
            let __h860 = mk_c_imp(cp.arena_mut(), h3, __h859);
            let __h861 = mk_c_imp(cp.arena_mut(), h2, __h860);
            mk_c_imp(cp.arena_mut(), h1, __h861)
        };
        let congr_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xn = cp.arena_mut().mk_fvar(1, nat);
            let xi = cp.arena_mut().mk_fvar(2, tv0);
            let xo = cp.arena_mut().mk_fvar(3, op_ty);
            let xf = cp.arena_mut().mk_fvar(4, fn_ty);
            let xg = cp.arena_mut().mk_fvar(5, fn_ty);
            let xk = cp.arena_mut().mk_fvar(6, nat);
            let __h862 = mk_nat_add(cp.arena_mut(), xs, xk);
            let __h863 = mk_nat_add(cp.arena_mut(), xs, xk);
            let __h864 = cp.arena_mut().mk_app(xf, __h862);
            let __h865 = cp.arena_mut().mk_app(xg, __h863);
            let __h866 = mk_nat_lt(cp.arena_mut(), xk, xn);
            let __h867 = cp.arena_mut().mk_eq_typed(tv0, __h864, __h865);
            let __h868 = mk_c_imp(cp.arena_mut(), __h866, __h867);
            let h = mk_c_forall(
                cp.arena_mut(),
                6,
                nat,
                __h868,
            );
            let __h869 = mk_range_reduce(cp.arena_mut(), tv0, xs, xn, xi, xo, xf);
            let __h870 = mk_range_reduce(cp.arena_mut(), tv0, xs, xn, xi, xo, xg);
            let __h871 = cp.arena_mut().mk_eq_typed(tv0, __h869, __h870);
            mk_c_imp(cp.arena_mut(), h, __h871)
        };

        // Part A: At `tid = 0 + r`, `thr_new (0 + r) = op (thr_old (0 + r)) (f m1)`
        let at_r_eq = {
            let zr = mk_nat_add(cp.arena_mut(), nz, r);
            let el_old = mk_elem_lam(cp.arena_mut(), vm1, zr);
            let el_new = mk_elem_lam(cp.arena_mut(), sm1, zr);
            let gti_c = cp.arena_mut().mk_const0(C_GRID_TO_IDX);
            let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
            let zq = mk_nat_add(cp.arena_mut(), nz, q);
            let g_zrzq = mk_grid_to_idx(cp.arena_mut(), vt, zr, zq);
            let __h872 = cp.refl(vt)?;
            let __h873 = cp.nat_add_zero_l(&na, r);
            let __h874 = cp.nat_add_zero_l(&na, q);
            let __h875 = cp.app_many_eq(gti_c, &[__h872, __h873, __h874])?;
            let g_zrzq_eq_m1 = cp.trans(
                __h875,
                g_rq_eq_m1,
            )?;
            // `el_new (0 + q) = op (el_old (0 + q)) (f m1)`
            let __h876 = cp.nat_lt_succ_le(&na, vm1, vm1);
            let __h877 = cp.nat_le_refl(&na, vm1);
            let m1_lt_sm1 = cp.eq_mp_rev(__h876, __h877)?;
            let __h878 = cp.refl(sm1)?;
            let __h879 = cp.app2_eq(lt_c, g_zrzq_eq_m1, __h878)?;
            let g_lt_sm1 = cp.eq_mp_rev(__h879, m1_lt_sm1)?;
            let not_g_lt_m1 = {
                let lt_tm = mk_nat_lt(cp.arena_mut(), g_zrzq, vm1);
                let __h880 = cp.refl(vm1)?;
                let __h881 = cp.app2_eq(lt_c, g_zrzq_eq_m1, __h880)?;
                let __h882 = cp.assume(lt_tm);
                let lt_mm = cp.eq_mp(__h881, __h882)?;
                let __h883 = cp.nat_lt_irrefl(&na, vm1);
                let f = cp.not_elim(&l, __h883, lt_mm)?;
                cp.not_intro(&l, lt_tm, f)?
            };
            let fg_zrzq = cp.arena_mut().mk_app(vf, g_zrzq);
            let __h884 = cp.eq_to_true(&l, g_lt_sm1);
            let __h885 = cp.refl(fg_zrzq)?;
            let __h886 = cp.refl(vinit)?;
            let __h887 = cp.beta(el_new, zq)?;
            let __h888 = cp.app_many_eq(cond_c, &[__h884, __h885, __h886])?;
            let __h889 = cp.cond_true(&l, tv0, fg_zrzq, vinit)?;
            let __h890 = cp.app_eq(vf, g_zrzq_eq_m1)?;
            let new_at_q = cp.trans_chain(&[
                __h887,
                __h888,
                __h889,
                __h890,
            ])?;
            let __h891 = cp.not_to_eq_false(&l, not_g_lt_m1)?;
            let __h892 = cp.refl(fg_zrzq)?;
            let __h893 = cp.refl(vinit)?;
            let __h894 = cp.beta(el_old, zq)?;
            let __h895 = cp.app_many_eq(cond_c, &[__h891, __h892, __h893])?;
            let __h896 = cp.cond_false(&l, tv0, fg_zrzq, vinit)?;
            let old_at_q = cp.trans_chain(&[
                __h894,
                __h895,
                __h896,
            ])?;
            let __h897 = cp.forall_elim(&l, th_lid, fm1)?;
            let __h898 = cp.sym(old_at_q)?;
            let __h899 = cp.refl(fm1)?;
            let __h900 = cp.sym(__h897)?;
            let __h901 = cp.app2_eq(vop, __h898, __h899)?;
            let inner_at_q = cp.trans_chain(&[
                new_at_q,
                __h900,
                __h901,
            ])?;

            // For `iter < K`, `iter ≠ q`: `el_new (0 + iter) = el_old (0 + iter)`
            let xi = cp.arena_mut().mk_fvar(22, nat);
            let inner_other = {
                let h_ik = mk_nat_lt(cp.arena_mut(), xi, vk);
                let __h902 = cp.arena_mut().mk_eq_typed(nat, xi, q);
                let h_ineq = mk_c_not(cp.arena_mut(), __h902);
                let a_ineq = cp.assume(h_ineq);
                let zxi = mk_nat_add(cp.arena_mut(), nz, xi);
                let g_zr_zxi = mk_grid_to_idx(cp.arena_mut(), vt, zr, zxi);
                let g_neq_m1 = {
                    let eq_tm = cp.arena_mut().mk_eq_typed(nat, g_zr_zxi, vm1);
                    let __h903 = cp.refl(vt)?;
                    let __h904 = cp.nat_add_zero_l(&na, r);
                    let __h905 = cp.nat_add_zero_l(&na, xi);
                    let __h906 = cp.app_many_eq(gti_c, &[__h903, __h904, __h905])?;
                    let __h907 = cp.sym(__h906)?;
                    let __h908 = cp.assume(eq_tm);
                    let __h909 = cp.sym(g_rq_eq_m1)?;
                    let g_r_xi_eq_rq = cp.trans_chain(&[
                        __h907,
                        __h908,
                        __h909,
                    ])?;
                    let __h910 = cp.use_lemma(grid_stride_inj, inj_s, vec![], vec![(0, nat, vt), (1, nat, r), (2, nat, xi), (3, nat, r), (4, nat, q)])?;
                    let pair_eq = cp.mp_many(&l, __h910, &[a_pos, r_lt_t, r_lt_t, g_r_xi_eq_rq])?;
                    let __h911 = cp.conj_r(&l, pair_eq)?;
                    let f = cp.not_elim(&l, a_ineq, __h911)?;
                    cp.not_intro(&l, eq_tm, f)?
                };
                let __h912 = cp.use_lemma(nat_lt_suc_iff_of_neq, lt_suc_neq_s, vec![], vec![(0, nat, g_zr_zxi), (1, nat, vm1)])?;
                let lt_eq = cp.mp(&l, __h912, g_neq_m1)?;
                let fg_cur = cp.arena_mut().mk_app(vf, g_zr_zxi);
                let __h913 = cp.refl(fg_cur)?;
                let __h914 = cp.refl(vinit)?;
                let __h915 = cp.beta(el_old, zxi)?;
                let __h916 = cp.beta(el_new, zxi)?;
                let __h917 = cp.app_many_eq(cond_c, &[lt_eq, __h913, __h914])?;
                let __h918 = cp.sym(__h915)?;
                let eq_el = cp.trans_chain(&[
                    __h916,
                    __h917,
                    __h918,
                ])?;
                let __h919 = cp.disch_many(&l, &[h_ik, h_ineq], eq_el)?;
                cp.forall_intro(&l, 22, nat, __h919)?
            };

            let __h920 = cp.use_lemma(range_reduce_point_update, pu_s, vec![], vec![(0, nat, nz), (1, nat, vk), (2, nat, q), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, el_old), (6, fn_ty, el_new), (7, tv0, fm1)])?;
            let inner_pu = cp.mp_many(
                &l,
                __h920,
                &[a_cmon, q_lt_k, inner_at_q, inner_other],
            )?;
            let u_new_r = cp.use_lemma(gpu_thread_reduce_unfold, thr_u_s, vec![], vec![(0, nat, sm1), (1, nat, vt), (2, nat, vk), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf), (6, nat, zr)])?;
            let u_old_r = cp.use_lemma(gpu_thread_reduce_unfold, thr_u_s, vec![], vec![(0, nat, vm1), (1, nat, vt), (2, nat, vk), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf), (6, nat, zr)])?;
            let __h921 = cp.beta(thr_old, zr)?;
            let __h922 = cp.sym(u_old_r)?;
            let __h923 = cp.sym(__h921)?;
            let __h924 = cp.trans(__h922, __h923)?;
            let __h925 = cp.refl(fm1)?;
            let __h926 = cp.beta(thr_new, zr)?;
            let __h927 = cp.app2_eq(vop, __h924, __h925)?;
            cp.trans_chain(&[
                __h926,
                u_new_r,
                inner_pu,
                __h927,
            ])?
        };

        // Part B: For `tid < T`, `tid ≠ r`: `thr_new (0 + tid) = thr_old (0 + tid)`
        let other_tid = {
            let xt = cp.arena_mut().mk_fvar(23, nat);
            let xi = cp.arena_mut().mk_fvar(24, nat);
            let h_tlt = mk_nat_lt(cp.arena_mut(), xt, vt);
            let __h928 = cp.arena_mut().mk_eq_typed(nat, xt, r);
            let h_tneq = mk_c_not(cp.arena_mut(), __h928);
            let a_tlt = cp.assume(h_tlt);
            let a_tneq = cp.assume(h_tneq);
            let zxt = mk_nat_add(cp.arena_mut(), nz, xt);
            let el_old = mk_elem_lam(cp.arena_mut(), vm1, zxt);
            let el_new = mk_elem_lam(cp.arena_mut(), sm1, zxt);
            let gti_c = cp.arena_mut().mk_const0(C_GRID_TO_IDX);

            let all_iter = {
                let h_ik = mk_nat_lt(cp.arena_mut(), xi, vk);
                let zxi = mk_nat_add(cp.arena_mut(), nz, xi);
                let g_cur = mk_grid_to_idx(cp.arena_mut(), vt, zxt, zxi);
                let g_neq_m1 = {
                    let eq_tm = cp.arena_mut().mk_eq_typed(nat, g_cur, vm1);
                    let __h929 = cp.refl(vt)?;
                    let __h930 = cp.nat_add_zero_l(&na, xt);
                    let __h931 = cp.nat_add_zero_l(&na, xi);
                    let __h932 = cp.app_many_eq(gti_c, &[__h929, __h930, __h931])?;
                    let __h933 = cp.sym(__h932)?;
                    let __h934 = cp.assume(eq_tm);
                    let __h935 = cp.sym(g_rq_eq_m1)?;
                    let g_xt_xi_eq_rq = cp.trans_chain(&[
                        __h933,
                        __h934,
                        __h935,
                    ])?;
                    let __h936 = cp.use_lemma(grid_stride_inj, inj_s, vec![], vec![(0, nat, vt), (1, nat, xt), (2, nat, xi), (3, nat, r), (4, nat, q)])?;
                    let pair_eq = cp.mp_many(&l, __h936, &[a_pos, a_tlt, r_lt_t, g_xt_xi_eq_rq])?;
                    let __h937 = cp.conj_l(&l, pair_eq)?;
                    let f = cp.not_elim(&l, a_tneq, __h937)?;
                    cp.not_intro(&l, eq_tm, f)?
                };
                let __h938 = cp.use_lemma(nat_lt_suc_iff_of_neq, lt_suc_neq_s, vec![], vec![(0, nat, g_cur), (1, nat, vm1)])?;
                let lt_eq = cp.mp(&l, __h938, g_neq_m1)?;
                let fg_cur = cp.arena_mut().mk_app(vf, g_cur);
                let __h939 = cp.refl(fg_cur)?;
                let __h940 = cp.refl(vinit)?;
                let __h941 = cp.beta(el_old, zxi)?;
                let __h942 = cp.beta(el_new, zxi)?;
                let __h943 = cp.app_many_eq(cond_c, &[lt_eq, __h939, __h940])?;
                let __h944 = cp.sym(__h941)?;
                let eq_el = cp.trans_chain(&[
                    __h942,
                    __h943,
                    __h944,
                ])?;
                let __h945 = cp.disch(&l, h_ik, eq_el)?;
                cp.forall_intro(&l, 24, nat, __h945)?
            };
            let __h946 = cp.use_lemma(range_reduce_congr, congr_s, vec![], vec![(0, nat, nz), (1, nat, vk), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, el_new), (5, fn_ty, el_old)])?;
            let eq_rr = cp.mp(
                &l,
                __h946,
                all_iter,
            )?;
            let u_new = cp.use_lemma(gpu_thread_reduce_unfold, thr_u_s, vec![], vec![(0, nat, sm1), (1, nat, vt), (2, nat, vk), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf), (6, nat, zxt)])?;
            let u_old = cp.use_lemma(gpu_thread_reduce_unfold, thr_u_s, vec![], vec![(0, nat, vm1), (1, nat, vt), (2, nat, vk), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf), (6, nat, zxt)])?;
            let __h947 = cp.beta(thr_old, zxt)?;
            let __h948 = cp.beta(thr_new, zxt)?;
            let __h949 = cp.sym(u_old)?;
            let __h950 = cp.sym(__h947)?;
            let eq_thr = cp.trans_chain(&[
                __h948,
                u_new,
                eq_rr,
                __h949,
                __h950,
            ])?;
            let __h951 = cp.disch_many(&l, &[h_tlt, h_tneq], eq_thr)?;
            cp.forall_intro(&l, 23, nat, __h951)?
        };

        // Part C: Outer point update at `tid = r < T`
        let __h952 = cp.use_lemma(range_reduce_point_update, pu_s, vec![], vec![(0, nat, nz), (1, nat, vt), (2, nat, r), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, thr_old), (6, fn_ty, thr_new), (7, tv0, fm1)])?;
        let outer_pu = cp.mp_many(
            &l,
            __h952,
            &[a_cmon, r_lt_t, at_r_eq, other_tid],
        )?;
        let u_pr_m1 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, vm1), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, vf)])?;
        let u_pr_sm1 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, sm1), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, vf)])?;
        let suc_m1 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, nz), (1, nat, vm1), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h953 = cp.nat_add_zero_l(&na, vm1);
        let __h954 = cp.sym(__h953)?;
        let __h955 = cp.trans(ih_eq, u_pr_m1)?;
        let __h956 = cp.app_eq(vf, __h954)?;
        let __h957 = cp.app2_eq(vop, __h955, __h956)?;
        let __h958 = cp.sym(suc_m1)?;
        let __h959 = cp.sym(u_pr_sm1)?;
        let step_eq = cp.trans_chain(&[
            outer_pu,
            __h957,
            __h958,
            __h959,
        ])?;
        let __h960 = cp.beta(pred, sm1)?;
        let __h961 = cp.disch(&l, h_sm_le, step_eq)?;
        let psm1 = cp.eq_mp_rev(__h960, __h961)?;
        let __h962 = cp.disch(&l, pm_app, psm1)?;
        let step = cp.forall_intro(&l, 10, nat, __h962)?;
        let all_m = cp.nat_ind(&na.nl, pred, base, step)?;
        let res = cp.forall_elim(&l, all_m, vm)?;
        cp.disch_many(&l, &[h_pos, h_cmon], res)
    })?;

    // `gpu_grid_stride_reduce_equiv`:
    // `0 < T ==> IS_COMM_MONOID init op ==> GPU_GRID_STRIDE_REDUCE N T init op f = PAR_REDUCE N init op f`
    let gpu_grid_stride_reduce_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vt = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vf = cp.arena_mut().mk_fvar(4, fn_ty);
        let vtid = cp.arena_mut().mk_fvar(5, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let h_pos = mk_nat_lt(cp.arena_mut(), nz, vt);
        let h_cmon = mk_is_comm_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_pos = cp.assume(h_pos);
        let a_cmon = cp.assume(h_cmon);

        let __h963 = mk_nat_div(cp.arena_mut(), vn, vt);
        let iters = mk_nat_suc(cp.arena_mut(), __h963);
        let __h964 = mk_gpu_thread_reduce(cp.arena_mut(), tv0, vn, vt, iters, vinit, vop, vf, vtid);
        let thr_fn = mk_lam(cp.arena_mut(), 5, nat, __h964);
        let __h965 = mk_gpu_grid_stride_reduce(cp.arena_mut(), tv0, vn, vt, vinit, vop, vf);
        let __h966 = mk_range_reduce(cp.arena_mut(), tv0, nz, vt, vinit, vop, thr_fn);
        let __h967 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h965,
                __h966,
            );
        let u_gpu = cp.ref_thm(
            gpu_grid_stride_reduce_unfold,
            __h967,
        );
        // Derive `N <= S (DIV N T) * T` from `nat_lt_suc_div_mul`
        let lsdm_s = {
            let xa = cp.arena_mut().mk_fvar(0, nat);
            let xb = cp.arena_mut().mk_fvar(1, nat);
            let __h968 = mk_nat_div(cp.arena_mut(), xa, xb);
            let __h969 = mk_nat_suc(cp.arena_mut(), __h968);
            let __h970 = mk_nat_mul(cp.arena_mut(), __h969, xb);
            let __h971 = mk_nat_lt(cp.arena_mut(), nz, xb);
            let __h972 = mk_nat_lt(cp.arena_mut(), xa, __h970);
            mk_c_imp(
                cp.arena_mut(),
                __h971,
                __h972,
            )
        };
        let __h973 = cp.use_lemma(nat_lt_suc_div_mul, lsdm_s, vec![], vec![(0, nat, vn), (1, nat, vt)])?;
        let n_lt_it = cp.mp(&l, __h973, a_pos)?;
        let __h974 = mk_nat_mul(cp.arena_mut(), iters, vt);
        let __h975 = cp.nat_lt_unfold(&na, vn, __h974);
        let sn_le_it = cp.eq_mp(__h975, n_lt_it)?;
        let __h976 = cp.nat_le_refl(&na, vn);
        let __h977 = mk_nat_suc(cp.arena_mut(), vn);
        let __h978 = mk_nat_mul(cp.arena_mut(), iters, vt);
        let __h979 = cp.nat_le_suc_r(&na, vn, vn, __h976)?;
        let n_le_it = cp.nat_le_trans(&na, vn, __h977, __h978, __h979, sn_le_it)?;

        let pref_s = {
            let xm = cp.arena_mut().mk_fvar(0, nat);
            let xt = cp.arena_mut().mk_fvar(1, nat);
            let xk = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let xtid = cp.arena_mut().mk_fvar(6, nat);
            let __h980 = mk_gpu_thread_reduce(cp.arena_mut(), tv0, xm, xt, xk, xi, xo, xf, xtid);
            let tl = mk_lam(cp.arena_mut(), 6, nat, __h980);
            let __h981 = mk_nat_mul(cp.arena_mut(), xk, xt);
            let __h982 = mk_range_reduce(cp.arena_mut(), tv0, nz, xt, xi, xo, tl);
            let __h983 = mk_par_reduce(cp.arena_mut(), tv0, xm, xi, xo, xf);
            let __h984 = mk_nat_le(cp.arena_mut(), xm, __h981);
            let __h985 = cp.arena_mut().mk_eq_typed(tv0, __h982, __h983);
            let __h986 = mk_is_comm_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h987 = mk_c_imp(
                        cp.arena_mut(),
                        __h984,
                        __h985,
                    );
            let __h988 = mk_nat_lt(cp.arena_mut(), nz, xt);
            let __h989 = mk_c_imp(
                    cp.arena_mut(),
                    __h986,
                    __h987,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h988,
                __h989,
            )
        };
        let __h990 = cp.use_lemma(gpu_grid_stride_reduce_prefix, pref_s, vec![], vec![(0, nat, vn), (1, nat, vt), (2, nat, iters), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, vf)])?;
        let eq_pref = cp.mp_many(
            &l,
            __h990,
            &[a_pos, a_cmon, n_le_it],
        )?;
        let __h991 = cp.trans(u_gpu, eq_pref)?;
        cp.disch_many(&l, &[h_pos, h_cmon], __h991)
    })?;

    // ------------------------------------------------------------------------
    // 7. Sequential Loop Equivalence for All 4 Combinators
    // ------------------------------------------------------------------------
    // `seq_map_loop_equiv`: `SEQ_MAP_LOOP N f = PAR_MAP N f`
    let seq_map_loop_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let opt0 = ty_option(cp.arena_mut(), tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let buf_ty = cp.arena_mut().ty_fun(nat, opt0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vf = cp.arena_mut().mk_fvar(1, fn_ty);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vbuf = cp.arena_mut().mk_fvar(3, buf_ty);
        let vi = cp.arena_mut().mk_fvar(4, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let none0 = mk_none(cp.arena_mut(), tv0);
        let empty_buf = mk_lam(cp.arena_mut(), 4, nat, none0);
        let __h992 = cp.arena_mut().mk_app(vf, vk);
        let __h993 = cp.arena_mut().mk_eq_typed(nat, vi, vk);
        let __h994 = mk_some(cp.arena_mut(), tv0, __h992);
        let __h995 = cp.arena_mut().mk_app(vbuf, vi);
        let __h996 = mk_c_cond(cp.arena_mut(), opt0, __h993, __h994, __h995);
        let step_buf = mk_lam_many(
            cp.arena_mut(),
            &[(2, nat), (3, buf_ty), (4, nat)],
            __h996,
        );

        let sm_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let __h997 = mk_seq_map_loop(cp.arena_mut(), tv0, xn, vf);
            let __h998 = mk_nat_rec(cp.arena_mut(), buf_ty, empty_buf, step_buf, xn);
            cp.arena_mut().mk_eq_typed(buf_ty, __h997, __h998)
        };
        let pm_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xf = cp.arena_mut().mk_fvar(1, fn_ty);
            let xi = cp.arena_mut().mk_fvar(2, nat);
            let __h999 = mk_par_map(cp.arena_mut(), tv0, xn, xf);
            let __h1000 = cp.arena_mut().mk_app(xf, xi);
            let __h1001 = mk_nat_lt(cp.arena_mut(), xi, xn);
            let __h1002 = mk_some(cp.arena_mut(), tv0, __h1000);
            let __h1003 = cp.arena_mut().mk_app(__h999, xi);
            let __h1004 = mk_c_cond(cp.arena_mut(), opt0, __h1001, __h1002, none0);
            cp.arena_mut().mk_eq_typed(opt0, __h1003, __h1004)
        };
        let nlt0_s = {
            let xa = cp.arena_mut().mk_fvar(0, nat);
            let __h1005 = mk_nat_lt(cp.arena_mut(), xa, nz);
            mk_c_not(cp.arena_mut(), __h1005)
        };
        let lt_suc_neq_s = {
            let xx = cp.arena_mut().mk_fvar(0, nat);
            let xm = cp.arena_mut().mk_fvar(1, nat);
            let __h1006 = cp.arena_mut().mk_eq_typed(nat, xx, xm);
            let __h1007 = mk_nat_suc(cp.arena_mut(), xm);
            let __h1008 = mk_nat_lt(cp.arena_mut(), xx, __h1007);
            let __h1009 = mk_nat_lt(cp.arena_mut(), xx, xm);
            let __h1010 = mk_c_not(cp.arena_mut(), __h1006);
            let __h1011 = cp.arena_mut().mk_eq_typed(b, __h1008, __h1009);
            mk_c_imp(cp.arena_mut(), __h1010, __h1011)
        };
        let cond_o = cp.arena_mut().mk_const(C_COND, vec![opt0]);
        let some_c = cp.arena_mut().mk_const(C_SOME, vec![tv0]);

        let __h1012 = mk_seq_map_loop(cp.arena_mut(), tv0, vn, vf);
        let __h1013 = mk_par_map(cp.arena_mut(), tv0, vn, vf);
        let __h1014 = cp.arena_mut().mk_eq_typed(buf_ty, __h1012, __h1013);
        let pred = mk_lam(cp.arena_mut(), 0, nat, __h1014);
        // Base `N = 0`
        let base = {
            let xi = cp.arena_mut().mk_fvar(15, nat);
            let __h1015 = cp.use_lemma(seq_map_loop_unfold, sm_u_s, vec![], vec![(0, nat, nz)])?;
            let __h1016 = cp.nat_rec_zero(&na, buf_ty, empty_buf, step_buf)?;
            let s_sm = cp.trans(__h1015, __h1016)?;
            let __h1017 = cp.use_lemma(nat_not_lt_zero, nlt0_s, vec![], vec![(0, nat, xi)])?;
            let lt_f = cp.not_to_eq_false(&l, __h1017)?;
            let __h1018 = cp.arena_mut().mk_app(vf, xi);
            let sfi = mk_some(cp.arena_mut(), tv0, __h1018);
            let __h1019 = cp.refl(xi)?;
            let __h1020 = cp.cond_false(&l, opt0, sfi, none0)?;
            let __h1021 = cp.sym(lt_f)?;
            let __h1022 = cp.refl(sfi)?;
            let __h1023 = cp.refl(none0)?;
            let __h1024 = cp.use_lemma(par_map_unfold, pm_u_s, vec![], vec![(0, nat, nz), (1, fn_ty, vf), (2, nat, xi)])?;
            let __h1025 = cp.mk_comb(s_sm, __h1019)?;
            let __h1026 = cp.beta(empty_buf, xi)?;
            let __h1027 = cp.sym(__h1020)?;
            let __h1028 = cp.app_many_eq(cond_o, &[__h1021, __h1022, __h1023])?;
            let __h1029 = cp.sym(__h1024)?;
            let pw = cp.trans_chain(&[
                __h1025,
                __h1026,
                __h1027,
                __h1028,
                __h1029,
            ])?;
            let __h1030 = mk_seq_map_loop(cp.arena_mut(), tv0, nz, vf);
            let __h1031 = mk_par_map(cp.arena_mut(), tv0, nz, vf);
            cp.fun_ext_from_pointwise(nat, opt0, 15, __h1030, __h1031, pw)?
        };
        // Step `k -> S k`
        let vm = cp.arena_mut().mk_fvar(10, nat);
        let sm = mk_nat_suc(cp.arena_mut(), vm);
        let pm_app = cp.arena_mut().mk_app(pred, vm);
        let __h1032 = cp.beta(pred, vm)?;
        let __h1033 = cp.assume(pm_app);
        let ih = cp.eq_mp(__h1032, __h1033)?;
        let xi = cp.arena_mut().mk_fvar(16, nat);
        let rec_m = mk_nat_rec(cp.arena_mut(), buf_ty, empty_buf, step_buf, vm);
        let __h1034 = cp.use_lemma(seq_map_loop_unfold, sm_u_s, vec![], vec![(0, nat, sm)])?;
        let __h1035 = cp.refl(xi)?;
        let __h1036 = cp.nat_rec_suc(&na, buf_ty, empty_buf, step_buf, vm)?;
        let __h1037 = cp.refl(xi)?;
        let __h1038 = cp.mk_comb(__h1034, __h1035)?;
        let __h1039 = cp.mk_comb(__h1036, __h1037)?;
        let __h1040 = cp.beta_reduce_n(step_buf, &[vm, rec_m, xi])?;
        let lhs_unfold = cp.trans_chain(&[
            __h1038,
            __h1039,
            __h1040,
        ])?;
        let u_pm_sm = cp.use_lemma(par_map_unfold, pm_u_s, vec![], vec![(0, nat, sm), (1, fn_ty, vf), (2, nat, xi)])?;
        let u_pm_m = cp.use_lemma(par_map_unfold, pm_u_s, vec![], vec![(0, nat, vm), (1, fn_ty, vf), (2, nat, xi)])?;
        let __h1041 = cp.use_lemma(seq_map_loop_unfold, sm_u_s, vec![], vec![(0, nat, vm)])?;
        let __h1042 = cp.sym(__h1041)?;
        let rec_m_eq_pm = cp.trans(__h1042, ih)?;
        let eq_im = cp.arena_mut().mk_eq_typed(nat, xi, vm);
        let __h1043 = cp.arena_mut().mk_app(vf, vm);
        let sfm = mk_some(cp.arena_mut(), tv0, __h1043);
        let __h1044 = cp.arena_mut().mk_app(vf, xi);
        let sfi = mk_some(cp.arena_mut(), tv0, __h1044);
        let rec_m_i = cp.arena_mut().mk_app(rec_m, xi);
        let em = cp.excluded_middle(&l, eq_im);
        let br_eq = {
            let a_eq = cp.assume(eq_im);
            let __h1045 = cp.nat_lt_succ_le(&na, vm, vm);
            let __h1046 = cp.nat_le_refl(&na, vm);
            let m_lt_sm = cp.eq_mp_rev(__h1045, __h1046)?;
            let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
            let __h1047 = cp.refl(sm)?;
            let __h1048 = cp.app2_eq(lt_c, a_eq, __h1047)?;
            let i_lt_sm = cp.eq_mp_rev(__h1048, m_lt_sm)?;
            let __h1049 = cp.eq_to_true(&l, a_eq);
            let __h1050 = cp.refl(sfm)?;
            let __h1051 = cp.refl(rec_m_i)?;
            let __h1052 = cp.sym(a_eq)?;
            let __h1053 = cp.app_eq(vf, __h1052)?;
            let __h1054 = cp.cond_true(&l, opt0, sfi, none0)?;
            let __h1055 = cp.eq_to_true(&l, i_lt_sm);
            let __h1056 = cp.sym(__h1055)?;
            let __h1057 = cp.refl(sfi)?;
            let __h1058 = cp.refl(none0)?;
            let __h1059 = cp.app_many_eq(cond_o, &[__h1049, __h1050, __h1051])?;
            let __h1060 = cp.cond_true(&l, opt0, sfm, rec_m_i)?;
            let __h1061 = cp.app_eq(some_c, __h1053)?;
            let __h1062 = cp.sym(__h1054)?;
            let __h1063 = cp.app_many_eq(cond_o, &[__h1056, __h1057, __h1058])?;
            let __h1064 = cp.sym(u_pm_sm)?;
            let eq = cp.trans_chain(&[
                lhs_unfold,
                __h1059,
                __h1060,
                __h1061,
                __h1062,
                __h1063,
                __h1064,
            ])?;
            cp.disch(&l, eq_im, eq)?
        };
        let br_neq = {
            let neq_im = mk_c_not(cp.arena_mut(), eq_im);
            let a_neq = cp.assume(neq_im);
            let __h1065 = cp.use_lemma(nat_lt_suc_iff_of_neq, lt_suc_neq_s, vec![], vec![(0, nat, xi), (1, nat, vm)])?;
            let lt_iff = cp.mp(&l, __h1065, a_neq)?;
            let __h1066 = cp.not_to_eq_false(&l, a_neq)?;
            let __h1067 = cp.refl(sfm)?;
            let __h1068 = cp.refl(rec_m_i)?;
            let __h1069 = cp.refl(xi)?;
            let __h1070 = cp.sym(lt_iff)?;
            let __h1071 = cp.refl(sfi)?;
            let __h1072 = cp.refl(none0)?;
            let __h1073 = cp.app_many_eq(cond_o, &[__h1066, __h1067, __h1068])?;
            let __h1074 = cp.cond_false(&l, opt0, sfm, rec_m_i)?;
            let __h1075 = cp.mk_comb(rec_m_eq_pm, __h1069)?;
            let __h1076 = cp.app_many_eq(cond_o, &[__h1070, __h1071, __h1072])?;
            let __h1077 = cp.sym(u_pm_sm)?;
            let eq = cp.trans_chain(&[
                lhs_unfold,
                __h1073,
                __h1074,
                __h1075,
                u_pm_m,
                __h1076,
                __h1077,
            ])?;
            cp.disch(&l, neq_im, eq)?
        };
        let pw_sm = cp.or_elim(&l, em, br_eq, br_neq)?;
        let __h1078 = mk_seq_map_loop(cp.arena_mut(), tv0, sm, vf);
        let __h1079 = mk_par_map(cp.arena_mut(), tv0, sm, vf);
        let fn_eq_sm = cp.fun_ext_from_pointwise(nat, opt0, 16, __h1078, __h1079, pw_sm)?;
        let __h1080 = cp.beta(pred, sm)?;
        let psm = cp.eq_mp_rev(__h1080, fn_eq_sm)?;
        let __h1081 = cp.disch(&l, pm_app, psm)?;
        let step = cp.forall_intro(&l, 10, nat, __h1081)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all_n, vn)
    })?;

    // `seq_reduce_loop_equiv`: `SEQ_REDUCE_LOOP N init op f = PAR_REDUCE N init op f`
    let seq_reduce_loop_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vinit = cp.arena_mut().mk_fvar(1, tv0);
        let vop = cp.arena_mut().mk_fvar(2, op_ty);
        let vf = cp.arena_mut().mk_fvar(3, fn_ty);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let vacc = cp.arena_mut().mk_fvar(5, tv0);
        let nz = mk_nat_zero(cp.arena_mut());
        let __h1082 = cp.arena_mut().mk_app(vf, vk);
        let __h1083 = mk_app2(cp.arena_mut(), vop, vacc, __h1082);
        let step_lam = mk_lam_many(cp.arena_mut(), &[(4, nat), (5, tv0)], __h1083);

        let sr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let __h1084 = mk_seq_reduce_loop(cp.arena_mut(), tv0, xn, vinit, vop, vf);
            let __h1085 = mk_nat_rec(cp.arena_mut(), tv0, vinit, step_lam, xn);
            cp.arena_mut().mk_eq_typed(tv0, __h1084, __h1085)
        };
        let pr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let __h1086 = mk_par_reduce(cp.arena_mut(), tv0, xn, vinit, vop, vf);
            let __h1087 = mk_range_reduce(cp.arena_mut(), tv0, nz, xn, vinit, vop, vf);
            cp.arena_mut().mk_eq_typed(tv0, __h1086, __h1087)
        };
        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());

        let __h1088 = mk_seq_reduce_loop(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1089 = mk_par_reduce(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1090 = cp.arena_mut().mk_eq_typed(tv0, __h1088, __h1089);
        let pred = mk_lam(cp.arena_mut(), 0, nat, __h1090);
        let __h1091 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h1092 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, nz)])?;
        let __h1093 = cp.use_lemma(seq_reduce_loop_unfold, sr_u_s, vec![], vec![(0, nat, nz)])?;
        let __h1094 = cp.nat_rec_zero(&na, tv0, vinit, step_lam)?;
        let __h1095 = cp.sym(__h1091)?;
        let __h1096 = cp.sym(__h1092)?;
        let base = cp.trans_chain(&[
            __h1093,
            __h1094,
            __h1095,
            __h1096,
        ])?;
        let vm = cp.arena_mut().mk_fvar(10, nat);
        let sm = mk_nat_suc(cp.arena_mut(), vm);
        let pm_app = cp.arena_mut().mk_app(pred, vm);
        let __h1097 = cp.beta(pred, vm)?;
        let __h1098 = cp.assume(pm_app);
        let ih = cp.eq_mp(__h1097, __h1098)?;
        let rec_m = mk_nat_rec(cp.arena_mut(), tv0, vinit, step_lam, vm);
        let __h1099 = cp.use_lemma(seq_reduce_loop_unfold, sr_u_s, vec![], vec![(0, nat, vm)])?;
        let __h1100 = cp.sym(__h1099)?;
        let __h1101 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, vm)])?;
        let __h1102 = cp.nat_add_zero_l(&na, vm);
        let __h1103 = cp.sym(__h1102)?;
        let __h1104 = cp.trans_chain(&[
                    __h1100,
                    ih,
                    __h1101,
                ])?;
        let __h1105 = cp.app_eq(vf, __h1103)?;
        let __h1106 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, nz), (1, nat, vm), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h1107 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, sm)])?;
        let __h1108 = cp.use_lemma(seq_reduce_loop_unfold, sr_u_s, vec![], vec![(0, nat, sm)])?;
        let __h1109 = cp.nat_rec_suc(&na, tv0, vinit, step_lam, vm)?;
        let __h1110 = cp.beta_reduce_n(step_lam, &[vm, rec_m])?;
        let __h1111 = cp.app2_eq(
                vop,
                __h1104,
                __h1105,
            )?;
        let __h1112 = cp.sym(__h1106)?;
        let __h1113 = cp.sym(__h1107)?;
        let res = cp.trans_chain(&[
            __h1108,
            __h1109,
            __h1110,
            __h1111,
            __h1112,
            __h1113,
        ])?;
        let __h1114 = cp.beta(pred, sm)?;
        let psm = cp.eq_mp_rev(__h1114, res)?;
        let __h1115 = cp.disch(&l, pm_app, psm)?;
        let step = cp.forall_intro(&l, 10, nat, __h1115)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all_n, vn)
    })?;

    // `seq_scan_state_inv`:
    // `FST (SEQ_SCAN_STATE N init op f) = PAR_REDUCE N init op f ∧ SND (SEQ_SCAN_STATE N init op f) = PAR_SCAN N init op f`
    let seq_scan_state_inv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let opt0 = ty_option(cp.arena_mut(), tv0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let buf_ty = cp.arena_mut().ty_fun(nat, opt0);
        let st_ty = ty_pair(cp.arena_mut(), tv0, buf_ty);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vinit = cp.arena_mut().mk_fvar(1, tv0);
        let vop = cp.arena_mut().mk_fvar(2, op_ty);
        let vf = cp.arena_mut().mk_fvar(3, fn_ty);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let vst = cp.arena_mut().mk_fvar(5, st_ty);
        let vi = cp.arena_mut().mk_fvar(6, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let none0 = mk_none(cp.arena_mut(), tv0);
        let empty_buf = mk_lam(cp.arena_mut(), 6, nat, none0);
        let init_st = mk_pair(cp.arena_mut(), tv0, buf_ty, vinit, empty_buf);
        let cur_acc = mk_fst(cp.arena_mut(), tv0, buf_ty, vst);
        let cur_buf = mk_snd(cp.arena_mut(), tv0, buf_ty, vst);
        let __h1116 = cp.arena_mut().mk_app(vf, vk);
        let next_acc = mk_app2(cp.arena_mut(), vop, cur_acc, __h1116);
        let __h1117 = cp.arena_mut().mk_eq_typed(nat, vi, vk);
        let __h1118 = mk_some(cp.arena_mut(), tv0, cur_acc);
        let __h1119 = cp.arena_mut().mk_app(cur_buf, vi);
        let __h1120 = mk_c_cond(cp.arena_mut(), opt0, __h1117, __h1118, __h1119);
        let next_buf = mk_lam(cp.arena_mut(), 6, nat, __h1120);
        let __h1121 = mk_pair(cp.arena_mut(), tv0, buf_ty, next_acc, next_buf);
        let step_lam = mk_lam_many(cp.arena_mut(), &[(4, nat), (5, st_ty)], __h1121);

        let ss_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let __h1122 = mk_seq_scan_state(cp.arena_mut(), tv0, xn, vinit, vop, vf);
            let __h1123 = mk_nat_rec(cp.arena_mut(), st_ty, init_st, step_lam, xn);
            cp.arena_mut().mk_eq_typed(st_ty, __h1122, __h1123)
        };
        let pr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let __h1124 = mk_par_reduce(cp.arena_mut(), tv0, xn, vinit, vop, vf);
            let __h1125 = mk_range_reduce(cp.arena_mut(), tv0, nz, xn, vinit, vop, vf);
            cp.arena_mut().mk_eq_typed(tv0, __h1124, __h1125)
        };
        let ps_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xi = cp.arena_mut().mk_fvar(4, nat);
            let __h1126 = mk_par_scan(cp.arena_mut(), tv0, xn, vinit, vop, vf);
            let __h1127 = mk_par_reduce(cp.arena_mut(), tv0, xi, vinit, vop, vf);
            let __h1128 = mk_nat_lt(cp.arena_mut(), xi, xn);
            let __h1129 = mk_some(cp.arena_mut(), tv0, __h1127);
            let __h1130 = cp.arena_mut().mk_app(__h1126, xi);
            let __h1131 = mk_c_cond(cp.arena_mut(), opt0, __h1128, __h1129, none0);
            cp.arena_mut().mk_eq_typed(
                opt0,
                __h1130,
                __h1131,
            )
        };
        let nlt0_s = {
            let xa = cp.arena_mut().mk_fvar(0, nat);
            let __h1132 = mk_nat_lt(cp.arena_mut(), xa, nz);
            mk_c_not(cp.arena_mut(), __h1132)
        };
        let lt_suc_neq_s = {
            let xx = cp.arena_mut().mk_fvar(0, nat);
            let xm = cp.arena_mut().mk_fvar(1, nat);
            let __h1133 = cp.arena_mut().mk_eq_typed(nat, xx, xm);
            let __h1134 = mk_nat_suc(cp.arena_mut(), xm);
            let __h1135 = mk_nat_lt(cp.arena_mut(), xx, __h1134);
            let __h1136 = mk_nat_lt(cp.arena_mut(), xx, xm);
            let __h1137 = mk_c_not(cp.arena_mut(), __h1133);
            let __h1138 = cp.arena_mut().mk_eq_typed(b, __h1135, __h1136);
            mk_c_imp(cp.arena_mut(), __h1137, __h1138)
        };
        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let fst_c = cp.arena_mut().mk_const(C_FST, vec![tv0, buf_ty]);
        let snd_c = cp.arena_mut().mk_const(C_SND, vec![tv0, buf_ty]);
        let cond_o = cp.arena_mut().mk_const(C_COND, vec![opt0]);
        let some_c = cp.arena_mut().mk_const(C_SOME, vec![tv0]);

        let __h1139 = mk_seq_scan_state(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1140 = mk_fst(cp.arena_mut(), tv0, buf_ty, __h1139);
        let __h1141 = mk_par_reduce(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1142 = mk_seq_scan_state(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1143 = mk_snd(cp.arena_mut(), tv0, buf_ty, __h1142);
        let __h1144 = mk_par_scan(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1145 = cp.arena_mut().mk_eq_typed(tv0, __h1140, __h1141);
        let __h1146 = cp.arena_mut().mk_eq_typed(buf_ty, __h1143, __h1144);
        let __h1147 = mk_c_and(
                cp.arena_mut(),
                __h1145,
                __h1146,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h1147,
        );

        // Base `N = 0`
        let base = {
            let st0 = mk_seq_scan_state(cp.arena_mut(), tv0, nz, vinit, vop, vf);
            let __h1148 = cp.use_lemma(seq_scan_state_unfold, ss_u_s, vec![], vec![(0, nat, nz)])?;
            let __h1149 = cp.nat_rec_zero(&na, st_ty, init_st, step_lam)?;
            let st0_eq = cp.trans(__h1148, __h1149)?;
            let __h1150 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
            let __h1151 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, nz)])?;
            let __h1152 = cp.app_eq(fst_c, st0_eq)?;
            let __h1153 = cp.fst_pair(&l, tv0, buf_ty, vinit, empty_buf)?;
            let __h1154 = cp.sym(__h1150)?;
            let __h1155 = cp.sym(__h1151)?;
            let b_fst = cp.trans_chain(&[
                __h1152,
                __h1153,
                __h1154,
                __h1155,
            ])?;
            let xi = cp.arena_mut().mk_fvar(15, nat);
            let __h1156 = mk_par_reduce(cp.arena_mut(), tv0, xi, vinit, vop, vf);
            let s_pr_i = mk_some(cp.arena_mut(), tv0, __h1156);
            let __h1157 = cp.use_lemma(nat_not_lt_zero, nlt0_s, vec![], vec![(0, nat, xi)])?;
            let lt_f = cp.not_to_eq_false(&l, __h1157)?;
            let __h1158 = cp.app_eq(snd_c, st0_eq)?;
            let __h1159 = cp.snd_pair(&l, tv0, buf_ty, vinit, empty_buf)?;
            let __h1160 = cp.trans(__h1158, __h1159)?;
            let __h1161 = cp.refl(xi)?;
            let __h1162 = cp.cond_false(&l, opt0, s_pr_i, none0)?;
            let __h1163 = cp.sym(lt_f)?;
            let __h1164 = cp.refl(s_pr_i)?;
            let __h1165 = cp.refl(none0)?;
            let __h1166 = cp.use_lemma(par_scan_unfold, ps_u_s, vec![], vec![(0, nat, nz), (4, nat, xi)])?;
            let __h1167 = cp.mk_comb(__h1160, __h1161)?;
            let __h1168 = cp.beta(empty_buf, xi)?;
            let __h1169 = cp.sym(__h1162)?;
            let __h1170 = cp.app_many_eq(cond_o, &[__h1163, __h1164, __h1165])?;
            let __h1171 = cp.sym(__h1166)?;
            let pw = cp.trans_chain(&[
                __h1167,
                __h1168,
                __h1169,
                __h1170,
                __h1171,
            ])?;
            let __h1172 = mk_snd(cp.arena_mut(), tv0, buf_ty, st0);
            let __h1173 = mk_par_scan(cp.arena_mut(), tv0, nz, vinit, vop, vf);
            let b_snd = cp.fun_ext_from_pointwise(nat, opt0, 15, __h1172, __h1173, pw)?;
            cp.conj(&l, b_fst, b_snd)?
        };

        // Step `m -> S m`
        let vm = cp.arena_mut().mk_fvar(10, nat);
        let sm = mk_nat_suc(cp.arena_mut(), vm);
        let pm_app = cp.arena_mut().mk_app(pred, vm);
        let __h1174 = cp.beta(pred, vm)?;
        let __h1175 = cp.assume(pm_app);
        let ih = cp.eq_mp(__h1174, __h1175)?;
        let ih_fst = cp.conj_l(&l, ih)?;
        let ih_snd = cp.conj_r(&l, ih)?;
        let rec_m = mk_nat_rec(cp.arena_mut(), st_ty, init_st, step_lam, vm);
        let st_m_eq_rec = cp.use_lemma(seq_scan_state_unfold, ss_u_s, vec![], vec![(0, nat, vm)])?;
        let __h1176 = cp.sym(st_m_eq_rec)?;
        let __h1177 = cp.app_eq(fst_c, __h1176)?;
        let rec_fst_eq = cp.trans(__h1177, ih_fst)?;
        let __h1178 = cp.sym(st_m_eq_rec)?;
        let __h1179 = cp.app_eq(snd_c, __h1178)?;
        let rec_snd_eq = cp.trans(__h1179, ih_snd)?;

        let rec_acc = mk_fst(cp.arena_mut(), tv0, buf_ty, rec_m);
        let rec_buf = mk_snd(cp.arena_mut(), tv0, buf_ty, rec_m);
        let __h1180 = cp.arena_mut().mk_app(vf, vm);
        let step_acc = mk_app2(cp.arena_mut(), vop, rec_acc, __h1180);
        let __h1181 = cp.arena_mut().mk_eq_typed(nat, vi, vm);
        let __h1182 = mk_some(cp.arena_mut(), tv0, rec_acc);
        let __h1183 = cp.arena_mut().mk_app(rec_buf, vi);
        let __h1184 = mk_c_cond(cp.arena_mut(), opt0, __h1181, __h1182, __h1183);
        let step_buf = mk_lam(cp.arena_mut(), 6, nat, __h1184);
        let __h1185 = cp.use_lemma(seq_scan_state_unfold, ss_u_s, vec![], vec![(0, nat, sm)])?;
        let __h1186 = cp.nat_rec_suc(&na, st_ty, init_st, step_lam, vm)?;
        let __h1187 = cp.beta_reduce_n(step_lam, &[vm, rec_m])?;
        let st_sm_eq = cp.trans_chain(&[
            __h1185,
            __h1186,
            __h1187,
        ])?;

        // FST part
        let __h1188 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, vm)])?;
        let __h1189 = cp.nat_add_zero_l(&na, vm);
        let __h1190 = cp.sym(__h1189)?;
        let __h1191 = cp.trans(rec_fst_eq, __h1188)?;
        let __h1192 = cp.app_eq(vf, __h1190)?;
        let __h1193 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, nz), (1, nat, vm), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, vf)])?;
        let __h1194 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, sm)])?;
        let __h1195 = cp.app_eq(fst_c, st_sm_eq)?;
        let __h1196 = cp.fst_pair(&l, tv0, buf_ty, step_acc, step_buf)?;
        let __h1197 = cp.app2_eq(
                vop,
                __h1191,
                __h1192,
            )?;
        let __h1198 = cp.sym(__h1193)?;
        let __h1199 = cp.sym(__h1194)?;
        let step_fst = cp.trans_chain(&[
            __h1195,
            __h1196,
            __h1197,
            __h1198,
            __h1199,
        ])?;

        // SND part (pointwise on `xi`)
        let xi = cp.arena_mut().mk_fvar(16, nat);
        let __h1200 = cp.app_eq(snd_c, st_sm_eq)?;
        let __h1201 = cp.snd_pair(&l, tv0, buf_ty, step_acc, step_buf)?;
        let __h1202 = cp.trans(__h1200, __h1201)?;
        let __h1203 = cp.refl(xi)?;
        let __h1204 = cp.mk_comb(__h1202, __h1203)?;
        let __h1205 = cp.beta(step_buf, xi)?;
        let snd_sm_i = cp.trans_chain(&[
            __h1204,
            __h1205,
        ])?;
        let u_ps_sm = cp.use_lemma(par_scan_unfold, ps_u_s, vec![], vec![(0, nat, sm), (4, nat, xi)])?;
        let u_ps_m = cp.use_lemma(par_scan_unfold, ps_u_s, vec![], vec![(0, nat, vm), (4, nat, xi)])?;
        let eq_im = cp.arena_mut().mk_eq_typed(nat, xi, vm);
        let s_racc = mk_some(cp.arena_mut(), tv0, rec_acc);
        let rbuf_i = cp.arena_mut().mk_app(rec_buf, xi);
        let __h1206 = mk_par_reduce(cp.arena_mut(), tv0, xi, vinit, vop, vf);
        let s_pri = mk_some(cp.arena_mut(), tv0, __h1206);
        let pr_c = cp.arena_mut().mk_const(C_PAR_REDUCE, vec![tv0]);
        let em = cp.excluded_middle(&l, eq_im);
        let br_eq = {
            let a_eq = cp.assume(eq_im);
            let __h1207 = cp.nat_lt_succ_le(&na, vm, vm);
            let __h1208 = cp.nat_le_refl(&na, vm);
            let m_lt_sm = cp.eq_mp_rev(__h1207, __h1208)?;
            let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
            let __h1209 = cp.refl(sm)?;
            let __h1210 = cp.app2_eq(lt_c, a_eq, __h1209)?;
            let i_lt_sm = cp.eq_mp_rev(__h1210, m_lt_sm)?;
            let __h1211 = cp.eq_to_true(&l, a_eq);
            let __h1212 = cp.refl(s_racc)?;
            let __h1213 = cp.refl(rbuf_i)?;
            let __h1214 = cp.sym(a_eq)?;
            let __h1215 = cp.refl(vinit)?;
            let __h1216 = cp.refl(vop)?;
            let __h1217 = cp.refl(vf)?;
            let __h1218 = cp.app_many_eq(pr_c, &[__h1214, __h1215, __h1216, __h1217])?;
            let __h1219 = cp.trans(rec_fst_eq, __h1218)?;
            let __h1220 = cp.cond_true(&l, opt0, s_pri, none0)?;
            let __h1221 = cp.eq_to_true(&l, i_lt_sm);
            let __h1222 = cp.sym(__h1221)?;
            let __h1223 = cp.refl(s_pri)?;
            let __h1224 = cp.refl(none0)?;
            let __h1225 = cp.app_many_eq(cond_o, &[__h1211, __h1212, __h1213])?;
            let __h1226 = cp.cond_true(&l, opt0, s_racc, rbuf_i)?;
            let __h1227 = cp.app_eq(some_c, __h1219)?;
            let __h1228 = cp.sym(__h1220)?;
            let __h1229 = cp.app_many_eq(cond_o, &[__h1222, __h1223, __h1224])?;
            let __h1230 = cp.sym(u_ps_sm)?;
            let eq = cp.trans_chain(&[
                snd_sm_i,
                __h1225,
                __h1226,
                __h1227,
                __h1228,
                __h1229,
                __h1230,
            ])?;
            cp.disch(&l, eq_im, eq)?
        };
        let br_neq = {
            let neq_im = mk_c_not(cp.arena_mut(), eq_im);
            let a_neq = cp.assume(neq_im);
            let __h1231 = cp.use_lemma(nat_lt_suc_iff_of_neq, lt_suc_neq_s, vec![], vec![(0, nat, xi), (1, nat, vm)])?;
            let lt_iff = cp.mp(&l, __h1231, a_neq)?;
            let __h1232 = cp.not_to_eq_false(&l, a_neq)?;
            let __h1233 = cp.refl(s_racc)?;
            let __h1234 = cp.refl(rbuf_i)?;
            let __h1235 = cp.refl(xi)?;
            let __h1236 = cp.sym(lt_iff)?;
            let __h1237 = cp.refl(s_pri)?;
            let __h1238 = cp.refl(none0)?;
            let __h1239 = cp.app_many_eq(cond_o, &[__h1232, __h1233, __h1234])?;
            let __h1240 = cp.cond_false(&l, opt0, s_racc, rbuf_i)?;
            let __h1241 = cp.mk_comb(rec_snd_eq, __h1235)?;
            let __h1242 = cp.app_many_eq(cond_o, &[__h1236, __h1237, __h1238])?;
            let __h1243 = cp.sym(u_ps_sm)?;
            let eq = cp.trans_chain(&[
                snd_sm_i,
                __h1239,
                __h1240,
                __h1241,
                u_ps_m,
                __h1242,
                __h1243,
            ])?;
            cp.disch(&l, neq_im, eq)?
        };
        let pw_snd = cp.or_elim(&l, em, br_eq, br_neq)?;
        let __h1244 = mk_seq_scan_state(cp.arena_mut(), tv0, sm, vinit, vop, vf);
        let __h1245 = mk_snd(cp.arena_mut(), tv0, buf_ty, __h1244);
        let __h1246 = mk_par_scan(cp.arena_mut(), tv0, sm, vinit, vop, vf);
        let step_snd = cp.fun_ext_from_pointwise(
            nat,
            opt0,
            16,
            __h1245,
            __h1246,
            pw_snd,
        )?;

        let __h1247 = cp.beta(pred, sm)?;
        let __h1248 = cp.conj(&l, step_fst, step_snd)?;
        let psm = cp.eq_mp_rev(__h1247, __h1248)?;
        let __h1249 = cp.disch(&l, pm_app, psm)?;
        let step = cp.forall_intro(&l, 10, nat, __h1249)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all_n, vn)
    })?;

    // `seq_scan_loop_equiv`: `SEQ_SCAN_LOOP N init op f = PAR_SCAN N init op f`
    let seq_scan_loop_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let opt0 = ty_option(cp.arena_mut(), tv0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let buf_ty = cp.arena_mut().ty_fun(nat, opt0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vinit = cp.arena_mut().mk_fvar(1, tv0);
        let vop = cp.arena_mut().mk_fvar(2, op_ty);
        let vf = cp.arena_mut().mk_fvar(3, fn_ty);
        let __h1250 = mk_seq_scan_state(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1251 = mk_seq_scan_loop(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1252 = mk_snd(cp.arena_mut(), tv0, buf_ty, __h1250);
        let __h1253 = cp.arena_mut().mk_eq_typed(buf_ty, __h1251, __h1252);
        let u_sl = cp.ref_thm(
            seq_scan_loop_unfold,
            __h1253,
        );
        let __h1254 = mk_seq_scan_state(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1255 = mk_fst(cp.arena_mut(), tv0, buf_ty, __h1254);
        let __h1256 = mk_par_reduce(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1257 = mk_seq_scan_state(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1258 = mk_snd(cp.arena_mut(), tv0, buf_ty, __h1257);
        let __h1259 = mk_par_scan(cp.arena_mut(), tv0, vn, vinit, vop, vf);
        let __h1260 = cp.arena_mut().mk_eq_typed(tv0, __h1255, __h1256);
        let __h1261 = cp.arena_mut().mk_eq_typed(buf_ty, __h1258, __h1259);
        let inv_s = mk_c_and(
            cp.arena_mut(),
            __h1260,
            __h1261,
        );
        let __h1262 = cp.ref_thm(seq_scan_state_inv, inv_s);
        let inv_snd = cp.conj_r(&l, __h1262)?;
        cp.trans(u_sl, inv_snd)
    })?;

    // `seq_scatter_reduce_equiv`:
    // `IS_MONOID init op ==> SEQ_SCATTER_LOOP N M init op idx val = PAR_SCATTER_REDUCE N M init op idx val`
    let seq_scatter_reduce_equiv = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let opt0 = ty_option(cp.arena_mut(), tv0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let idx_ty = cp.arena_mut().ty_fun(nat, nat);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let buf_ty = cp.arena_mut().ty_fun(nat, opt0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vm = cp.arena_mut().mk_fvar(1, nat);
        let vinit = cp.arena_mut().mk_fvar(2, tv0);
        let vop = cp.arena_mut().mk_fvar(3, op_ty);
        let vidx = cp.arena_mut().mk_fvar(4, idx_ty);
        let vval = cp.arena_mut().mk_fvar(5, fn_ty);
        let vk = cp.arena_mut().mk_fvar(6, nat);
        let vbuf = cp.arena_mut().mk_fvar(7, buf_ty);
        let vb = cp.arena_mut().mk_fvar(8, nat);
        let vx = cp.arena_mut().mk_fvar(9, tv0);
        let vi = cp.arena_mut().mk_fvar(11, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let none0 = mk_none(cp.arena_mut(), tv0);
        let id_lam = mk_lam(cp.arena_mut(), 9, tv0, vx);
        let __h1263 = mk_nat_lt(cp.arena_mut(), vb, vm);
        let __h1264 = mk_some(cp.arena_mut(), tv0, vinit);
        let __h1265 = mk_c_cond(cp.arena_mut(), opt0, __h1263, __h1264, none0);
        let init_buf = mk_lam(cp.arena_mut(), 8, nat, __h1265);
        let cur_b = cp.arena_mut().mk_app(vbuf, vb);
        let cur_val = mk_opt_case(cp.arena_mut(), tv0, tv0, cur_b, vinit, id_lam);
        let __h1266 = cp.arena_mut().mk_app(vval, vk);
        let __h1267 = mk_app2(cp.arena_mut(), vop, cur_val, __h1266);
        let updated = mk_some(cp.arena_mut(), tv0, __h1267);
        let __h1268 = cp.arena_mut().mk_app(vidx, vk);
        let __h1269 = cp.arena_mut().mk_eq_typed(nat, __h1268, vb);
        let __h1270 = mk_nat_lt(cp.arena_mut(), vb, vm);
        let __h1271 = mk_c_cond(cp.arena_mut(), opt0, __h1269, updated, cur_b);
        let __h1272 = mk_c_cond(cp.arena_mut(), opt0, __h1270, __h1271, none0);
        let step_buf = mk_lam_many(
            cp.arena_mut(),
            &[(6, nat), (7, buf_ty), (8, nat)],
            __h1272,
        );

        let h_mon = mk_is_monoid(cp.arena_mut(), tv0, vinit, vop);
        let a_mon = cp.assume(h_mon);
        let (_, th_rid, _) = unpack_monoid(cp, &na, is_monoid_unfold, tv0, vinit, vop, a_mon)?;

        let seq_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let __h1273 = mk_seq_scatter_loop(cp.arena_mut(), tv0, xn, vm, vinit, vop, vidx, vval);
            let __h1274 = mk_nat_rec(cp.arena_mut(), buf_ty, init_buf, step_buf, xn);
            cp.arena_mut().mk_eq_typed(buf_ty, __h1273, __h1274)
        };
        let par_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xb = cp.arena_mut().mk_fvar(6, nat);
            let __h1275 = cp.arena_mut().mk_app(vidx, vi);
            let __h1276 = cp.arena_mut().mk_eq_typed(nat, __h1275, xb);
            let __h1277 = cp.arena_mut().mk_app(vval, vi);
            let __h1278 = mk_c_cond(cp.arena_mut(), tv0, __h1276, __h1277, vinit);
            let masked = mk_lam(cp.arena_mut(), 11, nat, __h1278);
            let __h1279 = mk_par_scatter_reduce(cp.arena_mut(), tv0, xn, vm, vinit, vop, vidx, vval);
            let __h1280 = mk_par_reduce(cp.arena_mut(), tv0, xn, vinit, vop, masked);
            let __h1281 = mk_nat_lt(cp.arena_mut(), xb, vm);
            let __h1282 = mk_some(cp.arena_mut(), tv0, __h1280);
            let __h1283 = cp.arena_mut().mk_app(__h1279, xb);
            let __h1284 = mk_c_cond(cp.arena_mut(), opt0, __h1281, __h1282, none0);
            cp.arena_mut().mk_eq_typed(
                opt0,
                __h1283,
                __h1284,
            )
        };
        let pr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xi = cp.arena_mut().mk_fvar(1, tv0);
            let xo = cp.arena_mut().mk_fvar(2, op_ty);
            let xf = cp.arena_mut().mk_fvar(3, fn_ty);
            let __h1285 = mk_par_reduce(cp.arena_mut(), tv0, xn, xi, xo, xf);
            let __h1286 = mk_range_reduce(cp.arena_mut(), tv0, nz, xn, xi, xo, xf);
            cp.arena_mut().mk_eq_typed(tv0, __h1285, __h1286)
        };
        let z_s = build_rr_zero_s(cp.arena_mut());
        let suc_s = build_rr_suc_s(cp.arena_mut());
        let cond_o = cp.arena_mut().mk_const(C_COND, vec![opt0]);
        let cond_0 = cp.arena_mut().mk_const(C_COND, vec![tv0]);
        let some_c = cp.arena_mut().mk_const(C_SOME, vec![tv0]);
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![tv0, tv0]);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());

        let __h1287 = mk_seq_scatter_loop(cp.arena_mut(), tv0, vn, vm, vinit, vop, vidx, vval);
        let __h1288 = mk_par_scatter_reduce(cp.arena_mut(), tv0, vn, vm, vinit, vop, vidx, vval);
        let __h1289 = cp.arena_mut().mk_eq_typed(
                buf_ty,
                __h1287,
                __h1288,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            0,
            nat,
            __h1289,
        );

        // Base `N = 0`
        let base = {
            let xb = cp.arena_mut().mk_fvar(15, nat);
            let __h1290 = cp.arena_mut().mk_app(vidx, vi);
            let __h1291 = cp.arena_mut().mk_eq_typed(nat, __h1290, xb);
            let __h1292 = cp.arena_mut().mk_app(vval, vi);
            let __h1293 = mk_c_cond(cp.arena_mut(), tv0, __h1291, __h1292, vinit);
            let masked = mk_lam(cp.arena_mut(), 11, nat, __h1293);
            let __h1294 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, nz), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, masked)])?;
            let __h1295 = cp.use_lemma(range_reduce_zero, z_s, vec![], vec![(0, nat, nz), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, masked)])?;
            let pr0_eq = cp.trans(
                __h1294,
                __h1295,
            )?;
            let __h1296 = cp.use_lemma(seq_scatter_loop_unfold, seq_u_s, vec![], vec![(0, nat, nz)])?;
            let __h1297 = cp.nat_rec_zero(&na, buf_ty, init_buf, step_buf)?;
            let __h1298 = cp.trans(__h1296, __h1297)?;
            let __h1299 = cp.refl(xb)?;
            let __h1300 = mk_nat_lt(cp.arena_mut(), xb, vm);
            let __h1301 = cp.sym(pr0_eq)?;
            let __h1302 = cp.refl(__h1300)?;
            let __h1303 = cp.app_eq(some_c, __h1301)?;
            let __h1304 = cp.refl(none0)?;
            let __h1305 = cp.use_lemma(par_scatter_reduce_unfold, par_u_s, vec![], vec![(0, nat, nz), (6, nat, xb)])?;
            let __h1306 = cp.mk_comb(__h1298, __h1299)?;
            let __h1307 = cp.beta(init_buf, xb)?;
            let __h1308 = cp.app_many_eq(cond_o, &[__h1302, __h1303, __h1304])?;
            let __h1309 = cp.sym(__h1305)?;
            let pw = cp.trans_chain(&[
                __h1306,
                __h1307,
                __h1308,
                __h1309,
            ])?;
            let __h1310 = mk_seq_scatter_loop(cp.arena_mut(), tv0, nz, vm, vinit, vop, vidx, vval);
            let __h1311 = mk_par_scatter_reduce(cp.arena_mut(), tv0, nz, vm, vinit, vop, vidx, vval);
            cp.fun_ext_from_pointwise(nat, opt0, 15, __h1310, __h1311, pw)?
        };

        // Step `k -> S k`
        let vj = cp.arena_mut().mk_fvar(10, nat);
        let sj = mk_nat_suc(cp.arena_mut(), vj);
        let pj_app = cp.arena_mut().mk_app(pred, vj);
        let __h1312 = cp.beta(pred, vj)?;
        let __h1313 = cp.assume(pj_app);
        let ih = cp.eq_mp(__h1312, __h1313)?;
        let xb = cp.arena_mut().mk_fvar(16, nat);
        let rec_j = mk_nat_rec(cp.arena_mut(), buf_ty, init_buf, step_buf, vj);
        let __h1314 = cp.use_lemma(seq_scatter_loop_unfold, seq_u_s, vec![], vec![(0, nat, vj)])?;
        let __h1315 = cp.sym(__h1314)?;
        let rec_j_eq_par = cp.trans(__h1315, ih)?;
        let __h1316 = cp.arena_mut().mk_app(vidx, vi);
        let __h1317 = cp.arena_mut().mk_eq_typed(nat, __h1316, xb);
        let __h1318 = cp.arena_mut().mk_app(vval, vi);
        let __h1319 = mk_c_cond(cp.arena_mut(), tv0, __h1317, __h1318, vinit);
        let masked = mk_lam(cp.arena_mut(), 11, nat, __h1319);

        let __h1320 = cp.use_lemma(seq_scatter_loop_unfold, seq_u_s, vec![], vec![(0, nat, sj)])?;
        let __h1321 = cp.refl(xb)?;
        let __h1322 = cp.nat_rec_suc(&na, buf_ty, init_buf, step_buf, vj)?;
        let __h1323 = cp.refl(xb)?;
        let __h1324 = cp.mk_comb(__h1320, __h1321)?;
        let __h1325 = cp.mk_comb(__h1322, __h1323)?;
        let __h1326 = cp.beta_reduce_n(step_buf, &[vj, rec_j, xb])?;
        let lhs_u = cp.trans_chain(&[
            __h1324,
            __h1325,
            __h1326,
        ])?;
        let u_par_sj = cp.use_lemma(par_scatter_reduce_unfold, par_u_s, vec![], vec![(0, nat, sj), (6, nat, xb)])?;
        let u_par_j = cp.use_lemma(par_scatter_reduce_unfold, par_u_s, vec![], vec![(0, nat, vj), (6, nat, xb)])?;

        let b_lt_m = mk_nat_lt(cp.arena_mut(), xb, vm);
        let bm_t = cp.arena_mut().mk_eq_typed(b, b_lt_m, ct);
        let bm_f = cp.arena_mut().mk_eq_typed(b, b_lt_m, cf);
        let cases_bm = cp.bool_cases(&l, b_lt_m);

        let rec_j_b = cp.arena_mut().mk_app(rec_j, xb);
        let val_j = cp.arena_mut().mk_app(vval, vj);
        let cur_v = mk_opt_case(cp.arena_mut(), tv0, tv0, rec_j_b, vinit, id_lam);
        let __h1327 = mk_app2(cp.arena_mut(), vop, cur_v, val_j);
        let upd_j = mk_some(cp.arena_mut(), tv0, __h1327);
        let __h1328 = cp.arena_mut().mk_app(vidx, vj);
        let __h1329 = cp.arena_mut().mk_eq_typed(nat, __h1328, xb);
        let inner_cond = mk_c_cond(cp.arena_mut(), opt0, __h1329, upd_j, rec_j_b);
        let prev_red = mk_par_reduce(cp.arena_mut(), tv0, vj, vinit, vop, masked);
        let next_red = mk_par_reduce(cp.arena_mut(), tv0, sj, vinit, vop, masked);
        let some_prev = mk_some(cp.arena_mut(), tv0, prev_red);
        let some_next = mk_some(cp.arena_mut(), tv0, next_red);

        // Case `b < M` is TRUE:
        let br_bm_t = {
            let a_bmt = cp.assume(bm_t);
            let __h1330 = cp.refl(inner_cond)?;
            let __h1331 = cp.refl(none0)?;
            let __h1332 = cp.app_many_eq(cond_o, &[a_bmt, __h1330, __h1331])?;
            let __h1333 = cp.cond_true(&l, opt0, inner_cond, none0)?;
            let lhs_in = cp.trans_chain(&[
                lhs_u,
                __h1332,
                __h1333,
            ])?;
            let __h1334 = cp.refl(some_next)?;
            let __h1335 = cp.refl(none0)?;
            let __h1336 = cp.app_many_eq(cond_o, &[a_bmt, __h1334, __h1335])?;
            let __h1337 = cp.cond_true(&l, opt0, some_next, none0)?;
            let rhs_in = cp.trans_chain(&[
                u_par_sj,
                __h1336,
                __h1337,
            ])?;
            // `rec_j xb = SOME prev_red`
            let __h1338 = cp.refl(xb)?;
            let __h1339 = cp.refl(some_prev)?;
            let __h1340 = cp.refl(none0)?;
            let __h1341 = cp.mk_comb(rec_j_eq_par, __h1338)?;
            let __h1342 = cp.app_many_eq(cond_o, &[a_bmt, __h1339, __h1340])?;
            let __h1343 = cp.cond_true(&l, opt0, some_prev, none0)?;
            let rec_b_eq_some = cp.trans_chain(&[
                __h1341,
                u_par_j,
                __h1342,
                __h1343,
            ])?;
            // `next_red = op prev_red (COND (idx j = b) (val j) init)`
            let zj = mk_nat_add(cp.arena_mut(), nz, vj);
            let __h1344 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, vj), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, masked)])?;
            let __h1345 = cp.nat_add_zero_l(&na, vj);
            let __h1346 = cp.app_eq(masked, __h1345)?;
            let __h1347 = cp.beta(masked, vj)?;
            let __h1348 = cp.sym(__h1344)?;
            let __h1349 = cp.trans(__h1346, __h1347)?;
            let __h1350 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, sj), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, masked)])?;
            let __h1351 = cp.use_lemma(range_reduce_suc, suc_s, vec![], vec![(0, nat, nz), (1, nat, vj), (2, tv0, vinit), (3, op_ty, vop), (4, fn_ty, masked)])?;
            let __h1352 = cp.app2_eq(
                    vop,
                    __h1348,
                    __h1349,
                )?;
            let next_unfold = cp.trans_chain(&[
                __h1350,
                __h1351,
                __h1352,
            ])?;
            let _ = zj;

            let __h1353 = cp.arena_mut().mk_app(vidx, vj);
            let hit = cp.arena_mut().mk_eq_typed(nat, __h1353, xb);
            let hit_t = cp.arena_mut().mk_eq_typed(b, hit, ct);
            let hit_f = cp.arena_mut().mk_eq_typed(b, hit, cf);
            let cases_hit = cp.bool_cases(&l, hit);

            let ocs_s = {
                let tv_a = cp.arena_mut().ty_var(0);
                let tv_b = cp.arena_mut().ty_var(1);
                let f01 = cp.arena_mut().ty_fun(tv_a, tv_b);
                let zx = cp.arena_mut().mk_fvar(0, tv_a);
                let zn = cp.arena_mut().mk_fvar(1, tv_b);
                let zs = cp.arena_mut().mk_fvar(2, f01);
                let __h1354 = mk_some(cp.arena_mut(), tv_a, zx);
                let __h1355 = mk_opt_case(cp.arena_mut(), tv_a, tv_b, __h1354, zn, zs);
                let __h1356 = cp.arena_mut().mk_app(zs, zx);
                cp.arena_mut().mk_eq_typed(tv_b, __h1355, __h1356)
            };
            let br_hit_t = {
                let a_ht = cp.assume(hit_t);
                let id_ty = cp.arena_mut().ty_fun(tv0, tv0);
                let __h1357 = cp.refl(vinit)?;
                let __h1358 = cp.refl(id_lam)?;
                let __h1359 = cp.app_many_eq(oc_c, &[rec_b_eq_some, __h1357, __h1358])?;
                let __h1360 = cp.use_lemma(na.opt_case_some, ocs_s, vec![(0, tv0), (1, tv0)], vec![(0, tv0, prev_red), (1, tv0, vinit), (2, id_ty, id_lam)])?;
                let __h1361 = cp.beta(id_lam, prev_red)?;
                let cur_v_eq_prev = cp.trans_chain(&[
                    __h1359,
                    __h1360,
                    __h1361,
                ])?;
                let __h1362 = cp.refl(val_j)?;
                let __h1363 = cp.refl(vinit)?;
                let __h1364 = cp.app_many_eq(cond_0, &[a_ht, __h1362, __h1363])?;
                let __h1365 = cp.cond_true(&l, tv0, val_j, vinit)?;
                let __h1366 = cp.refl(prev_red)?;
                let __h1367 = cp.trans(
                            __h1364,
                            __h1365,
                        )?;
                let __h1368 = cp.app2_eq(
                        vop,
                        __h1366,
                        __h1367,
                    )?;
                let rhs_val = cp.trans_chain(&[
                    next_unfold,
                    __h1368,
                ])?;
                let __h1369 = cp.refl(upd_j)?;
                let __h1370 = cp.refl(rec_j_b)?;
                let __h1371 = cp.refl(val_j)?;
                let __h1372 = cp.app2_eq(vop, cur_v_eq_prev, __h1371)?;
                let __h1373 = cp.sym(rhs_val)?;
                let __h1374 = cp.app_many_eq(cond_o, &[a_ht, __h1369, __h1370])?;
                let __h1375 = cp.cond_true(&l, opt0, upd_j, rec_j_b)?;
                let __h1376 = cp.app_eq(some_c, __h1372)?;
                let __h1377 = cp.app_eq(some_c, __h1373)?;
                let __h1378 = cp.sym(rhs_in)?;
                let eq = cp.trans_chain(&[
                    lhs_in,
                    __h1374,
                    __h1375,
                    __h1376,
                    __h1377,
                    __h1378,
                ])?;
                cp.disch(&l, hit_t, eq)?
            };
            let br_hit_f = {
                let a_hf = cp.assume(hit_f);
                let __h1379 = cp.refl(val_j)?;
                let __h1380 = cp.refl(vinit)?;
                let __h1381 = cp.app_many_eq(cond_0, &[a_hf, __h1379, __h1380])?;
                let __h1382 = cp.cond_false(&l, tv0, val_j, vinit)?;
                let __h1383 = cp.refl(prev_red)?;
                let __h1384 = cp.trans(
                            __h1381,
                            __h1382,
                        )?;
                let __h1385 = cp.app2_eq(
                        vop,
                        __h1383,
                        __h1384,
                    )?;
                let __h1386 = cp.forall_elim(&l, th_rid, prev_red)?;
                let rhs_val = cp.trans_chain(&[
                    next_unfold,
                    __h1385,
                    __h1386,
                ])?;
                let __h1387 = cp.refl(upd_j)?;
                let __h1388 = cp.refl(rec_j_b)?;
                let __h1389 = cp.sym(rhs_val)?;
                let __h1390 = cp.app_many_eq(cond_o, &[a_hf, __h1387, __h1388])?;
                let __h1391 = cp.cond_false(&l, opt0, upd_j, rec_j_b)?;
                let __h1392 = cp.app_eq(some_c, __h1389)?;
                let __h1393 = cp.sym(rhs_in)?;
                let eq = cp.trans_chain(&[
                    lhs_in,
                    __h1390,
                    __h1391,
                    rec_b_eq_some,
                    __h1392,
                    __h1393,
                ])?;
                cp.disch(&l, hit_f, eq)?
            };
            let __h1394 = cp.or_elim(&l, cases_hit, br_hit_t, br_hit_f)?;
            cp.disch(&l, bm_t, __h1394)?
        };
        // Case `b < M` is FALSE:
        let br_bm_f = {
            let a_bmf = cp.assume(bm_f);
            let __h1395 = cp.refl(inner_cond)?;
            let __h1396 = cp.refl(none0)?;
            let __h1397 = cp.cond_false(&l, opt0, some_next, none0)?;
            let __h1398 = cp.sym(a_bmf)?;
            let __h1399 = cp.refl(some_next)?;
            let __h1400 = cp.refl(none0)?;
            let __h1401 = cp.app_many_eq(cond_o, &[a_bmf, __h1395, __h1396])?;
            let __h1402 = cp.cond_false(&l, opt0, inner_cond, none0)?;
            let __h1403 = cp.sym(__h1397)?;
            let __h1404 = cp.app_many_eq(cond_o, &[__h1398, __h1399, __h1400])?;
            let __h1405 = cp.sym(u_par_sj)?;
            let eq = cp.trans_chain(&[
                lhs_u,
                __h1401,
                __h1402,
                __h1403,
                __h1404,
                __h1405,
            ])?;
            cp.disch(&l, bm_f, eq)?
        };
        let pw_sj = cp.or_elim(&l, cases_bm, br_bm_t, br_bm_f)?;
        let __h1406 = mk_seq_scatter_loop(cp.arena_mut(), tv0, sj, vm, vinit, vop, vidx, vval);
        let __h1407 = mk_par_scatter_reduce(cp.arena_mut(), tv0, sj, vm, vinit, vop, vidx, vval);
        let fn_eq_sj = cp.fun_ext_from_pointwise(
            nat,
            opt0,
            16,
            __h1406,
            __h1407,
            pw_sj,
        )?;
        let __h1408 = cp.beta(pred, sj)?;
        let psj = cp.eq_mp_rev(__h1408, fn_eq_sj)?;
        let __h1409 = cp.disch(&l, pj_app, psj)?;
        let step = cp.forall_intro(&l, 10, nat, __h1409)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        let res = cp.forall_elim(&l, all_n, vn)?;
        cp.disch(&l, h_mon, res)
    })?;

    // `par_scatter_reduce_split`:
    // `IS_MONOID init op ==> b < M ==> PAR_SCATTER_REDUCE (a + c) M init op idx val b = SOME (op (RANGE_REDUCE 0 a init op masked) (RANGE_REDUCE a c init op masked))`
    let par_scatter_reduce_split = admit_factored_thm(core, register_detpar_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let opt0 = ty_option(cp.arena_mut(), tv0);
        let op_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv0], tv0);
        let idx_ty = cp.arena_mut().ty_fun(nat, nat);
        let fn_ty = cp.arena_mut().ty_fun(nat, tv0);
        let va = cp.arena_mut().mk_fvar(0, nat);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let vm = cp.arena_mut().mk_fvar(2, nat);
        let vinit = cp.arena_mut().mk_fvar(3, tv0);
        let vop = cp.arena_mut().mk_fvar(4, op_ty);
        let vidx = cp.arena_mut().mk_fvar(5, idx_ty);
        let vval = cp.arena_mut().mk_fvar(6, fn_ty);
        let vb = cp.arena_mut().mk_fvar(7, nat);
        let vi = cp.arena_mut().mk_fvar(8, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let none0 = mk_none(cp.arena_mut(), tv0);

        let h_mon = mk_is_monoid(cp.arena_mut(), tv0, vinit, vop);
        let h_bm = mk_nat_lt(cp.arena_mut(), vb, vm);
        let a_mon = cp.assume(h_mon);
        let a_bm = cp.assume(h_bm);

        let __h1410 = cp.arena_mut().mk_app(vidx, vi);
        let __h1411 = cp.arena_mut().mk_eq_typed(nat, __h1410, vb);
        let __h1412 = cp.arena_mut().mk_app(vval, vi);
        let __h1413 = mk_c_cond(cp.arena_mut(), tv0, __h1411, __h1412, vinit);
        let masked = mk_lam(cp.arena_mut(), 8, nat, __h1413);
        let ac = mk_nat_add(cp.arena_mut(), va, vc);
        let par_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xm = cp.arena_mut().mk_fvar(1, nat);
            let xi = cp.arena_mut().mk_fvar(2, tv0);
            let xo = cp.arena_mut().mk_fvar(3, op_ty);
            let xidx = cp.arena_mut().mk_fvar(4, idx_ty);
            let xval = cp.arena_mut().mk_fvar(5, fn_ty);
            let xb = cp.arena_mut().mk_fvar(6, nat);
            let __h1414 = cp.arena_mut().mk_app(xidx, vi);
            let __h1415 = cp.arena_mut().mk_eq_typed(nat, __h1414, xb);
            let __h1416 = cp.arena_mut().mk_app(xval, vi);
            let __h1417 = mk_c_cond(cp.arena_mut(), tv0, __h1415, __h1416, xi);
            let m = mk_lam(cp.arena_mut(), 8, nat, __h1417);
            let __h1418 = mk_par_scatter_reduce(cp.arena_mut(), tv0, xn, xm, xi, xo, xidx, xval);
            let __h1419 = mk_par_reduce(cp.arena_mut(), tv0, xn, xi, xo, m);
            let __h1420 = mk_nat_lt(cp.arena_mut(), xb, xm);
            let __h1421 = mk_some(cp.arena_mut(), tv0, __h1419);
            let __h1422 = cp.arena_mut().mk_app(__h1418, xb);
            let __h1423 = mk_c_cond(cp.arena_mut(), opt0, __h1420, __h1421, none0);
            cp.arena_mut().mk_eq_typed(
                opt0,
                __h1422,
                __h1423,
            )
        };
        let pr_u_s = {
            let xn = cp.arena_mut().mk_fvar(0, nat);
            let xi = cp.arena_mut().mk_fvar(1, tv0);
            let xo = cp.arena_mut().mk_fvar(2, op_ty);
            let xf = cp.arena_mut().mk_fvar(3, fn_ty);
            let __h1424 = mk_par_reduce(cp.arena_mut(), tv0, xn, xi, xo, xf);
            let __h1425 = mk_range_reduce(cp.arena_mut(), tv0, nz, xn, xi, xo, xf);
            cp.arena_mut().mk_eq_typed(tv0, __h1424, __h1425)
        };
        let split_s = {
            let xs = cp.arena_mut().mk_fvar(0, nat);
            let xa = cp.arena_mut().mk_fvar(1, nat);
            let xb = cp.arena_mut().mk_fvar(2, nat);
            let xi = cp.arena_mut().mk_fvar(3, tv0);
            let xo = cp.arena_mut().mk_fvar(4, op_ty);
            let xf = cp.arena_mut().mk_fvar(5, fn_ty);
            let __h1426 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h1427 = mk_nat_add(cp.arena_mut(), xs, xa);
            let __h1428 = mk_range_reduce(cp.arena_mut(), tv0, xs, xa, xi, xo, xf);
            let __h1429 = mk_range_reduce(cp.arena_mut(), tv0, __h1427, xb, xi, xo, xf);
            let __h1430 = mk_range_reduce(cp.arena_mut(), tv0, xs, __h1426, xi, xo, xf);
            let __h1431 = mk_app2(
                        cp.arena_mut(),
                        xo,
                        __h1428,
                        __h1429,
                    );
            let __h1432 = mk_is_monoid(cp.arena_mut(), tv0, xi, xo);
            let __h1433 = cp.arena_mut().mk_eq_typed(
                    tv0,
                    __h1430,
                    __h1431,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h1432,
                __h1433,
            )
        };
        let cond_o = cp.arena_mut().mk_const(C_COND, vec![opt0]);
        let some_c = cp.arena_mut().mk_const(C_SOME, vec![tv0]);
        let rr_c = cp.arena_mut().mk_const(C_RANGE_REDUCE, vec![tv0]);
        let __h1434 = mk_par_reduce(cp.arena_mut(), tv0, ac, vinit, vop, masked);
        let s_ac = mk_some(cp.arena_mut(), tv0, __h1434);
        let __h1435 = cp.use_lemma(range_reduce_split, split_s, vec![], vec![(0, nat, nz), (1, nat, va), (2, nat, vc), (3, tv0, vinit), (4, op_ty, vop), (5, fn_ty, masked)])?;
        let split_ac = cp.mp(
            &l,
            __h1435,
            a_mon,
        )?;
        let __h1436 = cp.eq_to_true(&l, a_bm);
        let __h1437 = cp.refl(s_ac)?;
        let __h1438 = cp.refl(none0)?;
        let __h1439 = cp.use_lemma(par_reduce_unfold, pr_u_s, vec![], vec![(0, nat, ac), (1, tv0, vinit), (2, op_ty, vop), (3, fn_ty, masked)])?;
        let __h1440 = mk_range_reduce(cp.arena_mut(), tv0, nz, va, vinit, vop, masked);
        let __h1441 = cp.nat_add_zero_l(&na, va);
        let __h1442 = cp.refl(vc)?;
        let __h1443 = cp.refl(vinit)?;
        let __h1444 = cp.refl(vop)?;
        let __h1445 = cp.refl(masked)?;
        let __h1446 = cp.refl(__h1440)?;
        let __h1447 = cp.app_many_eq(rr_c, &[__h1441, __h1442, __h1443, __h1444, __h1445])?;
        let __h1448 = cp.app2_eq(
                    vop,
                    __h1446,
                    __h1447,
                )?;
        let __h1449 = cp.use_lemma(par_scatter_reduce_unfold, par_u_s, vec![], vec![(0, nat, ac), (1, nat, vm), (2, tv0, vinit), (3, op_ty, vop), (4, idx_ty, vidx), (5, fn_ty, vval), (6, nat, vb)])?;
        let __h1450 = cp.app_many_eq(cond_o, &[__h1436, __h1437, __h1438])?;
        let __h1451 = cp.cond_true(&l, opt0, s_ac, none0)?;
        let __h1452 = cp.app_eq(some_c, __h1439)?;
        let __h1453 = cp.app_eq(some_c, split_ac)?;
        let __h1454 = cp.app_eq(
                some_c,
                __h1448,
            )?;
        let eq = cp.trans_chain(&[
            __h1449,
            __h1450,
            __h1451,
            __h1452,
            __h1453,
            __h1454,
        ])?;
        cp.disch_many(&l, &[h_mon, h_bm], eq)
    })?;

    Ok(DetParHashes {
        bv,
        is_monoid_def,
        is_monoid_unfold,
        is_comm_monoid_def,
        is_comm_monoid_unfold,
        range_reduce_def,
        range_reduce_unfold,
        par_map_def,
        par_map_unfold,
        par_reduce_def,
        par_reduce_unfold,
        par_scan_def,
        par_scan_unfold,
        par_scatter_reduce_def,
        par_scatter_reduce_unfold,
        simd_map_def,
        simd_map_unfold,
        simd_reduce_def,
        simd_reduce_unfold,
        cpu_slice_bound_def,
        cpu_slice_bound_unfold,
        cpu_slice_len_def,
        cpu_slice_len_unfold,
        cpu_slices_reduce_def,
        cpu_slices_reduce_unfold,
        grid_to_idx_def,
        grid_to_idx_unfold,
        idx_to_tid_def,
        idx_to_tid_unfold,
        idx_to_iter_def,
        idx_to_iter_unfold,
        gpu_grid_stride_map_def,
        gpu_grid_stride_map_unfold,
        gpu_thread_reduce_def,
        gpu_thread_reduce_unfold,
        gpu_grid_stride_reduce_def,
        gpu_grid_stride_reduce_unfold,
        seq_map_loop_def,
        seq_map_loop_unfold,
        seq_reduce_loop_def,
        seq_reduce_loop_unfold,
        seq_scan_state_def,
        seq_scan_state_unfold,
        seq_scan_loop_def,
        seq_scan_loop_unfold,
        seq_scatter_loop_def,
        seq_scatter_loop_unfold,
        nat_not_lt_zero,
        nat_lt_suc_iff_of_neq,
        nat_lt_suc_div_mul,
        nat_div_mono,
        range_reduce_zero,
        range_reduce_suc,
        range_reduce_congr,
        range_reduce_split,
        range_reduce_const_init,
        range_reduce_point_update,
        simd_partition_eq,
        range_reduce_strips,
        simd_map_equiv,
        simd_reduce_equiv,
        cpu_slice_bound_zero,
        cpu_slice_bound_full,
        cpu_slice_bound_mono,
        cpu_slices_disjoint,
        cpu_slices_cover,
        cpu_slices_reduce_equiv,
        grid_stride_left_inv,
        grid_stride_right_inv,
        grid_stride_tid_lt,
        grid_stride_inj,
        gpu_grid_stride_map_equiv,
        gpu_grid_stride_reduce_prefix,
        gpu_grid_stride_reduce_equiv,
        seq_map_loop_equiv,
        seq_reduce_loop_equiv,
        seq_scan_state_inv,
        seq_scan_loop_equiv,
        seq_scatter_reduce_equiv,
        par_scatter_reduce_split,
    })
}

#[allow(dead_code)]
fn _keep_detpar_imports_used() {
    let _ = C_PAIR;
}
