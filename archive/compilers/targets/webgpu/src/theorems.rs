//! Pure `0x07` WebGPU GPU-resident laws (`0x303D_5000..=0x303D_52FF`), admitted
//! live in `Core` and synced live into `core/seed/build/holw-seed` with
//! `used_axioms <= 0x07`, `hyps == 0`, and `conditional_bridges == 0`.
//!
//! Proves:
//! 1. `par_map_fuse`: `∀ n f g xs. par_map_val n f (par_map_val n g xs) = par_map_val n (λx. f (g x)) xs`
//! 2. `par_map_fuse_detpar`: `∀ n g f. par_map_val n f (C_PAR_MAP n g) = C_PAR_MAP n (λi. f (g i))`
//! 3. `par_map_fuse_3`: 3-stage vertical fusion composition
//! 4. `gpu_grid_stride_map_fuse`: vertical fusion directly over `0x3015_0033` `C_GPU_GRID_STRIDE_MAP`
//! 5. `Rep = GpuBuf` data refinement (`abs_gpu_buf`):
//!    - `alloc_upload_establishes_abs_gpu_buf` (`AllocGpuBuf` + `UploadBuf`)
//!    - `submit_compute_preserves_abs_gpu_buf` (`SubmitComputeBatch` on-GPU with 0 readbacks)
//!    - `submit_compute_fused_equiv` (fused 1-pass == 2-pass `SubmitComputeBatch`)
//!    - `present_texture_projects_zero_readback` (`PresentTexture` projects `GpuBuf -> <canvas>` with 0 readbacks)
//!    - `readback_buf_exact_slice` (`ReadbackBuf` reads exact slice when requested)
//!    - `gpu_ticks_zero_readbacks` (by `Nat` induction, `k` render-only ticks keep `readbacks = 0`)
//! 6. `webgpu_non_vacuity_disproof`: explicit `0x07` disproof live in `SeedCore`.

use archive_theories::detpar::{
    admit_detpar_theory, admit_detpar_theory_with_bv, mk_gpu_grid_stride_map, mk_par_map,
    register_detpar_sigs, DetParHashes, C_GPU_GRID_STRIDE_MAP, C_PAR_MAP,
};
use archive_theories::godel_switch::{
    mk_nat_add, mk_nat_lt, mk_nat_rec, mk_none, mk_opt_case, mk_some, ty_option, C_OPT_CASE,
    C_SOME,
};
use archive_theories::logic::{
    mk_app2, mk_app_many, mk_c_cond, mk_c_exists, mk_c_forall, mk_c_not, mk_c_or, mk_fst, mk_lam,
    mk_lam_many, mk_pair, mk_snd, ty_pair, Step, TheoryArena, C_COND, C_FST, C_PAIR, C_SND,
};
use archive_theories::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat};
use archive_theories::proof_combinators::{
    admit_def_const_safe, admit_factored_thm, admit_unfold_safe, ty_fun_many, CombError, CombProof,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

// ============================================================================
// Dedicated `0x303D_5000..=0x303D_52FF` Constant ID Block (Lock 3 §1.1 & §5.1)
// ============================================================================

pub const C_GPU_OPT_MAP: u32 = 0x303D_5001;
pub const C_GPU_PAR_MAP_VAL: u32 = 0x303D_5002;

pub const C_GPU_WORLD_MK: u32 = 0x303D_5100;
pub const C_GPU_WORLD_BUFS: u32 = 0x303D_5101;
pub const C_GPU_WORLD_LENS: u32 = 0x303D_5102;
pub const C_GPU_WORLD_FRAME: u32 = 0x303D_5103;
pub const C_GPU_WORLD_READBACKS: u32 = 0x303D_5104;

pub const C_ABS_GPU_BUF: u32 = 0x303D_5110;
pub const C_GPU_ALLOC_BUF: u32 = 0x303D_5120;
pub const C_GPU_UPLOAD_BUF: u32 = 0x303D_5121;
pub const C_GPU_SUBMIT_MAP: u32 = 0x303D_5122;
pub const C_GPU_PRESENT_TEX: u32 = 0x303D_5123;
pub const C_GPU_READBACK_SLICE: u32 = 0x303D_5124;
pub const C_GPU_TICK_STEP: u32 = 0x303D_5125;
pub const C_GPU_TICK_N: u32 = 0x303D_5126;

/// Complete catalog of admitted `0x07` WebGPU theorem hashes (`0x303D_5xxx`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WebGpuTheoremHashes {
    pub detpar: DetParHashes,

    // Definitions & unfolds
    pub gpu_opt_map_def: Hash,
    pub gpu_opt_map_unfold: Hash,
    pub gpu_par_map_val_def: Hash,
    pub gpu_par_map_val_unfold: Hash,
    pub gpu_world_mk_def: Hash,
    pub gpu_world_mk_unfold: Hash,
    pub gpu_world_bufs_def: Hash,
    pub gpu_world_bufs_unfold: Hash,
    pub gpu_world_lens_def: Hash,
    pub gpu_world_lens_unfold: Hash,
    pub gpu_world_frame_def: Hash,
    pub gpu_world_frame_unfold: Hash,
    pub gpu_world_readbacks_def: Hash,
    pub gpu_world_readbacks_unfold: Hash,
    pub abs_gpu_buf_def: Hash,
    pub abs_gpu_buf_unfold: Hash,
    pub gpu_alloc_buf_def: Hash,
    pub gpu_alloc_buf_unfold: Hash,
    pub gpu_upload_buf_def: Hash,
    pub gpu_upload_buf_unfold: Hash,
    pub gpu_submit_map_def: Hash,
    pub gpu_submit_map_unfold: Hash,
    pub gpu_present_tex_def: Hash,
    pub gpu_present_tex_unfold: Hash,
    pub gpu_readback_slice_def: Hash,
    pub gpu_readback_slice_unfold: Hash,
    pub gpu_tick_step_def: Hash,
    pub gpu_tick_step_unfold: Hash,
    pub gpu_tick_n_def: Hash,
    pub gpu_tick_n_unfold: Hash,

    // Core `par_map_fuse` & `Rep = GpuBuf` Theorems
    pub gpu_opt_map_comp: Hash,
    pub par_map_fuse: Hash,
    pub par_map_fuse_detpar: Hash,
    pub par_map_fuse_3: Hash,
    pub gpu_grid_stride_map_fuse: Hash,
    pub alloc_upload_establishes_abs_gpu_buf: Hash,
    pub submit_compute_preserves_abs_gpu_buf: Hash,
    pub submit_compute_fused_equiv: Hash,
    pub present_texture_projects_zero_readback: Hash,
    pub readback_buf_exact_slice: Hash,
    pub gpu_ticks_zero_readbacks: Hash,
    pub webgpu_non_vacuity_disproof: Hash,
}

impl WebGpuTheoremHashes {
    /// Returns all primary proved `0x07` theorem hashes (excluding helper unfolds).
    pub fn primary_theorems(&self) -> [(&'static str, Hash); 12] {
        [
            ("gpu_opt_map_comp", self.gpu_opt_map_comp),
            ("par_map_fuse", self.par_map_fuse),
            ("par_map_fuse_detpar", self.par_map_fuse_detpar),
            ("par_map_fuse_3", self.par_map_fuse_3),
            ("gpu_grid_stride_map_fuse", self.gpu_grid_stride_map_fuse),
            (
                "alloc_upload_establishes_abs_gpu_buf",
                self.alloc_upload_establishes_abs_gpu_buf,
            ),
            (
                "submit_compute_preserves_abs_gpu_buf",
                self.submit_compute_preserves_abs_gpu_buf,
            ),
            ("submit_compute_fused_equiv", self.submit_compute_fused_equiv),
            (
                "present_texture_projects_zero_readback",
                self.present_texture_projects_zero_readback,
            ),
            ("readback_buf_exact_slice", self.readback_buf_exact_slice),
            ("gpu_ticks_zero_readbacks", self.gpu_ticks_zero_readbacks),
            (
                "webgpu_non_vacuity_disproof",
                self.webgpu_non_vacuity_disproof,
            ),
        ]
    }
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_vec_nat(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    a.ty_fun(nat, nat)
}

pub fn ty_bufs_map(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let vec = ty_vec_nat(a);
    a.ty_fun(nat, vec)
}

pub fn ty_gpu_world(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let vec = ty_vec_nat(a);
    let bufs = ty_bufs_map(a);
    let p_fr = ty_pair(a, vec, nat);
    let p_lfr = ty_pair(a, vec, p_fr);
    ty_pair(a, bufs, p_lfr)
}

pub fn mk_gpu_opt_map(
    a: &mut HolArena,
    ta: TypeId,
    tb: TypeId,
    f: TermId,
    opt: TermId,
) -> TermId {
    let c = a.mk_const(C_GPU_OPT_MAP, vec![ta, tb]);
    mk_app2(a, c, f, opt)
}

pub fn mk_gpu_par_map_val(
    a: &mut HolArena,
    ta: TypeId,
    tb: TypeId,
    n: TermId,
    f: TermId,
    xs: TermId,
) -> TermId {
    let c = a.mk_const(C_GPU_PAR_MAP_VAL, vec![ta, tb]);
    mk_app_many(a, c, &[n, f, xs])
}

pub fn mk_gpu_world_mk(
    a: &mut HolArena,
    bufs: TermId,
    lens: TermId,
    frame: TermId,
    readbacks: TermId,
) -> TermId {
    let c = a.mk_const0(C_GPU_WORLD_MK);
    mk_app_many(a, c, &[bufs, lens, frame, readbacks])
}

pub fn mk_gpu_world_bufs(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_GPU_WORLD_BUFS);
    a.mk_app(c, w)
}

pub fn mk_gpu_world_lens(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_GPU_WORLD_LENS);
    a.mk_app(c, w)
}

pub fn mk_gpu_world_frame(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_GPU_WORLD_FRAME);
    a.mk_app(c, w)
}

pub fn mk_gpu_world_readbacks(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_GPU_WORLD_READBACKS);
    a.mk_app(c, w)
}

pub fn mk_abs_gpu_buf(
    a: &mut HolArena,
    w: TermId,
    bid: TermId,
    len: TermId,
    st: TermId,
) -> TermId {
    let c = a.mk_const0(C_ABS_GPU_BUF);
    mk_app_many(a, c, &[w, bid, len, st])
}

pub fn mk_gpu_alloc_buf(a: &mut HolArena, w: TermId, bid: TermId, len: TermId) -> TermId {
    let c = a.mk_const0(C_GPU_ALLOC_BUF);
    mk_app_many(a, c, &[w, bid, len])
}

pub fn mk_gpu_upload_buf(a: &mut HolArena, w: TermId, bid: TermId, data: TermId) -> TermId {
    let c = a.mk_const0(C_GPU_UPLOAD_BUF);
    mk_app_many(a, c, &[w, bid, data])
}

pub fn mk_gpu_submit_map(
    a: &mut HolArena,
    w: TermId,
    src: TermId,
    dst: TermId,
    len: TermId,
    t: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_GPU_SUBMIT_MAP);
    mk_app_many(a, c, &[w, src, dst, len, t, f])
}

pub fn mk_gpu_present_tex(a: &mut HolArena, w: TermId, bid: TermId) -> TermId {
    let c = a.mk_const0(C_GPU_PRESENT_TEX);
    mk_app2(a, c, w, bid)
}

pub fn mk_gpu_readback_slice(
    a: &mut HolArena,
    w: TermId,
    bid: TermId,
    off: TermId,
    i: TermId,
) -> TermId {
    let c = a.mk_const0(C_GPU_READBACK_SLICE);
    mk_app_many(a, c, &[w, bid, off, i])
}

pub fn mk_gpu_tick_step(
    a: &mut HolArena,
    w: TermId,
    bid: TermId,
    len: TermId,
    t: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_GPU_TICK_STEP);
    mk_app_many(a, c, &[w, bid, len, t, f])
}

pub fn mk_gpu_tick_n(
    a: &mut HolArena,
    k: TermId,
    w: TermId,
    bid: TermId,
    len: TermId,
    t: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_GPU_TICK_N);
    mk_app_many(a, c, &[k, w, bid, len, t, f])
}

pub fn register_webgpu_theorem_sigs(a: &mut TheoryArena) {
    register_detpar_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let vec = ty_vec_nat(a);
    let bufs = ty_bufs_map(a);
    let world = ty_gpu_world(a);

    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let opt0 = ty_option(a, tv0);
    let opt1 = ty_option(a, tv1);
    let ab = a.ty_fun(tv0, tv1);
    let buf0 = a.ty_fun(nat, opt0);
    let buf1 = a.ty_fun(nat, opt1);

    let opt_map_ty = ty_fun_many(a, &[ab, opt0], opt1);
    a.consts.entry(C_GPU_OPT_MAP).or_insert(ConstSig {
        ty_arity: 2,
        ty: opt_map_ty,
    });
    let pmv_ty = ty_fun_many(a, &[nat, ab, buf0], buf1);
    a.consts.entry(C_GPU_PAR_MAP_VAL).or_insert(ConstSig {
        ty_arity: 2,
        ty: pmv_ty,
    });

    let mk_ty = ty_fun_many(a, &[bufs, vec, vec, nat], world);
    a.consts.entry(C_GPU_WORLD_MK).or_insert(ConstSig {
        ty_arity: 0,
        ty: mk_ty,
    });
    let wb_ty = a.ty_fun(world, bufs);
    a.consts.entry(C_GPU_WORLD_BUFS).or_insert(ConstSig {
        ty_arity: 0,
        ty: wb_ty,
    });
    let wl_ty = a.ty_fun(world, vec);
    a.consts.entry(C_GPU_WORLD_LENS).or_insert(ConstSig {
        ty_arity: 0,
        ty: wl_ty,
    });
    a.consts.entry(C_GPU_WORLD_FRAME).or_insert(ConstSig {
        ty_arity: 0,
        ty: wl_ty,
    });
    let wr_ty = a.ty_fun(world, nat);
    a.consts.entry(C_GPU_WORLD_READBACKS).or_insert(ConstSig {
        ty_arity: 0,
        ty: wr_ty,
    });

    let abs_ty = ty_fun_many(a, &[world, nat, nat, vec], b);
    a.consts.entry(C_ABS_GPU_BUF).or_insert(ConstSig {
        ty_arity: 0,
        ty: abs_ty,
    });
    let alloc_ty = ty_fun_many(a, &[world, nat, nat], world);
    a.consts.entry(C_GPU_ALLOC_BUF).or_insert(ConstSig {
        ty_arity: 0,
        ty: alloc_ty,
    });
    let upload_ty = ty_fun_many(a, &[world, nat, vec], world);
    a.consts.entry(C_GPU_UPLOAD_BUF).or_insert(ConstSig {
        ty_arity: 0,
        ty: upload_ty,
    });
    let submit_ty = ty_fun_many(a, &[world, nat, nat, nat, nat, vec], world);
    a.consts.entry(C_GPU_SUBMIT_MAP).or_insert(ConstSig {
        ty_arity: 0,
        ty: submit_ty,
    });
    let present_ty = ty_fun_many(a, &[world, nat], world);
    a.consts.entry(C_GPU_PRESENT_TEX).or_insert(ConstSig {
        ty_arity: 0,
        ty: present_ty,
    });
    let rb_ty = ty_fun_many(a, &[world, nat, nat, nat], nat);
    a.consts.entry(C_GPU_READBACK_SLICE).or_insert(ConstSig {
        ty_arity: 0,
        ty: rb_ty,
    });
    let tick_step_ty = ty_fun_many(a, &[world, nat, nat, nat, vec], world);
    a.consts.entry(C_GPU_TICK_STEP).or_insert(ConstSig {
        ty_arity: 0,
        ty: tick_step_ty,
    });
    let tick_n_ty = ty_fun_many(a, &[nat, world, nat, nat, nat, vec], world);
    a.consts.entry(C_GPU_TICK_N).or_insert(ConstSig {
        ty_arity: 0,
        ty: tick_n_ty,
    });
}

// ============================================================================
// Proof Helpers
// ============================================================================

fn use_opt_case_none(
    cp: &mut CombProof<'_>,
    opt_case_none: Hash,
    ta: TypeId,
    tb: TypeId,
    n_tm: TermId,
    s_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f0 = cp.arena_mut().ty_fun(tv0, tv1);
    let schema = {
        let zn = cp.arena_mut().mk_fvar(0, tv1);
        let zs = cp.arena_mut().mk_fvar(1, f0);
        let none0 = mk_none(cp.arena_mut(), tv0);
        let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, none0, zn, zs);
        cp.arena_mut().mk_eq_typed(tv1, lhs, zn)
    };
    let fab = cp.arena_mut().ty_fun(ta, tb);
    cp.use_lemma(
        opt_case_none,
        schema,
        vec![(0, ta), (1, tb)],
        vec![(0, tb, n_tm), (1, fab, s_tm)],
    )
}

fn use_opt_case_some(
    cp: &mut CombProof<'_>,
    opt_case_some: Hash,
    ta: TypeId,
    tb: TypeId,
    x_tm: TermId,
    n_tm: TermId,
    s_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f0 = cp.arena_mut().ty_fun(tv0, tv1);
    let schema = {
        let zx = cp.arena_mut().mk_fvar(0, tv0);
        let zn = cp.arena_mut().mk_fvar(1, tv1);
        let zs = cp.arena_mut().mk_fvar(2, f0);
        let sx = mk_some(cp.arena_mut(), tv0, zx);
        let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, sx, zn, zs);
        let rhs = cp.arena_mut().mk_app(zs, zx);
        cp.arena_mut().mk_eq_typed(tv1, lhs, rhs)
    };
    let fab = cp.arena_mut().ty_fun(ta, tb);
    cp.use_lemma(
        opt_case_some,
        schema,
        vec![(0, ta), (1, tb)],
        vec![(0, ta, x_tm), (1, tb, n_tm), (2, fab, s_tm)],
    )
}

fn use_opt_cases(
    cp: &mut CombProof<'_>,
    opt_cases: Hash,
    ta: TypeId,
    opt_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let schema = {
        let vo = cp.arena_mut().mk_fvar(0, o0);
        let vx = cp.arena_mut().mk_fvar(1, tv0);
        let none0 = mk_none(cp.arena_mut(), tv0);
        let sx = mk_some(cp.arena_mut(), tv0, vx);
        let eq_none = cp.arena_mut().mk_eq_typed(o0, vo, none0);
        let eq_some = cp.arena_mut().mk_eq_typed(o0, vo, sx);
        let ex_some = mk_c_exists(cp.arena_mut(), 1, tv0, eq_some);
        mk_c_or(cp.arena_mut(), eq_none, ex_some)
    };
    let oa = ty_option(cp.arena_mut(), ta);
    cp.use_lemma(opt_cases, schema, vec![(0, ta)], vec![(0, oa, opt_tm)])
}

fn build_opt_map_unfold_schema(a: &mut HolArena) -> TermId {
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let opt0 = ty_option(a, tv0);
    let opt1 = ty_option(a, tv1);
    let ab = a.ty_fun(tv0, tv1);
    let vf = a.mk_fvar(0, ab);
    let vo = a.mk_fvar(1, opt0);
    let vx = a.mk_fvar(20, tv0);
    let fx = a.mk_app(vf, vx);
    let sfx = mk_some(a, tv1, fx);
    let some_fn = mk_lam(a, 20, tv0, sfx);
    let none1 = mk_none(a, tv1);
    let rhs = mk_opt_case(a, tv0, opt1, vo, none1, some_fn);
    let lhs = mk_gpu_opt_map(a, tv0, tv1, vf, vo);
    a.mk_eq_typed(opt1, lhs, rhs)
}

fn build_par_map_val_unfold_schema(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let opt0 = ty_option(a, tv0);
    let opt1 = ty_option(a, tv1);
    let ab = a.ty_fun(tv0, tv1);
    let buf0 = a.ty_fun(nat, opt0);
    let vn = a.mk_fvar(0, nat);
    let vf = a.mk_fvar(1, ab);
    let vxs = a.mk_fvar(2, buf0);
    let vi = a.mk_fvar(3, nat);
    let xsi = a.mk_app(vxs, vi);
    let mapped = mk_gpu_opt_map(a, tv0, tv1, vf, xsi);
    let lt = mk_nat_lt(a, vi, vn);
    let none1 = mk_none(a, tv1);
    let rhs = mk_c_cond(a, opt1, lt, mapped, none1);
    let pm = mk_gpu_par_map_val(a, tv0, tv1, vn, vf, vxs);
    let lhs = a.mk_app(pm, vi);
    a.mk_eq_typed(opt1, lhs, rhs)
}

fn build_par_map_unfold_schema(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let tv0 = a.ty_var(0);
    let opt0 = ty_option(a, tv0);
    let fn_ty = a.ty_fun(nat, tv0);
    let vn = a.mk_fvar(0, nat);
    let vf = a.mk_fvar(1, fn_ty);
    let vi = a.mk_fvar(2, nat);
    let fi = a.mk_app(vf, vi);
    let sfi = mk_some(a, tv0, fi);
    let none0 = mk_none(a, tv0);
    let lt = mk_nat_lt(a, vi, vn);
    let rhs = mk_c_cond(a, opt0, lt, sfi, none0);
    let pm = mk_par_map(a, tv0, vn, vf);
    let lhs = a.mk_app(pm, vi);
    a.mk_eq_typed(opt0, lhs, rhs)
}

// ============================================================================
// Main Admission Entry Point
// ============================================================================

/// Admits the complete pure `0x07` WebGPU `par_map_fuse` and `Rep = GpuBuf`
/// theorem suite into `core`.
pub fn admit_webgpu_theorems(core: &mut Core) -> Result<WebGpuTheoremHashes, CombError> {
    let detpar = admit_detpar_theory(core)?;
    admit_webgpu_theorems_with_detpar(core, detpar)
}

/// Admits the complete pure `0x07` WebGPU theorem suite reusing an already-admitted
/// `DetParHashes` bundle.
pub fn admit_webgpu_theorems_with_detpar(
    core: &mut Core,
    detpar: DetParHashes,
) -> Result<WebGpuTheoremHashes, CombError> {
    let bv = detpar.bv;
    let na = bv.pc.na;
    let l = na.nl.logic;

    // ------------------------------------------------------------------------
    // 1. Conservative Definitions (`0x303D_5001..=0x303D_5126`)
    // ------------------------------------------------------------------------
    let mk_opt_map_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let opt0 = ty_option(a, tv0);
        let opt1 = ty_option(a, tv1);
        let ab = a.ty_fun(tv0, tv1);
        let vf = a.mk_fvar(0, ab);
        let vo = a.mk_fvar(1, opt0);
        let vx = a.mk_fvar(20, tv0);
        let fx = a.mk_app(vf, vx);
        let sfx = mk_some(a, tv1, fx);
        let some_fn = mk_lam(a, 20, tv0, sfx);
        let none1 = mk_none(a, tv1);
        let body = mk_opt_case(a, tv0, opt1, vo, none1, some_fn);
        Ok(mk_lam_many(a, &[(0, ab), (1, opt0)], body))
    };
    let gpu_opt_map_def = admit_def_const_safe(
        core,
        C_GPU_OPT_MAP,
        2,
        register_webgpu_theorem_sigs,
        mk_opt_map_rhs,
    )?;
    let gpu_opt_map_unfold = admit_unfold_safe(
        core,
        C_GPU_OPT_MAP,
        2,
        gpu_opt_map_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            vec![a.ty_fun(tv0, tv1), ty_option(a, tv0)]
        },
        register_webgpu_theorem_sigs,
        mk_opt_map_rhs,
    )?;

    let mk_par_map_val_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let opt0 = ty_option(a, tv0);
        let opt1 = ty_option(a, tv1);
        let ab = a.ty_fun(tv0, tv1);
        let buf0 = a.ty_fun(nat, opt0);
        let vn = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, ab);
        let vxs = a.mk_fvar(2, buf0);
        let vi = a.mk_fvar(3, nat);
        let xsi = a.mk_app(vxs, vi);
        let mapped = mk_gpu_opt_map(a, tv0, tv1, vf, xsi);
        let lt = mk_nat_lt(a, vi, vn);
        let none1 = mk_none(a, tv1);
        let body = mk_c_cond(a, opt1, lt, mapped, none1);
        Ok(mk_lam_many(
            a,
            &[(0, nat), (1, ab), (2, buf0), (3, nat)],
            body,
        ))
    };
    let gpu_par_map_val_def = admit_def_const_safe(
        core,
        C_GPU_PAR_MAP_VAL,
        2,
        register_webgpu_theorem_sigs,
        mk_par_map_val_rhs,
    )?;
    let gpu_par_map_val_unfold = admit_unfold_safe(
        core,
        C_GPU_PAR_MAP_VAL,
        2,
        gpu_par_map_val_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let opt0 = ty_option(a, tv0);
            vec![nat, a.ty_fun(tv0, tv1), a.ty_fun(nat, opt0), nat]
        },
        register_webgpu_theorem_sigs,
        mk_par_map_val_rhs,
    )?;

    // GpuWorld = (bufs, (lens, (frame, readbacks)))
    let mk_world_mk_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let bufs = ty_bufs_map(a);
        let p_fr = ty_pair(a, vec, nat);
        let p_lfr = ty_pair(a, vec, p_fr);
        let vb = a.mk_fvar(0, bufs);
        let vl = a.mk_fvar(1, vec);
        let vf = a.mk_fvar(2, vec);
        let vr = a.mk_fvar(3, nat);
        let fr = mk_pair(a, vec, nat, vf, vr);
        let lfr = mk_pair(a, vec, p_fr, vl, fr);
        let body = mk_pair(a, bufs, p_lfr, vb, lfr);
        Ok(mk_lam_many(
            a,
            &[(0, bufs), (1, vec), (2, vec), (3, nat)],
            body,
        ))
    };
    let gpu_world_mk_def = admit_def_const_safe(
        core,
        C_GPU_WORLD_MK,
        0,
        register_webgpu_theorem_sigs,
        mk_world_mk_rhs,
    )?;
    let gpu_world_mk_unfold = admit_unfold_safe(
        core,
        C_GPU_WORLD_MK,
        0,
        gpu_world_mk_def,
        |a| vec![ty_bufs_map(a), ty_vec_nat(a), ty_vec_nat(a), ty_nat(a)],
        register_webgpu_theorem_sigs,
        mk_world_mk_rhs,
    )?;

    let mk_world_bufs_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let bufs = ty_bufs_map(a);
        let world = ty_gpu_world(a);
        let p_fr = ty_pair(a, vec, nat);
        let p_lfr = ty_pair(a, vec, p_fr);
        let vw = a.mk_fvar(0, world);
        let body = mk_fst(a, bufs, p_lfr, vw);
        Ok(mk_lam(a, 0, world, body))
    };
    let gpu_world_bufs_def = admit_def_const_safe(
        core,
        C_GPU_WORLD_BUFS,
        0,
        register_webgpu_theorem_sigs,
        mk_world_bufs_rhs,
    )?;
    let gpu_world_bufs_unfold = admit_unfold_safe(
        core,
        C_GPU_WORLD_BUFS,
        0,
        gpu_world_bufs_def,
        |a| vec![ty_gpu_world(a)],
        register_webgpu_theorem_sigs,
        mk_world_bufs_rhs,
    )?;

    let mk_world_lens_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let bufs = ty_bufs_map(a);
        let world = ty_gpu_world(a);
        let p_fr = ty_pair(a, vec, nat);
        let p_lfr = ty_pair(a, vec, p_fr);
        let vw = a.mk_fvar(0, world);
        let lfr = mk_snd(a, bufs, p_lfr, vw);
        let body = mk_fst(a, vec, p_fr, lfr);
        Ok(mk_lam(a, 0, world, body))
    };
    let gpu_world_lens_def = admit_def_const_safe(
        core,
        C_GPU_WORLD_LENS,
        0,
        register_webgpu_theorem_sigs,
        mk_world_lens_rhs,
    )?;
    let gpu_world_lens_unfold = admit_unfold_safe(
        core,
        C_GPU_WORLD_LENS,
        0,
        gpu_world_lens_def,
        |a| vec![ty_gpu_world(a)],
        register_webgpu_theorem_sigs,
        mk_world_lens_rhs,
    )?;

    let mk_world_frame_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let bufs = ty_bufs_map(a);
        let world = ty_gpu_world(a);
        let p_fr = ty_pair(a, vec, nat);
        let p_lfr = ty_pair(a, vec, p_fr);
        let vw = a.mk_fvar(0, world);
        let lfr = mk_snd(a, bufs, p_lfr, vw);
        let fr = mk_snd(a, vec, p_fr, lfr);
        let body = mk_fst(a, vec, nat, fr);
        Ok(mk_lam(a, 0, world, body))
    };
    let gpu_world_frame_def = admit_def_const_safe(
        core,
        C_GPU_WORLD_FRAME,
        0,
        register_webgpu_theorem_sigs,
        mk_world_frame_rhs,
    )?;
    let gpu_world_frame_unfold = admit_unfold_safe(
        core,
        C_GPU_WORLD_FRAME,
        0,
        gpu_world_frame_def,
        |a| vec![ty_gpu_world(a)],
        register_webgpu_theorem_sigs,
        mk_world_frame_rhs,
    )?;

    let mk_world_readbacks_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let bufs = ty_bufs_map(a);
        let world = ty_gpu_world(a);
        let p_fr = ty_pair(a, vec, nat);
        let p_lfr = ty_pair(a, vec, p_fr);
        let vw = a.mk_fvar(0, world);
        let lfr = mk_snd(a, bufs, p_lfr, vw);
        let fr = mk_snd(a, vec, p_fr, lfr);
        let body = mk_snd(a, vec, nat, fr);
        Ok(mk_lam(a, 0, world, body))
    };
    let gpu_world_readbacks_def = admit_def_const_safe(
        core,
        C_GPU_WORLD_READBACKS,
        0,
        register_webgpu_theorem_sigs,
        mk_world_readbacks_rhs,
    )?;
    let gpu_world_readbacks_unfold = admit_unfold_safe(
        core,
        C_GPU_WORLD_READBACKS,
        0,
        gpu_world_readbacks_def,
        |a| vec![ty_gpu_world(a)],
        register_webgpu_theorem_sigs,
        mk_world_readbacks_rhs,
    )?;

    // abs_gpu_buf(w, bid, len, st) := (lens w bid = len) ∧ (∀i. i < len ==> bufs w bid i = st i)
    let mk_abs_gpu_buf_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vbid = a.mk_fvar(1, nat);
        let vlen = a.mk_fvar(2, nat);
        let vst = a.mk_fvar(3, vec);
        let vi = a.mk_fvar(40, nat);
        let wlens = mk_gpu_world_lens(a, vw);
        let len_bid = a.mk_app(wlens, vbid);
        let eq_len = a.mk_eq_typed(nat, len_bid, vlen);
        let wbufs = mk_gpu_world_bufs(a, vw);
        let bufi = mk_app2(a, wbufs, vbid, vi);
        let sti = a.mk_app(vst, vi);
        let eq_el = a.mk_eq_typed(nat, bufi, sti);
        let lt = mk_nat_lt(a, vi, vlen);
        let imp = mk_c_imp(a, lt, eq_el);
        let all_el = mk_c_forall(a, 40, nat, imp);
        let body = mk_c_and(a, eq_len, all_el);
        Ok(mk_lam_many(
            a,
            &[(0, world), (1, nat), (2, nat), (3, vec)],
            body,
        ))
    };
    let abs_gpu_buf_def = admit_def_const_safe(
        core,
        C_ABS_GPU_BUF,
        0,
        register_webgpu_theorem_sigs,
        mk_abs_gpu_buf_rhs,
    )?;
    let abs_gpu_buf_unfold = admit_unfold_safe(
        core,
        C_ABS_GPU_BUF,
        0,
        abs_gpu_buf_def,
        |a| vec![ty_gpu_world(a), ty_nat(a), ty_nat(a), ty_vec_nat(a)],
        register_webgpu_theorem_sigs,
        mk_abs_gpu_buf_rhs,
    )?;

    // AllocGpuBuf(w, bid, len): zeroes bufs[bid], sets lens[bid]=len, keeps frame & readbacks
    let mk_alloc_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vbid = a.mk_fvar(1, nat);
        let vlen = a.mk_fvar(2, nat);
        let vk = a.mk_fvar(30, nat);
        let vi = a.mk_fvar(31, nat);
        let nz = mk_nat_zero(a);
        let zero_vec = mk_lam(a, 31, nat, nz);
        let old_bufs = mk_gpu_world_bufs(a, vw);
        let old_bk = a.mk_app(old_bufs, vk);
        let eq_k = a.mk_eq_typed(nat, vk, vbid);
        let c_buf = mk_c_cond(a, vec, eq_k, zero_vec, old_bk);
        let new_bufs = mk_lam(a, 30, nat, c_buf);
        let old_lens = mk_gpu_world_lens(a, vw);
        let old_lk = a.mk_app(old_lens, vk);
        let c_len = mk_c_cond(a, nat, eq_k, vlen, old_lk);
        let new_lens = mk_lam(a, 30, nat, c_len);
        let fr = mk_gpu_world_frame(a, vw);
        let rb = mk_gpu_world_readbacks(a, vw);
        let _ = vi;
        let body = mk_gpu_world_mk(a, new_bufs, new_lens, fr, rb);
        Ok(mk_lam_many(a, &[(0, world), (1, nat), (2, nat)], body))
    };
    let gpu_alloc_buf_def = admit_def_const_safe(
        core,
        C_GPU_ALLOC_BUF,
        0,
        register_webgpu_theorem_sigs,
        mk_alloc_rhs,
    )?;
    let gpu_alloc_buf_unfold = admit_unfold_safe(
        core,
        C_GPU_ALLOC_BUF,
        0,
        gpu_alloc_buf_def,
        |a| vec![ty_gpu_world(a), ty_nat(a), ty_nat(a)],
        register_webgpu_theorem_sigs,
        mk_alloc_rhs,
    )?;

    // UploadBuf(w, bid, data): writes bufs[bid]=data, keeps lens, frame & readbacks
    let mk_upload_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vbid = a.mk_fvar(1, nat);
        let vdata = a.mk_fvar(2, vec);
        let vk = a.mk_fvar(30, nat);
        let old_bufs = mk_gpu_world_bufs(a, vw);
        let old_bk = a.mk_app(old_bufs, vk);
        let eq_k = a.mk_eq_typed(nat, vk, vbid);
        let c_buf = mk_c_cond(a, vec, eq_k, vdata, old_bk);
        let new_bufs = mk_lam(a, 30, nat, c_buf);
        let lens = mk_gpu_world_lens(a, vw);
        let fr = mk_gpu_world_frame(a, vw);
        let rb = mk_gpu_world_readbacks(a, vw);
        let body = mk_gpu_world_mk(a, new_bufs, lens, fr, rb);
        Ok(mk_lam_many(a, &[(0, world), (1, nat), (2, vec)], body))
    };
    let gpu_upload_buf_def = admit_def_const_safe(
        core,
        C_GPU_UPLOAD_BUF,
        0,
        register_webgpu_theorem_sigs,
        mk_upload_rhs,
    )?;
    let gpu_upload_buf_unfold = admit_unfold_safe(
        core,
        C_GPU_UPLOAD_BUF,
        0,
        gpu_upload_buf_def,
        |a| vec![ty_gpu_world(a), ty_nat(a), ty_vec_nat(a)],
        register_webgpu_theorem_sigs,
        mk_upload_rhs,
    )?;

    // SubmitComputeBatch map pass: runs C_GPU_PAR_MAP_VAL len f (C_GPU_GRID_STRIDE_MAP len t (bufs w src))
    // directly on GPU, writing dst_buf & lens[dst]=len while keeping readbacks unchanged!
    let mk_submit_map_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vsrc = a.mk_fvar(1, nat);
        let vdst = a.mk_fvar(2, nat);
        let vlen = a.mk_fvar(3, nat);
        let vt = a.mk_fvar(4, nat);
        let vf = a.mk_fvar(5, vec);
        let vk = a.mk_fvar(30, nat);
        let vi = a.mk_fvar(31, nat);
        let vx = a.mk_fvar(32, nat);
        let nz = mk_nat_zero(a);
        let old_bufs = mk_gpu_world_bufs(a, vw);
        let src_vec = a.mk_app(old_bufs, vsrc);
        let gs = mk_gpu_grid_stride_map(a, nat, vlen, vt, src_vec);
        let mapped_opt = mk_gpu_par_map_val(a, nat, nat, vlen, vf, gs);
        let mapped_i = a.mk_app(mapped_opt, vi);
        let id_fn = mk_lam(a, 32, nat, vx);
        let dst_val = mk_opt_case(a, nat, nat, mapped_i, nz, id_fn);
        let dst_vec = mk_lam(a, 31, nat, dst_val);
        let old_bk = a.mk_app(old_bufs, vk);
        let eq_k = a.mk_eq_typed(nat, vk, vdst);
        let c_buf = mk_c_cond(a, vec, eq_k, dst_vec, old_bk);
        let new_bufs = mk_lam(a, 30, nat, c_buf);
        let old_lens = mk_gpu_world_lens(a, vw);
        let old_lk = a.mk_app(old_lens, vk);
        let c_len = mk_c_cond(a, nat, eq_k, vlen, old_lk);
        let new_lens = mk_lam(a, 30, nat, c_len);
        let fr = mk_gpu_world_frame(a, vw);
        let rb = mk_gpu_world_readbacks(a, vw);
        let body = mk_gpu_world_mk(a, new_bufs, new_lens, fr, rb);
        Ok(mk_lam_many(
            a,
            &[(0, world), (1, nat), (2, nat), (3, nat), (4, nat), (5, vec)],
            body,
        ))
    };
    let gpu_submit_map_def = admit_def_const_safe(
        core,
        C_GPU_SUBMIT_MAP,
        0,
        register_webgpu_theorem_sigs,
        mk_submit_map_rhs,
    )?;
    let gpu_submit_map_unfold = admit_unfold_safe(
        core,
        C_GPU_SUBMIT_MAP,
        0,
        gpu_submit_map_def,
        |a| {
            vec![
                ty_gpu_world(a),
                ty_nat(a),
                ty_nat(a),
                ty_nat(a),
                ty_nat(a),
                ty_vec_nat(a),
            ]
        },
        register_webgpu_theorem_sigs,
        mk_submit_map_rhs,
    )?;

    // PresentTexture(w, bid): sets frame := bufs w bid, leaves bufs, lens, readbacks unchanged!
    let mk_present_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vbid = a.mk_fvar(1, nat);
        let bufs = mk_gpu_world_bufs(a, vw);
        let lens = mk_gpu_world_lens(a, vw);
        let new_frame = a.mk_app(bufs, vbid);
        let rb = mk_gpu_world_readbacks(a, vw);
        let body = mk_gpu_world_mk(a, bufs, lens, new_frame, rb);
        Ok(mk_lam_many(a, &[(0, world), (1, nat)], body))
    };
    let gpu_present_tex_def = admit_def_const_safe(
        core,
        C_GPU_PRESENT_TEX,
        0,
        register_webgpu_theorem_sigs,
        mk_present_rhs,
    )?;
    let gpu_present_tex_unfold = admit_unfold_safe(
        core,
        C_GPU_PRESENT_TEX,
        0,
        gpu_present_tex_def,
        |a| vec![ty_gpu_world(a), ty_nat(a)],
        register_webgpu_theorem_sigs,
        mk_present_rhs,
    )?;

    // ReadbackBuf(w, bid, off, i) := bufs w bid (off + i)
    let mk_readback_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vbid = a.mk_fvar(1, nat);
        let voff = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let bufs = mk_gpu_world_bufs(a, vw);
        let idx = mk_nat_add(a, voff, vi);
        let body = mk_app2(a, bufs, vbid, idx);
        Ok(mk_lam_many(
            a,
            &[(0, world), (1, nat), (2, nat), (3, nat)],
            body,
        ))
    };
    let gpu_readback_slice_def = admit_def_const_safe(
        core,
        C_GPU_READBACK_SLICE,
        0,
        register_webgpu_theorem_sigs,
        mk_readback_rhs,
    )?;
    let gpu_readback_slice_unfold = admit_unfold_safe(
        core,
        C_GPU_READBACK_SLICE,
        0,
        gpu_readback_slice_def,
        |a| vec![ty_gpu_world(a), ty_nat(a), ty_nat(a), ty_nat(a)],
        register_webgpu_theorem_sigs,
        mk_readback_rhs,
    )?;

    // TickStep(w, bid, len, t, f) := PresentTexture(SubmitComputeBatch(w, bid, bid, len, t, f), bid)
    let mk_tick_step_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vbid = a.mk_fvar(1, nat);
        let vlen = a.mk_fvar(2, nat);
        let vt = a.mk_fvar(3, nat);
        let vf = a.mk_fvar(4, vec);
        let w1 = mk_gpu_submit_map(a, vw, vbid, vbid, vlen, vt, vf);
        let body = mk_gpu_present_tex(a, w1, vbid);
        Ok(mk_lam_many(
            a,
            &[(0, world), (1, nat), (2, nat), (3, nat), (4, vec)],
            body,
        ))
    };
    let gpu_tick_step_def = admit_def_const_safe(
        core,
        C_GPU_TICK_STEP,
        0,
        register_webgpu_theorem_sigs,
        mk_tick_step_rhs,
    )?;
    let gpu_tick_step_unfold = admit_unfold_safe(
        core,
        C_GPU_TICK_STEP,
        0,
        gpu_tick_step_def,
        |a| vec![ty_gpu_world(a), ty_nat(a), ty_nat(a), ty_nat(a), ty_vec_nat(a)],
        register_webgpu_theorem_sigs,
        mk_tick_step_rhs,
    )?;

    // TickN(k, w, bid, len, t, f) := nat_rec w (λn acc. TickStep acc bid len t f) k
    let mk_tick_n_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let world = ty_gpu_world(a);
        let vk = a.mk_fvar(0, nat);
        let vw = a.mk_fvar(1, world);
        let vbid = a.mk_fvar(2, nat);
        let vlen = a.mk_fvar(3, nat);
        let vt = a.mk_fvar(4, nat);
        let vf = a.mk_fvar(5, vec);
        let vn = a.mk_fvar(40, nat);
        let vacc = a.mk_fvar(41, world);
        let _ = vn;
        let step_body = mk_gpu_tick_step(a, vacc, vbid, vlen, vt, vf);
        let step_fn = mk_lam_many(a, &[(40, nat), (41, world)], step_body);
        let body = mk_nat_rec(a, world, vw, step_fn, vk);
        Ok(mk_lam_many(
            a,
            &[(0, nat), (1, world), (2, nat), (3, nat), (4, nat), (5, vec)],
            body,
        ))
    };
    let gpu_tick_n_def = admit_def_const_safe(
        core,
        C_GPU_TICK_N,
        0,
        register_webgpu_theorem_sigs,
        mk_tick_n_rhs,
    )?;
    let gpu_tick_n_unfold = admit_unfold_safe(
        core,
        C_GPU_TICK_N,
        0,
        gpu_tick_n_def,
        |a| {
            vec![
                ty_nat(a),
                ty_gpu_world(a),
                ty_nat(a),
                ty_nat(a),
                ty_nat(a),
                ty_vec_nat(a),
            ]
        },
        register_webgpu_theorem_sigs,
        mk_tick_n_rhs,
    )?;

    // ------------------------------------------------------------------------
    // 2. Helper: `gpu_opt_map_comp`:
    //    `C_GPU_OPT_MAP f (C_GPU_OPT_MAP g o) = C_GPU_OPT_MAP (λx. f (g x)) o`
    // ------------------------------------------------------------------------
    let gpu_opt_map_comp = admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
        let ta = cp.arena_mut().ty_var(0);
        let tb = cp.arena_mut().ty_var(1);
        let tc = cp.arena_mut().ty_var(2);
        let oa = ty_option(cp.arena_mut(), ta);
        let ob = ty_option(cp.arena_mut(), tb);
        let oc = ty_option(cp.arena_mut(), tc);
        let f_ty = cp.arena_mut().ty_fun(tb, tc);
        let g_ty = cp.arena_mut().ty_fun(ta, tb);
        let fg_ty = cp.arena_mut().ty_fun(ta, tc);

        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vg = cp.arena_mut().mk_fvar(1, g_ty);
        let vo = cp.arena_mut().mk_fvar(2, oa);
        let vx = cp.arena_mut().mk_fvar(20, ta);
        let gx = cp.arena_mut().mk_app(vg, vx);
        let fgx = cp.arena_mut().mk_app(vf, gx);
        let fg_lam = mk_lam(cp.arena_mut(), 20, ta, fgx);

        let om_g_vo = mk_gpu_opt_map(cp.arena_mut(), ta, tb, vg, vo);
        let lhs = mk_gpu_opt_map(cp.arena_mut(), tb, tc, vf, om_g_vo);
        let rhs = mk_gpu_opt_map(cp.arena_mut(), ta, tc, fg_lam, vo);
        let goal = cp.arena_mut().mk_eq_typed(oc, lhs, rhs);

        let om_s = build_opt_map_unfold_schema(cp.arena_mut());
        let cases = use_opt_cases(cp, na.opt_cases, ta, vo)?;

        // Case 1: o = NONE
        let none_a = mk_none(cp.arena_mut(), ta);
        let none_b = mk_none(cp.arena_mut(), tb);
        let none_c = mk_none(cp.arena_mut(), tc);
        let hyp_none = cp.arena_mut().mk_eq_typed(oa, vo, none_a);
        let case_none = {
            let a_n = cp.assume(hyp_none);
            let om_ab_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![ta, tb]);
            let om_g = cp.arena_mut().mk_app(om_ab_c, vg);
            let om_bc_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![tb, tc]);
            let om_f = cp.arena_mut().mk_app(om_bc_c, vf);
            let om_ac_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![ta, tc]);
            let om_fg = cp.arena_mut().mk_app(om_ac_c, fg_lam);
            let l1 = cp.app_eq(om_g, a_n)?;
            let u_g = cp.use_lemma(
                gpu_opt_map_unfold,
                om_s,
                vec![(0, ta), (1, tb)],
                vec![(0, g_ty, vg), (1, oa, none_a)],
            )?;
            let vx_g = cp.arena_mut().mk_fvar(20, ta);
            let gx_g = cp.arena_mut().mk_app(vg, vx_g);
            let sgx_g = mk_some(cp.arena_mut(), tb, gx_g);
            let s_g = mk_lam(cp.arena_mut(), 20, ta, sgx_g);
            let ocn_g = use_opt_case_none(cp, na.opt_case_none, ta, ob, none_b, s_g)?;
            let g_none = cp.trans_chain(&[l1, u_g, ocn_g])?;
            let l2 = cp.app_eq(om_f, g_none)?;
            let u_f = cp.use_lemma(
                gpu_opt_map_unfold,
                om_s,
                vec![(0, tb), (1, tc)],
                vec![(0, f_ty, vf), (1, ob, none_b)],
            )?;
            let vy_f = cp.arena_mut().mk_fvar(20, tb);
            let fy_f = cp.arena_mut().mk_app(vf, vy_f);
            let sfy_f = mk_some(cp.arena_mut(), tc, fy_f);
            let s_f = mk_lam(cp.arena_mut(), 20, tb, sfy_f);
            let ocn_f = use_opt_case_none(cp, na.opt_case_none, tb, oc, none_c, s_f)?;
            let lhs_eq = cp.trans_chain(&[l2, u_f, ocn_f])?;

            let r1 = cp.app_eq(om_fg, a_n)?;
            let u_fg = cp.use_lemma(
                gpu_opt_map_unfold,
                om_s,
                vec![(0, ta), (1, tc)],
                vec![(0, fg_ty, fg_lam), (1, oa, none_a)],
            )?;
            let fgx_g = cp.arena_mut().mk_app(fg_lam, vx_g);
            let sfgx_g = mk_some(cp.arena_mut(), tc, fgx_g);
            let s_fg = mk_lam(cp.arena_mut(), 20, ta, sfgx_g);
            let ocn_fg = use_opt_case_none(cp, na.opt_case_none, ta, oc, none_c, s_fg)?;
            let rhs_eq = cp.trans_chain(&[r1, u_fg, ocn_fg])?;
            let rhs_s = cp.sym(rhs_eq)?;
            cp.trans(lhs_eq, rhs_s)?
        };

        // Case 2: ∃x. o = SOME x
        let vw = cp.arena_mut().mk_fvar(25, ta);
        let sw = mk_some(cp.arena_mut(), ta, vw);
        let hyp_some_body = cp.arena_mut().mk_eq_typed(oa, vo, sw);
        let ex_some = mk_c_exists(cp.arena_mut(), 25, ta, hyp_some_body);
        let case_some = {
            let a_ex = cp.assume(ex_some);
            let a_w = cp.assume(hyp_some_body);
            let om_ab_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![ta, tb]);
            let om_g = cp.arena_mut().mk_app(om_ab_c, vg);
            let om_bc_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![tb, tc]);
            let om_f = cp.arena_mut().mk_app(om_bc_c, vf);
            let om_ac_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![ta, tc]);
            let om_fg = cp.arena_mut().mk_app(om_ac_c, fg_lam);
            let l1 = cp.app_eq(om_g, a_w)?;
            let u_g = cp.use_lemma(
                gpu_opt_map_unfold,
                om_s,
                vec![(0, ta), (1, tb)],
                vec![(0, g_ty, vg), (1, oa, sw)],
            )?;
            let vx_g = cp.arena_mut().mk_fvar(20, ta);
            let gx_g = cp.arena_mut().mk_app(vg, vx_g);
            let sgx_g = mk_some(cp.arena_mut(), tb, gx_g);
            let s_g = mk_lam(cp.arena_mut(), 20, ta, sgx_g);
            let ocs_g = use_opt_case_some(cp, na.opt_case_some, ta, ob, vw, none_b, s_g)?;
            let b_g = cp.beta(s_g, vw)?;
            let g_sw = cp.trans_chain(&[l1, u_g, ocs_g, b_g])?;
            let gw = cp.arena_mut().mk_app(vg, vw);
            let sgw = mk_some(cp.arena_mut(), tb, gw);
            let l2 = cp.app_eq(om_f, g_sw)?;
            let u_f = cp.use_lemma(
                gpu_opt_map_unfold,
                om_s,
                vec![(0, tb), (1, tc)],
                vec![(0, f_ty, vf), (1, ob, sgw)],
            )?;
            let vy_f = cp.arena_mut().mk_fvar(20, tb);
            let fy_f = cp.arena_mut().mk_app(vf, vy_f);
            let sfy_f = mk_some(cp.arena_mut(), tc, fy_f);
            let s_f = mk_lam(cp.arena_mut(), 20, tb, sfy_f);
            let ocs_f = use_opt_case_some(cp, na.opt_case_some, tb, oc, gw, none_c, s_f)?;
            let b_f = cp.beta(s_f, gw)?;
            let lhs_eq = cp.trans_chain(&[l2, u_f, ocs_f, b_f])?;

            let r1 = cp.app_eq(om_fg, a_w)?;
            let u_fg = cp.use_lemma(
                gpu_opt_map_unfold,
                om_s,
                vec![(0, ta), (1, tc)],
                vec![(0, fg_ty, fg_lam), (1, oa, sw)],
            )?;
            let fgx_g = cp.arena_mut().mk_app(fg_lam, vx_g);
            let sfgx_g = mk_some(cp.arena_mut(), tc, fgx_g);
            let s_fg = mk_lam(cp.arena_mut(), 20, ta, sfgx_g);
            let ocs_fg = use_opt_case_some(cp, na.opt_case_some, ta, oc, vw, none_c, s_fg)?;
            let b_fg1 = cp.beta(s_fg, vw)?;
            let b_fg2 = cp.beta(fg_lam, vw)?;
            let some_c = cp.arena_mut().mk_const(C_SOME, vec![tc]);
            let b_fg3 = cp.app_eq(some_c, b_fg2)?;
            let rhs_eq = cp.trans_chain(&[r1, u_fg, ocs_fg, b_fg1, b_fg3])?;
            let rhs_s = cp.sym(rhs_eq)?;
            let eq_w = cp.trans(lhs_eq, rhs_s)?;
            cp.exists_elim(&l, a_ex, 25, ta, eq_w)?
        };

        let _ = goal;
        let d_none = cp.disch(&l, hyp_none, case_none)?;
        let d_some = cp.disch(&l, ex_some, case_some)?;
        cp.or_elim(&l, cases, d_none, d_some)
    })?;

    // ------------------------------------------------------------------------
    // 3. `par_map_fuse`:
    //    `C_GPU_PAR_MAP_VAL n f (C_GPU_PAR_MAP_VAL n g xs) = C_GPU_PAR_MAP_VAL n (λx. f (g x)) xs`
    // ------------------------------------------------------------------------
    let par_map_fuse = admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let ta = cp.arena_mut().ty_var(0);
        let tb = cp.arena_mut().ty_var(1);
        let tc = cp.arena_mut().ty_var(2);
        let oa = ty_option(cp.arena_mut(), ta);
        let ob = ty_option(cp.arena_mut(), tb);
        let oc = ty_option(cp.arena_mut(), tc);
        let f_ty = cp.arena_mut().ty_fun(tb, tc);
        let g_ty = cp.arena_mut().ty_fun(ta, tb);
        let fg_ty = cp.arena_mut().ty_fun(ta, tc);
        let buf_a = cp.arena_mut().ty_fun(nat, oa);
        let buf_b = cp.arena_mut().ty_fun(nat, ob);

        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vf = cp.arena_mut().mk_fvar(1, f_ty);
        let vg = cp.arena_mut().mk_fvar(2, g_ty);
        let vxs = cp.arena_mut().mk_fvar(3, buf_a);
        let vi = cp.arena_mut().mk_fvar(10, nat);
        let vx = cp.arena_mut().mk_fvar(20, ta);
        let g_vx = cp.arena_mut().mk_app(vg, vx);
        let fg_vx = cp.arena_mut().mk_app(vf, g_vx);
        let fg_lam = mk_lam(cp.arena_mut(), 20, ta, fg_vx);

        let inner = mk_gpu_par_map_val(cp.arena_mut(), ta, tb, vn, vg, vxs);
        let lhs_fn = mk_gpu_par_map_val(cp.arena_mut(), tb, tc, vn, vf, inner);
        let rhs_fn = mk_gpu_par_map_val(cp.arena_mut(), ta, tc, vn, fg_lam, vxs);

        let pmv_s = build_par_map_val_unfold_schema(cp.arena_mut());
        let u_lhs = cp.use_lemma(
            gpu_par_map_val_unfold,
            pmv_s,
            vec![(0, tb), (1, tc)],
            vec![(0, nat, vn), (1, f_ty, vf), (2, buf_b, inner), (3, nat, vi)],
        )?;
        let u_rhs = cp.use_lemma(
            gpu_par_map_val_unfold,
            pmv_s,
            vec![(0, ta), (1, tc)],
            vec![
                (0, nat, vn),
                (1, fg_ty, fg_lam),
                (2, buf_a, vxs),
                (3, nat, vi),
            ],
        )?;
        let u_inner = cp.use_lemma(
            gpu_par_map_val_unfold,
            pmv_s,
            vec![(0, ta), (1, tb)],
            vec![(0, nat, vn), (1, g_ty, vg), (2, buf_a, vxs), (3, nat, vi)],
        )?;

        let lt = mk_nat_lt(cp.arena_mut(), vi, vn);
        let ct = mk_c_true(cp.arena_mut());
        let cf = archive_theories::logic::mk_c_false(cp.arena_mut());
        let bc = cp.bool_cases(&l, lt);
        let h_t = cp.arena_mut().mk_eq_typed(b, lt, ct);
        let h_f = cp.arena_mut().mk_eq_typed(b, lt, cf);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![oc]);
        let cond_b = cp.arena_mut().mk_const(C_COND, vec![ob]);
        let none_b = mk_none(cp.arena_mut(), tb);
        let none_c = mk_none(cp.arena_mut(), tc);
        let xsi = cp.arena_mut().mk_app(vxs, vi);
        let om_g_xsi = mk_gpu_opt_map(cp.arena_mut(), ta, tb, vg, xsi);
        let om_bc_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![tb, tc]);
        let om_f_c = cp.arena_mut().mk_app(om_bc_c, vf);
        let inner_i = cp.arena_mut().mk_app(inner, vi);
        let om_f_inner = mk_gpu_opt_map(cp.arena_mut(), tb, tc, vf, inner_i);
        let om_fg_xsi = mk_gpu_opt_map(cp.arena_mut(), ta, tc, fg_lam, xsi);

        let comp_s = {
            let za = cp.arena_mut().ty_var(0);
            let zb = cp.arena_mut().ty_var(1);
            let zc = cp.arena_mut().ty_var(2);
            let zoa = ty_option(cp.arena_mut(), za);
            let zoc = ty_option(cp.arena_mut(), zc);
            let zf_ty = cp.arena_mut().ty_fun(zb, zc);
            let zg_ty = cp.arena_mut().ty_fun(za, zb);
            let zf = cp.arena_mut().mk_fvar(0, zf_ty);
            let zg = cp.arena_mut().mk_fvar(1, zg_ty);
            let zo = cp.arena_mut().mk_fvar(2, zoa);
            let zx = cp.arena_mut().mk_fvar(20, za);
            let zgx = cp.arena_mut().mk_app(zg, zx);
            let zfgx = cp.arena_mut().mk_app(zf, zgx);
            let zfg = mk_lam(cp.arena_mut(), 20, za, zfgx);
            let zom_g = mk_gpu_opt_map(cp.arena_mut(), za, zb, zg, zo);
            let zl = mk_gpu_opt_map(cp.arena_mut(), zb, zc, zf, zom_g);
            let zr = mk_gpu_opt_map(cp.arena_mut(), za, zc, zfg, zo);
            cp.arena_mut().mk_eq_typed(zoc, zl, zr)
        };

        // Case lt = TRUE
        let case_t = {
            let a_t = cp.assume(h_t);
            let r_omf = cp.refl(om_f_inner)?;
            let r_nc = cp.refl(none_c)?;
            let c1 = cp.app_many_eq(cond_c, &[a_t, r_omf, r_nc])?;
            let ct1 = cp.cond_true(&l, oc, om_f_inner, none_c)?;
            let r_omg = cp.refl(om_g_xsi)?;
            let r_nb = cp.refl(none_b)?;
            let ci1 = cp.app_many_eq(cond_b, &[a_t, r_omg, r_nb])?;
            let cti = cp.cond_true(&l, ob, om_g_xsi, none_b)?;
            let inner_eq = cp.trans_chain(&[u_inner, ci1, cti])?;
            let om_step = cp.app_eq(om_f_c, inner_eq)?;
            let comp_eq = cp.use_lemma(
                gpu_opt_map_comp,
                comp_s,
                vec![(0, ta), (1, tb), (2, tc)],
                vec![(0, f_ty, vf), (1, g_ty, vg), (2, oa, xsi)],
            )?;
            let lhs_res = cp.trans_chain(&[u_lhs, c1, ct1, om_step, comp_eq])?;

            let r_omfg = cp.refl(om_fg_xsi)?;
            let cr1 = cp.app_many_eq(cond_c, &[a_t, r_omfg, r_nc])?;
            let ctr = cp.cond_true(&l, oc, om_fg_xsi, none_c)?;
            let rhs_res = cp.trans_chain(&[u_rhs, cr1, ctr])?;
            let rhs_s = cp.sym(rhs_res)?;
            cp.trans(lhs_res, rhs_s)?
        };

        // Case lt = FALSE
        let case_f = {
            let a_f = cp.assume(h_f);
            let r_omf = cp.refl(om_f_inner)?;
            let r_nc = cp.refl(none_c)?;
            let c1 = cp.app_many_eq(cond_c, &[a_f, r_omf, r_nc])?;
            let cf1 = cp.cond_false(&l, oc, om_f_inner, none_c)?;
            let lhs_res = cp.trans_chain(&[u_lhs, c1, cf1])?;

            let r_omfg = cp.refl(om_fg_xsi)?;
            let cr1 = cp.app_many_eq(cond_c, &[a_f, r_omfg, r_nc])?;
            let cfr = cp.cond_false(&l, oc, om_fg_xsi, none_c)?;
            let rhs_res = cp.trans_chain(&[u_rhs, cr1, cfr])?;
            let rhs_s = cp.sym(rhs_res)?;
            cp.trans(lhs_res, rhs_s)?
        };

        let d_t = cp.disch(&l, h_t, case_t)?;
        let d_f = cp.disch(&l, h_f, case_f)?;
        let pt_eq = cp.or_elim(&l, bc, d_t, d_f)?;
        cp.fun_ext_from_pointwise(nat, oc, 10, lhs_fn, rhs_fn, pt_eq)
    })?;

    // ------------------------------------------------------------------------
    // 4. `par_map_fuse_detpar`:
    //    `C_GPU_PAR_MAP_VAL n f (C_PAR_MAP n g) = C_PAR_MAP n (λi. f (g i))`
    // ------------------------------------------------------------------------
    let par_map_fuse_detpar = admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let ta = cp.arena_mut().ty_var(0);
        let tb = cp.arena_mut().ty_var(1);
        let oa = ty_option(cp.arena_mut(), ta);
        let ob = ty_option(cp.arena_mut(), tb);
        let f_ty = cp.arena_mut().ty_fun(ta, tb);
        let g_ty = cp.arena_mut().ty_fun(nat, ta);
        let fg_ty = cp.arena_mut().ty_fun(nat, tb);
        let buf_a = cp.arena_mut().ty_fun(nat, oa);

        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vg = cp.arena_mut().mk_fvar(1, g_ty);
        let vf = cp.arena_mut().mk_fvar(2, f_ty);
        let vi = cp.arena_mut().mk_fvar(10, nat);
        let vk = cp.arena_mut().mk_fvar(20, nat);
        let g_vk = cp.arena_mut().mk_app(vg, vk);
        let fg_vk = cp.arena_mut().mk_app(vf, g_vk);
        let fg_lam = mk_lam(cp.arena_mut(), 20, nat, fg_vk);

        let pm_g = mk_par_map(cp.arena_mut(), ta, vn, vg);
        let lhs_fn = mk_gpu_par_map_val(cp.arena_mut(), ta, tb, vn, vf, pm_g);
        let rhs_fn = mk_par_map(cp.arena_mut(), tb, vn, fg_lam);

        let pmv_s = build_par_map_val_unfold_schema(cp.arena_mut());
        let pm_s = build_par_map_unfold_schema(cp.arena_mut());
        let om_s = build_opt_map_unfold_schema(cp.arena_mut());

        let u_lhs = cp.use_lemma(
            gpu_par_map_val_unfold,
            pmv_s,
            vec![(0, ta), (1, tb)],
            vec![(0, nat, vn), (1, f_ty, vf), (2, buf_a, pm_g), (3, nat, vi)],
        )?;
        let u_pmg = cp.use_lemma(
            detpar.par_map_unfold,
            pm_s,
            vec![(0, ta)],
            vec![(0, nat, vn), (1, g_ty, vg), (2, nat, vi)],
        )?;
        let u_rhs = cp.use_lemma(
            detpar.par_map_unfold,
            pm_s,
            vec![(0, tb)],
            vec![(0, nat, vn), (1, fg_ty, fg_lam), (2, nat, vi)],
        )?;

        let lt = mk_nat_lt(cp.arena_mut(), vi, vn);
        let ct = mk_c_true(cp.arena_mut());
        let cf = archive_theories::logic::mk_c_false(cp.arena_mut());
        let bc = cp.bool_cases(&l, lt);
        let h_t = cp.arena_mut().mk_eq_typed(b, lt, ct);
        let h_f = cp.arena_mut().mk_eq_typed(b, lt, cf);

        let cond_a = cp.arena_mut().mk_const(C_COND, vec![oa]);
        let cond_b = cp.arena_mut().mk_const(C_COND, vec![ob]);
        let none_a = mk_none(cp.arena_mut(), ta);
        let none_b = mk_none(cp.arena_mut(), tb);
        let gi = cp.arena_mut().mk_app(vg, vi);
        let sgi = mk_some(cp.arena_mut(), ta, gi);
        let fgi_app = cp.arena_mut().mk_app(fg_lam, vi);
        let sfgi_app = mk_some(cp.arena_mut(), tb, fgi_app);
        let om_ab_c = cp.arena_mut().mk_const(C_GPU_OPT_MAP, vec![ta, tb]);
        let om_f_c = cp.arena_mut().mk_app(om_ab_c, vf);
        let pmg_i = cp.arena_mut().mk_app(pm_g, vi);
        let om_f_pmgi = mk_gpu_opt_map(cp.arena_mut(), ta, tb, vf, pmg_i);

        // Case lt = TRUE
        let case_t = {
            let a_t = cp.assume(h_t);
            let r_omf = cp.refl(om_f_pmgi)?;
            let r_nb = cp.refl(none_b)?;
            let c1 = cp.app_many_eq(cond_b, &[a_t, r_omf, r_nb])?;
            let ct1 = cp.cond_true(&l, ob, om_f_pmgi, none_b)?;
            let r_sgi = cp.refl(sgi)?;
            let r_na = cp.refl(none_a)?;
            let ci = cp.app_many_eq(cond_a, &[a_t, r_sgi, r_na])?;
            let cti = cp.cond_true(&l, oa, sgi, none_a)?;
            let pmg_eq = cp.trans_chain(&[u_pmg, ci, cti])?;
            let om_step = cp.app_eq(om_f_c, pmg_eq)?;
            let u_om = cp.use_lemma(
                gpu_opt_map_unfold,
                om_s,
                vec![(0, ta), (1, tb)],
                vec![(0, f_ty, vf), (1, oa, sgi)],
            )?;
            let vx_f = cp.arena_mut().mk_fvar(20, ta);
            let fx_f = cp.arena_mut().mk_app(vf, vx_f);
            let sfx_f = mk_some(cp.arena_mut(), tb, fx_f);
            let s_f = mk_lam(cp.arena_mut(), 20, ta, sfx_f);
            let ocs = use_opt_case_some(cp, na.opt_case_some, ta, ob, gi, none_b, s_f)?;
            let b_sf = cp.beta(s_f, gi)?;
            let lhs_eq = cp.trans_chain(&[u_lhs, c1, ct1, om_step, u_om, ocs, b_sf])?;

            let r_sfgi = cp.refl(sfgi_app)?;
            let cr = cp.app_many_eq(cond_b, &[a_t, r_sfgi, r_nb])?;
            let ctr = cp.cond_true(&l, ob, sfgi_app, none_b)?;
            let b_fg = cp.beta(fg_lam, vi)?;
            let some_b = cp.arena_mut().mk_const(C_SOME, vec![tb]);
            let b_sfg = cp.app_eq(some_b, b_fg)?;
            let rhs_eq = cp.trans_chain(&[u_rhs, cr, ctr, b_sfg])?;
            let rhs_s = cp.sym(rhs_eq)?;
            cp.trans(lhs_eq, rhs_s)?
        };

        // Case lt = FALSE
        let case_f = {
            let a_f = cp.assume(h_f);
            let r_omf = cp.refl(om_f_pmgi)?;
            let r_nb = cp.refl(none_b)?;
            let c1 = cp.app_many_eq(cond_b, &[a_f, r_omf, r_nb])?;
            let cf1 = cp.cond_false(&l, ob, om_f_pmgi, none_b)?;
            let lhs_eq = cp.trans_chain(&[u_lhs, c1, cf1])?;

            let r_sfgi = cp.refl(sfgi_app)?;
            let cr = cp.app_many_eq(cond_b, &[a_f, r_sfgi, r_nb])?;
            let cfr = cp.cond_false(&l, ob, sfgi_app, none_b)?;
            let rhs_eq = cp.trans_chain(&[u_rhs, cr, cfr])?;
            let rhs_s = cp.sym(rhs_eq)?;
            cp.trans(lhs_eq, rhs_s)?
        };

        let d_t = cp.disch(&l, h_t, case_t)?;
        let d_f = cp.disch(&l, h_f, case_f)?;
        let pt_eq = cp.or_elim(&l, bc, d_t, d_f)?;
        cp.fun_ext_from_pointwise(nat, ob, 10, lhs_fn, rhs_fn, pt_eq)
    })?;

    // ------------------------------------------------------------------------
    // 5. `par_map_fuse_3`: 3-stage N-stage vertical fusion
    // ------------------------------------------------------------------------
    let par_map_fuse_3 = admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let ta = cp.arena_mut().ty_var(0);
        let tb = cp.arena_mut().ty_var(1);
        let tc = cp.arena_mut().ty_var(2);
        let td = cp.arena_mut().ty_var(3);
        let oa = ty_option(cp.arena_mut(), ta);
        let ob = ty_option(cp.arena_mut(), tb);
        let oc = ty_option(cp.arena_mut(), tc);
        let od = ty_option(cp.arena_mut(), td);
        let buf_a = cp.arena_mut().ty_fun(nat, oa);
        let buf_b = cp.arena_mut().ty_fun(nat, ob);
        let f_ty = cp.arena_mut().ty_fun(tc, td);
        let g_ty = cp.arena_mut().ty_fun(tb, tc);
        let h_ty = cp.arena_mut().ty_fun(ta, tb);
        let fg_ty = cp.arena_mut().ty_fun(tb, td);
        let fgh_ty = cp.arena_mut().ty_fun(ta, td);

        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vf = cp.arena_mut().mk_fvar(1, f_ty);
        let vg = cp.arena_mut().mk_fvar(2, g_ty);
        let vh = cp.arena_mut().mk_fvar(3, h_ty);
        let vxs = cp.arena_mut().mk_fvar(4, buf_a);

        let vy = cp.arena_mut().mk_fvar(20, tb);
        let g_vy = cp.arena_mut().mk_app(vg, vy);
        let fg_vy = cp.arena_mut().mk_app(vf, g_vy);
        let fg_lam = mk_lam(cp.arena_mut(), 20, tb, fg_vy);
        let vx = cp.arena_mut().mk_fvar(20, ta);
        let hx = cp.arena_mut().mk_app(vh, vx);
        let g_hx = cp.arena_mut().mk_app(vg, hx);
        let fg_hx = cp.arena_mut().mk_app(vf, g_hx);
        let fgh_lam = mk_lam(cp.arena_mut(), 20, ta, fg_hx);
        let fg_hx_un = cp.arena_mut().mk_app(fg_lam, hx);
        let fgh_unbeta = mk_lam(cp.arena_mut(), 20, ta, fg_hx_un);

        let fuse_s = {
            let za = cp.arena_mut().ty_var(0);
            let zb = cp.arena_mut().ty_var(1);
            let zc = cp.arena_mut().ty_var(2);
            let zoa = ty_option(cp.arena_mut(), za);
            let zoc = ty_option(cp.arena_mut(), zc);
            let zbufa = cp.arena_mut().ty_fun(nat, zoa);
            let zbufc = cp.arena_mut().ty_fun(nat, zoc);
            let zf_ty = cp.arena_mut().ty_fun(zb, zc);
            let zg_ty = cp.arena_mut().ty_fun(za, zb);
            let zn = cp.arena_mut().mk_fvar(0, nat);
            let zf = cp.arena_mut().mk_fvar(1, zf_ty);
            let zg = cp.arena_mut().mk_fvar(2, zg_ty);
            let zxs = cp.arena_mut().mk_fvar(3, zbufa);
            let zx = cp.arena_mut().mk_fvar(20, za);
            let zgx = cp.arena_mut().mk_app(zg, zx);
            let zfgx = cp.arena_mut().mk_app(zf, zgx);
            let zfg = mk_lam(cp.arena_mut(), 20, za, zfgx);
            let zin = mk_gpu_par_map_val(cp.arena_mut(), za, zb, zn, zg, zxs);
            let zl = mk_gpu_par_map_val(cp.arena_mut(), zb, zc, zn, zf, zin);
            let zr = mk_gpu_par_map_val(cp.arena_mut(), za, zc, zn, zfg, zxs);
            cp.arena_mut().mk_eq_typed(zbufc, zl, zr)
        };

        let m_h = mk_gpu_par_map_val(cp.arena_mut(), ta, tb, vn, vh, vxs);
        let s1 = cp.use_lemma(
            par_map_fuse,
            fuse_s,
            vec![(0, tb), (1, tc), (2, td)],
            vec![(0, nat, vn), (1, f_ty, vf), (2, g_ty, vg), (3, buf_b, m_h)],
        )?;
        let s2 = cp.use_lemma(
            par_map_fuse,
            fuse_s,
            vec![(0, ta), (1, tb), (2, td)],
            vec![
                (0, nat, vn),
                (1, fg_ty, fg_lam),
                (2, h_ty, vh),
                (3, buf_a, vxs),
            ],
        )?;
        // Beta-normalize `λx. (λy. f (g y)) (h x)` -> `λx. f (g (h x))`
        let b_step = cp.beta(fg_lam, hx)?;
        let fn_eq = cp.abs(20, ta, b_step)?;
        let _ = (fgh_ty, fgh_lam, fgh_unbeta, oc, od);
        let pmv_ad_c = cp.arena_mut().mk_const(C_GPU_PAR_MAP_VAL, vec![ta, td]);
        let pmv_n = cp.arena_mut().mk_app(pmv_ad_c, vn);
        let lift1 = cp.app_eq(pmv_n, fn_eq)?;
        let r_xs = cp.refl(vxs)?;
        let s3 = cp.mk_comb(lift1, r_xs)?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // ------------------------------------------------------------------------
    // 6. `gpu_grid_stride_map_fuse`:
    //    `0 < t ==> C_GPU_PAR_MAP_VAL n f (C_GPU_GRID_STRIDE_MAP n t g) = C_GPU_GRID_STRIDE_MAP n t (λi. f (g i))`
    // ------------------------------------------------------------------------
    let gpu_grid_stride_map_fuse = admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let ta = cp.arena_mut().ty_var(0);
        let tb = cp.arena_mut().ty_var(1);
        let f_ty = cp.arena_mut().ty_fun(ta, tb);
        let g_ty = cp.arena_mut().ty_fun(nat, ta);
        let fg_ty = cp.arena_mut().ty_fun(nat, tb);

        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vt = cp.arena_mut().mk_fvar(1, nat);
        let vg = cp.arena_mut().mk_fvar(2, g_ty);
        let vf = cp.arena_mut().mk_fvar(3, f_ty);
        let vk = cp.arena_mut().mk_fvar(20, nat);
        let g_vk = cp.arena_mut().mk_app(vg, vk);
        let fg_vk = cp.arena_mut().mk_app(vf, g_vk);
        let fg_lam = mk_lam(cp.arena_mut(), 20, nat, fg_vk);
        let nz = mk_nat_zero(cp.arena_mut());
        let hyp_pos = mk_nat_lt(cp.arena_mut(), nz, vt);
        let a_pos = cp.assume(hyp_pos);

        let gs_eq_s = {
            let z0 = cp.arena_mut().ty_var(0);
            let zo = ty_option(cp.arena_mut(), z0);
            let zbuf = cp.arena_mut().ty_fun(nat, zo);
            let zf_ty = cp.arena_mut().ty_fun(nat, z0);
            let zn = cp.arena_mut().mk_fvar(0, nat);
            let zt = cp.arena_mut().mk_fvar(1, nat);
            let zf = cp.arena_mut().mk_fvar(2, zf_ty);
            let hp = mk_nat_lt(cp.arena_mut(), nz, zt);
            let gl = mk_gpu_grid_stride_map(cp.arena_mut(), z0, zn, zt, zf);
            let pl = mk_par_map(cp.arena_mut(), z0, zn, zf);
            let eq = cp.arena_mut().mk_eq_typed(zbuf, gl, pl);
            mk_c_imp(cp.arena_mut(), hp, eq)
        };
        let gs_g_imp = cp.use_lemma(
            detpar.gpu_grid_stride_map_equiv,
            gs_eq_s,
            vec![(0, ta)],
            vec![(0, nat, vn), (1, nat, vt), (2, g_ty, vg)],
        )?;
        let gs_g = cp.mp(&l, gs_g_imp, a_pos)?;
        let gs_fg_imp = cp.use_lemma(
            detpar.gpu_grid_stride_map_equiv,
            gs_eq_s,
            vec![(0, tb)],
            vec![(0, nat, vn), (1, nat, vt), (2, fg_ty, fg_lam)],
        )?;
        let gs_fg = cp.mp(&l, gs_fg_imp, a_pos)?;
        let gs_fg_s = cp.sym(gs_fg)?;

        let pmv_ab_c = cp.arena_mut().mk_const(C_GPU_PAR_MAP_VAL, vec![ta, tb]);
        let pmv_nf = mk_app2(cp.arena_mut(), pmv_ab_c, vn, vf);
        let s1 = cp.app_eq(pmv_nf, gs_g)?;

        let dp_s = {
            let za = cp.arena_mut().ty_var(0);
            let zb = cp.arena_mut().ty_var(1);
            let zob = ty_option(cp.arena_mut(), zb);
            let zbufb = cp.arena_mut().ty_fun(nat, zob);
            let zg_ty = cp.arena_mut().ty_fun(nat, za);
            let zf_ty = cp.arena_mut().ty_fun(za, zb);
            let zn = cp.arena_mut().mk_fvar(0, nat);
            let zg = cp.arena_mut().mk_fvar(1, zg_ty);
            let zf = cp.arena_mut().mk_fvar(2, zf_ty);
            let zk = cp.arena_mut().mk_fvar(20, nat);
            let zgk = cp.arena_mut().mk_app(zg, zk);
            let zfgk = cp.arena_mut().mk_app(zf, zgk);
            let zfg = mk_lam(cp.arena_mut(), 20, nat, zfgk);
            let zpm = mk_par_map(cp.arena_mut(), za, zn, zg);
            let zl = mk_gpu_par_map_val(cp.arena_mut(), za, zb, zn, zf, zpm);
            let zr = mk_par_map(cp.arena_mut(), zb, zn, zfg);
            cp.arena_mut().mk_eq_typed(zbufb, zl, zr)
        };
        let s2 = cp.use_lemma(
            par_map_fuse_detpar,
            dp_s,
            vec![(0, ta), (1, tb)],
            vec![(0, nat, vn), (1, g_ty, vg), (2, f_ty, vf)],
        )?;
        let eq = cp.trans_chain(&[s1, s2, gs_fg_s])?;
        cp.disch(&l, hyp_pos, eq)
    })?;

    // Helper schemas for GpuWorld projections on `C_GPU_WORLD_MK b l f r`
    let prove_world_proj_bufs = |cp: &mut CombProof<'_>,
                                 bufs_tm: TermId,
                                 lens_tm: TermId,
                                 fr_tm: TermId,
                                 rb_tm: TermId|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let vec = ty_vec_nat(cp.arena_mut());
        let bufs = ty_bufs_map(cp.arena_mut());
        let world = ty_gpu_world(cp.arena_mut());
        let p_fr = ty_pair(cp.arena_mut(), vec, nat);
        let p_lfr = ty_pair(cp.arena_mut(), vec, p_fr);
        let mk_s = {
            let vb = cp.arena_mut().mk_fvar(0, bufs);
            let vl = cp.arena_mut().mk_fvar(1, vec);
            let vf = cp.arena_mut().mk_fvar(2, vec);
            let vr = cp.arena_mut().mk_fvar(3, nat);
            let lhs = mk_gpu_world_mk(cp.arena_mut(), vb, vl, vf, vr);
            let p1 = mk_pair(cp.arena_mut(), vec, nat, vf, vr);
            let p2 = mk_pair(cp.arena_mut(), vec, p_fr, vl, p1);
            let rhs = mk_pair(cp.arena_mut(), bufs, p_lfr, vb, p2);
            cp.arena_mut().mk_eq_typed(world, lhs, rhs)
        };
        let bufs_s = {
            let vw = cp.arena_mut().mk_fvar(0, world);
            let lhs = mk_gpu_world_bufs(cp.arena_mut(), vw);
            let rhs = mk_fst(cp.arena_mut(), bufs, p_lfr, vw);
            cp.arena_mut().mk_eq_typed(bufs, lhs, rhs)
        };
        let w_tm = mk_gpu_world_mk(cp.arena_mut(), bufs_tm, lens_tm, fr_tm, rb_tm);
        let u1 = cp.use_lemma(gpu_world_bufs_unfold, bufs_s, vec![], vec![(0, world, w_tm)])?;
        let u2 = cp.use_lemma(
            gpu_world_mk_unfold,
            mk_s,
            vec![],
            vec![
                (0, bufs, bufs_tm),
                (1, vec, lens_tm),
                (2, vec, fr_tm),
                (3, nat, rb_tm),
            ],
        )?;
        let fst_c = cp.arena_mut().mk_const(C_FST, vec![bufs, p_lfr]);
        let s2 = cp.app_eq(fst_c, u2)?;
        let fr_p = mk_pair(cp.arena_mut(), vec, nat, fr_tm, rb_tm);
        let lfr_tm = mk_pair(cp.arena_mut(), vec, p_fr, lens_tm, fr_p);
        let s3 = cp.fst_pair(&l, bufs, p_lfr, bufs_tm, lfr_tm)?;
        cp.trans_chain(&[u1, s2, s3])
    };

    let prove_world_proj_lens = |cp: &mut CombProof<'_>,
                                 bufs_tm: TermId,
                                 lens_tm: TermId,
                                 fr_tm: TermId,
                                 rb_tm: TermId|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let vec = ty_vec_nat(cp.arena_mut());
        let bufs = ty_bufs_map(cp.arena_mut());
        let world = ty_gpu_world(cp.arena_mut());
        let p_fr = ty_pair(cp.arena_mut(), vec, nat);
        let p_lfr = ty_pair(cp.arena_mut(), vec, p_fr);
        let mk_s = {
            let vb = cp.arena_mut().mk_fvar(0, bufs);
            let vl = cp.arena_mut().mk_fvar(1, vec);
            let vf = cp.arena_mut().mk_fvar(2, vec);
            let vr = cp.arena_mut().mk_fvar(3, nat);
            let lhs = mk_gpu_world_mk(cp.arena_mut(), vb, vl, vf, vr);
            let p1 = mk_pair(cp.arena_mut(), vec, nat, vf, vr);
            let p2 = mk_pair(cp.arena_mut(), vec, p_fr, vl, p1);
            let rhs = mk_pair(cp.arena_mut(), bufs, p_lfr, vb, p2);
            cp.arena_mut().mk_eq_typed(world, lhs, rhs)
        };
        let lens_s = {
            let vw = cp.arena_mut().mk_fvar(0, world);
            let lhs = mk_gpu_world_lens(cp.arena_mut(), vw);
            let lfr = mk_snd(cp.arena_mut(), bufs, p_lfr, vw);
            let rhs = mk_fst(cp.arena_mut(), vec, p_fr, lfr);
            cp.arena_mut().mk_eq_typed(vec, lhs, rhs)
        };
        let w_tm = mk_gpu_world_mk(cp.arena_mut(), bufs_tm, lens_tm, fr_tm, rb_tm);
        let u1 = cp.use_lemma(gpu_world_lens_unfold, lens_s, vec![], vec![(0, world, w_tm)])?;
        let u2 = cp.use_lemma(
            gpu_world_mk_unfold,
            mk_s,
            vec![],
            vec![
                (0, bufs, bufs_tm),
                (1, vec, lens_tm),
                (2, vec, fr_tm),
                (3, nat, rb_tm),
            ],
        )?;
        let snd_c = cp.arena_mut().mk_const(C_SND, vec![bufs, p_lfr]);
        let fst_c = cp.arena_mut().mk_const(C_FST, vec![vec, p_fr]);
        let fr_pair = mk_pair(cp.arena_mut(), vec, nat, fr_tm, rb_tm);
        let lfr_tm = mk_pair(cp.arena_mut(), vec, p_fr, lens_tm, fr_pair);
        let ap_snd = cp.app_eq(snd_c, u2)?;
        let sp_snd = cp.snd_pair(&l, bufs, p_lfr, bufs_tm, lfr_tm)?;
        let s_snd = cp.trans(ap_snd, sp_snd)?;
        let ap_fst = cp.app_eq(fst_c, s_snd)?;
        let fp_fst = cp.fst_pair(&l, vec, p_fr, lens_tm, fr_pair)?;
        let s_fst = cp.trans(ap_fst, fp_fst)?;
        cp.trans(u1, s_fst)
    };

    let prove_world_proj_frame = |cp: &mut CombProof<'_>,
                                  bufs_tm: TermId,
                                  lens_tm: TermId,
                                  fr_tm: TermId,
                                  rb_tm: TermId|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let vec = ty_vec_nat(cp.arena_mut());
        let bufs = ty_bufs_map(cp.arena_mut());
        let world = ty_gpu_world(cp.arena_mut());
        let p_fr = ty_pair(cp.arena_mut(), vec, nat);
        let p_lfr = ty_pair(cp.arena_mut(), vec, p_fr);
        let mk_s = {
            let vb = cp.arena_mut().mk_fvar(0, bufs);
            let vl = cp.arena_mut().mk_fvar(1, vec);
            let vf = cp.arena_mut().mk_fvar(2, vec);
            let vr = cp.arena_mut().mk_fvar(3, nat);
            let lhs = mk_gpu_world_mk(cp.arena_mut(), vb, vl, vf, vr);
            let p1 = mk_pair(cp.arena_mut(), vec, nat, vf, vr);
            let p2 = mk_pair(cp.arena_mut(), vec, p_fr, vl, p1);
            let rhs = mk_pair(cp.arena_mut(), bufs, p_lfr, vb, p2);
            cp.arena_mut().mk_eq_typed(world, lhs, rhs)
        };
        let fr_s = {
            let vw = cp.arena_mut().mk_fvar(0, world);
            let lhs = mk_gpu_world_frame(cp.arena_mut(), vw);
            let lfr = mk_snd(cp.arena_mut(), bufs, p_lfr, vw);
            let fr = mk_snd(cp.arena_mut(), vec, p_fr, lfr);
            let rhs = mk_fst(cp.arena_mut(), vec, nat, fr);
            cp.arena_mut().mk_eq_typed(vec, lhs, rhs)
        };
        let w_tm = mk_gpu_world_mk(cp.arena_mut(), bufs_tm, lens_tm, fr_tm, rb_tm);
        let u1 = cp.use_lemma(gpu_world_frame_unfold, fr_s, vec![], vec![(0, world, w_tm)])?;
        let u2 = cp.use_lemma(
            gpu_world_mk_unfold,
            mk_s,
            vec![],
            vec![
                (0, bufs, bufs_tm),
                (1, vec, lens_tm),
                (2, vec, fr_tm),
                (3, nat, rb_tm),
            ],
        )?;
        let snd1 = cp.arena_mut().mk_const(C_SND, vec![bufs, p_lfr]);
        let snd2 = cp.arena_mut().mk_const(C_SND, vec![vec, p_fr]);
        let fst3 = cp.arena_mut().mk_const(C_FST, vec![vec, nat]);
        let fr_pair = mk_pair(cp.arena_mut(), vec, nat, fr_tm, rb_tm);
        let lfr_tm = mk_pair(cp.arena_mut(), vec, p_fr, lens_tm, fr_pair);
        let a1 = cp.app_eq(snd1, u2)?;
        let p1 = cp.snd_pair(&l, bufs, p_lfr, bufs_tm, lfr_tm)?;
        let s1 = cp.trans(a1, p1)?;
        let a2 = cp.app_eq(snd2, s1)?;
        let p2 = cp.snd_pair(&l, vec, p_fr, lens_tm, fr_pair)?;
        let s2 = cp.trans(a2, p2)?;
        let a3 = cp.app_eq(fst3, s2)?;
        let p3 = cp.fst_pair(&l, vec, nat, fr_tm, rb_tm)?;
        let s3 = cp.trans(a3, p3)?;
        cp.trans(u1, s3)
    };

    let prove_world_proj_readbacks = |cp: &mut CombProof<'_>,
                                      bufs_tm: TermId,
                                      lens_tm: TermId,
                                      fr_tm: TermId,
                                      rb_tm: TermId|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let vec = ty_vec_nat(cp.arena_mut());
        let bufs = ty_bufs_map(cp.arena_mut());
        let world = ty_gpu_world(cp.arena_mut());
        let p_fr = ty_pair(cp.arena_mut(), vec, nat);
        let p_lfr = ty_pair(cp.arena_mut(), vec, p_fr);
        let mk_s = {
            let vb = cp.arena_mut().mk_fvar(0, bufs);
            let vl = cp.arena_mut().mk_fvar(1, vec);
            let vf = cp.arena_mut().mk_fvar(2, vec);
            let vr = cp.arena_mut().mk_fvar(3, nat);
            let lhs = mk_gpu_world_mk(cp.arena_mut(), vb, vl, vf, vr);
            let p1 = mk_pair(cp.arena_mut(), vec, nat, vf, vr);
            let p2 = mk_pair(cp.arena_mut(), vec, p_fr, vl, p1);
            let rhs = mk_pair(cp.arena_mut(), bufs, p_lfr, vb, p2);
            cp.arena_mut().mk_eq_typed(world, lhs, rhs)
        };
        let rb_s = {
            let vw = cp.arena_mut().mk_fvar(0, world);
            let lhs = mk_gpu_world_readbacks(cp.arena_mut(), vw);
            let lfr = mk_snd(cp.arena_mut(), bufs, p_lfr, vw);
            let fr = mk_snd(cp.arena_mut(), vec, p_fr, lfr);
            let rhs = mk_snd(cp.arena_mut(), vec, nat, fr);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let w_tm = mk_gpu_world_mk(cp.arena_mut(), bufs_tm, lens_tm, fr_tm, rb_tm);
        let u1 = cp.use_lemma(gpu_world_readbacks_unfold, rb_s, vec![], vec![(0, world, w_tm)])?;
        let u2 = cp.use_lemma(
            gpu_world_mk_unfold,
            mk_s,
            vec![],
            vec![
                (0, bufs, bufs_tm),
                (1, vec, lens_tm),
                (2, vec, fr_tm),
                (3, nat, rb_tm),
            ],
        )?;
        let snd1 = cp.arena_mut().mk_const(C_SND, vec![bufs, p_lfr]);
        let snd2 = cp.arena_mut().mk_const(C_SND, vec![vec, p_fr]);
        let snd3 = cp.arena_mut().mk_const(C_SND, vec![vec, nat]);
        let fr_pair = mk_pair(cp.arena_mut(), vec, nat, fr_tm, rb_tm);
        let lfr_tm = mk_pair(cp.arena_mut(), vec, p_fr, lens_tm, fr_pair);
        let a1 = cp.app_eq(snd1, u2)?;
        let p1 = cp.snd_pair(&l, bufs, p_lfr, bufs_tm, lfr_tm)?;
        let s1 = cp.trans(a1, p1)?;
        let a2 = cp.app_eq(snd2, s1)?;
        let p2 = cp.snd_pair(&l, vec, p_fr, lens_tm, fr_pair)?;
        let s2 = cp.trans(a2, p2)?;
        let a3 = cp.app_eq(snd3, s2)?;
        let p3 = cp.snd_pair(&l, vec, nat, fr_tm, rb_tm)?;
        let s3 = cp.trans(a3, p3)?;
        cp.trans(u1, s3)
    };

    let build_abs_unfold_schema = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let vec = ty_vec_nat(a);
        let world = ty_gpu_world(a);
        let vw = a.mk_fvar(0, world);
        let vbid = a.mk_fvar(1, nat);
        let vlen = a.mk_fvar(2, nat);
        let vst = a.mk_fvar(3, vec);
        let vi = a.mk_fvar(40, nat);
        let wl = mk_gpu_world_lens(a, vw);
        let wl_bid = a.mk_app(wl, vbid);
        let eq_len = a.mk_eq_typed(nat, wl_bid, vlen);
        let wb = mk_gpu_world_bufs(a, vw);
        let wb_i = mk_app2(a, wb, vbid, vi);
        let st_i = a.mk_app(vst, vi);
        let eq_el = a.mk_eq_typed(nat, wb_i, st_i);
        let lt = mk_nat_lt(a, vi, vlen);
        let imp = mk_c_imp(a, lt, eq_el);
        let all_el = mk_c_forall(a, 40, nat, imp);
        let rhs = mk_c_and(a, eq_len, all_el);
        let lhs = mk_abs_gpu_buf(a, vw, vbid, vlen, vst);
        a.mk_eq_typed(b, lhs, rhs)
    };

    // ------------------------------------------------------------------------
    // 7. `alloc_upload_establishes_abs_gpu_buf`
    // ------------------------------------------------------------------------
    let alloc_upload_establishes_abs_gpu_buf =
        admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let vec = ty_vec_nat(cp.arena_mut());
            let world = ty_gpu_world(cp.arena_mut());
            let vw = cp.arena_mut().mk_fvar(0, world);
            let vbid = cp.arena_mut().mk_fvar(1, nat);
            let vlen = cp.arena_mut().mk_fvar(2, nat);
            let vst = cp.arena_mut().mk_fvar(3, vec);

            let w1 = mk_gpu_alloc_buf(cp.arena_mut(), vw, vbid, vlen);
            let w2 = mk_gpu_upload_buf(cp.arena_mut(), w1, vbid, vst);

            let alloc_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zb = cp.arena_mut().mk_fvar(1, nat);
                let zl = cp.arena_mut().mk_fvar(2, nat);
                let zk = cp.arena_mut().mk_fvar(30, nat);
                let nz = mk_nat_zero(cp.arena_mut());
                let zvec = mk_lam(cp.arena_mut(), 31, nat, nz);
                let ob = mk_gpu_world_bufs(cp.arena_mut(), zw);
                let ol = mk_gpu_world_lens(cp.arena_mut(), zw);
                let eqk = cp.arena_mut().mk_eq_typed(nat, zk, zb);
                let ob_zk = cp.arena_mut().mk_app(ob, zk);
                let cb = mk_c_cond(cp.arena_mut(), vec, eqk, zvec, ob_zk);
                let nb = mk_lam(cp.arena_mut(), 30, nat, cb);
                let ol_zk = cp.arena_mut().mk_app(ol, zk);
                let cl = mk_c_cond(cp.arena_mut(), nat, eqk, zl, ol_zk);
                let nl = mk_lam(cp.arena_mut(), 30, nat, cl);
                let fr_w = mk_gpu_world_frame(cp.arena_mut(), zw);
                let rb_w = mk_gpu_world_readbacks(cp.arena_mut(), zw);
                let rhs = mk_gpu_world_mk(cp.arena_mut(), nb, nl, fr_w, rb_w);
                let lhs = mk_gpu_alloc_buf(cp.arena_mut(), zw, zb, zl);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };
            let upload_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zb = cp.arena_mut().mk_fvar(1, nat);
                let zd = cp.arena_mut().mk_fvar(2, vec);
                let zk = cp.arena_mut().mk_fvar(30, nat);
                let ob = mk_gpu_world_bufs(cp.arena_mut(), zw);
                let eqk = cp.arena_mut().mk_eq_typed(nat, zk, zb);
                let ob_zk = cp.arena_mut().mk_app(ob, zk);
                let cb = mk_c_cond(cp.arena_mut(), vec, eqk, zd, ob_zk);
                let nb = mk_lam(cp.arena_mut(), 30, nat, cb);
                let ol_w = mk_gpu_world_lens(cp.arena_mut(), zw);
                let fr_w = mk_gpu_world_frame(cp.arena_mut(), zw);
                let rb_w = mk_gpu_world_readbacks(cp.arena_mut(), zw);
                let rhs = mk_gpu_world_mk(cp.arena_mut(), nb, ol_w, fr_w, rb_w);
                let lhs = mk_gpu_upload_buf(cp.arena_mut(), zw, zb, zd);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };

            let u_up = cp.use_lemma(
                gpu_upload_buf_unfold,
                upload_s,
                vec![],
                vec![(0, world, w1), (1, nat, vbid), (2, vec, vst)],
            )?;
            let u_al = cp.use_lemma(
                gpu_alloc_buf_unfold,
                alloc_s,
                vec![],
                vec![(0, world, vw), (1, nat, vbid), (2, nat, vlen)],
            )?;

            // Extract components of w2 and w1
            let (_, _, up_rhs) = cp.arena().dest_eq(u_up.concl)?;
            let (up_b, up_l, up_f, up_r) = {
                let mut a = Vec::new();
                let mut cur = up_rhs;
                while let Ok(&holw_core::hol::TermKind::App(f, x)) = cp.arena().terms.get(cur) {
                    a.push(x);
                    cur = f;
                }
                (a[3], a[2], a[1], a[0])
            };
            let (_, _, al_rhs) = cp.arena().dest_eq(u_al.concl)?;
            let (al_b, al_l, al_f, al_r) = {
                let mut a = Vec::new();
                let mut cur = al_rhs;
                while let Ok(&holw_core::hol::TermKind::App(f, x)) = cp.arena().terms.get(cur) {
                    a.push(x);
                    cur = f;
                }
                (a[3], a[2], a[1], a[0])
            };

            // 1. lens w2 bid = len
            let lens_c = cp.arena_mut().mk_const0(C_GPU_WORLD_LENS);
            let ap_l2 = cp.app_eq(lens_c, u_up)?;
            let pr_l2 = prove_world_proj_lens(cp, up_b, up_l, up_f, up_r)?;
            let l_w2 = cp.trans(ap_l2, pr_l2)?;
            let ap_l1 = cp.app_eq(lens_c, u_al)?;
            let pr_l1 = prove_world_proj_lens(cp, al_b, al_l, al_f, al_r)?;
            let l_w1 = cp.trans(ap_l1, pr_l1)?;
            let l_w2_al = cp.trans(l_w2, l_w1)?;
            let r_bid = cp.refl(vbid)?;
            let l_bid_1 = cp.mk_comb(l_w2_al, r_bid)?;
            let l_beta = cp.beta(al_l, vbid)?;
            let eq_bb = cp.refl(vbid)?;
            let eq_bb_t = cp.eq_to_true(&l, eq_bb);
            let cond_n = cp.arena_mut().mk_const(C_COND, vec![nat]);
            let wl_w = mk_gpu_world_lens(cp.arena_mut(), vw);
            let old_l_bid = cp.arena_mut().mk_app(wl_w, vbid);
            let r_len = cp.refl(vlen)?;
            let r_old_l = cp.refl(old_l_bid)?;
            let c_rw = cp.app_many_eq(cond_n, &[eq_bb_t, r_len, r_old_l])?;
            let ct = cp.cond_true(&l, nat, vlen, old_l_bid)?;
            let len_eq = cp.trans_chain(&[l_bid_1, l_beta, c_rw, ct])?;

            // 2. ∀i. i < len ==> bufs w2 bid i = st i
            let bufs_c = cp.arena_mut().mk_const0(C_GPU_WORLD_BUFS);
            let ap_b2 = cp.app_eq(bufs_c, u_up)?;
            let pr_b2 = prove_world_proj_bufs(cp, up_b, up_l, up_f, up_r)?;
            let b_w2 = cp.trans(ap_b2, pr_b2)?;
            let b_bid_1 = cp.mk_comb(b_w2, r_bid)?;
            let b_beta = cp.beta(up_b, vbid)?;
            let cond_v = cp.arena_mut().mk_const(C_COND, vec![vec]);
            let wb_w1 = mk_gpu_world_bufs(cp.arena_mut(), w1);
            let old_b1_bid = cp.arena_mut().mk_app(wb_w1, vbid);
            let r_st = cp.refl(vst)?;
            let r_old_b1 = cp.refl(old_b1_bid)?;
            let cb_rw = cp.app_many_eq(cond_v, &[eq_bb_t, r_st, r_old_b1])?;
            let ctb = cp.cond_true(&l, vec, vst, old_b1_bid)?;
            let bufs_bid_eq = cp.trans_chain(&[b_bid_1, b_beta, cb_rw, ctb])?;

            let vi = cp.arena_mut().mk_fvar(40, nat);
            let r_vi = cp.refl(vi)?;
            let bufs_bid_i = cp.mk_comb(bufs_bid_eq, r_vi)?;
            let lt = mk_nat_lt(cp.arena_mut(), vi, vlen);
            let imp_i = cp.disch(&l, lt, bufs_bid_i)?;
            let all_i = cp.forall_intro(&l, 40, nat, imp_i)?;

            let abs_s = build_abs_unfold_schema(cp.arena_mut());
            let u_abs = cp.use_lemma(
                abs_gpu_buf_unfold,
                abs_s,
                vec![],
                vec![(0, world, w2), (1, nat, vbid), (2, nat, vlen), (3, vec, vst)],
            )?;
            let conj_abs = cp.conj(&l, len_eq, all_i)?;
            let p_abs = cp.eq_mp_rev(u_abs, conj_abs)?;

            // 3. readbacks w2 = readbacks w
            let rb_c = cp.arena_mut().mk_const0(C_GPU_WORLD_READBACKS);
            let ap_r2 = cp.app_eq(rb_c, u_up)?;
            let pr_r2 = prove_world_proj_readbacks(cp, up_b, up_l, up_f, up_r)?;
            let rb_w2 = cp.trans(ap_r2, pr_r2)?;
            let ap_r1 = cp.app_eq(rb_c, u_al)?;
            let pr_r1 = prove_world_proj_readbacks(cp, al_b, al_l, al_f, al_r)?;
            let rb_w1 = cp.trans(ap_r1, pr_r1)?;
            let rb_eq = cp.trans(rb_w2, rb_w1)?;

            cp.conj(&l, p_abs, rb_eq)
        })?;

    // ------------------------------------------------------------------------
    // 8. `submit_compute_preserves_abs_gpu_buf`
    // ------------------------------------------------------------------------
    let submit_compute_preserves_abs_gpu_buf =
        admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let vec = ty_vec_nat(cp.arena_mut());
            let world = ty_gpu_world(cp.arena_mut());
            let onat = ty_option(cp.arena_mut(), nat);

            let vw = cp.arena_mut().mk_fvar(0, world);
            let vsrc = cp.arena_mut().mk_fvar(1, nat);
            let vdst = cp.arena_mut().mk_fvar(2, nat);
            let vlen = cp.arena_mut().mk_fvar(3, nat);
            let vt = cp.arena_mut().mk_fvar(4, nat);
            let vf = cp.arena_mut().mk_fvar(5, vec);
            let vst = cp.arena_mut().mk_fvar(6, vec);

            let nz = mk_nat_zero(cp.arena_mut());
            let h_pos = mk_nat_lt(cp.arena_mut(), nz, vt);
            let h_abs = mk_abs_gpu_buf(cp.arena_mut(), vw, vsrc, vlen, vst);
            let a_pos = cp.assume(h_pos);
            let a_abs = cp.assume(h_abs);

            let w1 = mk_gpu_submit_map(cp.arena_mut(), vw, vsrc, vdst, vlen, vt, vf);
            let vj = cp.arena_mut().mk_fvar(45, nat);
            let st_vj = cp.arena_mut().mk_app(vst, vj);
            let f_st_vj = cp.arena_mut().mk_app(vf, st_vj);
            let f_st = mk_lam(cp.arena_mut(), 45, nat, f_st_vj);

            let sub_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zsrc = cp.arena_mut().mk_fvar(1, nat);
                let zdst = cp.arena_mut().mk_fvar(2, nat);
                let zlen = cp.arena_mut().mk_fvar(3, nat);
                let zt = cp.arena_mut().mk_fvar(4, nat);
                let zf = cp.arena_mut().mk_fvar(5, vec);
                let zk = cp.arena_mut().mk_fvar(30, nat);
                let zi = cp.arena_mut().mk_fvar(31, nat);
                let zx = cp.arena_mut().mk_fvar(32, nat);
                let ob = mk_gpu_world_bufs(cp.arena_mut(), zw);
                let ol = mk_gpu_world_lens(cp.arena_mut(), zw);
                let sv = cp.arena_mut().mk_app(ob, zsrc);
                let gs = mk_gpu_grid_stride_map(cp.arena_mut(), nat, zlen, zt, sv);
                let mp = mk_gpu_par_map_val(cp.arena_mut(), nat, nat, zlen, zf, gs);
                let mp_i = cp.arena_mut().mk_app(mp, zi);
                let id_l = mk_lam(cp.arena_mut(), 32, nat, zx);
                let oc_m = mk_opt_case(cp.arena_mut(), nat, nat, mp_i, nz, id_l);
                let dv = mk_lam(cp.arena_mut(), 31, nat, oc_m);
                let eqk = cp.arena_mut().mk_eq_typed(nat, zk, zdst);
                let ob_zk = cp.arena_mut().mk_app(ob, zk);
                let cb = mk_c_cond(cp.arena_mut(), vec, eqk, dv, ob_zk);
                let nb = mk_lam(cp.arena_mut(), 30, nat, cb);
                let ol_zk = cp.arena_mut().mk_app(ol, zk);
                let cl = mk_c_cond(cp.arena_mut(), nat, eqk, zlen, ol_zk);
                let nl = mk_lam(cp.arena_mut(), 30, nat, cl);
                let fr_w = mk_gpu_world_frame(cp.arena_mut(), zw);
                let rb_w = mk_gpu_world_readbacks(cp.arena_mut(), zw);
                let rhs = mk_gpu_world_mk(cp.arena_mut(), nb, nl, fr_w, rb_w);
                let lhs = mk_gpu_submit_map(cp.arena_mut(), zw, zsrc, zdst, zlen, zt, zf);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };

            let u_sub = cp.use_lemma(
                gpu_submit_map_unfold,
                sub_s,
                vec![],
                vec![
                    (0, world, vw),
                    (1, nat, vsrc),
                    (2, nat, vdst),
                    (3, nat, vlen),
                    (4, nat, vt),
                    (5, vec, vf),
                ],
            )?;
            let (_, _, sub_rhs) = cp.arena().dest_eq(u_sub.concl)?;
            let (sb, sl, sf, sr) = {
                let mut a = Vec::new();
                let mut cur = sub_rhs;
                while let Ok(&holw_core::hol::TermKind::App(f, x)) = cp.arena().terms.get(cur) {
                    a.push(x);
                    cur = f;
                }
                (a[3], a[2], a[1], a[0])
            };

            // 1. lens w1 dst = len
            let lens_c = cp.arena_mut().mk_const0(C_GPU_WORLD_LENS);
            let ap_l = cp.app_eq(lens_c, u_sub)?;
            let pr_l = prove_world_proj_lens(cp, sb, sl, sf, sr)?;
            let l_w1 = cp.trans(ap_l, pr_l)?;
            let r_dst = cp.refl(vdst)?;
            let l_dst = cp.mk_comb(l_w1, r_dst)?;
            let l_beta = cp.beta(sl, vdst)?;
            let eq_dd_t = cp.eq_to_true(&l, r_dst);
            let wl_w = mk_gpu_world_lens(cp.arena_mut(), vw);
            let old_l_dst = cp.arena_mut().mk_app(wl_w, vdst);
            let cond_n = cp.arena_mut().mk_const(C_COND, vec![nat]);
            let r_len = cp.refl(vlen)?;
            let r_old_l = cp.refl(old_l_dst)?;
            let c_rw = cp.app_many_eq(cond_n, &[eq_dd_t, r_len, r_old_l])?;
            let ct_n = cp.cond_true(&l, nat, vlen, old_l_dst)?;
            let len_eq = cp.trans_chain(&[l_dst, l_beta, c_rw, ct_n])?;

            // 2. ∀i. i < len ==> bufs w1 dst i = (λj. f (st j)) i
            let abs_s = build_abs_unfold_schema(cp.arena_mut());
            let u_abs_in = cp.use_lemma(
                abs_gpu_buf_unfold,
                abs_s,
                vec![],
                vec![(0, world, vw), (1, nat, vsrc), (2, nat, vlen), (3, vec, vst)],
            )?;
            let abs_conj = cp.eq_mp(u_abs_in, a_abs)?;
            let all_src = cp.conj_r(&l, abs_conj)?;

            let bufs_c = cp.arena_mut().mk_const0(C_GPU_WORLD_BUFS);
            let ap_b = cp.app_eq(bufs_c, u_sub)?;
            let pr_b = prove_world_proj_bufs(cp, sb, sl, sf, sr)?;
            let b_w1 = cp.trans(ap_b, pr_b)?;
            let b_dst_1 = cp.mk_comb(b_w1, r_dst)?;
            let b_beta = cp.beta(sb, vdst)?;
            let (_, _, b_beta_rhs) = cp.arena().dest_eq(b_beta.concl)?;
            // b_beta_rhs = COND (dst = dst) dst_vec (bufs w dst)
            let (dst_vec, old_b_dst) = match cp.arena().terms.get(b_beta_rhs) {
                Ok(&holw_core::hol::TermKind::App(p1, else_b)) => match cp.arena().terms.get(p1) {
                    Ok(&holw_core::hol::TermKind::App(_, then_b)) => (then_b, else_b),
                    _ => return Err(CombError::Rule("expected cond then_b app")),
                },
                _ => return Err(CombError::Rule("expected cond else_b app")),
            };
            let cond_v = cp.arena_mut().mk_const(C_COND, vec![vec]);
            let r_dv = cp.refl(dst_vec)?;
            let r_ob = cp.refl(old_b_dst)?;
            let cb_rw = cp.app_many_eq(cond_v, &[eq_dd_t, r_dv, r_ob])?;
            let ctb = cp.cond_true(&l, vec, dst_vec, old_b_dst)?;
            let b_dst_vec = cp.trans_chain(&[b_dst_1, b_beta, cb_rw, ctb])?;

            let vi = cp.arena_mut().mk_fvar(40, nat);
            let h_ilt = mk_nat_lt(cp.arena_mut(), vi, vlen);
            let a_ilt = cp.assume(h_ilt);
            let r_vi = cp.refl(vi)?;
            let b_dst_i = cp.mk_comb(b_dst_vec, r_vi)?;
            let dv_beta = cp.beta(dst_vec, vi)?;

            // Use `gpu_grid_stride_map_fuse` + `gpu_grid_stride_map_equiv` + `par_map_unfold`!
            let wb_w = mk_gpu_world_bufs(cp.arena_mut(), vw);
            let src_vec = cp.arena_mut().mk_app(wb_w, vsrc);
            let gs_fuse_s = {
                let za = cp.arena_mut().ty_var(0);
                let zb = cp.arena_mut().ty_var(1);
                let zob = ty_option(cp.arena_mut(), zb);
                let zbufb = cp.arena_mut().ty_fun(nat, zob);
                let zg_ty = cp.arena_mut().ty_fun(nat, za);
                let zf_ty = cp.arena_mut().ty_fun(za, zb);
                let zn = cp.arena_mut().mk_fvar(0, nat);
                let zt = cp.arena_mut().mk_fvar(1, nat);
                let zg = cp.arena_mut().mk_fvar(2, zg_ty);
                let zf = cp.arena_mut().mk_fvar(3, zf_ty);
                let zk = cp.arena_mut().mk_fvar(20, nat);
                let zgk = cp.arena_mut().mk_app(zg, zk);
                let zfgk = cp.arena_mut().mk_app(zf, zgk);
                let zfg = mk_lam(cp.arena_mut(), 20, nat, zfgk);
                let zgs = mk_gpu_grid_stride_map(cp.arena_mut(), za, zn, zt, zg);
                let zl = mk_gpu_par_map_val(cp.arena_mut(), za, zb, zn, zf, zgs);
                let zr = mk_gpu_grid_stride_map(cp.arena_mut(), zb, zn, zt, zfg);
                let hp = mk_nat_lt(cp.arena_mut(), nz, zt);
                let eq = cp.arena_mut().mk_eq_typed(zbufb, zl, zr);
                mk_c_imp(cp.arena_mut(), hp, eq)
            };
            let gs_fused_imp = cp.use_lemma(
                gpu_grid_stride_map_fuse,
                gs_fuse_s,
                vec![(0, nat), (1, nat)],
                vec![(0, nat, vlen), (1, nat, vt), (2, vec, src_vec), (3, vec, vf)],
            )?;
            let gs_fused = cp.mp(&l, gs_fused_imp, a_pos)?;
            let vk20 = cp.arena_mut().mk_fvar(20, nat);
            let src_k20 = cp.arena_mut().mk_app(src_vec, vk20);
            let f_src_k20 = cp.arena_mut().mk_app(vf, src_k20);
            let f_src_lam = mk_lam(cp.arena_mut(), 20, nat, f_src_k20);

            let gs_eq_s = {
                let z0 = cp.arena_mut().ty_var(0);
                let zo = ty_option(cp.arena_mut(), z0);
                let zbuf = cp.arena_mut().ty_fun(nat, zo);
                let zf_ty = cp.arena_mut().ty_fun(nat, z0);
                let zn = cp.arena_mut().mk_fvar(0, nat);
                let zt = cp.arena_mut().mk_fvar(1, nat);
                let zf = cp.arena_mut().mk_fvar(2, zf_ty);
                let hp = mk_nat_lt(cp.arena_mut(), nz, zt);
                let gl = mk_gpu_grid_stride_map(cp.arena_mut(), z0, zn, zt, zf);
                let pl = mk_par_map(cp.arena_mut(), z0, zn, zf);
                let eq = cp.arena_mut().mk_eq_typed(zbuf, gl, pl);
                mk_c_imp(cp.arena_mut(), hp, eq)
            };
            let gs_to_pm_imp = cp.use_lemma(
                detpar.gpu_grid_stride_map_equiv,
                gs_eq_s,
                vec![(0, nat)],
                vec![(0, nat, vlen), (1, nat, vt), (2, vec, f_src_lam)],
            )?;
            let gs_to_pm = cp.mp(&l, gs_to_pm_imp, a_pos)?;
            let opt_fn_eq = cp.trans(gs_fused, gs_to_pm)?;
            let opt_i_eq = cp.mk_comb(opt_fn_eq, r_vi)?;

            let pm_s = build_par_map_unfold_schema(cp.arena_mut());
            let u_pm = cp.use_lemma(
                detpar.par_map_unfold,
                pm_s,
                vec![(0, nat)],
                vec![(0, nat, vlen), (1, vec, f_src_lam), (2, nat, vi)],
            )?;
            let ilt_t = cp.eq_to_true(&l, a_ilt);
            let f_src_i = cp.arena_mut().mk_app(f_src_lam, vi);
            let s_f_src_i = mk_some(cp.arena_mut(), nat, f_src_i);
            let none_n = mk_none(cp.arena_mut(), nat);
            let cond_o = cp.arena_mut().mk_const(C_COND, vec![onat]);
            let r_sf = cp.refl(s_f_src_i)?;
            let r_nn = cp.refl(none_n)?;
            let c_pm = cp.app_many_eq(cond_o, &[ilt_t, r_sf, r_nn])?;
            let ct_o = cp.cond_true(&l, onat, s_f_src_i, none_n)?;
            let opt_some = cp.trans_chain(&[opt_i_eq, u_pm, c_pm, ct_o])?;

            let vx32 = cp.arena_mut().mk_fvar(32, nat);
            let id_fn = mk_lam(cp.arena_mut(), 32, nat, vx32);
            let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![nat, nat]);
            let r_nz = cp.refl(nz)?;
            let r_id = cp.refl(id_fn)?;
            let oc_rw = cp.app_many_eq(oc_c, &[opt_some, r_nz, r_id])?;
            let ocs = use_opt_case_some(cp, na.opt_case_some, nat, nat, f_src_i, nz, id_fn)?;
            let b_id = cp.beta(id_fn, f_src_i)?;
            let b_fsrc = cp.beta(f_src_lam, vi)?;

            // From `all_src` (`∀i. i < len ==> bufs w src i = st i`), get `bufs w src i = st i`
            let src_imp_i = cp.forall_elim(&l, all_src, vi)?;
            let src_eq_st = cp.mp(&l, src_imp_i, a_ilt)?;
            let f_rw = cp.app_eq(vf, src_eq_st)?;
            let bt_fst = cp.beta(f_st, vi)?;
            let b_fst = cp.sym(bt_fst)?;
            let el_eq = cp.trans_chain(&[b_dst_i, dv_beta, oc_rw, ocs, b_id, b_fsrc, f_rw, b_fst])?;
            let imp_el = cp.disch(&l, h_ilt, el_eq)?;
            let all_el = cp.forall_intro(&l, 40, nat, imp_el)?;

            let u_abs_out = cp.use_lemma(
                abs_gpu_buf_unfold,
                abs_s,
                vec![],
                vec![(0, world, w1), (1, nat, vdst), (2, nat, vlen), (3, vec, f_st)],
            )?;
            let cj_out = cp.conj(&l, len_eq, all_el)?;
            let p_abs_out = cp.eq_mp_rev(u_abs_out, cj_out)?;

            // 3. readbacks w1 = readbacks w
            let rb_c = cp.arena_mut().mk_const0(C_GPU_WORLD_READBACKS);
            let ap_rb = cp.app_eq(rb_c, u_sub)?;
            let pr_rb = prove_world_proj_readbacks(cp, sb, sl, sf, sr)?;
            let rb_eq = cp.trans(ap_rb, pr_rb)?;

            let res = cp.conj(&l, p_abs_out, rb_eq)?;
            cp.disch_many(&l, &[h_pos, h_abs], res)
        })?;

    // ------------------------------------------------------------------------
    // 9. `submit_compute_fused_equiv`:
    //    2-pass SubmitComputeBatch (g then f) establishes the exact same `abs_gpu_buf`
    //    as 1-pass fused `SubmitComputeBatch (λx. f (g x))`!
    // ------------------------------------------------------------------------
    let submit_compute_fused_equiv =
        admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let vec = ty_vec_nat(cp.arena_mut());
            let world = ty_gpu_world(cp.arena_mut());
            let vw = cp.arena_mut().mk_fvar(0, world);
            let vsrc = cp.arena_mut().mk_fvar(1, nat);
            let vmid = cp.arena_mut().mk_fvar(2, nat);
            let vdst = cp.arena_mut().mk_fvar(3, nat);
            let vlen = cp.arena_mut().mk_fvar(4, nat);
            let vt = cp.arena_mut().mk_fvar(5, nat);
            let vg = cp.arena_mut().mk_fvar(6, vec);
            let vf = cp.arena_mut().mk_fvar(7, vec);
            let vst = cp.arena_mut().mk_fvar(8, vec);
            let nz = mk_nat_zero(cp.arena_mut());

            let h_pos = mk_nat_lt(cp.arena_mut(), nz, vt);
            let h_abs = mk_abs_gpu_buf(cp.arena_mut(), vw, vsrc, vlen, vst);
            let a_pos = cp.assume(h_pos);
            let a_abs = cp.assume(h_abs);

            let sub_pres_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zsrc = cp.arena_mut().mk_fvar(1, nat);
                let zdst = cp.arena_mut().mk_fvar(2, nat);
                let zlen = cp.arena_mut().mk_fvar(3, nat);
                let zt = cp.arena_mut().mk_fvar(4, nat);
                let zf = cp.arena_mut().mk_fvar(5, vec);
                let zst = cp.arena_mut().mk_fvar(6, vec);
                let zj = cp.arena_mut().mk_fvar(45, nat);
                let zst_j = cp.arena_mut().mk_app(zst, zj);
                let zf_st_j = cp.arena_mut().mk_app(zf, zst_j);
                let zfst = mk_lam(cp.arena_mut(), 45, nat, zf_st_j);
                let zw1 = mk_gpu_submit_map(cp.arena_mut(), zw, zsrc, zdst, zlen, zt, zf);
                let p1 = mk_abs_gpu_buf(cp.arena_mut(), zw1, zdst, zlen, zfst);
                let rb1 = mk_gpu_world_readbacks(cp.arena_mut(), zw1);
                let rb0 = mk_gpu_world_readbacks(cp.arena_mut(), zw);
                let p2 = cp.arena_mut().mk_eq_typed(nat, rb1, rb0);
                let hp = mk_nat_lt(cp.arena_mut(), nz, zt);
                let ha = mk_abs_gpu_buf(cp.arena_mut(), zw, zsrc, zlen, zst);
                let cj = mk_c_and(cp.arena_mut(), p1, p2);
                let i1 = mk_c_imp(cp.arena_mut(), ha, cj);
                mk_c_imp(cp.arena_mut(), hp, i1)
            };

            let w_mid = mk_gpu_submit_map(cp.arena_mut(), vw, vsrc, vmid, vlen, vt, vg);
            let vj = cp.arena_mut().mk_fvar(45, nat);
            let st_j = cp.arena_mut().mk_app(vst, vj);
            let g_st_j = cp.arena_mut().mk_app(vg, st_j);
            let g_st = mk_lam(cp.arena_mut(), 45, nat, g_st_j);
            let vx46 = cp.arena_mut().mk_fvar(46, nat);
            let g_x46 = cp.arena_mut().mk_app(vg, vx46);
            let fg_x46 = cp.arena_mut().mk_app(vf, g_x46);
            let fg_fn = mk_lam(cp.arena_mut(), 46, nat, fg_x46);

            // Step 1 (g): w_mid has abs_gpu_buf(..., g_st)
            let p_mid_imp = cp.use_lemma(
                submit_compute_preserves_abs_gpu_buf,
                sub_pres_s,
                vec![],
                vec![
                    (0, world, vw),
                    (1, nat, vsrc),
                    (2, nat, vmid),
                    (3, nat, vlen),
                    (4, nat, vt),
                    (5, vec, vg),
                    (6, vec, vst),
                ],
            )?;
            let p_mid_pair = cp.mp_many(&l, p_mid_imp, &[a_pos, a_abs])?;
            let p_mid = cp.conj_l(&l, p_mid_pair)?;

            // Step 2 (f): w_2pass has abs_gpu_buf(..., λj. f (g_st j))
            let p_2pass_imp = cp.use_lemma(
                submit_compute_preserves_abs_gpu_buf,
                sub_pres_s,
                vec![],
                vec![
                    (0, world, w_mid),
                    (1, nat, vmid),
                    (2, nat, vdst),
                    (3, nat, vlen),
                    (4, nat, vt),
                    (5, vec, vf),
                    (6, vec, g_st),
                ],
            )?;
            let p_2pass_pair = cp.mp_many(&l, p_2pass_imp, &[a_pos, p_mid])?;
            let p_2pass = cp.conj_l(&l, p_2pass_pair)?;

            // Fused 1-pass (λx. f (g x)): w_fused has abs_gpu_buf(..., λj. fg_fn (st j))
            let p_fused_imp = cp.use_lemma(
                submit_compute_preserves_abs_gpu_buf,
                sub_pres_s,
                vec![],
                vec![
                    (0, world, vw),
                    (1, nat, vsrc),
                    (2, nat, vdst),
                    (3, nat, vlen),
                    (4, nat, vt),
                    (5, vec, fg_fn),
                    (6, vec, vst),
                ],
            )?;
            let p_fused_pair = cp.mp_many(&l, p_fused_imp, &[a_pos, a_abs])?;
            let p_fused = cp.conj_l(&l, p_fused_pair)?;

            // Beta-normalize both state vectors to `λj. f (g (st j))` so both share the IDENTICAL target vector!
            let f_g_st_j = cp.arena_mut().mk_app(vf, g_st_j);
            let target_st = mk_lam(cp.arena_mut(), 45, nat, f_g_st_j);
            let _ = target_st;

            let bt_g = cp.beta(g_st, vj)?;
            let b1 = cp.app_eq(vf, bt_g)?;
            let eq_v1 = cp.abs(45, nat, b1)?;
            let b2 = cp.beta(fg_fn, st_j)?;
            let eq_v2 = cp.abs(45, nat, b2)?;

            let w_2pass = mk_gpu_submit_map(cp.arena_mut(), w_mid, vmid, vdst, vlen, vt, vf);
            let w_fused = mk_gpu_submit_map(cp.arena_mut(), vw, vsrc, vdst, vlen, vt, fg_fn);
            let abs_c = cp.arena_mut().mk_const0(C_ABS_GPU_BUF);
            let abs_2pass_c = mk_app_many(cp.arena_mut(), abs_c, &[w_2pass, vdst, vlen]);
            let abs_fused_c = mk_app_many(cp.arena_mut(), abs_c, &[w_fused, vdst, vlen]);
            let ap_v1 = cp.app_eq(abs_2pass_c, eq_v1)?;
            let p_2pass_norm = cp.eq_mp(ap_v1, p_2pass)?;
            let ap_v2 = cp.app_eq(abs_fused_c, eq_v2)?;
            let p_fused_norm = cp.eq_mp(ap_v2, p_fused)?;

            let both = cp.conj(&l, p_2pass_norm, p_fused_norm)?;
            cp.disch_many(&l, &[h_pos, h_abs], both)
        })?;

    // ------------------------------------------------------------------------
    // 10. `present_texture_projects_zero_readback`:
    //     `abs_gpu_buf w bid len st ==> (∀i. i < len ==> frame (PresentTexture w bid) i = st i)
    //                                   ∧ (readbacks (PresentTexture w bid) = readbacks w)`
    // ------------------------------------------------------------------------
    let present_texture_projects_zero_readback =
        admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let vec = ty_vec_nat(cp.arena_mut());
            let world = ty_gpu_world(cp.arena_mut());
            let vw = cp.arena_mut().mk_fvar(0, world);
            let vbid = cp.arena_mut().mk_fvar(1, nat);
            let vlen = cp.arena_mut().mk_fvar(2, nat);
            let vst = cp.arena_mut().mk_fvar(3, vec);

            let h_abs = mk_abs_gpu_buf(cp.arena_mut(), vw, vbid, vlen, vst);
            let a_abs = cp.assume(h_abs);
            let abs_s = build_abs_unfold_schema(cp.arena_mut());
            let u_abs = cp.use_lemma(
                abs_gpu_buf_unfold,
                abs_s,
                vec![],
                vec![(0, world, vw), (1, nat, vbid), (2, nat, vlen), (3, vec, vst)],
            )?;
            let abs_cj = cp.eq_mp(u_abs, a_abs)?;
            let all_buf = cp.conj_r(&l, abs_cj)?;

            let pres_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zb = cp.arena_mut().mk_fvar(1, nat);
                let b_w = mk_gpu_world_bufs(cp.arena_mut(), zw);
                let l_w = mk_gpu_world_lens(cp.arena_mut(), zw);
                let f_w = cp.arena_mut().mk_app(b_w, zb);
                let r_w = mk_gpu_world_readbacks(cp.arena_mut(), zw);
                let rhs = mk_gpu_world_mk(cp.arena_mut(), b_w, l_w, f_w, r_w);
                let lhs = mk_gpu_present_tex(cp.arena_mut(), zw, zb);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };
            let u_pr = cp.use_lemma(
                gpu_present_tex_unfold,
                pres_s,
                vec![],
                vec![(0, world, vw), (1, nat, vbid)],
            )?;
            let (_, _, pr_rhs) = cp.arena().dest_eq(u_pr.concl)?;
            let (pb, pl, pf, pr) = {
                let mut a = Vec::new();
                let mut cur = pr_rhs;
                while let Ok(&holw_core::hol::TermKind::App(f, x)) = cp.arena().terms.get(cur) {
                    a.push(x);
                    cur = f;
                }
                (a[3], a[2], a[1], a[0])
            };

            let fr_c = cp.arena_mut().mk_const0(C_GPU_WORLD_FRAME);
            let ap_fr = cp.app_eq(fr_c, u_pr)?;
            let pr_fr = prove_world_proj_frame(cp, pb, pl, pf, pr)?;
            let fr_eq = cp.trans(ap_fr, pr_fr)?;
            let vi = cp.arena_mut().mk_fvar(40, nat);
            let h_ilt = mk_nat_lt(cp.arena_mut(), vi, vlen);
            let a_ilt = cp.assume(h_ilt);
            let r_vi = cp.refl(vi)?;
            let fr_i = cp.mk_comb(fr_eq, r_vi)?;
            let buf_imp = cp.forall_elim(&l, all_buf, vi)?;
            let buf_i_eq = cp.mp(&l, buf_imp, a_ilt)?;
            let frame_i_st = cp.trans(fr_i, buf_i_eq)?;
            let d_fr = cp.disch(&l, h_ilt, frame_i_st)?;
            let all_frame = cp.forall_intro(&l, 40, nat, d_fr)?;

            let rb_c = cp.arena_mut().mk_const0(C_GPU_WORLD_READBACKS);
            let ap_rb = cp.app_eq(rb_c, u_pr)?;
            let pr_rb = prove_world_proj_readbacks(cp, pb, pl, pf, pr)?;
            let rb_eq = cp.trans(ap_rb, pr_rb)?;

            let cj = cp.conj(&l, all_frame, rb_eq)?;
            cp.disch(&l, h_abs, cj)
        })?;

    // ------------------------------------------------------------------------
    // 11. `readback_buf_exact_slice`:
    //     `abs_gpu_buf w bid len st ==> (off + i < len) ==> ReadbackBuf w bid off i = st (off + i)`
    // ------------------------------------------------------------------------
    let readback_buf_exact_slice =
        admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let vec = ty_vec_nat(cp.arena_mut());
            let world = ty_gpu_world(cp.arena_mut());
            let vw = cp.arena_mut().mk_fvar(0, world);
            let vbid = cp.arena_mut().mk_fvar(1, nat);
            let vlen = cp.arena_mut().mk_fvar(2, nat);
            let vst = cp.arena_mut().mk_fvar(3, vec);
            let voff = cp.arena_mut().mk_fvar(4, nat);
            let vi = cp.arena_mut().mk_fvar(5, nat);
            let idx = mk_nat_add(cp.arena_mut(), voff, vi);

            let h_abs = mk_abs_gpu_buf(cp.arena_mut(), vw, vbid, vlen, vst);
            let h_inb = mk_nat_lt(cp.arena_mut(), idx, vlen);
            let a_abs = cp.assume(h_abs);
            let a_inb = cp.assume(h_inb);

            let abs_s = build_abs_unfold_schema(cp.arena_mut());
            let u_abs = cp.use_lemma(
                abs_gpu_buf_unfold,
                abs_s,
                vec![],
                vec![(0, world, vw), (1, nat, vbid), (2, nat, vlen), (3, vec, vst)],
            )?;
            let abs_cj = cp.eq_mp(u_abs, a_abs)?;
            let all_buf = cp.conj_r(&l, abs_cj)?;
            let buf_imp = cp.forall_elim(&l, all_buf, idx)?;
            let buf_idx_eq = cp.mp(&l, buf_imp, a_inb)?;

            let rb_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zb = cp.arena_mut().mk_fvar(1, nat);
                let zo = cp.arena_mut().mk_fvar(2, nat);
                let zi = cp.arena_mut().mk_fvar(3, nat);
                let wb_w = mk_gpu_world_bufs(cp.arena_mut(), zw);
                let zidx = mk_nat_add(cp.arena_mut(), zo, zi);
                let rhs = mk_app2(cp.arena_mut(), wb_w, zb, zidx);
                let lhs = mk_gpu_readback_slice(cp.arena_mut(), zw, zb, zo, zi);
                cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
            };
            let u_rb = cp.use_lemma(
                gpu_readback_slice_unfold,
                rb_s,
                vec![],
                vec![(0, world, vw), (1, nat, vbid), (2, nat, voff), (3, nat, vi)],
            )?;
            let eq = cp.trans(u_rb, buf_idx_eq)?;
            cp.disch_many(&l, &[h_abs, h_inb], eq)
        })?;

    // ------------------------------------------------------------------------
    // 12. `gpu_ticks_zero_readbacks`:
    //     `∀ k. C_GPU_WORLD_READBACKS (C_GPU_TICK_N k w bid len t f) = C_GPU_WORLD_READBACKS w`
    // ------------------------------------------------------------------------
    let gpu_ticks_zero_readbacks =
        admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let vec = ty_vec_nat(cp.arena_mut());
            let world = ty_gpu_world(cp.arena_mut());
            let vk = cp.arena_mut().mk_fvar(0, nat);
            let vw = cp.arena_mut().mk_fvar(1, world);
            let vbid = cp.arena_mut().mk_fvar(2, nat);
            let vlen = cp.arena_mut().mk_fvar(3, nat);
            let vt = cp.arena_mut().mk_fvar(4, nat);
            let vf = cp.arena_mut().mk_fvar(5, vec);
            let nz = mk_nat_zero(cp.arena_mut());

            let tn_s = {
                let zk = cp.arena_mut().mk_fvar(0, nat);
                let zw = cp.arena_mut().mk_fvar(1, world);
                let zb = cp.arena_mut().mk_fvar(2, nat);
                let zl = cp.arena_mut().mk_fvar(3, nat);
                let zt = cp.arena_mut().mk_fvar(4, nat);
                let zf = cp.arena_mut().mk_fvar(5, vec);
                let zacc = cp.arena_mut().mk_fvar(41, world);
                let sbody = mk_gpu_tick_step(cp.arena_mut(), zacc, zb, zl, zt, zf);
                let sfn = mk_lam_many(cp.arena_mut(), &[(40, nat), (41, world)], sbody);
                let rhs = mk_nat_rec(cp.arena_mut(), world, zw, sfn, zk);
                let lhs = mk_gpu_tick_n(cp.arena_mut(), zk, zw, zb, zl, zt, zf);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };
            let ts_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zb = cp.arena_mut().mk_fvar(1, nat);
                let zl = cp.arena_mut().mk_fvar(2, nat);
                let zt = cp.arena_mut().mk_fvar(3, nat);
                let zf = cp.arena_mut().mk_fvar(4, vec);
                let w1 = mk_gpu_submit_map(cp.arena_mut(), zw, zb, zb, zl, zt, zf);
                let rhs = mk_gpu_present_tex(cp.arena_mut(), w1, zb);
                let lhs = mk_gpu_tick_step(cp.arena_mut(), zw, zb, zl, zt, zf);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };
            let pres_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zb = cp.arena_mut().mk_fvar(1, nat);
                let b_w = mk_gpu_world_bufs(cp.arena_mut(), zw);
                let l_w = mk_gpu_world_lens(cp.arena_mut(), zw);
                let f_w = cp.arena_mut().mk_app(b_w, zb);
                let r_w = mk_gpu_world_readbacks(cp.arena_mut(), zw);
                let rhs = mk_gpu_world_mk(cp.arena_mut(), b_w, l_w, f_w, r_w);
                let lhs = mk_gpu_present_tex(cp.arena_mut(), zw, zb);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };
            let sub_s = {
                let zw = cp.arena_mut().mk_fvar(0, world);
                let zsrc = cp.arena_mut().mk_fvar(1, nat);
                let zdst = cp.arena_mut().mk_fvar(2, nat);
                let zlen = cp.arena_mut().mk_fvar(3, nat);
                let zt = cp.arena_mut().mk_fvar(4, nat);
                let zf = cp.arena_mut().mk_fvar(5, vec);
                let zk2 = cp.arena_mut().mk_fvar(30, nat);
                let zi = cp.arena_mut().mk_fvar(31, nat);
                let zx = cp.arena_mut().mk_fvar(32, nat);
                let ob = mk_gpu_world_bufs(cp.arena_mut(), zw);
                let ol = mk_gpu_world_lens(cp.arena_mut(), zw);
                let sv = cp.arena_mut().mk_app(ob, zsrc);
                let gs = mk_gpu_grid_stride_map(cp.arena_mut(), nat, zlen, zt, sv);
                let mp = mk_gpu_par_map_val(cp.arena_mut(), nat, nat, zlen, zf, gs);
                let mp_i = cp.arena_mut().mk_app(mp, zi);
                let id_l = mk_lam(cp.arena_mut(), 32, nat, zx);
                let oc_m = mk_opt_case(cp.arena_mut(), nat, nat, mp_i, nz, id_l);
                let dv = mk_lam(cp.arena_mut(), 31, nat, oc_m);
                let eqk = cp.arena_mut().mk_eq_typed(nat, zk2, zdst);
                let ob_zk = cp.arena_mut().mk_app(ob, zk2);
                let cb = mk_c_cond(cp.arena_mut(), vec, eqk, dv, ob_zk);
                let nb = mk_lam(cp.arena_mut(), 30, nat, cb);
                let ol_zk = cp.arena_mut().mk_app(ol, zk2);
                let cl = mk_c_cond(cp.arena_mut(), nat, eqk, zlen, ol_zk);
                let nl = mk_lam(cp.arena_mut(), 30, nat, cl);
                let fr_w = mk_gpu_world_frame(cp.arena_mut(), zw);
                let rb_w = mk_gpu_world_readbacks(cp.arena_mut(), zw);
                let rhs = mk_gpu_world_mk(cp.arena_mut(), nb, nl, fr_w, rb_w);
                let lhs = mk_gpu_submit_map(cp.arena_mut(), zw, zsrc, zdst, zlen, zt, zf);
                cp.arena_mut().mk_eq_typed(world, lhs, rhs)
            };

            let vacc41 = cp.arena_mut().mk_fvar(41, world);
            let step_body = mk_gpu_tick_step(cp.arena_mut(), vacc41, vbid, vlen, vt, vf);
            let step_fn = mk_lam_many(cp.arena_mut(), &[(40, nat), (41, world)], step_body);
            let rb_c = cp.arena_mut().mk_const0(C_GPU_WORLD_READBACKS);
            let rb_w = mk_gpu_world_readbacks(cp.arena_mut(), vw);

            // Predicate P(m) := readbacks (TickN m w bid len t f) = readbacks w
            let vm = cp.arena_mut().mk_fvar(50, nat);
            let tick_vm = mk_gpu_tick_n(cp.arena_mut(), vm, vw, vbid, vlen, vt, vf);
            let rb_tick_vm = mk_gpu_world_readbacks(cp.arena_mut(), tick_vm);
            let pred_body = cp.arena_mut().mk_eq_typed(nat, rb_tick_vm, rb_w);
            let pred = mk_lam(cp.arena_mut(), 50, nat, pred_body);

            // Base case: m = 0
            let base = {
                let u0 = cp.use_lemma(
                    gpu_tick_n_unfold,
                    tn_s,
                    vec![],
                    vec![
                        (0, nat, nz),
                        (1, world, vw),
                        (2, nat, vbid),
                        (3, nat, vlen),
                        (4, nat, vt),
                        (5, vec, vf),
                    ],
                )?;
                let r0 = cp.nat_rec_zero(&na, world, vw, step_fn)?;
                let w0_eq = cp.trans(u0, r0)?;
                cp.app_eq(rb_c, w0_eq)?
            };

            // Step case: ∀m. P m ==> P (SUC m)
            let _ = pred_body;
            let step_case = {
                let p_m_app = cp.arena_mut().mk_app(pred, vm);
                let a_ih_app = cp.assume(p_m_app);
                let bt_m = cp.beta(pred, vm)?;
                let a_ih = cp.eq_mp(bt_m, a_ih_app)?;
                let sm = mk_nat_suc(cp.arena_mut(), vm);
                let us = cp.use_lemma(
                    gpu_tick_n_unfold,
                    tn_s,
                    vec![],
                    vec![
                        (0, nat, sm),
                        (1, world, vw),
                        (2, nat, vbid),
                        (3, nat, vlen),
                        (4, nat, vt),
                        (5, vec, vf),
                    ],
                )?;
                let rs = cp.nat_rec_suc(&na, world, vw, step_fn, vm)?;
                let rec_m = mk_nat_rec(cp.arena_mut(), world, vw, step_fn, vm);
                let bt = cp.beta_reduce_n(step_fn, &[vm, rec_m])?;
                let um = cp.use_lemma(
                    gpu_tick_n_unfold,
                    tn_s,
                    vec![],
                    vec![
                        (0, nat, vm),
                        (1, world, vw),
                        (2, nat, vbid),
                        (3, nat, vlen),
                        (4, nat, vt),
                        (5, vec, vf),
                    ],
                )?;
                let tick_m = mk_gpu_tick_n(cp.arena_mut(), vm, vw, vbid, vlen, vt, vf);
                let ts_un = cp.use_lemma(
                    gpu_tick_step_unfold,
                    ts_s,
                    vec![],
                    vec![
                        (0, world, rec_m),
                        (1, nat, vbid),
                        (2, nat, vlen),
                        (3, nat, vt),
                        (4, vec, vf),
                    ],
                )?;
                let w_sub = mk_gpu_submit_map(cp.arena_mut(), rec_m, vbid, vbid, vlen, vt, vf);
                let u_pr = cp.use_lemma(
                    gpu_present_tex_unfold,
                    pres_s,
                    vec![],
                    vec![(0, world, w_sub), (1, nat, vbid)],
                )?;
                let (_, _, pr_rhs) = cp.arena().dest_eq(u_pr.concl)?;
                let (pb, pl, pf, pr) = {
                    let mut a = Vec::new();
                    let mut cur = pr_rhs;
                    while let Ok(&holw_core::hol::TermKind::App(f, x)) = cp.arena().terms.get(cur) {
                        a.push(x);
                        cur = f;
                    }
                    (a[3], a[2], a[1], a[0])
                };
                let u_sub = cp.use_lemma(
                    gpu_submit_map_unfold,
                    sub_s,
                    vec![],
                    vec![
                        (0, world, rec_m),
                        (1, nat, vbid),
                        (2, nat, vbid),
                        (3, nat, vlen),
                        (4, nat, vt),
                        (5, vec, vf),
                    ],
                )?;
                let (_, _, sub_rhs) = cp.arena().dest_eq(u_sub.concl)?;
                let (sb, sl, sf, sr) = {
                    let mut a = Vec::new();
                    let mut cur = sub_rhs;
                    while let Ok(&holw_core::hol::TermKind::App(f, x)) = cp.arena().terms.get(cur) {
                        a.push(x);
                        cur = f;
                    }
                    (a[3], a[2], a[1], a[0])
                };

                let w_sm = cp.trans_chain(&[us, rs, bt, ts_un, u_pr])?;
                let ap_r1 = cp.app_eq(rb_c, w_sm)?;
                let pr_r1 = prove_world_proj_readbacks(cp, pb, pl, pf, pr)?;
                let rb1 = cp.trans(ap_r1, pr_r1)?;
                let ap_r2 = cp.app_eq(rb_c, u_sub)?;
                let pr_r2 = prove_world_proj_readbacks(cp, sb, sl, sf, sr)?;
                let rb2 = cp.trans(ap_r2, pr_r2)?;
                let um_s = cp.sym(um)?;
                let rb3 = cp.app_eq(rb_c, um_s)?;
                let _ = tick_m;
                let res_sm = cp.trans_chain(&[rb1, rb2, rb3, a_ih])?;
                let bt_sm = cp.beta(pred, sm)?;
                let res_sm_app = cp.eq_mp_rev(bt_sm, res_sm)?;
                let imp_m = cp.disch(&l, p_m_app, res_sm_app)?;
                cp.forall_intro(&l, 50, nat, imp_m)?
            };

            let all_k = cp.nat_ind(&na.nl, pred, base, step_case)?;
            cp.forall_elim(&l, all_k, vk)
        })?;

    // ------------------------------------------------------------------------
    // 13. `webgpu_non_vacuity_disproof` (0x07 disproof live in SeedCore!):
    //     `⊢ ¬(C_GPU_PAR_MAP_VAL (SUC 0) (λx. SUC x) (C_PAR_MAP (SUC 0) (λi. 0)) 0 = SOME 0)`
    // ------------------------------------------------------------------------
    let webgpu_non_vacuity_disproof =
        admit_factored_thm(core, register_webgpu_theorem_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let onat = ty_option(cp.arena_mut(), nat);
            let vec = ty_vec_nat(cp.arena_mut());
            let nz = mk_nat_zero(cp.arena_mut());
            let n1 = mk_nat_suc(cp.arena_mut(), nz);
            let vx = cp.arena_mut().mk_fvar(20, nat);
            let suc_vx = mk_nat_suc(cp.arena_mut(), vx);
            let suc_fn = mk_lam(cp.arena_mut(), 20, nat, suc_vx);
            let z_fn = mk_lam(cp.arena_mut(), 20, nat, nz);

            let pm_z = mk_par_map(cp.arena_mut(), nat, n1, z_fn);
            let lhs_fn = mk_gpu_par_map_val(cp.arena_mut(), nat, nat, n1, suc_fn, pm_z);
            let lhs = cp.arena_mut().mk_app(lhs_fn, nz);
            let some_z = mk_some(cp.arena_mut(), nat, nz);
            let hyp = cp.arena_mut().mk_eq_typed(onat, lhs, some_z);
            let a_h = cp.assume(hyp);

            // Rewrite lhs via `par_map_fuse_detpar` + `par_map_unfold` -> `SOME (SUC 0)`
            let dp_s = {
                let za = cp.arena_mut().ty_var(0);
                let zb = cp.arena_mut().ty_var(1);
                let zob = ty_option(cp.arena_mut(), zb);
                let zbufb = cp.arena_mut().ty_fun(nat, zob);
                let zg_ty = cp.arena_mut().ty_fun(nat, za);
                let zf_ty = cp.arena_mut().ty_fun(za, zb);
                let zn = cp.arena_mut().mk_fvar(0, nat);
                let zg = cp.arena_mut().mk_fvar(1, zg_ty);
                let zf = cp.arena_mut().mk_fvar(2, zf_ty);
                let zk = cp.arena_mut().mk_fvar(20, nat);
                let zgk = cp.arena_mut().mk_app(zg, zk);
                let zfgk = cp.arena_mut().mk_app(zf, zgk);
                let zfg = mk_lam(cp.arena_mut(), 20, nat, zfgk);
                let zpm = mk_par_map(cp.arena_mut(), za, zn, zg);
                let zl = mk_gpu_par_map_val(cp.arena_mut(), za, zb, zn, zf, zpm);
                let zr = mk_par_map(cp.arena_mut(), zb, zn, zfg);
                cp.arena_mut().mk_eq_typed(zbufb, zl, zr)
            };
            let fuse_eq = cp.use_lemma(
                par_map_fuse_detpar,
                dp_s,
                vec![(0, nat), (1, nat)],
                vec![(0, nat, n1), (1, vec, z_fn), (2, vec, suc_fn)],
            )?;
            let r_nz = cp.refl(nz)?;
            let at_z = cp.mk_comb(fuse_eq, r_nz)?;
            let z_vx = cp.arena_mut().mk_app(z_fn, vx);
            let s_z_vx = cp.arena_mut().mk_app(suc_fn, z_vx);
            let fg_lam = mk_lam(cp.arena_mut(), 20, nat, s_z_vx);
            let pm_s = build_par_map_unfold_schema(cp.arena_mut());
            let u_pm = cp.use_lemma(
                detpar.par_map_unfold,
                pm_s,
                vec![(0, nat)],
                vec![(0, nat, n1), (1, vec, fg_lam), (2, nat, nz)],
            )?;
            let z_lt_1 = {
                let z0 = cp.arena_mut().mk_fvar(0, nat);
                let sz0 = mk_nat_suc(cp.arena_mut(), z0);
                let s = mk_nat_lt(cp.arena_mut(), nz, sz0);
                cp.use_lemma(bv.pc.nat_zero_lt_suc, s, vec![], vec![(0, nat, nz)])?
            };
            let z_lt_1_t = cp.eq_to_true(&l, z_lt_1);
            let fg_z = cp.arena_mut().mk_app(fg_lam, nz);
            let s_fgz = mk_some(cp.arena_mut(), nat, fg_z);
            let none_n = mk_none(cp.arena_mut(), nat);
            let cond_o = cp.arena_mut().mk_const(C_COND, vec![onat]);
            let r_sfgz = cp.refl(s_fgz)?;
            let r_nn = cp.refl(none_n)?;
            let c_rw = cp.app_many_eq(cond_o, &[z_lt_1_t, r_sfgz, r_nn])?;
            let ct_o = cp.cond_true(&l, onat, s_fgz, none_n)?;
            let b1 = cp.beta(fg_lam, nz)?;
            let bz = cp.beta(z_fn, nz)?;
            let b2 = cp.app_eq(suc_fn, bz)?;
            let b3 = cp.beta(suc_fn, nz)?;
            let fg_z_eq_1 = cp.trans_chain(&[b1, b2, b3])?;
            let some_c = cp.arena_mut().mk_const(C_SOME, vec![nat]);
            let ap_some = cp.app_eq(some_c, fg_z_eq_1)?;
            let lhs_eq_s1 = cp.trans_chain(&[at_z, u_pm, c_rw, ct_o, ap_some])?;
            let lhs_s = cp.sym(lhs_eq_s1)?;
            let s1_eq_s0 = cp.trans(lhs_s, a_h)?;

            // `SOME (SUC 0) = SOME 0 ==> SUC 0 = 0 ==> FALSE`
            let inj_s = {
                let z0 = cp.arena_mut().ty_var(0);
                let zo = ty_option(cp.arena_mut(), z0);
                let zx = cp.arena_mut().mk_fvar(0, z0);
                let zy = cp.arena_mut().mk_fvar(1, z0);
                let sx = mk_some(cp.arena_mut(), z0, zx);
                let sy = mk_some(cp.arena_mut(), z0, zy);
                let eq_s = cp.arena_mut().mk_eq_typed(zo, sx, sy);
                let eq_v = cp.arena_mut().mk_eq_typed(z0, zx, zy);
                mk_c_imp(cp.arena_mut(), eq_s, eq_v)
            };
            let inj = cp.use_lemma(
                bv.pc.opt_some_inj,
                inj_s,
                vec![(0, nat)],
                vec![(0, nat, n1), (1, nat, nz)],
            )?;
            let one_eq_zero = cp.mp(&l, inj, s1_eq_s0)?;
            let suc_neq_s = {
                let zn = cp.arena_mut().mk_fvar(0, nat);
                let szn = mk_nat_suc(cp.arena_mut(), zn);
                let eq = cp.arena_mut().mk_eq_typed(nat, szn, nz);
                mk_c_not(cp.arena_mut(), eq)
            };
            let suc_neq = cp.use_lemma(na.nl.nat_suc_neq_zero, suc_neq_s, vec![], vec![(0, nat, nz)])?;
            let fls = cp.not_elim(&l, suc_neq, one_eq_zero)?;
            cp.not_intro(&l, hyp, fls)
        })?;

    let _ = (CONST_EQ, C_PAIR, C_OPT_CASE, C_PAR_MAP, C_GPU_GRID_STRIDE_MAP);

    Ok(WebGpuTheoremHashes {
        detpar,
        gpu_opt_map_def,
        gpu_opt_map_unfold,
        gpu_par_map_val_def,
        gpu_par_map_val_unfold,
        gpu_world_mk_def,
        gpu_world_mk_unfold,
        gpu_world_bufs_def,
        gpu_world_bufs_unfold,
        gpu_world_lens_def,
        gpu_world_lens_unfold,
        gpu_world_frame_def,
        gpu_world_frame_unfold,
        gpu_world_readbacks_def,
        gpu_world_readbacks_unfold,
        abs_gpu_buf_def,
        abs_gpu_buf_unfold,
        gpu_alloc_buf_def,
        gpu_alloc_buf_unfold,
        gpu_upload_buf_def,
        gpu_upload_buf_unfold,
        gpu_submit_map_def,
        gpu_submit_map_unfold,
        gpu_present_tex_def,
        gpu_present_tex_unfold,
        gpu_readback_slice_def,
        gpu_readback_slice_unfold,
        gpu_tick_step_def,
        gpu_tick_step_unfold,
        gpu_tick_n_def,
        gpu_tick_n_unfold,
        gpu_opt_map_comp,
        par_map_fuse,
        par_map_fuse_detpar,
        par_map_fuse_3,
        gpu_grid_stride_map_fuse,
        alloc_upload_establishes_abs_gpu_buf,
        submit_compute_preserves_abs_gpu_buf,
        submit_compute_fused_equiv,
        present_texture_projects_zero_readback,
        readback_buf_exact_slice,
        gpu_ticks_zero_readbacks,
        webgpu_non_vacuity_disproof,
    })
}

/// Convenience helper: admits `WebGpuTheoremHashes` using an already-admitted `BvTheoryHashes`.
pub fn admit_webgpu_theorems_with_bv(
    core: &mut Core,
    bv: archive_theories::bv::BvTheoryHashes,
) -> Result<WebGpuTheoremHashes, CombError> {
    let detpar = admit_detpar_theory_with_bv(core, bv)?;
    admit_webgpu_theorems_with_detpar(core, detpar)
}
