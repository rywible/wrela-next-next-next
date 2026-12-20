//! PR-25 Option B: Unconditional HOL-W soundness proof for `K_1.wasm`
//! (`CheckerSound(K_1)` with `SoundnessVerdict::Unconditional`,
//! `conditional_bridges=0`, zero `--allow-checker-bridge` flags).
//!
//! Proves directly from `ProofOp::WasmStepRefl` on `K_1.wasm`'s actual bytecode:
//! 1. `admit_k1_eval_sound` — structural induction over `C_RPN_SEM` proving
//!    `K_1`'s `$eval` (func 1) evaluates any valid RPN program to `f(x)` while
//!    preserving all memory below `49152`.
//! 2. `admit_k1_compile_sound` — `VmFuelInd` well-founded induction proving
//!    `K_1`'s `$compile` (func 0), whenever it returns `1`, emits a valid RPN
//!    segment (`C_RPN_SEM`) whose semantics equals the canonical `C_AST_PARSE`
//!    meaning of the consumed bytes of `phi`, while preserving memory below `out_ptr`.
//! 3. `admit_k1_unconditional_soundness` — composes `WasmStepRefl(init)`,
//!    `pack_mem_agree_phi`, `k1_compile_sound` (for `P` and `Q`), and 34 calls to
//!    `k1_eval_sound` (`x = 0..34`) to establish `C_POLY34_CLAIM_VALID phi`, then
//!    applies `prov.prov_poly34_of_valid` to conclude `C_PROV_HOLW phi`, closing
//!    `C_CHECKER_SOUND (HashLit k1_hash)` unconditionally!

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    HolArena, HolError, TermId, TermKind, CONST_EVAL_WASM, CONST_PACK_WCHK_INPUT, CONST_VM_GLOBAL,
    CONST_VM_MEM32, CONST_VM_MEM8, CONST_WASM_STEP,
};
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_core::wasm::{parse_det_wasm, DetModule, Trap, Val, VmOutcome};
use holw_core::wasm_axioms::{BlockAluOp, WasmBridgeAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::detvm_sem::{
    admit_bridge_ax, discover_func_blocks, mk_c_and_many, mk_c_app2, mk_mem_preserved_below_app,
    mk_p_and_many, mk_rpn_sem_app, mk_rpn_sem_closed_app, mk_u32, mk_u32_lt, mk_vm_done,
    mk_vm_func, mk_vm_global, mk_vm_local, mk_vm_mem32, mk_vm_mem8, mk_vm_mem_len, mk_vm_pc,
    mk_vm_ret_ok, mk_vm_ret_val, mk_vm_run, mk_wasm_bytes_app, register_detvm_sem_sigs,
    DetVmSemHashes,
};
use crate::detvm_step::{SymCtx, SymState};
use crate::logic::{
    mk_app3, mk_c_exists, mk_c_forall, mk_c_or, mk_forall_many, mk_lam, mk_lam_many, Step,
    TheoryArena, TheoryProof,
};
use crate::prov_holw::{
    mk_ast_parse_app, mk_bytes_get32, mk_bytes_get8, mk_bytes_len, mk_checker_sound_app,
    mk_detvm_accepts_app, mk_is_abs_u32_app, mk_poly34_agrees_app, mk_poly34_agrees_body,
    mk_poly34_claim_valid_app, mk_poly34_claim_valid_body, mk_prov_holw_app, mk_u32_add, mk_u32_le,
    mk_u32_op,
};

// ============================================================================
// Shared U32 & `phi`-Buffer Translation Helpers (also reused by `detvm_k2.rs`)
// ============================================================================

/// Rewrites `le_step : a <= b` along `eq : b = c` to `a <= c`.
pub(crate) fn rw_u32_le_rhs(
    tp: &mut TheoryProof<'_>,
    a_t: TermId,
    le_step: Step,
    eq_bc: Step,
) -> Step {
    let tu32 = tp.arena().ty_u32();
    let ctx = {
        let a = tp.arena_mut();
        let x = a.mk_fvar(30, tu32);
        let p = mk_u32_le(a, a_t, x);
        mk_lam(a, 30, tu32, p)
    };
    let rw = tp.rewrite_ctx(ctx, eq_bc);
    tp.eq_mp(rw, le_step)
}

/// Rewrites `le_step : a <= c` along `eq : a = b` to `b <= c`.
pub(crate) fn rw_u32_le_lhs(
    tp: &mut TheoryProof<'_>,
    c_t: TermId,
    le_step: Step,
    eq_ab: Step,
) -> Step {
    let tu32 = tp.arena().ty_u32();
    let ctx = {
        let a = tp.arena_mut();
        let x = a.mk_fvar(30, tu32);
        let p = mk_u32_le(a, x, c_t);
        mk_lam(a, 30, tu32, p)
    };
    let rw = tp.rewrite_ctx(ctx, eq_ab);
    tp.eq_mp(rw, le_step)
}

/// Rewrites `lt_step : a < c` along `eq : a = b` to `b < c`.
pub(crate) fn rw_u32_lt_lhs(
    tp: &mut TheoryProof<'_>,
    c_t: TermId,
    lt_step: Step,
    eq_ab: Step,
) -> Step {
    let tu32 = tp.arena().ty_u32();
    let ctx = {
        let a = tp.arena_mut();
        let x = a.mk_fvar(30, tu32);
        let p = mk_u32_lt(a, x, c_t);
        mk_lam(a, 30, tu32, p)
    };
    let rw = tp.rewrite_ctx(ctx, eq_ab);
    tp.eq_mp(rw, lt_step)
}

/// Rewrites `lt_step : a < b` along `eq : b = c` to `a < c`.
#[allow(dead_code)]
pub(crate) fn rw_u32_lt_rhs(
    tp: &mut TheoryProof<'_>,
    a_t: TermId,
    lt_step: Step,
    eq_bc: Step,
) -> Step {
    let tu32 = tp.arena().ty_u32();
    let ctx = {
        let a = tp.arena_mut();
        let x = a.mk_fvar(30, tu32);
        let p = mk_u32_lt(a, a_t, x);
        mk_lam(a, 30, tu32, p)
    };
    let rw = tp.rewrite_ctx(ctx, eq_bc);
    tp.eq_mp(rw, lt_step)
}

/// Proves `x <=u 0x3FFF_FFFF` from `x <=u lit` where `lit <= 0x3FFF_FFFF`.
pub(crate) fn le_q2_of_le_lit(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    x: TermId,
    lit_val: u32,
    x_le_lit: Step,
) -> Step {
    let lit_t = mk_u32(tp.arena_mut(), lit_val);
    let q2 = mk_u32(tp.arena_mut(), 0x3FFF_FFFF);
    let lit_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, lit_val, 0x3FFF_FFFF);
    ctx.le_trans(tp, x, lit_t, q2, x_le_lit, lit_q2)
}

/// Proves `x + c <=u lim + c` rewritten to `x + c <=u U32Lit(lim + c)` from `x <=u lim`.
pub(crate) fn add_const_le_lit(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    x: TermId,
    lim_val: u32,
    c_val: u32,
    x_le_lim: Step,
) -> Step {
    let (lim_t, c_t) = {
        let a = tp.arena_mut();
        (mk_u32(a, lim_val), mk_u32(a, c_val))
    };
    let lim_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, lim_val, 0x3FFF_FFFF);
    let c_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, c_val, 0x3FFF_FFFF);
    let raw = ctx.le_add_mono(tp, x, lim_t, c_t, x_le_lim, lim_q2, c_q2);
    let sum_eq = ctx.alu_eval(tp, BlockAluOp::I32Add, lim_val, c_val);
    let xc = mk_u32_add(tp.arena_mut(), x, c_t);
    rw_u32_le_rhs(tp, xc, raw, sum_eq)
}

/// Proves `a <u a + d` from `a <= 0x3FFF_FFFF`, `d <= 0x3FFF_FFFF`, `0 < d`.
pub(crate) fn lt_add_pos(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    a_t: TermId,
    d_val: u32,
    a_le_q2: Step,
) -> Step {
    let (u0, d_t) = {
        let a = tp.arena_mut();
        (mk_u32(a, 0), mk_u32(a, d_val))
    };
    let d_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, d_val, 0x3FFF_FFFF);
    let z_lt_d = ctx.alu_eval(tp, BlockAluOp::I32LtU, 0, d_val);
    // rs[33]: a <= q2 /\ b <= q2 /\ c < b ==> (a + c < a + b /\ a + c <= q4)
    let inst = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[a_t, d_t, u0]);
    let hyp = ctx.pl.p_and_many(tp, &[a_le_q2, d_q2, z_lt_d]);
    let conj = ctx.pl.p_imp_elim(tp, inst, hyp);
    let a0_lt_ad = ctx.pl.p_and_l(tp, conj);
    let az = ctx.add_zero(tp, a_t);
    let ad = mk_u32_add(tp.arena_mut(), a_t, d_t);
    rw_u32_lt_lhs(tp, ad, a0_lt_ad, az)
}

/// Proves `(p + k) = 40 + ((p - 40) + k)` for arbitrary `p : U32` and `k : U32`!
pub(crate) fn eq_40_plus_pos_plus_k(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    p_t: TermId,
    k_t: TermId,
) -> Step {
    let u40 = mk_u32(tp.arena_mut(), 40);
    let pos_t = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p_t, u40);
    // 40 + (pos + k) = (40 + pos) + k
    let assoc = ctx.add_assoc(tp, u40, pos_t, k_t);
    let assoc_s = tp.sym(assoc);
    // 40 + pos = pos + 40 = p
    let c40 = ctx.add_comm(tp, u40, pos_t);
    let cancel = ctx.sub_add_cancel(tp, p_t, u40);
    let eq_p = tp.trans(c40, cancel);
    let add_head = {
        let a = tp.arena_mut();
        let sc = a.mk_const0(CONST_WASM_STEP);
        let op = mk_u32(a, u32::from(BlockAluOp::I32Add.opcode_byte()));
        a.mk_app(sc, op)
    };
    let rk = tp.refl(k_t);
    let step2 = tp.app2_eq(add_head, eq_p, rk);
    tp.trans(assoc_s, step2) // 40 + (pos + k) = p + k
}

/// Proves `40 + (p - 40) = p`.
pub(crate) fn eq_40_plus_pos(ctx: &SymCtx, tp: &mut TheoryProof<'_>, p_t: TermId) -> Step {
    let u40 = mk_u32(tp.arena_mut(), 40);
    let pos_t = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p_t, u40);
    let c40 = ctx.add_comm(tp, u40, pos_t);
    let cancel = ctx.sub_add_cancel(tp, p_t, u40);
    tp.trans(c40, cancel)
}

/// Proves `(40 + x) - 40 = x`.
pub(crate) fn eq_40_add_sub_40(ctx: &SymCtx, tp: &mut TheoryProof<'_>, x_t: TermId) -> Step {
    let u40 = mk_u32(tp.arena_mut(), 40);
    let c = ctx.add_comm(tp, u40, x_t);
    let sub_head = {
        let a = tp.arena_mut();
        let sc = a.mk_const0(CONST_WASM_STEP);
        let op = mk_u32(a, u32::from(BlockAluOp::I32Sub.opcode_byte()));
        a.mk_app(sc, op)
    };
    let r40 = tp.refl(u40);
    let s1 = tp.app2_eq(sub_head, c, r40);
    let s2 = ctx.add_sub_cancel(tp, x_t, u40);
    tp.trans(s1, s2)
}

/// Bundle of `phi` buffer agreement facts for a state `s`:
/// - `40 + len_phi <= 24576` (`len_phi <= 24536`)
/// - `fa_m8 : ∀i. i <u len_phi ==> VM_MEM8 s (40 + i) = BYTES_GET8 phi i`
/// - `fa_m32 : ∀i. (i <u len_phi /\ i + 4 <=u len_phi) ==> VM_MEM32 s (40 + i) = BYTES_GET32 phi i`
#[derive(Clone, Copy)]
pub(crate) struct PhiMemView {
    #[allow(dead_code)]
    pub phi: TermId,
    pub len_phi: TermId,
    pub end_t: TermId, // 40 + len_phi
    pub len_le_24536: Step,
    pub end_le_24576: Step,
    pub state: TermId,
    pub fa_m8: Step,
    pub fa_m32: Step,
}

impl PhiMemView {
    /// Transfers `PhiMemView` from `self.state` to `s_new` using `C_MEM_PRESERVED_BELOW s_new self.state lim`
    /// where `24576 <=u lim`!
    pub fn transfer_via_mem_pres(
        &self,
        ctx: &SymCtx,
        tp: &mut TheoryProof<'_>,
        s_new: TermId,
        lim: TermId,
        le_24576_lim: Step,
        pres_lim: Step,
    ) -> Self {
        let tu32 = tp.arena().ty_u32();
        let (u4, u40, u24576) = {
            let a = tp.arena_mut();
            (mk_u32(a, 4), mk_u32(a, 40), mk_u32(a, 24_576))
        };
        let pres_24576 = ctx.mem_pres_mono_at(tp, s_new, self.state, u24576, lim, le_24576_lim, pres_lim);
        let (p8, p32) = ctx.dest_mem_pres(tp, s_new, self.state, u24576, pres_24576);
        let vi = tp.arena_mut().mk_fvar(11, tu32);
        let a40i = mk_u32_add(tp.arena_mut(), u40, vi);
        let le_40_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 40, 0x3FFF_FFFF);
        let cl_q2 = le_q2_of_le_lit(ctx, tp, self.len_phi, 24_536, self.len_le_24536);

        let fa_m8 = {
            let h_t = mk_u32_lt(tp.arena_mut(), vi, self.len_phi);
            let a_lt = tp.assume(h_t);
            let r34 = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[u40, self.len_phi, vi]);
            let h34 = ctx.pl.p_and_many(tp, &[le_40_q2, cl_q2, a_lt]);
            let c34 = ctx.pl.p_imp_elim(tp, r34, h34);
            let lt_end = ctx.pl.p_and_l(tp, c34);
            let lt_24 = ctx.lt_le_trans(tp, a40i, self.end_t, u24576, lt_end, self.end_le_24576);
            let imp_p8 = tp.forall_elim(&ctx.pl.logic, p8, a40i);
            let eq_new_old = tp.mp(&ctx.pl.logic, imp_p8, lt_24);
            let old_imp = ctx.pl.p_forall_elim(tp, self.fa_m8, vi);
            let eq_old_phi = ctx.pl.p_imp_elim(tp, old_imp, a_lt);
            let eq = tp.trans(eq_new_old, eq_old_phi);
            let imp = ctx.pl.p_imp_intro(tp, h_t, eq);
            ctx.pl.p_forall_intro(tp, 11, tu32, imp)
        };

        let fa_m32 = {
            let i4 = mk_u32_add(tp.arena_mut(), vi, u4);
            let lt_t = mk_u32_lt(tp.arena_mut(), vi, self.len_phi);
            let le4_t = mk_u32_le(tp.arena_mut(), i4, self.len_phi);
            let h_t = tp.arena_mut().mk_and(lt_t, le4_t);
            let a_h = tp.assume(h_t);
            let a_lt = ctx.pl.p_and_l(tp, a_h);
            let a_le4 = ctx.pl.p_and_r(tp, a_h);
            let r34 = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[u40, self.len_phi, vi]);
            let h34 = ctx.pl.p_and_many(tp, &[le_40_q2, cl_q2, a_lt]);
            let c34 = ctx.pl.p_imp_elim(tp, r34, h34);
            let lt_end = ctx.pl.p_and_l(tp, c34);
            let lt_24 = ctx.lt_le_trans(tp, a40i, self.end_t, u24576, lt_end, self.end_le_24576);

            // (40 + i) + 4 = 40 + (i + 4) <= 40 + len_phi <= 24576
            let assoc = ctx.add_assoc(tp, u40, vi, u4);
            let le_40i4 = {
                // i + 4 <= len_phi ==> (i + 4) + 40 <= len_phi + 40 ==> 40 + (i + 4) <= 40 + len_phi
                let m = ctx.le_add_mono(tp, i4, self.len_phi, u40, a_le4, cl_q2, le_40_q2);
                let c1 = ctx.add_comm(tp, i4, u40);
                let c2 = ctx.add_comm(tp, self.len_phi, u40);
                let i4_40 = mk_u32_add(tp.arena_mut(), i4, u40);
                let l_40 = mk_u32_add(tp.arena_mut(), self.len_phi, u40);
                let m1 = rw_u32_le_lhs(tp, l_40, m, c1);
                let u40_i4 = mk_u32_add(tp.arena_mut(), u40, i4);
                let m2 = rw_u32_le_rhs(tp, u40_i4, m1, c2);
                let assoc_s = tp.sym(assoc);
                let _ = i4_40;
                rw_u32_le_lhs(tp, self.end_t, m2, assoc_s)
            };
            let a40i4 = mk_u32_add(tp.arena_mut(), a40i, u4);
            let le_24 = ctx.le_trans(tp, a40i4, self.end_t, u24576, le_40i4, self.end_le_24576);
            let g32 = tp.conj(&ctx.pl.logic, lt_24, le_24);
            let imp_p32 = tp.forall_elim(&ctx.pl.logic, p32, a40i);
            let eq_new_old = tp.mp(&ctx.pl.logic, imp_p32, g32);
            let old_imp = ctx.pl.p_forall_elim(tp, self.fa_m32, vi);
            let eq_old_phi = ctx.pl.p_imp_elim(tp, old_imp, a_h);
            let eq = tp.trans(eq_new_old, eq_old_phi);
            let imp = ctx.pl.p_imp_intro(tp, h_t, eq);
            ctx.pl.p_forall_intro(tp, 11, tu32, imp)
        };

        Self {
            state: s_new,
            fa_m8,
            fa_m32,
            ..*self
        }
    }

    /// Given `40 <= p`, `p <= 40 + len_phi`, and `p + d <= 40 + len_phi`, proves:
    /// `(pos <= 24576, pos + d <= len_phi)` where `pos = p - 40`.
    pub fn pos_bounds(
        &self,
        ctx: &SymCtx,
        tp: &mut TheoryProof<'_>,
        p_t: TermId,
        d_val: u32,
        ge40_p: Step,
        p_le_end: Step,
        pd_le_end: Step,
    ) -> (Step, Step) {
        let (u40, d_t, u24576) = {
            let a = tp.arena_mut();
            (mk_u32(a, 40), mk_u32(a, d_val), mk_u32(a, 24_576))
        };
        let pos_t = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p_t, u40);
        let p_le_24 = ctx.le_trans(tp, p_t, self.end_t, u24576, p_le_end, self.end_le_24576);
        let p_q2 = le_q2_of_le_lit(ctx, tp, p_t, 24_576, p_le_24);
        let d_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, d_val, 0x3FFF_FFFF);
        // pos = p - 40 <= p <= 24576 (rs[22]: 40 <= p ==> p - 40 <= p)
        let inst22 = ctx.pl.p_forall_elim_many(tp, ctx.rs[22], &[u40, p_t]);
        let pos_le_p = ctx.pl.p_imp_elim(tp, inst22, ge40_p);
        let pos_le_24 = ctx.le_trans(tp, pos_t, p_t, u24576, pos_le_p, p_le_24);

        // 40 <= p <= p + d
        let p_le_pd = ctx.le_add_right(tp, p_t, d_t, p_q2, d_q2);
        let pd = mk_u32_add(tp.arena_mut(), p_t, d_t);
        let ge40_pd = ctx.le_trans(tp, u40, p_t, pd, ge40_p, p_le_pd);
        // (p + d) - 40 <= (40 + len_phi) - 40
        let sub_le = ctx.le_sub_mono(tp, pd, self.end_t, u40, pd_le_end, ge40_pd);
        // (p - 40) + d = (p + d) - 40 -> rewrite LHS via sym(sub_add_comm)
        let sac = ctx.sub_add_comm(tp, p_t, d_t, u40); // (p - 40) + d = (p + d) - 40
        let sac_s = tp.sym(sac);
        let end_sub_40 = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, self.end_t, u40);
        let m1 = rw_u32_le_lhs(tp, end_sub_40, sub_le, sac_s);
        // (40 + len_phi) - 40 = len_phi
        let eq_len = eq_40_add_sub_40(ctx, tp, self.len_phi);
        let pos_d = mk_u32_add(tp.arena_mut(), pos_t, d_t);
        let pos_d_le_len = rw_u32_le_rhs(tp, pos_d, m1, eq_len);
        (pos_le_24, pos_d_le_len)
    }

    /// Proves `VM_MEM8 self.state (p + k) = BYTES_GET8 phi (pos + k)` (or at `p` / `pos` when `k == 0`)
    /// given `pos <= 24576`, `pos + d <= len_phi`, and `k < d`.
    pub fn mem8_eq_phi(
        &self,
        ctx: &SymCtx,
        tp: &mut TheoryProof<'_>,
        p_t: TermId,
        k_val: u32,
        d_val: u32,
        pos_le_24: Step,
        pos_d_le_len: Step,
    ) -> Step {
        let (u40, k_t, d_t) = {
            let a = tp.arena_mut();
            (mk_u32(a, 40), mk_u32(a, k_val), mk_u32(a, d_val))
        };
        let pos_t = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p_t, u40);
        let pos_q2 = le_q2_of_le_lit(ctx, tp, pos_t, 24_576, pos_le_24);
        let d_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, d_val, 0x3FFF_FFFF);
        let k_lt_d = ctx.alu_eval(tp, BlockAluOp::I32LtU, k_val, d_val);
        let r34 = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[pos_t, d_t, k_t]);
        let h34 = ctx.pl.p_and_many(tp, &[pos_q2, d_q2, k_lt_d]);
        let c34 = ctx.pl.p_imp_elim(tp, r34, h34);
        let posk_lt_posd = ctx.pl.p_and_l(tp, c34);
        let pos_d = mk_u32_add(tp.arena_mut(), pos_t, d_t);
        let pos_k = mk_u32_add(tp.arena_mut(), pos_t, k_t);
        let posk_lt_len = ctx.lt_le_trans(tp, pos_k, pos_d, self.len_phi, posk_lt_posd, pos_d_le_len);
        if k_val == 0 {
            let az = ctx.add_zero(tp, pos_t);
            let pos_lt_len = rw_u32_lt_lhs(tp, self.len_phi, posk_lt_len, az);
            let imp = ctx.pl.p_forall_elim(tp, self.fa_m8, pos_t);
            let eq = ctx.pl.p_imp_elim(tp, imp, pos_lt_len); // MEM8 s (40 + pos) = GET8 phi pos
            let eq_p = eq_40_plus_pos(ctx, tp, p_t); // 40 + pos = p
            let m8_s = {
                let a = tp.arena_mut();
                let c = a.mk_const0(CONST_VM_MEM8);
                a.mk_app(c, self.state)
            };
            let eq_p_s = tp.sym(eq_p);
            let lhs_rw = tp.app_eq(m8_s, eq_p_s); // MEM8 s p = MEM8 s (40 + pos)
            tp.trans(lhs_rw, eq)
        } else {
            let imp = ctx.pl.p_forall_elim(tp, self.fa_m8, pos_k);
            let eq = ctx.pl.p_imp_elim(tp, imp, posk_lt_len); // MEM8 s (40 + (pos + k)) = GET8 phi (pos + k)
            let eq_pk = eq_40_plus_pos_plus_k(ctx, tp, p_t, k_t); // 40 + (pos + k) = p + k
            let m8_s = {
                let a = tp.arena_mut();
                let c = a.mk_const0(CONST_VM_MEM8);
                a.mk_app(c, self.state)
            };
            let eq_pk_s = tp.sym(eq_pk);
            let lhs_rw = tp.app_eq(m8_s, eq_pk_s);
            tp.trans(lhs_rw, eq)
        }
    }

    /// Proves `VM_MEM32 self.state (p + k) = BYTES_GET32 phi (pos + k)` given
    /// `pos <= 24576`, `pos + d <= len_phi`, and `k + 4 <= d`.
    pub fn mem32_eq_phi(
        &self,
        ctx: &SymCtx,
        tp: &mut TheoryProof<'_>,
        p_t: TermId,
        k_val: u32,
        d_val: u32,
        pos_le_24: Step,
        pos_d_le_len: Step,
    ) -> Step {
        let (u4, u40, k_t, d_t, k4_t) = {
            let a = tp.arena_mut();
            (
                mk_u32(a, 4),
                mk_u32(a, 40),
                mk_u32(a, k_val),
                mk_u32(a, d_val),
                mk_u32(a, k_val + 4),
            )
        };
        let pos_t = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p_t, u40);
        let pos_q2 = le_q2_of_le_lit(ctx, tp, pos_t, 24_576, pos_le_24);
        let d_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, d_val, 0x3FFF_FFFF);
        let k_lt_d = ctx.alu_eval(tp, BlockAluOp::I32LtU, k_val, d_val);
        let r34 = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[pos_t, d_t, k_t]);
        let h34 = ctx.pl.p_and_many(tp, &[pos_q2, d_q2, k_lt_d]);
        let c34 = ctx.pl.p_imp_elim(tp, r34, h34);
        let posk_lt_posd = ctx.pl.p_and_l(tp, c34);
        let pos_d = mk_u32_add(tp.arena_mut(), pos_t, d_t);
        let pos_k = mk_u32_add(tp.arena_mut(), pos_t, k_t);
        let posk_lt_len = ctx.lt_le_trans(tp, pos_k, pos_d, self.len_phi, posk_lt_posd, pos_d_le_len);

        // (pos + k) + 4 = pos + (k + 4) <= pos + d <= len_phi
        let assoc = ctx.add_assoc(tp, pos_t, k_t, u4);
        let eq_k4 = ctx.alu_eval(tp, BlockAluOp::I32Add, k_val, 4);
        let add_pos = {
            let a = tp.arena_mut();
            let sc = a.mk_const0(CONST_WASM_STEP);
            let op = mk_u32(a, u32::from(BlockAluOp::I32Add.opcode_byte()));
            let h = a.mk_app(sc, op);
            a.mk_app(h, pos_t)
        };
        let rw_k4 = tp.app_eq(add_pos, eq_k4);
        let eq_pk4 = tp.trans(assoc, rw_k4); // (pos + k) + 4 = pos + U32Lit(k + 4)
        let k4_le_d = ctx.alu_eval(tp, BlockAluOp::I32LeU, k_val + 4, d_val);
        let m_k4 = ctx.le_add_mono(tp, k4_t, d_t, pos_t, k4_le_d, d_q2, pos_q2);
        let c1 = ctx.add_comm(tp, k4_t, pos_t);
        let c2 = ctx.add_comm(tp, d_t, pos_t);
        let d_pos = mk_u32_add(tp.arena_mut(), d_t, pos_t);
        let pos_k4 = mk_u32_add(tp.arena_mut(), pos_t, k4_t);
        let m1 = rw_u32_le_lhs(tp, d_pos, m_k4, c1);
        let m2 = rw_u32_le_rhs(tp, pos_k4, m1, c2); // pos + (k+4) <= pos + d
        let eq_pk4_s = tp.sym(eq_pk4);
        let pk4_le_posd = rw_u32_le_lhs(tp, pos_d, m2, eq_pk4_s);
        let pk4_t = mk_u32_add(tp.arena_mut(), pos_k, u4);
        let pk4_le_len = ctx.le_trans(tp, pk4_t, pos_d, self.len_phi, pk4_le_posd, pos_d_le_len);

        let g32 = ctx.pl.p_and_intro(tp, posk_lt_len, pk4_le_len);
        let imp = ctx.pl.p_forall_elim(tp, self.fa_m32, pos_k);
        let eq = ctx.pl.p_imp_elim(tp, imp, g32); // MEM32 s (40 + (pos + k)) = GET32 phi (pos + k)
        let eq_pk = eq_40_plus_pos_plus_k(ctx, tp, p_t, k_t);
        let m32_s = {
            let a = tp.arena_mut();
            let c = a.mk_const0(CONST_VM_MEM32);
            a.mk_app(c, self.state)
        };
        let eq_pk_s = tp.sym(eq_pk);
        let lhs_rw = tp.app_eq(m32_s, eq_pk_s);
        tp.trans(lhs_rw, eq)
    }
}

/// Transfers `fa_m8` / `fa_m32` across a concrete memory equality (`∀a. MEM8 s1 a = MEM8 s0 a`,
/// `∀a. MEM32 s1 a = MEM32 s0 a`)!
pub(crate) fn transfer_phi_mem_eqs(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    view: &PhiMemView,
    s_new: TermId,
    m8_eq: Step,
    m32_eq: Step,
) -> PhiMemView {
    let tu32 = tp.arena().ty_u32();
    let u40 = mk_u32(tp.arena_mut(), 40);
    let u4 = mk_u32(tp.arena_mut(), 4);
    let vi = tp.arena_mut().mk_fvar(11, tu32);
    let a40i = mk_u32_add(tp.arena_mut(), u40, vi);

    let fa_m8 = {
        let h_t = mk_u32_lt(tp.arena_mut(), vi, view.len_phi);
        let a_lt = tp.assume(h_t);
        let e1 = ctx.pl.p_forall_elim(tp, m8_eq, a40i);
        let imp0 = ctx.pl.p_forall_elim(tp, view.fa_m8, vi);
        let e2 = ctx.pl.p_imp_elim(tp, imp0, a_lt);
        let eq = tp.trans(e1, e2);
        let imp = ctx.pl.p_imp_intro(tp, h_t, eq);
        ctx.pl.p_forall_intro(tp, 11, tu32, imp)
    };
    let fa_m32 = {
        let i4 = mk_u32_add(tp.arena_mut(), vi, u4);
        let lt_t = mk_u32_lt(tp.arena_mut(), vi, view.len_phi);
        let le4_t = mk_u32_le(tp.arena_mut(), i4, view.len_phi);
        let h_t = tp.arena_mut().mk_and(lt_t, le4_t);
        let a_h = tp.assume(h_t);
        let e1 = ctx.pl.p_forall_elim(tp, m32_eq, a40i);
        let imp0 = ctx.pl.p_forall_elim(tp, view.fa_m32, vi);
        let e2 = ctx.pl.p_imp_elim(tp, imp0, a_h);
        let eq = tp.trans(e1, e2);
        let imp = ctx.pl.p_imp_intro(tp, h_t, eq);
        ctx.pl.p_forall_intro(tp, 11, tu32, imp)
    };
    PhiMemView {
        state: s_new,
        fa_m8,
        fa_m32,
        ..*view
    }
}

// ============================================================================
// Part 1: `admit_k1_eval_sound` — `$eval` (func 1) Soundness by `C_RPN_SEM` Induction
// ============================================================================

/// Builds the exact conclusion term of `k1_eval_sound`:
/// ```text
/// ∀ s0 start end x f.
///   (C_RPN_SEM (VM_MEM32 s0) start end f /\
///    ~VM_DONE s0 /\ VM_FUNC s0 = 1 /\ VM_PC s0 = 0 /\ VM_MEM_LEN s0 = 65536 /\
///    VM_LOCAL s0 0 = start /\ VM_LOCAL s0 1 = end /\ VM_LOCAL s0 2 = x /\
///    VM_RET_OK (VM_RUN k1 s0))
///   ==>
///   (VM_RET_VAL (VM_RUN k1 s0) = f x /\ C_MEM_PRESERVED_BELOW (VM_RUN k1 s0) s0 49152)
/// ```
fn mk_k1_eval_sound_concl(a: &mut HolArena, k1_hash: Hash) -> TermId {
    let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vs0, vstart, vend, vx, vf) = (
        a.mk_fvar(0, ts),
        a.mk_fvar(1, tu32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, u32_u32),
    );
    let (u0, u1, u2, u49152, u65536) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 49_152),
        mk_u32(a, 65_536),
    );
    let m32_s0 = {
        let c = a.mk_const0(CONST_VM_MEM32);
        a.mk_app(c, vs0)
    };
    let run_s0 = mk_vm_run(a, h_lit, vs0);
    let h_rpn = mk_rpn_sem_app(a, m32_s0, vstart, vend, vf);
    let d0 = mk_vm_done(a, vs0);
    let h_nd = a.mk_not(d0);
    let f0 = mk_vm_func(a, vs0);
    let h_f = a.mk_eq_typed(tu32, f0, u1);
    let p0 = mk_vm_pc(a, vs0);
    let h_p = a.mk_eq_typed(tu32, p0, u0);
    let ml0 = mk_vm_mem_len(a, vs0);
    let h_ml = a.mk_eq_typed(tu32, ml0, u65536);
    let l0 = mk_vm_local(a, vs0, u0);
    let h_l0 = a.mk_eq_typed(tu32, l0, vstart);
    let l1 = mk_vm_local(a, vs0, u1);
    let h_l1 = a.mk_eq_typed(tu32, l1, vend);
    let l2 = mk_vm_local(a, vs0, u2);
    let h_l2 = a.mk_eq_typed(tu32, l2, vx);
    let h_ok = mk_vm_ret_ok(a, run_s0);
    let hyp = mk_p_and_many(a, &[h_rpn, h_nd, h_f, h_p, h_ml, h_l0, h_l1, h_l2, h_ok]);

    let rv = mk_vm_ret_val(a, run_s0);
    let fx = a.mk_app(vf, vx);
    let g1 = a.mk_eq_typed(tu32, rv, fx);
    let g2 = mk_mem_preserved_below_app(a, run_s0, vs0, u49152);
    let goal = a.mk_and(g1, g2);
    let imp = a.mk_imp(hyp, goal);
    let f4 = a.mk_forall(4, u32_u32, imp);
    let f3 = a.mk_forall(3, tu32, f4);
    let f2 = a.mk_forall(2, tu32, f3);
    let f1 = a.mk_forall(1, tu32, f2);
    a.mk_forall(0, ts, f1)
}

#[inline(never)]
fn admit_k1_eval_sound(
    core: &mut Core,
    sem: &DetVmSemHashes,
    k1_hash: Hash,
    k1_mod: &DetModule,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (ts, tu32, b) = (a.ty_vm_state(), a.ty_u32(), a.ty_bool());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let rpn_pty = {
        let t1 = a.ty_fun(u32_u32, b);
        let t2 = a.ty_fun(tu32, t1);
        a.ty_fun(tu32, t2)
    };
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vs0, vstart, vend, vx, vf) = (
        a.mk_fvar(0, ts),
        a.mk_fvar(1, tu32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, u32_u32),
    );
    let (u0, u1, u2, u3, u4, u8, u49000, u49152, u65532, u65536) = (
        mk_u32(&mut a, 0),
        mk_u32(&mut a, 1),
        mk_u32(&mut a, 2),
        mk_u32(&mut a, 3),
        mk_u32(&mut a, 4),
        mk_u32(&mut a, 8),
        mk_u32(&mut a, 49_000),
        mk_u32(&mut a, 49_152),
        mk_u32(&mut a, 65_532),
        mk_u32(&mut a, 65_536),
    );
    let m32_s0 = {
        let c = a.mk_const0(CONST_VM_MEM32);
        a.mk_app(c, vs0)
    };

    // Load rpn_sem_closed_unfold & rpn_sem_ind conclusions
    let (cl_unf_c, ind_c) = {
        let (im, ip, is_, ie, if_) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, rpn_pty),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
        );
        // rpn_sem_closed_unfold is `C_RPN_SEM_CLOSED m32 P = <7-clause body>`
        let lhs = mk_rpn_sem_closed_app(&mut a, im, ip);
        let rhs = {
            let base = mk_u32(&mut a, 24_576);
            let lim = mk_u32(&mut a, 49_000);
            let (vp_l, vm_l, ve_l) = (a.mk_fvar(10, tu32), a.mk_fvar(11, tu32), a.mk_fvar(12, tu32));
            let (vfl_l, vfr_l, vx_l) = (a.mk_fvar(13, u32_u32), a.mk_fvar(14, u32_u32), a.mk_fvar(15, tu32));
            let cl_var = {
                let p8 = mk_u32_add(&mut a, vp_l, u8);
                let mp = a.mk_app(im, vp_l);
                let hb = mk_u32_le(&mut a, base, vp_l);
                let h0 = mk_u32_le(&mut a, vp_l, lim);
                let h1 = a.mk_eq_typed(tu32, mp, u0);
                let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
                let id_f = mk_lam(&mut a, 15, tu32, vx_l);
                let conc = mk_app3(&mut a, ip, vp_l, p8, id_f);
                let imp = mk_c_imp(&mut a, hyp, conc);
                mk_c_forall(&mut a, 10, tu32, imp)
            };
            let cl_lit = {
                let p4 = mk_u32_add(&mut a, vp_l, u4);
                let p8 = mk_u32_add(&mut a, vp_l, u8);
                let mp = a.mk_app(im, vp_l);
                let imm = a.mk_app(im, p4);
                let hb = mk_u32_le(&mut a, base, vp_l);
                let h0 = mk_u32_le(&mut a, vp_l, lim);
                let h1 = a.mk_eq_typed(tu32, mp, u1);
                let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
                let cf = mk_lam(&mut a, 15, tu32, imm);
                let conc = mk_app3(&mut a, ip, vp_l, p8, cf);
                let imp = mk_c_imp(&mut a, hyp, conc);
                mk_c_forall(&mut a, 10, tu32, imp)
            };
            let bin_specs = [
                (2u32, BlockAluOp::I32Add),
                (3, BlockAluOp::I32Sub),
                (4, BlockAluOp::I32Mul),
                (5, BlockAluOp::I32Xor),
                (6, BlockAluOp::I32And),
            ];
            let mut cls = vec![cl_var, cl_lit];
            for (op_v, alu) in bin_specs {
                let op_t = mk_u32(&mut a, op_v);
                let e8 = mk_u32_add(&mut a, ve_l, u8);
                let me = a.mk_app(im, ve_l);
                let hb = mk_u32_le(&mut a, base, ve_l);
                let h0 = mk_u32_le(&mut a, ve_l, lim);
                let h1 = a.mk_eq_typed(tu32, me, op_t);
                let pl_t = mk_app3(&mut a, ip, vp_l, vm_l, vfl_l);
                let pr_t = mk_app3(&mut a, ip, vm_l, ve_l, vfr_l);
                let hyp = mk_c_and_many(&mut a, &[hb, h0, h1, pl_t, pr_t]);
                let flx = a.mk_app(vfl_l, vx_l);
                let frx = a.mk_app(vfr_l, vx_l);
                let op_res = mk_u32_op(&mut a, alu, flx, frx);
                let bf = mk_lam(&mut a, 15, tu32, op_res);
                let conc = mk_app3(&mut a, ip, vp_l, e8, bf);
                let imp = mk_c_imp(&mut a, hyp, conc);
                cls.push(mk_forall_many(
                    &mut a,
                    &[
                        (10, tu32),
                        (11, tu32),
                        (12, tu32),
                        (13, u32_u32),
                        (14, u32_u32),
                    ],
                    imp,
                ));
            }
            mk_c_and_many(&mut a, &cls)
        };
        let cl_unf_c = a.mk_eq_typed(b, lhs, rhs);

        let h_cl = mk_rpn_sem_closed_app(&mut a, im, ip);
        let h_s = mk_rpn_sem_app(&mut a, im, is_, ie, if_);
        let app = mk_app3(&mut a, ip, is_, ie, if_);
        let imp1 = mk_c_imp(&mut a, h_s, app);
        let inner = mk_forall_many(&mut a, &[(2, tu32), (3, tu32), (4, u32_u32)], imp1);
        let imp2 = mk_c_imp(&mut a, h_cl, inner);
        let ind_c = mk_forall_many(&mut a, &[(0, u32_u32), (1, rpn_pty)], imp2);
        (cl_unf_c, ind_c)
    };

    let mut tp = TheoryProof::new(&mut a);
    let mut ctx = SymCtx::new(&mut tp, *sem, k1_mod, k1_hash, 4)
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;

    // Discover func 1 loop head PC dynamically from entry block [0..?]
    let (_, entry_lift) = ctx.lift_of(1, 0);
    let holw_core::wasm::VmBlockTerm::Jump { target_pc: loop_pc } = entry_lift.term else {
        return Err(CoreError::Hol(HolError::InvalidHolb("k1 func1 entry must jump")));
    };
    let loop_pc_t = mk_u32(tp.arena_mut(), loop_pc);

    // Helper building the loop-segment postcondition `∃ s1. body(s1)` for `(s, end_tot, x, sp, end, f)`
    let mk_seg_conj = |a: &mut HolArena,
                       vs_in: TermId,
                       vs1: TermId,
                       vend_tot: TermId,
                       vx_in: TermId,
                       vsp: TermId,
                       vend_seg: TermId,
                       vf_seg: TermId|
     -> TermId {
        let r_s = mk_vm_run(a, h_lit, vs_in);
        let r_s1 = mk_vm_run(a, h_lit, vs1);
        let eq_run = a.mk_eq_typed(ts, r_s, r_s1);
        let d1 = mk_vm_done(a, vs1);
        let nd1 = a.mk_not(d1);
        let f1 = mk_vm_func(a, vs1);
        let eq_f1 = a.mk_eq_typed(tu32, f1, u1);
        let pc1 = mk_vm_pc(a, vs1);
        let eq_pc1 = a.mk_eq_typed(tu32, pc1, loop_pc_t);
        let ml1 = mk_vm_mem_len(a, vs1);
        let eq_ml1 = a.mk_eq_typed(tu32, ml1, u65536);
        let l0 = mk_vm_local(a, vs1, u0);
        let eq_l0 = a.mk_eq_typed(tu32, l0, vend_seg);
        let l1 = mk_vm_local(a, vs1, u1);
        let eq_l1 = a.mk_eq_typed(tu32, l1, vend_tot);
        let l2 = mk_vm_local(a, vs1, u2);
        let eq_l2 = a.mk_eq_typed(tu32, l2, vx_in);
        let sp4 = mk_u32_add(a, vsp, u4);
        let l3 = mk_vm_local(a, vs1, u3);
        let eq_l3 = a.mk_eq_typed(tu32, l3, sp4);
        let sp_le = mk_u32_le(a, vsp, u65532);
        let m_sp = mk_vm_mem32(a, vs1, vsp);
        let fx = a.mk_app(vf_seg, vx_in);
        let eq_val = a.mk_eq_typed(tu32, m_sp, fx);
        let pres = mk_mem_preserved_below_app(a, vs1, vs_in, vsp);
        mk_p_and_many(
            a,
            &[
                eq_run, nd1, eq_f1, eq_pc1, eq_ml1, eq_l0, eq_l1, eq_l2, eq_l3, sp_le, eq_val, pres,
            ],
        )
    };

    let mk_seg_hyp = |a: &mut HolArena,
                      vs_in: TermId,
                      vend_tot: TermId,
                      vx_in: TermId,
                      vsp: TermId,
                      vstart_seg: TermId,
                      vend_seg: TermId|
     -> TermId {
        let d = mk_vm_done(a, vs_in);
        let nd = a.mk_not(d);
        let f = mk_vm_func(a, vs_in);
        let eq_f = a.mk_eq_typed(tu32, f, u1);
        let pc = mk_vm_pc(a, vs_in);
        let eq_pc = a.mk_eq_typed(tu32, pc, loop_pc_t);
        let ml = mk_vm_mem_len(a, vs_in);
        let eq_ml = a.mk_eq_typed(tu32, ml, u65536);
        let l0 = mk_vm_local(a, vs_in, u0);
        let eq_l0 = a.mk_eq_typed(tu32, l0, vstart_seg);
        let l1 = mk_vm_local(a, vs_in, u1);
        let eq_l1 = a.mk_eq_typed(tu32, l1, vend_tot);
        let l2 = mk_vm_local(a, vs_in, u2);
        let eq_l2 = a.mk_eq_typed(tu32, l2, vx_in);
        let l3 = mk_vm_local(a, vs_in, u3);
        let eq_l3 = a.mk_eq_typed(tu32, l3, vsp);
        let sp_ge = mk_u32_le(a, u49152, vsp);
        let end_le = mk_u32_le(a, vend_seg, vend_tot);
        let pres_s0 = mk_mem_preserved_below_app(a, vs_in, vs0, u49152);
        let run_s = mk_vm_run(a, h_lit, vs_in);
        let ret_ok = mk_vm_ret_ok(a, run_s);
        mk_p_and_many(
            a,
            &[
                nd, eq_f, eq_pc, eq_ml, eq_l0, eq_l1, eq_l2, eq_l3, sp_ge, end_le, pres_s0, ret_ok,
            ],
        )
    };

    // Build induction predicate `P_eval : U32 -> U32 -> (U32 -> U32) -> Bool`
    let p_eval = {
        let a = tp.arena_mut();
        let (xs, xe, xf) = (a.mk_fvar(40, tu32), a.mk_fvar(41, tu32), a.mk_fvar(42, u32_u32));
        let (ys, yet, yx, ysp, ys1) = (
            a.mk_fvar(43, ts),
            a.mk_fvar(44, tu32),
            a.mk_fvar(45, tu32),
            a.mk_fvar(46, tu32),
            a.mk_fvar(47, ts),
        );
        let hyp = mk_seg_hyp(a, ys, yet, yx, ysp, xs, xe);
        let conj1 = mk_seg_conj(a, ys, ys1, yet, yx, ysp, xe, xf);
        let ex1 = a.mk_exists(47, ts, conj1, 48);
        let imp = a.mk_imp(hyp, ex1);
        let fa_sp = a.mk_forall(46, tu32, imp);
        let fa_x = a.mk_forall(45, tu32, fa_sp);
        let fa_et = a.mk_forall(44, tu32, fa_x);
        let fa_s = a.mk_forall(43, ts, fa_et);
        let s_le_e = mk_u32_le(a, xs, xe);
        let body = a.mk_and(s_le_e, fa_s);
        mk_lam_many(a, &[(40, tu32), (41, tu32), (42, u32_u32)], body)
    };

    let beta_p = |tp: &mut TheoryProof<'_>, a0: TermId, a1: TermId, a2: TermId| -> Step {
        let b1 = tp.beta(p_eval, a0);
        let (_, _, r1) = tp.arena().dest_eq(b1.concl).expect("b1");
        let ra1 = tp.refl(a1);
        let c1 = tp.mk_comb(b1, ra1);
        let b2 = tp.beta(r1, a1);
        let t2 = tp.trans(c1, b2);
        let (_, _, r2) = tp.arena().dest_eq(t2.concl).expect("b2");
        let ra2 = tp.refl(a2);
        let c2 = tp.mk_comb(t2, ra2);
        let b3 = tp.beta(r2, a2);
        tp.trans(c2, b3)
    };

    let r_cu = tp.ref_thm_concl(sem.rpn_sem_closed_unfold, cl_unf_c);
    let r_ind = tp.ref_thm_concl(sem.rpn_sem_ind, ind_c);

    let (vp_l, vm_l, ve_l, vfl_l, vfr_l, vx_l) = {
        let a = tp.arena_mut();
        (
            a.mk_fvar(10, tu32),
            a.mk_fvar(11, tu32),
            a.mk_fvar(12, tu32),
            a.mk_fvar(13, u32_u32),
            a.mk_fvar(14, u32_u32),
            a.mk_fvar(15, tu32),
        )
    };
    let (ys, yet, yx, ysp) = {
        let a = tp.arena_mut();
        (
            a.mk_fvar(43, ts),
            a.mk_fvar(44, tu32),
            a.mk_fvar(45, tu32),
            a.mk_fvar(46, tu32),
        )
    };
    let base_24576 = mk_u32(tp.arena_mut(), 24_576);
    let le_8_q2 = ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 8, 0x3FFF_FFFF);

    // Helper: from `pres_s0 : C_MEM_PRESERVED_BELOW s s0 49152` and `addr <= 49004` (so `addr < 49152` and `addr+4 <= 49152`),
    // prove `VM_MEM32 s addr = VM_MEM32 s0 addr`!
    let rpn_mem32_eq = |ctx: &SymCtx,
                        tp: &mut TheoryProof<'_>,
                        s_t: TermId,
                        addr_t: TermId,
                        addr_le_49004: Step,
                        pres_s0: Step|
     -> Step {
        let u49004 = mk_u32(tp.arena_mut(), 49_004);
        let lt_49004_49152 = ctx.alu_eval(tp, BlockAluOp::I32LtU, 49_004, 49_152);
        let addr_lt = ctx.le_lt_trans(tp, addr_t, u49004, u49152, addr_le_49004, lt_49004_49152);
        let addr4_le_49008 = add_const_le_lit(ctx, tp, addr_t, 49_004, 4, addr_le_49004);
        let u49008 = mk_u32(tp.arena_mut(), 49_008);
        let le_49008_49152 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 49_008, 49_152);
        let addr4 = mk_u32_add(tp.arena_mut(), addr_t, u4);
        let addr4_le = ctx.le_trans(tp, addr4, u49008, u49152, addr4_le_49008, le_49008_49152);
        let (_, p32) = ctx.dest_mem_pres(tp, s_t, vs0, u49152, pres_s0);
        let imp = tp.forall_elim(&ctx.pl.logic, p32, addr_t);
        let g = tp.conj(&ctx.pl.logic, addr_lt, addr4_le);
        tp.mp(&ctx.pl.logic, imp, g)
    };

    // Helper: construct an initial loop-head `SymState` for `func 1` at `s_in`
    let mk_loop_sym_state = |tp: &mut TheoryProof<'_>,
                             s_in: TermId,
                             items: &[Step]|
     -> SymState {
        let r_in = mk_vm_run(tp.arena_mut(), h_lit, s_in);
        let run_eq = tp.refl(r_in);
        let mut locals = vec![items[4], items[5], items[6], items[7]];
        for i in 4..7u32 {
            let it = mk_u32(tp.arena_mut(), i);
            let li = mk_vm_local(tp.arena_mut(), s_in, it);
            locals.push(tp.refl(li));
        }
        let mut globals = Vec::with_capacity(4);
        for g in 0..4u32 {
            let gt = mk_u32(tp.arena_mut(), g);
            let gg = mk_vm_global(tp.arena_mut(), s_in, gt);
            globals.push(tp.refl(gg));
        }
        SymState {
            s_var: s_in,
            func_idx: 1,
            pc: loop_pc,
            run_eq,
            ret_ok: items[11],
            ret_val_eq1: None,
            not_done: items[0],
            func_eq: items[1],
            pc_eq: items[2],
            mem_len_eq: items[3],
            fuel_lt: None,
            locals,
            globals,
            mem_state: s_in,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
            last_guards: Vec::new(),
        }
    };

    // Helper: prove `I32GeU(pos, yet) = 0` from `pos <= 49000` and `pos + 8 <= yet`
    let prove_loop_not_done = |ctx: &SymCtx,
                               tp: &mut TheoryProof<'_>,
                               pos_t: TermId,
                               pos_le_49000: Step,
                               pos8_le_et: Step|
     -> Step {
        let pos_q2 = le_q2_of_le_lit(ctx, tp, pos_t, 49_000, pos_le_49000);
        let pos_lt_pos8 = lt_add_pos(ctx, tp, pos_t, 8, pos_q2);
        let pos8 = mk_u32_add(tp.arena_mut(), pos_t, u8);
        let pos_lt_et = ctx.lt_le_trans(tp, pos_t, pos8, yet, pos_lt_pos8, pos8_le_et);
        ctx.ge_u_is0_of_lt(tp, pos_t, yet, pos_lt_et)
    };

    // Helper: prove `I32Eq(VM_MEM32 s pos, U32Lit(k)) = U32Lit(1 or 0)` from `VM_MEM32 s pos = U32Lit(op_v)`
    let eq_op_lit = |ctx: &SymCtx,
                     tp: &mut TheoryProof<'_>,
                     op_eq_lit: Step,
                     op_v: u32,
                     k_v: u32|
     -> Step {
        let eq_head = {
            let a = tp.arena_mut();
            let sc = a.mk_const0(CONST_WASM_STEP);
            let op = mk_u32(a, u32::from(BlockAluOp::I32Eq.opcode_byte()));
            a.mk_app(sc, op)
        };
        let kt = mk_u32(tp.arena_mut(), k_v);
        let rk = tp.refl(kt);
        let c1 = tp.app2_eq(eq_head, op_eq_lit, rk);
        let ev = ctx.alu_eval(tp, BlockAluOp::I32Eq, op_v, k_v);
        tp.trans(c1, ev)
    };

    // Helper: finish a leaf or binop jump back to `loop_pc`, packing the existential `∃ s1. seg_conj(s1)`
    let pack_leaf_existential = |ctx: &SymCtx,
                                 tp: &mut TheoryProof<'_>,
                                 st_end: &SymState,
                                 sp_le_65532: Step,
                                 val_eq_fx: Step,
                                 pres_sp: Step,
                                 end_seg: TermId,
                                 f_seg: TermId|
     -> Step {
        let conj_body_var = {
            let a = tp.arena_mut();
            let ys1 = a.mk_fvar(47, ts);
            mk_seg_conj(a, ys, ys1, yet, yx, ysp, end_seg, f_seg)
        };
        let th_conj = ctx.pl.p_and_many(
            tp,
            &[
                st_end.run_eq,
                st_end.not_done,
                st_end.func_eq,
                st_end.pc_eq,
                st_end.mem_len_eq,
                st_end.locals[0],
                st_end.locals[1],
                st_end.locals[2],
                st_end.locals[3],
                sp_le_65532,
                val_eq_fx,
                pres_sp,
            ],
        );
        ctx.pl.p_exists_intro(tp, 47, ts, conj_body_var, st_end.s_var, th_conj, 48)
    };

    // Helper: step 0 or more trailing Jump blocks (no stores) until reaching `loop_pc`.
    // Because `SymState` automatically composes `mem8_eq`/`mem32_eq` back to `stored_s`,
    // we lift `val_stored` and `pres_stored` ONCE upon reaching `loop_pc`!
    fn step_to_loop_cps<F>(
        ctx: &mut SymCtx,
        tp: &mut TheoryProof<'_>,
        st_cur: SymState,
        stored_s: TermId,
        loop_pc: u32,
        ysp: TermId,
        val_stored: Step,
        pres_stored: Step,
        ys: TermId,
        k: F,
    ) -> Step
    where
        F: FnOnce(&mut SymCtx, &mut TheoryProof<'_>, SymState, Step, Step) -> Step,
    {
        if st_cur.pc == loop_pc {
            let (v_end, p_end) = if let (Some(m8_e), Some(m32_e)) = (st_cur.mem8_eq, st_cur.mem32_eq) {
                let m32_sp = ctx.pl.p_forall_elim(tp, m32_e, ysp);
                let v = tp.trans(m32_sp, val_stored);
                let p_step = ctx.mem_pres_of_mem_eqs(tp, st_cur.s_var, stored_s, ysp, m8_e, m32_e);
                let p = ctx.mem_pres_trans_at(tp, st_cur.s_var, stored_s, ys, ysp, p_step, pres_stored);
                (v, p)
            } else {
                (val_stored, pres_stored)
            };
            return k(ctx, tp, st_cur, v_end, p_end);
        }
        ctx.step_jump_cps(tp, &st_cur, |ctx, tp, st_n| {
            step_to_loop_cps(ctx, tp, st_n, stored_s, loop_pc, ysp, val_stored, pres_stored, ys, k)
        })
    }

    // ---- Clause 0: PUSH_X (op == 0) ----
    let cl0 = {
        let p8 = mk_u32_add(tp.arena_mut(), vp_l, u8);
        let id_f = mk_lam(tp.arena_mut(), 15, tu32, vx_l);
        let hyp_cl = {
            let a = tp.arena_mut();
            let mp = a.mk_app(m32_s0, vp_l);
            let hb = mk_u32_le(a, base_24576, vp_l);
            let h0 = mk_u32_le(a, vp_l, u49000);
            let h1 = a.mk_eq_typed(tu32, mp, u0);
            mk_c_and_many(a, &[hb, h0, h1])
        };
        let a_hcl = tp.assume(hyp_cl);
        let _hb = tp.conj_l(&ctx.pl.logic, a_hcl);
        let r0 = tp.conj_r(&ctx.pl.logic, a_hcl);
        let h_p_le = tp.conj_l(&ctx.pl.logic, r0);
        let h_mp0 = tp.conj_r(&ctx.pl.logic, r0);

        let p_q2 = le_q2_of_le_lit(&ctx, &mut tp, vp_l, 49_000, h_p_le);
        let p_le_p8 = ctx.le_add_right(&mut tp, vp_l, u8, p_q2, le_8_q2);

        let seg_hyp_t = mk_seg_hyp(tp.arena_mut(), ys, yet, yx, ysp, vp_l, p8);
        let a_sh = tp.assume(seg_hyp_t);
        let sh = ctx.pl.p_and_split(&mut tp, a_sh, 12);
        let st0 = mk_loop_sym_state(&mut tp, ys, &sh);

        let ge0 = prove_loop_not_done(&ctx, &mut tp, vp_l, h_p_le, sh[9]);
        let le_49000_49004 = ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 49_000, 49_004);
        let u49004 = mk_u32(tp.arena_mut(), 49_004);
        let p_le_49004 = ctx.le_trans(&mut tp, vp_l, u49000, u49004, h_p_le, le_49000_49004);
        let m_eq_s0 = rpn_mem32_eq(&ctx, &mut tp, ys, vp_l, p_le_49004, sh[10]);
        let op_eq_0 = tp.trans(m_eq_s0, h_mp0); // VM_MEM32 ys vp_l = 0
        let eq0_is1 = eq_op_lit(&ctx, &mut tp, op_eq_0, 0, 0);
        let eq0_ne0 = {
            let lhs_t = tp.arena().dest_eq(eq0_is1.concl).expect("eq0").1;
            let eq0_0_t = tp.arena_mut().mk_eq_typed(tu32, lhs_t, u0);
            let a0 = tp.assume(eq0_0_t);
            let s1 = tp.sym(eq0_is1);
            let c10 = tp.trans(s1, a0);
            let neq10 = ctx.lit_neq(&mut tp, 1, 0);
            let cf = ctx.pl.p_not_elim(&mut tp, neq10, c10);
            ctx.pl.p_not_intro(&mut tp, eq0_0_t, cf)
        };

        let ex_step = ctx.step_branch_known_cps(&mut tp, &st0, false, ge0, |ctx, tp, st1| {
            // op == 0 block: taken!
            ctx.step_branch_known_cps(tp, &st1, true, eq0_ne0, |ctx, tp, st2| {
                // Store x at sp, sp += 4, ip += 8, jump to loop_pc (may be 1 or 2 Jump blocks)
                let finish = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, st_after_store: SymState| -> Step {
                    let si = st_after_store.last_store.expect("PUSH_X store");
                    let sp_le_65532 = *st_after_store.last_guards.last().expect("PUSH_X sp guard");
                    let sp_q2 = le_q2_of_le_lit(ctx, tp, ysp, 65_532, sp_le_65532);
                    let pres_sp = ctx.mem_pres_of_store_info(tp, st_after_store.s_var, si, sp_q2);
                    let pres_s0_sp = ctx.mem_pres_of_mem_eqs(
                        tp,
                        st2.s_var,
                        ys,
                        ysp,
                        st2.mem8_eq.expect("st2 m8"),
                        st2.mem32_eq.expect("st2 m32"),
                    );
                    let pres_full = ctx.mem_pres_trans_at(tp, st_after_store.s_var, st2.s_var, ys, ysp, pres_sp, pres_s0_sp);
                    let b_id = tp.beta(id_f, yx);
                    let b_id_s = tp.sym(b_id);
                    let val_fx = tp.trans(si.val_eq, b_id_s);
                    let stored_s = st_after_store.s_var;
                    step_to_loop_cps(
                        ctx,
                        tp,
                        st_after_store,
                        stored_s,
                        loop_pc,
                        ysp,
                        val_fx,
                        pres_full,
                        ys,
                        |ctx, tp, st_end, v_end, p_end| {
                            pack_leaf_existential(ctx, tp, &st_end, sp_le_65532, v_end, p_end, p8, id_f)
                        },
                    )
                };
                ctx.step_jump_cps(tp, &st2, |ctx, tp, st3| finish(ctx, tp, st3))
            })
        });

        let imp_sh = ctx.pl.p_imp_intro(&mut tp, seg_hyp_t, ex_step);
        let fa_sp = ctx.pl.p_forall_intro(&mut tp, 46, tu32, imp_sh);
        let fa_x = ctx.pl.p_forall_intro(&mut tp, 45, tu32, fa_sp);
        let fa_et = ctx.pl.p_forall_intro(&mut tp, 44, tu32, fa_x);
        let fa_s = ctx.pl.p_forall_intro(&mut tp, 43, ts, fa_et);
        let both = ctx.pl.p_and_intro(&mut tp, p_le_p8, fa_s);
        let bp = beta_p(&mut tp, vp_l, p8, id_f);
        let goal = tp.eq_mp_rev(bp, both);
        let imp = tp.disch(&ctx.pl.logic, hyp_cl, goal);
        tp.forall_intro(&ctx.pl.logic, 10, tu32, imp)
    };

    // ---- Clause 1: PUSH_CONST (op == 1) ----
    let cl1 = {
        let p4 = mk_u32_add(tp.arena_mut(), vp_l, u4);
        let p8 = mk_u32_add(tp.arena_mut(), vp_l, u8);
        let imm_t = tp.arena_mut().mk_app(m32_s0, p4);
        let c_f = mk_lam(tp.arena_mut(), 15, tu32, imm_t);
        let hyp_cl = {
            let a = tp.arena_mut();
            let mp = a.mk_app(m32_s0, vp_l);
            let hb = mk_u32_le(a, base_24576, vp_l);
            let h0 = mk_u32_le(a, vp_l, u49000);
            let h1 = a.mk_eq_typed(tu32, mp, u1);
            mk_c_and_many(a, &[hb, h0, h1])
        };
        let a_hcl = tp.assume(hyp_cl);
        let _hb = tp.conj_l(&ctx.pl.logic, a_hcl);
        let r0 = tp.conj_r(&ctx.pl.logic, a_hcl);
        let h_p_le = tp.conj_l(&ctx.pl.logic, r0);
        let h_mp1 = tp.conj_r(&ctx.pl.logic, r0);

        let p_q2 = le_q2_of_le_lit(&ctx, &mut tp, vp_l, 49_000, h_p_le);
        let p_le_p8 = ctx.le_add_right(&mut tp, vp_l, u8, p_q2, le_8_q2);

        let seg_hyp_t = mk_seg_hyp(tp.arena_mut(), ys, yet, yx, ysp, vp_l, p8);
        let a_sh = tp.assume(seg_hyp_t);
        let sh = ctx.pl.p_and_split(&mut tp, a_sh, 12);
        let st0 = mk_loop_sym_state(&mut tp, ys, &sh);

        let ge0 = prove_loop_not_done(&ctx, &mut tp, vp_l, h_p_le, sh[9]);
        let le_49000_49004 = ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 49_000, 49_004);
        let u49004 = mk_u32(tp.arena_mut(), 49_004);
        let p_le_49004 = ctx.le_trans(&mut tp, vp_l, u49000, u49004, h_p_le, le_49000_49004);
        let m_eq_s0 = rpn_mem32_eq(&ctx, &mut tp, ys, vp_l, p_le_49004, sh[10]);
        let op_eq_1 = tp.trans(m_eq_s0, h_mp1);
        let eq0_is0 = eq_op_lit(&ctx, &mut tp, op_eq_1, 1, 0);

        let p4_le_49004 = add_const_le_lit(&ctx, &mut tp, vp_l, 49_000, 4, h_p_le);
        let imm_eq_s0 = rpn_mem32_eq(&ctx, &mut tp, ys, p4, p4_le_49004, sh[10]);

        let ex_step = ctx.step_branch_known_cps(&mut tp, &st0, false, ge0, |ctx, tp, st1| {
            // op == 0 -> fallthrough!
            ctx.step_branch_known_cps(tp, &st1, false, eq0_is0, |ctx, tp, mut st2| {
                // Rewrite local 4 (op) = 1 so `op == 1` folds automatically!
                st2.locals[4] = tp.trans(st2.locals[4], op_eq_1);
                ctx.step_branch_split_cps(
                    tp,
                    &st2,
                    |ctx, tp, st3, _| {
                        ctx.step_jump_cps(tp, &st3, |ctx, tp, st4| {
                            let si = st4.last_store.expect("PUSH_CONST store");
                            let sp_le_65532 = *st4.last_guards.last().expect("PUSH_CONST sp guard");
                            let sp_q2 = le_q2_of_le_lit(ctx, tp, ysp, 65_532, sp_le_65532);
                            let pres_sp = ctx.mem_pres_of_store_info(tp, st4.s_var, si, sp_q2);
                            let pres_pre = ctx.mem_pres_of_mem_eqs(
                                tp,
                                st3.s_var,
                                ys,
                                ysp,
                                st3.mem8_eq.expect("st3 m8"),
                                st3.mem32_eq.expect("st3 m32"),
                            );
                            let pres_full = ctx.mem_pres_trans_at(tp, st4.s_var, st3.s_var, ys, ysp, pres_sp, pres_pre);
                            let val_s0 = tp.trans(si.val_eq, imm_eq_s0);
                            let b_cf = tp.beta(c_f, yx);
                            let b_cf_s = tp.sym(b_cf);
                            let val_fx = tp.trans(val_s0, b_cf_s);
                            let stored_s = st4.s_var;
                            step_to_loop_cps(
                                ctx,
                                tp,
                                st4,
                                stored_s,
                                loop_pc,
                                ysp,
                                val_fx,
                                pres_full,
                                ys,
                                |ctx, tp, st_end, v_end, p_end| {
                                    pack_leaf_existential(ctx, tp, &st_end, sp_le_65532, v_end, p_end, p8, c_f)
                                },
                            )
                        })
                    },
                    |_, _, _, _| unreachable!("op==1 folded concretely"),
                )
            })
        });

        let imp_sh = ctx.pl.p_imp_intro(&mut tp, seg_hyp_t, ex_step);
        let fa_sp = ctx.pl.p_forall_intro(&mut tp, 46, tu32, imp_sh);
        let fa_x = ctx.pl.p_forall_intro(&mut tp, 45, tu32, fa_sp);
        let fa_et = ctx.pl.p_forall_intro(&mut tp, 44, tu32, fa_x);
        let fa_s = ctx.pl.p_forall_intro(&mut tp, 43, ts, fa_et);
        let both = ctx.pl.p_and_intro(&mut tp, p_le_p8, fa_s);
        let bp = beta_p(&mut tp, vp_l, p8, c_f);
        let goal = tp.eq_mp_rev(bp, both);
        let imp = tp.disch(&ctx.pl.logic, hyp_cl, goal);
        tp.forall_intro(&ctx.pl.logic, 10, tu32, imp)
    };

    // ---- Clauses 2..6: Binary ops (2=ADD, 3=SUB, 4=MUL, 5=XOR, 6=AND) ----
    let bin_specs = [
        (2u32, BlockAluOp::I32Add),
        (3, BlockAluOp::I32Sub),
        (4, BlockAluOp::I32Mul),
        (5, BlockAluOp::I32Xor),
        (6, BlockAluOp::I32And),
    ];
    let mut cls = vec![cl0, cl1];
    for (op_v, alu) in bin_specs {
        let e8 = mk_u32_add(tp.arena_mut(), ve_l, u8);
        let bf = {
            let a = tp.arena_mut();
            let flx = a.mk_app(vfl_l, vx_l);
            let frx = a.mk_app(vfr_l, vx_l);
            let op_res = mk_u32_op(a, alu, flx, frx);
            mk_lam(a, 15, tu32, op_res)
        };
        let hyp_cl = {
            let a = tp.arena_mut();
            let op_t = mk_u32(a, op_v);
            let me = a.mk_app(m32_s0, ve_l);
            let hb = mk_u32_le(a, base_24576, ve_l);
            let h0 = mk_u32_le(a, ve_l, u49000);
            let h1 = a.mk_eq_typed(tu32, me, op_t);
            let pl_t = mk_app3(a, p_eval, vp_l, vm_l, vfl_l);
            let pr_t = mk_app3(a, p_eval, vm_l, ve_l, vfr_l);
            mk_c_and_many(a, &[hb, h0, h1, pl_t, pr_t])
        };
        let a_hcl = tp.assume(hyp_cl);
        let _hb = tp.conj_l(&ctx.pl.logic, a_hcl);
        let r0 = tp.conj_r(&ctx.pl.logic, a_hcl);
        let h_e_le = tp.conj_l(&ctx.pl.logic, r0);
        let r1 = tp.conj_r(&ctx.pl.logic, r0);
        let h_me_op = tp.conj_l(&ctx.pl.logic, r1);
        let r2 = tp.conj_r(&ctx.pl.logic, r1);
        let p_left_raw = tp.conj_l(&ctx.pl.logic, r2);
        let p_right_raw = tp.conj_r(&ctx.pl.logic, r2);

        let bp_l = beta_p(&mut tp, vp_l, vm_l, vfl_l);
        let p_left = tp.eq_mp(bp_l, p_left_raw);
        let s_le_m = ctx.pl.p_and_l(&mut tp, p_left);
        let ih_l = ctx.pl.p_and_r(&mut tp, p_left);

        let bp_r = beta_p(&mut tp, vm_l, ve_l, vfr_l);
        let p_right = tp.eq_mp(bp_r, p_right_raw);
        let m_le_e = ctx.pl.p_and_l(&mut tp, p_right);
        let ih_r = ctx.pl.p_and_r(&mut tp, p_right);

        let e_q2 = le_q2_of_le_lit(&ctx, &mut tp, ve_l, 49_000, h_e_le);
        let e_le_e8 = ctx.le_add_right(&mut tp, ve_l, u8, e_q2, le_8_q2);
        let s_le_e = ctx.le_trans(&mut tp, vp_l, vm_l, ve_l, s_le_m, m_le_e);
        let s_le_e8 = ctx.le_trans(&mut tp, vp_l, ve_l, e8, s_le_e, e_le_e8);

        let seg_hyp_t = mk_seg_hyp(tp.arena_mut(), ys, yet, yx, ysp, vp_l, e8);
        let a_sh = tp.assume(seg_hyp_t);
        let sh = ctx.pl.p_and_split(&mut tp, a_sh, 12);

        // Bounds: e <= e8 <= yet, m <= e <= yet
        let e_le_et = ctx.le_trans(&mut tp, ve_l, e8, yet, e_le_e8, sh[9]);
        let m_le_et = ctx.le_trans(&mut tp, vm_l, ve_l, yet, m_le_e, e_le_et);

        // Fire IH_l at (ys, yet, yx, ysp)
        let hyp_l = ctx.pl.p_and_many(
            &mut tp,
            &[
                sh[0], sh[1], sh[2], sh[3], sh[4], sh[5], sh[6], sh[7], sh[8], m_le_et, sh[10],
                sh[11],
            ],
        );
        let ihl_inst = ctx.pl.p_forall_elim_many(&mut tp, ih_l, &[ys, yet, yx, ysp]);
        let ex_s1 = ctx.pl.p_imp_elim(&mut tp, ihl_inst, hyp_l);

        let s1_fv = ctx.fresh_fv();
        let s1_t = tp.arena_mut().mk_fvar(s1_fv, ts);
        let conj_s1_t = mk_seg_conj(tp.arena_mut(), ys, s1_t, yet, yx, ysp, vm_l, vfl_l);
        let a_s1 = tp.assume(conj_s1_t);
        let i1 = ctx.pl.p_and_split(&mut tp, a_s1, 12);
        // i1: 0=run_eq(ys,s1), 1=nd1, 2=f1, 3=pc1, 4=ml1, 5=l0=vm_l, 6=l1=yet, 7=l2=yx, 8=l3=sp+4, 9=sp<=65532, 10=mem32[s1,sp]=fl x, 11=pres(s1,ys,sp)

        let sp4 = mk_u32_add(tp.arena_mut(), ysp, u4);
        let sp_q2 = le_q2_of_le_lit(&ctx, &mut tp, ysp, 65_532, i1[9]);
        let le_4_q2 = ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 4, 0x3FFF_FFFF);
        let sp_le_sp4 = ctx.le_add_right(&mut tp, ysp, u4, sp_q2, le_4_q2);
        let sp4_ge_49152 = ctx.le_trans(&mut tp, u49152, ysp, sp4, sh[8], sp_le_sp4);

        let pres_s1_ys_49152 = ctx.mem_pres_mono_at(&mut tp, s1_t, ys, u49152, ysp, sh[8], i1[11]);
        let pres_s1_s0 = ctx.mem_pres_trans_at(&mut tp, s1_t, ys, vs0, u49152, pres_s1_ys_49152, sh[10]);

        let ret_ok_s1 = {
            let ctx_ok = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let p = mk_vm_ret_ok(a, v);
                mk_lam(a, 30, ts, p)
            };
            let rw = tp.rewrite_ctx(ctx_ok, i1[0]);
            tp.eq_mp(rw, sh[11])
        };

        // Fire IH_r at (s1, yet, yx, sp + 4)
        let hyp_r = ctx.pl.p_and_many(
            &mut tp,
            &[
                i1[1], i1[2], i1[3], i1[4], i1[5], i1[6], i1[7], i1[8], sp4_ge_49152, e_le_et,
                pres_s1_s0, ret_ok_s1,
            ],
        );
        let ihr_inst = ctx.pl.p_forall_elim_many(&mut tp, ih_r, &[s1_t, yet, yx, sp4]);
        let ex_s2 = ctx.pl.p_imp_elim(&mut tp, ihr_inst, hyp_r);

        let s2_fv = ctx.fresh_fv();
        let s2_t = tp.arena_mut().mk_fvar(s2_fv, ts);
        let conj_s2_t = mk_seg_conj(tp.arena_mut(), s1_t, s2_t, yet, yx, sp4, ve_l, vfr_l);
        let a_s2 = tp.assume(conj_s2_t);
        let i2 = ctx.pl.p_and_split(&mut tp, a_s2, 12);
        // i2: 0=run_eq(s1,s2), ..., 5=l0=ve_l, 8=l3=(sp+4)+4, 9=sp+4<=65532, 10=mem32[s2,sp+4]=fr x, 11=pres(s2,s1,sp+4)

        let run_ys_s2 = tp.trans(i1[0], i2[0]);
        let ret_ok_s2 = {
            let ctx_ok = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let p = mk_vm_ret_ok(a, v);
                mk_lam(a, 30, ts, p)
            };
            let rw = tp.rewrite_ctx(ctx_ok, i2[0]);
            tp.eq_mp(rw, ret_ok_s1)
        };

        // mem32[s2, sp] = mem32[s1, sp] = fl x (from pres(s2, s1, sp+4), sp < sp+4, sp+4 <= sp+4)
        let sp_lt_sp4 = lt_add_pos(&ctx, &mut tp, ysp, 4, sp_q2);
        let sp4_le_sp4 = ctx.le_refl(&mut tp, sp4);
        let (_, p32_s2_s1) = ctx.dest_mem_pres(&mut tp, s2_t, s1_t, sp4, i2[11]);
        let imp_sp = tp.forall_elim(&ctx.pl.logic, p32_s2_s1, ysp);
        let g_sp = tp.conj(&ctx.pl.logic, sp_lt_sp4, sp4_le_sp4);
        let m_s2_s1_sp = tp.mp(&ctx.pl.logic, imp_sp, g_sp);
        let lhs_val_eq = tp.trans(m_s2_s1_sp, i1[10]); // VM_MEM32 s2 sp = fl x
        let rhs_val_eq = i2[10]; // VM_MEM32 s2 (sp + 4) = fr x

        // pres(s2, ys, sp) and pres(s2, s0, 49152)
        let pres_s2_s1_sp = ctx.mem_pres_mono_at(&mut tp, s2_t, s1_t, ysp, sp4, sp_le_sp4, i2[11]);
        let pres_s2_ys_sp = ctx.mem_pres_trans_at(&mut tp, s2_t, s1_t, ys, ysp, pres_s2_s1_sp, i1[11]);
        let pres_s2_ys_49152 = ctx.mem_pres_mono_at(&mut tp, s2_t, ys, u49152, ysp, sh[8], pres_s2_ys_sp);
        let pres_s2_s0 = ctx.mem_pres_trans_at(&mut tp, s2_t, ys, vs0, u49152, pres_s2_ys_49152, sh[10]);

        // Build SymState at s2 (loop_pc)
        let st_s2 = {
            let mut locals = vec![i2[5], i2[6], i2[7], i2[8]];
            for i in 4..7u32 {
                let it = mk_u32(tp.arena_mut(), i);
                let li = mk_vm_local(tp.arena_mut(), s2_t, it);
                locals.push(tp.refl(li));
            }
            let mut globals = Vec::with_capacity(4);
            for g in 0..4u32 {
                let gt = mk_u32(tp.arena_mut(), g);
                let gg = mk_vm_global(tp.arena_mut(), s2_t, gt);
                globals.push(tp.refl(gg));
            }
            SymState {
                s_var: s2_t,
                func_idx: 1,
                pc: loop_pc,
                run_eq: run_ys_s2,
                ret_ok: ret_ok_s2,
                ret_val_eq1: None,
                not_done: i2[1],
                func_eq: i2[2],
                pc_eq: i2[3],
                mem_len_eq: i2[4],
                fuel_lt: None,
                locals,
                globals,
                mem_state: s2_t,
                mem8_eq: None,
                mem32_eq: None,
                last_store: None,
                last_guards: Vec::new(),
            }
        };

        let ge0_e = prove_loop_not_done(&ctx, &mut tp, ve_l, h_e_le, sh[9]);
        let le_49000_49004 = ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 49_000, 49_004);
        let u49004 = mk_u32(tp.arena_mut(), 49_004);
        let e_le_49004 = ctx.le_trans(&mut tp, ve_l, u49000, u49004, h_e_le, le_49000_49004);
        let me_eq_s0 = rpn_mem32_eq(&ctx, &mut tp, s2_t, ve_l, e_le_49004, pres_s2_s0);
        let op_eq_lit = tp.trans(me_eq_s0, h_me_op);
        let eq0_is0 = eq_op_lit(&ctx, &mut tp, op_eq_lit, op_v, 0);

        // Step from s2 through loop head -> op!=0 -> op!=1 -> binop pop -> op dispatch -> store -> loop_pc!
        // Because op is rewritten to concrete U32Lit(op_v), every subsequent `if (op == k)` folds with ZERO splitting!
        let step_concrete_branch = |ctx: &mut SymCtx,
                                    tp: &mut TheoryProof<'_>,
                                    st: &SymState,
                                    expect_taken: bool,
                                    k: Box<dyn FnOnce(&mut SymCtx, &mut TheoryProof<'_>, SymState) -> Step>|
         -> Step {
            if expect_taken {
                ctx.step_branch_split_cps(
                    tp,
                    st,
                    |ctx, tp, st_n, _| k(ctx, tp, st_n),
                    |_, _, _, _| unreachable!("expected concrete taken"),
                )
            } else {
                ctx.step_branch_split_cps(
                    tp,
                    st,
                    |_, _, _, _| unreachable!("expected concrete fallthrough"),
                    |ctx, tp, st_n, _| k(ctx, tp, st_n),
                )
            }
        };

        let finish_after_bin_store = |ctx: &mut SymCtx,
                                      tp: &mut TheoryProof<'_>,
                                      st_before_store: &SymState,
                                      st_stored: SymState|
         -> Step {
            let si = st_stored.last_store.expect("binop store");
            // si.val_eq : VM_MEM32 st_stored sp = op(lhs_raw, rhs_raw)
            // Rewrite lhs_raw = fl x and rhs_raw = fr x!
            let op_head = {
                let a = tp.arena_mut();
                let sc = a.mk_const0(CONST_WASM_STEP);
                let op_t = mk_u32(a, u32::from(alu.opcode_byte()));
                a.mk_app(sc, op_t)
            };
            let op_rw = tp.app2_eq(op_head, lhs_val_eq, rhs_val_eq);
            let val_op_f = tp.trans(si.val_eq, op_rw);
            let b_bf = tp.beta(bf, yx);
            let b_bf_s = tp.sym(b_bf);
            let val_fx = tp.trans(val_op_f, b_bf_s);

            let pres_store = ctx.mem_pres_of_store_info(tp, st_stored.s_var, si, sp_q2);
            let pres_pre = ctx.mem_pres_of_mem_eqs(
                tp,
                st_before_store.s_var,
                s2_t,
                ysp,
                st_before_store.mem8_eq.expect("pre m8"),
                st_before_store.mem32_eq.expect("pre m32"),
            );
            let pres_st_s2 = ctx.mem_pres_trans_at(tp, st_stored.s_var, st_before_store.s_var, s2_t, ysp, pres_store, pres_pre);
            let pres_st_ys = ctx.mem_pres_trans_at(tp, st_stored.s_var, s2_t, ys, ysp, pres_st_s2, pres_s2_ys_sp);

            let stored_s = st_stored.s_var;
            step_to_loop_cps(
                ctx,
                tp,
                st_stored,
                stored_s,
                loop_pc,
                ysp,
                val_fx,
                pres_st_ys,
                ys,
                |ctx, tp, st_end, v_end, p_end| {
                    pack_leaf_existential(ctx, tp, &st_end, i1[9], v_end, p_end, e8, bf)
                },
            )
        };

        // Sequence of op checks in `func 1`: `op == 1` (false), then `op == 2`, `op == 4`, `op == 3`, `op == 5` (else `op == 6`)
        let ex_step = ctx.step_branch_known_cps(&mut tp, &st_s2, false, ge0_e, |ctx, tp, st1| {
            ctx.step_branch_known_cps(tp, &st1, false, eq0_is0, |ctx, tp, mut st2| {
                st2.locals[4] = tp.trans(st2.locals[4], op_eq_lit);
                // op == 1 -> false
                step_concrete_branch(
                    ctx,
                    tp,
                    &st2,
                    false,
                    Box::new(|ctx, tp, st3| {
                        // op == 2 (ADD)
                        step_concrete_branch(
                            ctx,
                            tp,
                            &st3,
                            op_v == 2,
                            Box::new(|ctx, tp, st4| {
                                if op_v == 2 {
                                    ctx.step_jump_cps(tp, &st4, |ctx, tp, st5| {
                                        finish_after_bin_store(ctx, tp, &st4, st5)
                                    })
                                } else {
                                    // op == 4 (MUL)
                                    step_concrete_branch(
                                        ctx,
                                        tp,
                                        &st4,
                                        op_v == 4,
                                        Box::new(|ctx, tp, st5| {
                                            if op_v == 4 {
                                                ctx.step_jump_cps(tp, &st5, |ctx, tp, st6| {
                                                    finish_after_bin_store(ctx, tp, &st5, st6)
                                                })
                                            } else {
                                                // op == 3 (SUB)
                                                step_concrete_branch(
                                                    ctx,
                                                    tp,
                                                    &st5,
                                                    op_v == 3,
                                                    Box::new(|ctx, tp, st6| {
                                                        if op_v == 3 {
                                                            ctx.step_jump_cps(tp, &st6, |ctx, tp, st7| {
                                                                finish_after_bin_store(ctx, tp, &st6, st7)
                                                            })
                                                        } else {
                                                            // op == 5 (XOR) vs else (AND=6)
                                                            step_concrete_branch(
                                                                ctx,
                                                                tp,
                                                                &st6,
                                                                op_v == 5,
                                                                Box::new(|ctx, tp, st7| {
                                                                    ctx.step_jump_cps(tp, &st7, |ctx, tp, st8| {
                                                                        finish_after_bin_store(ctx, tp, &st7, st8)
                                                                    })
                                                                }),
                                                            )
                                                        }
                                                    }),
                                                )
                                            }
                                        }),
                                    )
                                }
                            }),
                        )
                    }),
                )
            })
        });

        let ex_after_s2 = ctx.pl.p_exists_elim(&mut tp, ex_s2, s2_fv, ts, conj_s2_t, ex_step);
        let ex_after_s1 = ctx.pl.p_exists_elim(&mut tp, ex_s1, s1_fv, ts, conj_s1_t, ex_after_s2);
        let imp_sh = ctx.pl.p_imp_intro(&mut tp, seg_hyp_t, ex_after_s1);
        let fa_sp = ctx.pl.p_forall_intro(&mut tp, 46, tu32, imp_sh);
        let fa_x = ctx.pl.p_forall_intro(&mut tp, 45, tu32, fa_sp);
        let fa_et = ctx.pl.p_forall_intro(&mut tp, 44, tu32, fa_x);
        let fa_s = ctx.pl.p_forall_intro(&mut tp, 43, ts, fa_et);
        let both = ctx.pl.p_and_intro(&mut tp, s_le_e8, fa_s);
        let bp = beta_p(&mut tp, vp_l, e8, bf);
        let goal = tp.eq_mp_rev(bp, both);
        let imp = tp.disch(&ctx.pl.logic, hyp_cl, goal);
        cls.push(tp.forall_intro_many(
            &ctx.pl.logic,
            &[
                (10, tu32),
                (11, tu32),
                (12, tu32),
                (13, u32_u32),
                (14, u32_u32),
            ],
            imp,
        ));
    }

    // Close `C_RPN_SEM_CLOSED (VM_MEM32 s0) P_eval` and fire `rpn_sem_ind`!
    let mut closed_body = cls[6];
    for &c in cls[..6].iter().rev() {
        closed_body = tp.conj(&ctx.pl.logic, c, closed_body);
    }
    let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, m32_s0), (1, rpn_pty, p_eval)]);
    let closed_th = tp.eq_mp_rev(u_cl, closed_body);
    let ind_inst = tp.forall_elim_many(&ctx.pl.logic, r_ind, &[m32_s0, p_eval]);
    let all_sef = tp.mp(&ctx.pl.logic, ind_inst, closed_th);

    // ---- Wrap func 1 entry [0..loop_pc] and exit [loop_pc -> Return] ----
    let full_hyp_t = {
        let a = tp.arena_mut();
        let run_s0 = mk_vm_run(a, h_lit, vs0);
        let h_rpn = mk_rpn_sem_app(a, m32_s0, vstart, vend, vf);
        let d0 = mk_vm_done(a, vs0);
        let h_nd = a.mk_not(d0);
        let f0 = mk_vm_func(a, vs0);
        let h_f = a.mk_eq_typed(tu32, f0, u1);
        let p0 = mk_vm_pc(a, vs0);
        let h_p = a.mk_eq_typed(tu32, p0, u0);
        let ml0 = mk_vm_mem_len(a, vs0);
        let h_ml = a.mk_eq_typed(tu32, ml0, u65536);
        let l0 = mk_vm_local(a, vs0, u0);
        let h_l0 = a.mk_eq_typed(tu32, l0, vstart);
        let l1 = mk_vm_local(a, vs0, u1);
        let h_l1 = a.mk_eq_typed(tu32, l1, vend);
        let l2 = mk_vm_local(a, vs0, u2);
        let h_l2 = a.mk_eq_typed(tu32, l2, vx);
        let h_ok = mk_vm_ret_ok(a, run_s0);
        mk_p_and_many(a, &[h_rpn, h_nd, h_f, h_p, h_ml, h_l0, h_l1, h_l2, h_ok])
    };
    let a_fh = tp.assume(full_hyp_t);
    let fh = ctx.pl.p_and_split(&mut tp, a_fh, 9);

    let imp_sef = tp.forall_elim_many(&ctx.pl.logic, all_sef, &[vstart, vend, vf]);
    let p_sef_raw = tp.mp(&ctx.pl.logic, imp_sef, fh[0]);
    let bp_sef = beta_p(&mut tp, vstart, vend, vf);
    let p_sef = tp.eq_mp(bp_sef, p_sef_raw);
    let seg_spec = ctx.pl.p_and_r(&mut tp, p_sef);

    let st_entry = {
        let r0 = mk_vm_run(tp.arena_mut(), h_lit, vs0);
        let mut locals = vec![fh[5], fh[6], fh[7]];
        for i in 3..7u32 {
            let it = mk_u32(tp.arena_mut(), i);
            let li = mk_vm_local(tp.arena_mut(), vs0, it);
            locals.push(tp.refl(li));
        }
        let mut globals = Vec::with_capacity(4);
        for g in 0..4u32 {
            let gt = mk_u32(tp.arena_mut(), g);
            let gg = mk_vm_global(tp.arena_mut(), vs0, gt);
            globals.push(tp.refl(gg));
        }
        SymState {
            s_var: vs0,
            func_idx: 1,
            pc: 0,
            run_eq: tp.refl(r0),
            ret_ok: fh[8],
            ret_val_eq1: None,
            not_done: fh[1],
            func_eq: fh[2],
            pc_eq: fh[3],
            mem_len_eq: fh[4],
            fuel_lt: None,
            locals,
            globals,
            mem_state: vs0,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
            last_guards: Vec::new(),
        }
    };

    let goal_step = ctx.step_jump_cps(&mut tp, &st_entry, |ctx, tp, st_loop| {
        let le_49152 = ctx.le_refl(tp, u49152);
        let le_end = ctx.le_refl(tp, vend);
        let pres_loop = ctx.mem_pres_of_mem_eqs(
            tp,
            st_loop.s_var,
            vs0,
            u49152,
            st_loop.mem8_eq.expect("loop m8"),
            st_loop.mem32_eq.expect("loop m32"),
        );
        let hyp_seg = ctx.pl.p_and_many(
            tp,
            &[
                st_loop.not_done,
                st_loop.func_eq,
                st_loop.pc_eq,
                st_loop.mem_len_eq,
                st_loop.locals[0],
                st_loop.locals[1],
                st_loop.locals[2],
                st_loop.locals[3],
                le_49152,
                le_end,
                pres_loop,
                st_loop.ret_ok,
            ],
        );
        let inst_seg = ctx
            .pl
            .p_forall_elim_many(tp, seg_spec, &[st_loop.s_var, vend, vx, u49152]);
        let ex_end = ctx.pl.p_imp_elim(tp, inst_seg, hyp_seg);

        let se_fv = ctx.fresh_fv();
        let se_t = tp.arena_mut().mk_fvar(se_fv, ts);
        let conj_se_t = mk_seg_conj(tp.arena_mut(), st_loop.s_var, se_t, vend, vx, u49152, vend, vf);
        let a_se = tp.assume(conj_se_t);
        let ie = ctx.pl.p_and_split(tp, a_se, 12);

        let run_s0_se = tp.trans(st_loop.run_eq, ie[0]);
        let ret_ok_se = {
            let ctx_ok = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let p = mk_vm_ret_ok(a, v);
                mk_lam(a, 30, ts, p)
            };
            let rw = tp.rewrite_ctx(ctx_ok, ie[0]);
            tp.eq_mp(rw, st_loop.ret_ok)
        };
        let pres_se_s0 = ctx.mem_pres_trans_at(tp, se_t, st_loop.s_var, vs0, u49152, ie[11], pres_loop);

        let st_se = {
            let mut locals = vec![ie[5], ie[6], ie[7], ie[8]];
            for i in 4..7u32 {
                let it = mk_u32(tp.arena_mut(), i);
                let li = mk_vm_local(tp.arena_mut(), se_t, it);
                locals.push(tp.refl(li));
            }
            let mut globals = Vec::with_capacity(4);
            for g in 0..4u32 {
                let gt = mk_u32(tp.arena_mut(), g);
                let gg = mk_vm_global(tp.arena_mut(), se_t, gt);
                globals.push(tp.refl(gg));
            }
            SymState {
                s_var: se_t,
                func_idx: 1,
                pc: loop_pc,
                run_eq: run_s0_se,
                ret_ok: ret_ok_se,
                ret_val_eq1: None,
                not_done: ie[1],
                func_eq: ie[2],
                pc_eq: ie[3],
                mem_len_eq: ie[4],
                fuel_lt: None,
                locals,
                globals,
                mem_state: se_t,
                mem8_eq: None,
                mem32_eq: None,
                last_store: None,
                last_guards: Vec::new(),
            }
        };

        // Loop head at end >= end -> taken!
        let ge_ne0 = ctx.ge_u_ne0_of_le(tp, vend, vend, le_end);
        let final_th = ctx.step_branch_known_cps(tp, &st_se, true, ge_ne0, |ctx, tp, st_ret| {
            let ret = ctx.step_return_sound(tp, &st_ret);
            // ret.val_eq : VM_RET_VAL (VM_RUN k1 st_ret) = VM_MEM32 se_t 49152
            let val_fx = tp.trans(ret.val_eq, ie[10]); // VM_RET_VAL (VM_RUN k1 st_ret) = f x
            let r_s0_eq_r_ret = st_ret.run_eq;
            let rv_head = tp.arena_mut().mk_const0(holw_core::hol::CONST_VM_RET_VAL);
            let rv_rw = tp.app_eq(rv_head, r_s0_eq_r_ret);
            let val_s0_fx = tp.trans(rv_rw, val_fx);

            let run_ret = mk_vm_run(tp.arena_mut(), h_lit, st_ret.s_var);
            let pres_ret_se = ctx.mem_pres_of_mem_eqs(
                tp,
                run_ret,
                se_t,
                u49152,
                ret.mem8_eq.expect("ret m8"),
                ret.mem32_eq.expect("ret m32"),
            );
            let pres_ret_s0 = ctx.mem_pres_trans_at(tp, run_ret, se_t, vs0, u49152, pres_ret_se, pres_se_s0);
            // Rewrite run_ret -> VM_RUN k1 vs0 using sym(r_s0_eq_r_ret)
            let r_eq_s = tp.sym(r_s0_eq_r_ret);
            let pres_ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let p = mk_mem_preserved_below_app(a, v, vs0, u49152);
                mk_lam(a, 30, ts, p)
            };
            let rw_p = tp.rewrite_ctx(pres_ctx, r_eq_s);
            let pres_s0_final = tp.eq_mp(rw_p, pres_ret_s0);
            ctx.pl.p_and_intro(tp, val_s0_fx, pres_s0_final)
        });
        ctx.pl.p_exists_elim(tp, ex_end, se_fv, ts, conj_se_t, final_th)
    });

    let imp = ctx.pl.p_imp_intro(&mut tp, full_hyp_t, goal_step);
    let f4 = ctx.pl.p_forall_intro(&mut tp, 4, u32_u32, imp);
    let f3 = ctx.pl.p_forall_intro(&mut tp, 3, tu32, f4);
    let f2 = ctx.pl.p_forall_intro(&mut tp, 2, tu32, f3);
    let f1 = ctx.pl.p_forall_intro(&mut tp, 1, tu32, f2);
    let _f0 = ctx.pl.p_forall_intro(&mut tp, 0, ts, f1);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

// ============================================================================
// Part 2: `admit_k1_compile_sound` — `$compile` (func 0) Soundness by `VmFuelInd`
// ============================================================================

/// Builds the conclusion term of `k1_compile_sound`:
/// ```text
/// ∀ phi s.
///   (~VM_DONE s /\ VM_FUNC s = 0 /\ VM_PC s = 0 /\ VM_MEM_LEN s = 65536 /\
///    VM_RET_OK (VM_RUN k1 s) /\ VM_RET_VAL (VM_RUN k1 s) = 1 /\
///    VM_GLOBAL s 1 = 40 + BYTES_LEN phi /\
///    BYTES_LEN phi <=u 24536 /\
///    40 <=u VM_GLOBAL s 0 /\ VM_GLOBAL s 0 <=u 40 + BYTES_LEN phi /\
///    24576 <=u VM_GLOBAL s 2 /\
///    (∀i. i <u BYTES_LEN phi ==> VM_MEM8 s (40 + i) = BYTES_GET8 phi i) /\
///    (∀i. (i <u BYTES_LEN phi /\ i + 4 <=u BYTES_LEN phi) ==> VM_MEM32 s (40 + i) = BYTES_GET32 phi i))
///   ==>
///   ∃ f : U32 -> U32.
///     40 <=u VM_GLOBAL (VM_RUN k1 s) 0 /\
///     VM_GLOBAL (VM_RUN k1 s) 0 <=u 40 + BYTES_LEN phi /\
///     VM_GLOBAL (VM_RUN k1 s) 1 = 40 + BYTES_LEN phi /\
///     24576 <=u VM_GLOBAL (VM_RUN k1 s) 2 /\
///     VM_GLOBAL (VM_RUN k1 s) 2 <=u 49008 /\
///     C_MEM_PRESERVED_BELOW (VM_RUN k1 s) s (VM_GLOBAL s 2) /\
///     C_AST_PARSE phi (VM_GLOBAL s 0 - 40) (VM_GLOBAL (VM_RUN k1 s) 0 - 40) f /\
///     C_RPN_SEM (VM_MEM32 (VM_RUN k1 s)) (VM_GLOBAL s 2) (VM_GLOBAL (VM_RUN k1 s) 2) f
/// ```
fn mk_compile_hyp(a: &mut HolArena, h_lit: TermId, vphi: TermId, vs: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let (u0, u1, u2, u4, u40, u24536, u24576, u65536) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 4),
        mk_u32(a, 40),
        mk_u32(a, 24_536),
        mk_u32(a, 24_576),
        mk_u32(a, 65_536),
    );
    let len_phi = mk_bytes_len(a, vphi);
    let end_t = mk_u32_add(a, u40, len_phi);
    let run_s = mk_vm_run(a, h_lit, vs);
    let d_s = mk_vm_done(a, vs);
    let h0 = a.mk_not(d_s);
    let f_s = mk_vm_func(a, vs);
    let h1 = a.mk_eq_typed(tu32, f_s, u0);
    let pc_s = mk_vm_pc(a, vs);
    let h2 = a.mk_eq_typed(tu32, pc_s, u0);
    let ml_s = mk_vm_mem_len(a, vs);
    let h3 = a.mk_eq_typed(tu32, ml_s, u65536);
    let h4 = mk_vm_ret_ok(a, run_s);
    let rv_s = mk_vm_ret_val(a, run_s);
    let h5 = a.mk_eq_typed(tu32, rv_s, u1);
    let g0 = mk_vm_global(a, vs, u0);
    let g1 = mk_vm_global(a, vs, u1);
    let g2 = mk_vm_global(a, vs, u2);
    let h6 = a.mk_eq_typed(tu32, g1, end_t);
    let h7 = mk_u32_le(a, len_phi, u24536);
    let h8 = mk_u32_le(a, u40, g0);
    let h9 = mk_u32_le(a, g0, end_t);
    let h10 = mk_u32_le(a, u24576, g2);

    let vi = a.mk_fvar(11, tu32);
    let a40i = mk_u32_add(a, u40, vi);
    let h11 = {
        let lt = mk_u32_lt(a, vi, len_phi);
        let m8 = mk_vm_mem8(a, vs, a40i);
        let b8 = mk_bytes_get8(a, vphi, vi);
        let eq = a.mk_eq_typed(tu32, m8, b8);
        let imp = a.mk_imp(lt, eq);
        a.mk_forall(11, tu32, imp)
    };
    let h12 = {
        let lt = mk_u32_lt(a, vi, len_phi);
        let i4 = mk_u32_add(a, vi, u4);
        let le4 = mk_u32_le(a, i4, len_phi);
        let g = a.mk_and(lt, le4);
        let m32 = mk_vm_mem32(a, vs, a40i);
        let b32 = mk_bytes_get32(a, vphi, vi);
        let eq = a.mk_eq_typed(tu32, m32, b32);
        let imp = a.mk_imp(g, eq);
        a.mk_forall(11, tu32, imp)
    };
    mk_p_and_many(a, &[h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12])
}

fn mk_compile_post_conj(
    a: &mut HolArena,
    h_lit: TermId,
    vphi: TermId,
    vs: TermId,
    vf: TermId,
) -> TermId {
    let tu32 = a.ty_u32();
    let (u0, u1, u2, u40, u24576, u49008) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 40),
        mk_u32(a, 24_576),
        mk_u32(a, 49_008),
    );
    let len_phi = mk_bytes_len(a, vphi);
    let end_t = mk_u32_add(a, u40, len_phi);
    let run_s = mk_vm_run(a, h_lit, vs);
    let g0_in = mk_vm_global(a, vs, u0);
    let g2_in = mk_vm_global(a, vs, u2);
    let g0_out = mk_vm_global(a, run_s, u0);
    let g1_out = mk_vm_global(a, run_s, u1);
    let g2_out = mk_vm_global(a, run_s, u2);
    let pos_in = mk_u32_op(a, BlockAluOp::I32Sub, g0_in, u40);
    let pos_out = mk_u32_op(a, BlockAluOp::I32Sub, g0_out, u40);
    let m32_out = {
        let c = a.mk_const0(CONST_VM_MEM32);
        a.mk_app(c, run_s)
    };
    let c0 = mk_u32_le(a, u40, g0_out);
    let c1 = mk_u32_le(a, g0_out, end_t);
    let c2 = a.mk_eq_typed(tu32, g1_out, end_t);
    let c3 = mk_u32_le(a, u24576, g2_out);
    let c4 = mk_u32_le(a, g2_out, u49008);
    let c5 = mk_mem_preserved_below_app(a, run_s, vs, g2_in);
    let c6 = mk_ast_parse_app(a, vphi, pos_in, pos_out, vf);
    let c7 = mk_rpn_sem_app(a, m32_out, g2_in, g2_out, vf);
    mk_p_and_many(a, &[c0, c1, c2, c3, c4, c5, c6, c7])
}

fn mk_k1_compile_sound_concl(a: &mut HolArena, k1_hash: Hash) -> TermId {
    let (tb, ts, tu32) = (a.ty_bytes(), a.ty_vm_state(), a.ty_u32());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vphi, vs, vf) = (a.mk_fvar(0, tb), a.mk_fvar(1, ts), a.mk_fvar(47, u32_u32));
    let hyp = mk_compile_hyp(a, h_lit, vphi, vs);
    let conj = mk_compile_post_conj(a, h_lit, vphi, vs, vf);
    let ex = a.mk_exists(47, u32_u32, conj, 48);
    let imp = a.mk_imp(hyp, ex);
    let f1 = a.mk_forall(1, ts, imp);
    a.mk_forall(0, tb, f1)
}

#[inline(never)]
fn admit_k1_compile_sound(
    core: &mut Core,
    sem: &DetVmSemHashes,
    k1_hash: Hash,
    k1_mod: &DetModule,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (tb, ts, tu32) = (a.ty_bytes(), a.ty_vm_state(), a.ty_u32());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vphi, vs) = (a.mk_fvar(0, tb), a.mk_fvar(1, ts));
    let len_phi = mk_bytes_len(&mut a, vphi);
    let (u0, u1, u2, u3, u4, u5, u6, u7, u8, u10, u12, u13, u14, u17, u40, u24576, u49000, u49008) = (
        mk_u32(&mut a, 0),
        mk_u32(&mut a, 1),
        mk_u32(&mut a, 2),
        mk_u32(&mut a, 3),
        mk_u32(&mut a, 4),
        mk_u32(&mut a, 5),
        mk_u32(&mut a, 6),
        mk_u32(&mut a, 7),
        mk_u32(&mut a, 8),
        mk_u32(&mut a, 10),
        mk_u32(&mut a, 12),
        mk_u32(&mut a, 13),
        mk_u32(&mut a, 14),
        mk_u32(&mut a, 17),
        mk_u32(&mut a, 40),
        mk_u32(&mut a, 24_576),
        mk_u32(&mut a, 49_000),
        mk_u32(&mut a, 49_008),
    );
    let end_t = mk_u32_add(&mut a, u40, len_phi);

    // Pre-build theorem conclusions we will `ref_thm_concl`
    let (ast_var_c, ast_lit_c, ast_bin_c) = {
        let max_p = mk_u32(&mut a, 24_576);
        let (iphi, ipos, imid, iend, ifl, ifr, ix) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(5, u32_u32),
            a.mk_fvar(6, u32_u32),
            a.mk_fvar(15, tu32),
        );
        let lp = mk_bytes_len(&mut a, iphi);
        let av = {
            let p1 = mk_u32_add(&mut a, ipos, u1);
            let p5 = mk_u32_add(&mut a, ipos, u5);
            let p6 = mk_u32_add(&mut a, ipos, u6);
            let p10 = mk_u32_add(&mut a, ipos, u10);
            let p14 = mk_u32_add(&mut a, ipos, u14);
            let g0 = mk_bytes_get8(&mut a, iphi, ipos);
            let g1 = mk_bytes_get32(&mut a, iphi, p1);
            let g5 = mk_bytes_get8(&mut a, iphi, p5);
            let g6 = mk_bytes_get32(&mut a, iphi, p6);
            let g10 = mk_bytes_get32(&mut a, iphi, p10);
            let h0 = mk_u32_le(&mut a, ipos, max_p);
            let h1 = mk_u32_le(&mut a, p14, lp);
            let h2 = a.mk_eq_typed(tu32, g0, u0);
            let h3 = a.mk_eq_typed(tu32, g1, u0);
            let h4 = a.mk_eq_typed(tu32, g5, u1);
            let h5 = a.mk_eq_typed(tu32, g6, u6);
            let h6 = a.mk_eq_typed(tu32, g10, u0);
            let hyp = mk_c_and_many(&mut a, &[h0, h1, h2, h3, h4, h5, h6]);
            let id_f = mk_lam(&mut a, 15, tu32, ix);
            let res = mk_ast_parse_app(&mut a, iphi, ipos, p14, id_f);
            let imp = mk_c_imp(&mut a, hyp, res);
            mk_forall_many(&mut a, &[(0, tb), (1, tu32)], imp)
        };
        let al = {
            let p1 = mk_u32_add(&mut a, ipos, u1);
            let p5 = mk_u32_add(&mut a, ipos, u5);
            let g0 = mk_bytes_get8(&mut a, iphi, ipos);
            let g1 = mk_bytes_get32(&mut a, iphi, p1);
            let h0 = mk_u32_le(&mut a, ipos, max_p);
            let h1 = mk_u32_le(&mut a, p5, lp);
            let h2 = a.mk_eq_typed(tu32, g0, u7);
            let hyp = mk_c_and_many(&mut a, &[h0, h1, h2]);
            let c_f = mk_lam(&mut a, 15, tu32, g1);
            let res = mk_ast_parse_app(&mut a, iphi, ipos, p5, c_f);
            let imp = mk_c_imp(&mut a, hyp, res);
            mk_forall_many(&mut a, &[(0, tb), (1, tu32)], imp)
        };
        let ab = {
            let p1 = mk_u32_add(&mut a, ipos, u1);
            let p2 = mk_u32_add(&mut a, ipos, u2);
            let p3 = mk_u32_add(&mut a, ipos, u3);
            let p4 = mk_u32_add(&mut a, ipos, u4);
            let p8 = mk_u32_add(&mut a, ipos, u8);
            let p12 = mk_u32_add(&mut a, ipos, u12);
            let p13 = mk_u32_add(&mut a, ipos, u13);
            let p17 = mk_u32_add(&mut a, ipos, u17);
            let g0 = mk_bytes_get8(&mut a, iphi, ipos);
            let g1 = mk_bytes_get8(&mut a, iphi, p1);
            let g2 = mk_bytes_get8(&mut a, iphi, p2);
            let g3 = mk_bytes_get8(&mut a, iphi, p3);
            let g4 = mk_bytes_get32(&mut a, iphi, p4);
            let g8 = mk_bytes_get32(&mut a, iphi, p8);
            let g12 = mk_bytes_get8(&mut a, iphi, p12);
            let op_t = mk_bytes_get32(&mut a, iphi, p13);
            let (op_6a, op_6b, op_6c, op_73, op_71) = (
                mk_u32(&mut a, 0x6a),
                mk_u32(&mut a, 0x6b),
                mk_u32(&mut a, 0x6c),
                mk_u32(&mut a, 0x73),
                mk_u32(&mut a, 0x71),
            );
            let o0 = a.mk_eq_typed(tu32, op_t, op_6a);
            let o1 = a.mk_eq_typed(tu32, op_t, op_6b);
            let o2 = a.mk_eq_typed(tu32, op_t, op_6c);
            let o3 = a.mk_eq_typed(tu32, op_t, op_73);
            let o4 = a.mk_eq_typed(tu32, op_t, op_71);
            let op_ok = {
                let t34 = mk_c_or(&mut a, o3, o4);
                let t234 = mk_c_or(&mut a, o2, t34);
                let t1234 = mk_c_or(&mut a, o1, t234);
                mk_c_or(&mut a, o0, t1234)
            };
            let h0 = mk_u32_le(&mut a, ipos, max_p);
            let h1 = mk_u32_le(&mut a, p17, lp);
            let h2 = a.mk_eq_typed(tu32, g0, u3);
            let h3 = a.mk_eq_typed(tu32, g1, u3);
            let h4 = a.mk_eq_typed(tu32, g2, u3);
            let h5 = a.mk_eq_typed(tu32, g3, u2);
            let h6 = a.mk_eq_typed(tu32, g4, u4);
            let h7 = a.mk_eq_typed(tu32, g8, u0);
            let h8 = a.mk_eq_typed(tu32, g12, u7);
            let apl = mk_ast_parse_app(&mut a, iphi, p17, imid, ifl);
            let apr = mk_ast_parse_app(&mut a, iphi, imid, iend, ifr);
            let hyp = mk_c_and_many(&mut a, &[h0, h1, h2, h3, h4, h5, h6, h7, h8, op_ok, apl, apr]);
            let flx = a.mk_app(ifl, ix);
            let frx = a.mk_app(ifr, ix);
            let step_c = a.mk_const0(CONST_WASM_STEP);
            let body = mk_app3(&mut a, step_c, op_t, flx, frx);
            let bfn = mk_lam(&mut a, 15, tu32, body);
            let res = mk_ast_parse_app(&mut a, iphi, ipos, iend, bfn);
            let imp = mk_c_imp(&mut a, hyp, res);
            mk_forall_many(
                &mut a,
                &[
                    (0, tb),
                    (1, tu32),
                    (2, tu32),
                    (3, tu32),
                    (5, u32_u32),
                    (6, u32_u32),
                ],
                imp,
            )
        };
        (av, al, ab)
    };

    let (rpn_var_c, rpn_lit_c, rpn_bin_cs, rpn_bounds_c, rpn_frame_c) = {
        let (im, im1, ip, imd, ie, ifl, ifr, ilim, ix) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(5, u32_u32),
            a.mk_fvar(6, u32_u32),
            a.mk_fvar(5, tu32),
            a.mk_fvar(15, tu32),
        );
        let rv = {
            let mp = a.mk_app(im, ip);
            let p8 = mk_u32_add(&mut a, ip, u8);
            let hb = mk_u32_le(&mut a, u24576, ip);
            let h0 = mk_u32_le(&mut a, ip, u49000);
            let h1 = a.mk_eq_typed(tu32, mp, u0);
            let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
            let id_f = mk_lam(&mut a, 15, tu32, ix);
            let conc = mk_rpn_sem_app(&mut a, im, ip, p8, id_f);
            let imp = mk_c_imp(&mut a, hyp, conc);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, tu32)], imp)
        };
        let rl = {
            let mp = a.mk_app(im, ip);
            let p4 = mk_u32_add(&mut a, ip, u4);
            let p8 = mk_u32_add(&mut a, ip, u8);
            let imm = a.mk_app(im, p4);
            let hb = mk_u32_le(&mut a, u24576, ip);
            let h0 = mk_u32_le(&mut a, ip, u49000);
            let h1 = a.mk_eq_typed(tu32, mp, u1);
            let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
            let cf = mk_lam(&mut a, 15, tu32, imm);
            let conc = mk_rpn_sem_app(&mut a, im, ip, p8, cf);
            let imp = mk_c_imp(&mut a, hyp, conc);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, tu32)], imp)
        };
        let bin_specs = [
            (2u32, BlockAluOp::I32Add),
            (3, BlockAluOp::I32Sub),
            (4, BlockAluOp::I32Mul),
            (5, BlockAluOp::I32Xor),
            (6, BlockAluOp::I32And),
        ];
        let mut rbs = Vec::with_capacity(5);
        for (op_v, alu) in bin_specs {
            let me = a.mk_app(im, ie);
            let e8 = mk_u32_add(&mut a, ie, u8);
            let hb = mk_u32_le(&mut a, u24576, ie);
            let h0 = mk_u32_le(&mut a, ie, u49000);
            let op_v_t = mk_u32(&mut a, op_v);
            let h1 = a.mk_eq_typed(tu32, me, op_v_t);
            let sl = mk_rpn_sem_app(&mut a, im, ip, imd, ifl);
            let sr = mk_rpn_sem_app(&mut a, im, imd, ie, ifr);
            let hyp = mk_c_and_many(&mut a, &[hb, h0, h1, sl, sr]);
            let flx = a.mk_app(ifl, ix);
            let frx = a.mk_app(ifr, ix);
            let op_res = mk_u32_op(&mut a, alu, flx, frx);
            let bf = mk_lam(&mut a, 15, tu32, op_res);
            let conc = mk_rpn_sem_app(&mut a, im, ip, e8, bf);
            let imp = mk_c_imp(&mut a, hyp, conc);
            rbs.push(mk_forall_many(
                &mut a,
                &[
                    (0, u32_u32),
                    (1, tu32),
                    (2, tu32),
                    (3, tu32),
                    (5, u32_u32),
                    (6, u32_u32),
                ],
                imp,
            ));
        }
        let rbounds = {
            let (bs, be, bf) = (a.mk_fvar(1, tu32), a.mk_fvar(2, tu32), a.mk_fvar(3, u32_u32));
            let hs = mk_rpn_sem_app(&mut a, im, bs, be, bf);
            let c1 = mk_u32_le(&mut a, u24576, bs);
            let c2 = mk_u32_le(&mut a, bs, be);
            let c3 = mk_u32_le(&mut a, be, u49008);
            let conc = mk_c_and_many(&mut a, &[c1, c2, c3]);
            let imp = mk_c_imp(&mut a, hs, conc);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, tu32), (2, tu32), (3, u32_u32)], imp)
        };
        let rframe = {
            let (vm1, vm0, fs, fe, ff) = (
                a.mk_fvar(0, u32_u32),
                a.mk_fvar(1, u32_u32),
                a.mk_fvar(2, tu32),
                a.mk_fvar(3, tu32),
                a.mk_fvar(4, u32_u32),
            );
            let va = a.mk_fvar(19, tu32);
            let h_ag = {
                let g1 = mk_u32_lt(&mut a, va, ilim);
                let a4 = mk_u32_add(&mut a, va, u4);
                let g2 = mk_u32_le(&mut a, a4, ilim);
                let g = mk_c_and(&mut a, g1, g2);
                let m1a = a.mk_app(vm1, va);
                let m0a = a.mk_app(vm0, va);
                let eq = a.mk_eq_typed(tu32, m1a, m0a);
                let imp = mk_c_imp(&mut a, g, eq);
                mk_c_forall(&mut a, 19, tu32, imp)
            };
            let h0 = mk_rpn_sem_app(&mut a, vm0, fs, fe, ff);
            let h1 = mk_u32_le(&mut a, fe, ilim);
            let hyp = mk_c_and_many(&mut a, &[h0, h1, h_ag]);
            let conc = mk_rpn_sem_app(&mut a, vm1, fs, fe, ff);
            let imp = mk_c_imp(&mut a, hyp, conc);
            mk_forall_many(
                &mut a,
                &[
                    (0, u32_u32),
                    (1, u32_u32),
                    (2, tu32),
                    (3, tu32),
                    (4, u32_u32),
                    (5, tu32),
                ],
                imp,
            )
        };
        let _ = im1;
        (rv, rl, rbs, rbounds, rframe)
    };

    let mut tp = TheoryProof::new(&mut a);
    let mut ctx = SymCtx::new(&mut tp, *sem, k1_mod, k1_hash, 4)
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;

    let r_ast_var = tp.ref_thm_concl(sem.prov.ast_parse_var, ast_var_c);
    let r_ast_lit = tp.ref_thm_concl(sem.prov.ast_parse_lit, ast_lit_c);
    let r_ast_bin = tp.ref_thm_concl(sem.prov.ast_parse_bin, ast_bin_c);
    let r_rpn_var = tp.ref_thm_concl(sem.rpn_sem_var, rpn_var_c);
    let r_rpn_lit = tp.ref_thm_concl(sem.rpn_sem_lit, rpn_lit_c);
    let r_rpn_bins: Vec<Step> = (0..5)
        .map(|i| tp.ref_thm_concl(sem.rpn_sem_bin[i], rpn_bin_cs[i]))
        .collect();
    let r_rpn_bounds = tp.ref_thm_concl(sem.rpn_sem_bounds, rpn_bounds_c);
    let r_rpn_frame = tp.ref_thm_concl(sem.rpn_sem_frame, rpn_frame_c);
    let fuel_ind_ax = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::VmFuelInd);

    // Build `P_comp : VmState -> Bool` for `VmFuelInd`
    let p_comp = {
        let a = tp.arena_mut();
        let ys = a.mk_fvar(40, ts);
        let yf = a.mk_fvar(47, u32_u32);
        let hyp = mk_compile_hyp(a, h_lit, vphi, ys);
        let conj = mk_compile_post_conj(a, h_lit, vphi, ys, yf);
        let ex = a.mk_exists(47, u32_u32, conj, 48);
        let imp = a.mk_imp(hyp, ex);
        mk_lam(a, 40, ts, imp)
    };

    let (ih_t, comp_hyp_t, comp_goal_t) = {
        let a = tp.arena_mut();
        let vs2 = a.mk_fvar(2, ts);
        let flt = crate::detvm_sem::mk_vm_fuel_lt(a, vs2, vs);
        let p_s2 = a.mk_app(p_comp, vs2);
        let imp_ih = a.mk_imp(flt, p_s2);
        let ih_t = a.mk_forall(2, ts, imp_ih);
        let comp_hyp_t = mk_compile_hyp(a, h_lit, vphi, vs);
        let yf = a.mk_fvar(47, u32_u32);
        let conj = mk_compile_post_conj(a, h_lit, vphi, vs, yf);
        let comp_goal_t = a.mk_exists(47, u32_u32, conj, 48);
        (ih_t, comp_hyp_t, comp_goal_t)
    };

    let a_ih = tp.assume(ih_t);
    let a_ch = tp.assume(comp_hyp_t);
    let ch = ctx.pl.p_and_split(&mut tp, a_ch, 13);
    // ch: 0=~done, 1=f=0, 2=pc=0, 3=ml=65536, 4=ret_ok, 5=ret_val=1, 6=g1=40+len_phi,
    //     7=len_phi<=24536, 8=40<=g0, 9=g0<=40+len_phi, 10=24576<=g2, 11=fa_m8, 12=fa_m32

    let p_in = mk_vm_global(tp.arena_mut(), vs, u0);
    let out_in = mk_vm_global(tp.arena_mut(), vs, u2);
    let pos_in = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p_in, u40);
    let run_vs = mk_vm_run(tp.arena_mut(), h_lit, vs);

    // Prove 40 + len_phi <= 24576 from len_phi <= 24536
    let end_le_24576 = {
        let cl_le = add_const_le_lit(&ctx, &mut tp, len_phi, 24_536, 40, ch[7]);
        let c40 = ctx.add_comm(&mut tp, len_phi, u40);
        rw_u32_le_lhs(&mut tp, u24576, cl_le, c40)
    };
    let phi_view = PhiMemView {
        phi: vphi,
        len_phi,
        end_t,
        len_le_24536: ch[7],
        end_le_24576,
        state: vs,
        fa_m8: ch[11],
        fa_m32: ch[12],
    };

    let st0 = {
        let mut locals = Vec::with_capacity(6);
        for i in 0..6u32 {
            let it = mk_u32(tp.arena_mut(), i);
            let li = mk_vm_local(tp.arena_mut(), vs, it);
            locals.push(tp.refl(li));
        }
        let g0_r = tp.refl(p_in);
        let g2_r = tp.refl(out_in);
        let g3_t = mk_vm_global(tp.arena_mut(), vs, u3);
        let g3_r = tp.refl(g3_t);
        SymState {
            s_var: vs,
            func_idx: 0,
            pc: 0,
            run_eq: tp.refl(run_vs),
            ret_ok: ch[4],
            ret_val_eq1: Some(ch[5]),
            not_done: ch[0],
            func_eq: ch[1],
            pc_eq: ch[2],
            mem_len_eq: ch[3],
            fuel_lt: None,
            locals,
            globals: vec![g0_r, ch[6], g2_r, g3_r],
            mem_state: vs,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
            last_guards: Vec::new(),
        }
    };

    // Helper: pack final existential `∃ f. compile_post_conj(vs, f)` given proven pieces for `run_s`!
    let pack_compile_goal = |ctx: &SymCtx,
                             tp: &mut TheoryProof<'_>,
                             f_wit: TermId,
                             r_eq: Step, // VM_RUN k1 vs = VM_RUN k1 st_ret
                             g0_out_eq: Step, // VM_GLOBAL (VM_RUN k1 st_ret) 0 = p_new
                             g1_out_eq: Step, // VM_GLOBAL (VM_RUN k1 st_ret) 1 = end_t
                             g2_out_eq: Step, // VM_GLOBAL (VM_RUN k1 st_ret) 2 = out_new
                             ge40_pnew: Step,
                             pnew_le_end: Step,
                             ge24576_outnew: Step,
                             outnew_le_49008: Step,
                             pres_ret_vs: Step, // C_MEM_PRESERVED_BELOW (VM_RUN k1 st_ret) vs out_in
                             ast_th: Step,      // C_AST_PARSE phi pos_in (p_new - 40) f_wit
                             rpn_th: Step|      // C_RPN_SEM (VM_MEM32 (VM_RUN k1 st_ret)) out_in out_new f_wit
     -> Step {
        // Rewrite `VM_RUN k1 st_ret` -> `run_vs` along `sym(r_eq)`
        let r_eq_s = tp.sym(r_eq);
        let mk_g_eq = |tp: &mut TheoryProof<'_>, idx_t: TermId, g_ret_eq: Step| -> Step {
            let g_c = tp.arena_mut().mk_const0(CONST_VM_GLOBAL);
            let s_eq = tp.app_eq(g_c, r_eq);
            let ri = tp.refl(idx_t);
            let lhs = tp.mk_comb(s_eq, ri);
            tp.trans(lhs, g_ret_eq)
        };
        let g0_vs_eq = mk_g_eq(tp, u0, g0_out_eq); // VM_GLOBAL run_vs 0 = p_new
        let g1_vs_eq = mk_g_eq(tp, u1, g1_out_eq); // VM_GLOBAL run_vs 1 = end_t
        let g2_vs_eq = mk_g_eq(tp, u2, g2_out_eq); // VM_GLOBAL run_vs 2 = out_new

        let g0_vs_eq_s = tp.sym(g0_vs_eq);
        let g2_vs_eq_s = tp.sym(g2_vs_eq);

        let c0 = rw_u32_le_rhs(tp, u40, ge40_pnew, g0_vs_eq_s);
        let c1 = rw_u32_le_lhs(tp, end_t, pnew_le_end, g0_vs_eq_s);
        let c2 = g1_vs_eq;
        let c3 = rw_u32_le_rhs(tp, u24576, ge24576_outnew, g2_vs_eq_s);
        let c4 = rw_u32_le_lhs(tp, u49008, outnew_le_49008, g2_vs_eq_s);
        let c5 = {
            let pctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let p = mk_mem_preserved_below_app(a, v, vs, out_in);
                mk_lam(a, 30, ts, p)
            };
            let rw = tp.rewrite_ctx(pctx, r_eq_s);
            tp.eq_mp(rw, pres_ret_vs)
        };
        let c6 = {
            let pctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, tu32);
                let v_sub = mk_u32_op(a, BlockAluOp::I32Sub, v, u40);
                let p = mk_ast_parse_app(a, vphi, pos_in, v_sub, f_wit);
                mk_lam(a, 30, tu32, p)
            };
            let rw = tp.rewrite_ctx(pctx, g0_vs_eq_s);
            tp.eq_mp(rw, ast_th)
        };
        let c7 = {
            // Rewrite both `VM_RUN k1 st_ret -> run_vs` and `out_new -> VM_GLOBAL run_vs 2`
            let (_, _, out_n) = tp.arena().dest_eq(g2_vs_eq.concl).expect("g2");
            let pctx1 = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let c_m32 = a.mk_const0(CONST_VM_MEM32);
                let m32 = a.mk_app(c_m32, v);
                let p = mk_rpn_sem_app(a, m32, out_in, out_n, f_wit);
                mk_lam(a, 30, ts, p)
            };
            let rw1 = tp.rewrite_ctx(pctx1, r_eq_s);
            let r1 = tp.eq_mp(rw1, rpn_th);
            let pctx2 = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, tu32);
                let c_m32 = a.mk_const0(CONST_VM_MEM32);
                let m32 = a.mk_app(c_m32, run_vs);
                let p = mk_rpn_sem_app(a, m32, out_in, v, f_wit);
                mk_lam(a, 30, tu32, p)
            };
            let rw2 = tp.rewrite_ctx(pctx2, g2_vs_eq_s);
            tp.eq_mp(rw2, r1)
        };

        let conj_body_var = {
            let a = tp.arena_mut();
            let yf = a.mk_fvar(47, u32_u32);
            mk_compile_post_conj(a, h_lit, vphi, vs, yf)
        };
        let th_conj = ctx.pl.p_and_many(tp, &[c0, c1, c2, c3, c4, c5, c6, c7]);
        ctx.pl.p_exists_intro(tp, 47, u32_u32, conj_body_var, f_wit, th_conj, 48)
    };

    // Now step func 0 (`$compile`) from `st0`!
    // Guard 1: `depth > 200` -> return 2
    let compile_res = ctx.step_guard_cps(&mut tp, &st0, comp_goal_t, |ctx, tp, st1, _| {
        // Guard 2: `out >= 49000` -> return 2
        ctx.step_guard_cps(tp, &st1, comp_goal_t, |ctx, tp, st2, g_out_eq0| {
            let out_lt_49000 = ctx.cmp_eq0_to_fact(tp, g_out_eq0);
            let out_le_49000 = ctx.lt_imp_le(tp, out_in, u49000, out_lt_49000);
            let out_q2 = le_q2_of_le_lit(ctx, tp, out_in, 49_000, out_le_49000);
            let le_4_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 4, 0x3FFF_FFFF);
            let le_8_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 8, 0x3FFF_FFFF);
            let out_le_out8 = ctx.le_add_right(tp, out_in, u8, out_q2, le_8_q2);
            let out8_t = mk_u32_add(tp.arena_mut(), out_in, u8);
            let ge24576_out8 = ctx.le_trans(tp, u24576, out_in, out8_t, ch[10], out_le_out8);
            let out8_le_49008 = add_const_le_lit(ctx, tp, out_in, 49_000, 8, out_le_49000);

            // Guard 3: `p >= end` -> return 0
            ctx.step_guard_cps(tp, &st2, comp_goal_t, |ctx, tp, st3, _| {
                // Branch 1: `tag == 0` (BVar(0, TY_U32))
                ctx.step_branch_split_cps(
                    tp,
                    &st3,
                    |ctx, tp, st_t0, ne0_tag0| {
                        let tag_eq0 = ctx.cmp_ne0_to_fact(tp, ne0_tag0); // VM_MEM8 vs p_in = 0
                        // Guard: p + 14 > end -> return 0
                        ctx.step_guard_cps(tp, &st_t0, comp_goal_t, |ctx, tp, st_a, g_len0| {
                            let p14_le_end = ctx.cmp_eq0_to_fact(tp, g_len0);
                            // Guard: 4 header checks -> return 2
                            ctx.step_guard_cps(tp, &st_a, comp_goal_t, |ctx, tp, st_b, g_hdr0| {
                                let leaves = ctx.split_or_zero(tp, g_hdr0);
                                let eq_b1 = ctx.cmp_eq0_to_fact(tp, leaves[0]); // mem32[p+1] = 0
                                let eq_b5 = ctx.cmp_eq0_to_fact(tp, leaves[1]); // mem8[p+5] = 1
                                let eq_b6 = ctx.cmp_eq0_to_fact(tp, leaves[2]); // mem32[p+6] = 6
                                let eq_b10 = ctx.cmp_eq0_to_fact(tp, leaves[3]); // mem32[p+10] = 0

                                let (pos_le_24, pos14_le_len) =
                                    phi_view.pos_bounds(ctx, tp, p_in, 14, ch[8], ch[9], p14_le_end);
                                let e0 = phi_view.mem8_eq_phi(ctx, tp, p_in, 0, 14, pos_le_24, pos14_le_len);
                                let e0_s = tp.sym(e0);
                                let g0_eq = tp.trans(e0_s, tag_eq0);
                                let e1 = phi_view.mem32_eq_phi(ctx, tp, p_in, 1, 14, pos_le_24, pos14_le_len);
                                let e1_s = tp.sym(e1);
                                let g1_eq = tp.trans(e1_s, eq_b1);
                                let e5 = phi_view.mem8_eq_phi(ctx, tp, p_in, 5, 14, pos_le_24, pos14_le_len);
                                let e5_s = tp.sym(e5);
                                let g5_eq = tp.trans(e5_s, eq_b5);
                                let e6 = phi_view.mem32_eq_phi(ctx, tp, p_in, 6, 14, pos_le_24, pos14_le_len);
                                let e6_s = tp.sym(e6);
                                let g6_eq = tp.trans(e6_s, eq_b6);
                                let e10 = phi_view.mem32_eq_phi(ctx, tp, p_in, 10, 14, pos_le_24, pos14_le_len);
                                let e10_s = tp.sym(e10);
                                let g10_eq = tp.trans(e10_s, eq_b10);

                                let ast_h = ctx.pl.logic;
                                let mut h_all = tp.conj(&ast_h, g6_eq, g10_eq);
                                for &h in [pos_le_24, pos14_le_len, g0_eq, g1_eq, g5_eq].iter().rev() {
                                    h_all = tp.conj(&ast_h, h, h_all);
                                }
                                let av_inst = tp.forall_elim_many(&ast_h, r_ast_var, &[vphi, pos_in]);
                                let ast_pos14 = tp.mp(&ast_h, av_inst, h_all);
                                // Rewrite pos_in + 14 = (p_in + 14) - 40
                                let sac14 = ctx.sub_add_comm(tp, p_in, u14, u40);
                                let id_f = {
                                    let a = tp.arena_mut();
                                    let vx = a.mk_fvar(15, tu32);
                                    mk_lam(a, 15, tu32, vx)
                                };
                                let ast_th = {
                                    let pctx = {
                                        let a = tp.arena_mut();
                                        let v = a.mk_fvar(30, tu32);
                                        let p = mk_ast_parse_app(a, vphi, pos_in, v, id_f);
                                        mk_lam(a, 30, tu32, p)
                                    };
                                    let rw = tp.rewrite_ctx(pctx, sac14);
                                    tp.eq_mp(rw, ast_pos14)
                                };

                                // Step store 1 (mem32[out] = 0) -> Jump -> store 2 (mem32[out+4] = 0; Return 1)
                                ctx.step_jump_cps(tp, &st_b, |ctx, tp, st_s1| {
                                    let si1 = st_s1.last_store.expect("tag0 store 1");
                                    let pres_s1_b = ctx.mem_pres_of_store_info(tp, st_s1.s_var, si1, out_q2);
                                    let pres_b_vs = ctx.mem_pres_of_mem_eqs(
                                        tp,
                                        st_b.s_var,
                                        vs,
                                        out_in,
                                        st_b.mem8_eq.expect("b m8"),
                                        st_b.mem32_eq.expect("b m32"),
                                    );
                                    let pres_s1_vs = ctx.mem_pres_trans_at(tp, st_s1.s_var, st_b.s_var, vs, out_in, pres_s1_b, pres_b_vs);

                                    let ret = ctx.step_return_sound(tp, &st_s1);
                                    let si2 = ret.last_store.expect("tag0 store 2");
                                    let run_s1 = mk_vm_run(tp.arena_mut(), h_lit, st_s1.s_var);
                                    let out4_t = mk_u32_add(tp.arena_mut(), out_in, u4);
                                    let out4_le_49004 = add_const_le_lit(ctx, tp, out_in, 49_000, 4, out_le_49000);
                                    let out4_q2 = le_q2_of_le_lit(ctx, tp, out4_t, 49_004, out4_le_49004);
                                    let pres_ret_s1_4 = ctx.mem_pres_of_store_info(tp, run_s1, si2, out4_q2);
                                    let out_le_out4 = ctx.le_add_right(tp, out_in, u4, out_q2, le_4_q2);
                                    let pres_ret_s1 = ctx.mem_pres_mono_at(tp, run_s1, st_s1.s_var, out_in, out4_t, out_le_out4, pres_ret_s1_4);
                                    let pres_ret_vs = ctx.mem_pres_trans_at(tp, run_s1, st_s1.s_var, vs, out_in, pres_ret_s1, pres_s1_vs);

                                    // mem32[run_s1, out_in] = mem32[st_s1, out_in] = 0
                                    let out_lt_out4 = lt_add_pos(ctx, tp, out_in, 4, out_q2);
                                    let out4_refl = ctx.le_refl(tp, out4_t);
                                    let (_, p32_r_s1) = ctx.dest_mem_pres(tp, run_s1, st_s1.s_var, out4_t, pres_ret_s1_4);
                                    let imp_o = tp.forall_elim(&ctx.pl.logic, p32_r_s1, out_in);
                                    let g_o = tp.conj(&ctx.pl.logic, out_lt_out4, out4_refl);
                                    let m_eq_s1 = tp.mp(&ctx.pl.logic, imp_o, g_o);
                                    let m_out_0 = tp.trans(m_eq_s1, si1.val_eq);

                                    let m32_ret = {
                                        let a = tp.arena_mut();
                                        let c = a.mk_const0(CONST_VM_MEM32);
                                        a.mk_app(c, run_s1)
                                    };
                                    let rv_inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_var, &[m32_ret, out_in]);
                                    let h_rv_r = tp.conj(&ctx.pl.logic, out_le_49000, m_out_0);
                                    let h_rv = tp.conj(&ctx.pl.logic, ch[10], h_rv_r);
                                    let rpn_th = tp.mp(&ctx.pl.logic, rv_inst, h_rv);

                                    let p_le_24 = ctx.le_trans(tp, p_in, end_t, u24576, ch[9], end_le_24576);
                                    let p_q2 = le_q2_of_le_lit(ctx, tp, p_in, 24_576, p_le_24);
                                    let le_14_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 14, 0x3FFF_FFFF);
                                    let p_le_p14 = ctx.le_add_right(tp, p_in, u14, p_q2, le_14_q2);
                                    let p14_t = mk_u32_add(tp.arena_mut(), p_in, u14);
                                    let ge40_p14 = ctx.le_trans(tp, u40, p_in, p14_t, ch[8], p_le_p14);

                                    pack_compile_goal(
                                        ctx,
                                        tp,
                                        id_f,
                                        st_s1.run_eq,
                                        ret.globals[0],
                                        ret.globals[1],
                                        ret.globals[2],
                                        ge40_p14,
                                        p14_le_end,
                                        ge24576_out8,
                                        out8_le_49008,
                                        pres_ret_vs,
                                        ast_th,
                                        rpn_th,
                                    )
                                })
                            })
                        })
                    },
                    |ctx, tp, st_f0, _| {
                        // Branch 2: `tag == 7` (U32Lit)
                        ctx.step_branch_split_cps(
                            tp,
                            &st_f0,
                            |ctx, tp, st_t7, ne0_tag7| {
                                let tag_eq7 = ctx.cmp_ne0_to_fact(tp, ne0_tag7); // VM_MEM8 vs p_in = 7
                                // Guard: p + 5 > end -> return 0
                                ctx.step_guard_cps(tp, &st_t7, comp_goal_t, |ctx, tp, st_a, g_len7| {
                                    let p5_le_end = ctx.cmp_eq0_to_fact(tp, g_len7);
                                    let (pos_le_24, pos5_le_len) =
                                        phi_view.pos_bounds(ctx, tp, p_in, 5, ch[8], ch[9], p5_le_end);
                                    let e0 = phi_view.mem8_eq_phi(ctx, tp, p_in, 0, 5, pos_le_24, pos5_le_len);
                                    let e0_s = tp.sym(e0);
                                    let g0_eq = tp.trans(e0_s, tag_eq7);
                                    let imm_mem_eq_phi = phi_view.mem32_eq_phi(ctx, tp, p_in, 1, 5, pos_le_24, pos5_le_len);
                                    let pos1 = mk_u32_add(tp.arena_mut(), pos_in, u1);
                                    let imm_phi = mk_bytes_get32(tp.arena_mut(), vphi, pos1);
                                    let c_f = mk_lam(tp.arena_mut(), 15, tu32, imm_phi);

                                    let ast_h = ctx.pl.logic;
                                    let h_r = tp.conj(&ast_h, pos5_le_len, g0_eq);
                                    let h_all = tp.conj(&ast_h, pos_le_24, h_r);
                                    let al_inst = tp.forall_elim_many(&ast_h, r_ast_lit, &[vphi, pos_in]);
                                    let ast_pos5 = tp.mp(&ast_h, al_inst, h_all);
                                    let sac5 = ctx.sub_add_comm(tp, p_in, u5, u40);
                                    let ast_th = {
                                        let pctx = {
                                            let a = tp.arena_mut();
                                            let v = a.mk_fvar(30, tu32);
                                            let p = mk_ast_parse_app(a, vphi, pos_in, v, c_f);
                                            mk_lam(a, 30, tu32, p)
                                        };
                                        let rw = tp.rewrite_ctx(pctx, sac5);
                                        tp.eq_mp(rw, ast_pos5)
                                    };

                                    // Store 1 (mem32[out] = 1) -> Jump -> Store 2 (mem32[out+4] = mem32[p+1]; Return 1)
                                    ctx.step_jump_cps(tp, &st_a, |ctx, tp, st_s1| {
                                        let si1 = st_s1.last_store.expect("tag7 store 1");
                                        let pres_s1_a = ctx.mem_pres_of_store_info(tp, st_s1.s_var, si1, out_q2);
                                        let pres_a_vs = ctx.mem_pres_of_mem_eqs(
                                            tp,
                                            st_a.s_var,
                                            vs,
                                            out_in,
                                            st_a.mem8_eq.expect("a m8"),
                                            st_a.mem32_eq.expect("a m32"),
                                        );
                                        let pres_s1_vs = ctx.mem_pres_trans_at(tp, st_s1.s_var, st_a.s_var, vs, out_in, pres_s1_a, pres_a_vs);

                                        let ret = ctx.step_return_sound(tp, &st_s1);
                                        let si2 = ret.last_store.expect("tag7 store 2");
                                        let run_s1 = mk_vm_run(tp.arena_mut(), h_lit, st_s1.s_var);
                                        let out4_t = mk_u32_add(tp.arena_mut(), out_in, u4);
                                        let out4_le_49004 = add_const_le_lit(ctx, tp, out_in, 49_000, 4, out_le_49000);
                                        let out4_q2 = le_q2_of_le_lit(ctx, tp, out4_t, 49_004, out4_le_49004);
                                        let pres_ret_s1_4 = ctx.mem_pres_of_store_info(tp, run_s1, si2, out4_q2);
                                        let out_le_out4 = ctx.le_add_right(tp, out_in, u4, out_q2, le_4_q2);
                                        let pres_ret_s1 = ctx.mem_pres_mono_at(tp, run_s1, st_s1.s_var, out_in, out4_t, out_le_out4, pres_ret_s1_4);
                                        let pres_ret_vs = ctx.mem_pres_trans_at(tp, run_s1, st_s1.s_var, vs, out_in, pres_ret_s1, pres_s1_vs);

                                        // mem32[run_s1, out] = 1
                                        let out_lt_out4 = lt_add_pos(ctx, tp, out_in, 4, out_q2);
                                        let out4_refl = ctx.le_refl(tp, out4_t);
                                        let (_, p32_r_s1) = ctx.dest_mem_pres(tp, run_s1, st_s1.s_var, out4_t, pres_ret_s1_4);
                                        let imp_o = tp.forall_elim(&ctx.pl.logic, p32_r_s1, out_in);
                                        let g_o = tp.conj(&ctx.pl.logic, out_lt_out4, out4_refl);
                                        let m_o_eq = tp.mp(&ctx.pl.logic, imp_o, g_o);
                                        let m_out_1 = tp.trans(m_o_eq, si1.val_eq);

                                        // mem32[run_s1, out+4] = mem32[st_s1, p+1] = mem32[vs, p+1] = imm_phi!
                                        // Wait: p+1 < p+5 <= end <= 24576 <= out_in, so pres_s1_vs preserves mem32[p+1]!
                                        let p1_t = mk_u32_add(tp.arena_mut(), p_in, u1);
                                        let p_le_24 = ctx.le_trans(tp, p_in, end_t, u24576, ch[9], end_le_24576);
                                        let p_q2 = le_q2_of_le_lit(ctx, tp, p_in, 24_576, p_le_24);
                                        let le_5_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 5, 0x3FFF_FFFF);
                                        let lt_1_5 = ctx.alu_eval(tp, BlockAluOp::I32LtU, 1, 5);
                                        let r34_p1 = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[p_in, u5, u1]);
                                        let h34_p1 = ctx.pl.p_and_many(tp, &[p_q2, le_5_q2, lt_1_5]);
                                        let p1_c = ctx.pl.p_imp_elim(tp, r34_p1, h34_p1);
                                        let p1_lt_p5 = ctx.pl.p_and_l(tp, p1_c);
                                        let p5_t = mk_u32_add(tp.arena_mut(), p_in, u5);
                                        let p5_le_24 = ctx.le_trans(tp, p5_t, end_t, u24576, p5_le_end, end_le_24576);
                                        let p5_le_out = ctx.le_trans(tp, p5_t, u24576, out_in, p5_le_24, ch[10]);
                                        let p1_lt_out = ctx.lt_le_trans(tp, p1_t, p5_t, out_in, p1_lt_p5, p5_le_out);
                                        let assoc_p14 = ctx.add_assoc(tp, p_in, u1, u4);
                                        let eq_14 = ctx.alu_eval(tp, BlockAluOp::I32Add, 1, 4);
                                        let add_p = {
                                            let a = tp.arena_mut();
                                            let sc = a.mk_const0(CONST_WASM_STEP);
                                            let op = mk_u32(a, u32::from(BlockAluOp::I32Add.opcode_byte()));
                                            let h = a.mk_app(sc, op);
                                            a.mk_app(h, p_in)
                                        };
                                        let rw_14 = tp.app_eq(add_p, eq_14);
                                        let p14_eq_p5 = tp.trans(assoc_p14, rw_14);
                                        let p14_eq_p5_s = tp.sym(p14_eq_p5);
                                        let p14_le_out = rw_u32_le_lhs(tp, out_in, p5_le_out, p14_eq_p5_s);
                                        let (_, p32_s1_vs) = ctx.dest_mem_pres(tp, st_s1.s_var, vs, out_in, pres_s1_vs);
                                        let imp_p1 = tp.forall_elim(&ctx.pl.logic, p32_s1_vs, p1_t);
                                        let g_p1 = tp.conj(&ctx.pl.logic, p1_lt_out, p14_le_out);
                                        let m_s1_vs_p1 = tp.mp(&ctx.pl.logic, imp_p1, g_p1);
                                        let m_s1_phi = tp.trans(m_s1_vs_p1, imm_mem_eq_phi);
                                        let m_ret_out4_phi = tp.trans(si2.val_eq, m_s1_phi);

                                        let m32_ret = {
                                            let a = tp.arena_mut();
                                            let c = a.mk_const0(CONST_VM_MEM32);
                                            a.mk_app(c, run_s1)
                                        };
                                        let rl_inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_lit, &[m32_ret, out_in]);
                                        let h_rl_r = tp.conj(&ctx.pl.logic, out_le_49000, m_out_1);
                                        let h_rl = tp.conj(&ctx.pl.logic, ch[10], h_rl_r);
                                        let rpn_raw = tp.mp(&ctx.pl.logic, rl_inst, h_rl);
                                        // Rewrite `(\x. MEM32 run_s1 (out+4))` -> `(\x. imm_phi)`!
                                        let f_eq = tp.abs(15, tu32, m_ret_out4_phi);
                                        let rpn_ctx = {
                                            let a = tp.arena_mut();
                                            let vf = a.mk_fvar(30, u32_u32);
                                            let p = mk_rpn_sem_app(a, m32_ret, out_in, out8_t, vf);
                                            mk_lam(a, 30, u32_u32, p)
                                        };
                                        let rw_rpn = tp.rewrite_ctx(rpn_ctx, f_eq);
                                        let rpn_th = tp.eq_mp(rw_rpn, rpn_raw);

                                        let p_le_p5 = ctx.le_add_right(tp, p_in, u5, p_q2, le_5_q2);
                                        let ge40_p5 = ctx.le_trans(tp, u40, p_in, p5_t, ch[8], p_le_p5);

                                        pack_compile_goal(
                                            ctx,
                                            tp,
                                            c_f,
                                            st_s1.run_eq,
                                            ret.globals[0],
                                            ret.globals[1],
                                            ret.globals[2],
                                            ge40_p5,
                                            p5_le_end,
                                            ge24576_out8,
                                            out8_le_49008,
                                            pres_ret_vs,
                                            ast_th,
                                            rpn_th,
                                        )
                                    })
                                })
                            },
                            |ctx, tp, st_f7, _| {
                                // Branch 3: `tag == 3` (WASM_STEP binop) vs fallthrough (return 2)
                                ctx.step_branch_split_cps(
                                    tp,
                                    &st_f7,
                                    |ctx, tp, st_t3, ne0_tag3| {
                                        let tag_eq3 = ctx.cmp_ne0_to_fact(tp, ne0_tag3);
                                        // Guard: p + 17 > end -> return 2
                                        ctx.step_guard_cps(tp, &st_t3, comp_goal_t, |ctx, tp, st_a, g_len17| {
                                            let p17_le_end = ctx.cmp_eq0_to_fact(tp, g_len17);
                                            // Guard: 6 header checks -> return 2
                                            ctx.step_guard_cps(tp, &st_a, comp_goal_t, |ctx, tp, st_b, g_hdr17| {
                                                let leaves = ctx.split_or_zero(tp, g_hdr17);
                                                let eq_h1 = ctx.cmp_eq0_to_fact(tp, leaves[0]); // mem8[p+1] = 3
                                                let eq_h2 = ctx.cmp_eq0_to_fact(tp, leaves[1]); // mem8[p+2] = 3
                                                let eq_h3 = ctx.cmp_eq0_to_fact(tp, leaves[2]); // mem8[p+3] = 2
                                                let eq_h4 = ctx.cmp_eq0_to_fact(tp, leaves[3]); // mem32[p+4] = 4
                                                let eq_h8 = ctx.cmp_eq0_to_fact(tp, leaves[4]); // mem32[p+8] = 0
                                                let eq_h12 = ctx.cmp_eq0_to_fact(tp, leaves[5]); // mem8[p+12] = 7

                                                let (pos_le_24, pos17_le_len) =
                                                    phi_view.pos_bounds(ctx, tp, p_in, 17, ch[8], ch[9], p17_le_end);
                                                let e0 = phi_view.mem8_eq_phi(ctx, tp, p_in, 0, 17, pos_le_24, pos17_le_len);
                                                let e0_s = tp.sym(e0);
                                                let g0_eq = tp.trans(e0_s, tag_eq3);
                                                let e1 = phi_view.mem8_eq_phi(ctx, tp, p_in, 1, 17, pos_le_24, pos17_le_len);
                                                let e1_s = tp.sym(e1);
                                                let g1_eq = tp.trans(e1_s, eq_h1);
                                                let e2 = phi_view.mem8_eq_phi(ctx, tp, p_in, 2, 17, pos_le_24, pos17_le_len);
                                                let e2_s = tp.sym(e2);
                                                let g2_eq = tp.trans(e2_s, eq_h2);
                                                let e3 = phi_view.mem8_eq_phi(ctx, tp, p_in, 3, 17, pos_le_24, pos17_le_len);
                                                let e3_s = tp.sym(e3);
                                                let g3_eq = tp.trans(e3_s, eq_h3);
                                                let e4 = phi_view.mem32_eq_phi(ctx, tp, p_in, 4, 17, pos_le_24, pos17_le_len);
                                                let e4_s = tp.sym(e4);
                                                let g4_eq = tp.trans(e4_s, eq_h4);
                                                let e8 = phi_view.mem32_eq_phi(ctx, tp, p_in, 8, 17, pos_le_24, pos17_le_len);
                                                let e8_s = tp.sym(e8);
                                                let g8_eq = tp.trans(e8_s, eq_h8);
                                                let e12 = phi_view.mem8_eq_phi(ctx, tp, p_in, 12, 17, pos_le_24, pos17_le_len);
                                                let e12_s = tp.sym(e12);
                                                let g12_eq = tp.trans(e12_s, eq_h12);
                                                let op_mem_eq_phi = phi_view.mem32_eq_phi(ctx, tp, p_in, 13, 17, pos_le_24, pos17_le_len);
                                                let pos13 = mk_u32_add(tp.arena_mut(), pos_in, u13);
                                                let op_phi_t = mk_bytes_get32(tp.arena_mut(), vphi, pos13);

                                                let p_le_24 = ctx.le_trans(tp, p_in, end_t, u24576, ch[9], end_le_24576);
                                                let p_q2 = le_q2_of_le_lit(ctx, tp, p_in, 24_576, p_le_24);
                                                let le_17_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 17, 0x3FFF_FFFF);
                                                let p_le_p17 = ctx.le_add_right(tp, p_in, u17, p_q2, le_17_q2);
                                                let p17_t = mk_u32_add(tp.arena_mut(), p_in, u17);
                                                let ge40_p17 = ctx.le_trans(tp, u40, p_in, p17_t, ch[8], p_le_p17);

                                                // Shared completion once an opcode branch `op_idx ∈ 0..5` has been matched!
                                                let op_table: [(u32, u32, BlockAluOp); 5] = [
                                                    (0x6a, 2, BlockAluOp::I32Add),
                                                    (0x6b, 3, BlockAluOp::I32Sub),
                                                    (0x6c, 4, BlockAluOp::I32Mul),
                                                    (0x73, 5, BlockAluOp::I32Xor),
                                                    (0x71, 6, BlockAluOp::I32And),
                                                ];

                                                let finish_binop = |ctx: &mut SymCtx,
                                                                    tp: &mut TheoryProof<'_>,
                                                                    st_call1_pre: SymState,
                                                                    op_idx: usize,
                                                                    wasm_op_eq_lit: Step|
                                                 -> Step {
                                                    let (op_byte, _rpn_op, alu) = op_table[op_idx];
                                                    // op_phi_t = U32Lit(op_byte)
                                                    let op_mem_s = tp.sym(op_mem_eq_phi);
                                                    let op_phi_eq_lit = tp.trans(op_mem_s, wasm_op_eq_lit);
                                                    // Build 5-way disjunction `op_ok` for `ast_parse_bin`
                                                    let op_ok = {
                                                        let o_terms: [TermId; 5] = {
                                                            let a = tp.arena_mut();
                                                            let (c0, c1, c2, c3, c4) = (
                                                                mk_u32(a, 0x6a),
                                                                mk_u32(a, 0x6b),
                                                                mk_u32(a, 0x6c),
                                                                mk_u32(a, 0x73),
                                                                mk_u32(a, 0x71),
                                                            );
                                                            [
                                                                a.mk_eq_typed(tu32, op_phi_t, c0),
                                                                a.mk_eq_typed(tu32, op_phi_t, c1),
                                                                a.mk_eq_typed(tu32, op_phi_t, c2),
                                                                a.mk_eq_typed(tu32, op_phi_t, c3),
                                                                a.mk_eq_typed(tu32, op_phi_t, c4),
                                                            ]
                                                        };
                                                        let tail_t = |tp: &mut TheoryProof<'_>, from: usize| -> TermId {
                                                            let mut cur = o_terms[4];
                                                            for j in (from..4).rev() {
                                                                cur = mk_c_or(tp.arena_mut(), o_terms[j], cur);
                                                            }
                                                            cur
                                                        };
                                                        let mut cur = if op_idx == 4 {
                                                            op_phi_eq_lit
                                                        } else {
                                                            let rhs = tail_t(tp, op_idx + 1);
                                                            tp.or_intro_l(&ctx.pl.logic, op_phi_eq_lit, rhs)
                                                        };
                                                        for j in (0..op_idx).rev() {
                                                            cur = tp.or_intro_r(&ctx.pl.logic, o_terms[j], cur);
                                                        }
                                                        cur
                                                    };

                                                    // Call 1 (LHS)
                                                    ctx.step_call_cps(tp, &st_call1_pre, |ctx, tp, h1| {
                                                        // Resume after Call 1 -> guard `res != 1` killed -> `VM_RET_VAL r_cal1 = 1`!
                                                        ctx.resume_after_call_cps(
                                                            tp,
                                                            &h1,
                                                            st_call1_pre.fuel_lt,
                                                            None,
                                                            &[],
                                                            |ctx, tp, st_after1, g_all1, m8_a1, m32_a1| {
                                                                ctx.step_guard_cps(tp, &st_after1, comp_goal_t, |ctx, tp, st_call2_pre, g_res1_eq0| {
                                                                    let cal1_ret_eq1 = ctx.cmp_eq0_to_fact(tp, g_res1_eq0); // VM_RET_VAL r_cal1 = 1
                                                                    // Transfer phi_view to h1.s_cal via h1.mem8_eq_cal / h1.mem32_eq_cal
                                                                    let view1 = transfer_phi_mem_eqs(ctx, tp, &phi_view, h1.s_cal, h1.mem8_eq_cal, h1.mem32_eq_cal);

                                                                    // Fire VmFuelInd IH at h1.s_cal!
                                                                    let ih1_imp = ctx.pl.p_forall_elim(tp, a_ih, h1.s_cal);
                                                                    let p_cal1_raw = ctx.pl.p_imp_elim(tp, ih1_imp, h1.fuel_lt_root);
                                                                    let b_p1 = tp.beta(p_comp, h1.s_cal);
                                                                    let imp_cal1 = tp.eq_mp(b_p1, p_cal1_raw);

                                                                    // Need bounds on VM_GLOBAL h1.s_cal 0 = p_in + 17, g1 = end_t, g2 = out_in
                                                                    let g0_1_s = tp.sym(h1.globals_cal[0]);
                                                                    let g2_1_s = tp.sym(h1.globals_cal[2]);
                                                                    let ge40_g0_1 = rw_u32_le_rhs(tp, u40, ge40_p17, g0_1_s);
                                                                    let g0_1_le_end = rw_u32_le_lhs(tp, end_t, p17_le_end, g0_1_s);
                                                                    let ge24_g2_1 = rw_u32_le_rhs(tp, u24576, ch[10], g2_1_s);

                                                                    let hyp_cal1 = ctx.pl.p_and_many(
                                                                        tp,
                                                                        &[
                                                                            h1.not_done_cal,
                                                                            h1.func_eq_cal,
                                                                            h1.pc_eq_cal,
                                                                            h1.mem_len_eq_cal,
                                                                            h1.ret_ok_cal,
                                                                            cal1_ret_eq1,
                                                                            h1.globals_cal[1],
                                                                            ch[7],
                                                                            ge40_g0_1,
                                                                            g0_1_le_end,
                                                                            ge24_g2_1,
                                                                            view1.fa_m8,
                                                                            view1.fa_m32,
                                                                        ],
                                                                    );
                                                                    let ex_fl = ctx.pl.p_imp_elim(tp, imp_cal1, hyp_cal1);
                                                                    let fl_fv = ctx.fresh_fv();
                                                                    let fl_t = tp.arena_mut().mk_fvar(fl_fv, u32_u32);
                                                                    let conj_fl_t = mk_compile_post_conj(tp.arena_mut(), h_lit, vphi, h1.s_cal, fl_t);
                                                                    let a_fl = tp.assume(conj_fl_t);
                                                                    let cfl = ctx.pl.p_and_split(tp, a_fl, 8);
                                                                    // cfl: 0=40<=g0(r1), 1=g0(r1)<=end, 2=g1(r1)=end, 3=24576<=g2(r1),
                                                                    //      4=g2(r1)<=49008, 5=pres(r1, s_cal1, g2(s_cal1)),
                                                                    //      6=AST(phi, g0(s_cal1)-40, g0(r1)-40, fl),
                                                                    //      7=RPN(m32(r1), g2(s_cal1), g2(r1), fl)

                                                                    let p1_t = mk_vm_global(tp.arena_mut(), h1.r_cal, u0);
                                                                    let out1_t = mk_vm_global(tp.arena_mut(), h1.r_cal, u2);
                                                                    let _ = g_all1;

                                                                    // Rewrite pres/rpn in cfl from g2(s_cal1) to out_in!
                                                                    let pres_r1_scal1 = {
                                                                        let pctx = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let p = mk_mem_preserved_below_app(a, h1.r_cal, h1.s_cal, v);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw = tp.rewrite_ctx(pctx, h1.globals_cal[2]);
                                                                        tp.eq_mp(rw, cfl[5])
                                                                    };
                                                                    let pres_scal1_vs = ctx.mem_pres_of_mem_eqs(tp, h1.s_cal, vs, out_in, h1.mem8_eq_cal, h1.mem32_eq_cal);
                                                                    let pres_r1_vs = ctx.mem_pres_trans_at(tp, h1.r_cal, h1.s_cal, vs, out_in, pres_r1_scal1, pres_scal1_vs);

                                                                    let rpn_fl_r1 = {
                                                                        let pctx = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let c = a.mk_const0(CONST_VM_MEM32);
                                                                            let m32 = a.mk_app(c, h1.r_cal);
                                                                            let p = mk_rpn_sem_app(a, m32, v, out1_t, fl_t);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw = tp.rewrite_ctx(pctx, h1.globals_cal[2]);
                                                                        tp.eq_mp(rw, cfl[7])
                                                                    };

                                                                    // Rewrite AST start: g0(s_cal1) - 40 = (p_in + 17) - 40 = pos_in + 17
                                                                    let ast_fl = {
                                                                        let pctx1 = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let v_sub = mk_u32_op(a, BlockAluOp::I32Sub, v, u40);
                                                                            let p1_sub = mk_u32_op(a, BlockAluOp::I32Sub, p1_t, u40);
                                                                            let p = mk_ast_parse_app(a, vphi, v_sub, p1_sub, fl_t);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw1 = tp.rewrite_ctx(pctx1, h1.globals_cal[0]);
                                                                        let s1 = tp.eq_mp(rw1, cfl[6]);
                                                                        let sac17 = ctx.sub_add_comm(tp, p_in, u17, u40);
                                                                        let sac17_s = tp.sym(sac17);
                                                                        let pctx2 = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let p1_sub = mk_u32_op(a, BlockAluOp::I32Sub, p1_t, u40);
                                                                            let p = mk_ast_parse_app(a, vphi, v, p1_sub, fl_t);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw2 = tp.rewrite_ctx(pctx2, sac17_s);
                                                                        tp.eq_mp(rw2, s1)
                                                                    };

                                                                    // Update st_call2_pre's g1 to end_t via cfl[2]
                                                                    let mut st_c2 = st_call2_pre;
                                                                    st_c2.globals[1] = tp.trans(st_c2.globals[1], cfl[2]);
                                                                    let _ = (m8_a1, m32_a1);

                                                                    // Call 2 (RHS)
                                                                    let goal_fl = ctx.step_call_cps(tp, &st_c2, |ctx, tp, h2| {
                                                                        ctx.resume_after_call_cps(
                                                                            tp,
                                                                            &h2,
                                                                            st_c2.fuel_lt,
                                                                            None,
                                                                            &[],
                                                                            |ctx, tp, st_after2, _, _, _| {
                                                                                ctx.step_guard_cps(tp, &st_after2, comp_goal_t, |ctx, tp, st_post2, g_res2_eq0| {
                                                                                    let cal2_ret_eq1 = ctx.cmp_eq0_to_fact(tp, g_res2_eq0);
                                                                                    // Transfer phi_view: vs -> r1 (via pres_r1_vs at out_in >= 24576) -> h2.s_cal (via mem8/32_eq_cal)
                                                                                    let view_r1 = phi_view.transfer_via_mem_pres(ctx, tp, h1.r_cal, out_in, ch[10], pres_r1_vs);
                                                                                    let view2 = transfer_phi_mem_eqs(ctx, tp, &view_r1, h2.s_cal, h2.mem8_eq_cal, h2.mem32_eq_cal);

                                                                                    let ih2_imp = ctx.pl.p_forall_elim(tp, a_ih, h2.s_cal);
                                                                                    let p_cal2_raw = ctx.pl.p_imp_elim(tp, ih2_imp, h2.fuel_lt_root);
                                                                                    let b_p2 = tp.beta(p_comp, h2.s_cal);
                                                                                    let imp_cal2 = tp.eq_mp(b_p2, p_cal2_raw);

                                                                                    let g0_2_s = tp.sym(h2.globals_cal[0]);
                                                                                    let g2_2_s = tp.sym(h2.globals_cal[2]);
                                                                                    let ge40_g0_2 = rw_u32_le_rhs(tp, u40, cfl[0], g0_2_s);
                                                                                    let g0_2_le_end = rw_u32_le_lhs(tp, end_t, cfl[1], g0_2_s);
                                                                                    let ge24_g2_2 = rw_u32_le_rhs(tp, u24576, cfl[3], g2_2_s);

                                                                                    let hyp_cal2 = ctx.pl.p_and_many(
                                                                                        tp,
                                                                                        &[
                                                                                            h2.not_done_cal,
                                                                                            h2.func_eq_cal,
                                                                                            h2.pc_eq_cal,
                                                                                            h2.mem_len_eq_cal,
                                                                                            h2.ret_ok_cal,
                                                                                            cal2_ret_eq1,
                                                                                            h2.globals_cal[1],
                                                                                            ch[7],
                                                                                            ge40_g0_2,
                                                                                            g0_2_le_end,
                                                                                            ge24_g2_2,
                                                                                            view2.fa_m8,
                                                                                            view2.fa_m32,
                                                                                        ],
                                                                                    );
                                                                                    let ex_fr = ctx.pl.p_imp_elim(tp, imp_cal2, hyp_cal2);
                                                                                    let fr_fv = ctx.fresh_fv();
                                                                                    let fr_t = tp.arena_mut().mk_fvar(fr_fv, u32_u32);
                                                                                    let conj_fr_t = mk_compile_post_conj(tp.arena_mut(), h_lit, vphi, h2.s_cal, fr_t);
                                                                                    let a_fr = tp.assume(conj_fr_t);
                                                                                    let cfr = ctx.pl.p_and_split(tp, a_fr, 8);

                                                                                    let p2_t = mk_vm_global(tp.arena_mut(), h2.r_cal, u0);
                                                                                    let out2_t = mk_vm_global(tp.arena_mut(), h2.r_cal, u2);

                                                                                    let pres_r2_scal2 = {
                                                                                        let pctx = {
                                                                                            let a = tp.arena_mut();
                                                                                            let v = a.mk_fvar(30, tu32);
                                                                                            let p = mk_mem_preserved_below_app(a, h2.r_cal, h2.s_cal, v);
                                                                                            mk_lam(a, 30, tu32, p)
                                                                                        };
                                                                                        let rw = tp.rewrite_ctx(pctx, h2.globals_cal[2]);
                                                                                        tp.eq_mp(rw, cfr[5])
                                                                                    };
                                                                                    let pres_scal2_r1 = ctx.mem_pres_of_mem_eqs(tp, h2.s_cal, h1.r_cal, out1_t, h2.mem8_eq_cal, h2.mem32_eq_cal);
                                                                                    let pres_r2_r1 = ctx.mem_pres_trans_at(tp, h2.r_cal, h2.s_cal, h1.r_cal, out1_t, pres_r2_scal2, pres_scal2_r1);

                                                                                    let rpn_fr_r2 = {
                                                                                        let pctx = {
                                                                                            let a = tp.arena_mut();
                                                                                            let v = a.mk_fvar(30, tu32);
                                                                                            let c = a.mk_const0(CONST_VM_MEM32);
                                                                                            let m32 = a.mk_app(c, h2.r_cal);
                                                                                            let p = mk_rpn_sem_app(a, m32, v, out2_t, fr_t);
                                                                                            mk_lam(a, 30, tu32, p)
                                                                                        };
                                                                                        let rw = tp.rewrite_ctx(pctx, h2.globals_cal[2]);
                                                                                        tp.eq_mp(rw, cfr[7])
                                                                                    };

                                                                                    let ast_fr = {
                                                                                        let pctx = {
                                                                                            let a = tp.arena_mut();
                                                                                            let v = a.mk_fvar(30, tu32);
                                                                                            let v_sub = mk_u32_op(a, BlockAluOp::I32Sub, v, u40);
                                                                                            let p2_sub = mk_u32_op(a, BlockAluOp::I32Sub, p2_t, u40);
                                                                                            let p = mk_ast_parse_app(a, vphi, v_sub, p2_sub, fr_t);
                                                                                            mk_lam(a, 30, tu32, p)
                                                                                        };
                                                                                        let rw = tp.rewrite_ctx(pctx, h2.globals_cal[0]);
                                                                                        tp.eq_mp(rw, cfr[6])
                                                                                    };

                                                                                    // Guard `out2 >= 49000` -> return 2
                                                                                    let mut st_p2 = st_post2;
                                                                                    st_p2.globals[1] = tp.trans(st_p2.globals[1], cfr[2]);
                                                                                    let goal_fr = ctx.step_guard_cps(tp, &st_p2, comp_goal_t, |ctx, tp, st_emit, g_out2_eq0| {
                                                                                        let out2_lt_49000 = ctx.cmp_eq0_to_fact(tp, g_out2_eq0);
                                                                                        let out2_le_49000 = ctx.lt_imp_le(tp, out2_t, u49000, out2_lt_49000);
                                                                                        let out2_q2 = le_q2_of_le_lit(ctx, tp, out2_t, 49_000, out2_le_49000);
                                                                                        let out2_4 = mk_u32_add(tp.arena_mut(), out2_t, u4);
                                                                                        let out2_8 = mk_u32_add(tp.arena_mut(), out2_t, u8);
                                                                                        let out2_le_out2_4 = ctx.le_add_right(tp, out2_t, u4, out2_q2, le_4_q2);
                                                                                        let out2_le_out2_8 = ctx.le_add_right(tp, out2_t, u8, out2_q2, le_8_q2);
                                                                                        let ge24_out2_8 = ctx.le_trans(tp, u24576, out2_t, out2_8, cfr[3], out2_le_out2_8);
                                                                                        let out2_8_le_49008 = add_const_le_lit(ctx, tp, out2_t, 49_000, 8, out2_le_49000);

                                                                                        // Store 1 (mem32[out2] = rpn_op) -> Jump -> Store 2 (mem32[out2+4] = 0; Return 1)
                                                                                        ctx.step_jump_cps(tp, &st_emit, |ctx, tp, st_s1| {
                                                                                            let si1 = st_s1.last_store.expect("binop store 1");
                                                                                            let pres_s1_em = ctx.mem_pres_of_store_info(tp, st_s1.s_var, si1, out2_q2);
                                                                                            let pres_em_r2 = ctx.mem_pres_of_mem_eqs(
                                                                                                tp,
                                                                                                st_emit.s_var,
                                                                                                h2.r_cal,
                                                                                                out2_t,
                                                                                                st_emit.mem8_eq.expect("em m8"),
                                                                                                st_emit.mem32_eq.expect("em m32"),
                                                                                            );
                                                                                            let pres_s1_r2 = ctx.mem_pres_trans_at(tp, st_s1.s_var, st_emit.s_var, h2.r_cal, out2_t, pres_s1_em, pres_em_r2);

                                                                                            let ret = ctx.step_return_sound(tp, &st_s1);
                                                                                            let si2 = ret.last_store.expect("binop store 2");
                                                                                            let run_s1 = mk_vm_run(tp.arena_mut(), h_lit, st_s1.s_var);
                                                                                            let out2_4_le = add_const_le_lit(ctx, tp, out2_t, 49_000, 4, out2_le_49000);
                                                                                            let out2_4_q2 = le_q2_of_le_lit(ctx, tp, out2_4, 49_004, out2_4_le);
                                                                                            let pres_ret_s1_4 = ctx.mem_pres_of_store_info(tp, run_s1, si2, out2_4_q2);
                                                                                            let pres_ret_s1 = ctx.mem_pres_mono_at(tp, run_s1, st_s1.s_var, out2_t, out2_4, out2_le_out2_4, pres_ret_s1_4);
                                                                                            let pres_ret_r2 = ctx.mem_pres_trans_at(tp, run_s1, st_s1.s_var, h2.r_cal, out2_t, pres_ret_s1, pres_s1_r2);

                                                                                            // Bounds from rpn_sem_bounds: out_in <= out1_t <= out2_t
                                                                                            let m32_r1 = {
                                                                                                let a = tp.arena_mut();
                                                                                                let c = a.mk_const0(CONST_VM_MEM32);
                                                                                                a.mk_app(c, h1.r_cal)
                                                                                            };
                                                                                            let m32_r2 = {
                                                                                                let a = tp.arena_mut();
                                                                                                let c = a.mk_const0(CONST_VM_MEM32);
                                                                                                a.mk_app(c, h2.r_cal)
                                                                                            };
                                                                                            let m32_ret = {
                                                                                                let a = tp.arena_mut();
                                                                                                let c = a.mk_const0(CONST_VM_MEM32);
                                                                                                a.mk_app(c, run_s1)
                                                                                            };
                                                                                            let bf1 = tp.forall_elim_many(&ctx.pl.logic, r_rpn_bounds, &[m32_r1, out_in, out1_t, fl_t]);
                                                                                            let b_fl = tp.mp(&ctx.pl.logic, bf1, rpn_fl_r1);
                                                                                            let b_fl_r = tp.conj_r(&ctx.pl.logic, b_fl);
                                                                                            let out_le_out1 = tp.conj_l(&ctx.pl.logic, b_fl_r);
                                                                                            let bf2 = tp.forall_elim_many(&ctx.pl.logic, r_rpn_bounds, &[m32_r2, out1_t, out2_t, fr_t]);
                                                                                            let b_fr = tp.mp(&ctx.pl.logic, bf2, rpn_fr_r2);
                                                                                            let b_fr_r = tp.conj_r(&ctx.pl.logic, b_fr);
                                                                                            let out1_le_out2 = tp.conj_l(&ctx.pl.logic, b_fr_r);

                                                                                            // Chain memory preservation: ret ~_{out1} r1 and ret ~_{out} vs
                                                                                            let pres_ret_r2_1 = ctx.mem_pres_mono_at(tp, run_s1, h2.r_cal, out1_t, out2_t, out1_le_out2, pres_ret_r2);
                                                                                            let pres_ret_r1 = ctx.mem_pres_trans_at(tp, run_s1, h2.r_cal, h1.r_cal, out1_t, pres_ret_r2_1, pres_r2_r1);
                                                                                            let pres_ret_r1_0 = ctx.mem_pres_mono_at(tp, run_s1, h1.r_cal, out_in, out1_t, out_le_out1, pres_ret_r1);
                                                                                            let pres_ret_vs = ctx.mem_pres_trans_at(tp, run_s1, h1.r_cal, vs, out_in, pres_ret_r1_0, pres_r1_vs);

                                                                                            // Frame-lift rpn_fl_r1 and rpn_fr_r2 to m32_ret!
                                                                                            let (_, ag_ret_r1) = ctx.dest_mem_pres(tp, run_s1, h1.r_cal, out1_t, pres_ret_r1);
                                                                                            let (_, ag_ret_r2) = ctx.dest_mem_pres(tp, run_s1, h2.r_cal, out2_t, pres_ret_r2);
                                                                                            let out1_refl = ctx.le_refl(tp, out1_t);
                                                                                            let out2_refl = ctx.le_refl(tp, out2_t);
                                                                                            let rpn_fl_ret = {
                                                                                                let inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_frame, &[m32_ret, m32_r1, out_in, out1_t, fl_t, out1_t]);
                                                                                                let hr = tp.conj(&ctx.pl.logic, out1_refl, ag_ret_r1);
                                                                                                let h = tp.conj(&ctx.pl.logic, rpn_fl_r1, hr);
                                                                                                tp.mp(&ctx.pl.logic, inst, h)
                                                                                            };
                                                                                            let rpn_fr_ret = {
                                                                                                let inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_frame, &[m32_ret, m32_r2, out1_t, out2_t, fr_t, out2_t]);
                                                                                                let hr = tp.conj(&ctx.pl.logic, out2_refl, ag_ret_r2);
                                                                                                let h = tp.conj(&ctx.pl.logic, rpn_fr_r2, hr);
                                                                                                tp.mp(&ctx.pl.logic, inst, h)
                                                                                            };

                                                                                            // mem32[run_s1, out2] = rpn_op
                                                                                            let out2_lt_4 = lt_add_pos(ctx, tp, out2_t, 4, out2_q2);
                                                                                            let out2_4_refl = ctx.le_refl(tp, out2_4);
                                                                                            let (_, p32_r_s1) = ctx.dest_mem_pres(tp, run_s1, st_s1.s_var, out2_4, pres_ret_s1_4);
                                                                                            let g_o2 = tp.conj(&ctx.pl.logic, out2_lt_4, out2_4_refl);
                                                                                            let imp_o2 = tp.forall_elim(&ctx.pl.logic, p32_r_s1, out2_t);
                                                                                            let m_o2_eq = tp.mp(&ctx.pl.logic, imp_o2, g_o2);
                                                                                            let m_out2_op = tp.trans(m_o2_eq, si1.val_eq);

                                                                                            // Apply r_rpn_bins[op_idx]
                                                                                            let rpn_th = {
                                                                                                let inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_bins[op_idx], &[m32_ret, out_in, out1_t, out2_t, fl_t, fr_t]);
                                                                                                let mut h = tp.conj(&ctx.pl.logic, rpn_fl_ret, rpn_fr_ret);
                                                                                                h = tp.conj(&ctx.pl.logic, m_out2_op, h);
                                                                                                h = tp.conj(&ctx.pl.logic, out2_le_49000, h);
                                                                                                h = tp.conj(&ctx.pl.logic, cfr[3], h);
                                                                                                tp.mp(&ctx.pl.logic, inst, h)
                                                                                            };

                                                                                            // Apply r_ast_bin and rewrite `WASM_STEP op_phi_t` -> `WASM_STEP U32Lit(op_byte)`!
                                                                                            let bf = {
                                                                                                let a = tp.arena_mut();
                                                                                                let vx = a.mk_fvar(15, tu32);
                                                                                                let flx = a.mk_app(fl_t, vx);
                                                                                                let frx = a.mk_app(fr_t, vx);
                                                                                                let op_body = mk_u32_op(a, alu, flx, frx);
                                                                                                mk_lam(a, 15, tu32, op_body)
                                                                                            };
                                                                                            let ast_th = {
                                                                                                let p1_sub = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p1_t, u40);
                                                                                                let p2_sub = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p2_t, u40);
                                                                                                let inst = tp.forall_elim_many(&ctx.pl.logic, r_ast_bin, &[vphi, pos_in, p1_sub, p2_sub, fl_t, fr_t]);
                                                                                                let mut h = tp.conj(&ctx.pl.logic, ast_fl, ast_fr);
                                                                                                for &x in [pos_le_24, pos17_le_len, g0_eq, g1_eq, g2_eq, g3_eq, g4_eq, g8_eq, g12_eq, op_ok].iter().rev() {
                                                                                                    h = tp.conj(&ctx.pl.logic, x, h);
                                                                                                }
                                                                                                let raw = tp.mp(&ctx.pl.logic, inst, h);
                                                                                                // Rewrite `op_phi_t` -> `U32Lit(op_byte)` inside `bf`
                                                                                                let sc = tp.arena_mut().mk_const0(CONST_WASM_STEP);
                                                                                                let vx = tp.arena_mut().mk_fvar(15, tu32);
                                                                                                let flx = tp.arena_mut().mk_app(fl_t, vx);
                                                                                                let frx = tp.arena_mut().mk_app(fr_t, vx);
                                                                                                let r_flx = tp.refl(flx);
                                                                                                let r_frx = tp.refl(frx);
                                                                                                let s1 = tp.app_eq(sc, op_phi_eq_lit);
                                                                                                let s2 = tp.mk_comb(s1, r_flx);
                                                                                                let s3 = tp.mk_comb(s2, r_frx);
                                                                                                let fn_eq = tp.abs(15, tu32, s3);
                                                                                                let actx = {
                                                                                                    let a = tp.arena_mut();
                                                                                                    let v = a.mk_fvar(30, u32_u32);
                                                                                                    let p = mk_ast_parse_app(a, vphi, pos_in, p2_sub, v);
                                                                                                    mk_lam(a, 30, u32_u32, p)
                                                                                                };
                                                                                                let rw_a = tp.rewrite_ctx(actx, fn_eq);
                                                                                                tp.eq_mp(rw_a, raw)
                                                                                            };
                                                                                            let _ = op_byte;

                                                                                            pack_compile_goal(
                                                                                                ctx,
                                                                                                tp,
                                                                                                bf,
                                                                                                st_s1.run_eq,
                                                                                                ret.globals[0],
                                                                                                ret.globals[1],
                                                                                                ret.globals[2],
                                                                                                cfr[0],
                                                                                                cfr[1],
                                                                                                ge24_out2_8,
                                                                                                out2_8_le_49008,
                                                                                                pres_ret_vs,
                                                                                                ast_th,
                                                                                                rpn_th,
                                                                                            )
                                                                                        })
                                                                                    });
                                                                                    ctx.pl.p_exists_elim(tp, ex_fr, fr_fv, u32_u32, conj_fr_t, goal_fr)
                                                                                })
                                                                            },
                                                                        )
                                                                    });
                                                                    ctx.pl.p_exists_elim(tp, ex_fl, fl_fv, u32_u32, conj_fl_t, goal_fl)
                                                                })
                                                            },
                                                        )
                                                    })
                                                };

                                                // Recursively walk the 5 opcode `if (wasm_op == op_k) rpn_op = ...` blocks!
                                                // Once any opcode matches, rewrite `local 2 := U32Lit(op_byte)` so all remaining
                                                // `if`s fold to concrete `0` with ZERO branching!
                                                fn walk_op_ifs<F>(
                                                    ctx: &mut SymCtx,
                                                    tp: &mut TheoryProof<'_>,
                                                    st: SymState,
                                                    idx: usize,
                                                    matched: Option<(usize, Step)>,
                                                    comp_goal_t: TermId,
                                                    finish: &F,
                                                ) -> Step
                                                where
                                                    F: Fn(&mut SymCtx, &mut TheoryProof<'_>, SymState, usize, Step) -> Step,
                                                {
                                                    if idx == 5 {
                                                        // Now at `if (rpn_op == 0) return 2;`!
                                                        return match matched {
                                                            None => {
                                                                // rpn_op == 0 is concrete 1 -> taken -> Return 2 killed!
                                                                ctx.step_guard_cps(tp, &st, comp_goal_t, |_, _, _, _| {
                                                                    unreachable!("rpn_op==0 must take return 2")
                                                                })
                                                            }
                                                            Some((op_idx, eq_lit)) => {
                                                                // rpn_op == 0 is concrete 0 -> fallthrough -> Call 1!
                                                                ctx.step_guard_cps(tp, &st, comp_goal_t, |ctx, tp, st_call1, _| {
                                                                    finish(ctx, tp, st_call1, op_idx, eq_lit)
                                                                })
                                                            }
                                                        };
                                                    }
                                                    match matched {
                                                        Some(_) => {
                                                            // `local 2` is already a concrete U32Lit distinct from op_table[idx] -> folds to 0!
                                                            ctx.step_branch_split_cps(
                                                                tp,
                                                                &st,
                                                                |_, _, _, _| unreachable!("already matched distinct opcode"),
                                                                |ctx, tp, st_next, _| {
                                                                    walk_op_ifs(ctx, tp, st_next, idx + 1, matched, comp_goal_t, finish)
                                                                },
                                                            )
                                                        }
                                                        None => {
                                                            ctx.step_branch_split_cps(
                                                                tp,
                                                                &st,
                                                                |ctx, tp, st_then, ne0| {
                                                                    let eq_lit = ctx.cmp_ne0_to_fact(tp, ne0); // mem32[p+13] = U32Lit(op_byte)
                                                                    // Step `rpn_op := ...` jump block and rewrite local 2 := U32Lit(op_byte)
                                                                    ctx.step_jump_cps(tp, &st_then, |ctx, tp, mut st_after| {
                                                                        st_after.locals[2] = tp.trans(st_after.locals[2], eq_lit);
                                                                        walk_op_ifs(ctx, tp, st_after, idx + 1, Some((idx, eq_lit)), comp_goal_t, finish)
                                                                    })
                                                                },
                                                                |ctx, tp, st_else, _| {
                                                                    walk_op_ifs(ctx, tp, st_else, idx + 1, None, comp_goal_t, finish)
                                                                },
                                                            )
                                                        }
                                                    }
                                                }

                                                walk_op_ifs(ctx, tp, st_b, 0, None, comp_goal_t, &finish_binop)
                                            })
                                        })
                                    },
                                    |ctx, tp, st_other, _| {
                                        ctx.kill_return_non1(tp, &st_other, None, comp_goal_t)
                                    },
                                )
                            },
                        )
                    },
                )
            })
        })
    });

    // Close VmFuelInd!
    let imp_ch = ctx.pl.p_imp_intro(&mut tp, comp_hyp_t, compile_res);
    let b_ps = tp.beta(p_comp, vs);
    let p_vs = tp.eq_mp_rev(b_ps, imp_ch);
    let step_imp = ctx.pl.p_imp_intro(&mut tp, ih_t, p_vs);
    let all_step = ctx.pl.p_forall_intro(&mut tp, 1, ts, step_imp);
    let ind_inst = ctx.pl.p_forall_elim(&mut tp, fuel_ind_ax, p_comp);
    let all_p = ctx.pl.p_imp_elim(&mut tp, ind_inst, all_step);
    let p_vs_final = ctx.pl.p_forall_elim(&mut tp, all_p, vs);
    let imp_final = tp.eq_mp(b_ps, p_vs_final);
    let fa_s = ctx.pl.p_forall_intro(&mut tp, 1, ts, imp_final);
    let _fa_phi = ctx.pl.p_forall_intro(&mut tp, 0, tb, fa_s);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

// ============================================================================
// Part 3: `admit_k1_unconditional_soundness` — Full `CheckerSound(K_1)`
// ============================================================================

/// Admits a **100% UNCONDITIONAL** `K_1.wasm` soundness theorem in `Core`:
/// ```text
/// ⊢ C_CHECKER_SOUND (HashLit k1_hash)
///   /\ WASM_BYTES (HashLit k1_hash) = BytesLit(k1_wasm)
///   /\ EVAL_WASM (HashLit k1_hash) valid_in valid_fuel = Ok(1)
///   /\ EVAL_WASM (HashLit k1_hash) reject_in reject_fuel = Ok(0)
///   /\ EVAL_WASM (HashLit k1_hash) fallback_in fallback_fuel = Ok(2)
///   /\ EVAL_WASM (HashLit k1_hash) valid_in 0 = Trap(OutOfFuel)
/// ```
///
/// Conclusion of the reusable single-iteration 34-probe loop lemma for `K_1` func 2.
fn mk_k1_probe_step_concl(a: &mut HolArena, k1_hash: Hash, loop_pc: u32) -> TermId {
    let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));

    let vs = a.mk_fvar(10, ts);
    let vp_s = a.mk_fvar(11, tu32);
    let vp_e = a.mk_fvar(12, tu32);
    let vq_s = a.mk_fvar(13, tu32);
    let vq_e = a.mk_fvar(14, tu32);
    let vcp = a.mk_fvar(15, tu32);
    let vx = a.mk_fvar(16, tu32);
    let vfp = a.mk_fvar(17, u32_u32);
    let vfq = a.mk_fvar(18, u32_u32);
    let vs2 = a.mk_fvar(19, ts);

    let (u0, u1, u2, u34, u49152, u65536, u_lpc) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 34),
        mk_u32(a, 49_152),
        mk_u32(a, 65_536),
        mk_u32(a, loop_pc),
    );

    let m32_s = {
        let c = a.mk_const0(CONST_VM_MEM32);
        a.mk_app(c, vs)
    };
    let run_s = mk_vm_run(a, h_lit, vs);
    let h0 = mk_rpn_sem_app(a, m32_s, vp_s, vp_e, vfp);
    let h1 = mk_u32_le(a, vp_e, u49152);
    let h2 = mk_rpn_sem_app(a, m32_s, vq_s, vq_e, vfq);
    let h3 = mk_u32_le(a, vq_e, u49152);
    let h4 = {
        let d = mk_vm_done(a, vs);
        a.mk_not(d)
    };
    let h5 = {
        let f = mk_vm_func(a, vs);
        a.mk_eq_typed(tu32, f, u2)
    };
    let h6 = {
        let p = mk_vm_pc(a, vs);
        a.mk_eq_typed(tu32, p, u_lpc)
    };
    let h7 = {
        let ml = mk_vm_mem_len(a, vs);
        a.mk_eq_typed(tu32, ml, u65536)
    };
    let h8 = {
        let idx = mk_u32(a, 3);
        let l = mk_vm_local(a, vs, idx);
        a.mk_eq_typed(tu32, l, vcp)
    };
    let h9 = {
        let idx = mk_u32(a, 4);
        let l = mk_vm_local(a, vs, idx);
        a.mk_eq_typed(tu32, l, vp_s)
    };
    let h10 = {
        let idx = mk_u32(a, 5);
        let l = mk_vm_local(a, vs, idx);
        a.mk_eq_typed(tu32, l, vp_e)
    };
    let h11 = {
        let idx = mk_u32(a, 6);
        let l = mk_vm_local(a, vs, idx);
        a.mk_eq_typed(tu32, l, vq_s)
    };
    let h12 = {
        let idx = mk_u32(a, 7);
        let l = mk_vm_local(a, vs, idx);
        a.mk_eq_typed(tu32, l, vq_e)
    };
    let h13 = {
        let idx = mk_u32(a, 9);
        let l = mk_vm_local(a, vs, idx);
        a.mk_eq_typed(tu32, l, vx)
    };
    let h14 = {
        let ge = mk_u32_op(a, BlockAluOp::I32GeU, vx, u34);
        a.mk_eq_typed(tu32, ge, u0)
    };
    let h15 = mk_vm_ret_ok(a, run_s);
    let h16 = {
        let rv = mk_vm_ret_val(a, run_s);
        a.mk_eq_typed(tu32, rv, u1)
    };
    let hyp = mk_p_and_many(
        a,
        &[h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16],
    );

    let fp_eq_fq = {
        let fx = a.mk_app(vfp, vx);
        let gx = a.mk_app(vfq, vx);
        a.mk_eq_typed(tu32, fx, gx)
    };
    let m32_s2 = {
        let c = a.mk_const0(CONST_VM_MEM32);
        a.mk_app(c, vs2)
    };
    let run_s2 = mk_vm_run(a, h_lit, vs2);
    let c0 = a.mk_eq_typed(ts, run_s2, run_s);
    let c1 = mk_rpn_sem_app(a, m32_s2, vp_s, vp_e, vfp);
    let c2 = mk_rpn_sem_app(a, m32_s2, vq_s, vq_e, vfq);
    let c3 = {
        let d = mk_vm_done(a, vs2);
        a.mk_not(d)
    };
    let c4 = {
        let f = mk_vm_func(a, vs2);
        a.mk_eq_typed(tu32, f, u2)
    };
    let c5 = {
        let p = mk_vm_pc(a, vs2);
        a.mk_eq_typed(tu32, p, u_lpc)
    };
    let c6 = {
        let ml = mk_vm_mem_len(a, vs2);
        a.mk_eq_typed(tu32, ml, u65536)
    };
    let c7 = {
        let idx = mk_u32(a, 3);
        let l = mk_vm_local(a, vs2, idx);
        a.mk_eq_typed(tu32, l, vcp)
    };
    let c8 = {
        let idx = mk_u32(a, 4);
        let l = mk_vm_local(a, vs2, idx);
        a.mk_eq_typed(tu32, l, vp_s)
    };
    let c9 = {
        let idx = mk_u32(a, 5);
        let l = mk_vm_local(a, vs2, idx);
        a.mk_eq_typed(tu32, l, vp_e)
    };
    let c10 = {
        let idx = mk_u32(a, 6);
        let l = mk_vm_local(a, vs2, idx);
        a.mk_eq_typed(tu32, l, vq_s)
    };
    let c11 = {
        let idx = mk_u32(a, 7);
        let l = mk_vm_local(a, vs2, idx);
        a.mk_eq_typed(tu32, l, vq_e)
    };
    let c12 = {
        let idx = mk_u32(a, 9);
        let l = mk_vm_local(a, vs2, idx);
        let x1 = mk_u32_add(a, vx, u1);
        a.mk_eq_typed(tu32, l, x1)
    };
    let ex_body = mk_p_and_many(a, &[c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]);
    let ex_s2 = a.mk_exists(19, ts, ex_body, 900);
    let post = a.mk_and(fp_eq_fq, ex_s2);
    let body = a.mk_imp(hyp, post);
    let f8 = a.mk_forall(18, u32_u32, body);
    let f7 = a.mk_forall(17, u32_u32, f8);
    let f6 = a.mk_forall(16, tu32, f7);
    let f5 = a.mk_forall(15, tu32, f6);
    let f4 = a.mk_forall(14, tu32, f5);
    let f3 = a.mk_forall(13, tu32, f4);
    let f2 = a.mk_forall(12, tu32, f3);
    let f1 = a.mk_forall(11, tu32, f2);
    a.mk_forall(10, ts, f1)
}

/// Admits the single-iteration 34-probe loop lemma for `K_1` func 2, keeping
/// `admit_k1_unconditional_soundness` compact (~35k ops, well under `MAX_HOLB_OPS`).
#[inline(never)]
fn admit_k1_probe_step(
    core: &mut Core,
    sem: &DetVmSemHashes,
    k1_hash: Hash,
    k1_mod: &DetModule,
    eval_thm: Hash,
    loop_pc: u32,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let u49152 = mk_u32(&mut a, 49_152);

    let eval_c = mk_k1_eval_sound_concl(&mut a, k1_hash);
    let rpn_frame_c = {
        let (m1, m0, s, e, f, lim) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, u32_u32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, tu32),
        );
        let va = a.mk_fvar(19, tu32);
        let u4 = mk_u32(&mut a, 4);
        let r0 = mk_rpn_sem_app(&mut a, m0, s, e, f);
        let le = mk_u32_le(&mut a, e, lim);
        let ag = {
            let g1 = mk_u32_lt(&mut a, va, lim);
            let a4 = mk_u32_add(&mut a, va, u4);
            let g2 = mk_u32_le(&mut a, a4, lim);
            let g = mk_c_and(&mut a, g1, g2);
            let m1a = a.mk_app(m1, va);
            let m0a = a.mk_app(m0, va);
            let eq = a.mk_eq_typed(tu32, m1a, m0a);
            let imp = mk_c_imp(&mut a, g, eq);
            mk_c_forall(&mut a, 19, tu32, imp)
        };
        let r1 = mk_rpn_sem_app(&mut a, m1, s, e, f);
        let h = mk_c_and_many(&mut a, &[r0, le, ag]);
        let imp = mk_c_imp(&mut a, h, r1);
        mk_forall_many(
            &mut a,
            &[(0, u32_u32), (1, u32_u32), (2, tu32), (3, tu32), (4, u32_u32), (5, tu32)],
            imp,
        )
    };

    let concl_target = mk_k1_probe_step_concl(&mut a, k1_hash, loop_pc);
    let (vs, vp_s, vp_e, vq_s, vq_e, vcp, vx, vfp, vfq, vs2) = (
        a.mk_fvar(10, ts),
        a.mk_fvar(11, tu32),
        a.mk_fvar(12, tu32),
        a.mk_fvar(13, tu32),
        a.mk_fvar(14, tu32),
        a.mk_fvar(15, tu32),
        a.mk_fvar(16, tu32),
        a.mk_fvar(17, u32_u32),
        a.mk_fvar(18, u32_u32),
        a.mk_fvar(19, ts),
    );
    let (u0, u1, u2, u34, u65536, u_lpc) = (
        mk_u32(&mut a, 0),
        mk_u32(&mut a, 1),
        mk_u32(&mut a, 2),
        mk_u32(&mut a, 34),
        mk_u32(&mut a, 65_536),
        mk_u32(&mut a, loop_pc),
    );
    let run_s = mk_vm_run(&mut a, h_lit, vs);
    let hyp_t = {
        let m32_s = {
            let c = a.mk_const0(CONST_VM_MEM32);
            a.mk_app(c, vs)
        };
        let h0 = mk_rpn_sem_app(&mut a, m32_s, vp_s, vp_e, vfp);
        let h1 = mk_u32_le(&mut a, vp_e, u49152);
        let h2 = mk_rpn_sem_app(&mut a, m32_s, vq_s, vq_e, vfq);
        let h3 = mk_u32_le(&mut a, vq_e, u49152);
        let h4 = { let d = mk_vm_done(&mut a, vs); a.mk_not(d) };
        let h5 = { let f = mk_vm_func(&mut a, vs); a.mk_eq_typed(tu32, f, u2) };
        let h6 = { let p = mk_vm_pc(&mut a, vs); a.mk_eq_typed(tu32, p, u_lpc) };
        let h7 = { let ml = mk_vm_mem_len(&mut a, vs); a.mk_eq_typed(tu32, ml, u65536) };
        let h8 = { let idx = mk_u32(&mut a, 3); let l = mk_vm_local(&mut a, vs, idx); a.mk_eq_typed(tu32, l, vcp) };
        let h9 = { let idx = mk_u32(&mut a, 4); let l = mk_vm_local(&mut a, vs, idx); a.mk_eq_typed(tu32, l, vp_s) };
        let h10 = { let idx = mk_u32(&mut a, 5); let l = mk_vm_local(&mut a, vs, idx); a.mk_eq_typed(tu32, l, vp_e) };
        let h11 = { let idx = mk_u32(&mut a, 6); let l = mk_vm_local(&mut a, vs, idx); a.mk_eq_typed(tu32, l, vq_s) };
        let h12 = { let idx = mk_u32(&mut a, 7); let l = mk_vm_local(&mut a, vs, idx); a.mk_eq_typed(tu32, l, vq_e) };
        let h13 = { let idx = mk_u32(&mut a, 9); let l = mk_vm_local(&mut a, vs, idx); a.mk_eq_typed(tu32, l, vx) };
        let h14 = { let ge = mk_u32_op(&mut a, BlockAluOp::I32GeU, vx, u34); a.mk_eq_typed(tu32, ge, u0) };
        let h15 = mk_vm_ret_ok(&mut a, run_s);
        let h16 = { let rv = mk_vm_ret_val(&mut a, run_s); a.mk_eq_typed(tu32, rv, u1) };
        mk_p_and_many(
            &mut a,
            &[h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16],
        )
    };
    let ex_body_t = {
        let m32_s2 = {
            let c = a.mk_const0(CONST_VM_MEM32);
            a.mk_app(c, vs2)
        };
        let run_s2 = mk_vm_run(&mut a, h_lit, vs2);
        let c0 = a.mk_eq_typed(ts, run_s2, run_s);
        let c1 = mk_rpn_sem_app(&mut a, m32_s2, vp_s, vp_e, vfp);
        let c2 = mk_rpn_sem_app(&mut a, m32_s2, vq_s, vq_e, vfq);
        let c3 = { let d = mk_vm_done(&mut a, vs2); a.mk_not(d) };
        let c4 = { let f = mk_vm_func(&mut a, vs2); a.mk_eq_typed(tu32, f, u2) };
        let c5 = { let p = mk_vm_pc(&mut a, vs2); a.mk_eq_typed(tu32, p, u_lpc) };
        let c6 = { let ml = mk_vm_mem_len(&mut a, vs2); a.mk_eq_typed(tu32, ml, u65536) };
        let c7 = { let idx = mk_u32(&mut a, 3); let l = mk_vm_local(&mut a, vs2, idx); a.mk_eq_typed(tu32, l, vcp) };
        let c8 = { let idx = mk_u32(&mut a, 4); let l = mk_vm_local(&mut a, vs2, idx); a.mk_eq_typed(tu32, l, vp_s) };
        let c9 = { let idx = mk_u32(&mut a, 5); let l = mk_vm_local(&mut a, vs2, idx); a.mk_eq_typed(tu32, l, vp_e) };
        let c10 = { let idx = mk_u32(&mut a, 6); let l = mk_vm_local(&mut a, vs2, idx); a.mk_eq_typed(tu32, l, vq_s) };
        let c11 = { let idx = mk_u32(&mut a, 7); let l = mk_vm_local(&mut a, vs2, idx); a.mk_eq_typed(tu32, l, vq_e) };
        let c12 = {
            let idx = mk_u32(&mut a, 9);
            let l = mk_vm_local(&mut a, vs2, idx);
            let x1 = mk_u32_add(&mut a, vx, u1);
            a.mk_eq_typed(tu32, l, x1)
        };
        mk_p_and_many(&mut a, &[c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12])
    };
    let goal_t = {
        let fx = a.mk_app(vfp, vx);
        let gx = a.mk_app(vfq, vx);
        let fp_eq_fq = a.mk_eq_typed(tu32, fx, gx);
        let ex_s2 = a.mk_exists(19, ts, ex_body_t, 900);
        a.mk_and(fp_eq_fq, ex_s2)
    };

    let mut tp = TheoryProof::new(&mut a);
    let mut ctx = SymCtx::new(&mut tp, *sem, k1_mod, k1_hash, 4)
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;
    let r_eval = tp.ref_thm_concl(eval_thm, eval_c);
    let r_rpn_frame = tp.ref_thm_concl(sem.rpn_sem_frame, rpn_frame_c);

    let a_hyp = tp.assume(hyp_t);
    let hs = ctx.pl.p_and_split(&mut tp, a_hyp, 17);
    let (rpn_p0, pe_le, rpn_q0, qe_le) = (hs[0], hs[1], hs[2], hs[3]);

    let mut locals0 = Vec::with_capacity(12);
    for i in 0..12u32 {
        match i {
            3 => locals0.push(hs[8]),
            4 => locals0.push(hs[9]),
            5 => locals0.push(hs[10]),
            6 => locals0.push(hs[11]),
            7 => locals0.push(hs[12]),
            9 => locals0.push(hs[13]),
            _ => {
                let idx = mk_u32(tp.arena_mut(), i);
                let lt = mk_vm_local(tp.arena_mut(), vs, idx);
                locals0.push(tp.refl(lt));
            }
        }
    }
    let mut globals0 = Vec::with_capacity(4);
    for g in 0..4u32 {
        let gidx = mk_u32(tp.arena_mut(), g);
        let gt = mk_vm_global(tp.arena_mut(), vs, gidx);
        globals0.push(tp.refl(gt));
    }
    let st0 = SymState {
        s_var: vs,
        func_idx: 2,
        pc: loop_pc,
        run_eq: tp.refl(run_s),
        ret_ok: hs[15],
        ret_val_eq1: Some(hs[16]),
        not_done: hs[4],
        func_eq: hs[5],
        pc_eq: hs[6],
        mem_len_eq: hs[7],
        fuel_lt: None,
        locals: locals0,
        globals: globals0,
        mem_state: vs,
        mem8_eq: None,
        mem32_eq: None,
        last_store: None,
        last_guards: Vec::new(),
    };

    let lift_m = |ctx: &SymCtx,
                  tp: &mut TheoryProof<'_>,
                  s_old: TermId,
                  s_new: TermId,
                  st_a: TermId,
                  en_a: TermId,
                  f_a: TermId,
                  e_le: Step,
                  rpn_old: Step,
                  pres: Step|
     -> Step {
        let m_old = {
            let a = tp.arena_mut();
            let c = a.mk_const0(CONST_VM_MEM32);
            a.mk_app(c, s_old)
        };
        let m_new = {
            let a = tp.arena_mut();
            let c = a.mk_const0(CONST_VM_MEM32);
            a.mk_app(c, s_new)
        };
        let (_, ag) = ctx.dest_mem_pres(tp, s_new, s_old, u49152, pres);
        let inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_frame, &[m_new, m_old, st_a, en_a, f_a, u49152]);
        let c1 = tp.conj(&ctx.pl.logic, e_le, ag);
        let c2 = tp.conj(&ctx.pl.logic, rpn_old, c1);
        tp.mp(&ctx.pl.logic, inst, c2)
    };

    // Step loop header `x >= 34` (known 0 via hs[14]) -> fallthrough into probe body!
    let post_th = ctx.step_branch_known_cps(&mut tp, &st0, false, hs[14], |ctx, tp, st_body| {
        // Call 1: `$eval(p_start, p_end, x)`
        ctx.step_call_cps(tp, &st_body, |ctx, tp, hep| {
            let pres_ep_in = ctx.mem_pres_of_mem_eqs(tp, hep.s_cal, st_body.mem_state, u49152, hep.mem8_eq_cal, hep.mem32_eq_cal);
            let rpn_p_ep = lift_m(ctx, tp, st_body.mem_state, hep.s_cal, vp_s, vp_e, vfp, pe_le, rpn_p0, pres_ep_in);
            let rpn_q_ep = lift_m(ctx, tp, st_body.mem_state, hep.s_cal, vq_s, vq_e, vfq, qe_le, rpn_q0, pres_ep_in);

            let evp_h = ctx.pl.p_and_many(
                tp,
                &[
                    rpn_p_ep,
                    hep.not_done_cal,
                    hep.func_eq_cal,
                    hep.pc_eq_cal,
                    hep.mem_len_eq_cal,
                    hep.locals_cal[0],
                    hep.locals_cal[1],
                    hep.locals_cal[2],
                    hep.ret_ok_cal,
                ],
            );
            let evp_fa = ctx.pl.p_forall_elim_many(tp, r_eval, &[hep.s_cal, vp_s, vp_e, vx, vfp]);
            let evp_res = ctx.pl.p_imp_elim(tp, evp_fa, evp_h);
            let vp_eq_fp = ctx.pl.p_and_l(tp, evp_res);
            let pres_rep_ep = ctx.pl.p_and_r(tp, evp_res);

            let rpn_p_rep = lift_m(ctx, tp, hep.s_cal, hep.r_cal, vp_s, vp_e, vfp, pe_le, rpn_p_ep, pres_rep_ep);
            let rpn_q_rep = lift_m(ctx, tp, hep.s_cal, hep.r_cal, vq_s, vq_e, vfq, qe_le, rpn_q_ep, pres_rep_ep);

            ctx.resume_after_call_cps(tp, &hep, None, Some(vp_eq_fp), &[], |ctx, tp, st_mid, _, _, _| {
                // Call 2: `$eval(q_start, q_end, x)`
                ctx.step_call_cps(tp, &st_mid, |ctx, tp, heq| {
                    let pres_eq_rep = ctx.mem_pres_of_mem_eqs(tp, heq.s_cal, hep.r_cal, u49152, heq.mem8_eq_cal, heq.mem32_eq_cal);
                    let rpn_p_eq = lift_m(ctx, tp, hep.r_cal, heq.s_cal, vp_s, vp_e, vfp, pe_le, rpn_p_rep, pres_eq_rep);
                    let rpn_q_eq = lift_m(ctx, tp, hep.r_cal, heq.s_cal, vq_s, vq_e, vfq, qe_le, rpn_q_rep, pres_eq_rep);

                    let evq_h = ctx.pl.p_and_many(
                        tp,
                        &[
                            rpn_q_eq,
                            heq.not_done_cal,
                            heq.func_eq_cal,
                            heq.pc_eq_cal,
                            heq.mem_len_eq_cal,
                            heq.locals_cal[0],
                            heq.locals_cal[1],
                            heq.locals_cal[2],
                            heq.ret_ok_cal,
                        ],
                    );
                    let evq_fa = ctx.pl.p_forall_elim_many(tp, r_eval, &[heq.s_cal, vq_s, vq_e, vx, vfq]);
                    let evq_res = ctx.pl.p_imp_elim(tp, evq_fa, evq_h);
                    let vq_eq_fq = ctx.pl.p_and_l(tp, evq_res);
                    let pres_req_eq = ctx.pl.p_and_r(tp, evq_res);

                    let rpn_p_req = lift_m(ctx, tp, heq.s_cal, heq.r_cal, vp_s, vp_e, vfp, pe_le, rpn_p_eq, pres_req_eq);
                    let rpn_q_req = lift_m(ctx, tp, heq.s_cal, heq.r_cal, vq_s, vq_e, vfq, qe_le, rpn_q_eq, pres_req_eq);

                    ctx.resume_after_call_cps(tp, &heq, None, Some(vq_eq_fq), &[], |ctx, tp, st_chk, _, _, _| {
                        // Guard `(vp != vq) | (vp != cert[x])` -> return 0
                        ctx.step_guard_cps(tp, &st_chk, goal_t, |ctx, tp, st_inc, g_eq0| {
                            let lg = ctx.split_or_zero(tp, g_eq0);
                            let fp_eq_fq = ctx.cmp_eq0_to_fact(tp, lg[0]);
                            // Jump `x := x + 1; br 0` -> back to `loop_pc`
                            ctx.step_jump_cps(tp, &st_inc, |ctx, tp, st_next| {
                                let pres_n = ctx.mem_pres_from_state(tp, &st_next, u49152);
                                let rpn_p_n = lift_m(ctx, tp, st_next.mem_state, st_next.s_var, vp_s, vp_e, vfp, pe_le, rpn_p_req, pres_n);
                                let rpn_q_n = lift_m(ctx, tp, st_next.mem_state, st_next.s_var, vq_s, vq_e, vfq, qe_le, rpn_q_req, pres_n);

                                let run_s2_eq_s = tp.sym(st_next.run_eq);
                                let wit_conj = ctx.pl.p_and_many(
                                    tp,
                                    &[
                                        run_s2_eq_s,
                                        rpn_p_n,
                                        rpn_q_n,
                                        st_next.not_done,
                                        st_next.func_eq,
                                        st_next.pc_eq,
                                        st_next.mem_len_eq,
                                        st_next.locals[3],
                                        st_next.locals[4],
                                        st_next.locals[5],
                                        st_next.locals[6],
                                        st_next.locals[7],
                                        st_next.locals[9],
                                    ],
                                );
                                let ex_th = ctx.pl.p_exists_intro(
                                    tp,
                                    19,
                                    ts,
                                    ex_body_t,
                                    st_next.s_var,
                                    wit_conj,
                                    900,
                                );
                                ctx.pl.p_and_intro(tp, fp_eq_fq, ex_th)
                            })
                        })
                    })
                })
            })
        })
    });

    let imp = ctx.pl.p_imp_intro(&mut tp, hyp_t, post_th);
    let mut th = ctx.pl.p_forall_intro(&mut tp, 18, u32_u32, imp);
    th = ctx.pl.p_forall_intro(&mut tp, 17, u32_u32, th);
    th = ctx.pl.p_forall_intro(&mut tp, 16, tu32, th);
    th = ctx.pl.p_forall_intro(&mut tp, 15, tu32, th);
    th = ctx.pl.p_forall_intro(&mut tp, 14, tu32, th);
    th = ctx.pl.p_forall_intro(&mut tp, 13, tu32, th);
    th = ctx.pl.p_forall_intro(&mut tp, 12, tu32, th);
    th = ctx.pl.p_forall_intro(&mut tp, 11, tu32, th);
    th = ctx.pl.p_forall_intro(&mut tp, 10, ts, th);
    debug_assert_eq!(th.concl, concl_target);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

/// Registers cleanly in `Core::register_checker` with **ZERO** `--allow-checker-bridge`
/// flags (`SoundnessVerdict::Unconditional`, `conditional_bridges=0`).
/// Mutating ANY 1 byte of `k1_wasm` breaks this proof!
#[inline(never)]
pub fn admit_k1_unconditional_soundness(
    core: &mut Core,
    sem: &DetVmSemHashes,
    k1_hash: Hash,
    k1_wasm: &[u8],
    valid_in: &[u8],
    valid_fuel: u64,
    reject_in: &[u8],
    fallback_in: &[u8],
) -> Result<Hash, CoreError> {
    let k1_mod = parse_det_wasm(k1_wasm)
        .map_err(|_| CoreError::Hol(HolError::InvalidHolb("k1 invalid wasm")))?;
    let eval_thm = admit_k1_eval_sound(core, sem, k1_hash, &k1_mod)?;
    let compile_thm = admit_k1_compile_sound(core, sem, k1_hash, &k1_mod)?;
    let f2_blocks = discover_func_blocks(&k1_mod, 2, holw_core::wasm::VmMemoryConfig::default())
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;
    let loop_pc = f2_blocks
        .iter()
        .find_map(|(&spc, (_, lift))| match lift.term {
            holw_core::wasm::VmBlockTerm::Jump { target_pc } if target_pc < spc => Some(target_pc),
            _ => None,
        })
        .ok_or(CoreError::Hol(HolError::InvalidHolb("k1 func2 missing probe loop")))?;
    let probe_step_thm = admit_k1_probe_step(core, sem, k1_hash, &k1_mod, eval_thm, loop_pc)?;

    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (tb, ts, tu32, tu64, th, b) = (
        a.ty_bytes(),
        a.ty_vm_state(),
        a.ty_u32(),
        a.ty_u64(),
        a.ty_hash(),
        a.ty_bool(),
    );
    let u32_u32 = a.ty_fun(tu32, tu32);
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vpi, vphi, vfuel) = (a.mk_fvar(0, tb), a.mk_fvar(1, tb), a.mk_fvar(2, tu64));
    let inp_t = mk_c_app2(&mut a, CONST_PACK_WCHK_INPUT, vpi, vphi);
    let len_inp = mk_bytes_len(&mut a, inp_t);
    let len_phi = mk_bytes_len(&mut a, vphi);
    let len_pi = mk_bytes_len(&mut a, vpi);
    let (u0, u1, u2, u3, u4, u6, u7, u10, u11, u21, u40, u51, u61, u24576, u49152) = (
        mk_u32(&mut a, 0),
        mk_u32(&mut a, 1),
        mk_u32(&mut a, 2),
        mk_u32(&mut a, 3),
        mk_u32(&mut a, 4),
        mk_u32(&mut a, 6),
        mk_u32(&mut a, 7),
        mk_u32(&mut a, 10),
        mk_u32(&mut a, 11),
        mk_u32(&mut a, 21),
        mk_u32(&mut a, 40),
        mk_u32(&mut a, 51),
        mk_u32(&mut a, 61),
        mk_u32(&mut a, 24_576),
        mk_u32(&mut a, 49_152),
    );
    let end_t = mk_u32_add(&mut a, u40, len_phi);

    // Pre-build ref_thm conclusions
    let probe_step_c = mk_k1_probe_step_concl(&mut a, k1_hash, loop_pc);
    let compile_c = mk_k1_compile_sound_concl(&mut a, k1_hash);

    let pack_phi_c = {
        let (ipi, iphi, is_) = (a.mk_fvar(0, tb), a.mk_fvar(1, tb), a.mk_fvar(2, ts));
        let i_inp = mk_c_app2(&mut a, CONST_PACK_WCHK_INPUT, ipi, iphi);
        let li = mk_bytes_len(&mut a, i_inp);
        let lp = mk_bytes_len(&mut a, iphi);
        let lc = mk_bytes_len(&mut a, ipi);
        let va = a.mk_fvar(10, tu32);
        let vi = a.mk_fvar(11, tu32);
        let h0 = mk_u32_le(&mut a, li, u24576);
        let h1 = mk_u32_le(&mut a, lp, u24576);
        let h2 = mk_u32_le(&mut a, lc, u24576);
        let h3 = {
            let lt = mk_u32_lt(&mut a, va, li);
            let m8 = mk_vm_mem8(&mut a, is_, va);
            let b8 = mk_bytes_get8(&mut a, i_inp, va);
            let eq = a.mk_eq_typed(tu32, m8, b8);
            let imp = a.mk_imp(lt, eq);
            a.mk_forall(10, tu32, imp)
        };
        let hyp = mk_p_and_many(&mut a, &[h0, h1, h2, h3]);
        let off = mk_u32_add(&mut a, u40, lp);
        let sum = mk_u32_add(&mut a, off, lc);
        let c0 = a.mk_eq_typed(tu32, li, sum);
        let u32_lit = mk_u32(&mut a, 32);
        let u36_lit = mk_u32(&mut a, 36);
        let m32_32 = mk_vm_mem32(&mut a, is_, u32_lit);
        let m32_36 = mk_vm_mem32(&mut a, is_, u36_lit);
        let c1 = a.mk_eq_typed(tu32, m32_32, lp);
        let c2 = a.mk_eq_typed(tu32, m32_36, lc);
        let a40i = mk_u32_add(&mut a, u40, vi);
        let c3 = {
            let lt = mk_u32_lt(&mut a, vi, lp);
            let m8 = mk_vm_mem8(&mut a, is_, a40i);
            let b8 = mk_bytes_get8(&mut a, iphi, vi);
            let eq = a.mk_eq_typed(tu32, m8, b8);
            let imp = a.mk_imp(lt, eq);
            a.mk_forall(11, tu32, imp)
        };
        let c4 = {
            let q2 = mk_u32(&mut a, 0x3FFF_FFFF);
            let le_q2 = mk_u32_le(&mut a, vi, q2);
            let i4 = mk_u32_add(&mut a, vi, u4);
            let le4 = mk_u32_le(&mut a, i4, lp);
            let g = a.mk_and(le_q2, le4);
            let m32 = mk_vm_mem32(&mut a, is_, a40i);
            let b32 = mk_bytes_get32(&mut a, iphi, vi);
            let eq = a.mk_eq_typed(tu32, m32, b32);
            let imp = a.mk_imp(g, eq);
            a.mk_forall(11, tu32, imp)
        };
        let body = mk_p_and_many(&mut a, &[c0, c1, c2, c3, c4]);
        let imp = a.mk_imp(hyp, body);
        let f2 = a.mk_forall(2, ts, imp);
        let f1 = a.mk_forall(1, tb, f2);
        a.mk_forall(0, tb, f1)
    };

    let detvm_acc_unf_c = {
        let (ik, ipi, iphi, if_) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let lhs = mk_detvm_accepts_app(&mut a, ik, ipi, iphi, if_);
        let pk = mk_c_app2(&mut a, CONST_PACK_WCHK_INPUT, ipi, iphi);
        let ev_c = a.mk_const0(CONST_EVAL_WASM);
        let ev = mk_app3(&mut a, ev_c, ik, pk, if_);
        let ok1 = a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let to = a.ty_outcome();
        let eq1 = a.mk_eq_typed(to, ev, ok1);
        let is_ok_c = a.mk_const0(holw_core::hol::CONST_WASM_IS_OK);
        let is_ok = a.mk_app(is_ok_c, ev);
        let rhs = mk_c_and(&mut a, eq1, is_ok);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let cs_unf_c = {
        let (ik, ipi, iphi, if_) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let lhs = mk_checker_sound_app(&mut a, ik);
        let acc = mk_detvm_accepts_app(&mut a, ik, ipi, iphi, if_);
        let pr = mk_prov_holw_app(&mut a, iphi);
        let imp = mk_c_imp(&mut a, acc, pr);
        let rhs = mk_forall_many(&mut a, &[(1, tb), (2, tb), (3, tu64)], imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let abs_unf_c = {
        let (iphi, ipos) = (a.mk_fvar(0, tb), a.mk_fvar(1, tu32));
        let lhs = mk_is_abs_u32_app(&mut a, iphi, ipos);
        let rhs = crate::prov_holw::mk_is_abs_u32_body(&mut a, iphi, ipos);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let agrees_unf_c = {
        let (ip, iq) = (a.mk_fvar(0, u32_u32), a.mk_fvar(1, u32_u32));
        let lhs = mk_poly34_agrees_app(&mut a, ip, iq);
        let rhs = mk_poly34_agrees_body(&mut a, ip, iq);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let valid_unf_c = {
        let iphi = a.mk_fvar(0, tb);
        let lhs = mk_poly34_claim_valid_app(&mut a, iphi);
        let rhs = mk_poly34_claim_valid_body(&mut a, iphi);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let prov_valid_c = {
        let iphi = a.mk_fvar(0, tb);
        let pv = mk_poly34_claim_valid_app(&mut a, iphi);
        let pr = mk_prov_holw_app(&mut a, iphi);
        let imp = mk_c_imp(&mut a, pv, pr);
        mk_c_forall(&mut a, 0, tb, imp)
    };

    let acc_hyp_t = mk_detvm_accepts_app(&mut a, h_lit, vpi, vphi, vfuel);
    let prov_goal_t = mk_prov_holw_app(&mut a, vphi);

    let mut tp = TheoryProof::new(&mut a);
    let mut ctx = SymCtx::new(&mut tp, *sem, &k1_mod, k1_hash, 4)
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;

    let r_probe_step = tp.ref_thm_concl(probe_step_thm, probe_step_c);
    let r_compile = tp.ref_thm_concl(compile_thm, compile_c);
    let r_pack_phi = tp.ref_thm_concl(sem.pack_mem_agree_phi, pack_phi_c);
    let r_acc_u = tp.ref_thm_concl(sem.prov.detvm_accepts_unfold, detvm_acc_unf_c);
    let r_cs_u = tp.ref_thm_concl(sem.prov.checker_sound_unfold, cs_unf_c);
    let r_abs_u = tp.ref_thm_concl(sem.prov.is_abs_u32_unfold, abs_unf_c);
    let r_agrees_u = tp.ref_thm_concl(sem.prov.poly34_agrees_unfold, agrees_unf_c);
    let r_valid_u = tp.ref_thm_concl(sem.prov.poly34_claim_valid_unfold, valid_unf_c);
    let r_prov_valid = tp.ref_thm_concl(sem.prov.prov_poly34_of_valid, prov_valid_c);

    let a_acc = tp.assume(acc_hyp_t);
    let u_acc = tp.inst_term(r_acc_u, vec![(0, th, h_lit), (1, tb, vpi), (2, tb, vphi), (3, tu64, vfuel)]);
    let acc_both = tp.eq_mp(u_acc, a_acc);
    let eval_eq_ok1 = tp.conj_l(&ctx.pl.logic, acc_both);

    let (st0, h_m8) = ctx.step_init_sound(&mut tp, &k1_mod, inp_t, vfuel, eval_eq_ok1);
    let s0 = st0.s_var;

    // Guard 1: `total_len < 40 \/ total_len > 24576` -> return 0
    let prov_phi = ctx.step_guard_cps(&mut tp, &st0, prov_goal_t, |ctx, tp, mut st1, g1_eq0| {
        let leaves = ctx.split_or_zero(tp, g1_eq0);
        let ge40_len = ctx.cmp_eq0_to_fact(tp, leaves[0]); // 40 <= len_inp
        let len_le_24 = ctx.cmp_eq0_to_fact(tp, leaves[1]); // len_inp <= 24576

        let (eq_len_sum, mem32_32, mem32_36) =
            ctx.prove_pack_hdr_words(tp, vpi, vphi, s0, ge40_len, len_le_24, h_m8);

        // Guard 2 loads mem32[32] -> local 1, mem32[36] -> local 2, checks `claim_len > 24576 \/ cert_len > 24576`
        // Wait: Guard 2 itself computes `(mem32[32] > 24576) | (mem32[36] > 24576)` directly from s0!
        // Rewrite st1.locals? No, local 1 and 2 are assigned inside Guard 2's block!
        let _ = &mut st1;
        ctx.step_guard_cps(tp, &st1, prov_goal_t, |ctx, tp, mut st2, g2_eq0| {
            let l2 = ctx.split_or_zero(tp, g2_eq0);
            let m32_le_24 = ctx.cmp_eq0_to_fact(tp, l2[0]); // MEM32 s0 32 <= 24576
            let m36_le_24 = ctx.cmp_eq0_to_fact(tp, l2[1]); // MEM32 s0 36 <= 24576
            let cl_le_24 = rw_u32_le_lhs(tp, u24576, m32_le_24, mem32_32);
            let ce_le_24 = rw_u32_le_lhs(tp, u24576, m36_le_24, mem32_36);

            // Rewrite local 1 = len_phi and local 2 = len_pi!
            st2.locals[1] = tp.trans(st2.locals[1], mem32_32);
            st2.locals[2] = tp.trans(st2.locals[2], mem32_36);

            // Fire sem.pack_mem_agree_phi!
            let pk_inst = ctx.pl.p_forall_elim_many(tp, r_pack_phi, &[vpi, vphi, s0]);
            let pk_h = ctx.pl.p_and_many(tp, &[len_le_24, cl_le_24, ce_le_24, h_m8]);
            let pk_res = ctx.pl.p_imp_elim(tp, pk_inst, pk_h);
            let pks = ctx.pl.p_and_split(tp, pk_res, 5);
            let (fa_m8_0, fa_m32_q2) = (pks[3], pks[4]);

            // Derive `end_t <= 24576` and `len_phi <= 24536`!
            let le_40_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 40, 0x3FFF_FFFF);
            let cl_q2 = le_q2_of_le_lit(ctx, tp, len_phi, 24_576, cl_le_24);
            let ce_q2 = le_q2_of_le_lit(ctx, tp, len_pi, 24_576, ce_le_24);
            // Convert `fa_m32_q2` (guard `i <= q2 /\ i+4 <= len_phi`) to `fa_m32_0` (guard `i < len_phi /\ i+4 <= len_phi`)!
            let fa_m32_0 = {
                let vi = tp.arena_mut().mk_fvar(11, tu32);
                let q2_t = mk_u32(tp.arena_mut(), 0x3FFF_FFFF);
                let lt_t = mk_u32_lt(tp.arena_mut(), vi, len_phi);
                let i4 = mk_u32_add(tp.arena_mut(), vi, u4);
                let le4_t = mk_u32_le(tp.arena_mut(), i4, len_phi);
                let g_t = tp.arena_mut().mk_and(lt_t, le4_t);
                let a_g = tp.assume(g_t);
                let h_lt = ctx.pl.p_and_l(tp, a_g);
                let h_le4 = ctx.pl.p_and_r(tp, a_g);
                let h_le_cl = ctx.lt_imp_le(tp, vi, len_phi, h_lt);
                let h_le_q2 = ctx.le_trans(tp, vi, len_phi, q2_t, h_le_cl, cl_q2);
                let inst = ctx.pl.p_forall_elim(tp, fa_m32_q2, vi);
                let h_both = ctx.pl.p_and_intro(tp, h_le_q2, h_le4);
                let eq = ctx.pl.p_imp_elim(tp, inst, h_both);
                let imp = ctx.pl.p_imp_intro(tp, g_t, eq);
                ctx.pl.p_forall_intro(tp, 11, tu32, imp)
            };
            let end_le_24616 = {
                let s1 = add_const_le_lit(ctx, tp, len_phi, 24_576, 40, cl_le_24);
                let c = ctx.add_comm(tp, len_phi, u40);
                let u24616 = mk_u32(tp.arena_mut(), 24_616);
                rw_u32_le_lhs(tp, u24616, s1, c)
            };
            let end_q2 = le_q2_of_le_lit(ctx, tp, end_t, 24_616, end_le_24616);
            let end_le_sum = ctx.le_add_right(tp, end_t, len_pi, end_q2, ce_q2);
            let eq_len_sum_s = tp.sym(eq_len_sum);
            let end_le_inp = rw_u32_le_rhs(tp, end_t, end_le_sum, eq_len_sum_s);
            let end_le_24576 = ctx.le_trans(tp, end_t, len_inp, u24576, end_le_inp, len_le_24);
            let ge40_end = ctx.le_add_right(tp, u40, len_phi, le_40_q2, cl_q2);
            let len_le_24536 = {
                let s1 = ctx.le_sub_mono(tp, end_t, u24576, u40, end_le_24576, ge40_end);
                let sub24_40 = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, u24576, u40);
                let eq_cl = eq_40_add_sub_40(ctx, tp, len_phi);
                let s2 = rw_u32_le_lhs(tp, sub24_40, s1, eq_cl);
                let ev = ctx.alu_eval(tp, BlockAluOp::I32Sub, 24_576, 40);
                rw_u32_le_rhs(tp, len_phi, s2, ev)
            };

            let phi_view0 = PhiMemView {
                phi: vphi,
                len_phi,
                end_t,
                len_le_24536,
                end_le_24576,
                state: s0,
                fa_m8: fa_m8_0,
                fa_m32: fa_m32_0,
            };

            // Guard 3: `(40 + claim_len) + cert_len != total_len` -> return 0
            ctx.step_guard_cps(tp, &st2, prov_goal_t, |ctx, tp, st3, _| {
                // Guard 4: `claim_len < 11` -> return 2
                ctx.step_guard_cps(tp, &st3, prov_goal_t, |ctx, tp, st4, g4_eq0| {
                    let le_11_cl = ctx.cmp_eq0_to_fact(tp, g4_eq0); // 11 <= len_phi
                    // Guard 5: 5 outer claim-head checks at 40+0, 40+1, 40+2, 40+3, 40+7 -> return 2
                    ctx.step_guard_cps(tp, &st4, prov_goal_t, |ctx, tp, st5, g5_eq0| {
                        let h5 = ctx.split_or_zero(tp, g5_eq0);
                        let m40_0 = ctx.cmp_eq0_to_fact(tp, h5[0]);
                        let m40_1 = ctx.cmp_eq0_to_fact(tp, h5[1]);
                        let m40_2 = ctx.cmp_eq0_to_fact(tp, h5[2]);
                        let m40_3 = ctx.cmp_eq0_to_fact(tp, h5[3]);
                        let m40_7 = ctx.cmp_eq0_to_fact(tp, h5[4]);

                        // Translate mem[40+k] -> GET8/32 phi k!
                        let b8_phi = |ctx: &SymCtx, tp: &mut TheoryProof<'_>, k: u32, m_eq: Step| -> Step {
                            let kt = mk_u32(tp.arena_mut(), k);
                            let k_lt_11 = ctx.alu_eval(tp, BlockAluOp::I32LtU, k, 11);
                            let lt_k = ctx.lt_le_trans(tp, kt, u11, len_phi, k_lt_11, le_11_cl);
                            let imp = ctx.pl.p_forall_elim(tp, fa_m8_0, kt);
                            let eq_40k = ctx.pl.p_imp_elim(tp, imp, lt_k); // MEM8 s0 (40 + k) = GET8 phi k
                            let a40k = ctx.alu_eval(tp, BlockAluOp::I32Add, 40, k);
                            let m8_s0 = {
                                let a = tp.arena_mut();
                                let c = a.mk_const0(CONST_VM_MEM8);
                                a.mk_app(c, s0)
                            };
                            let app_a40k = tp.app_eq(m8_s0, a40k);
                            let app_a40k_s = tp.sym(app_a40k);
                            let eq_lit = tp.trans(app_a40k_s, eq_40k); // MEM8 s0 (40+k) = GET8 phi k
                            let eq_lit_s = tp.sym(eq_lit);
                            tp.trans(eq_lit_s, m_eq)
                        };
                        let b32_phi = |ctx: &SymCtx, tp: &mut TheoryProof<'_>, k: u32, m_eq: Step| -> Step {
                            let kt = mk_u32(tp.arena_mut(), k);
                            let k_lt_11 = ctx.alu_eval(tp, BlockAluOp::I32LtU, k, 11);
                            let lt_k = ctx.lt_le_trans(tp, kt, u11, len_phi, k_lt_11, le_11_cl);
                            let k4_le_11 = ctx.alu_eval(tp, BlockAluOp::I32LeU, k + 4, 11);
                            let k4_eq = ctx.alu_eval(tp, BlockAluOp::I32Add, k, 4);
                            let k4_eq_s = tp.sym(k4_eq);
                            let k4_t = mk_u32_add(tp.arena_mut(), kt, u4);
                            let k4_le_11_r = rw_u32_le_lhs(tp, u11, k4_le_11, k4_eq_s);
                            let k4_le_cl = ctx.le_trans(tp, k4_t, u11, len_phi, k4_le_11_r, le_11_cl);
                            let imp = ctx.pl.p_forall_elim(tp, fa_m32_0, kt);
                            let g32 = ctx.pl.p_and_intro(tp, lt_k, k4_le_cl);
                            let eq_40k = ctx.pl.p_imp_elim(tp, imp, g32);
                            let a40k = ctx.alu_eval(tp, BlockAluOp::I32Add, 40, k);
                            let m32_s0 = {
                                let a = tp.arena_mut();
                                let c = a.mk_const0(CONST_VM_MEM32);
                                a.mk_app(c, s0)
                            };
                            let app_a40k = tp.app_eq(m32_s0, a40k);
                            let app_a40k_s = tp.sym(app_a40k);
                            let eq_lit = tp.trans(app_a40k_s, eq_40k);
                            let eq_lit_s = tp.sym(eq_lit);
                            tp.trans(eq_lit_s, m_eq)
                        };
                        let hdr_g0 = b8_phi(ctx, tp, 0, m40_0);
                        let hdr_g1 = b8_phi(ctx, tp, 1, m40_1);
                        let hdr_g2 = b8_phi(ctx, tp, 2, m40_2);
                        let hdr_g3 = b32_phi(ctx, tp, 3, m40_3);
                        let hdr_g7 = b32_phi(ctx, tp, 7, m40_7);

                        // emit_expect_abs_u32 for P (at pos = 51 -> phi offset 11..21)
                        // Guard 6: `51 + 10 > end` -> return 0
                        ctx.step_guard_cps(tp, &st5, prov_goal_t, |ctx, tp, st6, g6_eq0| {
                            let le_61_end = ctx.cmp_eq0_to_fact(tp, g6_eq0); // 61 <= 40 + len_phi
                            // Guard 7: 4 abs_u32 checks at 51+0, 51+1, 51+2, 51+6 -> return 2
                            ctx.step_guard_cps(tp, &st6, prov_goal_t, |ctx, tp, st7, g7_eq0| {
                                let l7 = ctx.split_or_zero(tp, g7_eq0);
                                let a51_0 = ctx.cmp_eq0_to_fact(tp, l7[0]);
                                let a51_1 = ctx.cmp_eq0_to_fact(tp, l7[1]);
                                let a51_2 = ctx.cmp_eq0_to_fact(tp, l7[2]);
                                let a51_6 = ctx.cmp_eq0_to_fact(tp, l7[3]);

                                // Prove 21 <= len_phi from 61 <= 40 + len_phi
                                let le_40_61 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 40, 61);
                                let sub61 = ctx.le_sub_mono(tp, u61, end_t, u40, le_61_end, le_40_61);
                                let eq_61_40 = ctx.alu_eval(tp, BlockAluOp::I32Sub, 61, 40);
                                let end_sub_40 = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, end_t, u40);
                                let sub61_r = rw_u32_le_lhs(tp, end_sub_40, sub61, eq_61_40);
                                let eq_cl = eq_40_add_sub_40(ctx, tp, len_phi);
                                let le_21_cl = rw_u32_le_rhs(tp, u21, sub61_r, eq_cl);

                                // Prove C_IS_ABS_U32 phi 11!
                                let is_abs_p = {
                                    let eq_11_10 = ctx.alu_eval(tp, BlockAluOp::I32Add, 11, 10);
                                    let eq_11_10_s = tp.sym(eq_11_10);
                                    let le_1110_cl = rw_u32_le_lhs(tp, len_phi, le_21_cl, eq_11_10_s);
                                    let le_11_24 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 11, 24_576);
                                    let abs_b8 = |ctx: &SymCtx, tp: &mut TheoryProof<'_>, d: u32, m_eq: Step| -> Step {
                                        let kt = mk_u32(tp.arena_mut(), 11 + d);
                                        let k_lt_21 = ctx.alu_eval(tp, BlockAluOp::I32LtU, 11 + d, 21);
                                        let lt_k = ctx.lt_le_trans(tp, kt, u21, len_phi, k_lt_21, le_21_cl);
                                        let imp8 = ctx.pl.p_forall_elim(tp, fa_m8_0, kt);
                                        let eq_40k = ctx.pl.p_imp_elim(tp, imp8, lt_k);
                                        let a40k = ctx.alu_eval(tp, BlockAluOp::I32Add, 40, 11 + d);
                                        let m8_s0 = {
                                            let a = tp.arena_mut();
                                            let c = a.mk_const0(CONST_VM_MEM8);
                                            a.mk_app(c, s0)
                                        };
                                        let ap = tp.app_eq(m8_s0, a40k);
                                        let ap_s = tp.sym(ap);
                                        let t1 = tp.trans(ap_s, eq_40k);
                                        let t1_s = tp.sym(t1);
                                        let mut res = tp.trans(t1_s, m_eq);
                                        if d > 0 {
                                            let eq_11d = ctx.alu_eval(tp, BlockAluOp::I32Add, 11, d);
                                            let g8_phi = {
                                                let a = tp.arena_mut();
                                                let c = a.mk_const0(holw_core::hol::CONST_BYTES_GET8);
                                                a.mk_app(c, vphi)
                                            };
                                            let rw_g8 = tp.app_eq(g8_phi, eq_11d);
                                            res = tp.trans(rw_g8, res);
                                        }
                                        res
                                    };
                                    let abs_b32 = |ctx: &SymCtx, tp: &mut TheoryProof<'_>, d: u32, m_eq: Step| -> Step {
                                        let kt = mk_u32(tp.arena_mut(), 11 + d);
                                        let k_lt_21 = ctx.alu_eval(tp, BlockAluOp::I32LtU, 11 + d, 21);
                                        let lt_k = ctx.lt_le_trans(tp, kt, u21, len_phi, k_lt_21, le_21_cl);
                                        let k4_eq = ctx.alu_eval(tp, BlockAluOp::I32Add, 11 + d, 4);
                                        let k4_eq_s = tp.sym(k4_eq);
                                        let k4_le_raw = ctx.alu_eval(tp, BlockAluOp::I32LeU, 15 + d, 21);
                                        let k4_le_21 = rw_u32_le_lhs(tp, u21, k4_le_raw, k4_eq_s);
                                        let k4_t = mk_u32_add(tp.arena_mut(), kt, u4);
                                        let k4_le_cl = ctx.le_trans(tp, k4_t, u21, len_phi, k4_le_21, le_21_cl);
                                        let imp32 = ctx.pl.p_forall_elim(tp, fa_m32_0, kt);
                                        let g32 = ctx.pl.p_and_intro(tp, lt_k, k4_le_cl);
                                        let eq_40k = ctx.pl.p_imp_elim(tp, imp32, g32);
                                        let a40k = ctx.alu_eval(tp, BlockAluOp::I32Add, 40, 11 + d);
                                        let m32_s0 = {
                                            let a = tp.arena_mut();
                                            let c = a.mk_const0(CONST_VM_MEM32);
                                            a.mk_app(c, s0)
                                        };
                                        let ap = tp.app_eq(m32_s0, a40k);
                                        let ap_s = tp.sym(ap);
                                        let t1 = tp.trans(ap_s, eq_40k);
                                        let t1_s = tp.sym(t1);
                                        let res = tp.trans(t1_s, m_eq);
                                        let eq_11d = ctx.alu_eval(tp, BlockAluOp::I32Add, 11, d);
                                        let g32_phi = {
                                            let a = tp.arena_mut();
                                            let c = a.mk_const0(holw_core::hol::CONST_BYTES_GET32);
                                            a.mk_app(c, vphi)
                                        };
                                        let rw_g32 = tp.app_eq(g32_phi, eq_11d);
                                        tp.trans(rw_g32, res)
                                    };
                                    let c2 = abs_b8(ctx, tp, 0, a51_0);
                                    let c3 = abs_b8(ctx, tp, 1, a51_1);
                                    let c4 = abs_b32(ctx, tp, 2, a51_2);
                                    let c5 = abs_b32(ctx, tp, 6, a51_6);
                                    let lg = ctx.pl.logic;
                                    let mut body = tp.conj(&lg, c4, c5);
                                    for &c in [le_11_24, le_1110_cl, c2, c3].iter().rev() {
                                        body = tp.conj(&lg, c, body);
                                    }
                                    let u = tp.inst_term(r_abs_u, vec![(0, tb, vphi), (1, tu32, u11)]);
                                    tp.eq_mp_rev(u, body)
                                };

                                // Call 1: `$compile()` for P!
                                ctx.step_call_cps(tp, &st7, |ctx, tp, hp| {
                                    ctx.resume_after_call_cps(tp, &hp, None, None, &[], |ctx, tp, st_ap, _, _, _| {
                                        ctx.step_guard_cps(tp, &st_ap, prov_goal_t, |ctx, tp, mut st_qabs, g_rp_eq0| {
                                            let rp_eq1 = ctx.cmp_eq0_to_fact(tp, g_rp_eq0);
                                            let view_hp = transfer_phi_mem_eqs(ctx, tp, &phi_view0, hp.s_cal, hp.mem8_eq_cal, hp.mem32_eq_cal);

                                            // Fire `r_compile` at `(vphi, hp.s_cal)`!
                                            let g0_p_s = tp.sym(hp.globals_cal[0]); // 61 = VM_GLOBAL hp.s_cal 0
                                            let g2_p_s = tp.sym(hp.globals_cal[2]); // 24576 = VM_GLOBAL hp.s_cal 2
                                            let ge40_gp = rw_u32_le_rhs(tp, u40, le_40_61, g0_p_s);
                                            let gp_le_end = rw_u32_le_lhs(tp, end_t, le_61_end, g0_p_s);
                                            let r24 = ctx.le_refl(tp, u24576);
                                            let ge24_g2p = rw_u32_le_rhs(tp, u24576, r24, g2_p_s);

                                            let hyp_cp = ctx.pl.p_and_many(
                                                tp,
                                                &[
                                                    hp.not_done_cal,
                                                    hp.func_eq_cal,
                                                    hp.pc_eq_cal,
                                                    hp.mem_len_eq_cal,
                                                    hp.ret_ok_cal,
                                                    rp_eq1,
                                                    hp.globals_cal[1],
                                                    len_le_24536,
                                                    ge40_gp,
                                                    gp_le_end,
                                                    ge24_g2p,
                                                    view_hp.fa_m8,
                                                    view_hp.fa_m32,
                                                ],
                                            );
                                            let comp_p_fa = ctx.pl.p_forall_elim_many(tp, r_compile, &[vphi, hp.s_cal]);
                                            let ex_fp = ctx.pl.p_imp_elim(tp, comp_p_fa, hyp_cp);
                                            let fp_fv = ctx.fresh_fv();
                                            let fp_t = tp.arena_mut().mk_fvar(fp_fv, u32_u32);
                                            let conj_fp_t = mk_compile_post_conj(tp.arena_mut(), h_lit, vphi, hp.s_cal, fp_t);
                                            let a_fp = tp.assume(conj_fp_t);
                                            let cfp = ctx.pl.p_and_split(tp, a_fp, 8);

                                            let p_after_p = mk_vm_global(tp.arena_mut(), hp.r_cal, u0);
                                            let p_end_rpn = mk_vm_global(tp.arena_mut(), hp.r_cal, u2);
                                            let mid_t = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, p_after_p, u40);

                                            // Rewrite AST_PARSE P: start `(g0(hp.s_cal) - 40)` = `61 - 40 = 21`!
                                            let ast_p = {
                                                let pctx1 = {
                                                    let a = tp.arena_mut();
                                                    let v = a.mk_fvar(30, tu32);
                                                    let v_sub = mk_u32_op(a, BlockAluOp::I32Sub, v, u40);
                                                    let p = mk_ast_parse_app(a, vphi, v_sub, mid_t, fp_t);
                                                    mk_lam(a, 30, tu32, p)
                                                };
                                                let rw1 = tp.rewrite_ctx(pctx1, hp.globals_cal[0]);
                                                let s1 = tp.eq_mp(rw1, cfp[6]);
                                                let pctx2 = {
                                                    let a = tp.arena_mut();
                                                    let v = a.mk_fvar(30, tu32);
                                                    let p = mk_ast_parse_app(a, vphi, v, mid_t, fp_t);
                                                    mk_lam(a, 30, tu32, p)
                                                };
                                                let rw2 = tp.rewrite_ctx(pctx2, eq_61_40);
                                                tp.eq_mp(rw2, s1)
                                            };

                                            // Rewrite RPN_SEM P start `g2(hp.s_cal) = 24576` and pres `r_cal ~_{24576} s0`
                                            let rpn_p_rp = {
                                                let pctx = {
                                                    let a = tp.arena_mut();
                                                    let v = a.mk_fvar(30, tu32);
                                                    let c = a.mk_const0(CONST_VM_MEM32);
                                                    let m32 = a.mk_app(c, hp.r_cal);
                                                    let p = mk_rpn_sem_app(a, m32, v, p_end_rpn, fp_t);
                                                    mk_lam(a, 30, tu32, p)
                                                };
                                                let rw = tp.rewrite_ctx(pctx, hp.globals_cal[2]);
                                                tp.eq_mp(rw, cfp[7])
                                            };
                                            let pres_rp_s0 = {
                                                let pctx = {
                                                    let a = tp.arena_mut();
                                                    let v = a.mk_fvar(30, tu32);
                                                    let p = mk_mem_preserved_below_app(a, hp.r_cal, hp.s_cal, v);
                                                    mk_lam(a, 30, tu32, p)
                                                };
                                                let rw = tp.rewrite_ctx(pctx, hp.globals_cal[2]);
                                                let p1 = tp.eq_mp(rw, cfp[5]);
                                                let p2 = ctx.mem_pres_of_mem_eqs(tp, hp.s_cal, s0, u24576, hp.mem8_eq_cal, hp.mem32_eq_cal);
                                                ctx.mem_pres_trans_at(tp, hp.r_cal, hp.s_cal, s0, u24576, p1, p2)
                                            };
                                            let r24_b = ctx.le_refl(tp, u24576);
                                            let view_rp = phi_view0.transfer_via_mem_pres(ctx, tp, hp.r_cal, u24576, r24_b, pres_rp_s0);

                                            // Rewrite g1 in st_qabs to end_t via cfp[2]
                                            st_qabs.globals[1] = tp.trans(st_qabs.globals[1], cfp[2]);

                                            // emit_expect_abs_u32 for Q (at pos = p_after_p)
                                            let goal_fp = ctx.step_guard_cps(tp, &st_qabs, prov_goal_t, |ctx, tp, st_qabs2, gq1_eq0| {
                                                let p_q10_le_end = ctx.cmp_eq0_to_fact(tp, gq1_eq0); // p_after_p + 10 <= end_t
                                                ctx.step_guard_cps(tp, &st_qabs2, prov_goal_t, |ctx, tp, st_qcall, gq2_eq0| {
                                                    let lq = ctx.split_or_zero(tp, gq2_eq0);
                                                    let aq0 = ctx.cmp_eq0_to_fact(tp, lq[0]);
                                                    let aq1 = ctx.cmp_eq0_to_fact(tp, lq[1]);
                                                    let aq2 = ctx.cmp_eq0_to_fact(tp, lq[2]);
                                                    let aq6 = ctx.cmp_eq0_to_fact(tp, lq[3]);

                                                    let (mid_le_24, mid10_le_cl) =
                                                        view_rp.pos_bounds(ctx, tp, p_after_p, 10, cfp[0], cfp[1], p_q10_le_end);
                                                    let is_abs_q = {
                                                        let eq0 = view_rp.mem8_eq_phi(ctx, tp, p_after_p, 0, 10, mid_le_24, mid10_le_cl);
                                                        let eq0_s = tp.sym(eq0);
                                                        let c2 = tp.trans(eq0_s, aq0);
                                                        let eq1 = view_rp.mem8_eq_phi(ctx, tp, p_after_p, 1, 10, mid_le_24, mid10_le_cl);
                                                        let eq1_s = tp.sym(eq1);
                                                        let c3 = tp.trans(eq1_s, aq1);
                                                        let eq2 = view_rp.mem32_eq_phi(ctx, tp, p_after_p, 2, 10, mid_le_24, mid10_le_cl);
                                                        let eq2_s = tp.sym(eq2);
                                                        let c4 = tp.trans(eq2_s, aq2);
                                                        let eq6 = view_rp.mem32_eq_phi(ctx, tp, p_after_p, 6, 10, mid_le_24, mid10_le_cl);
                                                        let eq6_s = tp.sym(eq6);
                                                        let c5 = tp.trans(eq6_s, aq6);
                                                        let lg = ctx.pl.logic;
                                                        let mut body = tp.conj(&lg, c4, c5);
                                                        for &c in [mid_le_24, mid10_le_cl, c2, c3].iter().rev() {
                                                            body = tp.conj(&lg, c, body);
                                                        }
                                                        let u = tp.inst_term(r_abs_u, vec![(0, tb, vphi), (1, tu32, mid_t)]);
                                                        tp.eq_mp_rev(u, body)
                                                    };

                                                    // Call 2: `$compile()` for Q!
                                                    ctx.step_call_cps(tp, &st_qcall, |ctx, tp, hq| {
                                                        ctx.resume_after_call_cps(tp, &hq, None, None, &[], |ctx, tp, st_aq, _, _, _| {
                                                            ctx.step_guard_cps(tp, &st_aq, prov_goal_t, |ctx, tp, mut st_endchk, g_rq_eq0| {
                                                                let rq_eq1 = ctx.cmp_eq0_to_fact(tp, g_rq_eq0);
                                                                let view_hq = transfer_phi_mem_eqs(ctx, tp, &view_rp, hq.s_cal, hq.mem8_eq_cal, hq.mem32_eq_cal);

                                                                let p_after_p_le_24 = ctx.le_trans(tp, p_after_p, end_t, u24576, cfp[1], end_le_24576);
                                                                let p_after_p_q2 = le_q2_of_le_lit(ctx, tp, p_after_p, 24_576, p_after_p_le_24);
                                                                let le_10_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 10, 0x3FFF_FFFF);
                                                                let p_le_p10 = ctx.le_add_right(tp, p_after_p, u10, p_after_p_q2, le_10_q2);
                                                                let pq10_t = mk_u32_add(tp.arena_mut(), p_after_p, u10);
                                                                let ge40_pq10 = ctx.le_trans(tp, u40, p_after_p, pq10_t, cfp[0], p_le_p10);

                                                                let g0_q_s = tp.sym(hq.globals_cal[0]);
                                                                let g2_q_s = tp.sym(hq.globals_cal[2]);
                                                                let ge40_gq = rw_u32_le_rhs(tp, u40, ge40_pq10, g0_q_s);
                                                                let gq_le_end = rw_u32_le_lhs(tp, end_t, p_q10_le_end, g0_q_s);
                                                                let ge24_g2q = rw_u32_le_rhs(tp, u24576, cfp[3], g2_q_s);

                                                                let hyp_cq = ctx.pl.p_and_many(
                                                                    tp,
                                                                    &[
                                                                        hq.not_done_cal,
                                                                        hq.func_eq_cal,
                                                                        hq.pc_eq_cal,
                                                                        hq.mem_len_eq_cal,
                                                                        hq.ret_ok_cal,
                                                                        rq_eq1,
                                                                        hq.globals_cal[1],
                                                                        len_le_24536,
                                                                        ge40_gq,
                                                                        gq_le_end,
                                                                        ge24_g2q,
                                                                        view_hq.fa_m8,
                                                                        view_hq.fa_m32,
                                                                    ],
                                                                );
                                                                let comp_q_fa = ctx.pl.p_forall_elim_many(tp, r_compile, &[vphi, hq.s_cal]);
                                                                let ex_fq = ctx.pl.p_imp_elim(tp, comp_q_fa, hyp_cq);
                                                                let fq_fv = ctx.fresh_fv();
                                                                let fq_t = tp.arena_mut().mk_fvar(fq_fv, u32_u32);
                                                                let conj_fq_t = mk_compile_post_conj(tp.arena_mut(), h_lit, vphi, hq.s_cal, fq_t);
                                                                let a_fq = tp.assume(conj_fq_t);
                                                                let cfq = ctx.pl.p_and_split(tp, a_fq, 8);

                                                                let p_after_q = mk_vm_global(tp.arena_mut(), hq.r_cal, u0);
                                                                let q_end_rpn = mk_vm_global(tp.arena_mut(), hq.r_cal, u2);
                                                                st_endchk.globals[1] = tp.trans(st_endchk.globals[1], cfq[2]);

                                                                // Guard: `g0 != g1` (exact consumption of claim_bytes!) -> return 0
                                                                let goal_fq = ctx.step_guard_cps(tp, &st_endchk, prov_goal_t, |ctx, tp, st_c1, g_exact_eq0| {
                                                                    let pq_eq_end = ctx.cmp_eq0_to_fact(tp, g_exact_eq0); // p_after_q = 40 + len_phi
                                                                    // Rewrite AST_PARSE Q: start = mid_t + 10, end = len_phi!
                                                                    let ast_q = {
                                                                        let pctx1 = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let v_sub = mk_u32_op(a, BlockAluOp::I32Sub, v, u40);
                                                                            let pq_sub = mk_u32_op(a, BlockAluOp::I32Sub, p_after_q, u40);
                                                                            let p = mk_ast_parse_app(a, vphi, v_sub, pq_sub, fq_t);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw1 = tp.rewrite_ctx(pctx1, hq.globals_cal[0]);
                                                                        let s1 = tp.eq_mp(rw1, cfq[6]);
                                                                        let sac10 = ctx.sub_add_comm(tp, p_after_p, u10, u40);
                                                                        let sac10_s = tp.sym(sac10);
                                                                        let pctx2 = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let pq_sub = mk_u32_op(a, BlockAluOp::I32Sub, p_after_q, u40);
                                                                            let p = mk_ast_parse_app(a, vphi, v, pq_sub, fq_t);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw2 = tp.rewrite_ctx(pctx2, sac10_s);
                                                                        let s2 = tp.eq_mp(rw2, s1);
                                                                        // p_after_q - 40 = (40 + len_phi) - 40 = len_phi
                                                                        let sub_head = {
                                                                            let a = tp.arena_mut();
                                                                            let sc = a.mk_const0(CONST_WASM_STEP);
                                                                            let op = mk_u32(a, u32::from(BlockAluOp::I32Sub.opcode_byte()));
                                                                            a.mk_app(sc, op)
                                                                        };
                                                                        let r40 = tp.refl(u40);
                                                                        let sub_eq = tp.app2_eq(sub_head, pq_eq_end, r40);
                                                                        let eq_cl = eq_40_add_sub_40(ctx, tp, len_phi);
                                                                        let eq_end_sub = tp.trans(sub_eq, eq_cl);
                                                                        let pctx3 = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let m10 = mk_u32_add(a, mid_t, u10);
                                                                            let p = mk_ast_parse_app(a, vphi, m10, v, fq_t);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw3 = tp.rewrite_ctx(pctx3, eq_end_sub);
                                                                        tp.eq_mp(rw3, s2)
                                                                    };

                                                                    // Frame-lift rpn_p_rp from hp.r_cal to hq.r_cal!
                                                                    let pres_rq_rp = {
                                                                        let pctx = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let p = mk_mem_preserved_below_app(a, hq.r_cal, hq.s_cal, v);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw = tp.rewrite_ctx(pctx, hq.globals_cal[2]);
                                                                        let p1 = tp.eq_mp(rw, cfq[5]);
                                                                        let p2 = ctx.mem_pres_of_mem_eqs(tp, hq.s_cal, hp.r_cal, p_end_rpn, hq.mem8_eq_cal, hq.mem32_eq_cal);
                                                                        ctx.mem_pres_trans_at(tp, hq.r_cal, hq.s_cal, hp.r_cal, p_end_rpn, p1, p2)
                                                                    };
                                                                    let rframe_c = {
                                                                        let a = tp.arena_mut();
                                                                        let (vm1, vm0, fs, fe, ff, ilim, va) = (
                                                                            a.mk_fvar(0, u32_u32),
                                                                            a.mk_fvar(1, u32_u32),
                                                                            a.mk_fvar(2, tu32),
                                                                            a.mk_fvar(3, tu32),
                                                                            a.mk_fvar(4, u32_u32),
                                                                            a.mk_fvar(5, tu32),
                                                                            a.mk_fvar(19, tu32),
                                                                        );
                                                                        let h_ag = {
                                                                            let g1 = mk_u32_lt(a, va, ilim);
                                                                            let a4 = mk_u32_add(a, va, u4);
                                                                            let g2 = mk_u32_le(a, a4, ilim);
                                                                            let g = mk_c_and(a, g1, g2);
                                                                            let m1a = a.mk_app(vm1, va);
                                                                            let m0a = a.mk_app(vm0, va);
                                                                            let eq = a.mk_eq_typed(tu32, m1a, m0a);
                                                                            let imp = mk_c_imp(a, g, eq);
                                                                            mk_c_forall(a, 19, tu32, imp)
                                                                        };
                                                                        let rs0 = mk_rpn_sem_app(a, vm0, fs, fe, ff);
                                                                        let le_e = mk_u32_le(a, fe, ilim);
                                                                        let hyp = mk_c_and_many(a, &[rs0, le_e, h_ag]);
                                                                        let rs1 = mk_rpn_sem_app(a, vm1, fs, fe, ff);
                                                                        let imp = mk_c_imp(a, hyp, rs1);
                                                                        mk_forall_many(a, &[(0, u32_u32), (1, u32_u32), (2, tu32), (3, tu32), (4, u32_u32), (5, tu32)], imp)
                                                                    };
                                                                    let r_rpn_frame = tp.ref_thm_concl(sem.rpn_sem_frame, rframe_c);
                                                                    let rpn_p_rq = {
                                                                        let m32_rp = {
                                                                            let a = tp.arena_mut();
                                                                            let c = a.mk_const0(CONST_VM_MEM32);
                                                                            a.mk_app(c, hp.r_cal)
                                                                        };
                                                                        let m32_rq = {
                                                                            let a = tp.arena_mut();
                                                                            let c = a.mk_const0(CONST_VM_MEM32);
                                                                            a.mk_app(c, hq.r_cal)
                                                                        };
                                                                        let (_, ag_rq_rp) = ctx.dest_mem_pres(tp, hq.r_cal, hp.r_cal, p_end_rpn, pres_rq_rp);
                                                                        let inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_frame, &[m32_rq, m32_rp, u24576, p_end_rpn, fp_t, p_end_rpn]);
                                                                        let pe_refl = ctx.le_refl(tp, p_end_rpn);
                                                                        let hr = tp.conj(&ctx.pl.logic, pe_refl, ag_rq_rp);
                                                                        let h = tp.conj(&ctx.pl.logic, rpn_p_rp, hr);
                                                                        tp.mp(&ctx.pl.logic, inst, h)
                                                                    };
                                                                    let rpn_q_rq = {
                                                                        let pctx = {
                                                                            let a = tp.arena_mut();
                                                                            let v = a.mk_fvar(30, tu32);
                                                                            let c = a.mk_const0(CONST_VM_MEM32);
                                                                            let m32 = a.mk_app(c, hq.r_cal);
                                                                            let p = mk_rpn_sem_app(a, m32, v, q_end_rpn, fq_t);
                                                                            mk_lam(a, 30, tu32, p)
                                                                        };
                                                                        let rw = tp.rewrite_ctx(pctx, hq.globals_cal[2]);
                                                                        tp.eq_mp(rw, cfq[7])
                                                                    };

                                                                    // 3 cert guards: `cert_len < 4`, `magic != P34\x01`, `cert_len != 140`
                                                                    ctx.step_guard_cps(tp, &st_c1, prov_goal_t, |ctx, tp, st_c2, _| {
                                                                        ctx.step_guard_cps(tp, &st_c2, prov_goal_t, |ctx, tp, st_c3, _| {
                                                                            ctx.step_guard_cps(tp, &st_c3, prov_goal_t, |ctx, tp, st_loop_init, _| {
                                                                                // 34-probe loop via factored `probe_step_thm` (~200 ops/probe instead of ~10k!)
                                                                                let le_49008_49152 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 49_008, 49_152);
                                                                                let u49008 = mk_u32(tp.arena_mut(), 49_008);
                                                                                let p_end_le_49152 = ctx.le_trans(tp, p_end_rpn, u49008, u49152, cfp[4], le_49008_49152);
                                                                                let q_end_le_49152 = ctx.le_trans(tp, q_end_rpn, u49008, u49152, cfq[4], le_49008_49152);

                                                                                struct ProbeEnv {
                                                                                    r_probe_step: Step,
                                                                                    r_agrees_u: Step,
                                                                                    r_valid_u: Step,
                                                                                    r_prov_valid: Step,
                                                                                    vphi: TermId,
                                                                                    len_phi: TermId,
                                                                                    mid_t: TermId,
                                                                                    fp_t: TermId,
                                                                                    fq_t: TermId,
                                                                                    u24576: TermId,
                                                                                    p_end_rpn: TermId,
                                                                                    q_end_rpn: TermId,
                                                                                    cert_ptr_t: TermId,
                                                                                    p_end_le_49152: Step,
                                                                                    q_end_le_49152: Step,
                                                                                    // Header / AST facts for C_POLY34_CLAIM_VALID:
                                                                                    le_11_cl: Step,
                                                                                    cl_le_24: Step,
                                                                                    hdr_g0: Step,
                                                                                    hdr_g1: Step,
                                                                                    hdr_g2: Step,
                                                                                    hdr_g3: Step,
                                                                                    hdr_g7: Step,
                                                                                    is_abs_p: Step,
                                                                                    ast_p: Step,
                                                                                    is_abs_q: Step,
                                                                                    ast_q: Step,
                                                                                }

                                                                                struct ProbeState {
                                                                                    s_var: TermId,
                                                                                    rpn_p: Step,
                                                                                    rpn_q: Step,
                                                                                    not_done: Step,
                                                                                    func_eq: Step,
                                                                                    pc_eq: Step,
                                                                                    mem_len_eq: Step,
                                                                                    l3: Step,
                                                                                    l4: Step,
                                                                                    l5: Step,
                                                                                    l6: Step,
                                                                                    l7: Step,
                                                                                    l9: Step,
                                                                                    ret_ok: Step,
                                                                                    ret_val_eq1: Step,
                                                                                }

                                                                                fn run_34_probes(
                                                                                    ctx: &mut SymCtx,
                                                                                    tp: &mut TheoryProof<'_>,
                                                                                    env: &ProbeEnv,
                                                                                    x: u32,
                                                                                    ps: ProbeState,
                                                                                    mut eqs: Vec<Step>,
                                                                                ) -> Step {
                                                                                    if x == 34 {
                                                                                        let lg = ctx.pl.logic;
                                                                                        let mut ag_body = eqs[33];
                                                                                        for i in (0..33).rev() {
                                                                                            ag_body = tp.conj(&lg, eqs[i], ag_body);
                                                                                        }
                                                                                        let tu32 = tp.arena().ty_u32();
                                                                                        let u32_u32 = tp.arena_mut().ty_fun(tu32, tu32);
                                                                                        let u_ag = tp.inst_term(env.r_agrees_u, vec![(0, u32_u32, env.fp_t), (1, u32_u32, env.fq_t)]);
                                                                                        let agrees_th = tp.eq_mp_rev(u_ag, ag_body);

                                                                                        let u10 = mk_u32(tp.arena_mut(), 10);
                                                                                        let u11 = mk_u32(tp.arena_mut(), 11);
                                                                                        let u21 = mk_u32(tp.arena_mut(), 21);

                                                                                        let inner_th = {
                                                                                            let c4 = tp.conj(&lg, env.ast_q, agrees_th);
                                                                                            let c3 = tp.conj(&lg, env.is_abs_q, c4);
                                                                                            let c2 = tp.conj(&lg, env.ast_p, c3);
                                                                                            tp.conj(&lg, env.is_abs_p, c2)
                                                                                        };
                                                                                        let (pred_q, pred_p, pred_mid) = {
                                                                                            let a = tp.arena_mut();
                                                                                            let (vmid, vp, vq) = (a.mk_fvar(10, tu32), a.mk_fvar(11, u32_u32), a.mk_fvar(12, u32_u32));
                                                                                            let mid10 = mk_u32_add(a, env.mid_t, u10);
                                                                                            let a11 = mk_is_abs_u32_app(a, env.vphi, u11);
                                                                                            let pq_body = {
                                                                                                let s1 = mk_ast_parse_app(a, env.vphi, u21, env.mid_t, env.fp_t);
                                                                                                let s2 = mk_is_abs_u32_app(a, env.vphi, env.mid_t);
                                                                                                let s3 = mk_ast_parse_app(a, env.vphi, mid10, env.len_phi, vq);
                                                                                                let s4 = mk_poly34_agrees_app(a, env.fp_t, vq);
                                                                                                mk_c_and_many(a, &[a11, s1, s2, s3, s4])
                                                                                            };
                                                                                            let pq = mk_lam(a, 12, u32_u32, pq_body);
                                                                                            let pp_body = {
                                                                                                let s1 = mk_ast_parse_app(a, env.vphi, u21, env.mid_t, vp);
                                                                                                let s2 = mk_is_abs_u32_app(a, env.vphi, env.mid_t);
                                                                                                let s3 = mk_ast_parse_app(a, env.vphi, mid10, env.len_phi, vq);
                                                                                                let s4 = mk_poly34_agrees_app(a, vp, vq);
                                                                                                let conj = mk_c_and_many(a, &[a11, s1, s2, s3, s4]);
                                                                                                mk_c_exists(a, 12, u32_u32, conj)
                                                                                            };
                                                                                            let pp = mk_lam(a, 11, u32_u32, pp_body);
                                                                                            let pm_body = {
                                                                                                let vm10 = mk_u32_add(a, vmid, u10);
                                                                                                let s1 = mk_ast_parse_app(a, env.vphi, u21, vmid, vp);
                                                                                                let s2 = mk_is_abs_u32_app(a, env.vphi, vmid);
                                                                                                let s3 = mk_ast_parse_app(a, env.vphi, vm10, env.len_phi, vq);
                                                                                                let s4 = mk_poly34_agrees_app(a, vp, vq);
                                                                                                let conj = mk_c_and_many(a, &[a11, s1, s2, s3, s4]);
                                                                                                let exq = mk_c_exists(a, 12, u32_u32, conj);
                                                                                                mk_c_exists(a, 11, u32_u32, exq)
                                                                                            };
                                                                                            let pm = mk_lam(a, 10, tu32, pm_body);
                                                                                            (pq, pp, pm)
                                                                                        };
                                                                                        let ex_q = tp.exists_intro(&lg, u32_u32, pred_q, env.fq_t, inner_th);
                                                                                        let ex_p = tp.exists_intro(&lg, u32_u32, pred_p, env.fp_t, ex_q);
                                                                                        let ex_mid = tp.exists_intro(&lg, tu32, pred_mid, env.mid_t, ex_p);

                                                                                        let mut valid_body = ex_mid;
                                                                                        for &h in [env.le_11_cl, env.cl_le_24, env.hdr_g0, env.hdr_g1, env.hdr_g2, env.hdr_g3, env.hdr_g7].iter().rev() {
                                                                                            valid_body = tp.conj(&lg, h, valid_body);
                                                                                        }
                                                                                        let u_val = tp.inst_term(env.r_valid_u, vec![(0, tp.arena().ty_bytes(), env.vphi)]);
                                                                                        let valid_th = tp.eq_mp_rev(u_val, valid_body);
                                                                                        let pv_inst = tp.forall_elim(&lg, env.r_prov_valid, env.vphi);
                                                                                        return tp.mp(&lg, pv_inst, valid_th);
                                                                                    }

                                                                                    let xt = mk_u32(tp.arena_mut(), x);
                                                                                    let ge34_is0 = ctx.alu_eval(tp, BlockAluOp::I32GeU, x, 34);
                                                                                    let hyp_step = ctx.pl.p_and_many(
                                                                                        tp,
                                                                                        &[
                                                                                            ps.rpn_p,
                                                                                            env.p_end_le_49152,
                                                                                            ps.rpn_q,
                                                                                            env.q_end_le_49152,
                                                                                            ps.not_done,
                                                                                            ps.func_eq,
                                                                                            ps.pc_eq,
                                                                                            ps.mem_len_eq,
                                                                                            ps.l3,
                                                                                            ps.l4,
                                                                                            ps.l5,
                                                                                            ps.l6,
                                                                                            ps.l7,
                                                                                            ps.l9,
                                                                                            ge34_is0,
                                                                                            ps.ret_ok,
                                                                                            ps.ret_val_eq1,
                                                                                        ],
                                                                                    );
                                                                                    let inst = ctx.pl.p_forall_elim_many(
                                                                                        tp,
                                                                                        env.r_probe_step,
                                                                                        &[
                                                                                            ps.s_var,
                                                                                            env.u24576,
                                                                                            env.p_end_rpn,
                                                                                            env.p_end_rpn,
                                                                                            env.q_end_rpn,
                                                                                            env.cert_ptr_t,
                                                                                            xt,
                                                                                            env.fp_t,
                                                                                            env.fq_t,
                                                                                        ],
                                                                                    );
                                                                                    let post_step = ctx.pl.p_imp_elim(tp, inst, hyp_step);
                                                                                    let fp_eq_fq = ctx.pl.p_and_l(tp, post_step);
                                                                                    let ex_s2 = ctx.pl.p_and_r(tp, post_step);
                                                                                    eqs.push(fp_eq_fq);

                                                                                    let s2_fv = ctx.fresh_fv();
                                                                                    let (s2_t, conj_s2) = SymCtx::dest_exists_body_at(tp, ex_s2, s2_fv);
                                                                                    let a_s2 = tp.assume(conj_s2);
                                                                                    let cs = ctx.pl.p_and_split(tp, a_s2, 13);
                                                                                    let run_s2_s = cs[0]; // VM_RUN h s2 = VM_RUN h s
                                                                                    let run_s_s2 = tp.sym(run_s2_s);
                                                                                    let (ret_ok_n, ret_val_n) = {
                                                                                        let ts_l = tp.arena().ty_vm_state();
                                                                                        let tu32_l = tp.arena().ty_u32();
                                                                                        let u1_l = mk_u32(tp.arena_mut(), 1);
                                                                                        let ok_ctx = {
                                                                                            let a = tp.arena_mut();
                                                                                            let v = a.mk_fvar(30, ts_l);
                                                                                            let p = mk_vm_ret_ok(a, v);
                                                                                            mk_lam(a, 30, ts_l, p)
                                                                                        };
                                                                                        let rw_ok = tp.rewrite_ctx(ok_ctx, run_s_s2);
                                                                                        let rok = tp.eq_mp(rw_ok, ps.ret_ok);
                                                                                        let rv_ctx = {
                                                                                            let a = tp.arena_mut();
                                                                                            let v = a.mk_fvar(30, ts_l);
                                                                                            let rv = mk_vm_ret_val(a, v);
                                                                                            let e = a.mk_eq_typed(tu32_l, rv, u1_l);
                                                                                            mk_lam(a, 30, ts_l, e)
                                                                                        };
                                                                                        let rw_rv = tp.rewrite_ctx(rv_ctx, run_s_s2);
                                                                                        let rval = tp.eq_mp(rw_rv, ps.ret_val_eq1);
                                                                                        (rok, rval)
                                                                                    };
                                                                                    let add_eq = ctx.alu_eval(tp, BlockAluOp::I32Add, x, 1);
                                                                                    let l9_n = tp.trans(cs[12], add_eq);
                                                                                    let next_ps = ProbeState {
                                                                                        s_var: s2_t,
                                                                                        rpn_p: cs[1],
                                                                                        rpn_q: cs[2],
                                                                                        not_done: cs[3],
                                                                                        func_eq: cs[4],
                                                                                        pc_eq: cs[5],
                                                                                        mem_len_eq: cs[6],
                                                                                        l3: cs[7],
                                                                                        l4: cs[8],
                                                                                        l5: cs[9],
                                                                                        l6: cs[10],
                                                                                        l7: cs[11],
                                                                                        l9: l9_n,
                                                                                        ret_ok: ret_ok_n,
                                                                                        ret_val_eq1: ret_val_n,
                                                                                    };
                                                                                    let goal_th = run_34_probes(ctx, tp, env, x + 1, next_ps, eqs);
                                                                                    let ts_l = tp.arena().ty_vm_state();
                                                                                    ctx.pl.p_exists_elim(tp, ex_s2, s2_fv, ts_l, conj_s2, goal_th)
                                                                                }

                                                                                let enter_probes = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, st_lh: SymState| {
                                                                                    let pres_lh = ctx.mem_pres_from_state(tp, &st_lh, u49152);
                                                                                    let lift_lh = |ctx: &SymCtx, tp: &mut TheoryProof<'_>, st_a: TermId, en_a: TermId, f_a: TermId, e_le: Step, rpn_old: Step| -> Step {
                                                                                        let m_old = { let a = tp.arena_mut(); let c = a.mk_const0(CONST_VM_MEM32); a.mk_app(c, st_lh.mem_state) };
                                                                                        let m_new = { let a = tp.arena_mut(); let c = a.mk_const0(CONST_VM_MEM32); a.mk_app(c, st_lh.s_var) };
                                                                                        let (_, ag) = ctx.dest_mem_pres(tp, st_lh.s_var, st_lh.mem_state, u49152, pres_lh);
                                                                                        let inst = tp.forall_elim_many(&ctx.pl.logic, r_rpn_frame, &[m_new, m_old, st_a, en_a, f_a, u49152]);
                                                                                        let c1 = tp.conj(&ctx.pl.logic, e_le, ag);
                                                                                        let c2 = tp.conj(&ctx.pl.logic, rpn_old, c1);
                                                                                        tp.mp(&ctx.pl.logic, inst, c2)
                                                                                    };
                                                                                    let rpn_p_lh = lift_lh(ctx, tp, u24576, p_end_rpn, fp_t, p_end_le_49152, rpn_p_rq);
                                                                                    let rpn_q_lh = lift_lh(ctx, tp, p_end_rpn, q_end_rpn, fq_t, q_end_le_49152, rpn_q_rq);
                                                                                    let (_, _, cert_ptr_t) = tp.arena().dest_eq(st_lh.locals[3].concl).expect("l3");
                                                                                    let probe_env = ProbeEnv {
                                                                                        r_probe_step,
                                                                                        r_agrees_u,
                                                                                        r_valid_u,
                                                                                        r_prov_valid,
                                                                                        vphi,
                                                                                        len_phi,
                                                                                        mid_t,
                                                                                        fp_t,
                                                                                        fq_t,
                                                                                        u24576,
                                                                                        p_end_rpn,
                                                                                        q_end_rpn,
                                                                                        cert_ptr_t,
                                                                                        p_end_le_49152,
                                                                                        q_end_le_49152,
                                                                                        le_11_cl,
                                                                                        cl_le_24,
                                                                                        hdr_g0,
                                                                                        hdr_g1,
                                                                                        hdr_g2,
                                                                                        hdr_g3,
                                                                                        hdr_g7,
                                                                                        is_abs_p,
                                                                                        ast_p,
                                                                                        is_abs_q,
                                                                                        ast_q,
                                                                                    };
                                                                                    let init_ps = ProbeState {
                                                                                        s_var: st_lh.s_var,
                                                                                        rpn_p: rpn_p_lh,
                                                                                        rpn_q: rpn_q_lh,
                                                                                        not_done: st_lh.not_done,
                                                                                        func_eq: st_lh.func_eq,
                                                                                        pc_eq: st_lh.pc_eq,
                                                                                        mem_len_eq: st_lh.mem_len_eq,
                                                                                        l3: st_lh.locals[3],
                                                                                        l4: st_lh.locals[4],
                                                                                        l5: st_lh.locals[5],
                                                                                        l6: st_lh.locals[6],
                                                                                        l7: st_lh.locals[7],
                                                                                        l9: st_lh.locals[9],
                                                                                        ret_ok: st_lh.ret_ok,
                                                                                        ret_val_eq1: st_lh.ret_val_eq1.expect("ret_val_eq1"),
                                                                                    };
                                                                                    run_34_probes(ctx, tp, &probe_env, 0, init_ps, Vec::with_capacity(34))
                                                                                };
                                                                                let (_, l_init) = ctx.lift_of(st_loop_init.func_idx, st_loop_init.pc);
                                                                                if matches!(l_init.term, holw_core::wasm::VmBlockTerm::Jump { .. }) {
                                                                                    ctx.step_jump_cps(tp, &st_loop_init, enter_probes)
                                                                                } else {
                                                                                    enter_probes(ctx, tp, st_loop_init)
                                                                                }
                                                                            })
                                                                        })
                                                                    })
                                                                });
                                                                ctx.pl.p_exists_elim(tp, ex_fq, fq_fv, u32_u32, conj_fq_t, goal_fq)
                                                            })
                                                        })
                                                    })
                                                })
                                            });
                                            ctx.pl.p_exists_elim(tp, ex_fp, fp_fv, u32_u32, conj_fp_t, goal_fp)
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    });

    // Fold `C_CHECKER_SOUND (HashLit k1_hash)`!
    let lg = ctx.pl.logic;
    let imp_sound = tp.disch(&lg, acc_hyp_t, prov_phi);
    let fa_sound = tp.forall_intro_many(&lg, &[(0, tb), (1, tb), (2, tu64)], imp_sound);
    let u_cs = tp.inst_term(r_cs_u, vec![(0, th, h_lit)]);
    let checker_sound = tp.eq_mp_rev(u_cs, fa_sound);

    // Conjoin `WasmBytes` + 4 `WasmEval` witnesses (`Ok(1)`, `Ok(0)`, `Ok(2)`, `Trap(OutOfFuel)`)
    let wb_concl = {
        let a = tp.arena_mut();
        let lhs = mk_wasm_bytes_app(a, h_lit);
        let rhs = a.intern_bytes(k1_wasm);
        a.mk_eq_typed(tb, lhs, rhs)
    };
    let wb = tp.wasm_bytes(k1_hash, wb_concl);

    let mk_ev_concl = |tp: &mut TheoryProof<'_>, inp: &[u8], fuel: u64, out: VmOutcome| -> TermId {
        let a = tp.arena_mut();
        let ev_c = a.mk_const0(CONST_EVAL_WASM);
        let ib = a.intern_bytes(inp);
        let ft = a.intern_term(TermKind::U64Lit(fuel));
        let lhs = mk_app3(a, ev_c, h_lit, ib, ft);
        let rhs = a.intern_term(TermKind::OutcomeLit(out));
        a.mk_eq_typed(a.ty_outcome(), lhs, rhs)
    };
    let c_acc = mk_ev_concl(&mut tp, valid_in, valid_fuel, VmOutcome::Ok(Some(Val::I32(1))));
    let w_acc = tp.wasm_eval(k1_hash, valid_in.to_vec(), valid_fuel, c_acc);
    let c_rej = mk_ev_concl(&mut tp, reject_in, valid_fuel, VmOutcome::Ok(Some(Val::I32(0))));
    let w_rej = tp.wasm_eval(k1_hash, reject_in.to_vec(), valid_fuel, c_rej);
    let c_fb = mk_ev_concl(&mut tp, fallback_in, valid_fuel, VmOutcome::Ok(Some(Val::I32(2))));
    let w_fb = tp.wasm_eval(k1_hash, fallback_in.to_vec(), valid_fuel, c_fb);
    let c_oof = mk_ev_concl(&mut tp, valid_in, 0, VmOutcome::Trap(Trap::OutOfFuel));
    let w_oof = tp.wasm_eval(k1_hash, valid_in.to_vec(), 0, c_oof);

    let j1 = tp.conj(&lg, w_fb, w_oof);
    let j2 = tp.conj(&lg, w_rej, j1);
    let j3 = tp.conj(&lg, w_acc, j2);
    let j4 = tp.conj(&lg, wb, j3);
    let _full = tp.conj(&lg, checker_sound, j4);

    let _ = (u0, u1, u2, u3, u6, u7, u51);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

#[cfg(test)]
#[allow(dead_code)]
#[path = "../../checkers/poly34_checker.rs"]
mod test_poly34_checker;

#[cfg(test)]
mod tests {
    use super::test_poly34_checker as poly34_checker;
    use super::*;
    use crate::detvm_sem::admit_detvm_sem;
    use crate::prov_holw::{
        admit_checker_switch_dominance, admit_prov_holw, mk_poly34_agrees_app,
        register_prov_holw_sigs,
    };
    use holw_core::holb::encode_term_canonical;
    use holw_core::sha256::sha256;

    fn hash_claim(b: &[u8]) -> Hash {
        let mut buf = Vec::with_capacity(12 + b.len());
        buf.extend_from_slice(b"HOLW-THM-V1\0");
        buf.extend_from_slice(b);
        sha256(&buf)
    }

    fn mk_sample_poly34_claim_and_inputs() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        // Simple deg-2 Horner vs unrolled polynomial: (1 + x*(2 + x*3)) vs (1 + (2*x + 3*x*x))
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(0, tu32);
        let (c1, c2, c3) = (mk_u32(&mut a, 1), mk_u32(&mut a, 2), mk_u32(&mut a, 3));
        let p_body = {
            let t1 = mk_u32_op(&mut a, BlockAluOp::I32Mul, vx, c3);
            let t2 = mk_u32_add(&mut a, c2, t1);
            let t3 = mk_u32_op(&mut a, BlockAluOp::I32Mul, vx, t2);
            mk_u32_add(&mut a, c1, t3)
        };
        let q_body = {
            let x2 = mk_u32_op(&mut a, BlockAluOp::I32Mul, vx, vx);
            let t3 = mk_u32_op(&mut a, BlockAluOp::I32Mul, c3, x2);
            let t2 = mk_u32_op(&mut a, BlockAluOp::I32Mul, c2, vx);
            let t23 = mk_u32_add(&mut a, t2, t3);
            mk_u32_add(&mut a, c1, t23)
        };
        let fp = mk_lam(&mut a, 0, tu32, p_body);
        let fq = mk_lam(&mut a, 0, tu32, q_body);
        let claim = mk_poly34_agrees_app(&mut a, fp, fq);
        let claim_bytes = encode_term_canonical(&a, claim).expect("encode claim");
        let claim_hash = hash_claim(&claim_bytes);
        let mut probes = [0u32; 34];
        for x in 0..34u32 {
            probes[x as usize] = 1u32.wrapping_add(x.wrapping_mul(2u32.wrapping_add(x.wrapping_mul(3))));
        }
        let valid_cert = poly34_checker::encode_poly34_cert(&probes);
        let mut bad_probes = probes;
        bad_probes[0] ^= 1;
        let bad_cert = poly34_checker::encode_poly34_cert(&bad_probes);
        let valid_in = poly34_checker::build_checker_vm_input(&claim_hash, &claim_bytes, &valid_cert);
        let reject_in = poly34_checker::build_checker_vm_input(&claim_hash, &claim_bytes, &bad_cert);
        let fb_claim = b"NOT_POLY34";
        let fb_hash = hash_claim(fb_claim);
        let fallback_in = poly34_checker::build_checker_vm_input(&fb_hash, fb_claim, &valid_cert);
        (valid_in, reject_in, fallback_in)
    }

    #[test]
    fn k1_unconditional_soundness_registers_with_zero_conditional_bridges() {
        let mut core = Core::in_memory();
        let prov = admit_prov_holw(&mut core).expect("admit prov_holw");
        let sem = admit_detvm_sem(&mut core, &prov).expect("admit detvm_sem");

        let k1_wasm = poly34_checker::emit_k1_poly34_checker_wasm().expect("emit K_1");
        let k1_hash = core.put_wasm(&k1_wasm).expect("put K_1");
        let (valid_in, reject_in, fallback_in) = mk_sample_poly34_claim_and_inputs();

        let sound_thm = admit_k1_unconditional_soundness(
            &mut core,
            &sem,
            k1_hash,
            &k1_wasm,
            &valid_in,
            poly34_checker::K1_POLY34_DEFAULT_FUEL,
            &reject_in,
            &fallback_in,
        )
        .expect("admit K_1 unconditional soundness");

        // Register K_1 with DEFAULT EMPTY approved_checker_bridges!
        let (sw_thm, _) = admit_checker_switch_dominance(
            &mut core,
            k1_hash,
            [0u8; 32],
            10_000,
            50,
            100,
            0,
            1_000,
            200,
            1_000,
            200,
        )
        .expect("admit switch dominance");

        core.register_checker(k1_hash, sound_thm, sw_thm, 0)
            .expect("register K_1 unconditionally");
        assert!(core.conditional_checker_bridges().is_empty());
        println!("K_1 UNCONDITIONAL SOUNDNESS PASSED! conditional_bridges=0, sound_thm={sound_thm:?}");
    }

    #[test]
    fn k1_one_byte_mutation_breaks_soundness_proof() {
        let mut core = Core::in_memory();
        let prov = admit_prov_holw(&mut core).expect("admit prov_holw");
        let sem = admit_detvm_sem(&mut core, &prov).expect("admit detvm_sem");
        let (valid_in, reject_in, fallback_in) = mk_sample_poly34_claim_and_inputs();

        // Mutate 1 byte in K_1's 34-probe loop comparison (flip `i32.ne` 0x47 -> `i32.eq` 0x46 or constant 34 -> 1)
        let mut mutated = poly34_checker::emit_k1_poly34_checker_wasm().expect("emit K_1");
        // Find the `i32.const 34` (`0x41 0x22`) followed by `i32.ge_u` (`0x4f`) in func 2!
        let pos = mutated
            .windows(3)
            .position(|w| w == [0x41, 0x22, 0x4f])
            .expect("find probe bound 34");
        mutated[pos + 1] = 0x01; // mutate loop bound 34 -> 1!
        let m_hash = core.put_wasm(&mutated).expect("put mutated K_1");

        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            admit_k1_unconditional_soundness(
                &mut core,
                &sem,
                m_hash,
                &mutated,
                &valid_in,
                poly34_checker::K1_POLY34_DEFAULT_FUEL,
                &reject_in,
                &fallback_in,
            )
        }));
        let failed = match res {
            Err(_) => true,
            Ok(Err(_)) => true,
            Ok(Ok(_)) => false,
        };
        assert!(failed, "mutated K_1.wasm MUST NOT verify unconditional soundness!");
    }
}
