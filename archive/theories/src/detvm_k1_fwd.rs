//! PR-25 Option B: Forward completeness of `K_1.wasm` on `C_POLY_PARSED` claims.
//!
//! Proves directly from `ProofOp::WasmStepRefl` on `K_1.wasm`'s actual bytecode:
//! 1. `admit_k1_eval_atoms_fwd` — forward execution of `K_1` func 1 (`$eval`) for
//!    `PUSH_X`, `PUSH_CONST`, `ADD`, `MUL`, and loop exit (`ip == end`).
//! 2. `admit_k1_compile_leaves_fwd` — forward execution of `K_1` func 0 (`$compile`)
//!    for `U32Lit(c)` and `BVar(0, U32)`.
//! 3. `admit_k1_horner_fwd` — structural induction over `C_HORNER_AST` proving both
//!    `$compile` (within `C_BUDGET_CF(k)`) and `$eval` loop (within `C_BUDGET_EF(k)`).
//! 4. `admit_k1_poly_fwd` — lifts `C_HORNER_AST` to `C_POLY_PARSED` (single Horner
//!    or `ADD(Horner(a), Horner(b))`), proving `$compile` (`<= 52_000` fuel, `<= 4_104`
//!    RPN bytes) and full `$eval` (`<= 26_000` fuel, preserving memory `< 49152`).
//! 5. `admit_k1_check_fwd` — runs `K_1` func 2 (`check`) forward from `VM_INIT`
//!    with `fuel = 5_000_000` across all 34 probes, concluding
//!    `C_DETVM_ACCEPTS (HashLit k1_hash) pi phi 5_000_000`!

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    HolArena, HolError, TermId, TermKind, CONST_EVAL_WASM, CONST_OUTCOME_OK_I32,
    CONST_PACK_WCHK_INPUT, CONST_U64_ADD, CONST_U64_LE, CONST_VM_GLOBAL, CONST_VM_MEM32,
    CONST_VM_MEM8, CONST_WASM_IS_OK, CONST_WASM_STEP,
};
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_core::wasm::{DetModule, Val, VmBlockTerm, VmMemoryConfig, VmOutcome};
use holw_core::wasm_axioms::{BlockAluOp, WasmBridgeAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::detvm_k1::{
    add_const_le_lit, eq_40_add_sub_40, eq_40_plus_pos, eq_40_plus_pos_plus_k, le_q2_of_le_lit,
    lt_add_pos, rw_u32_le_lhs, rw_u32_le_rhs, rw_u32_lt_lhs, rw_u32_lt_rhs, transfer_phi_mem_eqs,
    PhiMemView,
};
use crate::detvm_sem::{
    admit_bridge_ax, discover_func_blocks, mk_app1, mk_budget_cf_app, mk_budget_ef_app,
    mk_budget_laws_concl, mk_c_and_many, mk_c_app2, mk_horner_ast_app, mk_horner_ast_closed_app,
    mk_mem_preserved_below_app, mk_p_and_many, mk_poly_parsed_app, mk_poly_parsed_body, mk_u32,
    mk_u32_lt, mk_u64, mk_u64_add, mk_u64_le, mk_vm_call_depth, mk_vm_done, mk_vm_fuel,
    mk_vm_func, mk_vm_global, mk_vm_local, mk_vm_mem32, mk_vm_mem8, mk_vm_mem_len, mk_vm_pc,
    mk_vm_ret_ok, mk_vm_ret_val, mk_vm_run, register_detvm_sem_sigs, DetVmSemHashes, C_BUDGET_CF,
    C_BUDGET_EF,
};
use crate::detvm_step::{FwdCallHandoff, FwdState, SymCtx};
use crate::logic::{
    dest_binop_const, mk_app2, mk_app3, mk_app_many, mk_c_exists, mk_c_forall, mk_forall_many,
    mk_lam, mk_lam_many, Step, TheoryArena, TheoryProof, C_OR,
};
use crate::prov_holw::{
    mk_bytes_get32, mk_bytes_get8, mk_bytes_len, mk_detvm_accepts_app, mk_is_abs_u32_app,
    mk_is_abs_u32_body, mk_u32_add, mk_u32_le, mk_u32_op,
};

pub const K1_FWD_FUEL: u64 = 5_000_000;
const HALF_U64_LIM: u64 = 0x1FFF_FFFF_FFFF_FFFF;
const FULL_U64_LIM: u64 = 0x3FFF_FFFF_FFFF_FFFF;

/// Helper: finds the single loop header PC in `K_1` func `fidx`.
pub(crate) fn find_single_loop_pc(module: &DetModule, fidx: u32) -> Result<u32, CoreError> {
    let blks = discover_func_blocks(module, fidx, VmMemoryConfig::default())
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;
    blks.iter()
        .find_map(|(&spc, (_, lift))| match lift.term {
            VmBlockTerm::Jump { target_pc } if target_pc < spc => Some(target_pc),
            _ => None,
        })
        .ok_or(CoreError::Hol(HolError::InvalidHolb("missing loop header pc")))
}

/// Helper: proves `a <= 0x1FFF_FFFF_FFFF_FFFF` from `a <= lit` (where `lit <= HALF_U64_LIM`).
fn u64_le_half_of_le_lit(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    a_t: TermId,
    lit: u64,
    a_le_lit: Step,
) -> Step {
    let [le_lh, _, _] = ctx.u64_eval(tp, lit, HALF_U64_LIM);
    let lt = mk_u64(tp.arena_mut(), lit);
    let ht = mk_u64(tp.arena_mut(), HALF_U64_LIM);
    ctx.u64_le_trans(tp, a_t, lt, ht, a_le_lit, le_lh)
}

/// Helper: proves `U64Le (U64Add a b) 0x1FFF_FFFF_FFFF_FFFF` given `a <= cap_a`, `b <= cap_b`, `cap_a + cap_b <= HALF_U64_LIM`.
fn u64_add_le_half(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    a_t: TermId,
    b_t: TermId,
    cap_a: u64,
    cap_b: u64,
    a_le: Step,
    b_le: Step,
) -> Step {
    assert!(cap_a + cap_b <= HALF_U64_LIM);
    let ca_t = mk_u64(tp.arena_mut(), cap_a);
    let cb_t = mk_u64(tp.arena_mut(), cap_b);
    let [ca_lim, _, _] = ctx.u64_eval(tp, cap_a, FULL_U64_LIM);
    let [cb_lim, _, _] = ctx.u64_eval(tp, cap_b, FULL_U64_LIM);
    let b_lim = {
        let lt = mk_u64(tp.arena_mut(), FULL_U64_LIM);
        ctx.u64_le_trans(tp, b_t, cb_t, lt, b_le, cb_lim)
    };
    // a + b <= cap_a + b
    let f5_1 = ctx.pl.p_forall_elim_many(tp, ctx.fl[4], &[a_t, ca_t, b_t]);
    let h1 = ctx.pl.p_and_many(tp, &[a_le, ca_lim, b_lim]);
    let ab_le_cab = ctx.pl.p_imp_elim(tp, f5_1, h1);
    // b + cap_a <= cap_b + cap_a -> cap_a + b <= cap_a + cap_b
    let f5_2 = ctx.pl.p_forall_elim_many(tp, ctx.fl[4], &[b_t, cb_t, ca_t]);
    let h2 = ctx.pl.p_and_many(tp, &[b_le, cb_lim, ca_lim]);
    let bca_le = ctx.pl.p_imp_elim(tp, f5_2, h2);
    let comm1 = ctx.pl.p_forall_elim_many(tp, ctx.fl[5], &[b_t, ca_t]);
    let cbca = mk_u64_add(tp.arena_mut(), cb_t, ca_t);
    let s1 = ctx.rw_u64_le_lhs(tp, cbca, bca_le, comm1);
    let eq_sum = if cap_b <= cap_a {
        let [_, _, eq_add] = ctx.u64_eval(tp, cap_b, cap_a);
        eq_add
    } else {
        let [_, _, eq_add] = ctx.u64_eval(tp, cap_a, cap_b);
        let comm2 = ctx.pl.p_forall_elim_many(tp, ctx.fl[5], &[cb_t, ca_t]);
        tp.trans(comm2, eq_add)
    };
    let cab = mk_u64_add(tp.arena_mut(), ca_t, b_t);
    let s2 = ctx.rw_u64_le_rhs(tp, cab, s1, eq_sum);
    let ab = mk_u64_add(tp.arena_mut(), a_t, b_t);
    let sum_t = mk_u64(tp.arena_mut(), cap_a + cap_b);
    let ab_le_sum = ctx.u64_le_trans(tp, ab, cab, sum_t, ab_le_cab, s2);
    u64_le_half_of_le_lit(ctx, tp, ab, cap_a + cap_b, ab_le_sum)
}

/// Helper: weakens `U64Le (U64Add rem (U64Lit(slack))) f` to `U64Le rem f` (given `rem <= HALF_U64_LIM`).
fn u64_drop_slack(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    rem_t: TermId,
    rem_le_half: Step,
    slack: u64,
    f_t: TermId,
    le_add: Step,
) -> Step {
    let sl_t = mk_u64(tp.arena_mut(), slack);
    let [half_lim, _, _] = ctx.u64_eval(tp, HALF_U64_LIM, FULL_U64_LIM);
    let ht = mk_u64(tp.arena_mut(), HALF_U64_LIM);
    let lt = mk_u64(tp.arena_mut(), FULL_U64_LIM);
    let rem_lim = ctx.u64_le_trans(tp, rem_t, ht, lt, rem_le_half, half_lim);
    let [sl_lim, _, _] = ctx.u64_eval(tp, slack, FULL_U64_LIM);
    let f9 = ctx.pl.p_forall_elim_many(tp, ctx.fl[8], &[rem_t, sl_t]);
    let rem_le_add = ctx.pl.p_imp_elim(tp, f9, ctx.pl.p_and_intro(tp, rem_lim, sl_lim));
    let rs = mk_u64_add(tp.arena_mut(), rem_t, sl_t);
    ctx.u64_le_trans(tp, rem_t, rs, f_t, rem_le_add, le_add)
}

/// Helper: converts `U64Le (U64Add rem (U64Lit(b))) f` to `U64Le (U64Add rem (U64Lit(a))) f` when `a <= b`.
fn u64_weaken_slack(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    rem_t: TermId,
    rem_le_half: Step,
    a: u64,
    b: u64,
    f_t: TermId,
    le_b: Step,
) -> Step {
    if a == b {
        return le_b;
    }
    assert!(a < b);
    let at = mk_u64(tp.arena_mut(), a);
    let bt = mk_u64(tp.arena_mut(), b);
    let [le_ab, _, _] = ctx.u64_eval(tp, a, b);
    let [b_lim, _, _] = ctx.u64_eval(tp, b, FULL_U64_LIM);
    let [half_lim, _, _] = ctx.u64_eval(tp, HALF_U64_LIM, FULL_U64_LIM);
    let ht = mk_u64(tp.arena_mut(), HALF_U64_LIM);
    let lt = mk_u64(tp.arena_mut(), FULL_U64_LIM);
    let rem_lim = ctx.u64_le_trans(tp, rem_t, ht, lt, rem_le_half, half_lim);
    let f5 = ctx.pl.p_forall_elim_many(tp, ctx.fl[4], &[at, bt, rem_t]);
    let h = ctx.pl.p_and_many(tp, &[le_ab, b_lim, rem_lim]);
    let ar_le_br = ctx.pl.p_imp_elim(tp, f5, h);
    let c1 = ctx.pl.p_forall_elim_many(tp, ctx.fl[5], &[at, rem_t]);
    let c2 = ctx.pl.p_forall_elim_many(tp, ctx.fl[5], &[bt, rem_t]);
    let br = mk_u64_add(tp.arena_mut(), bt, rem_t);
    let ra = mk_u64_add(tp.arena_mut(), rem_t, at);
    let rb = mk_u64_add(tp.arena_mut(), rem_t, bt);
    let s1 = ctx.rw_u64_le_lhs(tp, br, ar_le_br, c1);
    let s2 = ctx.rw_u64_le_rhs(tp, ra, s1, c2);
    ctx.u64_le_trans(tp, ra, rb, f_t, s2, le_b)
}

/// Helper: proves `I32Eq a b = 1` from `a = b`, and `I32Ne a b = 0` from `a = b`, and `I32Eq a b = 0` from `a != b`.
fn eq_is1_of_eq(ctx: &SymCtx, tp: &mut TheoryProof<'_>, a: TermId, b: TermId, eq_ab: Step) -> Step {
    let inst = ctx.pl.p_forall_elim_many(tp, ctx.lc[1], &[a, b]);
    ctx.pl.p_imp_elim(tp, inst, eq_ab)
}
fn ne_is0_of_eq(ctx: &SymCtx, tp: &mut TheoryProof<'_>, a: TermId, b: TermId, eq_ab: Step) -> Step {
    let inst = ctx.pl.p_forall_elim_many(tp, ctx.lc[6], &[a, b]);
    ctx.pl.p_imp_elim(tp, inst, eq_ab)
}
fn ne0_of_eq1(ctx: &SymCtx, tp: &mut TheoryProof<'_>, x: TermId, eq1: Step) -> Step {
    let tu32 = tp.arena().ty_u32();
    let u0 = mk_u32(tp.arena_mut(), 0);
    let eq0_t = tp.arena_mut().mk_eq_typed(tu32, x, u0);
    let a0 = tp.assume(eq0_t);
    let eq1_s = tp.sym(eq1);
    let e10 = tp.trans(eq1_s, a0);
    let neq10 = admit_bridge_ax(tp, WasmBridgeAxiomKind::U32LitNeq { a: 1, b: 0 });
    let cf = ctx.pl.p_not_elim(tp, neq10, e10);
    ctx.pl.p_not_intro(tp, eq0_t, cf)
}
fn or_zero_of_both(ctx: &SymCtx, tp: &mut TheoryProof<'_>, x: TermId, y: TermId, x0: Step, y0: Step) -> Step {
    let or_head = {
        let a = tp.arena_mut();
        let sc = a.mk_const0(CONST_WASM_STEP);
        let op = mk_u32(a, u32::from(BlockAluOp::I32Or.opcode_byte()));
        a.mk_app(sc, op)
    };
    let comb = tp.app2_eq(or_head, x0, y0);
    let ev = ctx.alu_eval(tp, BlockAluOp::I32Or, 0, 0);
    tp.trans(comb, ev)
}
fn gt_u_is0_of_le(ctx: &SymCtx, tp: &mut TheoryProof<'_>, a: TermId, b: TermId, a_le_b: Step) -> Step {
    // I32GtU a b = I32LtU b a = 0 (since a <= b => I32LtU b a = 0)
    let c19 = ctx.pl.p_forall_elim_many(tp, ctx.lc[18], &[a, b]);
    let c18 = ctx.pl.p_forall_elim_many(tp, ctx.lc[17], &[b, a]);
    let lt0 = ctx.pl.p_imp_elim(tp, c18, a_le_b);
    tp.trans(c19, lt0)
}
fn lt_u_is0_of_le(ctx: &SymCtx, tp: &mut TheoryProof<'_>, a: TermId, b: TermId, b_le_a: Step) -> Step {
    let c18 = ctx.pl.p_forall_elim_many(tp, ctx.lc[17], &[a, b]);
    ctx.pl.p_imp_elim(tp, c18, b_le_a)
}

/// Helper: steps a `Jump` chain forward spending from `rem + slack` until hitting `stop_pc`.
#[allow(clippy::too_many_arguments)]
fn step_jump_chain_add_fwd<F>(
    ctx: &mut SymCtx,
    tp: &mut TheoryProof<'_>,
    st: FwdState,
    rem_t: TermId,
    rem_le_half: Step,
    slack: u64,
    stop_pc: u32,
    k: F,
) -> Step
where
    F: FnOnce(&mut SymCtx, &mut TheoryProof<'_>, FwdState, u64) -> Step,
{
    if st.pc == stop_pc {
        return k(ctx, tp, st, slack);
    }
    let cost = ctx.lift_of(st.func_idx, st.pc).1.cost;
    let (cf, rf) = ctx.u64_spend_add_lit(tp, st.s_var, rem_t, rem_le_half, slack, cost, st.fuel_ge);
    ctx.step_jump_fwd(tp, &st, cf, rf, &[], |ctx, tp, st1| {
        step_jump_chain_add_fwd(ctx, tp, st1, rem_t, rem_le_half, slack - cost, stop_pc, k)
    })
}

/// Helper: proves `C_MEM_PRESERVED_BELOW s1 s0 lim` from `FwdState::last_store` when `lim <= ea`.
fn mem_pres_from_fwd_store(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    s1: TermId,
    s0: TermId,
    ea_t: TermId,
    lim_t: TermId,
    lim_le_ea: Step,
    ea_le_q2: Step,
    si: crate::detvm_step::StoreInfo,
) -> Step {
    let tu32 = tp.arena().ty_u32();
    let u4 = mk_u32(tp.arena_mut(), 4);
    let (_, raw_ea, _) = tp.arena().dest_eq(si.ea_eq.concl).expect("ea_eq");
    let ea_eq_s = tp.sym(si.ea_eq);
    let f8 = {
        let va = tp.arena_mut().mk_fvar(10, tu32);
        let lt_ea_t = mk_u32_lt(tp.arena_mut(), va, ea_t);
        let ea4 = mk_u32_add(tp.arena_mut(), ea_t, u4);
        let ge_ea4_t = mk_u32_le(tp.arena_mut(), ea4, va);
        let g_t = tp.arena_mut().mk_or(lt_ea_t, ge_ea4_t);
        let a_g = tp.assume(g_t);
        let ctx_g = {
            let a = tp.arena_mut();
            let v = a.mk_fvar(30, tu32);
            let p1 = mk_u32_lt(a, va, v);
            let v4 = mk_u32_add(a, v, u4);
            let p2 = mk_u32_le(a, v4, va);
            let p = a.mk_or(p1, p2);
            mk_lam(a, 30, tu32, p)
        };
        let rw = tp.rewrite_ctx(ctx_g, ea_eq_s);
        let raw_g = tp.eq_mp(rw, a_g);
        let inst = ctx.pl.p_forall_elim(tp, si.frame8, va);
        let eq = ctx.pl.p_imp_elim(tp, inst, raw_g);
        let imp = ctx.pl.p_imp_intro(tp, g_t, eq);
        ctx.pl.p_forall_intro(tp, 10, tu32, imp)
    };
    let f32 = {
        let va = tp.arena_mut().mk_fvar(10, tu32);
        let lt_ea_t = mk_u32_lt(tp.arena_mut(), va, ea_t);
        let diff = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Sub, ea_t, va);
        let gap4 = mk_u32_le(tp.arena_mut(), u4, diff);
        let below4 = tp.arena_mut().mk_and(lt_ea_t, gap4);
        let ea4 = mk_u32_add(tp.arena_mut(), ea_t, u4);
        let ge_ea4_t = mk_u32_le(tp.arena_mut(), ea4, va);
        let g_t = tp.arena_mut().mk_or(below4, ge_ea4_t);
        let a_g = tp.assume(g_t);
        let ctx_g = {
            let a = tp.arena_mut();
            let v = a.mk_fvar(30, tu32);
            let p1 = mk_u32_lt(a, va, v);
            let df = mk_u32_op(a, BlockAluOp::I32Sub, v, va);
            let gp = mk_u32_le(a, u4, df);
            let b4 = a.mk_and(p1, gp);
            let v4 = mk_u32_add(a, v, u4);
            let p2 = mk_u32_le(a, v4, va);
            let p = a.mk_or(b4, p2);
            mk_lam(a, 30, tu32, p)
        };
        let rw = tp.rewrite_ctx(ctx_g, ea_eq_s);
        let raw_g = tp.eq_mp(rw, a_g);
        let inst = ctx.pl.p_forall_elim(tp, si.frame32, va);
        let eq = ctx.pl.p_imp_elim(tp, inst, raw_g);
        let imp = ctx.pl.p_imp_intro(tp, g_t, eq);
        ctx.pl.p_forall_intro(tp, 10, tu32, imp)
    };
    let _ = raw_ea;
    let pres_ea = ctx.mem_pres_of_store_at(tp, s1, s0, ea_t, ea_le_q2, f8, f32);
    ctx.mem_pres_mono_at(tp, s1, s0, lim_t, ea_t, lim_le_ea, pres_ea)
}

// ============================================================================
// Part 1: `admit_k1_eval_atoms_fwd` — 5 Atomic `$eval` Forward Steps
// ============================================================================

fn mk_eval_atom_push_concl(
    a: &mut HolArena,
    k1_hash: Hash,
    loop_pc_f1: u32,
    op_code: u32,
    slack: u64,
) -> TermId {
    let (ts, tu32, tu64) = (a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vs, vip, vend, vx, vsp, vrem, vc, vs2) = (
        a.mk_fvar(0, ts),
        a.mk_fvar(1, tu32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, tu32),
        a.mk_fvar(5, tu64),
        a.mk_fvar(6, tu32),
        a.mk_fvar(7, ts),
    );
    let (u0, u1, u2, u3, u4, u8, u_op, u_lpc, u49000, u49152, u65532, u65536) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, 4),
        mk_u32(a, 8),
        mk_u32(a, op_code),
        mk_u32(a, loop_pc_f1),
        mk_u32(a, 49_000),
        mk_u32(a, 49_152),
        mk_u32(a, 65_532),
        mk_u32(a, 65_536),
    );
    let half_t = mk_u64(a, HALF_U64_LIM);
    let sl_t = mk_u64(a, slack);
    let mut hyps = vec![
        { let d = mk_vm_done(a, vs); a.mk_not(d) },
        { let f = mk_vm_func(a, vs); a.mk_eq_typed(tu32, f, u1) },
        { let p = mk_vm_pc(a, vs); a.mk_eq_typed(tu32, p, u_lpc) },
        { let ml = mk_vm_mem_len(a, vs); a.mk_eq_typed(tu32, ml, u65536) },
        { let l = mk_vm_local(a, vs, u0); a.mk_eq_typed(tu32, l, vip) },
        { let l = mk_vm_local(a, vs, u1); a.mk_eq_typed(tu32, l, vend) },
        { let l = mk_vm_local(a, vs, u2); a.mk_eq_typed(tu32, l, vx) },
        { let l = mk_vm_local(a, vs, u3); a.mk_eq_typed(tu32, l, vsp) },
        mk_u32_lt(a, vip, vend),
        mk_u32_le(a, vip, u49000),
        mk_u32_le(a, u49152, vsp),
        mk_u32_le(a, vsp, u65532),
        { let m = mk_vm_mem32(a, vs, vip); a.mk_eq_typed(tu32, m, u_op) },
        mk_u64_le(a, vrem, half_t),
        { let f = mk_vm_fuel(a, vs); let rs = mk_u64_add(a, vrem, sl_t); mk_u64_le(a, rs, f) },
    ];
    let push_val = if op_code == 1 {
        let ip4 = mk_u32_add(a, vip, u4);
        let m4 = mk_vm_mem32(a, vs, ip4);
        hyps.push(a.mk_eq_typed(tu32, m4, vc));
        vc
    } else {
        vx
    };
    let hyp = mk_p_and_many(a, &hyps);

    let run_s = mk_vm_run(a, h_lit, vs);
    let run_s2 = mk_vm_run(a, h_lit, vs2);
    let ip8 = mk_u32_add(a, vip, u8);
    let sp4 = mk_u32_add(a, vsp, u4);
    let posts = [
        a.mk_eq_typed(ts, run_s, run_s2),
        { let d = mk_vm_done(a, vs2); a.mk_not(d) },
        { let f = mk_vm_func(a, vs2); a.mk_eq_typed(tu32, f, u1) },
        { let p = mk_vm_pc(a, vs2); a.mk_eq_typed(tu32, p, u_lpc) },
        { let ml = mk_vm_mem_len(a, vs2); a.mk_eq_typed(tu32, ml, u65536) },
        { let l = mk_vm_local(a, vs2, u0); a.mk_eq_typed(tu32, l, ip8) },
        { let l = mk_vm_local(a, vs2, u1); a.mk_eq_typed(tu32, l, vend) },
        { let l = mk_vm_local(a, vs2, u2); a.mk_eq_typed(tu32, l, vx) },
        { let l = mk_vm_local(a, vs2, u3); a.mk_eq_typed(tu32, l, sp4) },
        { let m = mk_vm_mem32(a, vs2, vsp); a.mk_eq_typed(tu32, m, push_val) },
        mk_mem_preserved_below_app(a, vs2, vs, vsp),
        { let f = mk_vm_fuel(a, vs2); mk_u64_le(a, vrem, f) },
    ];
    let ex_body = mk_p_and_many(a, &posts);
    let ex = a.mk_exists(7, ts, ex_body, 900);
    let mut t = a.mk_imp(hyp, ex);
    if op_code == 1 {
        t = a.mk_forall(6, tu32, t);
    }
    t = a.mk_forall(5, tu64, t);
    t = a.mk_forall(4, tu32, t);
    t = a.mk_forall(3, tu32, t);
    t = a.mk_forall(2, tu32, t);
    t = a.mk_forall(1, tu32, t);
    a.mk_forall(0, ts, t)
}

fn mk_eval_atom_bin_concl(
    a: &mut HolArena,
    k1_hash: Hash,
    loop_pc_f1: u32,
    op_code: u32,
    alu: BlockAluOp,
    slack: u64,
) -> TermId {
    let (ts, tu32, tu64) = (a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vs, vip, vend, vx, vsp0, vrem, va, vb, vs2) = (
        a.mk_fvar(0, ts),
        a.mk_fvar(1, tu32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, tu32),
        a.mk_fvar(5, tu64),
        a.mk_fvar(6, tu32),
        a.mk_fvar(7, tu32),
        a.mk_fvar(8, ts),
    );
    let (u0, u1, u2, u3, u4, u8, u_op, u_lpc, u49000, u49152, u65524, u65536) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, 4),
        mk_u32(a, 8),
        mk_u32(a, op_code),
        mk_u32(a, loop_pc_f1),
        mk_u32(a, 49_000),
        mk_u32(a, 49_152),
        mk_u32(a, 65_524),
        mk_u32(a, 65_536),
    );
    let half_t = mk_u64(a, HALF_U64_LIM);
    let sl_t = mk_u64(a, slack);
    let sp0_4 = mk_u32_add(a, vsp0, u4);
    let sp0_8 = mk_u32_add(a, vsp0, u8);
    let hyps = [
        { let d = mk_vm_done(a, vs); a.mk_not(d) },
        { let f = mk_vm_func(a, vs); a.mk_eq_typed(tu32, f, u1) },
        { let p = mk_vm_pc(a, vs); a.mk_eq_typed(tu32, p, u_lpc) },
        { let ml = mk_vm_mem_len(a, vs); a.mk_eq_typed(tu32, ml, u65536) },
        { let l = mk_vm_local(a, vs, u0); a.mk_eq_typed(tu32, l, vip) },
        { let l = mk_vm_local(a, vs, u1); a.mk_eq_typed(tu32, l, vend) },
        { let l = mk_vm_local(a, vs, u2); a.mk_eq_typed(tu32, l, vx) },
        { let l = mk_vm_local(a, vs, u3); a.mk_eq_typed(tu32, l, sp0_8) },
        mk_u32_lt(a, vip, vend),
        mk_u32_le(a, vip, u49000),
        mk_u32_le(a, u49152, vsp0),
        mk_u32_le(a, vsp0, u65524),
        { let m = mk_vm_mem32(a, vs, vip); a.mk_eq_typed(tu32, m, u_op) },
        { let m = mk_vm_mem32(a, vs, vsp0); a.mk_eq_typed(tu32, m, va) },
        { let m = mk_vm_mem32(a, vs, sp0_4); a.mk_eq_typed(tu32, m, vb) },
        mk_u64_le(a, vrem, half_t),
        { let f = mk_vm_fuel(a, vs); let rs = mk_u64_add(a, vrem, sl_t); mk_u64_le(a, rs, f) },
    ];
    let hyp = mk_p_and_many(a, &hyps);

    let run_s = mk_vm_run(a, h_lit, vs);
    let run_s2 = mk_vm_run(a, h_lit, vs2);
    let ip8 = mk_u32_add(a, vip, u8);
    let res_v = mk_u32_op(a, alu, va, vb);
    let posts = [
        a.mk_eq_typed(ts, run_s, run_s2),
        { let d = mk_vm_done(a, vs2); a.mk_not(d) },
        { let f = mk_vm_func(a, vs2); a.mk_eq_typed(tu32, f, u1) },
        { let p = mk_vm_pc(a, vs2); a.mk_eq_typed(tu32, p, u_lpc) },
        { let ml = mk_vm_mem_len(a, vs2); a.mk_eq_typed(tu32, ml, u65536) },
        { let l = mk_vm_local(a, vs2, u0); a.mk_eq_typed(tu32, l, ip8) },
        { let l = mk_vm_local(a, vs2, u1); a.mk_eq_typed(tu32, l, vend) },
        { let l = mk_vm_local(a, vs2, u2); a.mk_eq_typed(tu32, l, vx) },
        { let l = mk_vm_local(a, vs2, u3); a.mk_eq_typed(tu32, l, sp0_4) },
        { let m = mk_vm_mem32(a, vs2, vsp0); a.mk_eq_typed(tu32, m, res_v) },
        mk_mem_preserved_below_app(a, vs2, vs, vsp0),
        { let f = mk_vm_fuel(a, vs2); mk_u64_le(a, vrem, f) },
    ];
    let ex_body = mk_p_and_many(a, &posts);
    let ex = a.mk_exists(8, ts, ex_body, 900);
    let mut t = a.mk_imp(hyp, ex);
    t = a.mk_forall(7, tu32, t);
    t = a.mk_forall(6, tu32, t);
    t = a.mk_forall(5, tu64, t);
    t = a.mk_forall(4, tu32, t);
    t = a.mk_forall(3, tu32, t);
    t = a.mk_forall(2, tu32, t);
    t = a.mk_forall(1, tu32, t);
    a.mk_forall(0, ts, t)
}

fn mk_eval_atom_exit_concl(a: &mut HolArena, k1_hash: Hash, loop_pc_f1: u32) -> TermId {
    let (ts, tu32, tu64) = (a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vs, vend, vx, vsp, vv, vrem) = (
        a.mk_fvar(0, ts),
        a.mk_fvar(1, tu32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, tu32),
        a.mk_fvar(5, tu64),
    );
    let (u0, u1, u2, u3, u_lpc, u49152, u65536) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, loop_pc_f1),
        mk_u32(a, 49_152),
        mk_u32(a, 65_536),
    );
    let half_t = mk_u64(a, HALF_U64_LIM);
    let sl_t = mk_u64(a, 20);
    let hyps = [
        { let d = mk_vm_done(a, vs); a.mk_not(d) },
        { let f = mk_vm_func(a, vs); a.mk_eq_typed(tu32, f, u1) },
        { let p = mk_vm_pc(a, vs); a.mk_eq_typed(tu32, p, u_lpc) },
        { let ml = mk_vm_mem_len(a, vs); a.mk_eq_typed(tu32, ml, u65536) },
        { let l = mk_vm_local(a, vs, u0); a.mk_eq_typed(tu32, l, vend) },
        { let l = mk_vm_local(a, vs, u1); a.mk_eq_typed(tu32, l, vend) },
        { let l = mk_vm_local(a, vs, u2); a.mk_eq_typed(tu32, l, vx) },
        { let l = mk_vm_local(a, vs, u3); a.mk_eq_typed(tu32, l, vsp) },
        { let m = mk_vm_mem32(a, vs, u49152); a.mk_eq_typed(tu32, m, vv) },
        mk_u64_le(a, vrem, half_t),
        { let f = mk_vm_fuel(a, vs); let rs = mk_u64_add(a, vrem, sl_t); mk_u64_le(a, rs, f) },
    ];
    let hyp = mk_p_and_many(a, &hyps);
    let run_s = mk_vm_run(a, h_lit, vs);
    let posts = [
        mk_vm_ret_ok(a, run_s),
        { let rv = mk_vm_ret_val(a, run_s); a.mk_eq_typed(tu32, rv, vv) },
        mk_mem_preserved_below_app(a, run_s, vs, u49152),
        { let f = mk_vm_fuel(a, run_s); mk_u64_le(a, vrem, f) },
    ];
    let post = mk_p_and_many(a, &posts);
    let mut t = a.mk_imp(hyp, post);
    t = a.mk_forall(5, tu64, t);
    t = a.mk_forall(4, tu32, t);
    t = a.mk_forall(3, tu32, t);
    t = a.mk_forall(2, tu32, t);
    t = a.mk_forall(1, tu32, t);
    a.mk_forall(0, ts, t)
}

fn mk_k1_eval_atoms_fwd_concl(a: &mut HolArena, k1_hash: Hash, loop_pc_f1: u32) -> TermId {
    let c0 = mk_eval_atom_push_concl(a, k1_hash, loop_pc_f1, 0, 30);
    let c1 = mk_eval_atom_push_concl(a, k1_hash, loop_pc_f1, 1, 35);
    let c2 = mk_eval_atom_bin_concl(a, k1_hash, loop_pc_f1, 2, BlockAluOp::I32Add, 55);
    let c3 = mk_eval_atom_bin_concl(a, k1_hash, loop_pc_f1, 4, BlockAluOp::I32Mul, 60);
    let c4 = mk_eval_atom_exit_concl(a, k1_hash, loop_pc_f1);
    mk_p_and_many(a, &[c0, c1, c2, c3, c4])
}

#[inline(never)]
fn admit_k1_eval_atoms_fwd(
    core: &mut Core,
    sem: &DetVmSemHashes,
    k1_hash: Hash,
    k1_mod: &DetModule,
    loop_pc_f1: u32,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (ts, tu32, tu64) = (a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let target = mk_k1_eval_atoms_fwd_concl(&mut a, k1_hash, loop_pc_f1);

    let mut tp = TheoryProof::new(&mut a);
    let mut ctx = SymCtx::new(&mut tp, *sem, k1_mod, k1_hash, 4)
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;

    let (u0, u1, u2, u3, u4, u8, u_lpc, u49000, u49152, u65524, u65532, u65536) = {
        let aa = tp.arena_mut();
        (
            mk_u32(aa, 0),
            mk_u32(aa, 1),
            mk_u32(aa, 2),
            mk_u32(aa, 3),
            mk_u32(aa, 4),
            mk_u32(aa, 8),
            mk_u32(aa, loop_pc_f1),
            mk_u32(aa, 49_000),
            mk_u32(aa, 49_152),
            mk_u32(aa, 65_524),
            mk_u32(aa, 65_532),
            mk_u32(aa, 65_536),
        )
    };
    let half_t = mk_u64(tp.arena_mut(), HALF_U64_LIM);

    let mk_init_f1 = |tp: &mut TheoryProof<'_>, vs: TermId, nd: Step, feq: Step, peq: Step, mleq: Step, l0: Step, l1: Step, l2: Step, l3: Step, fuel_ge: Step| -> FwdState {
        let mut locals = vec![l0, l1, l2, l3];
        for i in 4..7u32 {
            let idx = mk_u32(tp.arena_mut(), i);
            let lt = mk_vm_local(tp.arena_mut(), vs, idx);
            locals.push(tp.refl(lt));
        }
        let mut globals = Vec::with_capacity(4);
        for g in 0..4u32 {
            let gidx = mk_u32(tp.arena_mut(), g);
            let gt = mk_vm_global(tp.arena_mut(), vs, gidx);
            globals.push(tp.refl(gt));
        }
        let cd_t = mk_vm_call_depth(tp.arena_mut(), vs);
        let run_s = mk_vm_run(tp.arena_mut(), h_lit, vs);
        FwdState {
            s_var: vs,
            func_idx: 1,
            pc: loop_pc_f1,
            run_eq: tp.refl(run_s),
            not_done: nd,
            func_eq: feq,
            pc_eq: peq,
            mem_len_eq: mleq,
            cd_eq: tp.refl(cd_t),
            fuel_ge,
            locals,
            globals,
            mem_state: vs,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
        }
    };

    // ---- Helper for PUSH_X (op=0, slack=30) & PUSH_CONST (op=1, slack=35) ----
    let prove_push = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, op_code: u32, slack: u64| -> Step {
        let (vs, vip, vend, vx, vsp, vrem, vc, vs2) = {
            let aa = tp.arena_mut();
            (
                aa.mk_fvar(0, ts),
                aa.mk_fvar(1, tu32),
                aa.mk_fvar(2, tu32),
                aa.mk_fvar(3, tu32),
                aa.mk_fvar(4, tu32),
                aa.mk_fvar(5, tu64),
                aa.mk_fvar(6, tu32),
                aa.mk_fvar(7, ts),
            )
        };
        let u_op = mk_u32(tp.arena_mut(), op_code);
        let sl_t = mk_u64(tp.arena_mut(), slack);
        let ip4 = mk_u32_add(tp.arena_mut(), vip, u4);
        let ip8 = mk_u32_add(tp.arena_mut(), vip, u8);
        let sp4 = mk_u32_add(tp.arena_mut(), vsp, u4);
        let push_val = if op_code == 1 { vc } else { vx };
        let hyp_t = {
            let aa = tp.arena_mut();
            let mut hs = vec![
                { let d = mk_vm_done(aa, vs); aa.mk_not(d) },
                { let f = mk_vm_func(aa, vs); aa.mk_eq_typed(tu32, f, u1) },
                { let p = mk_vm_pc(aa, vs); aa.mk_eq_typed(tu32, p, u_lpc) },
                { let ml = mk_vm_mem_len(aa, vs); aa.mk_eq_typed(tu32, ml, u65536) },
                { let l = mk_vm_local(aa, vs, u0); aa.mk_eq_typed(tu32, l, vip) },
                { let l = mk_vm_local(aa, vs, u1); aa.mk_eq_typed(tu32, l, vend) },
                { let l = mk_vm_local(aa, vs, u2); aa.mk_eq_typed(tu32, l, vx) },
                { let l = mk_vm_local(aa, vs, u3); aa.mk_eq_typed(tu32, l, vsp) },
                mk_u32_lt(aa, vip, vend),
                mk_u32_le(aa, vip, u49000),
                mk_u32_le(aa, u49152, vsp),
                mk_u32_le(aa, vsp, u65532),
                { let m = mk_vm_mem32(aa, vs, vip); aa.mk_eq_typed(tu32, m, u_op) },
                mk_u64_le(aa, vrem, half_t),
                { let f = mk_vm_fuel(aa, vs); let rs = mk_u64_add(aa, vrem, sl_t); mk_u64_le(aa, rs, f) },
            ];
            if op_code == 1 {
                let m4 = mk_vm_mem32(aa, vs, ip4);
                hs.push(aa.mk_eq_typed(tu32, m4, vc));
            }
            mk_p_and_many(aa, &hs)
        };
        let ex_body_t = {
            let aa = tp.arena_mut();
            let run_s = mk_vm_run(aa, h_lit, vs);
            let run_s2 = mk_vm_run(aa, h_lit, vs2);
            let posts = [
                aa.mk_eq_typed(ts, run_s, run_s2),
                { let d = mk_vm_done(aa, vs2); aa.mk_not(d) },
                { let f = mk_vm_func(aa, vs2); aa.mk_eq_typed(tu32, f, u1) },
                { let p = mk_vm_pc(aa, vs2); aa.mk_eq_typed(tu32, p, u_lpc) },
                { let ml = mk_vm_mem_len(aa, vs2); aa.mk_eq_typed(tu32, ml, u65536) },
                { let l = mk_vm_local(aa, vs2, u0); aa.mk_eq_typed(tu32, l, ip8) },
                { let l = mk_vm_local(aa, vs2, u1); aa.mk_eq_typed(tu32, l, vend) },
                { let l = mk_vm_local(aa, vs2, u2); aa.mk_eq_typed(tu32, l, vx) },
                { let l = mk_vm_local(aa, vs2, u3); aa.mk_eq_typed(tu32, l, sp4) },
                { let m = mk_vm_mem32(aa, vs2, vsp); aa.mk_eq_typed(tu32, m, push_val) },
                mk_mem_preserved_below_app(aa, vs2, vs, vsp),
                { let f = mk_vm_fuel(aa, vs2); mk_u64_le(aa, vrem, f) },
            ];
            mk_p_and_many(aa, &posts)
        };
        let a_hyp = tp.assume(hyp_t);
        let n_h = if op_code == 1 { 16 } else { 15 };
        let hs = ctx.pl.p_and_split(tp, a_hyp, n_h);
        let (ip_lt_end, ip_le_49000, sp_le_65532, mem_ip_eq, rem_le_half, fuel_ge0) =
            (hs[8], hs[9], hs[11], hs[12], hs[13], hs[14]);
        let st0 = mk_init_f1(tp, vs, hs[0], hs[1], hs[2], hs[3], hs[4], hs[5], hs[6], hs[7], fuel_ge0);

        let le_49000_65532 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 49_000, 65_532);
        let ip_le_65532 = ctx.le_trans(tp, vip, u49000, u65532, ip_le_49000, le_49000_65532);
        let le_49000_65528 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 49_000, 65_528);
        let u65528 = mk_u32(tp.arena_mut(), 65_528);
        let ip_le_65528 = ctx.le_trans(tp, vip, u49000, u65528, ip_le_49000, le_49000_65528);
        let sp_q2 = le_q2_of_le_lit(ctx, tp, vsp, 65_532, sp_le_65532);
        let ge_is0 = ctx.ge_u_is0_of_lt(tp, vip, vend, ip_lt_end);

        // 1. Loop head branch `ip >= end` -> false (fallthrough)
        let c0 = ctx.lift_of(1, st0.pc).1.cost;
        let (cf0, rf0) = ctx.u64_spend_add_lit(tp, st0.s_var, vrem, rem_le_half, slack, c0, st0.fuel_ge);
        let ex_th = ctx.step_branch_known_fwd(tp, &st0, cf0, rf0, &[], false, ge_is0, |ctx, tp, mut st1| {
            // 2. Load `op = mem32[ip]`, test `op == 0`
            let c1 = ctx.lift_of(1, st1.pc).1.cost;
            let (cf1, rf1) = ctx.u64_spend_add_lit(tp, st1.s_var, vrem, rem_le_half, slack - c0, c1, st1.fuel_ge);
            let op_eq0_step = {
                let eq_head = {
                    let aa = tp.arena_mut();
                    let sc = aa.mk_const0(CONST_WASM_STEP);
                    let op = mk_u32(aa, u32::from(BlockAluOp::I32Eq.opcode_byte()));
                    aa.mk_app(sc, op)
                };
                let r0 = tp.refl(u0);
                let comb = tp.app2_eq(eq_head, mem_ip_eq, r0);
                let ev = ctx.alu_eval(tp, BlockAluOp::I32Eq, op_code, 0);
                tp.trans(comb, ev)
            };
            if op_code == 0 {
                let cond_ne0 = ne0_of_eq1(ctx, tp, {
                    let aa = tp.arena_mut();
                    let m = mk_vm_mem32(aa, vs, vip);
                    mk_u32_op(aa, BlockAluOp::I32Eq, m, u0)
                }, op_eq0_step);
                let _ = &mut st1;
                ctx.step_branch_known_fwd(tp, &st1, cf1, rf1, &[ip_le_65532], true, cond_ne0, |ctx, tp, st2| {
                    // 3. Store `x` at `sp`, `sp += 4`, jump to 108 -> jump to `loop_pc_f1`
                    let c2 = ctx.lift_of(1, st2.pc).1.cost;
                    let (cf2, rf2) = ctx.u64_spend_add_lit(tp, st2.s_var, vrem, rem_le_half, slack - c0 - c1, c2, st2.fuel_ge);
                    ctx.step_jump_fwd(tp, &st2, cf2, rf2, &[sp_le_65532], |ctx, tp, st3| {
                        let si = st3.last_store.expect("push_x store");
                        let sp_refl = ctx.le_refl(tp, vsp);
                        let pres_s3_s2 = mem_pres_from_fwd_store(ctx, tp, st3.s_var, st2.s_var, vsp, vsp, sp_refl, sp_q2, si);
                        let pres_s2_s0 = ctx.mem_pres_from_state(tp, &FwdStateToSym(&st2), vsp);
                        let pres_s3_s0 = ctx.mem_pres_trans_at(tp, st3.s_var, st2.s_var, vs, vsp, pres_s3_s2, pres_s2_s0);
                        let val_s3 = si.val_eq;
                        step_jump_chain_add_fwd(ctx, tp, st3, vrem, rem_le_half, slack - c0 - c1 - c2, loop_pc_f1, |ctx, tp, st_end, rem_sl| {
                            let m32_end = st_end.mem32_eq.expect("m32_end");
                            let val_end = tp.trans(ctx.pl.p_forall_elim(tp, m32_end, vsp), val_s3);
                            let pres_end_s3 = ctx.mem_pres_of_mem_eqs(tp, st_end.s_var, st_end.mem_state, vsp, st_end.mem8_eq.expect("m8"), m32_end);
                            let pres_end_s0 = ctx.mem_pres_trans_at(tp, st_end.s_var, st_end.mem_state, vs, vsp, pres_end_s3, pres_s3_s0);
                            let f_end = mk_vm_fuel(tp.arena_mut(), st_end.s_var);
                            let rem_ge = u64_drop_slack(ctx, tp, vrem, rem_le_half, rem_sl, f_end, st_end.fuel_ge);
                            let wit = ctx.pl.p_and_many(tp, &[
                                st_end.run_eq, st_end.not_done, st_end.func_eq, st_end.pc_eq,
                                st_end.mem_len_eq, st_end.locals[0], st_end.locals[1], st_end.locals[2],
                                st_end.locals[3], val_end, pres_end_s0, rem_ge,
                            ]);
                            ctx.pl.p_exists_intro(tp, 7, ts, ex_body_t, st_end.s_var, wit, 900)
                        })
                    })
                })
            } else {
                // op == 1: op == 0 is false -> check op == 1 (true) -> store mem32[ip+4] at sp
                let mem_ip4_eq = hs[15];
                ctx.step_branch_known_fwd(tp, &st1, cf1, rf1, &[ip_le_65532], false, op_eq0_step, |ctx, tp, mut st2| {
                    st2.locals[4] = tp.trans(st2.locals[4], mem_ip_eq);
                    let c2 = ctx.lift_of(1, st2.pc).1.cost;
                    let (cf2, rf2) = ctx.u64_spend_add_lit(tp, st2.s_var, vrem, rem_le_half, slack - c0 - c1, c2, st2.fuel_ge);
                    let neq10 = admit_bridge_ax(tp, WasmBridgeAxiomKind::U32LitNeq { a: 1, b: 0 });
                    ctx.step_branch_known_fwd(tp, &st2, cf2, rf2, &[], true, neq10, |ctx, tp, st3| {
                        // Store mem32[ip + 4] at sp; guards: [sp <= 65532, ip <= 65528] (check order in lift!)
                        let lift3 = ctx.lift_of(1, st3.pc).1;
                        let gs3: Vec<Step> = lift3.guards.iter().map(|g| {
                            if g.limit == 65_528 { ip_le_65528 } else { sp_le_65532 }
                        }).collect();
                        let c3 = lift3.cost;
                        let (cf3, rf3) = ctx.u64_spend_add_lit(tp, st3.s_var, vrem, rem_le_half, slack - c0 - c1 - c2, c3, st3.fuel_ge);
                        ctx.step_jump_fwd(tp, &st3, cf3, rf3, &gs3, |ctx, tp, st4| {
                            let si = st4.last_store.expect("push_const store");
                            let val_s4 = tp.trans(si.val_eq, mem_ip4_eq);
                            let sp_refl = ctx.le_refl(tp, vsp);
                            let pres_s4_s3 = mem_pres_from_fwd_store(ctx, tp, st4.s_var, st3.s_var, vsp, vsp, sp_refl, sp_q2, si);
                            let pres_s3_s0 = ctx.mem_pres_from_state(tp, &FwdStateToSym(&st3), vsp);
                            let pres_s4_s0 = ctx.mem_pres_trans_at(tp, st4.s_var, st3.s_var, vs, vsp, pres_s4_s3, pres_s3_s0);
                            step_jump_chain_add_fwd(ctx, tp, st4, vrem, rem_le_half, slack - c0 - c1 - c2 - c3, loop_pc_f1, |ctx, tp, st_end, rem_sl| {
                                let m32_end = st_end.mem32_eq.expect("m32_end");
                                let val_end = tp.trans(ctx.pl.p_forall_elim(tp, m32_end, vsp), val_s4);
                                let pres_end_s4 = ctx.mem_pres_of_mem_eqs(tp, st_end.s_var, st_end.mem_state, vsp, st_end.mem8_eq.expect("m8"), m32_end);
                                let pres_end_s0 = ctx.mem_pres_trans_at(tp, st_end.s_var, st_end.mem_state, vs, vsp, pres_end_s4, pres_s4_s0);
                                let f_end = mk_vm_fuel(tp.arena_mut(), st_end.s_var);
                                let rem_ge = u64_drop_slack(ctx, tp, vrem, rem_le_half, rem_sl, f_end, st_end.fuel_ge);
                                let wit = ctx.pl.p_and_many(tp, &[
                                    st_end.run_eq, st_end.not_done, st_end.func_eq, st_end.pc_eq,
                                    st_end.mem_len_eq, st_end.locals[0], st_end.locals[1], st_end.locals[2],
                                    st_end.locals[3], val_end, pres_end_s0, rem_ge,
                                ]);
                                ctx.pl.p_exists_intro(tp, 7, ts, ex_body_t, st_end.s_var, wit, 900)
                            })
                        })
                    })
                })
            }
        });
        let mut t = ctx.pl.p_imp_intro(tp, hyp_t, ex_th);
        if op_code == 1 {
            t = ctx.pl.p_forall_intro(tp, 6, tu32, t);
        }
        t = ctx.pl.p_forall_intro(tp, 5, tu64, t);
        t = ctx.pl.p_forall_intro(tp, 4, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 3, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 2, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 1, tu32, t);
        ctx.pl.p_forall_intro(tp, 0, ts, t)
    };

    // ---- Helper for ADD (op=2, slack=55) & MUL (op=4, slack=60) ----
    let prove_bin = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, op_code: u32, alu: BlockAluOp, slack: u64| -> Step {
        let (vs, vip, vend, vx, vsp0, vrem, va, vb, vs2) = {
            let aa = tp.arena_mut();
            (
                aa.mk_fvar(0, ts),
                aa.mk_fvar(1, tu32),
                aa.mk_fvar(2, tu32),
                aa.mk_fvar(3, tu32),
                aa.mk_fvar(4, tu32),
                aa.mk_fvar(5, tu64),
                aa.mk_fvar(6, tu32),
                aa.mk_fvar(7, tu32),
                aa.mk_fvar(8, ts),
            )
        };
        let u_op = mk_u32(tp.arena_mut(), op_code);
        let sl_t = mk_u64(tp.arena_mut(), slack);
        let sp0_4 = mk_u32_add(tp.arena_mut(), vsp0, u4);
        let sp0_8 = mk_u32_add(tp.arena_mut(), vsp0, u8);
        let ip8 = mk_u32_add(tp.arena_mut(), vip, u8);
        let res_v = mk_u32_op(tp.arena_mut(), alu, va, vb);
        let hyp_t = {
            let aa = tp.arena_mut();
            let hs = [
                { let d = mk_vm_done(aa, vs); aa.mk_not(d) },
                { let f = mk_vm_func(aa, vs); aa.mk_eq_typed(tu32, f, u1) },
                { let p = mk_vm_pc(aa, vs); aa.mk_eq_typed(tu32, p, u_lpc) },
                { let ml = mk_vm_mem_len(aa, vs); aa.mk_eq_typed(tu32, ml, u65536) },
                { let l = mk_vm_local(aa, vs, u0); aa.mk_eq_typed(tu32, l, vip) },
                { let l = mk_vm_local(aa, vs, u1); aa.mk_eq_typed(tu32, l, vend) },
                { let l = mk_vm_local(aa, vs, u2); aa.mk_eq_typed(tu32, l, vx) },
                { let l = mk_vm_local(aa, vs, u3); aa.mk_eq_typed(tu32, l, sp0_8) },
                mk_u32_lt(aa, vip, vend),
                mk_u32_le(aa, vip, u49000),
                mk_u32_le(aa, u49152, vsp0),
                mk_u32_le(aa, vsp0, u65524),
                { let m = mk_vm_mem32(aa, vs, vip); aa.mk_eq_typed(tu32, m, u_op) },
                { let m = mk_vm_mem32(aa, vs, vsp0); aa.mk_eq_typed(tu32, m, va) },
                { let m = mk_vm_mem32(aa, vs, sp0_4); aa.mk_eq_typed(tu32, m, vb) },
                mk_u64_le(aa, vrem, half_t),
                { let f = mk_vm_fuel(aa, vs); let rs = mk_u64_add(aa, vrem, sl_t); mk_u64_le(aa, rs, f) },
            ];
            mk_p_and_many(aa, &hs)
        };
        let ex_body_t = {
            let aa = tp.arena_mut();
            let run_s = mk_vm_run(aa, h_lit, vs);
            let run_s2 = mk_vm_run(aa, h_lit, vs2);
            let posts = [
                aa.mk_eq_typed(ts, run_s, run_s2),
                { let d = mk_vm_done(aa, vs2); aa.mk_not(d) },
                { let f = mk_vm_func(aa, vs2); aa.mk_eq_typed(tu32, f, u1) },
                { let p = mk_vm_pc(aa, vs2); aa.mk_eq_typed(tu32, p, u_lpc) },
                { let ml = mk_vm_mem_len(aa, vs2); aa.mk_eq_typed(tu32, ml, u65536) },
                { let l = mk_vm_local(aa, vs2, u0); aa.mk_eq_typed(tu32, l, ip8) },
                { let l = mk_vm_local(aa, vs2, u1); aa.mk_eq_typed(tu32, l, vend) },
                { let l = mk_vm_local(aa, vs2, u2); aa.mk_eq_typed(tu32, l, vx) },
                { let l = mk_vm_local(aa, vs2, u3); aa.mk_eq_typed(tu32, l, sp0_4) },
                { let m = mk_vm_mem32(aa, vs2, vsp0); aa.mk_eq_typed(tu32, m, res_v) },
                mk_mem_preserved_below_app(aa, vs2, vs, vsp0),
                { let f = mk_vm_fuel(aa, vs2); mk_u64_le(aa, vrem, f) },
            ];
            mk_p_and_many(aa, &posts)
        };
        let a_hyp = tp.assume(hyp_t);
        let hs = ctx.pl.p_and_split(tp, a_hyp, 17);
        let (ip_lt_end, ip_le_49000, sp0_le_65524, mem_ip_eq, mem_a_eq, mem_b_eq, rem_le_half, fuel_ge0) =
            (hs[8], hs[9], hs[11], hs[12], hs[13], hs[14], hs[15], hs[16]);
        let st0 = mk_init_f1(tp, vs, hs[0], hs[1], hs[2], hs[3], hs[4], hs[5], hs[6], hs[7], fuel_ge0);

        let le_49000_65532 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 49_000, 65_532);
        let ip_le_65532 = ctx.le_trans(tp, vip, u49000, u65532, ip_le_49000, le_49000_65532);
        let le_65524_65532 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 65_524, 65_532);
        let sp0_le_65532 = ctx.le_trans(tp, vsp0, u65524, u65532, sp0_le_65524, le_65524_65532);
        let sp0_q2 = le_q2_of_le_lit(ctx, tp, vsp0, 65_524, sp0_le_65524);
        let sp0_4_le_65528 = add_const_le_lit(ctx, tp, vsp0, 65_524, 4, sp0_le_65524);
        let le_65528_65532 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 65_528, 65_532);
        let u65528 = mk_u32(tp.arena_mut(), 65_528);
        let sp0_4_le_65532 = ctx.le_trans(tp, sp0_4, u65528, u65532, sp0_4_le_65528, le_65528_65532);

        // Algebraic identities: `(sp0 + 8) - 4 = sp0 + 4` and `(sp0 + 4) - 4 = sp0`!
        let sub_8_4_eq = {
            let eq44 = ctx.alu_eval(tp, BlockAluOp::I32Add, 4, 4); // 4 + 4 = 8
            let add_sp0_ctx = {
                let aa = tp.arena_mut();
                let v = aa.mk_fvar(30, tu32);
                mk_lam(aa, 30, tu32, mk_u32_add(aa, vsp0, v))
            };
            let e1 = tp.rewrite_ctx(add_sp0_ctx, tp.sym(eq44)); // sp0 + 8 = sp0 + (4 + 4)
            let assoc_s = tp.sym(ctx.add_assoc(tp, vsp0, u4, u4)); // sp0 + (4 + 4) = (sp0 + 4) + 4
            let e2 = tp.trans(e1, assoc_s); // sp0 + 8 = (sp0 + 4) + 4
            let sub4_ctx = {
                let aa = tp.arena_mut();
                let v = aa.mk_fvar(30, tu32);
                mk_lam(aa, 30, tu32, mk_u32_op(aa, BlockAluOp::I32Sub, v, u4))
            };
            let e3 = tp.rewrite_ctx(sub4_ctx, e2); // (sp0+8)-4 = ((sp0+4)+4)-4
            let cancel = ctx.add_sub_cancel(tp, sp0_4, u4);
            tp.trans(e3, cancel) // (sp0 + 8) - 4 = sp0 + 4
        };
        let sub_4_4_eq = ctx.add_sub_cancel(tp, vsp0, u4); // (sp0 + 4) - 4 = sp0

        let ge_is0 = ctx.ge_u_is0_of_lt(tp, vip, vend, ip_lt_end);
        let c0 = ctx.lift_of(1, st0.pc).1.cost;
        let (cf0, rf0) = ctx.u64_spend_add_lit(tp, st0.s_var, vrem, rem_le_half, slack, c0, st0.fuel_ge);
        let ex_th = ctx.step_branch_known_fwd(tp, &st0, cf0, rf0, &[], false, ge_is0, |ctx, tp, st1| {
            // Load op, test op == 0 (false)
            let c1 = ctx.lift_of(1, st1.pc).1.cost;
            let (cf1, rf1) = ctx.u64_spend_add_lit(tp, st1.s_var, vrem, rem_le_half, slack - c0, c1, st1.fuel_ge);
            let op_eq0_is0 = {
                let eq_head = {
                    let aa = tp.arena_mut();
                    let sc = aa.mk_const0(CONST_WASM_STEP);
                    let op = mk_u32(aa, u32::from(BlockAluOp::I32Eq.opcode_byte()));
                    aa.mk_app(sc, op)
                };
                let comb = tp.app2_eq(eq_head, mem_ip_eq, tp.refl(u0));
                let ev = ctx.alu_eval(tp, BlockAluOp::I32Eq, op_code, 0);
                tp.trans(comb, ev)
            };
            ctx.step_branch_known_fwd(tp, &st1, cf1, rf1, &[ip_le_65532], false, op_eq0_is0, |ctx, tp, mut st2| {
                st2.locals[4] = tp.trans(st2.locals[4], mem_ip_eq);
                // Test op == 1 (false)
                let c2 = ctx.lift_of(1, st2.pc).1.cost;
                let (cf2, rf2) = ctx.u64_spend_add_lit(tp, st2.s_var, vrem, rem_le_half, slack - c0 - c1, c2, st2.fuel_ge);
                let z0 = mk_u32(tp.arena_mut(), 0);
                let r_z0 = tp.refl(z0);
                ctx.step_branch_known_fwd(tp, &st2, cf2, rf2, &[], false, r_z0, |ctx, tp, mut st3| {
                    // Pop rhs at (sp0+8)-4 = sp0+4, lhs at ((sp0+8)-4)-4 = sp0; test op == 2!
                    // Note: lift guards at `[36..51]` are on `(sp0 + 8) - 4 <= 65532` and `((sp0 + 8) - 4) - 4 <= 65532`!
                    let g_sp4 = rw_u32_le_lhs(tp, u65532, sp0_4_le_65532, tp.sym(sub_8_4_eq));
                    let sub_sub_eq = {
                        let sub4_ctx = {
                            let aa = tp.arena_mut();
                            let v = aa.mk_fvar(30, tu32);
                            mk_lam(aa, 30, tu32, mk_u32_op(aa, BlockAluOp::I32Sub, v, u4))
                        };
                        tp.trans(tp.rewrite_ctx(sub4_ctx, sub_8_4_eq), sub_4_4_eq) // ((sp0+8)-4)-4 = sp0
                    };
                    let g_sp0 = rw_u32_le_lhs(tp, u65532, sp0_le_65532, tp.sym(sub_sub_eq));
                    let c3 = ctx.lift_of(1, st3.pc).1.cost;
                    let (cf3, rf3) = ctx.u64_spend_add_lit(tp, st3.s_var, vrem, rem_le_half, slack - c0 - c1 - c2, c3, st3.fuel_ge);

                    let finish_bin_store = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, mut st_b: FwdState, sl_cur: u64| -> Step {
                        // Rewrite st_b.locals[3] -> sp0+4, locals[5] -> va, locals[6] -> vb!
                        st_b.locals[3] = tp.trans(st_b.locals[3], sub_8_4_eq);
                        let m32_vs_ctx = {
                            let aa = tp.arena_mut();
                            let c = aa.mk_const0(CONST_VM_MEM32);
                            aa.mk_app(c, vs)
                        };
                        let rhs_eq = tp.trans(tp.app_eq(m32_vs_ctx, sub_8_4_eq), mem_b_eq);
                        let lhs_eq = tp.trans(tp.app_eq(m32_vs_ctx, sub_sub_eq), mem_a_eq);
                        st_b.locals[5] = tp.trans(st_b.locals[5], lhs_eq);
                        st_b.locals[6] = tp.trans(st_b.locals[6], rhs_eq);

                        // Store op(va, vb) at `(sp0 + 4) - 4 = sp0`!
                        let c_st = ctx.lift_of(1, st_b.pc).1.cost;
                        let (cf_st, rf_st) = ctx.u64_spend_add_lit(tp, st_b.s_var, vrem, rem_le_half, sl_cur, c_st, st_b.fuel_ge);
                        ctx.step_jump_fwd(tp, &st_b, cf_st, rf_st, &[sp0_le_65532], |ctx, tp, st_stored| {
                            let si = st_stored.last_store.expect("bin store");
                            let sp0_refl = ctx.le_refl(tp, vsp0);
                            let pres_st_b = mem_pres_from_fwd_store(ctx, tp, st_stored.s_var, st_b.s_var, vsp0, vsp0, sp0_refl, sp0_q2, si);
                            let pres_b_s0 = ctx.mem_pres_from_state(tp, &FwdStateToSym(&st_b), vsp0);
                            let pres_st_s0 = ctx.mem_pres_trans_at(tp, st_stored.s_var, st_b.s_var, vs, vsp0, pres_st_b, pres_b_s0);
                            let val_st = si.val_eq;
                            step_jump_chain_add_fwd(ctx, tp, st_stored, vrem, rem_le_half, sl_cur - c_st, loop_pc_f1, |ctx, tp, st_end, rem_sl| {
                                let m32_end = st_end.mem32_eq.expect("m32_end");
                                let val_end = tp.trans(ctx.pl.p_forall_elim(tp, m32_end, vsp0), val_st);
                                let pres_end_st = ctx.mem_pres_of_mem_eqs(tp, st_end.s_var, st_end.mem_state, vsp0, st_end.mem8_eq.expect("m8"), m32_end);
                                let pres_end_s0 = ctx.mem_pres_trans_at(tp, st_end.s_var, st_end.mem_state, vs, vsp0, pres_end_st, pres_st_s0);
                                let f_end = mk_vm_fuel(tp.arena_mut(), st_end.s_var);
                                let rem_ge = u64_drop_slack(ctx, tp, vrem, rem_le_half, rem_sl, f_end, st_end.fuel_ge);
                                let wit = ctx.pl.p_and_many(tp, &[
                                    st_end.run_eq, st_end.not_done, st_end.func_eq, st_end.pc_eq,
                                    st_end.mem_len_eq, st_end.locals[0], st_end.locals[1], st_end.locals[2],
                                    st_end.locals[3], val_end, pres_end_s0, rem_ge,
                                ]);
                                ctx.pl.p_exists_intro(tp, 8, ts, ex_body_t, st_end.s_var, wit, 900)
                            })
                        })
                    };

                    let _ = &mut st3;
                    if op_code == 2 {
                        let neq10 = admit_bridge_ax(tp, WasmBridgeAxiomKind::U32LitNeq { a: 1, b: 0 });
                        ctx.step_branch_known_fwd(tp, &st3, cf3, rf3, &[g_sp4, g_sp0], true, neq10, |ctx, tp, st4| {
                            finish_bin_store(ctx, tp, st4, slack - c0 - c1 - c2 - c3)
                        })
                    } else {
                        // op_code == 4 (MUL): op == 2 is false -> check op == 4 (true)!
                        let r_z0 = tp.refl(z0);
                        ctx.step_branch_known_fwd(tp, &st3, cf3, rf3, &[g_sp4, g_sp0], false, r_z0, |ctx, tp, st4| {
                            let c4 = ctx.lift_of(1, st4.pc).1.cost;
                            let (cf4, rf4) = ctx.u64_spend_add_lit(tp, st4.s_var, vrem, rem_le_half, slack - c0 - c1 - c2 - c3, c4, st4.fuel_ge);
                            let neq10 = admit_bridge_ax(tp, WasmBridgeAxiomKind::U32LitNeq { a: 1, b: 0 });
                            ctx.step_branch_known_fwd(tp, &st4, cf4, rf4, &[], true, neq10, |ctx, tp, st5| {
                                finish_bin_store(ctx, tp, st5, slack - c0 - c1 - c2 - c3 - c4)
                            })
                        })
                    }
                })
            })
        });
        let mut t = ctx.pl.p_imp_intro(tp, hyp_t, ex_th);
        t = ctx.pl.p_forall_intro(tp, 7, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 6, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 5, tu64, t);
        t = ctx.pl.p_forall_intro(tp, 4, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 3, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 2, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 1, tu32, t);
        ctx.pl.p_forall_intro(tp, 0, ts, t)
    };

    // ---- Atom 4: EXIT at ip == end (slack = 20) ----
    let th_exit = {
        let (vs, vend, vx, vsp, vv, vrem) = {
            let aa = tp.arena_mut();
            (
                aa.mk_fvar(0, ts),
                aa.mk_fvar(1, tu32),
                aa.mk_fvar(2, tu32),
                aa.mk_fvar(3, tu32),
                aa.mk_fvar(4, tu32),
                aa.mk_fvar(5, tu64),
            )
        };
        let sl_t = mk_u64(tp.arena_mut(), 20);
        let hyp_t = {
            let aa = tp.arena_mut();
            let hs = [
                { let d = mk_vm_done(aa, vs); aa.mk_not(d) },
                { let f = mk_vm_func(aa, vs); aa.mk_eq_typed(tu32, f, u1) },
                { let p = mk_vm_pc(aa, vs); aa.mk_eq_typed(tu32, p, u_lpc) },
                { let ml = mk_vm_mem_len(aa, vs); aa.mk_eq_typed(tu32, ml, u65536) },
                { let l = mk_vm_local(aa, vs, u0); aa.mk_eq_typed(tu32, l, vend) },
                { let l = mk_vm_local(aa, vs, u1); aa.mk_eq_typed(tu32, l, vend) },
                { let l = mk_vm_local(aa, vs, u2); aa.mk_eq_typed(tu32, l, vx) },
                { let l = mk_vm_local(aa, vs, u3); aa.mk_eq_typed(tu32, l, vsp) },
                { let m = mk_vm_mem32(aa, vs, u49152); aa.mk_eq_typed(tu32, m, vv) },
                mk_u64_le(aa, vrem, half_t),
                { let f = mk_vm_fuel(aa, vs); let rs = mk_u64_add(aa, vrem, sl_t); mk_u64_le(aa, rs, f) },
            ];
            mk_p_and_many(aa, &hs)
        };
        let a_hyp = tp.assume(hyp_t);
        let hs = ctx.pl.p_and_split(tp, a_hyp, 11);
        let (mem49_eq, rem_le_half, fuel_ge0) = (hs[8], hs[9], hs[10]);
        let st0 = mk_init_f1(tp, vs, hs[0], hs[1], hs[2], hs[3], hs[4], hs[5], hs[6], hs[7], fuel_ge0);
        let ge_ne0 = ctx.ge_u_ne0_of_le(tp, vend, vend, ctx.le_refl(tp, vend));
        let c0 = ctx.lift_of(1, st0.pc).1.cost;
        let (cf0, rf0) = ctx.u64_spend_add_lit(tp, st0.s_var, vrem, rem_le_half, 20, c0, st0.fuel_ge);
        let post_th = ctx.step_branch_known_fwd(tp, &st0, cf0, rf0, &[], true, ge_ne0, |ctx, tp, st1| {
            let le_49152_65532 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 49_152, 65_532);
            let c1 = ctx.lift_of(1, st1.pc).1.cost;
            let (cf1, rf1) = ctx.u64_spend_add_lit(tp, st1.s_var, vrem, rem_le_half, 20 - c0, c1, st1.fuel_ge);
            let ri = ctx.step_return_fwd(tp, &st1, cf1, rf1, &[le_49152_65532]);
            let val_eq = tp.trans(ri.val_eq_root, mem49_eq);
            let run_vs = mk_vm_run(tp.arena_mut(), h_lit, vs);
            let f_run = mk_vm_fuel(tp.arena_mut(), run_vs);
            let rem_ge = u64_drop_slack(ctx, tp, vrem, rem_le_half, 20 - c0 - c1, f_run, ri.fuel_ge_root);
            // Memory preserved below 49152 across run_s = run_vs!
            let m8_s = ri.mem8_eq.expect("m8_ret");
            let m32_s = ri.mem32_eq.expect("m32_ret");
            let pres_s = ctx.mem_pres_of_mem_eqs(tp, ri.run_s, vs, u49152, m8_s, m32_s);
            let pres_root = {
                let rctx = {
                    let aa = tp.arena_mut();
                    let v = aa.mk_fvar(30, ts);
                    let p = mk_mem_preserved_below_app(aa, v, vs, u49152);
                    mk_lam(aa, 30, ts, p)
                };
                let rw = tp.rewrite_ctx(rctx, tp.sym(ri.run_eq));
                tp.eq_mp(rw, pres_s)
            };
            ctx.pl.p_and_many(tp, &[ri.ret_ok_root, val_eq, pres_root, rem_ge])
        });
        let mut t = ctx.pl.p_imp_intro(tp, hyp_t, post_th);
        t = ctx.pl.p_forall_intro(tp, 5, tu64, t);
        t = ctx.pl.p_forall_intro(tp, 4, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 3, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 2, tu32, t);
        t = ctx.pl.p_forall_intro(tp, 1, tu32, t);
        ctx.pl.p_forall_intro(tp, 0, ts, t)
    };

    let th0 = prove_push(&mut ctx, &mut tp, 0, 30);
    let th1 = prove_push(&mut ctx, &mut tp, 1, 35);
    let th2 = prove_bin(&mut ctx, &mut tp, 2, BlockAluOp::I32Add, 55);
    let th3 = prove_bin(&mut ctx, &mut tp, 4, BlockAluOp::I32Mul, 60);
    let th_all = ctx.pl.p_and_many(&mut tp, &[th0, th1, th2, th3, th_exit]);
    debug_assert_eq!(th_all.concl, target);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

/// Tiny zero-cost view adapter converting `FwdState` memory fields into a `SymState` shell for `mem_pres_from_state`.
#[allow(non_snake_case)]
fn FwdStateToSym(st: &FwdState) -> crate::detvm_step::SymState {
    crate::detvm_step::SymState {
        s_var: st.s_var,
        func_idx: st.func_idx,
        pc: st.pc,
        run_eq: st.run_eq,
        ret_ok: st.not_done,
        ret_val_eq1: None,
        not_done: st.not_done,
        func_eq: st.func_eq,
        pc_eq: st.pc_eq,
        mem_len_eq: st.mem_len_eq,
        fuel_lt: None,
        locals: Vec::new(),
        globals: Vec::new(),
        mem_state: st.mem_state,
        mem8_eq: st.mem8_eq,
        mem32_eq: st.mem32_eq,
        last_store: st.last_store,
        last_guards: Vec::new(),
    }
}

// ============================================================================
// Part 2: `admit_k1_compile_leaves_fwd` — `U32Lit` & `BVar(0)` Forward `$compile`
// ============================================================================

fn mk_phi_agree_conjs(a: &mut HolArena, s: TermId, phi: TermId) -> (TermId, TermId) {
    let tu32 = a.ty_u32();
    let u40 = mk_u32(a, 40);
    let u4 = mk_u32(a, 4);
    let len_phi = mk_bytes_len(a, phi);
    let vi = a.mk_fvar(11, tu32);
    let a40i = mk_u32_add(a, u40, vi);
    let fa8 = {
        let lt = mk_u32_lt(a, vi, len_phi);
        let m8 = mk_vm_mem8(a, s, a40i);
        let b8 = mk_bytes_get8(a, phi, vi);
        let eq = a.mk_eq_typed(tu32, m8, b8);
        let imp = a.mk_imp(lt, eq);
        a.mk_forall(11, tu32, imp)
    };
    let fa32 = {
        let lt = mk_u32_lt(a, vi, len_phi);
        let i4 = mk_u32_add(a, vi, u4);
        let le4 = mk_u32_le(a, i4, len_phi);
        let g = a.mk_and(lt, le4);
        let m32 = mk_vm_mem32(a, s, a40i);
        let b32 = mk_bytes_get32(a, phi, vi);
        let eq = a.mk_eq_typed(tu32, m32, b32);
        let imp = a.mk_imp(g, eq);
        a.mk_forall(11, tu32, imp)
    };
    (fa8, fa32)
}

fn mk_comp_lit_fwd_concl(a: &mut HolArena, k1_hash: Hash) -> TermId {
    let (tb, ts, tu32, tu64) = (a.ty_bytes(), a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vphi, vs, vpos, vg2, vg3, vrem) = (
        a.mk_fvar(0, tb),
        a.mk_fvar(1, ts),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, tu32),
        a.mk_fvar(5, tu64),
    );
    let (u0, u1, u2, u3, u4, u5, u7, u8, u40, u200, u24536, u24576, u49000, u65536) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, 4),
        mk_u32(a, 5),
        mk_u32(a, 7),
        mk_u32(a, 8),
        mk_u32(a, 40),
        mk_u32(a, 200),
        mk_u32(a, 24_536),
        mk_u32(a, 24_576),
        mk_u32(a, 49_000),
        mk_u32(a, 65_536),
    );
    let len_phi = mk_bytes_len(a, vphi);
    let end_t = mk_u32_add(a, u40, len_phi);
    let p40 = mk_u32_add(a, u40, vpos);
    let pos1 = mk_u32_add(a, vpos, u1);
    let pos5 = mk_u32_add(a, vpos, u5);
    let (fa8, fa32) = mk_phi_agree_conjs(a, vs, vphi);
    let half_t = mk_u64(a, HALF_U64_LIM);
    let sl_t = mk_u64(a, 50);
    let hyps = [
        { let d = mk_vm_done(a, vs); a.mk_not(d) },
        { let f = mk_vm_func(a, vs); a.mk_eq_typed(tu32, f, u0) },
        { let p = mk_vm_pc(a, vs); a.mk_eq_typed(tu32, p, u0) },
        { let ml = mk_vm_mem_len(a, vs); a.mk_eq_typed(tu32, ml, u65536) },
        { let g = mk_vm_global(a, vs, u0); a.mk_eq_typed(tu32, g, p40) },
        { let g = mk_vm_global(a, vs, u1); a.mk_eq_typed(tu32, g, end_t) },
        { let g = mk_vm_global(a, vs, u2); a.mk_eq_typed(tu32, g, vg2) },
        { let g = mk_vm_global(a, vs, u3); a.mk_eq_typed(tu32, g, vg3) },
        mk_u32_le(a, len_phi, u24536),
        mk_u32_le(a, vpos, u24536),
        mk_u32_le(a, pos5, len_phi),
        { let b = mk_bytes_get8(a, vphi, vpos); a.mk_eq_typed(tu32, b, u7) },
        mk_u32_le(a, u24576, vg2),
        mk_u32_lt(a, vg2, u49000),
        mk_u32_le(a, vg3, u200),
        fa8,
        fa32,
        mk_u64_le(a, vrem, half_t),
        { let f = mk_vm_fuel(a, vs); let rs = mk_u64_add(a, vrem, sl_t); mk_u64_le(a, rs, f) },
    ];
    let hyp = mk_p_and_many(a, &hyps);
    let r = mk_vm_run(a, h_lit, vs);
    let p5_40 = mk_u32_add(a, u40, pos5);
    let g2_4 = mk_u32_add(a, vg2, u4);
    let g2_8 = mk_u32_add(a, vg2, u8);
    let c_val = mk_bytes_get32(a, vphi, pos1);
    let posts = [
        mk_vm_ret_ok(a, r),
        { let rv = mk_vm_ret_val(a, r); a.mk_eq_typed(tu32, rv, u1) },
        { let g = mk_vm_global(a, r, u0); a.mk_eq_typed(tu32, g, p5_40) },
        { let g = mk_vm_global(a, r, u1); a.mk_eq_typed(tu32, g, end_t) },
        { let g = mk_vm_global(a, r, u2); a.mk_eq_typed(tu32, g, g2_8) },
        { let g = mk_vm_global(a, r, u3); a.mk_eq_typed(tu32, g, vg3) },
        { let m = mk_vm_mem32(a, r, vg2); a.mk_eq_typed(tu32, m, u1) },
        { let m = mk_vm_mem32(a, r, g2_4); a.mk_eq_typed(tu32, m, c_val) },
        mk_mem_preserved_below_app(a, r, vs, vg2),
        { let f = mk_vm_fuel(a, r); mk_u64_le(a, vrem, f) },
    ];
    let post = mk_p_and_many(a, &posts);
    let mut t = a.mk_imp(hyp, post);
    t = a.mk_forall(5, tu64, t);
    t = a.mk_forall(4, tu32, t);
    t = a.mk_forall(3, tu32, t);
    t = a.mk_forall(2, tu32, t);
    t = a.mk_forall(1, ts, t);
    a.mk_forall(0, tb, t)
}

fn mk_comp_var_fwd_concl(a: &mut HolArena, k1_hash: Hash) -> TermId {
    let (tb, ts, tu32, tu64) = (a.ty_bytes(), a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let (vphi, vs, vpos, vg2, vg3, vrem) = (
        a.mk_fvar(0, tb),
        a.mk_fvar(1, ts),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, tu32),
        a.mk_fvar(5, tu64),
    );
    let (u0, u1, u2, u3, u5, u6, u8, u10, u14, u40, u200, u24536, u24576, u49000, u65536) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, 5),
        mk_u32(a, 6),
        mk_u32(a, 8),
        mk_u32(a, 10),
        mk_u32(a, 14),
        mk_u32(a, 40),
        mk_u32(a, 200),
        mk_u32(a, 24_536),
        mk_u32(a, 24_576),
        mk_u32(a, 49_000),
        mk_u32(a, 65_536),
    );
    let len_phi = mk_bytes_len(a, vphi);
    let end_t = mk_u32_add(a, u40, len_phi);
    let p40 = mk_u32_add(a, u40, vpos);
    let pos1 = mk_u32_add(a, vpos, u1);
    let pos5 = mk_u32_add(a, vpos, u5);
    let pos6 = mk_u32_add(a, vpos, u6);
    let pos10 = mk_u32_add(a, vpos, u10);
    let pos14 = mk_u32_add(a, vpos, u14);
    let (fa8, fa32) = mk_phi_agree_conjs(a, vs, vphi);
    let half_t = mk_u64(a, HALF_U64_LIM);
    let sl_t = mk_u64(a, 65);
    let hyps = [
        { let d = mk_vm_done(a, vs); a.mk_not(d) },
        { let f = mk_vm_func(a, vs); a.mk_eq_typed(tu32, f, u0) },
        { let p = mk_vm_pc(a, vs); a.mk_eq_typed(tu32, p, u0) },
        { let ml = mk_vm_mem_len(a, vs); a.mk_eq_typed(tu32, ml, u65536) },
        { let g = mk_vm_global(a, vs, u0); a.mk_eq_typed(tu32, g, p40) },
        { let g = mk_vm_global(a, vs, u1); a.mk_eq_typed(tu32, g, end_t) },
        { let g = mk_vm_global(a, vs, u2); a.mk_eq_typed(tu32, g, vg2) },
        { let g = mk_vm_global(a, vs, u3); a.mk_eq_typed(tu32, g, vg3) },
        mk_u32_le(a, len_phi, u24536),
        mk_u32_le(a, vpos, u24536),
        mk_u32_le(a, pos14, len_phi),
        { let b = mk_bytes_get8(a, vphi, vpos); a.mk_eq_typed(tu32, b, u0) },
        { let b = mk_bytes_get32(a, vphi, pos1); a.mk_eq_typed(tu32, b, u0) },
        { let b = mk_bytes_get8(a, vphi, pos5); a.mk_eq_typed(tu32, b, u1) },
        { let b = mk_bytes_get32(a, vphi, pos6); a.mk_eq_typed(tu32, b, u6) },
        { let b = mk_bytes_get32(a, vphi, pos10); a.mk_eq_typed(tu32, b, u0) },
        mk_u32_le(a, u24576, vg2),
        mk_u32_lt(a, vg2, u49000),
        mk_u32_le(a, vg3, u200),
        fa8,
        fa32,
        mk_u64_le(a, vrem, half_t),
        { let f = mk_vm_fuel(a, vs); let rs = mk_u64_add(a, vrem, sl_t); mk_u64_le(a, rs, f) },
    ];
    let hyp = mk_p_and_many(a, &hyps);
    let r = mk_vm_run(a, h_lit, vs);
    let p14_40 = mk_u32_add(a, u40, pos14);
    let g2_8 = mk_u32_add(a, vg2, u8);
    let posts = [
        mk_vm_ret_ok(a, r),
        { let rv = mk_vm_ret_val(a, r); a.mk_eq_typed(tu32, rv, u1) },
        { let g = mk_vm_global(a, r, u0); a.mk_eq_typed(tu32, g, p14_40) },
        { let g = mk_vm_global(a, r, u1); a.mk_eq_typed(tu32, g, end_t) },
        { let g = mk_vm_global(a, r, u2); a.mk_eq_typed(tu32, g, g2_8) },
        { let g = mk_vm_global(a, r, u3); a.mk_eq_typed(tu32, g, vg3) },
        { let m = mk_vm_mem32(a, r, vg2); a.mk_eq_typed(tu32, m, u0) },
        mk_mem_preserved_below_app(a, r, vs, vg2),
        { let f = mk_vm_fuel(a, r); mk_u64_le(a, vrem, f) },
    ];
    let post = mk_p_and_many(a, &posts);
    let mut t = a.mk_imp(hyp, post);
    t = a.mk_forall(5, tu64, t);
    t = a.mk_forall(4, tu32, t);
    t = a.mk_forall(3, tu32, t);
    t = a.mk_forall(2, tu32, t);
    t = a.mk_forall(1, ts, t);
    a.mk_forall(0, tb, t)
}

/// Proves `(40 + pos) + d = 40 + (pos + d)` and `(40 + pos) + d <= 40 + len_phi` (when `pos + d <= len_phi`, `len_phi <= 24536`, `pos <= 24536`).
fn prove_p40_add_facts(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    pos_t: TermId,
    len_phi: TermId,
    d: u32,
    pos_le_24536: Step,
    pos_d_le_len: Step,
    len_le_24536: Step,
) -> (Step, Step, Step, Step) {
    let u40 = mk_u32(tp.arena_mut(), 40);
    let ud = mk_u32(tp.arena_mut(), d);
    let u24576 = mk_u32(tp.arena_mut(), 24_576);
    let p40 = mk_u32_add(tp.arena_mut(), u40, pos_t);
    let pos_d = mk_u32_add(tp.arena_mut(), pos_t, ud);
    let p40_d = mk_u32_add(tp.arena_mut(), p40, ud);
    let a40_pd = mk_u32_add(tp.arena_mut(), u40, pos_d);
    let end_t = mk_u32_add(tp.arena_mut(), u40, len_phi);

    // (40 + pos) + d = 40 + (pos + d)
    let eq_assoc = ctx.add_assoc(tp, u40, pos_t, ud);
    // 40 + (pos + d) <= 40 + len_phi
    let le_40_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 40, 0x3FFF_FFFF);
    let len_q2 = le_q2_of_le_lit(ctx, tp, len_phi, 24_536, len_le_24536);
    let r18 = ctx.pl.p_forall_elim_many(tp, ctx.rs[17], &[pos_d, len_phi, u40]);
    let pd40_le = ctx.pl.p_imp_elim(tp, r18, ctx.pl.p_and_many(tp, &[pos_d_le_len, len_q2, le_40_q2]));
    let c1 = ctx.add_comm(tp, pos_d, u40);
    let c2 = ctx.add_comm(tp, len_phi, u40);
    let len40 = mk_u32_add(tp.arena_mut(), len_phi, u40);
    let s1 = rw_u32_le_lhs(tp, len40, pd40_le, c1);
    let a40_pd_le_end = rw_u32_le_rhs(tp, a40_pd, s1, c2);
    let p40_d_le_end = rw_u32_le_lhs(tp, end_t, a40_pd_le_end, tp.sym(eq_assoc));
    // 40 + pos <= 24576
    let p40_le_24576 = {
        let s = add_const_le_lit(ctx, tp, pos_t, 24_536, 40, pos_le_24536);
        let cm = ctx.add_comm(tp, pos_t, u40);
        rw_u32_le_lhs(tp, u24576, s, cm)
    };
    // 40 + pos < 40 + len_phi (when d > 0)
    let pos_q2 = le_q2_of_le_lit(ctx, tp, pos_t, 24_536, pos_le_24536);
    let pos_lt_pd = lt_add_pos(ctx, tp, pos_t, d, pos_q2);
    let pos_lt_len = ctx.lt_le_trans(tp, pos_t, pos_d, len_phi, pos_lt_pd, pos_d_le_len);
    let p40_lt_end = {
        let r19 = ctx.pl.p_forall_elim_many(tp, ctx.rs[18], &[pos_t, len_phi, u40]);
        let lt1 = ctx.pl.p_imp_elim(tp, r19, ctx.pl.p_and_many(tp, &[pos_lt_len, len_q2, le_40_q2]));
        let c1 = ctx.add_comm(tp, pos_t, u40);
        let c2 = ctx.add_comm(tp, len_phi, u40);
        let t1 = rw_u32_lt_lhs(tp, len40, lt1, c1);
        rw_u32_lt_rhs(tp, p40, t1, c2)
    };
    let _ = p40_d;
    (eq_assoc, p40_d_le_end, p40_le_24576, p40_lt_end)
}

/// Helper: derives `MEM8 s ((40 + pos) + d) = GET8 phi (pos + d)` (for `d < total_d`, `pos + total_d <= len_phi`).
#[allow(clippy::too_many_arguments)]
fn prove_p40_mem8(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    s: TermId,
    pos_t: TermId,
    len_phi: TermId,
    d: u32,
    total_d: u32,
    pos_le_24536: Step,
    pos_td_le_len: Step,
    fa8: Step,
) -> Step {
    let u40 = mk_u32(tp.arena_mut(), 40);
    let pos_q2 = le_q2_of_le_lit(ctx, tp, pos_t, 24_536, pos_le_24536);
    let pos_td = mk_u32_add(tp.arena_mut(), pos_t, mk_u32(tp.arena_mut(), total_d));
    let m8_head = {
        let aa = tp.arena_mut();
        let c = aa.mk_const0(CONST_VM_MEM8);
        aa.mk_app(c, s)
    };
    if d == 0 {
        let pos_lt_td = lt_add_pos(ctx, tp, pos_t, total_d, pos_q2);
        let pos_lt_len = ctx.lt_le_trans(tp, pos_t, pos_td, len_phi, pos_lt_td, pos_td_le_len);
        let inst = ctx.pl.p_forall_elim(tp, fa8, pos_t);
        ctx.pl.p_imp_elim(tp, inst, pos_lt_len)
    } else {
        let ud = mk_u32(tp.arena_mut(), d);
        let utd = mk_u32(tp.arena_mut(), total_d);
        let le_td_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, total_d, 0x3FFF_FFFF);
        let d_lt_td = ctx.alu_eval(tp, BlockAluOp::I32LtU, d, total_d);
        let r34 = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[pos_t, utd, ud]);
        let pd_lt_td = ctx.pl.p_and_l(tp, ctx.pl.p_imp_elim(tp, r34, ctx.pl.p_and_many(tp, &[pos_q2, le_td_q2, d_lt_td])));
        let pd = mk_u32_add(tp.arena_mut(), pos_t, ud);
        let pd_lt_len = ctx.lt_le_trans(tp, pd, pos_td, len_phi, pd_lt_td, pos_td_le_len);
        let inst = ctx.pl.p_forall_elim(tp, fa8, pd);
        let eq_40_pd = ctx.pl.p_imp_elim(tp, inst, pd_lt_len);
        let assoc = ctx.add_assoc(tp, u40, pos_t, ud); // (40 + pos) + d = 40 + (pos + d)
        tp.trans(tp.app_eq(m8_head, assoc), eq_40_pd)
    }
}

/// Helper: derives `MEM32 s ((40 + pos) + d) = GET32 phi (pos + d)` (for `d + 4 <= total_d`, `pos + total_d <= len_phi`).
#[allow(clippy::too_many_arguments)]
fn prove_p40_mem32(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    s: TermId,
    pos_t: TermId,
    len_phi: TermId,
    d: u32,
    total_d: u32,
    pos_le_24536: Step,
    pos_td_le_len: Step,
    fa32: Step,
) -> Step {
    assert!(d + 4 <= total_d);
    let u40 = mk_u32(tp.arena_mut(), 40);
    let u4 = mk_u32(tp.arena_mut(), 4);
    let ud = mk_u32(tp.arena_mut(), d);
    let utd = mk_u32(tp.arena_mut(), total_d);
    let pos_q2 = le_q2_of_le_lit(ctx, tp, pos_t, 24_536, pos_le_24536);
    let le_td_q2 = ctx.alu_eval(tp, BlockAluOp::I32LeU, total_d, 0x3FFF_FFFF);
    let d_lt_td = ctx.alu_eval(tp, BlockAluOp::I32LtU, d, total_d);
    let r34 = ctx.pl.p_forall_elim_many(tp, ctx.rs[33], &[pos_t, utd, ud]);
    let pd_lt_td = ctx.pl.p_and_l(tp, ctx.pl.p_imp_elim(tp, r34, ctx.pl.p_and_many(tp, &[pos_q2, le_td_q2, d_lt_td])));
    let pd = mk_u32_add(tp.arena_mut(), pos_t, ud);
    let pos_td = mk_u32_add(tp.arena_mut(), pos_t, utd);
    let pd_lt_len = ctx.lt_le_trans(tp, pd, pos_td, len_phi, pd_lt_td, pos_td_le_len);
    // (pos + d) + 4 = pos + (d + 4) <= pos + total_d <= len_phi
    let assoc4 = ctx.add_assoc(tp, pos_t, ud, u4);
    let ev_d4 = ctx.alu_eval(tp, BlockAluOp::I32Add, d, 4);
    let add_p_ctx = {
        let aa = tp.arena_mut();
        let tu32 = aa.ty_u32();
        let v = aa.mk_fvar(30, tu32);
        mk_lam(aa, 30, tu32, mk_u32_add(aa, pos_t, v))
    };
    let eq_pd4 = tp.trans(assoc4, tp.rewrite_ctx(add_p_ctx, ev_d4)); // (pos+d)+4 = pos+(d+4)
    let le_d4_td = ctx.alu_eval(tp, BlockAluOp::I32LeU, d + 4, total_d);
    let ud4 = mk_u32(tp.arena_mut(), d + 4);
    let r18 = ctx.pl.p_forall_elim_many(tp, ctx.rs[17], &[ud4, utd, pos_t]);
    let s0 = ctx.pl.p_imp_elim(tp, r18, ctx.pl.p_and_many(tp, &[le_d4_td, le_td_q2, pos_q2]));
    let s1 = rw_u32_le_lhs(tp, mk_u32_add(tp.arena_mut(), utd, pos_t), s0, ctx.add_comm(tp, ud4, pos_t));
    let p_d4_le_ptd = rw_u32_le_rhs(tp, mk_u32_add(tp.arena_mut(), pos_t, ud4), s1, ctx.add_comm(tp, utd, pos_t));
    let pd4_le_ptd = rw_u32_le_lhs(tp, pos_td, p_d4_le_ptd, tp.sym(eq_pd4));
    let pd4_le_len = ctx.le_trans(tp, mk_u32_add(tp.arena_mut(), pd, u4), pos_td, len_phi, pd4_le_ptd, pos_td_le_len);

    let inst = ctx.pl.p_forall_elim(tp, fa32, pd);
    let eq_40_pd = ctx.pl.p_imp_elim(tp, inst, ctx.pl.p_and_intro(tp, pd_lt_len, pd4_le_len));
    let m32_head = {
        let aa = tp.arena_mut();
        let c = aa.mk_const0(CONST_VM_MEM32);
        aa.mk_app(c, s)
    };
    let assoc = ctx.add_assoc(tp, u40, pos_t, ud);
    tp.trans(tp.app_eq(m32_head, assoc), eq_40_pd)
}

#[inline(never)]
fn admit_k1_compile_leaves_fwd(
    core: &mut Core,
    sem: &DetVmSemHashes,
    k1_hash: Hash,
    k1_mod: &DetModule,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (tb, ts, tu32, tu64) = (a.ty_bytes(), a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let h_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let lit_c = mk_comp_lit_fwd_concl(&mut a, k1_hash);
    let var_c = mk_comp_var_fwd_concl(&mut a, k1_hash);
    let target = a.mk_and(lit_c, var_c);

    let mut tp = TheoryProof::new(&mut a);
    let mut ctx = SymCtx::new(&mut tp, *sem, k1_mod, k1_hash, 4)
        .map_err(|m| CoreError::Hol(HolError::InvalidHolb(m)))?;

    let (u0, u1, u2, u3, u4, u5, u6, u7, u8, u10, u14, u40, u200, u24536, u24576, u49000, u65528, u65532, u65535, u65536) = {
        let aa = tp.arena_mut();
        (
            mk_u32(aa, 0),
            mk_u32(aa, 1),
            mk_u32(aa, 2),
            mk_u32(aa, 3),
            mk_u32(aa, 4),
            mk_u32(aa, 5),
            mk_u32(aa, 6),
            mk_u32(aa, 7),
            mk_u32(aa, 8),
            mk_u32(aa, 10),
            mk_u32(aa, 14),
            mk_u32(aa, 40),
            mk_u32(aa, 200),
            mk_u32(aa, 24_536),
            mk_u32(aa, 24_576),
            mk_u32(aa, 49_000),
            mk_u32(aa, 65_528),
            mk_u32(aa, 65_532),
            mk_u32(aa, 65_535),
            mk_u32(aa, 65_536),
        )
    };
    let half_t = mk_u64(tp.arena_mut(), HALF_U64_LIM);

    let mk_init_f0 = |tp: &mut TheoryProof<'_>, vs: TermId, nd: Step, feq: Step, peq: Step, mleq: Step, g0: Step, g1: Step, g2: Step, g3: Step, fuel_ge: Step| -> FwdState {
        let mut locals = Vec::with_capacity(6);
        for i in 0..6u32 {
            let idx = mk_u32(tp.arena_mut(), i);
            let lt = mk_vm_local(tp.arena_mut(), vs, idx);
            locals.push(tp.refl(lt));
        }
        let cd_t = mk_vm_call_depth(tp.arena_mut(), vs);
        let run_s = mk_vm_run(tp.arena_mut(), h_lit, vs);
        FwdState {
            s_var: vs,
            func_idx: 0,
            pc: 0,
            run_eq: tp.refl(run_s),
            not_done: nd,
            func_eq: feq,
            pc_eq: peq,
            mem_len_eq: mleq,
            cd_eq: tp.refl(cd_t),
            fuel_ge,
            locals,
            globals: vec![g0, g1, g2, g3],
            mem_state: vs,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
        }
    };

    // ---- 1. CompLit (`U32Lit(c)`, slack = 50) ----
    let th_lit = {
        let (vphi, vs, vpos, vg2, vg3, vrem) = {
            let aa = tp.arena_mut();
            (
                aa.mk_fvar(0, tb),
                aa.mk_fvar(1, ts),
                aa.mk_fvar(2, tu32),
                aa.mk_fvar(3, tu32),
                aa.mk_fvar(4, tu32),
                aa.mk_fvar(5, tu64),
            )
        };
        let len_phi = mk_bytes_len(tp.arena_mut(), vphi);
        let end_t = mk_u32_add(tp.arena_mut(), u40, len_phi);
        let p40 = mk_u32_add(tp.arena_mut(), u40, vpos);
        let pos5 = mk_u32_add(tp.arena_mut(), vpos, u5);
        let sl_t = mk_u64(tp.arena_mut(), 50);
        let (fa8_t, fa32_t) = mk_phi_agree_conjs(tp.arena_mut(), vs, vphi);
        let hyp_t = {
            let aa = tp.arena_mut();
            mk_p_and_many(aa, &[
                { let d = mk_vm_done(aa, vs); aa.mk_not(d) },
                { let f = mk_vm_func(aa, vs); aa.mk_eq_typed(tu32, f, u0) },
                { let p = mk_vm_pc(aa, vs); aa.mk_eq_typed(tu32, p, u0) },
                { let ml = mk_vm_mem_len(aa, vs); aa.mk_eq_typed(tu32, ml, u65536) },
                { let g = mk_vm_global(aa, vs, u0); aa.mk_eq_typed(tu32, g, p40) },
                { let g = mk_vm_global(aa, vs, u1); aa.mk_eq_typed(tu32, g, end_t) },
                { let g = mk_vm_global(aa, vs, u2); aa.mk_eq_typed(tu32, g, vg2) },
                { let g = mk_vm_global(aa, vs, u3); aa.mk_eq_typed(tu32, g, vg3) },
                mk_u32_le(aa, len_phi, u24536),
                mk_u32_le(aa, vpos, u24536),
                mk_u32_le(aa, pos5, len_phi),
                { let b = mk_bytes_get8(aa, vphi, vpos); aa.mk_eq_typed(tu32, b, u7) },
                mk_u32_le(aa, u24576, vg2),
                mk_u32_lt(aa, vg2, u49000),
                mk_u32_le(aa, vg3, u200),
                fa8_t,
                fa32_t,
                mk_u64_le(aa, vrem, half_t),
                { let f = mk_vm_fuel(aa, vs); let rs = mk_u64_add(aa, vrem, sl_t); mk_u64_le(aa, rs, f) },
            ])
        };
        let a_hyp = tp.assume(hyp_t);
        let hs = ctx.pl.p_and_split(&mut tp, a_hyp, 19);
        let (len_le, pos_le, pos5_le, b0_eq7, g2_lt_49, g3_le_200, fa8, fa32, rem_le_half, fuel_ge0) =
            (hs[8], hs[9], hs[10], hs[11], hs[13], hs[14], hs[15], hs[16], hs[17], hs[18]);
        let st0 = mk_init_f0(&mut tp, vs, hs[0], hs[1], hs[2], hs[3], hs[4], hs[5], hs[6], hs[7], fuel_ge0);

        let (eq_assoc5, p40_5_le_end, p40_le_24576, p40_lt_end) =
            prove_p40_add_facts(&ctx, &mut tp, vpos, len_phi, 5, pos_le, pos5_le, len_le);
        let p40_le_65535 = ctx.le_trans(&mut tp, p40, u24576, u65535, p40_le_24576, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 24_576, 65_535));
        let p40_le_65531 = {
            let u65531 = mk_u32(tp.arena_mut(), 65_531);
            ctx.le_trans(&mut tp, p40, u24576, u65531, p40_le_24576, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 24_576, 65_531))
        };
        let g2_le_49 = ctx.lt_imp_le(&mut tp, vg2, u49000, g2_lt_49);
        let g2_le_65532 = ctx.le_trans(&mut tp, vg2, u49000, u65532, g2_le_49, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 49_000, 65_532));
        let g2_le_65528 = ctx.le_trans(&mut tp, vg2, u49000, u65528, g2_le_49, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 49_000, 65_528));
        let g2_q2 = le_q2_of_le_lit(&ctx, &mut tp, vg2, 49_000, g2_le_49);
        let g2_4 = mk_u32_add(tp.arena_mut(), vg2, u4);
        let g2_4_le_49004 = add_const_le_lit(&ctx, &mut tp, vg2, 49_000, 4, g2_le_49);
        let g2_4_q2 = le_q2_of_le_lit(&ctx, &mut tp, g2_4, 49_004, g2_4_le_49004);
        let g2_le_g2_4 = ctx.le_add_right(&mut tp, vg2, u4, g2_q2, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 4, 0x3FFF_FFFF));

        let m8_0 = prove_p40_mem8(&ctx, &mut tp, vs, vpos, len_phi, 0, 5, pos_le, pos5_le, fa8);
        let m8_0_eq7 = tp.trans(m8_0, b0_eq7);
        let m32_1 = prove_p40_mem32(&ctx, &mut tp, vs, vpos, len_phi, 1, 5, pos_le, pos5_le, fa32);

        let g3_gt0 = gt_u_is0_of_le(&ctx, &mut tp, vg3, u200, g3_le_200);
        let g2_ge0 = ctx.ge_u_is0_of_lt(&mut tp, vg2, u49000, g2_lt_49);
        let p40_ge0 = ctx.ge_u_is0_of_lt(&mut tp, p40, end_t, p40_lt_end);
        let p40_5_gt0 = gt_u_is0_of_le(&ctx, &mut tp, mk_u32_add(tp.arena_mut(), p40, u5), end_t, p40_5_le_end);

        // Step: [0..4] g3>200 (F) -> [7..11] g2>=49000 (F) -> [14..19] p>=end (F) -> [22..29] tag==0 (F)
        // -> [79..83] tag==7 (T) -> [83..89] p+5>end (F) -> [92..96] store 1 at g2 -> [96..110] store val at g2+4, ret 1!
        let c0 = ctx.lift_of(0, 0).1.cost;
        let (cf0, rf0) = ctx.u64_spend_add_lit(&mut tp, st0.s_var, vrem, rem_le_half, 50, c0, st0.fuel_ge);
        let post_th = ctx.step_branch_known_fwd(&mut tp, &st0, cf0, rf0, &[], false, g3_gt0, |ctx, tp, st1| {
            let c1 = ctx.lift_of(0, st1.pc).1.cost;
            let (cf1, rf1) = ctx.u64_spend_add_lit(tp, st1.s_var, vrem, rem_le_half, 50 - c0, c1, st1.fuel_ge);
            ctx.step_branch_known_fwd(tp, &st1, cf1, rf1, &[], false, g2_ge0, |ctx, tp, st2| {
                let c2 = ctx.lift_of(0, st2.pc).1.cost;
                let (cf2, rf2) = ctx.u64_spend_add_lit(tp, st2.s_var, vrem, rem_le_half, 50 - c0 - c1, c2, st2.fuel_ge);
                ctx.step_branch_known_fwd(tp, &st2, cf2, rf2, &[], false, p40_ge0, |ctx, tp, st3| {
                    let c3 = ctx.lift_of(0, st3.pc).1.cost;
                    let (cf3, rf3) = ctx.u64_spend_add_lit(tp, st3.s_var, vrem, rem_le_half, 50 - c0 - c1 - c2, c3, st3.fuel_ge);
                    let eq_head = {
                        let aa = tp.arena_mut();
                        let sc = aa.mk_const0(CONST_WASM_STEP);
                        aa.mk_app(sc, mk_u32(aa, u32::from(BlockAluOp::I32Eq.opcode_byte())))
                    };
                    let tag_eq0_0 = tp.trans(tp.app2_eq(eq_head, m8_0_eq7, tp.refl(u0)), ctx.alu_eval(tp, BlockAluOp::I32Eq, 7, 0));
                    ctx.step_branch_known_fwd(tp, &st3, cf3, rf3, &[p40_le_65535], false, tag_eq0_0, |ctx, tp, mut st4| {
                        st4.locals[1] = tp.trans(st4.locals[1], m8_0_eq7);
                        let c4 = ctx.lift_of(0, st4.pc).1.cost;
                        let (cf4, rf4) = ctx.u64_spend_add_lit(tp, st4.s_var, vrem, rem_le_half, 50 - c0 - c1 - c2 - c3, c4, st4.fuel_ge);
                        let neq10 = admit_bridge_ax(tp, WasmBridgeAxiomKind::U32LitNeq { a: 1, b: 0 });
                        ctx.step_branch_known_fwd(tp, &st4, cf4, rf4, &[], true, neq10, |ctx, tp, st5| {
                            let c5 = ctx.lift_of(0, st5.pc).1.cost;
                            let (cf5, rf5) = ctx.u64_spend_add_lit(tp, st5.s_var, vrem, rem_le_half, 50 - c0 - c1 - c2 - c3 - c4, c5, st5.fuel_ge);
                            ctx.step_branch_known_fwd(tp, &st5, cf5, rf5, &[], false, p40_5_gt0, |ctx, tp, st6| {
                                // Store `1` at `vg2`
                                let c6 = ctx.lift_of(0, st6.pc).1.cost;
                                let (cf6, rf6) = ctx.u64_spend_add_lit(tp, st6.s_var, vrem, rem_le_half, 50 - c0 - c1 - c2 - c3 - c4 - c5, c6, st6.fuel_ge);
                                ctx.step_jump_fwd(tp, &st6, cf6, rf6, &[g2_le_65532], |ctx, tp, st7| {
                                    let si1 = st7.last_store.expect("lit store 1");
                                    let pres_7_6 = mem_pres_from_fwd_store(ctx, tp, st7.s_var, st6.s_var, vg2, vg2, ctx.le_refl(tp, vg2), g2_q2, si1);
                                    let pres_6_0 = ctx.mem_pres_from_state(tp, &FwdStateToSym(&st6), vg2);
                                    let pres_7_0 = ctx.mem_pres_trans_at(tp, st7.s_var, st6.s_var, vs, vg2, pres_7_6, pres_6_0);
                                    // Read `mem32[p40+1]` on `st7` = `mem32[p40+1]` on `vs` (since `p40+1+4 = p40+5 <= 24576 <= vg2`!)
                                    let p40_1 = mk_u32_add(tp.arena_mut(), p40, u1);
                                    let m32_7_1 = {
                                        let (_, ag32) = ctx.dest_mem_pres(tp, st7.s_var, vs, vg2, pres_7_0);
                                        let p40_5_le_24576 = ctx.le_trans(tp, mk_u32_add(tp.arena_mut(), p40, u5), end_t, u24576, p40_5_le_end, {
                                            let s = add_const_le_lit(ctx, tp, len_phi, 24_536, 40, len_le);
                                            rw_u32_le_lhs(tp, u24576, s, ctx.add_comm(tp, len_phi, u40))
                                        });
                                        let p40_5_le_g2 = ctx.le_trans(tp, mk_u32_add(tp.arena_mut(), p40, u5), u24576, vg2, p40_5_le_24576, hs[12]);
                                        let eq_p14 = {
                                            let as14 = ctx.add_assoc(tp, p40, u1, u4);
                                            let ev14 = ctx.alu_eval(tp, BlockAluOp::I32Add, 1, 4);
                                            let actx = {
                                                let aa = tp.arena_mut();
                                                let v = aa.mk_fvar(30, tu32);
                                                mk_lam(aa, 30, tu32, mk_u32_add(aa, p40, v))
                                            };
                                            tp.trans(as14, tp.rewrite_ctx(actx, ev14))
                                        };
                                        let p1_4_le_g2 = rw_u32_le_lhs(tp, vg2, p40_5_le_g2, tp.sym(eq_p14));
                                        let p40_1_le_24577 = add_const_le_lit(ctx, tp, p40, 24_576, 1, p40_le_24576);
                                        let p40_1_q2 = le_q2_of_le_lit(ctx, tp, p40_1, 24_577, p40_1_le_24577);
                                        let p40_1_lt_g2 = ctx.pl.p_and_l(tp, ctx.pl.p_imp_elim(tp, ctx.pl.p_forall_elim_many(tp, ctx.rs[32], &[p40_1, vg2]), ctx.pl.p_and_intro(tp, p1_4_le_g2, p40_1_q2)));
                                        let g_c = tp.conj(&ctx.pl.logic, p40_1_lt_g2, p1_4_le_g2);
                                        let eq_7_0 = tp.mp(&ctx.pl.logic, tp.forall_elim(&ctx.pl.logic, ag32, p40_1), g_c);
                                        tp.trans(eq_7_0, m32_1)
                                    };
                                    // Final block `[96..110]`: stores `mem32[p40+1]` at `g2+4`, advances `g2+=8`, `g0+=5`, returns 1!
                                    let lift7 = ctx.lift_of(0, st7.pc).1;
                                    let gs7: Vec<Step> = lift7.guards.iter().map(|g| {
                                        if g.limit == 65_528 { g2_le_65528 } else { p40_le_65531 }
                                    }).collect();
                                    let c7 = lift7.cost;
                                    let (cf7, rf7) = ctx.u64_spend_add_lit(tp, st7.s_var, vrem, rem_le_half, 50 - c0 - c1 - c2 - c3 - c4 - c5 - c6, c7, st7.fuel_ge);
                                    let ri = ctx.step_return_fwd(tp, &st7, cf7, rf7, &gs7);
                                    let si2 = ri.last_store.expect("lit store 2");
                                    let run_vs = mk_vm_run(tp.arena_mut(), h_lit, vs);
                                    let pres_r_7_g24 = mem_pres_from_fwd_store(ctx, tp, ri.run_s, st7.s_var, g2_4, g2_4, ctx.le_refl(tp, g2_4), g2_4_q2, si2);
                                    // Preserve `MEM32 r vg2 = 1` across store at `vg2 + 4`!
                                    let m32_r_g2_s = {
                                        let (_, ag32) = ctx.dest_mem_pres(tp, ri.run_s, st7.s_var, g2_4, pres_r_7_g24);
                                        let g2_lt_g24 = lt_add_pos(ctx, tp, vg2, 4, g2_q2);
                                        let g_c = tp.conj(&ctx.pl.logic, g2_lt_g24, ctx.le_refl(tp, g2_4));
                                        let eq = tp.mp(&ctx.pl.logic, tp.forall_elim(&ctx.pl.logic, ag32, vg2), g_c);
                                        tp.trans(eq, si1.val_eq)
                                    };
                                    let m32_r_g24_s = tp.trans(si2.val_eq, m32_7_1);
                                    let pres_r_7_g2 = ctx.mem_pres_mono_at(tp, ri.run_s, st7.s_var, vg2, g2_4, g2_le_g2_4, pres_r_7_g24);
                                    let pres_r_0_s = ctx.mem_pres_trans_at(tp, ri.run_s, st7.s_var, vs, vg2, pres_r_7_g2, pres_7_0);
                                    // Transfer `ri.run_s` -> `run_vs` via `sym(ri.run_eq)`!
                                    let req_s = tp.sym(ri.run_eq);
                                    let rw_state = |tp: &mut TheoryProof<'_>, mk_p: &dyn Fn(&mut HolArena, TermId) -> TermId, step: Step| -> Step {
                                        let rctx = {
                                            let aa = tp.arena_mut();
                                            let v = aa.mk_fvar(30, ts);
                                            mk_lam(aa, 30, ts, mk_p(aa, v))
                                        };
                                        tp.eq_mp(tp.rewrite_ctx(rctx, req_s), step)
                                    };
                                    let m32_r_g2 = rw_state(tp, &|aa, v| aa.mk_eq_typed(tu32, mk_vm_mem32(aa, v, vg2), u1), m32_r_g2_s);
                                    let c_val = mk_bytes_get32(tp.arena_mut(), vphi, mk_u32_add(tp.arena_mut(), vpos, u1));
                                    let m32_r_g24 = rw_state(tp, &|aa, v| aa.mk_eq_typed(tu32, mk_vm_mem32(aa, v, g2_4), c_val), m32_r_g24_s);
                                    let pres_r_0 = rw_state(tp, &|aa, v| mk_mem_preserved_below_app(aa, v, vs, vg2), pres_r_0_s);
                                    let g0_eq = tp.trans(ri.globals[0], eq_assoc5);
                                    let f_run = mk_vm_fuel(tp.arena_mut(), run_vs);
                                    let rem_ge = u64_drop_slack(ctx, tp, vrem, rem_le_half, 50 - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7, f_run, ri.fuel_ge_root);
                                    ctx.pl.p_and_many(tp, &[
                                        ri.ret_ok_root, ri.val_eq_root, g0_eq, ri.globals[1],
                                        ri.globals[2], ri.globals[3], m32_r_g2, m32_r_g24, pres_r_0, rem_ge,
                                    ])
                                })
                            })
                        })
                    })
                })
            })
        });
        let mut t = ctx.pl.p_imp_intro(&mut tp, hyp_t, post_th);
        t = ctx.pl.p_forall_intro(&mut tp, 5, tu64, t);
        t = ctx.pl.p_forall_intro(&mut tp, 4, tu32, t);
        t = ctx.pl.p_forall_intro(&mut tp, 3, tu32, t);
        t = ctx.pl.p_forall_intro(&mut tp, 2, tu32, t);
        t = ctx.pl.p_forall_intro(&mut tp, 1, ts, t);
        ctx.pl.p_forall_intro(&mut tp, 0, tb, t)
    };

    // ---- 2. CompVar (`BVar(0, TY_U32)`, slack = 65) ----
    let th_var = {
        let (vphi, vs, vpos, vg2, vg3, vrem) = {
            let aa = tp.arena_mut();
            (
                aa.mk_fvar(0, tb),
                aa.mk_fvar(1, ts),
                aa.mk_fvar(2, tu32),
                aa.mk_fvar(3, tu32),
                aa.mk_fvar(4, tu32),
                aa.mk_fvar(5, tu64),
            )
        };
        let len_phi = mk_bytes_len(tp.arena_mut(), vphi);
        let end_t = mk_u32_add(tp.arena_mut(), u40, len_phi);
        let p40 = mk_u32_add(tp.arena_mut(), u40, vpos);
        let pos1 = mk_u32_add(tp.arena_mut(), vpos, u1);
        let pos5 = mk_u32_add(tp.arena_mut(), vpos, u5);
        let pos6 = mk_u32_add(tp.arena_mut(), vpos, u6);
        let pos10 = mk_u32_add(tp.arena_mut(), vpos, u10);
        let pos14 = mk_u32_add(tp.arena_mut(), vpos, u14);
        let sl_t = mk_u64(tp.arena_mut(), 65);
        let (fa8_t, fa32_t) = mk_phi_agree_conjs(tp.arena_mut(), vs, vphi);
        let hyp_t = {
            let aa = tp.arena_mut();
            mk_p_and_many(aa, &[
                { let d = mk_vm_done(aa, vs); aa.mk_not(d) },
                { let f = mk_vm_func(aa, vs); aa.mk_eq_typed(tu32, f, u0) },
                { let p = mk_vm_pc(aa, vs); aa.mk_eq_typed(tu32, p, u0) },
                { let ml = mk_vm_mem_len(aa, vs); aa.mk_eq_typed(tu32, ml, u65536) },
                { let g = mk_vm_global(aa, vs, u0); aa.mk_eq_typed(tu32, g, p40) },
                { let g = mk_vm_global(aa, vs, u1); aa.mk_eq_typed(tu32, g, end_t) },
                { let g = mk_vm_global(aa, vs, u2); aa.mk_eq_typed(tu32, g, vg2) },
                { let g = mk_vm_global(aa, vs, u3); aa.mk_eq_typed(tu32, g, vg3) },
                mk_u32_le(aa, len_phi, u24536),
                mk_u32_le(aa, vpos, u24536),
                mk_u32_le(aa, pos14, len_phi),
                { let b = mk_bytes_get8(aa, vphi, vpos); aa.mk_eq_typed(tu32, b, u0) },
                { let b = mk_bytes_get32(aa, vphi, pos1); aa.mk_eq_typed(tu32, b, u0) },
                { let b = mk_bytes_get8(aa, vphi, pos5); aa.mk_eq_typed(tu32, b, u1) },
                { let b = mk_bytes_get32(aa, vphi, pos6); aa.mk_eq_typed(tu32, b, u6) },
                { let b = mk_bytes_get32(aa, vphi, pos10); aa.mk_eq_typed(tu32, b, u0) },
                mk_u32_le(aa, u24576, vg2),
                mk_u32_lt(aa, vg2, u49000),
                mk_u32_le(aa, vg3, u200),
                fa8_t,
                fa32_t,
                mk_u64_le(aa, vrem, half_t),
                { let f = mk_vm_fuel(aa, vs); let rs = mk_u64_add(aa, vrem, sl_t); mk_u64_le(aa, rs, f) },
            ])
        };
        let a_hyp = tp.assume(hyp_t);
        let hs = ctx.pl.p_and_split(&mut tp, a_hyp, 23);
        let (len_le, pos_le, pos14_le, b0, b1, b5, b6, b10, g2_lt_49, g3_le_200, fa8, fa32, rem_le_half, fuel_ge0) =
            (hs[8], hs[9], hs[10], hs[11], hs[12], hs[13], hs[14], hs[15], hs[17], hs[18], hs[19], hs[20], hs[21], hs[22]);
        let st0 = mk_init_f0(&mut tp, vs, hs[0], hs[1], hs[2], hs[3], hs[4], hs[5], hs[6], hs[7], fuel_ge0);

        let (eq_assoc14, p40_14_le_end, p40_le_24576, p40_lt_end) =
            prove_p40_add_facts(&ctx, &mut tp, vpos, len_phi, 14, pos_le, pos14_le, len_le);
        let p40_le_lim = |ctx: &SymCtx, tp: &mut TheoryProof<'_>, lim: u32| -> Step {
            let lt = mk_u32(tp.arena_mut(), lim);
            ctx.le_trans(tp, p40, u24576, lt, p40_le_24576, ctx.alu_eval(tp, BlockAluOp::I32LeU, 24_576, lim))
        };
        let g2_le_49 = ctx.lt_imp_le(&mut tp, vg2, u49000, g2_lt_49);
        let g2_le_65532 = ctx.le_trans(&mut tp, vg2, u49000, u65532, g2_le_49, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 49_000, 65_532));
        let g2_le_65528 = ctx.le_trans(&mut tp, vg2, u49000, u65528, g2_le_49, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 49_000, 65_528));
        let g2_q2 = le_q2_of_le_lit(&ctx, &mut tp, vg2, 49_000, g2_le_49);
        let g2_4 = mk_u32_add(tp.arena_mut(), vg2, u4);
        let g2_4_q2 = le_q2_of_le_lit(&ctx, &mut tp, g2_4, 49_004, add_const_le_lit(&ctx, &mut tp, vg2, 49_000, 4, g2_le_49));
        let g2_le_g2_4 = ctx.le_add_right(&mut tp, vg2, u4, g2_q2, ctx.alu_eval(&mut tp, BlockAluOp::I32LeU, 4, 0x3FFF_FFFF));

        let m8_0 = tp.trans(prove_p40_mem8(&ctx, &mut tp, vs, vpos, len_phi, 0, 14, pos_le, pos14_le, fa8), b0);
        let m32_1 = tp.trans(prove_p40_mem32(&ctx, &mut tp, vs, vpos, len_phi, 1, 14, pos_le, pos14_le, fa32), b1);
        let m8_5 = tp.trans(prove_p40_mem8(&ctx, &mut tp, vs, vpos, len_phi, 5, 14, pos_le, pos14_le, fa8), b5);
        let m32_6 = tp.trans(prove_p40_mem32(&ctx, &mut tp, vs, vpos, len_phi, 6, 14, pos_le, pos14_le, fa32), b6);
        let m32_10 = tp.trans(prove_p40_mem32(&ctx, &mut tp, vs, vpos, len_phi, 10, 14, pos_le, pos14_le, fa32), b10);

        let g3_gt0 = gt_u_is0_of_le(&ctx, &mut tp, vg3, u200, g3_le_200);
        let g2_ge0 = ctx.ge_u_is0_of_lt(&mut tp, vg2, u49000, g2_lt_49);
        let p40_ge0 = ctx.ge_u_is0_of_lt(&mut tp, p40, end_t, p40_lt_end);
        let p40_14_gt0 = gt_u_is0_of_le(&ctx, &mut tp, mk_u32_add(tp.arena_mut(), p40, u14), end_t, p40_14_le_end);

        let c0 = ctx.lift_of(0, 0).1.cost;
        let (cf0, rf0) = ctx.u64_spend_add_lit(&mut tp, st0.s_var, vrem, rem_le_half, 65, c0, st0.fuel_ge);
        let post_th = ctx.step_branch_known_fwd(&mut tp, &st0, cf0, rf0, &[], false, g3_gt0, |ctx, tp, st1| {
            let c1 = ctx.lift_of(0, st1.pc).1.cost;
            let (cf1, rf1) = ctx.u64_spend_add_lit(tp, st1.s_var, vrem, rem_le_half, 65 - c0, c1, st1.fuel_ge);
            ctx.step_branch_known_fwd(tp, &st1, cf1, rf1, &[], false, g2_ge0, |ctx, tp, st2| {
                let c2 = ctx.lift_of(0, st2.pc).1.cost;
                let (cf2, rf2) = ctx.u64_spend_add_lit(tp, st2.s_var, vrem, rem_le_half, 65 - c0 - c1, c2, st2.fuel_ge);
                ctx.step_branch_known_fwd(tp, &st2, cf2, rf2, &[], false, p40_ge0, |ctx, tp, st3| {
                    let c3 = ctx.lift_of(0, st3.pc).1.cost;
                    let (cf3, rf3) = ctx.u64_spend_add_lit(tp, st3.s_var, vrem, rem_le_half, 65 - c0 - c1 - c2, c3, st3.fuel_ge);
                    let g3 = p40_le_lim(ctx, tp, 65_535);
                    let eq_head = {
                        let aa = tp.arena_mut();
                        let sc = aa.mk_const0(CONST_WASM_STEP);
                        aa.mk_app(sc, mk_u32(aa, u32::from(BlockAluOp::I32Eq.opcode_byte())))
                    };
                    let tag_eq0_1 = tp.trans(tp.app2_eq(eq_head, m8_0, tp.refl(u0)), ctx.alu_eval(tp, BlockAluOp::I32Eq, 0, 0));
                    let cond_ne0 = ne0_of_eq1(ctx, tp, mk_u32_op(tp.arena_mut(), BlockAluOp::I32Eq, mk_vm_mem8(tp.arena_mut(), vs, p40), u0), tag_eq0_1);
                    ctx.step_branch_known_fwd(tp, &st3, cf3, rf3, &[g3], true, cond_ne0, |ctx, tp, st4| {
                        let c4 = ctx.lift_of(0, st4.pc).1.cost;
                        let (cf4, rf4) = ctx.u64_spend_add_lit(tp, st4.s_var, vrem, rem_le_half, 65 - c0 - c1 - c2 - c3, c4, st4.fuel_ge);
                        ctx.step_branch_known_fwd(tp, &st4, cf4, rf4, &[], false, p40_14_gt0, |ctx, tp, st5| {
                            // Block `[38..58]`: 4-way OR check `(m32[p+1]!=0 | m8[p+5]!=1 | m32[p+6]!=6 | m32[p+10]!=0)`
                            let lift5 = ctx.lift_of(0, st5.pc).1;
                            let gs5: Vec<Step> = lift5.guards.iter().map(|g| p40_le_lim(ctx, tp, g.limit)).collect();
                            let c5 = lift5.cost;
                            let (cf5, rf5) = ctx.u64_spend_add_lit(tp, st5.s_var, vrem, rem_le_half, 65 - c0 - c1 - c2 - c3 - c4, c5, st5.fuel_ge);
                            let n1 = ne_is0_of_eq(ctx, tp, mk_vm_mem32(tp.arena_mut(), vs, mk_u32_add(tp.arena_mut(), p40, u1)), u0, m32_1);
                            let n2 = ne_is0_of_eq(ctx, tp, mk_vm_mem8(tp.arena_mut(), vs, mk_u32_add(tp.arena_mut(), p40, u5)), u1, m8_5);
                            let n3 = ne_is0_of_eq(ctx, tp, mk_vm_mem32(tp.arena_mut(), vs, mk_u32_add(tp.arena_mut(), p40, u6)), u6, m32_6);
                            let n4 = ne_is0_of_eq(ctx, tp, mk_vm_mem32(tp.arena_mut(), vs, mk_u32_add(tp.arena_mut(), p40, u10)), u0, m32_10);
                            let o12 = or_zero_of_both(ctx, tp, tp.arena().dest_eq(n1.concl).unwrap().1, tp.arena().dest_eq(n2.concl).unwrap().1, n1, n2);
                            let o123 = or_zero_of_both(ctx, tp, tp.arena().dest_eq(o12.concl).unwrap().1, tp.arena().dest_eq(n3.concl).unwrap().1, o12, n3);
                            let o1234 = or_zero_of_both(ctx, tp, tp.arena().dest_eq(o123.concl).unwrap().1, tp.arena().dest_eq(n4.concl).unwrap().1, o123, n4);
                            ctx.step_branch_known_fwd(tp, &st5, cf5, rf5, &gs5, false, o1234, |ctx, tp, st6| {
                                // Block `[61..69]`: advance g0+=14, store 0 at vg2
                                let c6 = ctx.lift_of(0, st6.pc).1.cost;
                                let (cf6, rf6) = ctx.u64_spend_add_lit(tp, st6.s_var, vrem, rem_le_half, 65 - c0 - c1 - c2 - c3 - c4 - c5, c6, st6.fuel_ge);
                                ctx.step_jump_fwd(tp, &st6, cf6, rf6, &[g2_le_65532], |ctx, tp, st7| {
                                    let si1 = st7.last_store.expect("var store 1");
                                    let pres_7_6 = mem_pres_from_fwd_store(ctx, tp, st7.s_var, st6.s_var, vg2, vg2, ctx.le_refl(tp, vg2), g2_q2, si1);
                                    let pres_6_0 = ctx.mem_pres_from_state(tp, &FwdStateToSym(&st6), vg2);
                                    let pres_7_0 = ctx.mem_pres_trans_at(tp, st7.s_var, st6.s_var, vs, vg2, pres_7_6, pres_6_0);
                                    // Block `[69..78]`: store 0 at vg2+4, g2+=8, return 1
                                    let c7 = ctx.lift_of(0, st7.pc).1.cost;
                                    let (cf7, rf7) = ctx.u64_spend_add_lit(tp, st7.s_var, vrem, rem_le_half, 65 - c0 - c1 - c2 - c3 - c4 - c5 - c6, c7, st7.fuel_ge);
                                    let ri = ctx.step_return_fwd(tp, &st7, cf7, rf7, &[g2_le_65528]);
                                    let si2 = ri.last_store.expect("var store 2");
                                    let run_vs = mk_vm_run(tp.arena_mut(), h_lit, vs);
                                    let pres_r_7_g24 = mem_pres_from_fwd_store(ctx, tp, ri.run_s, st7.s_var, g2_4, g2_4, ctx.le_refl(tp, g2_4), g2_4_q2, si2);
                                    let m32_r_g2_s = {
                                        let (_, ag32) = ctx.dest_mem_pres(tp, ri.run_s, st7.s_var, g2_4, pres_r_7_g24);
                                        let g2_lt_g24 = lt_add_pos(ctx, tp, vg2, 4, g2_q2);
                                        let g_c = tp.conj(&ctx.pl.logic, g2_lt_g24, ctx.le_refl(tp, g2_4));
                                        let eq = tp.mp(&ctx.pl.logic, tp.forall_elim(&ctx.pl.logic, ag32, vg2), g_c);
                                        tp.trans(eq, si1.val_eq)
                                    };
                                    let pres_r_7_g2 = ctx.mem_pres_mono_at(tp, ri.run_s, st7.s_var, vg2, g2_4, g2_le_g2_4, pres_r_7_g24);
                                    let pres_r_0_s = ctx.mem_pres_trans_at(tp, ri.run_s, st7.s_var, vs, vg2, pres_r_7_g2, pres_7_0);
                                    let req_s = tp.sym(ri.run_eq);
                                    let rw_state = |tp: &mut TheoryProof<'_>, mk_p: &dyn Fn(&mut HolArena, TermId) -> TermId, step: Step| -> Step {
                                        let rctx = {
                                            let aa = tp.arena_mut();
                                            let v = aa.mk_fvar(30, ts);
                                            mk_lam(aa, 30, ts, mk_p(aa, v))
                                        };
                                        tp.eq_mp(tp.rewrite_ctx(rctx, req_s), step)
                                    };
                                    let m32_r_g2 = rw_state(tp, &|aa, v| aa.mk_eq_typed(tu32, mk_vm_mem32(aa, v, vg2), u0), m32_r_g2_s);
                                    let pres_r_0 = rw_state(tp, &|aa, v| mk_mem_preserved_below_app(aa, v, vs, vg2), pres_r_0_s);
                                    let g0_eq = tp.trans(ri.globals[0], eq_assoc14);
                                    let f_run = mk_vm_fuel(tp.arena_mut(), run_vs);
                                    let rem_ge = u64_drop_slack(ctx, tp, vrem, rem_le_half, 65 - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7, f_run, ri.fuel_ge_root);
                                    ctx.pl.p_and_many(tp, &[
                                        ri.ret_ok_root, ri.val_eq_root, g0_eq, ri.globals[1],
                                        ri.globals[2], ri.globals[3], m32_r_g2, pres_r_0, rem_ge,
                                    ])
                                })
                            })
                        })
                    })
                })
            })
        });
        let mut t = ctx.pl.p_imp_intro(&mut tp, hyp_t, post_th);
        t = ctx.pl.p_forall_intro(&mut tp, 5, tu64, t);
        t = ctx.pl.p_forall_intro(&mut tp, 4, tu32, t);
        t = ctx.pl.p_forall_intro(&mut tp, 3, tu32, t);
        t = ctx.pl.p_forall_intro(&mut tp, 2, tu32, t);
        t = ctx.pl.p_forall_intro(&mut tp, 1, ts, t);
        ctx.pl.p_forall_intro(&mut tp, 0, tb, t)
    };

    let th_all = ctx.pl.p_and_intro(&mut tp, th_lit, th_var);
    debug_assert_eq!(th_all.concl, target);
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
    use crate::prov_holw::admit_prov_holw;
    use holw_core::wasm::parse_det_wasm;

    #[test]
    fn k1_fwd_atoms_admit() {
        let mut core = Core::in_memory();
        let prov = admit_prov_holw(&mut core).expect("admit prov_holw");
        let sem = admit_detvm_sem(&mut core, &prov).expect("admit detvm_sem");
        let k1_wasm = poly34_checker::emit_k1_poly34_checker_wasm().expect("emit K_1");
        let k1_hash = core.put_wasm(&k1_wasm).expect("put K_1");
        let k1_mod = parse_det_wasm(&k1_wasm).expect("parse K_1");
        let loop_pc_f1 = find_single_loop_pc(&k1_mod, 1).expect("loop_pc_f1");
        let h_ev = admit_k1_eval_atoms_fwd(&mut core, &sem, k1_hash, &k1_mod, loop_pc_f1)
            .expect("admit_k1_eval_atoms_fwd");
        let h_lv = admit_k1_compile_leaves_fwd(&mut core, &sem, k1_hash, &k1_mod)
            .expect("admit_k1_compile_leaves_fwd");
        println!("K_1 FWD ATOMS ADMITTED! eval={h_ev:?} leaves={h_lv:?}");
    }
}
