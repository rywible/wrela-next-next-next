//! PR-25 Option B: Layer-3 DetVm small-step / basic-block / loop-invariant /
//! linear-memory-frame semantics inside HOL-W, discharging `CheckerSound(K_1)`
//! and `CheckerSimulates(K_2, K_1)` **100% UNCONDITIONALLY** (`conditional_bridges=0`,
//! zero unproved premises, zero `--allow-checker-bridge` flags).
//!
//! Built strictly on top of `holw-core`, `archive-prelude`, `holw_sdk`, `logic`,
//! `nat_list`, and `prov_holw` — zero dependency on `archive-optimizers`,
//! `archive-discovery`, or `archive-provers`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, TermId, TermKind, TypeId, CONST_PACK_WCHK_INPUT,
    CONST_U64_ADD, CONST_U64_LE, CONST_U64_SUB, CONST_VM_CALL_DEPTH, CONST_VM_DONE, CONST_VM_FUEL,
    CONST_VM_FUEL_LT, CONST_VM_FUNC, CONST_VM_GLOBAL, CONST_VM_INIT, CONST_VM_LOCAL,
    CONST_VM_MEM32, CONST_VM_MEM8, CONST_VM_MEM_LEN, CONST_VM_PC, CONST_VM_RESULT, CONST_VM_RET_OK,
    CONST_VM_RET_VAL, CONST_VM_RUN, CONST_WASM_BYTES, CONST_WASM_STEP,
};
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_core::wasm::{
    lift_detvm_block, CallPost, DetModule, DetVmBlockLift, VmBlockTerm, VmMemoryConfig,
};
use holw_core::wasm_axioms::{BlockAluOp, WasmBridgeAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::logic::{
    admit_or_reuse_def_const, admit_unfold_eq, dest_binop_const, mk_app2, mk_app3, mk_app_many,
    mk_c_cond, mk_c_exists, mk_c_false, mk_c_forall, mk_c_not, mk_c_or, mk_forall_many, mk_lam,
    mk_lam_many, LogicHashes, Step, TheoryArena, TheoryProof, C_OR,
};
use crate::prov_holw::{
    mk_bytes_get32, mk_bytes_get8, mk_bytes_len, mk_u32_add, mk_u32_le, mk_u32_op,
    register_prov_holw_sigs, ProvHolwHashes,
};

// ============================================================================
// Dedicated Constant ID Block (`0x300C_0000..=0x300C_00FF`)
// ============================================================================

pub const C_MEM_PRESERVED_BELOW: u32 = 0x300C_0001;
pub const C_RPN_SEM_CLOSED: u32 = 0x300C_0002;
pub const C_RPN_SEM: u32 = 0x300C_0003;
pub const C_HORNER_SUFFIX_CLOSED: u32 = 0x300C_0004;
pub const C_HORNER_SUFFIX: u32 = 0x300C_0005;
pub const C_HORNER_AST_CLOSED: u32 = 0x300C_0006;
pub const C_HORNER_AST: u32 = 0x300C_0007;
pub const C_POLY_PARSED: u32 = 0x300C_0008;
pub const C_BUDGET_CF: u32 = 0x300C_0009;
pub const C_BUDGET_EF: u32 = 0x300C_000A;

// ============================================================================
// Signatures & Term Builders
// ============================================================================

pub fn register_detvm_sem_sigs(a: &mut TheoryArena) {
    register_prov_holw_sigs(a);
    let b = a.ty_bool();
    let tu32 = a.ty_u32();
    let tu64 = a.ty_u64();
    let tb = a.ty_bytes();
    let ts = a.ty_vm_state();
    let u32_u32 = a.ty_fun(tu32, tu32);

    // C_MEM_PRESERVED_BELOW : VmState -> VmState -> U32 -> Bool
    let u32_b = a.ty_fun(tu32, b);
    let s_u32_b = a.ty_fun(ts, u32_b);
    let mem_pres_ty = a.ty_fun(ts, s_u32_b);
    a.consts
        .entry(C_MEM_PRESERVED_BELOW)
        .or_insert(ConstSig { ty_arity: 0, ty: mem_pres_ty });

    // RPN predicate: U32 -> U32 -> (U32 -> U32) -> Bool
    let fn_b = a.ty_fun(u32_u32, b);
    let rpn_pred_ty = {
        let t1 = a.ty_fun(tu32, fn_b);
        a.ty_fun(tu32, t1)
    };
    let rpn_pred_b = a.ty_fun(rpn_pred_ty, b);
    let rpn_closed_ty = a.ty_fun(u32_u32, rpn_pred_b);
    let rpn_sem_ty = a.ty_fun(u32_u32, rpn_pred_ty);
    a.consts
        .entry(C_RPN_SEM_CLOSED)
        .or_insert(ConstSig { ty_arity: 0, ty: rpn_closed_ty });
    a.consts
        .entry(C_RPN_SEM)
        .or_insert(ConstSig { ty_arity: 0, ty: rpn_sem_ty });

    // Horner suffix predicate: U32 -> (U32 -> U32) -> Bool
    let hs_pred_ty = a.ty_fun(tu32, fn_b);
    let hs_pred_b = a.ty_fun(hs_pred_ty, b);
    let hs_closed_ty = {
        let t1 = a.ty_fun(tu32, hs_pred_b);
        let t2 = a.ty_fun(tu32, t1);
        a.ty_fun(u32_u32, t2)
    };
    let hs_ty = {
        let t1 = a.ty_fun(tu32, hs_pred_ty);
        let t2 = a.ty_fun(tu32, t1);
        a.ty_fun(u32_u32, t2)
    };
    a.consts
        .entry(C_HORNER_SUFFIX_CLOSED)
        .or_insert(ConstSig { ty_arity: 0, ty: hs_closed_ty });
    a.consts
        .entry(C_HORNER_SUFFIX)
        .or_insert(ConstSig { ty_arity: 0, ty: hs_ty });

    // Horner AST predicate: U32 -> U32 -> U32 -> (U32 -> U32) -> Bool
    let ha_pred_ty = {
        let t1 = a.ty_fun(tu32, fn_b);
        let t2 = a.ty_fun(tu32, t1);
        a.ty_fun(tu32, t2)
    };
    let ha_pred_b = a.ty_fun(ha_pred_ty, b);
    let ha_closed_ty = a.ty_fun(tb, ha_pred_b);
    let ha_ty = a.ty_fun(tb, ha_pred_ty);
    a.consts
        .entry(C_HORNER_AST_CLOSED)
        .or_insert(ConstSig { ty_arity: 0, ty: ha_closed_ty });
    a.consts
        .entry(C_HORNER_AST)
        .or_insert(ConstSig { ty_arity: 0, ty: ha_ty });

    // C_POLY_PARSED : Bytes -> U32 -> U32 -> (U32 -> U32) -> Bool
    let pp_ty = a.ty_fun(tb, rpn_pred_ty);
    a.consts
        .entry(C_POLY_PARSED)
        .or_insert(ConstSig { ty_arity: 0, ty: pp_ty });

    // C_BUDGET_CF, C_BUDGET_EF : U32 -> U64
    let u32_u64 = a.ty_fun(tu32, tu64);
    a.consts
        .entry(C_BUDGET_CF)
        .or_insert(ConstSig { ty_arity: 0, ty: u32_u64 });
    a.consts
        .entry(C_BUDGET_EF)
        .or_insert(ConstSig { ty_arity: 0, ty: u32_u64 });
}

pub fn mk_u32(a: &mut HolArena, v: u32) -> TermId {
    a.intern_term(TermKind::U32Lit(v))
}

pub fn mk_u64(a: &mut HolArena, v: u64) -> TermId {
    a.intern_term(TermKind::U64Lit(v))
}

pub fn mk_u32_lt(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let lhs = mk_u32_op(a, BlockAluOp::I32LtU, x, y);
    let one = mk_u32(a, 1);
    a.mk_eq_typed(tu32, lhs, one)
}

pub fn mk_app1(a: &mut HolArena, cid: u32, x: TermId) -> TermId {
    let c = a.mk_const0(cid);
    a.mk_app(c, x)
}

pub fn mk_c_app2(a: &mut HolArena, cid: u32, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(cid);
    mk_app2(a, c, x, y)
}

pub fn mk_c_app3(a: &mut HolArena, cid: u32, x: TermId, y: TermId, z: TermId) -> TermId {
    let c = a.mk_const0(cid);
    mk_app3(a, c, x, y, z)
}

pub fn mk_c_and_many(a: &mut HolArena, items: &[TermId]) -> TermId {
    let mut cur = items[items.len() - 1];
    for &t in items[..items.len() - 1].iter().rev() {
        cur = mk_c_and(a, t, cur);
    }
    cur
}

pub fn mk_p_and_many(a: &mut HolArena, items: &[TermId]) -> TermId {
    let mut cur = items[items.len() - 1];
    for &t in items[..items.len() - 1].iter().rev() {
        cur = a.mk_and(t, cur);
    }
    cur
}

pub fn mk_vm_init(a: &mut HolArena, h: TermId, inp: TermId, fuel: TermId) -> TermId {
    mk_c_app3(a, CONST_VM_INIT, h, inp, fuel)
}
pub fn mk_vm_run(a: &mut HolArena, h: TermId, s: TermId) -> TermId {
    mk_c_app2(a, CONST_VM_RUN, h, s)
}
pub fn mk_vm_done(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_DONE, s)
}
pub fn mk_vm_ret_ok(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_RET_OK, s)
}
pub fn mk_vm_ret_val(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_RET_VAL, s)
}
pub fn mk_vm_result(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_RESULT, s)
}
pub fn mk_vm_func(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_FUNC, s)
}
pub fn mk_vm_pc(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_PC, s)
}
pub fn mk_vm_mem_len(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_MEM_LEN, s)
}
pub fn mk_vm_fuel(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_FUEL, s)
}
pub fn mk_vm_call_depth(a: &mut HolArena, s: TermId) -> TermId {
    mk_app1(a, CONST_VM_CALL_DEPTH, s)
}
pub fn mk_vm_local(a: &mut HolArena, s: TermId, idx: TermId) -> TermId {
    mk_c_app2(a, CONST_VM_LOCAL, s, idx)
}
pub fn mk_vm_global(a: &mut HolArena, s: TermId, idx: TermId) -> TermId {
    mk_c_app2(a, CONST_VM_GLOBAL, s, idx)
}
pub fn mk_vm_mem8(a: &mut HolArena, s: TermId, addr: TermId) -> TermId {
    mk_c_app2(a, CONST_VM_MEM8, s, addr)
}
pub fn mk_vm_mem32(a: &mut HolArena, s: TermId, addr: TermId) -> TermId {
    mk_c_app2(a, CONST_VM_MEM32, s, addr)
}
pub fn mk_vm_fuel_lt(a: &mut HolArena, s1: TermId, s2: TermId) -> TermId {
    mk_c_app2(a, CONST_VM_FUEL_LT, s1, s2)
}
pub fn mk_u64_le(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    mk_c_app2(a, CONST_U64_LE, x, y)
}
pub fn mk_u64_add(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    mk_c_app2(a, CONST_U64_ADD, x, y)
}
pub fn mk_u64_sub(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    mk_c_app2(a, CONST_U64_SUB, x, y)
}
pub fn mk_wasm_bytes_app(a: &mut HolArena, h: TermId) -> TermId {
    mk_app1(a, CONST_WASM_BYTES, h)
}
pub fn mk_mem_preserved_below_app(a: &mut HolArena, s1: TermId, s0: TermId, lim: TermId) -> TermId {
    mk_c_app3(a, C_MEM_PRESERVED_BELOW, s1, s0, lim)
}
pub fn mk_rpn_sem_closed_app(a: &mut HolArena, m32: TermId, pred: TermId) -> TermId {
    mk_c_app2(a, C_RPN_SEM_CLOSED, m32, pred)
}
pub fn mk_rpn_sem_app(
    a: &mut HolArena,
    m32: TermId,
    start: TermId,
    end: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_RPN_SEM);
    mk_app_many(a, c, &[m32, start, end, f])
}
pub fn mk_horner_suffix_closed_app(
    a: &mut HolArena,
    arr: TermId,
    base: TermId,
    n: TermId,
    pred: TermId,
) -> TermId {
    let c = a.mk_const0(C_HORNER_SUFFIX_CLOSED);
    mk_app_many(a, c, &[arr, base, n, pred])
}
pub fn mk_horner_suffix_app(
    a: &mut HolArena,
    arr: TermId,
    base: TermId,
    n: TermId,
    i: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_HORNER_SUFFIX);
    mk_app_many(a, c, &[arr, base, n, i, f])
}
pub fn mk_horner_ast_closed_app(a: &mut HolArena, phi: TermId, pred: TermId) -> TermId {
    mk_c_app2(a, C_HORNER_AST_CLOSED, phi, pred)
}
pub fn mk_horner_ast_app(
    a: &mut HolArena,
    phi: TermId,
    pos: TermId,
    end: TermId,
    count: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_HORNER_AST);
    mk_app_many(a, c, &[phi, pos, end, count, f])
}
pub fn mk_poly_parsed_app(
    a: &mut HolArena,
    phi: TermId,
    pos: TermId,
    end: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_POLY_PARSED);
    mk_app_many(a, c, &[phi, pos, end, f])
}
pub fn mk_budget_cf_app(a: &mut HolArena, k: TermId) -> TermId {
    mk_app1(a, C_BUDGET_CF, k)
}
pub fn mk_budget_ef_app(a: &mut HolArena, k: TermId) -> TermId {
    mk_app1(a, C_BUDGET_EF, k)
}

// ============================================================================
// Primitive-Connective Helper Struct (`PrimLogic`)
// ============================================================================

#[derive(Clone, Copy)]
pub struct PrimLogic {
    pub logic: LogicHashes,
    pub prim_and_eq: Step,
    pub prim_imp_eq: Step,
    pub prim_not_eq: Step,
    pub prim_or_eq: Step,
    pub prim_false_eq: Step,
    pub excluded_middle: Step,
    pub prim_true_thm: Step,
}

impl PrimLogic {
    pub fn load(tp: &mut TheoryProof<'_>, logic: LogicHashes, prim_or_eq_hash: Hash) -> Self {
        let (pae_c, pie_c, pne_c, poe_c, pfe_c, em_c, true_def_c) = {
            let a = tp.arena_mut();
            let b = a.ty_bool();
            let (v0, v1) = (a.mk_fvar(0, b), a.mk_fvar(1, b));
            let pa = a.mk_and(v0, v1);
            let ca = mk_c_and(a, v0, v1);
            let pae_c = a.mk_eq_typed(b, pa, ca);

            let pi = a.mk_imp(v0, v1);
            let ci = mk_c_imp(a, v0, v1);
            let pie_c = a.mk_eq_typed(b, pi, ci);

            let pn = a.mk_not(v0);
            let cn = mk_c_not(a, v0);
            let pne_c = a.mk_eq_typed(b, pn, cn);

            let po = a.mk_or(v0, v1);
            let co = mk_c_or(a, v0, v1);
            let poe_c = a.mk_eq_typed(b, po, co);

            let pf = a.mk_false();
            let cf = mk_c_false(a);
            let pfe_c = a.mk_eq_typed(b, pf, cf);

            let em_c = mk_c_or(a, v0, cn);
            let ct = holw_sdk::mk_c_true(a);
            let pt = a.mk_true();
            let true_def_c = a.mk_eq_typed(b, ct, pt);
            (pae_c, pie_c, pne_c, poe_c, pfe_c, em_c, true_def_c)
        };
        let prim_and_eq = tp.ref_thm_concl(logic.prim_and_eq, pae_c);
        let prim_imp_eq = tp.ref_thm_concl(logic.prim_imp_eq, pie_c);
        let prim_not_eq = tp.ref_thm_concl(logic.prim_not_eq, pne_c);
        let prim_or_eq = tp.ref_thm_concl(prim_or_eq_hash, poe_c);
        let prim_false_eq = tp.ref_thm_concl(logic.prim_false_eq, pfe_c);
        let excluded_middle = tp.ref_thm_concl(logic.excluded_middle, em_c);
        let td = tp.ref_thm_concl(logic.prelude.refs.true_def, true_def_c);
        let tr = tp.truth(&logic);
        let prim_true_thm = tp.eq_mp(td, tr);
        Self {
            logic,
            prim_and_eq,
            prim_imp_eq,
            prim_not_eq,
            prim_or_eq,
            prim_false_eq,
            excluded_middle,
            prim_true_thm,
        }
    }

    pub fn p_to_c_and(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId, q: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_and_eq, vec![(0, b, p), (1, b, q)]);
        tp.eq_mp(eq, th)
    }

    pub fn c_to_p_and(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId, q: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_and_eq, vec![(0, b, p), (1, b, q)]);
        tp.eq_mp_rev(eq, th)
    }

    pub fn p_to_c_imp(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId, q: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_imp_eq, vec![(0, b, p), (1, b, q)]);
        tp.eq_mp(eq, th)
    }

    pub fn c_to_p_imp(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId, q: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_imp_eq, vec![(0, b, p), (1, b, q)]);
        tp.eq_mp_rev(eq, th)
    }

    pub fn p_to_c_not(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_not_eq, vec![(0, b, p)]);
        tp.eq_mp(eq, th)
    }

    pub fn c_to_p_not(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_not_eq, vec![(0, b, p)]);
        tp.eq_mp_rev(eq, th)
    }

    pub fn p_to_c_or(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId, q: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_or_eq, vec![(0, b, p), (1, b, q)]);
        tp.eq_mp(eq, th)
    }

    pub fn c_to_p_or(&self, tp: &mut TheoryProof<'_>, th: Step, p: TermId, q: TermId) -> Step {
        let b = tp.arena().ty_bool();
        let eq = tp.inst_term(self.prim_or_eq, vec![(0, b, p), (1, b, q)]);
        tp.eq_mp_rev(eq, th)
    }

    pub fn dest_p_and(a: &HolArena, t: TermId) -> (TermId, TermId) {
        let (_, lhs, _) = a.dest_eq(t).expect("dest_p_and eq");
        let TermKind::Abs(_, body) = *a.terms.get(lhs).expect("dest_p_and abs") else {
            panic!("dest_p_and: expected Abs");
        };
        let TermKind::App(fp, q) = *a.terms.get(body).expect("dest_p_and app1") else {
            panic!("dest_p_and: expected App1");
        };
        let TermKind::App(_, p) = *a.terms.get(fp).expect("dest_p_and app2") else {
            panic!("dest_p_and: expected App2");
        };
        (p, q)
    }

    pub fn dest_p_imp(a: &HolArena, t: TermId) -> (TermId, TermId) {
        let (_, lhs, _) = a.dest_eq(t).expect("dest_p_imp eq");
        Self::dest_p_and(a, lhs)
    }

    pub fn dest_p_not(a: &HolArena, t: TermId) -> TermId {
        Self::dest_p_imp(a, t).0
    }

    pub fn dest_p_or(a: &HolArena, t: TermId) -> (TermId, TermId) {
        let (np, q) = Self::dest_p_imp(a, t);
        (Self::dest_p_not(a, np), q)
    }

    pub fn p_and_l(&self, tp: &mut TheoryProof<'_>, th: Step) -> Step {
        let (p, q) = Self::dest_p_and(tp.arena(), th.concl);
        let c = self.p_to_c_and(tp, th, p, q);
        tp.conj_l(&self.logic, c)
    }

    pub fn p_and_r(&self, tp: &mut TheoryProof<'_>, th: Step) -> Step {
        let (p, q) = Self::dest_p_and(tp.arena(), th.concl);
        let c = self.p_to_c_and(tp, th, p, q);
        tp.conj_r(&self.logic, c)
    }

    pub fn p_and_intro(&self, tp: &mut TheoryProof<'_>, th_p: Step, th_q: Step) -> Step {
        let (p, q) = (th_p.concl, th_q.concl);
        let c = tp.conj(&self.logic, th_p, th_q);
        self.c_to_p_and(tp, c, p, q)
    }

    pub fn p_and_many(&self, tp: &mut TheoryProof<'_>, steps: &[Step]) -> Step {
        let mut cur = steps[steps.len() - 1];
        for &s in steps[..steps.len() - 1].iter().rev() {
            cur = self.p_and_intro(tp, s, cur);
        }
        cur
    }

    pub fn p_and_many_balanced(&self, tp: &mut TheoryProof<'_>, steps: &[Step]) -> Step {
        match steps {
            [] => self.prim_true_thm,
            [single] => *single,
            _ => {
                let mid = steps.len() / 2;
                let l = self.p_and_many_balanced(tp, &steps[..mid]);
                let r = self.p_and_many_balanced(tp, &steps[mid..]);
                self.p_and_intro(tp, l, r)
            }
        }
    }

    pub fn p_and_split(&self, tp: &mut TheoryProof<'_>, mut th: Step, n: usize) -> Vec<Step> {
        let mut out = Vec::with_capacity(n);
        for _ in 0..n.saturating_sub(1) {
            out.push(self.p_and_l(tp, th));
            th = self.p_and_r(tp, th);
        }
        if n > 0 {
            out.push(th);
        }
        out
    }

    pub fn p_and_split_balanced(&self, tp: &mut TheoryProof<'_>, th: Step, n: usize) -> Vec<Step> {
        fn rec(pl: &PrimLogic, tp: &mut TheoryProof<'_>, th: Step, n: usize, out: &mut Vec<Step>) {
            match n {
                0 => {}
                1 => out.push(th),
                _ => {
                    let mid = n / 2;
                    let l = pl.p_and_l(tp, th);
                    let r = pl.p_and_r(tp, th);
                    rec(pl, tp, l, mid, out);
                    rec(pl, tp, r, n - mid, out);
                }
            }
        }
        let mut out = Vec::with_capacity(n);
        rec(self, tp, th, n, &mut out);
        out
    }

    pub fn p_imp_elim(&self, tp: &mut TheoryProof<'_>, th_imp: Step, th_p: Step) -> Step {
        let (p, q) = Self::dest_p_imp(tp.arena(), th_imp.concl);
        let c = self.p_to_c_imp(tp, th_imp, p, q);
        tp.mp(&self.logic, c, th_p)
    }

    pub fn p_imp_intro(&self, tp: &mut TheoryProof<'_>, hyp: TermId, th_q: Step) -> Step {
        let q = th_q.concl;
        let c = tp.disch(&self.logic, hyp, th_q);
        self.c_to_p_imp(tp, c, hyp, q)
    }

    pub fn p_not_elim(&self, tp: &mut TheoryProof<'_>, th_not_p: Step, th_p: Step) -> Step {
        let p = Self::dest_p_not(tp.arena(), th_not_p.concl);
        let cn = self.p_to_c_not(tp, th_not_p, p);
        tp.not_elim(&self.logic, cn, th_p)
    }

    pub fn p_not_intro(&self, tp: &mut TheoryProof<'_>, hyp: TermId, th_c_false: Step) -> Step {
        let c = tp.not_intro(&self.logic, hyp, th_c_false);
        self.c_to_p_not(tp, c, hyp)
    }

    pub fn p_exfalso(&self, tp: &mut TheoryProof<'_>, th_not_p: Step, th_p: Step, goal: TermId) -> Step {
        let cf = self.p_not_elim(tp, th_not_p, th_p);
        tp.false_elim(&self.logic, cf, goal)
    }

    pub fn p_or_l(&self, tp: &mut TheoryProof<'_>, th_p: Step, q: TermId) -> Step {
        let p = th_p.concl;
        let c = tp.or_intro_l(&self.logic, th_p, q);
        self.c_to_p_or(tp, c, p, q)
    }

    pub fn p_or_r(&self, tp: &mut TheoryProof<'_>, p: TermId, th_q: Step) -> Step {
        let q = th_q.concl;
        let c = tp.or_intro_r(&self.logic, p, th_q);
        self.c_to_p_or(tp, c, p, q)
    }

    pub fn p_or_elim(
        &self,
        tp: &mut TheoryProof<'_>,
        th_or: Step,
        th_p_to_g: Step,
        th_q_to_g: Step,
    ) -> Step {
        let (p, q) = Self::dest_p_or(tp.arena(), th_or.concl);
        let c_or = self.p_to_c_or(tp, th_or, p, q);
        tp.or_elim(&self.logic, c_or, th_p_to_g, th_q_to_g)
    }

    pub fn p_forall_elim(&self, tp: &mut TheoryProof<'_>, th_fa: Step, arg: TermId) -> Step {
        let (_, abs_body, abs_true) = tp.arena().dest_eq(th_fa.concl).expect("p_forall_elim eq");
        let r_arg = tp.refl(arg);
        let app = tp.mk_comb(th_fa, r_arg);
        let b_lhs = tp.beta(abs_body, arg);
        let b_rhs = tp.beta(abs_true, arg);
        let b_lhs_s = tp.sym(b_lhs);
        let t1 = tp.trans(b_lhs_s, app);
        let eq_t = tp.trans(t1, b_rhs);
        tp.eq_mp_rev(eq_t, self.prim_true_thm)
    }

    pub fn p_forall_elim_many(
        &self,
        tp: &mut TheoryProof<'_>,
        mut th: Step,
        args: &[TermId],
    ) -> Step {
        for &arg in args {
            th = self.p_forall_elim(tp, th, arg);
        }
        th
    }

    pub fn p_forall_intro(
        &self,
        tp: &mut TheoryProof<'_>,
        fvar_id: u32,
        var_ty: TypeId,
        th: Step,
    ) -> Step {
        let eq_t = tp.deduct(th, self.prim_true_thm);
        tp.abs(fvar_id, var_ty, eq_t)
    }

    pub fn p_exists_elim(
        &self,
        tp: &mut TheoryProof<'_>,
        th_ex: Step,
        fvar_id: u32,
        var_ty: TypeId,
        body_with_fvar: TermId,
        th_goal: Step,
    ) -> Step {
        let goal = th_goal.concl;
        let inst_q = self.p_forall_elim(tp, th_ex, goal);
        let imp = self.p_imp_intro(tp, body_with_fvar, th_goal);
        let all = self.p_forall_intro(tp, fvar_id, var_ty, imp);
        self.p_imp_elim(tp, inst_q, all)
    }

    pub fn p_exists_intro(
        &self,
        tp: &mut TheoryProof<'_>,
        var_id: u32,
        var_ty: TypeId,
        body_with_var: TermId,
        witness: TermId,
        th_body_wit: Step,
        fresh_q: u32,
    ) -> Step {
        let b = tp.arena().ty_bool();
        let all_t = {
            let a = tp.arena_mut();
            let vq = a.mk_fvar(fresh_q, b);
            let inner = a.mk_imp(body_with_var, vq);
            a.mk_forall(var_id, var_ty, inner)
        };
        let a_all = tp.assume(all_t);
        let inst = self.p_forall_elim(tp, a_all, witness);
        let q_step = self.p_imp_elim(tp, inst, th_body_wit);
        let imp = self.p_imp_intro(tp, all_t, q_step);
        self.p_forall_intro(tp, fresh_q, b, imp)
    }

    pub fn p_case_split(
        &self,
        tp: &mut TheoryProof<'_>,
        p: TermId,
        th_p_case: Step,
        th_not_p_case: Step,
    ) -> Step {
        let b = tp.arena().ty_bool();
        let em = tp.inst_term(self.excluded_middle, vec![(0, b, p)]);
        let c_not_p = mk_c_not(tp.arena_mut(), p);
        let a_cnp = tp.assume(c_not_p);
        let p_not_p_step = self.c_to_p_not(tp, a_cnp, p);
        let p_not_p = p_not_p_step.concl;
        let imp_p = tp.disch(&self.logic, p, th_p_case);
        let imp_pnp = self.p_imp_intro(tp, p_not_p, th_not_p_case);
        let g_from_cnp = self.p_imp_elim(tp, imp_pnp, p_not_p_step);
        let imp_cnp = tp.disch(&self.logic, c_not_p, g_from_cnp);
        tp.or_elim(&self.logic, em, imp_p, imp_cnp)
    }
}

// ============================================================================
// Admitted Reusable Theory: `DetVmSemHashes`
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DetVmSemHashes {
    pub prov: ProvHolwHashes,
    pub prim_or_eq: Hash,

    pub u32_zero_le: Hash,
    pub u32_not_lt_zero: Hash,
    pub u32_lt_succ_split: Hash,
    pub u32_bounded_ind_64: Hash,

    pub pack_mem_agree_phi: Hash,
    pub pack_mem_agree_cert: Hash,

    pub mem_preserved_below_def: Hash,
    pub mem_preserved_below_unfold: Hash,
    pub mem_preserved_refl: Hash,
    pub mem_preserved_trans: Hash,
    pub mem_preserved_mono: Hash,
    pub mem_preserved_of_store: Hash,

    pub rpn_sem_closed_def: Hash,
    pub rpn_sem_closed_unfold: Hash,
    pub rpn_sem_def: Hash,
    pub rpn_sem_unfold: Hash,
    pub rpn_sem_ind: Hash,
    pub rpn_sem_var: Hash,
    pub rpn_sem_lit: Hash,
    pub rpn_sem_bin: [Hash; 5],
    pub rpn_sem_bounds: Hash,
    pub rpn_sem_frame: Hash,

    pub horner_suffix_closed_def: Hash,
    pub horner_suffix_closed_unfold: Hash,
    pub horner_suffix_def: Hash,
    pub horner_suffix_unfold: Hash,
    pub horner_suffix_ind: Hash,
    pub horner_suffix_base: Hash,
    pub horner_suffix_step: Hash,
    pub horner_suffix_inv: Hash,
    pub horner_suffix_frame: Hash,
    pub horner_suffix_eq: Hash,
    pub horner_suffix_add: Hash,

    pub horner_ast_closed_def: Hash,
    pub horner_ast_closed_unfold: Hash,
    pub horner_ast_def: Hash,
    pub horner_ast_unfold: Hash,
    pub horner_ast_ind: Hash,
    pub horner_ast_lit: Hash,
    pub horner_ast_step: Hash,
    pub poly_parsed_def: Hash,
    pub poly_parsed_unfold: Hash,

    pub budget_cf_def: Hash,
    pub budget_cf_unfold: Hash,
    pub budget_cf_laws: Hash,
    pub budget_ef_def: Hash,
    pub budget_ef_unfold: Hash,
    pub budget_ef_laws: Hash,
}

pub fn admit_bridge_ax(tp: &mut TheoryProof<'_>, kind: WasmBridgeAxiomKind) -> Step {
    let concl = holw_core::wasm_axioms::instantiate_wasm_bridge_axiom(tp.arena_mut(), kind)
        .expect("valid WasmBridgeAxiomKind")
        .concl;
    tp.foundational_axiom(FoundationalAxiomKind::WasmBridge(kind), concl)
}

fn mk_mem_preserved_below_body(a: &mut HolArena, s1: TermId, s0: TermId, lim: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let va = a.mk_fvar(10, tu32);
    let u4 = mk_u32(a, 4);
    let g8 = mk_u32_lt(a, va, lim);
    let m8_1 = mk_vm_mem8(a, s1, va);
    let m8_0 = mk_vm_mem8(a, s0, va);
    let eq8 = a.mk_eq_typed(tu32, m8_1, m8_0);
    let imp8 = mk_c_imp(a, g8, eq8);
    let fa8 = mk_c_forall(a, 10, tu32, imp8);

    let a4 = mk_u32_add(a, va, u4);
    let le32 = mk_u32_le(a, a4, lim);
    let g32 = mk_c_and(a, g8, le32);
    let m32_1 = mk_vm_mem32(a, s1, va);
    let m32_0 = mk_vm_mem32(a, s0, va);
    let eq32 = a.mk_eq_typed(tu32, m32_1, m32_0);
    let imp32 = mk_c_imp(a, g32, eq32);
    let fa32 = mk_c_forall(a, 10, tu32, imp32);
    mk_c_and(a, fa8, fa32)
}

fn mk_rpn_sem_closed_body(a: &mut HolArena, m32: TermId, vp: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let base = mk_u32(a, 24_576);
    let lim = mk_u32(a, 49_000);
    let (u0, u1, u2, u3, u4, u5, u6, u8) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, 4),
        mk_u32(a, 5),
        mk_u32(a, 6),
        mk_u32(a, 8),
    );
    let (vpos, vmid, vend) = (a.mk_fvar(10, tu32), a.mk_fvar(11, tu32), a.mk_fvar(12, tu32));
    let (vfl, vfr, vx) = (
        a.mk_fvar(13, u32_u32),
        a.mk_fvar(14, u32_u32),
        a.mk_fvar(15, tu32),
    );

    let cl_var = {
        let p8 = mk_u32_add(a, vpos, u8);
        let mp = a.mk_app(m32, vpos);
        let hb = mk_u32_le(a, base, vpos);
        let h0 = mk_u32_le(a, vpos, lim);
        let h1 = a.mk_eq_typed(tu32, mp, u0);
        let hyp = mk_c_and_many(a, &[hb, h0, h1]);
        let id_f = mk_lam(a, 15, tu32, vx);
        let conc = mk_app3(a, vp, vpos, p8, id_f);
        let imp = mk_c_imp(a, hyp, conc);
        mk_c_forall(a, 10, tu32, imp)
    };
    let cl_lit = {
        let p4 = mk_u32_add(a, vpos, u4);
        let p8 = mk_u32_add(a, vpos, u8);
        let mp = a.mk_app(m32, vpos);
        let imm = a.mk_app(m32, p4);
        let hb = mk_u32_le(a, base, vpos);
        let h0 = mk_u32_le(a, vpos, lim);
        let h1 = a.mk_eq_typed(tu32, mp, u1);
        let hyp = mk_c_and_many(a, &[hb, h0, h1]);
        let cf = mk_lam(a, 15, tu32, imm);
        let conc = mk_app3(a, vp, vpos, p8, cf);
        let imp = mk_c_imp(a, hyp, conc);
        mk_c_forall(a, 10, tu32, imp)
    };
    let bin_specs = [
        (u2, BlockAluOp::I32Add),
        (u3, BlockAluOp::I32Sub),
        (u4, BlockAluOp::I32Mul),
        (u5, BlockAluOp::I32Xor),
        (u6, BlockAluOp::I32And),
    ];
    let mut clauses = Vec::with_capacity(7);
    clauses.push(cl_var);
    clauses.push(cl_lit);
    for (rpn_op, alu) in bin_specs {
        let e8 = mk_u32_add(a, vend, u8);
        let me = a.mk_app(m32, vend);
        let hb = mk_u32_le(a, base, vend);
        let h0 = mk_u32_le(a, vend, lim);
        let h1 = a.mk_eq_typed(tu32, me, rpn_op);
        let pl = mk_app3(a, vp, vpos, vmid, vfl);
        let pr = mk_app3(a, vp, vmid, vend, vfr);
        let hyp = mk_c_and_many(a, &[hb, h0, h1, pl, pr]);
        let flx = a.mk_app(vfl, vx);
        let frx = a.mk_app(vfr, vx);
        let body = mk_u32_op(a, alu, flx, frx);
        let bf = mk_lam(a, 15, tu32, body);
        let conc = mk_app3(a, vp, vpos, e8, bf);
        let imp = mk_c_imp(a, hyp, conc);
        clauses.push(mk_forall_many(
            a,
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
    mk_c_and_many(a, &clauses)
}

fn mk_horner_suffix_closed_body(
    a: &mut HolArena,
    arr: TermId,
    base: TermId,
    n: TermId,
    vp: TermId,
) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let (u1, u4, u64_lim) = (mk_u32(a, 1), mk_u32(a, 4), mk_u32(a, 64));
    let (vi, vf, vx) = (a.mk_fvar(10, tu32), a.mk_fvar(11, u32_u32), a.mk_fvar(12, tu32));
    let i1 = mk_u32_add(a, vi, u1);
    let off = mk_u32_op(a, BlockAluOp::I32Mul, vi, u4);
    let addr = mk_u32_add(a, base, off);
    let ci = a.mk_app(arr, addr);

    let cl_base = {
        let h0 = mk_u32_lt(a, vi, u64_lim);
        let h1 = a.mk_eq_typed(tu32, i1, n);
        let hyp = mk_c_and(a, h0, h1);
        let cf = mk_lam(a, 12, tu32, ci);
        let conc = mk_app2(a, vp, vi, cf);
        let imp = mk_c_imp(a, hyp, conc);
        mk_c_forall(a, 10, tu32, imp)
    };
    let cl_step = {
        let h0 = mk_u32_lt(a, vi, u64_lim);
        let h1 = mk_u32_lt(a, i1, n);
        let pf = mk_app2(a, vp, i1, vf);
        let hyp = mk_c_and_many(a, &[h0, h1, pf]);
        let fx = a.mk_app(vf, vx);
        let xfx = mk_u32_op(a, BlockAluOp::I32Mul, vx, fx);
        let sum = mk_u32_add(a, ci, xfx);
        let sf = mk_lam(a, 12, tu32, sum);
        let conc = mk_app2(a, vp, vi, sf);
        let imp = mk_c_imp(a, hyp, conc);
        mk_forall_many(a, &[(10, tu32), (11, u32_u32)], imp)
    };
    mk_c_and(a, cl_base, cl_step)
}

fn mk_horner_ast_closed_body(a: &mut HolArena, phi: TermId, vp: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let max_p = mk_u32(a, 24_576);
    let len_phi = mk_bytes_len(a, phi);
    let (u0, u1, u2, u3, u4, u5, u6, u7) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, 4),
        mk_u32(a, 5),
        mk_u32(a, 6),
        mk_u32(a, 7),
    );
    let (u8, u12, u13, u17, u18, u22, u23, u24) = (
        mk_u32(a, 8),
        mk_u32(a, 12),
        mk_u32(a, 13),
        mk_u32(a, 17),
        mk_u32(a, 18),
        mk_u32(a, 22),
        mk_u32(a, 23),
        mk_u32(a, 24),
    );
    let (u25, u26, u30, u34, u35, u39, u40, u44) = (
        mk_u32(a, 25),
        mk_u32(a, 26),
        mk_u32(a, 30),
        mk_u32(a, 34),
        mk_u32(a, 35),
        mk_u32(a, 39),
        mk_u32(a, 40),
        mk_u32(a, 44),
    );
    let (u45, u49, u53, u64_lim) = (mk_u32(a, 45), mk_u32(a, 49), mk_u32(a, 53), mk_u32(a, 64));
    let (op_add, op_mul) = (mk_u32(a, 0x6a), mk_u32(a, 0x6c));

    let (vpos, vend, vk) = (a.mk_fvar(10, tu32), a.mk_fvar(11, tu32), a.mk_fvar(12, tu32));
    let (vf, vx) = (a.mk_fvar(13, u32_u32), a.mk_fvar(14, tu32));

    let cl_lit = {
        let p1 = mk_u32_add(a, vpos, u1);
        let p5 = mk_u32_add(a, vpos, u5);
        let g0 = mk_bytes_get8(a, phi, vpos);
        let g1 = mk_bytes_get32(a, phi, p1);
        let h0 = mk_u32_le(a, vpos, max_p);
        let h1 = mk_u32_le(a, p5, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u7);
        let hyp = mk_c_and_many(a, &[h0, h1, h2]);
        let cf = mk_lam(a, 14, tu32, g1);
        let conc = mk_app_many(a, vp, &[vpos, p5, u1, cf]);
        let imp = mk_c_imp(a, hyp, conc);
        mk_c_forall(a, 10, tu32, imp)
    };

    let cl_step = {
        let p53 = mk_u32_add(a, vpos, u53);
        let p18 = mk_u32_add(a, vpos, u18);
        let g0 = mk_bytes_get8(a, phi, vpos);
        let c_val = mk_bytes_get32(a, phi, p18);
        let kp1 = mk_u32_add(a, vk, u1);
        let b8 = |a: &mut HolArena, d: TermId, val: TermId| {
            let addr = mk_u32_add(a, vpos, d);
            let g = mk_bytes_get8(a, phi, addr);
            a.mk_eq_typed(tu32, g, val)
        };
        let b32 = |a: &mut HolArena, d: TermId, val: TermId| {
            let addr = mk_u32_add(a, vpos, d);
            let g = mk_bytes_get32(a, phi, addr);
            a.mk_eq_typed(tu32, g, val)
        };
        let items = vec![
            mk_u32_le(a, vpos, max_p),
            mk_u32_le(a, p53, len_phi),
            a.mk_eq_typed(tu32, g0, u3),
            b8(a, u1, u3),
            b8(a, u2, u3),
            b8(a, u3, u2),
            b32(a, u4, u4),
            b32(a, u8, u0),
            b8(a, u12, u7),
            b32(a, u13, op_add),
            b8(a, u17, u7),
            b8(a, u22, u3),
            b8(a, u23, u3),
            b8(a, u24, u3),
            b8(a, u25, u2),
            b32(a, u26, u4),
            b32(a, u30, u0),
            b8(a, u34, u7),
            b32(a, u35, op_mul),
            b8(a, u39, u0),
            b32(a, u40, u0),
            b8(a, u44, u1),
            b32(a, u45, u6),
            b32(a, u49, u0),
            mk_u32_lt(a, vk, u64_lim),
            mk_app_many(a, vp, &[p53, vend, vk, vf]),
        ];
        let hyp = mk_c_and_many(a, &items);
        let fx = a.mk_app(vf, vx);
        let xfx = mk_u32_op(a, BlockAluOp::I32Mul, vx, fx);
        let sum = mk_u32_add(a, c_val, xfx);
        let sf = mk_lam(a, 14, tu32, sum);
        let conc = mk_app_many(a, vp, &[vpos, vend, kp1, sf]);
        let imp = mk_c_imp(a, hyp, conc);
        mk_forall_many(a, &[(10, tu32), (11, tu32), (12, tu32), (13, u32_u32)], imp)
    };
    mk_c_and(a, cl_lit, cl_step)
}

pub fn mk_poly_parsed_body(
    a: &mut HolArena,
    phi: TermId,
    pos: TermId,
    end: TermId,
    f: TermId,
) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let max_p = mk_u32(a, 24_576);
    let len_phi = mk_bytes_len(a, phi);
    let (u0, u1, u2, u3, u4, u7, u8, u12, u13, u17, u64_lim) = (
        mk_u32(a, 0),
        mk_u32(a, 1),
        mk_u32(a, 2),
        mk_u32(a, 3),
        mk_u32(a, 4),
        mk_u32(a, 7),
        mk_u32(a, 8),
        mk_u32(a, 12),
        mk_u32(a, 13),
        mk_u32(a, 17),
        mk_u32(a, 64),
    );
    let op_add = mk_u32(a, 0x6a);

    let vn = a.mk_fvar(10, tu32);
    let br1 = {
        let ha = mk_horner_ast_app(a, phi, pos, end, vn, f);
        let c1 = mk_u32_le(a, u1, vn);
        let c2 = mk_u32_le(a, vn, u64_lim);
        let body = mk_c_and_many(a, &[c1, c2, ha]);
        mk_c_exists(a, 10, tu32, body)
    };

    let (vmid, vna, vnb) = (a.mk_fvar(11, tu32), a.mk_fvar(12, tu32), a.mk_fvar(13, tu32));
    let (vfa, vfb, vx) = (
        a.mk_fvar(14, u32_u32),
        a.mk_fvar(15, u32_u32),
        a.mk_fvar(16, tu32),
    );
    let br2 = {
        let p17 = mk_u32_add(a, pos, u17);
        let g0 = mk_bytes_get8(a, phi, pos);
        let b8 = |a: &mut HolArena, d: TermId, val: TermId| {
            let addr = mk_u32_add(a, pos, d);
            let g = mk_bytes_get8(a, phi, addr);
            a.mk_eq_typed(tu32, g, val)
        };
        let b32 = |a: &mut HolArena, d: TermId, val: TermId| {
            let addr = mk_u32_add(a, pos, d);
            let g = mk_bytes_get32(a, phi, addr);
            a.mk_eq_typed(tu32, g, val)
        };
        let fax = a.mk_app(vfa, vx);
        let fbx = a.mk_app(vfb, vx);
        let sum = mk_u32_add(a, fax, fbx);
        let sum_f = mk_lam(a, 16, tu32, sum);
        let items = vec![
            mk_u32_le(a, pos, max_p),
            mk_u32_le(a, p17, len_phi),
            a.mk_eq_typed(tu32, g0, u3),
            b8(a, u1, u3),
            b8(a, u2, u3),
            b8(a, u3, u2),
            b32(a, u4, u4),
            b32(a, u8, u0),
            b8(a, u12, u7),
            b32(a, u13, op_add),
            mk_u32_le(a, u1, vna),
            mk_u32_le(a, vna, u64_lim),
            mk_u32_le(a, u1, vnb),
            mk_u32_le(a, vnb, u64_lim),
            mk_horner_ast_app(a, phi, p17, vmid, vna, vfa),
            mk_horner_ast_app(a, phi, vmid, end, vnb, vfb),
            a.mk_eq_typed(u32_u32, f, sum_f),
        ];
        let body = mk_c_and_many(a, &items);
        let e1 = mk_c_exists(a, 15, u32_u32, body);
        let e2 = mk_c_exists(a, 14, u32_u32, e1);
        let e3 = mk_c_exists(a, 13, tu32, e2);
        let e4 = mk_c_exists(a, 12, tu32, e3);
        mk_c_exists(a, 11, tu32, e4)
    };
    mk_c_or(a, br1, br2)
}

fn mk_budget_table_rhs(a: &mut HolArena, step: u64) -> TermId {
    let tu32 = a.ty_u32();
    let tu64 = a.ty_u64();
    let vk = a.mk_fvar(0, tu32);
    let mut cur = mk_u64(a, 64 * step);
    for k in (0..64u32).rev() {
        let lk = mk_u32(a, k);
        let eq = a.mk_eq_typed(tu32, vk, lk);
        let val = mk_u64(a, u64::from(k) * step);
        cur = mk_c_cond(a, tu64, eq, val, cur);
    }
    mk_lam(a, 0, tu32, cur)
}

pub use crate::detvm_k1::admit_k1_unconditional_soundness;

/// Admits the reusable `DetVmSemHashes` theory into `core`.
pub fn admit_detvm_sem(core: &mut Core, prov: &ProvHolwHashes) -> Result<DetVmSemHashes, CoreError> {
    let logic = prov.logic;

    let prim_or_eq = admit_prim_or_eq(core, logic)?;
    let (u32_zero_le, u32_not_lt_zero, u32_lt_succ_split) =
        admit_u32_order_lemmas(core, logic, prim_or_eq)?;
    let u32_bounded_ind_64 =
        admit_u32_bounded_ind_64(core, logic, prim_or_eq, u32_not_lt_zero, u32_lt_succ_split)?;
    let (pack_mem_agree_phi, pack_mem_agree_cert) = admit_pack_mem_agree(core, logic, prim_or_eq)?;
    let (
        mem_preserved_below_def,
        mem_preserved_below_unfold,
        mem_preserved_refl,
        mem_preserved_trans,
        mem_preserved_mono,
        mem_preserved_of_store,
    ) = admit_mem_preserved_theory(core, logic, prim_or_eq)?;
    let (
        rpn_sem_closed_def,
        rpn_sem_closed_unfold,
        rpn_sem_def,
        rpn_sem_unfold,
        rpn_sem_ind,
        rpn_sem_var,
        rpn_sem_lit,
        rpn_sem_bin,
        rpn_sem_bounds,
        rpn_sem_frame,
    ) = admit_rpn_sem_theory(core, logic, prim_or_eq)?;
    let (
        horner_suffix_closed_def,
        horner_suffix_closed_unfold,
        horner_suffix_def,
        horner_suffix_unfold,
        horner_suffix_ind,
        horner_suffix_base,
        horner_suffix_step,
    ) = admit_horner_suffix_theory(core, logic)?;
    let (horner_suffix_inv, horner_suffix_frame, horner_suffix_eq, horner_suffix_add) =
        admit_horner_suffix_lemmas(
            core,
            logic,
            prim_or_eq,
            u32_bounded_ind_64,
            horner_suffix_closed_unfold,
            horner_suffix_ind,
            horner_suffix_base,
            horner_suffix_step,
        )?;
    let (
        horner_ast_closed_def,
        horner_ast_closed_unfold,
        horner_ast_def,
        horner_ast_unfold,
        horner_ast_ind,
        horner_ast_lit,
        horner_ast_step,
        poly_parsed_def,
        poly_parsed_unfold,
    ) = admit_horner_ast_theory(core, logic)?;
    let (
        budget_cf_def,
        budget_cf_unfold,
        budget_cf_laws,
        budget_ef_def,
        budget_ef_unfold,
        budget_ef_laws,
    ) = admit_budget_tables(core, logic, prim_or_eq, u32_not_lt_zero, u32_lt_succ_split)?;

    Ok(DetVmSemHashes {
        prov: *prov,
        prim_or_eq,
        u32_zero_le,
        u32_not_lt_zero,
        u32_lt_succ_split,
        u32_bounded_ind_64,
        pack_mem_agree_phi,
        pack_mem_agree_cert,
        mem_preserved_below_def,
        mem_preserved_below_unfold,
        mem_preserved_refl,
        mem_preserved_trans,
        mem_preserved_mono,
        mem_preserved_of_store,
        rpn_sem_closed_def,
        rpn_sem_closed_unfold,
        rpn_sem_def,
        rpn_sem_unfold,
        rpn_sem_ind,
        rpn_sem_var,
        rpn_sem_lit,
        rpn_sem_bin,
        rpn_sem_bounds,
        rpn_sem_frame,
        horner_suffix_closed_def,
        horner_suffix_closed_unfold,
        horner_suffix_def,
        horner_suffix_unfold,
        horner_suffix_ind,
        horner_suffix_base,
        horner_suffix_step,
        horner_suffix_inv,
        horner_suffix_frame,
        horner_suffix_eq,
        horner_suffix_add,
        horner_ast_closed_def,
        horner_ast_closed_unfold,
        horner_ast_def,
        horner_ast_unfold,
        horner_ast_ind,
        horner_ast_lit,
        horner_ast_step,
        poly_parsed_def,
        poly_parsed_unfold,
        budget_cf_def,
        budget_cf_unfold,
        budget_cf_laws,
        budget_ef_def,
        budget_ef_unfold,
        budget_ef_laws,
    })
}

#[inline(never)]
fn admit_prim_or_eq(core: &mut Core, logic: LogicHashes) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let b = a.ty_bool();
    let (vp, vq) = (a.mk_fvar(0, b), a.mk_fvar(1, b));
    let p_not_p = a.mk_not(vp);
    let c_not_p = mk_c_not(&mut a, vp);
    let p_or = a.mk_or(vp, vq);
    let c_or = mk_c_or(&mut a, vp, vq);
    let pie_c = {
        let lhs = a.mk_imp(vp, vq);
        let rhs = mk_c_imp(&mut a, vp, vq);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let pne_c = a.mk_eq_typed(b, p_not_p, c_not_p);
    let em_c = mk_c_or(&mut a, vp, c_not_p);

    let mut tp = TheoryProof::new(&mut a);
    let pie = tp.ref_thm_concl(logic.prim_imp_eq, pie_c);
    let pne = tp.ref_thm_concl(logic.prim_not_eq, pne_c);
    let em = tp.ref_thm_concl(logic.excluded_middle, em_c);

    let a_por = tp.assume(p_or);
    let pie_inst = tp.inst_term(pie, vec![(0, b, p_not_p), (1, b, vq)]);
    let c_imp = tp.eq_mp(pie_inst, a_por);
    let a_p = tp.assume(vp);
    let or_from_p = tp.or_intro_l(&logic, a_p, vq);
    let imp_p = tp.disch(&logic, vp, or_from_p);

    let a_cnp = tp.assume(c_not_p);
    let pnp = tp.eq_mp_rev(pne, a_cnp);
    let q_step = tp.mp(&logic, c_imp, pnp);
    let or_from_q = tp.or_intro_r(&logic, vp, q_step);
    let imp_cnp = tp.disch(&logic, c_not_p, or_from_q);
    let d1 = tp.or_elim(&logic, em, imp_p, imp_cnp);

    let a_cor = tp.assume(c_or);
    let a_pnp = tp.assume(p_not_p);
    let cnp = tp.eq_mp(pne, a_pnp);
    let a_p2 = tp.assume(vp);
    let f_step = tp.not_elim(&logic, cnp, a_p2);
    let q_from_p = tp.false_elim(&logic, f_step, vq);
    let imp1 = tp.disch(&logic, vp, q_from_p);
    let a_q2 = tp.assume(vq);
    let imp2 = tp.disch(&logic, vq, a_q2);
    let q_of_cor = tp.or_elim(&logic, a_cor, imp1, imp2);
    let c_imp2 = tp.disch(&logic, p_not_p, q_of_cor);
    let d2 = tp.eq_mp_rev(pie_inst, c_imp2);

    let _eq = tp.deduct(d2, d1);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

#[inline(never)]
fn admit_u32_order_lemmas(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
) -> Result<(Hash, Hash, Hash), CoreError> {
    let u32_zero_le = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let va = a.mk_fvar(0, tu32);
        let z = mk_u32(&mut a, 0);
        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let r1 = pl.p_forall_elim_many(&mut tp, rs[0], &[z, va]);
        let r3 = pl.p_forall_elim(&mut tp, rs[2], va);
        let zero_add_a = tp.trans(r1, r3);
        let r4 = pl.p_forall_elim_many(&mut tp, rs[3], &[z, va]);
        let sub_c = {
            let aa = tp.arena_mut();
            let vx = aa.mk_fvar(10, tu32);
            let sub = mk_u32_op(aa, BlockAluOp::I32Sub, vx, va);
            mk_lam(aa, 10, tu32, sub)
        };
        let rw_sub = tp.rewrite_ctx(sub_c, zero_add_a);
        let rw_sub_s = tp.sym(rw_sub);
        let a_sub_a = tp.trans(rw_sub_s, r4);
        let a_le_a = pl.p_forall_elim(&mut tp, rs[34], va);
        let r23 = pl.p_forall_elim_many(&mut tp, rs[22], &[va, va]);
        let aa_le_a = pl.p_imp_elim(&mut tp, r23, a_le_a);
        let le_ctx = {
            let aa = tp.arena_mut();
            let vx = aa.mk_fvar(10, tu32);
            let le = mk_u32_le(aa, vx, va);
            mk_lam(aa, 10, tu32, le)
        };
        let rw_le = tp.rewrite_ctx(le_ctx, a_sub_a);
        let z_le_a = tp.eq_mp(rw_le, aa_le_a);
        let _fa = pl.p_forall_intro(&mut tp, 0, tu32, z_le_a);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let u32_not_lt_zero = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let va = a.mk_fvar(0, tu32);
        let z = mk_u32(&mut a, 0);
        let zle_c = {
            let le = mk_u32_le(&mut a, z, va);
            a.mk_forall(0, tu32, le)
        };
        let lt_a_0 = mk_u32_lt(&mut a, va, z);
        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let r_zle = tp.ref_thm_concl(u32_zero_le, zle_c);
        let zle = pl.p_forall_elim(&mut tp, r_zle, va);
        let a_lt = tp.assume(lt_a_0);
        let r14 = pl.p_forall_elim_many(&mut tp, rs[13], &[va, z]);
        let a_le_0 = pl.p_imp_elim(&mut tp, r14, a_lt);
        let r15 = pl.p_forall_elim_many(&mut tp, rs[14], &[va, z]);
        let both = pl.p_and_intro(&mut tp, a_le_0, zle);
        let a_eq_0 = pl.p_imp_elim(&mut tp, r15, both);
        let lt_ctx = {
            let aa = tp.arena_mut();
            let vx = aa.mk_fvar(10, tu32);
            let lt = mk_u32_lt(aa, vx, z);
            mk_lam(aa, 10, tu32, lt)
        };
        let rw = tp.rewrite_ctx(lt_ctx, a_eq_0);
        let lt00 = tp.eq_mp(rw, a_lt);
        let ev00 = admit_bridge_ax(
            &mut tp,
            WasmBridgeAxiomKind::U32AluEval {
                op_byte: BlockAluOp::I32LtU.opcode_byte(),
                a: 0,
                b: 0,
            },
        );
        let ev00_s = tp.sym(ev00);
        let z_eq_1 = tp.trans(ev00_s, lt00);
        let neq01 = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32LitNeq { a: 0, b: 1 });
        let cf = pl.p_not_elim(&mut tp, neq01, z_eq_1);
        let nlt = pl.p_not_intro(&mut tp, lt_a_0, cf);
        let _fa = pl.p_forall_intro(&mut tp, 0, tu32, nlt);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let u32_lt_succ_split = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let (vk, vn) = (a.mk_fvar(0, tu32), a.mk_fvar(1, tu32));
        let u1 = mk_u32(&mut a, 1);
        let np1 = mk_u32_add(&mut a, vn, u1);
        let lt_k_np1 = mk_u32_lt(&mut a, vk, np1);
        let k_eq_n = a.mk_eq_typed(tu32, vk, vn);
        let k_lt_n = mk_u32_lt(&mut a, vk, vn);
        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let a_lt = tp.assume(lt_k_np1);
        let r28 = pl.p_forall_elim_many(&mut tp, rs[27], &[vk, np1]);
        let le_sub = pl.p_imp_elim(&mut tp, r28, a_lt);
        let r4 = pl.p_forall_elim_many(&mut tp, rs[3], &[vn, u1]);
        let le_ctx = {
            let aa = tp.arena_mut();
            let vx = aa.mk_fvar(10, tu32);
            let le = mk_u32_le(aa, vk, vx);
            mk_lam(aa, 10, tu32, le)
        };
        let rw = tp.rewrite_ctx(le_ctx, r4);
        let k_le_n = tp.eq_mp(rw, le_sub);
        let a_eq = tp.assume(k_eq_n);
        let b1 = pl.p_or_l(&mut tp, a_eq, k_lt_n);
        let p_neq = tp.arena_mut().mk_not(k_eq_n);
        let a_neq = tp.assume(p_neq);
        let r16 = pl.p_forall_elim_many(&mut tp, rs[15], &[vk, vn]);
        let both = pl.p_and_intro(&mut tp, k_le_n, a_neq);
        let lt_kn = pl.p_imp_elim(&mut tp, r16, both);
        let b2 = pl.p_or_r(&mut tp, k_eq_n, lt_kn);
        let dis = pl.p_case_split(&mut tp, k_eq_n, b1, b2);
        let imp = pl.p_imp_intro(&mut tp, lt_k_np1, dis);
        let fa1 = pl.p_forall_intro(&mut tp, 1, tu32, imp);
        let _fa0 = pl.p_forall_intro(&mut tp, 0, tu32, fa1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok((u32_zero_le, u32_not_lt_zero, u32_lt_succ_split))
}

fn le_trans_step(
    tp: &mut TheoryProof<'_>,
    pl: &PrimLogic,
    r11: Step,
    x: TermId,
    y: TermId,
    z: TermId,
    xy: Step,
    yz: Step,
) -> Step {
    let inst = pl.p_forall_elim_many(tp, r11, &[x, y, z]);
    let both = pl.p_and_intro(tp, xy, yz);
    pl.p_imp_elim(tp, inst, both)
}

fn lt_le_trans_step(
    tp: &mut TheoryProof<'_>,
    pl: &PrimLogic,
    r12: Step,
    x: TermId,
    y: TermId,
    z: TermId,
    xy: Step,
    yz: Step,
) -> Step {
    let inst = pl.p_forall_elim_many(tp, r12, &[x, y, z]);
    let both = pl.p_and_intro(tp, xy, yz);
    pl.p_imp_elim(tp, inst, both)
}

fn alu_eval_step(tp: &mut TheoryProof<'_>, op: BlockAluOp, a: u32, b: u32) -> Step {
    admit_bridge_ax(
        tp,
        WasmBridgeAxiomKind::U32AluEval {
            op_byte: op.opcode_byte(),
            a,
            b,
        },
    )
}

fn combine_le_4bytes(tp: &mut TheoryProof<'_>, eqs: [Step; 4], m32_eq: Step, b32_eq: Step) -> Step {
    let (tu32, s8, s16, s24, or_head) = {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let sc = a.mk_const0(CONST_WASM_STEP);
        let op = mk_u32(a, BlockAluOp::I32Or.opcode_byte() as u32);
        (
            tu32,
            mk_u32(a, 8),
            mk_u32(a, 16),
            mk_u32(a, 24),
            a.mk_app(sc, op),
        )
    };
    let shl_eq = |tp: &mut TheoryProof<'_>, eq_b: Step, sh: TermId| {
        let c = {
            let aa = tp.arena_mut();
            let vx = aa.mk_fvar(20, tu32);
            let op = mk_u32_op(aa, BlockAluOp::I32Shl, vx, sh);
            mk_lam(aa, 20, tu32, op)
        };
        tp.rewrite_ctx(c, eq_b)
    };
    let p1 = shl_eq(tp, eqs[1], s8);
    let p2 = shl_eq(tp, eqs[2], s16);
    let p3 = shl_eq(tp, eqs[3], s24);
    let lo = tp.app2_eq(or_head, eqs[0], p1);
    let hi = tp.app2_eq(or_head, p2, p3);
    let full = tp.app2_eq(or_head, lo, hi);
    let t1 = tp.trans(m32_eq, full);
    let b32_s = tp.sym(b32_eq);
    tp.trans(t1, b32_s)
}

#[inline(never)]
fn admit_pack_mem_agree(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
) -> Result<(Hash, Hash), CoreError> {
    let pack_mem_agree_phi = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tb, ts, tu32) = (a.ty_bytes(), a.ty_vm_state(), a.ty_u32());
        let (vpi, vphi, vs) = (a.mk_fvar(0, tb), a.mk_fvar(1, tb), a.mk_fvar(2, ts));
        let inp = mk_c_app2(&mut a, CONST_PACK_WCHK_INPUT, vpi, vphi);
        let len_inp = mk_bytes_len(&mut a, inp);
        let len_phi = mk_bytes_len(&mut a, vphi);
        let len_pi = mk_bytes_len(&mut a, vpi);
        let (u0, u1, u2, u3, u4, u32_t, u36_t, u40_t, u24576, u24616, u16m, q2, max_i) = (
            mk_u32(&mut a, 0),
            mk_u32(&mut a, 1),
            mk_u32(&mut a, 2),
            mk_u32(&mut a, 3),
            mk_u32(&mut a, 4),
            mk_u32(&mut a, 32),
            mk_u32(&mut a, 36),
            mk_u32(&mut a, 40),
            mk_u32(&mut a, 24_576),
            mk_u32(&mut a, 24_616),
            mk_u32(&mut a, 16 * 1024 * 1024),
            mk_u32(&mut a, 0x3FFF_FFFF),
            mk_u32(&mut a, 0xFFFF_FFFC),
        );
        let va = a.mk_fvar(10, tu32);
        let vi = a.mk_fvar(11, tu32);
        let h_len_t = mk_u32_le(&mut a, len_inp, u24576);
        let h_cl_t = mk_u32_le(&mut a, len_phi, u24576);
        let h_ce_t = mk_u32_le(&mut a, len_pi, u24576);
        let h_m8_t = {
            let lt = mk_u32_lt(&mut a, va, len_inp);
            let m8 = mk_vm_mem8(&mut a, vs, va);
            let b8 = mk_bytes_get8(&mut a, inp, va);
            let eq = a.mk_eq_typed(tu32, m8, b8);
            let imp = a.mk_imp(lt, eq);
            a.mk_forall(10, tu32, imp)
        };
        let hyp_all = mk_p_and_many(&mut a, &[h_len_t, h_cl_t, h_ce_t, h_m8_t]);

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let ax_lay = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::PackWchkInputLayout);
        let ax_b32 = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::BytesGet32Le);
        let ax_m32 = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::VmMem32Le);

        let a_hyp = tp.assume(hyp_all);
        let hs = pl.p_and_split(&mut tp, a_hyp, 4);
        let (h_len, h_cl, h_ce, h_m8) = (hs[0], hs[1], hs[2], hs[3]);

        let le_24576_16m = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_576, 16 * 1024 * 1024);
        let len_le_16m = le_trans_step(&mut tp, &pl, rs[10], len_inp, u24576, u16m, h_len, le_24576_16m);
        let lay_inst = pl.p_forall_elim_many(&mut tp, ax_lay, &[vpi, vphi]);
        let lay = pl.p_imp_elim(&mut tp, lay_inst, len_le_16m);
        let lays = pl.p_and_split(&mut tp, lay, 5);
        let (eq_len, eq_hdr_cl, eq_hdr_ce, fa_phi_b8) = (lays[0], lays[1], lays[2], lays[3]);

        let off_cert = mk_u32_add(tp.arena_mut(), u40_t, len_phi);
        let le_24576_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_576, 0x3FFF_FFFF);
        let le_40_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 40, 0x3FFF_FFFF);
        let le_4_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 4, 0x3FFF_FFFF);
        let cl_le_q2 = le_trans_step(&mut tp, &pl, rs[10], len_phi, u24576, q2, h_cl, le_24576_q2);
        let ce_le_q2 = le_trans_step(&mut tp, &pl, rs[10], len_pi, u24576, q2, h_ce, le_24576_q2);

        let r22_40 = pl.p_forall_elim_many(&mut tp, rs[21], &[u40_t, len_phi]);
        let h_40_cl = pl.p_and_intro(&mut tp, le_40_q2, cl_le_q2);
        let le_40_off = pl.p_imp_elim(&mut tp, r22_40, h_40_cl);

        let r18_off = pl.p_forall_elim_many(&mut tp, rs[17], &[len_phi, u24576, u40_t]);
        let h_r18 = pl.p_and_many(&mut tp, &[h_cl, le_24576_q2, le_40_q2]);
        let cl40_le = pl.p_imp_elim(&mut tp, r18_off, h_r18);
        let r1_40 = pl.p_forall_elim_many(&mut tp, rs[0], &[u40_t, len_phi]);
        let r1_40_s = tp.sym(r1_40);
        let eq_24616 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 24_576, 40);
        let off_le_24616 = {
            let ctx1 = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let rhs = mk_u32_add(aa, u24576, u40_t);
                let le = mk_u32_le(aa, vx, rhs);
                mk_lam(aa, 20, tu32, le)
            };
            let rw1 = tp.rewrite_ctx(ctx1, r1_40_s);
            let s1 = tp.eq_mp(rw1, cl40_le);
            let ctx2 = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let le = mk_u32_le(aa, off_cert, vx);
                mk_lam(aa, 20, tu32, le)
            };
            let rw2 = tp.rewrite_ctx(ctx2, eq_24616);
            tp.eq_mp(rw2, s1)
        };
        let le_24616_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_616, 0x3FFF_FFFF);
        let off_le_q2 = le_trans_step(&mut tp, &pl, rs[10], off_cert, u24616, q2, off_le_24616, le_24616_q2);

        let r22_off = pl.p_forall_elim_many(&mut tp, rs[21], &[off_cert, len_pi]);
        let h_off_ce = pl.p_and_intro(&mut tp, off_le_q2, ce_le_q2);
        let off_le_sum = pl.p_imp_elim(&mut tp, r22_off, h_off_ce);
        let eq_len_s = tp.sym(eq_len);
        let off_le_len = {
            let ctx = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let le = mk_u32_le(aa, off_cert, vx);
                mk_lam(aa, 20, tu32, le)
            };
            let rw = tp.rewrite_ctx(ctx, eq_len_s);
            tp.eq_mp(rw, off_le_sum)
        };
        let le_40_len = le_trans_step(&mut tp, &pl, rs[10], u40_t, off_cert, len_inp, le_40_off, off_le_len);

        // MEM32 s 32 = len_phi and MEM32 s 36 = len_pi
        let prove_hdr_word = |tp: &mut TheoryProof<'_>, base_val: u32, addr_t: TermId, eq_hdr: Step| -> Step {
            let mut eqs = [le_40_len; 4];
            let ds = [u0, u1, u2, u3];
            for k in 0..4 {
                let d = k as u32;
                let lt_c = alu_eval_step(tp, BlockAluOp::I32LtU, base_val + d, 40);
                let l_kd = mk_u32(tp.arena_mut(), base_val + d);
                let lt_len = lt_le_trans_step(tp, &pl, rs[11], l_kd, u40_t, len_inp, lt_c, le_40_len);
                let (addr_k, lt_k) = if d == 0 {
                    (addr_t, lt_len)
                } else {
                    let eq_d = alu_eval_step(tp, BlockAluOp::I32Add, base_val, d);
                    let eq_d_s = tp.sym(eq_d);
                    let ctx = {
                        let aa = tp.arena_mut();
                        let vx = aa.mk_fvar(20, tu32);
                        let lt = mk_u32_lt(aa, vx, len_inp);
                        mk_lam(aa, 20, tu32, lt)
                    };
                    let rw = tp.rewrite_ctx(ctx, eq_d_s);
                    let ak = mk_u32_add(tp.arena_mut(), addr_t, ds[k]);
                    (ak, tp.eq_mp(rw, lt_len))
                };
                let imp_k = pl.p_forall_elim(tp, h_m8, addr_k);
                eqs[k] = pl.p_imp_elim(tp, imp_k, lt_k);
            }
            let addr_le_max = alu_eval_step(tp, BlockAluOp::I32LeU, base_val, 0xFFFF_FFFC);
            let m32_inst = pl.p_forall_elim_many(tp, ax_m32, &[vs, addr_t]);
            let m32_eq = pl.p_imp_elim(tp, m32_inst, addr_le_max);
            let b32_inst = pl.p_forall_elim_many(tp, ax_b32, &[inp, addr_t]);
            let b32_eq = pl.p_imp_elim(tp, b32_inst, addr_le_max);
            let word_eq = combine_le_4bytes(tp, eqs, m32_eq, b32_eq);
            tp.trans(word_eq, eq_hdr)
        };
        let mem32_32 = prove_hdr_word(&mut tp, 32, u32_t, eq_hdr_cl);
        let mem32_36 = prove_hdr_word(&mut tp, 36, u36_t, eq_hdr_ce);

        // ∀i. i < len_phi ==> MEM8 s (40 + i) = GET8 phi i
        let fa_mem8_phi = {
            let i_lt_cl_t = mk_u32_lt(tp.arena_mut(), vi, len_phi);
            let a_lt = tp.assume(i_lt_cl_t);
            let r34 = pl.p_forall_elim_many(&mut tp, rs[33], &[u40_t, len_phi, vi]);
            let h34 = pl.p_and_many(&mut tp, &[le_40_q2, cl_le_q2, a_lt]);
            let c34 = pl.p_imp_elim(&mut tp, r34, h34);
            let lt_40i_off = pl.p_and_l(&mut tp, c34);
            let a40i = mk_u32_add(tp.arena_mut(), u40_t, vi);
            let lt_40i_len = lt_le_trans_step(&mut tp, &pl, rs[11], a40i, off_cert, len_inp, lt_40i_off, off_le_len);
            let m8_imp = pl.p_forall_elim(&mut tp, h_m8, a40i);
            let m8_eq = pl.p_imp_elim(&mut tp, m8_imp, lt_40i_len);
            let phi_imp = pl.p_forall_elim(&mut tp, fa_phi_b8, vi);
            let phi_eq = pl.p_imp_elim(&mut tp, phi_imp, a_lt);
            let eq = tp.trans(m8_eq, phi_eq);
            let imp = pl.p_imp_intro(&mut tp, i_lt_cl_t, eq);
            pl.p_forall_intro(&mut tp, 11, tu32, imp)
        };

        // ∀i. (i <= q2 /\ i + 4 <= len_phi) ==> MEM32 s (40 + i) = GET32 phi i
        let fa_mem32_phi = {
            let i4 = mk_u32_add(tp.arena_mut(), vi, u4);
            let i_le_q2_t = mk_u32_le(tp.arena_mut(), vi, q2);
            let i4_le_cl_t = mk_u32_le(tp.arena_mut(), i4, len_phi);
            let hyp_i_t = tp.arena_mut().mk_and(i_le_q2_t, i4_le_cl_t);
            let a_hi = tp.assume(hyp_i_t);
            let i_le_q2 = pl.p_and_l(&mut tp, a_hi);
            let i4_le_cl = pl.p_and_r(&mut tp, a_hi);

            let a40i = mk_u32_add(tp.arena_mut(), u40_t, vi);
            let r22_i4 = pl.p_forall_elim_many(&mut tp, rs[21], &[vi, u4]);
            let h_i4 = pl.p_and_intro(&mut tp, i_le_q2, le_4_q2);
            let i_le_i4 = pl.p_imp_elim(&mut tp, r22_i4, h_i4);
            let i_le_cl = le_trans_step(&mut tp, &pl, rs[10], vi, i4, len_phi, i_le_i4, i4_le_cl);
            let i_le_24576 = le_trans_step(&mut tp, &pl, rs[10], vi, len_phi, u24576, i_le_cl, h_cl);
            let le_24576_max = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_576, 0xFFFF_FFFC);
            let i_le_max = le_trans_step(&mut tp, &pl, rs[10], vi, u24576, max_i, i_le_24576, le_24576_max);

            let r18_40i = pl.p_forall_elim_many(&mut tp, rs[17], &[vi, u24576, u40_t]);
            let h_40i = pl.p_and_many(&mut tp, &[i_le_24576, le_24576_q2, le_40_q2]);
            let i40_le = pl.p_imp_elim(&mut tp, r18_40i, h_40i);
            let r1_40i = pl.p_forall_elim_many(&mut tp, rs[0], &[u40_t, vi]);
            let r1_40i_s = tp.sym(r1_40i);
            let a40i_le_24616 = {
                let ctx1 = {
                    let aa = tp.arena_mut();
                    let vx = aa.mk_fvar(20, tu32);
                    let rhs = mk_u32_add(aa, u24576, u40_t);
                    let le = mk_u32_le(aa, vx, rhs);
                    mk_lam(aa, 20, tu32, le)
                };
                let rw1 = tp.rewrite_ctx(ctx1, r1_40i_s);
                let s1 = tp.eq_mp(rw1, i40_le);
                let ctx2 = {
                    let aa = tp.arena_mut();
                    let vx = aa.mk_fvar(20, tu32);
                    let le = mk_u32_le(aa, a40i, vx);
                    mk_lam(aa, 20, tu32, le)
                };
                let rw2 = tp.rewrite_ctx(ctx2, eq_24616);
                tp.eq_mp(rw2, s1)
            };
            let le_24616_max = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_616, 0xFFFF_FFFC);
            let a40i_le_max = le_trans_step(&mut tp, &pl, rs[10], a40i, u24616, max_i, a40i_le_24616, le_24616_max);

            let ds = [u0, u1, u2, u3];
            let mut eqs = [i_le_max; 4];
            for k in 0..4 {
                let d_t = ds[k];
                let d_lt_4 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, k as u32, 4);
                let r34_id = pl.p_forall_elim_many(&mut tp, rs[33], &[vi, u4, d_t]);
                let h_id = pl.p_and_many(&mut tp, &[i_le_q2, le_4_q2, d_lt_4]);
                let c_id = pl.p_imp_elim(&mut tp, r34_id, h_id);
                let id_lt_i4 = pl.p_and_l(&mut tp, c_id);
                let id = mk_u32_add(tp.arena_mut(), vi, d_t);
                let id_lt_cl = lt_le_trans_step(&mut tp, &pl, rs[11], id, i4, len_phi, id_lt_i4, i4_le_cl);
                let imp_40 = pl.p_forall_elim(&mut tp, fa_mem8_phi, id);
                let eq_40_id = pl.p_imp_elim(&mut tp, imp_40, id_lt_cl);
                if k == 0 {
                    let r3_i = pl.p_forall_elim(&mut tp, rs[2], vi);
                    let ctx = {
                        let aa = tp.arena_mut();
                        let vx = aa.mk_fvar(20, tu32);
                        let addr = mk_u32_add(aa, u40_t, vx);
                        let lhs = mk_vm_mem8(aa, vs, addr);
                        let rhs = mk_bytes_get8(aa, vphi, vx);
                        let eq = aa.mk_eq_typed(tu32, lhs, rhs);
                        mk_lam(aa, 20, tu32, eq)
                    };
                    let rw = tp.rewrite_ctx(ctx, r3_i);
                    eqs[0] = tp.eq_mp(rw, eq_40_id);
                } else {
                    let r2 = pl.p_forall_elim_many(&mut tp, rs[1], &[u40_t, vi, d_t]);
                    let r2_s = tp.sym(r2);
                    let ctx = {
                        let aa = tp.arena_mut();
                        let vx = aa.mk_fvar(20, tu32);
                        let lhs = mk_vm_mem8(aa, vs, vx);
                        let rhs = mk_bytes_get8(aa, vphi, id);
                        let eq = aa.mk_eq_typed(tu32, lhs, rhs);
                        mk_lam(aa, 20, tu32, eq)
                    };
                    let rw = tp.rewrite_ctx(ctx, r2_s);
                    eqs[k] = tp.eq_mp(rw, eq_40_id);
                }
            }
            let m32_inst = pl.p_forall_elim_many(&mut tp, ax_m32, &[vs, a40i]);
            let m32_eq = pl.p_imp_elim(&mut tp, m32_inst, a40i_le_max);
            let b32_inst = pl.p_forall_elim_many(&mut tp, ax_b32, &[vphi, vi]);
            let b32_eq = pl.p_imp_elim(&mut tp, b32_inst, i_le_max);
            let word_eq = combine_le_4bytes(&mut tp, eqs, m32_eq, b32_eq);
            let imp = pl.p_imp_intro(&mut tp, hyp_i_t, word_eq);
            pl.p_forall_intro(&mut tp, 11, tu32, imp)
        };

        let body = pl.p_and_many(&mut tp, &[eq_len, mem32_32, mem32_36, fa_mem8_phi, fa_mem32_phi]);
        let imp = pl.p_imp_intro(&mut tp, hyp_all, body);
        let f2 = pl.p_forall_intro(&mut tp, 2, ts, imp);
        let f1 = pl.p_forall_intro(&mut tp, 1, tb, f2);
        let _f0 = pl.p_forall_intro(&mut tp, 0, tb, f1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let pack_mem_agree_cert = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tb, ts, tu32) = (a.ty_bytes(), a.ty_vm_state(), a.ty_u32());
        let (vpi, vphi, vs) = (a.mk_fvar(0, tb), a.mk_fvar(1, tb), a.mk_fvar(2, ts));
        let inp = mk_c_app2(&mut a, CONST_PACK_WCHK_INPUT, vpi, vphi);
        let len_inp = mk_bytes_len(&mut a, inp);
        let len_phi = mk_bytes_len(&mut a, vphi);
        let len_pi = mk_bytes_len(&mut a, vpi);
        let (u0, u1, u2, u3, u4, u40_t, u24576, u24616, u49192, u16m, q2, max_i) = (
            mk_u32(&mut a, 0),
            mk_u32(&mut a, 1),
            mk_u32(&mut a, 2),
            mk_u32(&mut a, 3),
            mk_u32(&mut a, 4),
            mk_u32(&mut a, 40),
            mk_u32(&mut a, 24_576),
            mk_u32(&mut a, 24_616),
            mk_u32(&mut a, 49_192),
            mk_u32(&mut a, 16 * 1024 * 1024),
            mk_u32(&mut a, 0x3FFF_FFFF),
            mk_u32(&mut a, 0xFFFF_FFFC),
        );
        let va = a.mk_fvar(10, tu32);
        let vj = a.mk_fvar(11, tu32);
        let h_len_t = mk_u32_le(&mut a, len_inp, u24576);
        let h_cl_t = mk_u32_le(&mut a, len_phi, u24576);
        let h_ce_t = mk_u32_le(&mut a, len_pi, u24576);
        let h_m8_t = {
            let lt = mk_u32_lt(&mut a, va, len_inp);
            let m8 = mk_vm_mem8(&mut a, vs, va);
            let b8 = mk_bytes_get8(&mut a, inp, va);
            let eq = a.mk_eq_typed(tu32, m8, b8);
            let imp = a.mk_imp(lt, eq);
            a.mk_forall(10, tu32, imp)
        };
        let hyp_all = mk_p_and_many(&mut a, &[h_len_t, h_cl_t, h_ce_t, h_m8_t]);

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let ax_lay = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::PackWchkInputLayout);
        let ax_b32 = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::BytesGet32Le);
        let ax_m32 = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::VmMem32Le);

        let a_hyp = tp.assume(hyp_all);
        let hs = pl.p_and_split(&mut tp, a_hyp, 4);
        let (h_len, h_cl, h_ce, h_m8) = (hs[0], hs[1], hs[2], hs[3]);

        let le_24576_16m = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_576, 16 * 1024 * 1024);
        let len_le_16m = le_trans_step(&mut tp, &pl, rs[10], len_inp, u24576, u16m, h_len, le_24576_16m);
        let lay_inst = pl.p_forall_elim_many(&mut tp, ax_lay, &[vpi, vphi]);
        let lay = pl.p_imp_elim(&mut tp, lay_inst, len_le_16m);
        let lays = pl.p_and_split(&mut tp, lay, 5);
        let (eq_len, fa_pi_b8) = (lays[0], lays[4]);

        let off_cert = mk_u32_add(tp.arena_mut(), u40_t, len_phi);
        let le_24576_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_576, 0x3FFF_FFFF);
        let le_40_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 40, 0x3FFF_FFFF);
        let le_4_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 4, 0x3FFF_FFFF);
        let le_24616_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_616, 0x3FFF_FFFF);
        let ce_le_q2 = le_trans_step(&mut tp, &pl, rs[10], len_pi, u24576, q2, h_ce, le_24576_q2);

        let r18_off = pl.p_forall_elim_many(&mut tp, rs[17], &[len_phi, u24576, u40_t]);
        let h_r18 = pl.p_and_many(&mut tp, &[h_cl, le_24576_q2, le_40_q2]);
        let cl40_le = pl.p_imp_elim(&mut tp, r18_off, h_r18);
        let r1_40 = pl.p_forall_elim_many(&mut tp, rs[0], &[u40_t, len_phi]);
        let r1_40_s = tp.sym(r1_40);
        let eq_24616 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 24_576, 40);
        let off_le_24616 = {
            let ctx1 = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let rhs = mk_u32_add(aa, u24576, u40_t);
                let le = mk_u32_le(aa, vx, rhs);
                mk_lam(aa, 20, tu32, le)
            };
            let rw1 = tp.rewrite_ctx(ctx1, r1_40_s);
            let s1 = tp.eq_mp(rw1, cl40_le);
            let ctx2 = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let le = mk_u32_le(aa, off_cert, vx);
                mk_lam(aa, 20, tu32, le)
            };
            let rw2 = tp.rewrite_ctx(ctx2, eq_24616);
            tp.eq_mp(rw2, s1)
        };
        let off_le_q2 = le_trans_step(&mut tp, &pl, rs[10], off_cert, u24616, q2, off_le_24616, le_24616_q2);

        let j4 = mk_u32_add(tp.arena_mut(), vj, u4);
        let j_le_q2_t = mk_u32_le(tp.arena_mut(), vj, q2);
        let j4_le_ce_t = mk_u32_le(tp.arena_mut(), j4, len_pi);
        let hyp_j_t = tp.arena_mut().mk_and(j_le_q2_t, j4_le_ce_t);
        let a_hj = tp.assume(hyp_j_t);
        let j_le_q2 = pl.p_and_l(&mut tp, a_hj);
        let j4_le_ce = pl.p_and_r(&mut tp, a_hj);

        let r22_j4 = pl.p_forall_elim_many(&mut tp, rs[21], &[vj, u4]);
        let h_j4 = pl.p_and_intro(&mut tp, j_le_q2, le_4_q2);
        let j_le_j4 = pl.p_imp_elim(&mut tp, r22_j4, h_j4);
        let j_le_ce = le_trans_step(&mut tp, &pl, rs[10], vj, j4, len_pi, j_le_j4, j4_le_ce);
        let j_le_24576 = le_trans_step(&mut tp, &pl, rs[10], vj, len_pi, u24576, j_le_ce, h_ce);
        let le_24576_max = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 24_576, 0xFFFF_FFFC);
        let j_le_max = le_trans_step(&mut tp, &pl, rs[10], vj, u24576, max_i, j_le_24576, le_24576_max);

        let addr_j = mk_u32_add(tp.arena_mut(), off_cert, vj);
        let off_plus_24 = mk_u32_add(tp.arena_mut(), off_cert, u24576);
        let r18_oj1 = pl.p_forall_elim_many(&mut tp, rs[17], &[vj, u24576, off_cert]);
        let h_oj1 = pl.p_and_many(&mut tp, &[j_le_24576, le_24576_q2, off_le_q2]);
        let j_off_le = pl.p_imp_elim(&mut tp, r18_oj1, h_oj1);
        let r1_oj = pl.p_forall_elim_many(&mut tp, rs[0], &[off_cert, vj]);
        let r1_oj_s = tp.sym(r1_oj);
        let r1_24_off = pl.p_forall_elim_many(&mut tp, rs[0], &[u24576, off_cert]);
        let oj_le_off24 = {
            let ctx1 = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let rhs = mk_u32_add(aa, u24576, off_cert);
                let le = mk_u32_le(aa, vx, rhs);
                mk_lam(aa, 20, tu32, le)
            };
            let rw1 = tp.rewrite_ctx(ctx1, r1_oj_s);
            let s1 = tp.eq_mp(rw1, j_off_le);
            let ctx2 = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let le = mk_u32_le(aa, addr_j, vx);
                mk_lam(aa, 20, tu32, le)
            };
            let rw2 = tp.rewrite_ctx(ctx2, r1_24_off);
            tp.eq_mp(rw2, s1)
        };
        let r18_oj2 = pl.p_forall_elim_many(&mut tp, rs[17], &[off_cert, u24616, u24576]);
        let h_oj2 = pl.p_and_many(&mut tp, &[off_le_24616, le_24616_q2, le_24576_q2]);
        let off24_le = pl.p_imp_elim(&mut tp, r18_oj2, h_oj2);
        let eq_49192 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 24_616, 24_576);
        let off24_le_49192 = {
            let ctx = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let le = mk_u32_le(aa, off_plus_24, vx);
                mk_lam(aa, 20, tu32, le)
            };
            let rw = tp.rewrite_ctx(ctx, eq_49192);
            tp.eq_mp(rw, off24_le)
        };
        let oj_le_49192 = le_trans_step(&mut tp, &pl, rs[10], addr_j, off_plus_24, u49192, oj_le_off24, off24_le_49192);
        let le_49192_max = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 49_192, 0xFFFF_FFFC);
        let oj_le_max = le_trans_step(&mut tp, &pl, rs[10], addr_j, u49192, max_i, oj_le_49192, le_49192_max);

        let eq_len_s = tp.sym(eq_len);
        let ds = [u0, u1, u2, u3];
        let mut eqs = [oj_le_max; 4];
        for k in 0..4 {
            let d_t = ds[k];
            let d_lt_4 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, k as u32, 4);
            let r34_jd = pl.p_forall_elim_many(&mut tp, rs[33], &[vj, u4, d_t]);
            let h_jd = pl.p_and_many(&mut tp, &[j_le_q2, le_4_q2, d_lt_4]);
            let c_jd = pl.p_imp_elim(&mut tp, r34_jd, h_jd);
            let jd_lt_j4 = pl.p_and_l(&mut tp, c_jd);
            let jd = mk_u32_add(tp.arena_mut(), vj, d_t);
            let jd_lt_ce = lt_le_trans_step(&mut tp, &pl, rs[11], jd, j4, len_pi, jd_lt_j4, j4_le_ce);

            let r34_ojd = pl.p_forall_elim_many(&mut tp, rs[33], &[off_cert, len_pi, jd]);
            let h_ojd = pl.p_and_many(&mut tp, &[off_le_q2, ce_le_q2, jd_lt_ce]);
            let c_ojd = pl.p_imp_elim(&mut tp, r34_ojd, h_ojd);
            let ojd_lt_sum = pl.p_and_l(&mut tp, c_ojd);
            let ojd = mk_u32_add(tp.arena_mut(), off_cert, jd);
            let ojd_lt_len = {
                let ctx = {
                    let aa = tp.arena_mut();
                    let vx = aa.mk_fvar(20, tu32);
                    let lt = mk_u32_lt(aa, ojd, vx);
                    mk_lam(aa, 20, tu32, lt)
                };
                let rw = tp.rewrite_ctx(ctx, eq_len_s);
                tp.eq_mp(rw, ojd_lt_sum)
            };
            let m8_imp = pl.p_forall_elim(&mut tp, h_m8, ojd);
            let m8_eq = pl.p_imp_elim(&mut tp, m8_imp, ojd_lt_len);
            let pi_imp = pl.p_forall_elim(&mut tp, fa_pi_b8, jd);
            let pi_eq = pl.p_imp_elim(&mut tp, pi_imp, jd_lt_ce);
            let eq_ojd = tp.trans(m8_eq, pi_eq);
            if k == 0 {
                let r3_j = pl.p_forall_elim(&mut tp, rs[2], vj);
                let ctx = {
                    let aa = tp.arena_mut();
                    let vx = aa.mk_fvar(20, tu32);
                    let addr = mk_u32_add(aa, off_cert, vx);
                    let lhs = mk_vm_mem8(aa, vs, addr);
                    let rhs = mk_bytes_get8(aa, vpi, vx);
                    let eq = aa.mk_eq_typed(tu32, lhs, rhs);
                    mk_lam(aa, 20, tu32, eq)
                };
                let rw = tp.rewrite_ctx(ctx, r3_j);
                eqs[0] = tp.eq_mp(rw, eq_ojd);
            } else {
                let r2 = pl.p_forall_elim_many(&mut tp, rs[1], &[off_cert, vj, d_t]);
                let r2_s = tp.sym(r2);
                let ctx = {
                    let aa = tp.arena_mut();
                    let vx = aa.mk_fvar(20, tu32);
                    let lhs = mk_vm_mem8(aa, vs, vx);
                    let rhs = mk_bytes_get8(aa, vpi, jd);
                    let eq = aa.mk_eq_typed(tu32, lhs, rhs);
                    mk_lam(aa, 20, tu32, eq)
                };
                let rw = tp.rewrite_ctx(ctx, r2_s);
                eqs[k] = tp.eq_mp(rw, eq_ojd);
            }
        }
        let m32_inst = pl.p_forall_elim_many(&mut tp, ax_m32, &[vs, addr_j]);
        let m32_eq = pl.p_imp_elim(&mut tp, m32_inst, oj_le_max);
        let b32_inst = pl.p_forall_elim_many(&mut tp, ax_b32, &[vpi, vj]);
        let b32_eq = pl.p_imp_elim(&mut tp, b32_inst, j_le_max);
        let word_eq = combine_le_4bytes(&mut tp, eqs, m32_eq, b32_eq);
        let imp_j = pl.p_imp_intro(&mut tp, hyp_j_t, word_eq);
        let fa_j = pl.p_forall_intro(&mut tp, 11, tu32, imp_j);
        let imp = pl.p_imp_intro(&mut tp, hyp_all, fa_j);
        let f2 = pl.p_forall_intro(&mut tp, 2, ts, imp);
        let f1 = pl.p_forall_intro(&mut tp, 1, tb, f2);
        let _f0 = pl.p_forall_intro(&mut tp, 0, tb, f1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok((pack_mem_agree_phi, pack_mem_agree_cert))
}

#[inline(never)]
fn admit_mem_preserved_theory(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash), CoreError> {
    let build_rhs = |a: &mut HolArena| {
        let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
        let (s1, s0, lim) = (a.mk_fvar(0, ts), a.mk_fvar(1, ts), a.mk_fvar(2, tu32));
        let body = mk_mem_preserved_below_body(a, s1, s0, lim);
        mk_lam_many(a, &[(0, ts), (1, ts), (2, tu32)], body)
    };
    let def_h = admit_or_reuse_def_const(core, C_MEM_PRESERVED_BELOW, 0, register_detvm_sem_sigs, build_rhs)?;
    let unfold_h = admit_unfold_eq(
        core,
        C_MEM_PRESERVED_BELOW,
        0,
        def_h,
        |a| vec![a.ty_vm_state(), a.ty_vm_state(), a.ty_u32()],
        register_detvm_sem_sigs,
        build_rhs,
    )?;

    let mk_unf_concl = |a: &mut HolArena| {
        let (ts, tu32, b) = (a.ty_vm_state(), a.ty_u32(), a.ty_bool());
        let (s1, s0, lim) = (a.mk_fvar(0, ts), a.mk_fvar(1, ts), a.mk_fvar(2, tu32));
        let lhs = mk_mem_preserved_below_app(a, s1, s0, lim);
        let rhs = mk_mem_preserved_below_body(a, s1, s0, lim);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let refl_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
        let (vs, vlim, va) = (a.mk_fvar(0, ts), a.mk_fvar(1, tu32), a.mk_fvar(10, tu32));
        let unf_c = mk_unf_concl(&mut a);
        let g8 = mk_u32_lt(&mut a, va, vlim);
        let u4 = mk_u32(&mut a, 4);
        let a4 = mk_u32_add(&mut a, va, u4);
        let le32 = mk_u32_le(&mut a, a4, vlim);
        let g32 = mk_c_and(&mut a, g8, le32);
        let m8 = mk_vm_mem8(&mut a, vs, va);
        let m32 = mk_vm_mem32(&mut a, vs, va);
        let mut tp = TheoryProof::new(&mut a);
        let r_unf = tp.ref_thm_concl(unfold_h, unf_c);
        let u = tp.inst_term(r_unf, vec![(0, ts, vs), (1, ts, vs), (2, tu32, vlim)]);
        let r8 = tp.refl(m8);
        let i8 = tp.disch(&logic, g8, r8);
        let d8 = tp.forall_intro(&logic, 10, tu32, i8);
        let r32 = tp.refl(m32);
        let i32 = tp.disch(&logic, g32, r32);
        let d32 = tp.forall_intro(&logic, 10, tu32, i32);
        let both = tp.conj(&logic, d8, d32);
        let goal = tp.eq_mp_rev(u, both);
        let _fa = tp.forall_intro_many(&logic, &[(0, ts), (1, tu32)], goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let trans_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
        let (s2, s1, s0, vlim, va) = (
            a.mk_fvar(0, ts),
            a.mk_fvar(1, ts),
            a.mk_fvar(2, ts),
            a.mk_fvar(3, tu32),
            a.mk_fvar(10, tu32),
        );
        let unf_c = mk_unf_concl(&mut a);
        let p21 = mk_mem_preserved_below_app(&mut a, s2, s1, vlim);
        let p10 = mk_mem_preserved_below_app(&mut a, s1, s0, vlim);
        let hyp = mk_c_and(&mut a, p21, p10);
        let g8 = mk_u32_lt(&mut a, va, vlim);
        let u4 = mk_u32(&mut a, 4);
        let a4 = mk_u32_add(&mut a, va, u4);
        let le32 = mk_u32_le(&mut a, a4, vlim);
        let g32 = mk_c_and(&mut a, g8, le32);

        let mut tp = TheoryProof::new(&mut a);
        let r_unf = tp.ref_thm_concl(unfold_h, unf_c);
        let a_h = tp.assume(hyp);
        let u21 = tp.inst_term(r_unf, vec![(0, ts, s2), (1, ts, s1), (2, tu32, vlim)]);
        let hl = tp.conj_l(&logic, a_h);
        let h21 = tp.eq_mp(u21, hl);
        let u10 = tp.inst_term(r_unf, vec![(0, ts, s1), (1, ts, s0), (2, tu32, vlim)]);
        let hr = tp.conj_r(&logic, a_h);
        let h10 = tp.eq_mp(u10, hr);

        let a_g8 = tp.assume(g8);
        let h21_l = tp.conj_l(&logic, h21);
        let h21_la = tp.forall_elim(&logic, h21_l, va);
        let e8_21 = tp.mp(&logic, h21_la, a_g8);
        let h10_l = tp.conj_l(&logic, h10);
        let h10_la = tp.forall_elim(&logic, h10_l, va);
        let e8_10 = tp.mp(&logic, h10_la, a_g8);
        let e8 = tp.trans(e8_21, e8_10);
        let i8 = tp.disch(&logic, g8, e8);
        let d8 = tp.forall_intro(&logic, 10, tu32, i8);

        let a_g32 = tp.assume(g32);
        let h21_r = tp.conj_r(&logic, h21);
        let h21_ra = tp.forall_elim(&logic, h21_r, va);
        let e32_21 = tp.mp(&logic, h21_ra, a_g32);
        let h10_r = tp.conj_r(&logic, h10);
        let h10_ra = tp.forall_elim(&logic, h10_r, va);
        let e32_10 = tp.mp(&logic, h10_ra, a_g32);
        let e32 = tp.trans(e32_21, e32_10);
        let i32 = tp.disch(&logic, g32, e32);
        let d32 = tp.forall_intro(&logic, 10, tu32, i32);

        let u20 = tp.inst_term(r_unf, vec![(0, ts, s2), (1, ts, s0), (2, tu32, vlim)]);
        let both = tp.conj(&logic, d8, d32);
        let goal = tp.eq_mp_rev(u20, both);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(&logic, &[(0, ts), (1, ts), (2, ts), (3, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let mono_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
        let (s1, s0, l1, l2, va) = (
            a.mk_fvar(0, ts),
            a.mk_fvar(1, ts),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(10, tu32),
        );
        let unf_c = mk_unf_concl(&mut a);
        let le_12 = mk_u32_le(&mut a, l1, l2);
        let p2 = mk_mem_preserved_below_app(&mut a, s1, s0, l2);
        let hyp = mk_c_and(&mut a, le_12, p2);
        let g8 = mk_u32_lt(&mut a, va, l1);
        let u4 = mk_u32(&mut a, 4);
        let a4 = mk_u32_add(&mut a, va, u4);
        let le32 = mk_u32_le(&mut a, a4, l1);
        let g32 = mk_c_and(&mut a, g8, le32);

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let r_unf = tp.ref_thm_concl(unfold_h, unf_c);

        let a_h = tp.assume(hyp);
        let h_le = tp.conj_l(&logic, a_h);
        let u2 = tp.inst_term(r_unf, vec![(0, ts, s1), (1, ts, s0), (2, tu32, l2)]);
        let hr = tp.conj_r(&logic, a_h);
        let h_p2 = tp.eq_mp(u2, hr);

        let a_g8 = tp.assume(g8);
        let lt2 = lt_le_trans_step(&mut tp, &pl, rs[11], va, l1, l2, a_g8, h_le);
        let p2_l = tp.conj_l(&logic, h_p2);
        let p2_la = tp.forall_elim(&logic, p2_l, va);
        let e8 = tp.mp(&logic, p2_la, lt2);
        let i8 = tp.disch(&logic, g8, e8);
        let d8 = tp.forall_intro(&logic, 10, tu32, i8);

        let a_g32 = tp.assume(g32);
        let g32_lt = tp.conj_l(&logic, a_g32);
        let g32_le = tp.conj_r(&logic, a_g32);
        let lt2_b = lt_le_trans_step(&mut tp, &pl, rs[11], va, l1, l2, g32_lt, h_le);
        let le2_b = le_trans_step(&mut tp, &pl, rs[10], a4, l1, l2, g32_le, h_le);
        let g32_2 = tp.conj(&logic, lt2_b, le2_b);
        let p2_r = tp.conj_r(&logic, h_p2);
        let p2_ra = tp.forall_elim(&logic, p2_r, va);
        let e32 = tp.mp(&logic, p2_ra, g32_2);
        let i32 = tp.disch(&logic, g32, e32);
        let d32 = tp.forall_intro(&logic, 10, tu32, i32);

        let u1 = tp.inst_term(r_unf, vec![(0, ts, s1), (1, ts, s0), (2, tu32, l1)]);
        let both = tp.conj(&logic, d8, d32);
        let goal = tp.eq_mp_rev(u1, both);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(&logic, &[(0, ts), (1, ts), (2, tu32), (3, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // of_store: `∀s1 s0 ea. ea <= 0x3FFF_FFFF /\ store_frame8 /\ store_frame32 ==> C_MEM_PRESERVED_BELOW s1 s0 ea`
    let of_store_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (ts, tu32) = (a.ty_vm_state(), a.ty_u32());
        let (s1, s0, vea, va) = (
            a.mk_fvar(0, ts),
            a.mk_fvar(1, ts),
            a.mk_fvar(2, tu32),
            a.mk_fvar(10, tu32),
        );
        let unf_c = mk_unf_concl(&mut a);
        let u4 = mk_u32(&mut a, 4);
        let q2 = mk_u32(&mut a, 0x3FFF_FFFF);
        let ea4 = mk_u32_add(&mut a, vea, u4);
        let lt_ea = mk_u32_lt(&mut a, va, vea);
        let ge_ea4 = mk_u32_le(&mut a, ea4, va);
        let diff = mk_u32_op(&mut a, BlockAluOp::I32Sub, vea, va);
        let gap4 = mk_u32_le(&mut a, u4, diff);
        let eq8 = {
            let l = mk_vm_mem8(&mut a, s1, va);
            let r = mk_vm_mem8(&mut a, s0, va);
            a.mk_eq_typed(tu32, l, r)
        };
        let eq32 = {
            let l = mk_vm_mem32(&mut a, s1, va);
            let r = mk_vm_mem32(&mut a, s0, va);
            a.mk_eq_typed(tu32, l, r)
        };
        let h_f8_t = {
            let dis = a.mk_or(lt_ea, ge_ea4);
            let imp = a.mk_imp(dis, eq8);
            a.mk_forall(10, tu32, imp)
        };
        let h_f32_t = {
            let conj = a.mk_and(lt_ea, gap4);
            let dis = a.mk_or(conj, ge_ea4);
            let imp = a.mk_imp(dis, eq32);
            a.mk_forall(10, tu32, imp)
        };
        let h_ea_q2_t = mk_u32_le(&mut a, vea, q2);
        let hyp = mk_p_and_many(&mut a, &[h_ea_q2_t, h_f8_t, h_f32_t]);
        let a4 = mk_u32_add(&mut a, va, u4);
        let le32 = mk_u32_le(&mut a, a4, vea);
        let g32 = mk_c_and(&mut a, lt_ea, le32);

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let r_unf = tp.ref_thm_concl(unfold_h, unf_c);

        let a_h = tp.assume(hyp);
        let hs = pl.p_and_split(&mut tp, a_h, 3);
        let (h_ea_q2, h_f8, h_f32) = (hs[0], hs[1], hs[2]);

        let a_lt = tp.assume(lt_ea);
        let g8_or = pl.p_or_l(&mut tp, a_lt, ge_ea4);
        let f8_a = pl.p_forall_elim(&mut tp, h_f8, va);
        let e8 = pl.p_imp_elim(&mut tp, f8_a, g8_or);
        let i8 = tp.disch(&logic, lt_ea, e8);
        let d8 = tp.forall_intro(&logic, 10, tu32, i8);

        let a_g32 = tp.assume(g32);
        let g32_lt = tp.conj_l(&logic, a_g32);
        let g32_le = tp.conj_r(&logic, a_g32);
        // a < ea ==> a <= ea (r14) ==> a <= q2 (r11)
        let r14 = pl.p_forall_elim_many(&mut tp, rs[13], &[va, vea]);
        let a_le_ea = pl.p_imp_elim(&mut tp, r14, g32_lt);
        let a_le_q2 = le_trans_step(&mut tp, &pl, rs[10], va, vea, q2, a_le_ea, h_ea_q2);
        // r33: (a + 4 <= ea /\ a <= q2) ==> (a < ea /\ 4 <= ea - a)
        let r33 = pl.p_forall_elim_many(&mut tp, rs[32], &[va, vea]);
        let h33 = pl.p_and_intro(&mut tp, g32_le, a_le_q2);
        let below4 = pl.p_imp_elim(&mut tp, r33, h33);
        let g32_or = pl.p_or_l(&mut tp, below4, ge_ea4);
        let f32_a = pl.p_forall_elim(&mut tp, h_f32, va);
        let e32 = pl.p_imp_elim(&mut tp, f32_a, g32_or);
        let i32 = tp.disch(&logic, g32, e32);
        let d32 = tp.forall_intro(&logic, 10, tu32, i32);

        let u_ea = tp.inst_term(r_unf, vec![(0, ts, s1), (1, ts, s0), (2, tu32, vea)]);
        let both = tp.conj(&logic, d8, d32);
        let goal = tp.eq_mp_rev(u_ea, both);
        let imp = pl.p_imp_intro(&mut tp, hyp, goal);
        let f2 = pl.p_forall_intro(&mut tp, 2, tu32, imp);
        let f1 = pl.p_forall_intro(&mut tp, 1, ts, f2);
        let _f0 = pl.p_forall_intro(&mut tp, 0, ts, f1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok((def_h, unfold_h, refl_h, trans_h, mono_h, of_store_h))
}

#[inline(never)]
fn admit_rpn_sem_theory(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash, Hash, [Hash; 5], Hash, Hash), CoreError> {
    let rpn_pred_ty_fn = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let fn_b = a.ty_fun(u32_u32, b);
        let t1 = a.ty_fun(tu32, fn_b);
        a.ty_fun(tu32, t1)
    };
    let build_closed_rhs = |a: &mut HolArena| {
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(a);
        let (vm, vp) = (a.mk_fvar(0, u32_u32), a.mk_fvar(1, pty));
        let body = mk_rpn_sem_closed_body(a, vm, vp);
        mk_lam_many(a, &[(0, u32_u32), (1, pty)], body)
    };
    let closed_def =
        admit_or_reuse_def_const(core, C_RPN_SEM_CLOSED, 0, register_detvm_sem_sigs, build_closed_rhs)?;
    let closed_unfold = admit_unfold_eq(
        core,
        C_RPN_SEM_CLOSED,
        0,
        closed_def,
        |a| {
            let tu32 = a.ty_u32();
            vec![a.ty_fun(tu32, tu32), rpn_pred_ty_fn(a)]
        },
        register_detvm_sem_sigs,
        build_closed_rhs,
    )?;

    let build_sem_rhs = |a: &mut HolArena| {
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(a);
        let (vm, vs, ve, vf, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, u32_u32),
            a.mk_fvar(4, pty),
        );
        let cl = mk_rpn_sem_closed_app(a, vm, vp);
        let app = mk_app3(a, vp, vs, ve, vf);
        let imp = mk_c_imp(a, cl, app);
        let body = mk_c_forall(a, 4, pty, imp);
        mk_lam_many(a, &[(0, u32_u32), (1, tu32), (2, tu32), (3, u32_u32)], body)
    };
    let sem_def = admit_or_reuse_def_const(core, C_RPN_SEM, 0, register_detvm_sem_sigs, build_sem_rhs)?;
    let sem_unfold = admit_unfold_eq(
        core,
        C_RPN_SEM,
        0,
        sem_def,
        |a| {
            let tu32 = a.ty_u32();
            let u32_u32 = a.ty_fun(tu32, tu32);
            vec![u32_u32, tu32, tu32, u32_u32]
        },
        register_detvm_sem_sigs,
        build_sem_rhs,
    )?;

    let mk_cl_unf = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(a);
        let (vm, vp) = (a.mk_fvar(0, u32_u32), a.mk_fvar(1, pty));
        let lhs = mk_rpn_sem_closed_app(a, vm, vp);
        let rhs = mk_rpn_sem_closed_body(a, vm, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let mk_sem_unf = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(a);
        let (vm, vs, ve, vf, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, u32_u32),
            a.mk_fvar(4, pty),
        );
        let lhs = mk_rpn_sem_app(a, vm, vs, ve, vf);
        let cl = mk_rpn_sem_closed_app(a, vm, vp);
        let app = mk_app3(a, vp, vs, ve, vf);
        let imp = mk_c_imp(a, cl, app);
        let rhs = mk_c_forall(a, 4, pty, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    // rpn_sem_ind: ∀m32 P. C_RPN_SEM_CLOSED m32 P ==> ∀s e f. C_RPN_SEM m32 s e f ==> P s e f
    let rpn_sem_ind = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(&mut a);
        let (vm, vp, vs, ve, vf) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, pty),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
        );
        let sem_unf_c = mk_sem_unf(&mut a);
        let h_cl_t = mk_rpn_sem_closed_app(&mut a, vm, vp);
        let h_sem_t = mk_rpn_sem_app(&mut a, vm, vs, ve, vf);
        let mut tp = TheoryProof::new(&mut a);
        let r_su = tp.ref_thm_concl(sem_unfold, sem_unf_c);
        let a_cl = tp.assume(h_cl_t);
        let a_sem = tp.assume(h_sem_t);
        let u = tp.inst_term(r_su, vec![(0, u32_u32, vm), (1, tu32, vs), (2, tu32, ve), (3, u32_u32, vf)]);
        let fa_p = tp.eq_mp(u, a_sem);
        let imp_p = tp.forall_elim(&logic, fa_p, vp);
        let p_sef = tp.mp(&logic, imp_p, a_cl);
        let i1 = tp.disch(&logic, h_sem_t, p_sef);
        let fa_sef = tp.forall_intro_many(&logic, &[(2, tu32), (3, tu32), (4, u32_u32)], i1);
        let i2 = tp.disch(&logic, h_cl_t, fa_sef);
        let _fa = tp.forall_intro_many(&logic, &[(0, u32_u32), (1, pty)], i2);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Helper: extract k-th clause (0..7) from C_RPN_SEM_CLOSED
    let proj_clause = |tp: &mut TheoryProof<'_>, mut cl: Step, idx: usize| -> Step {
        for _ in 0..idx {
            cl = tp.conj_r(&logic, cl);
        }
        if idx < 6 {
            tp.conj_l(&logic, cl)
        } else {
            cl
        }
    };

    // rpn_sem_var
    let rpn_sem_var = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(&mut a);
        let (vm, vpos, vp, vx) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(4, pty),
            a.mk_fvar(15, tu32),
        );
        let cl_unf_c = mk_cl_unf(&mut a);
        let sem_unf_c = mk_sem_unf(&mut a);
        let base = mk_u32(&mut a, 24_576);
        let lim = mk_u32(&mut a, 49_000);
        let (u0, u8) = (mk_u32(&mut a, 0), mk_u32(&mut a, 8));
        let p8 = mk_u32_add(&mut a, vpos, u8);
        let mp = a.mk_app(vm, vpos);
        let hb = mk_u32_le(&mut a, base, vpos);
        let h0 = mk_u32_le(&mut a, vpos, lim);
        let h1 = a.mk_eq_typed(tu32, mp, u0);
        let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
        let id_f = mk_lam(&mut a, 15, tu32, vx);
        let h_cl_t = mk_rpn_sem_closed_app(&mut a, vm, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_su = tp.ref_thm_concl(sem_unfold, sem_unf_c);
        let a_h = tp.assume(hyp);
        let a_cl = tp.assume(h_cl_t);
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, vm), (1, pty, vp)]);
        let cl_body = tp.eq_mp(u_cl, a_cl);
        let c0 = proj_clause(&mut tp, cl_body, 0);
        let c0_p = tp.forall_elim(&logic, c0, vpos);
        let p_res = tp.mp(&logic, c0_p, a_h);
        let imp_cl = tp.disch(&logic, h_cl_t, p_res);
        let fa_p = tp.forall_intro(&logic, 4, pty, imp_cl);
        let u_sem = tp.inst_term(r_su, vec![(0, u32_u32, vm), (1, tu32, vpos), (2, tu32, p8), (3, u32_u32, id_f)]);
        let goal = tp.eq_mp_rev(u_sem, fa_p);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(&logic, &[(0, u32_u32), (1, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // rpn_sem_lit
    let rpn_sem_lit = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(&mut a);
        let (vm, vpos, vp) = (a.mk_fvar(0, u32_u32), a.mk_fvar(1, tu32), a.mk_fvar(4, pty));
        let cl_unf_c = mk_cl_unf(&mut a);
        let sem_unf_c = mk_sem_unf(&mut a);
        let base = mk_u32(&mut a, 24_576);
        let lim = mk_u32(&mut a, 49_000);
        let (u1, u4, u8) = (mk_u32(&mut a, 1), mk_u32(&mut a, 4), mk_u32(&mut a, 8));
        let p4 = mk_u32_add(&mut a, vpos, u4);
        let p8 = mk_u32_add(&mut a, vpos, u8);
        let mp = a.mk_app(vm, vpos);
        let imm = a.mk_app(vm, p4);
        let hb = mk_u32_le(&mut a, base, vpos);
        let h0 = mk_u32_le(&mut a, vpos, lim);
        let h1 = a.mk_eq_typed(tu32, mp, u1);
        let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
        let cf = mk_lam(&mut a, 15, tu32, imm);
        let h_cl_t = mk_rpn_sem_closed_app(&mut a, vm, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_su = tp.ref_thm_concl(sem_unfold, sem_unf_c);
        let a_h = tp.assume(hyp);
        let a_cl = tp.assume(h_cl_t);
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, vm), (1, pty, vp)]);
        let cl_body = tp.eq_mp(u_cl, a_cl);
        let c1 = proj_clause(&mut tp, cl_body, 1);
        let c1_p = tp.forall_elim(&logic, c1, vpos);
        let p_res = tp.mp(&logic, c1_p, a_h);
        let imp_cl = tp.disch(&logic, h_cl_t, p_res);
        let fa_p = tp.forall_intro(&logic, 4, pty, imp_cl);
        let u_sem = tp.inst_term(r_su, vec![(0, u32_u32, vm), (1, tu32, vpos), (2, tu32, p8), (3, u32_u32, cf)]);
        let goal = tp.eq_mp_rev(u_sem, fa_p);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(&logic, &[(0, u32_u32), (1, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // rpn_sem_bin[0..5] for ops 2..=6
    let bin_specs = [
        (2u32, BlockAluOp::I32Add),
        (3u32, BlockAluOp::I32Sub),
        (4u32, BlockAluOp::I32Mul),
        (5u32, BlockAluOp::I32Xor),
        (6u32, BlockAluOp::I32And),
    ];
    let mut rpn_sem_bin = [[0u8; 32]; 5];
    for (idx, (op_code, alu)) in bin_specs.into_iter().enumerate() {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(&mut a);
        let (vm, vpos, vmid, vend, vfl, vfr, vp, vx) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(5, u32_u32),
            a.mk_fvar(6, u32_u32),
            a.mk_fvar(4, pty),
            a.mk_fvar(15, tu32),
        );
        let cl_unf_c = mk_cl_unf(&mut a);
        let sem_unf_c = mk_sem_unf(&mut a);
        let base = mk_u32(&mut a, 24_576);
        let lim = mk_u32(&mut a, 49_000);
        let u8 = mk_u32(&mut a, 8);
        let op_t = mk_u32(&mut a, op_code);
        let e8 = mk_u32_add(&mut a, vend, u8);
        let me = a.mk_app(vm, vend);
        let hb = mk_u32_le(&mut a, base, vend);
        let h0 = mk_u32_le(&mut a, vend, lim);
        let h1 = a.mk_eq_typed(tu32, me, op_t);
        let sl = mk_rpn_sem_app(&mut a, vm, vpos, vmid, vfl);
        let sr = mk_rpn_sem_app(&mut a, vm, vmid, vend, vfr);
        let hyp = mk_c_and_many(&mut a, &[hb, h0, h1, sl, sr]);
        let flx = a.mk_app(vfl, vx);
        let frx = a.mk_app(vfr, vx);
        let op_res = mk_u32_op(&mut a, alu, flx, frx);
        let bf = mk_lam(&mut a, 15, tu32, op_res);
        let h_cl_t = mk_rpn_sem_closed_app(&mut a, vm, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_su = tp.ref_thm_concl(sem_unfold, sem_unf_c);
        let a_h = tp.assume(hyp);
        let hb_s = tp.conj_l(&logic, a_h);
        let rest0 = tp.conj_r(&logic, a_h);
        let h0_s = tp.conj_l(&logic, rest0);
        let rest1 = tp.conj_r(&logic, rest0);
        let h1_s = tp.conj_l(&logic, rest1);
        let rest2 = tp.conj_r(&logic, rest1);
        let sl_s = tp.conj_l(&logic, rest2);
        let sr_s = tp.conj_r(&logic, rest2);

        let a_cl = tp.assume(h_cl_t);
        let u_sl = tp.inst_term(r_su, vec![(0, u32_u32, vm), (1, tu32, vpos), (2, tu32, vmid), (3, u32_u32, vfl)]);
        let sl_fa = tp.eq_mp(u_sl, sl_s);
        let sl_imp = tp.forall_elim(&logic, sl_fa, vp);
        let pl_s = tp.mp(&logic, sl_imp, a_cl);
        let u_sr = tp.inst_term(r_su, vec![(0, u32_u32, vm), (1, tu32, vmid), (2, tu32, vend), (3, u32_u32, vfr)]);
        let sr_fa = tp.eq_mp(u_sr, sr_s);
        let sr_imp = tp.forall_elim(&logic, sr_fa, vp);
        let pr_s = tp.mp(&logic, sr_imp, a_cl);

        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, vm), (1, pty, vp)]);
        let cl_body = tp.eq_mp(u_cl, a_cl);
        let cb = proj_clause(&mut tp, cl_body, 2 + idx);
        let cb_inst = tp.forall_elim_many(&logic, cb, &[vpos, vmid, vend, vfl, vfr]);
        let c_pr = tp.conj(&logic, pl_s, pr_s);
        let c_h1 = tp.conj(&logic, h1_s, c_pr);
        let c_h0 = tp.conj(&logic, h0_s, c_h1);
        let c_all = tp.conj(&logic, hb_s, c_h0);
        let p_res = tp.mp(&logic, cb_inst, c_all);
        let imp_cl = tp.disch(&logic, h_cl_t, p_res);
        let fa_p = tp.forall_intro(&logic, 4, pty, imp_cl);
        let u_sem = tp.inst_term(r_su, vec![(0, u32_u32, vm), (1, tu32, vpos), (2, tu32, e8), (3, u32_u32, bf)]);
        let goal = tp.eq_mp_rev(u_sem, fa_p);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(
            &logic,
            &[
                (0, u32_u32),
                (1, tu32),
                (2, tu32),
                (3, tu32),
                (5, u32_u32),
                (6, u32_u32),
            ],
            imp,
        );
        rpn_sem_bin[idx] = core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash;
    }

    // rpn_sem_bounds: ∀m s e f. C_RPN_SEM m s e f ==> (24576 <= s /\ s <= e /\ e <= 49008)
    let rpn_sem_bounds = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(&mut a);
        let (vm, vs, ve, vf) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, u32_u32),
        );
        let (base, lim, lim8, u8, q2) = (
            mk_u32(&mut a, 24_576),
            mk_u32(&mut a, 49_000),
            mk_u32(&mut a, 49_008),
            mk_u32(&mut a, 8),
            mk_u32(&mut a, 0x3FFF_FFFF),
        );
        let p_pred = {
            let (xs, xe, xf) = (a.mk_fvar(20, tu32), a.mk_fvar(21, tu32), a.mk_fvar(22, u32_u32));
            let c1 = mk_u32_le(&mut a, base, xs);
            let c2 = mk_u32_le(&mut a, xs, xe);
            let c3 = mk_u32_le(&mut a, xe, lim8);
            let _ = xf;
            let body = mk_c_and_many(&mut a, &[c1, c2, c3]);
            mk_lam_many(&mut a, &[(20, tu32), (21, tu32), (22, u32_u32)], body)
        };
        let cl_unf_c = mk_cl_unf(&mut a);
        let ind_c = {
            let (im, ip, is_, ie, if_) = (
                a.mk_fvar(0, u32_u32),
                a.mk_fvar(1, pty),
                a.mk_fvar(2, tu32),
                a.mk_fvar(3, tu32),
                a.mk_fvar(4, u32_u32),
            );
            let h_cl = mk_rpn_sem_closed_app(&mut a, im, ip);
            let h_s = mk_rpn_sem_app(&mut a, im, is_, ie, if_);
            let app = mk_app3(&mut a, ip, is_, ie, if_);
            let imp1 = mk_c_imp(&mut a, h_s, app);
            let inner = mk_forall_many(&mut a, &[(2, tu32), (3, tu32), (4, u32_u32)], imp1);
            let imp2 = mk_c_imp(&mut a, h_cl, inner);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, pty)], imp2)
        };
        let (vpos, vmid, vend) = (a.mk_fvar(10, tu32), a.mk_fvar(11, tu32), a.mk_fvar(12, tu32));
        let (vfl, vfr, vx) = (a.mk_fvar(13, u32_u32), a.mk_fvar(14, u32_u32), a.mk_fvar(15, tu32));

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_ind = tp.ref_thm_concl(rpn_sem_ind, ind_c);

        let le_49000_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 49_000, 0x3FFF_FFFF);
        let le_8_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 8, 0x3FFF_FFFF);
        let eq_49008 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 49_000, 8);

        let prove_pos8_bounds = |tp: &mut TheoryProof<'_>, p_t: TermId, p_le_lim: Step| -> (Step, Step) {
            let p_le_q2 = le_trans_step(tp, &pl, rs[10], p_t, lim, q2, p_le_lim, le_49000_q2);
            let r22 = pl.p_forall_elim_many(tp, rs[21], &[p_t, u8]);
            let h22 = pl.p_and_intro(tp, p_le_q2, le_8_q2);
            let p_le_p8 = pl.p_imp_elim(tp, r22, h22);
            let r18 = pl.p_forall_elim_many(tp, rs[17], &[p_t, lim, u8]);
            let h18 = pl.p_and_many(tp, &[p_le_lim, le_49000_q2, le_8_q2]);
            let p8_le_sum = pl.p_imp_elim(tp, r18, h18);
            let p8 = mk_u32_add(tp.arena_mut(), p_t, u8);
            let ctx = {
                let aa = tp.arena_mut();
                let x = aa.mk_fvar(30, tu32);
                let le = mk_u32_le(aa, p8, x);
                mk_lam(aa, 30, tu32, le)
            };
            let rw = tp.rewrite_ctx(ctx, eq_49008);
            let p8_le_49008 = tp.eq_mp(rw, p8_le_sum);
            (p_le_p8, p8_le_49008)
        };

        let beta_p = |tp: &mut TheoryProof<'_>, a0: TermId, a1: TermId, a2: TermId| -> Step {
            let b1 = tp.beta(p_pred, a0);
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

        // Clause 0 (var) and 1 (lit)
        let prove_leaf_cl = |tp: &mut TheoryProof<'_>, op_u32: u32, fn_tm: TermId| -> Step {
            let hyp = {
                let aa = tp.arena_mut();
                let mp = aa.mk_app(vm, vpos);
                let hb = mk_u32_le(aa, base, vpos);
                let h0 = mk_u32_le(aa, vpos, lim);
                let op_t = mk_u32(aa, op_u32);
                let h1 = aa.mk_eq_typed(tu32, mp, op_t);
                mk_c_and_many(aa, &[hb, h0, h1])
            };
            let a_h = tp.assume(hyp);
            let hb = tp.conj_l(&logic, a_h);
            let r0 = tp.conj_r(&logic, a_h);
            let h0 = tp.conj_l(&logic, r0);
            let (p_le_p8, p8_le_49008) = prove_pos8_bounds(tp, vpos, h0);
            let p8 = mk_u32_add(tp.arena_mut(), vpos, u8);
            let c23 = tp.conj(&logic, p_le_p8, p8_le_49008);
            let c123 = tp.conj(&logic, hb, c23);
            let bp = beta_p(tp, vpos, p8, fn_tm);
            let goal = tp.eq_mp_rev(bp, c123);
            let imp = tp.disch(&logic, hyp, goal);
            tp.forall_intro(&logic, 10, tu32, imp)
        };
        let id_f = mk_lam(tp.arena_mut(), 15, tu32, vx);
        let cl0 = prove_leaf_cl(&mut tp, 0, id_f);
        let cf_lit = {
            let aa = tp.arena_mut();
            let u4 = mk_u32(aa, 4);
            let p4 = mk_u32_add(aa, vpos, u4);
            let imm = aa.mk_app(vm, p4);
            mk_lam(aa, 15, tu32, imm)
        };
        let cl1 = prove_leaf_cl(&mut tp, 1, cf_lit);

        // Clauses 2..7 (binop)
        let mut cls = vec![cl0, cl1];
        for (op_u32, alu) in bin_specs {
            let (hyp, bf) = {
                let aa = tp.arena_mut();
                let me = aa.mk_app(vm, vend);
                let hb = mk_u32_le(aa, base, vend);
                let h0 = mk_u32_le(aa, vend, lim);
                let op_t = mk_u32(aa, op_u32);
                let h1 = aa.mk_eq_typed(tu32, me, op_t);
                let pl_t = mk_app3(aa, p_pred, vpos, vmid, vfl);
                let pr_t = mk_app3(aa, p_pred, vmid, vend, vfr);
                let hyp = mk_c_and_many(aa, &[hb, h0, h1, pl_t, pr_t]);
                let flx = aa.mk_app(vfl, vx);
                let frx = aa.mk_app(vfr, vx);
                let op_res = mk_u32_op(aa, alu, flx, frx);
                let bf = mk_lam(aa, 15, tu32, op_res);
                (hyp, bf)
            };
            let a_h = tp.assume(hyp);
            let _hb = tp.conj_l(&logic, a_h);
            let r0 = tp.conj_r(&logic, a_h);
            let h0 = tp.conj_l(&logic, r0);
            let r1 = tp.conj_r(&logic, r0);
            let r2 = tp.conj_r(&logic, r1);
            let pl_s = tp.conj_l(&logic, r2);
            let pr_s = tp.conj_r(&logic, r2);

            let bp_l = beta_p(&mut tp, vpos, vmid, vfl);
            let bl = tp.eq_mp(bp_l, pl_s);
            let base_le_pos = tp.conj_l(&logic, bl);
            let bl_r = tp.conj_r(&logic, bl);
            let pos_le_mid = tp.conj_l(&logic, bl_r);

            let bp_r = beta_p(&mut tp, vmid, vend, vfr);
            let br = tp.eq_mp(bp_r, pr_s);
            let br_r = tp.conj_r(&logic, br);
            let mid_le_end = tp.conj_l(&logic, br_r);

            let pos_le_end = le_trans_step(&mut tp, &pl, rs[10], vpos, vmid, vend, pos_le_mid, mid_le_end);
            let (end_le_e8, e8_le_49008) = prove_pos8_bounds(&mut tp, vend, h0);
            let e8 = mk_u32_add(tp.arena_mut(), vend, u8);
            let pos_le_e8 = le_trans_step(&mut tp, &pl, rs[10], vpos, vend, e8, pos_le_end, end_le_e8);
            let c23 = tp.conj(&logic, pos_le_e8, e8_le_49008);
            let c123 = tp.conj(&logic, base_le_pos, c23);
            let bp_g = beta_p(&mut tp, vpos, e8, bf);
            let goal = tp.eq_mp_rev(bp_g, c123);
            let imp = tp.disch(&logic, hyp, goal);
            cls.push(tp.forall_intro_many(
                &logic,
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

        let mut closed_body = cls[6];
        for &c in cls[..6].iter().rev() {
            closed_body = tp.conj(&logic, c, closed_body);
        }
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, vm), (1, pty, p_pred)]);
        let closed_th = tp.eq_mp_rev(u_cl, closed_body);
        let ind_inst = tp.forall_elim_many(&logic, r_ind, &[vm, p_pred]);
        let all_sef = tp.mp(&logic, ind_inst, closed_th);
        let imp_sef = tp.forall_elim_many(&logic, all_sef, &[vs, ve, vf]);
        let h_sem = mk_rpn_sem_app(tp.arena_mut(), vm, vs, ve, vf);
        let a_sem = tp.assume(h_sem);
        let p_sef = tp.mp(&logic, imp_sef, a_sem);
        let bp_sef = beta_p(&mut tp, vs, ve, vf);
        let res = tp.eq_mp(bp_sef, p_sef);
        let imp = tp.disch(&logic, h_sem, res);
        let _fa = tp.forall_intro_many(&logic, &[(0, u32_u32), (1, tu32), (2, tu32), (3, u32_u32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // rpn_sem_frame: ∀m1 m0 s e f lim.
    //   C_RPN_SEM m0 s e f /\ e <= lim /\ (∀a. (a < lim /\ a + 4 <= lim) ==> m1 a = m0 a)
    //   ==> C_RPN_SEM m1 s e f
    let rpn_sem_frame = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = rpn_pred_ty_fn(&mut a);
        let (vm1, vm0, vs, ve, vf, vlim) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, u32_u32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, tu32),
        );
        let (base, lim49, u4, u8, q2) = (
            mk_u32(&mut a, 24_576),
            mk_u32(&mut a, 49_000),
            mk_u32(&mut a, 4),
            mk_u32(&mut a, 8),
            mk_u32(&mut a, 0x3FFF_FFFF),
        );
        let va = a.mk_fvar(19, tu32);
        let h_agree_t = {
            let g1 = mk_u32_lt(&mut a, va, vlim);
            let a4 = mk_u32_add(&mut a, va, u4);
            let g2 = mk_u32_le(&mut a, a4, vlim);
            let g = mk_c_and(&mut a, g1, g2);
            let m1a = a.mk_app(vm1, va);
            let m0a = a.mk_app(vm0, va);
            let eq = a.mk_eq_typed(tu32, m1a, m0a);
            let imp = mk_c_imp(&mut a, g, eq);
            mk_c_forall(&mut a, 19, tu32, imp)
        };
        let p_pred = {
            let (xs, xe, xf) = (a.mk_fvar(20, tu32), a.mk_fvar(21, tu32), a.mk_fvar(22, u32_u32));
            let e_le = mk_u32_le(&mut a, xe, vlim);
            let r1 = mk_rpn_sem_app(&mut a, vm1, xs, xe, xf);
            let body = mk_c_imp(&mut a, e_le, r1);
            mk_lam_many(&mut a, &[(20, tu32), (21, tu32), (22, u32_u32)], body)
        };
        let cl_unf_c = mk_cl_unf(&mut a);
        let ind_c = {
            let (im, ip, is_, ie, if_) = (
                a.mk_fvar(0, u32_u32),
                a.mk_fvar(1, pty),
                a.mk_fvar(2, tu32),
                a.mk_fvar(3, tu32),
                a.mk_fvar(4, u32_u32),
            );
            let h_cl = mk_rpn_sem_closed_app(&mut a, im, ip);
            let h_s = mk_rpn_sem_app(&mut a, im, is_, ie, if_);
            let app = mk_app3(&mut a, ip, is_, ie, if_);
            let imp1 = mk_c_imp(&mut a, h_s, app);
            let inner = mk_forall_many(&mut a, &[(2, tu32), (3, tu32), (4, u32_u32)], imp1);
            let imp2 = mk_c_imp(&mut a, h_cl, inner);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, pty)], imp2)
        };
        let var_c = {
            let (im, ip) = (a.mk_fvar(0, u32_u32), a.mk_fvar(1, tu32));
            let vx = a.mk_fvar(15, tu32);
            let mp = a.mk_app(im, ip);
            let p8 = mk_u32_add(&mut a, ip, u8);
            let hb = mk_u32_le(&mut a, base, ip);
            let h0 = mk_u32_le(&mut a, ip, lim49);
            let z0 = mk_u32(&mut a, 0);
            let h1 = a.mk_eq_typed(tu32, mp, z0);
            let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
            let id_f = mk_lam(&mut a, 15, tu32, vx);
            let conc = mk_rpn_sem_app(&mut a, im, ip, p8, id_f);
            let imp = mk_c_imp(&mut a, hyp, conc);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, tu32)], imp)
        };
        let lit_c = {
            let (im, ip) = (a.mk_fvar(0, u32_u32), a.mk_fvar(1, tu32));
            let mp = a.mk_app(im, ip);
            let p4 = mk_u32_add(&mut a, ip, u4);
            let p8 = mk_u32_add(&mut a, ip, u8);
            let imm = a.mk_app(im, p4);
            let hb = mk_u32_le(&mut a, base, ip);
            let h0 = mk_u32_le(&mut a, ip, lim49);
            let o1 = mk_u32(&mut a, 1);
            let h1 = a.mk_eq_typed(tu32, mp, o1);
            let hyp = mk_c_and_many(&mut a, &[hb, h0, h1]);
            let cf = mk_lam(&mut a, 15, tu32, imm);
            let conc = mk_rpn_sem_app(&mut a, im, ip, p8, cf);
            let imp = mk_c_imp(&mut a, hyp, conc);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, tu32)], imp)
        };
        let mut bin_cs = Vec::with_capacity(5);
        for &(op_u32, alu) in &bin_specs {
            let (im, ip, imd, ie, ifl, ifr, vx) = (
                a.mk_fvar(0, u32_u32),
                a.mk_fvar(1, tu32),
                a.mk_fvar(2, tu32),
                a.mk_fvar(3, tu32),
                a.mk_fvar(5, u32_u32),
                a.mk_fvar(6, u32_u32),
                a.mk_fvar(15, tu32),
            );
            let me = a.mk_app(im, ie);
            let e8 = mk_u32_add(&mut a, ie, u8);
            let hb = mk_u32_le(&mut a, base, ie);
            let h0 = mk_u32_le(&mut a, ie, lim49);
            let op_t = mk_u32(&mut a, op_u32);
            let h1 = a.mk_eq_typed(tu32, me, op_t);
            let sl = mk_rpn_sem_app(&mut a, im, ip, imd, ifl);
            let sr = mk_rpn_sem_app(&mut a, im, imd, ie, ifr);
            let hyp = mk_c_and_many(&mut a, &[hb, h0, h1, sl, sr]);
            let flx = a.mk_app(ifl, vx);
            let frx = a.mk_app(ifr, vx);
            let op_res = mk_u32_op(&mut a, alu, flx, frx);
            let bf = mk_lam(&mut a, 15, tu32, op_res);
            let conc = mk_rpn_sem_app(&mut a, im, ip, e8, bf);
            let imp = mk_c_imp(&mut a, hyp, conc);
            bin_cs.push(mk_forall_many(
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
        let bounds_c = {
            let (im, is_, ie, if_) = (
                a.mk_fvar(0, u32_u32),
                a.mk_fvar(1, tu32),
                a.mk_fvar(2, tu32),
                a.mk_fvar(3, u32_u32),
            );
            let h = mk_rpn_sem_app(&mut a, im, is_, ie, if_);
            let c1 = mk_u32_le(&mut a, base, is_);
            let c2 = mk_u32_le(&mut a, is_, ie);
            let l49008 = mk_u32(&mut a, 49_008);
            let c3 = mk_u32_le(&mut a, ie, l49008);
            let body = mk_c_and_many(&mut a, &[c1, c2, c3]);
            let imp = mk_c_imp(&mut a, h, body);
            mk_forall_many(&mut a, &[(0, u32_u32), (1, tu32), (2, tu32), (3, u32_u32)], imp)
        };
        let (vpos, vmid, vend) = (a.mk_fvar(10, tu32), a.mk_fvar(11, tu32), a.mk_fvar(12, tu32));
        let (vfl, vfr, vx) = (a.mk_fvar(13, u32_u32), a.mk_fvar(14, u32_u32), a.mk_fvar(15, tu32));

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_ind = tp.ref_thm_concl(rpn_sem_ind, ind_c);
        let r_var = tp.ref_thm_concl(rpn_sem_var, var_c);
        let r_lit = tp.ref_thm_concl(rpn_sem_lit, lit_c);
        let r_bins: Vec<Step> = (0..5)
            .map(|i| tp.ref_thm_concl(rpn_sem_bin[i], bin_cs[i]))
            .collect();
        let r_bounds = tp.ref_thm_concl(rpn_sem_bounds, bounds_c);

        let a_agree = tp.assume(h_agree_t);
        let le_49000_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 49_000, 0x3FFF_FFFF);
        let le_4_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 4, 0x3FFF_FFFF);
        let le_8_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 8, 0x3FFF_FFFF);
        let lt_0_8 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 0, 8);
        let lt_4_8 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 4, 8);
        let le_4_8 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 4, 8);
        let eq_4p4_8 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 4, 4);

        let agree_at_slot = |tp: &mut TheoryProof<'_>, p_t: TermId, p_le_lim49: Step, p8_le_vlim: Step| -> (Step, Step) {
            let p_le_q2 = le_trans_step(tp, &pl, rs[10], p_t, lim49, q2, p_le_lim49, le_49000_q2);
            let p4 = mk_u32_add(tp.arena_mut(), p_t, u4);
            let p8 = mk_u32_add(tp.arena_mut(), p_t, u8);
            let z0 = mk_u32(tp.arena_mut(), 0);
            let r34_0 = pl.p_forall_elim_many(tp, rs[33], &[p_t, u8, z0]);
            let h34_0 = pl.p_and_many(tp, &[p_le_q2, le_8_q2, lt_0_8]);
            let c34_0 = pl.p_imp_elim(tp, r34_0, h34_0);
            let p0_lt_p8 = pl.p_and_l(tp, c34_0);
            let r3_p = pl.p_forall_elim(tp, rs[2], p_t);
            let ctx_p = {
                let aa = tp.arena_mut();
                let x = aa.mk_fvar(30, tu32);
                let lt = mk_u32_lt(aa, x, p8);
                mk_lam(aa, 30, tu32, lt)
            };
            let rw_p = tp.rewrite_ctx(ctx_p, r3_p);
            let p_lt_p8 = tp.eq_mp(rw_p, p0_lt_p8);
            let p_lt_vlim = lt_le_trans_step(tp, &pl, rs[11], p_t, p8, vlim, p_lt_p8, p8_le_vlim);

            let r18_4 = pl.p_forall_elim_many(tp, rs[17], &[u4, u8, p_t]);
            let h18_4 = pl.p_and_many(tp, &[le_4_8, le_8_q2, p_le_q2]);
            let s4_le_s8 = pl.p_imp_elim(tp, r18_4, h18_4);
            let r1_4p = pl.p_forall_elim_many(tp, rs[0], &[p_t, u4]);
            let r1_8p = pl.p_forall_elim_many(tp, rs[0], &[p_t, u8]);
            let p4_le_p8 = {
                let c1 = {
                    let aa = tp.arena_mut();
                    let x = aa.mk_fvar(30, tu32);
                    let rhs = mk_u32_add(aa, u8, p_t);
                    let le = mk_u32_le(aa, x, rhs);
                    mk_lam(aa, 30, tu32, le)
                };
                let r1_4p_s = tp.sym(r1_4p);
                let rw1 = tp.rewrite_ctx(c1, r1_4p_s);
                let s1 = tp.eq_mp(rw1, s4_le_s8);
                let c2 = {
                    let aa = tp.arena_mut();
                    let x = aa.mk_fvar(30, tu32);
                    let le = mk_u32_le(aa, p4, x);
                    mk_lam(aa, 30, tu32, le)
                };
                let r1_8p_s = tp.sym(r1_8p);
                let rw2 = tp.rewrite_ctx(c2, r1_8p_s);
                tp.eq_mp(rw2, s1)
            };
            let p4_le_vlim = le_trans_step(tp, &pl, rs[10], p4, p8, vlim, p4_le_p8, p8_le_vlim);
            let g_p = tp.conj(&logic, p_lt_vlim, p4_le_vlim);
            let ag_p = tp.forall_elim(&logic, a_agree, p_t);
            let eq_p = tp.mp(&logic, ag_p, g_p);

            let r34_4 = pl.p_forall_elim_many(tp, rs[33], &[p_t, u8, u4]);
            let h34_4 = pl.p_and_many(tp, &[p_le_q2, le_8_q2, lt_4_8]);
            let c34_4 = pl.p_imp_elim(tp, r34_4, h34_4);
            let p4_lt_p8 = pl.p_and_l(tp, c34_4);
            let p4_lt_vlim = lt_le_trans_step(tp, &pl, rs[11], p4, p8, vlim, p4_lt_p8, p8_le_vlim);
            let r2_44 = pl.p_forall_elim_many(tp, rs[1], &[p_t, u4, u4]);
            let p44_eq_p8 = {
                let c = {
                    let aa = tp.arena_mut();
                    let x = aa.mk_fvar(30, tu32);
                    let add = mk_u32_add(aa, p_t, x);
                    mk_lam(aa, 30, tu32, add)
                };
                let rw = tp.rewrite_ctx(c, eq_4p4_8);
                tp.trans(r2_44, rw)
            };
            let p44_le_vlim = {
                let c = {
                    let aa = tp.arena_mut();
                    let x = aa.mk_fvar(30, tu32);
                    let le = mk_u32_le(aa, x, vlim);
                    mk_lam(aa, 30, tu32, le)
                };
                let p44_eq_p8_s = tp.sym(p44_eq_p8);
                let rw = tp.rewrite_ctx(c, p44_eq_p8_s);
                tp.eq_mp(rw, p8_le_vlim)
            };
            let g_p4 = tp.conj(&logic, p4_lt_vlim, p44_le_vlim);
            let ag_p4 = tp.forall_elim(&logic, a_agree, p4);
            let eq_p4 = tp.mp(&logic, ag_p4, g_p4);
            (eq_p, eq_p4)
        };

        let beta_p = |tp: &mut TheoryProof<'_>, a0: TermId, a1: TermId, a2: TermId| -> Step {
            let b1 = tp.beta(p_pred, a0);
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

        let cl0 = {
            let p8 = mk_u32_add(tp.arena_mut(), vpos, u8);
            let (hyp, id_f, e_le_t) = {
                let aa = tp.arena_mut();
                let mp = aa.mk_app(vm0, vpos);
                let hb = mk_u32_le(aa, base, vpos);
                let h0 = mk_u32_le(aa, vpos, lim49);
                let z0 = mk_u32(aa, 0);
                let h1 = aa.mk_eq_typed(tu32, mp, z0);
                let hyp = mk_c_and_many(aa, &[hb, h0, h1]);
                let id_f = mk_lam(aa, 15, tu32, vx);
                let e_le_t = mk_u32_le(aa, p8, vlim);
                (hyp, id_f, e_le_t)
            };
            let a_h = tp.assume(hyp);
            let hb = tp.conj_l(&logic, a_h);
            let r0 = tp.conj_r(&logic, a_h);
            let h0 = tp.conj_l(&logic, r0);
            let h1 = tp.conj_r(&logic, r0);
            let a_le = tp.assume(e_le_t);
            let (eq_p, _) = agree_at_slot(&mut tp, vpos, h0, a_le);
            let m1_eq0 = tp.trans(eq_p, h1);
            let v_inst = tp.forall_elim_many(&logic, r_var, &[vm1, vpos]);
            let c01 = tp.conj(&logic, h0, m1_eq0);
            let c_all = tp.conj(&logic, hb, c01);
            let res = tp.mp(&logic, v_inst, c_all);
            let imp_le = tp.disch(&logic, e_le_t, res);
            let bp = beta_p(&mut tp, vpos, p8, id_f);
            let goal = tp.eq_mp_rev(bp, imp_le);
            let imp_h = tp.disch(&logic, hyp, goal);
            tp.forall_intro(&logic, 10, tu32, imp_h)
        };

        let cl1 = {
            let p4 = mk_u32_add(tp.arena_mut(), vpos, u4);
            let p8 = mk_u32_add(tp.arena_mut(), vpos, u8);
            let (hyp, cf0, e_le_t) = {
                let aa = tp.arena_mut();
                let mp = aa.mk_app(vm0, vpos);
                let imm0 = aa.mk_app(vm0, p4);
                let hb = mk_u32_le(aa, base, vpos);
                let h0 = mk_u32_le(aa, vpos, lim49);
                let o1 = mk_u32(aa, 1);
                let h1 = aa.mk_eq_typed(tu32, mp, o1);
                let hyp = mk_c_and_many(aa, &[hb, h0, h1]);
                let cf0 = mk_lam(aa, 15, tu32, imm0);
                let e_le_t = mk_u32_le(aa, p8, vlim);
                (hyp, cf0, e_le_t)
            };
            let a_h = tp.assume(hyp);
            let hb = tp.conj_l(&logic, a_h);
            let r0 = tp.conj_r(&logic, a_h);
            let h0 = tp.conj_l(&logic, r0);
            let h1 = tp.conj_r(&logic, r0);
            let a_le = tp.assume(e_le_t);
            let (eq_p, eq_p4) = agree_at_slot(&mut tp, vpos, h0, a_le);
            let m1_eq1 = tp.trans(eq_p, h1);
            let l_inst = tp.forall_elim_many(&logic, r_lit, &[vm1, vpos]);
            let c01 = tp.conj(&logic, h0, m1_eq1);
            let c_all = tp.conj(&logic, hb, c01);
            let res1 = tp.mp(&logic, l_inst, c_all);
            let cf_eq = tp.abs(15, tu32, eq_p4);
            let ctx = {
                let aa = tp.arena_mut();
                let xf = aa.mk_fvar(30, u32_u32);
                let app = mk_rpn_sem_app(aa, vm1, vpos, p8, xf);
                mk_lam(aa, 30, u32_u32, app)
            };
            let rw = tp.rewrite_ctx(ctx, cf_eq);
            let res = tp.eq_mp(rw, res1);
            let imp_le = tp.disch(&logic, e_le_t, res);
            let bp = beta_p(&mut tp, vpos, p8, cf0);
            let goal = tp.eq_mp_rev(bp, imp_le);
            let imp_h = tp.disch(&logic, hyp, goal);
            tp.forall_intro(&logic, 10, tu32, imp_h)
        };

        let mut cls = vec![cl0, cl1];
        for (idx, &(op_u32, alu)) in bin_specs.iter().enumerate() {
            let e8 = mk_u32_add(tp.arena_mut(), vend, u8);
            let (hyp, bf, e8_le_t) = {
                let aa = tp.arena_mut();
                let me = aa.mk_app(vm0, vend);
                let hb = mk_u32_le(aa, base, vend);
                let h0 = mk_u32_le(aa, vend, lim49);
                let op_t = mk_u32(aa, op_u32);
                let h1 = aa.mk_eq_typed(tu32, me, op_t);
                let pl_t = mk_app3(aa, p_pred, vpos, vmid, vfl);
                let pr_t = mk_app3(aa, p_pred, vmid, vend, vfr);
                let hyp = mk_c_and_many(aa, &[hb, h0, h1, pl_t, pr_t]);
                let flx = aa.mk_app(vfl, vx);
                let frx = aa.mk_app(vfr, vx);
                let op_res = mk_u32_op(aa, alu, flx, frx);
                let bf = mk_lam(aa, 15, tu32, op_res);
                let e8_le_t = mk_u32_le(aa, e8, vlim);
                (hyp, bf, e8_le_t)
            };
            let a_h = tp.assume(hyp);
            let hb = tp.conj_l(&logic, a_h);
            let r0 = tp.conj_r(&logic, a_h);
            let h0 = tp.conj_l(&logic, r0);
            let r1 = tp.conj_r(&logic, r0);
            let h1 = tp.conj_l(&logic, r1);
            let r2 = tp.conj_r(&logic, r1);
            let pl_s = tp.conj_l(&logic, r2);
            let pr_s = tp.conj_r(&logic, r2);
            let a_le = tp.assume(e8_le_t);

            let (eq_e, _) = agree_at_slot(&mut tp, vend, h0, a_le);
            let m1_eq = tp.trans(eq_e, h1);
            let e_le_q2 = le_trans_step(&mut tp, &pl, rs[10], vend, lim49, q2, h0, le_49000_q2);
            let r22 = pl.p_forall_elim_many(&mut tp, rs[21], &[vend, u8]);
            let h22 = pl.p_and_intro(&mut tp, e_le_q2, le_8_q2);
            let e_le_e8 = pl.p_imp_elim(&mut tp, r22, h22);
            let e_le_vlim = le_trans_step(&mut tp, &pl, rs[10], vend, e8, vlim, e_le_e8, a_le);

            let bp_r = beta_p(&mut tp, vmid, vend, vfr);
            let imp_r = tp.eq_mp(bp_r, pr_s);
            let sem_r = tp.mp(&logic, imp_r, e_le_vlim);
            let b_r_imp = tp.forall_elim_many(&logic, r_bounds, &[vm1, vmid, vend, vfr]);
            let b_r = tp.mp(&logic, b_r_imp, sem_r);
            let b_r2 = tp.conj_r(&logic, b_r);
            let mid_le_end = tp.conj_l(&logic, b_r2);
            let mid_le_vlim = le_trans_step(&mut tp, &pl, rs[10], vmid, vend, vlim, mid_le_end, e_le_vlim);

            let bp_l = beta_p(&mut tp, vpos, vmid, vfl);
            let imp_l = tp.eq_mp(bp_l, pl_s);
            let sem_l = tp.mp(&logic, imp_l, mid_le_vlim);

            let b_inst = tp.forall_elim_many(&logic, r_bins[idx], &[vm1, vpos, vmid, vend, vfl, vfr]);
            let c_lr = tp.conj(&logic, sem_l, sem_r);
            let c_h1 = tp.conj(&logic, m1_eq, c_lr);
            let c_h0 = tp.conj(&logic, h0, c_h1);
            let c_all = tp.conj(&logic, hb, c_h0);
            let res = tp.mp(&logic, b_inst, c_all);
            let imp_le = tp.disch(&logic, e8_le_t, res);
            let bp_g = beta_p(&mut tp, vpos, e8, bf);
            let goal = tp.eq_mp_rev(bp_g, imp_le);
            let imp_h = tp.disch(&logic, hyp, goal);
            cls.push(tp.forall_intro_many(
                &logic,
                &[
                    (10, tu32),
                    (11, tu32),
                    (12, tu32),
                    (13, u32_u32),
                    (14, u32_u32),
                ],
                imp_h,
            ));
        }

        let _ = le_4_q2;
        let mut closed_body = cls[6];
        for &c in cls[..6].iter().rev() {
            closed_body = tp.conj(&logic, c, closed_body);
        }
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, vm0), (1, pty, p_pred)]);
        let closed_th = tp.eq_mp_rev(u_cl, closed_body);
        let ind_inst = tp.forall_elim_many(&logic, r_ind, &[vm0, p_pred]);
        let all_sef = tp.mp(&logic, ind_inst, closed_th);
        let imp_sef = tp.forall_elim_many(&logic, all_sef, &[vs, ve, vf]);

        let (h_sem0, h_ele, full_hyp) = {
            let aa = tp.arena_mut();
            let h_sem0 = mk_rpn_sem_app(aa, vm0, vs, ve, vf);
            let h_ele = mk_u32_le(aa, ve, vlim);
            let full_hyp = mk_c_and_many(aa, &[h_sem0, h_ele, h_agree_t]);
            (h_sem0, h_ele, full_hyp)
        };
        let a_full = tp.assume(full_hyp);
        let f_sem0 = tp.conj_l(&logic, a_full);
        let f_r = tp.conj_r(&logic, a_full);
        let f_ele = tp.conj_l(&logic, f_r);
        let f_ag = tp.conj_r(&logic, f_r);
        let p_sef = tp.mp(&logic, imp_sef, f_sem0);
        let bp_sef = beta_p(&mut tp, vs, ve, vf);
        let imp_le = tp.eq_mp(bp_sef, p_sef);
        let res_ag = tp.mp(&logic, imp_le, f_ele);
        // Discharge h_agree_t using f_ag
        let imp_ag = tp.disch(&logic, h_agree_t, res_ag);
        let res = tp.mp(&logic, imp_ag, f_ag);
        let _ = (h_sem0, h_ele);
        let imp = tp.disch(&logic, full_hyp, res);
        let _fa = tp.forall_intro_many(
            &logic,
            &[
                (0, u32_u32),
                (1, u32_u32),
                (2, tu32),
                (3, tu32),
                (4, u32_u32),
                (5, tu32),
            ],
            imp,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok((
        closed_def,
        closed_unfold,
        sem_def,
        sem_unfold,
        rpn_sem_ind,
        rpn_sem_var,
        rpn_sem_lit,
        rpn_sem_bin,
        rpn_sem_bounds,
        rpn_sem_frame,
    ))
}

#[inline(never)]
fn admit_horner_suffix_theory(
    core: &mut Core,
    logic: LogicHashes,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash, Hash), CoreError> {
    let hs_pred_ty_fn = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let fn_b = a.ty_fun(u32_u32, b);
        a.ty_fun(tu32, fn_b)
    };
    let build_closed_rhs = |a: &mut HolArena| {
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = hs_pred_ty_fn(a);
        let (varr, vbase, vn, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, pty),
        );
        let body = mk_horner_suffix_closed_body(a, varr, vbase, vn, vp);
        mk_lam_many(a, &[(0, u32_u32), (1, tu32), (2, tu32), (3, pty)], body)
    };
    let closed_def = admit_or_reuse_def_const(
        core,
        C_HORNER_SUFFIX_CLOSED,
        0,
        register_detvm_sem_sigs,
        build_closed_rhs,
    )?;
    let closed_unfold = admit_unfold_eq(
        core,
        C_HORNER_SUFFIX_CLOSED,
        0,
        closed_def,
        |a| {
            let tu32 = a.ty_u32();
            vec![a.ty_fun(tu32, tu32), tu32, tu32, hs_pred_ty_fn(a)]
        },
        register_detvm_sem_sigs,
        build_closed_rhs,
    )?;

    let build_def_rhs = |a: &mut HolArena| {
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = hs_pred_ty_fn(a);
        let (varr, vbase, vn, vi, vf, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, pty),
        );
        let cl = mk_horner_suffix_closed_app(a, varr, vbase, vn, vp);
        let app = mk_app2(a, vp, vi, vf);
        let imp = mk_c_imp(a, cl, app);
        let body = mk_c_forall(a, 5, pty, imp);
        mk_lam_many(
            a,
            &[(0, u32_u32), (1, tu32), (2, tu32), (3, tu32), (4, u32_u32)],
            body,
        )
    };
    let def_h = admit_or_reuse_def_const(
        core,
        C_HORNER_SUFFIX,
        0,
        register_detvm_sem_sigs,
        build_def_rhs,
    )?;
    let unfold_h = admit_unfold_eq(
        core,
        C_HORNER_SUFFIX,
        0,
        def_h,
        |a| {
            let tu32 = a.ty_u32();
            let u32_u32 = a.ty_fun(tu32, tu32);
            vec![u32_u32, tu32, tu32, tu32, u32_u32]
        },
        register_detvm_sem_sigs,
        build_def_rhs,
    )?;

    let mk_cl_unf = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = hs_pred_ty_fn(a);
        let (varr, vbase, vn, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, pty),
        );
        let lhs = mk_horner_suffix_closed_app(a, varr, vbase, vn, vp);
        let rhs = mk_horner_suffix_closed_body(a, varr, vbase, vn, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let mk_hs_unf = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = hs_pred_ty_fn(a);
        let (varr, vbase, vn, vi, vf, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, pty),
        );
        let lhs = mk_horner_suffix_app(a, varr, vbase, vn, vi, vf);
        let cl = mk_horner_suffix_closed_app(a, varr, vbase, vn, vp);
        let app = mk_app2(a, vp, vi, vf);
        let imp = mk_c_imp(a, cl, app);
        let rhs = mk_c_forall(a, 5, pty, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let ind_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = hs_pred_ty_fn(&mut a);
        let (varr, vbase, vn, vp, vi, vf) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, pty),
            a.mk_fvar(4, tu32),
            a.mk_fvar(5, u32_u32),
        );
        let hs_unf_c = mk_hs_unf(&mut a);
        let h_cl_t = mk_horner_suffix_closed_app(&mut a, varr, vbase, vn, vp);
        let h_hs_t = mk_horner_suffix_app(&mut a, varr, vbase, vn, vi, vf);
        let mut tp = TheoryProof::new(&mut a);
        let r_hu = tp.ref_thm_concl(unfold_h, hs_unf_c);
        let a_cl = tp.assume(h_cl_t);
        let a_hs = tp.assume(h_hs_t);
        let u = tp.inst_term(
            r_hu,
            vec![
                (0, u32_u32, varr),
                (1, tu32, vbase),
                (2, tu32, vn),
                (3, tu32, vi),
                (4, u32_u32, vf),
            ],
        );
        let fa_p = tp.eq_mp(u, a_hs);
        let imp_p = tp.forall_elim(&logic, fa_p, vp);
        let p_if = tp.mp(&logic, imp_p, a_cl);
        let i1 = tp.disch(&logic, h_hs_t, p_if);
        let fa_if = tp.forall_intro_many(&logic, &[(4, tu32), (5, u32_u32)], i1);
        let i2 = tp.disch(&logic, h_cl_t, fa_if);
        let _fa = tp.forall_intro_many(
            &logic,
            &[(0, u32_u32), (1, tu32), (2, tu32), (3, pty)],
            i2,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let base_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = hs_pred_ty_fn(&mut a);
        let (varr, vbase, vn, vi, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(5, pty),
        );
        let cl_unf_c = mk_cl_unf(&mut a);
        let hs_unf_c = mk_hs_unf(&mut a);
        let (u1, u4, u64_lim) = (mk_u32(&mut a, 1), mk_u32(&mut a, 4), mk_u32(&mut a, 64));
        let i1 = mk_u32_add(&mut a, vi, u1);
        let off = mk_u32_op(&mut a, BlockAluOp::I32Mul, vi, u4);
        let addr = mk_u32_add(&mut a, vbase, off);
        let ci = a.mk_app(varr, addr);
        let cf = mk_lam(&mut a, 12, tu32, ci);
        let h0 = mk_u32_lt(&mut a, vi, u64_lim);
        let h1 = a.mk_eq_typed(tu32, i1, vn);
        let hyp = mk_c_and(&mut a, h0, h1);
        let h_cl_t = mk_horner_suffix_closed_app(&mut a, varr, vbase, vn, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_hu = tp.ref_thm_concl(unfold_h, hs_unf_c);
        let a_h = tp.assume(hyp);
        let a_cl = tp.assume(h_cl_t);
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, varr), (1, tu32, vbase), (2, tu32, vn), (3, pty, vp)]);
        let cl_body = tp.eq_mp(u_cl, a_cl);
        let cb = tp.conj_l(&logic, cl_body);
        let cb_i = tp.forall_elim(&logic, cb, vi);
        let p_res = tp.mp(&logic, cb_i, a_h);
        let imp_cl = tp.disch(&logic, h_cl_t, p_res);
        let fa_p = tp.forall_intro(&logic, 5, pty, imp_cl);
        let u_hs = tp.inst_term(
            r_hu,
            vec![
                (0, u32_u32, varr),
                (1, tu32, vbase),
                (2, tu32, vn),
                (3, tu32, vi),
                (4, u32_u32, cf),
            ],
        );
        let goal = tp.eq_mp_rev(u_hs, fa_p);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(&logic, &[(0, u32_u32), (1, tu32), (2, tu32), (3, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let step_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = hs_pred_ty_fn(&mut a);
        let (varr, vbase, vn, vi, vf, vp, vx) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, pty),
            a.mk_fvar(12, tu32),
        );
        let cl_unf_c = mk_cl_unf(&mut a);
        let hs_unf_c = mk_hs_unf(&mut a);
        let (u1, u4, u64_lim) = (mk_u32(&mut a, 1), mk_u32(&mut a, 4), mk_u32(&mut a, 64));
        let i1 = mk_u32_add(&mut a, vi, u1);
        let off = mk_u32_op(&mut a, BlockAluOp::I32Mul, vi, u4);
        let addr = mk_u32_add(&mut a, vbase, off);
        let ci = a.mk_app(varr, addr);
        let fx = a.mk_app(vf, vx);
        let xfx = mk_u32_op(&mut a, BlockAluOp::I32Mul, vx, fx);
        let sum = mk_u32_add(&mut a, ci, xfx);
        let sf = mk_lam(&mut a, 12, tu32, sum);
        let h0 = mk_u32_lt(&mut a, vi, u64_lim);
        let h1 = mk_u32_lt(&mut a, i1, vn);
        let h2 = mk_horner_suffix_app(&mut a, varr, vbase, vn, i1, vf);
        let hyp = mk_c_and_many(&mut a, &[h0, h1, h2]);
        let h_cl_t = mk_horner_suffix_closed_app(&mut a, varr, vbase, vn, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_hu = tp.ref_thm_concl(unfold_h, hs_unf_c);
        let a_h = tp.assume(hyp);
        let h0_s = tp.conj_l(&logic, a_h);
        let rest = tp.conj_r(&logic, a_h);
        let h1_s = tp.conj_l(&logic, rest);
        let h2_s = tp.conj_r(&logic, rest);

        let a_cl = tp.assume(h_cl_t);
        let u_h2 = tp.inst_term(
            r_hu,
            vec![
                (0, u32_u32, varr),
                (1, tu32, vbase),
                (2, tu32, vn),
                (3, tu32, i1),
                (4, u32_u32, vf),
            ],
        );
        let h2_fa = tp.eq_mp(u_h2, h2_s);
        let h2_imp = tp.forall_elim(&logic, h2_fa, vp);
        let p_next = tp.mp(&logic, h2_imp, a_cl);

        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, varr), (1, tu32, vbase), (2, tu32, vn), (3, pty, vp)]);
        let cl_body = tp.eq_mp(u_cl, a_cl);
        let cs = tp.conj_r(&logic, cl_body);
        let cs_inst = tp.forall_elim_many(&logic, cs, &[vi, vf]);
        let c12 = tp.conj(&logic, h1_s, p_next);
        let c_all = tp.conj(&logic, h0_s, c12);
        let p_res = tp.mp(&logic, cs_inst, c_all);
        let imp_cl = tp.disch(&logic, h_cl_t, p_res);
        let fa_p = tp.forall_intro(&logic, 5, pty, imp_cl);
        let u_hs = tp.inst_term(
            r_hu,
            vec![
                (0, u32_u32, varr),
                (1, tu32, vbase),
                (2, tu32, vn),
                (3, tu32, vi),
                (4, u32_u32, sf),
            ],
        );
        let goal = tp.eq_mp_rev(u_hs, fa_p);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(
            &logic,
            &[(0, u32_u32), (1, tu32), (2, tu32), (3, tu32), (4, u32_u32)],
            imp,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok((closed_def, closed_unfold, def_h, unfold_h, ind_h, base_h, step_h))
}

#[inline(never)]
fn admit_horner_ast_theory(
    core: &mut Core,
    logic: LogicHashes,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash, Hash, Hash, Hash), CoreError> {
    let ha_pred_ty_fn = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let fn_b = a.ty_fun(u32_u32, b);
        let t1 = a.ty_fun(tu32, fn_b);
        let t2 = a.ty_fun(tu32, t1);
        a.ty_fun(tu32, t2)
    };
    let build_closed_rhs = |a: &mut HolArena| {
        let tb = a.ty_bytes();
        let pty = ha_pred_ty_fn(a);
        let (vphi, vp) = (a.mk_fvar(0, tb), a.mk_fvar(1, pty));
        let body = mk_horner_ast_closed_body(a, vphi, vp);
        mk_lam_many(a, &[(0, tb), (1, pty)], body)
    };
    let closed_def = admit_or_reuse_def_const(
        core,
        C_HORNER_AST_CLOSED,
        0,
        register_detvm_sem_sigs,
        build_closed_rhs,
    )?;
    let closed_unfold = admit_unfold_eq(
        core,
        C_HORNER_AST_CLOSED,
        0,
        closed_def,
        |a| vec![a.ty_bytes(), ha_pred_ty_fn(a)],
        register_detvm_sem_sigs,
        build_closed_rhs,
    )?;

    let build_ast_rhs = |a: &mut HolArena| {
        let (tb, tu32) = (a.ty_bytes(), a.ty_u32());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = ha_pred_ty_fn(a);
        let (vphi, vpos, vend, vk, vf, vp) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, pty),
        );
        let cl = mk_horner_ast_closed_app(a, vphi, vp);
        let app = mk_app_many(a, vp, &[vpos, vend, vk, vf]);
        let imp = mk_c_imp(a, cl, app);
        let body = mk_c_forall(a, 5, pty, imp);
        mk_lam_many(
            a,
            &[(0, tb), (1, tu32), (2, tu32), (3, tu32), (4, u32_u32)],
            body,
        )
    };
    let ast_def =
        admit_or_reuse_def_const(core, C_HORNER_AST, 0, register_detvm_sem_sigs, build_ast_rhs)?;
    let ast_unfold = admit_unfold_eq(
        core,
        C_HORNER_AST,
        0,
        ast_def,
        |a| {
            let tu32 = a.ty_u32();
            vec![a.ty_bytes(), tu32, tu32, tu32, a.ty_fun(tu32, tu32)]
        },
        register_detvm_sem_sigs,
        build_ast_rhs,
    )?;

    let mk_cl_unf = |a: &mut HolArena| {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = ha_pred_ty_fn(a);
        let (vphi, vp) = (a.mk_fvar(0, tb), a.mk_fvar(1, pty));
        let lhs = mk_horner_ast_closed_app(a, vphi, vp);
        let rhs = mk_horner_ast_closed_body(a, vphi, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let mk_ha_unf = |a: &mut HolArena| {
        let (tb, tu32, b) = (a.ty_bytes(), a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = ha_pred_ty_fn(a);
        let (vphi, vpos, vend, vk, vf, vp) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, pty),
        );
        let lhs = mk_horner_ast_app(a, vphi, vpos, vend, vk, vf);
        let cl = mk_horner_ast_closed_app(a, vphi, vp);
        let app = mk_app_many(a, vp, &[vpos, vend, vk, vf]);
        let imp = mk_c_imp(a, cl, app);
        let rhs = mk_c_forall(a, 5, pty, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let ind_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tb, tu32) = (a.ty_bytes(), a.ty_u32());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = ha_pred_ty_fn(&mut a);
        let (vphi, vp, vpos, vend, vk, vf) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, pty),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, tu32),
            a.mk_fvar(5, u32_u32),
        );
        let ha_unf_c = mk_ha_unf(&mut a);
        let h_cl_t = mk_horner_ast_closed_app(&mut a, vphi, vp);
        let h_ha_t = mk_horner_ast_app(&mut a, vphi, vpos, vend, vk, vf);
        let mut tp = TheoryProof::new(&mut a);
        let r_hu = tp.ref_thm_concl(ast_unfold, ha_unf_c);
        let a_cl = tp.assume(h_cl_t);
        let a_ha = tp.assume(h_ha_t);
        let u = tp.inst_term(
            r_hu,
            vec![
                (0, tb, vphi),
                (1, tu32, vpos),
                (2, tu32, vend),
                (3, tu32, vk),
                (4, u32_u32, vf),
            ],
        );
        let fa_p = tp.eq_mp(u, a_ha);
        let imp_p = tp.forall_elim(&logic, fa_p, vp);
        let p_res = tp.mp(&logic, imp_p, a_cl);
        let i1 = tp.disch(&logic, h_ha_t, p_res);
        let fa_args = tp.forall_intro_many(&logic, &[(2, tu32), (3, tu32), (4, tu32), (5, u32_u32)], i1);
        let i2 = tp.disch(&logic, h_cl_t, fa_args);
        let _fa = tp.forall_intro_many(&logic, &[(0, tb), (1, pty)], i2);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let lit_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tb, tu32) = (a.ty_bytes(), a.ty_u32());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = ha_pred_ty_fn(&mut a);
        let (vphi, vpos, vp) = (a.mk_fvar(0, tb), a.mk_fvar(1, tu32), a.mk_fvar(5, pty));
        let cl_unf_c = mk_cl_unf(&mut a);
        let ha_unf_c = mk_ha_unf(&mut a);
        let (u1, u5, u7, max_p) = (mk_u32(&mut a, 1), mk_u32(&mut a, 5), mk_u32(&mut a, 7), mk_u32(&mut a, 24_576));
        let len_phi = mk_bytes_len(&mut a, vphi);
        let p1 = mk_u32_add(&mut a, vpos, u1);
        let p5 = mk_u32_add(&mut a, vpos, u5);
        let g0 = mk_bytes_get8(&mut a, vphi, vpos);
        let g1 = mk_bytes_get32(&mut a, vphi, p1);
        let cf = mk_lam(&mut a, 14, tu32, g1);
        let h0 = mk_u32_le(&mut a, vpos, max_p);
        let h1 = mk_u32_le(&mut a, p5, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u7);
        let hyp = mk_c_and_many(&mut a, &[h0, h1, h2]);
        let h_cl_t = mk_horner_ast_closed_app(&mut a, vphi, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_hu = tp.ref_thm_concl(ast_unfold, ha_unf_c);
        let a_h = tp.assume(hyp);
        let a_cl = tp.assume(h_cl_t);
        let u_cl = tp.inst_term(r_cu, vec![(0, tb, vphi), (1, pty, vp)]);
        let cl_body = tp.eq_mp(u_cl, a_cl);
        let c0 = tp.conj_l(&logic, cl_body);
        let c0_p = tp.forall_elim(&logic, c0, vpos);
        let p_res = tp.mp(&logic, c0_p, a_h);
        let imp_cl = tp.disch(&logic, h_cl_t, p_res);
        let fa_p = tp.forall_intro(&logic, 5, pty, imp_cl);
        let u_ha = tp.inst_term(
            r_hu,
            vec![(0, tb, vphi), (1, tu32, vpos), (2, tu32, p5), (3, tu32, u1), (4, u32_u32, cf)],
        );
        let goal = tp.eq_mp_rev(u_ha, fa_p);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(&logic, &[(0, tb), (1, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let step_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tb, tu32) = (a.ty_bytes(), a.ty_u32());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let pty = ha_pred_ty_fn(&mut a);
        let (vphi, vpos, vend, vk, vf, vp, vx) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, pty),
            a.mk_fvar(14, tu32),
        );
        let cl_unf_c = mk_cl_unf(&mut a);
        let ha_unf_c = mk_ha_unf(&mut a);
        let max_p = mk_u32(&mut a, 24_576);
        let len_phi = mk_bytes_len(&mut a, vphi);
        let (u0, u1, u2, u3, u4, u6, u7, u8) = (
            mk_u32(&mut a, 0),
            mk_u32(&mut a, 1),
            mk_u32(&mut a, 2),
            mk_u32(&mut a, 3),
            mk_u32(&mut a, 4),
            mk_u32(&mut a, 6),
            mk_u32(&mut a, 7),
            mk_u32(&mut a, 8),
        );
        let (u12, u13, u17, u18, u22, u23, u24, u25) = (
            mk_u32(&mut a, 12),
            mk_u32(&mut a, 13),
            mk_u32(&mut a, 17),
            mk_u32(&mut a, 18),
            mk_u32(&mut a, 22),
            mk_u32(&mut a, 23),
            mk_u32(&mut a, 24),
            mk_u32(&mut a, 25),
        );
        let (u26, u30, u34, u35, u39, u40, u44, u45, u49, u53, u64_lim) = (
            mk_u32(&mut a, 26),
            mk_u32(&mut a, 30),
            mk_u32(&mut a, 34),
            mk_u32(&mut a, 35),
            mk_u32(&mut a, 39),
            mk_u32(&mut a, 40),
            mk_u32(&mut a, 44),
            mk_u32(&mut a, 45),
            mk_u32(&mut a, 49),
            mk_u32(&mut a, 53),
            mk_u32(&mut a, 64),
        );
        let (op_add, op_mul) = (mk_u32(&mut a, 0x6a), mk_u32(&mut a, 0x6c));
        let p53 = mk_u32_add(&mut a, vpos, u53);
        let p18 = mk_u32_add(&mut a, vpos, u18);
        let g0 = mk_bytes_get8(&mut a, vphi, vpos);
        let c_val = mk_bytes_get32(&mut a, vphi, p18);
        let kp1 = mk_u32_add(&mut a, vk, u1);
        let b8 = |a: &mut HolArena, d: TermId, val: TermId| {
            let addr = mk_u32_add(a, vpos, d);
            let g = mk_bytes_get8(a, vphi, addr);
            a.mk_eq_typed(tu32, g, val)
        };
        let b32 = |a: &mut HolArena, d: TermId, val: TermId| {
            let addr = mk_u32_add(a, vpos, d);
            let g = mk_bytes_get32(a, vphi, addr);
            a.mk_eq_typed(tu32, g, val)
        };
        let items = vec![
            mk_u32_le(&mut a, vpos, max_p),
            mk_u32_le(&mut a, p53, len_phi),
            a.mk_eq_typed(tu32, g0, u3),
            b8(&mut a, u1, u3),
            b8(&mut a, u2, u3),
            b8(&mut a, u3, u2),
            b32(&mut a, u4, u4),
            b32(&mut a, u8, u0),
            b8(&mut a, u12, u7),
            b32(&mut a, u13, op_add),
            b8(&mut a, u17, u7),
            b8(&mut a, u22, u3),
            b8(&mut a, u23, u3),
            b8(&mut a, u24, u3),
            b8(&mut a, u25, u2),
            b32(&mut a, u26, u4),
            b32(&mut a, u30, u0),
            b8(&mut a, u34, u7),
            b32(&mut a, u35, op_mul),
            b8(&mut a, u39, u0),
            b32(&mut a, u40, u0),
            b8(&mut a, u44, u1),
            b32(&mut a, u45, u6),
            b32(&mut a, u49, u0),
            mk_u32_lt(&mut a, vk, u64_lim),
            mk_horner_ast_app(&mut a, vphi, p53, vend, vk, vf),
        ];
        let hyp = mk_c_and_many(&mut a, &items);
        let fx = a.mk_app(vf, vx);
        let xfx = mk_u32_op(&mut a, BlockAluOp::I32Mul, vx, fx);
        let sum = mk_u32_add(&mut a, c_val, xfx);
        let sf = mk_lam(&mut a, 14, tu32, sum);
        let h_cl_t = mk_horner_ast_closed_app(&mut a, vphi, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_cu = tp.ref_thm_concl(closed_unfold, cl_unf_c);
        let r_hu = tp.ref_thm_concl(ast_unfold, ha_unf_c);
        let a_h = tp.assume(hyp);
        // Split all 26 conjuncts
        let mut parts = Vec::with_capacity(26);
        let mut cur = a_h;
        for _ in 0..25 {
            parts.push(tp.conj_l(&logic, cur));
            cur = tp.conj_r(&logic, cur);
        }
        parts.push(cur);

        let a_cl = tp.assume(h_cl_t);
        let u_rec = tp.inst_term(
            r_hu,
            vec![(0, tb, vphi), (1, tu32, p53), (2, tu32, vend), (3, tu32, vk), (4, u32_u32, vf)],
        );
        let rec_fa = tp.eq_mp(u_rec, parts[25]);
        let rec_imp = tp.forall_elim(&logic, rec_fa, vp);
        let p_rec = tp.mp(&logic, rec_imp, a_cl);
        parts[25] = p_rec;

        let mut rebuilt = parts[25];
        for &p in parts[..25].iter().rev() {
            rebuilt = tp.conj(&logic, p, rebuilt);
        }

        let u_cl = tp.inst_term(r_cu, vec![(0, tb, vphi), (1, pty, vp)]);
        let cl_body = tp.eq_mp(u_cl, a_cl);
        let cs = tp.conj_r(&logic, cl_body);
        let cs_inst = tp.forall_elim_many(&logic, cs, &[vpos, vend, vk, vf]);
        let p_res = tp.mp(&logic, cs_inst, rebuilt);
        let imp_cl = tp.disch(&logic, h_cl_t, p_res);
        let fa_p = tp.forall_intro(&logic, 5, pty, imp_cl);
        let u_ha = tp.inst_term(
            r_hu,
            vec![(0, tb, vphi), (1, tu32, vpos), (2, tu32, vend), (3, tu32, kp1), (4, u32_u32, sf)],
        );
        let goal = tp.eq_mp_rev(u_ha, fa_p);
        let imp = tp.disch(&logic, hyp, goal);
        let _fa = tp.forall_intro_many(
            &logic,
            &[(0, tb), (1, tu32), (2, tu32), (3, tu32), (4, u32_u32)],
            imp,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let build_pp_rhs = |a: &mut HolArena| {
        let (tb, tu32) = (a.ty_bytes(), a.ty_u32());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (vphi, vpos, vend, vf) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, u32_u32),
        );
        let body = mk_poly_parsed_body(a, vphi, vpos, vend, vf);
        mk_lam_many(a, &[(0, tb), (1, tu32), (2, tu32), (3, u32_u32)], body)
    };
    let pp_def = admit_or_reuse_def_const(core, C_POLY_PARSED, 0, register_detvm_sem_sigs, build_pp_rhs)?;
    let pp_unfold = admit_unfold_eq(
        core,
        C_POLY_PARSED,
        0,
        pp_def,
        |a| {
            let tu32 = a.ty_u32();
            vec![a.ty_bytes(), tu32, tu32, a.ty_fun(tu32, tu32)]
        },
        register_detvm_sem_sigs,
        build_pp_rhs,
    )?;

    Ok((
        closed_def,
        closed_unfold,
        ast_def,
        ast_unfold,
        ind_h,
        lit_h,
        step_h,
        pp_def,
        pp_unfold,
    ))
}

pub fn mk_u32_bounded_ind_64_concl(a: &mut HolArena) -> TermId {
    let (tu32, b) = (a.ty_u32(), a.ty_bool());
    let pty = a.ty_fun(tu32, b);
    let (vp, vk) = (a.mk_fvar(0, pty), a.mk_fvar(1, tu32));
    let (u0, u1, u64_lim) = (mk_u32(a, 0), mk_u32(a, 1), mk_u32(a, 64));
    let p0 = a.mk_app(vp, u0);
    let step = {
        let lt = mk_u32_lt(a, vk, u64_lim);
        let pk = a.mk_app(vp, vk);
        let kp1 = mk_u32_add(a, vk, u1);
        let pkp1 = a.mk_app(vp, kp1);
        let h = a.mk_and(lt, pk);
        let imp = a.mk_imp(h, pkp1);
        a.mk_forall(1, tu32, imp)
    };
    let concl = {
        let le = mk_u32_le(a, vk, u64_lim);
        let pk = a.mk_app(vp, vk);
        let imp = a.mk_imp(le, pk);
        a.mk_forall(1, tu32, imp)
    };
    let hyp = a.mk_and(p0, step);
    let imp = a.mk_imp(hyp, concl);
    a.mk_forall(0, pty, imp)
}

#[inline(never)]
fn admit_u32_bounded_ind_64(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
    u32_not_lt_zero: Hash,
    u32_lt_succ_split: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (tu32, b) = (a.ty_u32(), a.ty_bool());
    let pty = a.ty_fun(tu32, b);
    let (vp, vk) = (a.mk_fvar(0, pty), a.mk_fvar(1, tu32));
    let (u0, u1, u64_lim, u65_lim) = (mk_u32(&mut a, 0), mk_u32(&mut a, 1), mk_u32(&mut a, 64), mk_u32(&mut a, 65));

    let nlt0_c = {
        let va = a.mk_fvar(0, tu32);
        let lt = mk_u32_lt(&mut a, va, u0);
        let n = a.mk_not(lt);
        a.mk_forall(0, tu32, n)
    };
    let split_c = {
        let (x, n) = (a.mk_fvar(0, tu32), a.mk_fvar(1, tu32));
        let np1 = mk_u32_add(&mut a, n, u1);
        let lt_np1 = mk_u32_lt(&mut a, x, np1);
        let eq = a.mk_eq_typed(tu32, x, n);
        let lt_n = mk_u32_lt(&mut a, x, n);
        let dis = a.mk_or(eq, lt_n);
        let imp = a.mk_imp(lt_np1, dis);
        let f1 = a.mk_forall(1, tu32, imp);
        a.mk_forall(0, tu32, f1)
    };

    let p0_t = a.mk_app(vp, u0);
    let step_t = {
        let lt = mk_u32_lt(&mut a, vk, u64_lim);
        let pk = a.mk_app(vp, vk);
        let kp1 = mk_u32_add(&mut a, vk, u1);
        let pkp1 = a.mk_app(vp, kp1);
        let h = a.mk_and(lt, pk);
        let imp = a.mk_imp(h, pkp1);
        a.mk_forall(1, tu32, imp)
    };
    let hyp_t = a.mk_and(p0_t, step_t);
    let k_le_64_t = mk_u32_le(&mut a, vk, u64_lim);
    let pk_t = a.mk_app(vp, vk);
    let concl_target = mk_u32_bounded_ind_64_concl(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
    let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
    let rs = pl.p_and_split(&mut tp, ra, 35);
    let r_nlt0 = tp.ref_thm_concl(u32_not_lt_zero, nlt0_c);
    let r_split = tp.ref_thm_concl(u32_lt_succ_split, split_c);

    let a_hyp = tp.assume(hyp_t);
    let p0 = pl.p_and_l(&mut tp, a_hyp);
    let h_step = pl.p_and_r(&mut tp, a_hyp);

    // Derive P(0), P(1), ..., P(64)
    let mut p_vals = Vec::with_capacity(65);
    p_vals.push(p0);
    for m in 0..64u32 {
        let lm = mk_u32(tp.arena_mut(), m);
        let lt_m_64 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, m, 64);
        let inst = pl.p_forall_elim(&mut tp, h_step, lm);
        let both = pl.p_and_intro(&mut tp, lt_m_64, p_vals[m as usize]);
        let p_m1 = pl.p_imp_elim(&mut tp, inst, both);
        let add_eq = alu_eval_step(&mut tp, BlockAluOp::I32Add, m, 1);
        let r_vp = tp.refl(vp);
        let rw = tp.mk_comb(r_vp, add_eq);
        p_vals.push(tp.eq_mp(rw, p_m1));
    }

    // Assume k <= 64 -> k < 65 -> split down to k = 0 \/ ... \/ k = 64
    let a_le = tp.assume(k_le_64_t);
    let lt_64_65 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 64, 65);
    let r13 = pl.p_forall_elim_many(&mut tp, rs[12], &[vk, u64_lim, u65_lim]);
    let h13 = pl.p_and_intro(&mut tp, a_le, lt_64_65);
    let k_lt_65 = pl.p_imp_elim(&mut tp, r13, h13);

    // Recursive downward split: given `vk < n` (for `n = 0..=65`), prove `P(vk)`.
    let mut cur_lt_to_pk = {
        let lt0 = mk_u32_lt(tp.arena_mut(), vk, u0);
        let a_lt0 = tp.assume(lt0);
        let nlt = pl.p_forall_elim(&mut tp, r_nlt0, vk);
        let th = pl.p_exfalso(&mut tp, nlt, a_lt0, pk_t);
        tp.disch(&logic, lt0, th)
    };
    for n in 0..65u32 {
        let ln = mk_u32(tp.arena_mut(), n);
        let lnp1 = mk_u32(tp.arena_mut(), n + 1);
        let lt_np1_t = mk_u32_lt(tp.arena_mut(), vk, lnp1);
        let a_lt_np1 = tp.assume(lt_np1_t);
        let add_eq = alu_eval_step(&mut tp, BlockAluOp::I32Add, n, 1);
        let add_eq_s = tp.sym(add_eq);
        let lt_ctx = {
            let aa = tp.arena_mut();
            let vx = aa.mk_fvar(20, tu32);
            let lt = mk_u32_lt(aa, vk, vx);
            mk_lam(aa, 20, tu32, lt)
        };
        let rw_lt = tp.rewrite_ctx(lt_ctx, add_eq_s);
        let lt_add = tp.eq_mp(rw_lt, a_lt_np1);
        let sp_inst = pl.p_forall_elim_many(&mut tp, r_split, &[vk, ln]);
        let dis = pl.p_imp_elim(&mut tp, sp_inst, lt_add);

        let eq_t = tp.arena_mut().mk_eq_typed(tu32, vk, ln);
        let a_eq = tp.assume(eq_t);
        let eq_s = tp.sym(a_eq);
        let r_vp = tp.refl(vp);
        let rw_p = tp.mk_comb(r_vp, eq_s);
        let pk_from_eq = tp.eq_mp(rw_p, p_vals[n as usize]);
        let imp_eq = tp.disch(&logic, eq_t, pk_from_eq);

        let pk_here = pl.p_or_elim(&mut tp, dis, imp_eq, cur_lt_to_pk);
        cur_lt_to_pk = tp.disch(&logic, lt_np1_t, pk_here);
    }

    let pk_final = tp.mp(&logic, cur_lt_to_pk, k_lt_65);
    let imp_le = pl.p_imp_intro(&mut tp, k_le_64_t, pk_final);
    let fa_k = pl.p_forall_intro(&mut tp, 1, tu32, imp_le);
    let imp_all = pl.p_imp_intro(&mut tp, hyp_t, fa_k);
    let th = pl.p_forall_intro(&mut tp, 0, pty, imp_all);
    debug_assert_eq!(th.concl, concl_target);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

pub fn mk_horner_suffix_inv_concl(a: &mut HolArena) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let (varr, vbase, vn, vi, vf, vg, vx) = (
        a.mk_fvar(0, u32_u32),
        a.mk_fvar(1, tu32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, u32_u32),
        a.mk_fvar(11, u32_u32),
        a.mk_fvar(12, tu32),
    );
    let (u1, u4, u64_lim) = (mk_u32(a, 1), mk_u32(a, 4), mk_u32(a, 64));
    let i1 = mk_u32_add(a, vi, u1);
    let off = mk_u32_op(a, BlockAluOp::I32Mul, vi, u4);
    let addr = mk_u32_add(a, vbase, off);
    let ci = a.mk_app(varr, addr);
    let fx = a.mk_app(vf, vx);

    let b1 = {
        let eq_n = a.mk_eq_typed(tu32, i1, vn);
        let eq_f = a.mk_eq_typed(tu32, fx, ci);
        let fa_x = mk_c_forall(a, 12, tu32, eq_f);
        mk_c_and(a, eq_n, fa_x)
    };
    let b2 = {
        let lt_n = mk_u32_lt(a, i1, vn);
        let hs_next = mk_horner_suffix_app(a, varr, vbase, vn, i1, vg);
        let gx = a.mk_app(vg, vx);
        let xgx = mk_u32_op(a, BlockAluOp::I32Mul, vx, gx);
        let sum = mk_u32_add(a, ci, xgx);
        let eq_f = a.mk_eq_typed(tu32, fx, sum);
        let fa_x = mk_c_forall(a, 12, tu32, eq_f);
        let conj = mk_c_and(a, hs_next, fa_x);
        let ex_g = mk_c_exists(a, 11, u32_u32, conj);
        mk_c_and(a, lt_n, ex_g)
    };
    let i_lt_64 = mk_u32_lt(a, vi, u64_lim);
    let dis = mk_c_or(a, b1, b2);
    let rhs = mk_c_and(a, i_lt_64, dis);
    let lhs = mk_horner_suffix_app(a, varr, vbase, vn, vi, vf);
    let imp = mk_c_imp(a, lhs, rhs);
    mk_forall_many(
        a,
        &[(0, u32_u32), (1, tu32), (2, tu32), (3, tu32), (4, u32_u32)],
        imp,
    )
}

pub fn mk_horner_suffix_frame_concl(a: &mut HolArena) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let (va1, va0, vbase, vn, vi, vf, vj) = (
        a.mk_fvar(0, u32_u32),
        a.mk_fvar(1, u32_u32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, tu32),
        a.mk_fvar(5, u32_u32),
        a.mk_fvar(10, tu32),
    );
    let u4 = mk_u32(a, 4);
    let ag = {
        let lt = mk_u32_lt(a, vj, vn);
        let off = mk_u32_op(a, BlockAluOp::I32Mul, vj, u4);
        let addr = mk_u32_add(a, vbase, off);
        let l = a.mk_app(va1, addr);
        let r = a.mk_app(va0, addr);
        let eq = a.mk_eq_typed(tu32, l, r);
        let imp = mk_c_imp(a, lt, eq);
        mk_c_forall(a, 10, tu32, imp)
    };
    let hs0 = mk_horner_suffix_app(a, va0, vbase, vn, vi, vf);
    let hs1 = mk_horner_suffix_app(a, va1, vbase, vn, vi, vf);
    let hyp = mk_c_and(a, hs0, ag);
    let imp = mk_c_imp(a, hyp, hs1);
    mk_forall_many(
        a,
        &[
            (0, u32_u32),
            (1, u32_u32),
            (2, tu32),
            (3, tu32),
            (4, tu32),
            (5, u32_u32),
        ],
        imp,
    )
}

pub fn mk_horner_suffix_eq_concl(a: &mut HolArena) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let (va1, va2, vb1, vb2, vn, vi, vf1, vf2, vj, vx) = (
        a.mk_fvar(0, u32_u32),
        a.mk_fvar(1, u32_u32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, tu32),
        a.mk_fvar(4, tu32),
        a.mk_fvar(5, tu32),
        a.mk_fvar(6, u32_u32),
        a.mk_fvar(7, u32_u32),
        a.mk_fvar(10, tu32),
        a.mk_fvar(11, tu32),
    );
    let u4 = mk_u32(a, 4);
    let ag = {
        let lt = mk_u32_lt(a, vj, vn);
        let off = mk_u32_op(a, BlockAluOp::I32Mul, vj, u4);
        let a1 = mk_u32_add(a, vb1, off);
        let a2 = mk_u32_add(a, vb2, off);
        let l = a.mk_app(va1, a1);
        let r = a.mk_app(va2, a2);
        let eq = a.mk_eq_typed(tu32, l, r);
        let imp = mk_c_imp(a, lt, eq);
        mk_c_forall(a, 10, tu32, imp)
    };
    let hs1 = mk_horner_suffix_app(a, va1, vb1, vn, vi, vf1);
    let hs2 = mk_horner_suffix_app(a, va2, vb2, vn, vi, vf2);
    let hyp = mk_c_and_many(a, &[ag, hs1, hs2]);
    let f1x = a.mk_app(vf1, vx);
    let f2x = a.mk_app(vf2, vx);
    let eq_fx = a.mk_eq_typed(tu32, f1x, f2x);
    let concl = mk_c_forall(a, 11, tu32, eq_fx);
    let imp = mk_c_imp(a, hyp, concl);
    mk_forall_many(
        a,
        &[
            (0, u32_u32),
            (1, u32_u32),
            (2, tu32),
            (3, tu32),
            (4, tu32),
            (5, tu32),
            (6, u32_u32),
            (7, u32_u32),
        ],
        imp,
    )
}

pub fn mk_horner_suffix_add_concl(a: &mut HolArena) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let (vaa, vba, vna, vfa, vab, vbb, vnb, vfb, vad, vbd, vnmax) = (
        a.mk_fvar(0, u32_u32),
        a.mk_fvar(1, tu32),
        a.mk_fvar(2, tu32),
        a.mk_fvar(3, u32_u32),
        a.mk_fvar(4, u32_u32),
        a.mk_fvar(5, tu32),
        a.mk_fvar(6, tu32),
        a.mk_fvar(7, u32_u32),
        a.mk_fvar(8, u32_u32),
        a.mk_fvar(9, tu32),
        a.mk_fvar(10, tu32),
    );
    let (vj, vfd, vx) = (a.mk_fvar(11, tu32), a.mk_fvar(12, u32_u32), a.mk_fvar(13, tu32));
    let (u0, u1, u4, u64_lim) = (mk_u32(a, 0), mk_u32(a, 1), mk_u32(a, 4), mk_u32(a, 64));

    let fold_cond = {
        let j_lt_m = mk_u32_lt(a, vj, vnmax);
        let j_lt_a = mk_u32_lt(a, vj, vna);
        let j_lt_b = mk_u32_lt(a, vj, vnb);
        let nj_lt_a = mk_c_not(a, j_lt_a);
        let nj_lt_b = mk_c_not(a, j_lt_b);
        let off = mk_u32_op(a, BlockAluOp::I32Mul, vj, u4);
        let aa = mk_u32_add(a, vba, off);
        let ab = mk_u32_add(a, vbb, off);
        let ad = mk_u32_add(a, vbd, off);
        let ca = a.mk_app(vaa, aa);
        let cb = a.mk_app(vab, ab);
        let cd = a.mk_app(vad, ad);
        let sum = mk_u32_add(a, ca, cb);

        let c1 = {
            let h = mk_c_and(a, j_lt_a, j_lt_b);
            let e = a.mk_eq_typed(tu32, cd, sum);
            mk_c_imp(a, h, e)
        };
        let c2 = {
            let h = mk_c_and(a, j_lt_a, nj_lt_b);
            let e = a.mk_eq_typed(tu32, cd, ca);
            mk_c_imp(a, h, e)
        };
        let c3 = {
            let h = mk_c_and(a, nj_lt_a, j_lt_b);
            let e = a.mk_eq_typed(tu32, cd, cb);
            mk_c_imp(a, h, e)
        };
        let all3 = mk_c_and_many(a, &[c1, c2, c3]);
        let imp = mk_c_imp(a, j_lt_m, all3);
        mk_c_forall(a, 11, tu32, imp)
    };

    let h0 = mk_u32_le(a, u1, vna);
    let h1 = mk_u32_le(a, vna, vnmax);
    let h2 = mk_u32_le(a, u1, vnb);
    let h3 = mk_u32_le(a, vnb, vnmax);
    let h4 = mk_u32_le(a, vnmax, u64_lim);
    let h5 = {
        let ea = a.mk_eq_typed(tu32, vna, vnmax);
        let eb = a.mk_eq_typed(tu32, vnb, vnmax);
        mk_c_or(a, ea, eb)
    };
    let h6 = mk_horner_suffix_app(a, vaa, vba, vna, u0, vfa);
    let h7 = mk_horner_suffix_app(a, vab, vbb, vnb, u0, vfb);
    let hyp = mk_c_and_many(a, &[h0, h1, h2, h3, h4, h5, h6, h7, fold_cond]);

    let hs_d = mk_horner_suffix_app(a, vad, vbd, vnmax, u0, vfd);
    let eq_fx = {
        let fdx = a.mk_app(vfd, vx);
        let fax = a.mk_app(vfa, vx);
        let fbx = a.mk_app(vfb, vx);
        let sum = mk_u32_add(a, fax, fbx);
        let e = a.mk_eq_typed(tu32, fdx, sum);
        mk_c_forall(a, 13, tu32, e)
    };
    let post_body = mk_c_and(a, hs_d, eq_fx);
    let post = mk_c_exists(a, 12, u32_u32, post_body);
    let imp = mk_c_imp(a, hyp, post);
    mk_forall_many(
        a,
        &[
            (0, u32_u32),
            (1, tu32),
            (2, tu32),
            (3, u32_u32),
            (4, u32_u32),
            (5, tu32),
            (6, tu32),
            (7, u32_u32),
            (8, u32_u32),
            (9, tu32),
            (10, tu32),
        ],
        imp,
    )
}

pub fn mk_budget_laws_concl(a: &mut HolArena, const_id: u32, step: u64) -> TermId {
    let (tu32, tu64) = (a.ty_u32(), a.ty_u64());
    let vk = a.mk_fvar(0, tu32);
    let (u1, u64_lim) = (mk_u32(a, 1), mk_u32(a, 64));
    let b1 = mk_app1(a, const_id, u1);
    let st0 = mk_u64(a, step);
    let c0 = a.mk_eq_typed(tu64, b1, st0);
    let c1 = {
        let lt = mk_u32_lt(a, vk, u64_lim);
        let kp1 = mk_u32_add(a, vk, u1);
        let lhs = mk_app1(a, const_id, kp1);
        let bk = mk_app1(a, const_id, vk);
        let st = mk_u64(a, step);
        let rhs = mk_u64_add(a, bk, st);
        let eq = a.mk_eq_typed(tu64, lhs, rhs);
        let imp = a.mk_imp(lt, eq);
        a.mk_forall(0, tu32, imp)
    };
    let c2 = {
        let le = mk_u32_le(a, vk, u64_lim);
        let bk = mk_app1(a, const_id, vk);
        let mx = mk_u64(a, 64 * step);
        let ule = mk_u64_le(a, bk, mx);
        let imp = a.mk_imp(le, ule);
        a.mk_forall(0, tu32, imp)
    };
    mk_p_and_many(a, &[c0, c1, c2])
}

fn dest_c_bin(a: &HolArena, t: TermId, c: u32) -> Option<(u32, TermId, TermId)> {
    let (l, r) = dest_binop_const(a, t, c).ok()?;
    Some((c, l, r))
}

/// Helper: given `i < 64` and `i + 1 <= n`, proves `i < n`.
fn prove_i_lt_n_of_succ_le(
    tp: &mut TheoryProof<'_>,
    pl: &PrimLogic,
    rs: &[Step],
    vi: TermId,
    vn: TermId,
    i_lt_64: Step,
    i1_le_n: Step,
) -> Step {
    let tu32 = tp.arena().ty_u32();
    let (u0, u1, u64_lim, q2) = (
        mk_u32(tp.arena_mut(), 0),
        mk_u32(tp.arena_mut(), 1),
        mk_u32(tp.arena_mut(), 64),
        mk_u32(tp.arena_mut(), 0x3FFF_FFFF),
    );
    let i_le_64 = {
        let inst = pl.p_forall_elim_many(tp, rs[13], &[vi, u64_lim]);
        pl.p_imp_elim(tp, inst, i_lt_64)
    };
    let le_64_q2 = alu_eval_step(tp, BlockAluOp::I32LeU, 64, 0x3FFF_FFFF);
    let i_le_q2 = le_trans_step(tp, pl, rs[10], vi, u64_lim, q2, i_le_64, le_64_q2);
    let le_1_q2 = alu_eval_step(tp, BlockAluOp::I32LeU, 1, 0x3FFF_FFFF);
    let lt_0_1 = alu_eval_step(tp, BlockAluOp::I32LtU, 0, 1);
    let r34 = pl.p_forall_elim_many(tp, rs[33], &[vi, u1, u0]);
    let h34 = pl.p_and_many(tp, &[i_le_q2, le_1_q2, lt_0_1]);
    let r34_res = pl.p_imp_elim(tp, r34, h34);
    let i0_lt_i1 = pl.p_and_l(tp, r34_res);
    let r3_i = pl.p_forall_elim(tp, rs[2], vi);
    let i1 = mk_u32_add(tp.arena_mut(), vi, u1);
    let ctx = {
        let a = tp.arena_mut();
        let x = a.mk_fvar(30, tu32);
        let lt = mk_u32_lt(a, x, i1);
        mk_lam(a, 30, tu32, lt)
    };
    let rw = tp.rewrite_ctx(ctx, r3_i);
    let i_lt_i1 = tp.eq_mp(rw, i0_lt_i1);
    lt_le_trans_step(tp, pl, rs[11], vi, i1, vn, i_lt_i1, i1_le_n)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn admit_horner_suffix_lemmas(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
    u32_bounded_ind_64: Hash,
    horner_suffix_closed_unfold: Hash,
    horner_suffix_ind: Hash,
    horner_suffix_base: Hash,
    horner_suffix_step: Hash,
) -> Result<(Hash, Hash, Hash, Hash), CoreError> {
    let mk_hs_ind_c = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let fn_b = a.ty_fun(u32_u32, b);
        let pty = a.ty_fun(tu32, fn_b);
        let (varr, vbase, vn, vp, vi, vf) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, pty),
            a.mk_fvar(4, tu32),
            a.mk_fvar(5, u32_u32),
        );
        let cl = mk_horner_suffix_closed_app(a, varr, vbase, vn, vp);
        let hs = mk_horner_suffix_app(a, varr, vbase, vn, vi, vf);
        let app = mk_app2(a, vp, vi, vf);
        let i1 = mk_c_imp(a, hs, app);
        let fa = mk_forall_many(a, &[(4, tu32), (5, u32_u32)], i1);
        let i2 = mk_c_imp(a, cl, fa);
        mk_forall_many(a, &[(0, u32_u32), (1, tu32), (2, tu32), (3, pty)], i2)
    };
    let mk_hs_cl_unf_c = |a: &mut HolArena| {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let fn_b = a.ty_fun(u32_u32, b);
        let pty = a.ty_fun(tu32, fn_b);
        let (varr, vbase, vn, vp) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, pty),
        );
        let lhs = mk_horner_suffix_closed_app(a, varr, vbase, vn, vp);
        let rhs = mk_horner_suffix_closed_body(a, varr, vbase, vn, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let mk_hs_base_c = |a: &mut HolArena| {
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (varr, vbase, vn, vi) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
        );
        let (u1, u4, u64_lim) = (mk_u32(a, 1), mk_u32(a, 4), mk_u32(a, 64));
        let i1 = mk_u32_add(a, vi, u1);
        let off = mk_u32_op(a, BlockAluOp::I32Mul, vi, u4);
        let addr = mk_u32_add(a, vbase, off);
        let ci = a.mk_app(varr, addr);
        let cf = mk_lam(a, 12, tu32, ci);
        let _t1 = mk_u32_lt(a, vi, u64_lim);
        let _t2 = a.mk_eq_typed(tu32, i1, vn);
        let h = mk_c_and(a, _t1, _t2);
        let conc = mk_horner_suffix_app(a, varr, vbase, vn, vi, cf);
        let imp = mk_c_imp(a, h, conc);
        mk_forall_many(a, &[(0, u32_u32), (1, tu32), (2, tu32), (3, tu32)], imp)
    };
    let mk_hs_step_c = |a: &mut HolArena| {
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (varr, vbase, vn, vi, vf, vx) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(12, tu32),
        );
        let (u1, u4, u64_lim) = (mk_u32(a, 1), mk_u32(a, 4), mk_u32(a, 64));
        let i1 = mk_u32_add(a, vi, u1);
        let off = mk_u32_op(a, BlockAluOp::I32Mul, vi, u4);
        let addr = mk_u32_add(a, vbase, off);
        let ci = a.mk_app(varr, addr);
        let fx = a.mk_app(vf, vx);
        let xfx = mk_u32_op(a, BlockAluOp::I32Mul, vx, fx);
        let sum = mk_u32_add(a, ci, xfx);
        let sf = mk_lam(a, 12, tu32, sum);
        let h0 = mk_u32_lt(a, vi, u64_lim);
        let h1 = mk_u32_lt(a, i1, vn);
        let h2 = mk_horner_suffix_app(a, varr, vbase, vn, i1, vf);
        let h = mk_c_and_many(a, &[h0, h1, h2]);
        let conc = mk_horner_suffix_app(a, varr, vbase, vn, vi, sf);
        let imp = mk_c_imp(a, h, conc);
        mk_forall_many(
            a,
            &[(0, u32_u32), (1, tu32), (2, tu32), (3, tu32), (4, u32_u32)],
            imp,
        )
    };

    // 1. horner_suffix_inv
    let inv_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let _t3 = a.ty_fun(u32_u32, b);
        let pty = a.ty_fun(tu32, _t3);
        let (varr, vbase, vn, vi, vf, vg, vx) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(11, u32_u32),
            a.mk_fvar(12, tu32),
        );
        let (u1, u4, u64_lim) = (mk_u32(&mut a, 1), mk_u32(&mut a, 4), mk_u32(&mut a, 64));
        let ind_c = mk_hs_ind_c(&mut a);
        let cl_unf_c = mk_hs_cl_unf_c(&mut a);
        let base_c = mk_hs_base_c(&mut a);
        let step_c = mk_hs_step_c(&mut a);
        let target = mk_horner_suffix_inv_concl(&mut a);

        let inv_body = |a: &mut HolArena, i_t: TermId, f_t: TermId| {
            let i1 = mk_u32_add(a, i_t, u1);
            let off = mk_u32_op(a, BlockAluOp::I32Mul, i_t, u4);
            let addr = mk_u32_add(a, vbase, off);
            let ci = a.mk_app(varr, addr);
            let fx = a.mk_app(f_t, vx);
            let b1 = {
                let eq_n = a.mk_eq_typed(tu32, i1, vn);
                let eq_f = a.mk_eq_typed(tu32, fx, ci);
                let fa_x = mk_c_forall(a, 12, tu32, eq_f);
                mk_c_and(a, eq_n, fa_x)
            };
            let b2 = {
                let lt_n = mk_u32_lt(a, i1, vn);
                let hs_next = mk_horner_suffix_app(a, varr, vbase, vn, i1, vg);
                let gx = a.mk_app(vg, vx);
                let xgx = mk_u32_op(a, BlockAluOp::I32Mul, vx, gx);
                let sum = mk_u32_add(a, ci, xgx);
                let eq_f = a.mk_eq_typed(tu32, fx, sum);
                let fa_x = mk_c_forall(a, 12, tu32, eq_f);
                let _t4 = mk_c_and(a, hs_next, fa_x);
                let ex_g = mk_c_exists(a, 11, u32_u32, _t4);
                mk_c_and(a, lt_n, ex_g)
            };
            let lt64 = mk_u32_lt(a, i_t, u64_lim);
            let _t1001 = mk_c_or(a, b1, b2);
            mk_c_and(a, lt64, _t1001)
        };
        let pred_body = {
            let hs = mk_horner_suffix_app(&mut a, varr, vbase, vn, vi, vf);
            let ib = inv_body(&mut a, vi, vf);
            mk_c_and(&mut a, hs, ib)
        };
        let pred = mk_lam_many(&mut a, &[(3, tu32), (4, u32_u32)], pred_body);

        let mut tp = TheoryProof::new(&mut a);
        let r_ind = tp.ref_thm_concl(horner_suffix_ind, ind_c);
        let r_cu = tp.ref_thm_concl(horner_suffix_closed_unfold, cl_unf_c);
        let r_base = tp.ref_thm_concl(horner_suffix_base, base_c);
        let r_step = tp.ref_thm_concl(horner_suffix_step, step_c);

        // Closure base clause
        let cl_base = {
            let _t5 = tp.arena_mut();
            let i1 = mk_u32_add(_t5, vi, u1);
            let _t6 = tp.arena_mut();
            let off = mk_u32_op(_t6, BlockAluOp::I32Mul, vi, u4);
            let _t7 = tp.arena_mut();
            let addr = mk_u32_add(_t7, vbase, off);
            let ci = tp.arena_mut().mk_app(varr, addr);
            let _t8 = tp.arena_mut();
            let cf = mk_lam(_t8, 12, tu32, ci);
            let h_t = {
                let a = tp.arena_mut();
                let _t1002 = mk_u32_lt(a, vi, u64_lim);
                let _t1003 = a.mk_eq_typed(tu32, i1, vn);
                mk_c_and(a, _t1002, _t1003)
            };
            let a_h = tp.assume(h_t);
            let h0 = tp.conj_l(&logic, a_h);
            let h1 = tp.conj_r(&logic, a_h);
            let _t9 = tp.forall_elim_many(&logic, r_base, &[varr, vbase, vn, vi]);
            let hs_th = tp.mp(&logic, _t9, a_h);
            let b_cf = tp.beta(cf, vx);
            let fa_x = tp.forall_intro(&logic, 12, tu32, b_cf);
            let b1_th = tp.conj(&logic, h1, fa_x);
            let b2_t = {
                let a = tp.arena_mut();
                let lt_n = mk_u32_lt(a, i1, vn);
                let hs_next = mk_horner_suffix_app(a, varr, vbase, vn, i1, vg);
                let gx = a.mk_app(vg, vx);
                let xgx = mk_u32_op(a, BlockAluOp::I32Mul, vx, gx);
                let sum = mk_u32_add(a, ci, xgx);
                let fx = a.mk_app(cf, vx);
                let eq_f = a.mk_eq_typed(tu32, fx, sum);
                let fa_x = mk_c_forall(a, 12, tu32, eq_f);
                let _t10 = mk_c_and(a, hs_next, fa_x);
                let ex_g = mk_c_exists(a, 11, u32_u32, _t10);
                mk_c_and(a, lt_n, ex_g)
            };
            let dis = tp.or_intro_l(&logic, b1_th, b2_t);
            let inv_th = tp.conj(&logic, h0, dis);
            let both = tp.conj(&logic, hs_th, inv_th);
            let p_app = {
                let b1 = tp.beta(pred, vi);
                let p_i = tp.arena_mut().mk_app(pred, vi);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let r_cf = tp.refl(cf);
                let comb = tp.mk_comb(b1, r_cf);
                let b2 = tp.beta(rhs1, cf);
                let eq = tp.trans(comb, b2);
                let _ = p_i;
                tp.eq_mp_rev(eq, both)
            };
            let imp = tp.disch(&logic, h_t, p_app);
            tp.forall_intro(&logic, 3, tu32, imp)
        };

        // Closure step clause
        let cl_step = {
            let _t11 = tp.arena_mut();
            let i1 = mk_u32_add(_t11, vi, u1);
            let _t12 = tp.arena_mut();
            let off = mk_u32_op(_t12, BlockAluOp::I32Mul, vi, u4);
            let _t13 = tp.arena_mut();
            let addr = mk_u32_add(_t13, vbase, off);
            let ci = tp.arena_mut().mk_app(varr, addr);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let _t14 = tp.arena_mut();
            let xfx = mk_u32_op(_t14, BlockAluOp::I32Mul, vx, fx);
            let _t15 = tp.arena_mut();
            let sum = mk_u32_add(_t15, ci, xfx);
            let _t16 = tp.arena_mut();
            let sf = mk_lam(_t16, 12, tu32, sum);
            let _t17 = tp.arena_mut();
            let p_i1_f = mk_app2(_t17, pred, i1, vf);
            let h_t = {
                let a = tp.arena_mut();
                let _t1004 = mk_u32_lt(a, vi, u64_lim);
                let _t1005 = mk_u32_lt(a, i1, vn);
                mk_c_and_many(a, &[_t1004, _t1005, p_i1_f])
            };
            let a_h = tp.assume(h_t);
            let h0 = tp.conj_l(&logic, a_h);
            let rest = tp.conj_r(&logic, a_h);
            let h1 = tp.conj_l(&logic, rest);
            let p_rec = tp.conj_r(&logic, rest);
            let hs_rec = {
                let b1 = tp.beta(pred, i1);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rf = tp.refl(vf);
                let comb = tp.mk_comb(b1, rf);
                let b2 = tp.beta(rhs1, vf);
                let eq = tp.trans(comb, b2);
                let unf = tp.eq_mp(eq, p_rec);
                tp.conj_l(&logic, unf)
            };
            let _t18 = tp.conj(&logic, h1, hs_rec);
            let h_step = tp.conj(&logic, h0, _t18);
            let _t19 = tp.forall_elim_many(&logic, r_step, &[varr, vbase, vn, vi, vf]);
            let hs_th = tp.mp(&logic, _t19, h_step);

            let b_sf = tp.beta(sf, vx);
            let fa_x = tp.forall_intro(&logic, 12, tu32, b_sf);
            let ex_pred = {
                let a = tp.arena_mut();
                let hs_n = mk_horner_suffix_app(a, varr, vbase, vn, i1, vg);
                let gx = a.mk_app(vg, vx);
                let xgx = mk_u32_op(a, BlockAluOp::I32Mul, vx, gx);
                let s = mk_u32_add(a, ci, xgx);
                let sfx = a.mk_app(sf, vx);
                let eq_f = a.mk_eq_typed(tu32, sfx, s);
                let fa = mk_c_forall(a, 12, tu32, eq_f);
                let _t1006 = mk_c_and(a, hs_n, fa);
                mk_lam(a, 11, u32_u32, _t1006)
            };
            let _t20 = tp.conj(&logic, hs_rec, fa_x);
            let ex_g = tp.exists_intro(&logic, u32_u32, ex_pred, vf, _t20);
            let b2_th = tp.conj(&logic, h1, ex_g);
            let b1_t = {
                let a = tp.arena_mut();
                let eq_n = a.mk_eq_typed(tu32, i1, vn);
                let sfx = a.mk_app(sf, vx);
                let eq_f = a.mk_eq_typed(tu32, sfx, ci);
                let _t1007 = mk_c_forall(a, 12, tu32, eq_f);
                mk_c_and(a, eq_n, _t1007)
            };
            let dis = tp.or_intro_r(&logic, b1_t, b2_th);
            let inv_th = tp.conj(&logic, h0, dis);
            let both = tp.conj(&logic, hs_th, inv_th);
            let p_app = {
                let b1 = tp.beta(pred, vi);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rsf = tp.refl(sf);
                let comb = tp.mk_comb(b1, rsf);
                let b2 = tp.beta(rhs1, sf);
                let eq = tp.trans(comb, b2);
                tp.eq_mp_rev(eq, both)
            };
            let imp = tp.disch(&logic, h_t, p_app);
            tp.forall_intro_many(&logic, &[(3, tu32), (4, u32_u32)], imp)
        };

        let cl_both = tp.conj(&logic, cl_base, cl_step);
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, varr), (1, tu32, vbase), (2, tu32, vn), (3, pty, pred)]);
        let cl_th = tp.eq_mp_rev(u_cl, cl_both);
        let ind_inst = tp.forall_elim_many(&logic, r_ind, &[varr, vbase, vn, pred]);
        let all_p = tp.mp(&logic, ind_inst, cl_th);
        let p_if_imp = tp.forall_elim_many(&logic, all_p, &[vi, vf]);
        let _t21 = tp.arena_mut();
        let hs_t = mk_horner_suffix_app(_t21, varr, vbase, vn, vi, vf);
        let a_hs = tp.assume(hs_t);
        let p_if = tp.mp(&logic, p_if_imp, a_hs);
        let inv_res = {
            let b1 = tp.beta(pred, vi);
            let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
            let rf = tp.refl(vf);
            let comb = tp.mk_comb(b1, rf);
            let b2 = tp.beta(rhs1, vf);
            let eq = tp.trans(comb, b2);
            let _t1008 = tp.eq_mp(eq, p_if);
            tp.conj_r(&logic, _t1008)
        };
        let imp = tp.disch(&logic, hs_t, inv_res);
        let th = tp.forall_intro_many(
            &logic,
            &[(0, u32_u32), (1, tu32), (2, tu32), (3, tu32), (4, u32_u32)],
            imp,
        );
        debug_assert_eq!(th.concl, target);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 2. horner_suffix_frame
    let frame_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let _t22 = a.ty_fun(u32_u32, b);
        let pty = a.ty_fun(tu32, _t22);
        let (va1, va0, vbase, vn, vi, vf, vj, vx) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, u32_u32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, tu32),
            a.mk_fvar(5, u32_u32),
            a.mk_fvar(10, tu32),
            a.mk_fvar(12, tu32),
        );
        let (u1, u4, u64_lim) = (mk_u32(&mut a, 1), mk_u32(&mut a, 4), mk_u32(&mut a, 64));
        let ind_c = mk_hs_ind_c(&mut a);
        let cl_unf_c = mk_hs_cl_unf_c(&mut a);
        let base_c = mk_hs_base_c(&mut a);
        let step_c = mk_hs_step_c(&mut a);
        let target = mk_horner_suffix_frame_concl(&mut a);

        let ag_t = {
            let lt = mk_u32_lt(&mut a, vj, vn);
            let off = mk_u32_op(&mut a, BlockAluOp::I32Mul, vj, u4);
            let addr = mk_u32_add(&mut a, vbase, off);
            let l = a.mk_app(va1, addr);
            let r = a.mk_app(va0, addr);
            let eq = a.mk_eq_typed(tu32, l, r);
            let _t1009 = mk_c_imp(&mut a, lt, eq);
            mk_c_forall(&mut a, 10, tu32, _t1009)
        };
        let hs0_t = mk_horner_suffix_app(&mut a, va0, vbase, vn, vi, vf);
        let hyp_t = mk_c_and(&mut a, hs0_t, ag_t);
        let pred = {
            let hs1 = mk_horner_suffix_app(&mut a, va1, vbase, vn, vi, vf);
            mk_lam_many(&mut a, &[(4, tu32), (5, u32_u32)], hs1)
        };

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let r_ind = tp.ref_thm_concl(horner_suffix_ind, ind_c);
        let r_cu = tp.ref_thm_concl(horner_suffix_closed_unfold, cl_unf_c);
        let r_base = tp.ref_thm_concl(horner_suffix_base, base_c);
        let r_step = tp.ref_thm_concl(horner_suffix_step, step_c);

        let a_ag = tp.assume(ag_t);

        let cl_base = {
            let _t23 = tp.arena_mut();
            let i1 = mk_u32_add(_t23, vi, u1);
            let _t24 = tp.arena_mut();
            let off = mk_u32_op(_t24, BlockAluOp::I32Mul, vi, u4);
            let _t25 = tp.arena_mut();
            let addr = mk_u32_add(_t25, vbase, off);
            let c0 = tp.arena_mut().mk_app(va0, addr);
            let _t26 = tp.arena_mut();
            let cf0 = mk_lam(_t26, 12, tu32, c0);
            let h_t = {
                let a = tp.arena_mut();
                let _t1010 = mk_u32_lt(a, vi, u64_lim);
                let _t1011 = a.mk_eq_typed(tu32, i1, vn);
                mk_c_and(a, _t1010, _t1011)
            };
            let a_h = tp.assume(h_t);
            let h0 = tp.conj_l(&logic, a_h);
            let h1 = tp.conj_r(&logic, a_h);
            let i1_le_n = {
                let refl_n = pl.p_forall_elim(&mut tp, rs[34], vn);
                let ctx = {
                    let a = tp.arena_mut();
                    let x = a.mk_fvar(30, tu32);
                    let _t1012 = mk_u32_le(a, x, vn);
                    mk_lam(a, 30, tu32, _t1012)
                };
                let h1_s = tp.sym(h1);
                let rw = tp.rewrite_ctx(ctx, h1_s);
                tp.eq_mp(rw, refl_n)
            };
            let i_lt_n = prove_i_lt_n_of_succ_le(&mut tp, &pl, &rs, vi, vn, h0, i1_le_n);
            let ag_i = tp.forall_elim(&logic, a_ag, vi);
            let eq_c = tp.mp(&logic, ag_i, i_lt_n); // va1[i] = va0[i]
            let b_inst = tp.forall_elim_many(&logic, r_base, &[va1, vbase, vn, vi]);
            let hs1_c1 = tp.mp(&logic, b_inst, a_h);
            let cf_eq = tp.abs(12, tu32, eq_c);
            let hs_ctx = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(30, u32_u32);
                let _t1013 = mk_horner_suffix_app(a, va1, vbase, vn, vi, x);
                mk_lam(a, 30, u32_u32, _t1013)
            };
            let rw = tp.rewrite_ctx(hs_ctx, cf_eq);
            let hs1_c0 = tp.eq_mp(rw, hs1_c1);
            let p_app = {
                let b1 = tp.beta(pred, vi);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rcf = tp.refl(cf0);
                let comb = tp.mk_comb(b1, rcf);
                let b2 = tp.beta(rhs1, cf0);
                let _t1014 = tp.trans(comb, b2);
                tp.eq_mp_rev(_t1014, hs1_c0)
            };
            let imp = tp.disch(&logic, h_t, p_app);
            tp.forall_intro(&logic, 4, tu32, imp)
        };

        let cl_step = {
            let _t27 = tp.arena_mut();
            let i1 = mk_u32_add(_t27, vi, u1);
            let _t28 = tp.arena_mut();
            let off = mk_u32_op(_t28, BlockAluOp::I32Mul, vi, u4);
            let _t29 = tp.arena_mut();
            let addr = mk_u32_add(_t29, vbase, off);
            let c0 = tp.arena_mut().mk_app(va0, addr);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let _t30 = tp.arena_mut();
            let xfx = mk_u32_op(_t30, BlockAluOp::I32Mul, vx, fx);
            let _t31 = tp.arena_mut();
            let sum0 = mk_u32_add(_t31, c0, xfx);
            let _t32 = tp.arena_mut();
            let sf0 = mk_lam(_t32, 12, tu32, sum0);
            let _t33 = tp.arena_mut();
            let p_rec_t = mk_app2(_t33, pred, i1, vf);
            let h_t = {
                let a = tp.arena_mut();
                let _t1015 = mk_u32_lt(a, vi, u64_lim);
                let _t1016 = mk_u32_lt(a, i1, vn);
                mk_c_and_many(a, &[_t1015, _t1016, p_rec_t])
            };
            let a_h = tp.assume(h_t);
            let h0 = tp.conj_l(&logic, a_h);
            let rest = tp.conj_r(&logic, a_h);
            let h1 = tp.conj_l(&logic, rest);
            let p_rec = tp.conj_r(&logic, rest);
            let hs1_rec = {
                let b1 = tp.beta(pred, i1);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rf = tp.refl(vf);
                let comb = tp.mk_comb(b1, rf);
                let b2 = tp.beta(rhs1, vf);
                let _t1017 = tp.trans(comb, b2);
                tp.eq_mp(_t1017, p_rec)
            };
            let _t34 = pl.p_forall_elim_many(&mut tp, rs[13], &[i1, vn]);
            let i1_le_n = pl.p_imp_elim(&mut tp, _t34, h1);
            let i_lt_n = prove_i_lt_n_of_succ_le(&mut tp, &pl, &rs, vi, vn, h0, i1_le_n);
            let _t35 = tp.forall_elim(&logic, a_ag, vi);
            let eq_c = tp.mp(&logic, _t35, i_lt_n);
            let _t36 = tp.forall_elim_many(&logic, r_step, &[va1, vbase, vn, vi, vf]);
            let _t37 = tp.conj(&logic, h1, hs1_rec);
            let _t38 = tp.conj(&logic, h0, _t37);
            let hs1_s1 = tp.mp(&logic, _t36, _t38);
            let sum_eq = {
                let c_ctx = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1018 = mk_u32_add(a, v, xfx);
                    mk_lam(a, 30, tu32, _t1018)
                };
                tp.rewrite_ctx(c_ctx, eq_c)
            };
            let sf_eq = tp.abs(12, tu32, sum_eq);
            let hs_ctx = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(30, u32_u32);
                let _t1019 = mk_horner_suffix_app(a, va1, vbase, vn, vi, x);
                mk_lam(a, 30, u32_u32, _t1019)
            };
            let rw = tp.rewrite_ctx(hs_ctx, sf_eq);
            let hs1_s0 = tp.eq_mp(rw, hs1_s1);
            let p_app = {
                let b1 = tp.beta(pred, vi);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rsf = tp.refl(sf0);
                let comb = tp.mk_comb(b1, rsf);
                let b2 = tp.beta(rhs1, sf0);
                let _t1020 = tp.trans(comb, b2);
                tp.eq_mp_rev(_t1020, hs1_s0)
            };
            let imp = tp.disch(&logic, h_t, p_app);
            tp.forall_intro_many(&logic, &[(4, tu32), (5, u32_u32)], imp)
        };

        let cl_both = tp.conj(&logic, cl_base, cl_step);
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, va0), (1, tu32, vbase), (2, tu32, vn), (3, pty, pred)]);
        let cl_th = tp.eq_mp_rev(u_cl, cl_both);
        let ind_inst = tp.forall_elim_many(&logic, r_ind, &[va0, vbase, vn, pred]);
        let all_p = tp.mp(&logic, ind_inst, cl_th);
        let d_ag = tp.disch(&logic, ag_t, all_p);
        let a_hyp = tp.assume(hyp_t);
        let a_hs0 = tp.conj_l(&logic, a_hyp);
        let ag_h = tp.conj_r(&logic, a_hyp);
        let all_p_h = tp.mp(&logic, d_ag, ag_h);
        let _t39 = tp.forall_elim_many(&logic, all_p_h, &[vi, vf]);
        let p_if = tp.mp(&logic, _t39, a_hs0);
        let hs1_res = {
            let b1 = tp.beta(pred, vi);
            let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
            let rf = tp.refl(vf);
            let comb = tp.mk_comb(b1, rf);
            let b2 = tp.beta(rhs1, vf);
            let _t1021 = tp.trans(comb, b2);
            tp.eq_mp(_t1021, p_if)
        };
        let imp = tp.disch(&logic, hyp_t, hs1_res);
        let th = tp.forall_intro_many(
            &logic,
            &[(0, u32_u32), (1, u32_u32), (2, tu32), (3, tu32), (4, tu32), (5, u32_u32)],
            imp,
        );
        debug_assert_eq!(th.concl, target);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 3. horner_suffix_eq
    let eq_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let _t40 = a.ty_fun(u32_u32, b);
        let pty = a.ty_fun(tu32, _t40);
        let (va1, va2, vb1, vb2, vn, vi, vf1, vf2, vj, vx, vg2) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, u32_u32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(4, tu32),
            a.mk_fvar(5, tu32),
            a.mk_fvar(6, u32_u32),
            a.mk_fvar(7, u32_u32),
            a.mk_fvar(10, tu32),
            a.mk_fvar(11, tu32),
            a.mk_fvar(13, u32_u32),
        );
        let (u1, u4, u64_lim) = (mk_u32(&mut a, 1), mk_u32(&mut a, 4), mk_u32(&mut a, 64));
        let ind_c = mk_hs_ind_c(&mut a);
        let cl_unf_c = mk_hs_cl_unf_c(&mut a);
        let inv_c = mk_horner_suffix_inv_concl(&mut a);
        let target = mk_horner_suffix_eq_concl(&mut a);

        let ag_t = {
            let lt = mk_u32_lt(&mut a, vj, vn);
            let off = mk_u32_op(&mut a, BlockAluOp::I32Mul, vj, u4);
            let a1 = mk_u32_add(&mut a, vb1, off);
            let a2 = mk_u32_add(&mut a, vb2, off);
            let l = a.mk_app(va1, a1);
            let r = a.mk_app(va2, a2);
            let _t1022 = a.mk_eq_typed(tu32, l, r);
            let _t1023 = mk_c_imp(&mut a, lt, _t1022);
            mk_c_forall(&mut a, 10, tu32, _t1023)
        };
        let hs1_t = mk_horner_suffix_app(&mut a, va1, vb1, vn, vi, vf1);
        let hs2_t = mk_horner_suffix_app(&mut a, va2, vb2, vn, vi, vf2);
        let hyp_t = mk_c_and_many(&mut a, &[ag_t, hs1_t, hs2_t]);
        let pred = {
            let hs2 = mk_horner_suffix_app(&mut a, va2, vb2, vn, vi, vf2);
            let f1x = a.mk_app(vf1, vx);
            let f2x = a.mk_app(vf2, vx);
            let _t41 = a.mk_eq_typed(tu32, f1x, f2x);
            let eq = mk_c_forall(&mut a, 11, tu32, _t41);
            let _t42 = mk_c_imp(&mut a, hs2, eq);
            let body = mk_c_forall(&mut a, 7, u32_u32, _t42);
            mk_lam_many(&mut a, &[(5, tu32), (6, u32_u32)], body)
        };

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let lc_ax = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32LogicCmp);
        let lc = pl.p_and_split(&mut tp, lc_ax, 23);
        let neq01 = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32LitNeq { a: 0, b: 1 });
        let r_ind = tp.ref_thm_concl(horner_suffix_ind, ind_c);
        let r_cu = tp.ref_thm_concl(horner_suffix_closed_unfold, cl_unf_c);
        let r_inv = tp.ref_thm_concl(inv_h, inv_c);

        let a_ag = tp.assume(ag_t);

        // Helper: contradiction from `a = b` and `a < b` -> arbitrary `goal`
        let contra_eq_lt = |tp: &mut TheoryProof<'_>, x_t: TermId, y_t: TermId, eq_xy: Step, lt_xy: Step, goal: TermId| -> Step {
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, tu32);
                let _t1024 = mk_u32_lt(a, v, y_t);
                mk_lam(a, 30, tu32, _t1024)
            };
            let _t43 = tp.rewrite_ctx(ctx, eq_xy);
            let lt_yy = tp.eq_mp(_t43, lt_xy);
            let le_yy = pl.p_forall_elim(tp, rs[34], y_t);
            let _t44 = pl.p_forall_elim_many(tp, lc[17], &[y_t, y_t]);
            let lt_yy_0 = pl.p_imp_elim(tp, _t44, le_yy);
            let _t45 = tp.sym(lt_yy_0);
            let z_eq_1 = tp.trans(_t45, lt_yy);
            let cf = pl.p_not_elim(tp, neq01, z_eq_1);
            let _ = x_t;
            tp.false_elim(&logic, cf, goal)
        };

        let cl_base = {
            let _t46 = tp.arena_mut();
            let i1 = mk_u32_add(_t46, vi, u1);
            let _t47 = tp.arena_mut();
            let off = mk_u32_op(_t47, BlockAluOp::I32Mul, vi, u4);
            let _t48 = tp.arena_mut();
            let a1 = mk_u32_add(_t48, vb1, off);
            let _t49 = tp.arena_mut();
            let a2 = mk_u32_add(_t49, vb2, off);
            let c1 = tp.arena_mut().mk_app(va1, a1);
            let c2 = tp.arena_mut().mk_app(va2, a2);
            let _t50 = tp.arena_mut();
            let cf1 = mk_lam(_t50, 12, tu32, c1);
            let h_t = {
                let a = tp.arena_mut();
                let _t1025 = mk_u32_lt(a, vi, u64_lim);
                let _t1026 = a.mk_eq_typed(tu32, i1, vn);
                mk_c_and(a, _t1025, _t1026)
            };
            let a_h = tp.assume(h_t);
            let h0 = tp.conj_l(&logic, a_h);
            let h1 = tp.conj_r(&logic, a_h);
            let i1_le_n = {
                let refl_n = pl.p_forall_elim(&mut tp, rs[34], vn);
                let ctx = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1027 = mk_u32_le(a, v, vn);
                    mk_lam(a, 30, tu32, _t1027)
                };
                let _t1028 = tp.sym(h1);
                let _t1029 = tp.rewrite_ctx(ctx, _t1028);
                tp.eq_mp(_t1029, refl_n)
            };
            let i_lt_n = prove_i_lt_n_of_succ_le(&mut tp, &pl, &rs, vi, vn, h0, i1_le_n);
            let _t51 = tp.forall_elim(&logic, a_ag, vi);
            let c1_eq_c2 = tp.mp(&logic, _t51, i_lt_n);

            let a_h2 = tp.assume(hs2_t);
            let _t52 = tp.forall_elim_many(&logic, r_inv, &[va2, vb2, vn, vi, vf2]);
            let inv2 = tp.mp(&logic, _t52, a_h2);
            let dis2 = tp.conj_r(&logic, inv2);
            let goal_t = {
                let a = tp.arena_mut();
                let l = a.mk_app(cf1, vx);
                let r = a.mk_app(vf2, vx);
                let _t1030 = a.mk_eq_typed(tu32, l, r);
                mk_c_forall(a, 11, tu32, _t1030)
            };
            let (b1_t, b2_t) = {
                let a = tp.arena_mut();
                let f2x = a.mk_app(vf2, vx);
                let _t53 = a.mk_eq_typed(tu32, i1, vn);
                let _t54 = a.mk_eq_typed(tu32, f2x, c2);
                let _t55 = mk_c_forall(a, 11, tu32, _t54);
                let b1 = mk_c_and(a, _t53, _t55);
                let hs_n = mk_horner_suffix_app(a, va2, vb2, vn, i1, vg2);
                let gx = a.mk_app(vg2, vx);
                let xgx = mk_u32_op(a, BlockAluOp::I32Mul, vx, gx);
                let sum = mk_u32_add(a, c2, xgx);
                let _t56 = a.mk_eq_typed(tu32, f2x, sum);
                let _t57 = mk_c_forall(a, 11, tu32, _t56);
                let _t58 = mk_c_and(a, hs_n, _t57);
                let ex_g = mk_c_exists(a, 13, u32_u32, _t58);
                let _t59 = mk_u32_lt(a, i1, vn);
                let b2 = mk_c_and(a, _t59, ex_g);
                (b1, b2)
            };
            let _ = (b1_t, b2_t);
            // Destruct dis2 directly using its exact disjunct terms
            let (d_l, d_r) = {
                let a = tp.arena();
                let (_, l, r) = dest_c_bin(a, dis2.concl, C_OR).expect("dis2 or");
                (l, r)
            };
            let br1 = {
                let a1_h = tp.assume(d_l);
                let fa_f2 = tp.conj_r(&logic, a1_h);
                let f2_eq_c2 = tp.forall_elim(&logic, fa_f2, vx);
                let b_cf = tp.beta(cf1, vx);
                let t1 = tp.trans(b_cf, c1_eq_c2);
                let _t60 = tp.sym(f2_eq_c2);
                let eq_x = tp.trans(t1, _t60);
                let _t1031 = tp.forall_intro(&logic, 11, tu32, eq_x);
                tp.disch(&logic, d_l, _t1031)
            };
            let br2 = {
                let a2_h = tp.assume(d_r);
                let lt_i1_n = tp.conj_l(&logic, a2_h);
                let g = contra_eq_lt(&mut tp, i1, vn, h1, lt_i1_n, goal_t);
                tp.disch(&logic, d_r, g)
            };
            let eq_fa = tp.or_elim(&logic, dis2, br1, br2);
            let _t61 = tp.disch(&logic, hs2_t, eq_fa);
            let imp_f2 = tp.forall_intro(&logic, 7, u32_u32, _t61);
            let p_app = {
                let b1 = tp.beta(pred, vi);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rcf = tp.refl(cf1);
                let comb = tp.mk_comb(b1, rcf);
                let b2 = tp.beta(rhs1, cf1);
                let _t1032 = tp.trans(comb, b2);
                tp.eq_mp_rev(_t1032, imp_f2)
            };
            let imp = tp.disch(&logic, h_t, p_app);
            tp.forall_intro(&logic, 5, tu32, imp)
        };

        let cl_step = {
            let _t62 = tp.arena_mut();
            let i1 = mk_u32_add(_t62, vi, u1);
            let _t63 = tp.arena_mut();
            let off = mk_u32_op(_t63, BlockAluOp::I32Mul, vi, u4);
            let _t64 = tp.arena_mut();
            let a1 = mk_u32_add(_t64, vb1, off);
            let _t65 = tp.arena_mut();
            let a2 = mk_u32_add(_t65, vb2, off);
            let c1 = tp.arena_mut().mk_app(va1, a1);
            let c2 = tp.arena_mut().mk_app(va2, a2);
            let fx = tp.arena_mut().mk_app(vf1, vx);
            let _t66 = tp.arena_mut();
            let xfx = mk_u32_op(_t66, BlockAluOp::I32Mul, vx, fx);
            let _t67 = tp.arena_mut();
            let sum1 = mk_u32_add(_t67, c1, xfx);
            let _t68 = tp.arena_mut();
            let sf1 = mk_lam(_t68, 11, tu32, sum1);
            let _t69 = tp.arena_mut();
            let p_rec_t = mk_app2(_t69, pred, i1, vf1);
            let h_t = {
                let a = tp.arena_mut();
                let _t1033 = mk_u32_lt(a, vi, u64_lim);
                let _t1034 = mk_u32_lt(a, i1, vn);
                mk_c_and_many(a, &[_t1033, _t1034, p_rec_t])
            };
            let a_h = tp.assume(h_t);
            let h0 = tp.conj_l(&logic, a_h);
            let rest = tp.conj_r(&logic, a_h);
            let h1 = tp.conj_l(&logic, rest);
            let p_rec = tp.conj_r(&logic, rest);
            let ih = {
                let b1 = tp.beta(pred, i1);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rf = tp.refl(vf1);
                let comb = tp.mk_comb(b1, rf);
                let b2 = tp.beta(rhs1, vf1);
                let _t1035 = tp.trans(comb, b2);
                tp.eq_mp(_t1035, p_rec)
            };
            let _t70 = pl.p_forall_elim_many(&mut tp, rs[13], &[i1, vn]);
            let i1_le_n = pl.p_imp_elim(&mut tp, _t70, h1);
            let i_lt_n = prove_i_lt_n_of_succ_le(&mut tp, &pl, &rs, vi, vn, h0, i1_le_n);
            let _t71 = tp.forall_elim(&logic, a_ag, vi);
            let c1_eq_c2 = tp.mp(&logic, _t71, i_lt_n);

            let a_h2 = tp.assume(hs2_t);
            let _t72 = tp.forall_elim_many(&logic, r_inv, &[va2, vb2, vn, vi, vf2]);
            let inv2 = tp.mp(&logic, _t72, a_h2);
            let dis2 = tp.conj_r(&logic, inv2);
            let goal_t = {
                let a = tp.arena_mut();
                let l = a.mk_app(sf1, vx);
                let r = a.mk_app(vf2, vx);
                let _t1036 = a.mk_eq_typed(tu32, l, r);
                mk_c_forall(a, 11, tu32, _t1036)
            };
            let (d_l, d_r) = {
                let a = tp.arena();
                let (_, l, r) = dest_c_bin(a, dis2.concl, C_OR).expect("dis2 or");
                (l, r)
            };
            let br1 = {
                let a1_h = tp.assume(d_l);
                let eq_i1_n = tp.conj_l(&logic, a1_h);
                let g = contra_eq_lt(&mut tp, i1, vn, eq_i1_n, h1, goal_t);
                tp.disch(&logic, d_l, g)
            };
            let br2 = {
                let a2_h = tp.assume(d_r);
                let ex_g = tp.conj_r(&logic, a2_h);
                let g_body = {
                    let a = tp.arena_mut();
                    let hs_n = mk_horner_suffix_app(a, va2, vb2, vn, i1, vg2);
                    let f2x = a.mk_app(vf2, vx);
                    let gx = a.mk_app(vg2, vx);
                    let xgx = mk_u32_op(a, BlockAluOp::I32Mul, vx, gx);
                    let s = mk_u32_add(a, c2, xgx);
                    let _t73 = a.mk_eq_typed(tu32, f2x, s);
                    let fa = mk_c_forall(a, 11, tu32, _t73);
                    mk_c_and(a, hs_n, fa)
                };
                let a_g = tp.assume(g_body);
                let hs2_n = tp.conj_l(&logic, a_g);
                let _t74 = tp.conj_r(&logic, a_g);
                let f2_eq_s = tp.forall_elim(&logic, _t74, vx);
                let _t75 = tp.forall_elim(&logic, ih, vg2);
                let _t76 = tp.mp(&logic, _t75, hs2_n);
                let f1_eq_g = tp.forall_elim(&logic, _t76, vx);
                let b_sf = tp.beta(sf1, vx);
                let mul_eq = {
                    let mctx = {
                        let a = tp.arena_mut();
                        let v = a.mk_fvar(30, tu32);
                        let _t1037 = mk_u32_op(a, BlockAluOp::I32Mul, vx, v);
                        mk_lam(a, 30, tu32, _t1037)
                    };
                    tp.rewrite_ctx(mctx, f1_eq_g)
                };
                let add_head = {
                    let a = tp.arena_mut();
                    let sc = a.mk_const0(CONST_WASM_STEP);
                    let op = mk_u32(a, u32::from(BlockAluOp::I32Add.opcode_byte()));
                    a.mk_app(sc, op)
                };
                let sum_eq = tp.app2_eq(add_head, c1_eq_c2, mul_eq);
                let t1 = tp.trans(b_sf, sum_eq);
                let _t77 = tp.sym(f2_eq_s);
                let eq_x = tp.trans(t1, _t77);
                let fa_eq = tp.forall_intro(&logic, 11, tu32, eq_x);
                let from_ex = tp.exists_elim(&logic, ex_g, 13, u32_u32, fa_eq);
                tp.disch(&logic, d_r, from_ex)
            };
            let eq_fa = tp.or_elim(&logic, dis2, br1, br2);
            let _t78 = tp.disch(&logic, hs2_t, eq_fa);
            let imp_f2 = tp.forall_intro(&logic, 7, u32_u32, _t78);
            let p_app = {
                let b1 = tp.beta(pred, vi);
                let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
                let rsf = tp.refl(sf1);
                let comb = tp.mk_comb(b1, rsf);
                let b2 = tp.beta(rhs1, sf1);
                let _t1038 = tp.trans(comb, b2);
                tp.eq_mp_rev(_t1038, imp_f2)
            };
            let imp = tp.disch(&logic, h_t, p_app);
            tp.forall_intro_many(&logic, &[(5, tu32), (6, u32_u32)], imp)
        };

        let cl_both = tp.conj(&logic, cl_base, cl_step);
        let u_cl = tp.inst_term(r_cu, vec![(0, u32_u32, va1), (1, tu32, vb1), (2, tu32, vn), (3, pty, pred)]);
        let cl_th = tp.eq_mp_rev(u_cl, cl_both);
        let ind_inst = tp.forall_elim_many(&logic, r_ind, &[va1, vb1, vn, pred]);
        let all_p = tp.mp(&logic, ind_inst, cl_th);
        let d_ag = tp.disch(&logic, ag_t, all_p);
        let a_hyp = tp.assume(hyp_t);
        let ag_h = tp.conj_l(&logic, a_hyp);
        let h_rest = tp.conj_r(&logic, a_hyp);
        let a_hs1 = tp.conj_l(&logic, h_rest);
        let a_hs2 = tp.conj_r(&logic, h_rest);
        let all_p_h = tp.mp(&logic, d_ag, ag_h);
        let _t79 = tp.forall_elim_many(&logic, all_p_h, &[vi, vf1]);
        let p_if = tp.mp(&logic, _t79, a_hs1);
        let imp_f2 = {
            let b1 = tp.beta(pred, vi);
            let (_, _, rhs1) = tp.arena().dest_eq(b1.concl).expect("b1");
            let rf = tp.refl(vf1);
            let comb = tp.mk_comb(b1, rf);
            let b2 = tp.beta(rhs1, vf1);
            let _t1039 = tp.trans(comb, b2);
            tp.eq_mp(_t1039, p_if)
        };
        let _t80 = tp.forall_elim(&logic, imp_f2, vf2);
        let eq_res = tp.mp(&logic, _t80, a_hs2);
        let imp = tp.disch(&logic, hyp_t, eq_res);
        let th = tp.forall_intro_many(
            &logic,
            &[
                (0, u32_u32),
                (1, u32_u32),
                (2, tu32),
                (3, tu32),
                (4, tu32),
                (5, tu32),
                (6, u32_u32),
                (7, u32_u32),
            ],
            imp,
        );
        debug_assert_eq!(th.concl, target);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 4. horner_suffix_add (via u32_bounded_ind_64 on d with `i + (d + 1) = nmax`)
    let add_h = {
        let mut a = TheoryArena::new();
        register_detvm_sem_sigs(&mut a);
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (vaa, vba, vna, vfa, vab, vbb, vnb, vfb, vad, vbd, vnmax) = (
            a.mk_fvar(0, u32_u32),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, u32_u32),
            a.mk_fvar(4, u32_u32),
            a.mk_fvar(5, tu32),
            a.mk_fvar(6, tu32),
            a.mk_fvar(7, u32_u32),
            a.mk_fvar(8, u32_u32),
            a.mk_fvar(9, tu32),
            a.mk_fvar(10, tu32),
        );
        let (vj, vfd, vx, vd, vi, vfai, vfbi, vfd_n, vga, vgb) = (
            a.mk_fvar(11, tu32),
            a.mk_fvar(12, u32_u32),
            a.mk_fvar(13, tu32),
            a.mk_fvar(14, tu32),
            a.mk_fvar(15, tu32),
            a.mk_fvar(16, u32_u32),
            a.mk_fvar(17, u32_u32),
            a.mk_fvar(18, u32_u32),
            a.mk_fvar(19, u32_u32),
            a.mk_fvar(20, u32_u32),
        );
        let (u0, u1, u4, u64_lim, q2) = (
            mk_u32(&mut a, 0),
            mk_u32(&mut a, 1),
            mk_u32(&mut a, 4),
            mk_u32(&mut a, 64),
            mk_u32(&mut a, 0x3FFF_FFFF),
        );

        let ind64_c = mk_u32_bounded_ind_64_concl(&mut a);
        let inv_c = mk_horner_suffix_inv_concl(&mut a);
        let base_c = mk_hs_base_c(&mut a);
        let step_c = mk_hs_step_c(&mut a);
        let target = mk_horner_suffix_add_concl(&mut a);

        let fold_cond = {
            let j_lt_m = mk_u32_lt(&mut a, vj, vnmax);
            let j_lt_a = mk_u32_lt(&mut a, vj, vna);
            let j_lt_b = mk_u32_lt(&mut a, vj, vnb);
            let nj_lt_a = mk_c_not(&mut a, j_lt_a);
            let nj_lt_b = mk_c_not(&mut a, j_lt_b);
            let off = mk_u32_op(&mut a, BlockAluOp::I32Mul, vj, u4);
            let aa = mk_u32_add(&mut a, vba, off);
            let ab = mk_u32_add(&mut a, vbb, off);
            let ad = mk_u32_add(&mut a, vbd, off);
            let ca = a.mk_app(vaa, aa);
            let cb = a.mk_app(vab, ab);
            let cd = a.mk_app(vad, ad);
            let sum = mk_u32_add(&mut a, ca, cb);
            let _t81 = mk_c_and(&mut a, j_lt_a, j_lt_b);
            let _t82 = a.mk_eq_typed(tu32, cd, sum);
            let c1 = mk_c_imp(&mut a, _t81, _t82);
            let _t83 = mk_c_and(&mut a, j_lt_a, nj_lt_b);
            let _t84 = a.mk_eq_typed(tu32, cd, ca);
            let c2 = mk_c_imp(&mut a, _t83, _t84);
            let _t85 = mk_c_and(&mut a, nj_lt_a, j_lt_b);
            let _t86 = a.mk_eq_typed(tu32, cd, cb);
            let c3 = mk_c_imp(&mut a, _t85, _t86);
            let _t1040 = mk_c_and_many(&mut a, &[c1, c2, c3]);
            let _t1041 = mk_c_imp(&mut a, j_lt_m, _t1040);
            mk_c_forall(&mut a, 11, tu32, _t1041)
        };
        let hyp_t = {
            let h0 = mk_u32_le(&mut a, u1, vna);
            let h1 = mk_u32_le(&mut a, vna, vnmax);
            let h2 = mk_u32_le(&mut a, u1, vnb);
            let h3 = mk_u32_le(&mut a, vnb, vnmax);
            let h4 = mk_u32_le(&mut a, vnmax, u64_lim);
            let _t87 = a.mk_eq_typed(tu32, vna, vnmax);
            let _t88 = a.mk_eq_typed(tu32, vnb, vnmax);
            let h5 = mk_c_or(&mut a, _t87, _t88);
            let h6 = mk_horner_suffix_app(&mut a, vaa, vba, vna, u0, vfa);
            let h7 = mk_horner_suffix_app(&mut a, vab, vbb, vnb, u0, vfb);
            mk_c_and_many(&mut a, &[h0, h1, h2, h3, h4, h5, h6, h7, fold_cond])
        };

        // Spec of suffix at index `i_t` and witness `fd_t`:
        let mk_spec = |a: &mut HolArena, i_t: TermId, fd_t: TermId| -> TermId {
            let hs_d = mk_horner_suffix_app(a, vad, vbd, vnmax, i_t, fd_t);
            let i_lt_a = mk_u32_lt(a, i_t, vna);
            let i_lt_b = mk_u32_lt(a, i_t, vnb);
            let ni_lt_a = mk_c_not(a, i_lt_a);
            let ni_lt_b = mk_c_not(a, i_lt_b);
            let hs_a = mk_horner_suffix_app(a, vaa, vba, vna, i_t, vfai);
            let hs_b = mk_horner_suffix_app(a, vab, vbb, vnb, i_t, vfbi);
            let fdx = a.mk_app(fd_t, vx);
            let fax = a.mk_app(vfai, vx);
            let fbx = a.mk_app(vfbi, vx);
            let sum = mk_u32_add(a, fax, fbx);

            let s1 = {
                let h = mk_c_and_many(a, &[i_lt_a, i_lt_b, hs_a, hs_b]);
                let _t89 = a.mk_eq_typed(tu32, fdx, sum);
                let eq = mk_c_forall(a, 13, tu32, _t89);
                let _t1042 = mk_c_imp(a, h, eq);
                mk_forall_many(a, &[(16, u32_u32), (17, u32_u32)], _t1042)
            };
            let s2 = {
                let h = mk_c_and_many(a, &[i_lt_a, ni_lt_b, hs_a]);
                let _t90 = a.mk_eq_typed(tu32, fdx, fax);
                let eq = mk_c_forall(a, 13, tu32, _t90);
                let _t1043 = mk_c_imp(a, h, eq);
                mk_c_forall(a, 16, u32_u32, _t1043)
            };
            let s3 = {
                let h = mk_c_and_many(a, &[ni_lt_a, i_lt_b, hs_b]);
                let _t91 = a.mk_eq_typed(tu32, fdx, fbx);
                let eq = mk_c_forall(a, 13, tu32, _t91);
                let _t1044 = mk_c_imp(a, h, eq);
                mk_c_forall(a, 17, u32_u32, _t1044)
            };
            mk_c_and_many(a, &[hs_d, s1, s2, s3])
        };

        let pred_body = {
            let d1 = mk_u32_add(&mut a, vd, u1);
            let id1 = mk_u32_add(&mut a, vi, d1);
            let _t92 = mk_u32_lt(&mut a, vi, u64_lim);
            let _t93 = a.mk_eq_typed(tu32, id1, vnmax);
            let h_i = mk_c_and(&mut a, _t92, _t93);
            let sp = mk_spec(&mut a, vi, vfd);
            let ex = mk_c_exists(&mut a, 12, u32_u32, sp);
            let _t1045 = mk_c_imp(&mut a, h_i, ex);
            mk_c_forall(&mut a, 15, tu32, _t1045)
        };
        let pred = mk_lam(&mut a, 14, tu32, pred_body);

        let mut tp = TheoryProof::new(&mut a);
        let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
        let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(&mut tp, ra, 35);
        let lc_ax = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32LogicCmp);
        let lc = pl.p_and_split(&mut tp, lc_ax, 23);
        let neq01 = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32LitNeq { a: 0, b: 1 });
        let r_ind64 = tp.ref_thm_concl(u32_bounded_ind_64, ind64_c);
        let r_inv = tp.ref_thm_concl(inv_h, inv_c);
        let r_base = tp.ref_thm_concl(horner_suffix_base, base_c);
        let r_step = tp.ref_thm_concl(horner_suffix_step, step_c);

        let a_hyp = tp.assume(hyp_t);
        let mut hs = Vec::with_capacity(9);
        let mut cur = a_hyp;
        for _ in 0..8 {
            hs.push(tp.conj_l(&logic, cur));
            cur = tp.conj_r(&logic, cur);
        }
        hs.push(cur);
        let (h_1_na, h_na_m, h_1_nb, h_nb_m, h_m_64, h_max_or, h_hsa0, h_hsb0, h_fold) =
            (hs[0], hs[1], hs[2], hs[3], hs[4], hs[5], hs[6], hs[7], hs[8]);

        let add_head = {
            let a = tp.arena_mut();
            let sc = a.mk_const0(CONST_WASM_STEP);
            let op = mk_u32(a, u32::from(BlockAluOp::I32Add.opcode_byte()));
            a.mk_app(sc, op)
        };
        let mul_head = {
            let a = tp.arena_mut();
            let sc = a.mk_const0(CONST_WASM_STEP);
            let op = mk_u32(a, u32::from(BlockAluOp::I32Mul.opcode_byte()));
            a.mk_app(sc, op)
        };
        let le_64_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 64, 0x3FFF_FFFF);
        let le_1_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 1, 0x3FFF_FFFF);
        let m_le_q2 = le_trans_step(&mut tp, &pl, rs[10], vnmax, u64_lim, q2, h_m_64, le_64_q2);

        // Helper: contradiction from `a <= b` and `b < a`
        let contra_le_lt = |tp: &mut TheoryProof<'_>, x_t: TermId, y_t: TermId, le_xy: Step, lt_yx: Step, goal: TermId| -> Step {
            let lt_xx = lt_le_trans_step(tp, &pl, rs[11], y_t, x_t, y_t, lt_yx, le_xy);
            let le_yy = pl.p_forall_elim(tp, rs[34], y_t);
            let _t94 = pl.p_forall_elim_many(tp, lc[17], &[y_t, y_t]);
            let lt_yy_0 = pl.p_imp_elim(tp, _t94, le_yy);
            let _t95 = tp.sym(lt_yy_0);
            let z_eq_1 = tp.trans(_t95, lt_xx);
            let _t1046 = pl.p_not_elim(tp, neq01, z_eq_1);
            tp.false_elim(&logic, _t1046, goal)
        };
        // Helper: from `~(a < b)` get `b <= a`
        let le_of_not_lt = |tp: &mut TheoryProof<'_>, a_t: TermId, b_t: TermId, c_not_lt: Step| -> Step {
            let _t96 = tp.arena_mut();
            let _t97 = mk_u32_lt(_t96, a_t, b_t);
            let p_not_lt = pl.c_to_p_not(tp, c_not_lt, _t97);
            let dis = pl.p_forall_elim_many(tp, lc[11], &[a_t, b_t]);
            let (lt0_t, lt1_t) = PrimLogic::dest_p_or(tp.arena(), dis.concl);
            let a_0 = tp.assume(lt0_t);
            let _t98 = pl.p_forall_elim_many(tp, lc[16], &[a_t, b_t]);
            let le_ba = pl.p_imp_elim(tp, _t98, a_0);
            let br0 = tp.disch(&logic, lt0_t, le_ba);
            let a_1 = tp.assume(lt1_t);
            let _t99 = pl.p_exfalso(tp, p_not_lt, a_1, le_ba.concl);
            let br1 = tp.disch(&logic, lt1_t, _t99);
            pl.p_or_elim(tp, dis, br0, br1)
        };
        // Helper: from `b <= a` get `C_NOT (a < b)`
        let not_lt_of_le = |tp: &mut TheoryProof<'_>, a_t: TermId, b_t: TermId, le_ba: Step| -> Step {
            let _t100 = tp.arena_mut();
            let lt_t = mk_u32_lt(_t100, a_t, b_t);
            let a_lt = tp.assume(lt_t);
            let _t101 = pl.p_forall_elim_many(tp, lc[17], &[a_t, b_t]);
            let lt_0 = pl.p_imp_elim(tp, _t101, le_ba);
            let _t102 = tp.sym(lt_0);
            let z_eq_1 = tp.trans(_t102, a_lt);
            let cf = pl.p_not_elim(tp, neq01, z_eq_1);
            let _t1047 = pl.p_not_intro(tp, lt_t, cf);
            pl.p_to_c_not(tp, _t1047, lt_t)
        };

        // ---- Base case d = 0 (`i + (0 + 1) = nmax`, so `i + 1 = nmax`) ----
        let p_zero = {
            let _t103 = tp.arena_mut();
            let d1_0 = mk_u32_add(_t103, u0, u1);
            let _t104 = tp.arena_mut();
            let id1_0 = mk_u32_add(_t104, vi, d1_0);
            let hi_t = {
                let a = tp.arena_mut();
                let _t1048 = mk_u32_lt(a, vi, u64_lim);
                let _t1049 = a.mk_eq_typed(tu32, id1_0, vnmax);
                mk_c_and(a, _t1048, _t1049)
            };
            let a_hi = tp.assume(hi_t);
            let i_lt_64 = tp.conj_l(&logic, a_hi);
            let id1_eq_m = tp.conj_r(&logic, a_hi);
            let ev_01 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 0, 1);
            let i1_eq_m = {
                let _t105 = tp.refl(vi);
                let _t106 = tp.sym(ev_01);
                let i1_eq_id1 = tp.app2_eq(add_head, _t105, _t106);
                tp.trans(i1_eq_id1, id1_eq_m)
            };
            let _t107 = tp.arena_mut();
            let i1 = mk_u32_add(_t107, vi, u1);
            let i1_le_m = {
                let refl_m = pl.p_forall_elim(&mut tp, rs[34], vnmax);
                let ctx = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1050 = mk_u32_le(a, v, vnmax);
                    mk_lam(a, 30, tu32, _t1050)
                };
                let _t1051 = tp.sym(i1_eq_m);
                let _t1052 = tp.rewrite_ctx(ctx, _t1051);
                tp.eq_mp(_t1052, refl_m)
            };
            let i_lt_m = prove_i_lt_n_of_succ_le(&mut tp, &pl, &rs, vi, vnmax, i_lt_64, i1_le_m);
            let _t108 = tp.forall_elim(&logic, h_fold, vi);
            let fold_i = tp.mp(&logic, _t108, i_lt_m);
            let f_c1 = tp.conj_l(&logic, fold_i);
            let f_rest = tp.conj_r(&logic, fold_i);
            let f_c2 = tp.conj_l(&logic, f_rest);
            let f_c3 = tp.conj_r(&logic, f_rest);

            let _t109 = tp.arena_mut();
            let off = mk_u32_op(_t109, BlockAluOp::I32Mul, vi, u4);
            let _t110 = tp.arena_mut();
            let aa = mk_u32_add(_t110, vba, off);
            let _t111 = tp.arena_mut();
            let ab = mk_u32_add(_t111, vbb, off);
            let _t112 = tp.arena_mut();
            let ad = mk_u32_add(_t112, vbd, off);
            let ca = tp.arena_mut().mk_app(vaa, aa);
            let cb = tp.arena_mut().mk_app(vab, ab);
            let cd = tp.arena_mut().mk_app(vad, ad);
            let _t113 = tp.arena_mut();
            let fd0 = mk_lam(_t113, 12, tu32, cd);
            let _t114 = tp.forall_elim_many(&logic, r_base, &[vad, vbd, vnmax, vi]);
            let _t115 = tp.conj(&logic, i_lt_64, i1_eq_m);
            let hs_d0 = tp.mp(&logic, _t114, _t115);
            let b_fd0 = tp.beta(fd0, vx); // fd0 x = cd

            // Helper: given `i < n_side` and `n_side <= nmax` and `i + 1 = nmax` and `hs_side`, derive `f_side x = c_side`
            let side_val_at_top = |tp: &mut TheoryProof<'_>, arr_s: TermId, b_s: TermId, n_s: TermId, f_s: TermId, c_s: TermId, i_lt_s: Step, ns_le_m: Step, hs_s: Step| -> Step {
                let _t116 = pl.p_forall_elim_many(tp, rs[16], &[vi, n_s]);
                let i1_le_s = pl.p_imp_elim(tp, _t116, i_lt_s);
                let i1_eq_s = {
                    let s_le_i1 = {
                        let ctx = {
                            let a = tp.arena_mut();
                            let v = a.mk_fvar(30, tu32);
                            let _t1053 = mk_u32_le(a, n_s, v);
                            mk_lam(a, 30, tu32, _t1053)
                        };
                        let _t1054 = tp.sym(i1_eq_m);
                        let _t1055 = tp.rewrite_ctx(ctx, _t1054);
                        tp.eq_mp(_t1055, ns_le_m)
                    };
                    let _t1056 = pl.p_forall_elim_many(tp, rs[14], &[i1, n_s]);
                    let _t1057 = pl.p_and_intro(tp, i1_le_s, s_le_i1);
                    pl.p_imp_elim(tp, _t1056, _t1057)
                };
                let _t117 = tp.forall_elim_many(&logic, r_inv, &[arr_s, b_s, n_s, vi, f_s]);
                let inv_s = tp.mp(&logic, _t117, hs_s);
                let dis_s = tp.conj_r(&logic, inv_s);
                let (dl, dr) = {
                    let (_, l, r) = dest_c_bin(tp.arena(), dis_s.concl, C_OR).expect("inv or");
                    (l, r)
                };
                let goal = {
                    let a = tp.arena_mut();
                    let fsx = a.mk_app(f_s, vx);
                    a.mk_eq_typed(tu32, fsx, c_s)
                };
                let brl = {
                    let a1 = tp.assume(dl);
                    let _t118 = tp.conj_r(&logic, a1);
                    let eq = tp.forall_elim(&logic, _t118, vx);
                    tp.disch(&logic, dl, eq)
                };
                let brr = {
                    let a2 = tp.assume(dr);
                    let lt_i1_s = tp.conj_l(&logic, a2);
                    let le_s_i1 = {
                        let refl_s = pl.p_forall_elim(tp, rs[34], n_s);
                        let ctx = {
                            let a = tp.arena_mut();
                            let v = a.mk_fvar(30, tu32);
                            let _t1058 = mk_u32_le(a, n_s, v);
                            mk_lam(a, 30, tu32, _t1058)
                        };
                        let _t1059 = tp.sym(i1_eq_s);
                        let _t1060 = tp.rewrite_ctx(ctx, _t1059);
                        tp.eq_mp(_t1060, refl_s)
                    };
                    let _t1061 = contra_le_lt(tp, n_s, i1, le_s_i1, lt_i1_s, goal);
                    tp.disch(&logic, dr, _t1061)
                };
                tp.or_elim(&logic, dis_s, brl, brr)
            };

            let _t119 = tp.arena_mut();
            let i_lt_a_t = mk_u32_lt(_t119, vi, vna);
            let _t120 = tp.arena_mut();
            let i_lt_b_t = mk_u32_lt(_t120, vi, vnb);
            let _t121 = tp.arena_mut();
            let ni_lt_a_t = mk_c_not(_t121, i_lt_a_t);
            let _t122 = tp.arena_mut();
            let ni_lt_b_t = mk_c_not(_t122, i_lt_b_t);
            let _t123 = tp.arena_mut();
            let hs_a_t = mk_horner_suffix_app(_t123, vaa, vba, vna, vi, vfai);
            let _t124 = tp.arena_mut();
            let hs_b_t = mk_horner_suffix_app(_t124, vab, vbb, vnb, vi, vfbi);

            let s1 = {
                let _t125 = tp.arena_mut();
                let h = mk_c_and_many(_t125, &[i_lt_a_t, i_lt_b_t, hs_a_t, hs_b_t]);
                let ah = tp.assume(h);
                let lta = tp.conj_l(&logic, ah);
                let r1 = tp.conj_r(&logic, ah);
                let ltb = tp.conj_l(&logic, r1);
                let r2 = tp.conj_r(&logic, r1);
                let hsa = tp.conj_l(&logic, r2);
                let hsb = tp.conj_r(&logic, r2);
                let _t126 = tp.conj(&logic, lta, ltb);
                let cd_eq = tp.mp(&logic, f_c1, _t126);
                let fa_eq = side_val_at_top(&mut tp, vaa, vba, vna, vfai, ca, lta, h_na_m, hsa);
                let fb_eq = side_val_at_top(&mut tp, vab, vbb, vnb, vfbi, cb, ltb, h_nb_m, hsb);
                let _t127 = tp.sym(fa_eq);
                let _t128 = tp.sym(fb_eq);
                let sum_eq = tp.app2_eq(add_head, _t127, _t128);
                let _t129 = tp.trans(b_fd0, cd_eq);
                let eq_x = tp.trans(_t129, sum_eq);
                let _t1062 = tp.forall_intro(&logic, 13, tu32, eq_x);
                let _t1063 = tp.disch(&logic, h, _t1062);
                tp.forall_intro_many(&logic, &[(16, u32_u32), (17, u32_u32)], _t1063)
            };
            let s2 = {
                let _t130 = tp.arena_mut();
                let h = mk_c_and_many(_t130, &[i_lt_a_t, ni_lt_b_t, hs_a_t]);
                let ah = tp.assume(h);
                let lta = tp.conj_l(&logic, ah);
                let r1 = tp.conj_r(&logic, ah);
                let nltb = tp.conj_l(&logic, r1);
                let hsa = tp.conj_r(&logic, r1);
                let _t131 = tp.conj(&logic, lta, nltb);
                let cd_eq = tp.mp(&logic, f_c2, _t131);
                let fa_eq = side_val_at_top(&mut tp, vaa, vba, vna, vfai, ca, lta, h_na_m, hsa);
                let _t132 = tp.trans(b_fd0, cd_eq);
                let _t133 = tp.sym(fa_eq);
                let eq_x = tp.trans(_t132, _t133);
                let _t1064 = tp.forall_intro(&logic, 13, tu32, eq_x);
                let _t1065 = tp.disch(&logic, h, _t1064);
                tp.forall_intro(&logic, 16, u32_u32, _t1065)
            };
            let s3 = {
                let _t134 = tp.arena_mut();
                let h = mk_c_and_many(_t134, &[ni_lt_a_t, i_lt_b_t, hs_b_t]);
                let ah = tp.assume(h);
                let nlta = tp.conj_l(&logic, ah);
                let r1 = tp.conj_r(&logic, ah);
                let ltb = tp.conj_l(&logic, r1);
                let hsb = tp.conj_r(&logic, r1);
                let _t135 = tp.conj(&logic, nlta, ltb);
                let cd_eq = tp.mp(&logic, f_c3, _t135);
                let fb_eq = side_val_at_top(&mut tp, vab, vbb, vnb, vfbi, cb, ltb, h_nb_m, hsb);
                let _t136 = tp.trans(b_fd0, cd_eq);
                let _t137 = tp.sym(fb_eq);
                let eq_x = tp.trans(_t136, _t137);
                let _t1066 = tp.forall_intro(&logic, 13, tu32, eq_x);
                let _t1067 = tp.disch(&logic, h, _t1066);
                tp.forall_intro(&logic, 17, u32_u32, _t1067)
            };
            let _t138 = tp.conj(&logic, s2, s3);
            let _t139 = tp.conj(&logic, s1, _t138);
            let wit_th = tp.conj(&logic, hs_d0, _t139);
            let ex_pred = {
                let a = tp.arena_mut();
                let sp = mk_spec(a, vi, vfd);
                mk_lam(a, 12, u32_u32, sp)
            };
            let ex_th = tp.exists_intro(&logic, u32_u32, ex_pred, fd0, wit_th);
            let _t140 = tp.disch(&logic, hi_t, ex_th);
            let fa_i = tp.forall_intro(&logic, 15, tu32, _t140);
            let _t1068 = tp.beta(pred, u0);
            tp.eq_mp_rev(_t1068, fa_i)
        };

        // ---- Step case d -> d + 1 (`d < 64 /\ P(d) ==> P(d + 1)`) ----
        let p_step = {
            let _t141 = tp.arena_mut();
            let d_lt_64_t = mk_u32_lt(_t141, vd, u64_lim);
            let pd_t = tp.arena_mut().mk_app(pred, vd);
            let h_step_t = tp.arena_mut().mk_and(d_lt_64_t, pd_t);
            let a_hs = tp.assume(h_step_t);
            let d_lt_64 = pl.p_and_l(&mut tp, a_hs);
            let pd = pl.p_and_r(&mut tp, a_hs);
            let _t142 = tp.beta(pred, vd);
            let ih_fa = tp.eq_mp(_t142, pd);

            let _t143 = tp.arena_mut();
            let dp1 = mk_u32_add(_t143, vd, u1);
            let _t144 = tp.arena_mut();
            let dp1p1 = mk_u32_add(_t144, dp1, u1);
            let _t145 = tp.arena_mut();
            let i_dp1p1 = mk_u32_add(_t145, vi, dp1p1);
            let hi_t = {
                let a = tp.arena_mut();
                let _t1069 = mk_u32_lt(a, vi, u64_lim);
                let _t1070 = a.mk_eq_typed(tu32, i_dp1p1, vnmax);
                mk_c_and(a, _t1069, _t1070)
            };
            let a_hi = tp.assume(hi_t);
            let i_lt_64 = tp.conj_l(&logic, a_hi);
            let id2_eq_m = tp.conj_r(&logic, a_hi);

            let _t146 = tp.arena_mut();
            let i1 = mk_u32_add(_t146, vi, u1);
            // Prove `(i + 1) + (d + 1) = i + ((d + 1) + 1) = nmax`
            let i1_dp1_eq_m = {
                // (i + 1) + (d + 1) = i + (1 + (d + 1)) = i + ((d + 1) + 1) = nmax
                let e1 = pl.p_forall_elim_many(&mut tp, rs[1], &[vi, u1, dp1]);
                let e2 = pl.p_forall_elim_many(&mut tp, rs[0], &[u1, dp1]);
                let _t147 = tp.refl(vi);
                let e3 = tp.app2_eq(add_head, _t147, e2);
                let _t1071 = tp.trans(e1, e3);
                tp.trans(_t1071, id2_eq_m)
            };
            // Prove `i + 1 < nmax` and `i + 1 < 64` and `i < nmax`!
            let d_le_q2 = {
                let _t148 = pl.p_forall_elim_many(&mut tp, rs[13], &[vd, u64_lim]);
                let d_le_64 = pl.p_imp_elim(&mut tp, _t148, d_lt_64);
                le_trans_step(&mut tp, &pl, rs[10], vd, u64_lim, q2, d_le_64, le_64_q2)
            };
            let i_le_q2 = {
                let _t149 = pl.p_forall_elim_many(&mut tp, rs[13], &[vi, u64_lim]);
                let i_le_64 = pl.p_imp_elim(&mut tp, _t149, i_lt_64);
                le_trans_step(&mut tp, &pl, rs[10], vi, u64_lim, q2, i_le_64, le_64_q2)
            };
            let i1_le_q2 = {
                let _t150 = pl.p_forall_elim_many(&mut tp, rs[13], &[vi, u64_lim]);
                let i_le_64 = pl.p_imp_elim(&mut tp, _t150, i_lt_64);
                let r18 = pl.p_forall_elim_many(&mut tp, rs[17], &[vi, u64_lim, u1]);
                let _t151 = pl.p_and_many(&mut tp, &[i_le_64, le_64_q2, le_1_q2]);
                let s = pl.p_imp_elim(&mut tp, r18, _t151);
                let ev65 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 64, 1);
                let ctx = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1072 = mk_u32_le(a, i1, v);
                    mk_lam(a, 30, tu32, _t1072)
                };
                let _t152 = tp.rewrite_ctx(ctx, ev65);
                let s65 = tp.eq_mp(_t152, s);
                let le_65_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 65, 0x3FFF_FFFF);
                let _t153 = tp.arena_mut();
                let _t154 = mk_u32(_t153, 65);
                le_trans_step(&mut tp, &pl, rs[10], i1, _t154, q2, s65, le_65_q2)
            };
            let dp1_le_q2 = {
                let _t155 = pl.p_forall_elim_many(&mut tp, rs[13], &[vd, u64_lim]);
                let d_le_64 = pl.p_imp_elim(&mut tp, _t155, d_lt_64);
                let r18 = pl.p_forall_elim_many(&mut tp, rs[17], &[vd, u64_lim, u1]);
                let _t156 = pl.p_and_many(&mut tp, &[d_le_64, le_64_q2, le_1_q2]);
                let s = pl.p_imp_elim(&mut tp, r18, _t156);
                let ev65 = alu_eval_step(&mut tp, BlockAluOp::I32Add, 64, 1);
                let ctx = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1073 = mk_u32_le(a, dp1, v);
                    mk_lam(a, 30, tu32, _t1073)
                };
                let _t157 = tp.rewrite_ctx(ctx, ev65);
                let s65 = tp.eq_mp(_t157, s);
                let le_65_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 65, 0x3FFF_FFFF);
                let _t158 = tp.arena_mut();
                let _t159 = mk_u32(_t158, 65);
                le_trans_step(&mut tp, &pl, rs[10], dp1, _t159, q2, s65, le_65_q2)
            };
            let lt_0_dp1 = {
                let lt_0_1 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 0, 1);
                let r34 = pl.p_forall_elim_many(&mut tp, rs[33], &[vd, u1, u0]);
                let d_lt_dp1 = {
                    let _t160 = pl.p_and_many(&mut tp, &[d_le_q2, le_1_q2, lt_0_1]);
                    let _t161 = pl.p_imp_elim(&mut tp, r34, _t160);
                    let s0 = pl.p_and_l(&mut tp, _t161);
                    let ctx = {
                        let a = tp.arena_mut();
                        let v = a.mk_fvar(30, tu32);
                        let _t1074 = mk_u32_lt(a, v, dp1);
                        mk_lam(a, 30, tu32, _t1074)
                    };
                    let _t1075 = pl.p_forall_elim(&mut tp, rs[2], vd);
                    let _t1076 = tp.rewrite_ctx(ctx, _t1075);
                    tp.eq_mp(_t1076, s0)
                };
                let r22 = pl.p_forall_elim_many(&mut tp, rs[21], &[u0, vd]);
                let le_0_q2 = alu_eval_step(&mut tp, BlockAluOp::I32LeU, 0, 0x3FFF_FFFF);
                let _t162 = pl.p_and_intro(&mut tp, le_0_q2, d_le_q2);
                let le_0_0d = pl.p_imp_elim(&mut tp, r22, _t162);
                let _t163 = pl.p_forall_elim_many(&mut tp, rs[0], &[u0, vd]);
                let _t164 = pl.p_forall_elim(&mut tp, rs[2], vd);
                let eq_0d = tp.trans(_t163, _t164);
                let ctx = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1077 = mk_u32_le(a, u0, v);
                    mk_lam(a, 30, tu32, _t1077)
                };
                let _t165 = tp.rewrite_ctx(ctx, eq_0d);
                let le_0_d = tp.eq_mp(_t165, le_0_0d);
                let r13 = pl.p_forall_elim_many(&mut tp, rs[12], &[u0, vd, dp1]);
                let _t1078 = pl.p_and_intro(&mut tp, le_0_d, d_lt_dp1);
                pl.p_imp_elim(&mut tp, r13, _t1078)
            };
            let i1_lt_m = {
                let r34 = pl.p_forall_elim_many(&mut tp, rs[33], &[i1, dp1, u0]);
                let _t166 = pl.p_and_many(&mut tp, &[i1_le_q2, dp1_le_q2, lt_0_dp1]);
                let _t167 = pl.p_imp_elim(&mut tp, r34, _t166);
                let s0 = pl.p_and_l(&mut tp, _t167);
                let ctx1 = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1079 = mk_u32_add(a, i1, dp1);
                    let _t1080 = mk_u32_lt(a, v, _t1079);
                    mk_lam(a, 30, tu32, _t1080)
                };
                let _t168 = pl.p_forall_elim(&mut tp, rs[2], i1);
                let _t169 = tp.rewrite_ctx(ctx1, _t168);
                let s1 = tp.eq_mp(_t169, s0);
                let ctx2 = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1081 = mk_u32_lt(a, i1, v);
                    mk_lam(a, 30, tu32, _t1081)
                };
                let _t1082 = tp.rewrite_ctx(ctx2, i1_dp1_eq_m);
                tp.eq_mp(_t1082, s1)
            };
            let i1_lt_64 = lt_le_trans_step(&mut tp, &pl, rs[11], i1, vnmax, u64_lim, i1_lt_m, h_m_64);
            let _t170 = pl.p_forall_elim_many(&mut tp, rs[13], &[i1, vnmax]);
            let i1_le_m = pl.p_imp_elim(&mut tp, _t170, i1_lt_m);
            let i_lt_m = prove_i_lt_n_of_succ_le(&mut tp, &pl, &rs, vi, vnmax, i_lt_64, i1_le_m);
            let i_lt_i1 = {
                let lt_0_1 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 0, 1);
                let r34 = pl.p_forall_elim_many(&mut tp, rs[33], &[vi, u1, u0]);
                let _t171 = pl.p_and_many(&mut tp, &[i_le_q2, le_1_q2, lt_0_1]);
                let _t172 = pl.p_imp_elim(&mut tp, r34, _t171);
                let s0 = pl.p_and_l(&mut tp, _t172);
                let ctx = {
                    let a = tp.arena_mut();
                    let v = a.mk_fvar(30, tu32);
                    let _t1083 = mk_u32_lt(a, v, i1);
                    mk_lam(a, 30, tu32, _t1083)
                };
                let _t1084 = pl.p_forall_elim(&mut tp, rs[2], vi);
                let _t1085 = tp.rewrite_ctx(ctx, _t1084);
                tp.eq_mp(_t1085, s0)
            };

            // Instantiate IH at `i + 1`!
            let _t173 = tp.forall_elim(&logic, ih_fa, i1);
            let _t174 = tp.conj(&logic, i1_lt_64, i1_dp1_eq_m);
            let ex_fd_n = tp.mp(&logic, _t173, _t174);
            let _t175 = tp.arena_mut();
            let sp_n_t = mk_spec(_t175, i1, vfd_n);
            let a_sp_n = tp.assume(sp_n_t);
            let hs_dn = tp.conj_l(&logic, a_sp_n);
            let sp_n_r1 = tp.conj_r(&logic, a_sp_n);
            let ih_s1 = tp.conj_l(&logic, sp_n_r1);
            let sp_n_r2 = tp.conj_r(&logic, sp_n_r1);
            let ih_s2 = tp.conj_l(&logic, sp_n_r2);
            let ih_s3 = tp.conj_r(&logic, sp_n_r2);

            let _t176 = tp.forall_elim(&logic, h_fold, vi);
            let fold_i = tp.mp(&logic, _t176, i_lt_m);
            let f_c1 = tp.conj_l(&logic, fold_i);
            let f_rest = tp.conj_r(&logic, fold_i);
            let f_c2 = tp.conj_l(&logic, f_rest);
            let f_c3 = tp.conj_r(&logic, f_rest);

            let _t177 = tp.arena_mut();
            let off = mk_u32_op(_t177, BlockAluOp::I32Mul, vi, u4);
            let _t178 = tp.arena_mut();
            let aa = mk_u32_add(_t178, vba, off);
            let _t179 = tp.arena_mut();
            let ab = mk_u32_add(_t179, vbb, off);
            let _t180 = tp.arena_mut();
            let ad = mk_u32_add(_t180, vbd, off);
            let ca = tp.arena_mut().mk_app(vaa, aa);
            let cb = tp.arena_mut().mk_app(vab, ab);
            let cd = tp.arena_mut().mk_app(vad, ad);
            let fdn_x = tp.arena_mut().mk_app(vfd_n, vx);
            let _t181 = tp.arena_mut();
            let x_fdn = mk_u32_op(_t181, BlockAluOp::I32Mul, vx, fdn_x);
            let _t182 = tp.arena_mut();
            let sum_d = mk_u32_add(_t182, cd, x_fdn);
            let _t183 = tp.arena_mut();
            let fd_cur = mk_lam(_t183, 13, tu32, sum_d);
            let _t184 = tp.forall_elim_many(&logic, r_step, &[vad, vbd, vnmax, vi, vfd_n]);
            let _t185 = tp.conj(&logic, i1_lt_m, hs_dn);
            let _t186 = tp.conj(&logic, i_lt_64, _t185);
            let hs_d_cur = tp.mp(&logic, _t184, _t186);
            let b_fd_cur = tp.beta(fd_cur, vx); // fd_cur x = cd + x * fdn x

            let i_lt_a_t = mk_u32_lt(tp.arena_mut(), vi, vna);
            let _t187 = tp.arena_mut();
            let i_lt_b_t = mk_u32_lt(_t187, vi, vnb);
            let _t188 = tp.arena_mut();
            let ni_lt_a_t = mk_c_not(_t188, i_lt_a_t);
            let _t189 = tp.arena_mut();
            let ni_lt_b_t = mk_c_not(_t189, i_lt_b_t);
            let _t190 = tp.arena_mut();
            let hs_a_t = mk_horner_suffix_app(_t190, vaa, vba, vna, vi, vfai);
            let _t191 = tp.arena_mut();
            let hs_b_t = mk_horner_suffix_app(_t191, vab, vbb, vnb, vi, vfbi);

            // Helper for ring rearrangement: `(a + b) + x * (fa + fb) = (a + x * fa) + (b + x * fb)`
            let ring_add_mul = |tp: &mut TheoryProof<'_>, a_t: TermId, b_t: TermId, p_t: TermId, q_t: TermId| -> Step {
                // x*(p+q) = (p+q)*x = p*x + q*x = x*p + x*q
                let _t192 = tp.arena_mut();
                let pq = mk_u32_add(_t192, p_t, q_t);
                let c_x_pq = pl.p_forall_elim_many(tp, rs[5], &[vx, pq]);
                let dist = pl.p_forall_elim_many(tp, rs[9], &[p_t, q_t, vx]);
                let c_px = pl.p_forall_elim_many(tp, rs[5], &[p_t, vx]);
                let c_qx = pl.p_forall_elim_many(tp, rs[5], &[q_t, vx]);
                let _t193 = tp.trans(c_x_pq, dist);
                let _t194 = tp.app2_eq(add_head, c_px, c_qx);
                let xpq_eq = tp.trans(_t193, _t194);
                let _t195 = tp.arena_mut();
                let xp = mk_u32_op(_t195, BlockAluOp::I32Mul, vx, p_t);
                let _t196 = tp.arena_mut();
                let xq = mk_u32_op(_t196, BlockAluOp::I32Mul, vx, q_t);
                let _t197 = tp.arena_mut();
                let ab = mk_u32_add(_t197, a_t, b_t);
                let r_ab = tp.refl(ab);
                let s1 = tp.app2_eq(add_head, r_ab, xpq_eq); // (a+b) + x*(p+q) = (a+b) + (xp+xq)
                // (a+b) + (xp+xq) = a + (b + (xp+xq)) = a + ((b+xp)+xq) = a + ((xp+b)+xq) = a + (xp+(b+xq)) = (a+xp)+(b+xq)
                let xp_xq = mk_u32_add(tp.arena_mut(), xp, xq);
                let s2 = pl.p_forall_elim_many(tp, rs[1], &[a_t, b_t, xp_xq]);
                let _t198 = tp.refl(a_t);
                let _t199 = pl.p_forall_elim_many(tp, rs[1], &[b_t, xp, xq]);
                let _t200 = tp.sym(_t199);
                let s3 = tp.app2_eq(add_head, _t198, _t200);
                let _t201 = tp.refl(a_t);
                let _t202 = pl.p_forall_elim_many(tp, rs[0], &[b_t, xp]);
                let _t203 = tp.refl(xq);
                let _t204 = tp.app2_eq(add_head, _t202, _t203);
                let s4 = tp.app2_eq(add_head, _t201, _t204);
                let _t205 = tp.refl(a_t);
                let _t206 = pl.p_forall_elim_many(tp, rs[1], &[xp, b_t, xq]);
                let s5 = tp.app2_eq(add_head, _t205, _t206);
                let _t207 = tp.arena_mut();
                let b_xq = mk_u32_add(_t207, b_t, xq);
                let _t208 = pl.p_forall_elim_many(tp, rs[1], &[a_t, xp, b_xq]);
                let s6 = tp.sym(_t208);
                let _t1086 = tp.trans(s1, s2);
                let _t1087 = tp.trans(_t1086, s3);
                let _t1088 = tp.trans(_t1087, s4);
                let _t1089 = tp.trans(_t1088, s5);
                tp.trans(_t1089, s6)
            };

            // Case s1: `i < na /\ i < nb`
            let s1 = {
                let _t209 = tp.arena_mut();
                let h = mk_c_and_many(_t209, &[i_lt_a_t, i_lt_b_t, hs_a_t, hs_b_t]);
                let ah = tp.assume(h);
                let lta = tp.conj_l(&logic, ah);
                let r1 = tp.conj_r(&logic, ah);
                let ltb = tp.conj_l(&logic, r1);
                let r2 = tp.conj_r(&logic, r1);
                let hsa = tp.conj_l(&logic, r2);
                let hsb = tp.conj_r(&logic, r2);
                let _t210 = tp.conj(&logic, lta, ltb);
                let cd_eq = tp.mp(&logic, f_c1, _t210);
                let _t211 = tp.forall_elim_many(&logic, r_inv, &[vaa, vba, vna, vi, vfai]);
                let _t212 = tp.mp(&logic, _t211, hsa);
                let inv_a = tp.conj_r(&logic, _t212);
                let _t213 = tp.forall_elim_many(&logic, r_inv, &[vab, vbb, vnb, vi, vfbi]);
                let _t214 = tp.mp(&logic, _t213, hsb);
                let inv_b = tp.conj_r(&logic, _t214);
                let (al, ar) = { let (_, l, r) = dest_c_bin(tp.arena(), inv_a.concl, C_OR).expect("inva"); (l, r) };
                let (bl, br) = { let (_, l, r) = dest_c_bin(tp.arena(), inv_b.concl, C_OR).expect("invb"); (l, r) };
                let goal_x = {
                    let a = tp.arena_mut();
                    let l = a.mk_app(fd_cur, vx);
                    let _t215 = a.mk_app(vfai, vx);
                    let _t216 = a.mk_app(vfbi, vx);
                    let r = mk_u32_add(a, _t215, _t216);
                    a.mk_eq_typed(tu32, l, r)
                };

                let br_a_eq = {
                    let a_al = tp.assume(al);
                    let i1_eq_na = tp.conj_l(&logic, a_al);
                    let _t217 = tp.conj_r(&logic, a_al);
                    let fa_eq_ca = tp.forall_elim(&logic, _t217, vx);
                    let na_le_i1 = {
                        let ctx = {
                            let a = tp.arena_mut();
                            let v = a.mk_fvar(30, tu32);
                            let _t1090 = mk_u32_le(a, vna, v);
                            mk_lam(a, 30, tu32, _t1090)
                        };
                        let _t1091 = tp.sym(i1_eq_na);
                        let _t1092 = tp.rewrite_ctx(ctx, _t1091);
                        let _t1093 = pl.p_forall_elim(&mut tp, rs[34], vna);
                        tp.eq_mp(_t1092, _t1093)
                    };
                    let n_i1_lt_na = not_lt_of_le(&mut tp, i1, vna, na_le_i1);

                    let br_b_eq = {
                        // Impossible: i1 = na and i1 = nb contradicts i1 < nmax & (na = nmax \/ nb = nmax)
                        let a_bl = tp.assume(bl);
                        let i1_eq_nb = tp.conj_l(&logic, a_bl);
                        let (ml, mr) = { let (_, l, r) = dest_c_bin(tp.arena(), h_max_or.concl, C_OR).expect("maxor"); (l, r) };
                        let bm1 = {
                            let am = tp.assume(ml); // na = nmax
                            let i1_eq_m = tp.trans(i1_eq_na, am);
                            let le_m_i1 = {
                                let ctx = {
                                    let a = tp.arena_mut();
                                    let v = a.mk_fvar(30, tu32);
                                    let _t1094 = mk_u32_le(a, vnmax, v);
                                    mk_lam(a, 30, tu32, _t1094)
                                };
                                let _t1095 = tp.sym(i1_eq_m);
                                let _t1096 = tp.rewrite_ctx(ctx, _t1095);
                                let _t1097 = pl.p_forall_elim(&mut tp, rs[34], vnmax);
                                tp.eq_mp(_t1096, _t1097)
                            };
                            let _t1098 = contra_le_lt(&mut tp, vnmax, i1, le_m_i1, i1_lt_m, goal_x);
                            tp.disch(&logic, ml, _t1098)
                        };
                        let bm2 = {
                            let am = tp.assume(mr); // nb = nmax
                            let i1_eq_m = tp.trans(i1_eq_nb, am);
                            let le_m_i1 = {
                                let ctx = {
                                    let a = tp.arena_mut();
                                    let v = a.mk_fvar(30, tu32);
                                    let _t1099 = mk_u32_le(a, vnmax, v);
                                    mk_lam(a, 30, tu32, _t1099)
                                };
                                let _t1100 = tp.sym(i1_eq_m);
                                let _t1101 = tp.rewrite_ctx(ctx, _t1100);
                                let _t1102 = pl.p_forall_elim(&mut tp, rs[34], vnmax);
                                tp.eq_mp(_t1101, _t1102)
                            };
                            let _t1103 = contra_le_lt(&mut tp, vnmax, i1, le_m_i1, i1_lt_m, goal_x);
                            tp.disch(&logic, mr, _t1103)
                        };
                        let _t1104 = tp.or_elim(&logic, h_max_or, bm1, bm2);
                        tp.disch(&logic, bl, _t1104)
                    };
                    let br_b_lt = {
                        let a_br = tp.assume(br);
                        let i1_lt_nb = tp.conj_l(&logic, a_br);
                        let ex_gb = tp.conj_r(&logic, a_br);
                        let gb_body = {
                            let a = tp.arena_mut();
                            let hsn = mk_horner_suffix_app(a, vab, vbb, vnb, i1, vgb);
                            let gbx = a.mk_app(vgb, vx);
                            let fbx = a.mk_app(vfbi, vx);
                            let _t218 = mk_u32_op(a, BlockAluOp::I32Mul, vx, gbx);
                            let s = mk_u32_add(a, cb, _t218);
                            let _t1105 = a.mk_eq_typed(tu32, fbx, s);
                            let _t1106 = mk_c_forall(a, 13, tu32, _t1105);
                            mk_c_and(a, hsn, _t1106)
                        };
                        let a_gb = tp.assume(gb_body);
                        let hs_gb = tp.conj_l(&logic, a_gb);
                        let _t219 = tp.conj_r(&logic, a_gb);
                        let fb_eq = tp.forall_elim(&logic, _t219, vx);
                        let _t220 = tp.forall_elim(&logic, ih_s3, vgb);
                        let _t221 = tp.conj(&logic, i1_lt_nb, hs_gb);
                        let _t222 = tp.conj(&logic, n_i1_lt_na, _t221);
                        let _t223 = tp.mp(&logic, _t220, _t222);
                        let fdn_eq_gb = tp.forall_elim(&logic, _t223, vx);
                        let _t224 = tp.refl(vx);
                        let x_eq = tp.app2_eq(mul_head, _t224, fdn_eq_gb);
                        let s1_a = tp.app2_eq(add_head, cd_eq, x_eq);
                        let s1_eq = tp.trans(b_fd_cur, s1_a); // (ca+cb) + x*gb
                        let gbx_t = tp.arena_mut().mk_app(vgb, vx);
                        let xgb = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Mul, vx, gbx_t);
                        let assoc = pl.p_forall_elim_many(&mut tp, rs[1], &[ca, cb, xgb]); // ca + (cb + x*gb)
                        let s2_eq = tp.trans(s1_eq, assoc);
                        let _t225 = tp.sym(fa_eq_ca);
                        let _t226 = tp.sym(fb_eq);
                        let rhs_eq = tp.app2_eq(add_head, _t225, _t226);
                        let gx_th = tp.trans(s2_eq, rhs_eq);
                        let _t1107 = tp.exists_elim(&logic, ex_gb, 20, u32_u32, gx_th);
                        tp.disch(&logic, br, _t1107)
                    };
                    let _t1108 = tp.or_elim(&logic, inv_b, br_b_eq, br_b_lt);
                    tp.disch(&logic, al, _t1108)
                };

                let br_a_lt = {
                    let a_ar = tp.assume(ar);
                    let i1_lt_na = tp.conj_l(&logic, a_ar);
                    let ex_ga = tp.conj_r(&logic, a_ar);
                    let ga_body = {
                        let a = tp.arena_mut();
                        let hsn = mk_horner_suffix_app(a, vaa, vba, vna, i1, vga);
                        let gax = a.mk_app(vga, vx);
                        let fax = a.mk_app(vfai, vx);
                        let _t227 = mk_u32_op(a, BlockAluOp::I32Mul, vx, gax);
                        let s = mk_u32_add(a, ca, _t227);
                        let _t1109 = a.mk_eq_typed(tu32, fax, s);
                        let _t1110 = mk_c_forall(a, 13, tu32, _t1109);
                        mk_c_and(a, hsn, _t1110)
                    };
                    let a_ga = tp.assume(ga_body);
                    let hs_ga = tp.conj_l(&logic, a_ga);
                    let _t228 = tp.conj_r(&logic, a_ga);
                    let fa_eq = tp.forall_elim(&logic, _t228, vx);
                    let gax = tp.arena_mut().mk_app(vga, vx);

                    let br_b_eq = {
                        let a_bl = tp.assume(bl);
                        let i1_eq_nb = tp.conj_l(&logic, a_bl);
                        let _t229 = tp.conj_r(&logic, a_bl);
                        let fb_eq_cb = tp.forall_elim(&logic, _t229, vx);
                        let nb_le_i1 = {
                            let ctx = {
                                let a = tp.arena_mut();
                                let v = a.mk_fvar(30, tu32);
                                let _t1111 = mk_u32_le(a, vnb, v);
                                mk_lam(a, 30, tu32, _t1111)
                            };
                            let _t1112 = tp.sym(i1_eq_nb);
                            let _t1113 = tp.rewrite_ctx(ctx, _t1112);
                            let _t1114 = pl.p_forall_elim(&mut tp, rs[34], vnb);
                            tp.eq_mp(_t1113, _t1114)
                        };
                        let n_i1_lt_nb = not_lt_of_le(&mut tp, i1, vnb, nb_le_i1);
                        let _t230 = tp.forall_elim(&logic, ih_s2, vga);
                        let _t231 = tp.conj(&logic, n_i1_lt_nb, hs_ga);
                        let _t232 = tp.conj(&logic, i1_lt_na, _t231);
                        let _t233 = tp.mp(&logic, _t230, _t232);
                        let fdn_eq_ga = tp.forall_elim(&logic, _t233, vx);
                        let _t234 = tp.refl(vx);
                        let x_eq = tp.app2_eq(mul_head, _t234, fdn_eq_ga);
                        let s1_a = tp.app2_eq(add_head, cd_eq, x_eq);
                        let s1_eq = tp.trans(b_fd_cur, s1_a); // (ca+cb) + x*ga
                        let xga = mk_u32_op(tp.arena_mut(), BlockAluOp::I32Mul, vx, gax);
                        // (ca+cb)+xga = ca+(cb+xga) = ca+(xga+cb) = (ca+xga)+cb
                        let e1 = pl.p_forall_elim_many(&mut tp, rs[1], &[ca, cb, xga]);
                        let _t235 = tp.refl(ca);
                        let _t236 = pl.p_forall_elim_many(&mut tp, rs[0], &[cb, xga]);
                        let e2 = tp.app2_eq(add_head, _t235, _t236);
                        let _t237 = pl.p_forall_elim_many(&mut tp, rs[1], &[ca, xga, cb]);
                        let e3 = tp.sym(_t237);
                        let _t238 = tp.trans(s1_eq, e1);
                        let _t239 = tp.trans(_t238, e2);
                        let s2_eq = tp.trans(_t239, e3);
                        let _t240 = tp.sym(fa_eq);
                        let _t241 = tp.sym(fb_eq_cb);
                        let rhs_eq = tp.app2_eq(add_head, _t240, _t241);
                        let _t1115 = tp.trans(s2_eq, rhs_eq);
                        tp.disch(&logic, bl, _t1115)
                    };
                    let br_b_lt = {
                        let a_br = tp.assume(br);
                        let i1_lt_nb = tp.conj_l(&logic, a_br);
                        let ex_gb = tp.conj_r(&logic, a_br);
                        let gb_body = {
                            let a = tp.arena_mut();
                            let hsn = mk_horner_suffix_app(a, vab, vbb, vnb, i1, vgb);
                            let gbx = a.mk_app(vgb, vx);
                            let fbx = a.mk_app(vfbi, vx);
                            let _t242 = mk_u32_op(a, BlockAluOp::I32Mul, vx, gbx);
                            let s = mk_u32_add(a, cb, _t242);
                            let _t1116 = a.mk_eq_typed(tu32, fbx, s);
                            let _t1117 = mk_c_forall(a, 13, tu32, _t1116);
                            mk_c_and(a, hsn, _t1117)
                        };
                        let a_gb = tp.assume(gb_body);
                        let hs_gb = tp.conj_l(&logic, a_gb);
                        let _t243 = tp.conj_r(&logic, a_gb);
                        let fb_eq = tp.forall_elim(&logic, _t243, vx);
                        let gbx = tp.arena_mut().mk_app(vgb, vx);
                        let _t244 = tp.forall_elim_many(&logic, ih_s1, &[vga, vgb]);
                        let _t245 = tp.conj(&logic, hs_ga, hs_gb);
                        let _t246 = tp.conj(&logic, i1_lt_nb, _t245);
                        let _t247 = tp.conj(&logic, i1_lt_na, _t246);
                        let _t248 = tp.mp(&logic, _t244, _t247);
                        let fdn_eq_sum = tp.forall_elim(&logic, _t248, vx);
                        let _t249 = tp.refl(vx);
                        let x_eq = tp.app2_eq(mul_head, _t249, fdn_eq_sum);
                        let _t250 = tp.app2_eq(add_head, cd_eq, x_eq);
                        let s1_eq = tp.trans(b_fd_cur, _t250);
                        let rearr = ring_add_mul(&mut tp, ca, cb, gax, gbx);
                        let _t251 = tp.sym(fa_eq);
                        let _t252 = tp.sym(fb_eq);
                        let rhs_eq = tp.app2_eq(add_head, _t251, _t252);
                        let _t253 = tp.trans(s1_eq, rearr);
                        let gx_th = tp.trans(_t253, rhs_eq);
                        let _t1118 = tp.exists_elim(&logic, ex_gb, 20, u32_u32, gx_th);
                        tp.disch(&logic, br, _t1118)
                    };
                    let gx_from_ga = tp.or_elim(&logic, inv_b, br_b_eq, br_b_lt);
                    let _t1119 = tp.exists_elim(&logic, ex_ga, 19, u32_u32, gx_from_ga);
                    tp.disch(&logic, ar, _t1119)
                };
                let eq_x = tp.or_elim(&logic, inv_a, br_a_eq, br_a_lt);
                let _t1120 = tp.forall_intro(&logic, 13, tu32, eq_x);
                let _t1121 = tp.disch(&logic, h, _t1120);
                tp.forall_intro_many(&logic, &[(16, u32_u32), (17, u32_u32)], _t1121)
            };

            // Case s2: `i < na /\ ~(i < nb)` -> `nb <= i < i + 1 < nmax`, so `~(i + 1 < nb)` and `na = nmax` (hence `i + 1 < na`)!
            let s2 = {
                let _t254 = tp.arena_mut();
                let h = mk_c_and_many(_t254, &[i_lt_a_t, ni_lt_b_t, hs_a_t]);
                let ah = tp.assume(h);
                let lta = tp.conj_l(&logic, ah);
                let r1 = tp.conj_r(&logic, ah);
                let nltb = tp.conj_l(&logic, r1);
                let hsa = tp.conj_r(&logic, r1);
                let _t255 = tp.conj(&logic, lta, nltb);
                let cd_eq = tp.mp(&logic, f_c2, _t255);
                let nb_le_i = le_of_not_lt(&mut tp, vi, vnb, nltb);
                let _t256 = pl.p_forall_elim_many(&mut tp, rs[12], &[vnb, vi, i1]);
                let _t257 = pl.p_and_intro(&mut tp, nb_le_i, i_lt_i1);
                let nb_lt_i1 = pl.p_imp_elim(&mut tp, _t256, _t257);
                let _t258 = pl.p_forall_elim_many(&mut tp, rs[13], &[vnb, i1]);
                let nb_le_i1 = pl.p_imp_elim(&mut tp, _t258, nb_lt_i1);
                let n_i1_lt_nb = not_lt_of_le(&mut tp, i1, vnb, nb_le_i1);
                let nb_lt_m = lt_le_trans_step(&mut tp, &pl, rs[11], vnb, i1, vnmax, nb_lt_i1, i1_le_m);
                let i1_lt_na = {
                    let (ml, mr) = { let (_, l, r) = dest_c_bin(tp.arena(), h_max_or.concl, C_OR).expect("maxor"); (l, r) };
                    let b1 = {
                        let am = tp.assume(ml); // na = nmax
                        let ctx = {
                            let a = tp.arena_mut();
                            let v = a.mk_fvar(30, tu32);
                            let _t1122 = mk_u32_lt(a, i1, v);
                            mk_lam(a, 30, tu32, _t1122)
                        };
                        let _t1123 = tp.sym(am);
                        let _t1124 = tp.rewrite_ctx(ctx, _t1123);
                        let _t1125 = tp.eq_mp(_t1124, i1_lt_m);
                        tp.disch(&logic, ml, _t1125)
                    };
                    let b2 = {
                        let am = tp.assume(mr); // nb = nmax
                        let le_m_nb = {
                            let ctx = {
                                let a = tp.arena_mut();
                                let v = a.mk_fvar(30, tu32);
                                let _t1126 = mk_u32_le(a, vnmax, v);
                                mk_lam(a, 30, tu32, _t1126)
                            };
                            let _t1127 = tp.sym(am);
                            let _t1128 = tp.rewrite_ctx(ctx, _t1127);
                            let _t1129 = pl.p_forall_elim(&mut tp, rs[34], vnmax);
                            tp.eq_mp(_t1128, _t1129)
                        };
                        let _t1130 = tp.arena_mut();
                        let _t1131 = mk_u32_lt(_t1130, i1, vna);
                        let _t1132 = contra_le_lt(&mut tp, vnmax, vnb, le_m_nb, nb_lt_m, _t1131);
                        tp.disch(&logic, mr, _t1132)
                    };
                    tp.or_elim(&logic, h_max_or, b1, b2)
                };
                let _t259 = tp.forall_elim_many(&logic, r_inv, &[vaa, vba, vna, vi, vfai]);
                let _t260 = tp.mp(&logic, _t259, hsa);
                let inv_a = tp.conj_r(&logic, _t260);
                let (al, ar) = { let (_, l, r) = dest_c_bin(tp.arena(), inv_a.concl, C_OR).expect("inva"); (l, r) };
                let goal_x = {
                    let a = tp.arena_mut();
                    let _t1133 = a.mk_app(fd_cur, vx);
                    let _t1134 = a.mk_app(vfai, vx);
                    a.mk_eq_typed(tu32, _t1133, _t1134)
                };
                let br1 = {
                    let a1 = tp.assume(al);
                    let eq_n = tp.conj_l(&logic, a1);
                    let le_na_i1 = {
                        let ctx = {
                            let a = tp.arena_mut();
                            let v = a.mk_fvar(30, tu32);
                            let _t1135 = mk_u32_le(a, vna, v);
                            mk_lam(a, 30, tu32, _t1135)
                        };
                        let _t1136 = tp.sym(eq_n);
                        let _t1137 = tp.rewrite_ctx(ctx, _t1136);
                        let _t1138 = pl.p_forall_elim(&mut tp, rs[34], vna);
                        tp.eq_mp(_t1137, _t1138)
                    };
                    let _t1139 = contra_le_lt(&mut tp, vna, i1, le_na_i1, i1_lt_na, goal_x);
                    tp.disch(&logic, al, _t1139)
                };
                let br2 = {
                    let a2 = tp.assume(ar);
                    let ex_ga = tp.conj_r(&logic, a2);
                    let ga_body = {
                        let a = tp.arena_mut();
                        let hsn = mk_horner_suffix_app(a, vaa, vba, vna, i1, vga);
                        let gax = a.mk_app(vga, vx);
                        let fax = a.mk_app(vfai, vx);
                        let _t261 = mk_u32_op(a, BlockAluOp::I32Mul, vx, gax);
                        let s = mk_u32_add(a, ca, _t261);
                        let _t1140 = a.mk_eq_typed(tu32, fax, s);
                        let _t1141 = mk_c_forall(a, 13, tu32, _t1140);
                        mk_c_and(a, hsn, _t1141)
                    };
                    let a_ga = tp.assume(ga_body);
                    let hs_ga = tp.conj_l(&logic, a_ga);
                    let _t262 = tp.conj_r(&logic, a_ga);
                    let fa_eq = tp.forall_elim(&logic, _t262, vx);
                    let _t263 = tp.forall_elim(&logic, ih_s2, vga);
                    let _t264 = tp.conj(&logic, n_i1_lt_nb, hs_ga);
                    let _t265 = tp.conj(&logic, i1_lt_na, _t264);
                    let _t266 = tp.mp(&logic, _t263, _t265);
                    let fdn_eq_ga = tp.forall_elim(&logic, _t266, vx);
                    let _t267 = tp.refl(vx);
                    let x_eq = tp.app2_eq(mul_head, _t267, fdn_eq_ga);
                    let _t268 = tp.app2_eq(add_head, cd_eq, x_eq);
                    let _t269 = tp.trans(b_fd_cur, _t268);
                    let _t270 = tp.sym(fa_eq);
                    let eq_x = tp.trans(_t269, _t270);
                    let _t1142 = tp.exists_elim(&logic, ex_ga, 19, u32_u32, eq_x);
                    tp.disch(&logic, ar, _t1142)
                };
                let eq_x = tp.or_elim(&logic, inv_a, br1, br2);
                let _t1143 = tp.forall_intro(&logic, 13, tu32, eq_x);
                let _t1144 = tp.disch(&logic, h, _t1143);
                tp.forall_intro(&logic, 16, u32_u32, _t1144)
            };

            // Case s3: `~(i < na) /\ i < nb` -> symmetric!
            let s3 = {
                let _t271 = tp.arena_mut();
                let h = mk_c_and_many(_t271, &[ni_lt_a_t, i_lt_b_t, hs_b_t]);
                let ah = tp.assume(h);
                let nlta = tp.conj_l(&logic, ah);
                let r1 = tp.conj_r(&logic, ah);
                let ltb = tp.conj_l(&logic, r1);
                let hsb = tp.conj_r(&logic, r1);
                let _t272 = tp.conj(&logic, nlta, ltb);
                let cd_eq = tp.mp(&logic, f_c3, _t272);
                let na_le_i = le_of_not_lt(&mut tp, vi, vna, nlta);
                let _t273 = pl.p_forall_elim_many(&mut tp, rs[12], &[vna, vi, i1]);
                let _t274 = pl.p_and_intro(&mut tp, na_le_i, i_lt_i1);
                let na_lt_i1 = pl.p_imp_elim(&mut tp, _t273, _t274);
                let _t275 = pl.p_forall_elim_many(&mut tp, rs[13], &[vna, i1]);
                let na_le_i1 = pl.p_imp_elim(&mut tp, _t275, na_lt_i1);
                let n_i1_lt_na = not_lt_of_le(&mut tp, i1, vna, na_le_i1);
                let na_lt_m = lt_le_trans_step(&mut tp, &pl, rs[11], vna, i1, vnmax, na_lt_i1, i1_le_m);
                let i1_lt_nb = {
                    let (ml, mr) = { let (_, l, r) = dest_c_bin(tp.arena(), h_max_or.concl, C_OR).expect("maxor"); (l, r) };
                    let b1 = {
                        let am = tp.assume(ml); // na = nmax
                        let le_m_na = {
                            let ctx = {
                                let a = tp.arena_mut();
                                let v = a.mk_fvar(30, tu32);
                                let _t1145 = mk_u32_le(a, vnmax, v);
                                mk_lam(a, 30, tu32, _t1145)
                            };
                            let _t1146 = tp.sym(am);
                            let _t1147 = tp.rewrite_ctx(ctx, _t1146);
                            let _t1148 = pl.p_forall_elim(&mut tp, rs[34], vnmax);
                            tp.eq_mp(_t1147, _t1148)
                        };
                        let _t1149 = tp.arena_mut();
                        let _t1150 = mk_u32_lt(_t1149, i1, vnb);
                        let _t1151 = contra_le_lt(&mut tp, vnmax, vna, le_m_na, na_lt_m, _t1150);
                        tp.disch(&logic, ml, _t1151)
                    };
                    let b2 = {
                        let am = tp.assume(mr); // nb = nmax
                        let ctx = {
                            let a = tp.arena_mut();
                            let v = a.mk_fvar(30, tu32);
                            let _t1152 = mk_u32_lt(a, i1, v);
                            mk_lam(a, 30, tu32, _t1152)
                        };
                        let _t1153 = tp.sym(am);
                        let _t1154 = tp.rewrite_ctx(ctx, _t1153);
                        let _t1155 = tp.eq_mp(_t1154, i1_lt_m);
                        tp.disch(&logic, mr, _t1155)
                    };
                    tp.or_elim(&logic, h_max_or, b1, b2)
                };
                let _t276 = tp.forall_elim_many(&logic, r_inv, &[vab, vbb, vnb, vi, vfbi]);
                let _t277 = tp.mp(&logic, _t276, hsb);
                let inv_b = tp.conj_r(&logic, _t277);
                let (bl, br) = { let (_, l, r) = dest_c_bin(tp.arena(), inv_b.concl, C_OR).expect("invb"); (l, r) };
                let goal_x = {
                    let a = tp.arena_mut();
                    let _t1156 = a.mk_app(fd_cur, vx);
                    let _t1157 = a.mk_app(vfbi, vx);
                    a.mk_eq_typed(tu32, _t1156, _t1157)
                };
                let br1 = {
                    let a1 = tp.assume(bl);
                    let eq_n = tp.conj_l(&logic, a1);
                    let le_nb_i1 = {
                        let ctx = {
                            let a = tp.arena_mut();
                            let v = a.mk_fvar(30, tu32);
                            let _t1158 = mk_u32_le(a, vnb, v);
                            mk_lam(a, 30, tu32, _t1158)
                        };
                        let _t1159 = tp.sym(eq_n);
                        let _t1160 = tp.rewrite_ctx(ctx, _t1159);
                        let _t1161 = pl.p_forall_elim(&mut tp, rs[34], vnb);
                        tp.eq_mp(_t1160, _t1161)
                    };
                    let _t1162 = contra_le_lt(&mut tp, vnb, i1, le_nb_i1, i1_lt_nb, goal_x);
                    tp.disch(&logic, bl, _t1162)
                };
                let br2 = {
                    let a2 = tp.assume(br);
                    let ex_gb = tp.conj_r(&logic, a2);
                    let gb_body = {
                        let a = tp.arena_mut();
                        let hsn = mk_horner_suffix_app(a, vab, vbb, vnb, i1, vgb);
                        let gbx = a.mk_app(vgb, vx);
                        let fbx = a.mk_app(vfbi, vx);
                        let _t278 = mk_u32_op(a, BlockAluOp::I32Mul, vx, gbx);
                        let s = mk_u32_add(a, cb, _t278);
                        let _t1163 = a.mk_eq_typed(tu32, fbx, s);
                        let _t1164 = mk_c_forall(a, 13, tu32, _t1163);
                        mk_c_and(a, hsn, _t1164)
                    };
                    let a_gb = tp.assume(gb_body);
                    let hs_gb = tp.conj_l(&logic, a_gb);
                    let _t279 = tp.conj_r(&logic, a_gb);
                    let fb_eq = tp.forall_elim(&logic, _t279, vx);
                    let _t280 = tp.forall_elim(&logic, ih_s3, vgb);
                    let _t281 = tp.conj(&logic, i1_lt_nb, hs_gb);
                    let _t282 = tp.conj(&logic, n_i1_lt_na, _t281);
                    let _t283 = tp.mp(&logic, _t280, _t282);
                    let fdn_eq_gb = tp.forall_elim(&logic, _t283, vx);
                    let _t284 = tp.refl(vx);
                    let x_eq = tp.app2_eq(mul_head, _t284, fdn_eq_gb);
                    let _t285 = tp.app2_eq(add_head, cd_eq, x_eq);
                    let _t286 = tp.trans(b_fd_cur, _t285);
                    let _t287 = tp.sym(fb_eq);
                    let eq_x = tp.trans(_t286, _t287);
                    let _t1165 = tp.exists_elim(&logic, ex_gb, 20, u32_u32, eq_x);
                    tp.disch(&logic, br, _t1165)
                };
                let eq_x = tp.or_elim(&logic, inv_b, br1, br2);
                let _t1166 = tp.forall_intro(&logic, 13, tu32, eq_x);
                let _t1167 = tp.disch(&logic, h, _t1166);
                tp.forall_intro(&logic, 17, u32_u32, _t1167)
            };

            let _t288 = tp.conj(&logic, s2, s3);
            let _t289 = tp.conj(&logic, s1, _t288);
            let wit_th = tp.conj(&logic, hs_d_cur, _t289);
            let ex_pred = {
                let a = tp.arena_mut();
                let _t1168 = mk_spec(a, vi, vfd);
                mk_lam(a, 12, u32_u32, _t1168)
            };
            let ex_cur = tp.exists_intro(&logic, u32_u32, ex_pred, fd_cur, wit_th);
            let ex_from_ih = tp.exists_elim(&logic, ex_fd_n, 18, u32_u32, ex_cur);
            let _t290 = tp.disch(&logic, hi_t, ex_from_ih);
            let fa_i = tp.forall_intro(&logic, 15, tu32, _t290);
            let _t291 = tp.beta(pred, dp1);
            let p_dp1 = tp.eq_mp_rev(_t291, fa_i);
            let _t1169 = pl.p_imp_intro(&mut tp, h_step_t, p_dp1);
            pl.p_forall_intro(&mut tp, 14, tu32, _t1169)
        };

        // Fire `u32_bounded_ind_64` at `d = nmax - 1` and `i = 0`!
        let _t292 = pl.p_forall_elim(&mut tp, r_ind64, pred);
        let _t293 = pl.p_and_intro(&mut tp, p_zero, p_step);
        let all_d = pl.p_imp_elim(&mut tp, _t292, _t293);
        let _t294 = tp.arena_mut();
        let d_top = mk_u32_op(_t294, BlockAluOp::I32Sub, vnmax, u1);
        let le_1_m = le_trans_step(&mut tp, &pl, rs[10], u1, vna, vnmax, h_1_na, h_na_m);
        let d_top_le_64 = {
            let _t295 = pl.p_forall_elim_many(&mut tp, rs[22], &[u1, vnmax]);
            let d_le_m = pl.p_imp_elim(&mut tp, _t295, le_1_m);
            le_trans_step(&mut tp, &pl, rs[10], d_top, vnmax, u64_lim, d_le_m, h_m_64)
        };
        let _t296 = tp.beta(pred, d_top);
        let _t297 = pl.p_forall_elim(&mut tp, all_d, d_top);
        let _t298 = pl.p_imp_elim(&mut tp, _t297, d_top_le_64);
        let p_top = tp.eq_mp(_t296, _t298);
        let lt_0_64 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 0, 64);
        let eq_0_m = {
            let e_sub = pl.p_forall_elim_many(&mut tp, rs[4], &[vnmax, u1]); // (nmax - 1) + 1 = nmax
            let d1 = mk_u32_add(tp.arena_mut(), d_top, u1);
            let _t299 = pl.p_forall_elim_many(&mut tp, rs[0], &[u0, d1]);
            let _t300 = pl.p_forall_elim(&mut tp, rs[2], d1);
            let e_0 = tp.trans(_t299, _t300);
            tp.trans(e_0, e_sub)
        };
        let _t301 = tp.forall_elim(&logic, p_top, u0);
        let _t302 = tp.conj(&logic, lt_0_64, eq_0_m);
        let ex_fd0 = tp.mp(&logic, _t301, _t302);

        // Project `∃fd. C_HORNER_SUFFIX arr_d bd nmax 0 fd /\ ∀x. fd x = fa x + fb x`!
        let _t303 = tp.arena_mut();
        let sp0_t = mk_spec(_t303, u0, vfd);
        let a_sp0 = tp.assume(sp0_t);
        let hs_d0 = tp.conj_l(&logic, a_sp0);
        let _t304 = tp.conj_r(&logic, a_sp0);
        let s1_0 = tp.conj_l(&logic, _t304);
        let lt_0_1 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 0, 1);
        let lt_0_na = lt_le_trans_step(&mut tp, &pl, rs[11], u0, u1, vna, lt_0_1, h_1_na);
        let lt_0_nb = lt_le_trans_step(&mut tp, &pl, rs[11], u0, u1, vnb, lt_0_1, h_1_nb);
        let _t305 = tp.forall_elim_many(&logic, s1_0, &[vfa, vfb]);
        let _t306 = tp.conj(&logic, h_hsa0, h_hsb0);
        let _t307 = tp.conj(&logic, lt_0_nb, _t306);
        let _t308 = tp.conj(&logic, lt_0_na, _t307);
        let eq_fa_fb = tp.mp(&logic, _t305, _t308);
        let res_pred = {
            let a = tp.arena_mut();
            let hsd = mk_horner_suffix_app(a, vad, vbd, vnmax, u0, vfd);
            let fdx = a.mk_app(vfd, vx);
            let _t309 = a.mk_app(vfa, vx);
            let _t310 = a.mk_app(vfb, vx);
            let sum = mk_u32_add(a, _t309, _t310);
            let _t311 = a.mk_eq_typed(tu32, fdx, sum);
            let eq = mk_c_forall(a, 13, tu32, _t311);
            let _t1170 = mk_c_and(a, hsd, eq);
            mk_lam(a, 12, u32_u32, _t1170)
        };
        let _t312 = tp.conj(&logic, hs_d0, eq_fa_fb);
        let res_ex = tp.exists_intro(&logic, u32_u32, res_pred, vfd, _t312);
        let post_th = tp.exists_elim(&logic, ex_fd0, 12, u32_u32, res_ex);
        let imp = tp.disch(&logic, hyp_t, post_th);
        let th = tp.forall_intro_many(
            &logic,
            &[
                (0, u32_u32),
                (1, tu32),
                (2, tu32),
                (3, u32_u32),
                (4, u32_u32),
                (5, tu32),
                (6, tu32),
                (7, u32_u32),
                (8, u32_u32),
                (9, tu32),
                (10, tu32),
            ],
            imp,
        );
        let _ = m_le_q2;
        debug_assert_eq!(th.concl, target);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok((inv_h, frame_h, eq_h, add_h))
}

#[inline(never)]
fn admit_budget_laws(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
    u32_not_lt_zero: Hash,
    u32_lt_succ_split: Hash,
    const_id: u32,
    unfold_h: Hash,
    step: u64,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (tu32, tu64, b) = (a.ty_u32(), a.ty_u64(), a.ty_bool());
    let vk = a.mk_fvar(0, tu32);
    let (u0, u1, u64_lim, u65_lim) = (mk_u32(&mut a, 0), mk_u32(&mut a, 1), mk_u32(&mut a, 64), mk_u32(&mut a, 65));

    let unf_c = {
        let lhs = mk_app1(&mut a, const_id, vk);
        let mut cur = mk_u64(&mut a, 64 * step);
        for k in (0..64u32).rev() {
            let lk = mk_u32(&mut a, k);
            let eq = a.mk_eq_typed(tu32, vk, lk);
            let val = mk_u64(&mut a, u64::from(k) * step);
            cur = mk_c_cond(&mut a, tu64, eq, val, cur);
        }
        a.mk_eq_typed(tu64, lhs, cur)
    };
    let nlt0_c = {
        let va = a.mk_fvar(0, tu32);
        let lt = mk_u32_lt(&mut a, va, u0);
        let _t1171 = a.mk_not(lt);
        a.mk_forall(0, tu32, _t1171)
    };
    let split_c = {
        let (x, n) = (a.mk_fvar(0, tu32), a.mk_fvar(1, tu32));
        let np1 = mk_u32_add(&mut a, n, u1);
        let lt_np1 = mk_u32_lt(&mut a, x, np1);
        let _t313 = a.mk_eq_typed(tu32, x, n);
        let _t314 = mk_u32_lt(&mut a, x, n);
        let dis = a.mk_or(_t313, _t314);
        let _t1172 = a.mk_imp(lt_np1, dis);
        let _t1173 = a.mk_forall(1, tu32, _t1172);
        a.mk_forall(0, tu32, _t1173)
    };
    let target = mk_budget_laws_concl(&mut a, const_id, step);

    let mut tp = TheoryProof::new(&mut a);
    let pl = PrimLogic::load(&mut tp, logic, prim_or_eq);
    let ra = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32RingArith);
    let rs = pl.p_and_split(&mut tp, ra, 35);
    let fl_ax = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U64FuelLaws);
    let fl = pl.p_and_split(&mut tp, fl_ax, 11);
    let r_unf = tp.ref_thm_concl(unfold_h, unf_c);
    let r_nlt0 = tp.ref_thm_concl(u32_not_lt_zero, nlt0_c);
    let r_split = tp.ref_thm_concl(u32_lt_succ_split, split_c);

    let c_true_thm = tp.truth(&logic);
    let _t315 = tp.arena_mut();
    let c_false_t = mk_c_false(_t315);

    // Helper: evaluate `C_BUDGET(U32Lit(k)) = U64Lit(k * step)` for `k in 0..=64`
    let mut b_eqs = Vec::with_capacity(65);
    for k in 0..=64u32 {
        let _t316 = tp.arena_mut();
        let lk = mk_u32(_t316, k);
        let mut cur = tp.inst_term(r_unf, vec![(0, tu32, lk)]);
        // Build the chain of tail expressions for j = 0..64
        let mut tails = vec![mk_u64(tp.arena_mut(), 64 * step); 65];
        for j in (0..64u32).rev() {
            let _t317 = tp.arena_mut();
            let lj = mk_u32(_t317, j);
            let eq = tp.arena_mut().mk_eq_typed(tu32, lk, lj);
            let _t318 = tp.arena_mut();
            let val = mk_u64(_t318, u64::from(j) * step);
            tails[j as usize] = mk_c_cond(tp.arena_mut(), tu64, eq, val, tails[(j + 1) as usize]);
        }
        for j in 0..64u32 {
            let _t319 = tp.arena_mut();
            let lj = mk_u32(_t319, j);
            let _t320 = tp.arena_mut();
            let val_j = mk_u64(_t320, u64::from(j) * step);
            let else_j = tails[(j + 1) as usize];
            let eq_kj_t = tp.arena_mut().mk_eq_typed(tu32, lk, lj);
            let cond_ctx = {
                let aa = tp.arena_mut();
                let vp = aa.mk_fvar(30, b);
                let _t1174 = mk_c_cond(aa, tu64, vp, val_j, else_j);
                mk_lam(aa, 30, b, _t1174)
            };
            if j == k {
                let _t321 = tp.refl(lk);
                let eq_t = tp.deduct(_t321, c_true_thm);
                let rw = tp.rewrite_ctx(cond_ctx, eq_t);
                let ct_step = tp.cond_true_step(&logic, tu64, val_j, else_j);
                let step_t = tp.trans(rw, ct_step);
                cur = tp.trans(cur, step_t);
                break;
            } else {
                let neq = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U32LitNeq { a: k, b: j });
                let a_eq = tp.assume(eq_kj_t);
                let cf = pl.p_not_elim(&mut tp, neq, a_eq);
                let a_f = tp.assume(c_false_t);
                let eq_from_f = tp.false_elim(&logic, a_f, eq_kj_t);
                let eq_f = tp.deduct(eq_from_f, cf);
                let rw = tp.rewrite_ctx(cond_ctx, eq_f);
                let cf_step = tp.cond_false_step(&logic, tu64, val_j, else_j);
                let step_f = tp.trans(rw, cf_step);
                cur = tp.trans(cur, step_f);
            }
        }
        b_eqs.push(cur);
    }

    // c0: C_BUDGET 1 = step
    let c0 = b_eqs[1];

    // Helper: prove `∀k. k < limit ==> P(k)` given `p_vals[0..limit]`!
    let prove_lt_cases = |tp: &mut TheoryProof<'_>, limit: u32, pred_lam: TermId, p_vals: &[Step]| -> Step {
        let goal_k = tp.arena_mut().mk_app(pred_lam, vk);
        let mut cur_imp = {
            let _t322 = tp.arena_mut();
            let lt0 = mk_u32_lt(_t322, vk, u0);
            let a_lt0 = tp.assume(lt0);
            let nlt = pl.p_forall_elim(tp, r_nlt0, vk);
            let _t1175 = pl.p_exfalso(tp, nlt, a_lt0, goal_k);
            tp.disch(&logic, lt0, _t1175)
        };
        for n in 0..limit {
            let _t323 = tp.arena_mut();
            let ln = mk_u32(_t323, n);
            let _t324 = tp.arena_mut();
            let lnp1 = mk_u32(_t324, n + 1);
            let _t325 = tp.arena_mut();
            let lt_np1_t = mk_u32_lt(_t325, vk, lnp1);
            let a_lt = tp.assume(lt_np1_t);
            let add_eq = alu_eval_step(tp, BlockAluOp::I32Add, n, 1);
            let lt_ctx = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let _t1176 = mk_u32_lt(aa, vk, vx);
                mk_lam(aa, 20, tu32, _t1176)
            };
            let _t326 = tp.sym(add_eq);
            let _t327 = tp.rewrite_ctx(lt_ctx, _t326);
            let lt_add = tp.eq_mp(_t327, a_lt);
            let _t328 = pl.p_forall_elim_many(tp, r_split, &[vk, ln]);
            let dis = pl.p_imp_elim(tp, _t328, lt_add);

            let eq_t = tp.arena_mut().mk_eq_typed(tu32, vk, ln);
            let a_eq = tp.assume(eq_t);
            let _t329 = tp.beta(pred_lam, ln);
            let pk_n = tp.eq_mp_rev(_t329, p_vals[n as usize]);
            let _t330 = tp.sym(a_eq);
            let r_pl = tp.refl(pred_lam);
            let _t331 = tp.mk_comb(r_pl, _t330);
            let pk_k = tp.eq_mp(_t331, pk_n);
            let imp_eq = tp.disch(&logic, eq_t, pk_k);
            let el = pl.p_or_elim(tp, dis, imp_eq, cur_imp);
            cur_imp = tp.disch(&logic, lt_np1_t, el);
        }
        cur_imp
    };

    // c1: ∀k. k < 64 ==> C_BUDGET (k + 1) = U64Add (C_BUDGET k) step
    let c1 = {
        let _t332 = tp.arena_mut();
        let st_t = mk_u64(_t332, step);
        let pred_c1 = {
            let aa = tp.arena_mut();
            let kp1 = mk_u32_add(aa, vk, u1);
            let lhs = mk_app1(aa, const_id, kp1);
            let _t333 = mk_app1(aa, const_id, vk);
            let rhs = mk_u64_add(aa, _t333, st_t);
            let _t1177 = aa.mk_eq_typed(tu64, lhs, rhs);
            mk_lam(aa, 0, tu32, _t1177)
        };
        let mut vals = Vec::with_capacity(64);
        for m in 0..64u32 {
            let add_u32 = alu_eval_step(&mut tp, BlockAluOp::I32Add, m, 1);
            let b_ctx = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu32);
                let _t1178 = mk_app1(aa, const_id, vx);
                mk_lam(aa, 20, tu32, _t1178)
            };
            let _t334 = tp.rewrite_ctx(b_ctx, add_u32);
            let lhs_eq = tp.trans(_t334, b_eqs[(m + 1) as usize]);
            let add_u64 = {
                let m_val = u64::from(m) * step;
                if m_val <= step {
                    let ev = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U64FuelEval { a: m_val, b: step });
                    let evs = pl.p_and_split(&mut tp, ev, 3);
                    evs[2]
                } else {
                    let ev = admit_bridge_ax(&mut tp, WasmBridgeAxiomKind::U64FuelEval { a: step, b: m_val });
                    let evs = pl.p_and_split(&mut tp, ev, 3);
                    let _t335 = tp.arena_mut();
                    let mt = mk_u64(_t335, m_val);
                    let comm = pl.p_forall_elim_many(&mut tp, fl[5], &[mt, st_t]);
                    tp.trans(comm, evs[2])
                }
            };
            let add_ctx = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu64);
                let _t1179 = mk_u64_add(aa, vx, st_t);
                mk_lam(aa, 20, tu64, _t1179)
            };
            let _t336 = tp.rewrite_ctx(add_ctx, b_eqs[m as usize]);
            let rhs_eq = tp.trans(_t336, add_u64);
            let _t337 = tp.sym(rhs_eq);
            vals.push(tp.trans(lhs_eq, _t337));
        }
        let lt_imp = prove_lt_cases(&mut tp, 64, pred_c1, &vals);
        let _t338 = tp.arena_mut();
        let lt_t = mk_u32_lt(_t338, vk, u64_lim);
        let a_lt = tp.assume(lt_t);
        let _t339 = tp.beta(pred_c1, vk);
        let _t340 = tp.mp(&logic, lt_imp, a_lt);
        let body = tp.eq_mp(_t339, _t340);
        let _t1180 = pl.p_imp_intro(&mut tp, lt_t, body);
        pl.p_forall_intro(&mut tp, 0, tu32, _t1180)
    };

    // c2: ∀k. k <= 64 ==> U64Le (C_BUDGET k) (64 * step)
    let c2 = {
        let _t341 = tp.arena_mut();
        let mx_t = mk_u64(_t341, 64 * step);
        let pred_c2 = {
            let aa = tp.arena_mut();
            let bk = mk_app1(aa, const_id, vk);
            let _t1181 = mk_u64_le(aa, bk, mx_t);
            mk_lam(aa, 0, tu32, _t1181)
        };
        let mut vals = Vec::with_capacity(65);
        for m in 0..=64u32 {
            let ule = {
                let ev = admit_bridge_ax(
                    &mut tp,
                    WasmBridgeAxiomKind::U64FuelEval {
                        a: u64::from(m) * step,
                        b: 64 * step,
                    },
                );
                let evs = pl.p_and_split(&mut tp, ev, 3);
                evs[0]
            };
            let le_ctx = {
                let aa = tp.arena_mut();
                let vx = aa.mk_fvar(20, tu64);
                let _t1182 = mk_u64_le(aa, vx, mx_t);
                mk_lam(aa, 20, tu64, _t1182)
            };
            let _t342 = tp.sym(b_eqs[m as usize]);
            let _t343 = tp.rewrite_ctx(le_ctx, _t342);
            vals.push(tp.eq_mp(_t343, ule));
        }
        let lt_imp = prove_lt_cases(&mut tp, 65, pred_c2, &vals);
        let _t344 = tp.arena_mut();
        let le_t = mk_u32_le(_t344, vk, u64_lim);
        let a_le = tp.assume(le_t);
        let lt_64_65 = alu_eval_step(&mut tp, BlockAluOp::I32LtU, 64, 65);
        let _t345 = pl.p_forall_elim_many(&mut tp, rs[12], &[vk, u64_lim, u65_lim]);
        let _t346 = pl.p_and_intro(&mut tp, a_le, lt_64_65);
        let k_lt_65 = pl.p_imp_elim(&mut tp, _t345, _t346);
        let _t347 = tp.beta(pred_c2, vk);
        let _t348 = tp.mp(&logic, lt_imp, k_lt_65);
        let body = tp.eq_mp(_t347, _t348);
        let _t1183 = pl.p_imp_intro(&mut tp, le_t, body);
        pl.p_forall_intro(&mut tp, 0, tu32, _t1183)
    };

    let th = pl.p_and_many(&mut tp, &[c0, c1, c2]);
    debug_assert_eq!(th.concl, target);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

#[inline(never)]
fn admit_budget_tables(
    core: &mut Core,
    logic: LogicHashes,
    prim_or_eq: Hash,
    u32_not_lt_zero: Hash,
    u32_lt_succ_split: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash), CoreError> {
    let cf_def = admit_or_reuse_def_const(core, C_BUDGET_CF, 0, register_detvm_sem_sigs, |a| {
        mk_budget_table_rhs(a, 400)
    })?;
    let cf_unfold = admit_unfold_eq(
        core,
        C_BUDGET_CF,
        0,
        cf_def,
        |a| vec![a.ty_u32()],
        register_detvm_sem_sigs,
        |a| mk_budget_table_rhs(a, 400),
    )?;
    let cf_laws = admit_budget_laws(
        core,
        logic,
        prim_or_eq,
        u32_not_lt_zero,
        u32_lt_succ_split,
        C_BUDGET_CF,
        cf_unfold,
        400,
    )?;
    let ef_def = admit_or_reuse_def_const(core, C_BUDGET_EF, 0, register_detvm_sem_sigs, |a| {
        mk_budget_table_rhs(a, 200)
    })?;
    let ef_unfold = admit_unfold_eq(
        core,
        C_BUDGET_EF,
        0,
        ef_def,
        |a| vec![a.ty_u32()],
        register_detvm_sem_sigs,
        |a| mk_budget_table_rhs(a, 200),
    )?;
    let ef_laws = admit_budget_laws(
        core,
        logic,
        prim_or_eq,
        u32_not_lt_zero,
        u32_lt_succ_split,
        C_BUDGET_EF,
        ef_unfold,
        200,
    )?;
    Ok((cf_def, cf_unfold, cf_laws, ef_def, ef_unfold, ef_laws))
}

// ============================================================================
// Dynamic Basic-Block Partitioner Over `lift_detvm_block`
// ============================================================================

/// Discovers a complete CFG partition of every reachable PC of `func_idx` into
/// maximal valid basic blocks `(start_pc, end_pc)` liftable by `lift_detvm_block`.
pub fn discover_func_blocks(
    module: &DetModule,
    func_idx: u32,
    cfg: VmMemoryConfig,
) -> Result<BTreeMap<u32, (u32, DetVmBlockLift)>, &'static str> {
    let op_len = module
        .func_op_count(func_idx as usize)
        .ok_or("discover_func_blocks: invalid func_idx")? as u32;
    let mut blocks: BTreeMap<u32, (u32, DetVmBlockLift)> = BTreeMap::new();
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut queue: VecDeque<u32> = VecDeque::new();
    queue.push_back(0);
    visited.insert(0);

    while let Some(spc) = queue.pop_front() {
        let mut best: Option<(u32, DetVmBlockLift)> = None;
        for epc in (spc + 1..=op_len).rev() {
            if let Ok(lift) = lift_detvm_block(module, func_idx, spc, epc, cfg) {
                best = Some((epc, lift));
                break;
            }
        }
        let Some((epc, lift)) = best else {
            return Err("discover_func_blocks: no valid lifted block from reachable start_pc");
        };
        match &lift.term {
            VmBlockTerm::Jump { target_pc } => {
                if visited.insert(*target_pc) {
                    queue.push_back(*target_pc);
                }
            }
            VmBlockTerm::Branch {
                taken_pc,
                fallthrough_pc,
                ..
            } => {
                if visited.insert(*taken_pc) {
                    queue.push_back(*taken_pc);
                }
                if visited.insert(*fallthrough_pc) {
                    queue.push_back(*fallthrough_pc);
                }
            }
            VmBlockTerm::Return { .. } => {}
            VmBlockTerm::Call { post, .. } => {
                if let CallPost::LocalSet { next_pc, .. } = post {
                    if visited.insert(*next_pc) {
                        queue.push_back(*next_pc);
                    }
                }
            }
        }
        blocks.insert(spc, (epc, lift));
    }

    // Second pass: split any block `[spc..epc]` containing a discovered CFG leader `t`
    // (`spc < t < epc`, e.g., a loop header targeted by a back-edge `br 0`) so every
    // basic block has a single entry and cleanly jumps into every loop header!
    loop {
        let leaders: Vec<u32> = blocks.keys().copied().collect();
        let mut split_target: Option<(u32, u32)> = None;
        for (&spc, (epc, _)) in &blocks {
            if let Some(&t) = leaders.iter().find(|&&t| t > spc && t < *epc) {
                split_target = Some((spc, t));
                break;
            }
        }
        let Some((spc, t)) = split_target else {
            break;
        };
        let lifted_head = lift_detvm_block(module, func_idx, spc, t, cfg)
            .map_err(|_| "discover_func_blocks: split at CFG leader failed")?;
        blocks.insert(spc, (t, lifted_head));
    }

    Ok(blocks)
}

#[cfg(test)]
#[allow(dead_code)]
#[path = "../../checkers/poly34_checker.rs"]
mod test_poly34_checker;

#[cfg(test)]
mod tests {
    use super::test_poly34_checker as poly34_checker;
    use super::*;
    use crate::prov_holw::admit_prov_holw;
    use holw_core::hol::{build_detvm_block_concl, build_detvm_init_concl};
    use holw_core::wasm::{lift_detvm_init, parse_det_wasm};

    #[test]
    fn stage1_detvm_sem_admits_and_all_k1_k2_blocks_lift_and_admit() {
        let mut core = Core::in_memory();
        let prov = admit_prov_holw(&mut core).expect("admit prov_holw");
        let sem = admit_detvm_sem(&mut core, &prov).expect("admit detvm_sem");
        let _ = sem;

        let mut modules: Vec<(&str, Vec<u8>)> = vec![(
            "K_1",
            poly34_checker::emit_k1_poly34_checker_wasm().expect("emit K_1"),
        )];
        for sched in poly34_checker::K2Schedule::ALL {
            modules.push((
                sched.name(),
                poly34_checker::emit_k2_schedule_checker_wasm(sched).expect("emit K_2"),
            ));
        }

        let cfg = VmMemoryConfig::default();
        for (name, wasm_bytes) in &modules {
            let m = parse_det_wasm(wasm_bytes).expect("parse wasm");
            let mh = core.put_wasm(wasm_bytes).expect("put wasm");
            let init_lift = lift_detvm_init(&m, cfg).expect("lift init");

            let mut a = TheoryArena::new();
            register_detvm_sem_sigs(&mut a);
            let init_concl = build_detvm_init_concl(&mut a, mh, &init_lift).expect("init concl");
            let mut tp = TheoryProof::new(&mut a);
            let _ = tp.wasm_step_refl(mh, init_lift.entry_func, u32::MAX, u32::MAX, init_concl);
            core.admit(&tp.encode_holb().expect("enc init"), Relationship::Theorem)
                .unwrap_or_else(|e| panic!("{name} init refl failed: {e}"));

            let mut total_blocks = 0usize;
            for fidx in 0..m.func_count() as u32 {
                let blocks = discover_func_blocks(&m, fidx, cfg)
                    .unwrap_or_else(|e| panic!("{name} func {fidx} discover failed: {e}"));
                total_blocks += blocks.len();
                for (&spc, (epc, lift)) in &blocks {
                    let mut a2 = TheoryArena::new();
                    register_detvm_sem_sigs(&mut a2);
                    let concl = build_detvm_block_concl(&mut a2, mh, lift)
                        .unwrap_or_else(|e| panic!("{name} f{fidx}[{spc}..{epc}] concl: {e:?}"));
                    let mut tp2 = TheoryProof::new(&mut a2);
                    let _ = tp2.wasm_step_refl(mh, fidx, spc, *epc, concl);
                    core.admit(&tp2.encode_holb().expect("enc blk"), Relationship::Theorem)
                        .unwrap_or_else(|e| {
                            panic!("{name} f{fidx}[{spc}..{epc}] WasmStepRefl failed: {e}")
                        });
                }
            }
            println!(
                "DETVM_STAGE1 {name}: funcs={}, total_lifted_blocks={total_blocks}, bytes={}",
                m.func_count(),
                wasm_bytes.len()
            );
        }
    }
}
