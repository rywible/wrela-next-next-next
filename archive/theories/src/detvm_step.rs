//! Reusable HOL-W symbolic DetVm basic-block stepping engine over
//! `ProofOp::WasmStepRefl` and `DetVmSemHashes`.
//!
//! Used by both `detvm_k1.rs` (unconditional `CheckerSound(K_1)`) and
//! `detvm_k2.rs` (unconditional `CheckerSimulates(K_2, K_1)` across all 5
//! parametric `K2Schedule` checker schedules).

use std::collections::BTreeMap;

use holw_core::hol::{
    TermId, TermKind, CONST_PACK_WCHK_INPUT, CONST_VM_DONE, CONST_VM_GLOBAL, CONST_VM_MEM32,
    CONST_VM_MEM8, CONST_VM_RET_OK, CONST_VM_RET_VAL, CONST_VM_RUN, CONST_WASM_IS_OK,
    CONST_WASM_STEP,
};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{
    lift_detvm_init, CallPost, DetModule, DetVmBlockLift, VmBlockTerm, VmExprNode, VmMemoryConfig,
};
use holw_core::wasm_axioms::{BlockAluOp, WasmBridgeAxiomKind};

use crate::detvm_sem::{
    admit_bridge_ax, discover_func_blocks, mk_app1, mk_c_app2, mk_mem_preserved_below_app, mk_u32,
    mk_u32_lt, mk_u64, mk_u64_add, mk_u64_le, mk_u64_sub, mk_vm_fuel, mk_vm_init, mk_vm_mem32,
    mk_vm_mem8, mk_vm_ret_ok, mk_vm_ret_val, mk_vm_run, DetVmSemHashes, PrimLogic,
};
use crate::logic::{mk_app2, mk_lam, Step, TheoryProof};
use crate::prov_holw::{mk_bytes_len, mk_u32_add, mk_u32_le, mk_u32_op};

/// Information about the single `i32.store` executed by a lifted block.
#[derive(Clone, Copy)]
pub struct StoreInfo {
    pub prev_state: TermId,
    /// `⊢ raw_ea = simp_ea`
    pub ea_eq: Step,
    /// `⊢ VM_MEM32 s_new simp_ea = simp_val`
    pub val_eq: Step,
    /// `⊢ ∀a. (a <u raw_ea \/ raw_ea + 4 <=u a) ==> VM_MEM8 s_new a = VM_MEM8 prev a`
    pub frame8: Step,
    /// `⊢ ∀a. ((a <u raw_ea /\ 4 <=u (raw_ea - a)) \/ raw_ea + 4 <=u a) ==> VM_MEM32 s_new a = VM_MEM32 prev a`
    pub frame32: Step,
}

/// Symbolic state handle during CPS basic-block verification of a `DetWasm` function.
#[derive(Clone)]
pub struct SymState {
    pub s_var: TermId,
    pub func_idx: u32,
    pub pc: u32,
    /// `⊢ VM_RUN h s_root = VM_RUN h s_var`
    pub run_eq: Step,
    /// `⊢ VM_RET_OK (VM_RUN h s_var)`
    pub ret_ok: Step,
    /// Optional `⊢ VM_RET_VAL (VM_RUN h s_var) = U32Lit(1)` (present whenever proving `ret == 1` paths).
    pub ret_val_eq1: Option<Step>,
    pub not_done: Step,
    pub func_eq: Step,
    pub pc_eq: Step,
    pub mem_len_eq: Step,
    /// Optional `⊢ VM_FUEL_LT s_var s_root` (strict fuel decrease from root state for `VmFuelInd`).
    pub fuel_lt: Option<Step>,
    /// `⊢ VM_LOCAL s_var i = simp_i`
    pub locals: Vec<Step>,
    /// `⊢ VM_GLOBAL s_var g = simp_g`
    pub globals: Vec<Step>,
    /// State whose `MEM8`/`MEM32` agree identically with `s_var` via `mem8_eq`/`mem32_eq`.
    pub mem_state: TermId,
    /// `⊢ ∀a. VM_MEM8 s_var a = VM_MEM8 mem_state a` (None iff `mem_state == s_var`).
    pub mem8_eq: Option<Step>,
    /// `⊢ ∀a. VM_MEM32 s_var a = VM_MEM32 mem_state a` (None iff `mem_state == s_var`).
    pub mem32_eq: Option<Step>,
    /// Populated when the block that produced `s_var` performed an `i32.store`.
    pub last_store: Option<StoreInfo>,
    /// Simplified memory-bounds guards `simp_base <=u g.limit` from the block that produced `s_var`.
    pub last_guards: Vec<Step>,
}

/// Return information from a `VmBlockTerm::Return` block.
#[derive(Clone)]
pub struct ReturnInfo {
    /// `⊢ VM_RET_VAL (VM_RUN h st.s_var) = simp_val`
    pub val_eq: Step,
    /// `⊢ VM_GLOBAL (VM_RUN h st.s_var) g = simp_g`
    pub globals: Vec<Step>,
    pub mem8_eq: Option<Step>,
    pub mem32_eq: Option<Step>,
    pub last_store: Option<StoreInfo>,
    pub fuel_lt_step: Step,
}

/// Call handoff bundle yielded to the callee-spec callback in `step_call_cps`.
#[derive(Clone)]
pub struct CallHandoff {
    pub callee_idx: u32,
    pub s_cal: TermId,
    pub r_cal: TermId,
    pub fuel_lt_root: Step,
    pub not_done_cal: Step,
    pub func_eq_cal: Step,
    pub pc_eq_cal: Step,
    pub mem_len_eq_cal: Step,
    pub ret_ok_cal: Step,
    pub locals_cal: Vec<Step>,
    pub globals_cal: Vec<Step>,
    pub mem_state_cal: TermId,
    pub mem8_eq_cal: Step,
    pub mem32_eq_cal: Step,
    pub after_call: Step,
    pub post: CallPost,
    pub caller_locals_before: Vec<Step>,
    pub caller_s_var: TermId,
    pub caller_func_idx: u32,
    pub caller_run_eq: Step,
    pub caller_ret_ok: Step,
    pub caller_ret_val_eq1: Option<Step>,
}

/// Context carrying cached `DetVm` axioms, `WasmStepRefl` block theorems, and fresh-FVar allocation.
pub struct SymCtx {
    pub pl: PrimLogic,
    pub sem: DetVmSemHashes,
    pub rs: Vec<Step>,
    pub lc: Vec<Step>,
    pub rb: Vec<Step>,
    pub fl: Vec<Step>,
    pub fuel_trans: Step,
    pub module_hash: Hash,
    pub h_lit: TermId,
    pub num_globals: usize,
    pub blocks: BTreeMap<(u32, u32), (u32, DetVmBlockLift)>,
    pub refl_cache: BTreeMap<(u32, u32), Step>,
    pub next_fv: u32,
    pub mem_pres_unfold: Step,
    pub mem_pres_refl: Step,
    pub mem_pres_trans: Step,
    pub mem_pres_mono: Step,
    pub mem_pres_of_store: Step,
}

impl SymCtx {
    pub fn new(
        tp: &mut TheoryProof<'_>,
        sem: DetVmSemHashes,
        module: &DetModule,
        module_hash: Hash,
        num_globals: usize,
    ) -> Result<Self, &'static str> {
        let cfg = VmMemoryConfig::default();
        let mut blocks = BTreeMap::new();
        for fidx in 0..module.func_count() as u32 {
            let fblocks = discover_func_blocks(module, fidx, cfg)?;
            for (spc, pair) in fblocks {
                blocks.insert((fidx, spc), pair);
            }
        }
        let pl = PrimLogic::load(tp, sem.prov.logic, sem.prim_or_eq);
        let ra = admit_bridge_ax(tp, WasmBridgeAxiomKind::U32RingArith);
        let rs = pl.p_and_split(tp, ra, 35);
        let lc_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::U32LogicCmp);
        let lc = pl.p_and_split(tp, lc_ax, 23);
        let rb_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::VmRunBasics);
        let rb = pl.p_and_split(tp, rb_ax, 3);
        let fl_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::U64FuelLaws);
        let fl = pl.p_and_split(tp, fl_ax, 11);
        let fuel_trans = admit_bridge_ax(tp, WasmBridgeAxiomKind::VmFuelTrans);
        let h_lit = tp.arena_mut().intern_term(TermKind::HashLit(module_hash));

        // Load C_MEM_PRESERVED_BELOW helper theorems
        let (unf_c, refl_c, trans_c, mono_c, store_c) = {
            let a = tp.arena_mut();
            let (ts, tu32, b) = (a.ty_vm_state(), a.ty_u32(), a.ty_bool());
            let (s0, s1, s2, l1, l2, va) = (
                a.mk_fvar(0, ts),
                a.mk_fvar(1, ts),
                a.mk_fvar(2, ts),
                a.mk_fvar(2, tu32),
                a.mk_fvar(3, tu32),
                a.mk_fvar(10, tu32),
            );
            let u4 = mk_u32(a, 4);
            let q2 = mk_u32(a, 0x3FFF_FFFF);
            let unf_c = {
                let lhs = mk_mem_preserved_below_app(a, s0, s1, l1);
                let g8 = mk_u32_lt(a, va, l1);
                let m8_1 = mk_vm_mem8(a, s0, va);
                let m8_0 = mk_vm_mem8(a, s1, va);
                let eq8 = a.mk_eq_typed(tu32, m8_1, m8_0);
                let imp8 = holw_sdk::mk_c_imp(a, g8, eq8);
                let fa8 = crate::logic::mk_c_forall(a, 10, tu32, imp8);
                let a4 = mk_u32_add(a, va, u4);
                let le32 = mk_u32_le(a, a4, l1);
                let g32 = holw_sdk::mk_c_and(a, g8, le32);
                let m32_1 = mk_vm_mem32(a, s0, va);
                let m32_0 = mk_vm_mem32(a, s1, va);
                let eq32 = a.mk_eq_typed(tu32, m32_1, m32_0);
                let imp32 = holw_sdk::mk_c_imp(a, g32, eq32);
                let fa32 = crate::logic::mk_c_forall(a, 10, tu32, imp32);
                let rhs = holw_sdk::mk_c_and(a, fa8, fa32);
                a.mk_eq_typed(b, lhs, rhs)
            };
            let refl_c = {
                let vlim = a.mk_fvar(1, tu32);
                let p = mk_mem_preserved_below_app(a, s0, s0, vlim);
                crate::logic::mk_forall_many(a, &[(0, ts), (1, tu32)], p)
            };
            let trans_c = {
                let p21 = mk_mem_preserved_below_app(a, s0, s1, l2);
                let p10 = mk_mem_preserved_below_app(a, s1, s2, l2);
                let p20 = mk_mem_preserved_below_app(a, s0, s2, l2);
                let hyp = holw_sdk::mk_c_and(a, p21, p10);
                let imp = holw_sdk::mk_c_imp(a, hyp, p20);
                crate::logic::mk_forall_many(a, &[(0, ts), (1, ts), (2, ts), (3, tu32)], imp)
            };
            let mono_c = {
                let le12 = mk_u32_le(a, l1, l2);
                let p2 = mk_mem_preserved_below_app(a, s0, s1, l2);
                let p1 = mk_mem_preserved_below_app(a, s0, s1, l1);
                let hyp = holw_sdk::mk_c_and(a, le12, p2);
                let imp = holw_sdk::mk_c_imp(a, hyp, p1);
                crate::logic::mk_forall_many(a, &[(0, ts), (1, ts), (2, tu32), (3, tu32)], imp)
            };
            let store_c = {
                let vea = l1;
                let ea4 = mk_u32_add(a, vea, u4);
                let lt_ea = mk_u32_lt(a, va, vea);
                let ge_ea4 = mk_u32_le(a, ea4, va);
                let diff = mk_u32_op(a, BlockAluOp::I32Sub, vea, va);
                let gap4 = mk_u32_le(a, u4, diff);
                let m8_1 = mk_vm_mem8(a, s0, va);
                let m8_0 = mk_vm_mem8(a, s1, va);
                let eq8 = a.mk_eq_typed(tu32, m8_1, m8_0);
                let m32_1 = mk_vm_mem32(a, s0, va);
                let m32_0 = mk_vm_mem32(a, s1, va);
                let eq32 = a.mk_eq_typed(tu32, m32_1, m32_0);
                let h_f8 = {
                    let dis = a.mk_or(lt_ea, ge_ea4);
                    let imp = a.mk_imp(dis, eq8);
                    a.mk_forall(10, tu32, imp)
                };
                let h_f32 = {
                    let conj = a.mk_and(lt_ea, gap4);
                    let dis = a.mk_or(conj, ge_ea4);
                    let imp = a.mk_imp(dis, eq32);
                    a.mk_forall(10, tu32, imp)
                };
                let h_ea_q2 = mk_u32_le(a, vea, q2);
                let hyp = crate::detvm_sem::mk_p_and_many(a, &[h_ea_q2, h_f8, h_f32]);
                let goal = mk_mem_preserved_below_app(a, s0, s1, vea);
                let imp = a.mk_imp(hyp, goal);
                let f2 = a.mk_forall(2, tu32, imp);
                let f1 = a.mk_forall(1, ts, f2);
                a.mk_forall(0, ts, f1)
            };
            (unf_c, refl_c, trans_c, mono_c, store_c)
        };
        let mem_pres_unfold = tp.ref_thm_concl(sem.mem_preserved_below_unfold, unf_c);
        let mem_pres_refl = tp.ref_thm_concl(sem.mem_preserved_refl, refl_c);
        let mem_pres_trans = tp.ref_thm_concl(sem.mem_preserved_trans, trans_c);
        let mem_pres_mono = tp.ref_thm_concl(sem.mem_preserved_mono, mono_c);
        let mem_pres_of_store = tp.ref_thm_concl(sem.mem_preserved_of_store, store_c);

        Ok(Self {
            pl,
            sem,
            rs,
            lc,
            rb,
            fl,
            fuel_trans,
            module_hash,
            h_lit,
            num_globals,
            blocks,
            refl_cache: BTreeMap::new(),
            next_fv: 200,
            mem_pres_unfold,
            mem_pres_refl,
            mem_pres_trans,
            mem_pres_mono,
            mem_pres_of_store,
        })
    }

    pub fn fresh_fv(&mut self) -> u32 {
        let id = self.next_fv;
        self.next_fv += 1;
        id
    }

    pub fn lift_of(&self, func_idx: u32, start_pc: u32) -> (u32, DetVmBlockLift) {
        self.blocks
            .get(&(func_idx, start_pc))
            .cloned()
            .unwrap_or_else(|| panic!("missing lifted block f{func_idx}@{start_pc}"))
    }

    pub fn refl_block(&mut self, tp: &mut TheoryProof<'_>, func_idx: u32, start_pc: u32) -> (Step, DetVmBlockLift) {
        let (epc, lift) = self.lift_of(func_idx, start_pc);
        if let Some(&step) = self.refl_cache.get(&(func_idx, start_pc)) {
            return (step, lift);
        }
        let concl = holw_sdk::build_detvm_block_concl_sdk(tp.arena_mut(), self.module_hash, &lift)
            .expect("build_detvm_block_concl");
        let step = tp.wasm_step_refl(self.module_hash, func_idx, start_pc, epc, concl);
        self.refl_cache.insert((func_idx, start_pc), step);
        (step, lift)
    }

    // ---- U32 & Memory Arithmetic Helpers ----

    pub fn alu_eval(&self, tp: &mut TheoryProof<'_>, op: BlockAluOp, a: u32, b: u32) -> Step {
        admit_bridge_ax(
            tp,
            WasmBridgeAxiomKind::U32AluEval {
                op_byte: op.opcode_byte(),
                a,
                b,
            },
        )
    }

    pub fn lit_neq(&self, tp: &mut TheoryProof<'_>, a: u32, b: u32) -> Step {
        admit_bridge_ax(tp, WasmBridgeAxiomKind::U32LitNeq { a, b })
    }

    pub fn le_trans(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId, xy: Step, yz: Step) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.rs[10], &[x, y, z]);
        let both = self.pl.p_and_intro(tp, xy, yz);
        self.pl.p_imp_elim(tp, inst, both)
    }

    pub fn lt_le_trans(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId, xy: Step, yz: Step) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.rs[11], &[x, y, z]);
        let both = self.pl.p_and_intro(tp, xy, yz);
        self.pl.p_imp_elim(tp, inst, both)
    }

    pub fn le_lt_trans(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId, xy: Step, yz: Step) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.rs[12], &[x, y, z]);
        let both = self.pl.p_and_intro(tp, xy, yz);
        self.pl.p_imp_elim(tp, inst, both)
    }

    pub fn lt_imp_le(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId, xy: Step) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.rs[13], &[x, y]);
        self.pl.p_imp_elim(tp, inst, xy)
    }

    pub fn le_refl(&self, tp: &mut TheoryProof<'_>, x: TermId) -> Step {
        self.pl.p_forall_elim(tp, self.rs[34], x)
    }

    pub fn add_comm(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId) -> Step {
        self.pl.p_forall_elim_many(tp, self.rs[0], &[x, y])
    }

    pub fn add_assoc(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId) -> Step {
        self.pl.p_forall_elim_many(tp, self.rs[1], &[x, y, z])
    }

    pub fn add_zero(&self, tp: &mut TheoryProof<'_>, x: TermId) -> Step {
        self.pl.p_forall_elim(tp, self.rs[2], x)
    }

    pub fn add_sub_cancel(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId) -> Step {
        self.pl.p_forall_elim_many(tp, self.rs[3], &[x, y])
    }

    pub fn sub_add_cancel(&self, tp: &mut TheoryProof<'_>, x: TermId, y: TermId) -> Step {
        self.pl.p_forall_elim_many(tp, self.rs[4], &[x, y])
    }

    pub fn sub_add_comm(&self, tp: &mut TheoryProof<'_>, a: TermId, b: TermId, c: TermId) -> Step {
        // (a - c) + b = (a + b) - c (rs[29])
        self.pl.p_forall_elim_many(tp, self.rs[29], &[a, b, c])
    }

    pub fn le_add_right(&self, tp: &mut TheoryProof<'_>, a: TermId, b: TermId, a_q2: Step, b_q2: Step) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.rs[21], &[a, b]);
        let both = self.pl.p_and_intro(tp, a_q2, b_q2);
        self.pl.p_imp_elim(tp, inst, both)
    }

    pub fn le_add_mono(
        &self,
        tp: &mut TheoryProof<'_>,
        a: TermId,
        b: TermId,
        c: TermId,
        ab: Step,
        b_q2: Step,
        c_q2: Step,
    ) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.rs[17], &[a, b, c]);
        let h = self.pl.p_and_many(tp, &[ab, b_q2, c_q2]);
        self.pl.p_imp_elim(tp, inst, h)
    }

    pub fn le_sub_mono(
        &self,
        tp: &mut TheoryProof<'_>,
        a: TermId,
        b: TermId,
        c: TermId,
        ab: Step,
        ca: Step,
    ) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.rs[19], &[a, b, c]);
        let h = self.pl.p_and_intro(tp, ab, ca);
        self.pl.p_imp_elim(tp, inst, h)
    }

    /// Rewrites `MEM_PRESERVED_BELOW` reflexively, transitively, or from a store/no-store step.
    pub fn mem_pres_refl_at(&self, tp: &mut TheoryProof<'_>, s: TermId, lim: TermId) -> Step {
        tp.forall_elim_many(&self.pl.logic, self.mem_pres_refl, &[s, lim])
    }

    pub fn mem_pres_trans_at(
        &self,
        tp: &mut TheoryProof<'_>,
        s2: TermId,
        s1: TermId,
        s0: TermId,
        lim: TermId,
        p21: Step,
        p10: Step,
    ) -> Step {
        let inst = tp.forall_elim_many(&self.pl.logic, self.mem_pres_trans, &[s2, s1, s0, lim]);
        let both = tp.conj(&self.pl.logic, p21, p10);
        tp.mp(&self.pl.logic, inst, both)
    }

    pub fn mem_pres_mono_at(
        &self,
        tp: &mut TheoryProof<'_>,
        s1: TermId,
        s0: TermId,
        l1: TermId,
        l2: TermId,
        le12: Step,
        p2: Step,
    ) -> Step {
        let inst = tp.forall_elim_many(&self.pl.logic, self.mem_pres_mono, &[s1, s0, l1, l2]);
        let both = tp.conj(&self.pl.logic, le12, p2);
        tp.mp(&self.pl.logic, inst, both)
    }

    pub fn mem_pres_from_state(
        &self,
        tp: &mut TheoryProof<'_>,
        st: &SymState,
        lim: TermId,
    ) -> Step {
        match (st.mem8_eq, st.mem32_eq) {
            (Some(m8), Some(m32)) => self.mem_pres_of_mem_eqs(tp, st.s_var, st.mem_state, lim, m8, m32),
            _ => self.mem_pres_refl_at(tp, st.s_var, lim),
        }
    }

    pub fn mem_pres_of_mem_eqs(
        &self,
        tp: &mut TheoryProof<'_>,
        s1: TermId,
        s0: TermId,
        lim: TermId,
        m8_eq: Step,
        m32_eq: Step,
    ) -> Step {
        let (ts, tu32) = (tp.arena().ty_vm_state(), tp.arena().ty_u32());
        let (va, g8, g32) = {
            let a = tp.arena_mut();
            let va = a.mk_fvar(10, tu32);
            let u4 = mk_u32(a, 4);
            let g8 = mk_u32_lt(a, va, lim);
            let a4 = mk_u32_add(a, va, u4);
            let le32 = mk_u32_le(a, a4, lim);
            let g32 = holw_sdk::mk_c_and(a, g8, le32);
            (va, g8, g32)
        };
        let e8 = self.pl.p_forall_elim(tp, m8_eq, va);
        let i8 = tp.disch(&self.pl.logic, g8, e8);
        let d8 = tp.forall_intro(&self.pl.logic, 10, tu32, i8);
        let e32 = self.pl.p_forall_elim(tp, m32_eq, va);
        let i32 = tp.disch(&self.pl.logic, g32, e32);
        let d32 = tp.forall_intro(&self.pl.logic, 10, tu32, i32);
        let both = tp.conj(&self.pl.logic, d8, d32);
        let u = tp.inst_term(self.mem_pres_unfold, vec![(0, ts, s1), (1, ts, s0), (2, tu32, lim)]);
        tp.eq_mp_rev(u, both)
    }

    pub fn mem_pres_of_store_info(
        &self,
        tp: &mut TheoryProof<'_>,
        s_new: TermId,
        si: StoreInfo,
        simp_ea_le_q2: Step,
    ) -> Step {
        let tu32 = tp.arena().ty_u32();
        let (_, raw_ea, simp_ea) = tp.arena().dest_eq(si.ea_eq.concl).expect("ea_eq");
        let q2 = mk_u32(tp.arena_mut(), 0x3FFF_FFFF);
        let raw_ea_le_q2 = {
            let ea_s = tp.sym(si.ea_eq);
            let ctx = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(30, tu32);
                let le = mk_u32_le(a, x, q2);
                mk_lam(a, 30, tu32, le)
            };
            let rw = tp.rewrite_ctx(ctx, ea_s);
            tp.eq_mp(rw, simp_ea_le_q2)
        };
        let inst = self.pl.p_forall_elim_many(tp, self.mem_pres_of_store, &[s_new, si.prev_state, raw_ea]);
        let hyp = self.pl.p_and_many(tp, &[raw_ea_le_q2, si.frame8, si.frame32]);
        let pres_raw = self.pl.p_imp_elim(tp, inst, hyp);
        let ctx = {
            let a = tp.arena_mut();
            let x = a.mk_fvar(30, tu32);
            let p = mk_mem_preserved_below_app(a, s_new, si.prev_state, x);
            mk_lam(a, 30, tu32, p)
        };
        let rw = tp.rewrite_ctx(ctx, si.ea_eq);
        let _ = simp_ea;
        tp.eq_mp(rw, pres_raw)
    }

    /// Extracts `∀a. a < lim ==> MEM8 s1 a = MEM8 s0 a` and `∀a. a < lim /\ a+4 <= lim ==> MEM32 s1 a = MEM32 s0 a`.
    pub fn dest_mem_pres(
        &self,
        tp: &mut TheoryProof<'_>,
        s1: TermId,
        s0: TermId,
        lim: TermId,
        pres: Step,
    ) -> (Step, Step) {
        let (ts, tu32) = (tp.arena().ty_vm_state(), tp.arena().ty_u32());
        let u = tp.inst_term(self.mem_pres_unfold, vec![(0, ts, s1), (1, ts, s0), (2, tu32, lim)]);
        let body = tp.eq_mp(u, pres);
        (tp.conj_l(&self.pl.logic, body), tp.conj_r(&self.pl.logic, body))
    }

    // ---- Comparison & Bitwise-OR Decoding ----

    /// Destructs `WASM_STEP(U32Lit(op), lhs, rhs)` if `t` has that shape.
    pub fn dest_wasm_step(tp: &TheoryProof<'_>, t: TermId) -> Option<(u8, TermId, TermId)> {
        let a = tp.arena();
        let TermKind::App(f2, rhs) = *a.terms.get(t).ok()? else { return None };
        let TermKind::App(f1, lhs) = *a.terms.get(f2).ok()? else { return None };
        let TermKind::App(sc, op_t) = *a.terms.get(f1).ok()? else { return None };
        if !matches!(*a.terms.get(sc).ok()?, TermKind::Const(c, _) if c == CONST_WASM_STEP) {
            return None;
        }
        let TermKind::U32Lit(op_v) = *a.terms.get(op_t).ok()? else { return None };
        Some((op_v as u8, lhs, rhs))
    }

    /// Recursively splits `(a | b) = 0` into a list of leaf `leaf_i = 0` theorems.
    pub fn split_or_zero(&self, tp: &mut TheoryProof<'_>, eq0: Step) -> Vec<Step> {
        let (_, lhs, _) = tp.arena().dest_eq(eq0.concl).expect("split_or_zero eq");
        if let Some((op, l, r)) = Self::dest_wasm_step(tp, lhs) {
            if op == BlockAluOp::I32Or.opcode_byte() {
                let inst = self.pl.p_forall_elim_many(tp, self.lc[0], &[l, r]);
                let both = self.pl.p_imp_elim(tp, inst, eq0);
                let hl = self.pl.p_and_l(tp, both);
                let hr = self.pl.p_and_r(tp, both);
                let mut out = self.split_or_zero(tp, hl);
                out.extend(self.split_or_zero(tp, hr));
                return out;
            }
        }
        vec![eq0]
    }

    /// Decodes a comparison equal to `0` (`WASM_STEP(op, a, b) = 0`) into its exact semantic fact.
    pub fn cmp_eq0_to_fact(&self, tp: &mut TheoryProof<'_>, eq0: Step) -> Step {
        let (_, lhs, _) = tp.arena().dest_eq(eq0.concl).expect("cmp_eq0 eq");
        let (op, a_t, b_t) = Self::dest_wasm_step(tp, lhs).expect("cmp_eq0 wasm_step");
        let bop = BlockAluOp::from_opcode_byte(op).expect("cmp_eq0 bop");
        match bop {
            BlockAluOp::I32Ne => {
                // lc[5]: (a != b) = 0 ==> a = b
                let inst = self.pl.p_forall_elim_many(tp, self.lc[5], &[a_t, b_t]);
                self.pl.p_imp_elim(tp, inst, eq0)
            }
            BlockAluOp::I32Eq => {
                // lc[3]: (a == b) = 0 ==> ~(a = b)
                let inst = self.pl.p_forall_elim_many(tp, self.lc[3], &[a_t, b_t]);
                self.pl.p_imp_elim(tp, inst, eq0)
            }
            BlockAluOp::I32LtU => {
                // lc[16]: (a <u b) = 0 ==> (b <=u a) = 1
                let inst = self.pl.p_forall_elim_many(tp, self.lc[16], &[a_t, b_t]);
                self.pl.p_imp_elim(tp, inst, eq0)
            }
            BlockAluOp::I32GtU => {
                // lc[18]: (a >u b) = (b <u a) -> (b <u a) = 0 -> (a <=u b) = 1
                let eq_swap = self.pl.p_forall_elim_many(tp, self.lc[18], &[a_t, b_t]);
                let eq_swap_s = tp.sym(eq_swap);
                let lt0 = tp.trans(eq_swap_s, eq0);
                let inst = self.pl.p_forall_elim_many(tp, self.lc[16], &[b_t, a_t]);
                self.pl.p_imp_elim(tp, inst, lt0)
            }
            BlockAluOp::I32GeU => {
                // lc[19]: (a >=u b) = (b <=u a) -> (b <=u a) = 0 -> ~(b <=u a = 1) -> (a <u b) = 1
                let eq_swap = self.pl.p_forall_elim_many(tp, self.lc[19], &[a_t, b_t]);
                let eq_swap_s = tp.sym(eq_swap);
                let le0 = tp.trans(eq_swap_s, eq0); // (b <=u a) = 0
                let lt_ab_1 = mk_u32_lt(tp.arena_mut(), a_t, b_t);
                let dis = self.pl.p_forall_elim_many(tp, self.lc[11], &[a_t, b_t]); // (a<b)=0 \/ (a<b)=1
                let lt0_t = {
                    let aa = tp.arena_mut();
                    let lt_op = mk_u32_op(aa, BlockAluOp::I32LtU, a_t, b_t);
                    let z = mk_u32(aa, 0);
                    aa.mk_eq_typed(aa.ty_u32(), lt_op, z)
                };
                let a_lt0 = tp.assume(lt0_t);
                let inst16 = self.pl.p_forall_elim_many(tp, self.lc[16], &[a_t, b_t]);
                let le1 = self.pl.p_imp_elim(tp, inst16, a_lt0); // (b <=u a) = 1
                let le0_s = tp.sym(le0);
                let z_eq_1 = tp.trans(le0_s, le1);
                let neq01 = self.lit_neq(tp, 0, 1);
                let br0 = self.pl.p_exfalso(tp, neq01, z_eq_1, lt_ab_1);
                let imp0 = tp.disch(&self.pl.logic, lt0_t, br0);
                let a_lt1 = tp.assume(lt_ab_1);
                let imp1 = tp.disch(&self.pl.logic, lt_ab_1, a_lt1);
                self.pl.p_or_elim(tp, dis, imp0, imp1)
            }
            BlockAluOp::I32LtS => {
                // lc[21]: (a <s 0) = 0 ==> (a <=u 0x7FFF_FFFF) = 1
                let inst = self.pl.p_forall_elim(tp, self.lc[21], a_t);
                let d1 = self.pl.p_and_l(tp, inst);
                self.pl.p_imp_elim(tp, d1, eq0)
            }
            _ => panic!("cmp_eq0_to_fact: unsupported op {bop:?}"),
        }
    }

    /// Decodes a non-zero comparison `~(WASM_STEP(op, a, b) = 0)` into `= 1` or its semantic fact.
    pub fn cmp_ne0_to_is1(&self, tp: &mut TheoryProof<'_>, ne0: Step) -> Step {
        let eq0_t = PrimLogic::dest_p_not(tp.arena(), ne0.concl);
        let (_, lhs, _) = tp.arena().dest_eq(eq0_t).expect("cmp_ne0 eq");
        let (op, a_t, b_t) = Self::dest_wasm_step(tp, lhs).expect("cmp_ne0 wasm_step");
        let bop = BlockAluOp::from_opcode_byte(op).expect("cmp_ne0 bop");
        let bool_idx = match bop {
            BlockAluOp::I32Eq => 9,
            BlockAluOp::I32Ne => 10,
            BlockAluOp::I32LtU => 11,
            BlockAluOp::I32LeU => 12,
            BlockAluOp::I32GtU => 13,
            BlockAluOp::I32GeU => 14,
            BlockAluOp::I32LtS => 15,
            _ => panic!("cmp_ne0_to_is1: unsupported op {bop:?}"),
        };
        let dis = self.pl.p_forall_elim_many(tp, self.lc[bool_idx], &[a_t, b_t]);
        let (_, is1_t) = PrimLogic::dest_p_or(tp.arena(), dis.concl);
        let a_0 = tp.assume(eq0_t);
        let br0 = self.pl.p_exfalso(tp, ne0, a_0, is1_t);
        let imp0 = tp.disch(&self.pl.logic, eq0_t, br0);
        let a_1 = tp.assume(is1_t);
        let imp1 = tp.disch(&self.pl.logic, is1_t, a_1);
        self.pl.p_or_elim(tp, dis, imp0, imp1)
    }

    pub fn cmp_ne0_to_fact(&self, tp: &mut TheoryProof<'_>, ne0: Step) -> Step {
        let is1 = self.cmp_ne0_to_is1(tp, ne0);
        let (_, lhs, _) = tp.arena().dest_eq(is1.concl).expect("cmp_ne0_fact eq");
        let (op, a_t, b_t) = Self::dest_wasm_step(tp, lhs).expect("cmp_ne0_fact wasm_step");
        let bop = BlockAluOp::from_opcode_byte(op).expect("cmp_ne0_fact bop");
        match bop {
            BlockAluOp::I32Eq => {
                // lc[1]: (a == b) = 1 ==> a = b
                let inst = self.pl.p_forall_elim_many(tp, self.lc[1], &[a_t, b_t]);
                self.pl.p_imp_elim(tp, inst, is1)
            }
            BlockAluOp::I32Ne => {
                // lc[7]: (a != b) = 1 ==> ~(a = b)
                let inst = self.pl.p_forall_elim_many(tp, self.lc[7], &[a_t, b_t]);
                self.pl.p_imp_elim(tp, inst, is1)
            }
            BlockAluOp::I32GeU => {
                // lc[19]: (a >=u b) = (b <=u a)
                let eq_swap = self.pl.p_forall_elim_many(tp, self.lc[19], &[a_t, b_t]);
                let eq_swap_s = tp.sym(eq_swap);
                tp.trans(eq_swap_s, is1)
            }
            BlockAluOp::I32GtU => {
                // lc[18]: (a >u b) = (b <u a)
                let eq_swap = self.pl.p_forall_elim_many(tp, self.lc[18], &[a_t, b_t]);
                let eq_swap_s = tp.sym(eq_swap);
                tp.trans(eq_swap_s, is1)
            }
            _ => is1,
        }
    }

    // ---- Node Evaluation / Simplification ----

    /// Evaluates every `VmExprNode` in `lift.nodes` against `st`, producing
    /// `node_eqs[nid] : ⊢ raw_term(st.s_var) = simplified_term`.
    pub fn eval_lift_nodes(
        &self,
        tp: &mut TheoryProof<'_>,
        lift: &DetVmBlockLift,
        st: &SymState,
    ) -> Vec<Step> {
        self.eval_lift_nodes_raw(
            tp,
            lift,
            st.s_var,
            &st.locals,
            &st.globals,
            st.mem8_eq,
            st.mem32_eq,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn eval_lift_nodes_raw(
        &self,
        tp: &mut TheoryProof<'_>,
        lift: &DetVmBlockLift,
        s_var: TermId,
        locals: &[Step],
        globals: &[Step],
        mem8_eq: Option<Step>,
        mem32_eq: Option<Step>,
    ) -> Vec<Step> {
        let mut out: Vec<Step> = Vec::with_capacity(lift.nodes.len());
        let tu32 = tp.arena().ty_u32();
        for &node in &lift.nodes {
            let eq = match node {
                VmExprNode::Const(v) => {
                    let t = mk_u32(tp.arena_mut(), v);
                    tp.refl(t)
                }
                VmExprNode::Local(i) => locals[i as usize],
                VmExprNode::Global(g) => globals[g as usize],
                VmExprNode::Mem8 { base, offset } => {
                    let b_eq = out[base];
                    let ea_eq = self.simplify_ea(tp, b_eq, offset);
                    let m8_s = {
                        let a = tp.arena_mut();
                        let c = a.mk_const0(CONST_VM_MEM8);
                        a.mk_app(c, s_var)
                    };
                    let app_eq = tp.app_eq(m8_s, ea_eq);
                    if let Some(m8_all) = mem8_eq {
                        let (_, _, simp_ea) = tp.arena().dest_eq(ea_eq.concl).expect("ea");
                        let m_eq = self.pl.p_forall_elim(tp, m8_all, simp_ea);
                        tp.trans(app_eq, m_eq)
                    } else {
                        app_eq
                    }
                }
                VmExprNode::Mem32 { base, offset } => {
                    let b_eq = out[base];
                    let ea_eq = self.simplify_ea(tp, b_eq, offset);
                    let m32_s = {
                        let a = tp.arena_mut();
                        let c = a.mk_const0(CONST_VM_MEM32);
                        a.mk_app(c, s_var)
                    };
                    let app_eq = tp.app_eq(m32_s, ea_eq);
                    if let Some(m32_all) = mem32_eq {
                        let (_, _, simp_ea) = tp.arena().dest_eq(ea_eq.concl).expect("ea");
                        let m_eq = self.pl.p_forall_elim(tp, m32_all, simp_ea);
                        tp.trans(app_eq, m_eq)
                    } else {
                        app_eq
                    }
                }
                VmExprNode::Alu { op, lhs, rhs } => {
                    let op = BlockAluOp::from_opcode_byte(op.opcode_byte())
                        .expect("BlockAluOp parity");
                    let l_eq = out[lhs];
                    let r_eq = out[rhs];
                    let step_head = {
                        let a = tp.arena_mut();
                        let sc = a.mk_const0(CONST_WASM_STEP);
                        let op_t = mk_u32(a, u32::from(op.opcode_byte()));
                        a.mk_app(sc, op_t)
                    };
                    let comb = tp.app2_eq(step_head, l_eq, r_eq);
                    let (_, _, lv) = tp.arena().dest_eq(l_eq.concl).expect("l_eq");
                    let (_, _, rv) = tp.arena().dest_eq(r_eq.concl).expect("r_eq");
                    let lk = tp.arena().terms.get(lv).cloned();
                    let rk = tp.arena().terms.get(rv).cloned();
                    if let (Ok(TermKind::U32Lit(la)), Ok(TermKind::U32Lit(rb))) = (&lk, &rk) {
                        let ev = self.alu_eval(tp, op, *la, *rb);
                        tp.trans(comb, ev)
                    } else if op == BlockAluOp::I32Add && matches!(rk, Ok(TermKind::U32Lit(0))) {
                        let az = self.add_zero(tp, lv);
                        tp.trans(comb, az)
                    } else if op == BlockAluOp::I32Add {
                        // Also fold (x + U32Lit(c1)) + U32Lit(c2) -> x + U32Lit(c1 + c2) when helpful?
                        // Keep clean: only fold literal + literal and x + 0 so terms match expected forms!
                        let _ = tu32;
                        comb
                    } else if op == BlockAluOp::I32Sub {
                        if let Some((op_l, a_t, b_t)) = Self::dest_wasm_step(tp, lv) {
                            if op_l == BlockAluOp::I32Add.opcode_byte() && b_t == rv {
                                let cancel = self.add_sub_cancel(tp, a_t, b_t);
                                tp.trans(comb, cancel)
                            } else {
                                comb
                            }
                        } else {
                            comb
                        }
                    } else {
                        comb
                    }
                }
            };
            out.push(eq);
        }
        out
    }

    fn simplify_ea(&self, tp: &mut TheoryProof<'_>, base_eq: Step, offset: u32) -> Step {
        if offset == 0 {
            return base_eq;
        }
        let off_t = mk_u32(tp.arena_mut(), offset);
        let add_head = {
            let a = tp.arena_mut();
            let sc = a.mk_const0(CONST_WASM_STEP);
            let op_t = mk_u32(a, u32::from(BlockAluOp::I32Add.opcode_byte()));
            a.mk_app(sc, op_t)
        };
        let r_off = tp.refl(off_t);
        let comb = tp.app2_eq(add_head, base_eq, r_off);
        let (_, _, bv) = tp.arena().dest_eq(base_eq.concl).expect("base_eq");
        if let Ok(TermKind::U32Lit(la)) = tp.arena().terms.get(bv).cloned() {
            let ev = self.alu_eval(tp, BlockAluOp::I32Add, la, offset);
            tp.trans(comb, ev)
        } else {
            comb
        }
    }

    // ---- Core Soundness Trap-Elimination Step ----

    /// Extracts simplified `simp_base <=u g.limit` proofs from `guards_ok` using `node_eqs`.
    fn extract_guards(
        &self,
        tp: &mut TheoryProof<'_>,
        lift: &DetVmBlockLift,
        guards_ok: Step,
        node_eqs: &[Step],
    ) -> Vec<Step> {
        if lift.guards.is_empty() {
            return Vec::new();
        }
        let tu32 = tp.arena().ty_u32();
        let ng = 1 + lift.guards.len() + usize::from(matches!(lift.term, VmBlockTerm::Call { .. }));
        let items = self.pl.p_and_split_balanced(tp, guards_ok, ng);
        let mut out = Vec::with_capacity(lift.guards.len());
        for (i, g) in lift.guards.iter().enumerate() {
            let raw_g = items[1 + i]; // I32LeU(raw_bt, g.limit) = 1
            let ctx = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(30, tu32);
                let lim_t = mk_u32(a, g.limit);
                let p = mk_u32_le(a, x, lim_t);
                mk_lam(a, 30, tu32, p)
            };
            let rw = tp.rewrite_ctx(ctx, node_eqs[g.base]);
            out.push(tp.eq_mp(rw, raw_g));
        }
        out
    }

    /// Proves `I32GeU(a, b) = 0` from `a <u b` (`I32LtU(a, b) = 1`).
    pub fn ge_u_is0_of_lt(&self, tp: &mut TheoryProof<'_>, a_t: TermId, b_t: TermId, a_lt_b: Step) -> Step {
        // lc[19]: (a >=u b) = (b <=u a)
        // lc[12]: (b <=u a) = 0 \/ (b <=u a) = 1
        // If (b <=u a) = 1: lc[17] gives (a <u b) = 0, contradicting a_lt_b ((a <u b) = 1)!
        let ge_eq_le = self.pl.p_forall_elim_many(tp, self.lc[19], &[a_t, b_t]);
        let dis = self.pl.p_forall_elim_many(tp, self.lc[12], &[b_t, a_t]);
        let (le0_t, le1_t) = PrimLogic::dest_p_or(tp.arena(), dis.concl);
        let a_le0 = tp.assume(le0_t);
        let imp0 = tp.disch(&self.pl.logic, le0_t, a_le0);
        let a_le1 = tp.assume(le1_t);
        let inst17 = self.pl.p_forall_elim_many(tp, self.lc[17], &[a_t, b_t]);
        let lt0 = self.pl.p_imp_elim(tp, inst17, a_le1); // (a <u b) = 0
        let lt0_s = tp.sym(lt0);
        let z_eq_1 = tp.trans(lt0_s, a_lt_b);
        let neq01 = self.lit_neq(tp, 0, 1);
        let br1 = self.pl.p_exfalso(tp, neq01, z_eq_1, le0_t);
        let imp1 = tp.disch(&self.pl.logic, le1_t, br1);
        let le0 = self.pl.p_or_elim(tp, dis, imp0, imp1);
        tp.trans(ge_eq_le, le0)
    }

    /// Proves `~(I32GeU(a, b) = 0)` from `b <=u a` (`I32LeU(b, a) = 1`).
    pub fn ge_u_ne0_of_le(&self, tp: &mut TheoryProof<'_>, a_t: TermId, b_t: TermId, b_le_a: Step) -> Step {
        let ge_eq_le = self.pl.p_forall_elim_many(tp, self.lc[19], &[a_t, b_t]);
        let ge1 = tp.trans(ge_eq_le, b_le_a);
        let ge_eq0_t = {
            let a = tp.arena_mut();
            let ge = mk_u32_op(a, BlockAluOp::I32GeU, a_t, b_t);
            let z = mk_u32(a, 0);
            a.mk_eq_typed(a.ty_u32(), ge, z)
        };
        let a_ge0 = tp.assume(ge_eq0_t);
        let ge1_s = tp.sym(ge1);
        let one_eq_0 = tp.trans(ge1_s, a_ge0);
        let neq10 = self.lit_neq(tp, 1, 0);
        let cf = self.pl.p_not_elim(tp, neq10, one_eq_0);
        self.pl.p_not_intro(tp, ge_eq0_t, cf)
    }

    /// Instantiates `WasmStepRefl` at `st.s_var`, discharges `pre`, eliminates `~guards_ok ==> trap`
    /// using `st.ret_ok`, and returns `(guards_ok, post_ok, lift)`.
    pub fn fire_block_sound(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &SymState,
    ) -> (Step, Step, DetVmBlockLift) {
        let (blk_th, lift) = self.refl_block(tp, st.func_idx, st.pc);
        let inst = self.pl.p_forall_elim(tp, blk_th, st.s_var);
        let pre = self
            .pl
            .p_and_many_balanced(tp, &[st.not_done, st.func_eq, st.pc_eq, st.mem_len_eq]);
        let both = self.pl.p_imp_elim(tp, inst, pre);
        let ok_br = self.pl.p_and_l(tp, both);
        let fail_br = self.pl.p_and_r(tp, both);
        let (guards_t, post_t) = PrimLogic::dest_p_imp(tp.arena(), ok_br.concl);
        let goal_t = tp.arena_mut().mk_and(guards_t, post_t);

        let a_g = tp.assume(guards_t);
        let p_ok = self.pl.p_imp_elim(tp, ok_br, a_g);
        let br_true = self.pl.p_and_intro(tp, a_g, p_ok);

        let ng_t = tp.arena_mut().mk_not(guards_t);
        let a_ng = tp.assume(ng_t);
        let trap = self.pl.p_imp_elim(tp, fail_br, a_ng);
        let not_ok = self.pl.p_and_r(tp, trap);
        let br_false = self.pl.p_exfalso(tp, not_ok, st.ret_ok, goal_t);

        let gp = self.pl.p_case_split(tp, guards_t, br_true, br_false);
        let guards_ok = self.pl.p_and_l(tp, gp);
        let post_ok = self.pl.p_and_r(tp, gp);
        (guards_ok, post_ok, lift)
    }

    fn update_run_and_fuel(
        &self,
        tp: &mut TheoryProof<'_>,
        st: &SymState,
        run_s_eq_s1: Step,
        fuel_lt_step: Step,
    ) -> (Step, Step, Option<Step>, Option<Step>) {
        let ts = tp.arena().ty_vm_state();
        let new_run_eq = tp.trans(st.run_eq, run_s_eq_s1);
        let new_ret_ok = {
            let ctx = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(30, ts);
                let ok = mk_vm_ret_ok(a, x);
                mk_lam(a, 30, ts, ok)
            };
            let rw = tp.rewrite_ctx(ctx, run_s_eq_s1);
            tp.eq_mp(rw, st.ret_ok)
        };
        let new_ret_val_eq1 = st.ret_val_eq1.map(|rv1| {
            let ctx = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let x = a.mk_fvar(30, ts);
                let rv = mk_vm_ret_val(a, x);
                let one = mk_u32(a, 1);
                let eq = a.mk_eq_typed(tu32, rv, one);
                mk_lam(a, 30, ts, eq)
            };
            let rw = tp.rewrite_ctx(ctx, run_s_eq_s1);
            tp.eq_mp(rw, rv1)
        });
        let new_fuel_lt = match st.fuel_lt {
            None => Some(fuel_lt_step),
            Some(prev_lt) => {
                let (_, _, s_root) = {
                    // VM_FUEL_LT s_var s_root
                    let TermKind::App(f1, sr) = *tp.arena().terms.get(prev_lt.concl).expect("flt") else {
                        panic!("expected fuel_lt app");
                    };
                    let TermKind::App(_, sv) = *tp.arena().terms.get(f1).expect("flt1") else {
                        panic!("expected fuel_lt app1");
                    };
                    (f1, sv, sr)
                };
                let TermKind::App(f1, _) = *tp.arena().terms.get(fuel_lt_step.concl).expect("flt_s") else {
                    panic!("expected fuel_lt_step app");
                };
                let TermKind::App(_, s1_t) = *tp.arena().terms.get(f1).expect("flt_s1") else {
                    panic!("expected fuel_lt_step app1");
                };
                let inst = self.pl.p_forall_elim_many(tp, self.fuel_trans, &[s1_t, st.s_var, s_root]);
                let both = self.pl.p_and_intro(tp, fuel_lt_step, prev_lt);
                Some(self.pl.p_imp_elim(tp, inst, both))
            }
        };
        (new_run_eq, new_ret_ok, new_ret_val_eq1, new_fuel_lt)
    }

    fn compose_mem_eqs(
        &self,
        tp: &mut TheoryProof<'_>,
        prev: &SymState,
        m8_new_prev: Step,
        m32_new_prev: Step,
    ) -> (TermId, Option<Step>, Option<Step>) {
        let tu32 = tp.arena().ty_u32();
        match (prev.mem8_eq, prev.mem32_eq) {
            (Some(pm8), Some(pm32)) => {
                let va = tp.arena_mut().mk_fvar(31, tu32);
                let e8a = self.pl.p_forall_elim(tp, m8_new_prev, va);
                let e8b = self.pl.p_forall_elim(tp, pm8, va);
                let t8 = tp.trans(e8a, e8b);
                let new_m8 = self.pl.p_forall_intro(tp, 31, tu32, t8);

                let e32a = self.pl.p_forall_elim(tp, m32_new_prev, va);
                let e32b = self.pl.p_forall_elim(tp, pm32, va);
                let t32 = tp.trans(e32a, e32b);
                let new_m32 = self.pl.p_forall_intro(tp, 31, tu32, t32);
                (prev.mem_state, Some(new_m8), Some(new_m32))
            }
            _ => (prev.s_var, Some(m8_new_prev), Some(m32_new_prev)),
        }
    }

    fn build_store_info(
        &self,
        tp: &mut TheoryProof<'_>,
        prev_state: TermId,
        w: holw_sdk::detwasm::VmMemWrite,
        node_eqs: &[Step],
        wr_raw: Step,
        frame8: Step,
        frame32: Step,
    ) -> StoreInfo {
        let tu32 = tp.arena().ty_u32();
        let ea_eq = self.simplify_ea(tp, node_eqs[w.base], w.offset);
        let val_node_eq = node_eqs[w.val];
        // wr_raw : VM_MEM32 s_new raw_ea = raw_val
        let (_, wr_lhs, _) = tp.arena().dest_eq(wr_raw.concl).expect("wr_raw");
        let TermKind::App(m32_s, _) = *tp.arena().terms.get(wr_lhs).expect("wr_lhs") else {
            panic!("expected VM_MEM32 app");
        };
        let ea_rw = tp.app_eq(m32_s, ea_eq); // VM_MEM32 s_new raw_ea = VM_MEM32 s_new simp_ea
        let ea_rw_s = tp.sym(ea_rw);
        let t1 = tp.trans(ea_rw_s, wr_raw);
        let val_eq = tp.trans(t1, val_node_eq);
        let _ = tu32;
        StoreInfo {
            prev_state,
            ea_eq,
            val_eq,
            frame8,
            frame32,
        }
    }

    /// Instantiates a `mk_exists(1, VmState, conj_s1)` body at fresh `s1_fv` by reading it from `ex_th`.
    pub fn dest_exists_body_at(tp: &mut TheoryProof<'_>, ex_th: Step, s1_fv: u32) -> (TermId, TermId) {
        let ts = tp.arena().ty_vm_state();
        let s1_t = tp.arena_mut().mk_fvar(s1_fv, ts);
        // ex_th.concl = ∀q. (∀s1. body(s1) ==> q) ==> q
        let (_, abs_q, _) = tp.arena().dest_eq(ex_th.concl).expect("ex_th forall q");
        let TermKind::Abs(_, outer_body) = *tp.arena().terms.get(abs_q).expect("abs_q") else {
            panic!("expected abs_q");
        };
        // outer_body = (∀s1. body(s1) ==> BVar(0)) ==> BVar(0)
        // Note: `mk_imp(A, B) = (mk_and(A, B) = A)`, so the RHS of `dest_eq` is unshifted `A`!
        let (_, _, all_s1) = tp.arena().dest_eq(outer_body).expect("outer_body imp eq");
        let (_, abs_s1, _) = tp.arena().dest_eq(all_s1).expect("all_s1 eq");
        let TermKind::Abs(_, inner_imp) = *tp.arena().terms.get(abs_s1).expect("abs_s1") else {
            panic!("expected abs_s1");
        };
        let (_, _, body_bvar) = tp.arena().dest_eq(inner_imp).expect("inner_imp eq");
        // body_bvar has BVar(0) = s1 and no BVar(1) (q was only on RHS of inner_imp!)
        let abs_body = tp.arena_mut().mk_abs(ts, body_bvar);
        let beta = tp.beta(abs_body, s1_t);
        let (_, _, body_inst) = tp.arena().dest_eq(beta.concl).expect("beta s1");
        (s1_t, body_inst)
    }

    // ---- CPS Block Steppers ----

    /// Steps a `VmBlockTerm::Jump` block in CPS style (completely discharging fresh `s1_fv`).
    pub fn step_jump_cps<F>(&mut self, tp: &mut TheoryProof<'_>, st: &SymState, k: F) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, SymState) -> Step,
    {
        let (guards_ok, post_ex, lift) = self.fire_block_sound(tp, st);
        let VmBlockTerm::Jump { target_pc } = lift.term else {
            panic!("step_jump_cps called on non-Jump block f{}@{}", st.func_idx, st.pc);
        };
        let node_eqs = self.eval_lift_nodes(tp, &lift, st);
        let last_guards = self.extract_guards(tp, &lift, guards_ok, &node_eqs);
        let s1_fv = self.fresh_fv();
        let (s1_t, conj_s1) = Self::dest_exists_body_at(tp, post_ex, s1_fv);
        let a_conj = tp.assume(conj_s1);

        let n_locals = lift.locals.len();
        let n_globals = lift.globals.len();
        let n_mem = if lift.mem_write.is_some() { 3 } else { 2 };
        let items = self.pl.p_and_split_balanced(tp, a_conj, 8 + n_locals + n_globals + n_mem);

        let (run_eq, ret_ok, ret_val_eq1, fuel_lt) =
            self.update_run_and_fuel(tp, st, items[0], items[1]);
        let mut locals = Vec::with_capacity(n_locals);
        for (i, &nid) in lift.locals.iter().enumerate() {
            locals.push(tp.trans(items[8 + i], node_eqs[nid]));
        }
        let mut globals = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals.push(tp.trans(items[8 + n_locals + g], node_eqs[nid]));
        }
        let mbase = 8 + n_locals + n_globals;
        let (mem_state, mem8_eq, mem32_eq, last_store) = match lift.mem_write {
            None => {
                let (ms, m8, m32) = self.compose_mem_eqs(tp, st, items[mbase], items[mbase + 1]);
                (ms, m8, m32, None)
            }
            Some(w) => {
                let si = self.build_store_info(
                    tp,
                    st.s_var,
                    w,
                    &node_eqs,
                    items[mbase],
                    items[mbase + 1],
                    items[mbase + 2],
                );
                (s1_t, None, None, Some(si))
            }
        };

        let st1 = SymState {
            s_var: s1_t,
            func_idx: st.func_idx,
            pc: target_pc,
            run_eq,
            ret_ok,
            ret_val_eq1,
            not_done: items[2],
            func_eq: items[3],
            pc_eq: items[4],
            mem_len_eq: items[5],
            fuel_lt,
            locals,
            globals,
            mem_state,
            mem8_eq,
            mem32_eq,
            last_store,
            last_guards,
        };
        let goal_th = k(self, tp, st1);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, post_ex, s1_fv, ts, conj_s1, goal_th)
    }

    /// Steps a `VmBlockTerm::Branch` when `simp_cond = 0` (fallthrough) or `~(simp_cond = 0)` (taken)
    /// is ALREADY known, avoiding any unnecessary case split!
    pub fn step_branch_known_cps<F>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &SymState,
        is_taken: bool,
        cond_fact: Step,
        k: F,
    ) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, SymState) -> Step,
    {
        let (guards_ok, post_ex, lift) = self.fire_block_sound(tp, st);
        let VmBlockTerm::Branch {
            cond,
            taken_pc,
            fallthrough_pc,
        } = lift.term
        else {
            panic!("step_branch_known_cps called on non-Branch f{}@{}", st.func_idx, st.pc);
        };
        let node_eqs = self.eval_lift_nodes(tp, &lift, st);
        let last_guards = self.extract_guards(tp, &lift, guards_ok, &node_eqs);
        let cond_eq = node_eqs[cond];
        let (_, raw_cond, _) = tp.arena().dest_eq(cond_eq.concl).expect("cond_eq");
        let s1_fv = self.fresh_fv();
        let (s1_t, conj_s1) = Self::dest_exists_body_at(tp, post_ex, s1_fv);
        let a_conj = tp.assume(conj_s1);

        let n_locals = lift.locals.len();
        let n_globals = lift.globals.len();
        let n_mem = if lift.mem_write.is_some() { 3 } else { 2 };
        let items = self.pl.p_and_split_balanced(tp, a_conj, 9 + n_locals + n_globals + n_mem);

        let (run_eq, ret_ok, ret_val_eq1, fuel_lt) =
            self.update_run_and_fuel(tp, st, items[0], items[1]);
        let mut locals = Vec::with_capacity(n_locals);
        for (i, &nid) in lift.locals.iter().enumerate() {
            locals.push(tp.trans(items[9 + i], node_eqs[nid]));
        }
        let mut globals = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals.push(tp.trans(items[9 + n_locals + g], node_eqs[nid]));
        }
        let mbase = 9 + n_locals + n_globals;
        let (mem_state, mem8_eq, mem32_eq, last_store) = match lift.mem_write {
            None => {
                let (ms, m8, m32) = self.compose_mem_eqs(tp, st, items[mbase], items[mbase + 1]);
                (ms, m8, m32, None)
            }
            Some(w) => {
                let si = self.build_store_info(
                    tp,
                    st.s_var,
                    w,
                    &node_eqs,
                    items[mbase],
                    items[mbase + 1],
                    items[mbase + 2],
                );
                (s1_t, None, None, Some(si))
            }
        };

        let (next_pc, pc_eq) = if !is_taken {
            let raw_eq0 = tp.trans(cond_eq, cond_fact);
            (fallthrough_pc, self.pl.p_imp_elim(tp, items[5], raw_eq0))
        } else {
            let tu32 = tp.arena().ty_u32();
            let z0 = mk_u32(tp.arena_mut(), 0);
            let raw_eq0_t = tp.arena_mut().mk_eq_typed(tu32, raw_cond, z0);
            let a_r0 = tp.assume(raw_eq0_t);
            let ce_s = tp.sym(cond_eq);
            let s_eq0 = tp.trans(ce_s, a_r0);
            let cf = self.pl.p_not_elim(tp, cond_fact, s_eq0);
            let raw_ne0 = self.pl.p_not_intro(tp, raw_eq0_t, cf);
            (taken_pc, self.pl.p_imp_elim(tp, items[4], raw_ne0))
        };

        let st1 = SymState {
            s_var: s1_t,
            func_idx: st.func_idx,
            pc: next_pc,
            run_eq,
            ret_ok,
            ret_val_eq1,
            not_done: items[2],
            func_eq: items[3],
            pc_eq,
            mem_len_eq: items[6],
            fuel_lt,
            locals,
            globals,
            mem_state,
            mem8_eq,
            mem32_eq,
            last_store,
            last_guards,
        };
        let goal_th = k(self, tp, st1);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, post_ex, s1_fv, ts, conj_s1, goal_th)
    }

    /// Steps a `VmBlockTerm::Branch` block by classical case split on `simp_cond = 0`.
    pub fn step_branch_split_cps<FT, FF>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &SymState,
        k_taken: FT,
        k_fall: FF,
    ) -> Step
    where
        FT: FnOnce(&mut Self, &mut TheoryProof<'_>, SymState, Step) -> Step,
        FF: FnOnce(&mut Self, &mut TheoryProof<'_>, SymState, Step) -> Step,
    {
        let (guards_ok, post_ex, lift) = self.fire_block_sound(tp, st);
        let VmBlockTerm::Branch {
            cond,
            taken_pc,
            fallthrough_pc,
        } = lift.term
        else {
            panic!("step_branch_split_cps called on non-Branch f{}@{}", st.func_idx, st.pc);
        };
        let node_eqs = self.eval_lift_nodes(tp, &lift, st);
        let last_guards = self.extract_guards(tp, &lift, guards_ok, &node_eqs);
        let cond_eq = node_eqs[cond];
        let (_, raw_cond, simp_cond) = tp.arena().dest_eq(cond_eq.concl).expect("cond_eq");
        let s1_fv = self.fresh_fv();
        let (s1_t, conj_s1) = Self::dest_exists_body_at(tp, post_ex, s1_fv);
        let a_conj = tp.assume(conj_s1);

        let n_locals = lift.locals.len();
        let n_globals = lift.globals.len();
        let n_mem = if lift.mem_write.is_some() { 3 } else { 2 };
        let items = self.pl.p_and_split_balanced(tp, a_conj, 9 + n_locals + n_globals + n_mem);

        let (run_eq, ret_ok, ret_val_eq1, fuel_lt) =
            self.update_run_and_fuel(tp, st, items[0], items[1]);
        let mut locals = Vec::with_capacity(n_locals);
        for (i, &nid) in lift.locals.iter().enumerate() {
            locals.push(tp.trans(items[9 + i], node_eqs[nid]));
        }
        let mut globals = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals.push(tp.trans(items[9 + n_locals + g], node_eqs[nid]));
        }
        let mbase = 9 + n_locals + n_globals;
        let (mem_state, mem8_eq, mem32_eq, last_store) = match lift.mem_write {
            None => {
                let (ms, m8, m32) = self.compose_mem_eqs(tp, st, items[mbase], items[mbase + 1]);
                (ms, m8, m32, None)
            }
            Some(w) => {
                let si = self.build_store_info(
                    tp,
                    st.s_var,
                    w,
                    &node_eqs,
                    items[mbase],
                    items[mbase + 1],
                    items[mbase + 2],
                );
                (s1_t, None, None, Some(si))
            }
        };

        let tu32 = tp.arena().ty_u32();
        let z0 = mk_u32(tp.arena_mut(), 0);
        let simp_eq0_t = tp.arena_mut().mk_eq_typed(tu32, simp_cond, z0);

        // If simp_cond is ALREADY a U32Lit(v), take the exact known branch with ZERO case split!
        if let Ok(TermKind::U32Lit(v)) = tp.arena().terms.get(simp_cond).cloned() {
            let goal_th = if v == 0 {
                let pc_eq = self.pl.p_imp_elim(tp, items[5], cond_eq);
                let st_fall = SymState {
                    s_var: s1_t,
                    func_idx: st.func_idx,
                    pc: fallthrough_pc,
                    run_eq,
                    ret_ok,
                    ret_val_eq1,
                    not_done: items[2],
                    func_eq: items[3],
                    pc_eq,
                    mem_len_eq: items[6],
                    fuel_lt,
                    locals,
                    globals,
                    mem_state,
                    mem8_eq,
                    mem32_eq,
                    last_store,
                    last_guards,
                };
                let r0 = tp.refl(z0);
                k_fall(self, tp, st_fall, r0)
            } else {
                let neq_v0 = self.lit_neq(tp, v, 0);
                let raw_eq0_t = tp.arena_mut().mk_eq_typed(tu32, raw_cond, z0);
                let a_r0 = tp.assume(raw_eq0_t);
                let ce_s = tp.sym(cond_eq);
                let v_eq0 = tp.trans(ce_s, a_r0);
                let cf = self.pl.p_not_elim(tp, neq_v0, v_eq0);
                let raw_ne0 = self.pl.p_not_intro(tp, raw_eq0_t, cf);
                let pc_eq = self.pl.p_imp_elim(tp, items[4], raw_ne0);
                let st_taken = SymState {
                    s_var: s1_t,
                    func_idx: st.func_idx,
                    pc: taken_pc,
                    run_eq,
                    ret_ok,
                    ret_val_eq1,
                    not_done: items[2],
                    func_eq: items[3],
                    pc_eq,
                    mem_len_eq: items[6],
                    fuel_lt,
                    locals,
                    globals,
                    mem_state,
                    mem8_eq,
                    mem32_eq,
                    last_store,
                    last_guards,
                };
                k_taken(self, tp, st_taken, neq_v0)
            };
            let ts = tp.arena().ty_vm_state();
            return self.pl.p_exists_elim(tp, post_ex, s1_fv, ts, conj_s1, goal_th);
        }

        // General case split on `simp_cond = 0`
        // Branch fallthrough (`simp_cond = 0`)
        let a_s0 = tp.assume(simp_eq0_t);
        let raw_eq0 = tp.trans(cond_eq, a_s0);
        let pc_eq_fall = self.pl.p_imp_elim(tp, items[5], raw_eq0);
        let st_fall = SymState {
            s_var: s1_t,
            func_idx: st.func_idx,
            pc: fallthrough_pc,
            run_eq,
            ret_ok,
            ret_val_eq1,
            not_done: items[2],
            func_eq: items[3],
            pc_eq: pc_eq_fall,
            mem_len_eq: items[6],
            fuel_lt,
            locals: locals.clone(),
            globals: globals.clone(),
            mem_state,
            mem8_eq,
            mem32_eq,
            last_store,
            last_guards: last_guards.clone(),
        };
        let th_fall = k_fall(self, tp, st_fall, a_s0);

        // Branch taken (`~(simp_cond = 0)`)
        let simp_ne0_t = tp.arena_mut().mk_not(simp_eq0_t);
        let a_sne0 = tp.assume(simp_ne0_t);
        let raw_eq0_t = tp.arena_mut().mk_eq_typed(tu32, raw_cond, z0);
        let a_r0 = tp.assume(raw_eq0_t);
        let ce_s = tp.sym(cond_eq);
        let s_eq0 = tp.trans(ce_s, a_r0);
        let cf = self.pl.p_not_elim(tp, a_sne0, s_eq0);
        let raw_ne0 = self.pl.p_not_intro(tp, raw_eq0_t, cf);
        let pc_eq_taken = self.pl.p_imp_elim(tp, items[4], raw_ne0);
        let st_taken = SymState {
            s_var: s1_t,
            func_idx: st.func_idx,
            pc: taken_pc,
            run_eq,
            ret_ok,
            ret_val_eq1,
            not_done: items[2],
            func_eq: items[3],
            pc_eq: pc_eq_taken,
            mem_len_eq: items[6],
            fuel_lt,
            locals,
            globals,
            mem_state,
            mem8_eq,
            mem32_eq,
            last_store,
            last_guards,
        };
        let th_taken = k_taken(self, tp, st_taken, a_sne0);

        let goal_th = self.pl.p_case_split(tp, simp_eq0_t, th_fall, th_taken);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, post_ex, s1_fv, ts, conj_s1, goal_th)
    }

    /// Steps a `VmBlockTerm::Branch` where the `taken_pc` immediately hits a `Return` with
    /// value `!= 1` (either a constant `0`/`2` or a variable proven `!= 1`), passing the
    /// surviving `fallthrough` state and `simp_cond = 0` into `k_fall`!
    pub fn step_guard_cps<F>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &SymState,
        goal: TermId,
        k_fall: F,
    ) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, SymState, Step) -> Step,
    {
        self.step_branch_split_cps(
            tp,
            st,
            |ctx, tp, st_bad, cond_ne0| ctx.kill_return_non1(tp, &st_bad, Some(cond_ne0), goal),
            k_fall,
        )
    }

    /// Steps a `VmBlockTerm::Return` block and proves `goal` by contradiction against `st.ret_val_eq1`!
    /// Handles both constant `Return(v != 1)` AND `Return(x)` where `cond_ne0` proves `~(x = 1)`.
    pub fn kill_return_non1(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &SymState,
        cond_ne0: Option<Step>,
        goal: TermId,
    ) -> Step {
        let ret = self.step_return_sound(tp, st);
        let rv_eq1 = st.ret_val_eq1.expect("kill_return_non1 requires ret_val_eq1");
        let val_s = tp.sym(ret.val_eq);
        let simp_eq_1 = tp.trans(val_s, rv_eq1); // simp_val = 1
        let (_, simp_val, _) = tp.arena().dest_eq(simp_eq_1.concl).expect("simp_eq_1");
        if let Ok(TermKind::U32Lit(v)) = tp.arena().terms.get(simp_val).cloned() {
            let neq = self.lit_neq(tp, v, 1);
            return self.pl.p_exfalso(tp, neq, simp_eq_1, goal);
        }
        let ne0 = cond_ne0.expect("kill_return_non1 on non-const needs cond_ne0");
        let ne1 = self.cmp_ne0_to_fact(tp, ne0); // ~(simp_val = 1)
        self.pl.p_exfalso(tp, ne1, simp_eq_1, goal)
    }

    /// Steps a `VmBlockTerm::Return` block and returns its simplified value, globals, and memory info.
    pub fn step_return_sound(&mut self, tp: &mut TheoryProof<'_>, st: &SymState) -> ReturnInfo {
        let (_, post_ok, lift) = self.fire_block_sound(tp, st);
        let VmBlockTerm::Return { val } = lift.term else {
            panic!("step_return_sound called on non-Return f{}@{}", st.func_idx, st.pc);
        };
        let node_eqs = self.eval_lift_nodes(tp, &lift, st);
        let n_globals = lift.globals.len();
        let n_mem = if lift.mem_write.is_some() { 3 } else { 2 };
        let items = self.pl.p_and_split_balanced(tp, post_ok, 6 + n_globals + n_mem);
        let val_eq = tp.trans(items[2], node_eqs[val]);
        let mut globals = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals.push(tp.trans(items[6 + g], node_eqs[nid]));
        }
        let mbase = 6 + n_globals;
        let (mem8_eq, mem32_eq, last_store) = match lift.mem_write {
            None => {
                let (_, m8, m32) = self.compose_mem_eqs(tp, st, items[mbase], items[mbase + 1]);
                (m8, m32, None)
            }
            Some(w) => {
                let si = self.build_store_info(
                    tp,
                    st.s_var,
                    w,
                    &node_eqs,
                    items[mbase],
                    items[mbase + 1],
                    items[mbase + 2],
                );
                (None, None, Some(si))
            }
        };
        ReturnInfo {
            val_eq,
            globals,
            mem8_eq,
            mem32_eq,
            last_store,
            fuel_lt_step: items[3],
        }
    }

    /// Steps a `VmBlockTerm::Call` block in CPS style, automatically discharging callee-trap
    /// and post-call-OOF branches using `st.ret_ok`!
    pub fn step_call_cps<F>(&mut self, tp: &mut TheoryProof<'_>, st: &SymState, k: F) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, CallHandoff) -> Step,
    {
        let (_, post_ex, lift) = self.fire_block_sound(tp, st);
        let VmBlockTerm::Call {
            callee_idx,
            callee_extra_locals,
            ref args,
            ref post,
        } = lift.term
        else {
            panic!("step_call_cps called on non-Call f{}@{}", st.func_idx, st.pc);
        };
        let post = post.clone();
        let node_eqs = self.eval_lift_nodes(tp, &lift, st);
        let scal_fv = self.fresh_fv();
        let (s_cal, conj_cal) = Self::dest_exists_body_at(tp, post_ex, scal_fv);
        let a_conj = tp.assume(conj_cal);

        let n_args = args.len();
        let n_extra = callee_extra_locals as usize;
        let n_globals = lift.globals.len();
        let total = 7 + n_args + n_extra + n_globals + 5;
        let items = self.pl.p_and_split_balanced(tp, a_conj, total);

        let mut locals_cal = Vec::with_capacity(n_args + n_extra);
        for (i, &nid) in args.iter().enumerate() {
            locals_cal.push(tp.trans(items[7 + i], node_eqs[nid]));
        }
        for j in 0..n_extra {
            locals_cal.push(items[7 + n_args + j]);
        }
        let gbase = 7 + n_args + n_extra;
        let mut globals_cal = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals_cal.push(tp.trans(items[gbase + g], node_eqs[nid]));
        }
        let mbase = gbase + n_globals;
        let (mem_state_cal, m8_opt, m32_opt) =
            self.compose_mem_eqs(tp, st, items[mbase], items[mbase + 1]);
        let mem8_eq_cal = m8_opt.expect("mem8_eq_cal");
        let mem32_eq_cal = m32_opt.expect("mem32_eq_cal");

        let imp_ncal_trap = items[mbase + 2];
        let imp_nofuel_trap = items[mbase + 3];
        let imp_ok_after = items[mbase + 4];

        let r_cal = mk_vm_run(tp.arena_mut(), self.h_lit, s_cal);
        let cal_ok_t = mk_vm_ret_ok(tp.arena_mut(), r_cal);

        // Eliminate ~VM_RET_OK r_cal via st.ret_ok!
        let ret_ok_cal = {
            let a_ok = tp.assume(cal_ok_t);
            let n_ok_t = tp.arena_mut().mk_not(cal_ok_t);
            let a_nok = tp.assume(n_ok_t);
            let trap = self.pl.p_imp_elim(tp, imp_ncal_trap, a_nok);
            let not_caller_ok = self.pl.p_and_r(tp, trap);
            let br_false = self.pl.p_exfalso(tp, not_caller_ok, st.ret_ok, cal_ok_t);
            self.pl.p_case_split(tp, cal_ok_t, a_ok, br_false)
        };

        // Eliminate ~post_fuel_ok via st.ret_ok!
        let (ok_and_fuel_t, after_t) = PrimLogic::dest_p_imp(tp.arena(), imp_ok_after.concl);
        let (_, post_fuel_t) = PrimLogic::dest_p_and(tp.arena(), ok_and_fuel_t);
        let after_call = {
            let a_pf = tp.assume(post_fuel_t);
            let both_ok = self.pl.p_and_intro(tp, ret_ok_cal, a_pf);
            let br_true = self.pl.p_imp_elim(tp, imp_ok_after, both_ok);

            let n_pf_t = tp.arena_mut().mk_not(post_fuel_t);
            let a_npf = tp.assume(n_pf_t);
            let bad = self.pl.p_and_intro(tp, ret_ok_cal, a_npf);
            let trap = self.pl.p_imp_elim(tp, imp_nofuel_trap, bad);
            let not_caller_ok = self.pl.p_and_r(tp, trap);
            let br_false = self.pl.p_exfalso(tp, not_caller_ok, st.ret_ok, after_t);
            self.pl.p_case_split(tp, post_fuel_t, br_true, br_false)
        };

        // Compute caller_locals_before (in case of LocalSet)
        let mut caller_locals_before = Vec::with_capacity(lift.locals.len());
        for &nid in &lift.locals {
            caller_locals_before.push(node_eqs[nid]);
        }

        // Fuel decrease from root to s_cal
        let fuel_lt_root = match st.fuel_lt {
            None => items[0],
            Some(prev_lt) => {
                let TermKind::App(_, s_root) = *tp.arena().terms.get(prev_lt.concl).expect("flt") else {
                    panic!("expected fuel_lt");
                };
                let inst = self.pl.p_forall_elim_many(tp, self.fuel_trans, &[s_cal, st.s_var, s_root]);
                let both = self.pl.p_and_intro(tp, items[0], prev_lt);
                self.pl.p_imp_elim(tp, inst, both)
            }
        };

        let handoff = CallHandoff {
            callee_idx,
            s_cal,
            r_cal,
            fuel_lt_root,
            not_done_cal: items[1],
            func_eq_cal: items[2],
            pc_eq_cal: items[3],
            mem_len_eq_cal: items[4],
            ret_ok_cal,
            locals_cal,
            globals_cal,
            mem_state_cal,
            mem8_eq_cal,
            mem32_eq_cal,
            after_call,
            post,
            caller_locals_before,
            caller_s_var: st.s_var,
            caller_func_idx: st.func_idx,
            caller_run_eq: st.run_eq,
            caller_ret_ok: st.ret_ok,
            caller_ret_val_eq1: st.ret_val_eq1,
        };
        let goal_th = k(self, tp, handoff);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, post_ex, scal_fv, ts, conj_cal, goal_th)
    }

    /// Unpacks `CallPost::LocalSet { dst, next_pc }` from `handoff.after_call` in CPS style,
    /// substituting `cal_val_eq : VM_RET_VAL r_cal = val` and `cal_global_eqs` into the post-call `SymState`!
    pub fn resume_after_call_cps<F>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        handoff: &CallHandoff,
        prev_fuel_lt: Option<Step>,
        cal_val_eq: Option<Step>,
        cal_globals_eqs: &[Option<Step>],
        k: F,
    ) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, SymState, Step, Step, Step) -> Step,
    {
        let CallPost::LocalSet { dst, next_pc } = handoff.post else {
            panic!("resume_after_call_cps called on CallPost::Return");
        };
        let s1_fv = self.fresh_fv();
        let (s1_t, conj_s1) = Self::dest_exists_body_at(tp, handoff.after_call, s1_fv);
        let a_conj = tp.assume(conj_s1);
        let n_locals = handoff.caller_locals_before.len();
        let items = self.pl.p_and_split_balanced(tp, a_conj, 8 + n_locals + 3);

        // Update run_eq / ret_ok / ret_val_eq1 / fuel_lt using dummy prev SymState
        let dummy = SymState {
            s_var: handoff.caller_s_var,
            func_idx: handoff.caller_func_idx,
            pc: 0,
            run_eq: handoff.caller_run_eq,
            ret_ok: handoff.caller_ret_ok,
            ret_val_eq1: handoff.caller_ret_val_eq1,
            not_done: items[2],
            func_eq: items[3],
            pc_eq: items[4],
            mem_len_eq: items[5],
            fuel_lt: prev_fuel_lt,
            locals: Vec::new(),
            globals: Vec::new(),
            mem_state: s1_t,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
            last_guards: Vec::new(),
        };
        let (run_eq, ret_ok, ret_val_eq1, fuel_lt) =
            self.update_run_and_fuel(tp, &dummy, items[0], items[1]);

        let mut locals = Vec::with_capacity(n_locals);
        for i in 0..n_locals {
            if i as u32 == dst {
                let l_eq = if let Some(ve) = cal_val_eq {
                    tp.trans(items[8 + i], ve)
                } else {
                    items[8 + i]
                };
                locals.push(l_eq);
            } else {
                locals.push(tp.trans(items[8 + i], handoff.caller_locals_before[i]));
            }
        }
        let g_all = items[8 + n_locals];
        let m8_s1_rcal = items[8 + n_locals + 1];
        let m32_s1_rcal = items[8 + n_locals + 2];

        let mut globals = Vec::with_capacity(self.num_globals);
        for g in 0..self.num_globals {
            let gt = mk_u32(tp.arena_mut(), g as u32);
            let gs1 = self.pl.p_forall_elim(tp, g_all, gt);
            if let Some(Some(ge)) = cal_globals_eqs.get(g) {
                globals.push(tp.trans(gs1, *ge));
            } else {
                globals.push(gs1);
            }
        }

        let st1 = SymState {
            s_var: s1_t,
            func_idx: handoff.caller_func_idx,
            pc: next_pc,
            run_eq,
            ret_ok,
            ret_val_eq1,
            not_done: items[2],
            func_eq: items[3],
            pc_eq: items[4],
            mem_len_eq: items[5],
            fuel_lt,
            locals,
            globals,
            mem_state: handoff.r_cal,
            mem8_eq: Some(m8_s1_rcal),
            mem32_eq: Some(m32_s1_rcal),
            last_store: None,
            last_guards: Vec::new(),
        };
        let goal_th = k(self, tp, st1, g_all, m8_s1_rcal, m32_s1_rcal);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, handoff.after_call, s1_fv, ts, conj_s1, goal_th)
    }

    /// Rewrites `MEM8`/`MEM32` equalities across `s_new == s_old` (`∀a. MEM8 s_new a = MEM8 s_old a`).
    pub fn lift_mem_agree_u32(
        &self,
        tp: &mut TheoryProof<'_>,
        m32_eq: Step,
        addr: TermId,
    ) -> Step {
        self.pl.p_forall_elim(tp, m32_eq, addr)
    }

    /// Proves `VM_DONE (VM_RUN h s)` from `VmRunBasics` clause 0.
    pub fn vm_run_done(&self, tp: &mut TheoryProof<'_>, s: TermId) -> Step {
        self.pl.p_forall_elim_many(tp, self.rb[0], &[self.h_lit, s])
    }

    /// From `eval_eq_ok1 : EVAL_WASM h inp fuel = Ok(1)`, lifts `s0 = VM_INIT h inp fuel`
    /// via `WasmStepRefl(init)` into an initial `SymState` plus `h_m8 : ∀a < len_inp. MEM8 s0 a = GET8 inp a`.
    pub fn step_init_sound(
        &self,
        tp: &mut TheoryProof<'_>,
        module: &DetModule,
        inp: TermId,
        fuel: TermId,
        eval_eq_ok1: Step,
    ) -> (SymState, Step) {
        let cfg = VmMemoryConfig::default();
        let init_lift = lift_detvm_init(module, cfg).expect("lift_detvm_init");
        let init_concl =
            holw_sdk::build_detvm_init_concl_sdk(tp.arena_mut(), self.module_hash, &init_lift).expect("init_concl");
        let init_th = tp.wasm_step_refl(
            self.module_hash,
            init_lift.entry_func,
            u32::MAX,
            u32::MAX,
            init_concl,
        );

        let s0 = mk_vm_init(tp.arena_mut(), self.h_lit, inp, fuel);
        let r0 = mk_vm_run(tp.arena_mut(), self.h_lit, s0);

        // 1. VM_RESULT r0 = Ok(1)
        let ev_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::EvalViaVmRun);
        let ev_eq = self.pl.p_forall_elim_many(tp, ev_ax, &[self.h_lit, inp, fuel]);
        let ev_eq_s = tp.sym(ev_eq);
        let res_eq_ok1 = tp.trans(ev_eq_s, eval_eq_ok1);

        // 2. WASM_IS_OK (VM_RESULT r0)
        let u1 = mk_u32(tp.arena_mut(), 1);
        let tu32 = tp.arena_mut().ty_u32();
        let ok1_lit = admit_bridge_ax(tp, WasmBridgeAxiomKind::OkI32LitEq { v: 1 });
        let ok1_lit_s = tp.sym(ok1_lit);
        let res_eq_out1 = tp.trans(res_eq_ok1, ok1_lit_s);
        let ok_is_ok_gen = admit_bridge_ax(tp, WasmBridgeAxiomKind::OkIsOk);
        let ok_is_ok_1 = tp.inst_term(ok_is_ok_gen, vec![(0, tu32, u1)]);
        let res_eq_out1_s = tp.sym(res_eq_out1);
        let is_ok_ctx = {
            let a = tp.arena_mut();
            let to = a.ty_outcome();
            let v = a.mk_fvar(30, to);
            let p = mk_app1(a, CONST_WASM_IS_OK, v);
            mk_lam(a, 30, to, p)
        };
        let rw_ok = tp.rewrite_ctx(is_ok_ctx, res_eq_out1_s);
        let is_ok_r0 = tp.eq_mp(rw_ok, ok_is_ok_1);

        // 3. VM_RET_OK r0 and VM_RET_VAL r0 = 1
        let done_r0 = self.vm_run_done(tp, s0);
        let rb2_inst = self.pl.p_forall_elim(tp, self.rb[2], r0);
        let rb2 = self.pl.p_imp_elim(tp, rb2_inst, done_r0);
        let imp_ok_eq = self.pl.p_and_l(tp, rb2);
        let imp_nok_nis = self.pl.p_and_r(tp, rb2);

        let ret_ok_t = mk_vm_ret_ok(tp.arena_mut(), r0);
        let ret_ok = {
            let a_ok = tp.assume(ret_ok_t);
            let n_ok_t = tp.arena_mut().mk_not(ret_ok_t);
            let a_nok = tp.assume(n_ok_t);
            let not_is_ok = self.pl.p_imp_elim(tp, imp_nok_nis, a_nok);
            let br_f = self.pl.p_exfalso(tp, not_is_ok, is_ok_r0, ret_ok_t);
            self.pl.p_case_split(tp, ret_ok_t, a_ok, br_f)
        };
        let res_eq_out_v = self.pl.p_imp_elim(tp, imp_ok_eq, ret_ok);
        let res_eq_out_v_s = tp.sym(res_eq_out_v);
        let out_eq = tp.trans(res_eq_out_v_s, res_eq_out1);
        let inj_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::VmOkInj);
        let rval_t = mk_vm_ret_val(tp.arena_mut(), r0);
        let inj_inst = self.pl.p_forall_elim_many(tp, inj_ax, &[rval_t, u1]);
        let ret_val_eq1 = self.pl.p_imp_elim(tp, inj_inst, out_eq);

        // 4. Unpack WasmStepRefl(init) at (inp, fuel) and kill ~init_ok branch!
        let init_inst = self.pl.p_forall_elim_many(tp, init_th, &[inp, fuel]);
        let ok_br = self.pl.p_and_l(tp, init_inst);
        let fail_br = self.pl.p_and_r(tp, init_inst);
        let (init_ok_t, ok_conj_t) = PrimLogic::dest_p_imp(tp.arena(), ok_br.concl);
        let ok_conj = {
            let a_ok = tp.assume(init_ok_t);
            let br_t = self.pl.p_imp_elim(tp, ok_br, a_ok);

            let n_ok_t = tp.arena_mut().mk_not(init_ok_t);
            let a_nok = tp.assume(n_ok_t);
            let fail = self.pl.p_imp_elim(tp, fail_br, a_nok);
            let done_s0 = self.pl.p_and_l(tp, fail);
            let not_ret_s0 = self.pl.p_and_r(tp, fail);
            let rb1_inst = self.pl.p_forall_elim_many(tp, self.rb[1], &[self.h_lit, s0]);
            let run_eq_s0 = self.pl.p_imp_elim(tp, rb1_inst, done_s0);
            let rok_ctx = {
                let a = tp.arena_mut();
                let ts = a.ty_vm_state();
                let v = a.mk_fvar(30, ts);
                let p = mk_vm_ret_ok(a, v);
                mk_lam(a, 30, ts, p)
            };
            let rw_s0 = tp.rewrite_ctx(rok_ctx, run_eq_s0);
            let ret_ok_s0 = tp.eq_mp(rw_s0, ret_ok);
            let br_f = self.pl.p_exfalso(tp, not_ret_s0, ret_ok_s0, ok_conj_t);
            self.pl.p_case_split(tp, init_ok_t, br_t, br_f)
        };

        let n_locals = init_lift.total_locals as usize;
        let n_globals = init_lift.global_inits.len();
        let total = 6 + n_locals + n_globals + 2;
        let items = self.pl.p_and_split_balanced(tp, ok_conj, total);
        let locals = items[6..6 + n_locals].to_vec();
        let globals = items[6 + n_locals..6 + n_locals + n_globals].to_vec();
        let h_m8 = items[6 + n_locals + n_globals];
        let run_eq = tp.refl(r0);

        let st0 = SymState {
            s_var: s0,
            func_idx: init_lift.entry_func,
            pc: 0,
            run_eq,
            ret_ok,
            ret_val_eq1: Some(ret_val_eq1),
            not_done: items[0],
            func_eq: items[1],
            pc_eq: items[2],
            mem_len_eq: items[3],
            fuel_lt: None,
            locals,
            globals,
            mem_state: s0,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
            last_guards: Vec::new(),
        };
        (st0, h_m8)
    }

    /// From `40 <= len_inp`, `len_inp <= 24576`, and `h_m8 : ∀a < len_inp. MEM8 s0 a = GET8 inp a`
    /// where `inp = CONST_PACK_WCHK_INPUT pi phi`, proves:
    /// `(BYTES_LEN inp = (40 + len_phi) + len_pi, VM_MEM32 s0 32 = len_phi, VM_MEM32 s0 36 = len_pi)`.
    pub fn prove_pack_hdr_words(
        &self,
        tp: &mut TheoryProof<'_>,
        pi: TermId,
        phi: TermId,
        s0: TermId,
        le_40_len: Step,
        len_le_24576: Step,
        h_m8: Step,
    ) -> (Step, Step, Step) {
        let tu32 = tp.arena().ty_u32();
        let (inp, len_inp, u0, u1, u2, u3, u32_t, u36_t, u40_t, u24576, u16m, max_i) = {
            let a = tp.arena_mut();
            let inp = mk_c_app2(a, CONST_PACK_WCHK_INPUT, pi, phi);
            let len_inp = mk_bytes_len(a, inp);
            (
                inp,
                len_inp,
                mk_u32(a, 0),
                mk_u32(a, 1),
                mk_u32(a, 2),
                mk_u32(a, 3),
                mk_u32(a, 32),
                mk_u32(a, 36),
                mk_u32(a, 40),
                mk_u32(a, 24_576),
                mk_u32(a, 16 * 1024 * 1024),
                mk_u32(a, 0xFFFF_FFFC),
            )
        };
        let le_24576_16m = self.alu_eval(tp, BlockAluOp::I32LeU, 24_576, 16 * 1024 * 1024);
        let len_le_16m = self.le_trans(tp, len_inp, u24576, u16m, len_le_24576, le_24576_16m);
        let ax_lay = admit_bridge_ax(tp, WasmBridgeAxiomKind::PackWchkInputLayout);
        let lay_inst = self.pl.p_forall_elim_many(tp, ax_lay, &[pi, phi]);
        let lay = self.pl.p_imp_elim(tp, lay_inst, len_le_16m);
        let lays = self.pl.p_and_split(tp, lay, 5);
        let (eq_len, eq_hdr_cl, eq_hdr_ce) = (lays[0], lays[1], lays[2]);

        let ax_b32 = admit_bridge_ax(tp, WasmBridgeAxiomKind::BytesGet32Le);
        let ax_m32 = admit_bridge_ax(tp, WasmBridgeAxiomKind::VmMem32Le);
        let ds = [u0, u1, u2, u3];

        let prove_hdr_word = |tp: &mut TheoryProof<'_>, base_val: u32, addr_t: TermId, eq_hdr: Step| -> Step {
            let mut eqs = [le_40_len; 4];
            for k in 0..4 {
                let d = k as u32;
                let lt_c = self.alu_eval(tp, BlockAluOp::I32LtU, base_val + d, 40);
                let l_kd = mk_u32(tp.arena_mut(), base_val + d);
                let lt_len = self.lt_le_trans(tp, l_kd, u40_t, len_inp, lt_c, le_40_len);
                let (addr_k, lt_k) = if d == 0 {
                    (addr_t, lt_len)
                } else {
                    let eq_d = self.alu_eval(tp, BlockAluOp::I32Add, base_val, d);
                    let eq_d_s = tp.sym(eq_d);
                    let ctx = {
                        let a = tp.arena_mut();
                        let vx = a.mk_fvar(20, tu32);
                        let lt = mk_u32_lt(a, vx, len_inp);
                        mk_lam(a, 20, tu32, lt)
                    };
                    let rw = tp.rewrite_ctx(ctx, eq_d_s);
                    let ak = mk_u32_add(tp.arena_mut(), addr_t, ds[k]);
                    (ak, tp.eq_mp(rw, lt_len))
                };
                let imp_k = self.pl.p_forall_elim(tp, h_m8, addr_k);
                eqs[k] = self.pl.p_imp_elim(tp, imp_k, lt_k);
            }
            let addr_le_max = self.alu_eval(tp, BlockAluOp::I32LeU, base_val, 0xFFFF_FFFC);
            let m32_inst = self.pl.p_forall_elim_many(tp, ax_m32, &[s0, addr_t]);
            let m32_eq = self.pl.p_imp_elim(tp, m32_inst, addr_le_max);
            let b32_inst = self.pl.p_forall_elim_many(tp, ax_b32, &[inp, addr_t]);
            let b32_eq = self.pl.p_imp_elim(tp, b32_inst, addr_le_max);

            let (s8, s16, s24) = {
                let a = tp.arena_mut();
                (mk_u32(a, 8), mk_u32(a, 16), mk_u32(a, 24))
            };
            let shl_head = {
                let a = tp.arena_mut();
                let sc = a.mk_const0(CONST_WASM_STEP);
                let op = mk_u32(a, u32::from(BlockAluOp::I32Shl.opcode_byte()));
                a.mk_app(sc, op)
            };
            let or_head = {
                let a = tp.arena_mut();
                let sc = a.mk_const0(CONST_WASM_STEP);
                let op = mk_u32(a, u32::from(BlockAluOp::I32Or.opcode_byte()));
                a.mk_app(sc, op)
            };
            let r8 = tp.refl(s8);
            let r16 = tp.refl(s16);
            let r24 = tp.refl(s24);
            let p1 = tp.app2_eq(shl_head, eqs[1], r8);
            let p2 = tp.app2_eq(shl_head, eqs[2], r16);
            let p3 = tp.app2_eq(shl_head, eqs[3], r24);
            let lo = tp.app2_eq(or_head, eqs[0], p1);
            let hi = tp.app2_eq(or_head, p2, p3);
            let rhs_eq = tp.app2_eq(or_head, lo, hi);
            let b32_s = tp.sym(b32_eq);
            let t1 = tp.trans(m32_eq, rhs_eq);
            let word_eq = tp.trans(t1, b32_s);
            tp.trans(word_eq, eq_hdr)
        };

        let _ = max_i;
        let mem32_32 = prove_hdr_word(tp, 32, u32_t, eq_hdr_cl);
        let mem32_36 = prove_hdr_word(tp, 36, u36_t, eq_hdr_ce);
        (eq_len, mem32_32, mem32_36)
    }

    /// Unused constant guard for `CONST_VM_DONE` / `CONST_VM_GLOBAL` / `CONST_VM_RET_OK` / `CONST_VM_RET_VAL` / `CONST_VM_RUN`.
    pub fn _keep_imports() {
        let _ = (
            CONST_VM_DONE,
            CONST_VM_GLOBAL,
            CONST_VM_RET_OK,
            CONST_VM_RET_VAL,
            CONST_VM_RUN,
            mk_app2,
        );
    }

    // ========================================================================
    // Forward Symbolic Execution (for `K_1` completeness in `CheckerSimulates`)
    // ========================================================================

    pub fn u64_eval(&self, tp: &mut TheoryProof<'_>, a: u64, b: u64) -> [Step; 3] {
        let ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::U64FuelEval { a, b });
        let s = self.pl.p_and_split(tp, ax, 3);
        [s[0], s[1], s[2]]
    }

    pub fn u64_le_trans(
        &self,
        tp: &mut TheoryProof<'_>,
        a: TermId,
        b: TermId,
        c: TermId,
        ab: Step,
        bc: Step,
    ) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.fl[2], &[a, b, c]);
        let both = self.pl.p_and_intro(tp, ab, bc);
        self.pl.p_imp_elim(tp, inst, both)
    }

    pub fn u64_le_sub_mono(
        &self,
        tp: &mut TheoryProof<'_>,
        a: TermId,
        b: TermId,
        c: TermId,
        ab: Step,
    ) -> Step {
        let inst = self.pl.p_forall_elim_many(tp, self.fl[10], &[a, b, c]);
        self.pl.p_imp_elim(tp, inst, ab)
    }

    /// Rewrites `U64Le a b` along `eq : b = c` -> `U64Le a c`.
    pub fn rw_u64_le_rhs(&self, tp: &mut TheoryProof<'_>, a_t: TermId, le_step: Step, eq: Step) -> Step {
        let tu64 = tp.arena().ty_u64();
        let ctx = {
            let a = tp.arena_mut();
            let v = a.mk_fvar(30, tu64);
            let p = mk_u64_le(a, a_t, v);
            mk_lam(a, 30, tu64, p)
        };
        let rw = tp.rewrite_ctx(ctx, eq);
        tp.eq_mp(rw, le_step)
    }

    /// Rewrites `U64Le a c` along `eq : a = b` -> `U64Le b c`.
    pub fn rw_u64_le_lhs(&self, tp: &mut TheoryProof<'_>, c_t: TermId, le_step: Step, eq: Step) -> Step {
        let tu64 = tp.arena().ty_u64();
        let ctx = {
            let a = tp.arena_mut();
            let v = a.mk_fvar(30, tu64);
            let p = mk_u64_le(a, v, c_t);
            mk_lam(a, 30, tu64, p)
        };
        let rw = tp.rewrite_ctx(ctx, eq);
        tp.eq_mp(rw, le_step)
    }

    /// From `U64Le (U64Add a b) c` + `a <= LIM` + `b <= LIM`, returns `(U64Le b c, U64Le a (U64Sub c b))`.
    pub fn u64_split_add(
        &self,
        tp: &mut TheoryProof<'_>,
        a_t: TermId,
        b_t: TermId,
        c_t: TermId,
        a_lim: Step,
        b_lim: Step,
        ab_le_c: Step,
    ) -> (Step, Step) {
        let inst = self.pl.p_forall_elim_many(tp, self.fl[3], &[a_t, b_t, c_t]);
        let h = self.pl.p_and_many(tp, &[a_lim, b_lim, ab_le_c]);
        let res = self.pl.p_imp_elim(tp, inst, h);
        (self.pl.p_and_l(tp, res), self.pl.p_and_r(tp, res))
    }

    /// Spends a concrete `cost: u64` from `fuel_ge : U64Le (U64Lit(b)) (VM_FUEL s)` (with `b >= cost`),
    /// returning `(U64Le (U64Lit(cost)) (VM_FUEL s), U64Le (U64Lit(b - cost)) (U64Sub (VM_FUEL s) (U64Lit(cost))))`.
    pub fn u64_spend_lit(
        &self,
        tp: &mut TheoryProof<'_>,
        s_var: TermId,
        b: u64,
        cost: u64,
        fuel_ge: Step,
    ) -> (Step, Step) {
        assert!(b >= cost, "u64_spend_lit: budget {b} < cost {cost}");
        let [le_cb, eq_sub, _] = self.u64_eval(tp, cost, b);
        let cost_t = mk_u64(tp.arena_mut(), cost);
        let b_t = mk_u64(tp.arena_mut(), b);
        let fs = mk_vm_fuel(tp.arena_mut(), s_var);
        let cost_le_f = self.u64_le_trans(tp, cost_t, b_t, fs, le_cb, fuel_ge);
        let sub_le = self.u64_le_sub_mono(tp, b_t, fs, cost_t, fuel_ge);
        let fs_sub = mk_u64_sub(tp.arena_mut(), fs, cost_t);
        let rem_le = self.rw_u64_le_lhs(tp, fs_sub, sub_le, eq_sub);
        (cost_le_f, rem_le)
    }

    /// Spends `cost: u64` from `fuel_ge : U64Le (U64Add rem (U64Lit(slack))) (VM_FUEL s)` (with `slack >= cost` and `rem <= 0x1FFF_FFFF_FFFF_FFFF`).
    #[allow(clippy::too_many_arguments)]
    pub fn u64_spend_add_lit(
        &self,
        tp: &mut TheoryProof<'_>,
        s_var: TermId,
        rem_t: TermId,
        rem_le_half: Step,
        slack: u64,
        cost: u64,
        fuel_ge: Step,
    ) -> (Step, Step) {
        assert!(slack >= cost, "u64_spend_add_lit: slack {slack} < cost {cost}");
        let new_slack = slack - cost;
        let cost_t = mk_u64(tp.arena_mut(), cost);
        let ns_t = mk_u64(tp.arena_mut(), new_slack);
        let fs = mk_vm_fuel(tp.arena_mut(), s_var);
        let lim_t = mk_u64(tp.arena_mut(), 0x3FFF_FFFF_FFFF_FFFF);

        let eq_ns_c = if new_slack <= cost {
            let [_, _, eq_add] = self.u64_eval(tp, new_slack, cost);
            eq_add
        } else {
            let [_, _, eq_add] = self.u64_eval(tp, cost, new_slack);
            let comm = self.pl.p_forall_elim_many(tp, self.fl[5], &[ns_t, cost_t]);
            tp.trans(comm, eq_add)
        };
        let add_rem_ctx = {
            let a = tp.arena_mut();
            let tu64 = a.ty_u64();
            let v = a.mk_fvar(30, tu64);
            let p = mk_u64_add(a, rem_t, v);
            mk_lam(a, 30, tu64, p)
        };
        let eq_ns_c_s = tp.sym(eq_ns_c);
        let e1 = tp.rewrite_ctx(add_rem_ctx, eq_ns_c_s);
        let assoc = self.pl.p_forall_elim_many(tp, self.fl[6], &[rem_t, ns_t, cost_t]);
        let assoc_s = tp.sym(assoc);
        let eq_reassoc = tp.trans(e1, assoc_s);
        let le_reassoc = self.rw_u64_le_lhs(tp, fs, fuel_ge, eq_reassoc);

        let half_lim = 0x1FFF_FFFF_FFFF_FFFFu64;
        let half_t = mk_u64(tp.arena_mut(), half_lim);
        let [ns_le_lim, _, _] = self.u64_eval(tp, new_slack, 0x3FFF_FFFF_FFFF_FFFF);
        let [half_le_lim, _, _] = self.u64_eval(tp, half_lim, 0x3FFF_FFFF_FFFF_FFFF);
        let f5_inst = self.pl.p_forall_elim_many(tp, self.fl[4], &[rem_t, half_t, ns_t]);
        let f5_h = self.pl.p_and_many(tp, &[rem_le_half, half_le_lim, ns_le_lim]);
        let rns_le_hns = self.pl.p_imp_elim(tp, f5_inst, f5_h);
        let [_, _, eq_hns] = self.u64_eval(tp, new_slack, half_lim);
        let comm_hns = self.pl.p_forall_elim_many(tp, self.fl[5], &[half_t, ns_t]);
        let eq_hns_ord = tp.trans(comm_hns, eq_hns);
        let rem_ns_t = mk_u64_add(tp.arena_mut(), rem_t, ns_t);
        let rns_le_lit = self.rw_u64_le_rhs(tp, rem_ns_t, rns_le_hns, eq_hns_ord);
        let [hns_le_lim, _, _] = self.u64_eval(tp, half_lim + new_slack, 0x3FFF_FFFF_FFFF_FFFF);
        let hns_lit_t = mk_u64(tp.arena_mut(), half_lim + new_slack);
        let rns_le_lim = self.u64_le_trans(tp, rem_ns_t, hns_lit_t, lim_t, rns_le_lit, hns_le_lim);
        let [cost_le_lim, _, _] = self.u64_eval(tp, cost, 0x3FFF_FFFF_FFFF_FFFF);

        self.u64_split_add(tp, rem_ns_t, cost_t, fs, rns_le_lim, cost_le_lim, le_reassoc)
    }

    /// Initializes forward execution at `s0 = VM_INIT h inp fuel` given `len_le_mem : len_inp <= mem_len`.
    pub fn step_init_fwd(
        &self,
        tp: &mut TheoryProof<'_>,
        module: &DetModule,
        inp: TermId,
        fuel_val: u64,
        len_le_mem: Step,
    ) -> (FwdState, Step, Step) {
        let cfg = VmMemoryConfig::default();
        let init_lift = lift_detvm_init(module, cfg).expect("lift_detvm_init");
        let init_concl =
            holw_sdk::build_detvm_init_concl_sdk(tp.arena_mut(), self.module_hash, &init_lift).expect("init_concl");
        let init_th = tp.wasm_step_refl(
            self.module_hash,
            init_lift.entry_func,
            u32::MAX,
            u32::MAX,
            init_concl,
        );
        let fuel_t = mk_u64(tp.arena_mut(), fuel_val);
        let s0 = mk_vm_init(tp.arena_mut(), self.h_lit, inp, fuel_t);
        let [alloc_le_fuel, eq_rem_fuel, _] = self.u64_eval(tp, init_lift.alloc_fuel, fuel_val);
        let init_ok = self.pl.p_and_intro(tp, alloc_le_fuel, len_le_mem);
        let init_inst = self.pl.p_forall_elim_many(tp, init_th, &[inp, fuel_t]);
        let ok_br = self.pl.p_and_l(tp, init_inst);
        let ok_conj = self.pl.p_imp_elim(tp, ok_br, init_ok);

        let n_locals = init_lift.total_locals as usize;
        let n_globals = init_lift.global_inits.len();
        let items = self.pl.p_and_split_balanced(tp, ok_conj, 6 + n_locals + n_globals + 2);

        let rem_val = fuel_val - init_lift.alloc_fuel;
        let fuel_eq_lit = tp.trans(items[5], eq_rem_fuel);
        let rem_t = mk_u64(tp.arena_mut(), rem_val);
        let refl_rem = self.pl.p_forall_elim(tp, self.fl[0], rem_t);
        let fuel_eq_lit_s = tp.sym(fuel_eq_lit);
        let fuel_ge = self.rw_u64_le_rhs(tp, rem_t, refl_rem, fuel_eq_lit_s);

        let run_s0 = mk_vm_run(tp.arena_mut(), self.h_lit, s0);
        let st0 = FwdState {
            s_var: s0,
            func_idx: init_lift.entry_func,
            pc: 0,
            run_eq: tp.refl(run_s0),
            not_done: items[0],
            func_eq: items[1],
            pc_eq: items[2],
            mem_len_eq: items[3],
            cd_eq: items[4],
            fuel_ge,
            locals: items[6..6 + n_locals].to_vec(),
            globals: items[6 + n_locals..6 + n_locals + n_globals].to_vec(),
            mem_state: s0,
            mem8_eq: None,
            mem32_eq: None,
            last_store: None,
        };
        let h_m8 = items[6 + n_locals + n_globals];
        let h_tail = items[6 + n_locals + n_globals + 1];
        (st0, h_m8, h_tail)
    }

    fn fire_block_fwd(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &FwdState,
        cost_le_fuel: Step,
        mem_guards: &[Step],
        cd_lt_255: Option<Step>,
    ) -> (Step, Vec<Step>, DetVmBlockLift) {
        let (blk_th, lift) = self.refl_block(tp, st.func_idx, st.pc);
        let node_eqs = self.eval_lift_nodes_raw(
            tp,
            &lift,
            st.s_var,
            &st.locals,
            &st.globals,
            st.mem8_eq,
            st.mem32_eq,
        );
        let pre = self.pl.p_and_many_balanced(tp, &[st.not_done, st.func_eq, st.pc_eq, st.mem_len_eq]);
        let inst = self.pl.p_forall_elim(tp, blk_th, st.s_var);
        let both = self.pl.p_imp_elim(tp, inst, pre);
        let ok_imp = self.pl.p_and_l(tp, both);

        let tu32 = tp.arena().ty_u32();
        let mut g_steps = Vec::with_capacity(2 + lift.guards.len());
        g_steps.push(cost_le_fuel);
        assert_eq!(
            mem_guards.len(),
            lift.guards.len(),
            "mem_guards count mismatch at f{}@{}",
            st.func_idx,
            st.pc
        );
        for (g, &mg) in lift.guards.iter().zip(mem_guards.iter()) {
            let lim_t = mk_u32(tp.arena_mut(), g.limit);
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, tu32);
                let p = mk_u32_le(a, v, lim_t);
                mk_lam(a, 30, tu32, p)
            };
            let ne_s = tp.sym(node_eqs[g.base]);
            let rw = tp.rewrite_ctx(ctx, ne_s);
            g_steps.push(tp.eq_mp(rw, mg));
        }
        if matches!(lift.term, VmBlockTerm::Call { .. }) {
            let cd_lt = cd_lt_255.expect("cd_lt_255 required for Call block");
            let u255 = mk_u32(tp.arena_mut(), 255);
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, tu32);
                let p = mk_u32_lt(a, v, u255);
                mk_lam(a, 30, tu32, p)
            };
            let cd_s = tp.sym(st.cd_eq);
            let rw = tp.rewrite_ctx(ctx, cd_s);
            g_steps.push(tp.eq_mp(rw, cd_lt));
        }
        let guards_ok = self.pl.p_and_many_balanced(tp, &g_steps);
        let post_ok = self.pl.p_imp_elim(tp, ok_imp, guards_ok);
        (post_ok, node_eqs, lift)
    }

    fn compose_mem_eqs_fwd(
        &self,
        tp: &mut TheoryProof<'_>,
        prev: &FwdState,
        m8_new_prev: Step,
        m32_new_prev: Step,
    ) -> (TermId, Option<Step>, Option<Step>) {
        let tu32 = tp.arena().ty_u32();
        match (prev.mem8_eq, prev.mem32_eq) {
            (Some(pm8), Some(pm32)) => {
                let va = tp.arena_mut().mk_fvar(31, tu32);
                let e8a = self.pl.p_forall_elim(tp, m8_new_prev, va);
                let e8b = self.pl.p_forall_elim(tp, pm8, va);
                let t8 = tp.trans(e8a, e8b);
                let new_m8 = self.pl.p_forall_intro(tp, 31, tu32, t8);
                let e32a = self.pl.p_forall_elim(tp, m32_new_prev, va);
                let e32b = self.pl.p_forall_elim(tp, pm32, va);
                let t32 = tp.trans(e32a, e32b);
                let new_m32 = self.pl.p_forall_intro(tp, 31, tu32, t32);
                (prev.mem_state, Some(new_m8), Some(new_m32))
            }
            _ => (prev.s_var, Some(m8_new_prev), Some(m32_new_prev)),
        }
    }

    /// Forward-steps a `Jump` block in CPS style.
    #[allow(clippy::too_many_arguments)]
    pub fn step_jump_fwd<F>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &FwdState,
        cost_le_fuel: Step,
        new_fuel_ge_sub: Step,
        mem_guards: &[Step],
        k: F,
    ) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, FwdState) -> Step,
    {
        let (post_ex, node_eqs, lift) = self.fire_block_fwd(tp, st, cost_le_fuel, mem_guards, None);
        let VmBlockTerm::Jump { target_pc } = lift.term else {
            panic!("step_jump_fwd called on non-Jump f{}@{}", st.func_idx, st.pc);
        };
        let s1_fv = self.fresh_fv();
        let (s1_t, conj_s1) = Self::dest_exists_body_at(tp, post_ex, s1_fv);
        let a_conj = tp.assume(conj_s1);
        let n_locals = lift.locals.len();
        let n_globals = lift.globals.len();
        let n_mem = if lift.mem_write.is_some() { 3 } else { 2 };
        let items = self.pl.p_and_split_balanced(tp, a_conj, 8 + n_locals + n_globals + n_mem);

        let run_eq = tp.trans(st.run_eq, items[0]);
        let cd_eq = tp.trans(items[6], st.cd_eq);
        let budget_t = {
            let TermKind::App(f1, _) = *tp.arena().terms.get(new_fuel_ge_sub.concl).expect("u64_le app") else {
                panic!("expected u64_le");
            };
            let TermKind::App(_, bt) = *tp.arena().terms.get(f1).expect("u64_le app1") else {
                panic!("expected u64_le arg0");
            };
            bt
        };
        let fl1_s = tp.sym(items[7]);
        let fuel_ge = self.rw_u64_le_rhs(tp, budget_t, new_fuel_ge_sub, fl1_s);

        let mut locals = Vec::with_capacity(n_locals);
        for (i, &nid) in lift.locals.iter().enumerate() {
            locals.push(tp.trans(items[8 + i], node_eqs[nid]));
        }
        let mut globals = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals.push(tp.trans(items[8 + n_locals + g], node_eqs[nid]));
        }
        let mbase = 8 + n_locals + n_globals;
        let (mem_state, mem8_eq, mem32_eq, last_store) = match lift.mem_write {
            None => {
                let (ms, m8, m32) = self.compose_mem_eqs_fwd(tp, st, items[mbase], items[mbase + 1]);
                (ms, m8, m32, None)
            }
            Some(w) => {
                let si = self.build_store_info(
                    tp,
                    st.s_var,
                    w,
                    &node_eqs,
                    items[mbase],
                    items[mbase + 1],
                    items[mbase + 2],
                );
                (s1_t, None, None, Some(si))
            }
        };
        let st1 = FwdState {
            s_var: s1_t,
            func_idx: st.func_idx,
            pc: target_pc,
            run_eq,
            not_done: items[2],
            func_eq: items[3],
            pc_eq: items[4],
            mem_len_eq: items[5],
            cd_eq,
            fuel_ge,
            locals,
            globals,
            mem_state,
            mem8_eq,
            mem32_eq,
            last_store,
        };
        let goal_th = k(self, tp, st1);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, post_ex, s1_fv, ts, conj_s1, goal_th)
    }

    /// Forward-steps a `Branch` block when the branch direction is statically proved.
    #[allow(clippy::too_many_arguments)]
    pub fn step_branch_known_fwd<F>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &FwdState,
        cost_le_fuel: Step,
        new_fuel_ge_sub: Step,
        mem_guards: &[Step],
        is_taken: bool,
        cond_fact: Step,
        k: F,
    ) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, FwdState) -> Step,
    {
        let (post_ex, node_eqs, lift) = self.fire_block_fwd(tp, st, cost_le_fuel, mem_guards, None);
        let VmBlockTerm::Branch {
            cond,
            taken_pc,
            fallthrough_pc,
        } = lift.term
        else {
            panic!("step_branch_known_fwd called on non-Branch f{}@{}", st.func_idx, st.pc);
        };
        let cond_eq = node_eqs[cond];
        let (_, raw_cond, _) = tp.arena().dest_eq(cond_eq.concl).expect("cond_eq");
        let s1_fv = self.fresh_fv();
        let (s1_t, conj_s1) = Self::dest_exists_body_at(tp, post_ex, s1_fv);
        let a_conj = tp.assume(conj_s1);

        let n_locals = lift.locals.len();
        let n_globals = lift.globals.len();
        let n_mem = if lift.mem_write.is_some() { 3 } else { 2 };
        let items = self.pl.p_and_split_balanced(tp, a_conj, 9 + n_locals + n_globals + n_mem);

        let run_eq = tp.trans(st.run_eq, items[0]);
        let cd_eq = tp.trans(items[7], st.cd_eq);
        let budget_t = {
            let TermKind::App(f1, _) = *tp.arena().terms.get(new_fuel_ge_sub.concl).expect("u64_le app") else {
                panic!("expected u64_le");
            };
            let TermKind::App(_, bt) = *tp.arena().terms.get(f1).expect("u64_le app1") else {
                panic!("expected u64_le arg0");
            };
            bt
        };
        let fl1_s = tp.sym(items[8]);
        let fuel_ge = self.rw_u64_le_rhs(tp, budget_t, new_fuel_ge_sub, fl1_s);

        let mut locals = Vec::with_capacity(n_locals);
        for (i, &nid) in lift.locals.iter().enumerate() {
            locals.push(tp.trans(items[9 + i], node_eqs[nid]));
        }
        let mut globals = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals.push(tp.trans(items[9 + n_locals + g], node_eqs[nid]));
        }
        let mbase = 9 + n_locals + n_globals;
        let (mem_state, mem8_eq, mem32_eq, last_store) = match lift.mem_write {
            None => {
                let (ms, m8, m32) = self.compose_mem_eqs_fwd(tp, st, items[mbase], items[mbase + 1]);
                (ms, m8, m32, None)
            }
            Some(w) => {
                let si = self.build_store_info(
                    tp,
                    st.s_var,
                    w,
                    &node_eqs,
                    items[mbase],
                    items[mbase + 1],
                    items[mbase + 2],
                );
                (s1_t, None, None, Some(si))
            }
        };
        let (next_pc, pc_eq) = if !is_taken {
            let raw_eq0 = tp.trans(cond_eq, cond_fact);
            (fallthrough_pc, self.pl.p_imp_elim(tp, items[5], raw_eq0))
        } else {
            let tu32 = tp.arena().ty_u32();
            let z0 = mk_u32(tp.arena_mut(), 0);
            let raw_eq0_t = tp.arena_mut().mk_eq_typed(tu32, raw_cond, z0);
            let a_r0 = tp.assume(raw_eq0_t);
            let ce_s = tp.sym(cond_eq);
            let s_eq0 = tp.trans(ce_s, a_r0);
            let cf = self.pl.p_not_elim(tp, cond_fact, s_eq0);
            let raw_ne0 = self.pl.p_not_intro(tp, raw_eq0_t, cf);
            (taken_pc, self.pl.p_imp_elim(tp, items[4], raw_ne0))
        };
        let st1 = FwdState {
            s_var: s1_t,
            func_idx: st.func_idx,
            pc: next_pc,
            run_eq,
            not_done: items[2],
            func_eq: items[3],
            pc_eq,
            mem_len_eq: items[6],
            cd_eq,
            fuel_ge,
            locals,
            globals,
            mem_state,
            mem8_eq,
            mem32_eq,
            last_store,
        };
        let goal_th = k(self, tp, st1);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, post_ex, s1_fv, ts, conj_s1, goal_th)
    }

    /// Forward-steps a `Return` block, producing `FwdReturnInfo` about `VM_RUN h s_root`.
    pub fn step_return_fwd(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &FwdState,
        cost_le_fuel: Step,
        new_fuel_ge_sub: Step,
        mem_guards: &[Step],
    ) -> FwdReturnInfo {
        let (post_ok, node_eqs, lift) = self.fire_block_fwd(tp, st, cost_le_fuel, mem_guards, None);
        let VmBlockTerm::Return { val } = lift.term else {
            panic!("step_return_fwd called on non-Return f{}@{}", st.func_idx, st.pc);
        };
        let n_globals = lift.globals.len();
        let n_mem = if lift.mem_write.is_some() { 3 } else { 2 };
        let items = self.pl.p_and_split_balanced(tp, post_ok, 6 + n_globals + n_mem);

        let ts = tp.arena().ty_vm_state();
        let run_eq_s = tp.sym(st.run_eq);
        let ret_ok_root = {
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let p = mk_vm_ret_ok(a, v);
                mk_lam(a, 30, ts, p)
            };
            let rw = tp.rewrite_ctx(ctx, run_eq_s);
            tp.eq_mp(rw, items[1])
        };
        let val_eq_s = tp.trans(items[2], node_eqs[val]);
        let val_eq_root = {
            let tu32 = tp.arena().ty_u32();
            let (_, _, sv) = tp.arena().dest_eq(val_eq_s.concl).expect("val_eq_s");
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let rv = mk_vm_ret_val(a, v);
                let e = a.mk_eq_typed(tu32, rv, sv);
                mk_lam(a, 30, ts, e)
            };
            let rw = tp.rewrite_ctx(ctx, run_eq_s);
            tp.eq_mp(rw, val_eq_s)
        };
        let budget_t = {
            let TermKind::App(f1, _) = *tp.arena().terms.get(new_fuel_ge_sub.concl).expect("u64_le app") else {
                panic!("expected u64_le");
            };
            let TermKind::App(_, bt) = *tp.arena().terms.get(f1).expect("u64_le app1") else {
                panic!("expected u64_le arg0");
            };
            bt
        };
        let flr_s = tp.sym(items[5]);
        let fuel_ge_s = self.rw_u64_le_rhs(tp, budget_t, new_fuel_ge_sub, flr_s);
        let fuel_ge_root = {
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let fv = mk_vm_fuel(a, v);
                let p = mk_u64_le(a, budget_t, fv);
                mk_lam(a, 30, ts, p)
            };
            let rw = tp.rewrite_ctx(ctx, run_eq_s);
            tp.eq_mp(rw, fuel_ge_s)
        };
        let mut globals = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            let ge_s = tp.trans(items[6 + g], node_eqs[nid]);
            let (_, _, gv) = tp.arena().dest_eq(ge_s.concl).expect("ge_s");
            let tu32 = tp.arena().ty_u32();
            let gt = mk_u32(tp.arena_mut(), g as u32);
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, ts);
                let gl = mk_c_app2(a, CONST_VM_GLOBAL, v, gt);
                let e = a.mk_eq_typed(tu32, gl, gv);
                mk_lam(a, 30, ts, e)
            };
            let rw = tp.rewrite_ctx(ctx, run_eq_s);
            globals.push(tp.eq_mp(rw, ge_s));
        }
        let mbase = 6 + n_globals;
        let run_s = mk_vm_run(tp.arena_mut(), self.h_lit, st.s_var);
        let (mem8_eq, mem32_eq, last_store) = match lift.mem_write {
            None => {
                let (_, m8, m32) = self.compose_mem_eqs_fwd(tp, st, items[mbase], items[mbase + 1]);
                (m8, m32, None)
            }
            Some(w) => {
                let si = self.build_store_info(
                    tp,
                    st.s_var,
                    w,
                    &node_eqs,
                    items[mbase],
                    items[mbase + 1],
                    items[mbase + 2],
                );
                (None, None, Some(si))
            }
        };
        FwdReturnInfo {
            run_s,
            run_eq: st.run_eq,
            ret_ok_root,
            val_eq_root,
            fuel_ge_root,
            globals,
            mem8_eq,
            mem32_eq,
            last_store,
        }
    }

    /// Forward-steps a `Call` block in CPS style.
    #[allow(clippy::too_many_arguments)]
    pub fn step_call_fwd<F>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        st: &FwdState,
        cost_le_fuel: Step,
        new_fuel_ge_sub: Step,
        mem_guards: &[Step],
        cd_lt_255: Step,
        k: F,
    ) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, FwdCallHandoff) -> Step,
    {
        let (post_ex, node_eqs, lift) =
            self.fire_block_fwd(tp, st, cost_le_fuel, mem_guards, Some(cd_lt_255));
        let VmBlockTerm::Call {
            callee_idx,
            callee_extra_locals,
            ref args,
            ref post,
        } = lift.term
        else {
            panic!("step_call_fwd called on non-Call f{}@{}", st.func_idx, st.pc);
        };
        let post = post.clone();
        let n_cal_locals = args.len() + (callee_extra_locals as usize);
        let n_globals = lift.globals.len();
        let scal_fv = self.fresh_fv();
        let (s_cal, conj_cal) = Self::dest_exists_body_at(tp, post_ex, scal_fv);
        let a_conj = tp.assume(conj_cal);
        let total = 7 + n_cal_locals + n_globals + 2 + 3;
        let items = self.pl.p_and_split_balanced(tp, a_conj, total);

        let r_cal = mk_vm_run(tp.arena_mut(), self.h_lit, s_cal);
        let cd_eq_cal = {
            let tu32 = tp.arena().ty_u32();
            let u1 = mk_u32(tp.arena_mut(), 1);
            let ctx = {
                let a = tp.arena_mut();
                let v = a.mk_fvar(30, tu32);
                let p = mk_u32_add(a, v, u1);
                mk_lam(a, 30, tu32, p)
            };
            let rw = tp.rewrite_ctx(ctx, st.cd_eq);
            tp.trans(items[5], rw)
        };
        let budget_t = {
            let TermKind::App(f1, _) = *tp.arena().terms.get(new_fuel_ge_sub.concl).expect("u64_le app") else {
                panic!("expected u64_le");
            };
            let TermKind::App(_, bt) = *tp.arena().terms.get(f1).expect("u64_le app1") else {
                panic!("expected u64_le arg0");
            };
            bt
        };
        let fl_cal_s = tp.sym(items[6]);
        let fuel_ge_cal = self.rw_u64_le_rhs(tp, budget_t, new_fuel_ge_sub, fl_cal_s);

        let mut locals_cal = Vec::with_capacity(n_cal_locals);
        for (i, &nid) in args.iter().enumerate() {
            locals_cal.push(tp.trans(items[7 + i], node_eqs[nid]));
        }
        for j in 0..callee_extra_locals as usize {
            locals_cal.push(items[7 + args.len() + j]);
        }
        let mut globals_cal = Vec::with_capacity(n_globals);
        for (g, &nid) in lift.globals.iter().enumerate() {
            globals_cal.push(tp.trans(items[7 + n_cal_locals + g], node_eqs[nid]));
        }
        let mbase = 7 + n_cal_locals + n_globals;
        let (mem_state_cal, m8_opt, m32_opt) =
            self.compose_mem_eqs_fwd(tp, st, items[mbase], items[mbase + 1]);
        let mem8_eq_cal = m8_opt.expect("m8_cal");
        let mem32_eq_cal = m32_opt.expect("m32_cal");
        let imp_ok_after = items[mbase + 4];

        let mut caller_locals_before = Vec::with_capacity(lift.locals.len());
        for &nid in &lift.locals {
            caller_locals_before.push(node_eqs[nid]);
        }
        let handoff = FwdCallHandoff {
            callee_idx,
            s_cal,
            r_cal,
            not_done_cal: items[1],
            func_eq_cal: items[2],
            pc_eq_cal: items[3],
            mem_len_eq_cal: items[4],
            cd_eq_cal,
            fuel_ge_cal,
            locals_cal,
            globals_cal,
            mem_state_cal,
            mem8_eq_cal,
            mem32_eq_cal,
            imp_ok_after,
            post,
            caller_locals_before,
            caller_s_var: st.s_var,
            caller_func_idx: st.func_idx,
            caller_run_eq: st.run_eq,
            caller_cd_eq: st.cd_eq,
        };
        let goal_th = k(self, tp, handoff);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, post_ex, scal_fv, ts, conj_cal, goal_th)
    }

    /// Resumes forward execution after a `CallPost::LocalSet` call returns `cal_ret_ok` with `post_fuel_ok : 1 <= VM_FUEL r_cal`
    /// and `new_fuel_ge_sub : budget <= VM_FUEL r_cal - 1`.
    #[allow(clippy::too_many_arguments)]
    pub fn resume_after_call_fwd<F>(
        &mut self,
        tp: &mut TheoryProof<'_>,
        handoff: &FwdCallHandoff,
        cal_ret_ok: Step,
        post_fuel_ok: Step,
        new_fuel_ge_sub: Step,
        cal_val_eq: Option<Step>,
        cal_globals_eqs: &[Option<Step>],
        k: F,
    ) -> Step
    where
        F: FnOnce(&mut Self, &mut TheoryProof<'_>, FwdState, Step, Step, Step) -> Step,
    {
        let CallPost::LocalSet { dst, next_pc } = handoff.post else {
            panic!("resume_after_call_fwd called on CallPost::Return");
        };
        let ok_and_f = self.pl.p_and_intro(tp, cal_ret_ok, post_fuel_ok);
        let after_call = self.pl.p_imp_elim(tp, handoff.imp_ok_after, ok_and_f);

        let s1_fv = self.fresh_fv();
        let (s1_t, conj_s1) = Self::dest_exists_body_at(tp, after_call, s1_fv);
        let a_conj = tp.assume(conj_s1);
        let n_locals = handoff.caller_locals_before.len();
        let items = self.pl.p_and_split_balanced(tp, a_conj, 8 + n_locals + 3);

        let run_eq = tp.trans(handoff.caller_run_eq, items[0]);
        let cd_eq = tp.trans(items[6], handoff.caller_cd_eq);
        let budget_t = {
            let TermKind::App(f1, _) = *tp.arena().terms.get(new_fuel_ge_sub.concl).expect("u64_le app") else {
                panic!("expected u64_le");
            };
            let TermKind::App(_, bt) = *tp.arena().terms.get(f1).expect("u64_le app1") else {
                panic!("expected u64_le arg0");
            };
            bt
        };
        let fl1_s = tp.sym(items[7]);
        let fuel_ge = self.rw_u64_le_rhs(tp, budget_t, new_fuel_ge_sub, fl1_s);

        let mut locals = Vec::with_capacity(n_locals);
        for i in 0..n_locals {
            if i as u32 == dst {
                let l_eq = if let Some(ve) = cal_val_eq {
                    tp.trans(items[8 + i], ve)
                } else {
                    items[8 + i]
                };
                locals.push(l_eq);
            } else {
                locals.push(tp.trans(items[8 + i], handoff.caller_locals_before[i]));
            }
        }
        let g_all = items[8 + n_locals];
        let m8_s1_rcal = items[8 + n_locals + 1];
        let m32_s1_rcal = items[8 + n_locals + 2];

        let mut globals = Vec::with_capacity(self.num_globals);
        for g in 0..self.num_globals {
            let gt = mk_u32(tp.arena_mut(), g as u32);
            let gs1 = self.pl.p_forall_elim(tp, g_all, gt);
            if let Some(Some(ge)) = cal_globals_eqs.get(g) {
                globals.push(tp.trans(gs1, *ge));
            } else {
                globals.push(gs1);
            }
        }
        let st1 = FwdState {
            s_var: s1_t,
            func_idx: handoff.caller_func_idx,
            pc: next_pc,
            run_eq,
            not_done: items[2],
            func_eq: items[3],
            pc_eq: items[4],
            mem_len_eq: items[5],
            cd_eq,
            fuel_ge,
            locals,
            globals,
            mem_state: handoff.r_cal,
            mem8_eq: Some(m8_s1_rcal),
            mem32_eq: Some(m32_s1_rcal),
            last_store: None,
        };
        let goal_th = k(self, tp, st1, g_all, m8_s1_rcal, m32_s1_rcal);
        let ts = tp.arena().ty_vm_state();
        self.pl.p_exists_elim(tp, after_call, s1_fv, ts, conj_s1, goal_th)
    }
}

/// Symbolic state handle during forward completeness verification of a `DetWasm` function.
#[derive(Clone)]
pub struct FwdState {
    pub s_var: TermId,
    pub func_idx: u32,
    pub pc: u32,
    /// `⊢ VM_RUN h s_root = VM_RUN h s_var`
    pub run_eq: Step,
    pub not_done: Step,
    pub func_eq: Step,
    pub pc_eq: Step,
    pub mem_len_eq: Step,
    pub cd_eq: Step,
    /// `⊢ U64Le budget (VM_FUEL s_var)`
    pub fuel_ge: Step,
    pub locals: Vec<Step>,
    pub globals: Vec<Step>,
    pub mem_state: TermId,
    pub mem8_eq: Option<Step>,
    pub mem32_eq: Option<Step>,
    pub last_store: Option<StoreInfo>,
}

/// Forward return result about `VM_RUN h s_root`.
#[derive(Clone)]
pub struct FwdReturnInfo {
    pub run_s: TermId,
    pub run_eq: Step,
    pub ret_ok_root: Step,
    pub val_eq_root: Step,
    pub fuel_ge_root: Step,
    pub globals: Vec<Step>,
    pub mem8_eq: Option<Step>,
    pub mem32_eq: Option<Step>,
    pub last_store: Option<StoreInfo>,
}

/// Forward call handoff bundle yielded to the callee-spec callback in `step_call_fwd`.
#[derive(Clone)]
pub struct FwdCallHandoff {
    pub callee_idx: u32,
    pub s_cal: TermId,
    pub r_cal: TermId,
    pub not_done_cal: Step,
    pub func_eq_cal: Step,
    pub pc_eq_cal: Step,
    pub mem_len_eq_cal: Step,
    pub cd_eq_cal: Step,
    pub fuel_ge_cal: Step,
    pub locals_cal: Vec<Step>,
    pub globals_cal: Vec<Step>,
    pub mem_state_cal: TermId,
    pub mem8_eq_cal: Step,
    pub mem32_eq_cal: Step,
    pub imp_ok_after: Step,
    pub post: CallPost,
    pub caller_locals_before: Vec<Step>,
    pub caller_s_var: TermId,
    pub caller_func_idx: u32,
    pub caller_run_eq: Step,
    pub caller_cd_eq: Step,
}
