use holw_core::hol::{
    FoundationalAxiomKind, HolArena, HolError, ProofOp, TermId, TermKind, TypeId,
    CONST_ENCODE_I32_LE, CONST_EQ, CONST_EVAL_WASM, CONST_OUTCOME_OK_I32, CONST_PACK_WCHK_INPUT,
    CONST_WASM_BYTES, CONST_WASM_IS_OK,
};
use holw_core::holb::encode_holb;
use holw_core::sha256::Hash;
use crate::detwasm::VmOutcome;

pub const C_TRUE: u32 = 100;
pub const C_AND: u32 = 101;
pub const C_IMP: u32 = 102;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreludeRefs {
    pub true_def: Hash,
    pub truth: Hash,
    pub and_def: Hash,
    pub imp_def: Hash,
    pub imp_true: Hash,
}

pub fn mk_c_true(arena: &mut HolArena) -> TermId {
    arena.mk_const(C_TRUE, Vec::new())
}

pub fn mk_c_and_const(arena: &mut HolArena) -> TermId {
    arena.mk_const(C_AND, Vec::new())
}

pub fn mk_c_imp_const(arena: &mut HolArena) -> TermId {
    arena.mk_const(C_IMP, Vec::new())
}

pub fn mk_c_and(arena: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c_and = mk_c_and_const(arena);
    let ap = arena.mk_app(c_and, p);
    arena.mk_app(ap, q)
}

pub fn mk_c_imp(arena: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c_imp = mk_c_imp_const(arena);
    let ip = arena.mk_app(c_imp, p);
    arena.mk_app(ip, q)
}

pub fn mk_conj_list(arena: &mut HolArena, terms: &[TermId]) -> Result<TermId, HolError> {
    let Some((&last, init)) = terms.split_last() else {
        return Err(HolError::EmptyProof);
    };
    let mut acc = last;
    for &t in init.iter().rev() {
        acc = mk_c_and(arena, t, acc);
    }
    Ok(acc)
}

pub fn mk_and_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    let c_true = mk_c_true(arena);
    let p = arena.mk_bvar(2, b);
    let q = arena.mk_bvar(1, b);
    let f = arena.mk_bvar(0, bbb);
    let fp = arena.mk_app(f, p);
    let fpq = arena.mk_app(fp, q);
    let lhs = arena.mk_abs(bbb, fpq);
    let ft = arena.mk_app(f, c_true);
    let ftt = arena.mk_app(ft, c_true);
    let rhs = arena.mk_abs(bbb, ftt);
    let pty = arena.ty_fun(bbb, b);
    let eq = arena.mk_eq_typed(pty, lhs, rhs);
    let abs_q = arena.mk_abs(b, eq);
    arena.mk_abs(b, abs_q)
}

fn mk_and_body_applied_p(arena: &mut HolArena, p: TermId) -> TermId {
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    let c_true = mk_c_true(arena);
    let q = arena.mk_bvar(1, b);
    let f = arena.mk_bvar(0, bbb);
    let fp = arena.mk_app(f, p);
    let fpq = arena.mk_app(fp, q);
    let lhs = arena.mk_abs(bbb, fpq);
    let ft = arena.mk_app(f, c_true);
    let ftt = arena.mk_app(ft, c_true);
    let rhs = arena.mk_abs(bbb, ftt);
    let pty = arena.ty_fun(bbb, b);
    let eq = arena.mk_eq_typed(pty, lhs, rhs);
    arena.mk_abs(b, eq)
}

fn mk_and_expanded_sides(arena: &mut HolArena, truth_term: TermId, p: TermId, q: TermId) -> (TermId, TermId) {
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    let f = arena.mk_bvar(0, bbb);
    let fp = arena.mk_app(f, p);
    let fpq = arena.mk_app(fp, q);
    let lhs = arena.mk_abs(bbb, fpq);
    let ft = arena.mk_app(f, truth_term);
    let ftt = arena.mk_app(ft, truth_term);
    let rhs = arena.mk_abs(bbb, ftt);
    (lhs, rhs)
}

pub fn mk_imp_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let c_and = mk_c_and_const(arena);
    let p = arena.mk_bvar(1, b);
    let q = arena.mk_bvar(0, b);
    let ap = arena.mk_app(c_and, p);
    let apq = arena.mk_app(ap, q);
    let eq = arena.mk_eq_typed(b, apq, p);
    let abs_q = arena.mk_abs(b, eq);
    arena.mk_abs(b, abs_q)
}

pub fn mk_le32_input(arena: &mut HolArena, x: u32) -> TermId {
    arena.intern_bytes(&x.to_le_bytes())
}

pub fn mk_encode_i32_le_term(arena: &mut HolArena, x: TermId) -> TermId {
    let c = arena.mk_const0(CONST_ENCODE_I32_LE);
    arena.mk_app(c, x)
}

pub fn mk_outcome_ok_i32_term(arena: &mut HolArena, y: TermId) -> TermId {
    let c = arena.mk_const0(CONST_OUTCOME_OK_I32);
    arena.mk_app(c, y)
}

pub fn mk_wasm_is_ok_term(arena: &mut HolArena, out: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_IS_OK);
    arena.mk_app(c, out)
}

pub fn mk_pack_wchk_input_term(arena: &mut HolArena, pi: TermId, phi: TermId) -> TermId {
    let c = arena.mk_const0(CONST_PACK_WCHK_INPUT);
    let a1 = arena.mk_app(c, pi);
    arena.mk_app(a1, phi)
}

pub fn mk_wasm_bytes_term(arena: &mut HolArena, module_term: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_BYTES);
    arena.mk_app(c, module_term)
}

pub fn mk_eval_wasm_term(
    arena: &mut HolArena,
    module_term: TermId,
    input_term: TermId,
    fuel_term: TermId,
) -> TermId {
    let eval_c = arena.mk_const0(CONST_EVAL_WASM);
    let a1 = arena.mk_app(eval_c, module_term);
    let a2 = arena.mk_app(a1, input_term);
    arena.mk_app(a2, fuel_term)
}

/// Temporary PR-50 Step 1 bridge converting `holw_sdk::detwasm` outcome/trap values
/// to/from `holw_core::hol::TermKind::OutcomeLit` until `core/src/hol.rs` retires
/// `OutcomeLit` in PR-50 Step 1 (`kernel`).
mod core_outcome_bridge {
    use crate::detwasm::{Trap, Val, VmOutcome};
    use holw_core::wasm as core_wasm;

    pub fn to_core_val(v: Val) -> core_wasm::Val {
        match v {
            Val::I32(x) => core_wasm::Val::I32(x),
            Val::I64(x) => core_wasm::Val::I64(x),
            Val::V128(x) => core_wasm::Val::V128(x),
        }
    }

    pub fn from_core_val(v: core_wasm::Val) -> Val {
        match v {
            core_wasm::Val::I32(x) => Val::I32(x),
            core_wasm::Val::I64(x) => Val::I64(x),
            core_wasm::Val::V128(x) => Val::V128(x),
        }
    }

    pub fn to_core_trap(t: Trap) -> core_wasm::Trap {
        match t {
            Trap::Unreachable => core_wasm::Trap::Unreachable,
            Trap::OutOfFuel => core_wasm::Trap::OutOfFuel,
            Trap::StackUnderflow => core_wasm::Trap::StackUnderflow,
            Trap::TypeMismatch => core_wasm::Trap::TypeMismatch,
            Trap::BadLocal => core_wasm::Trap::BadLocal,
            Trap::BadGlobal => core_wasm::Trap::BadGlobal,
            Trap::BadFunc => core_wasm::Trap::BadFunc,
            Trap::BadIndirectCall => core_wasm::Trap::BadIndirectCall,
            Trap::OutOfBounds => core_wasm::Trap::OutOfBounds,
            Trap::DivByZero => core_wasm::Trap::DivByZero,
            Trap::IntOverflow => core_wasm::Trap::IntOverflow,
            Trap::CallDepthExceeded => core_wasm::Trap::CallDepthExceeded,
        }
    }

    pub fn from_core_trap(t: core_wasm::Trap) -> Trap {
        match t {
            core_wasm::Trap::Unreachable => Trap::Unreachable,
            core_wasm::Trap::OutOfFuel => Trap::OutOfFuel,
            core_wasm::Trap::StackUnderflow => Trap::StackUnderflow,
            core_wasm::Trap::TypeMismatch => Trap::TypeMismatch,
            core_wasm::Trap::BadLocal => Trap::BadLocal,
            core_wasm::Trap::BadGlobal => Trap::BadGlobal,
            core_wasm::Trap::BadFunc => Trap::BadFunc,
            core_wasm::Trap::BadIndirectCall => Trap::BadIndirectCall,
            core_wasm::Trap::OutOfBounds => Trap::OutOfBounds,
            core_wasm::Trap::DivByZero => Trap::DivByZero,
            core_wasm::Trap::IntOverflow => Trap::IntOverflow,
            core_wasm::Trap::CallDepthExceeded => Trap::CallDepthExceeded,
        }
    }

    pub fn to_core_outcome(o: VmOutcome) -> core_wasm::VmOutcome {
        match o {
            VmOutcome::Ok(v) => core_wasm::VmOutcome::Ok(v.map(to_core_val)),
            VmOutcome::Trap(t) => core_wasm::VmOutcome::Trap(to_core_trap(t)),
        }
    }

    pub fn from_core_outcome(o: core_wasm::VmOutcome) -> VmOutcome {
        match o {
            core_wasm::VmOutcome::Ok(v) => VmOutcome::Ok(v.map(from_core_val)),
            core_wasm::VmOutcome::Trap(t) => VmOutcome::Trap(from_core_trap(t)),
        }
    }
    pub fn to_core_detvm_init(init: &crate::detwasm::DetVmInitLift) -> core_wasm::DetVmInitLift {
        core_wasm::DetVmInitLift {
            entry_func: init.entry_func,
            mem_len: init.mem_len,
            alloc_fuel: init.alloc_fuel,
            total_locals: init.total_locals,
            global_inits: init.global_inits.clone(),
        }
    }

    fn to_core_block_alu_op(op: crate::detwasm::BlockAluOp) -> holw_core::wasm_axioms::BlockAluOp {
        holw_core::wasm_axioms::BlockAluOp::from_opcode_byte(op.opcode_byte())
            .expect("BlockAluOp parity")
    }

    fn to_core_vm_expr_node(node: &crate::detwasm::VmExprNode) -> core_wasm::VmExprNode {
        match *node {
            crate::detwasm::VmExprNode::Const(c) => core_wasm::VmExprNode::Const(c),
            crate::detwasm::VmExprNode::Local(i) => core_wasm::VmExprNode::Local(i),
            crate::detwasm::VmExprNode::Global(i) => core_wasm::VmExprNode::Global(i),
            crate::detwasm::VmExprNode::Mem8 { base, offset } => {
                core_wasm::VmExprNode::Mem8 { base, offset }
            }
            crate::detwasm::VmExprNode::Mem32 { base, offset } => {
                core_wasm::VmExprNode::Mem32 { base, offset }
            }
            crate::detwasm::VmExprNode::Alu { op, lhs, rhs } => core_wasm::VmExprNode::Alu {
                op: to_core_block_alu_op(op),
                lhs,
                rhs,
            },
        }
    }

    fn to_core_bounds_guard(g: &crate::detwasm::VmBoundsGuard) -> core_wasm::VmBoundsGuard {
        core_wasm::VmBoundsGuard {
            base: g.base,
            limit: g.limit,
        }
    }

    fn to_core_mem_write(w: &crate::detwasm::VmMemWrite) -> core_wasm::VmMemWrite {
        core_wasm::VmMemWrite {
            base: w.base,
            offset: w.offset,
            val: w.val,
        }
    }

    fn to_core_call_post(p: &crate::detwasm::CallPost) -> core_wasm::CallPost {
        match *p {
            crate::detwasm::CallPost::LocalSet { dst, next_pc } => {
                core_wasm::CallPost::LocalSet { dst, next_pc }
            }
            crate::detwasm::CallPost::Return => core_wasm::CallPost::Return,
        }
    }

    fn to_core_block_term(t: &crate::detwasm::VmBlockTerm) -> core_wasm::VmBlockTerm {
        match t {
            crate::detwasm::VmBlockTerm::Jump { target_pc } => {
                core_wasm::VmBlockTerm::Jump { target_pc: *target_pc }
            }
            crate::detwasm::VmBlockTerm::Branch {
                cond,
                taken_pc,
                fallthrough_pc,
            } => core_wasm::VmBlockTerm::Branch {
                cond: *cond,
                taken_pc: *taken_pc,
                fallthrough_pc: *fallthrough_pc,
            },
            crate::detwasm::VmBlockTerm::Return { val } => {
                core_wasm::VmBlockTerm::Return { val: *val }
            }
            crate::detwasm::VmBlockTerm::Call {
                callee_idx,
                callee_extra_locals,
                args,
                post,
            } => core_wasm::VmBlockTerm::Call {
                callee_idx: *callee_idx,
                callee_extra_locals: *callee_extra_locals,
                args: args.clone(),
                post: to_core_call_post(post),
            },
        }
    }

    pub fn to_core_detvm_block(lift: &crate::detwasm::DetVmBlockLift) -> core_wasm::DetVmBlockLift {
        core_wasm::DetVmBlockLift {
            func_idx: lift.func_idx,
            start_pc: lift.start_pc,
            end_pc: lift.end_pc,
            mem_len: lift.mem_len,
            cost: lift.cost,
            num_locals: lift.num_locals,
            num_globals: lift.num_globals,
            nodes: lift.nodes.iter().map(to_core_vm_expr_node).collect(),
            guards: lift.guards.iter().map(to_core_bounds_guard).collect(),
            locals: lift.locals.clone(),
            globals: lift.globals.clone(),
            mem_write: lift.mem_write.as_ref().map(to_core_mem_write),
            term: to_core_block_term(&lift.term),
        }
    }

    impl From<core_wasm::VmOutcome> for VmOutcome {
        fn from(o: core_wasm::VmOutcome) -> Self {
            from_core_outcome(o)
        }
    }
}

pub fn build_detvm_init_concl_sdk(
    arena: &mut HolArena,
    module_hash: Hash,
    init: &crate::detwasm::DetVmInitLift,
) -> Result<TermId, HolError> {
    let core_init = core_outcome_bridge::to_core_detvm_init(init);
    holw_core::hol::build_detvm_init_concl(arena, module_hash, &core_init)
}

pub fn build_detvm_block_concl_sdk(
    arena: &mut HolArena,
    module_hash: Hash,
    lift: &crate::detwasm::DetVmBlockLift,
) -> Result<TermId, HolError> {
    let core_lift = core_outcome_bridge::to_core_detvm_block(lift);
    holw_core::hol::build_detvm_block_concl(arena, module_hash, &core_lift)
}

pub fn intern_outcome_lit(arena: &mut HolArena, outcome: VmOutcome) -> TermId {
    arena.intern_term(TermKind::OutcomeLit(core_outcome_bridge::to_core_outcome(
        outcome,
    )))
}

pub fn outcome_lit_from_kind(kind: &TermKind) -> Option<VmOutcome> {
    match kind {
        TermKind::OutcomeLit(o) => Some(core_outcome_bridge::from_core_outcome(*o)),
        _ => None,
    }
}

pub fn dest_outcome_lit(arena: &HolArena, term: TermId) -> Option<VmOutcome> {
    arena.terms.get(term).ok().and_then(outcome_lit_from_kind)
}

pub fn mk_eval_eq_term(
    arena: &mut HolArena,
    module_term: TermId,
    input_term: TermId,
    fuel_term: TermId,
    outcome: impl Into<VmOutcome>,
) -> TermId {
    let lhs = mk_eval_wasm_term(arena, module_term, input_term, fuel_term);
    let rhs = intern_outcome_lit(arena, outcome.into());
    arena.mk_eq_typed(arena.ty_outcome(), lhs, rhs)
}

pub struct ProofBuilder<'a> {
    arena: &'a mut HolArena,
    ops: Vec<ProofOp>,
}

impl<'a> ProofBuilder<'a> {
    pub fn new(arena: &'a mut HolArena) -> Self {
        Self {
            arena,
            ops: Vec::new(),
        }
    }

    pub fn arena(&self) -> &HolArena {
        self.arena
    }

    pub fn arena_mut(&mut self) -> &mut HolArena {
        self.arena
    }

    pub fn ops(&self) -> &[ProofOp] {
        &self.ops
    }

    pub fn into_ops(self) -> Vec<ProofOp> {
        self.ops
    }

    pub fn encode_holb(&self) -> Result<Vec<u8>, HolError> {
        encode_holb(self.arena, &self.ops)
    }

    pub fn emit(&mut self, op: ProofOp) -> u32 {
        let idx = self.ops.len() as u32;
        self.ops.push(op);
        idx
    }

    pub fn refl(&mut self, t: TermId) -> u32 {
        self.emit(ProofOp::Refl(t))
    }

    pub fn trans(&mut self, a: u32, b: u32) -> u32 {
        self.emit(ProofOp::Trans(a, b))
    }

    pub fn mk_comb(&mut self, f: u32, a: u32) -> u32 {
        self.emit(ProofOp::MkComb(f, a))
    }

    pub fn abs(&mut self, fvar_id: u32, ty: TypeId, thm: u32) -> u32 {
        self.emit(ProofOp::Abs { fvar_id, ty, thm })
    }

    pub fn beta(&mut self, abs: TermId, arg: TermId) -> u32 {
        self.emit(ProofOp::Beta { abs, arg })
    }

    pub fn beta_reduce(&mut self, abs: TermId, arg: TermId) -> u32 {
        self.beta(abs, arg)
    }

    pub fn assume(&mut self, p: TermId) -> u32 {
        self.emit(ProofOp::Assume(p))
    }

    pub fn eq_mp(&mut self, eq_thm: u32, p_thm: u32) -> u32 {
        self.emit(ProofOp::EqMp { eq_thm, p_thm })
    }

    pub fn deduct(&mut self, a: u32, b: u32) -> u32 {
        self.emit(ProofOp::DeductAntisym(a, b))
    }

    pub fn inst_type(&mut self, thm: u32, subst: Vec<(u16, TypeId)>) -> u32 {
        self.emit(ProofOp::InstType { subst, thm })
    }

    pub fn inst_term(&mut self, thm: u32, subst: Vec<(u32, TypeId, TermId)>) -> u32 {
        self.emit(ProofOp::InstTerm { subst, thm })
    }

    pub fn def_const(&mut self, id: u32, ty_arity: u16, rhs: TermId) -> u32 {
        self.emit(ProofOp::DefConst { id, ty_arity, rhs })
    }

    pub fn def_type(
        &mut self,
        ty_id: u32,
        ty_arity: u16,
        abs_id: u32,
        rep_id: u32,
        witness_thm: u32,
    ) -> u32 {
        self.emit(ProofOp::DefType {
            ty_id,
            ty_arity,
            abs_id,
            rep_id,
            witness_thm,
        })
    }

    pub fn foundational_axiom(&mut self, kind: FoundationalAxiomKind) -> u32 {
        self.emit(ProofOp::FoundationalAxiom(kind))
    }

    pub fn ref_thm(&mut self, hash: Hash) -> u32 {
        self.emit(ProofOp::RefThm(hash))
    }

    pub fn wasm_eval(&mut self, wasm_hash: Hash, input_bytes: Vec<u8>, fuel: u64) -> u32 {
        self.emit(ProofOp::WasmEval {
            wasm_hash,
            input_bytes,
            fuel,
        })
    }

    pub fn wasm_bridge(&mut self, module_hash: Hash, fuel: u64) -> u32 {
        self.emit(ProofOp::WasmBridge { module_hash, fuel })
    }

    pub fn wasm_bytes(&mut self, module_hash: Hash) -> u32 {
        self.emit(ProofOp::WasmBytes { module_hash })
    }

    pub fn wasm_step_refl(
        &mut self,
        module_hash: Hash,
        func_idx: u32,
        start_pc: u32,
        end_pc: u32,
    ) -> u32 {
        self.emit(ProofOp::WasmStepRefl {
            module_hash,
            func_idx,
            start_pc,
            end_pc,
        })
    }

    pub fn sym(&mut self, eq_thm: u32, lhs: TermId, ty: TypeId) -> u32 {
        let eq_c = self.arena.mk_const(CONST_EQ, vec![ty]);
        let r_eq = self.refl(eq_c);
        let c1 = self.mk_comb(r_eq, eq_thm);
        let r_lhs = self.refl(lhs);
        let c2 = self.mk_comb(c1, r_lhs);
        self.eq_mp(c2, r_lhs)
    }

    pub fn unfold_and(&mut self, and_def: u32, p: TermId, q: TermId) -> u32 {
        let and_rhs = mk_and_rhs(self.arena);
        let r_p = self.refl(p);
        let c1 = self.mk_comb(and_def, r_p);
        let b1 = self.beta_reduce(and_rhs, p);
        let t1 = self.trans(c1, b1);
        let r_q = self.refl(q);
        let c2 = self.mk_comb(t1, r_q);
        let mid_abs = mk_and_body_applied_p(self.arena, p);
        let b2 = self.beta_reduce(mid_abs, q);
        self.trans(c2, b2)
    }

    pub fn unfold_imp(&mut self, imp_def: u32, p: TermId, q: TermId) -> u32 {
        let b = self.arena.ty_bool();
        let imp_rhs = mk_imp_rhs(self.arena);
        let c_and = mk_c_and_const(self.arena);
        let r_p = self.refl(p);
        let c1 = self.mk_comb(imp_def, r_p);
        let b1 = self.beta_reduce(imp_rhs, p);
        let t1 = self.trans(c1, b1);
        let r_q = self.refl(q);
        let c2 = self.mk_comb(t1, r_q);
        let bv0 = self.arena.mk_bvar(0, b);
        let ap = self.arena.mk_app(c_and, p);
        let apq = self.arena.mk_app(ap, bv0);
        let eq = self.arena.mk_eq_typed(b, apq, p);
        let mid_abs = self.arena.mk_abs(b, eq);
        let b2 = self.beta_reduce(mid_abs, q);
        self.trans(c2, b2)
    }

    fn fresh_fvar_id(&self, ty: TypeId, p: TermId, q: TermId) -> u32 {
        let mut id = 900_000u32;
        while self.arena.contains_fvar(p, id, ty) || self.arena.contains_fvar(q, id, ty) {
            id = id.wrapping_add(1);
        }
        id
    }

    pub fn conj(
        &mut self,
        th_p: u32,
        p: TermId,
        th_q: u32,
        q: TermId,
        truth: u32,
        and_def: u32,
    ) -> u32 {
        let b = self.arena.ty_bool();
        let bb = self.arena.ty_fun(b, b);
        let bbb = self.arena.ty_fun(b, bb);
        let p_eq_t = self.deduct(th_p, truth);
        let q_eq_t = self.deduct(th_q, truth);
        let f_id = self.fresh_fvar_id(bbb, p, q);
        let f_var = self.arena.mk_fvar(f_id, bbb);
        let r_f = self.refl(f_var);
        let fp = self.mk_comb(r_f, p_eq_t);
        let fpq = self.mk_comb(fp, q_eq_t);
        let abs_eq = self.abs(f_id, bbb, fpq);
        let unfold = self.unfold_and(and_def, p, q);
        let and_pq = mk_c_and(self.arena, p, q);
        let fold = self.sym(unfold, and_pq, b);
        self.eq_mp(fold, abs_eq)
    }

    pub fn conj_elim_l(
        &mut self,
        th_and: u32,
        p: TermId,
        q: TermId,
        truth: u32,
        and_def: u32,
    ) -> u32 {
        let b = self.arena.ty_bool();
        let c_true = mk_c_true(self.arena);
        let unfold = self.unfold_and(and_def, p, q);
        let lam_eq = self.eq_mp(unfold, th_and);

        let bv1 = self.arena.mk_bvar(1, b);
        let inner = self.arena.mk_abs(b, bv1);
        let fst_fn = self.arena.mk_abs(b, inner);
        let r_fst = self.refl(fst_fn);
        let app_eq = self.mk_comb(lam_eq, r_fst);

        let (lhs_lam, rhs_lam) = mk_and_expanded_sides(self.arena, c_true, p, q);

        let l1 = self.beta_reduce(lhs_lam, fst_fn);
        let fst_p = self.beta_reduce(fst_fn, p);
        let r_q = self.refl(q);
        let l2 = self.mk_comb(fst_p, r_q);
        let const_p = self.arena.mk_abs(b, p);
        let l3 = self.beta_reduce(const_p, q);
        let l12 = self.trans(l1, l2);
        let lhs_red = self.trans(l12, l3);
        let lhs_app = self.arena.mk_app(lhs_lam, fst_fn);
        let lhs_sym = self.sym(lhs_red, lhs_app, b);

        let r1 = self.beta_reduce(rhs_lam, fst_fn);
        let fst_t = self.beta_reduce(fst_fn, c_true);
        let r_t = self.refl(c_true);
        let r2 = self.mk_comb(fst_t, r_t);
        let const_t = self.arena.mk_abs(b, c_true);
        let r3 = self.beta_reduce(const_t, c_true);
        let r12 = self.trans(r1, r2);
        let rhs_red = self.trans(r12, r3);

        let step1 = self.trans(lhs_sym, app_eq);
        let p_eq_t = self.trans(step1, rhs_red);
        let t_eq_p = self.sym(p_eq_t, p, b);
        self.eq_mp(t_eq_p, truth)
    }

    fn proj_snd_from_lam_eq(
        &mut self,
        lam_eq: u32,
        truth_thm: u32,
        truth_term: TermId,
        p: TermId,
        q: TermId,
    ) -> u32 {
        let b = self.arena.ty_bool();
        let bv0 = self.arena.mk_bvar(0, b);
        let id_b = self.arena.mk_abs(b, bv0);
        let snd_fn = self.arena.mk_abs(b, id_b);
        let r_snd = self.refl(snd_fn);
        let app_eq = self.mk_comb(lam_eq, r_snd);

        let (lhs_lam, rhs_lam) = mk_and_expanded_sides(self.arena, truth_term, p, q);

        let l1 = self.beta_reduce(lhs_lam, snd_fn);
        let snd_p = self.beta_reduce(snd_fn, p);
        let r_q = self.refl(q);
        let l2 = self.mk_comb(snd_p, r_q);
        let l3 = self.beta_reduce(id_b, q);
        let l12 = self.trans(l1, l2);
        let lhs_red = self.trans(l12, l3);
        let lhs_app = self.arena.mk_app(lhs_lam, snd_fn);
        let lhs_sym = self.sym(lhs_red, lhs_app, b);

        let r1 = self.beta_reduce(rhs_lam, snd_fn);
        let snd_t = self.beta_reduce(snd_fn, truth_term);
        let r_t = self.refl(truth_term);
        let r2 = self.mk_comb(snd_t, r_t);
        let r3 = self.beta_reduce(id_b, truth_term);
        let r12 = self.trans(r1, r2);
        let rhs_red = self.trans(r12, r3);

        let step1 = self.trans(lhs_sym, app_eq);
        let q_eq_t = self.trans(step1, rhs_red);
        let t_eq_q = self.sym(q_eq_t, q, b);
        self.eq_mp(t_eq_q, truth_thm)
    }

    pub fn conj_elim_r(
        &mut self,
        th_and: u32,
        p: TermId,
        q: TermId,
        truth: u32,
        and_def: u32,
    ) -> u32 {
        let c_true = mk_c_true(self.arena);
        let unfold = self.unfold_and(and_def, p, q);
        let lam_eq = self.eq_mp(unfold, th_and);
        self.proj_snd_from_lam_eq(lam_eq, truth, c_true, p, q)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn mp(
        &mut self,
        th_imp: u32,
        th_p: u32,
        p: TermId,
        q: TermId,
        truth: u32,
        and_def: u32,
        imp_def: u32,
    ) -> u32 {
        let b = self.arena.ty_bool();
        let unfold = self.unfold_imp(imp_def, p, q);
        let and_eq_p = self.eq_mp(unfold, th_imp);
        let and_pq = mk_c_and(self.arena, p, q);
        let p_eq_and = self.sym(and_eq_p, and_pq, b);
        let th_and = self.eq_mp(p_eq_and, th_p);
        self.conj_elim_r(th_and, p, q, truth, and_def)
    }

    pub fn mp_prim(&mut self, th_imp: u32, th_p: u32, p: TermId, q: TermId) -> u32 {
        let b = self.arena.ty_bool();
        let and_pq = self.arena.mk_and(p, q);
        let p_eq_and = self.sym(th_imp, and_pq, b);
        let lam_eq = self.eq_mp(p_eq_and, th_p);
        let bv0 = self.arena.mk_bvar(0, b);
        let id_b = self.arena.mk_abs(b, bv0);
        let truth_prim = self.refl(id_b);
        let true_prim = self.arena.mk_true();
        self.proj_snd_from_lam_eq(lam_eq, truth_prim, true_prim, p, q)
    }

    pub fn conj_all(
        &mut self,
        items: &[(u32, TermId)],
        truth: u32,
        and_def: u32,
    ) -> Result<(u32, TermId), HolError> {
        let Some((&(mut acc_th, mut acc_tm), init)) = items.split_last() else {
            return Err(HolError::EmptyProof);
        };
        for &(th, tm) in init.iter().rev() {
            acc_th = self.conj(th, tm, acc_th, acc_tm, truth, and_def);
            acc_tm = mk_c_and(self.arena, tm, acc_tm);
        }
        Ok((acc_th, acc_tm))
    }
}
