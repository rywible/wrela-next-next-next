use crate::hol::{
    AxiomSet, HolArena, HolError, TermId, TermKind, Thm, CONST_BYTES_GET32, CONST_BYTES_GET8,
    CONST_BYTES_LEN, CONST_EVAL_WASM, CONST_OUTCOME_OK_I32, CONST_PACK_WCHK_INPUT, CONST_U64_ADD,
    CONST_U64_LE, CONST_U64_SUB, CONST_VM_DONE, CONST_VM_FUEL_LT, CONST_VM_INIT, CONST_VM_MEM32,
    CONST_VM_MEM8, CONST_VM_RESULT, CONST_VM_RET_OK, CONST_VM_RET_VAL, CONST_VM_RUN,
    CONST_WASM_DECODE_OK, CONST_WASM_IS_OK, CONST_WASM_STEP,
};
use crate::isa::AluOp;
use crate::wasm::{Trap, VmOutcome};

/// All 17 total, non-trapping 32-bit integer ALU opcodes supported by PR-25 Option B
/// `DetVm` basic-block reflection (`ProofOp::WasmStepRefl`).
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BlockAluOp {
    I32Eqz = 0,
    I32Eq = 1,
    I32Ne = 2,
    I32LtS = 3,
    I32LtU = 4,
    I32GtU = 5,
    I32LeS = 6,
    I32LeU = 7,
    I32GeU = 8,
    I32Add = 9,
    I32Sub = 10,
    I32Mul = 11,
    I32And = 12,
    I32Or = 13,
    I32Xor = 14,
    I32Shl = 15,
    I32ShrU = 16,
}

impl BlockAluOp {
    #[inline]
    pub const fn from_alu_op(op: AluOp) -> Option<Self> {
        match op {
            AluOp::I32Eqz => Some(Self::I32Eqz),
            AluOp::I32Eq => Some(Self::I32Eq),
            AluOp::I32Ne => Some(Self::I32Ne),
            AluOp::I32LtS => Some(Self::I32LtS),
            AluOp::I32LtU => Some(Self::I32LtU),
            AluOp::I32GtU => Some(Self::I32GtU),
            AluOp::I32LeS => Some(Self::I32LeS),
            AluOp::I32LeU => Some(Self::I32LeU),
            AluOp::I32GeU => Some(Self::I32GeU),
            AluOp::I32Add => Some(Self::I32Add),
            AluOp::I32Sub => Some(Self::I32Sub),
            AluOp::I32Mul => Some(Self::I32Mul),
            AluOp::I32And => Some(Self::I32And),
            AluOp::I32Or => Some(Self::I32Or),
            AluOp::I32Xor => Some(Self::I32Xor),
            AluOp::I32Shl => Some(Self::I32Shl),
            AluOp::I32ShrU => Some(Self::I32ShrU),
            _ => None,
        }
    }

    #[inline]
    pub const fn from_opcode_byte(b: u8) -> Option<Self> {
        match b {
            0x45 => Some(Self::I32Eqz),
            0x46 => Some(Self::I32Eq),
            0x47 => Some(Self::I32Ne),
            0x48 => Some(Self::I32LtS),
            0x49 => Some(Self::I32LtU),
            0x4b => Some(Self::I32GtU),
            0x4c => Some(Self::I32LeS),
            0x4d => Some(Self::I32LeU),
            0x4f => Some(Self::I32GeU),
            0x6a => Some(Self::I32Add),
            0x6b => Some(Self::I32Sub),
            0x6c => Some(Self::I32Mul),
            0x71 => Some(Self::I32And),
            0x72 => Some(Self::I32Or),
            0x73 => Some(Self::I32Xor),
            0x74 => Some(Self::I32Shl),
            0x76 => Some(Self::I32ShrU),
            _ => None,
        }
    }

    #[inline]
    pub const fn opcode_byte(self) -> u8 {
        match self {
            Self::I32Eqz => 0x45,
            Self::I32Eq => 0x46,
            Self::I32Ne => 0x47,
            Self::I32LtS => 0x48,
            Self::I32LtU => 0x49,
            Self::I32GtU => 0x4b,
            Self::I32LeS => 0x4c,
            Self::I32LeU => 0x4d,
            Self::I32GeU => 0x4f,
            Self::I32Add => 0x6a,
            Self::I32Sub => 0x6b,
            Self::I32Mul => 0x6c,
            Self::I32And => 0x71,
            Self::I32Or => 0x72,
            Self::I32Xor => 0x73,
            Self::I32Shl => 0x74,
            Self::I32ShrU => 0x76,
        }
    }

    #[inline]
    pub const fn is_unary(self) -> bool {
        matches!(self, Self::I32Eqz)
    }

    #[inline]
    pub const fn eval(self, a: u32, b: u32) -> u32 {
        match self {
            Self::I32Eqz => (a == 0) as u32,
            Self::I32Eq => (a == b) as u32,
            Self::I32Ne => (a != b) as u32,
            Self::I32LtS => ((a as i32) < (b as i32)) as u32,
            Self::I32LtU => (a < b) as u32,
            Self::I32GtU => (a > b) as u32,
            Self::I32LeS => ((a as i32) <= (b as i32)) as u32,
            Self::I32LeU => (a <= b) as u32,
            Self::I32GeU => (a >= b) as u32,
            Self::I32Add => a.wrapping_add(b),
            Self::I32Sub => a.wrapping_sub(b),
            Self::I32Mul => a.wrapping_mul(b),
            Self::I32And => a & b,
            Self::I32Or => a | b,
            Self::I32Xor => a ^ b,
            Self::I32Shl => a.wrapping_shl(b),
            Self::I32ShrU => a.wrapping_shr(b),
        }
    }
}

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymbolicAluOp {
    I32Add = 0, I32Sub = 1, I32Mul = 2, I32Xor = 3, I32And = 4, I32Or = 5,
    I32Shl = 6, I32ShrU = 7, I32Eq = 8, I32Ne = 9, I32LtU = 10, I32LeS = 11,
    I32GeU = 12, I32Eqz = 13,
}

const SYMBOLIC_TO_ALU: [AluOp; 14] = [
    AluOp::I32Add, AluOp::I32Sub, AluOp::I32Mul, AluOp::I32Xor, AluOp::I32And, AluOp::I32Or,
    AluOp::I32Shl, AluOp::I32ShrU, AluOp::I32Eq, AluOp::I32Ne, AluOp::I32LtU, AluOp::I32LeS,
    AluOp::I32GeU, AluOp::I32Eqz,
];

impl SymbolicAluOp {
    pub const ALL: [Self; 14] = [
        Self::I32Add, Self::I32Sub, Self::I32Mul, Self::I32Xor, Self::I32And, Self::I32Or,
        Self::I32Shl, Self::I32ShrU, Self::I32Eq, Self::I32Ne, Self::I32LtU, Self::I32LeS,
        Self::I32GeU, Self::I32Eqz,
    ];

    #[inline] pub const fn to_alu_op(self) -> AluOp { SYMBOLIC_TO_ALU[self as usize] }
    #[inline] pub const fn to_tag(self) -> u8 { self as u8 }
    #[inline] pub fn from_tag(tag: u8) -> Option<Self> { Self::ALL.get(tag as usize).copied() }
    #[inline] pub const fn is_unary(self) -> bool { matches!(self, Self::I32Eqz) }

    #[inline]
    pub const fn from_alu_op(op: AluOp) -> Option<Self> {
        match op {
            AluOp::I32Add => Some(Self::I32Add),
            AluOp::I32Sub => Some(Self::I32Sub),
            AluOp::I32Mul => Some(Self::I32Mul),
            AluOp::I32Xor => Some(Self::I32Xor),
            AluOp::I32And => Some(Self::I32And),
            AluOp::I32Or => Some(Self::I32Or),
            AluOp::I32Shl => Some(Self::I32Shl),
            AluOp::I32ShrU => Some(Self::I32ShrU),
            AluOp::I32Eq => Some(Self::I32Eq),
            AluOp::I32Ne => Some(Self::I32Ne),
            AluOp::I32LtU => Some(Self::I32LtU),
            AluOp::I32LeS => Some(Self::I32LeS),
            AluOp::I32GeU => Some(Self::I32GeU),
            AluOp::I32Eqz => Some(Self::I32Eqz),
            _ => None,
        }
    }

    #[inline]
    pub const fn opcode_byte(self) -> u8 {
        match self {
            Self::I32Eqz => 0x45, Self::I32Eq => 0x46, Self::I32Ne => 0x47,
            Self::I32LtU => 0x49, Self::I32LeS => 0x4c, Self::I32GeU => 0x4f,
            Self::I32Add => 0x6a, Self::I32Sub => 0x6b, Self::I32Mul => 0x6c,
            Self::I32And => 0x71, Self::I32Or => 0x72, Self::I32Xor => 0x73,
            Self::I32Shl => 0x74, Self::I32ShrU => 0x76,
        }
    }

    #[inline]
    pub const fn eval(self, a: u32, b: u32) -> u32 {
        match self {
            Self::I32Add => a.wrapping_add(b),
            Self::I32Sub => a.wrapping_sub(b),
            Self::I32Mul => a.wrapping_mul(b),
            Self::I32Xor => a ^ b,
            Self::I32And => a & b,
            Self::I32Or => a | b,
            Self::I32Shl => a.wrapping_shl(b),
            Self::I32ShrU => a.wrapping_shr(b),
            Self::I32Eq => (a == b) as u32,
            Self::I32Ne => (a != b) as u32,
            Self::I32LtU => (a < b) as u32,
            Self::I32LeS => ((a as i32) <= (b as i32)) as u32,
            Self::I32GeU => (a >= b) as u32,
            Self::I32Eqz => (a == 0) as u32,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WasmAxiomKind {
    DecodeDeterminism,
    FuelMonotonicity,
    OutOfFuelZero,
    AluIdentity(SymbolicAluOp),
    AluStepEval { op: SymbolicAluOp, a: u32, b: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WasmBridgeAxiomKind {
    OkIsOk,
    OkNeqOof,
    OkI32LitEq { v: u32 },
    VmOkInj,
    PackWchkInputInj,
    PackWchkInputLayout,
    BytesExt,
    BytesGet32Le,
    VmMem32Le,
    EvalViaVmRun,
    VmRunBasics,
    VmFuelInd,
    VmFuelTrans,
    U32LogicCmp,
    U32RingArith,
    U64FuelLaws,
    U32LitNeq { a: u32, b: u32 },
    U32AluEval { op_byte: u8, a: u32, b: u32 },
    U64FuelEval { a: u64, b: u64 },
}

fn mk_eval_wasm(arena: &mut HolArena, h: TermId, inp: TermId, fuel: TermId) -> TermId {
    let c = arena.mk_const0(CONST_EVAL_WASM);
    let t1 = arena.mk_app(c, h);
    let t2 = arena.mk_app(t1, inp);
    arena.mk_app(t2, fuel)
}

fn mk_wasm_step(arena: &mut HolArena, op_byte: u8, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_STEP);
    let op = arena.intern_term(TermKind::U32Lit(u32::from(op_byte)));
    let t1 = arena.mk_app(c, op);
    let t2 = arena.mk_app(t1, a);
    arena.mk_app(t2, b)
}

fn mk_app1(a: &mut HolArena, c: u32, x: TermId) -> TermId {
    let f = a.mk_const0(c);
    a.mk_app(f, x)
}

fn mk_app2(a: &mut HolArena, c: u32, x: TermId, y: TermId) -> TermId {
    let f = a.mk_const0(c);
    let fx = a.mk_app(f, x);
    a.mk_app(fx, y)
}

fn mk_app3(a: &mut HolArena, c: u32, x: TermId, y: TermId, z: TermId) -> TermId {
    let f = a.mk_const0(c);
    let fx = a.mk_app(f, x);
    let fxy = a.mk_app(fx, y);
    a.mk_app(fxy, z)
}

fn mk_u32(a: &mut HolArena, v: u32) -> TermId {
    a.intern_term(TermKind::U32Lit(v))
}

fn mk_u64(a: &mut HolArena, v: u64) -> TermId {
    a.intern_term(TermKind::U64Lit(v))
}

fn mk_and_all(a: &mut HolArena, items: &[TermId]) -> TermId {
    let Some((&last, init)) = items.split_last() else {
        return a.mk_true();
    };
    let mut cur = last;
    for &t in init.iter().rev() {
        cur = a.mk_and(t, cur);
    }
    cur
}

fn mk_step_op(a: &mut HolArena, op: BlockAluOp, x: TermId, y: TermId) -> TermId {
    mk_wasm_step(a, op.opcode_byte(), x, y)
}

fn mk_step_is1(a: &mut HolArena, op: BlockAluOp, x: TermId, y: TermId) -> TermId {
    let lhs = mk_step_op(a, op, x, y);
    let one = mk_u32(a, 1);
    a.mk_eq_typed(a.ty_u32(), lhs, one)
}

fn mk_step_is0(a: &mut HolArena, op: BlockAluOp, x: TermId, y: TermId) -> TermId {
    let lhs = mk_step_op(a, op, x, y);
    let zero = mk_u32(a, 0);
    a.mk_eq_typed(a.ty_u32(), lhs, zero)
}

fn mk_le_get32_formula(
    a: &mut HolArena,
    container_ty: crate::hol::TypeId,
    get8_c: u32,
    get32_c: u32,
) -> TermId {
    let tu32 = a.ty_u32();
    let vc = a.mk_fvar(0, container_ty);
    let vi = a.mk_fvar(1, tu32);
    let max_i = mk_u32(a, 0xFFFF_FFFC);
    let guard = mk_step_is1(a, BlockAluOp::I32LeU, vi, max_i);
    let lhs = mk_app2(a, get32_c, vc, vi);
    let (u1, u2, u3) = (mk_u32(a, 1), mk_u32(a, 2), mk_u32(a, 3));
    let (s8, s16, s24) = (mk_u32(a, 8), mk_u32(a, 16), mk_u32(a, 24));
    let i1 = mk_step_op(a, BlockAluOp::I32Add, vi, u1);
    let i2 = mk_step_op(a, BlockAluOp::I32Add, vi, u2);
    let i3 = mk_step_op(a, BlockAluOp::I32Add, vi, u3);
    let b0 = mk_app2(a, get8_c, vc, vi);
    let b1 = mk_app2(a, get8_c, vc, i1);
    let b2 = mk_app2(a, get8_c, vc, i2);
    let b3 = mk_app2(a, get8_c, vc, i3);
    let p1 = mk_step_op(a, BlockAluOp::I32Shl, b1, s8);
    let p2 = mk_step_op(a, BlockAluOp::I32Shl, b2, s16);
    let p3 = mk_step_op(a, BlockAluOp::I32Shl, b3, s24);
    let lo = mk_step_op(a, BlockAluOp::I32Or, b0, p1);
    let hi = mk_step_op(a, BlockAluOp::I32Or, p2, p3);
    let rhs = mk_step_op(a, BlockAluOp::I32Or, lo, hi);
    let eq = a.mk_eq_typed(tu32, lhs, rhs);
    let imp = a.mk_imp(guard, eq);
    let fa_i = a.mk_forall(1, tu32, imp);
    a.mk_forall(0, container_ty, fa_i)
}

fn mk_u32_logic_cmp_axiom(a: &mut HolArena) -> TermId {
    let tu32 = a.ty_u32();
    let va = a.mk_fvar(0, tu32);
    let vb = a.mk_fvar(1, tu32);
    let (z, one, max_pos) = (mk_u32(a, 0), mk_u32(a, 1), mk_u32(a, 0x7FFF_FFFF));
    let fa1 = |a: &mut HolArena, t: TermId| a.mk_forall(0, tu32, t);
    let fa2 = |a: &mut HolArena, t: TermId| {
        let t1 = a.mk_forall(1, tu32, t);
        a.mk_forall(0, tu32, t1)
    };
    let eq_ab = a.mk_eq_typed(tu32, va, vb);
    let neq_ab = a.mk_not(eq_ab);
    let eq_a0 = a.mk_eq_typed(tu32, va, z);
    let eq_b0 = a.mk_eq_typed(tu32, vb, z);
    let eq_a1 = a.mk_eq_typed(tu32, va, one);
    let eq_b1 = a.mk_eq_typed(tu32, vb, one);

    // 1. a | b = 0 ==> a = 0 /\ b = 0
    let c1 = {
        let h = mk_step_is0(a, BlockAluOp::I32Or, va, vb);
        let c = a.mk_and(eq_a0, eq_b0);
        let imp = a.mk_imp(h, c);
        fa2(a, imp)
    };
    // 2..5: I32Eq <-> (=)
    let eq1 = mk_step_is1(a, BlockAluOp::I32Eq, va, vb);
    let eq0 = mk_step_is0(a, BlockAluOp::I32Eq, va, vb);
    let c2 = { let imp = a.mk_imp(eq1, eq_ab); fa2(a, imp) };
    let c3 = { let imp = a.mk_imp(eq_ab, eq1); fa2(a, imp) };
    let c4 = { let imp = a.mk_imp(eq0, neq_ab); fa2(a, imp) };
    let c5 = { let imp = a.mk_imp(neq_ab, eq0); fa2(a, imp) };
    // 6..9: I32Ne <-> (!=)
    let ne1 = mk_step_is1(a, BlockAluOp::I32Ne, va, vb);
    let ne0 = mk_step_is0(a, BlockAluOp::I32Ne, va, vb);
    let c6 = { let imp = a.mk_imp(ne0, eq_ab); fa2(a, imp) };
    let c7 = { let imp = a.mk_imp(eq_ab, ne0); fa2(a, imp) };
    let c8 = { let imp = a.mk_imp(ne1, neq_ab); fa2(a, imp) };
    let c9 = { let imp = a.mk_imp(neq_ab, ne1); fa2(a, imp) };
    // 10..16: comparison outputs are boolean 0 or 1
    let bool01 = |a: &mut HolArena, op: BlockAluOp| -> TermId {
        let is0 = mk_step_is0(a, op, va, vb);
        let is1 = mk_step_is1(a, op, va, vb);
        let dis = a.mk_or(is0, is1);
        fa2(a, dis)
    };
    let c10 = bool01(a, BlockAluOp::I32Eq);
    let c11 = bool01(a, BlockAluOp::I32Ne);
    let c12 = bool01(a, BlockAluOp::I32LtU);
    let c13 = bool01(a, BlockAluOp::I32LeU);
    let c14 = bool01(a, BlockAluOp::I32GtU);
    let c15 = bool01(a, BlockAluOp::I32GeU);
    let c16 = bool01(a, BlockAluOp::I32LtS);
    // 17..20: unsigned comparison dualities
    let lt_ab_0 = mk_step_is0(a, BlockAluOp::I32LtU, va, vb);
    let le_ba_1 = mk_step_is1(a, BlockAluOp::I32LeU, vb, va);
    let c17 = { let imp = a.mk_imp(lt_ab_0, le_ba_1); fa2(a, imp) };
    let c18 = { let imp = a.mk_imp(le_ba_1, lt_ab_0); fa2(a, imp) };
    let c19 = {
        let l = mk_step_op(a, BlockAluOp::I32GtU, va, vb);
        let r = mk_step_op(a, BlockAluOp::I32LtU, vb, va);
        let eq = a.mk_eq_typed(tu32, l, r);
        fa2(a, eq)
    };
    let c20 = {
        let l = mk_step_op(a, BlockAluOp::I32GeU, va, vb);
        let r = mk_step_op(a, BlockAluOp::I32LeU, vb, va);
        let eq = a.mk_eq_typed(tu32, l, r);
        fa2(a, eq)
    };
    // 21. guarded boolean AND on {0, 1}
    let c21 = {
        let a_bool = a.mk_or(eq_a0, eq_a1);
        let b_bool = a.mk_or(eq_b0, eq_b1);
        let ab_bool = a.mk_and(a_bool, b_bool);
        let and1 = mk_step_is1(a, BlockAluOp::I32And, va, vb);
        let both1 = a.mk_and(eq_a1, eq_b1);
        let dir1 = a.mk_imp(and1, both1);
        let dir2 = a.mk_imp(both1, and1);
        let iff = a.mk_and(dir1, dir2);
        let imp = a.mk_imp(ab_bool, iff);
        fa2(a, imp)
    };
    // 22. signed < 0 vs unsigned <= 0x7FFF_FFFF
    let c22 = {
        let lts0 = mk_step_is0(a, BlockAluOp::I32LtS, va, z);
        let leu_pos = mk_step_is1(a, BlockAluOp::I32LeU, va, max_pos);
        let d1 = a.mk_imp(lts0, leu_pos);
        let d2 = a.mk_imp(leu_pos, lts0);
        let both = a.mk_and(d1, d2);
        fa1(a, both)
    };
    // 23. I32Eqz a 0 = I32Eq a 0
    let c23 = {
        let l = mk_step_op(a, BlockAluOp::I32Eqz, va, z);
        let r = mk_step_op(a, BlockAluOp::I32Eq, va, z);
        let eq = a.mk_eq_typed(tu32, l, r);
        fa1(a, eq)
    };

    mk_and_all(
        a,
        &[
            c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
            c20, c21, c22, c23,
        ],
    )
}

fn mk_u32_ring_arith_axiom(a: &mut HolArena) -> TermId {
    let tu32 = a.ty_u32();
    let (va, vb, vc) = (a.mk_fvar(0, tu32), a.mk_fvar(1, tu32), a.mk_fvar(2, tu32));
    let (z, one, two, four) = (mk_u32(a, 0), mk_u32(a, 1), mk_u32(a, 2), mk_u32(a, 4));
    let (q1, q2, q4) = (mk_u32(a, 0x0FFF_FFFF), mk_u32(a, 0x3FFF_FFFF), mk_u32(a, 0x7FFF_FFFE));
    let fa1 = |a: &mut HolArena, t: TermId| a.mk_forall(0, tu32, t);
    let fa2 = |a: &mut HolArena, t: TermId| {
        let t1 = a.mk_forall(1, tu32, t);
        a.mk_forall(0, tu32, t1)
    };
    let fa3 = |a: &mut HolArena, t: TermId| {
        let t2 = a.mk_forall(2, tu32, t);
        let t1 = a.mk_forall(1, tu32, t2);
        a.mk_forall(0, tu32, t1)
    };
    let add = |a: &mut HolArena, x, y| mk_step_op(a, BlockAluOp::I32Add, x, y);
    let sub = |a: &mut HolArena, x, y| mk_step_op(a, BlockAluOp::I32Sub, x, y);
    let mul = |a: &mut HolArena, x, y| mk_step_op(a, BlockAluOp::I32Mul, x, y);
    let le = |a: &mut HolArena, x, y| mk_step_is1(a, BlockAluOp::I32LeU, x, y);
    let lt = |a: &mut HolArena, x, y| mk_step_is1(a, BlockAluOp::I32LtU, x, y);

    // 1..10: commutative ring laws mod 2^32
    let r1 = { let l = add(a, va, vb); let r = add(a, vb, va); let e = a.mk_eq_typed(tu32, l, r); fa2(a, e) };
    let r2 = {
        let ab = add(a, va, vb); let l = add(a, ab, vc);
        let bc = add(a, vb, vc); let r = add(a, va, bc);
        let e = a.mk_eq_typed(tu32, l, r); fa3(a, e)
    };
    let r3 = { let l = add(a, va, z); let e = a.mk_eq_typed(tu32, l, va); fa1(a, e) };
    let r4 = { let ab = add(a, va, vb); let l = sub(a, ab, vb); let e = a.mk_eq_typed(tu32, l, va); fa2(a, e) };
    let r5 = { let ab = sub(a, va, vb); let l = add(a, ab, vb); let e = a.mk_eq_typed(tu32, l, va); fa2(a, e) };
    let r6 = { let l = mul(a, va, vb); let r = mul(a, vb, va); let e = a.mk_eq_typed(tu32, l, r); fa2(a, e) };
    let r7 = {
        let ab = mul(a, va, vb); let l = mul(a, ab, vc);
        let bc = mul(a, vb, vc); let r = mul(a, va, bc);
        let e = a.mk_eq_typed(tu32, l, r); fa3(a, e)
    };
    let r8 = { let l = mul(a, va, one); let e = a.mk_eq_typed(tu32, l, va); fa1(a, e) };
    let r9 = { let l = mul(a, va, z); let e = a.mk_eq_typed(tu32, l, z); fa1(a, e) };
    let r10 = {
        let ab = add(a, va, vb); let l = mul(a, ab, vc);
        let ac = mul(a, va, vc); let bc = mul(a, vb, vc); let r = add(a, ac, bc);
        let e = a.mk_eq_typed(tu32, l, r); fa3(a, e)
    };
    // 11..17: unsigned order laws
    let r11 = {
        let (p, q, r) = (le(a, va, vb), le(a, vb, vc), le(a, va, vc));
        let h = a.mk_and(p, q); let imp = a.mk_imp(h, r); fa3(a, imp)
    };
    let r12 = {
        let (p, q, r) = (lt(a, va, vb), le(a, vb, vc), lt(a, va, vc));
        let h = a.mk_and(p, q); let imp = a.mk_imp(h, r); fa3(a, imp)
    };
    let r13 = {
        let (p, q, r) = (le(a, va, vb), lt(a, vb, vc), lt(a, va, vc));
        let h = a.mk_and(p, q); let imp = a.mk_imp(h, r); fa3(a, imp)
    };
    let r14 = { let (p, q) = (lt(a, va, vb), le(a, va, vb)); let imp = a.mk_imp(p, q); fa2(a, imp) };
    let r15 = {
        let (p, q, e) = (le(a, va, vb), le(a, vb, va), a.mk_eq_typed(tu32, va, vb));
        let h = a.mk_and(p, q); let imp = a.mk_imp(h, e); fa2(a, imp)
    };
    let r16 = {
        let eq = a.mk_eq_typed(tu32, va, vb);
        let neq = a.mk_not(eq);
        let (p, q) = (le(a, va, vb), lt(a, va, vb));
        let h = a.mk_and(p, neq); let imp = a.mk_imp(h, q); fa2(a, imp)
    };
    let r17 = {
        let a1 = add(a, va, one);
        let (p, q) = (lt(a, va, vb), le(a, a1, vb));
        let imp = a.mk_imp(p, q); fa2(a, imp)
    };
    // 18..23: monotone add/sub without overflow
    let r18 = {
        let (p1, p2, p3) = (le(a, va, vb), le(a, vb, q2), le(a, vc, q2));
        let h = mk_and_all(a, &[p1, p2, p3]);
        let (ac, bc) = (add(a, va, vc), add(a, vb, vc));
        let c = le(a, ac, bc); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let r19 = {
        let (p1, p2, p3) = (lt(a, va, vb), le(a, vb, q2), le(a, vc, q2));
        let h = mk_and_all(a, &[p1, p2, p3]);
        let (ac, bc) = (add(a, va, vc), add(a, vb, vc));
        let c = lt(a, ac, bc); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let r20 = {
        let (p1, p2) = (le(a, va, vb), le(a, vc, va));
        let h = a.mk_and(p1, p2);
        let (ac, bc) = (sub(a, va, vc), sub(a, vb, vc));
        let c = le(a, ac, bc); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let r21 = {
        let (p1, p2) = (lt(a, va, vb), le(a, vc, va));
        let h = a.mk_and(p1, p2);
        let (ac, bc) = (sub(a, va, vc), sub(a, vb, vc));
        let c = lt(a, ac, bc); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let r22 = {
        let (p1, p2) = (le(a, va, q2), le(a, vb, q2));
        let h = a.mk_and(p1, p2);
        let ab = add(a, va, vb);
        let c = le(a, va, ab); let imp = a.mk_imp(h, c); fa2(a, imp)
    };
    let r23 = {
        let ba = sub(a, vb, va);
        let (p, q) = (le(a, va, vb), le(a, ba, vb));
        let imp = a.mk_imp(p, q); fa2(a, imp)
    };
    // 24..26: shift-by-2 & stride-4 indexing
    let r24 = {
        let l = mk_step_op(a, BlockAluOp::I32Shl, va, two);
        let r = mul(a, va, four);
        let e = a.mk_eq_typed(tu32, l, r); fa1(a, e)
    };
    let r25 = {
        let (p1, p2) = (le(a, va, vb), le(a, vb, q1));
        let h = a.mk_and(p1, p2);
        let (a4, b4) = (mul(a, va, four), mul(a, vb, four));
        let c = le(a, a4, b4); let imp = a.mk_imp(h, c); fa2(a, imp)
    };
    let r26 = {
        let (p1, p2) = (lt(a, va, vb), le(a, vb, q1));
        let h = a.mk_and(p1, p2);
        let a4 = mul(a, va, four); let a4p4 = add(a, a4, four);
        let b4 = mul(a, vb, four);
        let c = le(a, a4p4, b4); let imp = a.mk_imp(h, c); fa2(a, imp)
    };
    // 27..35: predecessor, range, and memory-frame helpers
    let r27 = {
        let am1 = sub(a, va, one);
        let (p, q) = (lt(a, z, va), lt(a, am1, va));
        let imp = a.mk_imp(p, q); fa1(a, imp)
    };
    let r28 = {
        let bm1 = sub(a, vb, one);
        let (p, q) = (lt(a, va, vb), le(a, va, bm1));
        let imp = a.mk_imp(p, q); fa2(a, imp)
    };
    let r29 = {
        let (p1, p2) = (le(a, va, q2), le(a, vb, q2));
        let h = a.mk_and(p1, p2);
        let ab = add(a, va, vb);
        let c = le(a, ab, q4); let imp = a.mk_imp(h, c); fa2(a, imp)
    };
    let r30 = {
        let ac = sub(a, va, vc); let l = add(a, ac, vb);
        let ab = add(a, va, vb); let r = sub(a, ab, vc);
        let e = a.mk_eq_typed(tu32, l, r); fa3(a, e)
    };
    let r31 = {
        let (p1, p2) = (le(a, va, vb), le(a, vb, vc));
        let h = a.mk_and(p1, p2);
        let (cb, ca) = (sub(a, vc, vb), sub(a, vc, va));
        let c = le(a, cb, ca); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let r32 = {
        let ba = sub(a, vb, va);
        let (p, q) = (lt(a, va, vb), le(a, one, ba));
        let imp = a.mk_imp(p, q); fa2(a, imp)
    };
    let r33 = {
        let a4 = add(a, va, four);
        let (p1, p2) = (le(a, a4, vb), le(a, va, q2));
        let h = a.mk_and(p1, p2);
        let ba = sub(a, vb, va);
        let (q1t, q2t) = (lt(a, va, vb), le(a, four, ba));
        let c = a.mk_and(q1t, q2t); let imp = a.mk_imp(h, c); fa2(a, imp)
    };
    let r34 = {
        let (p1, p2, p3) = (le(a, va, q2), le(a, vb, q2), lt(a, vc, vb));
        let h = mk_and_all(a, &[p1, p2, p3]);
        let (ac, ab) = (add(a, va, vc), add(a, va, vb));
        let (q1t, q2t) = (lt(a, ac, ab), le(a, va, ac));
        let c = a.mk_and(q1t, q2t); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let r35 = { let c = le(a, va, va); fa1(a, c) };

    mk_and_all(
        a,
        &[
            r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
            r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35,
        ],
    )
}

fn mk_u64_fuel_laws_axiom(a: &mut HolArena) -> TermId {
    let tu64 = a.ty_u64();
    let (va, vb, vc) = (a.mk_fvar(0, tu64), a.mk_fvar(1, tu64), a.mk_fvar(2, tu64));
    let (z, lim) = (mk_u64(a, 0), mk_u64(a, 0x3FFF_FFFF_FFFF_FFFF));
    let fa1 = |a: &mut HolArena, t: TermId| a.mk_forall(0, tu64, t);
    let fa2 = |a: &mut HolArena, t: TermId| {
        let t1 = a.mk_forall(1, tu64, t);
        a.mk_forall(0, tu64, t1)
    };
    let fa3 = |a: &mut HolArena, t: TermId| {
        let t2 = a.mk_forall(2, tu64, t);
        let t1 = a.mk_forall(1, tu64, t2);
        a.mk_forall(0, tu64, t1)
    };
    let le = |a: &mut HolArena, x, y| mk_app2(a, CONST_U64_LE, x, y);
    let add = |a: &mut HolArena, x, y| mk_app2(a, CONST_U64_ADD, x, y);
    let sub = |a: &mut HolArena, x, y| mk_app2(a, CONST_U64_SUB, x, y);

    let f1 = { let c = le(a, va, va); fa1(a, c) };
    let f2 = { let c = le(a, z, va); fa1(a, c) };
    let f3 = {
        let (p1, p2, c) = (le(a, va, vb), le(a, vb, vc), le(a, va, vc));
        let h = a.mk_and(p1, p2); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let f4 = {
        let ab = add(a, va, vb);
        let (p1, p2, p3) = (le(a, va, lim), le(a, vb, lim), le(a, ab, vc));
        let h = mk_and_all(a, &[p1, p2, p3]);
        let cb = sub(a, vc, vb);
        let (q1t, q2t) = (le(a, vb, vc), le(a, va, cb));
        let c = a.mk_and(q1t, q2t); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let f5 = {
        let (p1, p2, p3) = (le(a, va, vb), le(a, vb, lim), le(a, vc, lim));
        let h = mk_and_all(a, &[p1, p2, p3]);
        let (ac, bc) = (add(a, va, vc), add(a, vb, vc));
        let c = le(a, ac, bc); let imp = a.mk_imp(h, c); fa3(a, imp)
    };
    let f6 = { let (l, r) = (add(a, va, vb), add(a, vb, va)); let e = a.mk_eq_typed(tu64, l, r); fa2(a, e) };
    let f7 = {
        let ab = add(a, va, vb); let l = add(a, ab, vc);
        let bc = add(a, vb, vc); let r = add(a, va, bc);
        let e = a.mk_eq_typed(tu64, l, r); fa3(a, e)
    };
    let f8 = { let l = add(a, va, z); let e = a.mk_eq_typed(tu64, l, va); fa1(a, e) };
    let f9 = {
        let (p1, p2) = (le(a, va, lim), le(a, vb, lim));
        let h = a.mk_and(p1, p2);
        let ab = add(a, va, vb);
        let c = le(a, va, ab); let imp = a.mk_imp(h, c); fa2(a, imp)
    };
    let f10 = { let ab = sub(a, va, vb); let c = le(a, ab, va); fa2(a, c) };
    let f11 = {
        let (ac, bc) = (sub(a, va, vc), sub(a, vb, vc));
        let (p, q) = (le(a, va, vb), le(a, ac, bc));
        let imp = a.mk_imp(p, q); fa3(a, imp)
    };

    mk_and_all(a, &[f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11])
}

pub fn instantiate_wasm_axiom(arena: &mut HolArena, kind: WasmAxiomKind) -> Thm {
    let concl = match kind {
        WasmAxiomKind::DecodeDeterminism => {
            let th = arena.ty_hash();
            let (h1, h2) = (arena.mk_fvar(0, th), arena.mk_fvar(1, th));
            let dec = arena.mk_const0(CONST_WASM_DECODE_OK);
            let (d1, d2) = (arena.mk_app(dec, h1), arena.mk_app(dec, h2));
            let (lhs, rhs) = (arena.mk_eq_typed(th, h1, h2), arena.mk_eq_typed(arena.ty_bool(), d1, d2));
            arena.mk_imp(lhs, rhs)
        }
        WasmAxiomKind::FuelMonotonicity => {
            let (h, inp) = (arena.mk_fvar(0, arena.ty_hash()), arena.mk_fvar(1, arena.ty_bytes()));
            let (f1, f2) = (arena.mk_fvar(2, arena.ty_u64()), arena.mk_fvar(3, arena.ty_u64()));
            let (e1, e2) = (mk_eval_wasm(arena, h, inp, f1), mk_eval_wasm(arena, h, inp, f2));
            let oof = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)));
            let to = arena.ty_outcome();
            let (eq1, eq2) = (arena.mk_eq_typed(to, e1, oof), arena.mk_eq_typed(to, e2, oof));
            let (ne1, ne2) = (arena.mk_not(eq1), arena.mk_not(eq2));
            let (hyp, eq) = (arena.mk_and(ne1, ne2), arena.mk_eq_typed(to, e1, e2));
            arena.mk_imp(hyp, eq)
        }
        WasmAxiomKind::OutOfFuelZero => {
            let (h, inp) = (arena.mk_fvar(0, arena.ty_hash()), arena.mk_fvar(1, arena.ty_bytes()));
            let fuel = arena.mk_fvar(2, arena.ty_u64());
            let is_ok = arena.mk_const0(CONST_WASM_IS_OK);
            let eval_f = mk_eval_wasm(arena, h, inp, fuel);
            let ok_run = arena.mk_app(is_ok, eval_f);
            let zero = arena.intern_term(TermKind::U64Lit(0));
            let eval0 = mk_eval_wasm(arena, h, inp, zero);
            let oof = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)));
            let eq = arena.mk_eq_typed(arena.ty_outcome(), eval0, oof);
            arena.mk_imp(ok_run, eq)
        }
        WasmAxiomKind::AluIdentity(op) => {
            let tu32 = arena.ty_u32();
            let a = arena.mk_fvar(0, tu32);
            let (z, one) = (arena.intern_term(TermKind::U32Lit(0)), arena.intern_term(TermKind::U32Lit(1)));
            let b = op.opcode_byte();
            let (lhs, rhs) = match op {
                SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU => (mk_wasm_step(arena, b, a, z), a),
                SymbolicAluOp::I32Mul => (mk_wasm_step(arena, b, a, one), a),
                SymbolicAluOp::I32Sub | SymbolicAluOp::I32Xor => (mk_wasm_step(arena, b, a, a), z),
                SymbolicAluOp::I32And | SymbolicAluOp::I32Or => (mk_wasm_step(arena, b, a, a), a),
                SymbolicAluOp::I32Eq | SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => (mk_wasm_step(arena, b, a, a), one),
                SymbolicAluOp::I32Ne | SymbolicAluOp::I32LtU => (mk_wasm_step(arena, b, a, a), z),
                SymbolicAluOp::I32Eqz => (
                    mk_wasm_step(arena, b, a, z),
                    mk_wasm_step(arena, SymbolicAluOp::I32Eq.opcode_byte(), a, z),
                ),
            };
            arena.mk_eq_typed(tu32, lhs, rhs)
        }
        WasmAxiomKind::AluStepEval { op, a, b } => {
            let res = crate::decisions::symbolic_eval(op, a, b);
            let (ta, tb) = (arena.intern_term(TermKind::U32Lit(a)), arena.intern_term(TermKind::U32Lit(b)));
            let lhs = mk_wasm_step(arena, op.opcode_byte(), ta, tb);
            let rhs = arena.intern_term(TermKind::U32Lit(res));
            arena.mk_eq_typed(arena.ty_u32(), lhs, rhs)
        }
    };
    Thm::pure(concl, AxiomSet::WASM_SMALL_STEP)
}

pub fn instantiate_wasm_bridge_axiom(
    arena: &mut HolArena,
    kind: WasmBridgeAxiomKind,
) -> Result<Thm, HolError> {
    let concl = match kind {
        WasmBridgeAxiomKind::OkIsOk => {
            let y = arena.mk_fvar(0, arena.ty_u32());
            let ok_y = mk_app1(arena, CONST_OUTCOME_OK_I32, y);
            mk_app1(arena, CONST_WASM_IS_OK, ok_y)
        }
        WasmBridgeAxiomKind::OkNeqOof => {
            let y = arena.mk_fvar(0, arena.ty_u32());
            let ok_y = mk_app1(arena, CONST_OUTCOME_OK_I32, y);
            let oof = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)));
            let eq = arena.mk_eq_typed(arena.ty_outcome(), ok_y, oof);
            arena.mk_not(eq)
        }
        WasmBridgeAxiomKind::OkI32LitEq { v } => {
            let tv = mk_u32(arena, v);
            let lhs = mk_app1(arena, CONST_OUTCOME_OK_I32, tv);
            let rhs = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(crate::wasm::Val::I32(v)))));
            arena.mk_eq_typed(arena.ty_outcome(), lhs, rhs)
        }
        WasmBridgeAxiomKind::VmOkInj => {
            let tu32 = arena.ty_u32();
            let (va, vb) = (arena.mk_fvar(0, tu32), arena.mk_fvar(1, tu32));
            let (oa, ob) = (mk_app1(arena, CONST_OUTCOME_OK_I32, va), mk_app1(arena, CONST_OUTCOME_OK_I32, vb));
            let hyp = arena.mk_eq_typed(arena.ty_outcome(), oa, ob);
            let eq = arena.mk_eq_typed(tu32, va, vb);
            let imp = arena.mk_imp(hyp, eq);
            let f1 = arena.mk_forall(1, tu32, imp);
            arena.mk_forall(0, tu32, f1)
        }
        WasmBridgeAxiomKind::PackWchkInputInj => {
            let tb = arena.ty_bytes();
            let (pi1, phi1, pi2, phi2) = (
                arena.mk_fvar(0, tb),
                arena.mk_fvar(1, tb),
                arena.mk_fvar(2, tb),
                arena.mk_fvar(3, tb),
            );
            let p1 = mk_app2(arena, CONST_PACK_WCHK_INPUT, pi1, phi1);
            let p2 = mk_app2(arena, CONST_PACK_WCHK_INPUT, pi2, phi2);
            let hyp = arena.mk_eq_typed(tb, p1, p2);
            let e_pi = arena.mk_eq_typed(tb, pi1, pi2);
            let e_phi = arena.mk_eq_typed(tb, phi1, phi2);
            let both = arena.mk_and(e_pi, e_phi);
            let imp = arena.mk_imp(hyp, both);
            let f3 = arena.mk_forall(3, tb, imp);
            let f2 = arena.mk_forall(2, tb, f3);
            let f1 = arena.mk_forall(1, tb, f2);
            arena.mk_forall(0, tb, f1)
        }
        WasmBridgeAxiomKind::PackWchkInputLayout => {
            let (tb, tu32) = (arena.ty_bytes(), arena.ty_u32());
            let (vpi, vphi) = (arena.mk_fvar(0, tb), arena.mk_fvar(1, tb));
            let inp = mk_app2(arena, CONST_PACK_WCHK_INPUT, vpi, vphi);
            let len_inp = mk_app1(arena, CONST_BYTES_LEN, inp);
            let len_phi = mk_app1(arena, CONST_BYTES_LEN, vphi);
            let len_pi = mk_app1(arena, CONST_BYTES_LEN, vpi);
            let max_b = mk_u32(arena, crate::holb::MAX_HOLB_BYTES as u32);
            let guard = mk_step_is1(arena, BlockAluOp::I32LeU, len_inp, max_b);

            let (u32_32, u32_36, u32_40) = (mk_u32(arena, 32), mk_u32(arena, 36), mk_u32(arena, 40));
            let off_cert = mk_step_op(arena, BlockAluOp::I32Add, u32_40, len_phi);
            let sum_len = mk_step_op(arena, BlockAluOp::I32Add, off_cert, len_pi);
            let eq_len = arena.mk_eq_typed(tu32, len_inp, sum_len);

            let hdr_cl = mk_app2(arena, CONST_BYTES_GET32, inp, u32_32);
            let eq_cl = arena.mk_eq_typed(tu32, hdr_cl, len_phi);
            let hdr_ce = mk_app2(arena, CONST_BYTES_GET32, inp, u32_36);
            let eq_ce = arena.mk_eq_typed(tu32, hdr_ce, len_pi);

            let vi = arena.mk_fvar(2, tu32);
            let phi_guard = mk_step_is1(arena, BlockAluOp::I32LtU, vi, len_phi);
            let idx_phi = mk_step_op(arena, BlockAluOp::I32Add, u32_40, vi);
            let inp_phi_i = mk_app2(arena, CONST_BYTES_GET8, inp, idx_phi);
            let phi_i = mk_app2(arena, CONST_BYTES_GET8, vphi, vi);
            let eq_phi_i = arena.mk_eq_typed(tu32, inp_phi_i, phi_i);
            let imp_phi = arena.mk_imp(phi_guard, eq_phi_i);
            let fa_phi = arena.mk_forall(2, tu32, imp_phi);

            let vj = arena.mk_fvar(3, tu32);
            let pi_guard = mk_step_is1(arena, BlockAluOp::I32LtU, vj, len_pi);
            let idx_pi = mk_step_op(arena, BlockAluOp::I32Add, off_cert, vj);
            let inp_pi_j = mk_app2(arena, CONST_BYTES_GET8, inp, idx_pi);
            let pi_j = mk_app2(arena, CONST_BYTES_GET8, vpi, vj);
            let eq_pi_j = arena.mk_eq_typed(tu32, inp_pi_j, pi_j);
            let imp_pi = arena.mk_imp(pi_guard, eq_pi_j);
            let fa_pi = arena.mk_forall(3, tu32, imp_pi);

            let body = mk_and_all(arena, &[eq_len, eq_cl, eq_ce, fa_phi, fa_pi]);
            let imp = arena.mk_imp(guard, body);
            let f1 = arena.mk_forall(1, tb, imp);
            arena.mk_forall(0, tb, f1)
        }
        WasmBridgeAxiomKind::BytesExt => {
            let (tb, tu32) = (arena.ty_bytes(), arena.ty_u32());
            let (vb1, vb2, vi) = (arena.mk_fvar(0, tb), arena.mk_fvar(1, tb), arena.mk_fvar(2, tu32));
            let (l1, l2) = (mk_app1(arena, CONST_BYTES_LEN, vb1), mk_app1(arena, CONST_BYTES_LEN, vb2));
            let eq_len = arena.mk_eq_typed(tu32, l1, l2);
            let lt_i = mk_step_is1(arena, BlockAluOp::I32LtU, vi, l1);
            let (g1, g2) = (mk_app2(arena, CONST_BYTES_GET8, vb1, vi), mk_app2(arena, CONST_BYTES_GET8, vb2, vi));
            let eq_g = arena.mk_eq_typed(tu32, g1, g2);
            let imp_i = arena.mk_imp(lt_i, eq_g);
            let fa_i = arena.mk_forall(2, tu32, imp_i);
            // BYTES_LEN saturates for oversized mathematical byte strings. Full
            // U32 extensionality would force Bytes finite, contradicting total
            // injective pair-packing. Only observable lengths are extensional.
            let cap = mk_u32(arena, crate::holb::MAX_HOLB_BYTES as u32);
            let observable = mk_step_is1(arena, BlockAluOp::I32LeU, l1, cap);
            let same = arena.mk_and(eq_len, fa_i);
            let hyp = arena.mk_and(observable, same);
            let eq_b = arena.mk_eq_typed(tb, vb1, vb2);
            let imp = arena.mk_imp(hyp, eq_b);
            let f1 = arena.mk_forall(1, tb, imp);
            arena.mk_forall(0, tb, f1)
        }
        WasmBridgeAxiomKind::BytesGet32Le => {
            let tb = arena.ty_bytes();
            mk_le_get32_formula(arena, tb, CONST_BYTES_GET8, CONST_BYTES_GET32)
        }
        WasmBridgeAxiomKind::VmMem32Le => {
            let ts = arena.ty_vm_state();
            mk_le_get32_formula(arena, ts, CONST_VM_MEM8, CONST_VM_MEM32)
        }
        WasmBridgeAxiomKind::EvalViaVmRun => {
            let (th, tb, tu64, to) = (arena.ty_hash(), arena.ty_bytes(), arena.ty_u64(), arena.ty_outcome());
            let (vh, vinp, vf) = (arena.mk_fvar(0, th), arena.mk_fvar(1, tb), arena.mk_fvar(2, tu64));
            let lhs = mk_eval_wasm(arena, vh, vinp, vf);
            let s0 = mk_app3(arena, CONST_VM_INIT, vh, vinp, vf);
            let r = mk_app2(arena, CONST_VM_RUN, vh, s0);
            let rhs = mk_app1(arena, CONST_VM_RESULT, r);
            let eq = arena.mk_eq_typed(to, lhs, rhs);
            let f2 = arena.mk_forall(2, tu64, eq);
            let f1 = arena.mk_forall(1, tb, f2);
            arena.mk_forall(0, th, f1)
        }
        WasmBridgeAxiomKind::VmRunBasics => {
            let (th, ts, to) = (arena.ty_hash(), arena.ty_vm_state(), arena.ty_outcome());
            let (vh, vs) = (arena.mk_fvar(0, th), arena.mk_fvar(1, ts));
            let run_hs = mk_app2(arena, CONST_VM_RUN, vh, vs);
            // 1. forall h s. VM_DONE (VM_RUN h s)
            let p1 = {
                let d = mk_app1(arena, CONST_VM_DONE, run_hs);
                let f1 = arena.mk_forall(1, ts, d);
                arena.mk_forall(0, th, f1)
            };
            // 2. forall h s. VM_DONE s ==> VM_RUN h s = s
            let p2 = {
                let ds = mk_app1(arena, CONST_VM_DONE, vs);
                let eq = arena.mk_eq_typed(ts, run_hs, vs);
                let imp = arena.mk_imp(ds, eq);
                let f1 = arena.mk_forall(1, ts, imp);
                arena.mk_forall(0, th, f1)
            };
            // 3. forall s. VM_DONE s ==> ((VM_RET_OK s ==> VM_RESULT s = OUTCOME_OK_I32 (VM_RET_VAL s)) /\ (~VM_RET_OK s ==> ~WASM_IS_OK (VM_RESULT s)))
            let p3 = {
                let ds = mk_app1(arena, CONST_VM_DONE, vs);
                let rok = mk_app1(arena, CONST_VM_RET_OK, vs);
                let rval = mk_app1(arena, CONST_VM_RET_VAL, vs);
                let res = mk_app1(arena, CONST_VM_RESULT, vs);
                let ok_v = mk_app1(arena, CONST_OUTCOME_OK_I32, rval);
                let eq_res = arena.mk_eq_typed(to, res, ok_v);
                let imp_ok = arena.mk_imp(rok, eq_res);
                let n_rok = arena.mk_not(rok);
                let is_ok_res = mk_app1(arena, CONST_WASM_IS_OK, res);
                let n_is_ok = arena.mk_not(is_ok_res);
                let imp_trap = arena.mk_imp(n_rok, n_is_ok);
                let both = arena.mk_and(imp_ok, imp_trap);
                let imp = arena.mk_imp(ds, both);
                arena.mk_forall(1, ts, imp)
            };
            mk_and_all(arena, &[p1, p2, p3])
        }
        WasmBridgeAxiomKind::VmFuelInd => {
            let (ts, tb) = (arena.ty_vm_state(), arena.ty_bool());
            let pty = arena.ty_fun(ts, tb);
            let (vp, vs, vs2) = (arena.mk_fvar(0, pty), arena.mk_fvar(1, ts), arena.mk_fvar(2, ts));
            let lt = mk_app2(arena, CONST_VM_FUEL_LT, vs2, vs);
            let ps2 = arena.mk_app(vp, vs2);
            let ih_body = arena.mk_imp(lt, ps2);
            let ih = arena.mk_forall(2, ts, ih_body);
            let ps = arena.mk_app(vp, vs);
            let step = arena.mk_imp(ih, ps);
            let hyp = arena.mk_forall(1, ts, step);
            let concl_all = arena.mk_forall(1, ts, ps);
            let imp = arena.mk_imp(hyp, concl_all);
            arena.mk_forall(0, pty, imp)
        }
        WasmBridgeAxiomKind::VmFuelTrans => {
            let ts = arena.ty_vm_state();
            let (s1, s2, s3) = (arena.mk_fvar(0, ts), arena.mk_fvar(1, ts), arena.mk_fvar(2, ts));
            let l12 = mk_app2(arena, CONST_VM_FUEL_LT, s1, s2);
            let l23 = mk_app2(arena, CONST_VM_FUEL_LT, s2, s3);
            let l13 = mk_app2(arena, CONST_VM_FUEL_LT, s1, s3);
            let hyp = arena.mk_and(l12, l23);
            let imp = arena.mk_imp(hyp, l13);
            let f2 = arena.mk_forall(2, ts, imp);
            let f1 = arena.mk_forall(1, ts, f2);
            arena.mk_forall(0, ts, f1)
        }
        WasmBridgeAxiomKind::U32LogicCmp => mk_u32_logic_cmp_axiom(arena),
        WasmBridgeAxiomKind::U32RingArith => mk_u32_ring_arith_axiom(arena),
        WasmBridgeAxiomKind::U64FuelLaws => mk_u64_fuel_laws_axiom(arena),
        WasmBridgeAxiomKind::U32LitNeq { a, b } => {
            if a == b {
                return Err(HolError::InvalidHolb("wasm bridge: U32LitNeq requires a != b"));
            }
            let (ta, tb) = (mk_u32(arena, a), mk_u32(arena, b));
            let eq = arena.mk_eq_typed(arena.ty_u32(), ta, tb);
            arena.mk_not(eq)
        }
        WasmBridgeAxiomKind::U32AluEval { op_byte, a, b } => {
            let Some(op) = BlockAluOp::from_opcode_byte(op_byte) else {
                return Err(HolError::InvalidHolb("wasm bridge: unsupported BlockAluOp opcode"));
            };
            let res = crate::decisions::block_eval(op, a, b);
            let (ta, tb) = (mk_u32(arena, a), mk_u32(arena, b));
            let lhs = mk_wasm_step(arena, op_byte, ta, tb);
            let rhs = mk_u32(arena, res);
            arena.mk_eq_typed(arena.ty_u32(), lhs, rhs)
        }
        WasmBridgeAxiomKind::U64FuelEval { a, b } => {
            if a > b || b > 0x3FFF_FFFF_FFFF_FFFF {
                return Err(HolError::InvalidHolb("wasm bridge: U64FuelEval out of range"));
            }
            let tu64 = arena.ty_u64();
            let (ta, tb) = (mk_u64(arena, a), mk_u64(arena, b));
            let le_ab = mk_app2(arena, CONST_U64_LE, ta, tb);
            let sub_ba = mk_app2(arena, CONST_U64_SUB, tb, ta);
            let diff_t = mk_u64(arena, b - a);
            let eq_sub = arena.mk_eq_typed(tu64, sub_ba, diff_t);
            let add_ab = mk_app2(arena, CONST_U64_ADD, ta, tb);
            let sum_t = mk_u64(arena, a + b);
            let eq_add = arena.mk_eq_typed(tu64, add_ab, sum_t);
            mk_and_all(arena, &[le_ab, eq_sub, eq_add])
        }
    };
    Ok(Thm::pure(concl, AxiomSet::WASM_BYTECODE_BRIDGE))
}
