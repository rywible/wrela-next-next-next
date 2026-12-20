use crate::hol::{
    AxiomSet, HolArena, TermId, TermKind, Thm, CONST_EVAL_WASM, CONST_OUTCOME_OK_I32,
    CONST_WASM_DECODE_OK, CONST_WASM_IS_OK, CONST_WASM_STEP,
};
use crate::isa::AluOp;
use crate::wasm::{Trap, VmOutcome};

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
            let res = op.eval(a, b);
            let (ta, tb) = (arena.intern_term(TermKind::U32Lit(a)), arena.intern_term(TermKind::U32Lit(b)));
            let lhs = mk_wasm_step(arena, op.opcode_byte(), ta, tb);
            let rhs = arena.intern_term(TermKind::U32Lit(res));
            arena.mk_eq_typed(arena.ty_u32(), lhs, rhs)
        }
    };
    Thm::pure(concl, AxiomSet::WASM_SMALL_STEP)
}

pub fn instantiate_wasm_bridge_axiom(arena: &mut HolArena, kind: WasmBridgeAxiomKind) -> Thm {
    let y = arena.mk_fvar(0, arena.ty_u32());
    let ok_c = arena.mk_const0(CONST_OUTCOME_OK_I32);
    let ok_y = arena.mk_app(ok_c, y);
    let concl = match kind {
        WasmBridgeAxiomKind::OkIsOk => {
            let is_ok = arena.mk_const0(CONST_WASM_IS_OK);
            arena.mk_app(is_ok, ok_y)
        }
        WasmBridgeAxiomKind::OkNeqOof => {
            let oof = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)));
            let eq = arena.mk_eq_typed(arena.ty_outcome(), ok_y, oof);
            arena.mk_not(eq)
        }
    };
    Thm::pure(concl, AxiomSet::WASM_BYTECODE_BRIDGE)
}
