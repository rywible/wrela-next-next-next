//! Structured `CheckIR` representation for verified `ChkISA` checkers
//! (Stage 4 PR-49, `.audit/m2_locked_abi_spec.md` §5.4).
//!
//! Zero external crates, zero `unsafe`, and zero panics in production code.

use holw_core::hol::TermId;

/// Logical variable identifier in `CheckIR`, lowered onto `ChkISA` registers `r0..r13`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub u32);

/// All 12 binary ALU operations supported by 23-opcode 64-bit `ChkISA` (§2.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOpKind {
    Add,
    Sub,
    Mul,
    DivU,
    ModU,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    Eq,
    LtU,
}

impl BinOpKind {
    /// Returns the exact Lock 1 §2.2 `ChkISA` opcode byte (`2..=13`).
    pub const fn opcode(self) -> u8 {
        match self {
            Self::Add => archive_theories::chkvm::OP_ADD,
            Self::Sub => archive_theories::chkvm::OP_SUB,
            Self::Mul => archive_theories::chkvm::OP_MUL,
            Self::DivU => archive_theories::chkvm::OP_DIVU,
            Self::ModU => archive_theories::chkvm::OP_MODU,
            Self::And => archive_theories::chkvm::OP_AND,
            Self::Or => archive_theories::chkvm::OP_OR,
            Self::Xor => archive_theories::chkvm::OP_XOR,
            Self::Shl => archive_theories::chkvm::OP_SHL,
            Self::ShrU => archive_theories::chkvm::OP_SHRU,
            Self::Eq => archive_theories::chkvm::OP_EQ,
            Self::LtU => archive_theories::chkvm::OP_LTU,
        }
    }
}

/// Fixed little-endian memory access widths in `ChkISA` (§2.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MemWidth {
    U8,
    U32,
    U64,
}

impl MemWidth {
    /// Byte width (`1`, `4`, or `8`).
    pub const fn byte_len(self) -> u32 {
        match self {
            Self::U8 => 1,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }

    /// Exact Lock 1 §2.2 `LOAD*` opcode (`14..=16`).
    pub const fn load_opcode(self) -> u8 {
        match self {
            Self::U8 => archive_theories::chkvm::OP_LOAD8,
            Self::U32 => archive_theories::chkvm::OP_LOAD32,
            Self::U64 => archive_theories::chkvm::OP_LOAD64,
        }
    }

    /// Exact Lock 1 §2.2 `STORE*` opcode (`17..=19`).
    pub const fn store_opcode(self) -> u8 {
        match self {
            Self::U8 => archive_theories::chkvm::OP_STORE8,
            Self::U32 => archive_theories::chkvm::OP_STORE32,
            Self::U64 => archive_theories::chkvm::OP_STORE64,
        }
    }
}

/// Immediate halt status code emitted by `HALT dst` (§2.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ReturnCode {
    Reject = 0,
    Accept = 1,
    Fallback = 2,
}

impl ReturnCode {
    pub const fn code(self) -> u8 {
        self as u8
    }
}

/// Value operand for `Let`, `BinOp`, and `Store`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Operand {
    Var(VarId),
    Const(u64),
}

impl From<VarId> for Operand {
    fn from(v: VarId) -> Self {
        Self::Var(v)
    }
}

impl From<u64> for Operand {
    fn from(c: u64) -> Self {
        Self::Const(c)
    }
}

/// Loop invariant descriptor attached to `CheckIR::While` (§5.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoopInvHol {
    /// Human-readable invariant label (used in diagnostics and proof lookup).
    pub label: String,
    /// Optional HOL-W invariant term `Inv : (Nat -> Bv64) -> (Nat -> Byte) -> Nat -> bool`.
    pub inv_hol: Option<TermId>,
}

impl LoopInvHol {
    pub fn named(label: impl Into<String>) -> Self {
        Self {
            label: label.into(),
            inv_hol: None,
        }
    }

    pub fn with_term(label: impl Into<String>, inv_hol: TermId) -> Self {
        Self {
            label: label.into(),
            inv_hol: Some(inv_hol),
        }
    }
}

/// Structured checker IR lowered statically to 23-opcode 64-bit `ChkISA` (§5.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckIR {
    /// Assign a constant or variable into `dst`.
    Let { dst: VarId, val: Operand },
    /// Binary 64-bit unsigned ALU operation: `dst = lhs op rhs`.
    BinOp {
        dst: VarId,
        op: BinOpKind,
        lhs: Operand,
        rhs: Operand,
    },
    /// Little-endian load: `dst = mem_width[base + off]`.
    Load {
        dst: VarId,
        width: MemWidth,
        base: VarId,
        off: u8,
    },
    /// Little-endian store: `mem_width[base + off] = val`.
    Store {
        val: Operand,
        width: MemWidth,
        base: VarId,
        off: u8,
    },
    /// Sequential composition of statements.
    Seq(Vec<CheckIR>),
    /// Branch on `cond == 0`: executes `then_br` when `cond == 0`, else `else_br`.
    IfZero {
        cond: VarId,
        then_br: Box<CheckIR>,
        else_br: Box<CheckIR>,
    },
    /// Pre-tested loop: repeats `body` while `cond != 0` (exits when `cond == 0`).
    /// Annotated with HOL-W loop invariant metadata (`inv_hol`) for `vm_run_loop_ind`.
    While {
        cond: VarId,
        inv_hol: LoopInvHol,
        body: Box<CheckIR>,
    },
    /// Early-exit guard: halts with `on_zero` iff `cond == 0`; otherwise falls through.
    Guard { cond: VarId, on_zero: ReturnCode },
    /// Immediate `HALT 0 | 1 | 2`.
    Return(ReturnCode),
}

/// Ergonomic builder for constructing `CheckIR` sequences cleanly.
#[derive(Debug, Default)]
pub struct IrBuilder {
    stmts: Vec<CheckIR>,
}

impl IrBuilder {
    pub fn new() -> Self {
        Self { stmts: Vec::new() }
    }

    pub fn push(&mut self, stmt: CheckIR) -> &mut Self {
        self.stmts.push(stmt);
        self
    }

    pub fn extend<I: IntoIterator<Item = CheckIR>>(&mut self, iter: I) -> &mut Self {
        self.stmts.extend(iter);
        self
    }

    pub fn let_const(&mut self, dst: VarId, val: u64) -> &mut Self {
        self.push(CheckIR::Let {
            dst,
            val: Operand::Const(val),
        })
    }

    pub fn let_var(&mut self, dst: VarId, src: VarId) -> &mut Self {
        self.push(CheckIR::Let {
            dst,
            val: Operand::Var(src),
        })
    }

    pub fn binop(
        &mut self,
        dst: VarId,
        op: BinOpKind,
        lhs: impl Into<Operand>,
        rhs: impl Into<Operand>,
    ) -> &mut Self {
        self.push(CheckIR::BinOp {
            dst,
            op,
            lhs: lhs.into(),
            rhs: rhs.into(),
        })
    }

    pub fn load(&mut self, dst: VarId, width: MemWidth, base: VarId, off: u8) -> &mut Self {
        self.push(CheckIR::Load {
            dst,
            width,
            base,
            off,
        })
    }

    pub fn store(
        &mut self,
        val: impl Into<Operand>,
        width: MemWidth,
        base: VarId,
        off: u8,
    ) -> &mut Self {
        self.push(CheckIR::Store {
            val: val.into(),
            width,
            base,
            off,
        })
    }

    pub fn guard(&mut self, cond: VarId, on_zero: ReturnCode) -> &mut Self {
        self.push(CheckIR::Guard { cond, on_zero })
    }

    pub fn guard_reject(&mut self, cond: VarId) -> &mut Self {
        self.guard(cond, ReturnCode::Reject)
    }

    pub fn guard_fallback(&mut self, cond: VarId) -> &mut Self {
        self.guard(cond, ReturnCode::Fallback)
    }

    pub fn if_zero(&mut self, cond: VarId, then_br: CheckIR, else_br: CheckIR) -> &mut Self {
        self.push(CheckIR::IfZero {
            cond,
            then_br: Box::new(then_br),
            else_br: Box::new(else_br),
        })
    }

    pub fn while_nz(&mut self, cond: VarId, inv_hol: LoopInvHol, body: CheckIR) -> &mut Self {
        self.push(CheckIR::While {
            cond,
            inv_hol,
            body: Box::new(body),
        })
    }

    pub fn ret(&mut self, code: ReturnCode) -> &mut Self {
        self.push(CheckIR::Return(code))
    }

    pub fn build(self) -> CheckIR {
        if self.stmts.len() == 1 {
            match self.stmts.into_iter().next() {
                Some(single) => single,
                None => CheckIR::Seq(Vec::new()),
            }
        } else {
            CheckIR::Seq(self.stmts)
        }
    }
}
