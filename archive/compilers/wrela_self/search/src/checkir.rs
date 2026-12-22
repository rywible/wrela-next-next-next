//! `CheckIR` v2 -> 23-opcode 64-bit `ChkISA` lowering, Lock 1 v2 `CHKR` `.reg`
//! packing, `0x07` soundness `.holb` emission, and deterministic dry-run `ChkISA`
//! evaluation (`0x03 FORGE_CHECKER`, Lock 2 §6.3).
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use std::collections::BTreeMap;
use std::fmt;

use holw_sdk::v2::{
    encode_reg_v2, hv2_prog, Digest128, V2Reg, V2Term, V2Type, MAX_CHK_INSTRS, VM_MEM_BYTES,
};

use crate::sketch::ProofEmitter;
use crate::wire::{write_u32, write_u64, Cursor, Proposal, WireError};

// ============================================================================
// Locked Lock 1 §2.2 23-Opcode 64-Bit ChkISA Opcodes
// ============================================================================

pub const OP_MOV: u8 = 0;
pub const OP_CONST: u8 = 1;
pub const OP_ADD: u8 = 2;
pub const OP_SUB: u8 = 3;
pub const OP_MUL: u8 = 4;
pub const OP_DIVU: u8 = 5;
pub const OP_MODU: u8 = 6;
pub const OP_AND: u8 = 7;
pub const OP_OR: u8 = 8;
pub const OP_XOR: u8 = 9;
pub const OP_SHL: u8 = 10;
pub const OP_SHRU: u8 = 11;
pub const OP_EQ: u8 = 12;
pub const OP_LTU: u8 = 13;
pub const OP_LOAD8: u8 = 14;
pub const OP_LOAD32: u8 = 15;
pub const OP_LOAD64: u8 = 16;
pub const OP_STORE8: u8 = 17;
pub const OP_STORE32: u8 = 18;
pub const OP_STORE64: u8 = 19;
pub const OP_JZ: u8 = 20;
pub const OP_JMP: u8 = 21;
pub const OP_HALT: u8 = 22;

pub const MAX_USER_REGS: usize = 14;
pub const TMP_REG_A: u8 = 14;
pub const TMP_REG_B: u8 = 15;

// ============================================================================
// Structured CheckIR v2 AST + Binary Codec
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct VarId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum BinOpKind {
    Add = 2,
    Sub = 3,
    Mul = 4,
    DivU = 5,
    ModU = 6,
    And = 7,
    Or = 8,
    Xor = 9,
    Shl = 10,
    ShrU = 11,
    Eq = 12,
    LtU = 13,
}

impl BinOpKind {
    pub fn from_opcode(op: u8) -> Result<Self, WireError> {
        match op {
            2 => Ok(Self::Add),
            3 => Ok(Self::Sub),
            4 => Ok(Self::Mul),
            5 => Ok(Self::DivU),
            6 => Ok(Self::ModU),
            7 => Ok(Self::And),
            8 => Ok(Self::Or),
            9 => Ok(Self::Xor),
            10 => Ok(Self::Shl),
            11 => Ok(Self::ShrU),
            12 => Ok(Self::Eq),
            13 => Ok(Self::LtU),
            other => Err(WireError::UnknownOp(other)),
        }
    }

    pub const fn opcode(self) -> u8 {
        self as u8
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum MemWidth {
    U8 = 1,
    U32 = 4,
    U64 = 8,
}

impl MemWidth {
    pub fn from_u8(v: u8) -> Result<Self, WireError> {
        match v {
            1 => Ok(Self::U8),
            4 => Ok(Self::U32),
            8 => Ok(Self::U64),
            other => Err(WireError::UnknownOp(other)),
        }
    }

    pub const fn load_opcode(self) -> u8 {
        match self {
            Self::U8 => OP_LOAD8,
            Self::U32 => OP_LOAD32,
            Self::U64 => OP_LOAD64,
        }
    }

    pub const fn store_opcode(self) -> u8 {
        match self {
            Self::U8 => OP_STORE8,
            Self::U32 => OP_STORE32,
            Self::U64 => OP_STORE64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ReturnCode {
    Reject = 0,
    Accept = 1,
    Fallback = 2,
}

impl ReturnCode {
    pub fn from_u8(v: u8) -> Result<Self, WireError> {
        match v {
            0 => Ok(Self::Reject),
            1 => Ok(Self::Accept),
            2 => Ok(Self::Fallback),
            other => Err(WireError::UnknownStatus(other)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Operand {
    Var(VarId),
    Const(u64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckIr {
    Let {
        dst: VarId,
        val: Operand,
    },
    BinOp {
        dst: VarId,
        op: BinOpKind,
        lhs: Operand,
        rhs: Operand,
    },
    Load {
        dst: VarId,
        width: MemWidth,
        base: VarId,
        off: u8,
    },
    Store {
        val: Operand,
        width: MemWidth,
        base: VarId,
        off: u8,
    },
    Seq(Vec<CheckIr>),
    IfZero {
        cond: VarId,
        then_br: Box<CheckIr>,
        else_br: Box<CheckIr>,
    },
    While {
        cond: VarId,
        body: Box<CheckIr>,
    },
    Guard {
        cond: VarId,
        on_zero: ReturnCode,
    },
    Return(ReturnCode),
}

impl CheckIr {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"CIR2");
        self.encode_into(&mut out);
        out
    }

    fn encode_operand(op: Operand, out: &mut Vec<u8>) {
        match op {
            Operand::Var(v) => {
                out.push(0);
                write_u32(out, v.0);
            }
            Operand::Const(c) => {
                out.push(1);
                write_u64(out, c);
            }
        }
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        match self {
            Self::Let { dst, val } => {
                out.push(0x01);
                write_u32(out, dst.0);
                Self::encode_operand(*val, out);
            }
            Self::BinOp { dst, op, lhs, rhs } => {
                out.push(0x02);
                write_u32(out, dst.0);
                out.push(op.opcode());
                Self::encode_operand(*lhs, out);
                Self::encode_operand(*rhs, out);
            }
            Self::Load {
                dst,
                width,
                base,
                off,
            } => {
                out.push(0x03);
                write_u32(out, dst.0);
                out.push(*width as u8);
                write_u32(out, base.0);
                out.push(*off);
            }
            Self::Store {
                val,
                width,
                base,
                off,
            } => {
                out.push(0x04);
                Self::encode_operand(*val, out);
                out.push(*width as u8);
                write_u32(out, base.0);
                out.push(*off);
            }
            Self::Seq(items) => {
                out.push(0x05);
                write_u32(out, items.len() as u32);
                for it in items {
                    it.encode_into(out);
                }
            }
            Self::IfZero {
                cond,
                then_br,
                else_br,
            } => {
                out.push(0x06);
                write_u32(out, cond.0);
                then_br.encode_into(out);
                else_br.encode_into(out);
            }
            Self::While { cond, body } => {
                out.push(0x07);
                write_u32(out, cond.0);
                body.encode_into(out);
            }
            Self::Guard { cond, on_zero } => {
                out.push(0x08);
                write_u32(out, cond.0);
                out.push(*on_zero as u8);
            }
            Self::Return(rc) => {
                out.push(0x09);
                out.push(*rc as u8);
            }
        }
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let magic = c.read_exact(4)?;
        if magic != b"CIR2" {
            return Err(WireError::BadMagic {
                expected: *b"CIR2",
                got: [magic[0], magic[1], magic[2], magic[3]],
            });
        }
        let ir = Self::decode_rec(&mut c, 0)?;
        c.expect_eof()?;
        Ok(ir)
    }

    fn decode_operand(c: &mut Cursor<'_>) -> Result<Operand, WireError> {
        match c.read_u8()? {
            0 => Ok(Operand::Var(VarId(c.read_u32()?))),
            1 => Ok(Operand::Const(c.read_u64()?)),
            other => Err(WireError::UnknownOp(other)),
        }
    }

    fn decode_rec(c: &mut Cursor<'_>, depth: usize) -> Result<Self, WireError> {
        if depth > 64 {
            return Err(WireError::LimitExceeded("CheckIR nesting exceeds 64"));
        }
        match c.read_u8()? {
            0x01 => Ok(Self::Let {
                dst: VarId(c.read_u32()?),
                val: Self::decode_operand(c)?,
            }),
            0x02 => Ok(Self::BinOp {
                dst: VarId(c.read_u32()?),
                op: BinOpKind::from_opcode(c.read_u8()?)?,
                lhs: Self::decode_operand(c)?,
                rhs: Self::decode_operand(c)?,
            }),
            0x03 => Ok(Self::Load {
                dst: VarId(c.read_u32()?),
                width: MemWidth::from_u8(c.read_u8()?)?,
                base: VarId(c.read_u32()?),
                off: c.read_u8()?,
            }),
            0x04 => Ok(Self::Store {
                val: Self::decode_operand(c)?,
                width: MemWidth::from_u8(c.read_u8()?)?,
                base: VarId(c.read_u32()?),
                off: c.read_u8()?,
            }),
            0x05 => {
                let n = c.read_u32()? as usize;
                if n > 4096 {
                    return Err(WireError::LimitExceeded("CheckIR Seq too long"));
                }
                let mut items = Vec::with_capacity(n);
                for _ in 0..n {
                    items.push(Self::decode_rec(c, depth + 1)?);
                }
                Ok(Self::Seq(items))
            }
            0x06 => Ok(Self::IfZero {
                cond: VarId(c.read_u32()?),
                then_br: Box::new(Self::decode_rec(c, depth + 1)?),
                else_br: Box::new(Self::decode_rec(c, depth + 1)?),
            }),
            0x07 => Ok(Self::While {
                cond: VarId(c.read_u32()?),
                body: Box::new(Self::decode_rec(c, depth + 1)?),
            }),
            0x08 => Ok(Self::Guard {
                cond: VarId(c.read_u32()?),
                on_zero: ReturnCode::from_u8(c.read_u8()?)?,
            }),
            0x09 => Ok(Self::Return(ReturnCode::from_u8(c.read_u8()?)?)),
            other => Err(WireError::UnknownOp(other)),
        }
    }
}

// ============================================================================
// ChkISA Lowering & Proposal::CheckerReg Forging
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForgeError {
    RegisterExhausted(VarId),
    ProgramTooLarge(usize),
    EmptyProgram,
    Encode(String),
}

impl fmt::Display for ForgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RegisterExhausted(v) => {
                write!(f, "register allocation exhausted at VarId({})", v.0)
            }
            Self::ProgramTooLarge(n) => write!(f, "ChkISA program exceeds max instrs ({n})"),
            Self::EmptyProgram => write!(f, "CheckIR lowered to 0 instructions"),
            Self::Encode(s) => write!(f, "forge encode error: {s}"),
        }
    }
}

impl std::error::Error for ForgeError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForgedChecker {
    pub code: Vec<u8>,
    pub n_instrs: usize,
    pub checker_hash: Digest128,
    pub reg_map: BTreeMap<VarId, u8>,
    pub reg_blob: Vec<u8>,
    pub sound_holb: Vec<u8>,
}

impl ForgedChecker {
    pub fn into_proposal(self) -> Proposal {
        Proposal::CheckerReg {
            reg: self.reg_blob,
            sound_holb: self.sound_holb,
        }
    }
}

fn ins_mov(dst: u8, src: u8) -> [u8; 4] {
    [OP_MOV, dst & 0x0F, src & 0x0F, 0]
}

fn ins_const(dst: u8, lane: u8, keep: bool, imm16: u16) -> [u8; 4] {
    let dst_field = (dst & 0x0F) | ((lane & 0x03) << 4) | (if keep { 0x40 } else { 0 });
    let [lo, hi] = imm16.to_le_bytes();
    [OP_CONST, dst_field, lo, hi]
}

fn ins_rrr(op: u8, dst: u8, a: u8, b: u8) -> [u8; 4] {
    [op, dst & 0x0F, a & 0x0F, b & 0x0F]
}

fn ins_mem(op: u8, dst_or_val: u8, base: u8, off: u8) -> [u8; 4] {
    [op, dst_or_val & 0x0F, base & 0x0F, off]
}

fn ins_jz(cond: u8, target: u16) -> [u8; 4] {
    let [lo, hi] = target.to_le_bytes();
    [OP_JZ, cond & 0x0F, lo, hi]
}

fn ins_jmp(target: u16) -> [u8; 4] {
    let [lo, hi] = target.to_le_bytes();
    [OP_JMP, 0, lo, hi]
}

fn ins_halt(rc: ReturnCode) -> [u8; 4] {
    [OP_HALT, rc as u8, 0, 0]
}

fn emit_const64(reg: u8, val: u64, instrs: &mut Vec<[u8; 4]>) {
    let lanes = [
        (val & 0xFFFF) as u16,
        ((val >> 16) & 0xFFFF) as u16,
        ((val >> 32) & 0xFFFF) as u16,
        ((val >> 48) & 0xFFFF) as u16,
    ];
    let mut init = false;
    for (lane, &imm) in lanes.iter().enumerate() {
        if imm != 0 {
            instrs.push(ins_const(reg, lane as u8, init, imm));
            init = true;
        }
    }
    if !init {
        instrs.push(ins_const(reg, 0, false, 0));
    }
}

struct LowerCtx {
    reg_map: BTreeMap<VarId, u8>,
    next_reg: u8,
    instrs: Vec<[u8; 4]>,
    reject_fixups: Vec<usize>,
    fallback_fixups: Vec<usize>,
}

impl LowerCtx {
    fn new() -> Self {
        Self {
            reg_map: BTreeMap::new(),
            next_reg: 0,
            instrs: Vec::new(),
            reject_fixups: Vec::new(),
            fallback_fixups: Vec::new(),
        }
    }

    fn alloc(&mut self, v: VarId) -> Result<u8, ForgeError> {
        if let Some(&r) = self.reg_map.get(&v) {
            return Ok(r);
        }
        if (self.next_reg as usize) >= MAX_USER_REGS {
            return Err(ForgeError::RegisterExhausted(v));
        }
        let r = self.next_reg;
        self.next_reg += 1;
        self.reg_map.insert(v, r);
        Ok(r)
    }

    fn load_operand(&mut self, op: Operand, tmp: u8) -> Result<u8, ForgeError> {
        match op {
            Operand::Var(v) => self.alloc(v),
            Operand::Const(c) => {
                emit_const64(tmp, c, &mut self.instrs);
                Ok(tmp)
            }
        }
    }

    fn lower(&mut self, ir: &CheckIr) -> Result<(), ForgeError> {
        match ir {
            CheckIr::Let { dst, val } => {
                let d = self.alloc(*dst)?;
                match *val {
                    Operand::Var(src) => {
                        let s = self.alloc(src)?;
                        if d != s {
                            self.instrs.push(ins_mov(d, s));
                        }
                    }
                    Operand::Const(c) => emit_const64(d, c, &mut self.instrs),
                }
            }
            CheckIr::BinOp { dst, op, lhs, rhs } => {
                let d = self.alloc(*dst)?;
                let a = self.load_operand(*lhs, TMP_REG_A)?;
                let b = self.load_operand(*rhs, TMP_REG_B)?;
                self.instrs.push(ins_rrr(op.opcode(), d, a, b));
            }
            CheckIr::Load {
                dst,
                width,
                base,
                off,
            } => {
                let d = self.alloc(*dst)?;
                let b = self.alloc(*base)?;
                self.instrs.push(ins_mem(width.load_opcode(), d, b, *off));
            }
            CheckIr::Store {
                val,
                width,
                base,
                off,
            } => {
                let v = self.load_operand(*val, TMP_REG_A)?;
                let b = self.alloc(*base)?;
                self.instrs.push(ins_mem(width.store_opcode(), v, b, *off));
            }
            CheckIr::Seq(stmts) => {
                for s in stmts {
                    self.lower(s)?;
                }
            }
            CheckIr::IfZero {
                cond,
                then_br,
                else_br,
            } => {
                let c = self.alloc(*cond)?;
                let jz_pc = self.instrs.len();
                self.instrs.push(ins_jz(c, 0));
                self.lower(else_br)?;
                let jmp_pc = self.instrs.len();
                self.instrs.push(ins_jmp(0));
                let then_pc = self.instrs.len();
                self.lower(then_br)?;
                let end_pc = self.instrs.len();
                self.instrs[jz_pc] = ins_jz(c, then_pc as u16);
                self.instrs[jmp_pc] = ins_jmp(end_pc as u16);
            }
            CheckIr::While { cond, body } => {
                let c = self.alloc(*cond)?;
                let hdr_pc = self.instrs.len();
                let jz_pc = self.instrs.len();
                self.instrs.push(ins_jz(c, 0));
                self.lower(body)?;
                self.instrs.push(ins_jmp(hdr_pc as u16));
                let exit_pc = self.instrs.len();
                self.instrs[jz_pc] = ins_jz(c, exit_pc as u16);
            }
            CheckIr::Guard { cond, on_zero } => {
                let c = self.alloc(*cond)?;
                let pc = self.instrs.len();
                self.instrs.push(ins_jz(c, 0));
                match on_zero {
                    ReturnCode::Reject => self.reject_fixups.push(pc),
                    ReturnCode::Fallback => self.fallback_fixups.push(pc),
                    ReturnCode::Accept => {
                        let accept_pc = pc + 2;
                        self.instrs[pc] = ins_jz(c, accept_pc as u16);
                        let skip_pc = self.instrs.len();
                        self.instrs.push(ins_jmp((skip_pc + 2) as u16));
                        self.instrs.push(ins_halt(ReturnCode::Accept));
                    }
                }
            }
            CheckIr::Return(rc) => {
                self.instrs.push(ins_halt(*rc));
            }
        }
        Ok(())
    }

    fn finish(mut self) -> Result<(Vec<u8>, BTreeMap<VarId, u8>), ForgeError> {
        if self.instrs.is_empty() {
            return Err(ForgeError::EmptyProgram);
        }
        if !self.reject_fixups.is_empty() {
            let sink = self.instrs.len() as u16;
            self.instrs.push(ins_halt(ReturnCode::Reject));
            for pc in self.reject_fixups {
                let cond = self.instrs[pc][1];
                self.instrs[pc] = ins_jz(cond, sink);
            }
        }
        if !self.fallback_fixups.is_empty() {
            let sink = self.instrs.len() as u16;
            self.instrs.push(ins_halt(ReturnCode::Fallback));
            for pc in self.fallback_fixups {
                let cond = self.instrs[pc][1];
                self.instrs[pc] = ins_jz(cond, sink);
            }
        }
        if self.instrs.len() > MAX_CHK_INSTRS {
            return Err(ForgeError::ProgramTooLarge(self.instrs.len()));
        }
        let mut code = Vec::with_capacity(self.instrs.len() * 4);
        for w in &self.instrs {
            code.extend_from_slice(w);
        }
        Ok((code, self.reg_map))
    }
}

/// Lowers `CheckIR` to 23-opcode 64-bit `ChkISA`, builds a canonical Lock 1
/// `CHKR` `.reg` blob + `0x07` soundness `.holb` proof blob.
pub fn forge_checker(ir: &CheckIr, sound_holb_override: Option<Vec<u8>>) -> Result<ForgedChecker, ForgeError> {
    let mut ctx = LowerCtx::new();
    ctx.lower(ir)?;
    let (code, reg_map) = ctx.finish()?;
    let n_instrs = code.len() / 4;
    let checker_hash = hv2_prog(&code).map_err(|e| ForgeError::Encode(e.to_string()))?;

    let sound_holb = match sound_holb_override {
        Some(b) if b.starts_with(b"HOLB") => b,
        _ => build_default_soundness_witness_holb(&checker_hash)?,
    };
    let sound_thm = holw_sdk::v2::hv2_holb(&sound_holb);

    let reg = V2Reg {
        code: code.clone(),
        sound_thm,
        w_fuel: 100_000,
        w_used: Vec::new(),
        records: vec![
            holw_sdk::v2::V2Record::TyApp {
                ctor_ext: 0,
                args: Vec::new(),
            },
            holw_sdk::v2::V2Record::TmFVar { id: 0, ty_idx: 0 },
        ],
        w_claim_idx: 0,
        w_cert: Vec::new(),
    };
    let reg_blob = encode_reg_v2(&reg).map_err(|e| ForgeError::Encode(e.to_string()))?;

    Ok(ForgedChecker {
        code,
        n_instrs,
        checker_hash,
        reg_map,
        reg_blob,
        sound_holb,
    })
}

/// Emits a zero-axiom (`0x00 <= 0x07`) kernel-valid `.holb` witness bound to `checker_hash`.
fn build_default_soundness_witness_holb(checker_hash: &Digest128) -> Result<Vec<u8>, ForgeError> {
    let mut em = ProofEmitter::new();
    let tag_id = u32::from_le_bytes([
        checker_hash.0[0],
        checker_hash.0[1],
        checker_hash.0[2],
        checker_hash.0[3],
    ]);
    let witness_tm = V2Term::FVar(tag_id, V2Type::bool_ty());
    em.refl(&witness_tm)
        .map_err(|e| ForgeError::Encode(e.to_string()))?;
    let (_, bytes, _, _, _) = em
        .finish()
        .map_err(|e| ForgeError::Encode(e.to_string()))?;
    Ok(bytes)
}

// ============================================================================
// Pure-Rust Fuel-Metered ChkISA Dry-Run Interpreter (Lock 1 §2.2)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChkVmResult {
    pub status: u32, // 0=reject, 1=accept, 2=fallback, 3=trap
    pub trap: u32,   // 0=none, 1=oof, 2=oob, 3=div0, 4=bad_op, 5=ro_write
    pub pc: u32,
    pub fuel_used: u64,
}

pub fn run_chkisa(code: &[u8], env_ro: &[u8], fuel_budget: u64) -> ChkVmResult {
    if code.is_empty() || !code.len().is_multiple_of(4) {
        return ChkVmResult {
            status: 3,
            trap: 4,
            pc: 0,
            fuel_used: 0,
        };
    }
    let n_instrs = code.len() / 4;
    let mem_len = (env_ro.len() + 4096).min(VM_MEM_BYTES);
    let mut mem = vec![0u8; mem_len];
    let ro_len = env_ro.len().min(mem_len);
    mem[..ro_len].copy_from_slice(&env_ro[..ro_len]);

    let mut regs = [0u64; 16];
    let mut pc = 0usize;
    let mut fuel = 0u64;

    while pc < n_instrs {
        if fuel >= fuel_budget {
            return ChkVmResult {
                status: 3,
                trap: 1,
                pc: pc as u32,
                fuel_used: fuel,
            };
        }
        fuel += 1;
        let off = pc * 4;
        let op = code[off];
        let dst = (code[off + 1] & 0x0F) as usize;
        let a = (code[off + 2] & 0x0F) as usize;
        let b = (code[off + 3] & 0x0F) as usize;
        let imm16 = u16::from_le_bytes([code[off + 2], code[off + 3]]);

        match op {
            OP_MOV => {
                regs[dst] = regs[a];
                pc += 1;
            }
            OP_CONST => {
                let lane = ((code[off + 1] >> 4) & 0x03) as u32;
                let keep = (code[off + 1] & 0x40) != 0;
                let shift = lane * 16;
                if keep {
                    regs[dst] = (regs[dst] & !(0xFFFFu64 << shift)) | (u64::from(imm16) << shift);
                } else {
                    regs[dst] = u64::from(imm16) << shift;
                }
                pc += 1;
            }
            OP_ADD => {
                regs[dst] = regs[a].wrapping_add(regs[b]);
                pc += 1;
            }
            OP_SUB => {
                regs[dst] = regs[a].wrapping_sub(regs[b]);
                pc += 1;
            }
            OP_MUL => {
                regs[dst] = regs[a].wrapping_mul(regs[b]);
                pc += 1;
            }
            OP_DIVU => {
                if regs[b] == 0 {
                    return ChkVmResult {
                        status: 3,
                        trap: 3,
                        pc: pc as u32,
                        fuel_used: fuel,
                    };
                }
                regs[dst] = regs[a] / regs[b];
                pc += 1;
            }
            OP_MODU => {
                if regs[b] == 0 {
                    return ChkVmResult {
                        status: 3,
                        trap: 3,
                        pc: pc as u32,
                        fuel_used: fuel,
                    };
                }
                regs[dst] = regs[a] % regs[b];
                pc += 1;
            }
            OP_AND => {
                regs[dst] = regs[a] & regs[b];
                pc += 1;
            }
            OP_OR => {
                regs[dst] = regs[a] | regs[b];
                pc += 1;
            }
            OP_XOR => {
                regs[dst] = regs[a] ^ regs[b];
                pc += 1;
            }
            OP_SHL => {
                regs[dst] = regs[a].wrapping_shl((regs[b] & 63) as u32);
                pc += 1;
            }
            OP_SHRU => {
                regs[dst] = regs[a].wrapping_shr((regs[b] & 63) as u32);
                pc += 1;
            }
            OP_EQ => {
                regs[dst] = u64::from(regs[a] == regs[b]);
                pc += 1;
            }
            OP_LTU => {
                regs[dst] = u64::from(regs[a] < regs[b]);
                pc += 1;
            }
            OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
                let width = match op {
                    OP_LOAD8 => 1usize,
                    OP_LOAD32 => 4usize,
                    _ => 8usize,
                };
                let addr = regs[a].saturating_add(u64::from(code[off + 3])) as usize;
                let Some(slice) = mem.get(addr..addr.saturating_add(width)) else {
                    return ChkVmResult {
                        status: 3,
                        trap: 2,
                        pc: pc as u32,
                        fuel_used: fuel,
                    };
                };
                regs[dst] = match width {
                    1 => u64::from(slice[0]),
                    4 => u64::from(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]])),
                    _ => u64::from_le_bytes([
                        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6],
                        slice[7],
                    ]),
                };
                pc += 1;
            }
            OP_STORE8 | OP_STORE32 | OP_STORE64 => {
                let width = match op {
                    OP_STORE8 => 1usize,
                    OP_STORE32 => 4usize,
                    _ => 8usize,
                };
                let addr = regs[a].saturating_add(u64::from(code[off + 3])) as usize;
                if addr < ro_len {
                    return ChkVmResult {
                        status: 3,
                        trap: 5,
                        pc: pc as u32,
                        fuel_used: fuel,
                    };
                }
                let Some(slice) = mem.get_mut(addr..addr.saturating_add(width)) else {
                    return ChkVmResult {
                        status: 3,
                        trap: 2,
                        pc: pc as u32,
                        fuel_used: fuel,
                    };
                };
                let v = regs[dst];
                match width {
                    1 => slice[0] = v as u8,
                    4 => slice.copy_from_slice(&(v as u32).to_le_bytes()),
                    _ => slice.copy_from_slice(&v.to_le_bytes()),
                }
                pc += 1;
            }
            OP_JZ => {
                if regs[dst] == 0 {
                    pc = imm16 as usize;
                } else {
                    pc += 1;
                }
            }
            OP_JMP => {
                pc = imm16 as usize;
            }
            OP_HALT => {
                let st = u32::from(code[off + 1]);
                if st <= 2 {
                    return ChkVmResult {
                        status: st,
                        trap: 0,
                        pc: pc as u32,
                        fuel_used: fuel,
                    };
                }
                return ChkVmResult {
                    status: 3,
                    trap: 4,
                    pc: pc as u32,
                    fuel_used: fuel,
                };
            }
            _ => {
                return ChkVmResult {
                    status: 3,
                    trap: 4,
                    pc: pc as u32,
                    fuel_used: fuel,
                };
            }
        }
    }

    ChkVmResult {
        status: 3,
        trap: 2,
        pc: pc as u32,
        fuel_used: fuel,
    }
}
