//! Static CFG lowering and deterministic register allocation (`r0..r13`, with
//! `r14`/`r15` compiler temporaries) from `CheckIR` to 23-opcode 64-bit `ChkISA`
//! (`.audit/m2_locked_abi_spec.md` §2.1–§2.2, §5.4).
//!
//! Guarantees:
//! - Zero indirect jumps (every `JZ`/`JMP` is an absolute 16-bit target).
//! - Exact Lock 1 §2.1 4-byte LE instruction encoding (`[op, dst, a, b]`).
//! - 64-bit `CONST` via `MOVZ` + up to 3 `MOVK`s, skipping zero upper lanes.
//! - Zero `unsafe`, zero panics.

use std::collections::BTreeMap;
use std::fmt;

use archive_theories::chkvm::{
    ins_const, ins_halt, ins_jmp, ins_jz, ins_mem, ins_mov, ins_rrr, OP_JMP, OP_JZ,
};
use holw_sdk::v2::{hv2_prog, Digest128, MAX_CHK_INSTRS};

use crate::ir::{CheckIR, LoopInvHol, Operand, ReturnCode, VarId};

/// Maximum number of user-allocatable registers (`r0..=r13`).
pub const MAX_USER_REGS: usize = 14;
/// Reserved compiler temporary register 0 (`r14`).
pub const TMP_REG_A: u8 = 14;
/// Reserved compiler temporary register 1 (`r15`).
pub const TMP_REG_B: u8 = 15;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LowerError {
    RegisterExhausted { var: VarId, max_regs: usize },
    ProgramTooLarge { n_instrs: usize, max: usize },
    EmptyProgram,
    InvalidJumpTarget { pc: usize, target: usize },
    InvalidCodeHash(String),
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RegisterExhausted { var, max_regs } => {
                write!(f, "register allocation exhausted for VarId({}) (max {max_regs})", var.0)
            }
            Self::ProgramTooLarge { n_instrs, max } => {
                write!(f, "compiled ChkISA program has {n_instrs} instrs (max {max})")
            }
            Self::EmptyProgram => write!(f, "CheckIR lowered to 0 instructions"),
            Self::InvalidJumpTarget { pc, target } => {
                write!(f, "jump at pc {pc} targets out-of-range pc {target}")
            }
            Self::InvalidCodeHash(s) => write!(f, "program hash error: {s}"),
        }
    }
}

impl std::error::Error for LowerError {}

/// Static metadata for each lowered `While` loop (used by the proof synthesizer).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledLoop {
    pub header_pc: u16,
    pub body_start_pc: u16,
    pub backedge_pc: u16,
    pub exit_pc: u16,
    pub cond_reg: u8,
    pub inv_hol: LoopInvHol,
}

/// Complete lowered `ChkISA` artifact plus static CFG/register metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledChecker {
    /// Exact Lock 1 §2.1 4-byte LE instruction bytes.
    pub code: Vec<u8>,
    /// Number of 32-bit `ChkISA` instructions (`code.len() / 4`).
    pub n_instrs: usize,
    /// Exact Lock 1 §4.1 `hv2_prog(&code)` digest (`WRELA-V2-PROG\0`).
    pub checker_hash: Digest128,
    /// Deterministic `VarId -> reg (0..=13)` allocation map.
    pub reg_map: BTreeMap<VarId, u8>,
    /// All lowered `While` loops in program order.
    pub loops: Vec<CompiledLoop>,
    /// Canonical shared `HALT 0` (`VM_REJECT`) sink PC if emitted.
    pub pc_reject: Option<u16>,
    /// Canonical shared `HALT 2` (`VM_FALLBACK`) sink PC if emitted.
    pub pc_fallback: Option<u16>,
    /// All `HALT 1` (`VM_ACCEPT`) instruction PCs.
    pub accept_pcs: Vec<u16>,
    /// Original `CheckIR` retained for compositional proof synthesis.
    pub ir: CheckIR,
}

impl CompiledChecker {
    /// Returns the 4-byte instruction word at `pc`, or `None` if out of bounds.
    pub fn instr_at(&self, pc: usize) -> Option<[u8; 4]> {
        let off = pc.checked_mul(4)?;
        let slice = self.code.get(off..off.checked_add(4)?)?;
        Some([slice[0], slice[1], slice[2], slice[3]])
    }

    /// Looks up the allocated register `0..=13` for a `CheckIR` variable.
    pub fn reg_of(&self, var: VarId) -> Option<u8> {
        self.reg_map.get(&var).copied()
    }
}

/// Emits a 64-bit constant into `reg` (`0..=15`) using `MOVZ` + up to 3 `MOVK`s (§2.2).
/// Always emits at least 1 instruction (`MOVZ lane 0` for `0`), at most 4 instructions.
pub fn encode_const64(reg: u8, val: u64, out: &mut Vec<[u8; 4]>) {
    let lanes = [
        (val & 0xFFFF) as u16,
        ((val >> 16) & 0xFFFF) as u16,
        ((val >> 32) & 0xFFFF) as u16,
        ((val >> 48) & 0xFFFF) as u16,
    ];
    let mut initialized = false;
    for (lane, &imm16) in lanes.iter().enumerate() {
        if imm16 != 0 {
            out.push(ins_const(reg, lane as u8, initialized, imm16));
            initialized = true;
        }
    }
    if !initialized {
        out.push(ins_const(reg, 0, false, 0));
    }
}

struct LowerState {
    insns: Vec<[u8; 4]>,
    reg_map: BTreeMap<VarId, u8>,
    next_reg: u8,
    loops: Vec<CompiledLoop>,
    reject_fixups: Vec<usize>,
    fallback_fixups: Vec<usize>,
    accept_pcs: Vec<u16>,
}

impl LowerState {
    fn new() -> Self {
        Self {
            insns: Vec::with_capacity(256),
            reg_map: BTreeMap::new(),
            next_reg: 0,
            loops: Vec::new(),
            reject_fixups: Vec::new(),
            fallback_fixups: Vec::new(),
            accept_pcs: Vec::new(),
        }
    }

    fn alloc_reg(&mut self, var: VarId) -> Result<u8, LowerError> {
        if let Some(&r) = self.reg_map.get(&var) {
            return Ok(r);
        }
        if usize::from(self.next_reg) >= MAX_USER_REGS {
            return Err(LowerError::RegisterExhausted {
                var,
                max_regs: MAX_USER_REGS,
            });
        }
        let r = self.next_reg;
        self.next_reg += 1;
        self.reg_map.insert(var, r);
        Ok(r)
    }

    fn pc(&self) -> Result<u16, LowerError> {
        let len = self.insns.len();
        if len >= MAX_CHK_INSTRS {
            return Err(LowerError::ProgramTooLarge {
                n_instrs: len + 1,
                max: MAX_CHK_INSTRS,
            });
        }
        u16::try_from(len).map_err(|_| LowerError::ProgramTooLarge {
            n_instrs: len,
            max: MAX_CHK_INSTRS,
        })
    }

    fn emit(&mut self, w: [u8; 4]) -> Result<u16, LowerError> {
        let p = self.pc()?;
        self.insns.push(w);
        Ok(p)
    }

    fn emit_const(&mut self, reg: u8, val: u64) -> Result<(), LowerError> {
        let mut tmp = Vec::with_capacity(4);
        encode_const64(reg, val, &mut tmp);
        for w in tmp {
            self.emit(w)?;
        }
        Ok(())
    }

    fn materialize(&mut self, op: Operand, tmp_reg: u8) -> Result<u8, LowerError> {
        match op {
            Operand::Var(v) => self.alloc_reg(v),
            Operand::Const(c) => {
                self.emit_const(tmp_reg, c)?;
                Ok(tmp_reg)
            }
        }
    }

    fn patch_target(&mut self, patch_pc: usize, target: u16) -> Result<(), LowerError> {
        let Some(slot) = self.insns.get_mut(patch_pc) else {
            return Err(LowerError::InvalidJumpTarget {
                pc: patch_pc,
                target: usize::from(target),
            });
        };
        let op = slot[0];
        if op != OP_JZ && op != OP_JMP {
            return Err(LowerError::InvalidJumpTarget {
                pc: patch_pc,
                target: usize::from(target),
            });
        }
        let [lo, hi] = target.to_le_bytes();
        slot[2] = lo;
        slot[3] = hi;
        Ok(())
    }

    fn emit_jz_to_sink(&mut self, cond_reg: u8, code: ReturnCode) -> Result<(), LowerError> {
        match code {
            ReturnCode::Reject => {
                let p = self.emit(ins_jz(cond_reg, 0))?;
                self.reject_fixups.push(usize::from(p));
            }
            ReturnCode::Fallback => {
                let p = self.emit(ins_jz(cond_reg, 0))?;
                self.fallback_fixups.push(usize::from(p));
            }
            ReturnCode::Accept => {
                // Local accept branch: JZ -> HALT 1 (jump over HALT 1 when nonzero)
                let jz_pc = self.emit(ins_jz(cond_reg, 0))?;
                let jmp_pc = self.emit(ins_jmp(0))?;
                let acc_pc = self.emit(ins_halt(ReturnCode::Accept.code()))?;
                self.accept_pcs.push(acc_pc);
                let after = self.pc()?;
                self.patch_target(usize::from(jz_pc), acc_pc)?;
                self.patch_target(usize::from(jmp_pc), after)?;
            }
        }
        Ok(())
    }

    fn always_returns(ir: &CheckIR) -> bool {
        match ir {
            CheckIR::Return(_) => true,
            CheckIR::Seq(stmts) => stmts.iter().any(Self::always_returns),
            CheckIR::IfZero {
                then_br, else_br, ..
            } => Self::always_returns(then_br) && Self::always_returns(else_br),
            _ => false,
        }
    }

    fn lower_stmt(&mut self, ir: &CheckIR) -> Result<(), LowerError> {
        match ir {
            CheckIR::Let { dst, val } => {
                let rd = self.alloc_reg(*dst)?;
                match *val {
                    Operand::Const(c) => self.emit_const(rd, c)?,
                    Operand::Var(src) => {
                        let rs = self.alloc_reg(src)?;
                        if rd != rs {
                            self.emit(ins_mov(rd, rs))?;
                        }
                    }
                }
            }
            CheckIR::BinOp { dst, op, lhs, rhs } => {
                let rd = self.alloc_reg(*dst)?;
                let ra = self.materialize(*lhs, TMP_REG_A)?;
                let rb = self.materialize(*rhs, TMP_REG_B)?;
                self.emit(ins_rrr(op.opcode(), rd, ra, rb))?;
            }
            CheckIR::Load {
                dst,
                width,
                base,
                off,
            } => {
                let rd = self.alloc_reg(*dst)?;
                let rb = self.alloc_reg(*base)?;
                self.emit(ins_mem(width.load_opcode(), rd, rb, *off))?;
            }
            CheckIR::Store {
                val,
                width,
                base,
                off,
            } => {
                let rv = self.materialize(*val, TMP_REG_A)?;
                let rb = self.alloc_reg(*base)?;
                self.emit(ins_mem(width.store_opcode(), rv, rb, *off))?;
            }
            CheckIR::Seq(stmts) => {
                for s in stmts {
                    self.lower_stmt(s)?;
                }
            }
            CheckIR::Guard { cond, on_zero } => {
                let rc = self.alloc_reg(*cond)?;
                self.emit_jz_to_sink(rc, *on_zero)?;
            }
            CheckIR::IfZero {
                cond,
                then_br,
                else_br,
            } => {
                let rc = self.alloc_reg(*cond)?;
                // Fast-path when then_br is a simple Return(Reject | Fallback)
                if let CheckIR::Return(code @ (ReturnCode::Reject | ReturnCode::Fallback)) =
                    then_br.as_ref()
                {
                    self.emit_jz_to_sink(rc, *code)?;
                    self.lower_stmt(else_br)?;
                    return Ok(());
                }
                let jz_pc = self.emit(ins_jz(rc, 0))?;
                self.lower_stmt(else_br)?;
                let jmp_after = if Self::always_returns(else_br) {
                    None
                } else {
                    Some(self.emit(ins_jmp(0))?)
                };
                let then_pc = self.pc()?;
                self.patch_target(usize::from(jz_pc), then_pc)?;
                self.lower_stmt(then_br)?;
                if let Some(jpc) = jmp_after {
                    let after_pc = self.pc()?;
                    self.patch_target(usize::from(jpc), after_pc)?;
                }
            }
            CheckIR::While {
                cond,
                inv_hol,
                body,
            } => {
                let rc = self.alloc_reg(*cond)?;
                let header_pc = self.pc()?;
                let jz_exit = self.emit(ins_jz(rc, 0))?;
                let body_start_pc = self.pc()?;
                self.lower_stmt(body)?;
                let backedge_pc = self.emit(ins_jmp(header_pc))?;
                let exit_pc = self.pc()?;
                self.patch_target(usize::from(jz_exit), exit_pc)?;
                self.loops.push(CompiledLoop {
                    header_pc,
                    body_start_pc,
                    backedge_pc,
                    exit_pc,
                    cond_reg: rc,
                    inv_hol: inv_hol.clone(),
                });
            }
            CheckIR::Return(code) => {
                let p = self.emit(ins_halt(code.code()))?;
                if *code == ReturnCode::Accept {
                    self.accept_pcs.push(p);
                }
            }
        }
        Ok(())
    }
}

/// Lowers a structured `CheckIR` program into verified static-CFG 23-opcode `ChkISA`
/// with optional pre-pinned `VarId -> reg` assignments (all in `0..=13`).
pub fn lower_check_ir_with_pins(
    ir: &CheckIR,
    pinned_regs: &[(VarId, u8)],
) -> Result<CompiledChecker, LowerError> {
    let mut st = LowerState::new();
    for &(v, r) in pinned_regs {
        if usize::from(r) >= MAX_USER_REGS {
            return Err(LowerError::RegisterExhausted {
                var: v,
                max_regs: MAX_USER_REGS,
            });
        }
        st.reg_map.insert(v, r);
        if r >= st.next_reg {
            st.next_reg = r + 1;
        }
    }
    st.lower_stmt(ir)?;

    let pc_reject = if st.reject_fixups.is_empty() {
        None
    } else {
        let p = st.emit(ins_halt(ReturnCode::Reject.code()))?;
        let fixups = std::mem::take(&mut st.reject_fixups);
        for fpc in fixups {
            st.patch_target(fpc, p)?;
        }
        Some(p)
    };

    let pc_fallback = if st.fallback_fixups.is_empty() {
        None
    } else {
        let p = st.emit(ins_halt(ReturnCode::Fallback.code()))?;
        let fixups = std::mem::take(&mut st.fallback_fixups);
        for fpc in fixups {
            st.patch_target(fpc, p)?;
        }
        Some(p)
    };

    let n_instrs = st.insns.len();
    if n_instrs == 0 {
        return Err(LowerError::EmptyProgram);
    }
    if n_instrs > MAX_CHK_INSTRS {
        return Err(LowerError::ProgramTooLarge {
            n_instrs,
            max: MAX_CHK_INSTRS,
        });
    }

    let mut code = Vec::with_capacity(n_instrs * 4);
    for w in &st.insns {
        code.extend_from_slice(w);
    }
    let checker_hash =
        hv2_prog(&code).map_err(|e| LowerError::InvalidCodeHash(e.to_string()))?;

    Ok(CompiledChecker {
        code,
        n_instrs,
        checker_hash,
        reg_map: st.reg_map,
        loops: st.loops,
        pc_reject,
        pc_fallback,
        accept_pcs: st.accept_pcs,
        ir: ir.clone(),
    })
}

/// Lowers a structured `CheckIR` program into 23-opcode `ChkISA` with automatic
/// deterministic allocation on `r0..r13` (`r14`/`r15` temporaries).
pub fn lower_check_ir(ir: &CheckIR) -> Result<CompiledChecker, LowerError> {
    lower_check_ir_with_pins(ir, &[])
}
