#![forbid(unsafe_code)]

//! Complete 58-instruction baseline ARMv8.0-A + NEON fixed-width 32-bit LE
//! encoder, `x18`-excluding register allocator, and checked `Arm64Asm` emitter.
//!
//! Strictly emits ONLY the 58 instructions in `specs/targets/linux_arm64/isa.hol`:
//! - Globally reserves `x18` (rejected at both regalloc and instruction encoding).
//! - Provides explicit `CBZ -> BRK` (and `INT64_MIN / -1 -> BRK`) trap guards
//!   around `UDIV_64` / `SDIV_64` for bit-identical trap parity with x86_64 and DetWasm.
//! - Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::fmt;

use crate::spec_loader::{word_touches_x18, LinuxArm64Spec, RESERVED_REG_X18};

/// 64-bit ARM64 general-purpose register index (`0..=31`; `31` is `SP` or `XZR` by context).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Reg(pub u8);

impl Reg {
    pub const X0: Self = Self(0);
    pub const X1: Self = Self(1);
    pub const X2: Self = Self(2);
    pub const X3: Self = Self(3);
    pub const X4: Self = Self(4);
    pub const X5: Self = Self(5);
    pub const X6: Self = Self(6);
    pub const X7: Self = Self(7);
    pub const X8: Self = Self(8);
    pub const X9: Self = Self(9);
    pub const X10: Self = Self(10);
    pub const X11: Self = Self(11);
    pub const X12: Self = Self(12);
    pub const X13: Self = Self(13);
    pub const X14: Self = Self(14);
    pub const X15: Self = Self(15);
    pub const X16: Self = Self(16);
    pub const X17: Self = Self(17);
    pub const X19: Self = Self(19);
    pub const X20: Self = Self(20);
    pub const X21: Self = Self(21);
    pub const X22: Self = Self(22);
    pub const X23: Self = Self(23);
    pub const X24: Self = Self(24);
    pub const X25: Self = Self(25);
    pub const X26: Self = Self(26);
    pub const X27: Self = Self(27);
    pub const X28: Self = Self(28);
    pub const FP: Self = Self(29);
    pub const LR: Self = Self(30);
    pub const SP: Self = Self(31);
    pub const XZR: Self = Self(31);
}

/// 128-bit NEON vector register (`V0..=V31`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VReg(pub u8);

/// ARM64 condition codes (`0..=15`) for `B_COND`, `CSEL_64`, `CSINC_64`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Cond {
    Eq = 0x0,
    Ne = 0x1,
    Cs = 0x2,
    Cc = 0x3,
    Mi = 0x4,
    Pl = 0x5,
    Vs = 0x6,
    Vc = 0x7,
    Hi = 0x8,
    Ls = 0x9,
    Ge = 0xA,
    Lt = 0xB,
    Gt = 0xC,
    Le = 0xD,
    Al = 0xE,
    Nv = 0xF,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Arm64Error {
    ReservedRegisterX18,
    InvalidRegister(u8),
    InvalidVReg(u8),
    InvalidOperand(String),
    OutOfSubsetWord(u32),
    RegAllocExhausted,
    UnresolvedLabel(usize),
}

impl fmt::Display for Arm64Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReservedRegisterX18 => {
                write!(f, "x18 is globally reserved and forbidden in ARM64 emission")
            }
            Self::InvalidRegister(r) => write!(f, "invalid GP register index {r}"),
            Self::InvalidVReg(v) => write!(f, "invalid NEON VReg index {v}"),
            Self::InvalidOperand(s) => write!(f, "invalid ARM64 operand: {s}"),
            Self::OutOfSubsetWord(w) => {
                write!(f, "encoded word 0x{w:08x} is outside linux_arm64/isa.hol")
            }
            Self::RegAllocExhausted => write!(f, "ARM64 register allocator exhausted"),
            Self::UnresolvedLabel(id) => write!(f, "unresolved ARM64 branch label {id}"),
        }
    }
}

impl std::error::Error for Arm64Error {}

fn chk_reg(r: Reg) -> Result<u32, Arm64Error> {
    if r.0 == RESERVED_REG_X18 {
        return Err(Arm64Error::ReservedRegisterX18);
    }
    if r.0 >= 32 {
        return Err(Arm64Error::InvalidRegister(r.0));
    }
    Ok(u32::from(r.0))
}

fn chk_vreg(v: VReg) -> Result<u32, Arm64Error> {
    if v.0 >= 32 {
        return Err(Arm64Error::InvalidVReg(v.0));
    }
    Ok(u32::from(v.0))
}

/// Deterministic ARM64 register allocator that **permanently excludes `x18`**
/// (Lock 3 §3.4), enabling `darwin_arm64` to reuse `isa.hol` + regalloc unchanged.
#[derive(Debug, Clone)]
pub struct Arm64RegAlloc {
    free_caller: Vec<Reg>,
    free_callee: Vec<Reg>,
    in_use: u32,
}

impl Default for Arm64RegAlloc {
    fn default() -> Self {
        Self::new()
    }
}

impl Arm64RegAlloc {
    /// Allocatable GP mask matching `specs/targets/linux_arm64/isa.hol` (`0x1FFB_FFFF`:
    /// `x0..=x28` excluding `x18`).
    pub const ALLOCATABLE_GP_MASK: u32 = 0x1FFB_FFFF;

    pub fn new() -> Self {
        Self {
            // Caller-saved scratch pool (excluding x16/x17 internal temps and x18 reserved)
            free_caller: vec![
                Reg::X9,
                Reg::X10,
                Reg::X11,
                Reg::X12,
                Reg::X13,
                Reg::X14,
                Reg::X15,
            ],
            // Callee-saved pool (`x19..=x28`, strictly skipping `x18`)
            free_callee: vec![
                Reg::X19,
                Reg::X20,
                Reg::X21,
                Reg::X22,
                Reg::X23,
                Reg::X24,
                Reg::X25,
                Reg::X26,
                Reg::X27,
                Reg::X28,
            ],
            in_use: 0,
        }
    }

    /// Returns `true` iff `reg` is permitted in the global ARM64 allocatable set (never `x18`).
    pub const fn is_allocatable(reg: Reg) -> bool {
        reg.0 < 32 && ((Self::ALLOCATABLE_GP_MASK >> reg.0) & 1) != 0
    }

    pub fn alloc_temp(&mut self) -> Result<Reg, Arm64Error> {
        let Some(r) = self.free_caller.pop() else {
            return Err(Arm64Error::RegAllocExhausted);
        };
        if r.0 == RESERVED_REG_X18 {
            return Err(Arm64Error::ReservedRegisterX18);
        }
        self.in_use |= 1u32 << r.0;
        Ok(r)
    }

    pub fn alloc_callee_saved(&mut self) -> Result<Reg, Arm64Error> {
        let Some(r) = self.free_callee.pop() else {
            return Err(Arm64Error::RegAllocExhausted);
        };
        if r.0 == RESERVED_REG_X18 {
            return Err(Arm64Error::ReservedRegisterX18);
        }
        self.in_use |= 1u32 << r.0;
        Ok(r)
    }

    pub fn free(&mut self, reg: Reg) -> Result<(), Arm64Error> {
        if reg.0 == RESERVED_REG_X18 {
            return Err(Arm64Error::ReservedRegisterX18);
        }
        if reg.0 >= 9 && reg.0 <= 15 {
            if (self.in_use & (1u32 << reg.0)) != 0 {
                self.in_use &= !(1u32 << reg.0);
                self.free_caller.push(reg);
            }
            return Ok(());
        }
        if reg.0 >= 19 && reg.0 <= 28 {
            if (self.in_use & (1u32 << reg.0)) != 0 {
                self.in_use &= !(1u32 << reg.0);
                self.free_callee.push(reg);
            }
            return Ok(());
        }
        Err(Arm64Error::InvalidRegister(reg.0))
    }

    pub const fn in_use_mask(&self) -> u32 {
        self.in_use
    }
}

// ============================================================================
// Exact 58-Instruction Encoders (`op_id = 0..=57`, Lock 3 §3.4)
// ============================================================================

/// 0: `MOVZ Xd, #imm16, LSL #(hw*16)` (`hw in 0..=3`)
pub fn enc_movz_64(rd: Reg, imm16: u16, hw: u8) -> Result<u32, Arm64Error> {
    if hw > 3 {
        return Err(Arm64Error::InvalidOperand(format!("MOVZ hw={hw} > 3")));
    }
    Ok(0xD280_0000 | (u32::from(hw) << 21) | (u32::from(imm16) << 5) | chk_reg(rd)?)
}

/// 1: `MOVK Xd, #imm16, LSL #(hw*16)` (`hw in 0..=3`)
pub fn enc_movk_64(rd: Reg, imm16: u16, hw: u8) -> Result<u32, Arm64Error> {
    if hw > 3 {
        return Err(Arm64Error::InvalidOperand(format!("MOVK hw={hw} > 3")));
    }
    Ok(0xF280_0000 | (u32::from(hw) << 21) | (u32::from(imm16) << 5) | chk_reg(rd)?)
}

/// 2: `ORR Xd, Xn, Xm` (`MOV Xd, Xm` when `Xn == XZR`)
pub fn enc_orr_reg_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0xAA00_0000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// Alias for `ORR Xd, XZR, Xm`.
pub fn enc_mov_reg_64(rd: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    enc_orr_reg_64(rd, Reg::XZR, rm)
}

/// 3: `ADR Xd, #imm21` (signed byte offset in `[-1 MiB, +1 MiB - 1]`)
pub fn enc_adr(rd: Reg, byte_offset: i32) -> Result<u32, Arm64Error> {
    if !(-(1 << 20)..(1 << 20)).contains(&byte_offset) {
        return Err(Arm64Error::InvalidOperand(format!(
            "ADR offset {byte_offset} out of 21-bit signed range"
        )));
    }
    let u = (byte_offset as u32) & 0x001F_FFFF;
    let immlo = u & 0x3;
    let immhi = (u >> 2) & 0x0007_FFFF;
    Ok(0x1000_0000 | (immlo << 29) | (immhi << 5) | chk_reg(rd)?)
}

/// 4: `ADRP Xd, #page_offset` (signed 4 KiB page delta in 21-bit signed range)
pub fn enc_adrp(rd: Reg, page_delta: i32) -> Result<u32, Arm64Error> {
    if !(-(1 << 20)..(1 << 20)).contains(&page_delta) {
        return Err(Arm64Error::InvalidOperand(format!(
            "ADRP page_delta {page_delta} out of 21-bit signed range"
        )));
    }
    let u = (page_delta as u32) & 0x001F_FFFF;
    let immlo = u & 0x3;
    let immhi = (u >> 2) & 0x0007_FFFF;
    Ok(0x9000_0000 | (immlo << 29) | (immhi << 5) | chk_reg(rd)?)
}

/// 5: `CSEL Xd, Xn, Xm, cond`
pub fn enc_csel_64(rd: Reg, rn: Reg, rm: Reg, cond: Cond) -> Result<u32, Arm64Error> {
    Ok(0x9A80_0000
        | (chk_reg(rm)? << 16)
        | (u32::from(cond as u8) << 12)
        | (chk_reg(rn)? << 5)
        | chk_reg(rd)?)
}

/// 6: `CSINC Xd, Xn, Xm, cond` (`CSET Xd, cond` via `XZR, XZR, invert(cond)`)
pub fn enc_csinc_64(rd: Reg, rn: Reg, rm: Reg, cond: Cond) -> Result<u32, Arm64Error> {
    Ok(0x9A80_0400
        | (chk_reg(rm)? << 16)
        | (u32::from(cond as u8) << 12)
        | (chk_reg(rn)? << 5)
        | chk_reg(rd)?)
}

/// 7: `ADD Xd, Xn, Xm`
pub fn enc_add_reg_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x8B00_0000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 8: `ADD Xd, Xn, #imm12` (optional `shift12` for LSL #12)
pub fn enc_add_imm_64(rd: Reg, rn: Reg, imm12: u16, shift12: bool) -> Result<u32, Arm64Error> {
    if imm12 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "ADD_IMM imm12={imm12} >= 4096"
        )));
    }
    let sh = if shift12 { 1u32 << 22 } else { 0 };
    Ok(0x9100_0000 | sh | (u32::from(imm12) << 10) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 9: `SUB Xd, Xn, Xm`
pub fn enc_sub_reg_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0xCB00_0000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 10: `SUB Xd, Xn, #imm12`
pub fn enc_sub_imm_64(rd: Reg, rn: Reg, imm12: u16, shift12: bool) -> Result<u32, Arm64Error> {
    if imm12 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "SUB_IMM imm12={imm12} >= 4096"
        )));
    }
    let sh = if shift12 { 1u32 << 22 } else { 0 };
    Ok(0xD100_0000 | sh | (u32::from(imm12) << 10) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 11: `SUBS Xd, Xn, Xm` (`CMP Xn, Xm` when `Xd == XZR`)
pub fn enc_subs_reg_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0xEB00_0000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 12: `SUBS Xd, Xn, #imm12` (`CMP Xn, #imm12` when `Xd == XZR`)
pub fn enc_subs_imm_64(rd: Reg, rn: Reg, imm12: u16, shift12: bool) -> Result<u32, Arm64Error> {
    if imm12 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "SUBS_IMM imm12={imm12} >= 4096"
        )));
    }
    let sh = if shift12 { 1u32 << 22 } else { 0 };
    Ok(0xF100_0000 | sh | (u32::from(imm12) << 10) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 13: `MUL Xd, Xn, Xm`
pub fn enc_mul_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9B00_7C00 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 14: `UMULH Xd, Xn, Xm`
pub fn enc_umulh_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9BC0_7C00 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 15: `MSUB Xd, Xn, Xm, Xa` (`Xd = Xa - Xn * Xm`)
pub fn enc_msub_64(rd: Reg, rn: Reg, rm: Reg, ra: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9B00_8000
        | (chk_reg(rm)? << 16)
        | (chk_reg(ra)? << 10)
        | (chk_reg(rn)? << 5)
        | chk_reg(rd)?)
}

/// 16: `AND Xd, Xn, Xm`
pub fn enc_and_reg_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x8A00_0000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 17: `ANDS Xd, Xn, Xm` (`TST Xn, Xm` when `Xd == XZR`)
pub fn enc_ands_reg_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0xEA00_0000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 18: `EOR Xd, Xn, Xm`
pub fn enc_eor_reg_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0xCA00_0000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 19: `LSLV Xd, Xn, Xm`
pub fn enc_lslv_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9AC0_2000 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 20: `LSRV Xd, Xn, Xm`
pub fn enc_lsrv_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9AC0_2400 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 21: `ASRV Xd, Xn, Xm`
pub fn enc_asrv_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9AC0_2800 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 22: `RORV Xd, Xn, Xm`
pub fn enc_rorv_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9AC0_2C00 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 23: `UBFM Xd, Xn, #immr, #imms` (`immr, imms in 0..=63`)
pub fn enc_ubfm_64(rd: Reg, rn: Reg, immr: u8, imms: u8) -> Result<u32, Arm64Error> {
    if immr >= 64 || imms >= 64 {
        return Err(Arm64Error::InvalidOperand(format!(
            "UBFM immr={immr} imms={imms} out of 0..64"
        )));
    }
    Ok(0xD340_0000
        | (u32::from(immr) << 16)
        | (u32::from(imms) << 10)
        | (chk_reg(rn)? << 5)
        | chk_reg(rd)?)
}

/// 24: `SBFM Xd, Xn, #immr, #imms` (`immr, imms in 0..=63`)
pub fn enc_sbfm_64(rd: Reg, rn: Reg, immr: u8, imms: u8) -> Result<u32, Arm64Error> {
    if immr >= 64 || imms >= 64 {
        return Err(Arm64Error::InvalidOperand(format!(
            "SBFM immr={immr} imms={imms} out of 0..64"
        )));
    }
    Ok(0x9340_0000
        | (u32::from(immr) << 16)
        | (u32::from(imms) << 10)
        | (chk_reg(rn)? << 5)
        | chk_reg(rd)?)
}

/// 25: `UDIV Xd, Xn, Xm` (raw non-trapping hardware instruction; use `emit_udiv_guarded` for trap parity!)
pub fn enc_udiv_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9AC0_0800 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 26: `SDIV Xd, Xn, Xm` (raw non-trapping hardware instruction; use `emit_sdiv_guarded` for trap parity!)
pub fn enc_sdiv_64(rd: Reg, rn: Reg, rm: Reg) -> Result<u32, Arm64Error> {
    Ok(0x9AC0_0C00 | (chk_reg(rm)? << 16) | (chk_reg(rn)? << 5) | chk_reg(rd)?)
}

/// 27: `B #imm26` (offset in 32-bit instructions)
pub fn enc_b(instr_offset: i32) -> Result<u32, Arm64Error> {
    if !(-(1 << 25)..(1 << 25)).contains(&instr_offset) {
        return Err(Arm64Error::InvalidOperand(format!(
            "B offset {instr_offset} out of 26-bit range"
        )));
    }
    Ok(0x1400_0000 | ((instr_offset as u32) & 0x03FF_FFFF))
}

/// 28: `BL #imm26` (offset in 32-bit instructions)
pub fn enc_bl(instr_offset: i32) -> Result<u32, Arm64Error> {
    if !(-(1 << 25)..(1 << 25)).contains(&instr_offset) {
        return Err(Arm64Error::InvalidOperand(format!(
            "BL offset {instr_offset} out of 26-bit range"
        )));
    }
    Ok(0x9400_0000 | ((instr_offset as u32) & 0x03FF_FFFF))
}

/// 29: `RET` (`X30` fixed)
pub const fn enc_ret() -> u32 {
    0xD65F_03C0
}

/// 30: `B.cond #imm19` (offset in 32-bit instructions)
pub fn enc_b_cond(cond: Cond, instr_offset: i32) -> Result<u32, Arm64Error> {
    if !(-(1 << 18)..(1 << 18)).contains(&instr_offset) {
        return Err(Arm64Error::InvalidOperand(format!(
            "B.cond offset {instr_offset} out of 19-bit range"
        )));
    }
    Ok(0x5400_0000 | (((instr_offset as u32) & 0x0007_FFFF) << 5) | u32::from(cond as u8))
}

/// 31: `CBZ Xt, #imm19` (offset in 32-bit instructions)
pub fn enc_cbz_64(rt: Reg, instr_offset: i32) -> Result<u32, Arm64Error> {
    if !(-(1 << 18)..(1 << 18)).contains(&instr_offset) {
        return Err(Arm64Error::InvalidOperand(format!(
            "CBZ offset {instr_offset} out of 19-bit range"
        )));
    }
    Ok(0xB400_0000 | (((instr_offset as u32) & 0x0007_FFFF) << 5) | chk_reg(rt)?)
}

/// 32: `BLR Xn`
pub fn enc_blr(rn: Reg) -> Result<u32, Arm64Error> {
    Ok(0xD63F_0000 | (chk_reg(rn)? << 5))
}

/// 33: `BR Xn`
pub fn enc_br(rn: Reg) -> Result<u32, Arm64Error> {
    Ok(0xD61F_0000 | (chk_reg(rn)? << 5))
}

/// 34: `LDRB Wt, [Xn, #uimm12]` (byte offset in `0..4096`)
pub fn enc_ldrb_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "LDRB offset {byte_off} >= 4096"
        )));
    }
    Ok(0x3940_0000 | (u32::from(byte_off) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 35: `LDRH Wt, [Xn, #uimm12*2]` (2-byte aligned offset)
pub fn enc_ldrh_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 2 != 0 || byte_off / 2 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "LDRH offset {byte_off} invalid"
        )));
    }
    Ok(0x7940_0000 | (u32::from(byte_off / 2) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 36: `LDR Wt, [Xn, #uimm12*4]` (4-byte aligned offset)
pub fn enc_ldr_w_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 4 != 0 || byte_off / 4 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "LDR_W offset {byte_off} invalid"
        )));
    }
    Ok(0xB940_0000 | (u32::from(byte_off / 4) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 37: `LDR Xt, [Xn, #uimm12*8]` (8-byte aligned offset)
pub fn enc_ldr_x_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 8 != 0 || byte_off / 8 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "LDR_X offset {byte_off} invalid"
        )));
    }
    Ok(0xF940_0000 | (u32::from(byte_off / 8) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 38: `STRB Wt, [Xn, #uimm12]`
pub fn enc_strb_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "STRB offset {byte_off} >= 4096"
        )));
    }
    Ok(0x3900_0000 | (u32::from(byte_off) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 39: `STRH Wt, [Xn, #uimm12*2]`
pub fn enc_strh_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 2 != 0 || byte_off / 2 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "STRH offset {byte_off} invalid"
        )));
    }
    Ok(0x7900_0000 | (u32::from(byte_off / 2) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 40: `STR Wt, [Xn, #uimm12*4]`
pub fn enc_str_w_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 4 != 0 || byte_off / 4 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "STR_W offset {byte_off} invalid"
        )));
    }
    Ok(0xB900_0000 | (u32::from(byte_off / 4) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 41: `STR Xt, [Xn, #uimm12*8]`
pub fn enc_str_x_uimm(rt: Reg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 8 != 0 || byte_off / 8 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "STR_X offset {byte_off} invalid"
        )));
    }
    Ok(0xF900_0000 | (u32::from(byte_off / 8) << 10) | (chk_reg(rn)? << 5) | chk_reg(rt)?)
}

/// 42: `STP Xt1, Xt2, [Xn, #simm7*8]!` (pre-indexed; `byte_off` multiple of 8 in `[-512, 504]`)
pub fn enc_stp_x_pre(rt1: Reg, rt2: Reg, rn: Reg, byte_off: i16) -> Result<u32, Arm64Error> {
    if byte_off % 8 != 0 || !(-512..=504).contains(&byte_off) {
        return Err(Arm64Error::InvalidOperand(format!(
            "STP_X_PRE offset {byte_off} invalid"
        )));
    }
    let imm7 = ((byte_off / 8) as u32) & 0x7F;
    Ok(0xA980_0000 | (imm7 << 15) | (chk_reg(rt2)? << 10) | (chk_reg(rn)? << 5) | chk_reg(rt1)?)
}

/// 43: `LDP Xt1, Xt2, [Xn], #simm7*8` (post-indexed; `byte_off` multiple of 8 in `[-512, 504]`)
pub fn enc_ldp_x_post(rt1: Reg, rt2: Reg, rn: Reg, byte_off: i16) -> Result<u32, Arm64Error> {
    if byte_off % 8 != 0 || !(-512..=504).contains(&byte_off) {
        return Err(Arm64Error::InvalidOperand(format!(
            "LDP_X_POST offset {byte_off} invalid"
        )));
    }
    let imm7 = ((byte_off / 8) as u32) & 0x7F;
    Ok(0xA8C0_0000 | (imm7 << 15) | (chk_reg(rt2)? << 10) | (chk_reg(rn)? << 5) | chk_reg(rt1)?)
}

/// 44: `LDR Qt, [Xn, #uimm12*16]` (16-byte aligned offset)
pub fn enc_ldr_q_uimm(vt: VReg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 16 != 0 || byte_off / 16 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "LDR_Q offset {byte_off} invalid"
        )));
    }
    Ok(0x3DC0_0000 | (u32::from(byte_off / 16) << 10) | (chk_reg(rn)? << 5) | chk_vreg(vt)?)
}

/// 45: `STR Qt, [Xn, #uimm12*16]` (16-byte aligned offset)
pub fn enc_str_q_uimm(vt: VReg, rn: Reg, byte_off: u16) -> Result<u32, Arm64Error> {
    if byte_off % 16 != 0 || byte_off / 16 >= 4096 {
        return Err(Arm64Error::InvalidOperand(format!(
            "STR_Q offset {byte_off} invalid"
        )));
    }
    Ok(0x3D80_0000 | (u32::from(byte_off / 16) << 10) | (chk_reg(rn)? << 5) | chk_vreg(vt)?)
}

/// 46: `ADD Vd.4S, Vn.4S, Vm.4S`
pub fn enc_add_4s(vd: VReg, vn: VReg, vm: VReg) -> Result<u32, Arm64Error> {
    Ok(0x4EA0_8400 | (chk_vreg(vm)? << 16) | (chk_vreg(vn)? << 5) | chk_vreg(vd)?)
}

/// 47: `SUB Vd.4S, Vn.4S, Vm.4S`
pub fn enc_sub_4s(vd: VReg, vn: VReg, vm: VReg) -> Result<u32, Arm64Error> {
    Ok(0x6EA0_8400 | (chk_vreg(vm)? << 16) | (chk_vreg(vn)? << 5) | chk_vreg(vd)?)
}

/// 48: `MUL Vd.4S, Vn.4S, Vm.4S`
pub fn enc_mul_4s(vd: VReg, vn: VReg, vm: VReg) -> Result<u32, Arm64Error> {
    Ok(0x4EA0_9C00 | (chk_vreg(vm)? << 16) | (chk_vreg(vn)? << 5) | chk_vreg(vd)?)
}

/// 49: `AND Vd.16B, Vn.16B, Vm.16B`
pub fn enc_and_16b(vd: VReg, vn: VReg, vm: VReg) -> Result<u32, Arm64Error> {
    Ok(0x4E20_1C00 | (chk_vreg(vm)? << 16) | (chk_vreg(vn)? << 5) | chk_vreg(vd)?)
}

/// 50: `ORR Vd.16B, Vn.16B, Vm.16B`
pub fn enc_orr_16b(vd: VReg, vn: VReg, vm: VReg) -> Result<u32, Arm64Error> {
    Ok(0x4EA0_1C00 | (chk_vreg(vm)? << 16) | (chk_vreg(vn)? << 5) | chk_vreg(vd)?)
}

/// 51: `EOR Vd.16B, Vn.16B, Vm.16B`
pub fn enc_eor_16b(vd: VReg, vn: VReg, vm: VReg) -> Result<u32, Arm64Error> {
    Ok(0x6E20_1C00 | (chk_vreg(vm)? << 16) | (chk_vreg(vn)? << 5) | chk_vreg(vd)?)
}

/// 52: `DUP Vd.4S, Wn`
pub fn enc_dup_4s_gp(vd: VReg, rn: Reg) -> Result<u32, Arm64Error> {
    Ok(0x4E04_0C00 | (chk_reg(rn)? << 5) | chk_vreg(vd)?)
}

/// 53: `UMOV Wd, Vn.S[lane]` (`lane in 0..=3`)
pub fn enc_umov_w_lane(rd: Reg, vn: VReg, lane: u8) -> Result<u32, Arm64Error> {
    if lane >= 4 {
        return Err(Arm64Error::InvalidOperand(format!(
            "UMOV_W_LANE lane={lane} >= 4"
        )));
    }
    // imm5 = (lane << 3) | 0b00100 -> bits [20:16]; base 0x0E04_3C00 already has bit 18 set.
    let imm5_hi = u32::from(lane) << 19;
    Ok(0x0E04_3C00 | imm5_hi | (chk_vreg(vn)? << 5) | chk_reg(rd)?)
}

/// 54: `DSB ISH`
pub const fn enc_dsb_ish() -> u32 {
    0xD503_3B9F
}

/// 55: `CSDB`
pub const fn enc_csdb() -> u32 {
    0xD503_229F
}

/// 56: `BRK #imm16`
pub fn enc_brk(imm16: u16) -> u32 {
    0xD420_0000 | (u32::from(imm16) << 5)
}

/// 57: `SVC #0`
pub const fn enc_svc_0() -> u32 {
    0xD400_0001
}

// ============================================================================
// Checked `Arm64Asm` Emitter with Spec Validation & Guarded Div Helpers
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FixupKind {
    B,
    Bl,
    BCond(Cond),
    Cbz(Reg),
    Adr(Reg),
}

#[derive(Debug, Clone, Copy)]
struct Fixup {
    instr_idx: usize,
    label: usize,
    kind: FixupKind,
}

/// Label handle for structured forward/backward branches inside `Arm64Asm`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Label(pub usize);

/// Checked ARM64 instruction buffer verifying every emitted word against
/// `specs/targets/linux_arm64/isa.hol` and forbidding `x18`.
#[derive(Debug, Clone)]
pub struct Arm64Asm<'a> {
    spec: &'a LinuxArm64Spec,
    words: Vec<u32>,
    labels: Vec<Option<usize>>,
    fixups: Vec<Fixup>,
}

impl<'a> Arm64Asm<'a> {
    pub fn new(spec: &'a LinuxArm64Spec) -> Self {
        Self {
            spec,
            words: Vec::with_capacity(128),
            labels: Vec::new(),
            fixups: Vec::new(),
        }
    }

    pub fn pc_instrs(&self) -> usize {
        self.words.len()
    }

    pub fn pc_bytes(&self) -> usize {
        self.words.len() * 4
    }

    pub fn new_label(&mut self) -> Label {
        let id = self.labels.len();
        self.labels.push(None);
        Label(id)
    }

    pub fn bind_label(&mut self, label: Label) -> Result<(), Arm64Error> {
        let slot = self
            .labels
            .get_mut(label.0)
            .ok_or(Arm64Error::UnresolvedLabel(label.0))?;
        *slot = Some(self.words.len());
        Ok(())
    }

    /// Pushes one 32-bit LE word after verifying it strictly matches `isa.hol`
    /// and never touches `x18`.
    pub fn emit(&mut self, word: u32) -> Result<usize, Arm64Error> {
        let row = self
            .spec
            .decode_word(word)
            .ok_or(Arm64Error::OutOfSubsetWord(word))?;
        if word_touches_x18(row.op_id, word) {
            return Err(Arm64Error::ReservedRegisterX18);
        }
        let idx = self.words.len();
        self.words.push(word);
        Ok(idx)
    }

    /// Emits `MOVZ` + up to 3 `MOVK`s to materialize any 64-bit constant into `rd`.
    pub fn emit_mov_imm64(&mut self, rd: Reg, val: u64) -> Result<(), Arm64Error> {
        let mut initialized = false;
        for hw in 0..4u8 {
            let chunk = ((val >> (u32::from(hw) * 16)) & 0xFFFF) as u16;
            if chunk != 0 {
                if !initialized {
                    self.emit(enc_movz_64(rd, chunk, hw)?)?;
                    initialized = true;
                } else {
                    self.emit(enc_movk_64(rd, chunk, hw)?)?;
                }
            }
        }
        if !initialized {
            self.emit(enc_movz_64(rd, 0, 0)?)?;
        }
        Ok(())
    }

    /// Emits an explicitly guarded `UDIV_64` per Lock 3 Rule 3.4:
    /// ```text
    /// [0] CBZ rm, +2      ; if rm == 0 -> [2] BRK #1
    /// [1] B +2            ; else -> [3] UDIV
    /// [2] BRK #1          ; trap (parity with x86_64 #DE / DetWasm Trap::DivByZero)
    /// [3] UDIV rd, rn, rm
    /// ```
    pub fn emit_udiv_guarded(&mut self, rd: Reg, rn: Reg, rm: Reg) -> Result<(), Arm64Error> {
        self.emit(enc_cbz_64(rm, 2)?)?;
        self.emit(enc_b(2)?)?;
        self.emit(enc_brk(1))?;
        self.emit(enc_udiv_64(rd, rn, rm)?)?;
        Ok(())
    }

    /// Emits an explicitly guarded `SDIV_64` per Lock 3 Rule 3.4 (trapping on BOTH
    /// `rm == 0` AND `rn == INT64_MIN && rm == -1`; uses `x16` as scratch temp):
    /// ```text
    /// [0]  CBZ rm, +11            ; rm == 0 -> [11] BRK #1
    /// [1]  MOVZ x16, #0xFFFF, #0
    /// [2]  MOVK x16, #0xFFFF, #16
    /// [3]  MOVK x16, #0xFFFF, #32
    /// [4]  MOVK x16, #0xFFFF, #48 ; x16 = -1
    /// [5]  SUBS xzr, rm, x16      ; cmp rm, -1
    /// [6]  B.NE +6                ; rm != -1 -> [12] SDIV
    /// [7]  MOVZ x16, #0x8000, #48 ; x16 = INT64_MIN
    /// [8]  SUBS xzr, rn, x16      ; cmp rn, INT64_MIN
    /// [9]  B.EQ +2                ; rn == INT64_MIN -> [11] BRK #1
    /// [10] B +2                   ; -> [12] SDIV
    /// [11] BRK #1                 ; trap!
    /// [12] SDIV rd, rn, rm
    /// ```
    pub fn emit_sdiv_guarded(&mut self, rd: Reg, rn: Reg, rm: Reg) -> Result<(), Arm64Error> {
        if rn == Reg::X16 || rm == Reg::X16 {
            return Err(Arm64Error::InvalidOperand(
                "emit_sdiv_guarded reserves x16 as scratch; pass distinct rn/rm".into(),
            ));
        }
        self.emit(enc_cbz_64(rm, 11)?)?;
        self.emit(enc_movz_64(Reg::X16, 0xFFFF, 0)?)?;
        self.emit(enc_movk_64(Reg::X16, 0xFFFF, 1)?)?;
        self.emit(enc_movk_64(Reg::X16, 0xFFFF, 2)?)?;
        self.emit(enc_movk_64(Reg::X16, 0xFFFF, 3)?)?;
        self.emit(enc_subs_reg_64(Reg::XZR, rm, Reg::X16)?)?;
        self.emit(enc_b_cond(Cond::Ne, 6)?)?;
        self.emit(enc_movz_64(Reg::X16, 0x8000, 3)?)?;
        self.emit(enc_subs_reg_64(Reg::XZR, rn, Reg::X16)?)?;
        self.emit(enc_b_cond(Cond::Eq, 2)?)?;
        self.emit(enc_b(2)?)?;
        self.emit(enc_brk(1))?;
        self.emit(enc_sdiv_64(rd, rn, rm)?)?;
        Ok(())
    }

    pub fn emit_b_label(&mut self, label: Label) -> Result<(), Arm64Error> {
        let idx = self.emit(enc_b(0)?)?;
        self.fixups.push(Fixup {
            instr_idx: idx,
            label: label.0,
            kind: FixupKind::B,
        });
        Ok(())
    }

    pub fn emit_bl_label(&mut self, label: Label) -> Result<(), Arm64Error> {
        let idx = self.emit(enc_bl(0)?)?;
        self.fixups.push(Fixup {
            instr_idx: idx,
            label: label.0,
            kind: FixupKind::Bl,
        });
        Ok(())
    }

    pub fn emit_b_cond_label(&mut self, cond: Cond, label: Label) -> Result<(), Arm64Error> {
        let idx = self.emit(enc_b_cond(cond, 0)?)?;
        self.fixups.push(Fixup {
            instr_idx: idx,
            label: label.0,
            kind: FixupKind::BCond(cond),
        });
        Ok(())
    }

    pub fn emit_cbz_label(&mut self, rt: Reg, label: Label) -> Result<(), Arm64Error> {
        let idx = self.emit(enc_cbz_64(rt, 0)?)?;
        self.fixups.push(Fixup {
            instr_idx: idx,
            label: label.0,
            kind: FixupKind::Cbz(rt),
        });
        Ok(())
    }

    pub fn emit_adr_label(&mut self, rd: Reg, label: Label) -> Result<(), Arm64Error> {
        let idx = self.emit(enc_adr(rd, 0)?)?;
        self.fixups.push(Fixup {
            instr_idx: idx,
            label: label.0,
            kind: FixupKind::Adr(rd),
        });
        Ok(())
    }

    /// Resolves all label fixups, re-verifies every 32-bit word against `isa.hol`
    /// and the `x18` ban, and returns the finalized little-endian machine-code words.
    pub fn finish_words(mut self) -> Result<Vec<u32>, Arm64Error> {
        for fx in &self.fixups {
            let target = self
                .labels
                .get(fx.label)
                .and_then(|o| *o)
                .ok_or(Arm64Error::UnresolvedLabel(fx.label))?;
            let delta_instrs = (target as isize - fx.instr_idx as isize) as i32;
            let patched = match fx.kind {
                FixupKind::B => enc_b(delta_instrs)?,
                FixupKind::Bl => enc_bl(delta_instrs)?,
                FixupKind::BCond(c) => enc_b_cond(c, delta_instrs)?,
                FixupKind::Cbz(rt) => enc_cbz_64(rt, delta_instrs)?,
                FixupKind::Adr(rd) => enc_adr(rd, delta_instrs * 4)?,
            };
            let row = self
                .spec
                .decode_word(patched)
                .ok_or(Arm64Error::OutOfSubsetWord(patched))?;
            if word_touches_x18(row.op_id, patched) {
                return Err(Arm64Error::ReservedRegisterX18);
            }
            if let Some(slot) = self.words.get_mut(fx.instr_idx) {
                *slot = patched;
            }
        }
        Ok(self.words)
    }

    /// Finalizes and serializes all 32-bit instructions in little-endian byte order.
    pub fn finish_bytes(self) -> Result<Vec<u8>, Arm64Error> {
        let words = self.finish_words()?;
        let mut bytes = Vec::with_capacity(words.len() * 4);
        for w in words {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        Ok(bytes)
    }
}
