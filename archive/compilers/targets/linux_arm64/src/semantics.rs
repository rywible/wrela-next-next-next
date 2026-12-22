#![forbid(unsafe_code)]

//! Executable reference semantics for all 58 baseline ARMv8.0-A + NEON
//! instructions pinned in `specs/targets/linux_arm64/isa.hol`, plus canonical
//! Lock 3 §1.3 `WRELA-V2-CONFORM\0` transcript digest computation.
//!
//! Models true ARM64 silicon semantics (non-trapping `UDIV_64`/`SDIV_64`,
//! exact NZCV flags, 128-bit NEON lanes, `SP` vs `XZR` context separation,
//! `UBFM_64`/`SBFM_64` bitfields, `STP_X_PRE`/`LDP_X_POST`, `BRK`, `SVC_0`).
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::fmt;

use holw_sdk::v2::{hv2_tagged, Digest128};

use crate::elf64::ELF64_TEXT_VADDR;
use crate::spec_loader::{word_touches_x18, LinuxArm64Spec, TARGET_ID_LINUX_ARM64};

/// Lock 3 §1.3 domain tag for differential conformance transcripts.
pub const TAG_CONFORM: &[u8] = b"WRELA-V2-CONFORM\0";

/// Architectural NZCV condition flags.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Nzcv {
    pub n: bool,
    pub z: bool,
    pub c: bool,
    pub v: bool,
}

impl Nzcv {
    pub const fn eval_cond(self, cond: u8) -> bool {
        let base = match cond & 0xE {
            0x0 => self.z,                       // EQ / NE
            0x2 => self.c,                       // CS / CC
            0x4 => self.n,                       // MI / PL
            0x6 => self.v,                       // VS / VC
            0x8 => self.c && !self.z,            // HI / LS
            0xA => self.n == self.v,             // GE / LT
            0xC => !self.z && (self.n == self.v), // GT / LE
            _ => true,                           // AL / NV
        };
        if (cond & 0xE) == 0xE {
            true
        } else if (cond & 1) == 1 {
            !base
        } else {
            base
        }
    }
}

/// Complete executable state for the 58-op ARM64 reference model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64RefState {
    /// GP registers `x0..=x30` (index 31 is never written here; see `sp`).
    pub x: [u64; 31],
    /// Separate stack pointer register `SP`.
    pub sp: u64,
    /// 128-bit NEON vector registers `v0..=v31` (little-endian `u128`).
    pub v: [u128; 32],
    /// Current instruction virtual address (`PC`).
    pub pc: u64,
    /// Condition flags (`NZCV`).
    pub nzcv: Nzcv,
    /// Contiguous virtual memory slice `[mem_base .. mem_base + mem.len())`.
    pub mem_base: u64,
    pub mem: Vec<u8>,
    /// Captured `write(1, ...)` stdout bytes.
    pub stdout: Vec<u8>,
    /// Set to `true` when `BRK` executes.
    pub trapped: bool,
    /// Set to `Some(code)` when `exit_group(code)` executes.
    pub exited: Option<i32>,
    /// Recorded syscall numbers invoked via `SVC_0`.
    pub syscalls_seen: Vec<u16>,
    /// Recorded `op_id` execution histogram across all 58 instructions.
    pub op_counts: [u64; 58],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SemError {
    OutOfSubsetWord { pc: u64, word: u32 },
    ReservedX18 { pc: u64, word: u32 },
    PcOutOfBounds(u64),
    MemOutOfBounds { addr: u64, len: usize },
    StepLimitExceeded(usize),
    UnsupportedSyscall(u64),
}

impl fmt::Display for SemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutOfSubsetWord { pc, word } => {
                write!(f, "out-of-subset ARM64 word 0x{word:08x} at pc 0x{pc:x}")
            }
            Self::ReservedX18 { pc, word } => {
                write!(f, "forbidden x18 access in word 0x{word:08x} at pc 0x{pc:x}")
            }
            Self::PcOutOfBounds(pc) => write!(f, "PC 0x{pc:x} out of code bounds"),
            Self::MemOutOfBounds { addr, len } => {
                write!(f, "memory access [0x{addr:x}..+{len}] out of arena")
            }
            Self::StepLimitExceeded(n) => write!(f, "reference interpreter exceeded {n} steps"),
            Self::UnsupportedSyscall(nr) => write!(f, "unsupported syscall nr {nr}"),
        }
    }
}

impl std::error::Error for SemError {}

impl Arm64RefState {
    /// Creates a fresh reference state with `mem` mapped at `mem_base`, `sp` near top of arena,
    /// and `pc = code_base`.
    pub fn new(code_base: u64, mem_base: u64, mem_size: usize) -> Self {
        let aligned_size = (mem_size.max(4096) + 15) & !15;
        let sp = mem_base + aligned_size as u64 - 256;
        Self {
            x: [0u64; 31],
            sp,
            v: [0u128; 32],
            pc: code_base,
            nzcv: Nzcv::default(),
            mem_base,
            mem: vec![0u8; aligned_size],
            stdout: Vec::new(),
            trapped: false,
            exited: None,
            syscalls_seen: Vec::new(),
            op_counts: [0u64; 58],
        }
    }

    pub fn read_gp_zr(&self, idx: usize) -> u64 {
        if idx >= 31 {
            0
        } else {
            self.x[idx]
        }
    }

    pub fn write_gp_zr(&mut self, idx: usize, val: u64) {
        if idx < 31 {
            self.x[idx] = val;
        }
    }

    pub fn read_gp_sp(&self, idx: usize) -> u64 {
        if idx >= 31 {
            self.sp
        } else {
            self.x[idx]
        }
    }

    pub fn write_gp_sp(&mut self, idx: usize, val: u64) {
        if idx >= 31 {
            self.sp = val;
        } else {
            self.x[idx] = val;
        }
    }

    fn mem_slice(&self, addr: u64, len: usize) -> Result<&[u8], SemError> {
        let off = addr
            .checked_sub(self.mem_base)
            .ok_or(SemError::MemOutOfBounds { addr, len })? as usize;
        let end = off
            .checked_add(len)
            .ok_or(SemError::MemOutOfBounds { addr, len })?;
        self.mem
            .get(off..end)
            .ok_or(SemError::MemOutOfBounds { addr, len })
    }

    fn mem_slice_mut(&mut self, addr: u64, len: usize) -> Result<&mut [u8], SemError> {
        let off = addr
            .checked_sub(self.mem_base)
            .ok_or(SemError::MemOutOfBounds { addr, len })? as usize;
        let end = off
            .checked_add(len)
            .ok_or(SemError::MemOutOfBounds { addr, len })?;
        self.mem
            .get_mut(off..end)
            .ok_or(SemError::MemOutOfBounds { addr, len })
    }

    fn load_u8(&self, addr: u64) -> Result<u8, SemError> {
        Ok(self.mem_slice(addr, 1)?[0])
    }

    fn load_u16(&self, addr: u64) -> Result<u16, SemError> {
        let s = self.mem_slice(addr, 2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    fn load_u32(&self, addr: u64) -> Result<u32, SemError> {
        let s = self.mem_slice(addr, 4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    fn load_u64(&self, addr: u64) -> Result<u64, SemError> {
        let s = self.mem_slice(addr, 8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    fn load_u128(&self, addr: u64) -> Result<u128, SemError> {
        let lo = u128::from(self.load_u64(addr)?);
        let hi = u128::from(self.load_u64(addr + 8)?);
        Ok(lo | (hi << 64))
    }

    fn store_u8(&mut self, addr: u64, val: u8) -> Result<(), SemError> {
        let s = self.mem_slice_mut(addr, 1)?;
        s[0] = val;
        Ok(())
    }

    fn store_u16(&mut self, addr: u64, val: u16) -> Result<(), SemError> {
        self.mem_slice_mut(addr, 2)?.copy_from_slice(&val.to_le_bytes());
        Ok(())
    }

    fn store_u32(&mut self, addr: u64, val: u32) -> Result<(), SemError> {
        self.mem_slice_mut(addr, 4)?.copy_from_slice(&val.to_le_bytes());
        Ok(())
    }

    fn store_u64(&mut self, addr: u64, val: u64) -> Result<(), SemError> {
        self.mem_slice_mut(addr, 8)?.copy_from_slice(&val.to_le_bytes());
        Ok(())
    }

    fn store_u128(&mut self, addr: u64, val: u128) -> Result<(), SemError> {
        self.store_u64(addr, val as u64)?;
        self.store_u64(addr + 8, (val >> 64) as u64)?;
        Ok(())
    }

    /// Runs `code_words` mapped at `code_base` up to `max_steps` instructions until
    /// `BRK` trap, `exit_group`, or reaching the end of `code_words`.
    pub fn run_words(
        &mut self,
        spec: &LinuxArm64Spec,
        code_base: u64,
        code_words: &[u32],
        max_steps: usize,
    ) -> Result<usize, SemError> {
        let code_end = code_base + (code_words.len() as u64) * 4;
        for step in 0..max_steps {
            if self.trapped || self.exited.is_some() || self.pc == code_end {
                return Ok(step);
            }
            if self.pc < code_base || self.pc >= code_end || (self.pc - code_base) % 4 != 0 {
                return Err(SemError::PcOutOfBounds(self.pc));
            }
            let idx = ((self.pc - code_base) / 4) as usize;
            let word = code_words[idx];
            self.step_word(spec, word)?;
        }
        Err(SemError::StepLimitExceeded(max_steps))
    }

    /// Executes one 32-bit ARM64 instruction word according to `specs/targets/linux_arm64/isa.hol`.
    pub fn step_word(&mut self, spec: &LinuxArm64Spec, word: u32) -> Result<(), SemError> {
        let row = spec.decode_word(word).ok_or(SemError::OutOfSubsetWord {
            pc: self.pc,
            word,
        })?;
        if word_touches_x18(row.op_id, word) {
            return Err(SemError::ReservedX18 { pc: self.pc, word });
        }
        let op_id = usize::from(row.op_id);
        if let Some(c) = self.op_counts.get_mut(op_id) {
            *c += 1;
        }

        let rd = (word & 0x1F) as usize;
        let rn = ((word >> 5) & 0x1F) as usize;
        let rm = ((word >> 16) & 0x1F) as usize;
        let ra = ((word >> 10) & 0x1F) as usize;
        let next_pc = self.pc.wrapping_add(4);

        match row.op_id {
            // 0: MOVZ_64
            0 => {
                let hw = ((word >> 21) & 0x3) * 16;
                let imm16 = u64::from((word >> 5) & 0xFFFF);
                self.write_gp_zr(rd, imm16 << hw);
                self.pc = next_pc;
            }
            // 1: MOVK_64
            1 => {
                let hw = ((word >> 21) & 0x3) * 16;
                let imm16 = u64::from((word >> 5) & 0xFFFF);
                let cur = self.read_gp_zr(rd);
                let cleared = cur & !(0xFFFFu64 << hw);
                self.write_gp_zr(rd, cleared | (imm16 << hw));
                self.pc = next_pc;
            }
            // 2: ORR_REG_64
            2 => {
                let res = self.read_gp_zr(rn) | self.read_gp_zr(rm);
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 3: ADR
            3 => {
                let immlo = (word >> 29) & 0x3;
                let immhi = (word >> 5) & 0x7FFFF;
                let raw = (immhi << 2) | immlo;
                let off = sign_extend_i64(u64::from(raw), 21);
                self.write_gp_zr(rd, self.pc.wrapping_add(off as u64));
                self.pc = next_pc;
            }
            // 4: ADRP
            4 => {
                let immlo = (word >> 29) & 0x3;
                let immhi = (word >> 5) & 0x7FFFF;
                let raw = (immhi << 2) | immlo;
                let off = sign_extend_i64(u64::from(raw), 21) << 12;
                let page_pc = self.pc & !0xFFF;
                self.write_gp_zr(rd, page_pc.wrapping_add(off as u64));
                self.pc = next_pc;
            }
            // 5: CSEL_64
            5 => {
                let cond = ((word >> 12) & 0xF) as u8;
                let res = if self.nzcv.eval_cond(cond) {
                    self.read_gp_zr(rn)
                } else {
                    self.read_gp_zr(rm)
                };
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 6: CSINC_64
            6 => {
                let cond = ((word >> 12) & 0xF) as u8;
                let res = if self.nzcv.eval_cond(cond) {
                    self.read_gp_zr(rn)
                } else {
                    self.read_gp_zr(rm).wrapping_add(1)
                };
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 7: ADD_REG_64
            7 => {
                let res = self.read_gp_zr(rn).wrapping_add(self.read_gp_zr(rm));
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 8: ADD_IMM_64 (SP context)
            8 => {
                let imm = decode_add_sub_imm12(word);
                let res = self.read_gp_sp(rn).wrapping_add(imm);
                self.write_gp_sp(rd, res);
                self.pc = next_pc;
            }
            // 9: SUB_REG_64
            9 => {
                let res = self.read_gp_zr(rn).wrapping_sub(self.read_gp_zr(rm));
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 10: SUB_IMM_64 (SP context)
            10 => {
                let imm = decode_add_sub_imm12(word);
                let res = self.read_gp_sp(rn).wrapping_sub(imm);
                self.write_gp_sp(rd, res);
                self.pc = next_pc;
            }
            // 11: SUBS_REG_64
            11 => {
                let a = self.read_gp_zr(rn);
                let b = self.read_gp_zr(rm);
                let (res, flags) = sub_with_flags(a, b);
                self.nzcv = flags;
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 12: SUBS_IMM_64 (Rn is SP, Rd is XZR)
            12 => {
                let a = self.read_gp_sp(rn);
                let imm = decode_add_sub_imm12(word);
                let (res, flags) = sub_with_flags(a, imm);
                self.nzcv = flags;
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 13: MUL_64
            13 => {
                let res = self.read_gp_zr(rn).wrapping_mul(self.read_gp_zr(rm));
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 14: UMULH_64
            14 => {
                let prod = u128::from(self.read_gp_zr(rn)) * u128::from(self.read_gp_zr(rm));
                self.write_gp_zr(rd, (prod >> 64) as u64);
                self.pc = next_pc;
            }
            // 15: MSUB_64
            15 => {
                let a = self.read_gp_zr(ra);
                let n = self.read_gp_zr(rn);
                let m = self.read_gp_zr(rm);
                self.write_gp_zr(rd, a.wrapping_sub(n.wrapping_mul(m)));
                self.pc = next_pc;
            }
            // 16: AND_REG_64
            16 => {
                let res = self.read_gp_zr(rn) & self.read_gp_zr(rm);
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 17: ANDS_REG_64
            17 => {
                let res = self.read_gp_zr(rn) & self.read_gp_zr(rm);
                self.nzcv = Nzcv {
                    n: (res >> 63) != 0,
                    z: res == 0,
                    c: false,
                    v: false,
                };
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 18: EOR_REG_64
            18 => {
                let res = self.read_gp_zr(rn) ^ self.read_gp_zr(rm);
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 19: LSLV_64
            19 => {
                let sh = (self.read_gp_zr(rm) & 63) as u32;
                self.write_gp_zr(rd, self.read_gp_zr(rn).wrapping_shl(sh));
                self.pc = next_pc;
            }
            // 20: LSRV_64
            20 => {
                let sh = (self.read_gp_zr(rm) & 63) as u32;
                self.write_gp_zr(rd, self.read_gp_zr(rn).wrapping_shr(sh));
                self.pc = next_pc;
            }
            // 21: ASRV_64
            21 => {
                let sh = (self.read_gp_zr(rm) & 63) as u32;
                self.write_gp_zr(rd, ((self.read_gp_zr(rn) as i64).wrapping_shr(sh)) as u64);
                self.pc = next_pc;
            }
            // 22: RORV_64
            22 => {
                let sh = (self.read_gp_zr(rm) & 63) as u32;
                self.write_gp_zr(rd, self.read_gp_zr(rn).rotate_right(sh));
                self.pc = next_pc;
            }
            // 23: UBFM_64
            23 => {
                let immr = ((word >> 16) & 63) as u32;
                let imms = ((word >> 10) & 63) as u32;
                let src = self.read_gp_zr(rn);
                let res = eval_ubfm_64(src, immr, imms);
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 24: SBFM_64
            24 => {
                let immr = ((word >> 16) & 63) as u32;
                let imms = ((word >> 10) & 63) as u32;
                let src = self.read_gp_zr(rn);
                let res = eval_sbfm_64(src, immr, imms);
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 25: UDIV_64 (true ARM64 non-trapping hardware semantics: / 0 -> 0)
            25 => {
                let n = self.read_gp_zr(rn);
                let m = self.read_gp_zr(rm);
                let res = if m == 0 { 0 } else { n / m };
                self.write_gp_zr(rd, res);
                self.pc = next_pc;
            }
            // 26: SDIV_64 (true ARM64 non-trapping hardware semantics: / 0 -> 0, MIN / -1 -> MIN)
            26 => {
                let n = self.read_gp_zr(rn) as i64;
                let m = self.read_gp_zr(rm) as i64;
                let res = if m == 0 {
                    0
                } else if n == i64::MIN && m == -1 {
                    i64::MIN
                } else {
                    n / m
                };
                self.write_gp_zr(rd, res as u64);
                self.pc = next_pc;
            }
            // 27: B
            27 => {
                let off = sign_extend_i64(u64::from(word & 0x03FF_FFFF), 26) * 4;
                self.pc = self.pc.wrapping_add(off as u64);
            }
            // 28: BL
            28 => {
                let off = sign_extend_i64(u64::from(word & 0x03FF_FFFF), 26) * 4;
                self.x[30] = next_pc;
                self.pc = self.pc.wrapping_add(off as u64);
            }
            // 29: RET (X30 fixed)
            29 => {
                self.pc = self.x[30];
            }
            // 30: B_COND
            30 => {
                let cond = (word & 0xF) as u8;
                let off = sign_extend_i64(u64::from((word >> 5) & 0x7FFFF), 19) * 4;
                if self.nzcv.eval_cond(cond) {
                    self.pc = self.pc.wrapping_add(off as u64);
                } else {
                    self.pc = next_pc;
                }
            }
            // 31: CBZ_64
            31 => {
                let off = sign_extend_i64(u64::from((word >> 5) & 0x7FFFF), 19) * 4;
                if self.read_gp_zr(rd) == 0 {
                    self.pc = self.pc.wrapping_add(off as u64);
                } else {
                    self.pc = next_pc;
                }
            }
            // 32: BLR
            32 => {
                let target = self.read_gp_zr(rn);
                self.x[30] = next_pc;
                self.pc = target;
            }
            // 33: BR
            33 => {
                self.pc = self.read_gp_zr(rn);
            }
            // 34: LDRB_UIMM
            34 => {
                let off = u64::from((word >> 10) & 0xFFF);
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                let val = u64::from(self.load_u8(addr)?);
                self.write_gp_zr(rd, val);
                self.pc = next_pc;
            }
            // 35: LDRH_UIMM
            35 => {
                let off = u64::from((word >> 10) & 0xFFF) * 2;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                let val = u64::from(self.load_u16(addr)?);
                self.write_gp_zr(rd, val);
                self.pc = next_pc;
            }
            // 36: LDR_W_UIMM
            36 => {
                let off = u64::from((word >> 10) & 0xFFF) * 4;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                let val = u64::from(self.load_u32(addr)?);
                self.write_gp_zr(rd, val);
                self.pc = next_pc;
            }
            // 37: LDR_X_UIMM
            37 => {
                let off = u64::from((word >> 10) & 0xFFF) * 8;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                let val = self.load_u64(addr)?;
                self.write_gp_zr(rd, val);
                self.pc = next_pc;
            }
            // 38: STRB_UIMM
            38 => {
                let off = u64::from((word >> 10) & 0xFFF);
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                self.store_u8(addr, self.read_gp_zr(rd) as u8)?;
                self.pc = next_pc;
            }
            // 39: STRH_UIMM
            39 => {
                let off = u64::from((word >> 10) & 0xFFF) * 2;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                self.store_u16(addr, self.read_gp_zr(rd) as u16)?;
                self.pc = next_pc;
            }
            // 40: STR_W_UIMM
            40 => {
                let off = u64::from((word >> 10) & 0xFFF) * 4;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                self.store_u32(addr, self.read_gp_zr(rd) as u32)?;
                self.pc = next_pc;
            }
            // 41: STR_X_UIMM
            41 => {
                let off = u64::from((word >> 10) & 0xFFF) * 8;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                self.store_u64(addr, self.read_gp_zr(rd))?;
                self.pc = next_pc;
            }
            // 42: STP_X_PRE
            42 => {
                let imm7 = sign_extend_i64(u64::from((word >> 15) & 0x7F), 7) * 8;
                let addr = self.read_gp_sp(rn).wrapping_add(imm7 as u64);
                let v1 = self.read_gp_zr(rd);
                let v2 = self.read_gp_zr(ra);
                self.store_u64(addr, v1)?;
                self.store_u64(addr + 8, v2)?;
                self.write_gp_sp(rn, addr);
                self.pc = next_pc;
            }
            // 43: LDP_X_POST
            43 => {
                let imm7 = sign_extend_i64(u64::from((word >> 15) & 0x7F), 7) * 8;
                let addr = self.read_gp_sp(rn);
                let v1 = self.load_u64(addr)?;
                let v2 = self.load_u64(addr + 8)?;
                self.write_gp_zr(rd, v1);
                self.write_gp_zr(ra, v2);
                self.write_gp_sp(rn, addr.wrapping_add(imm7 as u64));
                self.pc = next_pc;
            }
            // 44: LDR_Q_UIMM
            44 => {
                let off = u64::from((word >> 10) & 0xFFF) * 16;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                self.v[rd] = self.load_u128(addr)?;
                self.pc = next_pc;
            }
            // 45: STR_Q_UIMM
            45 => {
                let off = u64::from((word >> 10) & 0xFFF) * 16;
                let addr = self.read_gp_sp(rn).wrapping_add(off);
                self.store_u128(addr, self.v[rd])?;
                self.pc = next_pc;
            }
            // 46: ADD_4S
            46 => {
                self.v[rd] = simd_4s_binop(self.v[rn], self.v[rm], u32::wrapping_add);
                self.pc = next_pc;
            }
            // 47: SUB_4S
            47 => {
                self.v[rd] = simd_4s_binop(self.v[rn], self.v[rm], u32::wrapping_sub);
                self.pc = next_pc;
            }
            // 48: MUL_4S
            48 => {
                self.v[rd] = simd_4s_binop(self.v[rn], self.v[rm], u32::wrapping_mul);
                self.pc = next_pc;
            }
            // 49: AND_16B
            49 => {
                self.v[rd] = self.v[rn] & self.v[rm];
                self.pc = next_pc;
            }
            // 50: ORR_16B
            50 => {
                self.v[rd] = self.v[rn] | self.v[rm];
                self.pc = next_pc;
            }
            // 51: EOR_16B
            51 => {
                self.v[rd] = self.v[rn] ^ self.v[rm];
                self.pc = next_pc;
            }
            // 52: DUP_4S_GP
            52 => {
                let w = self.read_gp_zr(rn) as u32;
                let lane = u128::from(w);
                self.v[rd] = lane | (lane << 32) | (lane << 64) | (lane << 96);
                self.pc = next_pc;
            }
            // 53: UMOV_W_LANE
            53 => {
                let lane = ((word >> 19) & 0x3) * 32;
                let val = ((self.v[rn] >> lane) & 0xFFFF_FFFF) as u64;
                self.write_gp_zr(rd, val);
                self.pc = next_pc;
            }
            // 54, 55: DSB_ISH, CSDB (sequential no-op)
            54 | 55 => {
                self.pc = next_pc;
            }
            // 56: BRK
            56 => {
                self.trapped = true;
            }
            // 57: SVC_0
            57 => {
                let nr = self.x[8];
                self.syscalls_seen.push(nr as u16);
                match nr {
                    // rt_sigaction(134) -> return 0
                    134 => {
                        self.x[0] = 0;
                        self.pc = next_pc;
                    }
                    // write(64) to fd=1 -> capture stdout
                    64 => {
                        let fd = self.x[0];
                        let buf = self.x[1];
                        let len = self.x[2] as usize;
                        if fd == 1 {
                            let bytes = self.mem_slice(buf, len)?.to_vec();
                            self.stdout.extend_from_slice(&bytes);
                            self.x[0] = len as u64;
                        } else {
                            self.x[0] = (-9i64) as u64; // -EBADF
                        }
                        self.pc = next_pc;
                    }
                    // exit_group(94)
                    94 => {
                        self.exited = Some((self.x[0] & 0xFF) as i32);
                    }
                    other => return Err(SemError::UnsupportedSyscall(other)),
                }
            }
            _ => {
                return Err(SemError::OutOfSubsetWord {
                    pc: self.pc,
                    word,
                })
            }
        }

        Ok(())
    }
}

/// Evaluates an isolated ARM64 instruction sequence at `ELF64_TEXT_VADDR` in the reference model.
pub fn eval_ref_words(
    spec: &LinuxArm64Spec,
    code_words: &[u32],
    mem_base: u64,
    mem_size: usize,
    max_steps: usize,
) -> Result<Arm64RefState, SemError> {
    let mut st = Arm64RefState::new(ELF64_TEXT_VADDR, mem_base, mem_size);
    st.run_words(spec, ELF64_TEXT_VADDR, code_words, max_steps)?;
    Ok(st)
}

/// Computes the canonical Lock 3 §1.3 `WRELA-V2-CONFORM\0` transcript digest.
pub fn compute_conform_digest(n_cases: u32, seed: u64, case_stream: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(14 + case_stream.len());
    payload.extend_from_slice(&TARGET_ID_LINUX_ARM64.to_le_bytes());
    payload.extend_from_slice(&n_cases.to_le_bytes());
    payload.extend_from_slice(&seed.to_le_bytes());
    payload.extend_from_slice(case_stream);
    hv2_tagged(TAG_CONFORM, &payload)
}

fn sign_extend_i64(val: u64, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((val << shift) as i64) >> shift
}

fn decode_add_sub_imm12(word: u32) -> u64 {
    let imm12 = u64::from((word >> 10) & 0xFFF);
    let shift = ((word >> 22) & 1) != 0;
    if shift {
        imm12 << 12
    } else {
        imm12
    }
}

fn sub_with_flags(a: u64, b: u64) -> (u64, Nzcv) {
    // ARM64 SUBS computes a + (~b) + 1; carry out == (a >= b) unsigned.
    let res = a.wrapping_sub(b);
    let n = (res >> 63) != 0;
    let z = res == 0;
    let c = a >= b;
    let sa = (a >> 63) != 0;
    let sb = (b >> 63) != 0;
    let sr = n;
    let v = (sa != sb) && (sa != sr);
    (res, Nzcv { n, z, c, v })
}

fn eval_ubfm_64(src: u64, immr: u32, imms: u32) -> u64 {
    if imms >= immr {
        // Unsigned bitfield extract: bits [imms : immr] shifted down to bit 0.
        let width = imms - immr + 1;
        let shifted = src >> immr;
        if width >= 64 {
            shifted
        } else {
            shifted & ((1u64 << width) - 1)
        }
    } else {
        // Unsigned bitfield insert (e.g. LSL #k where immr = 64-k, imms = 63-k):
        let shift = 64 - immr;
        let width = imms + 1;
        let mask = if width >= 64 {
            u64::MAX
        } else {
            (1u64 << width) - 1
        };
        (src & mask).wrapping_shl(shift)
    }
}

fn eval_sbfm_64(src: u64, immr: u32, imms: u32) -> u64 {
    if imms >= immr {
        // Signed bitfield extract (e.g. ASR #k, SXTB/H/W): bits [imms : immr], sign-extended from width.
        let width = imms - immr + 1;
        let shifted = src >> immr;
        if width >= 64 {
            shifted
        } else {
            sign_extend_i64(shifted & ((1u64 << width) - 1), width) as u64
        }
    } else {
        // Signed bitfield insert: low `imms+1` bits shifted left by `64-immr`, sign-extended from top bit.
        let shift = 64 - immr;
        let width = imms + 1;
        let sign_bit = if (src >> imms) & 1 != 0 {
            let top = shift + width;
            if top >= 64 {
                0u64
            } else {
                !((1u64 << top) - 1)
            }
        } else {
            0u64
        };
        let mask = if width >= 64 {
            u64::MAX
        } else {
            (1u64 << width) - 1
        };
        ((src & mask).wrapping_shl(shift)) | sign_bit
    }
}

fn simd_4s_binop(a: u128, b: u128, f: fn(u32, u32) -> u32) -> u128 {
    let mut out = 0u128;
    for lane in 0..4u32 {
        let sh = lane * 32;
        let la = ((a >> sh) & 0xFFFF_FFFF) as u32;
        let lb = ((b >> sh) & 0xFFFF_FFFF) as u32;
        out |= u128::from(f(la, lb)) << sh;
    }
    out
}
