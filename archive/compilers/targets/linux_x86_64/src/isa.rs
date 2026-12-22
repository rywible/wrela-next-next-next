//! Exact 58-instruction baseline `x86_64-v1` + SSE2 encoder and strict single-pass decoder
//! matching `specs/targets/linux_x86_64/isa.hol` (`op_id = 0..=57`) 1-to-1.
//!
//! Also provides verified Linux `x86_64` syscall numbers (`syscalls.hol`), explicit
//! `CMP + Jcc -> UD2` division guards (`DIV_R` / `IDIV_R`), and `oldfd != newfd` `dup3` guards.

use crate::TargetError;

/// Linux `x86_64` verified syscall numbers (`specs/targets/linux_x86_64/syscalls.hol`).
pub mod nr {
    pub const READ: u64 = 0;
    pub const WRITE: u64 = 1;
    pub const CLOSE: u64 = 3;
    pub const FSTAT: u64 = 5;
    pub const LSEEK: u64 = 8;
    pub const MMAP: u64 = 9;
    pub const MUNMAP: u64 = 11;
    pub const RT_SIGACTION: u64 = 13;
    pub const FORK: u64 = 57;
    pub const EXECVE: u64 = 59;
    pub const WAIT4: u64 = 61;
    pub const FSYNC: u64 = 74;
    pub const GETDENTS64: u64 = 217;
    pub const EXIT_GROUP: u64 = 231;
    pub const OPENAT: u64 = 257;
    pub const MKDIRAT: u64 = 258;
    pub const UNLINKAT: u64 = 263;
    pub const RENAMEAT: u64 = 264;
    pub const DUP3: u64 = 292;
    pub const PIPE2: u64 = 293;

    pub const SIGPIPE: u64 = 13;
    pub const SIG_IGN: u64 = 1;
    pub const AT_FDCWD: i64 = -100;
    pub const O_RDONLY: u64 = 0;
    pub const O_WRONLY: u64 = 1;
    pub const O_CREAT: u64 = 0x0040;
    pub const O_TRUNC: u64 = 0x0200;
    pub const O_DIRECTORY: u64 = 0x0001_0000;
}

/// 64-bit general-purpose `x86_64` register (`0..=15`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Reg {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

impl Reg {
    pub const fn idx(self) -> u8 {
        self as u8
    }

    pub const fn from_idx(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Rax),
            1 => Some(Self::Rcx),
            2 => Some(Self::Rdx),
            3 => Some(Self::Rbx),
            4 => Some(Self::Rsp),
            5 => Some(Self::Rbp),
            6 => Some(Self::Rsi),
            7 => Some(Self::Rdi),
            8 => Some(Self::R8),
            9 => Some(Self::R9),
            10 => Some(Self::R10),
            11 => Some(Self::R11),
            12 => Some(Self::R12),
            13 => Some(Self::R13),
            14 => Some(Self::R14),
            15 => Some(Self::R15),
            _ => None,
        }
    }
}

/// 128-bit SSE2 XMM register (`0..=15`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Xmm {
    Xmm0 = 0,
    Xmm1 = 1,
    Xmm2 = 2,
    Xmm3 = 3,
    Xmm4 = 4,
    Xmm5 = 5,
    Xmm6 = 6,
    Xmm7 = 7,
    Xmm8 = 8,
    Xmm9 = 9,
    Xmm10 = 10,
    Xmm11 = 11,
    Xmm12 = 12,
    Xmm13 = 13,
    Xmm14 = 14,
    Xmm15 = 15,
}

impl Xmm {
    pub const fn idx(self) -> u8 {
        self as u8
    }

    pub const fn from_idx(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Xmm0),
            1 => Some(Self::Xmm1),
            2 => Some(Self::Xmm2),
            3 => Some(Self::Xmm3),
            4 => Some(Self::Xmm4),
            5 => Some(Self::Xmm5),
            6 => Some(Self::Xmm6),
            7 => Some(Self::Xmm7),
            8 => Some(Self::Xmm8),
            9 => Some(Self::Xmm9),
            10 => Some(Self::Xmm10),
            11 => Some(Self::Xmm11),
            12 => Some(Self::Xmm12),
            13 => Some(Self::Xmm13),
            14 => Some(Self::Xmm14),
            15 => Some(Self::Xmm15),
            _ => None,
        }
    }
}

/// `x86_64` condition code nibble (`0x0..=0xF`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Cc {
    O = 0x0,
    No = 0x1,
    B = 0x2,
    Ae = 0x3,
    E = 0x4,
    Ne = 0x5,
    Be = 0x6,
    A = 0x7,
    S = 0x8,
    Ns = 0x9,
    P = 0xA,
    Np = 0xB,
    L = 0xC,
    Ge = 0xD,
    Le = 0xE,
    G = 0xF,
}

impl Cc {
    pub const fn code(self) -> u8 {
        self as u8
    }

    pub const fn from_code(v: u8) -> Option<Self> {
        match v {
            0x0 => Some(Self::O),
            0x1 => Some(Self::No),
            0x2 => Some(Self::B),
            0x3 => Some(Self::Ae),
            0x4 => Some(Self::E),
            0x5 => Some(Self::Ne),
            0x6 => Some(Self::Be),
            0x7 => Some(Self::A),
            0x8 => Some(Self::S),
            0x9 => Some(Self::Ns),
            0xA => Some(Self::P),
            0xB => Some(Self::Np),
            0xC => Some(Self::L),
            0xD => Some(Self::Ge),
            0xE => Some(Self::Le),
            0xF => Some(Self::G),
            _ => None,
        }
    }
}

/// Exact 58 instructions in `specs/targets/linux_x86_64/isa.hol` (`op_id = 0..=57`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X64Instr {
    // Data / imm (0..=7)
    MovRr { dst: Reg, src: Reg },
    Mov32Rr { dst: Reg, src: Reg },
    MovRi64 { dst: Reg, imm: u64 },
    CmovccRr { cc: Cc, dst: Reg, src: Reg },
    LeaRbDisp { dst: Reg, base: Reg, disp: i32 },
    LeaRip { dst: Reg, disp: i32 },
    PushR { src: Reg },
    PopR { dst: Reg },
    // ALU / shift (8..=27)
    AddRr { dst: Reg, src: Reg },
    AddRi32 { dst: Reg, imm: i32 },
    SubRr { dst: Reg, src: Reg },
    SubRi32 { dst: Reg, imm: i32 },
    ImulRr { dst: Reg, src: Reg },
    MulRHi { src: Reg },
    Cqo,
    AndRr { dst: Reg, src: Reg },
    AndRi32 { dst: Reg, imm: i32 },
    OrRr { dst: Reg, src: Reg },
    XorRr { dst: Reg, src: Reg },
    ShlRCl { dst: Reg },
    ShlRi8 { dst: Reg, imm: u8 },
    ShrRCl { dst: Reg },
    ShrRi8 { dst: Reg, imm: u8 },
    SarRCl { dst: Reg },
    SarRi8 { dst: Reg, imm: u8 },
    RorRi8 { dst: Reg, imm: u8 },
    DivR { src: Reg },
    IdivR { src: Reg },
    // Compare / set (28..=31)
    CmpRr { lhs: Reg, rhs: Reg },
    CmpRi32 { lhs: Reg, imm: i32 },
    TestRr { lhs: Reg, rhs: Reg },
    SetccR { cc: Cc, dst: Reg },
    // Control flow (32..=37)
    JmpRel32 { rel: i32 },
    CallRel32 { rel: i32 },
    Ret,
    JccRel32 { cc: Cc, rel: i32 },
    CallR { target: Reg },
    JmpR { target: Reg },
    // Memory (38..=45)
    LoadU8 { dst: Reg, base: Reg, disp: i32 },
    LoadU16 { dst: Reg, base: Reg, disp: i32 },
    LoadU32 { dst: Reg, base: Reg, disp: i32 },
    LoadU64 { dst: Reg, base: Reg, disp: i32 },
    Store8 { base: Reg, disp: i32, src: Reg },
    Store16 { base: Reg, disp: i32, src: Reg },
    Store32 { base: Reg, disp: i32, src: Reg },
    Store64 { base: Reg, disp: i32, src: Reg },
    // SIMD SSE2 (46..=54)
    MovdquLoad { dst: Xmm, base: Reg, disp: i32 },
    MovdquStore { base: Reg, disp: i32, src: Xmm },
    Paddd { dst: Xmm, src: Xmm },
    Psubd { dst: Xmm, src: Xmm },
    Pand { dst: Xmm, src: Xmm },
    Por { dst: Xmm, src: Xmm },
    Pxor { dst: Xmm, src: Xmm },
    Pmuludq { dst: Xmm, src: Xmm },
    Pshufd { dst: Xmm, src: Xmm, imm: u8 },
    // Fence / trap / sys (55..=57)
    Lfence,
    Ud2,
    Syscall,
}

impl X64Instr {
    /// Returns the exact dense `op_id` (`0..=57`) from `specs/targets/linux_x86_64/isa.hol`.
    pub const fn op_id(&self) -> u16 {
        match self {
            Self::MovRr { .. } => 0,
            Self::Mov32Rr { .. } => 1,
            Self::MovRi64 { .. } => 2,
            Self::CmovccRr { .. } => 3,
            Self::LeaRbDisp { .. } => 4,
            Self::LeaRip { .. } => 5,
            Self::PushR { .. } => 6,
            Self::PopR { .. } => 7,
            Self::AddRr { .. } => 8,
            Self::AddRi32 { .. } => 9,
            Self::SubRr { .. } => 10,
            Self::SubRi32 { .. } => 11,
            Self::ImulRr { .. } => 12,
            Self::MulRHi { .. } => 13,
            Self::Cqo => 14,
            Self::AndRr { .. } => 15,
            Self::AndRi32 { .. } => 16,
            Self::OrRr { .. } => 17,
            Self::XorRr { .. } => 18,
            Self::ShlRCl { .. } => 19,
            Self::ShlRi8 { .. } => 20,
            Self::ShrRCl { .. } => 21,
            Self::ShrRi8 { .. } => 22,
            Self::SarRCl { .. } => 23,
            Self::SarRi8 { .. } => 24,
            Self::RorRi8 { .. } => 25,
            Self::DivR { .. } => 26,
            Self::IdivR { .. } => 27,
            Self::CmpRr { .. } => 28,
            Self::CmpRi32 { .. } => 29,
            Self::TestRr { .. } => 30,
            Self::SetccR { .. } => 31,
            Self::JmpRel32 { .. } => 32,
            Self::CallRel32 { .. } => 33,
            Self::Ret => 34,
            Self::JccRel32 { .. } => 35,
            Self::CallR { .. } => 36,
            Self::JmpR { .. } => 37,
            Self::LoadU8 { .. } => 38,
            Self::LoadU16 { .. } => 39,
            Self::LoadU32 { .. } => 40,
            Self::LoadU64 { .. } => 41,
            Self::Store8 { .. } => 42,
            Self::Store16 { .. } => 43,
            Self::Store32 { .. } => 44,
            Self::Store64 { .. } => 45,
            Self::MovdquLoad { .. } => 46,
            Self::MovdquStore { .. } => 47,
            Self::Paddd { .. } => 48,
            Self::Psubd { .. } => 49,
            Self::Pand { .. } => 50,
            Self::Por { .. } => 51,
            Self::Pxor { .. } => 52,
            Self::Pmuludq { .. } => 53,
            Self::Pshufd { .. } => 54,
            Self::Lfence => 55,
            Self::Ud2 => 56,
            Self::Syscall => 57,
        }
    }
}

/// Decoded instruction with its byte offset and encoded length.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedInstr {
    pub offset: usize,
    pub len: usize,
    pub instr: X64Instr,
}

const fn rex(w: bool, r: u8, b: u8) -> u8 {
    0x40 | ((w as u8) << 3) | ((r >> 3) << 2) | (b >> 3)
}

const fn modrm(md: u8, reg: u8, rm: u8) -> u8 {
    (md << 6) | ((reg & 7) << 3) | (rm & 7)
}

fn emit_mem_disp32(out: &mut Vec<u8>, reg_field: u8, base: Reg, disp: i32) {
    let b = base.idx();
    out.push(modrm(0b10, reg_field, b));
    if (b & 7) == 4 {
        // RSP / R12 require SIB byte (scale=0, index=4=none, base=4)
        out.push(0x24);
    }
    out.extend_from_slice(&disp.to_le_bytes());
}

/// Encodes one `X64Instr` from the 58-op `isa.hol` subset into `out`.
pub fn encode_instr(instr: X64Instr, out: &mut Vec<u8>) {
    match instr {
        X64Instr::MovRr { dst, src } => {
            out.push(rex(true, src.idx(), dst.idx()));
            out.push(0x89);
            out.push(modrm(0b11, src.idx(), dst.idx()));
        }
        X64Instr::Mov32Rr { dst, src } => {
            let rx = rex(false, src.idx(), dst.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x89);
            out.push(modrm(0b11, src.idx(), dst.idx()));
        }
        X64Instr::MovRi64 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xB8 + (dst.idx() & 7));
            out.extend_from_slice(&imm.to_le_bytes());
        }
        X64Instr::CmovccRr { cc, dst, src } => {
            out.push(rex(true, dst.idx(), src.idx()));
            out.push(0x0F);
            out.push(0x40 | cc.code());
            out.push(modrm(0b11, dst.idx(), src.idx()));
        }
        X64Instr::LeaRbDisp { dst, base, disp } => {
            out.push(rex(true, dst.idx(), base.idx()));
            out.push(0x8D);
            emit_mem_disp32(out, dst.idx(), base, disp);
        }
        X64Instr::LeaRip { dst, disp } => {
            out.push(rex(true, dst.idx(), 0));
            out.push(0x8D);
            out.push(modrm(0b00, dst.idx(), 5));
            out.extend_from_slice(&disp.to_le_bytes());
        }
        X64Instr::PushR { src } => {
            if src.idx() >= 8 {
                out.push(0x41);
            }
            out.push(0x50 + (src.idx() & 7));
        }
        X64Instr::PopR { dst } => {
            if dst.idx() >= 8 {
                out.push(0x41);
            }
            out.push(0x58 + (dst.idx() & 7));
        }
        X64Instr::AddRr { dst, src } => {
            out.push(rex(true, src.idx(), dst.idx()));
            out.push(0x01);
            out.push(modrm(0b11, src.idx(), dst.idx()));
        }
        X64Instr::AddRi32 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0x81);
            out.push(modrm(0b11, 0, dst.idx()));
            out.extend_from_slice(&imm.to_le_bytes());
        }
        X64Instr::SubRr { dst, src } => {
            out.push(rex(true, src.idx(), dst.idx()));
            out.push(0x29);
            out.push(modrm(0b11, src.idx(), dst.idx()));
        }
        X64Instr::SubRi32 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0x81);
            out.push(modrm(0b11, 5, dst.idx()));
            out.extend_from_slice(&imm.to_le_bytes());
        }
        X64Instr::ImulRr { dst, src } => {
            out.push(rex(true, dst.idx(), src.idx()));
            out.push(0x0F);
            out.push(0xAF);
            out.push(modrm(0b11, dst.idx(), src.idx()));
        }
        X64Instr::MulRHi { src } => {
            out.push(rex(true, 0, src.idx()));
            out.push(0xF7);
            out.push(modrm(0b11, 4, src.idx()));
        }
        X64Instr::Cqo => {
            out.extend_from_slice(&[0x48, 0x99]);
        }
        X64Instr::AndRr { dst, src } => {
            out.push(rex(true, src.idx(), dst.idx()));
            out.push(0x21);
            out.push(modrm(0b11, src.idx(), dst.idx()));
        }
        X64Instr::AndRi32 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0x81);
            out.push(modrm(0b11, 4, dst.idx()));
            out.extend_from_slice(&imm.to_le_bytes());
        }
        X64Instr::OrRr { dst, src } => {
            out.push(rex(true, src.idx(), dst.idx()));
            out.push(0x09);
            out.push(modrm(0b11, src.idx(), dst.idx()));
        }
        X64Instr::XorRr { dst, src } => {
            out.push(rex(true, src.idx(), dst.idx()));
            out.push(0x31);
            out.push(modrm(0b11, src.idx(), dst.idx()));
        }
        X64Instr::ShlRCl { dst } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xD3);
            out.push(modrm(0b11, 4, dst.idx()));
        }
        X64Instr::ShlRi8 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xC1);
            out.push(modrm(0b11, 4, dst.idx()));
            out.push(imm);
        }
        X64Instr::ShrRCl { dst } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xD3);
            out.push(modrm(0b11, 5, dst.idx()));
        }
        X64Instr::ShrRi8 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xC1);
            out.push(modrm(0b11, 5, dst.idx()));
            out.push(imm);
        }
        X64Instr::SarRCl { dst } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xD3);
            out.push(modrm(0b11, 7, dst.idx()));
        }
        X64Instr::SarRi8 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xC1);
            out.push(modrm(0b11, 7, dst.idx()));
            out.push(imm);
        }
        X64Instr::RorRi8 { dst, imm } => {
            out.push(rex(true, 0, dst.idx()));
            out.push(0xC1);
            out.push(modrm(0b11, 1, dst.idx()));
            out.push(imm);
        }
        X64Instr::DivR { src } => {
            out.push(rex(true, 0, src.idx()));
            out.push(0xF7);
            out.push(modrm(0b11, 6, src.idx()));
        }
        X64Instr::IdivR { src } => {
            out.push(rex(true, 0, src.idx()));
            out.push(0xF7);
            out.push(modrm(0b11, 7, src.idx()));
        }
        X64Instr::CmpRr { lhs, rhs } => {
            out.push(rex(true, rhs.idx(), lhs.idx()));
            out.push(0x39);
            out.push(modrm(0b11, rhs.idx(), lhs.idx()));
        }
        X64Instr::CmpRi32 { lhs, imm } => {
            out.push(rex(true, 0, lhs.idx()));
            out.push(0x81);
            out.push(modrm(0b11, 7, lhs.idx()));
            out.extend_from_slice(&imm.to_le_bytes());
        }
        X64Instr::TestRr { lhs, rhs } => {
            out.push(rex(true, rhs.idx(), lhs.idx()));
            out.push(0x85);
            out.push(modrm(0b11, rhs.idx(), lhs.idx()));
        }
        X64Instr::SetccR { cc, dst } => {
            if dst.idx() >= 4 {
                out.push(rex(false, 0, dst.idx()));
            }
            out.push(0x0F);
            out.push(0x90 | cc.code());
            out.push(modrm(0b11, 0, dst.idx()));
        }
        X64Instr::JmpRel32 { rel } => {
            out.push(0xE9);
            out.extend_from_slice(&rel.to_le_bytes());
        }
        X64Instr::CallRel32 { rel } => {
            out.push(0xE8);
            out.extend_from_slice(&rel.to_le_bytes());
        }
        X64Instr::Ret => {
            out.push(0xC3);
        }
        X64Instr::JccRel32 { cc, rel } => {
            out.push(0x0F);
            out.push(0x80 | cc.code());
            out.extend_from_slice(&rel.to_le_bytes());
        }
        X64Instr::CallR { target } => {
            if target.idx() >= 8 {
                out.push(0x41);
            }
            out.push(0xFF);
            out.push(modrm(0b11, 2, target.idx()));
        }
        X64Instr::JmpR { target } => {
            if target.idx() >= 8 {
                out.push(0x41);
            }
            out.push(0xFF);
            out.push(modrm(0b11, 4, target.idx()));
        }
        X64Instr::LoadU8 { dst, base, disp } => {
            let rx = rex(false, dst.idx(), base.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x0F);
            out.push(0xB6);
            emit_mem_disp32(out, dst.idx(), base, disp);
        }
        X64Instr::LoadU16 { dst, base, disp } => {
            let rx = rex(false, dst.idx(), base.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x0F);
            out.push(0xB7);
            emit_mem_disp32(out, dst.idx(), base, disp);
        }
        X64Instr::LoadU32 { dst, base, disp } => {
            let rx = rex(false, dst.idx(), base.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x8B);
            emit_mem_disp32(out, dst.idx(), base, disp);
        }
        X64Instr::LoadU64 { dst, base, disp } => {
            out.push(rex(true, dst.idx(), base.idx()));
            out.push(0x8B);
            emit_mem_disp32(out, dst.idx(), base, disp);
        }
        X64Instr::Store8 { base, disp, src } => {
            let rx = rex(false, src.idx(), base.idx());
            if rx != 0x40 || src.idx() >= 4 {
                out.push(rx);
            }
            out.push(0x88);
            emit_mem_disp32(out, src.idx(), base, disp);
        }
        X64Instr::Store16 { base, disp, src } => {
            out.push(0x66);
            let rx = rex(false, src.idx(), base.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x89);
            emit_mem_disp32(out, src.idx(), base, disp);
        }
        X64Instr::Store32 { base, disp, src } => {
            let rx = rex(false, src.idx(), base.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x89);
            emit_mem_disp32(out, src.idx(), base, disp);
        }
        X64Instr::Store64 { base, disp, src } => {
            out.push(rex(true, src.idx(), base.idx()));
            out.push(0x89);
            emit_mem_disp32(out, src.idx(), base, disp);
        }
        X64Instr::MovdquLoad { dst, base, disp } => {
            out.push(0xF3);
            let rx = rex(false, dst.idx(), base.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x0F);
            out.push(0x6F);
            emit_mem_disp32(out, dst.idx(), base, disp);
        }
        X64Instr::MovdquStore { base, disp, src } => {
            out.push(0xF3);
            let rx = rex(false, src.idx(), base.idx());
            if rx != 0x40 {
                out.push(rx);
            }
            out.push(0x0F);
            out.push(0x7F);
            emit_mem_disp32(out, src.idx(), base, disp);
        }
        X64Instr::Paddd { dst, src } => emit_sse2_rr(out, 0xFE, dst, src),
        X64Instr::Psubd { dst, src } => emit_sse2_rr(out, 0xFA, dst, src),
        X64Instr::Pand { dst, src } => emit_sse2_rr(out, 0xDB, dst, src),
        X64Instr::Por { dst, src } => emit_sse2_rr(out, 0xEB, dst, src),
        X64Instr::Pxor { dst, src } => emit_sse2_rr(out, 0xEF, dst, src),
        X64Instr::Pmuludq { dst, src } => emit_sse2_rr(out, 0xF4, dst, src),
        X64Instr::Pshufd { dst, src, imm } => {
            emit_sse2_rr(out, 0x70, dst, src);
            out.push(imm);
        }
        X64Instr::Lfence => out.extend_from_slice(&[0x0F, 0xAE, 0xE8]),
        X64Instr::Ud2 => out.extend_from_slice(&[0x0F, 0x0B]),
        X64Instr::Syscall => out.extend_from_slice(&[0x0F, 0x05]),
    }
}

fn emit_sse2_rr(out: &mut Vec<u8>, op: u8, dst: Xmm, src: Xmm) {
    out.push(0x66);
    let rx = rex(false, dst.idx(), src.idx());
    if rx != 0x40 {
        out.push(rx);
    }
    out.push(0x0F);
    out.push(op);
    out.push(modrm(0b11, dst.idx(), src.idx()));
}

/// Encodes a slice of `X64Instr`s into bytes.
pub fn encode_all(instrs: &[X64Instr]) -> Vec<u8> {
    let mut out = Vec::with_capacity(instrs.len() * 6);
    for &ins in instrs {
        encode_instr(ins, &mut out);
    }
    out
}

/// Emits explicit `CMP + Jcc -> UD2` guard before unsigned `DIV_R(divisor)`:
/// traps via `UD2` iff `divisor == 0`.
pub fn emit_guarded_div_r(divisor: Reg, out: &mut Vec<u8>) {
    // cmp divisor, 0; jne +2; ud2; div divisor
    encode_instr(X64Instr::CmpRi32 { lhs: divisor, imm: 0 }, out);
    encode_instr(X64Instr::JccRel32 { cc: Cc::Ne, rel: 2 }, out);
    encode_instr(X64Instr::Ud2, out);
    encode_instr(X64Instr::DivR { src: divisor }, out);
}

/// Emits explicit `CMP + Jcc -> UD2` guards before signed `IDIV_R(divisor)`:
/// traps via `UD2` iff `divisor == 0` OR (`RAX == i64::MIN` AND `divisor == -1`).
/// Uses `scratch` (`!= Rax, Rdx, divisor`) to hold `i64::MIN` cleanly.
pub fn emit_guarded_idiv_r(divisor: Reg, scratch: Reg, out: &mut Vec<u8>) -> Result<(), TargetError> {
    if scratch == Reg::Rax || scratch == Reg::Rdx || scratch == divisor {
        return Err(TargetError::Encode(
            "emit_guarded_idiv_r scratch must differ from Rax, Rdx, and divisor".to_string(),
        ));
    }
    // 1. Guard divisor == 0 -> UD2
    encode_instr(X64Instr::CmpRi32 { lhs: divisor, imm: 0 }, out);
    encode_instr(X64Instr::JccRel32 { cc: Cc::Ne, rel: 2 }, out);
    encode_instr(X64Instr::Ud2, out);

    // 2. Guard divisor == -1 && RAX == INT64_MIN -> UD2
    //    cmp divisor, -1; jne +23; mov scratch, INT64_MIN (10B); cmp rax, scratch (3B); jne +2 (6B); ud2 (2B)
    // Compute exact jump distance dynamically to avoid fragile hardcoded offsets.
    let mut inner = Vec::new();
    encode_instr(
        X64Instr::MovRi64 {
            dst: scratch,
            imm: i64::MIN as u64,
        },
        &mut inner,
    );
    encode_instr(
        X64Instr::CmpRr {
            lhs: Reg::Rax,
            rhs: scratch,
        },
        &mut inner,
    );
    encode_instr(X64Instr::JccRel32 { cc: Cc::Ne, rel: 2 }, &mut inner);
    encode_instr(X64Instr::Ud2, &mut inner);

    encode_instr(
        X64Instr::CmpRi32 {
            lhs: divisor,
            imm: -1,
        },
        out,
    );
    encode_instr(
        X64Instr::JccRel32 {
            cc: Cc::Ne,
            rel: inner.len() as i32,
        },
        out,
    );
    out.extend_from_slice(&inner);
    encode_instr(X64Instr::Cqo, out);
    encode_instr(X64Instr::IdivR { src: divisor }, out);
    Ok(())
}

/// Emits Linux `dup3(oldfd=RDI, newfd=RSI, flags=RDX)` guarded with `oldfd != newfd`
/// (Lock 3 §3.5: raw `dup3` returns `-EINVAL` when `oldfd == newfd`).
pub fn emit_dup3_guarded(out: &mut Vec<u8>) {
    let mut body = Vec::new();
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::DUP3,
        },
        &mut body,
    );
    encode_instr(X64Instr::Syscall, &mut body);
    encode_instr(
        X64Instr::CmpRr {
            lhs: Reg::Rdi,
            rhs: Reg::Rsi,
        },
        out,
    );
    encode_instr(
        X64Instr::JccRel32 {
            cc: Cc::E,
            rel: body.len() as i32,
        },
        out,
    );
    out.extend_from_slice(&body);
}

fn read_u8(bytes: &[u8], pos: usize) -> Result<u8, TargetError> {
    bytes.get(pos).copied().ok_or_else(|| TargetError::Decode {
        offset: pos,
        message: "unexpected EOF".to_string(),
    })
}

fn read_i32(bytes: &[u8], pos: usize) -> Result<i32, TargetError> {
    let sl = bytes
        .get(pos..pos.saturating_add(4))
        .ok_or_else(|| TargetError::Decode {
            offset: pos,
            message: "unexpected EOF reading imm32/disp32".to_string(),
        })?;
    let arr: [u8; 4] = sl.try_into().map_err(|_| TargetError::Decode {
        offset: pos,
        message: "short i32 slice".to_string(),
    })?;
    Ok(i32::from_le_bytes(arr))
}

fn read_u64(bytes: &[u8], pos: usize) -> Result<u64, TargetError> {
    let sl = bytes
        .get(pos..pos.saturating_add(8))
        .ok_or_else(|| TargetError::Decode {
            offset: pos,
            message: "unexpected EOF reading imm64".to_string(),
        })?;
    let arr: [u8; 8] = sl.try_into().map_err(|_| TargetError::Decode {
        offset: pos,
        message: "short u64 slice".to_string(),
    })?;
    Ok(u64::from_le_bytes(arr))
}

fn reg_or_err(idx: u8, off: usize) -> Result<Reg, TargetError> {
    Reg::from_idx(idx).ok_or_else(|| TargetError::Decode {
        offset: off,
        message: format!("invalid GP register index {idx}"),
    })
}

fn xmm_or_err(idx: u8, off: usize) -> Result<Xmm, TargetError> {
    Xmm::from_idx(idx).ok_or_else(|| TargetError::Decode {
        offset: off,
        message: format!("invalid XMM register index {idx}"),
    })
}

fn decode_mem_disp32(
    bytes: &[u8],
    pos: usize,
    rex_r: u8,
    rex_b: u8,
) -> Result<(u8, Reg, i32, usize), TargetError> {
    let m = read_u8(bytes, pos)?;
    let md = m >> 6;
    let reg = ((m >> 3) & 7) | (rex_r << 3);
    let rm = m & 7;
    if md != 0b10 {
        return Err(TargetError::Decode {
            offset: pos,
            message: format!("expected mod=10 disp32 memory addressing, got mod={md:#b}"),
        });
    }
    let mut cur = pos + 1;
    if rm == 4 {
        let sib = read_u8(bytes, cur)?;
        if sib != 0x24 {
            return Err(TargetError::Decode {
                offset: cur,
                message: format!("unsupported SIB byte 0x{sib:02x} (only 0x24 RSP/R12 allowed)"),
            });
        }
        cur += 1;
    }
    let disp = read_i32(bytes, cur)?;
    let base = reg_or_err(rm | (rex_b << 3), pos)?;
    Ok((reg, base, disp, cur + 4))
}

/// Strictly decodes ONE instruction from `bytes[start..]` inside the 58-op `isa.hol` subset.
/// Rejects ANY out-of-subset prefix, opcode, ModRM mode, or `/digit` extension.
pub fn decode_one(bytes: &[u8], start: usize) -> Result<DecodedInstr, TargetError> {
    let mut pos = start;
    let b0 = read_u8(bytes, pos)?;

    // Case 1: 0x66 prefix (STORE_16 or SSE2 PADDD/PSUBD/PAND/POR/PXOR/PMULUDQ/PSHUFD)
    if b0 == 0x66 {
        pos += 1;
        let mut rex_r = 0u8;
        let mut rex_b = 0u8;
        let mut next = read_u8(bytes, pos)?;
        if (0x40..=0x4F).contains(&next) {
            if (next & 0x0A) != 0 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: format!("illegal REX.W/X 0x{next:02x} after 0x66"),
                });
            }
            rex_r = (next >> 2) & 1;
            rex_b = next & 1;
            pos += 1;
            next = read_u8(bytes, pos)?;
        }
        if next == 0x89 {
            pos += 1;
            let (src_idx, base, disp, end) = decode_mem_disp32(bytes, pos, rex_r, rex_b)?;
            let src = reg_or_err(src_idx, start)?;
            return Ok(DecodedInstr {
                offset: start,
                len: end - start,
                instr: X64Instr::Store16 { base, disp, src },
            });
        }
        if next == 0x0F {
            pos += 1;
            let op2 = read_u8(bytes, pos)?;
            pos += 1;
            let m = read_u8(bytes, pos)?;
            if (m >> 6) != 0b11 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: "SSE2 reg-reg op requires mod=11".to_string(),
                });
            }
            let dst = xmm_or_err(((m >> 3) & 7) | (rex_r << 3), pos)?;
            let src = xmm_or_err((m & 7) | (rex_b << 3), pos)?;
            pos += 1;
            let instr = match op2 {
                0xFE => X64Instr::Paddd { dst, src },
                0xFA => X64Instr::Psubd { dst, src },
                0xDB => X64Instr::Pand { dst, src },
                0xEB => X64Instr::Por { dst, src },
                0xEF => X64Instr::Pxor { dst, src },
                0xF4 => X64Instr::Pmuludq { dst, src },
                0x70 => {
                    let imm = read_u8(bytes, pos)?;
                    pos += 1;
                    X64Instr::Pshufd { dst, src, imm }
                }
                _ => {
                    return Err(TargetError::Decode {
                        offset: start,
                        message: format!("out-of-subset 66 0F opcode 0x{op2:02x}"),
                    });
                }
            };
            return Ok(DecodedInstr {
                offset: start,
                len: pos - start,
                instr,
            });
        }
        return Err(TargetError::Decode {
            offset: pos,
            message: format!("out-of-subset 0x66 opcode 0x{next:02x}"),
        });
    }

    // Case 2: 0xF3 prefix (MOVDQU_LOAD / MOVDQU_STORE)
    if b0 == 0xF3 {
        pos += 1;
        let mut rex_r = 0u8;
        let mut rex_b = 0u8;
        let mut next = read_u8(bytes, pos)?;
        if (0x40..=0x4F).contains(&next) {
            if (next & 0x0A) != 0 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: format!("illegal REX.W/X 0x{next:02x} after 0xF3"),
                });
            }
            rex_r = (next >> 2) & 1;
            rex_b = next & 1;
            pos += 1;
            next = read_u8(bytes, pos)?;
        }
        if next != 0x0F {
            return Err(TargetError::Decode {
                offset: pos,
                message: format!("out-of-subset 0xF3 opcode 0x{next:02x}"),
            });
        }
        pos += 1;
        let op2 = read_u8(bytes, pos)?;
        pos += 1;
        let (xmm_idx, base, disp, end) = decode_mem_disp32(bytes, pos, rex_r, rex_b)?;
        let xreg = xmm_or_err(xmm_idx, start)?;
        let instr = match op2 {
            0x6F => X64Instr::MovdquLoad {
                dst: xreg,
                base,
                disp,
            },
            0x7F => X64Instr::MovdquStore {
                base,
                disp,
                src: xreg,
            },
            _ => {
                return Err(TargetError::Decode {
                    offset: start,
                    message: format!("out-of-subset F3 0F opcode 0x{op2:02x}"),
                });
            }
        };
        return Ok(DecodedInstr {
            offset: start,
            len: end - start,
            instr,
        });
    }

    // Case 3: Optional REX prefix
    let mut has_rex = false;
    let mut rex_w = false;
    let mut rex_r = 0u8;
    let mut rex_b = 0u8;
    let mut op = b0;
    if (0x40..=0x4F).contains(&b0) {
        if (b0 & 0x02) != 0 {
            return Err(TargetError::Decode {
                offset: pos,
                message: format!("REX.X forbidden in 58-op subset (0x{b0:02x})"),
            });
        }
        has_rex = true;
        rex_w = (b0 & 0x08) != 0;
        rex_r = (b0 >> 2) & 1;
        rex_b = b0 & 1;
        pos += 1;
        op = read_u8(bytes, pos)?;
    }

    // Two-byte 0x0F escape opcodes
    if op == 0x0F {
        pos += 1;
        let op2 = read_u8(bytes, pos)?;
        pos += 1;
        match op2 {
            0x05 if !has_rex => {
                return Ok(DecodedInstr {
                    offset: start,
                    len: pos - start,
                    instr: X64Instr::Syscall,
                });
            }
            0x0B if !has_rex => {
                return Ok(DecodedInstr {
                    offset: start,
                    len: pos - start,
                    instr: X64Instr::Ud2,
                });
            }
            0xAE if !has_rex => {
                let m = read_u8(bytes, pos)?;
                if m != 0xE8 {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: format!("expected LFENCE 0F AE E8, got 0x{m:02x}"),
                    });
                }
                return Ok(DecodedInstr {
                    offset: start,
                    len: pos + 1 - start,
                    instr: X64Instr::Lfence,
                });
            }
            0x40..=0x4F if rex_w => {
                let cc = Cc::from_code(op2 & 0xF).ok_or_else(|| TargetError::Decode {
                    offset: pos,
                    message: "bad cc".to_string(),
                })?;
                let m = read_u8(bytes, pos)?;
                if (m >> 6) != 0b11 {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: "CMOVcc requires mod=11".to_string(),
                    });
                }
                let dst = reg_or_err(((m >> 3) & 7) | (rex_r << 3), pos)?;
                let src = reg_or_err((m & 7) | (rex_b << 3), pos)?;
                return Ok(DecodedInstr {
                    offset: start,
                    len: pos + 1 - start,
                    instr: X64Instr::CmovccRr { cc, dst, src },
                });
            }
            0xAF if rex_w => {
                let m = read_u8(bytes, pos)?;
                if (m >> 6) != 0b11 {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: "IMUL_RR requires mod=11".to_string(),
                    });
                }
                let dst = reg_or_err(((m >> 3) & 7) | (rex_r << 3), pos)?;
                let src = reg_or_err((m & 7) | (rex_b << 3), pos)?;
                return Ok(DecodedInstr {
                    offset: start,
                    len: pos + 1 - start,
                    instr: X64Instr::ImulRr { dst, src },
                });
            }
            0x80..=0x8F if !has_rex => {
                let cc = Cc::from_code(op2 & 0xF).ok_or_else(|| TargetError::Decode {
                    offset: pos,
                    message: "bad cc".to_string(),
                })?;
                let rel = read_i32(bytes, pos)?;
                return Ok(DecodedInstr {
                    offset: start,
                    len: pos + 4 - start,
                    instr: X64Instr::JccRel32 { cc, rel },
                });
            }
            0x90..=0x9F if !rex_w && rex_r == 0 => {
                let cc = Cc::from_code(op2 & 0xF).ok_or_else(|| TargetError::Decode {
                    offset: pos,
                    message: "bad cc".to_string(),
                })?;
                let m = read_u8(bytes, pos)?;
                if (m >> 6) != 0b11 || ((m >> 3) & 7) != 0 {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: "SETcc requires mod=11 /0".to_string(),
                    });
                }
                let dst = reg_or_err((m & 7) | (rex_b << 3), pos)?;
                return Ok(DecodedInstr {
                    offset: start,
                    len: pos + 1 - start,
                    instr: X64Instr::SetccR { cc, dst },
                });
            }
            0xB6 | 0xB7 if !rex_w => {
                let (dst_idx, base, disp, end) = decode_mem_disp32(bytes, pos, rex_r, rex_b)?;
                let dst = reg_or_err(dst_idx, start)?;
                let instr = if op2 == 0xB6 {
                    X64Instr::LoadU8 { dst, base, disp }
                } else {
                    X64Instr::LoadU16 { dst, base, disp }
                };
                return Ok(DecodedInstr {
                    offset: start,
                    len: end - start,
                    instr,
                });
            }
            _ => {
                return Err(TargetError::Decode {
                    offset: start,
                    message: format!("out-of-subset 0F opcode 0x{op2:02x} (rex_w={rex_w})"),
                });
            }
        }
    }

    // One-byte opcodes
    pos += 1;
    match op {
        0x50..=0x57 if !rex_w && rex_r == 0 => {
            let src = reg_or_err((op - 0x50) | (rex_b << 3), start)?;
            Ok(DecodedInstr {
                offset: start,
                len: pos - start,
                instr: X64Instr::PushR { src },
            })
        }
        0x58..=0x5F if !rex_w && rex_r == 0 => {
            let dst = reg_or_err((op - 0x58) | (rex_b << 3), start)?;
            Ok(DecodedInstr {
                offset: start,
                len: pos - start,
                instr: X64Instr::PopR { dst },
            })
        }
        0xB8..=0xBF if rex_w && rex_r == 0 => {
            let dst = reg_or_err((op - 0xB8) | (rex_b << 3), start)?;
            let imm = read_u64(bytes, pos)?;
            Ok(DecodedInstr {
                offset: start,
                len: pos + 8 - start,
                instr: X64Instr::MovRi64 { dst, imm },
            })
        }
        0x99 if rex_w && rex_r == 0 && rex_b == 0 => Ok(DecodedInstr {
            offset: start,
            len: pos - start,
            instr: X64Instr::Cqo,
        }),
        0xC3 if !has_rex => Ok(DecodedInstr {
            offset: start,
            len: pos - start,
            instr: X64Instr::Ret,
        }),
        0xE8 if !has_rex => {
            let rel = read_i32(bytes, pos)?;
            Ok(DecodedInstr {
                offset: start,
                len: pos + 4 - start,
                instr: X64Instr::CallRel32 { rel },
            })
        }
        0xE9 if !has_rex => {
            let rel = read_i32(bytes, pos)?;
            Ok(DecodedInstr {
                offset: start,
                len: pos + 4 - start,
                instr: X64Instr::JmpRel32 { rel },
            })
        }
        0x8D if rex_w => {
            let m = read_u8(bytes, pos)?;
            let md = m >> 6;
            let dst = reg_or_err(((m >> 3) & 7) | (rex_r << 3), pos)?;
            if md == 0b00 && (m & 7) == 5 && rex_b == 0 {
                let disp = read_i32(bytes, pos + 1)?;
                Ok(DecodedInstr {
                    offset: start,
                    len: pos + 5 - start,
                    instr: X64Instr::LeaRip { dst, disp },
                })
            } else {
                let (dst_idx, base, disp, end) = decode_mem_disp32(bytes, pos, rex_r, rex_b)?;
                let dst = reg_or_err(dst_idx, start)?;
                Ok(DecodedInstr {
                    offset: start,
                    len: end - start,
                    instr: X64Instr::LeaRbDisp { dst, base, disp },
                })
            }
        }
        0x88 if !rex_w => {
            let (src_idx, base, disp, end) = decode_mem_disp32(bytes, pos, rex_r, rex_b)?;
            let src = reg_or_err(src_idx, start)?;
            Ok(DecodedInstr {
                offset: start,
                len: end - start,
                instr: X64Instr::Store8 { base, disp, src },
            })
        }
        0x8B => {
            let (dst_idx, base, disp, end) = decode_mem_disp32(bytes, pos, rex_r, rex_b)?;
            let dst = reg_or_err(dst_idx, start)?;
            let instr = if rex_w {
                X64Instr::LoadU64 { dst, base, disp }
            } else {
                X64Instr::LoadU32 { dst, base, disp }
            };
            Ok(DecodedInstr {
                offset: start,
                len: end - start,
                instr,
            })
        }
        0x89 => {
            let m = read_u8(bytes, pos)?;
            if (m >> 6) == 0b11 {
                let src = reg_or_err(((m >> 3) & 7) | (rex_r << 3), pos)?;
                let dst = reg_or_err((m & 7) | (rex_b << 3), pos)?;
                let instr = if rex_w {
                    X64Instr::MovRr { dst, src }
                } else {
                    X64Instr::Mov32Rr { dst, src }
                };
                Ok(DecodedInstr {
                    offset: start,
                    len: pos + 1 - start,
                    instr,
                })
            } else {
                let (src_idx, base, disp, end) = decode_mem_disp32(bytes, pos, rex_r, rex_b)?;
                let src = reg_or_err(src_idx, start)?;
                let instr = if rex_w {
                    X64Instr::Store64 { base, disp, src }
                } else {
                    X64Instr::Store32 { base, disp, src }
                };
                Ok(DecodedInstr {
                    offset: start,
                    len: end - start,
                    instr,
                })
            }
        }
        0x01 | 0x29 | 0x21 | 0x09 | 0x31 | 0x39 | 0x85 if rex_w => {
            let m = read_u8(bytes, pos)?;
            if (m >> 6) != 0b11 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: format!("ALU/CMP opcode 0x{op:02x} requires mod=11"),
                });
            }
            let src = reg_or_err(((m >> 3) & 7) | (rex_r << 3), pos)?;
            let dst = reg_or_err((m & 7) | (rex_b << 3), pos)?;
            let instr = match op {
                0x01 => X64Instr::AddRr { dst, src },
                0x29 => X64Instr::SubRr { dst, src },
                0x21 => X64Instr::AndRr { dst, src },
                0x09 => X64Instr::OrRr { dst, src },
                0x31 => X64Instr::XorRr { dst, src },
                0x39 => X64Instr::CmpRr { lhs: dst, rhs: src },
                _ => X64Instr::TestRr { lhs: dst, rhs: src },
            };
            Ok(DecodedInstr {
                offset: start,
                len: pos + 1 - start,
                instr,
            })
        }
        0x81 if rex_w && rex_r == 0 => {
            let m = read_u8(bytes, pos)?;
            if (m >> 6) != 0b11 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: "0x81 requires mod=11".to_string(),
                });
            }
            let ext = (m >> 3) & 7;
            let dst = reg_or_err((m & 7) | (rex_b << 3), pos)?;
            let imm = read_i32(bytes, pos + 1)?;
            let instr = match ext {
                0 => X64Instr::AddRi32 { dst, imm },
                4 => X64Instr::AndRi32 { dst, imm },
                5 => X64Instr::SubRi32 { dst, imm },
                7 => X64Instr::CmpRi32 { lhs: dst, imm },
                _ => {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: format!("out-of-subset 0x81 /{ext}"),
                    });
                }
            };
            Ok(DecodedInstr {
                offset: start,
                len: pos + 5 - start,
                instr,
            })
        }
        0xF7 if rex_w && rex_r == 0 => {
            let m = read_u8(bytes, pos)?;
            if (m >> 6) != 0b11 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: "0xF7 requires mod=11".to_string(),
                });
            }
            let ext = (m >> 3) & 7;
            let src = reg_or_err((m & 7) | (rex_b << 3), pos)?;
            let instr = match ext {
                4 => X64Instr::MulRHi { src },
                6 => X64Instr::DivR { src },
                7 => X64Instr::IdivR { src },
                _ => {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: format!("out-of-subset 0xF7 /{ext}"),
                    });
                }
            };
            Ok(DecodedInstr {
                offset: start,
                len: pos + 1 - start,
                instr,
            })
        }
        0xD3 if rex_w && rex_r == 0 => {
            let m = read_u8(bytes, pos)?;
            if (m >> 6) != 0b11 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: "0xD3 requires mod=11".to_string(),
                });
            }
            let ext = (m >> 3) & 7;
            let dst = reg_or_err((m & 7) | (rex_b << 3), pos)?;
            let instr = match ext {
                4 => X64Instr::ShlRCl { dst },
                5 => X64Instr::ShrRCl { dst },
                7 => X64Instr::SarRCl { dst },
                _ => {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: format!("out-of-subset 0xD3 /{ext}"),
                    });
                }
            };
            Ok(DecodedInstr {
                offset: start,
                len: pos + 1 - start,
                instr,
            })
        }
        0xC1 if rex_w && rex_r == 0 => {
            let m = read_u8(bytes, pos)?;
            if (m >> 6) != 0b11 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: "0xC1 requires mod=11".to_string(),
                });
            }
            let ext = (m >> 3) & 7;
            let dst = reg_or_err((m & 7) | (rex_b << 3), pos)?;
            let imm = read_u8(bytes, pos + 1)?;
            let instr = match ext {
                1 => X64Instr::RorRi8 { dst, imm },
                4 => X64Instr::ShlRi8 { dst, imm },
                5 => X64Instr::ShrRi8 { dst, imm },
                7 => X64Instr::SarRi8 { dst, imm },
                _ => {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: format!("out-of-subset 0xC1 /{ext}"),
                    });
                }
            };
            Ok(DecodedInstr {
                offset: start,
                len: pos + 2 - start,
                instr,
            })
        }
        0xFF if !rex_w && rex_r == 0 => {
            let m = read_u8(bytes, pos)?;
            if (m >> 6) != 0b11 {
                return Err(TargetError::Decode {
                    offset: pos,
                    message: "0xFF indirect CF requires mod=11".to_string(),
                });
            }
            let ext = (m >> 3) & 7;
            let target = reg_or_err((m & 7) | (rex_b << 3), pos)?;
            let instr = match ext {
                2 => X64Instr::CallR { target },
                4 => X64Instr::JmpR { target },
                _ => {
                    return Err(TargetError::Decode {
                        offset: pos,
                        message: format!("out-of-subset 0xFF /{ext}"),
                    });
                }
            };
            Ok(DecodedInstr {
                offset: start,
                len: pos + 1 - start,
                instr,
            })
        }
        _ => Err(TargetError::Decode {
            offset: start,
            message: format!("out-of-subset opcode 0x{op:02x} (has_rex={has_rex}, rex_w={rex_w})"),
        }),
    }
}

/// Strictly decodes an entire `.text` byte stream inside the 58-op `isa.hol` subset (`O(n)`).
pub fn decode_all(bytes: &[u8]) -> Result<Vec<DecodedInstr>, TargetError> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < bytes.len() {
        let dec = decode_one(bytes, pos)?;
        if dec.len == 0 {
            return Err(TargetError::Decode {
                offset: pos,
                message: "zero-length decoded instruction".to_string(),
            });
        }
        pos = pos.saturating_add(dec.len);
        out.push(dec);
    }
    Ok(out)
}
