//! Deterministic ARMv8.0-A instruction encoder & decoder strictly inside
//! `specs/targets/linux_arm64/isa.hol` (`0x3036_xxxx`), enforcing Apple Silicon
//! `darwin_arm64` invariants:
//! - Globally bans register `X18` (platform-reserved register)
//! - Never emits raw `SVC #0` (`0xD4000001`)
//! - Supports Apple AAPCS64 stack-passed variadic arguments (`_open`, `_fcntl`).

/// ARM64 `SVC #0` instruction word — strictly banned on `darwin_arm64`.
pub const ARM64_SVC_0: u32 = 0xD400_0001;

/// Platform-reserved register on Apple Silicon (`X18`).
pub const ARM64_REG_X18: u8 = 18;

/// Validated ARM64 general-purpose register (`0..=31`, NEVER `18`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Arm64Reg(u8);

impl Arm64Reg {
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
    pub const X16: Self = Self(16);
    pub const X19: Self = Self(19);
    pub const X20: Self = Self(20);
    pub const X21: Self = Self(21);
    pub const X22: Self = Self(22);
    pub const FP: Self = Self(29);
    pub const LR: Self = Self(30);
    pub const SP_OR_XZR: Self = Self(31);

    pub fn new(n: u8) -> Result<Self, String> {
        if n > 31 {
            return Err(format!("ARM64 register out of range: {n}"));
        }
        if n == ARM64_REG_X18 {
            return Err("ARM64 register X18 is platform-reserved and banned on darwin_arm64".to_string());
        }
        Ok(Self(n))
    }

    pub const fn code(self) -> u32 {
        self.0 as u32
    }

    pub const fn num(self) -> u8 {
        self.0
    }
}

/// ARM64 condition codes for `B_COND` / `CSEL` / `CSINC`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum Arm64Cond {
    Eq = 0x0,
    Ne = 0x1,
    Cs = 0x2,
    Cc = 0x3,
    Mi = 0x4,
    Pl = 0x5,
    Lt = 0xB,
    Ge = 0xA,
    Gt = 0xC,
    Le = 0xD,
}

/// `MOVZ Xd, #imm16, LSL #(hw*16)` (`0xD280_0000`).
pub fn enc_movz_64(rd: Arm64Reg, imm16: u16, hw: u8) -> Result<u32, String> {
    if hw > 3 {
        return Err(format!("MOVZ hw out of range: {hw}"));
    }
    Ok(0xD280_0000 | (u32::from(hw) << 21) | (u32::from(imm16) << 5) | rd.code())
}

/// `MOVK Xd, #imm16, LSL #(hw*16)` (`0xF280_0000`).
pub fn enc_movk_64(rd: Arm64Reg, imm16: u16, hw: u8) -> Result<u32, String> {
    if hw > 3 {
        return Err(format!("MOVK hw out of range: {hw}"));
    }
    Ok(0xF280_0000 | (u32::from(hw) << 21) | (u32::from(imm16) << 5) | rd.code())
}

/// `ORR Xd, Xn, Xm` (`0xAA00_0000`; `MOV Xd, Xm` when `Xn = XZR`).
pub fn enc_orr_reg_64(rd: Arm64Reg, rn: Arm64Reg, rm: Arm64Reg) -> u32 {
    0xAA00_0000 | (rm.code() << 16) | (rn.code() << 5) | rd.code()
}

/// `MOV Xd, Xm` encoded as `ORR Xd, XZR, Xm`.
pub fn enc_mov_reg_64(rd: Arm64Reg, rm: Arm64Reg) -> u32 {
    enc_orr_reg_64(rd, Arm64Reg::SP_OR_XZR, rm)
}

/// `ADRP Xd, #page_delta` (`0x9000_0000`, 21-bit signed page offset in 4 KiB pages).
pub fn enc_adrp(rd: Arm64Reg, page_delta: i32) -> Result<u32, String> {
    if !(-(1 << 20)..(1 << 20)).contains(&page_delta) {
        return Err(format!("ADRP page_delta out of 21-bit range: {page_delta}"));
    }
    let imm = (page_delta as u32) & 0x001F_FFFF;
    let immlo = imm & 0x3;
    let immhi = (imm >> 2) & 0x7_FFFF;
    Ok(0x9000_0000 | (immlo << 29) | (immhi << 5) | rd.code())
}

/// `ADD Xd, Xn, #imm12` (`0x9100_0000`).
pub fn enc_add_imm_64(rd: Arm64Reg, rn: Arm64Reg, imm12: u16) -> Result<u32, String> {
    if imm12 >= 4096 {
        return Err(format!("ADD imm12 out of range: {imm12}"));
    }
    Ok(0x9100_0000 | (u32::from(imm12) << 10) | (rn.code() << 5) | rd.code())
}

/// `SUB Xd, Xn, #imm12` (`0xD100_0000`).
pub fn enc_sub_imm_64(rd: Arm64Reg, rn: Arm64Reg, imm12: u16) -> Result<u32, String> {
    if imm12 >= 4096 {
        return Err(format!("SUB imm12 out of range: {imm12}"));
    }
    Ok(0xD100_0000 | (u32::from(imm12) << 10) | (rn.code() << 5) | rd.code())
}

/// `ADD Xd, Xn, Xm` (`0x8B00_0000`).
pub fn enc_add_reg_64(rd: Arm64Reg, rn: Arm64Reg, rm: Arm64Reg) -> u32 {
    0x8B00_0000 | (rm.code() << 16) | (rn.code() << 5) | rd.code()
}

/// `SUBS Xd, Xn, #imm12` (`0xF100_0000`; `CMP Xn, #imm12` when `Xd = XZR`).
pub fn enc_subs_imm_64(rd: Arm64Reg, rn: Arm64Reg, imm12: u16) -> Result<u32, String> {
    if imm12 >= 4096 {
        return Err(format!("SUBS imm12 out of range: {imm12}"));
    }
    Ok(0xF100_0000 | (u32::from(imm12) << 10) | (rn.code() << 5) | rd.code())
}

/// `SUBS Xd, Xn, Xm` (`0xEB00_0000`; `CMP Xn, Xm` when `Xd = XZR`).
pub fn enc_subs_reg_64(rd: Arm64Reg, rn: Arm64Reg, rm: Arm64Reg) -> u32 {
    0xEB00_0000 | (rm.code() << 16) | (rn.code() << 5) | rd.code()
}

/// `AND Xd, Xn, Xm` (`0x8A00_0000`).
pub fn enc_and_reg_64(rd: Arm64Reg, rn: Arm64Reg, rm: Arm64Reg) -> u32 {
    0x8A00_0000 | (rm.code() << 16) | (rn.code() << 5) | rd.code()
}

/// `EOR Xd, Xn, Xm` (`0xCA00_0000`).
pub fn enc_eor_reg_64(rd: Arm64Reg, rn: Arm64Reg, rm: Arm64Reg) -> u32 {
    0xCA00_0000 | (rm.code() << 16) | (rn.code() << 5) | rd.code()
}

/// `CSEL Xd, Xn, Xm, cond` (`0x9A80_0000`).
pub fn enc_csel_64(rd: Arm64Reg, rn: Arm64Reg, rm: Arm64Reg, cond: Arm64Cond) -> u32 {
    0x9A80_0000 | (rm.code() << 16) | ((cond as u32) << 12) | (rn.code() << 5) | rd.code()
}

/// `B #imm26` (`0x1400_0000`, `word_delta` is signed offset in 4-byte instructions).
pub fn enc_b(word_delta: i32) -> Result<u32, String> {
    if !(-(1 << 25)..(1 << 25)).contains(&word_delta) {
        return Err(format!("B word_delta out of range: {word_delta}"));
    }
    Ok(0x1400_0000 | ((word_delta as u32) & 0x03FF_FFFF))
}

/// `BL #imm26` (`0x9400_0000`, `word_delta` is signed offset in 4-byte instructions).
pub fn enc_bl(word_delta: i32) -> Result<u32, String> {
    if !(-(1 << 25)..(1 << 25)).contains(&word_delta) {
        return Err(format!("BL word_delta out of range: {word_delta}"));
    }
    Ok(0x9400_0000 | ((word_delta as u32) & 0x03FF_FFFF))
}

/// `B.<cond> #imm19` (`0x5400_0000`, `word_delta` is signed offset in 4-byte instructions).
pub fn enc_b_cond(cond: Arm64Cond, word_delta: i32) -> Result<u32, String> {
    if !(-(1 << 18)..(1 << 18)).contains(&word_delta) {
        return Err(format!("B.cond word_delta out of range: {word_delta}"));
    }
    Ok(0x5400_0000 | (((word_delta as u32) & 0x7_FFFF) << 5) | (cond as u32))
}

/// `CBZ Xt, #imm19` (`0xB400_0000`).
pub fn enc_cbz_64(rt: Arm64Reg, word_delta: i32) -> Result<u32, String> {
    if !(-(1 << 18)..(1 << 18)).contains(&word_delta) {
        return Err(format!("CBZ word_delta out of range: {word_delta}"));
    }
    Ok(0xB400_0000 | (((word_delta as u32) & 0x7_FFFF) << 5) | rt.code())
}

/// `BR Xn` (`0xD61F_0000`).
pub fn enc_br(rn: Arm64Reg) -> u32 {
    0xD61F_0000 | (rn.code() << 5)
}

/// `BLR Xn` (`0xD63F_0000`).
pub fn enc_blr(rn: Arm64Reg) -> u32 {
    0xD63F_0000 | (rn.code() << 5)
}

/// `RET` (`0xD65F_03C0`, fixed `X30`).
pub const fn enc_ret() -> u32 {
    0xD65F_03C0
}

/// `LDR Xt, [Xn, #byte_off]` (`0xF940_0000`, `byte_off` must be 8-byte aligned, `< 32768`).
pub fn enc_ldr_x_uimm(rt: Arm64Reg, rn: Arm64Reg, byte_off: u16) -> Result<u32, String> {
    if byte_off % 8 != 0 || byte_off >= 32768 {
        return Err(format!("LDR X byte_off invalid: {byte_off}"));
    }
    let imm12 = u32::from(byte_off / 8);
    Ok(0xF940_0000 | (imm12 << 10) | (rn.code() << 5) | rt.code())
}

/// `STR Xt, [Xn, #byte_off]` (`0xF900_0000`, `byte_off` must be 8-byte aligned, `< 32768`).
pub fn enc_str_x_uimm(rt: Arm64Reg, rn: Arm64Reg, byte_off: u16) -> Result<u32, String> {
    if byte_off % 8 != 0 || byte_off >= 32768 {
        return Err(format!("STR X byte_off invalid: {byte_off}"));
    }
    let imm12 = u32::from(byte_off / 8);
    Ok(0xF900_0000 | (imm12 << 10) | (rn.code() << 5) | rt.code())
}

/// `STP Xt1, Xt2, [Xn, #imm7*8]!` (`0xA980_0000`, pre-indexed 16B stack frame push).
pub fn enc_stp_x_pre(rt1: Arm64Reg, rt2: Arm64Reg, rn: Arm64Reg, byte_off: i16) -> Result<u32, String> {
    if byte_off % 8 != 0 {
        return Err(format!("STP byte_off not 8B aligned: {byte_off}"));
    }
    let scaled = byte_off / 8;
    if !(-64..=63).contains(&scaled) {
        return Err(format!("STP imm7 out of range: {scaled}"));
    }
    Ok(0xA980_0000 | (((scaled as u32) & 0x7F) << 15) | (rt2.code() << 10) | (rn.code() << 5) | rt1.code())
}

/// `LDP Xt1, Xt2, [Xn], #imm7*8` (`0xA8C0_0000`, post-indexed 16B stack frame pop).
pub fn enc_ldp_x_post(rt1: Arm64Reg, rt2: Arm64Reg, rn: Arm64Reg, byte_off: i16) -> Result<u32, String> {
    if byte_off % 8 != 0 {
        return Err(format!("LDP byte_off not 8B aligned: {byte_off}"));
    }
    let scaled = byte_off / 8;
    if !(-64..=63).contains(&scaled) {
        return Err(format!("LDP imm7 out of range: {scaled}"));
    }
    Ok(0xA8C0_0000 | (((scaled as u32) & 0x7F) << 15) | (rt2.code() << 10) | (rn.code() << 5) | rt1.code())
}

/// Emits 1..4 `MOVZ`/`MOVK` instructions materializing a 64-bit unsigned constant into `rd`.
pub fn emit_mov_imm64(out: &mut Vec<u32>, rd: Arm64Reg, val: u64) -> Result<(), String> {
    let lo = (val & 0xFFFF) as u16;
    out.push(enc_movz_64(rd, lo, 0)?);
    for hw in 1..4u8 {
        let chunk = ((val >> (16 * u32::from(hw))) & 0xFFFF) as u16;
        if chunk != 0 {
            out.push(enc_movk_64(rd, chunk, hw)?);
        }
    }
    Ok(())
}

/// Extracts all general-purpose register indices (`0..=31`) referenced by a
/// 32-bit ARM64 instruction word belonging to `specs/targets/linux_arm64/isa.hol`.
/// Used by the Tier-D validator to prove zero reads or writes of `X18`.
pub fn referenced_gp_regs(op_id: u16, word: u32) -> Vec<u8> {
    let rd = (word & 0x1F) as u8;
    let rn = ((word >> 5) & 0x1F) as u8;
    let ra = ((word >> 10) & 0x1F) as u8;
    let rm = ((word >> 16) & 0x1F) as u8;
    match op_id {
        // MOVZ, MOVK, ADR, ADRP: rd only
        0 | 1 | 3 | 4 => vec![rd],
        // ORR, CSEL, CSINC, ADD_REG, SUB_REG, SUBS_REG, MUL, UMULH, AND, ANDS, EOR,
        // LSLV, LSRV, ASRV, RORV, UDIV, SDIV: rd, rn, rm
        2 | 5 | 6 | 7 | 9 | 11 | 13 | 14 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 25 | 26 => {
            vec![rd, rn, rm]
        }
        // MSUB: rd, rn, rm, ra
        15 => vec![rd, rn, rm, ra],
        // ADD_IMM, SUB_IMM, SUBS_IMM, UBFM, SBFM: rd, rn
        8 | 10 | 12 | 23 | 24 => vec![rd, rn],
        // B, BL, RET, B_COND, DSB_ISH, CSDB, BRK, SVC_0: no GP reg operand (RET uses fixed X30)
        27 | 28 | 29 | 30 | 54 | 55 | 56 | 57 => Vec::new(),
        // CBZ: rt (rd field)
        31 => vec![rd],
        // BLR, BR: rn
        32 | 33 => vec![rn],
        // LDR*/STR* scalar: rt (rd), rn
        34..=41 => vec![rd, rn],
        // STP/LDP: rt1 (rd), rt2 (ra), rn
        42 | 43 => vec![rd, ra, rn],
        // LDR_Q, STR_Q: rn is GP base address
        44 | 45 => vec![rn],
        // DUP_4S_GP: rn is GP source; UMOV_W_LANE: rd is GP dest
        52 => vec![rn],
        53 => vec![rd],
        // Pure NEON vector ops (46..=51): no GP regs
        _ => Vec::new(),
    }
}

/// Checks if a 32-bit ARM64 instruction reads or writes platform-reserved `X18`.
pub fn word_touches_x18(op_id: u16, word: u32) -> bool {
    referenced_gp_regs(op_id, word)
        .into_iter()
        .any(|r| r == ARM64_REG_X18)
}

/// Decodes a `BL #imm26` instruction's signed instruction-word offset, if `word` is `BL`.
pub fn decode_bl_word_delta(word: u32) -> Option<i32> {
    if (word & 0xFC00_0000) == 0x9400_0000 {
        let raw = (word & 0x03FF_FFFF) as i32;
        let sext = (raw << 6) >> 6;
        Some(sext)
    } else {
        None
    }
}
