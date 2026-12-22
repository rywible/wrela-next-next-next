//! Deterministic baseline `x86_64-v1` instruction encoder strictly inside
//! `specs/targets/linux_x86_64/isa.hol` (`0x3035_xxxx`) for `windows_x86_64`:
//! - **NEVER emits raw `SYSCALL` (`0x0F 0x05`)**
//! - **100% RIP-relative code & data** (zero absolute 64-bit addresses)
//! - Win64 calling convention (`RCX, RDX, R8, R9` + >= 32-byte shadow space +
//!   16-byte `RSP` alignment prior to `CALL` + callee-saved `RDI`/`RSI`)
//! - NUL-terminated UTF-16LE wide-string encoder for all `*W` Win32 APIs.

/// Banned raw `SYSCALL` 2-byte encoding on `windows_x86_64`.
pub const X64_SYSCALL_BYTES: [u8; 2] = [0x0F, 0x05];

/// x86_64 general-purpose register codes (`0..=15`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum X64Reg {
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

impl X64Reg {
    pub const fn code(self) -> u8 {
        self as u8
    }

    pub const fn lo3(self) -> u8 {
        (self as u8) & 0x7
    }

    pub const fn hi1(self) -> u8 {
        ((self as u8) >> 3) & 0x1
    }
}

/// Condition codes for `Jcc_REL32` (`0F 8x cd`) and `CMOVcc_RR` (`48 0F 4x /r`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum X64Cond {
    E = 0x4,  // equal / zero
    Ne = 0x5, // not equal / non-zero
}

fn rex(w: bool, r: u8, x: u8, b: u8) -> u8 {
    0x40 | (if w { 0x08 } else { 0 }) | ((r & 1) << 2) | ((x & 1) << 1) | (b & 1)
}

/// `PUSH reg` (`[41] 50+rd`, `PUSH_R` row `op_id=6`).
pub fn emit_push(out: &mut Vec<u8>, reg: X64Reg) {
    if reg.hi1() != 0 {
        out.push(rex(false, 0, 0, 1));
    }
    out.push(0x50 + reg.lo3());
}

/// `POP reg` (`[41] 58+rd`, `POP_R` row `op_id=7`).
pub fn emit_pop(out: &mut Vec<u8>, reg: X64Reg) {
    if reg.hi1() != 0 {
        out.push(rex(false, 0, 0, 1));
    }
    out.push(0x58 + reg.lo3());
}

/// `MOV dst, src` (`48 89 /r` with REX.R/B, `MOV_RR` row `op_id=0`).
pub fn emit_mov_rr(out: &mut Vec<u8>, dst: X64Reg, src: X64Reg) {
    out.push(rex(true, src.hi1(), 0, dst.hi1()));
    out.push(0x89);
    out.push(0xC0 | (src.lo3() << 3) | dst.lo3());
}

/// `MOV dst, imm64` (`48 B8+rd iq`, `MOV_RI64` row `op_id=2`; strictly for scalar constants, NEVER addresses!).
pub fn emit_mov_ri64(out: &mut Vec<u8>, dst: X64Reg, imm: u64) {
    out.push(rex(true, 0, 0, dst.hi1()));
    out.push(0xB8 + dst.lo3());
    out.extend_from_slice(&imm.to_le_bytes());
}

/// `XOR dst, dst` (`48 31 /r`, `XOR_RR` row `op_id=18`).
pub fn emit_xor_rr(out: &mut Vec<u8>, dst: X64Reg, src: X64Reg) {
    out.push(rex(true, src.hi1(), 0, dst.hi1()));
    out.push(0x31);
    out.push(0xC0 | (src.lo3() << 3) | dst.lo3());
}

/// `OR dst, src` (`48 09 /r`, `OR_RR` row `op_id=17`).
pub fn emit_or_rr(out: &mut Vec<u8>, dst: X64Reg, src: X64Reg) {
    out.push(rex(true, src.hi1(), 0, dst.hi1()));
    out.push(0x09);
    out.push(0xC0 | (src.lo3() << 3) | dst.lo3());
}

/// `AND dst, src` (`48 21 /r`, `AND_RR` row `op_id=15`).
pub fn emit_and_rr(out: &mut Vec<u8>, dst: X64Reg, src: X64Reg) {
    out.push(rex(true, src.hi1(), 0, dst.hi1()));
    out.push(0x21);
    out.push(0xC0 | (src.lo3() << 3) | dst.lo3());
}

/// `ADD dst, imm32` (`48 81 /0 id`, `ADD_RI32` row `op_id=9`).
pub fn emit_add_ri32(out: &mut Vec<u8>, dst: X64Reg, imm: i32) {
    out.push(rex(true, 0, 0, dst.hi1()));
    out.push(0x81);
    out.push(0xC0 | dst.lo3());
    out.extend_from_slice(&imm.to_le_bytes());
}

/// `SUB dst, imm32` (`48 81 /5 id`, `SUB_RI32` row `op_id=11`).
pub fn emit_sub_ri32(out: &mut Vec<u8>, dst: X64Reg, imm: i32) {
    out.push(rex(true, 0, 0, dst.hi1()));
    out.push(0x81);
    out.push(0xE8 | dst.lo3());
    out.extend_from_slice(&imm.to_le_bytes());
}

/// `CMP lhs, rhs` (`48 39 /r`, `CMP_RR` row `op_id=28`).
pub fn emit_cmp_rr(out: &mut Vec<u8>, lhs: X64Reg, rhs: X64Reg) {
    out.push(rex(true, rhs.hi1(), 0, lhs.hi1()));
    out.push(0x39);
    out.push(0xC0 | (rhs.lo3() << 3) | lhs.lo3());
}

/// `CMP lhs, imm32` (`48 81 /7 id`, `CMP_RI32` row `op_id=29`).
pub fn emit_cmp_ri32(out: &mut Vec<u8>, lhs: X64Reg, imm: i32) {
    out.push(rex(true, 0, 0, lhs.hi1()));
    out.push(0x81);
    out.push(0xF8 | lhs.lo3());
    out.extend_from_slice(&imm.to_le_bytes());
}

/// `TEST lhs, rhs` (`48 85 /r`, `TEST_RR` row `op_id=30`).
pub fn emit_test_rr(out: &mut Vec<u8>, lhs: X64Reg, rhs: X64Reg) {
    out.push(rex(true, rhs.hi1(), 0, lhs.hi1()));
    out.push(0x85);
    out.push(0xC0 | (rhs.lo3() << 3) | lhs.lo3());
}

/// `CMOVcc dst, src` (`48 0F 4x /r`, `CMOVcc_RR` row `op_id=3`).
pub fn emit_cmov_rr(out: &mut Vec<u8>, cond: X64Cond, dst: X64Reg, src: X64Reg) {
    out.push(rex(true, dst.hi1(), 0, src.hi1()));
    out.push(0x0F);
    out.push(0x40 | (cond as u8));
    out.push(0xC0 | (dst.lo3() << 3) | src.lo3());
}

/// `LEA dst, [RIP + disp32]` (`48 8D /r disp32` with Mod=00, RM=101, `LEA_RIP` row `op_id=5`).
/// Returns the byte offset of the 4-byte `disp32` patch slot inside `out`.
pub fn emit_lea_rip(out: &mut Vec<u8>, dst: X64Reg, disp32: i32) -> usize {
    out.push(rex(true, dst.hi1(), 0, 0));
    out.push(0x8D);
    out.push((dst.lo3() << 3) | 0x05);
    let disp_off = out.len();
    out.extend_from_slice(&disp32.to_le_bytes());
    disp_off
}

/// `MOV dst, [RIP + disp32]` (`48 8B /r disp32` with Mod=00, RM=101, `LOAD_U64` row `op_id=41`).
/// Used to load a 64-bit IAT slot into `RAX` (100% RIP-relative!) before `CALL RAX`.
/// Returns the byte offset of the 4-byte `disp32` patch slot inside `out`.
pub fn emit_load_u64_rip(out: &mut Vec<u8>, dst: X64Reg, disp32: i32) -> usize {
    out.push(rex(true, dst.hi1(), 0, 0));
    out.push(0x8B);
    out.push((dst.lo3() << 3) | 0x05);
    let disp_off = out.len();
    out.extend_from_slice(&disp32.to_le_bytes());
    disp_off
}

/// `MOV [RSP + disp32], src` (`48 89 /r SIB disp32`, `STORE_64` row `op_id=45`) for Win64 stack args 5..7.
pub fn emit_store_u64_rsp(out: &mut Vec<u8>, disp32: i32, src: X64Reg) {
    out.push(rex(true, src.hi1(), 0, 0));
    out.push(0x89);
    out.push(0x80 | (src.lo3() << 3) | 0x04); // Mod=10 (disp32), RM=100 (SIB)
    out.push(0x24); // SIB: scale=0, index=RSP(none), base=RSP
    out.extend_from_slice(&disp32.to_le_bytes());
}

/// `MOV [base + disp32], src` (`48 89 /r disp32`, `STORE_64` row `op_id=45`, `base != RSP/R12`).
pub fn emit_store_u64_base(out: &mut Vec<u8>, base: X64Reg, disp32: i32, src: X64Reg) -> Result<(), String> {
    if matches!(base, X64Reg::Rsp | X64Reg::R12) {
        return Err("use emit_store_u64_rsp for RSP-based stores".to_string());
    }
    out.push(rex(true, src.hi1(), 0, base.hi1()));
    out.push(0x89);
    out.push(0x80 | (src.lo3() << 3) | base.lo3());
    out.extend_from_slice(&disp32.to_le_bytes());
    Ok(())
}

/// `MOV dst, [base + disp32]` (`48 8B /r disp32`, `LOAD_U64` row `op_id=41`, `base != RSP/R12`).
pub fn emit_load_u64_base(out: &mut Vec<u8>, dst: X64Reg, base: X64Reg, disp32: i32) -> Result<(), String> {
    if matches!(base, X64Reg::Rsp | X64Reg::R12) {
        return Err("base cannot be RSP/R12 without SIB".to_string());
    }
    out.push(rex(true, dst.hi1(), 0, base.hi1()));
    out.push(0x8B);
    out.push(0x80 | (dst.lo3() << 3) | base.lo3());
    out.extend_from_slice(&disp32.to_le_bytes());
    Ok(())
}

/// `CALL reg` (`[41] FF /2`, `CALL_R` row `op_id=36`, used for indirect Win64 IAT calls via `RAX`).
pub fn emit_call_reg(out: &mut Vec<u8>, reg: X64Reg) {
    if reg.hi1() != 0 {
        out.push(rex(false, 0, 0, 1));
    }
    out.push(0xFF);
    out.push(0xD0 | reg.lo3());
}

/// `Jcc rel32` (`0F 8x cd`, `Jcc_REL32` row `op_id=35`). Returns the `rel32` patch offset.
pub fn emit_jcc_rel32(out: &mut Vec<u8>, cond: X64Cond, rel32: i32) -> usize {
    out.push(0x0F);
    out.push(0x80 | (cond as u8));
    let off = out.len();
    out.extend_from_slice(&rel32.to_le_bytes());
    off
}

/// `RET` (`C3`, `RET` row `op_id=34`).
pub fn emit_ret(out: &mut Vec<u8>) {
    out.push(0xC3);
}

/// Encodes a Rust string as a NUL-terminated **UTF-16LE** byte vector for Win32 `*W` APIs.
pub fn encode_utf16le_nul(s: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity((s.len() + 1) * 2);
    for unit in s.encode_utf16() {
        out.extend_from_slice(&unit.to_le_bytes());
    }
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

/// Decodes a NUL-terminated UTF-16LE string from `slice`, verifying valid UTF-16LE
/// structure and rejecting narrow ASCII/UTF-8 masquerading as UTF-16LE.
pub fn decode_utf16le_nul_strict(slice: &[u8]) -> Result<String, String> {
    if slice.len() < 4 {
        return Err("UTF-16LE buffer too short for non-empty wide string".to_string());
    }
    let mut units = Vec::new();
    let mut idx = 0usize;
    let mut found_nul = false;
    while idx + 1 < slice.len() {
        let u = u16::from_le_bytes([slice[idx], slice[idx + 1]]);
        if u == 0 {
            found_nul = true;
            break;
        }
        units.push(u);
        idx += 2;
    }
    if !found_nul {
        return Err("UTF-16LE string missing 16-bit NUL terminator".to_string());
    }
    if units.is_empty() {
        return Err("empty UTF-16LE path".to_string());
    }
    // Reject narrow ASCII strings mis-encoded as UTF-16LE: in valid UTF-16LE ASCII paths,
    // high bytes are 0x00; pairs of printable ASCII bytes (0x20..=0x7E) indicate narrow ASCII!
    if units.iter().any(|&u| {
        let lo = (u & 0xFF) as u8;
        let hi = (u >> 8) as u8;
        (0x20..=0x7E).contains(&lo) && (0x20..=0x7E).contains(&hi)
    }) {
        return Err("path appears to be narrow ASCII/UTF-8, NOT UTF-16LE".to_string());
    }
    String::from_utf16(&units).map_err(|e| format!("invalid UTF-16LE sequence: {e}"))
}
