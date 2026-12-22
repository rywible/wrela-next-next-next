#![forbid(unsafe_code)]

//! Deterministic 10,000-case differential conformance suite covering ALL 58
//! instructions in `specs/targets/linux_arm64/isa.hol` executed LIVE on
//! `qemu-aarch64` (or natively on `aarch64`) against the executable `0x07`
//! `isa.hol` reference semantics (`semantics.rs`).
//!
//! Emits the canonical Lock 3 §1.3 `WRELA-V2-CONFORM\0` dual-family transcript digest.
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::fmt;

use holw_sdk::v2::Digest128;

use crate::elf64::{compute_data_vaddr, emit_static_elf64_arm64, ELF64_TEXT_VADDR};
use crate::isa::{
    enc_add_4s, enc_add_imm_64, enc_add_reg_64, enc_adr, enc_adrp, enc_and_16b, enc_and_reg_64,
    enc_ands_reg_64, enc_asrv_64, enc_b, enc_b_cond, enc_bl, enc_blr, enc_br, enc_cbz_64,
    enc_csdb, enc_csel_64, enc_csinc_64, enc_dsb_ish, enc_dup_4s_gp, enc_eor_16b, enc_eor_reg_64,
    enc_ldp_x_post, enc_ldr_q_uimm, enc_ldr_w_uimm, enc_ldr_x_uimm, enc_ldrb_uimm, enc_ldrh_uimm,
    enc_lslv_64, enc_lsrv_64, enc_mov_reg_64, enc_movk_64, enc_movz_64, enc_msub_64, enc_mul_4s,
    enc_mul_64, enc_orr_16b, enc_orr_reg_64, enc_ret, enc_rorv_64, enc_sbfm_64, enc_sdiv_64,
    enc_stp_x_pre, enc_str_q_uimm, enc_str_w_uimm, enc_str_x_uimm, enc_strb_uimm, enc_strh_uimm,
    enc_sub_4s, enc_sub_imm_64, enc_sub_reg_64, enc_subs_imm_64, enc_subs_reg_64, enc_ubfm_64,
    enc_udiv_64, enc_umov_w_lane, enc_umulh_64, Arm64Asm, Cond, Reg, VReg,
};
use crate::lower::{compile_guarded_div_binary, words_to_le_bytes};
use crate::runner::{run_arm64_elf, ExecMode};
use crate::runtime::{emit_exit_group_imm, emit_start_sigpipe_ign, emit_write_stdout};
use crate::semantics::{compute_conform_digest, eval_ref_words};
use crate::spec_loader::{LinuxArm64Spec, EXPECTED_ISA_ROW_COUNT};

pub const DEFAULT_DIFF_SEED: u64 = 0x5752_454C_4136_3203;
pub const DEFAULT_DIFF_CASES: u32 = 10_000;
const TRAP_CASES: usize = 10;
const BATCH_COUNT: usize = 100;
const RECORD_BYTES: usize = 32; // 4 x u64 per case

#[derive(Debug, Clone)]
pub struct DiffSummary {
    pub mode: ExecMode,
    pub seed: u64,
    pub total_cases: u32,
    pub passed_cases: u32,
    pub trap_cases_passed: u32,
    pub op_counts: [u64; EXPECTED_ISA_ROW_COUNT],
    pub unique_ops_covered: usize,
    pub conform_digest: Digest128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiffError {
    Spec(String),
    Compile(String),
    Runner(String),
    Semantics(String),
    Mismatch(String),
}

impl fmt::Display for DiffError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Spec(s) => write!(f, "diff spec error: {s}"),
            Self::Compile(s) => write!(f, "diff compile error: {s}"),
            Self::Runner(s) => write!(f, "diff runner error: {s}"),
            Self::Semantics(s) => write!(f, "diff semantics error: {s}"),
            Self::Mismatch(s) => write!(f, "diff mismatch: {s}"),
        }
    }
}

impl std::error::Error for DiffError {}

/// Deterministic SplitMix64 PRNG (zero external crates).
#[derive(Debug, Clone)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_edge_u64(&mut self) -> u64 {
        let r = self.next_u64();
        match r & 0x1F {
            0 => 0,
            1 => 1,
            2 => u64::MAX,
            3 => i64::MIN as u64,
            4 => i64::MAX as u64,
            5 => 0x0000_0000_FFFF_FFFF,
            6 => 0xFFFF_FFFF_0000_0000,
            _ => r,
        }
    }
}

/// Emits one randomized ARM64 test case that stores 4 deterministic `u64`
/// result words (`32` bytes) into `[X27 + 0..32)` and advances `X27 += 32`.
/// Uses `X28` as a 256-byte scratch RAM base (mapped in `.bss`) and preserves
/// `SP`, `X27`, `X28`, and `X26` (helper function pointer).
fn emit_diff_case(
    asm: &mut Arm64Asm<'_>,
    rng: &mut SplitMix64,
    case_idx: usize,
) -> Result<(), DiffError> {
    let a = rng.next_edge_u64();
    let b = rng.next_edge_u64();
    let c = rng.next_edge_u64();
    let sh = (rng.next_u64() & 63) as u16;
    let imm12 = (rng.next_u64() & 0xFFF) as u16;
    let immr = (rng.next_u64() & 63) as u8;
    let imms = (rng.next_u64() & 63) as u8;
    let family = case_idx % 6;

    // Initialize inputs in X9, X10, X11, X12
    asm.emit_mov_imm64(Reg::X9, a)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit_mov_imm64(Reg::X10, b)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit_mov_imm64(Reg::X11, c)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_movz_64(Reg::X12, sh, 0).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;

    match family {
        // Family 0: Core ALU, MOVZ/MOVK, ADD/SUB/SUBS, MUL/UMULH/MSUB, logic, shifts, UBFM/SBFM
        0 => {
            let e = |r: Result<u32, crate::isa::Arm64Error>| r.map_err(|err| DiffError::Compile(err.to_string()));
            asm.emit(e(enc_movk_64(Reg::X12, (a as u16) & 0x3F, 0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_reg_64(Reg::X13, Reg::X9, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_imm_64(Reg::X13, Reg::X13, imm12, (case_idx & 1) != 0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_sub_reg_64(Reg::X14, Reg::X13, Reg::X11))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_sub_imm_64(Reg::X14, Reg::X14, imm12, false))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_mul_64(Reg::X15, Reg::X9, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_umulh_64(Reg::X16, Reg::X9, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_msub_64(Reg::X15, Reg::X14, Reg::X11, Reg::X15))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_and_reg_64(Reg::X17, Reg::X13, Reg::X15))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_orr_reg_64(Reg::X17, Reg::X17, Reg::X16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_eor_reg_64(Reg::X13, Reg::X13, Reg::X17))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_lslv_64(Reg::X14, Reg::X14, Reg::X12))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_lsrv_64(Reg::X15, Reg::X15, Reg::X12))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_asrv_64(Reg::X16, Reg::X9, Reg::X12))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_rorv_64(Reg::X17, Reg::X10, Reg::X12))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ubfm_64(Reg::X13, Reg::X13, immr, imms))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_sbfm_64(Reg::X14, Reg::X14, immr, imms))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_eor_reg_64(Reg::X13, Reg::X13, Reg::X16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_reg_64(Reg::X14, Reg::X14, Reg::X17))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
        }
        // Family 1: UDIV_64 & SDIV_64 (both raw non-trapping edge cases AND guarded non-zero)
        1 => {
            let e = |r: Result<u32, crate::isa::Arm64Error>| r.map_err(|err| DiffError::Compile(err.to_string()));
            // Raw non-trapping UDIV/SDIV (tests hardware /0 -> 0 and INT64_MIN/-1 -> INT64_MIN parity!)
            asm.emit(e(enc_udiv_64(Reg::X13, Reg::X9, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_sdiv_64(Reg::X14, Reg::X9, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // Guarded UDIV & SDIV with guaranteed safe divisor `(c | 1)` and avoiding MIN/-1
            let safe_div = c | 1;
            let safe_sdiv = if (a as i64) == i64::MIN && (safe_div as i64) == -1 {
                3u64
            } else {
                safe_div
            };
            asm.emit_mov_imm64(Reg::X11, safe_sdiv)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit_udiv_guarded(Reg::X15, Reg::X9, Reg::X11)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit_sdiv_guarded(Reg::X17, Reg::X9, Reg::X11)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_msub_64(Reg::X16, Reg::X15, Reg::X11, Reg::X9))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_eor_reg_64(Reg::X15, Reg::X15, Reg::X16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_mov_reg_64(Reg::X16, Reg::X17))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
        }
        // Family 2: Compare, Flags, CSEL_64, CSINC_64, B_COND, CBZ_64, B, BL/RET, BLR/BR, ADR/ADRP
        2 => {
            let e = |r: Result<u32, crate::isa::Arm64Error>| r.map_err(|err| DiffError::Compile(err.to_string()));
            let cond = match (case_idx / 6) % 14 {
                0 => Cond::Eq,
                1 => Cond::Ne,
                2 => Cond::Cs,
                3 => Cond::Cc,
                4 => Cond::Mi,
                5 => Cond::Pl,
                6 => Cond::Vs,
                7 => Cond::Vc,
                8 => Cond::Hi,
                9 => Cond::Ls,
                10 => Cond::Ge,
                11 => Cond::Lt,
                12 => Cond::Gt,
                _ => Cond::Le,
            };
            asm.emit(e(enc_subs_reg_64(Reg::X13, Reg::X9, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_csel_64(Reg::X14, Reg::X9, Reg::X11, cond))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_csinc_64(Reg::X15, Reg::X10, Reg::X11, cond))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // B_COND branch test
            asm.emit(e(enc_b_cond(cond, 2))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_imm_64(Reg::X14, Reg::X14, 7, false))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // SUBS_IMM + ANDS_REG + CBZ_64
            asm.emit(e(enc_subs_imm_64(Reg::XZR, Reg::X11, imm12, false))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_csinc_64(Reg::X16, Reg::XZR, Reg::XZR, Cond::Ge))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ands_reg_64(Reg::X17, Reg::X9, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_cbz_64(Reg::X17, 2))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_imm_64(Reg::X15, Reg::X15, 13, false))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // ADR + ADRP + B + BLR (call helper in X26) + BR (forward skip over MOVZ 0xDEAD)
            asm.emit(e(enc_adr(Reg::X17, 16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_adrp(Reg::X16, 0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_br(Reg::X17))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // Skipped slot
            asm.emit(e(enc_movz_64(Reg::X13, 0xDEAD, 0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // BR lands here: mix ADR + ADRP values + call helper via BLR X26
            asm.emit(e(enc_eor_reg_64(Reg::X13, Reg::X13, Reg::X16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_mov_reg_64(Reg::X0, Reg::X14))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_blr(Reg::X26))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_mov_reg_64(Reg::X16, Reg::X0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_b(2))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_movz_64(Reg::X16, 0xBEEF, 0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
        }
        // Family 3: All 10 Memory ops (LDRB/H/W/X, STRB/H/W/X, STP_X_PRE, LDP_X_POST) + DSB_ISH/CSDB
        3 => {
            let e = |r: Result<u32, crate::isa::Arm64Error>| r.map_err(|err| DiffError::Compile(err.to_string()));
            asm.emit(e(enc_str_x_uimm(Reg::X9, Reg::X28, 0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_str_w_uimm(Reg::X10, Reg::X28, 8))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_strh_uimm(Reg::X11, Reg::X28, 12))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_strb_uimm(Reg::X12, Reg::X28, 14))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(enc_dsb_ish())
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(enc_csdb())
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldr_x_uimm(Reg::X13, Reg::X28, 0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldr_w_uimm(Reg::X14, Reg::X28, 8))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldrh_uimm(Reg::X15, Reg::X28, 12))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldrb_uimm(Reg::X16, Reg::X28, 14))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // STP_X_PRE & LDP_X_POST on SP (16B aligned!)
            asm.emit(e(enc_stp_x_pre(Reg::X13, Reg::X14, Reg::SP, -16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldp_x_post(Reg::X17, Reg::X13, Reg::SP, 16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_eor_reg_64(Reg::X14, Reg::X14, Reg::X17))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_reg_64(Reg::X15, Reg::X15, Reg::X16))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
        }
        // Family 4: All 10 NEON SIMD ops (LDR_Q, STR_Q, ADD_4S, SUB_4S, MUL_4S, AND/ORR/EOR_16B, DUP_4S_GP, UMOV_W_LANE)
        4 => {
            let e = |r: Result<u32, crate::isa::Arm64Error>| r.map_err(|err| DiffError::Compile(err.to_string()));
            // Store two 128-bit vectors into [X28+32..64)
            asm.emit(e(enc_str_x_uimm(Reg::X9, Reg::X28, 32))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_str_x_uimm(Reg::X10, Reg::X28, 40))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_str_x_uimm(Reg::X11, Reg::X28, 48))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_str_x_uimm(Reg::X9, Reg::X28, 56))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;

            asm.emit(e(enc_ldr_q_uimm(VReg(0), Reg::X28, 32))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldr_q_uimm(VReg(1), Reg::X28, 48))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_dup_4s_gp(VReg(2), Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_4s(VReg(3), VReg(0), VReg(1)))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_sub_4s(VReg(4), VReg(3), VReg(2)))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_mul_4s(VReg(5), VReg(4), VReg(1)))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_and_16b(VReg(6), VReg(5), VReg(0)))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_orr_16b(VReg(7), VReg(6), VReg(2)))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_eor_16b(VReg(8), VReg(7), VReg(5)))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_str_q_uimm(VReg(8), Reg::X28, 64))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldr_x_uimm(Reg::X13, Reg::X28, 64))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_ldr_x_uimm(Reg::X14, Reg::X28, 72))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            let lane_a = (case_idx & 3) as u8;
            let lane_b = ((case_idx + 1) & 3) as u8;
            asm.emit(e(enc_umov_w_lane(Reg::X15, VReg(8), lane_a))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_umov_w_lane(Reg::X16, VReg(5), lane_b))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
        }
        // Family 5: Direct BL/RET subroutine call + mixed ALU/NEON/memory stress
        _ => {
            let e = |r: Result<u32, crate::isa::Arm64Error>| r.map_err(|err| DiffError::Compile(err.to_string()));
            asm.emit(e(enc_mov_reg_64(Reg::X0, Reg::X9))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // Direct BL to inline mini-subroutine + skip over it (3 instrs: EOR, ADD, RET -> B +4)
            asm.emit(e(enc_bl(2))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_b(4))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // Inline mini-subroutine: X0 = (X0 ^ X10) + X11; RET
            asm.emit(e(enc_eor_reg_64(Reg::X0, Reg::X0, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_add_reg_64(Reg::X0, Reg::X0, Reg::X11))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(enc_ret())
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            // Continue here
            asm.emit(e(enc_mov_reg_64(Reg::X13, Reg::X0))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_umulh_64(Reg::X14, Reg::X13, Reg::X10))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_rorv_64(Reg::X15, Reg::X13, Reg::X12))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
            asm.emit(e(enc_msub_64(Reg::X16, Reg::X14, Reg::X11, Reg::X15))?)
                .map_err(|err| DiffError::Compile(err.to_string()))?;
        }
    }

    // Store 4 result words (X13, X14, X15, X16) to [X27 + 0..32) and bump X27 += 32.
    asm.emit(enc_str_x_uimm(Reg::X13, Reg::X27, 0).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_str_x_uimm(Reg::X14, Reg::X27, 8).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_str_x_uimm(Reg::X15, Reg::X27, 16).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_str_x_uimm(Reg::X16, Reg::X27, 24).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(
        enc_add_imm_64(Reg::X27, Reg::X27, RECORD_BYTES as u16, false)
            .map_err(|e| DiffError::Compile(e.to_string()))?,
    )
    .map_err(|e| DiffError::Compile(e.to_string()))?;

    Ok(())
}

/// Runs one batch of `batch_cases` randomized ARM64 cases as a standalone static
/// ELF64 binary, comparing LIVE `qemu-aarch64` / native `aarch64` stdout bit-for-bit
/// against `Arm64RefState` (`semantics.rs`).
fn run_diff_batch(
    spec: &LinuxArm64Spec,
    batch_id: usize,
    batch_cases: usize,
    seed: u64,
    case_offset: usize,
) -> Result<(Vec<u8>, [u64; EXPECTED_ISA_ROW_COUNT]), DiffError> {
    let mut rng = SplitMix64::new(seed ^ ((batch_id as u64).wrapping_mul(0xD1B5_4A32_D192_ED03)));
    let mut asm = Arm64Asm::new(spec);
    let helper_lbl = asm.new_label();
    let main_lbl = asm.new_label();

    // `_start`: install SIGPIPE=SIG_IGN, jump over tiny BLR helper into main body
    emit_start_sigpipe_ign(&mut asm, spec).map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit_b_label(main_lbl)
        .map_err(|e| DiffError::Compile(e.to_string()))?;

    // Helper for BLR testing: X0 = X0 * 3 + 5; RET
    asm.bind_label(helper_lbl)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_add_reg_64(Reg::X1, Reg::X0, Reg::X0).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_add_reg_64(Reg::X0, Reg::X1, Reg::X0).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_add_imm_64(Reg::X0, Reg::X0, 5, false).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_ret())
        .map_err(|e| DiffError::Compile(e.to_string()))?;

    asm.bind_label(main_lbl)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    // Load helper vaddr into X26 via ADR
    asm.emit_adr_label(Reg::X26, helper_lbl)
        .map_err(|e| DiffError::Compile(e.to_string()))?;

    // Placeholder 2-instr constant for data_vaddr (fixed up after we know `.text` size!)
    // Since `.text` for 100 cases is < 64 KiB, `compute_data_vaddr(text_len)` is `0x420000`
    // (or `0x430000` if > 64 KiB); emit 2-word fixed-width MOVZ + MOVK so size never changes!
    let data_vaddr_patch_idx = asm.pc_instrs();
    asm.emit(enc_movz_64(Reg::X28, 0, 0).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_movk_64(Reg::X28, 0, 1).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;

    // X27 = X28 + 256 (output record cursor), X25 = X27 (output base)
    asm.emit(enc_add_imm_64(Reg::X27, Reg::X28, 256, false).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    asm.emit(enc_mov_reg_64(Reg::X25, Reg::X27).map_err(|e| DiffError::Compile(e.to_string()))?)
        .map_err(|e| DiffError::Compile(e.to_string()))?;

    for i in 0..batch_cases {
        emit_diff_case(&mut asm, &mut rng, case_offset + i)?;
    }

    let out_len = (batch_cases * RECORD_BYTES) as u64;
    emit_write_stdout(&mut asm, spec, Reg::X25, out_len)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    emit_exit_group_imm(&mut asm, spec, 0).map_err(|e| DiffError::Compile(e.to_string()))?;

    let mut words = asm
        .finish_words()
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    let data_vaddr = compute_data_vaddr(words.len() * 4);
    let lo16 = (data_vaddr & 0xFFFF) as u16;
    let hi16 = ((data_vaddr >> 16) & 0xFFFF) as u16;
    words[data_vaddr_patch_idx] =
        enc_movz_64(Reg::X28, lo16, 0).map_err(|e| DiffError::Compile(e.to_string()))?;
    words[data_vaddr_patch_idx + 1] =
        enc_movk_64(Reg::X28, hi16, 1).map_err(|e| DiffError::Compile(e.to_string()))?;

    let text_bytes = words_to_le_bytes(&words);
    let bss_len = 256 + out_len + 4096;
    let elf = emit_static_elf64_arm64(&[], &text_bytes, &[], bss_len)
        .map_err(|e| DiffError::Compile(e.to_string()))?;
    if elf.data_vaddr != data_vaddr {
        return Err(DiffError::Compile(format!(
            "data_vaddr mismatch: computed 0x{data_vaddr:x} vs elf 0x{:x}",
            elf.data_vaddr
        )));
    }

    // 1. Execute LIVE on `qemu-aarch64` (or native `aarch64`)
    let live = run_arm64_elf(&format!("diff_b{batch_id}"), &elf.bytes)
        .map_err(|e| DiffError::Runner(e.to_string()))?;
    if !live.exited_zero() {
        return Err(DiffError::Mismatch(format!(
            "batch {batch_id} failed on {}: exit={:?} sig={:?} stderr={}",
            live.mode.label(),
            live.exit_code,
            live.signal,
            String::from_utf8_lossy(&live.stderr)
        )));
    }
    if live.stdout.len() != out_len as usize {
        return Err(DiffError::Mismatch(format!(
            "batch {batch_id} stdout len {} != expected {out_len}",
            live.stdout.len()
        )));
    }

    // 2. Execute exact same words in `Arm64RefState` (`isa.hol` reference semantics)
    let ref_st = eval_ref_words(
        spec,
        &words,
        elf.data_vaddr,
        elf.data_memsz as usize,
        words.len() * 8 + 10_000,
    )
    .map_err(|e| DiffError::Semantics(e.to_string()))?;
    if ref_st.exited != Some(0) || ref_st.trapped {
        return Err(DiffError::Mismatch(format!(
            "batch {batch_id} ref model did not exit 0: exited={:?} trapped={}",
            ref_st.exited, ref_st.trapped
        )));
    }
    if live.stdout != ref_st.stdout {
        // Pinpoint exact failing case inside the batch.
        for i in 0..batch_cases {
            let s = i * RECORD_BYTES;
            let e = s + RECORD_BYTES;
            if live.stdout[s..e] != ref_st.stdout[s..e] {
                return Err(DiffError::Mismatch(format!(
                    "bit divergence in batch {batch_id} case {} (global {}): live={:02x?} ref={:02x?}",
                    i,
                    case_offset + i,
                    &live.stdout[s..e],
                    &ref_st.stdout[s..e]
                )));
            }
        }
        return Err(DiffError::Mismatch(format!(
            "batch {batch_id} stdout mismatch"
        )));
    }

    Ok((live.stdout, ref_st.op_counts))
}

/// Executes the complete `total_cases` (default **10,000**) differential suite
/// LIVE via `qemu-aarch64` (or native `aarch64`), verifying bit-identical outputs
/// across all 58 `linux_arm64/isa.hol` instructions + guarded `UDIV`/`SDIV` traps,
/// and returns the canonical `WRELA-V2-CONFORM\0` transcript digest.
pub fn run_differential_suite(
    spec: &LinuxArm64Spec,
    total_cases: u32,
    seed: u64,
) -> Result<DiffSummary, DiffError> {
    let mode = ExecMode::detect();
    let total = total_cases as usize;
    let n_traps = TRAP_CASES.min(total);
    let n_normal = total.saturating_sub(n_traps);

    // Split `n_normal` into deterministic batches and execute in parallel across available cores.
    let n_batches = if n_normal == 0 {
        0
    } else {
        BATCH_COUNT.min(n_normal)
    };
    let mut batch_plan = Vec::with_capacity(n_batches);
    let mut offset = 0usize;
    for b in 0..n_batches {
        let base = n_normal / n_batches;
        let rem = n_normal % n_batches;
        let count = base + usize::from(b < rem);
        batch_plan.push((b, count, offset));
        offset += count;
    }

    let mut batch_results: Vec<Result<(Vec<u8>, [u64; EXPECTED_ISA_ROW_COUNT]), DiffError>> =
        Vec::with_capacity(n_batches);
    let worker_count = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(16)
        .max(1);

    if n_batches > 0 {
        let chunk_size = (n_batches + worker_count - 1) / worker_count;
        let mut collected: Vec<(usize, Result<(Vec<u8>, [u64; EXPECTED_ISA_ROW_COUNT]), DiffError>)> =
            std::thread::scope(|s| {
                let mut handles = Vec::new();
                for chunk in batch_plan.chunks(chunk_size) {
                    handles.push(s.spawn(move || {
                        let mut local = Vec::with_capacity(chunk.len());
                        for &(b, count, off) in chunk {
                            local.push((b, run_diff_batch(spec, b, count, seed, off)));
                        }
                        local
                    }));
                }
                let mut all = Vec::with_capacity(n_batches);
                for h in handles {
                    if let Ok(part) = h.join() {
                        all.extend(part);
                    }
                }
                all
            });
        collected.sort_by_key(|(b, _)| *b);
        if collected.len() != n_batches {
            return Err(DiffError::Runner("differential worker thread panicked".into()));
        }
        for (_, r) in collected {
            batch_results.push(r);
        }
    }

    let mut total_op_counts = [0u64; EXPECTED_ISA_ROW_COUNT];
    let mut case_stream = Vec::with_capacity(n_normal * RECORD_BYTES + n_traps * 8);
    let mut passed = 0u32;

    for (b_idx, res) in batch_results.into_iter().enumerate() {
        let (stdout, counts) = res?;
        case_stream.extend_from_slice(&stdout);
        for (dst, src) in total_op_counts.iter_mut().zip(counts.iter()) {
            *dst += *src;
        }
        passed += batch_plan[b_idx].1 as u32;
    }

    // Execute the guarded `UDIV`/`SDIV` trap parity cases (`BRK` -> `SIGTRAP`)
    let mut trap_rng = SplitMix64::new(seed ^ 0x7777_AAAA_5555_1111);
    let mut trap_passed = 0u32;
    for t in 0..n_traps {
        let (ua, ub, sa, sb, tag_byte) = if t < 4 {
            // UDIV by zero -> CBZ -> BRK
            (trap_rng.next_u64(), 0u64, 42i64, 7i64, 1u8)
        } else if t < 7 {
            // SDIV by zero -> CBZ -> BRK
            (100u64, 5u64, trap_rng.next_u64() as i64, 0i64, 2u8)
        } else {
            // SDIV INT64_MIN / -1 -> B.EQ -> BRK
            (100u64, 5u64, i64::MIN, -1i64, 3u8)
        };
        let bin = compile_guarded_div_binary(spec, ua, ub, sa, sb, true)
            .map_err(|e| DiffError::Compile(e.to_string()))?;
        let live = run_arm64_elf(&format!("diff_trap_{t}"), &bin.image.bytes)
            .map_err(|e| DiffError::Runner(e.to_string()))?;
        if !live.trapped_sigtrap() {
            return Err(DiffError::Mismatch(format!(
                "trap case {t} (kind {tag_byte}) did not SIGTRAP on {}: exit={:?} sig={:?}",
                live.mode.label(),
                live.exit_code,
                live.signal
            )));
        }
        let ref_st = eval_ref_words(
            spec,
            &bin.code_words,
            bin.image.data_vaddr,
            bin.image.data_memsz as usize,
            10_000,
        )
        .map_err(|e| DiffError::Semantics(e.to_string()))?;
        if !ref_st.trapped {
            return Err(DiffError::Mismatch(format!(
                "trap case {t} did not trap in ref model"
            )));
        }
        for (dst, src) in total_op_counts.iter_mut().zip(ref_st.op_counts.iter()) {
            *dst += *src;
        }
        case_stream.extend_from_slice(&[0x54, 0x52, 0x41, 0x50, tag_byte, 5, 0, t as u8]);
        trap_passed += 1;
        passed += 1;
    }

    let unique_ops_covered = total_op_counts.iter().filter(|&&c| c > 0).count();
    let conform_digest = compute_conform_digest(passed, seed, &case_stream);

    // Ensure ELF64_TEXT_VADDR is referenced cleanly.
    let _ = ELF64_TEXT_VADDR;

    Ok(DiffSummary {
        mode,
        seed,
        total_cases,
        passed_cases: passed,
        trap_cases_passed: trap_passed,
        op_counts: total_op_counts,
        unique_ops_covered,
        conform_digest,
    })
}
