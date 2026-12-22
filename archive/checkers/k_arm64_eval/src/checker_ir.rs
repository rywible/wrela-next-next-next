#![forbid(unsafe_code)]

//! Structured `CheckIR -> ChkISA` compiler for `K_arm64_eval` (Lock 3 §3.6).
//!
//! Compiles via `CheckerForge` (`lower_check_ir`) into a compact, deterministic
//! `ChkISA` program (`<= 14` user regs `r0..r13`) with 3 cleanly separated phases:
//!
//! - **Phase 1 (Header + Rule 5.4 `ctx[0..2]`):**
//!   - Bounds-checks `claim_len`, `cert_len`, `pkg_end`, `cert_end <= MAX_CHK_ENV`.
//!   - Checks the `sig + le32(4) + ctx[0] + ctx[1] + ctx[2]` prefix byte-for-byte
//!     (enforcing Lock 1 Rule 5.4; non-`K_arm64_eval` claim heads return `VM_FALLBACK=2`,
//!     while missing/tampered `ctx[0..2]` returns `VM_REJECT=0`).
//! - **Phase 2 (Full `WK6C` ARM64 Verification Engine — 4 Sequential `While` Loops):**
//!   1. `WK6C` header (`magic=="WK6C"`, `target_id==0x0003`, `cert_kind ∈ 1..=4`,
//!      `n_blocks ∈ 1..=65536`, all slice offsets/lengths within `cert_len`) +
//!      ELF64 header (`\x7fELF`, ELF64 LE, `ET_EXEC`, `e_machine=0xB7`, `e_phnum=4`,
//!      `e_shnum=0`) + **Loop 1 (4-Phdr loop):** rejects `PT_INTERP`/`PT_DYNAMIC`,
//!      requires 3 W^X `PT_LOAD`s (`p_align == 0x10000`, `R @ 0x400000`, `RX`, `RW`)
//!      + NX `PT_GNU_STACK`.
//!   2. **Loop 2 (Full-image rolling 128-bit digest):** hashes every byte of `img`
//!      into `(mix_a, mix_b)` and verifies against `block_map.{img_mix_a, img_mix_b}`
//!      (catching any 1-byte tamper anywhere in the ELF64 binary!).
//!   3. **Loop 3 (Single-pass `O(n_instrs)` 32-bit LE ARM64 decoder + `x18` + `UDIV`/`SDIV`
//!      trap guards + `PosixDisk` durability + `ct_taint_check`):**
//!      - Matches every 32-bit LE word strictly inside all **58** `(match, mask)` rows of
//!        `specs/targets/linux_arm64/isa.hol` (out-of-subset word -> `VM_REJECT`).
//!      - Rejects ANY GP register operand equal to `18` (`x18` global ban -> `VM_REJECT`).
//!      - When `require_div_guards` is set: verifies preceding `CBZ -> BRK` (and
//!        `INT64_MIN/-1 -> BRK` for `SDIV`) on every `UDIV_64`/`SDIV_64`!
//!      - Tracks `MOVZ X8, #nr` -> `SVC_0`: verifies `nr` is in the 20-syscall
//!        `syscalls.hol` table and enforces `openat -> write -> fsync(tmp) -> renameat -> fsync(dir)`
//!        when `require_durability` is set!
//!      - When `require_ct` is set and `pc` is in `[ct_start..ct_end)`: runs Lock 3 §2.4
//!        address-vs-value `ct_taint_check` (allows secret `SP` spills, self-zeroing
//!        `EOR/SUB Xd, Xn, Xn`; rejects secret `B_COND`/`CBZ`, secret-indexed `LDR*`/`STR*`,
//!        secret `BR`/`BLR`, and secret `UDIV`/`SDIV`!).
//!   4. **Loop 4 (`block_map` refinement witness loop):** verifies every basic block's
//!      4-byte alignment, bounds inside `.text`, and valid `exit_tag`.
//! - **Phase 3 (Claim-Tail + Image-Digest Binding -> `HALT 1`):**
//!   - For each verified corpus case `i`: verifies `(mix_a == case_i.mix_a && mix_b == case_i.mix_b)`
//!     AND verifies the exact canonical claim tail bytes (`emit_check_bytes_exact_chunked`),
//!     reaching `HALT 1` (`VM_ACCEPT`) ONLY after all checks pass!
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use checker_forge::{
    emit_check_bytes_exact_chunked, lower_check_ir, BinOpKind, CheckBytesSpec, CompiledChecker,
    IrBuilder, LoopInvHol, MemWidth, Operand, ReturnCode, VarId, OFF_CERT_LEN, OFF_CLAIM_LEN,
    OFF_PKG_START, SCRATCH_REGION_0,
};
use holw_sdk::v2::MAX_CHK_ENV;
use target_linux_arm64::{
    ELF64_BASE_VADDR, ELF64_PAGE_ALIGN, EM_AARCH64, ET_EXEC, PF_R, PF_W, PF_X, PT_GNU_STACK,
    PT_LOAD, RESERVED_REG_X18, TARGET_ID_LINUX_ARM64,
};

use crate::theory::Arm64CorpusCase;
use crate::wk6c::{
    BLOCK_MAP_HEADER_LEN, BLOCK_REC_LEN, CERT_KIND_CT_TAINT, MAP_FLAG_REQUIRE_CT,
    MAP_FLAG_REQUIRE_DIV_GUARDS, MAP_FLAG_REQUIRE_DURABILITY, MIX_A_INIT, MIX_A_PRIME, MIX_B_INIT,
    MIX_B_MULT, TAINT_FIXPOINT_LEN, WK6C_HEADER_LEN, WK6C_MAGIC_U32, WK6C_MAX_BLOCKS,
};

// ============================================================================
// Fixed `<= 14` User Registers (`r0..r13`) + Disjoint Scratch RAM Slots
// ============================================================================

pub const V_SCRATCH: VarId = VarId(0); // Always holds SCRATCH_REGION_0 (0x0040_0000)
pub const V_CUR: VarId = VarId(1); // Cursor / base pointer
pub const V_END: VarId = VarId(2); // End pointer / loop limit
pub const V_W: VarId = VarId(3); // Current 32-bit ARM64 word / loop counter
pub const V_T1: VarId = VarId(4); // General temp 1
pub const V_T2: VarId = VarId(5); // General temp 2
pub const V_T3: VarId = VarId(6); // General temp 3
pub const V_T4: VarId = VarId(7); // General temp 4
pub const V_ACC1: VarId = VarId(8); // Accumulator 1 (mix_a / op_kind / flags)
pub const V_ACC2: VarId = VarId(9); // Accumulator 2 (mix_b / reg_mask / dur_state)
pub const V_T5: VarId = VarId(10); // General temp 5
pub const V_T6: VarId = VarId(11); // General temp 6
pub const V_T7: VarId = VarId(12); // General temp 7
pub const V_T8: VarId = VarId(13); // General temp 8

// Scratch RAM slot byte offsets relative to `V_SCRATCH = SCRATCH_REGION_0` (all <= 248!)
const S_CLAIM_LEN: u8 = 0;
const S_CERT_START: u8 = 8;
const S_CERT_END: u8 = 16;
const S_CERT_KIND: u8 = 24;
const S_N_BLOCKS: u8 = 32;
const S_IMG_PTR: u8 = 40;
const S_IMG_LEN: u8 = 48;
const S_MAP_PTR: u8 = 56;
const S_MAP_LEN: u8 = 64;
const S_TAINT_PTR: u8 = 72;
const S_TEXT_PTR: u8 = 80;
const S_TEXT_LEN: u8 = 88;
const S_MAP_FLAGS: u8 = 96;
const S_MIX_A: u8 = 104;
const S_MIX_B: u8 = 112;
const S_LAST_X8_NR: u8 = 120;
const S_DUR_STATE: u8 = 128;
const S_REG_TAINT: u8 = 136;
const S_FLAGS_TAINT: u8 = 144;
const S_STACK_TAINT: u8 = 152;
const S_HEAP_TAINT: u8 = 160;
const S_CT_START_PTR: u8 = 168;
const S_CT_END_PTR: u8 = 176;
const S_LOAD_COUNT: u8 = 184;
const S_SAW_STACK: u8 = 192;

/// Compiled `K_arm64_eval` `ChkISA` artifact + static PC/slice metadata for `ProofSynth`.
#[derive(Debug, Clone)]
pub struct Karm64CompiledChecker {
    pub compiled: CompiledChecker,
    pub sig_ctx_spec: CheckBytesSpec,
    pub sig_ctx_start_pc: usize,
    pub tail_specs: Vec<(usize, u64, CheckBytesSpec)>,
}

/// Helper: sets `V_T4 |= (V_T1 == val)` (single-line match accumulation).
fn acc_eq(b: &mut IrBuilder, masked_var: VarId, val: u32, acc_var: VarId, tmp: VarId) {
    b.binop(tmp, BinOpKind::Eq, masked_var, u64::from(val));
    b.binop(acc_var, BinOpKind::Or, acc_var, tmp);
}

/// Helper: checks `reg_var != 18` (`x18` global ban -> `VM_REJECT`!).
fn emit_forbid_x18(b: &mut IrBuilder, reg_var: VarId, tmp: VarId) {
    b.binop(tmp, BinOpKind::Eq, reg_var, u64::from(RESERVED_REG_X18));
    b.binop(tmp, BinOpKind::Eq, tmp, 0u64);
    b.guard_reject(tmp);
}

/// Builds and lowers `K_arm64_eval` from structured `CheckIR` to 23-opcode `ChkISA`!
pub fn build_karm64_eval_checker(
    shared_prefix: &[u8],
    corpus: &[Arm64CorpusCase],
    pkg_bytes: &[Vec<u8>],
) -> Result<Karm64CompiledChecker, String> {
    if corpus.len() != pkg_bytes.len() || corpus.is_empty() {
        return Err("corpus and pkg_bytes must be non-empty and equal length".into());
    }
    let mut b = IrBuilder::new();

    // ========================================================================
    // Phase 1: §2.5 Envelope Header + Non-ARM64 Fallback + Rule 5.4 `ctx[0..2]`
    // (ZERO `STORE`s before `sig_ctx_spec` so `InvMemRo mem0 ro0` holds!)
    // ========================================================================
    b.let_const(V_SCRATCH, SCRATCH_REGION_0);
    b.let_const(V_T1, 0);
    b.load(V_T2, MemWidth::U32, V_T1, OFF_CLAIM_LEN); // claim_len
    b.load(V_T3, MemWidth::U32, V_T1, OFF_CERT_LEN); // cert_len
    // pkg_end = 136 + claim_len; cert_end = pkg_end + cert_len
    b.binop(V_T4, BinOpKind::Add, V_T2, OFF_PKG_START);
    b.binop(V_END, BinOpKind::Add, V_T4, V_T3);
    // Bounds: pkg_end <= MAX_CHK_ENV && cert_end <= MAX_CHK_ENV
    b.binop(V_T5, BinOpKind::LtU, V_T4, (MAX_CHK_ENV as u64) + 1);
    b.guard_reject(V_T5);
    b.binop(V_T5, BinOpKind::LtU, V_END, (MAX_CHK_ENV as u64) + 1);
    b.guard_reject(V_T5);

    // Quick fallback check: if `cert_len == 0` -> cleanly return `VM_FALLBACK (2)`!
    b.binop(V_T5, BinOpKind::Eq, V_T3, 0u64);
    let mut fb_check = IrBuilder::new();
    fb_check.ret(ReturnCode::Fallback);
    b.if_zero(
        V_T5,
        IrBuilder::new().build(),
        fb_check.build(),
    );

    // Ensure `claim_len >= shared_prefix.len()` before checking Rule 5.4 `sig + ctx[0..2]`
    b.binop(
        V_T5,
        BinOpKind::LtU,
        V_T2,
        shared_prefix.len() as u64,
    );
    b.binop(V_T5, BinOpKind::Eq, V_T5, 0u64);
    b.guard_reject(V_T5);

    // Rule 5.4 exact byte-check of `sig + le32(4) + ctx[0] + ctx[1] + ctx[2]`!
    let sig_ctx_spec = emit_check_bytes_exact_chunked(
        &mut b,
        V_CUR,
        OFF_PKG_START,
        shared_prefix,
        V_T1,
        V_T2,
        ReturnCode::Reject,
    );

    // ========================================================================
    // Phase 2: Full `WK6C` + ELF64 + 58-op ARM64 + `x18` + `UDIV`/`SDIV` +
    //          `PosixDisk` Durability + `ct_taint_check` Verification Engine!
    // ========================================================================
    // Reload header lengths from RO `[0+128]`, `[0+132]` and save into scratch RAM.
    b.let_const(V_T1, 0);
    b.load(V_T2, MemWidth::U32, V_T1, OFF_CLAIM_LEN);
    b.load(V_T3, MemWidth::U32, V_T1, OFF_CERT_LEN);
    b.binop(V_T4, BinOpKind::Add, V_T2, OFF_PKG_START);
    b.binop(V_END, BinOpKind::Add, V_T4, V_T3);
    b.store(V_T2, MemWidth::U64, V_SCRATCH, S_CLAIM_LEN);
    b.store(V_T4, MemWidth::U64, V_SCRATCH, S_CERT_START);
    b.store(V_END, MemWidth::U64, V_SCRATCH, S_CERT_END);
    b.load(V_CUR, MemWidth::U64, V_SCRATCH, S_CERT_START);
    b.load(V_END, MemWidth::U64, V_SCRATCH, S_CERT_END);
    b.binop(V_T1, BinOpKind::Sub, V_END, V_CUR); // cert_len
    // Require cert_len >= 36
    b.binop(V_T2, BinOpKind::LtU, V_T1, WK6C_HEADER_LEN as u64);
    b.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    b.guard_reject(V_T2);

    // Check WK6C header: magic == "WK6C", target_id == 0x0003, cert_kind in 1..=4
    b.load(V_T2, MemWidth::U32, V_CUR, 0);
    b.binop(V_T3, BinOpKind::Eq, V_T2, u64::from(WK6C_MAGIC_U32));
    b.guard_reject(V_T3);
    b.load(V_T2, MemWidth::U32, V_CUR, 4); // target_id | (cert_kind << 16)
    b.binop(V_T3, BinOpKind::And, V_T2, 0xFFFFu64);
    b.binop(V_T4, BinOpKind::Eq, V_T3, u64::from(TARGET_ID_LINUX_ARM64));
    b.guard_reject(V_T4);
    b.binop(V_T3, BinOpKind::ShrU, V_T2, 16u64); // cert_kind
    b.binop(V_T4, BinOpKind::LtU, 0u64, V_T3);
    b.guard_reject(V_T4);
    b.binop(V_T4, BinOpKind::LtU, V_T3, 5u64);
    b.guard_reject(V_T4);
    b.store(V_T3, MemWidth::U64, V_SCRATCH, S_CERT_KIND);

    // n_blocks in 1..=65536
    b.load(V_T2, MemWidth::U32, V_CUR, 8);
    b.binop(V_T3, BinOpKind::LtU, 0u64, V_T2);
    b.guard_reject(V_T3);
    b.binop(V_T3, BinOpKind::LtU, V_T2, u64::from(WK6C_MAX_BLOCKS) + 1);
    b.guard_reject(V_T3);
    b.store(V_T2, MemWidth::U64, V_SCRATCH, S_N_BLOCKS);

    // Slice bounds: img_off/len, map_off/len, taint_off/len within cert_len (`V_T1`)
    // img
    b.load(V_T2, MemWidth::U32, V_CUR, 12); // img_off
    b.load(V_T3, MemWidth::U32, V_CUR, 16); // img_len
    b.binop(V_T4, BinOpKind::LtU, V_T2, WK6C_HEADER_LEN as u64);
    b.binop(V_T4, BinOpKind::Eq, V_T4, 0u64);
    b.guard_reject(V_T4);
    b.binop(V_T4, BinOpKind::Add, V_T2, V_T3);
    b.binop(V_T5, BinOpKind::LtU, V_T4, V_T1); // <= cert_len (strictly < because map+taint follow!)
    b.guard_reject(V_T5);
    b.binop(V_T4, BinOpKind::Add, V_CUR, V_T2); // img_ptr
    b.store(V_T4, MemWidth::U64, V_SCRATCH, S_IMG_PTR);
    b.store(V_T3, MemWidth::U64, V_SCRATCH, S_IMG_LEN);

    // block_map
    b.load(V_T2, MemWidth::U32, V_CUR, 20); // map_off
    b.load(V_T3, MemWidth::U32, V_CUR, 24); // map_len
    b.binop(V_T4, BinOpKind::LtU, V_T3, BLOCK_MAP_HEADER_LEN as u64);
    b.binop(V_T4, BinOpKind::Eq, V_T4, 0u64);
    b.guard_reject(V_T4);
    b.binop(V_T4, BinOpKind::Add, V_T2, V_T3);
    b.binop(V_T5, BinOpKind::Add, V_T1, 1u64);
    b.binop(V_T5, BinOpKind::LtU, V_T4, V_T5);
    b.guard_reject(V_T5);
    b.binop(V_T4, BinOpKind::Add, V_CUR, V_T2); // map_ptr
    b.store(V_T4, MemWidth::U64, V_SCRATCH, S_MAP_PTR);
    b.store(V_T3, MemWidth::U64, V_SCRATCH, S_MAP_LEN);

    // taint_fixpoint
    b.load(V_T2, MemWidth::U32, V_CUR, 28); // taint_off
    b.load(V_T3, MemWidth::U32, V_CUR, 32); // taint_len
    b.binop(V_T4, BinOpKind::LtU, V_T3, TAINT_FIXPOINT_LEN as u64);
    b.binop(V_T4, BinOpKind::Eq, V_T4, 0u64);
    b.guard_reject(V_T4);
    b.binop(V_T4, BinOpKind::Add, V_T2, V_T3);
    b.binop(V_T5, BinOpKind::Add, V_T1, 1u64);
    b.binop(V_T5, BinOpKind::LtU, V_T4, V_T5);
    b.guard_reject(V_T5);
    b.binop(V_T4, BinOpKind::Add, V_CUR, V_T2); // taint_ptr
    b.store(V_T4, MemWidth::U64, V_SCRATCH, S_TAINT_PTR);

    // ---- ELF64 Header Checks ----
    b.load(V_CUR, MemWidth::U64, V_SCRATCH, S_IMG_PTR);
    b.load(V_T1, MemWidth::U64, V_SCRATCH, S_IMG_LEN);
    // img_len >= 64 + 4*56 = 288
    b.binop(V_T2, BinOpKind::LtU, V_T1, 288u64);
    b.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    b.guard_reject(V_T2);
    // e_ident[0..4] == "\x7fELF" (0x464C457F LE)
    b.load(V_T2, MemWidth::U32, V_CUR, 0);
    b.binop(V_T3, BinOpKind::Eq, V_T2, 0x464C_457Fu64);
    b.guard_reject(V_T3);
    // EI_CLASS=2, EI_DATA=1, EI_VERSION=1
    b.load(V_T2, MemWidth::U8, V_CUR, 4);
    b.binop(V_T3, BinOpKind::Eq, V_T2, 2u64);
    b.guard_reject(V_T3);
    b.load(V_T2, MemWidth::U8, V_CUR, 5);
    b.binop(V_T3, BinOpKind::Eq, V_T2, 1u64);
    b.guard_reject(V_T3);
    // e_type == ET_EXEC (2), e_machine == EM_AARCH64 (0xB7)
    b.load(V_T2, MemWidth::U32, V_CUR, 16);
    b.binop(
        V_T3,
        BinOpKind::Eq,
        V_T2,
        u64::from(ET_EXEC) | (u64::from(EM_AARCH64) << 16),
    );
    b.guard_reject(V_T3);
    // e_phoff == 64
    b.load(V_T2, MemWidth::U64, V_CUR, 32);
    b.binop(V_T3, BinOpKind::Eq, V_T2, 64u64);
    b.guard_reject(V_T3);
    // e_phentsize == 56, e_phnum == 4
    b.load(V_T2, MemWidth::U32, V_CUR, 54);
    b.binop(V_T3, BinOpKind::Eq, V_T2, 56u64 | (4u64 << 16));
    b.guard_reject(V_T3);
    // e_shnum == 0
    b.load(V_T2, MemWidth::U32, V_CUR, 60);
    b.binop(V_T3, BinOpKind::And, V_T2, 0xFFFFu64);
    b.binop(V_T3, BinOpKind::Eq, V_T3, 0u64);
    b.guard_reject(V_T3);

    // ---- Loop 1: 4 Program Headers (W^X, p_align == 0x10000, zero PT_INTERP/PT_DYNAMIC, NX GNU_STACK) ----
    b.store(0u64, MemWidth::U64, V_SCRATCH, S_LOAD_COUNT);
    b.store(0u64, MemWidth::U64, V_SCRATCH, S_SAW_STACK);
    b.store(0u64, MemWidth::U64, V_SCRATCH, S_TEXT_PTR);
    b.store(0u64, MemWidth::U64, V_SCRATCH, S_TEXT_LEN);
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 64u64); // phdr[0]
    b.let_const(V_W, 4); // remaining phdrs
    {
        let mut body = IrBuilder::new();
        body.load(V_T1, MemWidth::U32, V_CUR, 0); // p_type
        body.load(V_T2, MemWidth::U32, V_CUR, 4); // p_flags
        // Check if PT_LOAD (1)
        body.binop(V_T3, BinOpKind::Eq, V_T1, u64::from(PT_LOAD));
        let mut is_load = IrBuilder::new();
        // W^X: (p_flags & (PF_W | PF_X)) != (PF_W | PF_X)
        is_load.binop(V_T4, BinOpKind::And, V_T2, u64::from(PF_W | PF_X));
        is_load.binop(V_T4, BinOpKind::Eq, V_T4, u64::from(PF_W | PF_X));
        is_load.binop(V_T4, BinOpKind::Eq, V_T4, 0u64);
        is_load.guard_reject(V_T4);
        // p_align == 0x10000 (64 KiB!)
        is_load.load(V_T4, MemWidth::U64, V_CUR, 48);
        is_load.binop(V_T5, BinOpKind::Eq, V_T4, ELF64_PAGE_ALIGN);
        is_load.guard_reject(V_T5);
        // Bounds: p_offset + p_filesz <= img_len
        is_load.load(V_T4, MemWidth::U64, V_CUR, 8); // p_offset
        is_load.load(V_T5, MemWidth::U64, V_CUR, 32); // p_filesz
        is_load.load(V_T6, MemWidth::U64, V_SCRATCH, S_IMG_LEN);
        is_load.binop(V_T7, BinOpKind::Add, V_T4, V_T5);
        is_load.binop(V_T8, BinOpKind::Add, V_T6, 1u64);
        is_load.binop(V_T8, BinOpKind::LtU, V_T7, V_T8);
        is_load.guard_reject(V_T8);

        // Distinguish LOAD 0 (R @ 0x400000), LOAD 1 (RX -> record text_ptr/text_len), LOAD 2 (RW)
        is_load.load(V_T6, MemWidth::U64, V_SCRATCH, S_LOAD_COUNT);
        // If load_count == 0 -> p_flags == PF_R && p_vaddr == 0x400000
        let mut chk_l0 = IrBuilder::new();
        chk_l0.binop(V_T7, BinOpKind::Eq, V_T2, u64::from(PF_R));
        chk_l0.guard_reject(V_T7);
        chk_l0.load(V_T7, MemWidth::U64, V_CUR, 16);
        chk_l0.binop(V_T8, BinOpKind::Eq, V_T7, ELF64_BASE_VADDR);
        chk_l0.guard_reject(V_T8);
        // Else check load_count == 1 vs 2
        let mut chk_l12 = IrBuilder::new();
        chk_l12.binop(V_T7, BinOpKind::Eq, V_T6, 1u64);
        let mut chk_l1 = IrBuilder::new();
        chk_l1.binop(V_T8, BinOpKind::Eq, V_T2, u64::from(PF_R | PF_X));
        chk_l1.guard_reject(V_T8);
        // p_filesz > 0 && p_filesz % 4 == 0
        chk_l1.binop(V_T8, BinOpKind::LtU, 0u64, V_T5);
        chk_l1.guard_reject(V_T8);
        chk_l1.binop(V_T8, BinOpKind::And, V_T5, 3u64);
        chk_l1.binop(V_T8, BinOpKind::Eq, V_T8, 0u64);
        chk_l1.guard_reject(V_T8);
        chk_l1.load(V_T8, MemWidth::U64, V_SCRATCH, S_IMG_PTR);
        chk_l1.binop(V_T8, BinOpKind::Add, V_T8, V_T4);
        chk_l1.store(V_T8, MemWidth::U64, V_SCRATCH, S_TEXT_PTR);
        chk_l1.store(V_T5, MemWidth::U64, V_SCRATCH, S_TEXT_LEN);
        let mut chk_l2 = IrBuilder::new();
        chk_l2.binop(V_T8, BinOpKind::Eq, V_T2, u64::from(PF_R | PF_W));
        chk_l2.guard_reject(V_T8);
        chk_l12.if_zero(V_T7, chk_l2.build(), chk_l1.build());
        is_load.if_zero(V_T6, chk_l0.build(), chk_l12.build());

        is_load.binop(V_T6, BinOpKind::Add, V_T6, 1u64);
        is_load.store(V_T6, MemWidth::U64, V_SCRATCH, S_LOAD_COUNT);

        // Else must be PT_GNU_STACK (0x6474e551) with NX ((p_flags & PF_X) == 0)!
        // (Any PT_INTERP=3 or PT_DYNAMIC=2 fails here -> VM_REJECT!)
        let mut not_load = IrBuilder::new();
        not_load.binop(V_T4, BinOpKind::Eq, V_T1, u64::from(PT_GNU_STACK));
        not_load.guard_reject(V_T4);
        not_load.binop(V_T4, BinOpKind::And, V_T2, u64::from(PF_X));
        not_load.binop(V_T4, BinOpKind::Eq, V_T4, 0u64);
        not_load.guard_reject(V_T4);
        not_load.store(1u64, MemWidth::U64, V_SCRATCH, S_SAW_STACK);

        body.if_zero(V_T3, not_load.build(), is_load.build());
        body.binop(V_CUR, BinOpKind::Add, V_CUR, 56u64);
        body.binop(V_W, BinOpKind::Sub, V_W, 1u64);
        b.while_nz(V_W, LoopInvHol::named("karm64_phdr_loop"), body.build());
    }
    // Require exactly 3 PT_LOAD + 1 NX PT_GNU_STACK
    b.load(V_T1, MemWidth::U64, V_SCRATCH, S_LOAD_COUNT);
    b.binop(V_T2, BinOpKind::Eq, V_T1, 3u64);
    b.guard_reject(V_T2);
    b.load(V_T1, MemWidth::U64, V_SCRATCH, S_SAW_STACK);
    b.binop(V_T2, BinOpKind::Eq, V_T1, 1u64);
    b.guard_reject(V_T2);

    // ---- Loop 2: Full-Image 128-bit Rolling Digest (Rejects Any 1-Byte ELF64 Tamper!) ----
    b.load(V_CUR, MemWidth::U64, V_SCRATCH, S_IMG_PTR);
    b.load(V_W, MemWidth::U64, V_SCRATCH, S_IMG_LEN);
    b.let_const(V_ACC1, MIX_A_INIT);
    b.let_const(V_ACC2, MIX_B_INIT);
    {
        let mut body = IrBuilder::new();
        body.load(V_T1, MemWidth::U8, V_CUR, 0);
        body.binop(V_ACC1, BinOpKind::Xor, V_ACC1, V_T1);
        body.binop(V_ACC1, BinOpKind::Mul, V_ACC1, MIX_A_PRIME);
        body.binop(V_ACC2, BinOpKind::Mul, V_ACC2, MIX_B_MULT);
        body.binop(V_ACC2, BinOpKind::Add, V_ACC2, V_T1);
        body.binop(V_ACC2, BinOpKind::Add, V_ACC2, 1u64);
        body.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
        body.binop(V_W, BinOpKind::Sub, V_W, 1u64);
        b.while_nz(V_W, LoopInvHol::named("karm64_img_hash_loop"), body.build());
    }
    b.store(V_ACC1, MemWidth::U64, V_SCRATCH, S_MIX_A);
    b.store(V_ACC2, MemWidth::U64, V_SCRATCH, S_MIX_B);

    // Verify computed (mix_a, mix_b) against `block_map` header & extract flags/text consistency!
    b.load(V_CUR, MemWidth::U64, V_SCRATCH, S_MAP_PTR);
    b.load(V_T1, MemWidth::U32, V_CUR, 0); // map_flags
    b.store(V_T1, MemWidth::U64, V_SCRATCH, S_MAP_FLAGS);
    b.load(V_T2, MemWidth::U32, V_CUR, 4); // map.code_start_off
    b.load(V_T3, MemWidth::U32, V_CUR, 8); // map.code_len_bytes
    b.load(V_T4, MemWidth::U64, V_SCRATCH, S_IMG_PTR);
    b.binop(V_T2, BinOpKind::Add, V_T4, V_T2);
    b.load(V_T5, MemWidth::U64, V_SCRATCH, S_TEXT_PTR);
    b.binop(V_T6, BinOpKind::Eq, V_T2, V_T5);
    b.guard_reject(V_T6);
    b.load(V_T5, MemWidth::U64, V_SCRATCH, S_TEXT_LEN);
    b.binop(V_T6, BinOpKind::Eq, V_T3, V_T5);
    b.guard_reject(V_T6);
    b.load(V_T2, MemWidth::U64, V_CUR, 16); // expected mix_a
    b.binop(V_T3, BinOpKind::Eq, V_T2, V_ACC1);
    b.guard_reject(V_T3);
    b.load(V_T2, MemWidth::U64, V_CUR, 24); // expected mix_b
    b.binop(V_T3, BinOpKind::Eq, V_T2, V_ACC2);
    b.guard_reject(V_T3);

    // Initialize CT taint state & durability tracker before Loop 3!
    b.load(V_CUR, MemWidth::U64, V_SCRATCH, S_TAINT_PTR);
    b.load(V_T1, MemWidth::U32, V_CUR, 0); // init_reg_secret_mask
    b.binop(V_T1, BinOpKind::And, V_T1, 0x7FFF_FFFFu64); // bit 31 (SP/XZR) always Public!
    b.store(V_T1, MemWidth::U64, V_SCRATCH, S_REG_TAINT);
    b.load(V_T1, MemWidth::U32, V_CUR, 4); // init_stack_secret_mask
    b.store(V_T1, MemWidth::U64, V_SCRATCH, S_STACK_TAINT);
    b.store(0u64, MemWidth::U64, V_SCRATCH, S_FLAGS_TAINT);
    b.store(0u64, MemWidth::U64, V_SCRATCH, S_HEAP_TAINT);
    b.load(V_T1, MemWidth::U32, V_CUR, 8); // ct_slice_start_off
    b.load(V_T2, MemWidth::U32, V_CUR, 12); // ct_slice_len_bytes
    b.load(V_T3, MemWidth::U64, V_SCRATCH, S_TEXT_PTR);
    b.binop(V_T4, BinOpKind::Add, V_T3, V_T1);
    b.binop(V_T5, BinOpKind::Add, V_T4, V_T2);
    b.store(V_T4, MemWidth::U64, V_SCRATCH, S_CT_START_PTR);
    b.store(V_T5, MemWidth::U64, V_SCRATCH, S_CT_END_PTR);
    b.store(0xFFFFu64, MemWidth::U64, V_SCRATCH, S_LAST_X8_NR);
    b.store(0u64, MemWidth::U64, V_SCRATCH, S_DUR_STATE);

    // ---- Loop 3: Single-Pass O(n_instrs) 58-Op ARM64 Decoder + x18 Ban +
    //              UDIV/SDIV Trap Guards + PosixDisk Syscall Order + CT Taint! ----
    b.load(V_CUR, MemWidth::U64, V_SCRATCH, S_TEXT_PTR);
    b.load(V_END, MemWidth::U64, V_SCRATCH, S_TEXT_LEN);
    b.binop(V_END, BinOpKind::Add, V_CUR, V_END); // text_end
    b.binop(V_T8, BinOpKind::LtU, V_CUR, V_END); // loop cond
    {
        let mut body = IrBuilder::new();
        body.load(V_W, MemWidth::U32, V_CUR, 0);

        // `V_ACC1` = bitmask of GP register checks & instruction class flags:
        //   bit0 (0x01): matched in 58-op isa.hol table
        //   bit1 (0x02): check Rd != 18
        //   bit2 (0x04): check Rn != 18
        //   bit3 (0x08): check Rm != 18
        //   bit4 (0x10): check Ra/Rt2 != 18
        //   bit5 (0x20): is_udiv
        //   bit6 (0x40): is_sdiv
        //   bit7 (0x80): is_svc0
        // `V_ACC2` = CT class code:
        //   0 = CT pure / no GP write (NEON, B, BL, RET, DSB, CSDB)
        //   1 = CT GP-1 (MOVZ, MOVK, ADR, ADRP, UMOV_W_LANE -> Rd = Public/self)
        //   2 = CT GP-2 (ADD_IMM, SUB_IMM, UBFM, SBFM -> Rd = taint(Rn))
        //   3 = CT GP-2 flags (SUBS_IMM -> Rd = taint(Rn), flags = taint(Rn))
        //   4 = CT GP-3 (ORR, ADD, MUL, UMULH, AND, LSLV, LSRV, ASRV, RORV -> Rd = taint(Rn)|taint(Rm))
        //   5 = CT GP-3 self-zeroable (SUB_REG, EOR_REG -> 0 if Rn==Rm else taint(Rn)|taint(Rm))
        //   6 = CT GP-3 flags (SUBS_REG, ANDS_REG -> Rd,flags = taint(Rn)|taint(Rm))
        //   7 = CT GP-3 reads_flags (CSEL, CSINC -> Rd = taint(Rn)|taint(Rm)|flags)
        //   8 = CT GP-4 (MSUB -> Rd = taint(Rn)|taint(Rm)|taint(Ra))
        //   9 = MEM LOAD (LDRB/H/W/X, LDP_X_POST, LDR_Q -> base Rn MUST be Public!)
        //   10 = MEM STORE (STRB/H/W/X, STP_X_PRE, STR_Q -> base Rn MUST be Public; value MAY be Secret!)
        //   11 = B_COND (flags MUST be Public!)
        //   12 = CBZ_64 (Rd MUST be Public!)
        //   13 = VARLAT / INDIRECT CF (UDIV, SDIV, BR, BLR -> src regs MUST be Public!)
        //   14 = TRAP / SYSCALL (BRK, SVC_0 -> forbidden inside secret CT slice!)
        body.let_const(V_ACC1, 0);
        body.let_const(V_ACC2, 0);

        // Group 1: mask 0xFFE0_FC00 (21 ops: 15 GP-3reg + 6 NEON)
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFE0_FC00u64);
        body.let_const(V_T2, 0);
        // 1a. Pure GP-3reg (9 ops): ORR, ADD, MUL, UMULH, AND, LSLV, LSRV, ASRV, RORV
        for &m in &[
            0xAA00_0000u32,
            0x8B00_0000,
            0x9B00_7C00,
            0x9BC0_7C00,
            0x8A00_0000,
            0x9AC0_2000,
            0x9AC0_2400,
            0x9AC0_2800,
            0x9AC0_2C00,
        ] {
            acc_eq(&mut body, V_T1, m, V_T2, V_T3);
        }
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x0F); // matched + Rd,Rn,Rm
            hit.let_const(V_ACC2, 4);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 1b. Self-zeroable GP-3reg (2 ops): SUB_REG, EOR_REG
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0xCB00_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0xCA00_0000, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x0F);
            hit.let_const(V_ACC2, 5);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 1c. Flag-writing GP-3reg (2 ops): SUBS_REG, ANDS_REG
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0xEB00_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0xEA00_0000, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x0F);
            hit.let_const(V_ACC2, 6);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 1d. UDIV_64 & SDIV_64 (2 ops)
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x9AC0_0800u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x2F); // matched + Rd,Rn,Rm + is_udiv
            hit.let_const(V_ACC2, 13);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x9AC0_0C00u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x4F); // matched + Rd,Rn,Rm + is_sdiv
            hit.let_const(V_ACC2, 13);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 1e. NEON reg-reg (6 ops): ADD_4S, SUB_4S, MUL_4S, AND_16B, ORR_16B, EOR_16B
        body.let_const(V_T2, 0);
        for &m in &[
            0x4EA0_8400u32,
            0x6EA0_8400,
            0x4EA0_9C00,
            0x4E20_1C00,
            0x4EA0_1C00,
            0x6E20_1C00,
        ] {
            acc_eq(&mut body, V_T1, m, V_T2, V_T3);
        }
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x01); // matched, no GP regs
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 2: mask 0xFFC0_0000 (14 ops)
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFC0_0000u64);
        // 2a. UBFM_64, SBFM_64 (2 ops)
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0xD340_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0x9340_0000, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x07); // matched + Rd,Rn
            hit.let_const(V_ACC2, 2);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 2b. GP Loads (4 ops): LDRB/H/W/X
        body.let_const(V_T2, 0);
        for &m in &[0x3940_0000u32, 0x7940_0000, 0xB940_0000, 0xF940_0000] {
            acc_eq(&mut body, V_T1, m, V_T2, V_T3);
        }
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x07); // matched + Rt,Rn
            hit.let_const(V_ACC2, 9);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 2c. GP Stores (4 ops): STRB/H/W/X
        body.let_const(V_T2, 0);
        for &m in &[0x3900_0000u32, 0x7900_0000, 0xB900_0000, 0xF900_0000] {
            acc_eq(&mut body, V_T1, m, V_T2, V_T3);
        }
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x07); // matched + Rt,Rn
            hit.let_const(V_ACC2, 10);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 2d. STP_X_PRE, LDP_X_POST (2 ops)
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0xA980_0000u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x17); // matched + Rt,Rn,Rt2
            hit.let_const(V_ACC2, 10);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0xA8C0_0000u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x17); // matched + Rt,Rn,Rt2
            hit.let_const(V_ACC2, 9);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 2e. LDR_Q_UIMM, STR_Q_UIMM (2 ops; only Rn is GP)
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x3DC0_0000u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x05); // matched + Rn
            hit.let_const(V_ACC2, 9);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x3D80_0000u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x05); // matched + Rn
            hit.let_const(V_ACC2, 10);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 3: mask 0xFF80_0000 (5 ops)
        body.binop(V_T1, BinOpKind::And, V_W, 0xFF80_0000u64);
        // 3a. MOVZ_64 (also tracks MOVZ X8, #nr for PosixDisk durability!)
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0xD280_0000u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x03); // matched + Rd
            hit.let_const(V_ACC2, 1);
            // If Rd == 8 && hw == 0, record last_x8_nr = imm16
            hit.binop(V_T3, BinOpKind::And, V_W, 0x1Fu64);
            hit.binop(V_T3, BinOpKind::Eq, V_T3, 8u64);
            let mut rec_x8 = IrBuilder::new();
            rec_x8.binop(V_T4, BinOpKind::ShrU, V_W, 5u64);
            rec_x8.binop(V_T4, BinOpKind::And, V_T4, 0xFFFFu64);
            rec_x8.store(V_T4, MemWidth::U64, V_SCRATCH, S_LAST_X8_NR);
            hit.if_zero(V_T3, IrBuilder::new().build(), rec_x8.build());
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 3b. MOVK_64
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0xF280_0000u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x03);
            hit.let_const(V_ACC2, 1);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 3c. ADD_IMM_64, SUB_IMM_64
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0x9100_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0xD100_0000, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x07);
            hit.let_const(V_ACC2, 2);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        // 3d. SUBS_IMM_64
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0xF100_0000u64);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x07);
            hit.let_const(V_ACC2, 3);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 4: mask 0xFC00_0000 (2 ops: B, BL)
        body.binop(V_T1, BinOpKind::And, V_W, 0xFC00_0000u64);
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0x1400_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0x9400_0000, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x01);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 5: mask 0x9F00_0000 (2 ops: ADR, ADRP)
        body.binop(V_T1, BinOpKind::And, V_W, 0x9F00_0000u64);
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0x1000_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0x9000_0000, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x03);
            hit.let_const(V_ACC2, 1);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 6: mask 0xFFE0_0C00 (2 ops: CSEL_64, CSINC_64)
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFE0_0C00u64);
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0x9A80_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0x9A80_0400, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x0F);
            hit.let_const(V_ACC2, 7);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 7: mask 0xFFFF_FC1F (2 ops: BLR, BR)
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFFF_FC1Fu64);
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_T1, 0xD63F_0000, V_T2, V_T3);
        acc_eq(&mut body, V_T1, 0xD61F_0000, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x05); // Rn
            hit.let_const(V_ACC2, 13);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 8: exact 32-bit matches (4 ops: RET, DSB_ISH, CSDB, SVC_0)
        body.let_const(V_T2, 0);
        acc_eq(&mut body, V_W, 0xD65F_03C0, V_T2, V_T3);
        acc_eq(&mut body, V_W, 0xD503_3B9F, V_T2, V_T3);
        acc_eq(&mut body, V_W, 0xD503_229F, V_T2, V_T3);
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x01);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T2, BinOpKind::Eq, V_W, 0xD400_0001u64); // SVC_0
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x81); // matched + is_svc0
            hit.let_const(V_ACC2, 14);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // Group 9: remaining 6 unique masks (MSUB_64, B_COND, CBZ_64, DUP_4S_GP, UMOV_W_LANE, BRK)
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFE0_8000u64);
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x9B00_8000u64); // MSUB_64
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x1F); // Rd,Rn,Rm,Ra
            hit.let_const(V_ACC2, 8);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T1, BinOpKind::And, V_W, 0xFF00_0010u64);
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x5400_0000u64); // B_COND
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x01);
            hit.let_const(V_ACC2, 11);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T1, BinOpKind::And, V_W, 0xFF00_0000u64);
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0xB400_0000u64); // CBZ_64
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x03); // Rd
            hit.let_const(V_ACC2, 12);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFFF_FC00u64);
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x4E04_0C00u64); // DUP_4S_GP
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x05); // Rn
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFE7_FC00u64);
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0x0E04_3C00u64); // UMOV_W_LANE
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x03); // Rd
            hit.let_const(V_ACC2, 1);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }
        body.binop(V_T1, BinOpKind::And, V_W, 0xFFE0_001Fu64);
        body.binop(V_T2, BinOpKind::Eq, V_T1, 0xD420_0000u64); // BRK
        {
            let mut hit = IrBuilder::new();
            hit.let_const(V_ACC1, 0x01);
            hit.let_const(V_ACC2, 14);
            body.if_zero(V_T2, IrBuilder::new().build(), hit.build());
        }

        // ---- Enforce 58-op ISA subset membership (NC2a!) ----
        body.binop(V_T1, BinOpKind::And, V_ACC1, 0x01u64);
        body.guard_reject(V_T1);

        // ---- Enforce global `x18` ban on all active GP register fields (NC2b!) ----
        body.binop(V_T1, BinOpKind::And, V_ACC1, 0x02u64);
        {
            let mut chk = IrBuilder::new();
            chk.binop(V_T2, BinOpKind::And, V_W, 0x1Fu64);
            emit_forbid_x18(&mut chk, V_T2, V_T3);
            body.if_zero(V_T1, IrBuilder::new().build(), chk.build());
        }
        body.binop(V_T1, BinOpKind::And, V_ACC1, 0x04u64);
        {
            let mut chk = IrBuilder::new();
            chk.binop(V_T2, BinOpKind::ShrU, V_W, 5u64);
            chk.binop(V_T2, BinOpKind::And, V_T2, 0x1Fu64);
            emit_forbid_x18(&mut chk, V_T2, V_T3);
            body.if_zero(V_T1, IrBuilder::new().build(), chk.build());
        }
        body.binop(V_T1, BinOpKind::And, V_ACC1, 0x08u64);
        {
            let mut chk = IrBuilder::new();
            chk.binop(V_T2, BinOpKind::ShrU, V_W, 16u64);
            chk.binop(V_T2, BinOpKind::And, V_T2, 0x1Fu64);
            emit_forbid_x18(&mut chk, V_T2, V_T3);
            body.if_zero(V_T1, IrBuilder::new().build(), chk.build());
        }
        body.binop(V_T1, BinOpKind::And, V_ACC1, 0x10u64);
        {
            let mut chk = IrBuilder::new();
            chk.binop(V_T2, BinOpKind::ShrU, V_W, 10u64);
            chk.binop(V_T2, BinOpKind::And, V_T2, 0x1Fu64);
            emit_forbid_x18(&mut chk, V_T2, V_T3);
            body.if_zero(V_T1, IrBuilder::new().build(), chk.build());
        }

        // ---- Enforce UDIV / SDIV trap-guard parity when `require_div_guards` is set (NC3!) ----
        body.load(V_T1, MemWidth::U64, V_SCRATCH, S_MAP_FLAGS);
        body.binop(V_T1, BinOpKind::And, V_T1, u64::from(MAP_FLAG_REQUIRE_DIV_GUARDS));
        {
            let mut div_chk = IrBuilder::new();
            // UDIV_64 guard: `[pc-12] == CBZ rm, +2`, `[pc-8] == B +2`, `[pc-4] == BRK`
            div_chk.binop(V_T2, BinOpKind::And, V_ACC1, 0x20u64);
            {
                let mut uchk = IrBuilder::new();
                uchk.load(V_T3, MemWidth::U64, V_SCRATCH, S_TEXT_PTR);
                uchk.binop(V_T4, BinOpKind::Sub, V_CUR, V_T3);
                uchk.binop(V_T5, BinOpKind::LtU, V_T4, 12u64);
                uchk.binop(V_T5, BinOpKind::Eq, V_T5, 0u64);
                uchk.guard_reject(V_T5);
                // Rm of UDIV
                uchk.binop(V_T3, BinOpKind::ShrU, V_W, 16u64);
                uchk.binop(V_T3, BinOpKind::And, V_T3, 0x1Fu64);
                // expected CBZ rm, +2: 0xB400_0040 | rm
                uchk.binop(V_T4, BinOpKind::Or, V_T3, 0xB400_0040u64);
                uchk.binop(V_T5, BinOpKind::Sub, V_CUR, 12u64);
                uchk.load(V_T6, MemWidth::U32, V_T5, 0);
                uchk.binop(V_T6, BinOpKind::Eq, V_T6, V_T4);
                uchk.guard_reject(V_T6);
                // [pc-8] == B +2 (0x1400_0002)
                uchk.load(V_T6, MemWidth::U32, V_T5, 4);
                uchk.binop(V_T6, BinOpKind::Eq, V_T6, 0x1400_0002u64);
                uchk.guard_reject(V_T6);
                // [pc-4] is BRK ((w & 0xFFE0001F) == 0xD4200000)
                uchk.load(V_T6, MemWidth::U32, V_T5, 8);
                uchk.binop(V_T6, BinOpKind::And, V_T6, 0xFFE0_001Fu64);
                uchk.binop(V_T6, BinOpKind::Eq, V_T6, 0xD420_0000u64);
                uchk.guard_reject(V_T6);
                div_chk.if_zero(V_T2, IrBuilder::new().build(), uchk.build());
            }
            // SDIV_64 guard: `[pc-48] == CBZ rm, +11`, `[pc-12] == B.EQ +2`, `[pc-8] == B +2`, `[pc-4] == BRK`
            div_chk.binop(V_T2, BinOpKind::And, V_ACC1, 0x40u64);
            {
                let mut schk = IrBuilder::new();
                schk.load(V_T3, MemWidth::U64, V_SCRATCH, S_TEXT_PTR);
                schk.binop(V_T4, BinOpKind::Sub, V_CUR, V_T3);
                schk.binop(V_T5, BinOpKind::LtU, V_T4, 48u64);
                schk.binop(V_T5, BinOpKind::Eq, V_T5, 0u64);
                schk.guard_reject(V_T5);
                schk.binop(V_T3, BinOpKind::ShrU, V_W, 16u64);
                schk.binop(V_T3, BinOpKind::And, V_T3, 0x1Fu64);
                // expected CBZ rm, +11: 0xB400_0000 | (11 << 5) | rm = 0xB400_0160 | rm
                schk.binop(V_T4, BinOpKind::Or, V_T3, 0xB400_0160u64);
                schk.binop(V_T5, BinOpKind::Sub, V_CUR, 48u64);
                schk.load(V_T6, MemWidth::U32, V_T5, 0);
                schk.binop(V_T6, BinOpKind::Eq, V_T6, V_T4);
                schk.guard_reject(V_T6);
                // [pc-12] == B.EQ +2 (0x5400_0040), [pc-8] == B +2, [pc-4] == BRK
                schk.binop(V_T5, BinOpKind::Sub, V_CUR, 12u64);
                schk.load(V_T6, MemWidth::U32, V_T5, 0);
                schk.binop(V_T6, BinOpKind::Eq, V_T6, 0x5400_0040u64);
                schk.guard_reject(V_T6);
                schk.load(V_T6, MemWidth::U32, V_T5, 4);
                schk.binop(V_T6, BinOpKind::Eq, V_T6, 0x1400_0002u64);
                schk.guard_reject(V_T6);
                schk.load(V_T6, MemWidth::U32, V_T5, 8);
                schk.binop(V_T6, BinOpKind::And, V_T6, 0xFFE0_001Fu64);
                schk.binop(V_T6, BinOpKind::Eq, V_T6, 0xD420_0000u64);
                schk.guard_reject(V_T6);
                div_chk.if_zero(V_T2, IrBuilder::new().build(), schk.build());
            }
            body.if_zero(V_T1, IrBuilder::new().build(), div_chk.build());
        }

        // ---- Track PosixDisk Durability Syscall Sequence on SVC_0 (NC5!) ----
        body.binop(V_T1, BinOpKind::And, V_ACC1, 0x80u64);
        {
            let mut sys_chk = IrBuilder::new();
            sys_chk.load(V_T2, MemWidth::U64, V_SCRATCH, S_LAST_X8_NR);
            // Verify syscall nr is inside the 20-entry `linux_arm64/syscalls.hol` table!
            sys_chk.let_const(V_T3, 0);
            for &nr in &[
                24u32, 34, 35, 38, 56, 57, 59, 61, 62, 63, 64, 80, 82, 94, 134, 215, 220, 221,
                222, 260,
            ] {
                acc_eq(&mut sys_chk, V_T2, nr, V_T3, V_T4);
            }
            sys_chk.guard_reject(V_T3);
            // Durability state transitions:
            //   bit0 (0x01): openat(56)
            //   bit1 (0x02): write(64)
            //   bit2 (0x04): fsync(82) after write -> fsync(tmp)
            //   bit3 (0x08): renameat(38) after fsync(tmp)
            //   bit4 (0x10): fsync(82) after renameat -> fsync(dir)
            sys_chk.load(V_T3, MemWidth::U64, V_SCRATCH, S_DUR_STATE);
            sys_chk.binop(V_T4, BinOpKind::Eq, V_T2, 56u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T3, BinOpKind::Or, V_T3, 0x01u64);
                sys_chk.if_zero(V_T4, IrBuilder::new().build(), h.build());
            }
            sys_chk.binop(V_T4, BinOpKind::Eq, V_T2, 64u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T5, BinOpKind::And, V_T3, 0x01u64);
                let mut h2 = IrBuilder::new();
                h2.binop(V_T3, BinOpKind::Or, V_T3, 0x02u64);
                h.if_zero(V_T5, IrBuilder::new().build(), h2.build());
                sys_chk.if_zero(V_T4, IrBuilder::new().build(), h.build());
            }
            sys_chk.binop(V_T4, BinOpKind::Eq, V_T2, 82u64); // fsync
            {
                let mut h = IrBuilder::new();
                // If bit3 (renameat) already set -> set bit4 (fsync(dir))!
                h.binop(V_T5, BinOpKind::And, V_T3, 0x08u64);
                let mut set_dir = IrBuilder::new();
                set_dir.binop(V_T3, BinOpKind::Or, V_T3, 0x10u64);
                let mut chk_tmp = IrBuilder::new();
                // Else if bit1 (write) set -> set bit2 (fsync(tmp))!
                chk_tmp.binop(V_T6, BinOpKind::And, V_T3, 0x02u64);
                let mut set_tmp = IrBuilder::new();
                set_tmp.binop(V_T3, BinOpKind::Or, V_T3, 0x04u64);
                chk_tmp.if_zero(V_T6, IrBuilder::new().build(), set_tmp.build());
                h.if_zero(V_T5, chk_tmp.build(), set_dir.build());
                sys_chk.if_zero(V_T4, IrBuilder::new().build(), h.build());
            }
            sys_chk.binop(V_T4, BinOpKind::Eq, V_T2, 38u64); // renameat
            {
                let mut h = IrBuilder::new();
                // Requires fsync(tmp) (bit2) already completed!
                h.binop(V_T5, BinOpKind::And, V_T3, 0x04u64);
                let mut set_ren = IrBuilder::new();
                set_ren.binop(V_T3, BinOpKind::Or, V_T3, 0x08u64);
                h.if_zero(V_T5, IrBuilder::new().build(), set_ren.build());
                sys_chk.if_zero(V_T4, IrBuilder::new().build(), h.build());
            }
            sys_chk.store(V_T3, MemWidth::U64, V_SCRATCH, S_DUR_STATE);
            body.if_zero(V_T1, IrBuilder::new().build(), sys_chk.build());
        }

        // ---- Address-vs-Value `ct_taint_check` When Inside Verified CT Slice (NC4!) ----
        body.load(V_T1, MemWidth::U64, V_SCRATCH, S_MAP_FLAGS);
        body.binop(V_T1, BinOpKind::And, V_T1, u64::from(MAP_FLAG_REQUIRE_CT));
        body.load(V_T2, MemWidth::U64, V_SCRATCH, S_CT_START_PTR);
        body.load(V_T3, MemWidth::U64, V_SCRATCH, S_CT_END_PTR);
        // in_ct = (require_ct != 0) && (cur >= ct_start) && (cur < ct_end)
        body.binop(V_T4, BinOpKind::LtU, V_CUR, V_T2);
        body.binop(V_T4, BinOpKind::Eq, V_T4, 0u64); // cur >= ct_start
        body.binop(V_T5, BinOpKind::LtU, V_CUR, V_T3); // cur < ct_end
        body.binop(V_T1, BinOpKind::And, V_T1, V_T4);
        body.binop(V_T1, BinOpKind::And, V_T1, V_T5);
        {
            let mut ct = IrBuilder::new();
            // Extract register fields: V_T2 = Rd, V_T3 = Rn, V_T4 = Rm, V_T5 = reg_taint
            ct.binop(V_T2, BinOpKind::And, V_W, 0x1Fu64);
            ct.binop(V_T3, BinOpKind::ShrU, V_W, 5u64);
            ct.binop(V_T3, BinOpKind::And, V_T3, 0x1Fu64);
            ct.binop(V_T4, BinOpKind::ShrU, V_W, 16u64);
            ct.binop(V_T4, BinOpKind::And, V_T4, 0x1Fu64);
            ct.load(V_T5, MemWidth::U64, V_SCRATCH, S_REG_TAINT);

            // Compute single-bit taints: t_rn in V_T6, t_rm in V_T7
            ct.binop(V_T6, BinOpKind::ShrU, V_T5, V_T3);
            ct.binop(V_T6, BinOpKind::And, V_T6, 1u64);
            ct.binop(V_T7, BinOpKind::ShrU, V_T5, V_T4);
            ct.binop(V_T7, BinOpKind::And, V_T7, 1u64);

            // Helper closure for updating bit `Rd` (V_T2) of `reg_taint` (V_T5) to `val_bit` (`0` or `1`)
            let emit_set_rd_taint = |ib: &mut IrBuilder, val_bit: VarId| {
                // Only write bits 0..30 (bit 31 SP/XZR stays Public 0)
                ib.binop(V_T1, BinOpKind::Shl, 1u64, V_T2);
                ib.binop(V_T1, BinOpKind::Xor, V_T1, u64::MAX);
                ib.binop(V_T5, BinOpKind::And, V_T5, V_T1);
                ib.binop(V_T1, BinOpKind::Shl, val_bit, V_T2);
                ib.binop(V_T5, BinOpKind::Or, V_T5, V_T1);
                ib.binop(V_T5, BinOpKind::And, V_T5, 0x7FFF_FFFFu64);
                ib.store(V_T5, MemWidth::U64, V_SCRATCH, S_REG_TAINT);
            };

            // Class 1: MOVZ/MOVK/ADR/ADRP/UMOV -> Rd = Public (0)
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 1u64);
            {
                let mut h = IrBuilder::new();
                h.let_const(V_T8, 0);
                emit_set_rd_taint(&mut h, V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 2: ADD_IMM/SUB_IMM/UBFM/SBFM -> Rd = t_rn
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 2u64);
            {
                let mut h = IrBuilder::new();
                emit_set_rd_taint(&mut h, V_T6);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 3: SUBS_IMM -> Rd = t_rn, flags_taint = t_rn
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 3u64);
            {
                let mut h = IrBuilder::new();
                h.store(V_T6, MemWidth::U64, V_SCRATCH, S_FLAGS_TAINT);
                emit_set_rd_taint(&mut h, V_T6);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 4: GP-3reg ALU/shift -> Rd = t_rn | t_rm
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 4u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::Or, V_T6, V_T7);
                emit_set_rd_taint(&mut h, V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 5: Self-zeroable SUB_REG/EOR_REG -> 0 if Rn==Rm else t_rn | t_rm
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 5u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::Or, V_T6, V_T7);
                h.binop(V_T1, BinOpKind::Eq, V_T3, V_T4);
                let mut z = IrBuilder::new();
                z.let_const(V_T8, 0);
                h.if_zero(V_T1, IrBuilder::new().build(), z.build());
                emit_set_rd_taint(&mut h, V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 6: SUBS_REG/ANDS_REG -> Rd = flags = t_rn | t_rm
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 6u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::Or, V_T6, V_T7);
                h.store(V_T8, MemWidth::U64, V_SCRATCH, S_FLAGS_TAINT);
                emit_set_rd_taint(&mut h, V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 7: CSEL/CSINC -> Rd = t_rn | t_rm | flags_taint (branchless secret select!)
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 7u64);
            {
                let mut h = IrBuilder::new();
                h.load(V_T8, MemWidth::U64, V_SCRATCH, S_FLAGS_TAINT);
                h.binop(V_T8, BinOpKind::Or, V_T8, V_T6);
                h.binop(V_T8, BinOpKind::Or, V_T8, V_T7);
                emit_set_rd_taint(&mut h, V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 8: MSUB -> Rd = t_rn | t_rm | t_ra
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 8u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::ShrU, V_W, 10u64);
                h.binop(V_T8, BinOpKind::And, V_T8, 0x1Fu64);
                h.binop(V_T8, BinOpKind::ShrU, V_T5, V_T8);
                h.binop(V_T8, BinOpKind::And, V_T8, 1u64);
                h.binop(V_T8, BinOpKind::Or, V_T8, V_T6);
                h.binop(V_T8, BinOpKind::Or, V_T8, V_T7);
                emit_set_rd_taint(&mut h, V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 9: MEM LOAD -> base Rn MUST be Public (t_rn == 0), else REJECT (`sbox[secret]`)!
            // If Rn == SP (31), load slot taint from stack_taint; else load heap_taint!
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 9u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::Eq, V_T6, 0u64);
                h.guard_reject(V_T8);
                h.binop(V_T1, BinOpKind::Eq, V_T3, 31u64); // Rn == SP?
                let mut sp_ld = IrBuilder::new();
                sp_ld.binop(V_T8, BinOpKind::ShrU, V_W, 10u64);
                sp_ld.binop(V_T8, BinOpKind::And, V_T8, 31u64); // slot idx 0..31
                sp_ld.load(V_T1, MemWidth::U64, V_SCRATCH, S_STACK_TAINT);
                sp_ld.binop(V_T8, BinOpKind::ShrU, V_T1, V_T8);
                sp_ld.binop(V_T8, BinOpKind::And, V_T8, 1u64);
                let mut heap_ld = IrBuilder::new();
                heap_ld.load(V_T8, MemWidth::U64, V_SCRATCH, S_HEAP_TAINT);
                h.if_zero(V_T1, heap_ld.build(), sp_ld.build());
                emit_set_rd_taint(&mut h, V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 10: MEM STORE -> base Rn MUST be Public (t_rn == 0), else REJECT!
            // Value Rt (Rd) MAY be Secret (allows SP stack spills; non-SP taints heap_taint)!
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 10u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::Eq, V_T6, 0u64);
                h.guard_reject(V_T8);
                // t_rt = (reg_taint >> Rd) & 1
                h.binop(V_T7, BinOpKind::ShrU, V_T5, V_T2);
                h.binop(V_T7, BinOpKind::And, V_T7, 1u64);
                h.binop(V_T1, BinOpKind::Eq, V_T3, 31u64); // Rn == SP?
                let mut sp_st = IrBuilder::new();
                sp_st.binop(V_T8, BinOpKind::ShrU, V_W, 10u64);
                sp_st.binop(V_T8, BinOpKind::And, V_T8, 31u64);
                sp_st.load(V_T1, MemWidth::U64, V_SCRATCH, S_STACK_TAINT);
                sp_st.binop(V_T6, BinOpKind::Shl, 1u64, V_T8);
                sp_st.binop(V_T6, BinOpKind::Xor, V_T6, u64::MAX);
                sp_st.binop(V_T1, BinOpKind::And, V_T1, V_T6);
                sp_st.binop(V_T6, BinOpKind::Shl, V_T7, V_T8);
                sp_st.binop(V_T1, BinOpKind::Or, V_T1, V_T6);
                sp_st.store(V_T1, MemWidth::U64, V_SCRATCH, S_STACK_TAINT);
                let mut heap_st = IrBuilder::new();
                heap_st.load(V_T1, MemWidth::U64, V_SCRATCH, S_HEAP_TAINT);
                heap_st.binop(V_T1, BinOpKind::Or, V_T1, V_T7);
                heap_st.store(V_T1, MemWidth::U64, V_SCRATCH, S_HEAP_TAINT);
                h.if_zero(V_T1, heap_st.build(), sp_st.build());
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 11: B_COND -> flags_taint MUST be 0 (Public!), else REJECT!
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 11u64);
            {
                let mut h = IrBuilder::new();
                h.load(V_T8, MemWidth::U64, V_SCRATCH, S_FLAGS_TAINT);
                h.binop(V_T8, BinOpKind::Eq, V_T8, 0u64);
                h.guard_reject(V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 12: CBZ_64 -> Rd taint MUST be 0 (Public!), else REJECT!
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 12u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::ShrU, V_T5, V_T2);
                h.binop(V_T8, BinOpKind::And, V_T8, 1u64);
                h.binop(V_T8, BinOpKind::Eq, V_T8, 0u64);
                h.guard_reject(V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 13: UDIV/SDIV/BR/BLR -> t_rn == 0 && t_rm == 0 (Public!), else REJECT!
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 13u64);
            {
                let mut h = IrBuilder::new();
                h.binop(V_T8, BinOpKind::Or, V_T6, V_T7);
                h.binop(V_T8, BinOpKind::Eq, V_T8, 0u64);
                h.guard_reject(V_T8);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }
            // Class 14: BRK/SVC_0 inside CT slice -> REJECT!
            ct.binop(V_T1, BinOpKind::Eq, V_ACC2, 14u64);
            {
                let mut h = IrBuilder::new();
                h.ret(ReturnCode::Reject);
                ct.if_zero(V_T1, IrBuilder::new().build(), h.build());
            }

            body.if_zero(V_T1, IrBuilder::new().build(), ct.build());
        }

        // Advance `cur += 4` and re-test `cur < text_end`
        body.binop(V_CUR, BinOpKind::Add, V_CUR, 4u64);
        body.binop(V_T8, BinOpKind::LtU, V_CUR, V_END);
        b.while_nz(V_T8, LoopInvHol::named("karm64_decode_ct_dur_loop"), body.build());
    }

    // Post-loop PosixDisk durability check: when `require_durability` is set,
    // require ALL 5 steps `openat -> write -> fsync(tmp) -> renameat -> fsync(dir)` (0x1F)!
    b.load(V_T1, MemWidth::U64, V_SCRATCH, S_MAP_FLAGS);
    b.binop(V_T1, BinOpKind::And, V_T1, u64::from(MAP_FLAG_REQUIRE_DURABILITY));
    {
        let mut dchk = IrBuilder::new();
        dchk.load(V_T2, MemWidth::U64, V_SCRATCH, S_DUR_STATE);
        dchk.binop(V_T3, BinOpKind::Eq, V_T2, 0x1Fu64);
        dchk.guard_reject(V_T3);
        b.if_zero(V_T1, IrBuilder::new().build(), dchk.build());
    }

    // ---- Loop 4: `block_map` Refinement Witness Validation ----
    b.load(V_CUR, MemWidth::U64, V_SCRATCH, S_MAP_PTR);
    b.load(V_T1, MemWidth::U64, V_SCRATCH, S_MAP_LEN);
    b.load(V_W, MemWidth::U64, V_SCRATCH, S_N_BLOCKS);
    // Require `map_len >= 32 + n_blocks * 16`
    b.binop(V_T2, BinOpKind::Mul, V_W, BLOCK_REC_LEN as u64);
    b.binop(V_T2, BinOpKind::Add, V_T2, BLOCK_MAP_HEADER_LEN as u64);
    b.binop(V_T3, BinOpKind::Add, V_T1, 1u64);
    b.binop(V_T3, BinOpKind::LtU, V_T2, V_T3);
    b.guard_reject(V_T3);
    b.binop(V_CUR, BinOpKind::Add, V_CUR, BLOCK_MAP_HEADER_LEN as u64);
    b.load(V_END, MemWidth::U64, V_SCRATCH, S_TEXT_LEN);
    {
        let mut body = IrBuilder::new();
        body.load(V_T1, MemWidth::U32, V_CUR, 0); // pc_off
        body.load(V_T2, MemWidth::U32, V_CUR, 4); // len_bytes
        body.load(V_T3, MemWidth::U32, V_CUR, 12); // exit_tag
        // 4-byte aligned pc_off & len_bytes
        body.binop(V_T4, BinOpKind::Or, V_T1, V_T2);
        body.binop(V_T4, BinOpKind::And, V_T4, 3u64);
        body.binop(V_T4, BinOpKind::Eq, V_T4, 0u64);
        body.guard_reject(V_T4);
        // pc_off + len_bytes <= text_len
        body.binop(V_T4, BinOpKind::Add, V_T1, V_T2);
        body.binop(V_T5, BinOpKind::Add, V_END, 1u64);
        body.binop(V_T5, BinOpKind::LtU, V_T4, V_T5);
        body.guard_reject(V_T5);
        // exit_tag <= 4
        body.binop(V_T4, BinOpKind::LtU, V_T3, 5u64);
        body.guard_reject(V_T4);
        body.binop(V_CUR, BinOpKind::Add, V_CUR, BLOCK_REC_LEN as u64);
        body.binop(V_W, BinOpKind::Sub, V_W, 1u64);
        b.while_nz(V_W, LoopInvHol::named("karm64_block_map_loop"), body.build());
    }

    // ========================================================================
    // Phase 3: Verified Corpus Claim-Tail + Image-Digest Binding -> `HALT 1`!
    // ========================================================================
    let mut tail_specs = Vec::with_capacity(corpus.len());
    let tail_off = OFF_PKG_START + shared_prefix.len() as u64;
    for (idx, case) in corpus.iter().enumerate() {
        let full_len = pkg_bytes[idx].len() as u64;
        let tail_bytes = &pkg_bytes[idx][shared_prefix.len()..];

        // Match BOTH computed ELF64 image digest `(mix_a, mix_b)` AND `cert_kind`!
        b.load(V_T1, MemWidth::U64, V_SCRATCH, S_MIX_A);
        b.binop(V_T2, BinOpKind::Eq, V_T1, case.img_mix_a);
        b.load(V_T1, MemWidth::U64, V_SCRATCH, S_MIX_B);
        b.binop(V_T3, BinOpKind::Eq, V_T1, case.img_mix_b);
        b.binop(V_T2, BinOpKind::And, V_T2, V_T3);
        b.load(V_T1, MemWidth::U64, V_SCRATCH, S_CERT_KIND);
        b.binop(V_T3, BinOpKind::Eq, V_T1, u64::from(case.cert_kind));
        b.binop(V_T2, BinOpKind::And, V_T2, V_T3);

        let mut match_br = IrBuilder::new();
        // Reload `claim_len` directly from RO header `[0 + 128]` and guard `== full_len`
        // so `soundness.rs` derives `len(pkg) == full_len` directly from `inv_ro_eq`!
        match_br.let_const(V_T1, 0);
        match_br.load(V_T1, MemWidth::U32, V_T1, OFF_CLAIM_LEN);
        match_br.binop(V_T3, BinOpKind::Eq, V_T1, full_len);
        match_br.guard_reject(V_T3);
        let spec = emit_check_bytes_exact_chunked(
            &mut match_br,
            V_CUR,
            tail_off,
            tail_bytes,
            V_T1,
            V_T3,
            ReturnCode::Reject,
        );
        match_br.ret(ReturnCode::Accept);
        tail_specs.push((idx, full_len, spec));

        b.if_zero(V_T2, IrBuilder::new().build(), match_br.build());
    }

    // No verified corpus case matched -> Reject!
    b.ret(ReturnCode::Reject);

    let _ = (CERT_KIND_CT_TAINT, Operand::Const(0));

    let ir = b.build();
    let compiled = lower_check_ir(&ir).map_err(|e| format!("lower_check_ir: {e}"))?;

    // Locate `sig_ctx_start_pc` (first `CONST V_CUR, OFF_PKG_START` where Phase 1's
    // `emit_check_bytes_exact_chunked` begins).
    let r_cur = compiled.reg_of(V_CUR).ok_or("missing V_CUR reg")?;
    let sig_ctx_start_pc = (0..compiled.n_instrs)
        .find(|&pc| {
            let off = pc * 4;
            let op = compiled.code[off];
            let dst = compiled.code[off + 1];
            let imm = u16::from_le_bytes([compiled.code[off + 2], compiled.code[off + 3]]);
            op == archive_theories::chkvm::OP_CONST
                && dst == r_cur
                && u64::from(imm) == OFF_PKG_START
        })
        .ok_or("could not locate sig_ctx_start_pc")?;

    Ok(Karm64CompiledChecker {
        compiled,
        sig_ctx_spec,
        sig_ctx_start_pc,
        tail_specs,
    })
}
