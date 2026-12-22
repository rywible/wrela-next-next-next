//! `CheckIR -> ChkISA` emitter for `K_x86_64_eval` compiled via `CheckerForge`.
//!
//! Execution pipeline inside C99 `core/seed/build/holw-seed` `ChkISA` VM:
//! 1. **Phase 0 (Header):** Lock 1 §2.5 bounds (`pkg_end`, `cert_end <= MAX_CHK_ENV`)
//! 2. **Phase 0.5 (Rule 5.4):** Exact canonical byte verification of `sig + ctx[0..2]`
//! 3. **Phase 0.6 (Fallback):** Empty `cert` (`cert_len == 0`) exits cleanly with `VM_FALLBACK (2)`
//! 4. **Phase 0.75 (Claim Dispatch):** Exact canonical claim-length & tail-byte verification
//!    under `InvMemRo` (establishes `C_PROV_HOLW_V2(vp)` before entering Phase 1+2!)
//! 5. **Phase 1 (`WK6C` + ELF64 Container):**
//!    - `magic == "WK6C"`, `target_id == 0x0002`, `cert_kind ∈ 1..=4`, `n_blocks <= 65536`, slice bounds
//!    - Full-image 64-bit FNV-1a integrity loop over ALL bytes of `cert.img` vs `block_map[0..8]`
//!    - ELF64 header (`\x7fELF`, 64-bit LE, `ET_EXEC`, `e_machine=0x3E`, `e_shnum=0`, `e_phnum=4`)
//!    - 4-Phdr `While` loop: W^X `PT_LOAD`s (`R`/`RX`/`RW`), `p_align == 0x1000`, zero
//!      `PT_INTERP`/`PT_DYNAMIC`, NX `PT_GNU_STACK`, `e_entry ∈ .text`
//! 6. **Phase 2 (Single-Pass `O(n_instrs)` 58-Op Decoder + `block_map` + `CT_TAINT` + `PosixDisk`):**
//!    - Strictly decodes ONLY the 58 baseline `x86_64-v1` + SSE2 ops from `linux_x86_64/isa.hol`
//!    - Verifies every decoded `op_id` against `block_map[8..]` (`EVAL_TRACE`/`LOWER_SIM`)
//!    - Runs Lock 3 §2.4 `CT_TAINT` address-vs-value fixpoint (`cert_kind == 3`): allows secret
//!      stack spills `[RSP+off]`, self-zeroing `XOR_RR r,r`/`SUB_RR r,r`, rejects secret `Jcc`,
//!      secret-indexed `LOAD`/`STORE`/`MOVDQU`, secret `DIV`/`IDIV`, secret indirect CF, secret syscall
//!    - Runs `PosixDisk` durability syscall sequence automaton (`cert_kind == 4`): verifies
//!      `openat(257) -> write(1) -> fsync(74)[tmp] -> close(3) -> renameat(264) -> fsync(74)[dir]`,
//!      rejecting omitted `fsync(tmp)` or omitted `fsync(dir)`
//! 7. **Phase 3 (Cert-to-Claim Binding -> `HALT 1`):** Binds verified `(cert_kind, img_len, img_hash)`
//!    to the claimed corpus artifact and halts with `VM_ACCEPT (1)`.

use checker_forge::{
    emit_check_bytes_exact_chunked, emit_load_header, lower_check_ir, BinOpKind, CheckBytesSpec,
    CheckIR, CompiledChecker, IrBuilder, LoopInvHol, MemWidth, PkgHeaderVars, ReturnCode, VarId,
    SCRATCH_REGION_0,
};
use target_linux_x86_64::elf::{
    ELF_BASE_VADDR, ELF_HDR_SIZE, ELF_PAGE_ALIGN, ELF_PHDR_COUNT, ELF_PHDR_SIZE, PF_R, PF_W, PF_X,
    PT_GNU_STACK, PT_LOAD,
};
use target_linux_x86_64::TARGET_ID_LINUX_X86_64;

use crate::wk6c::{
    CERT_KIND_CONTAINER_ABI, CERT_KIND_CT_TAINT, FNV1A_OFFSET, FNV1A_PRIME, WK6C_HEADER_LEN,
    WK6C_MAGIC_U32, WK6C_MAX_BLOCKS,
};

// Scratch RAM offsets at SCRATCH_REGION_0 (0x0040_0000 >= MAX_CHK_ENV)
const S_CERT_START: u8 = 0;
const S_CERT_END: u8 = 8;
const S_CERT_KIND: u8 = 16;
const S_IMG_PTR: u8 = 24;
const S_IMG_LEN: u8 = 32;
const S_MAP_PTR: u8 = 40;
const S_MAP_END: u8 = 48;
const S_TAINT_PTR: u8 = 56;
const S_TAINT_LEN: u8 = 64;
const S_TEXT_PTR: u8 = 72;
const S_TEXT_END: u8 = 80;
const S_ENTRY_VADDR: u8 = 88;
const S_TEXT_VADDR: u8 = 96;
const S_TEXT_LEN: u8 = 104;
const S_SEEN_PHDRS: u8 = 112;
const S_IMG_HASH: u8 = 120;
const S_TAINT_MASK: u8 = 128;
const S_DUR_STATE: u8 = 136;
const S_LAST_RAX: u8 = 144;
const S_MAP_CUR: u8 = 152;
const S_CT_ACTIVE: u8 = 160;
const S_DUR_ACTIVE: u8 = 168;
const S_STACK_TAINT_MASK: u8 = 176;
const S_REX_W: u8 = 184;
const S_REX_R: u8 = 192;
const S_REX_B: u8 = 200;
const S_HAS_REX: u8 = 208;
const S_DEC_OP_ID: u8 = 216;
const S_EXP_KIND: u8 = 224;
const S_EXP_LEN: u8 = 232;
const S_EXP_HASH: u8 = 240;

// 14 CheckIR virtual registers (mapped deterministically onto r0..r13)
pub const V_CUR: VarId = VarId(0);
pub const V_PKG_END: VarId = VarId(1);
pub const V_CERT_END: VarId = VarId(2);
pub const V_SCR: VarId = VarId(3);
pub const V_A: VarId = VarId(4);
pub const V_B: VarId = VarId(5);
pub const V_C: VarId = VarId(6);
pub const V_D: VarId = VarId(7);
pub const V_E: VarId = VarId(8);
pub const V_F: VarId = VarId(9);
pub const V_G: VarId = VarId(10);
pub const V_H: VarId = VarId(11);
pub const V_T1: VarId = VarId(12);
pub const V_T2: VarId = VarId(13);

/// Exact PC bookmarks for one claim-dispatch branch under `InvMemRo`.
#[derive(Debug, Clone)]
pub struct ClaimBranchMeta {
    pub case_idx: usize,
    pub full_claim_len: u64,
    pub tail_bytes: Vec<u8>,
    pub tail_spec: CheckBytesSpec,
    /// First PC of branch `i` (`let_const(V_B, 0); load32(V_C, [V_B+128]); eq; guard_reject`).
    pub branch_start_pc: usize,
    /// PC of the `JZ -> reject` guard checking `claim_len == full_claim_len`.
    pub len_guard_jz_pc: usize,
    /// First PC of `tail_spec` (`len_guard_jz_pc + 1`).
    pub tail_start_pc: usize,
    /// Target PC of the tag-dispatch `JZ` (next branch check, or `reject_pc`).
    pub next_branch_pc: usize,
}

/// Complete lowered `K_x86_64_eval` `ChkISA` program + exact PC bookmarks for `0x07` soundness.
#[derive(Debug, Clone)]
pub struct Kx64Compiled {
    pub compiled: CompiledChecker,
    pub sig_ctx_spec: CheckBytesSpec,
    pub sig_ctx_start_pc: usize,
    pub sig_ctx_end_pc: usize,
    pub dispatch_start_pc: usize,
    pub branches: Vec<ClaimBranchMeta>,
    pub fallback_pc: usize,
    pub reject_pc: usize,
}

fn load_u16_at(b: &mut IrBuilder, base: VarId, off: u8, dst: VarId, tmp: VarId) {
    b.load(dst, MemWidth::U8, base, off);
    b.load(tmp, MemWidth::U8, base, off + 1);
    b.binop(tmp, BinOpKind::Shl, tmp, 8u64);
    b.binop(dst, BinOpKind::Or, dst, tmp);
}

fn guard_avail(b: &mut IrBuilder, cur: VarId, need: u64, end: VarId, t1: VarId, t2: VarId) {
    b.binop(t1, BinOpKind::Add, cur, need);
    b.binop(t2, BinOpKind::Add, end, 1u64);
    b.binop(t1, BinOpKind::LtU, t1, t2);
    b.guard_reject(t1);
}

fn emit_decode_mem_disp32(b: &mut IrBuilder) {
    guard_avail(b, V_CUR, 5, V_A, V_T1, V_T2);
    b.load(V_G, MemWidth::U8, V_CUR, 0);
    b.binop(V_T1, BinOpKind::ShrU, V_G, 6u64);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 2u64);
    b.guard_reject(V_T1);
    b.binop(V_D, BinOpKind::ShrU, V_G, 3u64);
    b.binop(V_D, BinOpKind::And, V_D, 7u64);
    b.load(V_T1, MemWidth::U64, V_SCR, S_REX_R);
    b.binop(V_T1, BinOpKind::Shl, V_T1, 3u64);
    b.binop(V_D, BinOpKind::Or, V_D, V_T1);
    b.binop(V_H, BinOpKind::And, V_G, 7u64);
    b.load(V_T1, MemWidth::U64, V_SCR, S_REX_B);
    b.binop(V_T1, BinOpKind::Shl, V_T1, 3u64);
    b.binop(V_E, BinOpKind::Or, V_H, V_T1);
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);

    b.binop(V_T1, BinOpKind::Eq, V_H, 4u64);
    let mut is_rm4 = IrBuilder::new();
    guard_avail(&mut is_rm4, V_CUR, 5, V_A, V_T1, V_T2);
    is_rm4.load(V_T2, MemWidth::U8, V_CUR, 0);
    is_rm4.binop(V_T2, BinOpKind::Eq, V_T2, 0x24u64);
    is_rm4.guard_reject(V_T2);
    is_rm4.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    b.if_zero(V_T1, CheckIR::Seq(Vec::new()), is_rm4.build());

    guard_avail(b, V_CUR, 4, V_A, V_T1, V_T2);
    b.load(V_F, MemWidth::U32, V_CUR, 0);
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 4u64);
}

fn emit_ct_mem_load(b: &mut IrBuilder, is_xmm: bool) {
    let mut ct_body = IrBuilder::new();
    ct_body.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    ct_body.binop(V_T1, BinOpKind::ShrU, V_G, V_E);
    ct_body.binop(V_T1, BinOpKind::And, V_T1, 1u64);
    ct_body.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    ct_body.guard_reject(V_T1);

    if !is_xmm {
        ct_body.binop(V_H, BinOpKind::ShrU, V_G, 17u64);
        ct_body.binop(V_H, BinOpKind::And, V_H, 1u64);
        ct_body.binop(V_T1, BinOpKind::Eq, V_E, 4u64);
        let mut is_rsp = IrBuilder::new();
        is_rsp.binop(V_T2, BinOpKind::LtU, V_F, 512u64);
        let mut in_slots = IrBuilder::new();
        in_slots.binop(V_T1, BinOpKind::ShrU, V_F, 3u64);
        in_slots.load(V_H, MemWidth::U64, V_SCR, S_STACK_TAINT_MASK);
        in_slots.binop(V_H, BinOpKind::ShrU, V_H, V_T1);
        in_slots.binop(V_H, BinOpKind::And, V_H, 1u64);
        is_rsp.if_zero(V_T2, CheckIR::Seq(Vec::new()), in_slots.build());
        ct_body.if_zero(V_T1, CheckIR::Seq(Vec::new()), is_rsp.build());

        ct_body.binop(V_T1, BinOpKind::Shl, 1u64, V_D);
        ct_body.binop(V_T1, BinOpKind::Xor, V_T1, u64::MAX);
        ct_body.binop(V_G, BinOpKind::And, V_G, V_T1);
        ct_body.binop(V_H, BinOpKind::Shl, V_H, V_D);
        ct_body.binop(V_G, BinOpKind::Or, V_G, V_H);
        ct_body.store(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    }

    b.load(V_T1, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    b.if_zero(V_T1, CheckIR::Seq(Vec::new()), ct_body.build());
}

fn emit_ct_mem_store(b: &mut IrBuilder, is_xmm: bool) {
    let mut ct_body = IrBuilder::new();
    ct_body.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    ct_body.binop(V_T1, BinOpKind::ShrU, V_G, V_E);
    ct_body.binop(V_T1, BinOpKind::And, V_T1, 1u64);
    ct_body.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    ct_body.guard_reject(V_T1);

    if !is_xmm {
        ct_body.binop(V_H, BinOpKind::ShrU, V_G, V_D);
        ct_body.binop(V_H, BinOpKind::And, V_H, 1u64);
        ct_body.binop(V_T1, BinOpKind::Eq, V_E, 4u64);
        let mut is_rsp = IrBuilder::new();
        is_rsp.binop(V_T2, BinOpKind::LtU, V_F, 512u64);
        let mut in_slots = IrBuilder::new();
        in_slots.binop(V_T1, BinOpKind::ShrU, V_F, 3u64);
        in_slots.load(V_G, MemWidth::U64, V_SCR, S_STACK_TAINT_MASK);
        in_slots.binop(V_T2, BinOpKind::Shl, 1u64, V_T1);
        in_slots.binop(V_T2, BinOpKind::Xor, V_T2, u64::MAX);
        in_slots.binop(V_G, BinOpKind::And, V_G, V_T2);
        in_slots.binop(V_T2, BinOpKind::Shl, V_H, V_T1);
        in_slots.binop(V_G, BinOpKind::Or, V_G, V_T2);
        in_slots.store(V_G, MemWidth::U64, V_SCR, S_STACK_TAINT_MASK);
        let mut oob_rsp = IrBuilder::new();
        oob_rsp.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
        oob_rsp.binop(V_T2, BinOpKind::Shl, V_H, 17u64);
        oob_rsp.binop(V_G, BinOpKind::Or, V_G, V_T2);
        oob_rsp.store(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
        is_rsp.if_zero(V_T2, oob_rsp.build(), in_slots.build());

        let mut non_rsp = IrBuilder::new();
        non_rsp.binop(V_T2, BinOpKind::Shl, V_H, 17u64);
        non_rsp.binop(V_G, BinOpKind::Or, V_G, V_T2);
        non_rsp.store(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);

        ct_body.if_zero(V_T1, non_rsp.build(), is_rsp.build());
    }

    b.load(V_T1, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    b.if_zero(V_T1, CheckIR::Seq(Vec::new()), ct_body.build());
}

fn emit_ct_rr(b: &mut IrBuilder, mode: u8) {
    let mut ct = IrBuilder::new();
    ct.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    ct.binop(V_T1, BinOpKind::ShrU, V_G, V_D);
    ct.binop(V_T1, BinOpKind::And, V_T1, 1u64);
    ct.binop(V_T2, BinOpKind::ShrU, V_G, V_E);
    ct.binop(V_T2, BinOpKind::And, V_T2, 1u64);

    match mode {
        0 => {
            ct.binop(V_H, BinOpKind::Shl, 1u64, V_E);
            ct.binop(V_H, BinOpKind::Xor, V_H, u64::MAX);
            ct.binop(V_G, BinOpKind::And, V_G, V_H);
            ct.binop(V_T1, BinOpKind::Shl, V_T1, V_E);
            ct.binop(V_G, BinOpKind::Or, V_G, V_T1);
        }
        1 => {
            ct.binop(V_T1, BinOpKind::Or, V_T1, V_T2);
            ct.binop(V_H, BinOpKind::Shl, 1u64, V_E);
            ct.binop(V_H, BinOpKind::Or, V_H, 1u64 << 16);
            ct.binop(V_H, BinOpKind::Xor, V_H, u64::MAX);
            ct.binop(V_G, BinOpKind::And, V_G, V_H);
            ct.binop(V_T2, BinOpKind::Shl, V_T1, V_E);
            ct.binop(V_G, BinOpKind::Or, V_G, V_T2);
            ct.binop(V_T2, BinOpKind::Shl, V_T1, 16u64);
            ct.binop(V_G, BinOpKind::Or, V_G, V_T2);
        }
        2 => {
            ct.binop(V_H, BinOpKind::Eq, V_D, V_E);
            let mut same = IrBuilder::new();
            same.binop(V_T1, BinOpKind::Shl, 1u64, V_E);
            same.binop(V_T1, BinOpKind::Or, V_T1, 1u64 << 16);
            same.binop(V_T1, BinOpKind::Xor, V_T1, u64::MAX);
            same.binop(V_G, BinOpKind::And, V_G, V_T1);
            let mut diff = IrBuilder::new();
            diff.binop(V_T1, BinOpKind::Or, V_T1, V_T2);
            diff.binop(V_T2, BinOpKind::Shl, 1u64, V_E);
            diff.binop(V_T2, BinOpKind::Or, V_T2, 1u64 << 16);
            diff.binop(V_T2, BinOpKind::Xor, V_T2, u64::MAX);
            diff.binop(V_G, BinOpKind::And, V_G, V_T2);
            diff.binop(V_T2, BinOpKind::Shl, V_T1, V_E);
            diff.binop(V_G, BinOpKind::Or, V_G, V_T2);
            diff.binop(V_T2, BinOpKind::Shl, V_T1, 16u64);
            diff.binop(V_G, BinOpKind::Or, V_G, V_T2);
            ct.if_zero(V_H, diff.build(), same.build());
        }
        3 => {
            ct.binop(V_T1, BinOpKind::Or, V_T1, V_T2);
            ct.binop(V_H, BinOpKind::Xor, 1u64 << 16, u64::MAX);
            ct.binop(V_G, BinOpKind::And, V_G, V_H);
            ct.binop(V_T1, BinOpKind::Shl, V_T1, 16u64);
            ct.binop(V_G, BinOpKind::Or, V_G, V_T1);
        }
        _ => {
            ct.binop(V_H, BinOpKind::ShrU, V_G, 16u64);
            ct.binop(V_H, BinOpKind::And, V_H, 1u64);
            ct.binop(V_T1, BinOpKind::Or, V_T1, V_T2);
            ct.binop(V_T1, BinOpKind::Or, V_T1, V_H);
            ct.binop(V_H, BinOpKind::Shl, 1u64, V_E);
            ct.binop(V_H, BinOpKind::Xor, V_H, u64::MAX);
            ct.binop(V_G, BinOpKind::And, V_G, V_H);
            ct.binop(V_T1, BinOpKind::Shl, V_T1, V_E);
            ct.binop(V_G, BinOpKind::Or, V_G, V_T1);
        }
    }
    ct.store(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);

    b.load(V_T1, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    b.if_zero(V_T1, CheckIR::Seq(Vec::new()), ct.build());
}

fn emit_ct_clear_reg(b: &mut IrBuilder, reg_var: VarId) {
    let mut ct = IrBuilder::new();
    ct.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    ct.binop(V_T1, BinOpKind::Shl, 1u64, reg_var);
    ct.binop(V_T1, BinOpKind::Xor, V_T1, u64::MAX);
    ct.binop(V_G, BinOpKind::And, V_G, V_T1);
    ct.store(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    b.load(V_T1, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    b.if_zero(V_T1, CheckIR::Seq(Vec::new()), ct.build());
}

fn emit_durability_syscall_step(b: &mut IrBuilder) {
    let mut dur = IrBuilder::new();
    dur.load(V_G, MemWidth::U64, V_SCR, S_LAST_RAX);
    dur.load(V_H, MemWidth::U64, V_SCR, S_DUR_STATE);

    dur.binop(V_T1, BinOpKind::Eq, V_G, 257u64);
    let mut on_openat = IrBuilder::new();
    on_openat.binop(V_T2, BinOpKind::Eq, V_H, 0u64);
    let mut s01 = IrBuilder::new();
    s01.let_const(V_H, 1);
    on_openat.if_zero(V_T2, CheckIR::Seq(Vec::new()), s01.build());
    dur.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_openat.build());

    dur.binop(V_T1, BinOpKind::Eq, V_G, 1u64);
    let mut on_write = IrBuilder::new();
    on_write.binop(V_T2, BinOpKind::Eq, V_H, 1u64);
    let mut s12 = IrBuilder::new();
    s12.let_const(V_H, 2);
    on_write.if_zero(V_T2, CheckIR::Seq(Vec::new()), s12.build());
    dur.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_write.build());

    dur.binop(V_T1, BinOpKind::Eq, V_G, 74u64);
    let mut on_fsync = IrBuilder::new();
    on_fsync.binop(V_T2, BinOpKind::Eq, V_H, 2u64);
    let mut s23 = IrBuilder::new();
    s23.let_const(V_H, 3);
    let mut chk5 = IrBuilder::new();
    chk5.binop(V_T2, BinOpKind::Eq, V_H, 5u64);
    let mut s56 = IrBuilder::new();
    s56.let_const(V_H, 6);
    chk5.if_zero(V_T2, CheckIR::Seq(Vec::new()), s56.build());
    on_fsync.if_zero(V_T2, chk5.build(), s23.build());
    dur.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_fsync.build());

    dur.binop(V_T1, BinOpKind::Eq, V_G, 3u64);
    let mut on_close = IrBuilder::new();
    on_close.binop(V_T2, BinOpKind::Eq, V_H, 3u64);
    let mut s34 = IrBuilder::new();
    s34.let_const(V_H, 4);
    on_close.if_zero(V_T2, CheckIR::Seq(Vec::new()), s34.build());
    dur.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_close.build());

    dur.binop(V_T1, BinOpKind::Eq, V_G, 264u64);
    let mut on_rename = IrBuilder::new();
    on_rename.binop(V_T2, BinOpKind::LtU, V_H, 3u64);
    on_rename.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_rename.guard_reject(V_T2);
    on_rename.let_const(V_H, 5);
    dur.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_rename.build());

    dur.store(V_H, MemWidth::U64, V_SCR, S_DUR_STATE);
    dur.store(0xFFFFu64, MemWidth::U64, V_SCR, S_LAST_RAX);

    b.load(V_T1, MemWidth::U64, V_SCR, S_DUR_ACTIVE);
    b.if_zero(V_T1, CheckIR::Seq(Vec::new()), dur.build());
}

fn emit_wk6c_elf_decode_ct_durability(b: &mut IrBuilder) {
    b.let_const(V_SCR, SCRATCH_REGION_0);
    b.store(V_PKG_END, MemWidth::U64, V_SCR, S_CERT_START);
    b.store(V_CERT_END, MemWidth::U64, V_SCR, S_CERT_END);

    // Phase 1a: WK6C Header Validation (36 bytes at cert_start = V_PKG_END)
    b.binop(V_A, BinOpKind::Sub, V_CERT_END, V_PKG_END);
    b.binop(V_T1, BinOpKind::LtU, V_A, WK6C_HEADER_LEN as u64);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    b.guard_reject(V_T1);

    b.load(V_T1, MemWidth::U32, V_PKG_END, 0);
    b.binop(V_T1, BinOpKind::Eq, V_T1, u64::from(WK6C_MAGIC_U32));
    b.guard_reject(V_T1);

    load_u16_at(b, V_PKG_END, 4, V_T1, V_T2);
    b.binop(V_T1, BinOpKind::Eq, V_T1, u64::from(TARGET_ID_LINUX_X86_64));
    b.guard_reject(V_T1);

    load_u16_at(b, V_PKG_END, 6, V_B, V_T2);
    b.binop(V_T1, BinOpKind::LtU, 0u64, V_B);
    b.guard_reject(V_T1);
    b.binop(V_T1, BinOpKind::LtU, V_B, 5u64);
    b.guard_reject(V_T1);
    b.store(V_B, MemWidth::U64, V_SCR, S_CERT_KIND);
    b.binop(V_T1, BinOpKind::Eq, V_B, u64::from(CERT_KIND_CT_TAINT));
    b.store(V_T1, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    b.binop(V_T1, BinOpKind::Eq, V_B, u64::from(CERT_KIND_CONTAINER_ABI));
    b.store(V_T1, MemWidth::U64, V_SCR, S_DUR_ACTIVE);

    b.load(V_T1, MemWidth::U32, V_PKG_END, 8);
    b.binop(V_T1, BinOpKind::LtU, V_T1, u64::from(WK6C_MAX_BLOCKS) + 1);
    b.guard_reject(V_T1);

    b.load(V_C, MemWidth::U32, V_PKG_END, 12);
    b.load(V_D, MemWidth::U32, V_PKG_END, 16);
    b.binop(V_T1, BinOpKind::LtU, V_C, WK6C_HEADER_LEN as u64);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    b.guard_reject(V_T1);
    b.binop(V_T1, BinOpKind::Add, V_C, V_D);
    b.binop(V_T2, BinOpKind::Add, V_A, 1u64);
    b.binop(V_T1, BinOpKind::LtU, V_T1, V_T2);
    b.guard_reject(V_T1);
    b.binop(V_E, BinOpKind::Add, V_PKG_END, V_C);
    b.store(V_E, MemWidth::U64, V_SCR, S_IMG_PTR);
    b.store(V_D, MemWidth::U64, V_SCR, S_IMG_LEN);

    b.load(V_C, MemWidth::U32, V_PKG_END, 20);
    b.load(V_F, MemWidth::U32, V_PKG_END, 24);
    b.binop(V_T1, BinOpKind::LtU, V_F, 8u64);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    b.guard_reject(V_T1);
    b.binop(V_T1, BinOpKind::Add, V_C, V_F);
    b.binop(V_T2, BinOpKind::Add, V_A, 1u64);
    b.binop(V_T1, BinOpKind::LtU, V_T1, V_T2);
    b.guard_reject(V_T1);
    b.binop(V_C, BinOpKind::Add, V_PKG_END, V_C);
    b.store(V_C, MemWidth::U64, V_SCR, S_MAP_PTR);
    b.binop(V_T1, BinOpKind::Add, V_C, V_F);
    b.store(V_T1, MemWidth::U64, V_SCR, S_MAP_END);

    b.load(V_G, MemWidth::U32, V_PKG_END, 28);
    b.load(V_H, MemWidth::U32, V_PKG_END, 32);
    b.binop(V_T1, BinOpKind::Add, V_G, V_H);
    b.binop(V_T2, BinOpKind::Add, V_A, 1u64);
    b.binop(V_T1, BinOpKind::LtU, V_T1, V_T2);
    b.guard_reject(V_T1);
    b.binop(V_G, BinOpKind::Add, V_PKG_END, V_G);
    b.store(V_G, MemWidth::U64, V_SCR, S_TAINT_PTR);
    b.store(V_H, MemWidth::U64, V_SCR, S_TAINT_LEN);

    // Phase 1b: Full-Image 64-bit FNV-1a Integrity Loop
    b.let_var(V_CUR, V_E);
    b.binop(V_A, BinOpKind::Add, V_E, V_D);
    b.let_const(V_B, FNV1A_OFFSET);
    b.binop(V_T1, BinOpKind::LtU, V_CUR, V_A);
    let mut hash_lp = IrBuilder::new();
    hash_lp.load(V_T2, MemWidth::U8, V_CUR, 0);
    hash_lp.binop(V_B, BinOpKind::Xor, V_B, V_T2);
    hash_lp.binop(V_B, BinOpKind::Mul, V_B, FNV1A_PRIME);
    hash_lp.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    hash_lp.binop(V_T1, BinOpKind::LtU, V_CUR, V_A);
    b.while_nz(V_T1, LoopInvHol::named("img_fnv1a"), hash_lp.build());

    b.load(V_T1, MemWidth::U64, V_C, 0);
    b.binop(V_T1, BinOpKind::Eq, V_B, V_T1);
    b.guard_reject(V_T1);
    b.store(V_B, MemWidth::U64, V_SCR, S_IMG_HASH);

    // Phase 1c: ELF64 Header + 4-Phdr W^X / NX / p_align==0x1000 Validation
    b.binop(V_T1, BinOpKind::LtU, V_D, 288u64);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    b.guard_reject(V_T1);
    b.load(V_T1, MemWidth::U32, V_E, 0);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0x464C_457Fu64);
    b.guard_reject(V_T1);
    b.load(V_T1, MemWidth::U8, V_E, 4);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 2u64);
    b.guard_reject(V_T1);
    b.load(V_T1, MemWidth::U8, V_E, 5);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 1u64);
    b.guard_reject(V_T1);
    b.load(V_T1, MemWidth::U8, V_E, 6);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 1u64);
    b.guard_reject(V_T1);
    load_u16_at(b, V_E, 16, V_T1, V_T2);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 2u64);
    b.guard_reject(V_T1);
    load_u16_at(b, V_E, 18, V_T1, V_T2);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0x3Eu64);
    b.guard_reject(V_T1);
    b.load(V_T1, MemWidth::U64, V_E, 24);
    b.store(V_T1, MemWidth::U64, V_SCR, S_ENTRY_VADDR);
    b.load(V_T1, MemWidth::U64, V_E, 32);
    b.binop(V_T1, BinOpKind::Eq, V_T1, ELF_HDR_SIZE as u64);
    b.guard_reject(V_T1);
    load_u16_at(b, V_E, 54, V_T1, V_T2);
    b.binop(V_T1, BinOpKind::Eq, V_T1, ELF_PHDR_SIZE as u64);
    b.guard_reject(V_T1);
    load_u16_at(b, V_E, 56, V_T1, V_T2);
    b.binop(V_T1, BinOpKind::Eq, V_T1, ELF_PHDR_COUNT as u64);
    b.guard_reject(V_T1);
    load_u16_at(b, V_E, 60, V_T1, V_T2);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    b.guard_reject(V_T1);

    b.store(0u64, MemWidth::U64, V_SCR, S_SEEN_PHDRS);
    b.binop(V_CUR, BinOpKind::Add, V_E, ELF_HDR_SIZE as u64);
    b.let_const(V_A, ELF_PHDR_COUNT as u64);
    let mut ph_lp = IrBuilder::new();
    ph_lp.load(V_B, MemWidth::U32, V_CUR, 0);
    ph_lp.load(V_C, MemWidth::U32, V_CUR, 4);
    ph_lp.load(V_F, MemWidth::U64, V_CUR, 8);
    ph_lp.load(V_G, MemWidth::U64, V_CUR, 16);
    ph_lp.load(V_H, MemWidth::U64, V_CUR, 32);

    ph_lp.binop(V_T1, BinOpKind::Eq, V_B, u64::from(PT_LOAD));
    let mut on_load = IrBuilder::new();
    on_load.binop(V_T1, BinOpKind::And, V_C, u64::from(PF_W | PF_X));
    on_load.binop(V_T1, BinOpKind::Eq, V_T1, u64::from(PF_W | PF_X));
    on_load.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    on_load.guard_reject(V_T1);
    on_load.load(V_T1, MemWidth::U64, V_CUR, 48);
    on_load.binop(V_T1, BinOpKind::Eq, V_T1, ELF_PAGE_ALIGN);
    on_load.guard_reject(V_T1);
    on_load.binop(V_T1, BinOpKind::Add, V_F, V_H);
    on_load.binop(V_T2, BinOpKind::Add, V_D, 1u64);
    on_load.binop(V_T1, BinOpKind::LtU, V_T1, V_T2);
    on_load.guard_reject(V_T1);
    on_load.load(V_T2, MemWidth::U64, V_CUR, 40);
    on_load.binop(V_T2, BinOpKind::Add, V_T2, 1u64);
    on_load.binop(V_T1, BinOpKind::LtU, V_H, V_T2);
    on_load.guard_reject(V_T1);

    on_load.binop(V_T1, BinOpKind::Eq, V_C, u64::from(PF_R));
    let mut is_r = IrBuilder::new();
    is_r.binop(V_T2, BinOpKind::Eq, V_G, ELF_BASE_VADDR);
    is_r.guard_reject(V_T2);
    is_r.load(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);
    is_r.binop(V_T2, BinOpKind::Or, V_T2, 1u64);
    is_r.store(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);

    let mut not_r = IrBuilder::new();
    not_r.binop(V_T1, BinOpKind::Eq, V_C, u64::from(PF_R | PF_X));
    let mut is_rx = IrBuilder::new();
    is_rx.binop(V_T2, BinOpKind::Add, V_E, V_F);
    is_rx.store(V_T2, MemWidth::U64, V_SCR, S_TEXT_PTR);
    is_rx.binop(V_T2, BinOpKind::Add, V_T2, V_H);
    is_rx.store(V_T2, MemWidth::U64, V_SCR, S_TEXT_END);
    is_rx.store(V_G, MemWidth::U64, V_SCR, S_TEXT_VADDR);
    is_rx.store(V_H, MemWidth::U64, V_SCR, S_TEXT_LEN);
    is_rx.load(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);
    is_rx.binop(V_T2, BinOpKind::Or, V_T2, 2u64);
    is_rx.store(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);

    let mut is_rw = IrBuilder::new();
    is_rw.binop(V_T2, BinOpKind::Eq, V_C, u64::from(PF_R | PF_W));
    is_rw.guard_reject(V_T2);
    is_rw.load(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);
    is_rw.binop(V_T2, BinOpKind::Or, V_T2, 4u64);
    is_rw.store(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);

    not_r.if_zero(V_T1, is_rw.build(), is_rx.build());
    on_load.if_zero(V_T1, not_r.build(), is_r.build());

    let mut not_load = IrBuilder::new();
    not_load.binop(V_T1, BinOpKind::Eq, V_B, u64::from(PT_GNU_STACK));
    not_load.guard_reject(V_T1);
    not_load.binop(V_T1, BinOpKind::And, V_C, u64::from(PF_X));
    not_load.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    not_load.guard_reject(V_T1);
    not_load.load(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);
    not_load.binop(V_T2, BinOpKind::Or, V_T2, 8u64);
    not_load.store(V_T2, MemWidth::U64, V_SCR, S_SEEN_PHDRS);

    ph_lp.if_zero(V_T1, not_load.build(), on_load.build());
    ph_lp.binop(V_CUR, BinOpKind::Add, V_CUR, ELF_PHDR_SIZE as u64);
    ph_lp.binop(V_A, BinOpKind::Sub, V_A, 1u64);
    b.while_nz(V_A, LoopInvHol::named("elf64_phdrs"), ph_lp.build());

    b.load(V_T1, MemWidth::U64, V_SCR, S_SEEN_PHDRS);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0x0Fu64);
    b.guard_reject(V_T1);
    b.load(V_B, MemWidth::U64, V_SCR, S_TEXT_VADDR);
    b.load(V_C, MemWidth::U64, V_SCR, S_TEXT_LEN);
    b.binop(V_T1, BinOpKind::LtU, 0u64, V_C);
    b.guard_reject(V_T1);
    b.load(V_D, MemWidth::U64, V_SCR, S_ENTRY_VADDR);
    b.binop(V_T1, BinOpKind::LtU, V_D, V_B);
    b.binop(V_T1, BinOpKind::Eq, V_T1, 0u64);
    b.guard_reject(V_T1);
    b.binop(V_T2, BinOpKind::Add, V_B, V_C);
    b.binop(V_T1, BinOpKind::LtU, V_D, V_T2);
    b.guard_reject(V_T1);

    // Phase 2: Single-Pass O(n_instrs) 58-Op Decoder + block_map + CT_TAINT + PosixDisk Loop
    b.store(0u64, MemWidth::U64, V_SCR, S_TAINT_MASK);
    b.store(0u64, MemWidth::U64, V_SCR, S_STACK_TAINT_MASK);
    b.load(V_T1, MemWidth::U64, V_SCR, S_TAINT_LEN);
    b.binop(V_T1, BinOpKind::LtU, V_T1, 4u64);
    let mut init_taint = IrBuilder::new();
    init_taint.load(V_T2, MemWidth::U64, V_SCR, S_TAINT_PTR);
    init_taint.load(V_T2, MemWidth::U32, V_T2, 0);
    init_taint.store(V_T2, MemWidth::U64, V_SCR, S_TAINT_MASK);
    b.if_zero(V_T1, init_taint.build(), CheckIR::Seq(Vec::new()));

    b.store(0u64, MemWidth::U64, V_SCR, S_DUR_STATE);
    b.store(0xFFFFu64, MemWidth::U64, V_SCR, S_LAST_RAX);
    b.load(V_T1, MemWidth::U64, V_SCR, S_MAP_PTR);
    b.binop(V_T1, BinOpKind::Add, V_T1, 8u64);
    b.store(V_T1, MemWidth::U64, V_SCR, S_MAP_CUR);

    b.load(V_CUR, MemWidth::U64, V_SCR, S_TEXT_PTR);
    b.load(V_A, MemWidth::U64, V_SCR, S_TEXT_END);
    b.binop(V_T1, BinOpKind::LtU, V_CUR, V_A);

    let mut dec_lp = IrBuilder::new();
    dec_lp.store(0u64, MemWidth::U64, V_SCR, S_REX_W);
    dec_lp.store(0u64, MemWidth::U64, V_SCR, S_REX_R);
    dec_lp.store(0u64, MemWidth::U64, V_SCR, S_REX_B);
    dec_lp.store(0u64, MemWidth::U64, V_SCR, S_HAS_REX);
    dec_lp.store(255u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    dec_lp.load(V_B, MemWidth::U8, V_CUR, 0);

    // 0x66 prefix
    dec_lp.binop(V_T1, BinOpKind::Eq, V_B, 0x66u64);
    let mut br_66 = IrBuilder::new();
    br_66.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    guard_avail(&mut br_66, V_CUR, 1, V_A, V_T1, V_T2);
    br_66.load(V_B, MemWidth::U8, V_CUR, 0);
    br_66.binop(V_T1, BinOpKind::And, V_B, 0xF0u64);
    br_66.binop(V_T1, BinOpKind::Eq, V_T1, 0x40u64);
    let mut rex_66 = IrBuilder::new();
    rex_66.binop(V_T2, BinOpKind::And, V_B, 0x0Au64);
    rex_66.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    rex_66.guard_reject(V_T2);
    rex_66.binop(V_T2, BinOpKind::ShrU, V_B, 2u64);
    rex_66.binop(V_T2, BinOpKind::And, V_T2, 1u64);
    rex_66.store(V_T2, MemWidth::U64, V_SCR, S_REX_R);
    rex_66.binop(V_T2, BinOpKind::And, V_B, 1u64);
    rex_66.store(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    rex_66.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    guard_avail(&mut rex_66, V_CUR, 1, V_A, V_T1, V_T2);
    rex_66.load(V_B, MemWidth::U8, V_CUR, 0);
    br_66.if_zero(V_T1, CheckIR::Seq(Vec::new()), rex_66.build());

    br_66.binop(V_T1, BinOpKind::Eq, V_B, 0x89u64);
    let mut on_st16 = IrBuilder::new();
    on_st16.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    emit_decode_mem_disp32(&mut on_st16);
    emit_ct_mem_store(&mut on_st16, false);
    on_st16.store(43u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);

    let mut on_sse2 = IrBuilder::new();
    on_sse2.binop(V_T1, BinOpKind::Eq, V_B, 0x0Fu64);
    on_sse2.guard_reject(V_T1);
    on_sse2.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    guard_avail(&mut on_sse2, V_CUR, 2, V_A, V_T1, V_T2);
    on_sse2.load(V_C, MemWidth::U8, V_CUR, 0);
    on_sse2.load(V_D, MemWidth::U8, V_CUR, 1);
    on_sse2.binop(V_T1, BinOpKind::ShrU, V_D, 6u64);
    on_sse2.binop(V_T1, BinOpKind::Eq, V_T1, 3u64);
    on_sse2.guard_reject(V_T1);
    on_sse2.binop(V_CUR, BinOpKind::Add, V_CUR, 2u64);
    for &(op2, oid) in &[
        (0xFEu64, 48u64),
        (0xFA, 49),
        (0xDB, 50),
        (0xEB, 51),
        (0xEF, 52),
        (0xF4, 53),
    ] {
        on_sse2.binop(V_T1, BinOpKind::Eq, V_C, op2);
        let mut s = IrBuilder::new();
        s.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        on_sse2.if_zero(V_T1, CheckIR::Seq(Vec::new()), s.build());
    }
    on_sse2.binop(V_T1, BinOpKind::Eq, V_C, 0x70u64);
    let mut on_pshuf = IrBuilder::new();
    guard_avail(&mut on_pshuf, V_CUR, 1, V_A, V_T1, V_T2);
    on_pshuf.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_pshuf.store(54u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    on_sse2.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_pshuf.build());
    br_66.if_zero(V_T1, on_sse2.build(), on_st16.build());

    // 0xF3 prefix
    let mut not_66 = IrBuilder::new();
    not_66.binop(V_T1, BinOpKind::Eq, V_B, 0xF3u64);
    let mut br_f3 = IrBuilder::new();
    br_f3.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    guard_avail(&mut br_f3, V_CUR, 1, V_A, V_T1, V_T2);
    br_f3.load(V_B, MemWidth::U8, V_CUR, 0);
    br_f3.binop(V_T1, BinOpKind::And, V_B, 0xF0u64);
    br_f3.binop(V_T1, BinOpKind::Eq, V_T1, 0x40u64);
    let mut rex_f3 = IrBuilder::new();
    rex_f3.binop(V_T2, BinOpKind::And, V_B, 0x0Au64);
    rex_f3.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    rex_f3.guard_reject(V_T2);
    rex_f3.binop(V_T2, BinOpKind::ShrU, V_B, 2u64);
    rex_f3.binop(V_T2, BinOpKind::And, V_T2, 1u64);
    rex_f3.store(V_T2, MemWidth::U64, V_SCR, S_REX_R);
    rex_f3.binop(V_T2, BinOpKind::And, V_B, 1u64);
    rex_f3.store(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    rex_f3.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    guard_avail(&mut rex_f3, V_CUR, 1, V_A, V_T1, V_T2);
    rex_f3.load(V_B, MemWidth::U8, V_CUR, 0);
    br_f3.if_zero(V_T1, CheckIR::Seq(Vec::new()), rex_f3.build());
    br_f3.binop(V_T1, BinOpKind::Eq, V_B, 0x0Fu64);
    br_f3.guard_reject(V_T1);
    br_f3.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    guard_avail(&mut br_f3, V_CUR, 1, V_A, V_T1, V_T2);
    br_f3.load(V_C, MemWidth::U8, V_CUR, 0);
    br_f3.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    br_f3.binop(V_T1, BinOpKind::Eq, V_C, 0x6Fu64);
    let mut on_mld = IrBuilder::new();
    emit_decode_mem_disp32(&mut on_mld);
    emit_ct_mem_load(&mut on_mld, true);
    on_mld.store(46u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    let mut on_mst = IrBuilder::new();
    on_mst.binop(V_T1, BinOpKind::Eq, V_C, 0x7Fu64);
    on_mst.guard_reject(V_T1);
    emit_decode_mem_disp32(&mut on_mst);
    emit_ct_mem_store(&mut on_mst, true);
    on_mst.store(47u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_f3.if_zero(V_T1, on_mst.build(), on_mld.build());

    // Optional REX + 0x0F or 1-byte opcodes
    let mut br_std = IrBuilder::new();
    br_std.binop(V_T1, BinOpKind::And, V_B, 0xF0u64);
    br_std.binop(V_T1, BinOpKind::Eq, V_T1, 0x40u64);
    let mut parse_rex = IrBuilder::new();
    parse_rex.binop(V_T2, BinOpKind::And, V_B, 2u64);
    parse_rex.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    parse_rex.guard_reject(V_T2);
    parse_rex.store(1u64, MemWidth::U64, V_SCR, S_HAS_REX);
    parse_rex.binop(V_T2, BinOpKind::ShrU, V_B, 3u64);
    parse_rex.binop(V_T2, BinOpKind::And, V_T2, 1u64);
    parse_rex.store(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    parse_rex.binop(V_T2, BinOpKind::ShrU, V_B, 2u64);
    parse_rex.binop(V_T2, BinOpKind::And, V_T2, 1u64);
    parse_rex.store(V_T2, MemWidth::U64, V_SCR, S_REX_R);
    parse_rex.binop(V_T2, BinOpKind::And, V_B, 1u64);
    parse_rex.store(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    parse_rex.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    guard_avail(&mut parse_rex, V_CUR, 1, V_A, V_T1, V_T2);
    parse_rex.load(V_B, MemWidth::U8, V_CUR, 0);
    br_std.if_zero(V_T1, CheckIR::Seq(Vec::new()), parse_rex.build());
    br_std.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);

    // 0x0F two-byte opcodes
    br_std.binop(V_T1, BinOpKind::Eq, V_B, 0x0Fu64);
    let mut br_0f = IrBuilder::new();
    guard_avail(&mut br_0f, V_CUR, 1, V_A, V_T1, V_T2);
    br_0f.load(V_C, MemWidth::U8, V_CUR, 0);
    br_0f.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);

    br_0f.binop(V_T1, BinOpKind::Eq, V_C, 0x05u64);
    let mut on_sys = IrBuilder::new();
    on_sys.load(V_T2, MemWidth::U64, V_SCR, S_HAS_REX);
    on_sys.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_sys.guard_reject(V_T2);
    let mut ct_sys = IrBuilder::new();
    ct_sys.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    ct_sys.binop(V_T2, BinOpKind::And, V_G, 0x07C5u64);
    ct_sys.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    ct_sys.guard_reject(V_T2);
    on_sys.load(V_T1, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    on_sys.if_zero(V_T1, CheckIR::Seq(Vec::new()), ct_sys.build());
    emit_durability_syscall_step(&mut on_sys);
    on_sys.store(57u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_sys.build());

    br_0f.binop(V_T1, BinOpKind::Eq, V_C, 0x0Bu64);
    let mut on_ud2 = IrBuilder::new();
    on_ud2.load(V_T2, MemWidth::U64, V_SCR, S_HAS_REX);
    on_ud2.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_ud2.guard_reject(V_T2);
    on_ud2.store(56u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_ud2.build());

    br_0f.binop(V_T1, BinOpKind::Eq, V_C, 0xAEu64);
    let mut on_lf = IrBuilder::new();
    on_lf.load(V_T2, MemWidth::U64, V_SCR, S_HAS_REX);
    on_lf.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_lf.guard_reject(V_T2);
    guard_avail(&mut on_lf, V_CUR, 1, V_A, V_T1, V_T2);
    on_lf.load(V_T2, MemWidth::U8, V_CUR, 0);
    on_lf.binop(V_T2, BinOpKind::Eq, V_T2, 0xE8u64);
    on_lf.guard_reject(V_T2);
    on_lf.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_lf.store(55u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_lf.build());

    br_0f.binop(V_T1, BinOpKind::And, V_C, 0xF0u64);
    br_0f.binop(V_T1, BinOpKind::Eq, V_T1, 0x40u64);
    let mut on_cmov = IrBuilder::new();
    on_cmov.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_cmov.guard_reject(V_T2);
    guard_avail(&mut on_cmov, V_CUR, 1, V_A, V_T1, V_T2);
    on_cmov.load(V_B, MemWidth::U8, V_CUR, 0);
    on_cmov.binop(V_T2, BinOpKind::ShrU, V_B, 6u64);
    on_cmov.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
    on_cmov.guard_reject(V_T2);
    on_cmov.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_cmov.binop(V_E, BinOpKind::ShrU, V_B, 3u64);
    on_cmov.binop(V_E, BinOpKind::And, V_E, 7u64);
    on_cmov.load(V_T2, MemWidth::U64, V_SCR, S_REX_R);
    on_cmov.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_cmov.binop(V_E, BinOpKind::Or, V_E, V_T2);
    on_cmov.binop(V_D, BinOpKind::And, V_B, 7u64);
    on_cmov.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    on_cmov.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_cmov.binop(V_D, BinOpKind::Or, V_D, V_T2);
    emit_ct_rr(&mut on_cmov, 4);
    on_cmov.store(3u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_cmov.build());

    br_0f.binop(V_T1, BinOpKind::Eq, V_C, 0xAFu64);
    let mut on_imul = IrBuilder::new();
    on_imul.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_imul.guard_reject(V_T2);
    guard_avail(&mut on_imul, V_CUR, 1, V_A, V_T1, V_T2);
    on_imul.load(V_B, MemWidth::U8, V_CUR, 0);
    on_imul.binop(V_T2, BinOpKind::ShrU, V_B, 6u64);
    on_imul.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
    on_imul.guard_reject(V_T2);
    on_imul.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_imul.binop(V_E, BinOpKind::ShrU, V_B, 3u64);
    on_imul.binop(V_E, BinOpKind::And, V_E, 7u64);
    on_imul.load(V_T2, MemWidth::U64, V_SCR, S_REX_R);
    on_imul.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_imul.binop(V_E, BinOpKind::Or, V_E, V_T2);
    on_imul.binop(V_D, BinOpKind::And, V_B, 7u64);
    on_imul.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    on_imul.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_imul.binop(V_D, BinOpKind::Or, V_D, V_T2);
    emit_ct_rr(&mut on_imul, 1);
    on_imul.store(12u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_imul.build());

    br_0f.binop(V_T1, BinOpKind::And, V_C, 0xF0u64);
    br_0f.binop(V_T1, BinOpKind::Eq, V_T1, 0x80u64);
    let mut on_jcc = IrBuilder::new();
    on_jcc.load(V_T2, MemWidth::U64, V_SCR, S_HAS_REX);
    on_jcc.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_jcc.guard_reject(V_T2);
    guard_avail(&mut on_jcc, V_CUR, 4, V_A, V_T1, V_T2);
    on_jcc.binop(V_CUR, BinOpKind::Add, V_CUR, 4u64);
    let mut ct_jcc = IrBuilder::new();
    ct_jcc.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    ct_jcc.binop(V_T2, BinOpKind::ShrU, V_G, 16u64);
    ct_jcc.binop(V_T2, BinOpKind::And, V_T2, 1u64);
    ct_jcc.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    ct_jcc.guard_reject(V_T2);
    on_jcc.load(V_T1, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    on_jcc.if_zero(V_T1, CheckIR::Seq(Vec::new()), ct_jcc.build());
    on_jcc.store(35u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_jcc.build());

    br_0f.binop(V_T1, BinOpKind::And, V_C, 0xF0u64);
    br_0f.binop(V_T1, BinOpKind::Eq, V_T1, 0x90u64);
    let mut on_setcc = IrBuilder::new();
    on_setcc.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_setcc.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_setcc.guard_reject(V_T2);
    guard_avail(&mut on_setcc, V_CUR, 1, V_A, V_T1, V_T2);
    on_setcc.load(V_B, MemWidth::U8, V_CUR, 0);
    on_setcc.binop(V_T2, BinOpKind::ShrU, V_B, 3u64);
    on_setcc.binop(V_T2, BinOpKind::Eq, V_T2, 0x18u64);
    on_setcc.guard_reject(V_T2);
    on_setcc.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_setcc.store(31u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_setcc.build());

    br_0f.binop(V_T1, BinOpKind::Eq, V_C, 0xB6u64);
    let mut on_ld8 = IrBuilder::new();
    on_ld8.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_ld8.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_ld8.guard_reject(V_T2);
    emit_decode_mem_disp32(&mut on_ld8);
    emit_ct_mem_load(&mut on_ld8, false);
    on_ld8.store(38u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_ld8.build());

    br_0f.binop(V_T1, BinOpKind::Eq, V_C, 0xB7u64);
    let mut on_ld16 = IrBuilder::new();
    on_ld16.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_ld16.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_ld16.guard_reject(V_T2);
    emit_decode_mem_disp32(&mut on_ld16);
    emit_ct_mem_load(&mut on_ld16, false);
    on_ld16.store(39u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_0f.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_ld16.build());

    // 1-byte opcodes
    let mut br_1b = IrBuilder::new();
    br_1b.binop(V_T1, BinOpKind::And, V_B, 0xF8u64);
    br_1b.binop(V_T1, BinOpKind::Eq, V_T1, 0x50u64);
    let mut on_push = IrBuilder::new();
    on_push.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_push.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_push.guard_reject(V_T2);
    on_push.store(6u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_push.build());

    br_1b.binop(V_T1, BinOpKind::And, V_B, 0xF8u64);
    br_1b.binop(V_T1, BinOpKind::Eq, V_T1, 0x58u64);
    let mut on_pop = IrBuilder::new();
    on_pop.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_pop.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_pop.guard_reject(V_T2);
    on_pop.store(7u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_pop.build());

    br_1b.binop(V_T1, BinOpKind::And, V_B, 0xF8u64);
    br_1b.binop(V_T1, BinOpKind::Eq, V_T1, 0xB8u64);
    let mut on_movi = IrBuilder::new();
    on_movi.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_movi.guard_reject(V_T2);
    guard_avail(&mut on_movi, V_CUR, 8, V_A, V_T1, V_T2);
    on_movi.load(V_F, MemWidth::U64, V_CUR, 0);
    on_movi.binop(V_CUR, BinOpKind::Add, V_CUR, 8u64);
    on_movi.binop(V_E, BinOpKind::And, V_B, 7u64);
    on_movi.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    on_movi.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_movi.binop(V_E, BinOpKind::Or, V_E, V_T2);
    on_movi.binop(V_T1, BinOpKind::Eq, V_E, 0u64);
    let mut set_rax = IrBuilder::new();
    set_rax.store(V_F, MemWidth::U64, V_SCR, S_LAST_RAX);
    on_movi.if_zero(V_T1, CheckIR::Seq(Vec::new()), set_rax.build());
    emit_ct_clear_reg(&mut on_movi, V_E);
    on_movi.store(2u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_movi.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0x99u64);
    let mut on_cqo = IrBuilder::new();
    on_cqo.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_cqo.guard_reject(V_T2);
    on_cqo.store(14u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_cqo.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0xC3u64);
    let mut on_ret = IrBuilder::new();
    on_ret.load(V_T2, MemWidth::U64, V_SCR, S_HAS_REX);
    on_ret.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_ret.guard_reject(V_T2);
    on_ret.store(34u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_ret.build());

    for &(op, oid) in &[(0xE8u64, 33u64), (0xE9, 32)] {
        br_1b.binop(V_T1, BinOpKind::Eq, V_B, op);
        let mut s = IrBuilder::new();
        s.load(V_T2, MemWidth::U64, V_SCR, S_HAS_REX);
        s.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
        s.guard_reject(V_T2);
        guard_avail(&mut s, V_CUR, 4, V_A, V_T1, V_T2);
        s.binop(V_CUR, BinOpKind::Add, V_CUR, 4u64);
        s.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), s.build());
    }

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0x8Du64);
    let mut on_lea = IrBuilder::new();
    on_lea.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_lea.guard_reject(V_T2);
    guard_avail(&mut on_lea, V_CUR, 5, V_A, V_T1, V_T2);
    on_lea.load(V_C, MemWidth::U8, V_CUR, 0);
    on_lea.binop(V_T1, BinOpKind::And, V_C, 0xC7u64);
    on_lea.binop(V_T1, BinOpKind::Eq, V_T1, 5u64);
    let mut lea_rip = IrBuilder::new();
    lea_rip.binop(V_CUR, BinOpKind::Add, V_CUR, 5u64);
    lea_rip.store(5u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    let mut lea_rb = IrBuilder::new();
    emit_decode_mem_disp32(&mut lea_rb);
    lea_rb.let_var(V_C, V_D);
    lea_rb.let_var(V_D, V_E);
    lea_rb.let_var(V_E, V_C);
    emit_ct_rr(&mut lea_rb, 0);
    lea_rb.store(4u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    on_lea.if_zero(V_T1, lea_rb.build(), lea_rip.build());
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_lea.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0x88u64);
    let mut on_st8 = IrBuilder::new();
    on_st8.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_st8.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_st8.guard_reject(V_T2);
    emit_decode_mem_disp32(&mut on_st8);
    emit_ct_mem_store(&mut on_st8, false);
    on_st8.store(42u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_st8.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0x8Bu64);
    let mut on_ld3264 = IrBuilder::new();
    emit_decode_mem_disp32(&mut on_ld3264);
    emit_ct_mem_load(&mut on_ld3264, false);
    on_ld3264.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_ld3264.binop(V_T2, BinOpKind::Add, V_T2, 40u64);
    on_ld3264.store(V_T2, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_ld3264.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0x89u64);
    let mut on_89 = IrBuilder::new();
    guard_avail(&mut on_89, V_CUR, 1, V_A, V_T1, V_T2);
    on_89.load(V_C, MemWidth::U8, V_CUR, 0);
    on_89.binop(V_T1, BinOpKind::ShrU, V_C, 6u64);
    on_89.binop(V_T1, BinOpKind::Eq, V_T1, 3u64);
    let mut is_movrr = IrBuilder::new();
    is_movrr.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    is_movrr.binop(V_D, BinOpKind::ShrU, V_C, 3u64);
    is_movrr.binop(V_D, BinOpKind::And, V_D, 7u64);
    is_movrr.load(V_T2, MemWidth::U64, V_SCR, S_REX_R);
    is_movrr.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    is_movrr.binop(V_D, BinOpKind::Or, V_D, V_T2);
    is_movrr.binop(V_E, BinOpKind::And, V_C, 7u64);
    is_movrr.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    is_movrr.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    is_movrr.binop(V_E, BinOpKind::Or, V_E, V_T2);
    emit_ct_rr(&mut is_movrr, 0);
    is_movrr.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    is_movrr.binop(V_T2, BinOpKind::Sub, 1u64, V_T2);
    is_movrr.store(V_T2, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    let mut is_st3264 = IrBuilder::new();
    emit_decode_mem_disp32(&mut is_st3264);
    emit_ct_mem_store(&mut is_st3264, false);
    is_st3264.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    is_st3264.binop(V_T2, BinOpKind::Add, V_T2, 44u64);
    is_st3264.store(V_T2, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    on_89.if_zero(V_T1, is_st3264.build(), is_movrr.build());
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_89.build());

    for &(op, oid, ct_mode) in &[
        (0x01u64, 8u64, 1u8),
        (0x29, 10, 2),
        (0x21, 15, 1),
        (0x09, 17, 1),
        (0x31, 18, 2),
        (0x39, 28, 3),
        (0x85, 30, 3),
    ] {
        br_1b.binop(V_T1, BinOpKind::Eq, V_B, op);
        let mut s = IrBuilder::new();
        s.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
        s.guard_reject(V_T2);
        guard_avail(&mut s, V_CUR, 1, V_A, V_T1, V_T2);
        s.load(V_C, MemWidth::U8, V_CUR, 0);
        s.binop(V_T2, BinOpKind::ShrU, V_C, 6u64);
        s.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
        s.guard_reject(V_T2);
        s.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
        s.binop(V_D, BinOpKind::ShrU, V_C, 3u64);
        s.binop(V_D, BinOpKind::And, V_D, 7u64);
        s.load(V_T2, MemWidth::U64, V_SCR, S_REX_R);
        s.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
        s.binop(V_D, BinOpKind::Or, V_D, V_T2);
        s.binop(V_E, BinOpKind::And, V_C, 7u64);
        s.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
        s.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
        s.binop(V_E, BinOpKind::Or, V_E, V_T2);
        if ct_mode == 2 {
            s.binop(V_T1, BinOpKind::Or, V_D, V_E);
            let mut zrax = IrBuilder::new();
            zrax.store(0u64, MemWidth::U64, V_SCR, S_LAST_RAX);
            s.if_zero(V_T1, zrax.build(), CheckIR::Seq(Vec::new()));
        }
        emit_ct_rr(&mut s, ct_mode);
        s.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), s.build());
    }

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0x81u64);
    let mut on_81 = IrBuilder::new();
    on_81.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_81.guard_reject(V_T2);
    guard_avail(&mut on_81, V_CUR, 5, V_A, V_T1, V_T2);
    on_81.load(V_C, MemWidth::U8, V_CUR, 0);
    on_81.binop(V_T2, BinOpKind::ShrU, V_C, 6u64);
    on_81.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
    on_81.guard_reject(V_T2);
    on_81.binop(V_CUR, BinOpKind::Add, V_CUR, 5u64);
    on_81.binop(V_D, BinOpKind::ShrU, V_C, 3u64);
    on_81.binop(V_D, BinOpKind::And, V_D, 7u64);
    on_81.binop(V_E, BinOpKind::And, V_C, 7u64);
    on_81.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    on_81.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_81.binop(V_E, BinOpKind::Or, V_E, V_T2);
    for &(ext, oid) in &[(0u64, 9u64), (4, 16), (5, 11), (7, 29)] {
        on_81.binop(V_T1, BinOpKind::Eq, V_D, ext);
        let mut s = IrBuilder::new();
        s.let_var(V_D, V_E);
        emit_ct_rr(&mut s, 3);
        s.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        on_81.if_zero(V_T1, CheckIR::Seq(Vec::new()), s.build());
    }
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_81.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0xF7u64);
    let mut on_f7 = IrBuilder::new();
    on_f7.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_f7.guard_reject(V_T2);
    guard_avail(&mut on_f7, V_CUR, 1, V_A, V_T1, V_T2);
    on_f7.load(V_C, MemWidth::U8, V_CUR, 0);
    on_f7.binop(V_T2, BinOpKind::ShrU, V_C, 6u64);
    on_f7.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
    on_f7.guard_reject(V_T2);
    on_f7.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_f7.binop(V_D, BinOpKind::ShrU, V_C, 3u64);
    on_f7.binop(V_D, BinOpKind::And, V_D, 7u64);
    on_f7.binop(V_E, BinOpKind::And, V_C, 7u64);
    on_f7.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    on_f7.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_f7.binop(V_E, BinOpKind::Or, V_E, V_T2);
    on_f7.binop(V_T1, BinOpKind::Eq, V_D, 4u64);
    let mut on_mul = IrBuilder::new();
    on_mul.store(13u64, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    on_f7.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_mul.build());
    for &(ext, oid) in &[(6u64, 26u64), (7, 27)] {
        on_f7.binop(V_T1, BinOpKind::Eq, V_D, ext);
        let mut on_div = IrBuilder::new();
        let mut ct_div = IrBuilder::new();
        ct_div.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
        ct_div.binop(V_T2, BinOpKind::ShrU, V_G, V_E);
        ct_div.binop(V_T2, BinOpKind::And, V_T2, 1u64);
        ct_div.binop(V_H, BinOpKind::And, V_G, 5u64);
        ct_div.binop(V_T2, BinOpKind::Or, V_T2, V_H);
        ct_div.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
        ct_div.guard_reject(V_T2);
        on_div.load(V_T2, MemWidth::U64, V_SCR, S_CT_ACTIVE);
        on_div.if_zero(V_T2, CheckIR::Seq(Vec::new()), ct_div.build());
        on_div.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        on_f7.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_div.build());
    }
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_f7.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0xD3u64);
    let mut on_d3 = IrBuilder::new();
    on_d3.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_d3.guard_reject(V_T2);
    guard_avail(&mut on_d3, V_CUR, 1, V_A, V_T1, V_T2);
    on_d3.load(V_C, MemWidth::U8, V_CUR, 0);
    on_d3.binop(V_T2, BinOpKind::ShrU, V_C, 6u64);
    on_d3.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
    on_d3.guard_reject(V_T2);
    on_d3.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_d3.binop(V_D, BinOpKind::ShrU, V_C, 3u64);
    on_d3.binop(V_D, BinOpKind::And, V_D, 7u64);
    for &(ext, oid) in &[(4u64, 19u64), (5, 21), (7, 23)] {
        on_d3.binop(V_T1, BinOpKind::Eq, V_D, ext);
        let mut s = IrBuilder::new();
        s.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        on_d3.if_zero(V_T1, CheckIR::Seq(Vec::new()), s.build());
    }
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_d3.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0xC1u64);
    let mut on_c1 = IrBuilder::new();
    on_c1.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_c1.guard_reject(V_T2);
    guard_avail(&mut on_c1, V_CUR, 2, V_A, V_T1, V_T2);
    on_c1.load(V_C, MemWidth::U8, V_CUR, 0);
    on_c1.binop(V_T2, BinOpKind::ShrU, V_C, 6u64);
    on_c1.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
    on_c1.guard_reject(V_T2);
    on_c1.binop(V_CUR, BinOpKind::Add, V_CUR, 2u64);
    on_c1.binop(V_D, BinOpKind::ShrU, V_C, 3u64);
    on_c1.binop(V_D, BinOpKind::And, V_D, 7u64);
    for &(ext, oid) in &[(1u64, 25u64), (4, 20), (5, 22), (7, 24)] {
        on_c1.binop(V_T1, BinOpKind::Eq, V_D, ext);
        let mut s = IrBuilder::new();
        s.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        on_c1.if_zero(V_T1, CheckIR::Seq(Vec::new()), s.build());
    }
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_c1.build());

    br_1b.binop(V_T1, BinOpKind::Eq, V_B, 0xFFu64);
    let mut on_ff = IrBuilder::new();
    on_ff.load(V_T2, MemWidth::U64, V_SCR, S_REX_W);
    on_ff.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    on_ff.guard_reject(V_T2);
    guard_avail(&mut on_ff, V_CUR, 1, V_A, V_T1, V_T2);
    on_ff.load(V_C, MemWidth::U8, V_CUR, 0);
    on_ff.binop(V_T2, BinOpKind::ShrU, V_C, 6u64);
    on_ff.binop(V_T2, BinOpKind::Eq, V_T2, 3u64);
    on_ff.guard_reject(V_T2);
    on_ff.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    on_ff.binop(V_D, BinOpKind::ShrU, V_C, 3u64);
    on_ff.binop(V_D, BinOpKind::And, V_D, 7u64);
    on_ff.binop(V_E, BinOpKind::And, V_C, 7u64);
    on_ff.load(V_T2, MemWidth::U64, V_SCR, S_REX_B);
    on_ff.binop(V_T2, BinOpKind::Shl, V_T2, 3u64);
    on_ff.binop(V_E, BinOpKind::Or, V_E, V_T2);
    let mut ct_ind = IrBuilder::new();
    ct_ind.load(V_G, MemWidth::U64, V_SCR, S_TAINT_MASK);
    ct_ind.binop(V_T2, BinOpKind::ShrU, V_G, V_E);
    ct_ind.binop(V_T2, BinOpKind::And, V_T2, 1u64);
    ct_ind.binop(V_T2, BinOpKind::Eq, V_T2, 0u64);
    ct_ind.guard_reject(V_T2);
    on_ff.load(V_T2, MemWidth::U64, V_SCR, S_CT_ACTIVE);
    on_ff.if_zero(V_T2, CheckIR::Seq(Vec::new()), ct_ind.build());
    for &(ext, oid) in &[(2u64, 36u64), (4, 37)] {
        on_ff.binop(V_T1, BinOpKind::Eq, V_D, ext);
        let mut s = IrBuilder::new();
        s.store(oid, MemWidth::U64, V_SCR, S_DEC_OP_ID);
        on_ff.if_zero(V_T1, CheckIR::Seq(Vec::new()), s.build());
    }
    br_1b.if_zero(V_T1, CheckIR::Seq(Vec::new()), on_ff.build());

    br_std.if_zero(V_T1, br_1b.build(), br_0f.build());
    not_66.if_zero(V_T1, br_std.build(), br_f3.build());
    dec_lp.if_zero(V_T1, not_66.build(), br_66.build());

    // Enforce decoded op_id < 58 (rejects ANY out-of-subset byte/opcode!)
    dec_lp.load(V_D, MemWidth::U64, V_SCR, S_DEC_OP_ID);
    dec_lp.binop(V_T1, BinOpKind::LtU, V_D, 58u64);
    dec_lp.guard_reject(V_T1);

    // Verify per-instruction witness op_id in block_map[8..]
    dec_lp.load(V_E, MemWidth::U64, V_SCR, S_MAP_CUR);
    dec_lp.load(V_F, MemWidth::U64, V_SCR, S_MAP_END);
    dec_lp.binop(V_T1, BinOpKind::LtU, V_E, V_F);
    dec_lp.guard_reject(V_T1);
    dec_lp.load(V_T2, MemWidth::U8, V_E, 0);
    dec_lp.binop(V_T1, BinOpKind::Eq, V_D, V_T2);
    dec_lp.guard_reject(V_T1);
    dec_lp.binop(V_E, BinOpKind::Add, V_E, 1u64);
    dec_lp.store(V_E, MemWidth::U64, V_SCR, S_MAP_CUR);

    dec_lp.binop(V_T1, BinOpKind::LtU, V_CUR, V_A);
    b.while_nz(V_T1, LoopInvHol::named("x86_64_58op_decode_ct_dur"), dec_lp.build());

    // Post-loop: block_map fully consumed
    b.load(V_T1, MemWidth::U64, V_SCR, S_MAP_CUR);
    b.load(V_T2, MemWidth::U64, V_SCR, S_MAP_END);
    b.binop(V_T1, BinOpKind::Eq, V_T1, V_T2);
    b.guard_reject(V_T1);

    // Post-loop: if dur_active == 1 (DurableStore), require dur_state == 6!
    b.load(V_T1, MemWidth::U64, V_SCR, S_DUR_ACTIVE);
    let mut chk_dur_done = IrBuilder::new();
    chk_dur_done.load(V_T2, MemWidth::U64, V_SCR, S_DUR_STATE);
    chk_dur_done.binop(V_T2, BinOpKind::Eq, V_T2, 6u64);
    chk_dur_done.guard_reject(V_T2);
    b.if_zero(V_T1, CheckIR::Seq(Vec::new()), chk_dur_done.build());

    // Phase 3: Cert-to-Claim Binding Check
    b.load(V_T1, MemWidth::U64, V_SCR, S_CERT_KIND);
    b.load(V_T2, MemWidth::U64, V_SCR, S_EXP_KIND);
    b.binop(V_T1, BinOpKind::Eq, V_T1, V_T2);
    b.guard_reject(V_T1);

    b.load(V_T1, MemWidth::U64, V_SCR, S_IMG_LEN);
    b.load(V_T2, MemWidth::U64, V_SCR, S_EXP_LEN);
    b.binop(V_T1, BinOpKind::Eq, V_T1, V_T2);
    b.guard_reject(V_T1);

    b.load(V_T1, MemWidth::U64, V_SCR, S_IMG_HASH);
    b.load(V_T2, MemWidth::U64, V_SCR, S_EXP_HASH);
    b.binop(V_T1, BinOpKind::Eq, V_T1, V_T2);
    b.guard_reject(V_T1);

    b.ret(ReturnCode::Accept);
}

/// Compiles `K_x86_64_eval` from `CheckIR` into `ChkISA` bytecode via `CheckerForge`.
pub fn compile_kx86_64_eval(
    sig_ctx_prefix: &[u8],
    case_tails: &[(u64, Vec<u8>, u16, u64, u64)],
) -> Result<Kx64Compiled, String> {
    // Probe Phase 0 + Phase 0.4 (empty cert -> Fallback) length
    let mut p0 = IrBuilder::new();
    emit_load_header(
        &mut p0,
        PkgHeaderVars {
            cur: V_CUR,
            pkg_end: V_PKG_END,
            cert_end: V_CERT_END,
            tmp: V_T1,
        },
    );
    p0.binop(V_T1, BinOpKind::Sub, V_CERT_END, V_PKG_END);
    p0.guard_fallback(V_T1);
    let p0_comp = lower_check_ir(&p0.build()).map_err(|e| format!("p0 probe: {e}"))?;
    let sig_ctx_start_pc = [p0_comp.pc_reject, p0_comp.pc_fallback]
        .into_iter()
        .flatten()
        .map(usize::from)
        .min()
        .unwrap_or(p0_comp.n_instrs);

    // Build full program:
    // Phase 0 (header) -> Phase 0.4 (empty cert -> Fallback) -> Phase 0.5 (Rule 5.4 sig+ctx)
    // -> Phase 0.75 (claim len + tail bytes dispatch under InvMemRo)
    // -> Phase 1+2+3 (shared WK6C + FNV-1a + ELF64 W^X/NX + 58-op decode + CT_TAINT + PosixDisk + binding -> Accept)
    let mut full = IrBuilder::new();
    emit_load_header(
        &mut full,
        PkgHeaderVars {
            cur: V_CUR,
            pkg_end: V_PKG_END,
            cert_end: V_CERT_END,
            tmp: V_T1,
        },
    );
    full.binop(V_T1, BinOpKind::Sub, V_CERT_END, V_PKG_END);
    full.guard_fallback(V_T1);
    let sig_ctx_spec = emit_check_bytes_exact_chunked(
        &mut full,
        V_CUR,
        136,
        sig_ctx_prefix,
        V_T1,
        V_T2,
        ReturnCode::Reject,
    );

    // Probe PC right after sig_ctx check
    let mut p1 = IrBuilder::new();
    emit_load_header(
        &mut p1,
        PkgHeaderVars {
            cur: V_CUR,
            pkg_end: V_PKG_END,
            cert_end: V_CERT_END,
            tmp: V_T1,
        },
    );
    p1.binop(V_T1, BinOpKind::Sub, V_CERT_END, V_PKG_END);
    p1.guard_fallback(V_T1);
    let _ = emit_check_bytes_exact_chunked(
        &mut p1,
        V_CUR,
        136,
        sig_ctx_prefix,
        V_T1,
        V_T2,
        ReturnCode::Reject,
    );
    let p1_comp = lower_check_ir(&p1.build()).map_err(|e| format!("p1 probe: {e}"))?;
    let sig_ctx_end_pc = [p1_comp.pc_reject, p1_comp.pc_fallback]
        .into_iter()
        .flatten()
        .map(usize::from)
        .min()
        .unwrap_or(p1_comp.n_instrs);
    let dispatch_start_pc = sig_ctx_end_pc;

    // Phase 0.75: Nested IfZero dispatch over the 4 canonical corpus cases (all under InvMemRo!).
    // Dynamically selects 2 byte offsets `(d_off0, d_off1) < 255` within `case_tails` whose pair
    // `(tail[d_off0], tail[d_off1])` uniquely distinguishes all 4 cases!
    let min_tail = case_tails
        .iter()
        .map(|(_, t, _, _, _)| t.len())
        .min()
        .unwrap_or(0)
        .min(255);
    let mut disc_pair: Option<(u8, u8)> = None;
    'find_disc: for o0 in 0..min_tail {
        for o1 in o0..min_tail {
            let mut seen = Vec::with_capacity(case_tails.len());
            let mut unique = true;
            for (_, t, _, _, _) in case_tails {
                let tag = (t[o0], t[o1]);
                if seen.contains(&tag) {
                    unique = false;
                    break;
                }
                seen.push(tag);
            }
            if unique {
                disc_pair = Some((o0 as u8, o1 as u8));
                break 'find_disc;
            }
        }
    }
    let (d_off0, d_off1) = disc_pair.ok_or_else(|| {
        "could not find 2-byte discriminator within first 255 bytes of case_tails".to_string()
    })?;

    let tail_base_off = 136u64 + sig_ctx_prefix.len() as u64;
    let mut tail_specs = Vec::with_capacity(case_tails.len());
    let mut chain = CheckIR::Return(ReturnCode::Reject);
    for (idx, (full_len, tail_bytes, ck, ilen, ihash)) in case_tails.iter().enumerate().rev() {
        let d0 = tail_bytes[usize::from(d_off0)];
        let d1 = tail_bytes[usize::from(d_off1)];
        let disc_tag = u64::from(d0) | (u64::from(d1) << 8);

        let mut br = IrBuilder::new();
        // Straight-line claim_len check (`load32(0 + 128) == full_len`) under InvMemRo
        br.let_const(V_B, 0);
        br.load(V_C, MemWidth::U32, V_B, 128);
        br.binop(V_D, BinOpKind::Eq, V_C, *full_len);
        br.guard_reject(V_D);
        // Exact canonical tail-byte verification under InvMemRo
        let spec = emit_check_bytes_exact_chunked(
            &mut br,
            V_CUR,
            tail_base_off,
            tail_bytes,
            V_T1,
            V_T2,
            ReturnCode::Reject,
        );
        // Goal `C_PROV_HOLW_V2(vp)` is ALREADY proved at this exact PC!
        br.let_const(V_SCR, SCRATCH_REGION_0);
        br.store(u64::from(*ck), MemWidth::U64, V_SCR, S_EXP_KIND);
        br.store(*ilen, MemWidth::U64, V_SCR, S_EXP_LEN);
        br.store(*ihash, MemWidth::U64, V_SCR, S_EXP_HASH);
        tail_specs.push((idx, *full_len, tail_bytes.clone(), spec));

        let mut wrapper = IrBuilder::new();
        wrapper.let_const(V_B, tail_base_off);
        wrapper.load(V_C, MemWidth::U8, V_B, d_off0);
        wrapper.load(V_D, MemWidth::U8, V_B, d_off1);
        wrapper.binop(V_D, BinOpKind::Shl, V_D, 8u64);
        wrapper.binop(V_C, BinOpKind::Or, V_C, V_D);
        wrapper.binop(V_D, BinOpKind::Eq, V_C, disc_tag);
        wrapper.if_zero(V_D, chain, br.build());
        chain = wrapper.build();
    }
    tail_specs.reverse();
    full.push(chain);

    // Phase 1+2+3 (shared across all 4 cases!)
    emit_wk6c_elf_decode_ct_durability(&mut full);

    let ir = full.build();
    let compiled = lower_check_ir(&ir).map_err(|e| format!("lower K_x86_64_eval: {e}"))?;

    // Recover exact per-branch PCs by walking the `IfZero` chain from `dispatch_start_pc`
    let mut branches = Vec::with_capacity(tail_specs.len());
    let mut cur_pc = dispatch_start_pc;
    for (idx, full_len, tail_bytes, spec) in tail_specs {
        let mut disp_jz_pc = cur_pc;
        while disp_jz_pc < compiled.n_instrs {
            if let Some(w) = compiled.instr_at(disp_jz_pc) {
                if w[0] == archive_theories::chkvm::OP_JZ {
                    break;
                }
            }
            disp_jz_pc += 1;
        }
        let disp_jz_w = compiled
            .instr_at(disp_jz_pc)
            .ok_or_else(|| format!("missing dispatch JZ for branch {idx}"))?;
        let next_branch_pc = usize::from(u16::from_le_bytes([disp_jz_w[2], disp_jz_w[3]]));
        let branch_start_pc = disp_jz_pc + 1;
        // Find the `guard_reject(V_D)` JZ for `claim_len == full_len`
        let mut len_guard_jz_pc = branch_start_pc;
        while len_guard_jz_pc < compiled.n_instrs {
            if let Some(w) = compiled.instr_at(len_guard_jz_pc) {
                if w[0] == archive_theories::chkvm::OP_JZ {
                    break;
                }
            }
            len_guard_jz_pc += 1;
        }
        branches.push(ClaimBranchMeta {
            case_idx: idx,
            full_claim_len: full_len,
            tail_bytes,
            tail_spec: spec,
            branch_start_pc,
            len_guard_jz_pc,
            tail_start_pc: len_guard_jz_pc + 1,
            next_branch_pc,
        });
        cur_pc = next_branch_pc;
    }

    let fallback_pc = compiled
        .pc_fallback
        .map(usize::from)
        .ok_or_else(|| "missing pc_fallback".to_string())?;
    let reject_pc = compiled
        .pc_reject
        .map(usize::from)
        .ok_or_else(|| "missing pc_reject".to_string())?;

    Ok(Kx64Compiled {
        compiled,
        sig_ctx_spec,
        sig_ctx_start_pc,
        sig_ctx_end_pc,
        dispatch_start_pc,
        branches,
        fallback_pc,
        reject_pc,
    })
}
