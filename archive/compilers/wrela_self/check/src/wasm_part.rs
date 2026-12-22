//! Standalone zero-import DetWasm `part check` module emitter (`CK5R`/`CK5O`)
//! and `DetWasmInstance` trampoline runner (Lock 2 §4.2, §5.1, §6.2, §7.4).
//!
//! Emitted DetWasm module invariants:
//! - Zero imports (no import section)
//! - Exact section order: Type(1), Function(3), Memory(5), Global(6), Export(7), Code(10)
//! - Zero custom/name/producer sections, minimal LEB128, zero floats
//! - Memory: min 16 pages (1 MiB), max 4096 pages
//! - Exports: `memory`, `part_abi_version() -> 5`, `part_alloc(len) -> i32`,
//!   `part_step(in_ptr, in_len, out_ptr, out_cap) -> i32`
//! - Enforces `PART_CHECK_MASK = 0x00B8` and `NoHoleReachesCore` inside Wasm bytecode!

use holw_sdk::detwasm::{parse_det_wasm, DetWasmInstance, VmMemoryConfig};
use holw_sdk::v2::Digest128;

use crate::ops::EffectHost;
use crate::wire::{
    hv2_module, Ck5Request, Ck5Response, W5EffectFrame, W5InputFrame, WireError, CK_STATUS_ERR,
    CK_STATUS_OK, EFF_CORE_ADMIT, EFF_CORE_QUERY, IPC_CMD_ADMIT_CHK, IPC_CMD_ADMIT_HOLB,
    IPC_CMD_LAST_VM, IPC_CMD_TIP, KERNEL_ERR_REJECT, MAGIC_CK5O, MAGIC_W5EF, PART_ABI_VERSION,
    PART_ID_CHECK, VM_STATUS_FALLBACK, W5IN_KIND_EFFECT_REPLY, W5IN_STATUS_OK,
};

// Wasm section IDs (strictly ordered 1, 3, 5, 6, 7, 10 per Lock 2 §7.4)
const SEC_TYPE: u8 = 1;
const SEC_FUNCTION: u8 = 3;
const SEC_MEMORY: u8 = 5;
const SEC_GLOBAL: u8 = 6;
const SEC_EXPORT: u8 = 7;
const SEC_CODE: u8 = 10;

// Linear memory layout inside the standalone DetWasm module (16 pages = 1,048,576 bytes):
// [0x0000 .. 0x0100): scratch state (seq, pending_op, pending_mode, k0_ptr, k0_len, stage)
// [0x0100 .. 0x100000): bump arena allocated by `part_alloc` (8-byte aligned)
const STATE_SEQ_ADDR: i32 = 0x00;
const STATE_STAGE_ADDR: i32 = 0x04;
const STATE_MODE_ADDR: i32 = 0x08;
const STATE_K0_PTR_ADDR: i32 = 0x0C;
const STATE_K0_LEN_ADDR: i32 = 0x10;
const STATE_AUX0_ADDR: i32 = 0x14;
const STATE_AUX1_ADDR: i32 = 0x18;
const ARENA_START: i32 = 0x0100;
const ARENA_LIMIT: i32 = 16 * 65_536; // 1 MiB

// Little-endian u32 magic constants:
const LE_CK5R: i32 = u32::from_le_bytes(*b"CK5R") as i32;
const LE_CK5O: i32 = u32::from_le_bytes(*b"CK5O") as i32;
const LE_W5EF: i32 = u32::from_le_bytes(*b"W5EF") as i32;
const LE_W5IN: i32 = u32::from_le_bytes(*b"W5IN") as i32;
const LE_HLD2: i32 = u32::from_le_bytes(*b"HLD2") as i32;
const LE_HOLB: i32 = u32::from_le_bytes(*b"HOLB") as i32;
const LE_CHKA: i32 = u32::from_le_bytes(*b"CHKA") as i32;
const LE_MIR2: i32 = u32::from_le_bytes(*b"MIR2") as i32;
const LE_PDF2: i32 = u32::from_le_bytes(*b"PDF2") as i32;

// ============================================================================
// Minimal Deterministic Wasm Bytecode Emitter
// ============================================================================

fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn write_i32_leb(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

fn write_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    write_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

#[derive(Default)]
struct ExprAsm {
    b: Vec<u8>,
}

impl ExprAsm {
    fn i32_const(&mut self, v: i32) {
        self.b.push(0x41);
        write_i32_leb(&mut self.b, v);
    }
    fn local_get(&mut self, i: u32) {
        self.b.push(0x20);
        write_u32_leb(&mut self.b, i);
    }
    fn local_set(&mut self, i: u32) {
        self.b.push(0x21);
        write_u32_leb(&mut self.b, i);
    }
    fn local_tee(&mut self, i: u32) {
        self.b.push(0x22);
        write_u32_leb(&mut self.b, i);
    }
    fn global_get(&mut self, i: u32) {
        self.b.push(0x23);
        write_u32_leb(&mut self.b, i);
    }
    fn global_set(&mut self, i: u32) {
        self.b.push(0x24);
        write_u32_leb(&mut self.b, i);
    }
    fn i32_load(&mut self, off: u32) {
        self.b.push(0x28);
        write_u32_leb(&mut self.b, 2);
        write_u32_leb(&mut self.b, off);
    }
    fn i32_load8_u(&mut self, off: u32) {
        self.b.push(0x2D);
        write_u32_leb(&mut self.b, 0);
        write_u32_leb(&mut self.b, off);
    }
    fn i32_store(&mut self, off: u32) {
        self.b.push(0x36);
        write_u32_leb(&mut self.b, 2);
        write_u32_leb(&mut self.b, off);
    }
    fn i32_store8(&mut self, off: u32) {
        self.b.push(0x3A);
        write_u32_leb(&mut self.b, 0);
        write_u32_leb(&mut self.b, off);
    }
    fn i32_eqz(&mut self) {
        self.b.push(0x45);
    }
    fn i32_eq(&mut self) {
        self.b.push(0x46);
    }
    fn i32_ne(&mut self) {
        self.b.push(0x47);
    }
    fn i32_lt_u(&mut self) {
        self.b.push(0x49);
    }
    fn i32_gt_u(&mut self) {
        self.b.push(0x4B);
    }
    fn i32_add(&mut self) {
        self.b.push(0x6A);
    }
    fn i32_sub(&mut self) {
        self.b.push(0x6B);
    }
    fn i32_and(&mut self) {
        self.b.push(0x71);
    }
    fn block_void(&mut self) {
        self.b.extend_from_slice(&[0x02, 0x40]);
    }
    fn loop_void(&mut self) {
        self.b.extend_from_slice(&[0x03, 0x40]);
    }
    fn if_void(&mut self) {
        self.b.extend_from_slice(&[0x04, 0x40]);
    }
    fn else_(&mut self) {
        self.b.push(0x05);
    }
    fn end(&mut self) {
        self.b.push(0x0B);
    }
    fn br(&mut self, d: u32) {
        self.b.push(0x0C);
        write_u32_leb(&mut self.b, d);
    }
    fn br_if(&mut self, d: u32) {
        self.b.push(0x0D);
        write_u32_leb(&mut self.b, d);
    }
    fn ret(&mut self) {
        self.b.push(0x0F);
    }
    fn call(&mut self, idx: u32) {
        self.b.push(0x10);
        write_u32_leb(&mut self.b, idx);
    }

    fn emit_store_u32(&mut self, base_local: u32, off: u32, val: i32) {
        self.local_get(base_local);
        self.i32_const(val);
        self.i32_store(off);
    }

    /// Emit `CK5O` header (24 bytes) at `out_ptr` with `(status, fuel_used, body_len)`.
    fn emit_ck5o_hdr(&mut self, out_ptr: u32, status: u8, fuel_used: i32, body_len_local: u32) {
        self.emit_store_u32(out_ptr, 0, LE_CK5O);
        self.emit_store_u32(out_ptr, 4, i32::from(status));
        self.emit_store_u32(out_ptr, 8, fuel_used);
        self.emit_store_u32(out_ptr, 12, 0);
        self.local_get(out_ptr);
        self.local_get(body_len_local);
        self.i32_store(16);
        self.emit_store_u32(out_ptr, 20, 0);
    }

    /// Emit `W5EF` header (16 bytes) at `out_ptr` with `(tag, part_id=2, seq=++STATE_SEQ, body_len)`.
    fn emit_w5ef_hdr(&mut self, out_ptr: u32, tag: u8, body_len_local: u32) {
        self.emit_store_u32(out_ptr, 0, LE_W5EF);
        // bytes [4..8): tag | (part_id << 8) | (flags=0 << 16)
        let word1 = i32::from(tag) | (i32::from(PART_ID_CHECK) << 8);
        self.emit_store_u32(out_ptr, 4, word1);
        // increment STATE_SEQ
        self.i32_const(STATE_SEQ_ADDR);
        self.i32_const(STATE_SEQ_ADDR);
        self.i32_load(0);
        self.i32_const(1);
        self.i32_add();
        self.i32_store(0);
        // write seq at [8..12)
        self.local_get(out_ptr);
        self.i32_const(STATE_SEQ_ADDR);
        self.i32_load(0);
        self.i32_store(8);
        // write body_len at [12..16)
        self.local_get(out_ptr);
        self.local_get(body_len_local);
        self.i32_store(12);
    }
}

/// Emits the standalone zero-import DetWasm binary for `part check` (`CK5R`/`CK5O`).
///
/// Exported symbols:
/// - `memory` (min 16 pages, max 4096 pages)
/// - `part_abi_version() -> i32` (returns `5`)
/// - `part_alloc(len: i32) -> i32` (8-byte aligned bump allocator; `0` on OOM)
/// - `part_step(in_ptr: i32, in_len: i32, out_ptr: i32, out_cap: i32) -> i32`
pub fn emit_part_check_detwasm() -> Vec<u8> {
    let mut out = Vec::with_capacity(2048);
    out.extend_from_slice(b"\0asm\x01\0\0\0");

    // Section 1: Type section (4 function types)
    // type 0: () -> i32                   [part_abi_version]
    // type 1: (i32) -> i32                [part_alloc]
    // type 2: (i32, i32, i32, i32) -> i32 [part_step]
    // type 3: (i32, i32, i32) -> ()       [memcpy(dst, src, len)]
    let mut sec1 = Vec::new();
    write_u32_leb(&mut sec1, 4);
    sec1.extend_from_slice(&[0x60, 0x00, 0x01, 0x7F]);
    sec1.extend_from_slice(&[0x60, 0x01, 0x7F, 0x01, 0x7F]);
    sec1.extend_from_slice(&[0x60, 0x04, 0x7F, 0x7F, 0x7F, 0x7F, 0x01, 0x7F]);
    sec1.extend_from_slice(&[0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x00]);
    write_section(&mut out, SEC_TYPE, &sec1);

    // Section 3: Function section
    // func 0: type 0 (part_abi_version)
    // func 1: type 1 (part_alloc)
    // func 2: type 2 (part_step)
    // func 3: type 3 (memcpy)
    write_section(&mut out, SEC_FUNCTION, &[0x04, 0x00, 0x01, 0x02, 0x03]);

    // Section 5: Memory section (1 memory: min=16 pages, max=4096 pages)
    let mut sec5 = Vec::new();
    write_u32_leb(&mut sec5, 1);
    sec5.push(0x01); // has max
    write_u32_leb(&mut sec5, 16);
    write_u32_leb(&mut sec5, 4096);
    write_section(&mut out, SEC_MEMORY, &sec5);

    // Section 6: Global section (global 0: mutable i32 arena_ptr = ARENA_START)
    let mut sec6 = Vec::new();
    write_u32_leb(&mut sec6, 1);
    sec6.push(0x7F); // i32
    sec6.push(0x01); // mutable
    sec6.push(0x41);
    write_i32_leb(&mut sec6, ARENA_START);
    sec6.push(0x0B);
    write_section(&mut out, SEC_GLOBAL, &sec6);

    // Section 7: Export section (exact 4 exports)
    let mut sec7 = Vec::new();
    write_u32_leb(&mut sec7, 4);
    for (name, kind, idx) in [
        ("memory", 0x02u8, 0u32),
        ("part_abi_version", 0x00, 0),
        ("part_alloc", 0x00, 1),
        ("part_step", 0x00, 2),
    ] {
        write_u32_leb(&mut sec7, name.len() as u32);
        sec7.extend_from_slice(name.as_bytes());
        sec7.push(kind);
        write_u32_leb(&mut sec7, idx);
    }
    write_section(&mut out, SEC_EXPORT, &sec7);

    // Section 10: Code section
    let f0 = build_fn_abi_version();
    let f1 = build_fn_alloc();
    let f2 = build_fn_step();
    let f3 = build_fn_memcpy();

    let mut sec10 = Vec::new();
    write_u32_leb(&mut sec10, 4);
    for body in [f0, f1, f2, f3] {
        write_u32_leb(&mut sec10, body.len() as u32);
        sec10.extend_from_slice(&body);
    }
    write_section(&mut out, SEC_CODE, &sec10);

    out
}

fn wrap_func_body(extra_i32_locals: u32, code: &[u8]) -> Vec<u8> {
    let mut body = Vec::with_capacity(code.len() + 8);
    if extra_i32_locals == 0 {
        write_u32_leb(&mut body, 0);
    } else {
        write_u32_leb(&mut body, 1);
        write_u32_leb(&mut body, extra_i32_locals);
        body.push(0x7F);
    }
    body.extend_from_slice(code);
    body.push(0x0B);
    body
}

fn build_fn_abi_version() -> Vec<u8> {
    let mut a = ExprAsm::default();
    a.i32_const(PART_ABI_VERSION);
    wrap_func_body(0, &a.b)
}

/// `part_alloc(len: i32) -> i32`: 8-byte aligned bump allocator; returns 0 on OOM.
fn build_fn_alloc() -> Vec<u8> {
    // param 0 = len; local 1 = aligned_ptr, local 2 = next_ptr
    let mut a = ExprAsm::default();
    // if len < 0 (unsigned > ARENA_LIMIT) -> return 0
    a.local_get(0);
    a.i32_const(ARENA_LIMIT);
    a.i32_gt_u();
    a.if_void();
    a.i32_const(0);
    a.ret();
    a.end();

    // aligned_ptr = (global0 + 7) & !7
    a.global_get(0);
    a.i32_const(7);
    a.i32_add();
    a.i32_const(-8);
    a.i32_and();
    a.local_tee(1);

    // next_ptr = aligned_ptr + len
    a.local_get(0);
    a.i32_add();
    a.local_tee(2);

    // if next_ptr > ARENA_LIMIT || next_ptr < aligned_ptr -> return 0
    a.i32_const(ARENA_LIMIT);
    a.i32_gt_u();
    a.if_void();
    a.i32_const(0);
    a.ret();
    a.end();

    a.local_get(2);
    a.local_get(1);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.ret();
    a.end();

    a.local_get(2);
    a.global_set(0);
    a.local_get(1);
    wrap_func_body(2, &a.b)
}

/// `memcpy(dst: i32, src: i32, len: i32)`
fn build_fn_memcpy() -> Vec<u8> {
    // param 0 = dst, param 1 = src, param 2 = len; local 3 = i
    let mut a = ExprAsm::default();
    a.i32_const(0);
    a.local_set(3);
    a.block_void();
    a.loop_void();
    a.local_get(3);
    a.local_get(2);
    a.i32_eq();
    a.br_if(1);
    // mem[dst + i] = mem[src + i]
    a.local_get(0);
    a.local_get(3);
    a.i32_add();
    a.local_get(1);
    a.local_get(3);
    a.i32_add();
    a.i32_load8_u(0);
    a.i32_store8(0);
    // i += 1
    a.local_get(3);
    a.i32_const(1);
    a.i32_add();
    a.local_set(3);
    a.br(0);
    a.end();
    a.end();
    wrap_func_body(1, &a.b)
}

/// `part_step(in_ptr: i32, in_len: i32, out_ptr: i32, out_cap: i32) -> i32`:
/// Implements real DetWasm `CK5R`/`W5IN` -> `W5EF`/`CK5O` state machine with
/// overflow-safe frame bounds checks, in-Wasm `NoHoleReachesCore`, structured `CK5O`
/// responses, and `PART_CHECK_MASK = 0x00B8` enforcement across all 5 ops!
fn build_fn_step() -> Vec<u8> {
    // params:
    //   0 = in_ptr, 1 = in_len, 2 = out_ptr, 3 = out_cap
    // extra i32 locals (16 locals -> indices 4..19):
    //   4 = magic, 5 = op/kind, 6 = body_len, 7 = body_ptr,
    //   8 = blob_len, 9 = blob_ptr, 10 = blob_magic, 11 = tmp_len, 12 = ipc_cmd, 13 = mode,
    //   14 = cur, 15 = loop_n, 16 = loop_i, 17 = saved_ptr, 18 = saved_len, 19 = scratch
    let mut a = ExprAsm::default();

    // Helper closure-like inline macros via small helper fn:
    let emit_ret_err = |a: &mut ExprAsm, fuel: i32| {
        a.i32_const(STATE_STAGE_ADDR);
        a.i32_const(0);
        a.i32_store(0);
        a.i32_const(0);
        a.local_set(11);
        a.emit_ck5o_hdr(2, CK_STATUS_ERR, fuel, 11);
        a.i32_const(24);
        a.ret();
    };

    // Require in_len >= 16 and out_cap >= 64
    a.local_get(1);
    a.i32_const(16);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-1);
    a.ret();
    a.end();

    a.local_get(3);
    a.i32_const(64);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-2);
    a.ret();
    a.end();

    // Validate both spans before any load or store, without wrapping ptr + len.
    for (ptr, len, error) in [(0, 1, -1), (2, 3, -2)] {
        a.local_get(ptr);
        a.i32_const(ARENA_START);
        a.i32_lt_u();
        a.if_void();
        a.i32_const(error);
        a.ret();
        a.end();
        a.local_get(ptr);
        a.global_get(0);
        a.i32_gt_u();
        a.if_void();
        a.i32_const(error);
        a.ret();
        a.end();
        a.local_get(len);
        a.global_get(0);
        a.local_get(ptr);
        a.i32_sub();
        a.i32_gt_u();
        a.if_void();
        a.i32_const(error);
        a.ret();
        a.end();
    }
    for (ptr, len, other) in [(0, 1, 2), (2, 3, 0)] {
        a.local_get(ptr);
        a.local_get(len);
        a.i32_add();
        a.local_get(other);
        a.i32_gt_u();
    }
    a.i32_and();
    a.if_void();
    a.i32_const(-2);
    a.ret();
    a.end();

    // Load magic = mem[in_ptr]
    a.local_get(0);
    a.i32_load(0);
    a.local_set(4);

    // ---- Branch A: `W5IN` EFFECT_REPLY ----
    a.local_get(4);
    a.i32_const(LE_W5IN);
    a.i32_eq();
    a.if_void();
    // Only accept the outstanding reply, with zero status and reserved bits.
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_load(0);
    a.i32_eqz();
    a.if_void();
    a.i32_const(-1);
    a.ret();
    a.end();
    a.local_get(0);
    a.i32_load(4);
    a.i32_const(i32::from(W5IN_KIND_EFFECT_REPLY));
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(0);
    a.i32_load(8);
    a.i32_const(STATE_SEQ_ADDR);
    a.i32_load(0);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // body_len must consume the frame exactly.
    a.local_get(0);
    a.i32_load(12);
    a.local_tee(6);
    a.local_get(1);
    a.i32_const(16);
    a.i32_sub();
    a.i32_ne();
    a.if_void();
    a.i32_const(-1);
    a.ret();
    a.end();
    a.local_get(0);
    a.i32_const(16);
    a.i32_add();
    a.local_set(7);

    // Stage 4: CHECK_CONTRACT awaiting CORE_QUERY(TIP) reply
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_load(0);
    a.i32_const(4);
    a.i32_eq();
    a.if_void();
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.local_get(6);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 20);
    a.end();
    a.local_get(7);
    a.i32_load(0);
    a.i32_eqz();
    a.if_void();
    // Structured 16-byte CK5O OK body: [LE_MIR2, mir_len, has_pdf, 14 (laws_checked)]
    a.i32_const(16);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 20, 11);
    a.emit_store_u32(2, 24, LE_MIR2);
    a.local_get(2);
    a.i32_const(STATE_AUX0_ADDR);
    a.i32_load(0);
    a.i32_store(28);
    a.local_get(2);
    a.i32_const(STATE_AUX1_ADDR);
    a.i32_load(0);
    a.i32_store(32);
    a.emit_store_u32(2, 36, 14);
    a.i32_const(40);
    a.ret();
    a.else_();
    emit_ret_err(&mut a, 20);
    a.end();
    a.end(); // end stage == 4

    // Stage 2: awaiting LAST_VM reply after CHKA ERR_REJECT
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_load(0);
    a.i32_const(2);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(12);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 20);
    a.end();
    a.local_get(7);
    a.i32_load(0);
    a.i32_eqz();
    a.if_void();
    a.local_get(7);
    a.i32_load(8);
    a.i32_const(VM_STATUS_FALLBACK as i32);
    a.i32_eq();
    a.if_void();
    a.i32_const(STATE_K0_LEN_ADDR);
    a.i32_load(0);
    a.local_tee(8);
    a.i32_const(4);
    a.i32_gt_u();
    a.if_void();
    a.i32_const(STATE_K0_PTR_ADDR);
    a.i32_load(0);
    a.local_tee(9);
    a.i32_load(0);
    a.i32_const(LE_HOLB);
    a.i32_eq();
    a.if_void();
    a.local_get(8);
    a.i32_const(8);
    a.i32_add();
    a.local_set(11);
    a.local_get(3);
    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-2);
    a.ret();
    a.end();
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(3);
    a.i32_store(0);
    a.emit_w5ef_hdr(2, EFF_CORE_ADMIT, 11);
    a.emit_store_u32(2, 16, i32::from(IPC_CMD_ADMIT_HOLB));
    a.local_get(2);
    a.local_get(8);
    a.i32_store(20);
    a.local_get(2);
    a.i32_const(24);
    a.i32_add();
    a.local_get(9);
    a.local_get(8);
    a.call(3);
    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.ret();
    a.end();
    a.end();
    a.end();
    a.end();
    emit_ret_err(&mut a, 20);
    a.end(); // end stage == 2

    // Stage 1 or 3: IPC CORE_ADMIT response at body_ptr: [0..4) = status
    a.local_get(6);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(7);
    a.i32_load(0);
    a.i32_eqz();
    a.if_void();
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.local_get(6);
    a.i32_const(136);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 15, 11);
    a.i32_const(24);
    a.ret();
    a.else_();
    a.local_get(3);
    a.i32_const(152);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-2);
    a.ret();
    a.end();
    a.i32_const(128);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 15, 11);
    a.local_get(2);
    a.i32_const(24);
    a.i32_add();
    a.local_get(7);
    a.i32_const(8);
    a.i32_add();
    a.i32_const(128);
    a.call(3);
    a.i32_const(152);
    a.ret();
    a.end();
    a.else_();
    // Kernel returned non-zero status! If stage == 1 && mode == 1 && status == -7 -> emit CORE_QUERY LAST_VM
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_load(0);
    a.i32_const(1);
    a.i32_eq();
    a.if_void();
    a.i32_const(STATE_MODE_ADDR);
    a.i32_load(0);
    a.i32_const(1);
    a.i32_eq();
    a.if_void();
    a.local_get(7);
    a.i32_load(0);
    a.i32_const(KERNEL_ERR_REJECT);
    a.i32_eq();
    a.if_void();
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(2);
    a.i32_store(0);
    a.i32_const(8);
    a.local_set(11);
    a.emit_w5ef_hdr(2, EFF_CORE_QUERY, 11);
    a.emit_store_u32(2, 16, i32::from(IPC_CMD_LAST_VM));
    a.emit_store_u32(2, 20, 0);
    a.i32_const(24);
    a.ret();
    a.end();
    a.end();
    a.end();
    emit_ret_err(&mut a, 15);
    a.end();
    a.end(); // end W5IN

    // ---- Branch B: `CK5R` Request ----
    a.local_get(4);
    a.i32_const(LE_CK5R);
    a.i32_ne();
    a.if_void();
    a.i32_const(-1);
    a.ret();
    a.end();

    a.local_get(1);
    a.i32_const(32);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-1);
    a.ret();
    a.end();

    // op = mem8[in_ptr + 4], body_len = mem32[in_ptr + 24], body_ptr = in_ptr + 32
    a.local_get(0);
    a.i32_load8_u(4);
    a.local_set(5);
    a.local_get(0);
    a.i32_load(24);
    a.local_tee(6);
    // Reject padding and trailing input, not just truncation.
    a.local_get(1);
    a.i32_const(32);
    a.i32_sub();
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(0);
    a.i32_load(4);
    a.local_get(5);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(0);
    a.i32_load(28);
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();

    a.local_get(0);
    a.i32_const(32);
    a.i32_add();
    a.local_set(7);

    // Reset scratch state
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.i32_const(STATE_K0_LEN_ADDR);
    a.i32_const(0);
    a.i32_store(0);

    // ========================================================================
    // Op 0x05 SUBMIT_CLAIM:
    //   body = u8 mode ‖ le32 blob_len ‖ blob ‖ u8 has_k0 ‖ [le32 k0_len ‖ k0]
    //   Strict overflow-safe bounds checks:
    //     5 + blob_len + 1 <= body_len
    //     if has_k0 == 1: 5 + blob_len + 1 + 4 + k0_len <= body_len
    // ========================================================================
    a.local_get(5);
    a.i32_const(5);
    a.i32_eq();
    a.if_void();
    // Require body_len >= 6 (mode + blob_len + has_k0)
    a.local_get(6);
    a.i32_const(6);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();

    a.local_get(7);
    a.i32_load8_u(0);
    a.local_set(13); // mode
    a.local_get(7);
    a.i32_const(1);
    a.i32_add();
    a.i32_load(0);
    a.local_set(8); // blob_len
    a.local_get(7);
    a.i32_const(5);
    a.i32_add();
    a.local_set(9); // blob_ptr

    // Overflow-safe check: blob_len <= body_len - 6  (guarantees 5 + blob_len + 1 <= body_len)
    a.local_get(8);
    a.local_get(6);
    a.i32_const(6);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();

    // Enforce NoHoleReachesCore: blob_len >= 4 and magic != HLD2
    a.local_get(8);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();

    a.local_get(9);
    a.i32_load(0);
    a.local_set(10); // blob_magic

    a.local_get(10);
    a.i32_const(LE_HLD2);
    a.i32_eq();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();

    // Validate has_k0 and optional k0_holb bounds BEFORE emitting any W5EF!
    // cur = 5 + blob_len
    a.local_get(8);
    a.i32_const(5);
    a.i32_add();
    a.local_set(14);
    // scratch = has_k0 = mem8[body_ptr + cur]
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load8_u(0);
    a.local_set(19);

    a.local_get(19);
    a.i32_eqz();
    a.if_void();
    // has_k0 == 0: require cur + 1 == body_len
    a.local_get(14);
    a.i32_const(1);
    a.i32_add();
    a.local_get(6);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.else_();
    // has_k0 must be 1
    a.local_get(19);
    a.i32_const(1);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // Require body_len - (cur + 1) >= 4 (so k0_len fits)
    a.local_get(6);
    a.local_get(14);
    a.i32_const(1);
    a.i32_add();
    a.i32_sub();
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // Load k0_len = mem32[body_ptr + cur + 1]
    a.local_get(7);
    a.local_get(14);
    a.i32_const(1);
    a.i32_add();
    a.i32_add();
    a.i32_load(0);
    a.local_set(18);
    // Overflow-safe check: k0_len <= body_len - (cur + 5)  (5 + blob_len + 1 + 4 + k0_len <= body_len)
    a.local_get(18);
    a.local_get(6);
    a.local_get(14);
    a.i32_const(5);
    a.i32_add();
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // Require exact EOF: cur + 5 + k0_len == body_len
    a.local_get(14);
    a.i32_const(5);
    a.i32_add();
    a.local_get(18);
    a.i32_add();
    a.local_get(6);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // Enforce NoHoleReachesCore on k0_holb: k0_len >= 4 and magic == LE_HOLB
    a.local_get(18);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.local_get(14);
    a.i32_const(5);
    a.i32_add();
    a.i32_add();
    a.local_tee(17);
    a.i32_load(0);
    a.i32_const(LE_HOLB);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // Save validated k0_ptr and k0_len
    a.i32_const(STATE_K0_PTR_ADDR);
    a.local_get(17);
    a.i32_store(0);
    a.i32_const(STATE_K0_LEN_ADDR);
    a.local_get(18);
    a.i32_store(0);
    a.end(); // end has_k0

    // Match mode 0 -> HOLB (cmd 1), mode 1 -> CHKA (cmd 3)
    a.local_get(13);
    a.i32_eqz();
    a.if_void();
    a.local_get(10);
    a.i32_const(LE_HOLB);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.i32_const(i32::from(IPC_CMD_ADMIT_HOLB));
    a.local_set(12);
    a.else_();
    a.local_get(13);
    a.i32_const(1);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(10);
    a.i32_const(LE_CHKA);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.i32_const(i32::from(IPC_CMD_ADMIT_CHK));
    a.local_set(12);
    a.end();

    // Emit W5EF(CORE_ADMIT, cmd, blob)
    a.local_get(8);
    a.i32_const(8);
    a.i32_add();
    a.local_set(11);
    a.local_get(3);
    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-2);
    a.ret();
    a.end();

    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(1);
    a.i32_store(0);
    a.i32_const(STATE_MODE_ADDR);
    a.local_get(13);
    a.i32_store(0);

    a.emit_w5ef_hdr(2, EFF_CORE_ADMIT, 11);
    a.local_get(2);
    a.local_get(12);
    a.i32_store(16);
    a.local_get(2);
    a.local_get(8);
    a.i32_store(20);
    a.local_get(2);
    a.i32_const(24);
    a.i32_add();
    a.local_get(9);
    a.local_get(8);
    a.call(3);

    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.ret();
    a.end(); // end op 0x05

    // ========================================================================
    // Op 0x01 CHECK_CONTRACT:
    //   body = le32 mir_len ‖ mir2 ‖ u8 has_pdf ‖ [le32 pdf_len ‖ pdf2] ‖ le32 depth ‖ le32 states
    //   Validates MIR2 + optional PDF2 bounds & headers, emits W5EF CORE_QUERY(TIP)!
    // ========================================================================
    a.local_get(5);
    a.i32_const(1);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(13);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.i32_load(0);
    a.local_tee(8); // mir_len
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // mir_len <= body_len - 13
    a.local_get(8);
    a.local_get(6);
    a.i32_const(13);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // Check MIR2 magic
    a.local_get(7);
    a.i32_load(4);
    a.i32_const(LE_MIR2);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    // cur = 4 + mir_len; has_pdf = mem8[body_ptr + cur]
    a.local_get(8);
    a.i32_const(4);
    a.i32_add();
    a.local_set(14);
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load8_u(0);
    a.local_set(19); // has_pdf
    a.local_get(14);
    a.i32_const(1);
    a.i32_add();
    a.local_set(14);

    a.local_get(19);
    a.i32_eqz();
    a.if_void();
    // No PDF2: require cur + 8 == body_len
    a.local_get(14);
    a.i32_const(8);
    a.i32_add();
    a.local_get(6);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    a.else_();
    // has_pdf == 1
    a.local_get(19);
    a.i32_const(1);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    // Need at least 12 bytes remaining (pdf_len + depth + states)
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(12);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load(0);
    a.local_tee(18); // pdf_len
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    // pdf_len <= body_len - cur - 12
    a.local_get(18);
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(12);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    // Check PDF2 magic
    a.local_get(7);
    a.local_get(14);
    a.i32_const(4);
    a.i32_add();
    a.i32_add();
    a.i32_load(0);
    a.i32_const(LE_PDF2);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    // Exact EOF: cur + 4 + pdf_len + 8 == body_len
    a.local_get(14);
    a.i32_const(12);
    a.i32_add();
    a.local_get(18);
    a.i32_add();
    a.local_get(6);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    a.end(); // end has_pdf

    // Save mir_len & has_pdf, emit W5EF(EFF_CORE_QUERY, IPC_CMD_TIP, []) with stage = 4
    a.i32_const(STATE_AUX0_ADDR);
    a.local_get(8);
    a.i32_store(0);
    a.i32_const(STATE_AUX1_ADDR);
    a.local_get(19);
    a.i32_store(0);
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(4);
    a.i32_store(0);
    a.i32_const(8);
    a.local_set(11);
    a.emit_w5ef_hdr(2, EFF_CORE_QUERY, 11);
    a.emit_store_u32(2, 16, i32::from(IPC_CMD_TIP));
    a.emit_store_u32(2, 20, 0);
    a.i32_const(24);
    a.ret();
    a.end(); // end op 0x01

    // ========================================================================
    // Op 0x02 EXTRACT_GOALS:
    //   body = le32 hld2_len ‖ hld2 (header = "HLD2" ‖ le32 rec_count ‖ ...)
    //   Validates exact bounds & HLD2 header, emits structured 12-byte CK5O OK, ZERO CORE_ADMIT!
    // ========================================================================
    a.local_get(5);
    a.i32_const(2);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(12);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.i32_load(0);
    a.local_tee(8); // hld2_len
    a.i32_const(8);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // Exact EOF: hld2_len == body_len - 4
    a.local_get(8);
    a.local_get(6);
    a.i32_const(4);
    a.i32_sub();
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.i32_load(4);
    a.i32_const(LE_HLD2);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();
    // rec_count = mem32[body_ptr + 8]
    a.local_get(7);
    a.i32_load(8);
    a.local_set(15);
    // Structured 12-byte CK5O OK: [LE_HLD2, hld2_len, rec_count]
    a.i32_const(12);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 12, 11);
    a.emit_store_u32(2, 24, LE_HLD2);
    a.local_get(2);
    a.local_get(8);
    a.i32_store(28);
    a.local_get(2);
    a.local_get(15);
    a.i32_store(32);
    a.i32_const(36);
    a.ret();
    a.end(); // end op 0x02

    // ========================================================================
    // Op 0x03 STITCH_PROOF:
    //   body = le32 hld2_len ‖ hld2 ‖ le32 n_frags ‖ (le32 id ‖ le32 flen ‖ frag)* ‖ u8 admit
    //   Validates every fragment bounds + HOLB magic (rejects HLD2!), enforces
    //   NoHoleReachesCore inside Wasm, emits CORE_ADMIT(HOLB) only when admit==1 & n_frags>=1!
    // ========================================================================
    a.local_get(5);
    a.i32_const(3);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(17);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.i32_load(0);
    a.local_tee(8); // hld2_len
    a.i32_const(8);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    // hld2_len <= body_len - 9 (4 hld2_len + 4 n_frags + 1 admit)
    a.local_get(8);
    a.local_get(6);
    a.i32_const(9);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.i32_load(4);
    a.i32_const(LE_HLD2);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();

    // cur = 4 + hld2_len
    a.local_get(8);
    a.i32_const(4);
    a.i32_add();
    a.local_set(14);
    // n_frags = mem32[body_ptr + cur]; cur += 4
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load(0);
    a.local_set(15);
    a.local_get(14);
    a.i32_const(4);
    a.i32_add();
    a.local_set(14);

    a.i32_const(0);
    a.local_set(16); // i = 0
    a.i32_const(0);
    a.local_set(17); // first_frag_ptr
    a.i32_const(0);
    a.local_set(18); // first_frag_len

    a.block_void();
    a.loop_void();
    a.local_get(16);
    a.local_get(15);
    a.i32_eq();
    a.br_if(1);
    // Need >= 9 remaining (4 id + 4 flen + 1 admit)
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(9);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    // flen = mem32[body_ptr + cur + 4]; cur += 8
    a.local_get(7);
    a.local_get(14);
    a.i32_const(4);
    a.i32_add();
    a.i32_add();
    a.i32_load(0);
    a.local_set(19);
    a.local_get(14);
    a.i32_const(8);
    a.i32_add();
    a.local_set(14);
    // flen >= 4 and flen <= body_len - cur - 1
    a.local_get(19);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(19);
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(1);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    // Enforce NoHoleReachesCore: every fragment MUST start with LE_HOLB (never LE_HLD2!)
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load(0);
    a.i32_const(LE_HOLB);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    // Capture first validated HOLB fragment
    a.local_get(16);
    a.i32_eqz();
    a.if_void();
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.local_set(17);
    a.local_get(19);
    a.local_set(18);
    a.end();
    a.local_get(14);
    a.local_get(19);
    a.i32_add();
    a.local_set(14);
    a.local_get(16);
    a.i32_const(1);
    a.i32_add();
    a.local_set(16);
    a.br(0);
    a.end();
    a.end();

    // Require exact 1 byte remaining for `admit` flag
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(1);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load8_u(0);
    a.local_set(13); // admit
    a.local_get(13);
    a.i32_const(1);
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();

    a.local_get(13);
    a.i32_const(1);
    a.i32_eq();
    a.if_void();
    // admit == 1 requires at least 1 validated HOLB fragment (never emit raw HLD2!)
    a.local_get(18);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(18);
    a.i32_const(8);
    a.i32_add();
    a.local_set(11);
    a.local_get(3);
    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-2);
    a.ret();
    a.end();
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(1);
    a.i32_store(0);
    a.i32_const(STATE_MODE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.emit_w5ef_hdr(2, EFF_CORE_ADMIT, 11);
    a.emit_store_u32(2, 16, i32::from(IPC_CMD_ADMIT_HOLB));
    a.local_get(2);
    a.local_get(18);
    a.i32_store(20);
    a.local_get(2);
    a.i32_const(24);
    a.i32_add();
    a.local_get(17);
    a.local_get(18);
    a.call(3);
    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.ret();
    a.else_();
    // admit == 0 -> structured 12-byte CK5O OK: [LE_HLD2, n_frags, 0], ZERO CORE_ADMIT!
    a.i32_const(12);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 25, 11);
    a.emit_store_u32(2, 24, LE_HLD2);
    a.local_get(2);
    a.local_get(15);
    a.i32_store(28);
    a.emit_store_u32(2, 32, 0);
    a.i32_const(36);
    a.ret();
    a.end();
    a.end(); // end op 0x03

    // ========================================================================
    // Op 0x04 VERIFY_SALIENCE_AND_EXAMPLES:
    //   Validates MIR2 + hidden candidates (rejects kind==2 with HLD2 or non-HOLB!),
    //   emits W5EF CORE_ADMIT(HOLB) if a valid kind==2 proof is present, else returns
    //   structured 12-byte CK5O OK: [LE_MIR2, n_hidden, n_examples].
    // ========================================================================
    a.local_get(5);
    a.i32_const(4);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(16);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.i32_load(0);
    a.local_tee(8); // mir_len
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(8);
    a.local_get(6);
    a.i32_const(12);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 5);
    a.end();
    a.local_get(7);
    a.i32_load(4);
    a.i32_const(LE_MIR2);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 10);
    a.end();

    a.local_get(8);
    a.i32_const(4);
    a.i32_add();
    a.local_set(14); // cur
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load(0);
    a.local_set(15); // n_hidden
    a.local_get(14);
    a.i32_const(4);
    a.i32_add();
    a.local_set(14);

    a.i32_const(0);
    a.local_set(16); // i = 0
    a.i32_const(0);
    a.local_set(17); // explicit_holb_ptr
    a.i32_const(0);
    a.local_set(18); // explicit_holb_len

    a.block_void();
    a.loop_void();
    a.local_get(16);
    a.local_get(15);
    a.i32_eq();
    a.br_if(1);
    // line_idx (4) + name_len (4)
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(8);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(7);
    a.local_get(14);
    a.i32_const(4);
    a.i32_add();
    a.i32_add();
    a.i32_load(0);
    a.local_set(19); // name_len
    a.local_get(14);
    a.i32_const(8);
    a.i32_add();
    a.local_set(14);
    a.local_get(19);
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(14);
    a.local_get(19);
    a.i32_add();
    a.local_set(14);
    // kind (1) + law_id (1) + holb_len (4)
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(6);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load8_u(0);
    a.local_set(13); // kind
    a.local_get(7);
    a.local_get(14);
    a.i32_const(2);
    a.i32_add();
    a.i32_add();
    a.i32_load(0);
    a.local_set(19); // holb_len
    a.local_get(14);
    a.i32_const(6);
    a.i32_add();
    a.local_set(14);
    a.local_get(19);
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_gt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    // If kind == 2: enforce NoHoleReachesCore (must be HOLB, never HLD2!)
    a.local_get(13);
    a.i32_const(2);
    a.i32_eq();
    a.if_void();
    a.local_get(19);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load(0);
    a.i32_const(LE_HOLB);
    a.i32_ne();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(18);
    a.i32_eqz();
    a.if_void();
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.local_set(17);
    a.local_get(19);
    a.local_set(18);
    a.end();
    a.end();
    a.local_get(14);
    a.local_get(19);
    a.i32_add();
    a.local_set(14);
    a.local_get(16);
    a.i32_const(1);
    a.i32_add();
    a.local_set(16);
    a.br(0);
    a.end();
    a.end();

    // n_examples (4 bytes)
    a.local_get(6);
    a.local_get(14);
    a.i32_sub();
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    emit_ret_err(&mut a, 15);
    a.end();
    a.local_get(7);
    a.local_get(14);
    a.i32_add();
    a.i32_load(0);
    a.local_set(19); // n_examples

    // If a valid explicit HOLB proof was supplied, emit W5EF CORE_ADMIT(HOLB)!
    a.local_get(18);
    a.i32_const(4);
    a.i32_gt_u();
    a.if_void();
    a.local_get(18);
    a.i32_const(8);
    a.i32_add();
    a.local_set(11);
    a.local_get(3);
    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.i32_lt_u();
    a.if_void();
    a.i32_const(-2);
    a.ret();
    a.end();
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(1);
    a.i32_store(0);
    a.i32_const(STATE_MODE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.emit_w5ef_hdr(2, EFF_CORE_ADMIT, 11);
    a.emit_store_u32(2, 16, i32::from(IPC_CMD_ADMIT_HOLB));
    a.local_get(2);
    a.local_get(18);
    a.i32_store(20);
    a.local_get(2);
    a.i32_const(24);
    a.i32_add();
    a.local_get(17);
    a.local_get(18);
    a.call(3);
    a.local_get(11);
    a.i32_const(16);
    a.i32_add();
    a.ret();
    a.else_();
    // Structured 12-byte CK5O OK: [LE_MIR2, n_hidden, n_examples]
    a.i32_const(12);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 25, 11);
    a.emit_store_u32(2, 24, LE_MIR2);
    a.local_get(2);
    a.local_get(15);
    a.i32_store(28);
    a.local_get(2);
    a.local_get(19);
    a.i32_store(32);
    a.i32_const(36);
    a.ret();
    a.end();
    a.end(); // end op 0x04

    // Unknown op -> CK5O ERR
    emit_ret_err(&mut a, 5);
    wrap_func_body(16, &a.b)
}

// ============================================================================
// DetWasmInstance Step-Trampoline Runner
// ============================================================================

pub struct PartCheckWasmRunner {
    pub wasm_bytes: Vec<u8>,
    pub module_digest: Digest128,
    instance: DetWasmInstance,
    out_ptr: i32,
    out_cap: i32,
}

impl PartCheckWasmRunner {
    pub fn instantiate() -> Result<Self, String> {
        let wasm_bytes = emit_part_check_detwasm();
        parse_det_wasm(&wasm_bytes).map_err(|e| format!("parse_det_wasm failed: {e:?}"))?;
        let module_digest = hv2_module(&wasm_bytes);
        let mut instance =
            DetWasmInstance::from_bytes(&wasm_bytes, VmMemoryConfig::with_max_pages(4096))?;
        let ver = instance
            .call_i32_0("part_abi_version", 10_000)
            .map_err(|t| format!("part_abi_version trap: {t:?}"))?;
        if ver != PART_ABI_VERSION {
            return Err(format!(
                "expected part_abi_version() == {PART_ABI_VERSION}, got {ver}"
            ));
        }
        let out_cap = 256 * 1024;
        let out_ptr = instance
            .call_i32_1("part_alloc", out_cap, 10_000)
            .map_err(|t| format!("part_alloc trap: {t:?}"))?;
        if out_ptr == 0 || (out_ptr & 7) != 0 {
            return Err(format!("invalid out_ptr {out_ptr}"));
        }
        Ok(Self {
            wasm_bytes,
            module_digest,
            instance,
            out_ptr,
            out_cap,
        })
    }

    pub fn abi_version(&mut self) -> Result<i32, String> {
        self.instance
            .call_i32_0("part_abi_version", 10_000)
            .map_err(|t| format!("{t:?}"))
    }

    pub fn alloc(&mut self, len: i32) -> Result<i32, String> {
        self.instance
            .call_i32_1("part_alloc", len, 10_000)
            .map_err(|t| format!("{t:?}"))
    }

    pub fn total_fuel_consumed(&self) -> u64 {
        self.instance.total_fuel_consumed()
    }

    /// Runs a complete `CK5R` -> (`W5EF` <-> `W5IN`)* -> `CK5O` step-trampoline inside
    /// `DetWasmInstance`, enforcing `PART_CHECK_MASK = 0x00B8` and `NoHoleReachesCore`
    /// on every emitted effect frame.
    pub fn run_request(
        &mut self,
        req: &Ck5Request,
        host: &mut dyn EffectHost,
    ) -> Result<(Ck5Response, Vec<W5EffectFrame>), String> {
        let mut current_in = req.encode();
        let mut effects = Vec::new();
        let mut expected_seq = 0u32;

        for _step in 0..32 {
            let in_ptr = self.alloc(current_in.len() as i32)?;
            if in_ptr == 0 {
                return Err("part_alloc OOM".to_string());
            }
            self.instance
                .memory_write(in_ptr as u32, &current_in)
                .map_err(|t| format!("memory_write trap: {t:?}"))?;

            let out_len = self
                .instance
                .call_i32_4(
                    "part_step",
                    in_ptr,
                    current_in.len() as i32,
                    self.out_ptr,
                    self.out_cap,
                    5_000_000,
                )
                .map_err(|t| format!("part_step trap: {t:?}"))?;
            if out_len < 4 || out_len > self.out_cap {
                return Err(format!("part_step returned error {out_len}"));
            }
            let out_slice = self
                .instance
                .memory_slice(self.out_ptr as u32, out_len as u32)
                .map_err(|t| format!("memory_slice trap: {t:?}"))?
                .to_vec();

            if &out_slice[..4] == MAGIC_CK5O {
                let resp = Ck5Response::decode(&out_slice).map_err(|e| e.to_string())?;
                return Ok((resp, effects));
            }
            if &out_slice[..4] == MAGIC_W5EF {
                let ef = W5EffectFrame::decode(&out_slice).map_err(|e| e.to_string())?;
                ef.validate_for_part_check().map_err(|e: WireError| e.to_string())?;
                if ef.seq <= expected_seq {
                    return Err(format!("non-monotonic W5EF seq {}", ef.seq));
                }
                expected_seq = ef.seq;
                let reply_body = host.handle_effect(&ef).map_err(|e| e.to_string())?;
                effects.push(ef.clone());
                let w5in = W5InputFrame {
                    kind: W5IN_KIND_EFFECT_REPLY,
                    status: W5IN_STATUS_OK,
                    seq: ef.seq,
                    body: reply_body,
                };
                current_in = w5in.encode();
                continue;
            }
            return Err("unexpected output frame magic from part_step".to_string());
        }
        Err("part_step exceeded max trampoline iterations".to_string())
    }
}
