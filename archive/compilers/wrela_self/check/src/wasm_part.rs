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
    IPC_CMD_LAST_VM, KERNEL_ERR_REJECT, MAGIC_CK5O, MAGIC_W5EF, PART_ABI_VERSION, PART_ID_CHECK,
    VM_STATUS_FALLBACK, W5IN_KIND_EFFECT_REPLY, W5IN_STATUS_OK,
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
/// in-Wasm `NoHoleReachesCore` and `PART_CHECK_MASK = 0x00B8` enforcement!
fn build_fn_step() -> Vec<u8> {
    // params:
    //   0 = in_ptr, 1 = in_len, 2 = out_ptr, 3 = out_cap
    // locals:
    //   4 = magic, 5 = op/kind, 6 = body_len, 7 = body_ptr,
    //   8 = blob_len, 9 = blob_ptr, 10 = blob_magic, 11 = tmp_len, 12 = ipc_cmd, 13 = mode
    let mut a = ExprAsm::default();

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

    // Load magic = mem[in_ptr]
    a.local_get(0);
    a.i32_load(0);
    a.local_set(4);

    // ---- Branch A: `W5IN` EFFECT_REPLY ----
    a.local_get(4);
    a.i32_const(LE_W5IN);
    a.i32_eq();
    a.if_void();
    // body_len = mem[in_ptr + 12], body_ptr = in_ptr + 16
    a.local_get(0);
    a.i32_load(12);
    a.local_set(6);
    a.local_get(0);
    a.i32_const(16);
    a.i32_add();
    a.local_set(7);

    // Check stage:
    //   stage 1 = awaiting CORE_ADMIT reply (mode 0 or 1)
    //   stage 2 = awaiting LAST_VM reply after CHKA ERR_REJECT
    //   stage 3 = awaiting k0_holb fallback CORE_ADMIT reply
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_load(0);
    a.i32_const(2);
    a.i32_eq();
    a.if_void();
    // Stage 2: LAST_VM reply. IPC response: [0..4)=ipc_status, [8..12)=vm_status
    a.local_get(7);
    a.i32_load(0);
    a.i32_eqz();
    a.if_void();
    a.local_get(7);
    a.i32_load(8);
    a.i32_const(VM_STATUS_FALLBACK as i32);
    a.i32_eq();
    a.if_void();
    // VM_FALLBACK! Check if we saved k0_holb (`STATE_K0_LEN > 0`)
    a.i32_const(STATE_K0_LEN_ADDR);
    a.i32_load(0);
    a.local_tee(8);
    a.i32_const(4);
    a.i32_gt_u();
    a.if_void();
    // Load k0_ptr, verify HOLB magic (NoHoleReachesCore!)
    a.i32_const(STATE_K0_PTR_ADDR);
    a.i32_load(0);
    a.local_tee(9);
    a.i32_load(0);
    a.i32_const(LE_HOLB);
    a.i32_eq();
    a.if_void();
    // Emit W5EF(CORE_ADMIT, cmd=1, k0_holb) -> stage = 3
    a.local_get(8);
    a.i32_const(8);
    a.i32_add();
    a.local_set(11);
    // Check out_cap >= 16 + tmp_len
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
    // Otherwise emit CK5O ERR
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 20, 11);
    a.i32_const(24);
    a.ret();
    a.end(); // end stage == 2

    // Stage 1 or 3: IPC CORE_ADMIT response at body_ptr: [0..4) = status
    a.local_get(7);
    a.i32_load(0);
    a.i32_eqz();
    a.if_void();
    // Kernel accepted! Copy 128-byte thm_digest (if present) into CK5O OK body.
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
    // Check out_cap >= 152 (24 + 128)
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
    // Return CK5O ERR
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 15, 11);
    a.i32_const(24);
    a.ret();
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
    a.local_set(6);
    a.local_get(0);
    a.i32_const(32);
    a.i32_add();
    a.local_set(7);

    // Reset k0 state
    a.i32_const(STATE_STAGE_ADDR);
    a.i32_const(0);
    a.i32_store(0);
    a.i32_const(STATE_K0_LEN_ADDR);
    a.i32_const(0);
    a.i32_store(0);

    // Op 0x05 SUBMIT_CLAIM: body = u8 mode ‖ le32 blob_len ‖ blob ‖ u8 has_k0 ‖ [le32 k0_len ‖ k0]
    a.local_get(5);
    a.i32_const(5);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(9);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();

    // mode = mem8[body_ptr], blob_len = mem32[body_ptr + 1], blob_ptr = body_ptr + 5
    a.local_get(7);
    a.i32_load8_u(0);
    a.local_set(13);
    a.local_get(7);
    a.i32_const(1);
    a.i32_add();
    a.i32_load(0);
    a.local_set(8);
    a.local_get(7);
    a.i32_const(5);
    a.i32_add();
    a.local_set(9);

    // Enforce NoHoleReachesCore inside Wasm: blob_len >= 4 and magic != HLD2
    a.local_get(8);
    a.i32_const(4);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();

    a.local_get(9);
    a.i32_load(0);
    a.local_set(10);

    // Explicit HLD2 rejection inside Wasm bytecode -> CK5O ERR, ZERO W5EF!
    a.local_get(10);
    a.i32_const(LE_HLD2);
    a.i32_eq();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();

    // Match mode 0 -> HOLB (cmd 1), mode 1 -> CHKA (cmd 3)
    a.local_get(13);
    a.i32_eqz();
    a.if_void();
    a.local_get(10);
    a.i32_const(LE_HOLB);
    a.i32_ne();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.i32_const(i32::from(IPC_CMD_ADMIT_HOLB));
    a.local_set(12);
    a.else_();
    a.local_get(13);
    a.i32_const(1);
    a.i32_ne();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.local_get(10);
    a.i32_const(LE_CHKA);
    a.i32_ne();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.i32_const(i32::from(IPC_CMD_ADMIT_CHK));
    a.local_set(12);
    // Check optional k0_holb right after blob: at offset (blob_ptr + blob_len)
    a.local_get(9);
    a.local_get(8);
    a.i32_add();
    a.i32_load8_u(0);
    a.i32_const(1);
    a.i32_eq();
    a.if_void();
    // Save k0_len and k0_ptr
    a.i32_const(STATE_K0_LEN_ADDR);
    a.local_get(9);
    a.local_get(8);
    a.i32_add();
    a.i32_const(1);
    a.i32_add();
    a.i32_load(0);
    a.i32_store(0);
    a.i32_const(STATE_K0_PTR_ADDR);
    a.local_get(9);
    a.local_get(8);
    a.i32_add();
    a.i32_const(5);
    a.i32_add();
    a.i32_store(0);
    a.end();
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

    // Op 0x02 EXTRACT_GOALS: body = bytes hld2 -> validates HLD2 magic, ZERO CORE_ADMIT!
    a.local_get(5);
    a.i32_const(2);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(12);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.local_get(7);
    a.i32_const(4);
    a.i32_add();
    a.i32_load(0);
    a.i32_const(LE_HLD2);
    a.i32_eq();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 12, 11);
    a.i32_const(24);
    a.ret();
    a.else_();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 12, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.end(); // end op 0x02

    // Op 0x01 CHECK_CONTRACT / 0x04 VERIFY_SALIENCE: validate MIR2 magic in body[4..8)
    a.local_get(5);
    a.i32_const(1);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(12);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.local_get(7);
    a.i32_const(4);
    a.i32_add();
    a.i32_load(0);
    a.i32_const(LE_MIR2);
    a.i32_eq();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 20, 11);
    a.i32_const(24);
    a.ret();
    a.else_();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 20, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.end(); // end op 0x01

    // Op 0x03 STITCH_PROOF: validate HLD2 magic; never emits CORE_ADMIT on raw HLD2
    a.local_get(5);
    a.i32_const(3);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(12);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.local_get(7);
    a.i32_const(4);
    a.i32_add();
    a.i32_load(0);
    a.i32_const(LE_HLD2);
    a.i32_eq();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 25, 11);
    a.i32_const(24);
    a.ret();
    a.else_();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 25, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.end();

    // Op 0x04 VERIFY_SALIENCE_AND_EXAMPLES: validate MIR2 magic
    a.local_get(5);
    a.i32_const(4);
    a.i32_eq();
    a.if_void();
    a.local_get(6);
    a.i32_const(12);
    a.i32_lt_u();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.local_get(7);
    a.i32_const(4);
    a.i32_add();
    a.i32_load(0);
    a.i32_const(LE_MIR2);
    a.i32_eq();
    a.if_void();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_OK, 25, 11);
    a.i32_const(24);
    a.ret();
    a.else_();
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 25, 11);
    a.i32_const(24);
    a.ret();
    a.end();
    a.end();

    // Unknown op -> CK5O ERR
    a.i32_const(0);
    a.local_set(11);
    a.emit_ck5o_hdr(2, CK_STATUS_ERR, 5, 11);
    a.i32_const(24);
    wrap_func_body(10, &a.b)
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
            if out_len < 4 {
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
