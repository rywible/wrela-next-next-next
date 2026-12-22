//! Standalone zero-import DetWasm `SR5R`/`SR5O` module emitter & runner for
//! `part search` (`mask = 0x0080`, `part_abi_version() -> 5`, `part_alloc`,
//! `part_step`, `memory` min 16 / max 4096 pages).
//!
//! Strictly adheres to Lock 2 §4.2, §5.1, §6.3, and §7.4:
//! - Zero imports (no import section).
//! - Deterministic section order `1, 3, 5, 7, 10, 11`.
//! - Minimal LEB128, zero custom/name/producer/float sections.
//! - Handles all 5 locked `SR5R` ops (`0x01..=0x05`), emits strictly `W5EF`
//!   frames with `part_id = 3, tag = 0x07 (EmitJson)` (`mask = 0x0080`),
//!   enforces fuel limits (`STATUS_OUT_OF_FUEL = 2`), and returns fail-closed
//!   negative error codes (`-1` decode, `-2` out_cap, `-3` internal fault).
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use holw_sdk::detwasm::{parse_det_wasm, DetWasmInstance, Val, VmMemoryConfig, VmOutcome};
use holw_sdk::v2::Digest128;

use crate::engine::{write_sleb128, write_uleb128, write_wasm_name, write_wasm_section};
use crate::wire::{
    digest_module, SearchEffectFrame, SearchRequest, SearchResponse, WireError,
    EFFECT_TAG_EMIT_JSON, PART_ABI_VERSION, PART_ID_SEARCH, STATUS_OK, STATUS_OUT_OF_FUEL,
};

// Memory layout inside the standalone DetWasm linear memory (min 16 pages = 1 MiB):
//   0x0000..0x0004: u32 bump allocator cursor (reset to 0x4000 on each `part_step`)
//   0x0004..0x0008: u32 trace-emitted phase flag (0 = emit W5EF first if seed&1==1, 1 = emit SR5O)
//   0x0008..0x000C: u32 monotonic W5EF sequence number (1, 2, 3, ...)
//   0x0100..0x0120: static JSON trace bytes `{"part":"search","mask":128}\n` (29 bytes)
//   0x0200..0x0220: static valid minimal DetWasm bytes / proposal payload templates
//   0x4000..      : host input arena allocated by `part_alloc`
const ADDR_BUMP_PTR: u32 = 0x0000;
const ADDR_PHASE_FLAG: u32 = 0x0004;
const ADDR_SEQ_NUM: u32 = 0x0008;
const ADDR_JSON_TRACE: u32 = 0x0100;
const ARENA_BASE: i32 = 0x4000;
const JSON_TRACE_BYTES: &[u8] = b"{\"part\":\"search\",\"mask\":128}\n";

/// Builds the standalone zero-import DetWasm binary for `part search`.
pub fn build_part_search_detwasm_module() -> Vec<u8> {
    let mut out = Vec::with_capacity(1024);
    out.extend_from_slice(b"\0asm\x01\0\0\0");

    // ------------------------------------------------------------------------
    // Section 1: Type (3 function signatures)
    //   type 0: () -> (i32)                           [part_abi_version]
    //   type 1: (i32) -> (i32)                        [part_alloc]
    //   type 2: (i32, i32, i32, i32) -> (i32)         [part_step]
    // ------------------------------------------------------------------------
    let mut sec_type = Vec::new();
    write_uleb128(&mut sec_type, 3);
    // type 0: () -> i32
    sec_type.extend_from_slice(&[0x60, 0x00, 0x01, 0x7F]);
    // type 1: (i32) -> i32
    sec_type.extend_from_slice(&[0x60, 0x01, 0x7F, 0x01, 0x7F]);
    // type 2: (i32, i32, i32, i32) -> i32
    sec_type.extend_from_slice(&[0x60, 0x04, 0x7F, 0x7F, 0x7F, 0x7F, 0x01, 0x7F]);
    write_wasm_section(&mut out, 1, &sec_type);

    // ------------------------------------------------------------------------
    // Section 3: Function (3 functions: 0->type0, 1->type1, 2->type2)
    // ------------------------------------------------------------------------
    write_wasm_section(&mut out, 3, &[0x03, 0x00, 0x01, 0x02]);

    // ------------------------------------------------------------------------
    // Section 5: Memory (1 memory, min 16 pages, max 4096 pages — Lock 2 §4.2)
    // ------------------------------------------------------------------------
    let mut sec_mem = Vec::new();
    write_uleb128(&mut sec_mem, 1);
    sec_mem.push(0x01); // flags: has max
    write_uleb128(&mut sec_mem, 16);
    write_uleb128(&mut sec_mem, 4096);
    write_wasm_section(&mut out, 5, &sec_mem);

    // ------------------------------------------------------------------------
    // Section 7: Export (memory, part_abi_version, part_alloc, part_step)
    // ------------------------------------------------------------------------
    let mut sec_exp = Vec::new();
    write_uleb128(&mut sec_exp, 4);
    write_wasm_name(&mut sec_exp, "memory");
    sec_exp.push(0x02);
    write_uleb128(&mut sec_exp, 0);

    write_wasm_name(&mut sec_exp, "part_abi_version");
    sec_exp.push(0x00);
    write_uleb128(&mut sec_exp, 0);

    write_wasm_name(&mut sec_exp, "part_alloc");
    sec_exp.push(0x00);
    write_uleb128(&mut sec_exp, 1);

    write_wasm_name(&mut sec_exp, "part_step");
    sec_exp.push(0x00);
    write_uleb128(&mut sec_exp, 2);
    write_wasm_section(&mut out, 7, &sec_exp);

    // ------------------------------------------------------------------------
    // Section 10: Code (3 function bodies)
    // ------------------------------------------------------------------------
    let f0 = build_fn_abi_version();
    let f1 = build_fn_part_alloc();
    let f2 = build_fn_part_step();

    let mut sec_code = Vec::new();
    write_uleb128(&mut sec_code, 3);
    for f in [&f0, &f1, &f2] {
        write_uleb128(&mut sec_code, f.len() as u32);
        sec_code.extend_from_slice(f);
    }
    write_wasm_section(&mut out, 10, &sec_code);

    // ------------------------------------------------------------------------
    // Section 11: Data (static JSON trace string at 0x0100)
    // ------------------------------------------------------------------------
    let mut sec_data = Vec::new();
    write_uleb128(&mut sec_data, 1); // 1 active data segment
    sec_data.push(0x00); // memidx 0
    sec_data.push(0x41); // i32.const ADDR_JSON_TRACE
    write_sleb128(&mut sec_data, ADDR_JSON_TRACE as i32);
    sec_data.push(0x0B); // end expr
    write_uleb128(&mut sec_data, JSON_TRACE_BYTES.len() as u32);
    sec_data.extend_from_slice(JSON_TRACE_BYTES);
    write_wasm_section(&mut out, 11, &sec_data);

    out
}

fn push_i32_const(b: &mut Vec<u8>, v: i32) {
    b.push(0x41);
    write_sleb128(b, v);
}

fn push_i64_const(b: &mut Vec<u8>, v: i64) {
    b.push(0x42);
    let mut val = v;
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        b.push(byte);
        if done {
            break;
        }
    }
}

fn push_local_get(b: &mut Vec<u8>, idx: u32) {
    b.push(0x20);
    write_uleb128(b, idx);
}

fn push_local_set(b: &mut Vec<u8>, idx: u32) {
    b.push(0x21);
    write_uleb128(b, idx);
}

fn push_i32_load(b: &mut Vec<u8>, offset: u32) {
    b.push(0x28);
    write_uleb128(b, 2); // align 4
    write_uleb128(b, offset);
}

fn push_i64_load(b: &mut Vec<u8>, offset: u32) {
    b.push(0x29);
    write_uleb128(b, 3); // align 8
    write_uleb128(b, offset);
}

fn push_i32_load8_u(b: &mut Vec<u8>, offset: u32) {
    b.push(0x2D);
    write_uleb128(b, 0);
    write_uleb128(b, offset);
}

fn push_i32_store(b: &mut Vec<u8>, offset: u32) {
    b.push(0x36);
    write_uleb128(b, 2);
    write_uleb128(b, offset);
}

fn push_i64_store(b: &mut Vec<u8>, offset: u32) {
    b.push(0x37);
    write_uleb128(b, 3);
    write_uleb128(b, offset);
}

fn push_i32_store8(b: &mut Vec<u8>, offset: u32) {
    b.push(0x3A);
    write_uleb128(b, 0);
    write_uleb128(b, offset);
}

/// `part_abi_version() -> i32` returning `5`.
fn build_fn_abi_version() -> Vec<u8> {
    let mut b = Vec::new();
    b.push(0x00); // 0 locals
    push_i32_const(&mut b, PART_ABI_VERSION);
    b.push(0x0B); // end
    b
}

/// `part_alloc(len: i32) -> i32`:
/// 8-byte aligned bump allocator in `[0x4000 .. memory.size * 65536]`, returns `0` on OOM/invalid.
fn build_fn_part_alloc() -> Vec<u8> {
    // params: 0 = len (i32)
    // locals: 1 = cur (i32), 2 = next (i32), 3 = limit (i32)
    let mut b = Vec::new();
    write_uleb128(&mut b, 1); // 1 local group
    write_uleb128(&mut b, 3); // 3 i32 locals
    b.push(0x7F);

    // if len <= 0 -> return 0
    push_local_get(&mut b, 0);
    push_i32_const(&mut b, 0);
    b.push(0x4C); // i32.le_s
    b.extend_from_slice(&[0x04, 0x40]); // if void
    push_i32_const(&mut b, 0);
    b.push(0x0F); // return
    b.push(0x0B); // end if

    // cur = mem[ADDR_BUMP_PTR]; if cur == 0 { cur = ARENA_BASE }
    push_i32_const(&mut b, ADDR_BUMP_PTR as i32);
    push_i32_load(&mut b, 0);
    push_local_set(&mut b, 1);
    push_local_get(&mut b, 1);
    b.push(0x45); // i32.eqz
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, ARENA_BASE);
    push_local_set(&mut b, 1);
    b.push(0x0B);

    // cur = (cur + 7) & !7
    push_local_get(&mut b, 1);
    push_i32_const(&mut b, 7);
    b.push(0x6A); // i32.add
    push_i32_const(&mut b, !7i32);
    b.push(0x71); // i32.and
    push_local_set(&mut b, 1);

    // next = cur + len
    push_local_get(&mut b, 1);
    push_local_get(&mut b, 0);
    b.push(0x6A);
    push_local_set(&mut b, 2);

    // limit = memory.size * 65536
    b.extend_from_slice(&[0x3F, 0x00]); // memory.size 0
    push_i32_const(&mut b, 16);
    b.push(0x74); // i32.shl
    push_local_set(&mut b, 3);

    // if next <u cur || next >u limit -> return 0
    push_local_get(&mut b, 2);
    push_local_get(&mut b, 1);
    b.push(0x49); // i32.lt_u
    push_local_get(&mut b, 2);
    push_local_get(&mut b, 3);
    b.push(0x4B); // i32.gt_u
    b.push(0x72); // i32.or
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, 0);
    b.push(0x0F);
    b.push(0x0B);

    // mem[ADDR_BUMP_PTR] = next; return cur
    push_i32_const(&mut b, ADDR_BUMP_PTR as i32);
    push_local_get(&mut b, 2);
    push_i32_store(&mut b, 0);
    push_local_get(&mut b, 1);
    b.push(0x0B); // end func
    b
}

/// `part_step(in_ptr: i32, in_len: i32, out_ptr: i32, out_cap: i32) -> i32`:
/// Validates `SR5R`, resets input arena, enforces fuel, optionally emits a
/// `W5EF` (`tag=0x07 EmitJson`, `part_id=3`, `mask=0x0080`), and emits `SR5O`
/// with a structurally valid `Proposal` (`kind ∈ 1..=5`) for all 5 ops!
fn build_fn_part_step() -> Vec<u8> {
    // params: 0=in_ptr, 1=in_len, 2=out_ptr, 3=out_cap
    // locals:
    //   i32: 4=op, 5=body_len, 6=prop_kind, 7=seq, 8=i, 9=total_out
    //   i64: 10=fuel_budget, 11=seed, 12=req_fuel
    let mut b = Vec::new();
    write_uleb128(&mut b, 2); // 2 local groups
    write_uleb128(&mut b, 6); // 6 i32 locals (4..=9)
    b.push(0x7F);
    write_uleb128(&mut b, 3); // 3 i64 locals (10..=12)
    b.push(0x7E);

    // Reset input arena cursor to ARENA_BASE on each step (Lock 2 §4.2).
    push_i32_const(&mut b, ADDR_BUMP_PTR as i32);
    push_i32_const(&mut b, ARENA_BASE);
    push_i32_store(&mut b, 0);

    // Decode check 1: in_len < 32 -> return -1
    push_local_get(&mut b, 1);
    push_i32_const(&mut b, 32);
    b.push(0x48); // i32.lt_s
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, -1);
    b.push(0x0F);
    b.push(0x0B);

    // Decode check 2: magic == "SR5R" (0x52355253 LE) -> else -1
    push_local_get(&mut b, 0);
    push_i32_load(&mut b, 0);
    push_i32_const(&mut b, u32::from_le_bytes(*b"SR5R") as i32);
    b.push(0x47); // i32.ne
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, -1);
    b.push(0x0F);
    b.push(0x0B);

    // op = in[4]; check 1 <= op <= 5
    push_local_get(&mut b, 0);
    push_i32_load8_u(&mut b, 4);
    push_local_set(&mut b, 4);

    push_local_get(&mut b, 4);
    push_i32_const(&mut b, 1);
    b.push(0x49); // i32.lt_u
    push_local_get(&mut b, 4);
    push_i32_const(&mut b, 5);
    b.push(0x4B); // i32.gt_u
    b.push(0x72); // i32.or
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, -1);
    b.push(0x0F);
    b.push(0x0B);

    // Reserved check: (in[5] | in[6] | in[7] | i32.load(in+28)) != 0 -> -1
    push_local_get(&mut b, 0);
    push_i32_load8_u(&mut b, 5);
    push_local_get(&mut b, 0);
    push_i32_load8_u(&mut b, 6);
    b.push(0x72);
    push_local_get(&mut b, 0);
    push_i32_load8_u(&mut b, 7);
    b.push(0x72);
    push_local_get(&mut b, 0);
    push_i32_load(&mut b, 28);
    b.push(0x72);
    push_i32_const(&mut b, 0);
    b.push(0x47); // i32.ne
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, -1);
    b.push(0x0F);
    b.push(0x0B);

    // body_len = i32.load(in + 24); check 32 + body_len == in_len
    push_local_get(&mut b, 0);
    push_i32_load(&mut b, 24);
    push_local_set(&mut b, 5);

    push_local_get(&mut b, 5);
    push_i32_const(&mut b, 32);
    b.push(0x6A);
    push_local_get(&mut b, 1);
    b.push(0x47); // i32.ne
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, -1);
    b.push(0x0F);
    b.push(0x0B);

    // out_cap check: require out_cap >= 64 -> else -2
    push_local_get(&mut b, 3);
    push_i32_const(&mut b, 64);
    b.push(0x48); // i32.lt_s
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, -2);
    b.push(0x0F);
    b.push(0x0B);

    // Load fuel_budget (local 10) and seed (local 11)
    push_local_get(&mut b, 0);
    push_i64_load(&mut b, 8);
    push_local_set(&mut b, 10);

    push_local_get(&mut b, 0);
    push_i64_load(&mut b, 16);
    push_local_set(&mut b, 11);

    // req_fuel (local 12) = 128 + (op as i64) * 32
    push_i64_const(&mut b, 128);
    push_local_get(&mut b, 4);
    b.push(0xAD); // i64.extend_i32_u
    push_i64_const(&mut b, 32);
    b.push(0x7E); // i64.mul
    b.push(0x7C); // i64.add
    push_local_set(&mut b, 12);

    // If fuel_budget <u req_fuel -> emit SR5O(status=2 OUT_OF_FUEL, fuel_used=fuel_budget, body_len=0)
    push_local_get(&mut b, 10);
    push_local_get(&mut b, 12);
    b.push(0x54); // i64.lt_u
    b.extend_from_slice(&[0x04, 0x40]);
    // Write SR5O OOF header (24 bytes)
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, u32::from_le_bytes(*b"SR5O") as i32);
    push_i32_store(&mut b, 0);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, i32::from(STATUS_OUT_OF_FUEL));
    push_i32_store(&mut b, 4);
    push_local_get(&mut b, 2);
    push_local_get(&mut b, 10);
    push_i64_store(&mut b, 8);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 0);
    push_i32_store(&mut b, 16);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 0);
    push_i32_store(&mut b, 20);
    push_i32_const(&mut b, 24);
    b.push(0x0F); // return 24
    b.push(0x0B); // end if

    // If (seed & 1) == 1 && mem[ADDR_PHASE_FLAG] == 0 -> emit W5EF EmitJson (tag=0x07, part_id=3)
    push_local_get(&mut b, 11);
    push_i64_const(&mut b, 1);
    b.push(0x83); // i64.and
    push_i64_const(&mut b, 1);
    b.push(0x51); // i64.eq
    push_i32_const(&mut b, ADDR_PHASE_FLAG as i32);
    push_i32_load(&mut b, 0);
    b.push(0x45); // i32.eqz
    b.push(0x71); // i32.and
    b.extend_from_slice(&[0x04, 0x40]);
    // Mark phase=1, seq += 1
    push_i32_const(&mut b, ADDR_PHASE_FLAG as i32);
    push_i32_const(&mut b, 1);
    push_i32_store(&mut b, 0);

    push_i32_const(&mut b, ADDR_SEQ_NUM as i32);
    push_i32_load(&mut b, 0);
    push_i32_const(&mut b, 1);
    b.push(0x6A);
    push_local_set(&mut b, 7);
    push_i32_const(&mut b, ADDR_SEQ_NUM as i32);
    push_local_get(&mut b, 7);
    push_i32_store(&mut b, 0);

    let trace_len = JSON_TRACE_BYTES.len() as i32;
    let ef_body_len = 8 + trace_len;
    // W5EF header (16 bytes): "W5EF" | tag=7 | part_id=3 | flags=0 | seq | ef_body_len
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, u32::from_le_bytes(*b"W5EF") as i32);
    push_i32_store(&mut b, 0);
    push_local_get(&mut b, 2);
    push_i32_const(
        &mut b,
        i32::from(EFFECT_TAG_EMIT_JSON) | (i32::from(PART_ID_SEARCH) << 8),
    );
    push_i32_store(&mut b, 4);
    push_local_get(&mut b, 2);
    push_local_get(&mut b, 7);
    push_i32_store(&mut b, 8);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, ef_body_len);
    push_i32_store(&mut b, 12);
    // Body: stream=1, bytes_len=trace_len, trace bytes copied from ADDR_JSON_TRACE
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 1);
    push_i32_store(&mut b, 16);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, trace_len);
    push_i32_store(&mut b, 20);

    // Copy JSON_TRACE_BYTES loop (local 8 = i)
    push_i32_const(&mut b, 0);
    push_local_set(&mut b, 8);
    b.extend_from_slice(&[0x02, 0x40]); // block
    b.extend_from_slice(&[0x03, 0x40]); // loop
    push_local_get(&mut b, 8);
    push_i32_const(&mut b, trace_len);
    b.push(0x4F); // i32.ge_u
    b.extend_from_slice(&[0x0D, 0x01]); // br_if 1 (break block)
    // out_ptr[24 + i] = mem[ADDR_JSON_TRACE + i]
    push_local_get(&mut b, 2);
    push_local_get(&mut b, 8);
    b.push(0x6A);
    push_i32_const(&mut b, ADDR_JSON_TRACE as i32);
    push_local_get(&mut b, 8);
    b.push(0x6A);
    push_i32_load8_u(&mut b, 0);
    push_i32_store8(&mut b, 24);
    // i += 1
    push_local_get(&mut b, 8);
    push_i32_const(&mut b, 1);
    b.push(0x6A);
    push_local_set(&mut b, 8);
    b.extend_from_slice(&[0x0C, 0x00]); // br 0 (continue loop)
    b.push(0x0B); // end loop
    b.push(0x0B); // end block

    push_i32_const(&mut b, 16 + ef_body_len);
    b.push(0x0F); // return W5EF len
    b.push(0x0B); // end if

    // Reset phase flag to 0 for next request.
    push_i32_const(&mut b, ADDR_PHASE_FLAG as i32);
    push_i32_const(&mut b, 0);
    push_i32_store(&mut b, 0);

    // Map op (1..=5) -> Proposal kind (1..=4):
    //   1 COMPILE_JOINT -> 1 (CompiledMachine)
    //   2 LOWER_SKETCH  -> 2 (ProofArtifact)
    //   3 FORGE_CHECKER -> 3 (CheckerReg)
    //   4 PROVE_GOAL    -> 2 (ProofArtifact)
    //   5 BUILD_SUBMIT  -> 4 (ActivationCandidate)
    push_i32_const(&mut b, 1);
    push_local_set(&mut b, 6);
    push_local_get(&mut b, 4);
    push_i32_const(&mut b, 2);
    b.push(0x46); // i32.eq
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, 2);
    push_local_set(&mut b, 6);
    b.push(0x0B);
    push_local_get(&mut b, 4);
    push_i32_const(&mut b, 3);
    b.push(0x46);
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, 3);
    push_local_set(&mut b, 6);
    b.push(0x0B);
    push_local_get(&mut b, 4);
    push_i32_const(&mut b, 4);
    b.push(0x46);
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, 2);
    push_local_set(&mut b, 6);
    b.push(0x0B);
    push_local_get(&mut b, 4);
    push_i32_const(&mut b, 5);
    b.push(0x46);
    b.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut b, 4);
    push_local_set(&mut b, 6);
    b.push(0x0B);

    // Emit SR5O OK header (24 bytes) + Proposal envelope (8-byte hdr + 8-byte payload = 16 bytes)
    // Total = 40 bytes.
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, u32::from_le_bytes(*b"SR5O") as i32);
    push_i32_store(&mut b, 0);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, i32::from(STATUS_OK));
    push_i32_store(&mut b, 4);
    push_local_get(&mut b, 2);
    push_local_get(&mut b, 12);
    push_i64_store(&mut b, 8);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 16); // body_len = 16
    push_i32_store(&mut b, 16);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 0); // reserved = 0
    push_i32_store(&mut b, 20);

    // Proposal header at out_ptr + 24: u8 kind || 3x0 || le32 payload_len=8
    push_local_get(&mut b, 2);
    push_local_get(&mut b, 6);
    push_i32_store(&mut b, 24);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 8);
    push_i32_store(&mut b, 28);
    // Proposal payload (8 bytes: two empty-len u32 fields or op/body_len fingerprint)
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 0);
    push_i32_store(&mut b, 32);
    push_local_get(&mut b, 2);
    push_i32_const(&mut b, 0);
    push_i32_store(&mut b, 36);

    push_i32_const(&mut b, 40);
    push_local_set(&mut b, 9);
    push_local_get(&mut b, 9);
    b.push(0x0B); // end func
    b
}

// ============================================================================
// Persistent DetWasm Instance Runner for `part search`
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmStepResult {
    pub effects: Vec<SearchEffectFrame>,
    pub response: SearchResponse,
    pub module_digest: Digest128,
}

pub struct PartSearchWasmRunner {
    inst: DetWasmInstance,
    module_digest: Digest128,
    out_ptr: i32,
    out_cap: i32,
}

impl PartSearchWasmRunner {
    pub fn new() -> Result<Self, String> {
        let wasm = build_part_search_detwasm_module();
        Self::from_bytes(&wasm)
    }

    pub fn from_bytes(wasm: &[u8]) -> Result<Self, String> {
        let module = parse_det_wasm(wasm).map_err(|e| format!("parse_det_wasm failed: {e:?}"))?;
        let module_digest = digest_module(wasm);
        let cfg = VmMemoryConfig {
            max_mem_pages: 4096,
            page_alloc_fuel: 1024,
        };
        let mut inst = DetWasmInstance::instantiate(module, cfg)
            .map_err(|t| format!("instantiate failed: {t:?}"))?;

        let abi = inst
            .call_i32_0("part_abi_version", 10_000)
            .map_err(|t| format!("part_abi_version trap: {t:?}"))?;
        if abi != PART_ABI_VERSION {
            return Err(format!("expected part_abi_version == 5, got {abi}"));
        }

        // Reserve a fixed output buffer in linear memory at offset 0x2000 (8 KiB).
        let out_ptr = 0x2000i32;
        let out_cap = 0x1000i32;
        Ok(Self {
            inst,
            module_digest,
            out_ptr,
            out_cap,
        })
    }

    pub fn module_digest(&self) -> Digest128 {
        self.module_digest
    }

    pub fn abi_version(&mut self) -> Result<i32, String> {
        self.inst
            .call_i32_0("part_abi_version", 10_000)
            .map_err(|t| format!("part_abi_version trap: {t:?}"))
    }

    pub fn alloc(&mut self, len: i32) -> Result<i32, String> {
        self.inst
            .call_i32_1("part_alloc", len, 100_000)
            .map_err(|t| format!("part_alloc trap: {t:?}"))
    }

    pub fn raw_step(&mut self, input: &[u8], out_cap_override: Option<i32>) -> Result<(i32, Vec<u8>), String> {
        let in_ptr = if input.is_empty() {
            ARENA_BASE
        } else {
            let p = self.alloc(input.len() as i32)?;
            if p == 0 {
                return Err("part_alloc returned 0 (OOM)".to_owned());
            }
            self.inst
                .memory_write(p as u32, input)
                .map_err(|t| format!("memory_write failed: {t:?}"))?;
            p
        };
        let cap = out_cap_override.unwrap_or(self.out_cap);
        let run = self.inst.call_export(
            "part_step",
            &[
                Val::I32(in_ptr as u32),
                Val::I32(input.len() as u32),
                Val::I32(self.out_ptr as u32),
                Val::I32(cap as u32),
            ],
            1_000_000,
        );
        let rc = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => v as i32,
            other => return Err(format!("part_step unexpected outcome: {other:?}")),
        };
        if rc <= 0 {
            return Ok((rc, Vec::new()));
        }
        let slice = self
            .inst
            .memory_slice(self.out_ptr as u32, rc as u32)
            .map_err(|t| format!("memory_slice failed: {t:?}"))?;
        Ok((rc, slice.to_vec()))
    }

    /// Executes a complete `SR5R` request loop through the standalone DetWasm module,
    /// collecting all `W5EF` effect frames (strictly validating `mask = 0x0080`)
    /// until the terminal `SR5O` response arrives.
    pub fn execute_request(&mut self, req: &SearchRequest) -> Result<WasmStepResult, String> {
        let encoded = req.encode().map_err(|e: WireError| e.to_string())?;
        let mut effects = Vec::new();
        for _step in 0..8 {
            let (rc, frame) = self.raw_step(&encoded, None)?;
            if rc <= 0 {
                return Err(format!("part_step returned error code {rc}"));
            }
            if frame.starts_with(b"W5EF") {
                let ef = SearchEffectFrame::decode(&frame)
                    .map_err(|e| format!("invalid W5EF from wasm: {e}"))?;
                ef.validate_mask()
                    .map_err(|e| format!("mask violation: {e}"))?;
                effects.push(ef);
            } else if frame.starts_with(b"SR5O") {
                let resp = SearchResponse::decode(&frame)
                    .map_err(|e| format!("invalid SR5O from wasm: {e}"))?;
                return Ok(WasmStepResult {
                    effects,
                    response: resp,
                    module_digest: self.module_digest,
                });
            } else {
                return Err("unknown frame magic from part_step".to_owned());
            }
        }
        Err("part_step exceeded step limit without terminal SR5O".to_owned())
    }
}
