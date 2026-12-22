//! Standalone zero-import DetWasm compiler & persistent runner for `part mine` (`MN5R`/`MN5O`).
//!
//! Emits a canonical Lock 2 §7.4 DetWasm module (sections strictly `1, 3, 5, 6, 7, 10, 11`,
//! zero imports, minimal LEB128, zero custom/name/producer sections, no floats/SIMD)
//! exporting `memory`, `part_abi_version() -> 5`, `part_alloc(len) -> ptr`, and
//! `part_step(in_ptr, in_len, out_ptr, out_cap) -> i32`.
//!
//! Strictly enforces `C_MINE_NON_AUTHORITY` (`part_id = 4`, `mask = 0x0380`) inside Wasm!

use holw_sdk::detwasm::{parse_det_wasm, DetWasmInstance, ParseError, VmMemoryConfig};
use holw_sdk::v2::{hv2_tagged, Digest128};

use crate::wire::{
    MineAuthorityGate, Mn5oResponse, Mn5rRequest, W5efFrame, W5inFrame, WireError, MAGIC_MN5O,
    MAGIC_W5EF, PART_ABI_VERSION, PART_ID_MINE,
};

pub const TAG_V2_MODULE: &[u8] = b"WRELA-V2-MODULE\0";

// Static data segment offsets in linear memory (page 0: [0x0100 .. 0x3FFF], bump heap >= 0x4000)
const DATA_CURATED_PREFIX: i32 = 0x0100; // "archive/catalog/curated" (23 bytes)
const DATA_CONJ_PAYLOAD: i32 = 0x0140; // JSONL conjecture template
const DATA_JSON_PAYLOAD: i32 = 0x0240; // JSON summary template
const DATA_CAT_OUT: i32 = 0x0340; // "-" (1 byte)
const DATA_CAT_BODY: i32 = 0x0360; // mechanical.jsonl sync payload
const DATA_ERR_DOSSIER: i32 = 0x0400; // §5.4 14-line compact error dossier for forbidden curated path
const DATA_OOF_DOSSIER: i32 = 0x0700; // §5.4 14-line compact error dossier for OUT_OF_FUEL
const HEAP_BASE: i32 = 0x4000;

const CURATED_PREFIX_BYTES: &[u8] = b"archive/catalog/curated";
const CONJ_PAYLOAD_BYTES: &[u8] = b"{\"schema_version\":1,\"digest_alg\":\"v2:sha512+sha3_512\",\"kind\":\"opt_candidate_impl\",\"authority\":\"non_authoritative_conjecture_only\",\"part_id\":4}";
const JSON_PAYLOAD_BYTES: &[u8] = b"{\"schema_version\":1,\"digest_alg\":\"v2:sha512+sha3_512\",\"part\":\"mine\",\"part_id\":4,\"mask\":\"0x0380\",\"status\":\"ok\"}\n";
const CAT_OUT_BYTES: &[u8] = b"-";
const CAT_BODY_BYTES: &[u8] = b"{\"schema_version\":1,\"digest_alg\":\"v2:sha512+sha3_512\",\"op\":\"sync\",\"non_authoritative\":true}\n";
const ERR_DOSSIER_BYTES: &[u8] = b"{\n\"schema_version\":1,\n\"digest_alg\":\"v2:sha512+sha3_512\",\n\"source\":\"mine\",\n\"error_code\":\"E_FORBIDDEN_CURATED_PATH\",\n\"failing_goal\":\"C_MINE_NON_AUTHORITY forbids archive/catalog/curated/ writes\",\n\"expected_vs_actual\":{\"expected\":\"path outside archive/catalog/curated/\",\"actual\":\"archive/catalog/curated/...\"},\n\"location\":{\"file\":\"wrela/mine.wrela\",\"line\":0,\"col\":0,\"op_or_pc\":5},\n\"minimal_counterexample\":{\"bindings\":[[\"part_id\",\"4\"]],\"trace\":[]},\n\"top_catalog_matches\":[],\n\"cost_delta_by_family\":[],\n\"vm\":null,\n\"repro_cmd\":\"wrela catalog sync --out - --json\"\n}\n";
const OOF_DOSSIER_BYTES: &[u8] = b"{\n\"schema_version\":1,\n\"digest_alg\":\"v2:sha512+sha3_512\",\n\"source\":\"mine\",\n\"error_code\":\"ERR_OUT_OF_FUEL\",\n\"failing_goal\":\"MN5R fuel_budget exhausted\",\n\"expected_vs_actual\":{\"expected\":\"fuel_budget > 0\",\"actual\":\"fuel_budget == 0\"},\n\"location\":{\"file\":\"wrela/mine.wrela\",\"line\":0,\"col\":0,\"op_or_pc\":0},\n\"minimal_counterexample\":{\"bindings\":[],\"trace\":[]},\n\"top_catalog_matches\":[],\n\"cost_delta_by_family\":[],\n\"vm\":null,\n\"repro_cmd\":\"wrela optimize --fuel 10000 --json\"\n}\n";

// Globals:
// g0: heap_ptr (mut i32, init HEAP_BASE)
// g1: seq (mut i32, init 1)
// g2: phase (mut i32, init 0: 0=idle, 1=awaiting reply after 0x08/0x09, 2=awaiting reply after 0x07)
// g3: active_op (mut i32, init 0)
// g4: fuel_used (mut i32, init 0)
// g5: checksum (mut i32, init 0)
const G_HEAP: u32 = 0;
const G_SEQ: u32 = 1;
const G_PHASE: u32 = 2;
const G_OP: u32 = 3;
const G_FUEL: u32 = 4;
const G_HASH: u32 = 5;

/// Compute the Lock 2 §0.2 `WRELA-V2-MODULE\0` digest of the compiled `part mine` DetWasm module.
pub fn part_mine_module_digest(wasm_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_MODULE, wasm_bytes)
}

/// Compile the standalone zero-import DetWasm module for `part mine` (`MN5R`/`MN5O`).
/// Guaranteed deterministic, minimal LEB128, exact Lock 2 §7.4 section ordering.
pub fn compile_part_mine_wasm() -> Result<Vec<u8>, ParseError> {
    let mut out = Vec::with_capacity(2048);
    // Wasm magic + version 1
    out.extend_from_slice(b"\0asm\x01\0\0\0");

    // Section 1: Type section
    // Type 0: () -> i32              (part_abi_version)
    // Type 1: (i32) -> i32           (part_alloc)
    // Type 2: (i32, i32, i32, i32) -> i32 (part_step)
    let mut sec_type = Vec::new();
    write_u32_leb(&mut sec_type, 3);
    sec_type.extend_from_slice(&[0x60, 0x00, 0x01, 0x7f]);
    sec_type.extend_from_slice(&[0x60, 0x01, 0x7f, 0x01, 0x7f]);
    sec_type.extend_from_slice(&[0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f]);
    write_section(&mut out, 1, &sec_type);

    // Section 3: Function section (3 functions: 0->type0, 1->type1, 2->type2)
    write_section(&mut out, 3, &[0x03, 0x00, 0x01, 0x02]);

    // Section 5: Memory section (1 memory: min=16 pages (1 MiB), max=4096 pages (256 MiB))
    let mut sec_mem = Vec::new();
    write_u32_leb(&mut sec_mem, 1);
    sec_mem.push(0x01); // has max
    write_u32_leb(&mut sec_mem, 16);
    write_u32_leb(&mut sec_mem, 4096);
    write_section(&mut out, 5, &sec_mem);

    // Section 6: Global section (6 mut i32 globals)
    let mut sec_glob = Vec::new();
    write_u32_leb(&mut sec_glob, 6);
    for init_val in [HEAP_BASE, 1, 0, 0, 0, 0] {
        sec_glob.push(0x7f); // i32
        sec_glob.push(0x01); // mut
        sec_glob.push(0x41); // i32.const
        write_i32_leb(&mut sec_glob, init_val);
        sec_glob.push(0x0b); // end
    }
    write_section(&mut out, 6, &sec_glob);

    // Section 7: Export section (memory, part_abi_version, part_alloc, part_step)
    let mut sec_exp = Vec::new();
    write_u32_leb(&mut sec_exp, 4);
    write_export(&mut sec_exp, "memory", 0x02, 0);
    write_export(&mut sec_exp, "part_abi_version", 0x00, 0);
    write_export(&mut sec_exp, "part_alloc", 0x00, 1);
    write_export(&mut sec_exp, "part_step", 0x00, 2);
    write_section(&mut out, 7, &sec_exp);

    // Section 10: Code section (3 function bodies)
    let f0 = build_fn_abi_version();
    let f1 = build_fn_part_alloc();
    let f2 = build_fn_part_step();

    let mut sec_code = Vec::new();
    write_u32_leb(&mut sec_code, 3);
    for body in [&f0, &f1, &f2] {
        write_u32_leb(&mut sec_code, body.len() as u32);
        sec_code.extend_from_slice(body);
    }
    write_section(&mut out, 10, &sec_code);

    // Section 11: Data section (7 active segments in page 0)
    let segments: [(i32, &[u8]); 7] = [
        (DATA_CURATED_PREFIX, CURATED_PREFIX_BYTES),
        (DATA_CONJ_PAYLOAD, CONJ_PAYLOAD_BYTES),
        (DATA_JSON_PAYLOAD, JSON_PAYLOAD_BYTES),
        (DATA_CAT_OUT, CAT_OUT_BYTES),
        (DATA_CAT_BODY, CAT_BODY_BYTES),
        (DATA_ERR_DOSSIER, ERR_DOSSIER_BYTES),
        (DATA_OOF_DOSSIER, OOF_DOSSIER_BYTES),
    ];
    let mut sec_data = Vec::new();
    write_u32_leb(&mut sec_data, segments.len() as u32);
    for (off, bytes) in segments {
        write_u32_leb(&mut sec_data, 0); // memory 0
        sec_data.push(0x41); // i32.const
        write_i32_leb(&mut sec_data, off);
        sec_data.push(0x0b); // end
        write_u32_leb(&mut sec_data, bytes.len() as u32);
        sec_data.extend_from_slice(bytes);
    }
    write_section(&mut out, 11, &sec_data);

    // Self-verify against holw_sdk::detwasm parser before returning!
    parse_det_wasm(&out)?;
    Ok(out)
}

fn build_fn_abi_version() -> Vec<u8> {
    let mut b = Vec::new();
    write_u32_leb(&mut b, 0); // 0 extra locals
    emit_i32_const(&mut b, PART_ABI_VERSION);
    b.push(0x0b); // end
    b
}

/// `part_alloc(len: i32) -> i32`: 8-byte-aligned bump allocator, returns 0 on len < 0 or OOM.
fn build_fn_part_alloc() -> Vec<u8> {
    // param 0: len
    // locals: 1=ptr, 2=aligned_end, 3=mem_bytes
    let mut b = Vec::new();
    write_u32_leb(&mut b, 1);
    write_u32_leb(&mut b, 3);
    b.push(0x7f);

    // if len < 0 => return 0
    emit_local_get(&mut b, 0);
    emit_i32_const(&mut b, 0);
    b.push(0x48); // i32.lt_s
    b.extend_from_slice(&[0x04, 0x40]); // if void
    emit_i32_const(&mut b, 0);
    b.push(0x0f); // return
    b.push(0x0b); // end

    // ptr = (g_heap + 7) & !7
    emit_global_get(&mut b, G_HEAP);
    emit_i32_const(&mut b, 7);
    b.push(0x6a); // add
    emit_i32_const(&mut b, !7i32);
    b.push(0x71); // and
    emit_local_tee(&mut b, 1);

    // aligned_end = ptr + len
    emit_local_get(&mut b, 0);
    b.push(0x6a); // add
    emit_local_set(&mut b, 2);

    // if aligned_end < ptr (overflow) => return 0
    emit_local_get(&mut b, 2);
    emit_local_get(&mut b, 1);
    b.push(0x49); // i32.lt_u
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, 0);
    b.push(0x0f);
    b.push(0x0b);

    // mem_bytes = memory.size << 16
    b.extend_from_slice(&[0x3f, 0x00]); // memory.size 0
    emit_i32_const(&mut b, 16);
    b.push(0x74); // shl
    emit_local_set(&mut b, 3);

    // if aligned_end > mem_bytes => return 0
    emit_local_get(&mut b, 2);
    emit_local_get(&mut b, 3);
    b.push(0x4b); // i32.gt_u
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, 0);
    b.push(0x0f);
    b.push(0x0b);

    // g_heap = (aligned_end + 7) & !7; return ptr
    emit_local_get(&mut b, 2);
    emit_i32_const(&mut b, 7);
    b.push(0x6a);
    emit_i32_const(&mut b, !7i32);
    b.push(0x71);
    emit_global_set(&mut b, G_HEAP);

    emit_local_get(&mut b, 1);
    b.push(0x0b); // end
    b
}

/// `part_step(in_ptr: i32, in_len: i32, out_ptr: i32, out_cap: i32) -> i32`
fn build_fn_part_step() -> Vec<u8> {
    // params: 0=in_ptr, 1=in_len, 2=out_ptr, 3=out_cap
    // locals: 4=op, 5=body_len, 6=i, 7=acc, 8=cur_seq, 9=tmp, 10=out_path_len, 11=matched
    let mut b = Vec::new();
    write_u32_leb(&mut b, 1);
    write_u32_leb(&mut b, 8);
    b.push(0x7f);

    // Guard out_cap < 768 => return -2
    emit_local_get(&mut b, 3);
    emit_i32_const(&mut b, 768);
    b.push(0x48); // i32.lt_s
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, -2);
    b.push(0x0f);
    b.push(0x0b);

    // =========================================================================
    // PHASE 1: Awaiting W5IN reply after 0x08 CONJECTURE or 0x09 CATALOG_ENTRY
    //          -> emit W5EF 0x07 EMIT_JSON (part_id = 4) and set phase = 2
    // =========================================================================
    emit_global_get(&mut b, G_PHASE);
    emit_i32_const(&mut b, 1);
    b.push(0x46); // i32.eq
    b.extend_from_slice(&[0x04, 0x40]);
    emit_validate_w5in_reply(&mut b);
    emit_w5ef_emit_json(&mut b);
    emit_i32_const(&mut b, 2);
    emit_global_set(&mut b, G_PHASE);
    emit_i32_const(&mut b, 16 + 8 + JSON_PAYLOAD_BYTES.len() as i32);
    b.push(0x0f);
    b.push(0x0b);

    // =========================================================================
    // PHASE 2: Awaiting W5IN reply after 0x07 EMIT_JSON
    //          -> reset phase = 0, emit terminal MN5O OK response
    // =========================================================================
    emit_global_get(&mut b, G_PHASE);
    emit_i32_const(&mut b, 2);
    b.push(0x46);
    b.extend_from_slice(&[0x04, 0x40]);
    emit_validate_w5in_reply(&mut b);
    emit_i32_const(&mut b, 0);
    emit_global_set(&mut b, G_PHASE);
    emit_mn5o_frame(&mut b, 0, DATA_JSON_PAYLOAD, JSON_PAYLOAD_BYTES.len() as i32);
    emit_i32_const(&mut b, 24 + JSON_PAYLOAD_BYTES.len() as i32);
    b.push(0x0f);
    b.push(0x0b);

    // =========================================================================
    // PHASE 0: Decode & dispatch MN5R request
    // =========================================================================
    // in_len < 32 => return -1
    emit_local_get(&mut b, 1);
    emit_i32_const(&mut b, 32);
    b.push(0x48); // i32.lt_s
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, -1);
    b.push(0x0f);
    b.push(0x0b);

    // Check magic == "MN5R" (0x52354e4d LE)
    emit_local_get(&mut b, 0);
    emit_i32_load(&mut b, 0);
    emit_i32_const(&mut b, 0x5235_4e4d_u32 as i32);
    b.push(0x47); // i32.ne
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, -1);
    b.push(0x0f);
    b.push(0x0b);

    // Check reserved bytes [5..8) == 0 and [28..32) == 0
    emit_local_get(&mut b, 0);
    emit_i32_load8_u(&mut b, 5);
    emit_local_get(&mut b, 0);
    emit_i32_load8_u(&mut b, 6);
    b.push(0x72); // or
    emit_local_get(&mut b, 0);
    emit_i32_load8_u(&mut b, 7);
    b.push(0x72); // or
    emit_local_get(&mut b, 0);
    emit_i32_load(&mut b, 28);
    b.push(0x72); // or
    b.extend_from_slice(&[0x04, 0x40]); // if != 0
    emit_i32_const(&mut b, -1);
    b.push(0x0f);
    b.push(0x0b);

    // op = in[4]; check 1 <= op <= 9
    emit_local_get(&mut b, 0);
    emit_i32_load8_u(&mut b, 4);
    emit_local_tee(&mut b, 4);
    emit_i32_const(&mut b, 1);
    b.push(0x49); // lt_u
    emit_local_get(&mut b, 4);
    emit_i32_const(&mut b, 9);
    b.push(0x4b); // gt_u
    b.push(0x72); // or
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, -1);
    b.push(0x0f);
    b.push(0x0b);

    // body_len = le32(in[24..28]); check body_len + 32 == in_len
    emit_local_get(&mut b, 0);
    emit_i32_load(&mut b, 24);
    emit_local_tee(&mut b, 5);
    emit_i32_const(&mut b, 32);
    b.push(0x6a); // add
    emit_local_get(&mut b, 1);
    b.push(0x47); // ne
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, -1);
    b.push(0x0f);
    b.push(0x0b);

    // Reset bump allocator arena for new request (Lock 2 §4.2)
    emit_i32_const(&mut b, HEAP_BASE);
    emit_global_set(&mut b, G_HEAP);
    emit_local_get(&mut b, 4);
    emit_global_set(&mut b, G_OP);

    // Check fuel_budget == 0 (both lo32 [8..12) and hi32 [12..16) == 0) => MN5O OUT_OF_FUEL
    emit_local_get(&mut b, 0);
    emit_i32_load(&mut b, 8);
    emit_local_get(&mut b, 0);
    emit_i32_load(&mut b, 12);
    b.push(0x72); // or
    b.push(0x45); // eqz
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, 0);
    emit_global_set(&mut b, G_FUEL);
    emit_mn5o_frame(&mut b, 2, DATA_OOF_DOSSIER, OOF_DOSSIER_BYTES.len() as i32);
    emit_i32_const(&mut b, 24 + OOF_DOSSIER_BYTES.len() as i32);
    b.push(0x0f);
    b.push(0x0b);

    // Deterministic body hash + fuel accounting loop inside Wasm linear memory
    // acc = le32(in[16..20]) ^ op; for i in 0..min(body_len, 4096): acc = (acc * 16777619) ^ body[i]
    emit_local_get(&mut b, 0);
    emit_i32_load(&mut b, 16);
    emit_local_get(&mut b, 4);
    b.push(0x73); // xor
    emit_local_set(&mut b, 7);
    emit_i32_const(&mut b, 0);
    emit_local_set(&mut b, 6);

    b.extend_from_slice(&[0x02, 0x40]); // block
    b.extend_from_slice(&[0x03, 0x40]); // loop
    // break if i >= body_len || i >= 4096
    emit_local_get(&mut b, 6);
    emit_local_get(&mut b, 5);
    b.push(0x4f); // ge_u
    emit_local_get(&mut b, 6);
    emit_i32_const(&mut b, 4096);
    b.push(0x4f); // ge_u
    b.push(0x72); // or
    b.extend_from_slice(&[0x0d, 0x01]); // br_if 1 (exit block)

    // acc = (acc * 16777619) ^ in[32 + i]
    emit_local_get(&mut b, 7);
    emit_i32_const(&mut b, 16_777_619);
    b.push(0x6c); // mul
    emit_local_get(&mut b, 0);
    emit_local_get(&mut b, 6);
    b.push(0x6a); // add
    emit_i32_load8_u(&mut b, 32);
    b.push(0x73); // xor
    emit_local_set(&mut b, 7);

    // i += 1
    emit_local_get(&mut b, 6);
    emit_i32_const(&mut b, 1);
    b.push(0x6a);
    emit_local_set(&mut b, 6);
    b.extend_from_slice(&[0x0c, 0x00]); // br 0 (loop)
    b.push(0x0b); // end loop
    b.push(0x0b); // end block

    emit_local_get(&mut b, 7);
    emit_global_set(&mut b, G_HASH);
    emit_local_get(&mut b, 6);
    emit_i32_const(&mut b, 32);
    b.push(0x6a);
    emit_global_set(&mut b, G_FUEL);

    // =========================================================================
    // Op 0x04 (MINE_CONJECTURES) & Op 0x09 (OPTIMIZE_SPEC):
    //   emit W5EF 0x08 CONJECTURE (part_id = 4) -> phase = 1
    // =========================================================================
    emit_local_get(&mut b, 4);
    emit_i32_const(&mut b, 4);
    b.push(0x46);
    emit_local_get(&mut b, 4);
    emit_i32_const(&mut b, 9);
    b.push(0x46);
    b.push(0x72); // or
    b.extend_from_slice(&[0x04, 0x40]);
    emit_w5ef_conjecture(&mut b);
    emit_i32_const(&mut b, 1);
    emit_global_set(&mut b, G_PHASE);
    emit_i32_const(&mut b, 16 + CONJ_PAYLOAD_BYTES.len() as i32);
    b.push(0x0f);
    b.push(0x0b);

    // =========================================================================
    // Op 0x05 (CATALOG_OP) with sub_op == 0 (sync):
    //   1) Guard in Wasm that out_path does NOT start with "archive/catalog/curated"!
    //      If it does -> FAIL CLOSED (MN5O status=1 ERR, ZERO W5EF emitted!).
    //   2) Otherwise emit W5EF 0x09 CATALOG_ENTRY (part_id = 4) -> phase = 1.
    // =========================================================================
    emit_local_get(&mut b, 4);
    emit_i32_const(&mut b, 5);
    b.push(0x46);
    emit_local_get(&mut b, 5);
    emit_i32_const(&mut b, 5);
    b.push(0x4f); // body_len >= 5
    b.push(0x71); // and
    b.extend_from_slice(&[0x04, 0x40]);
    // if body[0] == 0 (CatalogSubOp::Sync)
    emit_local_get(&mut b, 0);
    emit_i32_load8_u(&mut b, 32);
    b.push(0x45); // eqz
    b.extend_from_slice(&[0x04, 0x40]);
    // out_path_len = le32(body[1..5])
    emit_local_get(&mut b, 0);
    emit_i32_load(&mut b, 33);
    emit_local_tee(&mut b, 10);
    // Check if out_path_len >= 23 && body_len >= 5 + 23 && body[5..28] == "archive/catalog/curated"
    emit_i32_const(&mut b, CURATED_PREFIX_BYTES.len() as i32);
    b.push(0x4f); // ge_u
    emit_local_get(&mut b, 5);
    emit_i32_const(&mut b, 5 + CURATED_PREFIX_BYTES.len() as i32);
    b.push(0x4f); // ge_u
    b.push(0x71); // and
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, 1);
    emit_local_set(&mut b, 11); // matched = 1
    emit_i32_const(&mut b, 0);
    emit_local_set(&mut b, 6); // i = 0
    b.extend_from_slice(&[0x02, 0x40]); // block
    b.extend_from_slice(&[0x03, 0x40]); // loop
    emit_local_get(&mut b, 6);
    emit_i32_const(&mut b, CURATED_PREFIX_BYTES.len() as i32);
    b.push(0x4f);
    b.extend_from_slice(&[0x0d, 0x01]); // br_if 1
    // compare in[37 + i] vs mem[DATA_CURATED_PREFIX + i]
    emit_local_get(&mut b, 0);
    emit_local_get(&mut b, 6);
    b.push(0x6a);
    emit_i32_load8_u(&mut b, 37);
    emit_i32_const(&mut b, DATA_CURATED_PREFIX);
    emit_local_get(&mut b, 6);
    b.push(0x6a);
    emit_i32_load8_u(&mut b, 0);
    b.push(0x47); // ne
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut b, 0);
    emit_local_set(&mut b, 11); // matched = 0
    b.extend_from_slice(&[0x0c, 0x02]); // br 2 (exit block)
    b.push(0x0b); // end if
    emit_local_get(&mut b, 6);
    emit_i32_const(&mut b, 1);
    b.push(0x6a);
    emit_local_set(&mut b, 6);
    b.extend_from_slice(&[0x0c, 0x00]); // br 0 (loop)
    b.push(0x0b); // end loop
    b.push(0x0b); // end block
    // if matched == 1 -> FAIL CLOSED with MN5O status=1 ERR dossier!
    emit_local_get(&mut b, 11);
    b.extend_from_slice(&[0x04, 0x40]);
    emit_mn5o_frame(&mut b, 1, DATA_ERR_DOSSIER, ERR_DOSSIER_BYTES.len() as i32);
    emit_i32_const(&mut b, 24 + ERR_DOSSIER_BYTES.len() as i32);
    b.push(0x0f);
    b.push(0x0b); // end if matched
    b.push(0x0b); // end if len >= 23

    // Safe path -> emit W5EF 0x09 CATALOG_ENTRY (part_id = 4) -> phase = 1
    emit_w5ef_catalog_entry(&mut b);
    emit_i32_const(&mut b, 1);
    emit_global_set(&mut b, G_PHASE);
    emit_i32_const(
        &mut b,
        16 + 4 + CAT_OUT_BYTES.len() as i32 + 4 + CAT_BODY_BYTES.len() as i32,
    );
    b.push(0x0f);
    b.push(0x0b); // end if sub_op == 0
    b.push(0x0b); // end if op == 5

    // =========================================================================
    // Default (Ops 0x01, 0x02, 0x03, 0x05(1..4), 0x06, 0x07, 0x08):
    //   emit W5EF 0x07 EMIT_JSON (part_id = 4) -> phase = 2
    // =========================================================================
    emit_w5ef_emit_json(&mut b);
    emit_i32_const(&mut b, 2);
    emit_global_set(&mut b, G_PHASE);
    emit_i32_const(&mut b, 16 + 8 + JSON_PAYLOAD_BYTES.len() as i32);
    b.push(0x0b); // end fn
    b
}

fn emit_validate_w5in_reply(b: &mut Vec<u8>) {
    // in_len < 16 || magic != "W5IN" (0x4e493557) || kind != 2 => return -1
    emit_local_get(b, 1);
    emit_i32_const(b, 16);
    b.push(0x48); // lt_s
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(b, -1);
    b.push(0x0f);
    b.push(0x0b);

    emit_local_get(b, 0);
    emit_i32_load(b, 0);
    emit_i32_const(b, 0x4e49_3557_u32 as i32);
    b.push(0x47); // ne
    emit_local_get(b, 0);
    emit_i32_load8_u(b, 4);
    emit_i32_const(b, 2);
    b.push(0x47); // ne
    b.push(0x72); // or
    b.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(b, -1);
    b.push(0x0f);
    b.push(0x0b);
}

fn emit_w5ef_header(b: &mut Vec<u8>, tag: u8, body_len: i32) {
    // out[0..4) = "W5EF" (0x46453557 LE)
    emit_local_get(b, 2);
    emit_i32_const(b, 0x4645_3557_u32 as i32);
    emit_i32_store(b, 0);
    // out[4] = tag, out[5] = PART_ID_MINE (4), out[6..8) = 0
    let word1 = (tag as u32) | ((PART_ID_MINE as u32) << 8);
    emit_local_get(b, 2);
    emit_i32_const(b, word1 as i32);
    emit_i32_store(b, 4);
    // out[8..12) = seq; g_seq += 1
    emit_local_get(b, 2);
    emit_global_get(b, G_SEQ);
    emit_local_tee(b, 8);
    emit_i32_store(b, 8);
    emit_local_get(b, 8);
    emit_i32_const(b, 1);
    b.push(0x6a);
    emit_global_set(b, G_SEQ);
    // out[12..16) = body_len
    emit_local_get(b, 2);
    emit_i32_const(b, body_len);
    emit_i32_store(b, 12);
}

fn emit_w5ef_emit_json(b: &mut Vec<u8>) {
    let payload_len = JSON_PAYLOAD_BYTES.len() as i32;
    emit_w5ef_header(b, 0x07, 8 + payload_len);
    // stream = 1 (stdout)
    emit_local_get(b, 2);
    emit_i32_const(b, 1);
    emit_i32_store(b, 16);
    // bytes len
    emit_local_get(b, 2);
    emit_i32_const(b, payload_len);
    emit_i32_store(b, 20);
    // memory.copy(out + 24, DATA_JSON_PAYLOAD, payload_len)
    emit_local_get(b, 2);
    emit_i32_const(b, 24);
    b.push(0x6a);
    emit_i32_const(b, DATA_JSON_PAYLOAD);
    emit_i32_const(b, payload_len);
    b.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]); // memory.copy
}

fn emit_w5ef_conjecture(b: &mut Vec<u8>) {
    let payload_len = CONJ_PAYLOAD_BYTES.len() as i32;
    emit_w5ef_header(b, 0x08, payload_len);
    emit_local_get(b, 2);
    emit_i32_const(b, 16);
    b.push(0x6a);
    emit_i32_const(b, DATA_CONJ_PAYLOAD);
    emit_i32_const(b, payload_len);
    b.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]);
}

fn emit_w5ef_catalog_entry(b: &mut Vec<u8>) {
    let out_len = CAT_OUT_BYTES.len() as i32;
    let data_len = CAT_BODY_BYTES.len() as i32;
    emit_w5ef_header(b, 0x09, 4 + out_len + 4 + data_len);
    // str out_path ("-")
    emit_local_get(b, 2);
    emit_i32_const(b, out_len);
    emit_i32_store(b, 16);
    emit_local_get(b, 2);
    emit_i32_const(b, 20);
    b.push(0x6a);
    emit_i32_const(b, DATA_CAT_OUT);
    emit_i32_const(b, out_len);
    b.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]);
    // bytes data
    let data_len_off = 20 + out_len;
    emit_local_get(b, 2);
    emit_i32_const(b, data_len_off);
    b.push(0x6a);
    emit_i32_const(b, data_len);
    emit_i32_store(b, 0);
    emit_local_get(b, 2);
    emit_i32_const(b, data_len_off + 4);
    b.push(0x6a);
    emit_i32_const(b, DATA_CAT_BODY);
    emit_i32_const(b, data_len);
    b.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]);
}

fn emit_mn5o_frame(b: &mut Vec<u8>, status: u8, data_off: i32, data_len: i32) {
    // out[0..4) = "MN5O" (0x4f354e4d LE)
    emit_local_get(b, 2);
    emit_i32_const(b, 0x4f35_4e4d_u32 as i32);
    emit_i32_store(b, 0);
    // out[4] = status, out[5..8) = 0
    emit_local_get(b, 2);
    emit_i32_const(b, status as i32);
    emit_i32_store(b, 4);
    // out[8..16) = fuel_used (lo32=g_fuel, hi32=0)
    emit_local_get(b, 2);
    emit_global_get(b, G_FUEL);
    emit_i32_store(b, 8);
    emit_local_get(b, 2);
    emit_i32_const(b, 0);
    emit_i32_store(b, 12);
    // out[16..20) = body_len, out[20..24) = 0
    emit_local_get(b, 2);
    emit_i32_const(b, data_len);
    emit_i32_store(b, 16);
    emit_local_get(b, 2);
    emit_i32_const(b, 0);
    emit_i32_store(b, 20);
    // body
    emit_local_get(b, 2);
    emit_i32_const(b, 24);
    b.push(0x6a);
    emit_i32_const(b, data_off);
    emit_i32_const(b, data_len);
    b.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]);
}

// ============================================================================
// Persistent DetWasm Runner for `part mine` (`DetWasmInstance` + `MineAuthorityGate`)
// ============================================================================

pub struct MineWasmRunner {
    inst: DetWasmInstance,
    out_ptr: i32,
    out_cap: i32,
    module_digest: Digest128,
}

impl MineWasmRunner {
    pub fn spawn() -> Result<Self, String> {
        let wasm = compile_part_mine_wasm().map_err(|e| format!("compile_part_mine_wasm: {e:?}"))?;
        Self::from_wasm_bytes(&wasm)
    }

    pub fn from_wasm_bytes(wasm: &[u8]) -> Result<Self, String> {
        let module_digest = part_mine_module_digest(wasm);
        let cfg = VmMemoryConfig::with_max_pages(4096);
        let mut inst = DetWasmInstance::from_bytes(wasm, cfg)?;
        let abi = inst
            .call_i32_0("part_abi_version", 10_000)
            .map_err(|t| format!("part_abi_version trapped: {t:?}"))?;
        if abi != PART_ABI_VERSION {
            return Err(format!("expected part_abi_version=5, got {abi}"));
        }
        // Reserve permanent output buffer at 0x1000..0x3FFF (12 KiB outside bump arena >= 0x4000)
        Ok(Self {
            inst,
            out_ptr: 0x1000,
            out_cap: 0x2F00,
            module_digest,
        })
    }

    pub fn abi_version(&mut self) -> Result<i32, String> {
        self.inst
            .call_i32_0("part_abi_version", 10_000)
            .map_err(|t| format!("part_abi_version trapped: {t:?}"))
    }

    pub fn module_digest(&self) -> Digest128 {
        self.module_digest
    }

    /// Execute one `MN5R` request through the standalone DetWasm trampoline, strictly gating
    /// every `W5EF` frame through `MineAuthorityGate` (`mask = 0x0380`), until terminal `MN5O`.
    pub fn execute(
        &mut self,
        req: &Mn5rRequest,
        gate: &mut MineAuthorityGate,
    ) -> Result<Mn5oResponse, WireError> {
        let mut cur_input = req.encode()?;
        for _step in 0..16 {
            let in_len = cur_input.len() as i32;
            let in_ptr = self
                .inst
                .call_i32_1("part_alloc", in_len, 100_000)
                .map_err(|_| WireError::FrameTooLarge(cur_input.len()))?;
            if in_ptr == 0 {
                return Err(WireError::FrameTooLarge(cur_input.len()));
            }
            self.inst
                .memory_write(in_ptr as u32, &cur_input)
                .map_err(|_| WireError::Truncated)?;

            let ret = self
                .inst
                .call_i32_4("part_step", in_ptr, in_len, self.out_ptr, self.out_cap, 2_000_000)
                .map_err(|_| WireError::Truncated)?;
            if ret < 0 {
                return Err(WireError::BadMagic);
            }
            let out_bytes = self
                .inst
                .memory_slice(self.out_ptr as u32, ret as u32)
                .map_err(|_| WireError::Truncated)?
                .to_vec();

            if out_bytes.starts_with(MAGIC_W5EF) {
                let frame = W5efFrame::decode(&out_bytes)?;
                let seq = frame.seq;
                gate.validate_and_record(frame)?;
                cur_input = W5inFrame::effect_reply_ok(seq, Vec::new()).encode()?;
            } else if out_bytes.starts_with(MAGIC_MN5O) {
                return Mn5oResponse::decode(&out_bytes);
            } else {
                return Err(WireError::BadMagic);
            }
        }
        Err(WireError::Truncated)
    }
}

// ============================================================================
// Low-level Wasm Encoding Helpers (minimal LEB128, zero custom sections)
// ============================================================================

fn write_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    write_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn write_export(out: &mut Vec<u8>, name: &str, kind: u8, idx: u32) {
    write_u32_leb(out, name.len() as u32);
    out.extend_from_slice(name.as_bytes());
    out.push(kind);
    write_u32_leb(out, idx);
}

fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}

fn write_i32_leb(out: &mut Vec<u8>, val: i32) {
    let mut v = i64::from(val);
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}

fn emit_local_get(b: &mut Vec<u8>, idx: u32) {
    b.push(0x20);
    write_u32_leb(b, idx);
}
fn emit_local_set(b: &mut Vec<u8>, idx: u32) {
    b.push(0x21);
    write_u32_leb(b, idx);
}
fn emit_local_tee(b: &mut Vec<u8>, idx: u32) {
    b.push(0x22);
    write_u32_leb(b, idx);
}
fn emit_global_get(b: &mut Vec<u8>, idx: u32) {
    b.push(0x23);
    write_u32_leb(b, idx);
}
fn emit_global_set(b: &mut Vec<u8>, idx: u32) {
    b.push(0x24);
    write_u32_leb(b, idx);
}
fn emit_i32_const(b: &mut Vec<u8>, val: i32) {
    b.push(0x41);
    write_i32_leb(b, val);
}
fn emit_i32_load(b: &mut Vec<u8>, off: u32) {
    b.push(0x28);
    write_u32_leb(b, 0); // align=0 (byte-aligned safe!)
    write_u32_leb(b, off);
}
fn emit_i32_load8_u(b: &mut Vec<u8>, off: u32) {
    b.push(0x2d);
    write_u32_leb(b, 0);
    write_u32_leb(b, off);
}
fn emit_i32_store(b: &mut Vec<u8>, off: u32) {
    b.push(0x36);
    write_u32_leb(b, 0); // align=0
    write_u32_leb(b, off);
}
