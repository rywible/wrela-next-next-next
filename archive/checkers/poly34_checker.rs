//! PR-39: Specialized DetWasm composite checkers `K_1.wasm` and `K_2.wasm`
//! for the 34-probe polynomial equivalence fragment (`C_POLY34_AGREES`).
//!
//! Included cleanly into `archive-provers` via
//! `#[path = "../../checkers/poly34_checker.rs"]`.
//!
//! Both checkers read the exact canonical `core/` WCHK VM input layout from
//! linear memory at address `0`:
//! ```text
//! [0..32]                  claim_hash: [u8; 32]
//! [32..36]                 claim_len: u32 LE
//! [36..40]                 cert_len: u32 LE
//! [40..40+claim_len]       claim_bytes = encode_term_canonical(claim)
//! [40+claim_len..total]    cert_bytes  = b"P34\x01" || [y_0..y_33 as u32 LE]
//! ```
//!
//! Verdict ABI (enforced by `holw-core`):
//! - `1`: Accept (all 34 probe evaluations of `p(x)` and `q(x)` parsed directly
//!   from `claim_bytes` match each other AND `cert_bytes`)
//! - `0`: Reject (malformed cert or probe mismatch / mutated claim)
//! - `2`: Fallback (claim is outside this checker's fast fragment; prover falls
//!   back to emitting `.holb` for native Rust `K_0`)

use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, ParseError, VmOutcome};

/// Constant ID of `archive_theories::prov_holw::C_POLY34_AGREES`.
pub const POLY34_AGREES_CONST_ID: u32 = 0x300B_0060;
/// Built-in constant ID of `holw_core::hol::CONST_WASM_STEP`.
pub const WASM_STEP_CONST_ID: u32 = 4;
/// Built-in type ID of `holw_core::hol::TY_U32`.
pub const TY_U32_ID: u32 = 6;
/// Certificate magic header (`b"P34\x01"` little-endian `u32`).
pub const POLY34_CERT_MAGIC: [u8; 4] = *b"P34\x01";
pub const POLY34_CERT_MAGIC_U32: u32 = u32::from_le_bytes(POLY34_CERT_MAGIC);
/// Exact byte length of a 34-probe polynomial certificate (`4 + 34 * 4 = 140`).
pub const POLY34_CERT_BYTES_LEN: usize = 4 + 34 * 4;
/// Default fuel ceiling for `K_1.wasm` checked admissions.
pub const K1_POLY34_DEFAULT_FUEL: u64 = 500_000;
/// Default fuel ceiling for `K_2.wasm` checked admissions.
pub const K2_POLY34_DEFAULT_FUEL: u64 = K1_POLY34_DEFAULT_FUEL;

/// Encodes the compact 140-byte 34-probe polynomial certificate from expected
/// evaluations `[y_0, ..., y_33]`.
pub fn encode_poly34_cert(probes: &[u32; 34]) -> Vec<u8> {
    let mut out = Vec::with_capacity(POLY34_CERT_BYTES_LEN);
    out.extend_from_slice(&POLY34_CERT_MAGIC);
    for &y in probes {
        out.extend_from_slice(&y.to_le_bytes());
    }
    out
}

/// Builds the exact deterministic VM input buffer that `core/src/hol.rs` passes
/// to registered `K_i.wasm` checkers:
/// `(claim_hash || claim_len_le || cert_len_le || claim_bytes || cert_bytes)`.
pub fn build_checker_vm_input(claim_hash: &[u8; 32], claim_bytes: &[u8], cert_bytes: &[u8]) -> Vec<u8> {
    let mut buf = Vec::with_capacity(40 + claim_bytes.len() + cert_bytes.len());
    buf.extend_from_slice(claim_hash);
    buf.extend_from_slice(&(claim_bytes.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(cert_bytes.len() as u32).to_le_bytes());
    buf.extend_from_slice(claim_bytes);
    buf.extend_from_slice(cert_bytes);
    buf
}

/// Runs a checker `.wasm` module directly on `DetVm` for diagnostic / witness generation.
pub fn run_checker_wasm(wasm_bytes: &[u8], vm_input: &[u8], fuel: u64) -> Result<(VmOutcome, u64), ParseError> {
    let m = parse_det_wasm(wasm_bytes)?;
    let r = eval_module_bytes(&m, vm_input, fuel);
    Ok((r.outcome, r.fuel_used))
}

// ============================================================================
// Minimal Pure-Rust DetWasm Module Assembler (Memory + Globals + Multi-Func)
// ============================================================================

struct WasmAsm {
    buf: Vec<u8>,
}

impl WasmAsm {
    fn new() -> Self {
        Self { buf: Vec::with_capacity(256) }
    }
    fn op(&mut self, b: u8) -> &mut Self {
        self.buf.push(b);
        self
    }
    fn u32_leb(&mut self, mut v: u32) -> &mut Self {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.buf.push(b);
                break;
            }
            self.buf.push(b | 0x80);
        }
        self
    }
    fn i32_leb(&mut self, val: i32) -> &mut Self {
        let mut v = i64::from(val);
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
            if !done {
                b |= 0x80;
            }
            self.buf.push(b);
            if done {
                break;
            }
        }
        self
    }

    fn block_void(&mut self) -> &mut Self { self.op(0x02).op(0x40) }
    fn loop_void(&mut self) -> &mut Self { self.op(0x03).op(0x40) }
    fn if_void(&mut self) -> &mut Self { self.op(0x04).op(0x40) }
    fn else_(&mut self) -> &mut Self { self.op(0x05) }
    fn end(&mut self) -> &mut Self { self.op(0x0b) }
    fn br(&mut self, d: u32) -> &mut Self { self.op(0x0c).u32_leb(d) }
    fn br_if(&mut self, d: u32) -> &mut Self { self.op(0x0d).u32_leb(d) }
    fn ret(&mut self) -> &mut Self { self.op(0x0f) }
    fn call(&mut self, idx: u32) -> &mut Self { self.op(0x10).u32_leb(idx) }
    fn local_get(&mut self, idx: u32) -> &mut Self { self.op(0x20).u32_leb(idx) }
    fn local_set(&mut self, idx: u32) -> &mut Self { self.op(0x21).u32_leb(idx) }
    fn local_tee(&mut self, idx: u32) -> &mut Self { self.op(0x22).u32_leb(idx) }
    fn global_get(&mut self, idx: u32) -> &mut Self { self.op(0x23).u32_leb(idx) }
    fn global_set(&mut self, idx: u32) -> &mut Self { self.op(0x24).u32_leb(idx) }
    fn i32_load(&mut self, offset: u32) -> &mut Self { self.op(0x28).u32_leb(0).u32_leb(offset) }
    fn i32_load8_u(&mut self, offset: u32) -> &mut Self { self.op(0x2d).u32_leb(0).u32_leb(offset) }
    fn i32_store(&mut self, offset: u32) -> &mut Self { self.op(0x36).u32_leb(0).u32_leb(offset) }
    fn i32_const(&mut self, v: i32) -> &mut Self { self.op(0x41).i32_leb(v) }
    fn i32_eq(&mut self) -> &mut Self { self.op(0x46) }
    fn i32_ne(&mut self) -> &mut Self { self.op(0x47) }
    fn i32_lt_s(&mut self) -> &mut Self { self.op(0x48) }
    fn i32_lt_u(&mut self) -> &mut Self { self.op(0x49) }
    fn i32_gt_u(&mut self) -> &mut Self { self.op(0x4b) }
    fn i32_ge_u(&mut self) -> &mut Self { self.op(0x4f) }
    fn i32_add(&mut self) -> &mut Self { self.op(0x6a) }
    fn i32_sub(&mut self) -> &mut Self { self.op(0x6b) }
    fn i32_mul(&mut self) -> &mut Self { self.op(0x6c) }
    fn i32_and(&mut self) -> &mut Self { self.op(0x71) }
    fn i32_or(&mut self) -> &mut Self { self.op(0x72) }
    fn i32_xor(&mut self) -> &mut Self { self.op(0x73) }
    fn i32_shl(&mut self) -> &mut Self { self.op(0x74) }
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn encode_func_body(extra_i32_locals: u32, body: &[u8]) -> Vec<u8> {
    let mut f = Vec::with_capacity(body.len() + 8);
    if extra_i32_locals == 0 {
        push_u32_leb(&mut f, 0);
    } else {
        push_u32_leb(&mut f, 1);
        push_u32_leb(&mut f, extra_i32_locals);
        f.push(0x7f);
    }
    f.extend_from_slice(body);
    f.push(0x0b);
    f
}

fn assemble_module(
    types: &[(&[u8], &[u8])],
    func_type_idxs: &[u32],
    mem_min_pages: u32,
    mut_i32_globals: u32,
    export_check_func_idx: u32,
    bodies: &[Vec<u8>],
) -> Result<Vec<u8>, ParseError> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();

    // Section 1: Type
    let mut sec1 = Vec::new();
    push_u32_leb(&mut sec1, types.len() as u32);
    for &(params, results) in types {
        sec1.push(0x60);
        push_u32_leb(&mut sec1, params.len() as u32);
        sec1.extend_from_slice(params);
        push_u32_leb(&mut sec1, results.len() as u32);
        sec1.extend_from_slice(results);
    }
    push_section(&mut out, 1, &sec1);

    // Section 3: Function
    let mut sec3 = Vec::new();
    push_u32_leb(&mut sec3, func_type_idxs.len() as u32);
    for &ti in func_type_idxs {
        push_u32_leb(&mut sec3, ti);
    }
    push_section(&mut out, 3, &sec3);

    // Section 5: Memory (min = mem_min_pages, no max)
    let mut sec5 = Vec::new();
    push_u32_leb(&mut sec5, 1);
    sec5.push(0x00);
    push_u32_leb(&mut sec5, mem_min_pages);
    push_section(&mut out, 5, &sec5);

    // Section 6: Global (all mutable i32 initialized to 0)
    if mut_i32_globals > 0 {
        let mut sec6 = Vec::new();
        push_u32_leb(&mut sec6, mut_i32_globals);
        for _ in 0..mut_i32_globals {
            sec6.extend_from_slice(&[0x7f, 0x01, 0x41, 0x00, 0x0b]);
        }
        push_section(&mut out, 6, &sec6);
    }

    // Section 7: Export ("check")
    let mut sec7 = Vec::new();
    push_u32_leb(&mut sec7, 1);
    push_u32_leb(&mut sec7, 5);
    sec7.extend_from_slice(b"check");
    sec7.push(0x00);
    push_u32_leb(&mut sec7, export_check_func_idx);
    push_section(&mut out, 7, &sec7);

    // Section 10: Code
    let mut sec10 = Vec::new();
    push_u32_leb(&mut sec10, bodies.len() as u32);
    for b in bodies {
        push_u32_leb(&mut sec10, b.len() as u32);
        sec10.extend_from_slice(b);
    }
    push_section(&mut out, 10, &sec10);

    parse_det_wasm(&out)?;
    Ok(out)
}

// ============================================================================
// Helper: Emit Check for 10-byte `Abs(TY_U32, ...)` Header
// ============================================================================

/// Checks that `mem[pos..pos+10]` is `Abs(TypeKind::App(TY_U32=6, []))`.
/// If not, returns `2` (Fallback); otherwise advances `global 0` (`pos`) by 10.
fn emit_expect_abs_u32(a: &mut WasmAsm, pos_local: u32) {
    a.global_get(0).local_tee(pos_local);
    a.i32_const(10).i32_add().global_get(1).i32_gt_u();
    a.if_void().i32_const(0).ret().end();

    // mem[p]==4 && mem[p+1]==1 && load(p+2)==6 && load(p+6)==0
    a.local_get(pos_local).i32_load8_u(0).i32_const(4).i32_ne();
    a.local_get(pos_local).i32_load8_u(1).i32_const(1).i32_ne().i32_or();
    a.local_get(pos_local).i32_load(2).i32_const(TY_U32_ID as i32).i32_ne().i32_or();
    a.local_get(pos_local).i32_load(6).i32_const(0).i32_ne().i32_or();
    a.if_void().i32_const(2).ret().end();

    a.local_get(pos_local).i32_const(10).i32_add().global_set(0);
}

// ============================================================================
// `K_1.wasm`: General `WASM_STEP` AST-to-RPN 34-Probe Polynomial Checker
// ============================================================================
//
// Linear memory layout (1 page = 65,536 bytes):
//   0..24576      : VM input (claim_hash[32] || claim_len[4] || cert_len[4] || claim_bytes || cert_bytes)
//   24576..49152  : RPN instruction stream (8 bytes/op: [op_code: u32, imm: u32])
//   49152..65536  : RPN evaluation stack (i32 values)
//
// Globals:
//   g0 = pos (current byte offset in claim_bytes)
//   g1 = end (40 + claim_len)
//   g2 = out_ptr (write cursor in RPN buffer)
//   g3 = depth (recursion guard <= 200)
//
// RPN opcodes:
//   0 = PUSH_X
//   1 = PUSH_CONST(imm)
//   2 = ADD (0x6a)
//   3 = SUB (0x6b)
//   4 = MUL (0x6c)
//   5 = XOR (0x73)
//   6 = AND (0x71)

const RPN_BUF_BASE: i32 = 24_576;
const RPN_BUF_LIMIT: i32 = 49_000;
const EVAL_STACK_BASE: i32 = 49_152;
const MAX_VM_INPUT_LEN: i32 = 24_576;

/// Emits `K_1.wasm`: a real 1-page `DetWasm` checker that parses arbitrary
/// `C_POLY34_AGREES (λx:U32. p) (λx:U32. q)` claims directly from canonical
/// `claim_bytes` into a flat RPN representation and checks all 34 probes `0..34`
/// in one tight Wasm loop.
pub fn emit_k1_poly34_checker_wasm() -> Result<Vec<u8>, ParseError> {
    emit_rpn_checker(false, false)
}

fn emit_rpn_checker(tee_opcode: bool, cache_address: bool) -> Result<Vec<u8>, ParseError> {
    // --- func 0: $compile() -> i32 (1 = ok, 0 = malformed, 2 = fallback) ---
    let func0 = {
        let mut a = WasmAsm::new();
        // locals: 0=p, 1=tag, 2=wasm_op, 3=rpn_op, 4=res, 5=out
        // Guard depth <= 200 and out_ptr <= RPN_BUF_LIMIT
        a.global_get(3).i32_const(200).i32_gt_u();
        a.if_void().i32_const(2).ret().end();
        a.global_get(2).i32_const(RPN_BUF_LIMIT).i32_ge_u();
        a.if_void().i32_const(2).ret().end();

        // Check pos < end
        a.global_get(0).local_tee(0).global_get(1).i32_ge_u();
        a.if_void().i32_const(0).ret().end();

        a.local_get(0).i32_load8_u(0).local_set(1);

        // Case tag == 0: BVar(0, TY_U32) -> 14 bytes
        a.local_get(1).i32_const(0).i32_eq().if_void();
        a.local_get(0).i32_const(14).i32_add().global_get(1).i32_gt_u();
        a.if_void().i32_const(0).ret().end();
        a.local_get(0).i32_load(1).i32_const(0).i32_ne();
        a.local_get(0).i32_load8_u(5).i32_const(1).i32_ne().i32_or();
        a.local_get(0).i32_load(6).i32_const(TY_U32_ID as i32).i32_ne().i32_or();
        a.local_get(0).i32_load(10).i32_const(0).i32_ne().i32_or();
        a.if_void().i32_const(2).ret().end();
        a.local_get(0).i32_const(14).i32_add().global_set(0);
        // emit (0, 0)
        a.global_get(2).local_tee(5).i32_const(0).i32_store(0);
        a.local_get(5).i32_const(0).i32_store(4);
        a.local_get(5).i32_const(8).i32_add().global_set(2);
        a.i32_const(1).ret();
        a.end();

        // Case tag == 7: U32Lit(val) -> 5 bytes
        a.local_get(1).i32_const(7).i32_eq().if_void();
        a.local_get(0).i32_const(5).i32_add().global_get(1).i32_gt_u();
        a.if_void().i32_const(0).ret().end();
        a.global_get(2).local_tee(5).i32_const(1).i32_store(0);
        a.local_get(5).local_get(0).i32_load(1).i32_store(4);
        a.local_get(5).i32_const(8).i32_add().global_set(2);
        a.local_get(0).i32_const(5).i32_add().global_set(0);
        a.i32_const(1).ret();
        a.end();

        // Case tag == 3: App(App(App(Const(WASM_STEP=4, []), U32Lit(op)), lhs), rhs) -> 17B header
        a.local_get(1).i32_const(3).i32_eq().if_void();
        a.local_get(0).i32_const(17).i32_add().global_get(1).i32_gt_u();
        a.if_void().i32_const(2).ret().end();

        a.local_get(0).i32_load8_u(1).i32_const(3).i32_ne();
        a.local_get(0).i32_load8_u(2).i32_const(3).i32_ne().i32_or();
        a.local_get(0).i32_load8_u(3).i32_const(2).i32_ne().i32_or();
        a.local_get(0).i32_load(4).i32_const(WASM_STEP_CONST_ID as i32).i32_ne().i32_or();
        a.local_get(0).i32_load(8).i32_const(0).i32_ne().i32_or();
        a.local_get(0).i32_load8_u(12).i32_const(7).i32_ne().i32_or();
        a.if_void().i32_const(2).ret().end();

        a.local_get(0).i32_load(13).local_set(2);
        a.i32_const(0).local_set(3);
        // Map opcode byte -> RPN op (2..=6)
        a.local_get(2).i32_const(0x6a).i32_eq().if_void().i32_const(2).local_set(3).end();
        a.local_get(2).i32_const(0x6b).i32_eq().if_void().i32_const(3).local_set(3).end();
        a.local_get(2).i32_const(0x6c).i32_eq().if_void().i32_const(4).local_set(3).end();
        a.local_get(2).i32_const(0x73).i32_eq().if_void().i32_const(5).local_set(3).end();
        a.local_get(2).i32_const(0x71).i32_eq().if_void().i32_const(6).local_set(3).end();
        a.local_get(3).i32_const(0).i32_eq().if_void().i32_const(2).ret().end();

        // Advance pos += 17, depth += 1
        a.local_get(0).i32_const(17).i32_add().global_set(0);
        a.global_get(3).i32_const(1).i32_add().global_set(3);

        // Compile LHS
        a.call(0).local_set(4);
        a.local_get(4).i32_const(1).i32_ne();
        a.if_void();
        a.global_get(3).i32_const(1).i32_sub().global_set(3);
        a.local_get(4).ret();
        a.end();

        // Compile RHS
        a.call(0).local_set(4);
        a.local_get(4).i32_const(1).i32_ne();
        a.if_void();
        a.global_get(3).i32_const(1).i32_sub().global_set(3);
        a.local_get(4).ret();
        a.end();

        // Decrement depth
        a.global_get(3).i32_const(1).i32_sub().global_set(3);

        // Emit RPN binary op (rpn_op, 0)
        a.global_get(2).local_tee(5).i32_const(RPN_BUF_LIMIT).i32_ge_u();
        a.if_void().i32_const(2).ret().end();
        a.local_get(5).local_get(3).i32_store(0);
        a.local_get(5).i32_const(0).i32_store(4);
        a.local_get(5).i32_const(8).i32_add().global_set(2);
        a.i32_const(1).ret();
        a.end();

        // Any other AST tag -> Fallback (2)
        a.i32_const(2);
        encode_func_body(6, &a.buf)
    };

    // --- func 1: $eval(start: i32, end: i32, x: i32) -> i32 ---
    let func1 = {
        let mut a = WasmAsm::new();
        // params: 0=ip (start), 1=end, 2=x
        // extra locals: 3=sp, 4=op, 5=lhs, 6=rhs
        a.i32_const(EVAL_STACK_BASE).local_set(3);
        a.block_void().loop_void();
        a.local_get(0).local_get(1).i32_ge_u().br_if(1);
        a.local_get(0).i32_load(0);
        if tee_opcode {
            a.local_tee(4);
        } else {
            a.local_set(4).local_get(4);
        }
        // op == 0: PUSH_X
        a.i32_const(0).i32_eq().if_void();
        a.local_get(3).local_get(2).i32_store(0);
        a.local_get(3).i32_const(4).i32_add().local_set(3);
        a.else_();
        // op == 1: PUSH_CONST
        a.local_get(4).i32_const(1).i32_eq().if_void();
        a.local_get(3).local_get(0).i32_load(4).i32_store(0);
        a.local_get(3).i32_const(4).i32_add().local_set(3);
        a.else_();
        // Binary op: pop rhs, lhs; sp -= 4; write result at sp - 4
        a.local_get(3).i32_const(4).i32_sub().local_tee(3).i32_load(0).local_set(6);
        a.local_get(3).i32_const(4).i32_sub();
        if !cache_address { a.i32_load(0); }
        a.local_set(5);
        // Keep the write address live across dispatch instead of recomputing
        // it after the branch. No writes intervene before the deferred load.
        let operands = |a: &mut WasmAsm| {
            if cache_address {
                a.local_get(5).local_get(5).i32_load(0);
            } else {
                a.local_get(3).i32_const(4).i32_sub().local_get(5);
            }
            a.local_get(6);
        };
        // op == 2: ADD
        a.local_get(4).i32_const(2).i32_eq().if_void();
        operands(&mut a);
        a.i32_add().i32_store(0);
        a.else_();
        // op == 4: MUL (hot path checked right after ADD!)
        a.local_get(4).i32_const(4).i32_eq().if_void();
        operands(&mut a);
        a.i32_mul().i32_store(0);
        a.else_();
        // op == 3: SUB
        a.local_get(4).i32_const(3).i32_eq().if_void();
        operands(&mut a);
        a.i32_sub().i32_store(0);
        a.else_();
        // op == 5: XOR
        a.local_get(4).i32_const(5).i32_eq().if_void();
        operands(&mut a);
        a.i32_xor().i32_store(0);
        a.else_();
        // op == 6: AND
        operands(&mut a);
        a.i32_and().i32_store(0);
        a.end().end().end().end();
        a.end().end();

        a.local_get(0).i32_const(8).i32_add().local_set(0);
        a.br(0);
        a.end().end();
        a.i32_const(EVAL_STACK_BASE).i32_load(0);
        encode_func_body(4, &a.buf)
    };

    // --- func 2: export "check"(total_len: i32) -> i32 ---
    let func2 = {
        let mut a = WasmAsm::new();
        // param 0 = total_len
        // extra locals:
        // 1=claim_len, 2=cert_len, 3=cert_ptr, 4=p_start, 5=p_end,
        // 6=q_start, 7=q_end, 8=res/tmp, 9=x, 10=vp, 11=vq
        a.local_get(0).i32_const(40).i32_lt_u();
        a.local_get(0).i32_const(MAX_VM_INPUT_LEN).i32_gt_u().i32_or();
        a.if_void().i32_const(0).ret().end();

        a.i32_const(32).i32_load(0).local_set(1);
        a.i32_const(36).i32_load(0).local_set(2);
        a.local_get(1).i32_const(MAX_VM_INPUT_LEN).i32_gt_u();
        a.local_get(2).i32_const(MAX_VM_INPUT_LEN).i32_gt_u().i32_or();
        a.if_void().i32_const(0).ret().end();

        a.i32_const(40).local_get(1).i32_add().local_tee(3);
        a.local_get(2).i32_add().local_get(0).i32_ne();
        a.if_void().i32_const(0).ret().end();

        // Check outer claim head: App(App(Const(C_POLY34_AGREES, []), p), q) -> 11 bytes at offset 40
        a.local_get(1).i32_const(11).i32_lt_u();
        a.if_void().i32_const(2).ret().end();
        a.i32_const(40).i32_load8_u(0).i32_const(3).i32_ne();
        a.i32_const(40).i32_load8_u(1).i32_const(3).i32_ne().i32_or();
        a.i32_const(40).i32_load8_u(2).i32_const(2).i32_ne().i32_or();
        a.i32_const(40).i32_load(3).i32_const(POLY34_AGREES_CONST_ID as i32).i32_ne().i32_or();
        a.i32_const(40).i32_load(7).i32_const(0).i32_ne().i32_or();
        a.if_void().i32_const(2).ret().end();

        // Set globals: pos = 51, end = cert_ptr (40 + claim_len), out_ptr = RPN_BUF_BASE, depth = 0
        a.i32_const(51).global_set(0);
        a.local_get(3).global_set(1);
        a.i32_const(RPN_BUF_BASE).global_set(2);
        a.i32_const(0).global_set(3);

        // Compile p
        emit_expect_abs_u32(&mut a, 8);
        a.global_get(2).local_set(4);
        a.call(0).local_set(8);
        a.local_get(8).i32_const(1).i32_ne();
        a.if_void().local_get(8).ret().end();
        a.global_get(2).local_set(5);

        // Compile q
        emit_expect_abs_u32(&mut a, 8);
        a.global_get(2).local_set(6);
        a.call(0).local_set(8);
        a.local_get(8).i32_const(1).i32_ne();
        a.if_void().local_get(8).ret().end();
        a.global_get(2).local_set(7);

        // Exact consumption of claim_bytes
        a.global_get(0).global_get(1).i32_ne();
        a.if_void().i32_const(0).ret().end();

        // Validate cert_bytes magic `P34\x01` and exact length 140
        a.local_get(2).i32_const(4).i32_lt_u();
        a.if_void().i32_const(0).ret().end();
        a.local_get(3).i32_load(0).i32_const(POLY34_CERT_MAGIC_U32 as i32).i32_ne();
        a.if_void().i32_const(2).ret().end();
        a.local_get(2).i32_const(POLY34_CERT_BYTES_LEN as i32).i32_ne();
        a.if_void().i32_const(0).ret().end();

        // Tight 34-probe verification loop: x = 0..34
        a.i32_const(0).local_set(9);
        a.block_void().loop_void();
        a.local_get(9).i32_const(34).i32_ge_u().br_if(1);

        a.local_get(4).local_get(5).local_get(9).call(1).local_set(10);
        a.local_get(6).local_get(7).local_get(9).call(1).local_set(11);
        a.local_get(10).local_get(11).i32_ne();
        a.local_get(10)
            .local_get(3)
            .i32_const(4)
            .i32_add()
            .local_get(9)
            .i32_const(2)
            .i32_shl()
            .i32_add()
            .i32_load(0)
            .i32_ne()
            .i32_or();
        a.if_void().i32_const(0).ret().end();

        a.local_get(9).i32_const(1).i32_add().local_set(9);
        a.br(0);
        a.end().end();

        a.i32_const(1);
        encode_func_body(11, &a.buf)
    };

    assemble_module(
        &[
            (&[], &[0x7f]),                 // type 0: () -> i32
            (&[0x7f, 0x7f, 0x7f], &[0x7f]), // type 1: (i32, i32, i32) -> i32
            (&[0x7f], &[0x7f]),             // type 2: (i32) -> i32
        ],
        &[0, 1, 2],
        1, // 1 page (64 KiB)
        4, // 4 mutable i32 globals
        2, // export "check" = func 2
        &[func0, func1, func2],
    )
}

// ============================================================================
// `K_2.wasm`: Specialized Fast-Horner 34-Probe Polynomial Checker (Gen 2)
// ============================================================================
//
// Directly extracts Horner coefficient arrays `c_0 + x*(c_1 + x*(... + x*c_d))`
// (and sums of two Horner chains `Horner(a) + Horner(b)`, folding `a_i + b_i`
// once at parse time!) into flat `u32[64]` arrays in linear memory, then checks
// all 34 probes `0..34` via an ultra-tight Horner multiply-add loop (~3x-4x
// lower fuel than `K_1.wasm`!). Returns `2` (Fallback) on any non-Horner AST.
//
// Linear memory layout (1 page = 65,536 bytes):
//   0..24576      : VM input
//   24576..25088  : P coefficients (up to 64 u32s)
//   25088..25600  : Q coefficients (up to 64 u32s)
//   25600..26112  : temp B coefficients for Horner(a) + Horner(b)
//
// Globals:
//   g0 = pos
//   g1 = end

const P_COEFF_BASE: i32 = 24_576;
const Q_COEFF_BASE: i32 = 25_088;
const TMP_COEFF_BASE: i32 = 25_600;
const MAX_HORNER_COEFFS: i32 = 64;

/// Parametric candidate schedules explored by the Archive `K_2.wasm` synthesizer.
///
/// All variants can be lifted block-by-block. Only the general RPN schedules
/// currently have an inductive, end-to-end CheckerSound proof constructor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum K2Schedule {
    /// Baseline indexed Horner helper `base + (i << 2)` called for both `P(x)` and `Q(x)`.
    HornerIndexed,
    /// Pointer-walking Horner helper (`ptr -= 4`) eliminating per-iteration shift+add.
    HornerPtrWalk,
    /// Inlined pointer-walking Horner loops inside `check` (zero per-probe `call`).
    HornerInlinedPtrWalk,
    /// Pointer-walking Horner helper + O(deg) canonical-coefficient equality pass
    /// that skips `Q(x)` evaluation in the 34-probe loop whenever `P` and `Q` fold
    /// to identical coefficient arrays.
    HornerCoeffShortCircuit,
    /// Combined canonical-coefficient short-circuit + inlined 2x-unrolled
    /// pointer-walking Horner loop (zero `call`, half loop-branch overhead, skips `Q(x)`).
    HornerCoeffShortCircuitUnroll2,
    RpnTee,
    RpnCacheAddress,
    RpnTeeCacheAddress,
}

impl K2Schedule {
    pub const ALL: [Self; 8] = [
        Self::HornerIndexed,
        Self::HornerPtrWalk,
        Self::HornerInlinedPtrWalk,
        Self::HornerCoeffShortCircuit,
        Self::HornerCoeffShortCircuitUnroll2,
        Self::RpnTee,
        Self::RpnCacheAddress,
        Self::RpnTeeCacheAddress,
    ];

    pub const fn has_rpn_proof(self) -> bool {
        matches!(self, Self::RpnTee | Self::RpnCacheAddress | Self::RpnTeeCacheAddress)
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::RpnTee => "rpn-tee",
            Self::RpnCacheAddress => "rpn-cache-address",
            Self::RpnTeeCacheAddress => "rpn-tee-cache-address",
            Self::HornerIndexed => "horner-indexed",
            Self::HornerPtrWalk => "horner-ptr-walk",
            Self::HornerInlinedPtrWalk => "horner-inlined-ptr-walk",
            Self::HornerCoeffShortCircuit => "horner-coeff-short-circuit",
            Self::HornerCoeffShortCircuitUnroll2 => "horner-coeff-short-circuit-unroll2",
        }
    }
}

/// Shared `$parse_horner(dst: i32) -> i32` body for all `K_2` schedules.
fn build_k2_parse_horner_body() -> Vec<u8> {
    let mut a = WasmAsm::new();
    // param 0 = dst
    // extra locals: 1=count, 2=p, 3=tag
    a.i32_const(0).local_set(1);
    a.block_void().loop_void();
    a.local_get(1).i32_const(MAX_HORNER_COEFFS).i32_ge_u();
    a.if_void().i32_const(-2).ret().end();
    a.global_get(0).local_tee(2).global_get(1).i32_ge_u();
    a.if_void().i32_const(-1).ret().end();

    a.local_get(2).i32_load8_u(0).local_set(3);

    // Terminal constant: U32Lit(c) -> 5 bytes
    a.local_get(3).i32_const(7).i32_eq().if_void();
    a.local_get(2).i32_const(5).i32_add().global_get(1).i32_gt_u();
    a.if_void().i32_const(-1).ret().end();
    a.local_get(0)
        .local_get(1)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_get(2)
        .i32_load(1)
        .i32_store(0);
    a.local_get(2).i32_const(5).i32_add().global_set(0);
    a.local_get(1).i32_const(1).i32_add().ret();
    a.end();

    // Horner step: WASM_STEP(ADD=0x6a, U32Lit(c_k), WASM_STEP(MUL=0x6c, BVar(0, U32), rest))
    // Exact prefix size = 17 (ADD) + 5 (U32Lit) + 17 (MUL) + 14 (BVar(0, U32)) = 53 bytes!
    a.local_get(3).i32_const(3).i32_ne().if_void().i32_const(-2).ret().end();
    a.local_get(2).i32_const(53).i32_add().global_get(1).i32_gt_u();
    a.if_void().i32_const(-2).ret().end();

    // Verify ADD header at p+0..p+17
    a.local_get(2).i32_load8_u(1).i32_const(3).i32_ne();
    a.local_get(2).i32_load8_u(2).i32_const(3).i32_ne().i32_or();
    a.local_get(2).i32_load8_u(3).i32_const(2).i32_ne().i32_or();
    a.local_get(2).i32_load(4).i32_const(WASM_STEP_CONST_ID as i32).i32_ne().i32_or();
    a.local_get(2).i32_load(8).i32_const(0).i32_ne().i32_or();
    a.local_get(2).i32_load8_u(12).i32_const(7).i32_ne().i32_or();
    a.local_get(2).i32_load(13).i32_const(0x6a).i32_ne().i32_or();
    // Verify U32Lit(c_k) at p+17..p+22
    a.local_get(2).i32_load8_u(17).i32_const(7).i32_ne().i32_or();
    // Verify MUL header at p+22..p+39
    a.local_get(2).i32_load8_u(22).i32_const(3).i32_ne().i32_or();
    a.local_get(2).i32_load8_u(23).i32_const(3).i32_ne().i32_or();
    a.local_get(2).i32_load8_u(24).i32_const(3).i32_ne().i32_or();
    a.local_get(2).i32_load8_u(25).i32_const(2).i32_ne().i32_or();
    a.local_get(2).i32_load(26).i32_const(WASM_STEP_CONST_ID as i32).i32_ne().i32_or();
    a.local_get(2).i32_load(30).i32_const(0).i32_ne().i32_or();
    a.local_get(2).i32_load8_u(34).i32_const(7).i32_ne().i32_or();
    a.local_get(2).i32_load(35).i32_const(0x6c).i32_ne().i32_or();
    // Verify BVar(0, U32) at p+39..p+53
    a.local_get(2).i32_load8_u(39).i32_const(0).i32_ne().i32_or();
    a.local_get(2).i32_load(40).i32_const(0).i32_ne().i32_or();
    a.local_get(2).i32_load8_u(44).i32_const(1).i32_ne().i32_or();
    a.local_get(2).i32_load(45).i32_const(TY_U32_ID as i32).i32_ne().i32_or();
    a.local_get(2).i32_load(49).i32_const(0).i32_ne().i32_or();
    a.if_void().i32_const(-2).ret().end();

    // Store coeff c_k at dst[count]
    a.local_get(0)
        .local_get(1)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_get(2)
        .i32_load(18)
        .i32_store(0);
    a.local_get(2).i32_const(53).i32_add().global_set(0);
    a.local_get(1).i32_const(1).i32_add().local_set(1);
    a.br(0);
    a.end().end();
    a.i32_const(-2);
    encode_func_body(3, &a.buf)
}

/// Shared `$parse_poly(dst: i32) -> i32` body for all `K_2` schedules.
fn build_k2_parse_poly_body() -> Vec<u8> {
    let mut a = WasmAsm::new();
    // param 0 = dst
    // extra locals: 1=p, 2=na, 3=nb, 4=i, 5=nmax, 6=va, 7=vb
    a.global_get(0).local_set(1);
    // Detect sum of two Horners: ADD header (17 bytes) followed by tag 3 (NOT tag 7 U32Lit!)
    a.local_get(1).i32_const(18).i32_add().global_get(1).i32_gt_u().i32_const(0).i32_eq().if_void();
    a.local_get(1).i32_load8_u(0).i32_const(3).i32_eq();
    a.local_get(1).i32_load8_u(1).i32_const(3).i32_eq().i32_and();
    a.local_get(1).i32_load8_u(2).i32_const(3).i32_eq().i32_and();
    a.local_get(1).i32_load8_u(3).i32_const(2).i32_eq().i32_and();
    a.local_get(1).i32_load(4).i32_const(WASM_STEP_CONST_ID as i32).i32_eq().i32_and();
    a.local_get(1).i32_load(8).i32_const(0).i32_eq().i32_and();
    a.local_get(1).i32_load8_u(12).i32_const(7).i32_eq().i32_and();
    a.local_get(1).i32_load(13).i32_const(0x6a).i32_eq().i32_and();
    a.local_get(1).i32_load8_u(17).i32_const(3).i32_eq().i32_and();
    a.if_void();
    // Advance past outer ADD header (17 bytes)
    a.local_get(1).i32_const(17).i32_add().global_set(0);
    // Parse left Horner into dst
    a.local_get(0).call(0).local_set(2);
    a.local_get(2).i32_const(0).i32_lt_s();
    a.if_void().local_get(2).ret().end();
    // Parse right Horner into TMP_COEFF_BASE
    a.i32_const(TMP_COEFF_BASE).call(0).local_set(3);
    a.local_get(3).i32_const(0).i32_lt_s();
    a.if_void().local_get(3).ret().end();
    // nmax = max(na, nb)
    a.local_get(2).local_set(5);
    a.local_get(3).local_get(5).i32_gt_u().if_void().local_get(3).local_set(5).end();
    // Fold dst[i] = (i < na ? dst[i] : 0) + (i < nb ? tmp[i] : 0)
    a.i32_const(0).local_set(4);
    a.block_void().loop_void();
    a.local_get(4).local_get(5).i32_ge_u().br_if(1);
    a.i32_const(0).local_set(6);
    a.local_get(4).local_get(2).i32_lt_u().if_void();
    a.local_get(0).local_get(4).i32_const(2).i32_shl().i32_add().i32_load(0).local_set(6);
    a.end();
    a.i32_const(0).local_set(7);
    a.local_get(4).local_get(3).i32_lt_u().if_void();
    a.i32_const(TMP_COEFF_BASE).local_get(4).i32_const(2).i32_shl().i32_add().i32_load(0).local_set(7);
    a.end();
    a.local_get(0)
        .local_get(4)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_get(6)
        .local_get(7)
        .i32_add()
        .i32_store(0);
    a.local_get(4).i32_const(1).i32_add().local_set(4);
    a.br(0);
    a.end().end();
    a.local_get(5).ret();
    a.end();
    a.end();

    // Plain single Horner chain
    a.local_get(0).call(0);
    encode_func_body(7, &a.buf)
}

/// Emits an inline pointer-walking Horner evaluator for `mem32[base..base+4*count]` at `x`.
fn emit_inline_horner_ptr(
    a: &mut WasmAsm,
    base: i32,
    count_local: u32,
    x_local: u32,
    ptr_local: u32,
    acc_local: u32,
) {
    a.i32_const(base)
        .local_get(count_local)
        .i32_const(1)
        .i32_sub()
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_tee(ptr_local)
        .i32_load(0)
        .local_set(acc_local);
    a.block_void().loop_void();
    a.local_get(ptr_local).i32_const(base).i32_eq().br_if(1);
    a.local_get(ptr_local).i32_const(4).i32_sub().local_tee(ptr_local);
    a.i32_load(0)
        .local_get(acc_local)
        .local_get(x_local)
        .i32_mul()
        .i32_add()
        .local_set(acc_local);
    a.br(0);
    a.end().end();
}

/// Emits an inline 2x-unrolled pointer-walking Horner evaluator for `mem32[base..base+4*count]` at `x`.
fn emit_inline_horner_ptr_unroll2(
    a: &mut WasmAsm,
    base: i32,
    count_local: u32,
    x_local: u32,
    ptr_local: u32,
    acc_local: u32,
) {
    a.i32_const(base)
        .local_get(count_local)
        .i32_const(1)
        .i32_sub()
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_tee(ptr_local)
        .i32_load(0)
        .local_set(acc_local);
    a.block_void().loop_void();
    a.local_get(ptr_local).i32_const(base + 8).i32_lt_u().br_if(1);
    a.local_get(ptr_local).i32_const(8).i32_sub().local_tee(ptr_local);
    a.i32_load(4)
        .local_get(acc_local)
        .local_get(x_local)
        .i32_mul()
        .i32_add()
        .local_get(x_local)
        .i32_mul()
        .local_get(ptr_local)
        .i32_load(0)
        .i32_add()
        .local_set(acc_local);
    a.br(0);
    a.end().end();
    // Optional 1-step tail if count was even
    a.local_get(ptr_local).i32_const(base).i32_ne().if_void();
    a.local_get(acc_local)
        .local_get(x_local)
        .i32_mul()
        .i32_const(base)
        .i32_load(0)
        .i32_add()
        .local_set(acc_local);
    a.end();
}

/// Emits the shared `check` prologue (input bounds, outer `C_POLY34_AGREES` header,
/// `$parse_poly(P)` -> local 4, `$parse_poly(Q)` -> local 5, exact consumption,
/// and `P34\x01` 140-byte cert validation).
fn emit_k2_check_prologue(a: &mut WasmAsm) {
    // param 0 = total_len
    // locals: 1=claim_len, 2=cert_len, 3=cert_ptr, 4=np, 5=nq, 6=tmp
    a.local_get(0).i32_const(40).i32_lt_u();
    a.local_get(0).i32_const(MAX_VM_INPUT_LEN).i32_gt_u().i32_or();
    a.if_void().i32_const(0).ret().end();

    a.i32_const(32).i32_load(0).local_set(1);
    a.i32_const(36).i32_load(0).local_set(2);
    a.local_get(1).i32_const(MAX_VM_INPUT_LEN).i32_gt_u();
    a.local_get(2).i32_const(MAX_VM_INPUT_LEN).i32_gt_u().i32_or();
    a.if_void().i32_const(0).ret().end();

    a.i32_const(40).local_get(1).i32_add().local_tee(3);
    a.local_get(2).i32_add().local_get(0).i32_ne();
    a.if_void().i32_const(0).ret().end();

    // Outer head check: C_POLY34_AGREES
    a.local_get(1).i32_const(11).i32_lt_u();
    a.if_void().i32_const(2).ret().end();
    a.i32_const(40).i32_load8_u(0).i32_const(3).i32_ne();
    a.i32_const(40).i32_load8_u(1).i32_const(3).i32_ne().i32_or();
    a.i32_const(40).i32_load8_u(2).i32_const(2).i32_ne().i32_or();
    a.i32_const(40).i32_load(3).i32_const(POLY34_AGREES_CONST_ID as i32).i32_ne().i32_or();
    a.i32_const(40).i32_load(7).i32_const(0).i32_ne().i32_or();
    a.if_void().i32_const(2).ret().end();

    a.i32_const(51).global_set(0);
    a.local_get(3).global_set(1);

    // Parse P
    emit_expect_abs_u32(a, 6);
    a.i32_const(P_COEFF_BASE).call(1).local_set(4);
    a.local_get(4).i32_const(0).i32_lt_s();
    a.if_void();
    a.local_get(4).i32_const(-2).i32_eq().if_void().i32_const(2).ret().end();
    a.i32_const(0).ret();
    a.end();

    // Parse Q
    emit_expect_abs_u32(a, 6);
    a.i32_const(Q_COEFF_BASE).call(1).local_set(5);
    a.local_get(5).i32_const(0).i32_lt_s();
    a.if_void();
    a.local_get(5).i32_const(-2).i32_eq().if_void().i32_const(2).ret().end();
    a.i32_const(0).ret();
    a.end();

    // Exact consumption of claim_bytes
    a.global_get(0).global_get(1).i32_ne();
    a.if_void().i32_const(0).ret().end();

    // Validate cert_bytes magic + length 140
    a.local_get(2).i32_const(4).i32_lt_u();
    a.if_void().i32_const(0).ret().end();
    a.local_get(3).i32_load(0).i32_const(POLY34_CERT_MAGIC_U32 as i32).i32_ne();
    a.if_void().i32_const(2).ret().end();
    a.local_get(2).i32_const(POLY34_CERT_BYTES_LEN as i32).i32_ne();
    a.if_void().i32_const(0).ret().end();
}

/// Emits the O(deg) canonical-coefficient equality check storing `1` into `same_local`
/// iff `np == nq && ∀i < np. P[i] == Q[i]`, else `0`.
fn emit_k2_same_coeffs_check(a: &mut WasmAsm, idx_local: u32, same_local: u32) {
    a.i32_const(0).local_set(same_local);
    a.local_get(4).local_get(5).i32_eq().if_void();
    a.i32_const(1).local_set(same_local);
    a.i32_const(0).local_set(idx_local);
    a.block_void().loop_void();
    a.local_get(idx_local).local_get(4).i32_ge_u().br_if(1);
    a.i32_const(P_COEFF_BASE)
        .local_get(idx_local)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .i32_load(0);
    a.i32_const(Q_COEFF_BASE)
        .local_get(idx_local)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .i32_load(0)
        .i32_ne()
        .if_void();
    a.i32_const(0).local_set(same_local);
    a.br(2);
    a.end();
    a.local_get(idx_local).i32_const(1).i32_add().local_set(idx_local);
    a.br(0);
    a.end().end();
    a.end();
}

/// Parametric DetWasm emitter for `K2Schedule` checker variants.
pub fn emit_k2_schedule_checker_wasm(schedule: K2Schedule) -> Result<Vec<u8>, ParseError> {
    let func0 = build_k2_parse_horner_body();
    let func1 = build_k2_parse_poly_body();

    match schedule {
        K2Schedule::RpnTee => emit_rpn_checker(true, false),
        K2Schedule::RpnCacheAddress => emit_rpn_checker(false, true),
        K2Schedule::RpnTeeCacheAddress => emit_rpn_checker(true, true),
        K2Schedule::HornerIndexed => {
            // func 2: $eval_horner(base, count, x) -> i32 (indexed base + (i << 2))
            let func2 = {
                let mut a = WasmAsm::new();
                a.local_get(1).i32_const(1).i32_sub().local_set(3);
                a.local_get(0)
                    .local_get(3)
                    .i32_const(2)
                    .i32_shl()
                    .i32_add()
                    .i32_load(0)
                    .local_set(4);
                a.block_void().loop_void();
                a.local_get(3).i32_const(0).i32_eq().br_if(1);
                a.local_get(3).i32_const(1).i32_sub().local_set(3);
                a.local_get(4)
                    .local_get(2)
                    .i32_mul()
                    .local_get(0)
                    .local_get(3)
                    .i32_const(2)
                    .i32_shl()
                    .i32_add()
                    .i32_load(0)
                    .i32_add()
                    .local_set(4);
                a.br(0);
                a.end().end();
                a.local_get(4);
                encode_func_body(2, &a.buf)
            };
            let func3 = {
                let mut a = WasmAsm::new();
                emit_k2_check_prologue(&mut a);
                a.i32_const(0).local_set(7);
                a.block_void().loop_void();
                a.local_get(7).i32_const(34).i32_ge_u().br_if(1);
                a.i32_const(P_COEFF_BASE).local_get(4).local_get(7).call(2).local_set(8);
                a.i32_const(Q_COEFF_BASE).local_get(5).local_get(7).call(2).local_set(9);
                a.local_get(8).local_get(9).i32_ne();
                a.local_get(8)
                    .local_get(3)
                    .i32_const(4)
                    .i32_add()
                    .local_get(7)
                    .i32_const(2)
                    .i32_shl()
                    .i32_add()
                    .i32_load(0)
                    .i32_ne()
                    .i32_or();
                a.if_void().i32_const(0).ret().end();
                a.local_get(7).i32_const(1).i32_add().local_set(7);
                a.br(0);
                a.end().end();
                a.i32_const(1);
                encode_func_body(9, &a.buf)
            };
            assemble_module(
                &[(&[0x7f], &[0x7f]), (&[0x7f, 0x7f, 0x7f], &[0x7f])],
                &[0, 0, 1, 0],
                1,
                2,
                3,
                &[func0, func1, func2, func3],
            )
        }
        K2Schedule::HornerPtrWalk | K2Schedule::HornerCoeffShortCircuit => {
            // func 2: $eval_horner_ptr(base, count, x) -> i32 (pointer walk ptr -= 4)
            let func2 = {
                let mut a = WasmAsm::new();
                // params: 0=base, 1=count, 2=x; locals: 3=ptr, 4=acc
                a.local_get(0)
                    .local_get(1)
                    .i32_const(1)
                    .i32_sub()
                    .i32_const(2)
                    .i32_shl()
                    .i32_add()
                    .local_tee(3)
                    .i32_load(0)
                    .local_set(4);
                a.block_void().loop_void();
                a.local_get(3).local_get(0).i32_eq().br_if(1);
                a.local_get(3).i32_const(4).i32_sub().local_tee(3);
                a.i32_load(0)
                    .local_get(4)
                    .local_get(2)
                    .i32_mul()
                    .i32_add()
                    .local_set(4);
                a.br(0);
                a.end().end();
                a.local_get(4);
                encode_func_body(2, &a.buf)
            };
            let func3 = {
                let mut a = WasmAsm::new();
                emit_k2_check_prologue(&mut a);
                if matches!(schedule, K2Schedule::HornerCoeffShortCircuit) {
                    // local 10 = same_coeffs (reuse local 6 as loop idx)
                    emit_k2_same_coeffs_check(&mut a, 6, 10);
                    a.i32_const(0).local_set(7);
                    a.block_void().loop_void();
                    a.local_get(7).i32_const(34).i32_ge_u().br_if(1);
                    a.i32_const(P_COEFF_BASE).local_get(4).local_get(7).call(2).local_set(8);
                    a.local_get(10).i32_const(1).i32_eq().if_void();
                    a.local_get(8)
                        .local_get(3)
                        .i32_const(4)
                        .i32_add()
                        .local_get(7)
                        .i32_const(2)
                        .i32_shl()
                        .i32_add()
                        .i32_load(0)
                        .i32_ne();
                    a.if_void().i32_const(0).ret().end();
                    a.else_();
                    a.i32_const(Q_COEFF_BASE).local_get(5).local_get(7).call(2).local_set(9);
                    a.local_get(8).local_get(9).i32_ne();
                    a.local_get(8)
                        .local_get(3)
                        .i32_const(4)
                        .i32_add()
                        .local_get(7)
                        .i32_const(2)
                        .i32_shl()
                        .i32_add()
                        .i32_load(0)
                        .i32_ne()
                        .i32_or();
                    a.if_void().i32_const(0).ret().end();
                    a.end();
                    a.local_get(7).i32_const(1).i32_add().local_set(7);
                    a.br(0);
                    a.end().end();
                    a.i32_const(1);
                    encode_func_body(10, &a.buf)
                } else {
                    a.i32_const(0).local_set(7);
                    a.block_void().loop_void();
                    a.local_get(7).i32_const(34).i32_ge_u().br_if(1);
                    a.i32_const(P_COEFF_BASE).local_get(4).local_get(7).call(2).local_set(8);
                    a.i32_const(Q_COEFF_BASE).local_get(5).local_get(7).call(2).local_set(9);
                    a.local_get(8).local_get(9).i32_ne();
                    a.local_get(8)
                        .local_get(3)
                        .i32_const(4)
                        .i32_add()
                        .local_get(7)
                        .i32_const(2)
                        .i32_shl()
                        .i32_add()
                        .i32_load(0)
                        .i32_ne()
                        .i32_or();
                    a.if_void().i32_const(0).ret().end();
                    a.local_get(7).i32_const(1).i32_add().local_set(7);
                    a.br(0);
                    a.end().end();
                    a.i32_const(1);
                    encode_func_body(9, &a.buf)
                }
            };
            assemble_module(
                &[(&[0x7f], &[0x7f]), (&[0x7f, 0x7f, 0x7f], &[0x7f])],
                &[0, 0, 1, 0],
                1,
                2,
                3,
                &[func0, func1, func2, func3],
            )
        }
        K2Schedule::HornerInlinedPtrWalk => {
            // 3 funcs: $parse_horner, $parse_poly, export "check" (inlined ptr-walk loops)
            let func2 = {
                let mut a = WasmAsm::new();
                emit_k2_check_prologue(&mut a);
                // locals: 7=x, 8=vp, 9=vq, 10=ptr, 11=cert_p
                a.local_get(3).i32_const(4).i32_add().local_set(11);
                a.i32_const(0).local_set(7);
                a.block_void().loop_void();
                a.local_get(7).i32_const(34).i32_ge_u().br_if(1);
                emit_inline_horner_ptr(&mut a, P_COEFF_BASE, 4, 7, 10, 8);
                emit_inline_horner_ptr(&mut a, Q_COEFF_BASE, 5, 7, 10, 9);
                a.local_get(8).local_get(9).i32_ne();
                a.local_get(8).local_get(11).i32_load(0).i32_ne().i32_or();
                a.if_void().i32_const(0).ret().end();
                a.local_get(11).i32_const(4).i32_add().local_set(11);
                a.local_get(7).i32_const(1).i32_add().local_set(7);
                a.br(0);
                a.end().end();
                a.i32_const(1);
                encode_func_body(11, &a.buf)
            };
            assemble_module(&[(&[0x7f], &[0x7f])], &[0, 0, 0], 1, 2, 2, &[func0, func1, func2])
        }
        K2Schedule::HornerCoeffShortCircuitUnroll2 => {
            // 3 funcs: $parse_horner, $parse_poly, export "check" (coeff short-circuit + 2x unrolled inlined Horner)
            let func2 = {
                let mut a = WasmAsm::new();
                emit_k2_check_prologue(&mut a);
                // locals: 7=x, 8=vp, 9=vq, 10=ptr, 11=cert_p, 12=same_coeffs
                emit_k2_same_coeffs_check(&mut a, 6, 12);
                a.local_get(3).i32_const(4).i32_add().local_set(11);
                a.i32_const(0).local_set(7);
                a.block_void().loop_void();
                a.local_get(7).i32_const(34).i32_ge_u().br_if(1);
                emit_inline_horner_ptr_unroll2(&mut a, P_COEFF_BASE, 4, 7, 10, 8);
                a.local_get(12).i32_const(1).i32_eq().if_void();
                a.local_get(8).local_get(11).i32_load(0).i32_ne();
                a.if_void().i32_const(0).ret().end();
                a.else_();
                emit_inline_horner_ptr_unroll2(&mut a, Q_COEFF_BASE, 5, 7, 10, 9);
                a.local_get(8).local_get(9).i32_ne();
                a.local_get(8).local_get(11).i32_load(0).i32_ne().i32_or();
                a.if_void().i32_const(0).ret().end();
                a.end();
                a.local_get(11).i32_const(4).i32_add().local_set(11);
                a.local_get(7).i32_const(1).i32_add().local_set(7);
                a.br(0);
                a.end().end();
                a.i32_const(1);
                encode_func_body(12, &a.buf)
            };
            assemble_module(&[(&[0x7f], &[0x7f])], &[0, 0, 0], 1, 2, 2, &[func0, func1, func2])
        }
    }
}

/// Emits the default winning `K_2.wasm` fast-Horner polynomial checker registered as
/// Generation 2 (`parent_checker_id = 1`, `checker_id = 2`) over `K_1.wasm`.
pub fn emit_k2_fast_horner_checker_wasm() -> Result<Vec<u8>, ParseError> {
    emit_k2_schedule_checker_wasm(K2Schedule::HornerCoeffShortCircuitUnroll2)
}
