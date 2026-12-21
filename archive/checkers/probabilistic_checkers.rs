//! Verified DetWasm emitters for PR-35 randomized checkers (Schwartz-Zippel and Freivalds)
//! and apples-to-apples deterministic baselines.
//!
//! Included into `archive-provers` via `#[path = "../../checkers/probabilistic_checkers.rs"]`.
//! Every emitted checker is strictly an **untrusted executable checker**: returning
//! `VmOutcome::Ok(Some(Val::I32(1)))` NEVER grants logical authority on its own without:
//! 1. A `Core`-admitted HOL-W soundness theorem (`schwartz_zippel_amplified_sound` /
//!    `freivalds_amplified_sound`),
//! 2. Machine-checked fragment membership proofs (`IS_MPOLY_DEG_LE` / `IS_MAT_MOD`), and
//! 3. A machine-checked exact rational error bound proof (`eps <= 2^-target`).

use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, ParseError, Val, VmOutcome};

/// Scratch base inside the 1-page (64 KiB) Schwartz-Zippel DetWasm memory:
/// - `[0 .. 60416)`: input buffer (header + RPN bytecode + challenge vectors)
/// - `[60416 .. 61440)`: odometer variable vector for deterministic grid baseline (up to 256 vars)
/// - `[61440 .. 65536)`: `i64` RPN evaluation stack (up to 512 slots)
const SZ_SCRATCH_VEC_BASE: i32 = 60_416;
const SZ_SCRATCH_STACK_BASE: i32 = 61_440;
const SZ_MEM_PAGES: u32 = 1;

/// Scratch base inside the 8-page (512 KiB) Freivalds DetWasm memory:
/// - `[0 .. 458752)`: input buffer (header + A, B, C u16 matrices + u16 challenges)
/// - `[458752 .. 524288)`: `B * r mod p` intermediate `u32` vector (up to 16384 entries)
const FV_SCRATCH_BASE: i32 = 458_752;
const FV_MEM_PAGES: u32 = 8;

/// Reverse-Polish Notation (RPN) opcode for multivariate polynomial evaluation over `F_p`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RpnOp {
    Const(u32),
    Var(u32),
    Add,
    Sub,
    Mul,
}

impl RpnOp {
    fn encode(self, out: &mut Vec<u8>) {
        let (tag, arg) = match self {
            Self::Const(c) => (0u32, c),
            Self::Var(v) => (1u32, v),
            Self::Add => (2u32, 0),
            Self::Sub => (3u32, 0),
            Self::Mul => (4u32, 0),
        };
        out.extend_from_slice(&tag.to_le_bytes());
        out.extend_from_slice(&arg.to_le_bytes());
    }
}

/// Encodes input bytes for [`emit_schwartz_zippel_checker_wasm`].
///
/// Format (little-endian `u32`):
/// `[prime, num_vars, num_trials, p_len, q_len, p_ops..., q_ops..., challenges...]`
pub fn encode_sz_input(
    prime: u32,
    num_vars: u32,
    p_ops: &[RpnOp],
    q_ops: &[RpnOp],
    challenges: &[Vec<u32>],
) -> Vec<u8> {
    let num_trials = challenges.len() as u32;
    let mut out = Vec::with_capacity(
        20 + (p_ops.len() + q_ops.len()) * 8 + challenges.len() * (num_vars as usize) * 4,
    );
    out.extend_from_slice(&prime.to_le_bytes());
    out.extend_from_slice(&num_vars.to_le_bytes());
    out.extend_from_slice(&num_trials.to_le_bytes());
    out.extend_from_slice(&(p_ops.len() as u32).to_le_bytes());
    out.extend_from_slice(&(q_ops.len() as u32).to_le_bytes());
    for op in p_ops {
        op.encode(&mut out);
    }
    for op in q_ops {
        op.encode(&mut out);
    }
    for vec in challenges {
        assert_eq!(vec.len(), num_vars as usize, "challenge vector length mismatch");
        for &coord in vec {
            out.extend_from_slice(&(coord % prime).to_le_bytes());
        }
    }
    out
}

/// Encodes input bytes for [`emit_schwartz_zippel_deterministic_grid_wasm`].
///
/// Evaluates `P` and `Q` on every point in `{0..grid_side}^num_vars` (where `grid_side = d + 1`
/// is the minimal deterministic multivariate interpolation grid for total degree `<= d`).
pub fn encode_sz_grid_input(
    prime: u32,
    num_vars: u32,
    grid_side: u32,
    p_ops: &[RpnOp],
    q_ops: &[RpnOp],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(20 + (p_ops.len() + q_ops.len()) * 8);
    out.extend_from_slice(&prime.to_le_bytes());
    out.extend_from_slice(&num_vars.to_le_bytes());
    out.extend_from_slice(&grid_side.to_le_bytes());
    out.extend_from_slice(&(p_ops.len() as u32).to_le_bytes());
    out.extend_from_slice(&(q_ops.len() as u32).to_le_bytes());
    for op in p_ops {
        op.encode(&mut out);
    }
    for op in q_ops {
        op.encode(&mut out);
    }
    out
}

/// Encodes input bytes for [`emit_freivalds_u16_checker_wasm`].
///
/// `a`, `b`, `c` are row-major `n x n` `u16` slices (`len == n * n`); each challenge in
/// `challenges` is a length-`n` `u16` vector with entries reduced mod `prime`.
pub fn encode_freivalds_input(
    prime: u32,
    n: u32,
    a: &[u16],
    b: &[u16],
    c: &[u16],
    challenges: &[Vec<u16>],
) -> Vec<u8> {
    let nn = (n as usize) * (n as usize);
    assert_eq!(a.len(), nn, "matrix A size mismatch");
    assert_eq!(b.len(), nn, "matrix B size mismatch");
    assert_eq!(c.len(), nn, "matrix C size mismatch");
    let num_trials = challenges.len() as u32;
    let mut out = Vec::with_capacity(12 + 6 * nn + challenges.len() * (n as usize) * 2);
    out.extend_from_slice(&prime.to_le_bytes());
    out.extend_from_slice(&n.to_le_bytes());
    out.extend_from_slice(&num_trials.to_le_bytes());
    for &x in a.iter().chain(b.iter()).chain(c.iter()) {
        out.extend_from_slice(&x.to_le_bytes());
    }
    for r in challenges {
        assert_eq!(r.len(), n as usize, "Freivalds challenge vector length mismatch");
        for &coord in r {
            let v = (u32::from(coord) % prime) as u16;
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    out
}

/// Encodes input bytes for [`emit_freivalds_u16_deterministic_matmul_wasm`].
pub fn encode_matmul_input(prime: u32, n: u32, a: &[u16], b: &[u16], c: &[u16]) -> Vec<u8> {
    let nn = (n as usize) * (n as usize);
    assert_eq!(a.len(), nn, "matrix A size mismatch");
    assert_eq!(b.len(), nn, "matrix B size mismatch");
    assert_eq!(c.len(), nn, "matrix C size mismatch");
    let mut out = Vec::with_capacity(8 + 6 * nn);
    out.extend_from_slice(&prime.to_le_bytes());
    out.extend_from_slice(&n.to_le_bytes());
    for &x in a.iter().chain(b.iter()).chain(c.iter()) {
        out.extend_from_slice(&x.to_le_bytes());
    }
    out
}

/// Runs a DetWasm checker module with `input_bytes` and `fuel_limit`, returning
/// `(return_i32, fuel_used)` on normal completion or an error string on trap/parse failure.
pub fn run_probabilistic_checker_wasm(
    wasm_bytes: &[u8],
    input_bytes: &[u8],
    fuel_limit: u64,
) -> Result<(i32, u64), String> {
    let module = parse_det_wasm(wasm_bytes).map_err(|e| format!("parse_det_wasm failed: {e:?}"))?;
    let res = eval_module_bytes(&module, input_bytes, fuel_limit);
    match res.outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => Ok((v as i32, res.fuel_used)),
        other => Err(format!(
            "unexpected DetWasm outcome: {other:?} (fuel_used={})",
            res.fuel_used
        )),
    }
}

// ============================================================================
// Minimal Self-Contained DetWasm Builder (Linear Memory + i32/i64 + Multi-Func)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WTy {
    I32,
    I64,
}

impl WTy {
    const fn byte(self) -> u8 {
        match self {
            Self::I32 => 0x7f,
            Self::I64 => 0x7e,
        }
    }
}

struct FuncDef {
    params: Vec<WTy>,
    result: Option<WTy>,
    locals_i32: u32,
    locals_i64: u32,
    body: Vec<u8>,
}

struct FuncEmitter {
    code: Vec<u8>,
}

impl FuncEmitter {
    fn new() -> Self {
        Self { code: Vec::new() }
    }

    fn push_u32(&mut self, mut v: u32) {
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            self.code.push(b);
            if v == 0 {
                break;
            }
        }
    }

    fn push_i32(&mut self, mut v: i32) {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
            self.code.push(if done { b } else { b | 0x80 });
            if done {
                break;
            }
        }
    }

    fn push_i64(&mut self, mut v: i64) {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
            self.code.push(if done { b } else { b | 0x80 });
            if done {
                break;
            }
        }
    }

    fn block(&mut self) -> &mut Self {
        self.code.extend_from_slice(&[0x02, 0x40]);
        self
    }
    fn loop_(&mut self) -> &mut Self {
        self.code.extend_from_slice(&[0x03, 0x40]);
        self
    }
    fn if_(&mut self) -> &mut Self {
        self.code.extend_from_slice(&[0x04, 0x40]);
        self
    }
    fn else_(&mut self) -> &mut Self {
        self.code.push(0x05);
        self
    }
    fn end(&mut self) -> &mut Self {
        self.code.push(0x0b);
        self
    }
    fn br(&mut self, depth: u32) -> &mut Self {
        self.code.push(0x0c);
        self.push_u32(depth);
        self
    }
    fn br_if(&mut self, depth: u32) -> &mut Self {
        self.code.push(0x0d);
        self.push_u32(depth);
        self
    }
    fn ret(&mut self) -> &mut Self {
        self.code.push(0x0f);
        self
    }
    fn call(&mut self, idx: u32) -> &mut Self {
        self.code.push(0x10);
        self.push_u32(idx);
        self
    }
    fn local_get(&mut self, idx: u32) -> &mut Self {
        self.code.push(0x20);
        self.push_u32(idx);
        self
    }
    fn local_set(&mut self, idx: u32) -> &mut Self {
        self.code.push(0x21);
        self.push_u32(idx);
        self
    }
    fn i32_load(&mut self, offset: u32) -> &mut Self {
        self.code.push(0x28);
        self.push_u32(2);
        self.push_u32(offset);
        self
    }
    fn i64_load(&mut self, offset: u32) -> &mut Self {
        self.code.push(0x29);
        self.push_u32(3);
        self.push_u32(offset);
        self
    }
    fn i32_load16_u(&mut self, offset: u32) -> &mut Self {
        self.code.push(0x2f);
        self.push_u32(1);
        self.push_u32(offset);
        self
    }
    fn i32_store(&mut self, offset: u32) -> &mut Self {
        self.code.push(0x36);
        self.push_u32(2);
        self.push_u32(offset);
        self
    }
    fn i64_store(&mut self, offset: u32) -> &mut Self {
        self.code.push(0x37);
        self.push_u32(3);
        self.push_u32(offset);
        self
    }
    fn i32_const(&mut self, v: i32) -> &mut Self {
        self.code.push(0x41);
        self.push_i32(v);
        self
    }
    fn i64_const(&mut self, v: i64) -> &mut Self {
        self.code.push(0x42);
        self.push_i64(v);
        self
    }
    fn i32_eq(&mut self) -> &mut Self {
        self.code.push(0x46);
        self
    }
    fn i32_ne(&mut self) -> &mut Self {
        self.code.push(0x47);
        self
    }
    fn i32_lt_u(&mut self) -> &mut Self {
        self.code.push(0x49);
        self
    }
    fn i32_gt_u(&mut self) -> &mut Self {
        self.code.push(0x4b);
        self
    }
    fn i32_ge_u(&mut self) -> &mut Self {
        self.code.push(0x4f);
        self
    }
    fn i64_ne(&mut self) -> &mut Self {
        self.code.push(0x52);
        self
    }
    fn i32_add(&mut self) -> &mut Self {
        self.code.push(0x6a);
        self
    }
    fn i32_sub(&mut self) -> &mut Self {
        self.code.push(0x6b);
        self
    }
    fn i32_mul(&mut self) -> &mut Self {
        self.code.push(0x6c);
        self
    }
    fn i32_shl(&mut self) -> &mut Self {
        self.code.push(0x74);
        self
    }
    fn i64_add(&mut self) -> &mut Self {
        self.code.push(0x7c);
        self
    }
    fn i64_sub(&mut self) -> &mut Self {
        self.code.push(0x7d);
        self
    }
    fn i64_mul(&mut self) -> &mut Self {
        self.code.push(0x7e);
        self
    }
    fn i64_rem_u(&mut self) -> &mut Self {
        self.code.push(0x82);
        self
    }
    fn i32_wrap_i64(&mut self) -> &mut Self {
        self.code.push(0xa7);
        self
    }
    fn i64_extend_i32_u(&mut self) -> &mut Self {
        self.code.push(0xad);
        self
    }
}

fn push_uleb(out: &mut Vec<u8>, mut v: u32) {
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

fn push_section(out: &mut Vec<u8>, sec_id: u8, payload: &[u8]) {
    out.push(sec_id);
    push_uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_verified_module(
    mem_pages: Option<u32>,
    funcs: &[FuncDef],
    export_name: &str,
    export_func_idx: u32,
) -> Result<Vec<u8>, ParseError> {
    let mut out = Vec::new();
    out.extend_from_slice(b"\0asm\x01\0\0\0");

    // Section 1: Type section (1 type per function)
    let mut sec1 = Vec::new();
    push_uleb(&mut sec1, funcs.len() as u32);
    for f in funcs {
        sec1.push(0x60);
        push_uleb(&mut sec1, f.params.len() as u32);
        for &p in &f.params {
            sec1.push(p.byte());
        }
        match f.result {
            Some(r) => {
                sec1.push(1);
                sec1.push(r.byte());
            }
            None => sec1.push(0),
        }
    }
    push_section(&mut out, 1, &sec1);

    // Section 3: Function section
    let mut sec3 = Vec::new();
    push_uleb(&mut sec3, funcs.len() as u32);
    for idx in 0..funcs.len() {
        push_uleb(&mut sec3, idx as u32);
    }
    push_section(&mut out, 3, &sec3);

    // Section 5: Memory section (optional)
    if let Some(pages) = mem_pages {
        let mut sec5 = Vec::new();
        sec5.push(1); // 1 memory
        sec5.push(0x01); // min + max
        push_uleb(&mut sec5, pages);
        push_uleb(&mut sec5, pages);
        push_section(&mut out, 5, &sec5);
    }

    // Section 7: Export section
    let mut sec7 = Vec::new();
    sec7.push(1); // 1 export
    push_uleb(&mut sec7, export_name.len() as u32);
    sec7.extend_from_slice(export_name.as_bytes());
    sec7.push(0x00); // func export
    push_uleb(&mut sec7, export_func_idx);
    push_section(&mut out, 7, &sec7);

    // Section 10: Code section
    let mut sec10 = Vec::new();
    push_uleb(&mut sec10, funcs.len() as u32);
    for f in funcs {
        let mut body = Vec::new();
        let mut groups = Vec::new();
        if f.locals_i32 > 0 {
            groups.push((f.locals_i32, WTy::I32.byte()));
        }
        if f.locals_i64 > 0 {
            groups.push((f.locals_i64, WTy::I64.byte()));
        }
        push_uleb(&mut body, groups.len() as u32);
        for (cnt, ty_b) in groups {
            push_uleb(&mut body, cnt);
            body.push(ty_b);
        }
        body.extend_from_slice(&f.body);
        body.push(0x0b); // function end
        push_uleb(&mut sec10, body.len() as u32);
        sec10.extend_from_slice(&body);
    }
    push_section(&mut out, 10, &sec10);

    parse_det_wasm(&out)?;
    Ok(out)
}

// ============================================================================
// Shared RPN Multivariate Polynomial Evaluator Helper (Function 0)
// ============================================================================

/// Builds `eval_rpn(ops_ptr: i32, ops_len: i32, vec_ptr: i32, prime: i64) -> i64`.
///
/// Uses linear memory `[SZ_SCRATCH_STACK_BASE ..)` as a stack of `i64` field elements in
/// `0..prime`. Both the randomized Schwartz-Zippel checker and the deterministic grid
/// baseline call this IDENTICAL function so per-evaluation fuel is 100% apples-to-apples.
fn build_eval_rpn_func() -> FuncDef {
    // Params:
    //   0: ops_ptr (i32)
    //   1: ops_len (i32)
    //   2: vec_ptr (i32)
    //   3: prime   (i64)
    // Locals (i32):
    //   4: i       (loop index 0..ops_len)
    //   5: sp      (stack byte pointer, initialized to SZ_SCRATCH_STACK_BASE)
    //   6: ptr     (current op byte ptr)
    //   7: tag     (opcode tag)
    //   8: arg     (opcode arg)
    // Locals (i64):
    //   9: lhs
    //  10: rhs
    let mut e = FuncEmitter::new();
    e.i32_const(SZ_SCRATCH_STACK_BASE).local_set(5);
    e.i32_const(0).local_set(4);

    e.block();
    e.loop_();
    // if i >= ops_len { break }
    e.local_get(4).local_get(1).i32_ge_u().br_if(1);
    // ptr = ops_ptr + (i << 3)
    e.local_get(0)
        .local_get(4)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_set(6);
    e.local_get(6).i32_load(0).local_set(7); // tag
    e.local_get(6).i32_load(4).local_set(8); // arg

    // tag == 0: Const(arg)
    e.local_get(7).i32_const(0).i32_eq().if_();
    e.local_get(5)
        .local_get(8)
        .i64_extend_i32_u()
        .local_get(3)
        .i64_rem_u()
        .i64_store(0);
    e.local_get(5).i32_const(8).i32_add().local_set(5);
    e.else_();
    // tag == 1: Var(arg)
    e.local_get(7).i32_const(1).i32_eq().if_();
    e.local_get(5)
        .local_get(2)
        .local_get(8)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .i32_load(0)
        .i64_extend_i32_u()
        .local_get(3)
        .i64_rem_u()
        .i64_store(0);
    e.local_get(5).i32_const(8).i32_add().local_set(5);
    e.else_();
    // Binary op: pop rhs, pop lhs (sp -= 16, lhs = mem[sp], rhs = mem[sp+8])
    e.local_get(5).i32_const(16).i32_sub().local_set(5);
    e.local_get(5).i64_load(0).local_set(9);
    e.local_get(5).i64_load(8).local_set(10);

    // tag == 2: Add
    e.local_get(7).i32_const(2).i32_eq().if_();
    e.local_get(5)
        .local_get(9)
        .local_get(10)
        .i64_add()
        .local_get(3)
        .i64_rem_u()
        .i64_store(0);
    e.else_();
    // tag == 3: Sub -> (lhs + prime - rhs) % prime
    e.local_get(7).i32_const(3).i32_eq().if_();
    e.local_get(5)
        .local_get(9)
        .local_get(3)
        .i64_add()
        .local_get(10)
        .i64_sub()
        .local_get(3)
        .i64_rem_u()
        .i64_store(0);
    e.else_();
    // tag == 4: Mul -> (lhs * rhs) % prime
    e.local_get(5)
        .local_get(9)
        .local_get(10)
        .i64_mul()
        .local_get(3)
        .i64_rem_u()
        .i64_store(0);
    e.end(); // tag == 3
    e.end(); // tag == 2
    e.local_get(5).i32_const(8).i32_add().local_set(5);
    e.end(); // tag == 1
    e.end(); // tag == 0

    // i += 1; continue
    e.local_get(4).i32_const(1).i32_add().local_set(4);
    e.br(0);
    e.end(); // loop
    e.end(); // block

    // return mem[sp - 8]
    e.local_get(5).i32_const(8).i32_sub().i64_load(0);

    FuncDef {
        params: vec![WTy::I32, WTy::I32, WTy::I32, WTy::I64],
        result: Some(WTy::I64),
        locals_i32: 5,
        locals_i64: 2,
        body: e.code,
    }
}

// ============================================================================
// Checker 1: Randomized Schwartz-Zippel Multivariate Polynomial Checker
// ============================================================================

/// Emits a verified DetWasm Schwartz-Zippel multivariate polynomial checker over `F_p`.
///
/// Checks `P(r_t) == Q(r_t) (mod p)` across all `k` challenge vectors `r_0, ..., r_{k-1}`
/// encoded via [`encode_sz_input`]. Returns `1` iff all `k` trials match, else `0`.
pub fn emit_schwartz_zippel_checker_wasm() -> Result<Vec<u8>, ParseError> {
    let eval_fn = build_eval_rpn_func();

    // check(input_len: i32) -> i32
    // Locals (i32):
    //   1: prime_i32
    //   2: num_vars
    //   3: num_trials
    //   4: p_len
    //   5: q_len
    //   6: q_ptr
    //   7: chal_base
    //   8: t (trial idx)
    //   9: vec_ptr
    //  10: expected_len
    // Locals (i64):
    //  11: prime64
    //  12: vp
    //  13: vq
    let mut e = FuncEmitter::new();
    // Bounds check: 20 <= input_len <= SZ_SCRATCH_VEC_BASE
    e.local_get(0).i32_const(20).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(0)
        .i32_const(SZ_SCRATCH_VEC_BASE)
        .i32_gt_u()
        .if_();
    e.i32_const(0).ret();
    e.end();

    e.i32_const(0).i32_load(0).local_set(1); // prime
    e.i32_const(0).i32_load(4).local_set(2); // num_vars
    e.i32_const(0).i32_load(8).local_set(3); // num_trials
    e.i32_const(0).i32_load(12).local_set(4); // p_len
    e.i32_const(0).i32_load(16).local_set(5); // q_len

    // prime >= 2, num_vars >= 1, num_trials >= 1, p_len >= 1, q_len >= 1
    e.local_get(1).i32_const(2).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(2).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(3).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(4).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(5).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();

    // q_ptr = 20 + p_len * 8
    e.i32_const(20)
        .local_get(4)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_set(6);
    // chal_base = q_ptr + q_len * 8
    e.local_get(6)
        .local_get(5)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_set(7);
    // expected_len = chal_base + num_trials * num_vars * 4
    e.local_get(7)
        .local_get(3)
        .local_get(2)
        .i32_mul()
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_set(10);
    e.local_get(10).local_get(0).i32_ne().if_();
    e.i32_const(0).ret();
    e.end();

    e.local_get(1).i64_extend_i32_u().local_set(11);
    e.i32_const(0).local_set(8);

    e.block();
    e.loop_();
    e.local_get(8).local_get(3).i32_ge_u().br_if(1);
    // vec_ptr = chal_base + t * num_vars * 4
    e.local_get(7)
        .local_get(8)
        .local_get(2)
        .i32_mul()
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_set(9);
    // vp = eval_rpn(20, p_len, vec_ptr, prime64)
    e.i32_const(20)
        .local_get(4)
        .local_get(9)
        .local_get(11)
        .call(0)
        .local_set(12);
    // vq = eval_rpn(q_ptr, q_len, vec_ptr, prime64)
    e.local_get(6)
        .local_get(5)
        .local_get(9)
        .local_get(11)
        .call(0)
        .local_set(13);
    e.local_get(12).local_get(13).i64_ne().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(8).i32_const(1).i32_add().local_set(8);
    e.br(0);
    e.end();
    e.end();

    e.i32_const(1);

    let check_fn = FuncDef {
        params: vec![WTy::I32],
        result: Some(WTy::I32),
        locals_i32: 10,
        locals_i64: 3,
        body: e.code,
    };

    build_verified_module(Some(SZ_MEM_PAGES), &[eval_fn, check_fn], "check", 1)
}

// ============================================================================
// Baseline 1: Deterministic Multivariate Grid Checker (Apples-to-Apples)
// ============================================================================

/// Emits a verified DetWasm deterministic multivariate grid baseline calling the exact
/// same `eval_rpn` helper on every point of `{0..grid_side}^num_vars`.
pub fn emit_schwartz_zippel_deterministic_grid_wasm() -> Result<Vec<u8>, ParseError> {
    let eval_fn = build_eval_rpn_func();

    // check(input_len: i32) -> i32
    // Locals (i32):
    //   1: prime_i32
    //   2: num_vars
    //   3: grid_side
    //   4: p_len
    //   5: q_len
    //   6: q_ptr
    //   7: expected_len
    //   8: idx (odometer digit index)
    //   9: addr
    //  10: next_val
    // Locals (i64):
    //  11: prime64
    //  12: vp
    //  13: vq
    let mut e = FuncEmitter::new();
    e.local_get(0).i32_const(20).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(0)
        .i32_const(SZ_SCRATCH_VEC_BASE)
        .i32_gt_u()
        .if_();
    e.i32_const(0).ret();
    e.end();

    e.i32_const(0).i32_load(0).local_set(1);
    e.i32_const(0).i32_load(4).local_set(2);
    e.i32_const(0).i32_load(8).local_set(3);
    e.i32_const(0).i32_load(12).local_set(4);
    e.i32_const(0).i32_load(16).local_set(5);

    e.local_get(1).i32_const(2).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(2).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(2).i32_const(256).i32_gt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(3).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();

    e.i32_const(20)
        .local_get(4)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_set(6);
    e.local_get(6)
        .local_get(5)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_set(7);
    e.local_get(7).local_get(0).i32_ne().if_();
    e.i32_const(0).ret();
    e.end();

    e.local_get(1).i64_extend_i32_u().local_set(11);

    // Zero odometer vec[0..num_vars]
    e.i32_const(0).local_set(8);
    e.block();
    e.loop_();
    e.local_get(8).local_get(2).i32_ge_u().br_if(1);
    e.i32_const(SZ_SCRATCH_VEC_BASE)
        .local_get(8)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .i32_const(0)
        .i32_store(0);
    e.local_get(8).i32_const(1).i32_add().local_set(8);
    e.br(0);
    e.end();
    e.end();

    // Outer odometer loop
    e.block();
    e.loop_();
    e.i32_const(20)
        .local_get(4)
        .i32_const(SZ_SCRATCH_VEC_BASE)
        .local_get(11)
        .call(0)
        .local_set(12);
    e.local_get(6)
        .local_get(5)
        .i32_const(SZ_SCRATCH_VEC_BASE)
        .local_get(11)
        .call(0)
        .local_set(13);
    e.local_get(12).local_get(13).i64_ne().if_();
    e.i32_const(0).ret();
    e.end();

    // Increment odometer
    e.i32_const(0).local_set(8);
    e.block();
    e.loop_();
    // if idx >= num_vars => overflow => all grid points checked => break outer!
    e.local_get(8).local_get(2).i32_ge_u().br_if(3);
    e.i32_const(SZ_SCRATCH_VEC_BASE)
        .local_get(8)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_set(9);
    e.local_get(9)
        .i32_load(0)
        .i32_const(1)
        .i32_add()
        .local_set(10);
    e.local_get(10).local_get(3).i32_lt_u().if_();
    e.local_get(9).local_get(10).i32_store(0);
    e.br(2); // break inner increment block
    e.else_();
    e.local_get(9).i32_const(0).i32_store(0);
    e.local_get(8).i32_const(1).i32_add().local_set(8);
    e.br(1); // continue inner increment loop
    e.end();
    e.end(); // inner loop
    e.end(); // inner block

    e.br(0); // continue outer loop
    e.end(); // outer loop
    e.end(); // outer block

    e.i32_const(1);

    let check_fn = FuncDef {
        params: vec![WTy::I32],
        result: Some(WTy::I32),
        locals_i32: 10,
        locals_i64: 3,
        body: e.code,
    };

    build_verified_module(Some(SZ_MEM_PAGES), &[eval_fn, check_fn], "check", 1)
}

// ============================================================================
// Checker 2: Randomized Freivalds Matrix-Product Checker (`u16` over `F_p` / `GF(2)`)
// ============================================================================

/// Emits a verified DetWasm Freivalds matrix-product checker for `n x n` `u16` matrices
/// over `F_p` (including `GF(2)` for `p = 2` and prime fields such as `p = 65521`).
///
/// For each of the `k` challenge vectors `r_t`, verifies `A * (B * r_t) == C * r_t (mod p)`
/// in `O(k * n^2)` time using exact `i64` dot-product accumulation (zero overflow for `n <= 512`).
pub fn emit_freivalds_u16_checker_wasm() -> Result<Vec<u8>, ParseError> {
    // check(input_len: i32) -> i32
    // Locals (i32):
    //   1: prime_i32
    //   2: n
    //   3: num_trials
    //   4: mat_bytes (2 * n * n)
    //   5: a_base (12)
    //   6: b_base
    //   7: c_base
    //   8: r_base
    //   9: t (trial idx)
    //  10: r_ptr
    //  11: i (row idx)
    //  12: j (col idx)
    //  13: row_a_ptr / row_b_ptr
    //  14: row_c_ptr
    //  15: row_stride (2 * n)
    // Locals (i64):
    //  16: prime64
    //  17: acc1
    //  18: acc2
    let mut e = FuncEmitter::new();
    e.local_get(0).i32_const(12).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(0).i32_const(FV_SCRATCH_BASE).i32_gt_u().if_();
    e.i32_const(0).ret();
    e.end();

    e.i32_const(0).i32_load(0).local_set(1); // prime
    e.i32_const(0).i32_load(4).local_set(2); // n
    e.i32_const(0).i32_load(8).local_set(3); // num_trials

    e.local_get(1).i32_const(2).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(2).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(2).i32_const(512).i32_gt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(3).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();

    // row_stride = n << 1
    e.local_get(2).i32_const(1).i32_shl().local_set(15);
    // mat_bytes = row_stride * n
    e.local_get(15).local_get(2).i32_mul().local_set(4);
    e.i32_const(12).local_set(5); // a_base
    e.local_get(5).local_get(4).i32_add().local_set(6); // b_base
    e.local_get(6).local_get(4).i32_add().local_set(7); // c_base
    e.local_get(7).local_get(4).i32_add().local_set(8); // r_base

    // Verify input_len == r_base + num_trials * row_stride
    e.local_get(8)
        .local_get(3)
        .local_get(15)
        .i32_mul()
        .i32_add()
        .local_get(0)
        .i32_ne()
        .if_();
    e.i32_const(0).ret();
    e.end();

    e.local_get(1).i64_extend_i32_u().local_set(16);
    e.i32_const(0).local_set(9); // t = 0

    // Loop over trials t = 0..num_trials
    e.block();
    e.loop_();
    e.local_get(9).local_get(3).i32_ge_u().br_if(1);
    // r_ptr = r_base + t * row_stride
    e.local_get(8)
        .local_get(9)
        .local_get(15)
        .i32_mul()
        .i32_add()
        .local_set(10);

    // Pass 1: compute br[i] = (sum_j B[i,j] * r[j]) % prime -> store u32 at FV_SCRATCH_BASE + i*4
    e.i32_const(0).local_set(11);
    e.local_get(6).local_set(13); // row_b_ptr = b_base
    e.block();
    e.loop_();
    e.local_get(11).local_get(2).i32_ge_u().br_if(1);
    e.i64_const(0).local_set(17);
    e.i32_const(0).local_set(12);
    e.block();
    e.loop_();
    e.local_get(12).local_get(2).i32_ge_u().br_if(1);
    e.local_get(17)
        .local_get(13)
        .local_get(12)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .local_get(10)
        .local_get(12)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .i64_mul()
        .i64_add()
        .local_set(17);
    e.local_get(12).i32_const(1).i32_add().local_set(12);
    e.br(0);
    e.end(); // j loop
    e.end(); // j block
    // store br[i]
    e.i32_const(FV_SCRATCH_BASE)
        .local_get(11)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_get(17)
        .local_get(16)
        .i64_rem_u()
        .i32_wrap_i64()
        .i32_store(0);
    e.local_get(13).local_get(15).i32_add().local_set(13);
    e.local_get(11).i32_const(1).i32_add().local_set(11);
    e.br(0);
    e.end(); // i loop
    e.end(); // i block

    // Pass 2: for each row i = 0..n, compare (A[i] . br) % p vs (C[i] . r) % p
    e.i32_const(0).local_set(11);
    e.local_get(5).local_set(13); // row_a_ptr = a_base
    e.local_get(7).local_set(14); // row_c_ptr = c_base
    e.block();
    e.loop_();
    e.local_get(11).local_get(2).i32_ge_u().br_if(1);
    e.i64_const(0).local_set(17); // acc1 = A[i] . br
    e.i64_const(0).local_set(18); // acc2 = C[i] . r
    e.i32_const(0).local_set(12);
    e.block();
    e.loop_();
    e.local_get(12).local_get(2).i32_ge_u().br_if(1);
    // acc1 += A[i,j] * br[j]
    e.local_get(17)
        .local_get(13)
        .local_get(12)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .i32_const(FV_SCRATCH_BASE)
        .local_get(12)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .i32_load(0)
        .i64_extend_i32_u()
        .i64_mul()
        .i64_add()
        .local_set(17);
    // acc2 += C[i,j] * r[j]
    e.local_get(18)
        .local_get(14)
        .local_get(12)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .local_get(10)
        .local_get(12)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .i64_mul()
        .i64_add()
        .local_set(18);
    e.local_get(12).i32_const(1).i32_add().local_set(12);
    e.br(0);
    e.end(); // j loop
    e.end(); // j block

    // If (acc1 % prime) != (acc2 % prime), return 0!
    e.local_get(17)
        .local_get(16)
        .i64_rem_u()
        .local_get(18)
        .local_get(16)
        .i64_rem_u()
        .i64_ne()
        .if_();
    e.i32_const(0).ret();
    e.end();

    e.local_get(13).local_get(15).i32_add().local_set(13);
    e.local_get(14).local_get(15).i32_add().local_set(14);
    e.local_get(11).i32_const(1).i32_add().local_set(11);
    e.br(0);
    e.end(); // i loop
    e.end(); // i block

    e.local_get(9).i32_const(1).i32_add().local_set(9);
    e.br(0);
    e.end(); // t loop
    e.end(); // t block

    e.i32_const(1);

    let check_fn = FuncDef {
        params: vec![WTy::I32],
        result: Some(WTy::I32),
        locals_i32: 15,
        locals_i64: 3,
        body: e.code,
    };

    build_verified_module(Some(FV_MEM_PAGES), &[check_fn], "check", 0)
}

// ============================================================================
// Baseline 2: Deterministic Full `O(n^3)` Matrix-Multiplication Checker
// ============================================================================

/// Emits a verified DetWasm deterministic full `O(n^3)` matrix-multiplication checker
/// verifying `A * B == C (mod p)` entry-by-entry using the exact same `u16` memory
/// layout and `i64` inner-loop accumulation as [`emit_freivalds_u16_checker_wasm`].
pub fn emit_freivalds_u16_deterministic_matmul_wasm() -> Result<Vec<u8>, ParseError> {
    // check(input_len: i32) -> i32
    // Locals (i32):
    //   1: prime_i32
    //   2: n
    //   3: row_stride (2 * n)
    //   4: mat_bytes (2 * n * n)
    //   5: a_base (8)
    //   6: b_base
    //   7: c_base
    //   8: i (row idx)
    //   9: j (col idx)
    //  10: k (inner dot idx)
    //  11: row_a_ptr
    //  12: row_c_ptr
    //  13: col_b_ptr (b_base + k*row_stride + j*2)
    // Locals (i64):
    //  14: prime64
    //  15: acc
    let mut e = FuncEmitter::new();
    e.local_get(0).i32_const(8).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(0).i32_const(FV_SCRATCH_BASE).i32_gt_u().if_();
    e.i32_const(0).ret();
    e.end();

    e.i32_const(0).i32_load(0).local_set(1);
    e.i32_const(0).i32_load(4).local_set(2);
    e.local_get(1).i32_const(2).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(2).i32_const(1).i32_lt_u().if_();
    e.i32_const(0).ret();
    e.end();
    e.local_get(2).i32_const(512).i32_gt_u().if_();
    e.i32_const(0).ret();
    e.end();

    e.local_get(2).i32_const(1).i32_shl().local_set(3);
    e.local_get(3).local_get(2).i32_mul().local_set(4);
    e.i32_const(8).local_set(5);
    e.local_get(5).local_get(4).i32_add().local_set(6);
    e.local_get(6).local_get(4).i32_add().local_set(7);

    // input_len == c_base + mat_bytes
    e.local_get(7)
        .local_get(4)
        .i32_add()
        .local_get(0)
        .i32_ne()
        .if_();
    e.i32_const(0).ret();
    e.end();

    e.local_get(1).i64_extend_i32_u().local_set(14);
    e.i32_const(0).local_set(8);
    e.local_get(5).local_set(11); // row_a_ptr
    e.local_get(7).local_set(12); // row_c_ptr

    e.block();
    e.loop_();
    e.local_get(8).local_get(2).i32_ge_u().br_if(1);
    e.i32_const(0).local_set(9);
    e.block();
    e.loop_();
    e.local_get(9).local_get(2).i32_ge_u().br_if(1);
    e.i64_const(0).local_set(15);
    e.i32_const(0).local_set(10);
    // col_b_ptr = b_base + j * 2
    e.local_get(6)
        .local_get(9)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .local_set(13);

    e.block();
    e.loop_();
    e.local_get(10).local_get(2).i32_ge_u().br_if(1);
    e.local_get(15)
        .local_get(11)
        .local_get(10)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .local_get(13)
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .i64_mul()
        .i64_add()
        .local_set(15);
    e.local_get(13).local_get(3).i32_add().local_set(13);
    e.local_get(10).i32_const(1).i32_add().local_set(10);
    e.br(0);
    e.end(); // k loop
    e.end(); // k block

    // Compare (acc % prime64) vs (C[i, j] % prime64)
    e.local_get(15)
        .local_get(14)
        .i64_rem_u()
        .local_get(12)
        .local_get(9)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .i32_load16_u(0)
        .i64_extend_i32_u()
        .local_get(14)
        .i64_rem_u()
        .i64_ne()
        .if_();
    e.i32_const(0).ret();
    e.end();

    e.local_get(9).i32_const(1).i32_add().local_set(9);
    e.br(0);
    e.end(); // j loop
    e.end(); // j block

    e.local_get(11).local_get(3).i32_add().local_set(11);
    e.local_get(12).local_get(3).i32_add().local_set(12);
    e.local_get(8).i32_const(1).i32_add().local_set(8);
    e.br(0);
    e.end(); // i loop
    e.end(); // i block

    e.i32_const(1);

    let check_fn = FuncDef {
        params: vec![WTy::I32],
        result: Some(WTy::I32),
        locals_i32: 13,
        locals_i64: 2,
        body: e.code,
    };

    build_verified_module(Some(FV_MEM_PAGES), &[check_fn], "check", 0)
}

// ============================================================================
// Negative Control 3: Uncertified Always-1 Impostor Wasm Checker
// ============================================================================

/// Emits an uncertified DetWasm impostor checker that unconditionally returns `1`
/// for any input, without any backing HOL-W soundness theorem.
pub fn emit_uncertified_prob_always_one_wasm() -> Result<Vec<u8>, ParseError> {
    let mut e = FuncEmitter::new();
    e.i32_const(1);
    let check_fn = FuncDef {
        params: vec![WTy::I32],
        result: Some(WTy::I32),
        locals_i32: 0,
        locals_i64: 0,
        body: e.code,
    };
    build_verified_module(Some(1), &[check_fn], "check", 0)
}
