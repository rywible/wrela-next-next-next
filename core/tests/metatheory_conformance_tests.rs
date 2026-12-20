use std::collections::HashSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use holw_core::wasm::{eval_module_bytes, parse_det_wasm, RunResult, Trap, Val, VmOutcome};
use holw_core::wasm_axioms::SymbolicAluOp;

const WASM_I32: u8 = 0x7f;
const WASM_VOID: u8 = 0x40;

const OP_UNREACHABLE: u8 = 0x00;
const OP_NOP: u8 = 0x01;
const OP_BLOCK: u8 = 0x02;
const OP_LOOP: u8 = 0x03;
const OP_IF: u8 = 0x04;
const OP_ELSE: u8 = 0x05;
const OP_END: u8 = 0x0b;
const OP_BR: u8 = 0x0c;
const OP_BR_IF: u8 = 0x0d;
const OP_RETURN: u8 = 0x0f;
const OP_DROP: u8 = 0x1a;
const OP_SELECT: u8 = 0x1b;
const OP_LOCAL_GET: u8 = 0x20;
const OP_LOCAL_SET: u8 = 0x21;
const OP_LOCAL_TEE: u8 = 0x22;
const OP_I32_CONST: u8 = 0x41;

const OP_I32_DIV_S: u8 = 0x6d;
const OP_I32_DIV_U: u8 = 0x6e;
const OP_I32_REM_S: u8 = 0x6f;
const OP_I32_REM_U: u8 = 0x70;

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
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

fn push_i32_leb(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if done {
            out.push(b);
            break;
        } else {
            out.push(b | 0x80);
        }
    }
}

fn push_i32_const(out: &mut Vec<u8>, v: u32) {
    out.push(OP_I32_CONST);
    push_i32_leb(out, v as i32);
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_single_func_module(
    export_name: Option<&str>,
    param_count: u32,
    has_result: bool,
    extra_i32_locals: u32,
    body_ops: &[u8],
    include_custom_section: bool,
) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    if include_custom_section {
        push_section(&mut m, 0, b"\x04note\x01\x02");
    }

    let mut type_sec = vec![1, 0x60];
    push_u32_leb(&mut type_sec, param_count);
    type_sec.extend(std::iter::repeat_n(WASM_I32, param_count as usize));
    if has_result {
        type_sec.push(1);
        type_sec.push(WASM_I32);
    } else {
        type_sec.push(0);
    }
    push_section(&mut m, 1, &type_sec);

    push_section(&mut m, 3, &[1, 0]);

    if let Some(name) = export_name {
        let mut exp = vec![1];
        push_u32_leb(&mut exp, name.len() as u32);
        exp.extend_from_slice(name.as_bytes());
        exp.push(0x00);
        exp.push(0);
        push_section(&mut m, 7, &exp);
    }

    let mut body = Vec::new();
    if extra_i32_locals == 0 {
        body.push(0);
    } else {
        body.push(1);
        push_u32_leb(&mut body, extra_i32_locals);
        body.push(WASM_I32);
    }
    body.extend_from_slice(body_ops);
    body.push(OP_END);

    let mut code = vec![1];
    push_u32_leb(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    push_section(&mut m, 10, &code);
    m
}

fn build_check_i32(param_count: u32, extra_locals: u32, body_ops: &[u8]) -> Vec<u8> {
    build_single_func_module(Some("check"), param_count, true, extra_locals, body_ops, false)
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ConformanceCase {
    label: String,
    wasm: Vec<u8>,
    input: Vec<u8>,
    fuel: u64,
}

fn to_hex_lower(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn trap_tag(t: Trap) -> &'static str {
    match t {
        Trap::Unreachable => "Unreachable",
        Trap::OutOfFuel => "OutOfFuel",
        Trap::StackUnderflow => "StackUnderflow",
        Trap::TypeMismatch => "TypeMismatch",
        Trap::BadLocal => "BadLocal",
        Trap::BadGlobal => "BadGlobal",
        Trap::BadFunc => "BadFunc",
        Trap::BadIndirectCall => "BadIndirectCall",
        Trap::OutOfBounds => "OutOfBounds",
        Trap::DivByZero => "DivByZero",
        Trap::IntOverflow => "IntOverflow",
        Trap::CallDepthExceeded => "CallDepthExceeded",
    }
}

fn format_rust_run(res: &RunResult) -> String {
    match res.outcome {
        VmOutcome::Ok(None) => format!("OK_NONE {}", res.fuel_used),
        VmOutcome::Ok(Some(Val::I32(v))) => format!("OK_I32 {} {}", v, res.fuel_used),
        VmOutcome::Ok(Some(Val::I64(v))) => format!("OK_I64 {} {}", v, res.fuel_used),
        VmOutcome::Trap(t) => format!("TRAP {} {}", trap_tag(t), res.fuel_used),
    }
}

fn metatheory_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .join("metatheory")
}

fn path_with_elan() -> String {
    let base = std::env::var("PATH").unwrap_or_default();
    if let Ok(home) = std::env::var("HOME") {
        format!("{home}/.elan/bin:{base}")
    } else {
        base
    }
}

fn ensure_conformance_cli() -> PathBuf {
    let meta = metatheory_dir();
    let bin = meta.join(".lake/build/bin/conformance_cli");
    if bin.is_file() {
        return bin;
    }
    let out = Command::new("lake")
        .arg("build")
        .arg("conformance_cli")
        .current_dir(&meta)
        .env("PATH", path_with_elan())
        .output()
        .expect("invoke `lake build conformance_cli`");
    assert!(
        out.status.success(),
        "lake build conformance_cli failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(bin.is_file(), "expected conformance_cli at {}", bin.display());
    bin
}

fn run_lean_batch(cli_path: &Path, cases: &[ConformanceCase]) -> Vec<String> {
    let mut payload = String::with_capacity(cases.len() * 128);
    for c in cases {
        payload.push_str(&to_hex_lower(&c.wasm));
        payload.push(' ');
        payload.push_str(&to_hex_lower(&c.input));
        payload.push(' ');
        payload.push_str(&c.fuel.to_string());
        payload.push('\n');
    }

    let mut child = Command::new(cli_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn Lean conformance_cli");

    {
        let mut stdin = child.stdin.take().expect("open stdin");
        stdin
            .write_all(payload.as_bytes())
            .expect("write batch to conformance_cli");
    }

    let output = child.wait_with_output().expect("wait for conformance_cli");
    assert!(
        output.status.success(),
        "conformance_cli exited with {}:\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    stdout.lines().map(str::to_owned).collect()
}

fn compare_batch(cases: &[ConformanceCase], lean_lines: &[String]) -> Result<(), String> {
    if cases.len() != lean_lines.len() {
        return Err(format!(
            "line count mismatch: expected {}, got {}",
            cases.len(),
            lean_lines.len()
        ));
    }
    for (idx, (case, lean_line)) in cases.iter().zip(lean_lines.iter()).enumerate() {
        let rust_line = match parse_det_wasm(&case.wasm) {
            Ok(module) => format_rust_run(&eval_module_bytes(&module, &case.input, case.fuel)),
            Err(err) => format!("ERR {err:?}"),
        };
        if &rust_line != lean_line {
            return Err(format!(
                "mismatch at case #{idx} ({}): rust=`{rust_line}` vs lean=`{lean_line}` (fuel={})",
                case.label, case.fuel
            ));
        }
    }
    Ok(())
}

struct CaseBuilder {
    cases: Vec<ConformanceCase>,
    seen: HashSet<(Vec<u8>, Vec<u8>, u64)>,
}

impl CaseBuilder {
    fn new() -> Self {
        Self {
            cases: Vec::with_capacity(1000),
            seen: HashSet::with_capacity(1024),
        }
    }

    fn push(&mut self, label: String, wasm: Vec<u8>, input: Vec<u8>, fuel: u64) {
        let key = (wasm.clone(), input.clone(), fuel);
        assert!(
            self.seen.insert(key),
            "duplicate generated case: {label} (fuel={fuel})"
        );
        self.cases.push(ConformanceCase {
            label,
            wasm,
            input,
            fuel,
        });
    }

    fn contains(&self, wasm: &[u8], input: &[u8], fuel: u64) -> bool {
        self.seen.contains(&(wasm.to_vec(), input.to_vec(), fuel))
    }

    fn len(&self) -> usize {
        self.cases.len()
    }
}

fn generate_1000_cases() -> Vec<ConformanceCase> {
    let mut rng = SplitMix64::new(0x484f_4c57_2050_5236);
    let mut builder = CaseBuilder::new();

    let edges: [u32; 10] = [
        0,
        1,
        2,
        31,
        32,
        33,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_fffe,
        0xffff_ffff,
    ];

    // 1. All 14 SymbolicAluOps: 13 binary ops * 26 = 338 + 22 i32.eqz = 360 cases.
    let bin_ops: [SymbolicAluOp; 13] = [
        SymbolicAluOp::I32Add,
        SymbolicAluOp::I32Sub,
        SymbolicAluOp::I32Mul,
        SymbolicAluOp::I32Xor,
        SymbolicAluOp::I32And,
        SymbolicAluOp::I32Or,
        SymbolicAluOp::I32Shl,
        SymbolicAluOp::I32ShrU,
        SymbolicAluOp::I32Eq,
        SymbolicAluOp::I32Ne,
        SymbolicAluOp::I32LtU,
        SymbolicAluOp::I32LeS,
        SymbolicAluOp::I32GeU,
    ];

    let fixed_pairs: [(u32, u32); 14] = [
        (0, 0),
        (0, 1),
        (1, 0),
        (1, 1),
        (2, 31),
        (0x7fff_ffff, 1),
        (0x8000_0000, 1),
        (0x8000_0000, 0x7fff_ffff),
        (0xffff_ffff, 1),
        (0xffff_ffff, 0xffff_ffff),
        (0x8000_0000, 0x8000_0000),
        (0x1234_5678, 32),
        (0xdead_beef, 33),
        (0x5555_aaaa, 0xaaaa_5555),
    ];

    for (op_idx, &op) in bin_ops.iter().enumerate() {
        let opcode = op.opcode_byte();
        // 14 fixed edge pairs: alternate 1-param input_bytes vs 0-param i32.const
        for (i, &(a, b)) in fixed_pairs.iter().enumerate() {
            if i % 2 == 0 {
                let mut ops = vec![OP_LOCAL_GET, 0];
                push_i32_const(&mut ops, b);
                ops.push(opcode);
                let wasm = build_check_i32(1, 0, &ops);
                builder.push(
                    format!("sym_{op:?}_edge_in_{i}"),
                    wasm,
                    a.to_le_bytes().to_vec(),
                    64,
                );
            } else {
                let mut ops = Vec::new();
                push_i32_const(&mut ops, a);
                push_i32_const(&mut ops, b);
                ops.push(opcode);
                let wasm = build_check_i32(0, 0, &ops);
                builder.push(format!("sym_{op:?}_edge_const_{i}"), wasm, Vec::new(), 64);
            }
        }
        // 12 deterministic PRNG pairs per binary op
        for i in 0..12 {
            let a = rng.next_u32();
            let b = if i < 2 {
                edges[(op_idx + i) % edges.len()]
            } else {
                rng.next_u32()
            };
            let mut ops = vec![OP_LOCAL_GET, 0];
            push_i32_const(&mut ops, b);
            ops.push(opcode);
            let wasm = build_check_i32(1, 0, &ops);
            builder.push(
                format!("sym_{op:?}_prng_{i}"),
                wasm,
                a.to_le_bytes().to_vec(),
                64,
            );
        }
    }

    // 22 cases for i32.eqz (10 edge values + 12 PRNG values)
    let eqz_op = SymbolicAluOp::I32Eqz.opcode_byte();
    for (i, &a) in edges.iter().enumerate() {
        let wasm = build_check_i32(1, 0, &[OP_LOCAL_GET, 0, eqz_op]);
        builder.push(
            format!("sym_I32Eqz_edge_{i}"),
            wasm,
            a.to_le_bytes().to_vec(),
            32,
        );
    }
    for i in 0..12 {
        let a = rng.next_u32();
        let mut ops = Vec::new();
        push_i32_const(&mut ops, a);
        ops.push(eqz_op);
        let wasm = build_check_i32(0, 0, &ops);
        builder.push(format!("sym_I32Eqz_prng_{i}"), wasm, Vec::new(), 32);
    }
    assert_eq!(builder.len(), 360);

    // 2. Trapping division and remainder ops: 4 ops * 30 = 120 cases.
    let div_ops: [(&str, u8); 4] = [
        ("i32.div_s", OP_I32_DIV_S),
        ("i32.div_u", OP_I32_DIV_U),
        ("i32.rem_s", OP_I32_REM_S),
        ("i32.rem_u", OP_I32_REM_U),
    ];
    let div_edge_pairs: [(u32, u32); 18] = [
        (0, 0),
        (1, 0),
        (0xffff_ffff, 0),
        (0x8000_0000, 0),
        (0x7fff_ffff, 0),
        (0x8000_0000, 0xffff_ffff), // i32::MIN / -1 -> IntOverflow; i32::MIN % -1 -> 0
        (0x8000_0000, 1),
        (0x8000_0000, 2),
        (0x8000_0000, 0xffff_fffe),
        (0x7fff_ffff, 0xffff_ffff),
        (0x7fff_ffff, 3),
        ((-7i32) as u32, 2),
        (7, (-2i32) as u32),
        ((-7i32) as u32, (-2i32) as u32),
        (100, 7),
        (0xffff_ffff, 2),
        (0xffff_ffff, 0xffff_ffff),
        (0, 0xffff_ffff),
    ];
    for &(name, opcode) in &div_ops {
        for (i, &(a, b)) in div_edge_pairs.iter().enumerate() {
            let mut ops = vec![OP_LOCAL_GET, 0];
            push_i32_const(&mut ops, b);
            ops.push(opcode);
            let wasm = build_check_i32(1, 0, &ops);
            builder.push(
                format!("{name}_edge_{i}"),
                wasm,
                a.to_le_bytes().to_vec(),
                64,
            );
        }
        for i in 0..12 {
            let a = rng.next_u32();
            let b = if i == 0 { 0 } else { rng.next_u32() };
            let mut ops = Vec::new();
            push_i32_const(&mut ops, a);
            push_i32_const(&mut ops, b);
            ops.push(opcode);
            let wasm = build_check_i32(0, 0, &ops);
            builder.push(format!("{name}_prng_{i}"), wasm, Vec::new(), 64);
        }
    }
    assert_eq!(builder.len(), 480);

    // 3. Multi-op expression DAGs, locals, drop, select, nop, void returns, exports, traps: 140 cases.
    // 3a. 60 multi-op DAGs with local.get/set/tee, drop, select, nop.
    for i in 0..60u32 {
        let x = if (i as usize) < edges.len() {
            edges[i as usize]
        } else {
            rng.next_u32()
        };
        let c1 = rng.next_u32();
        let c2 = rng.next_u32();
        let c3 = (rng.next_u32() & 15) + 1;
        let mut ops = Vec::new();
        ops.push(OP_NOP);
        // local 1 = (x ^ c1) + c2
        ops.extend_from_slice(&[OP_LOCAL_GET, 0]);
        push_i32_const(&mut ops, c1);
        ops.push(SymbolicAluOp::I32Xor.opcode_byte());
        push_i32_const(&mut ops, c2);
        ops.push(SymbolicAluOp::I32Add.opcode_byte());
        ops.extend_from_slice(&[OP_LOCAL_TEE, 1]);
        // local 2 = (local 1 << c3) | (local 1 >>u c3), drop a spare const
        push_i32_const(&mut ops, c3);
        ops.push(SymbolicAluOp::I32Shl.opcode_byte());
        ops.extend_from_slice(&[OP_LOCAL_GET, 1]);
        push_i32_const(&mut ops, c3);
        ops.push(SymbolicAluOp::I32ShrU.opcode_byte());
        ops.push(SymbolicAluOp::I32Or.opcode_byte());
        ops.extend_from_slice(&[OP_LOCAL_SET, 2]);
        push_i32_const(&mut ops, 0x1337);
        ops.push(OP_DROP);
        // select(local 1, local 2, (x & 1))
        ops.extend_from_slice(&[OP_LOCAL_GET, 1, OP_LOCAL_GET, 2, OP_LOCAL_GET, 0]);
        push_i32_const(&mut ops, 1);
        ops.push(SymbolicAluOp::I32And.opcode_byte());
        ops.push(OP_SELECT);
        // combine with local 2 * 3
        ops.extend_from_slice(&[OP_LOCAL_GET, 2]);
        push_i32_const(&mut ops, 3);
        ops.push(SymbolicAluOp::I32Mul.opcode_byte());
        ops.push(SymbolicAluOp::I32Sub.opcode_byte());
        let wasm = build_check_i32(1, 2, &ops);
        builder.push(
            format!("dag_locals_select_{i}"),
            wasm,
            x.to_le_bytes().to_vec(),
            256,
        );
    }

    // 3b. 40 select edge cases + local.tee chaining + multi-local zero initialization checks.
    for i in 0..40u32 {
        let v1 = rng.next_u32();
        let v2 = rng.next_u32();
        let cond = if i < 10 {
            edges[i as usize]
        } else {
            rng.next_u32()
        };
        let mut ops = Vec::new();
        // Verify declared local 1 starts at 0 by adding it to v1
        push_i32_const(&mut ops, v1);
        ops.extend_from_slice(&[OP_LOCAL_GET, 1, SymbolicAluOp::I32Add.opcode_byte()]);
        push_i32_const(&mut ops, v2);
        ops.extend_from_slice(&[OP_LOCAL_GET, 0, OP_SELECT, OP_LOCAL_TEE, 2, OP_LOCAL_GET, 2]);
        ops.push(SymbolicAluOp::I32Xor.opcode_byte());
        ops.extend_from_slice(&[OP_LOCAL_GET, 2, SymbolicAluOp::I32Or.opcode_byte()]);
        let wasm = build_check_i32(1, 3, &ops);
        builder.push(
            format!("select_zero_locals_{i}"),
            wasm,
            cond.to_le_bytes().to_vec(),
            128,
        );
    }

    // 3c. 20 void functions + export name resolution ("check", "run", "search", "entry") + custom sections.
    let export_names = ["check", "run", "search", "custom_entry"];
    for i in 0..20usize {
        let name = export_names[i % export_names.len()];
        let custom = i % 2 == 1;
        let has_res = i % 3 != 0;
        let mut ops = vec![OP_LOCAL_GET, 0];
        push_i32_const(&mut ops, (i as u32).wrapping_mul(17).wrapping_add(5));
        ops.push(SymbolicAluOp::I32Add.opcode_byte());
        if !has_res {
            ops.extend_from_slice(&[OP_LOCAL_SET, 1]);
        }
        let wasm = build_single_func_module(Some(name), 1, has_res, 1, &ops, custom);
        let inp = ((i as u32) * 101).to_le_bytes().to_vec();
        builder.push(format!("export_void_custom_{i}"), wasm, inp, 64);
    }

    // 3d. 20 entry/stack/type trap cases (BadFunc, TypeMismatch, StackUnderflow).
    for i in 0..5u32 {
        // No exports -> BadFunc (fuel_used = 0)
        let wasm = build_single_func_module(None, 0, false, 0, &[OP_NOP], i % 2 == 1);
        builder.push(format!("trap_bad_func_{i}"), wasm, Vec::new(), u64::from(i * 10));
    }
    for i in 0..5u32 {
        // Param mismatch (expects 1 param, receives 0-byte or 3-byte input) -> TypeMismatch (fuel_used = 0)
        let wasm = build_check_i32(1, 0, &[OP_LOCAL_GET, 0]);
        let bad_inp = vec![0xaa; (i as usize) % 3];
        builder.push(
            format!("trap_entry_type_mismatch_{i}"),
            wasm,
            bad_inp,
            u64::from(i + 5),
        );
    }
    for i in 0..5u32 {
        // StackUnderflow in unary/binary/drop/select/local.set
        let bad_ops: &[u8] = match i {
            0 => &[OP_DROP],
            1 => &[SymbolicAluOp::I32Eqz.opcode_byte()],
            2 => &[OP_I32_CONST, 1, SymbolicAluOp::I32Add.opcode_byte()],
            3 => &[OP_I32_CONST, 1, OP_I32_CONST, 2, OP_SELECT],
            _ => &[OP_LOCAL_SET, 0],
        };
        let wasm = build_check_i32(0, 1, bad_ops);
        builder.push(format!("trap_stack_underflow_{i}"), wasm, Vec::new(), 64);
    }
    for i in 0..5u32 {
        // Block end TypeMismatch (too many values left on stack) or StackUnderflow (missing return val)
        let (has_res, bad_ops): (bool, &[u8]) = match i {
            0 => (true, &[OP_NOP]),
            1 => (false, &[OP_I32_CONST, 7]),
            2 => (true, &[OP_I32_CONST, 1, OP_I32_CONST, 2]),
            3 => (false, &[OP_BLOCK, WASM_VOID, OP_I32_CONST, 3, OP_END]),
            _ => (true, &[OP_BLOCK, WASM_I32, OP_NOP, OP_END]),
        };
        let wasm = build_single_func_module(Some("check"), 0, has_res, 0, bad_ops, false);
        builder.push(format!("trap_block_end_{i}"), wasm, Vec::new(), 64);
    }
    assert_eq!(builder.len(), 620);

    // 4. Structured control flow: 180 cases.
    // 4a. 40 iterative sum loops: sum_{k=1}^{n} k (using loop, local.tee, br_if, block).
    let sum_loop_wasm = {
        // param 0 = n, local 1 = acc, local 2 = i
        let mut ops = Vec::new();
        ops.extend_from_slice(&[OP_BLOCK, WASM_VOID, OP_LOOP, WASM_VOID]);
        // if i >=u n => br 1 (break block)
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            2,
            OP_LOCAL_GET,
            0,
            SymbolicAluOp::I32GeU.opcode_byte(),
            OP_BR_IF,
            1,
        ]);
        // i = i + 1; acc = acc + i
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            2,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_LOCAL_TEE,
            2,
            OP_LOCAL_GET,
            1,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_LOCAL_SET,
            1,
            OP_BR,
            0,
            OP_END,
            OP_END,
            OP_LOCAL_GET,
            1,
        ]);
        build_check_i32(1, 2, &ops)
    };
    for n in 0..40u32 {
        builder.push(
            format!("ctrl_sum_loop_{n}"),
            sum_loop_wasm.clone(),
            n.to_le_bytes().to_vec(),
            10_000,
        );
    }

    // 4b. 35 Euclidean GCD loops: gcd(input, b) using loop + if/else + i32.rem_u + br.
    for i in 0..35u32 {
        let a = if i == 0 { 0 } else { (rng.next_u32() % 50_000) + 1 };
        let b = if i == 1 { 0 } else { (rng.next_u32() % 50_000) + 1 };
        // param 0 = a, local 1 = b, local 2 = tmp
        let mut ops = Vec::new();
        push_i32_const(&mut ops, b);
        ops.extend_from_slice(&[OP_LOCAL_SET, 1]);
        ops.extend_from_slice(&[OP_BLOCK, WASM_VOID, OP_LOOP, WASM_VOID]);
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            1,
            SymbolicAluOp::I32Eqz.opcode_byte(),
            OP_BR_IF,
            1,
            OP_LOCAL_GET,
            0,
            OP_LOCAL_GET,
            1,
            OP_I32_REM_U,
            OP_LOCAL_SET,
            2,
            OP_LOCAL_GET,
            1,
            OP_LOCAL_SET,
            0,
            OP_LOCAL_GET,
            2,
            OP_LOCAL_SET,
            1,
            OP_BR,
            0,
            OP_END,
            OP_END,
            OP_LOCAL_GET,
            0,
        ]);
        let wasm = build_check_i32(1, 2, &ops);
        builder.push(
            format!("ctrl_gcd_{i}"),
            wasm,
            a.to_le_bytes().to_vec(),
            10_000,
        );
    }

    // 4c. 35 if/else (result i32) and if-without-else (void) branching cases.
    let if_else_wasm = {
        // param 0 = x; local 1 = bonus
        let mut ops = Vec::new();
        // void if without else: if (x & 2) { local 1 = 100 }
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            2,
            SymbolicAluOp::I32And.opcode_byte(),
            OP_IF,
            WASM_VOID,
        ]);
        push_i32_const(&mut ops, 100);
        ops.extend_from_slice(&[OP_LOCAL_SET, 1, OP_END]);
        // value if/else: if (x & 1) { x * 3 + 1 } else { x >>u 1 }
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32And.opcode_byte(),
            OP_IF,
            WASM_I32,
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            3,
            SymbolicAluOp::I32Mul.opcode_byte(),
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_ELSE,
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32ShrU.opcode_byte(),
            OP_END,
            OP_LOCAL_GET,
            1,
            SymbolicAluOp::I32Add.opcode_byte(),
        ]);
        build_check_i32(1, 1, &ops)
    };
    for i in 0..35u32 {
        let x = if (i as usize) < edges.len() {
            edges[i as usize]
        } else {
            rng.next_u32()
        };
        builder.push(
            format!("ctrl_if_else_{i}"),
            if_else_wasm.clone(),
            x.to_le_bytes().to_vec(),
            256,
        );
    }

    // 4d. 35 nested block value-unwinding, multi-depth `br`, and early `return`.
    let nested_br_wasm = {
        // param 0 = selector (mod 4)
        let mut ops = Vec::new();
        ops.extend_from_slice(&[
            OP_BLOCK,
            WASM_I32,
            OP_BLOCK,
            WASM_I32,
            // case 0: early return 111 with junk on stack
            OP_I32_CONST,
            99, // junk to unwind
            OP_LOCAL_GET,
            0,
            SymbolicAluOp::I32Eqz.opcode_byte(),
            OP_IF,
            WASM_VOID,
        ]);
        push_i32_const(&mut ops, 111);
        ops.extend_from_slice(&[OP_RETURN, OP_END]);
        // case 1: br 0 with value 222 (unwinds junk 99)
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32Eq.opcode_byte(),
            OP_IF,
            WASM_VOID,
        ]);
        push_i32_const(&mut ops, 222);
        ops.extend_from_slice(&[OP_BR, 1, OP_END]); // depth 1 = inner block
        // case 2: br 2 (outer block) with value 333
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            2,
            SymbolicAluOp::I32Eq.opcode_byte(),
            OP_IF,
            WASM_VOID,
        ]);
        push_i32_const(&mut ops, 333);
        ops.extend_from_slice(&[OP_BR, 2, OP_END]); // depth 2 = outer block
        // case 3: br 3 (function label) with value 444
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            3,
            SymbolicAluOp::I32Eq.opcode_byte(),
            OP_IF,
            WASM_VOID,
        ]);
        push_i32_const(&mut ops, 444);
        ops.extend_from_slice(&[OP_BR, 3, OP_END]);
        // default: fallthrough inner block (drop junk 99, push x ^ 0x55)
        ops.extend_from_slice(&[OP_DROP, OP_LOCAL_GET, 0]);
        push_i32_const(&mut ops, 0x55);
        ops.extend_from_slice(&[
            SymbolicAluOp::I32Xor.opcode_byte(),
            OP_END,
            OP_I32_CONST,
            10,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_END,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32Add.opcode_byte(),
        ]);
        build_check_i32(1, 0, &ops)
    };
    for i in 0..35u32 {
        let sel = if i < 10 { i } else { rng.next_u32() };
        builder.push(
            format!("ctrl_nested_br_{i}"),
            nested_br_wasm.clone(),
            sel.to_le_bytes().to_vec(),
            256,
        );
    }

    // 4e. 35 Collatz step-counter + conditional `unreachable` traps.
    let collatz_or_trap_wasm = {
        // param 0 = n; if n == 0 -> unreachable; else count steps until n == 1 (local 1 = steps)
        let mut ops = Vec::new();
        ops.extend_from_slice(&[
            OP_LOCAL_GET,
            0,
            SymbolicAluOp::I32Eqz.opcode_byte(),
            OP_IF,
            WASM_VOID,
            OP_UNREACHABLE,
            OP_END,
            OP_BLOCK,
            WASM_VOID,
            OP_LOOP,
            WASM_VOID,
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32Eq.opcode_byte(),
            OP_BR_IF,
            1,
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32And.opcode_byte(),
            OP_IF,
            WASM_VOID,
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            3,
            SymbolicAluOp::I32Mul.opcode_byte(),
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_LOCAL_SET,
            0,
            OP_ELSE,
            OP_LOCAL_GET,
            0,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32ShrU.opcode_byte(),
            OP_LOCAL_SET,
            0,
            OP_END,
            OP_LOCAL_GET,
            1,
            OP_I32_CONST,
            1,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_LOCAL_SET,
            1,
            OP_BR,
            0,
            OP_END,
            OP_END,
            OP_LOCAL_GET,
            1,
        ]);
        build_check_i32(1, 1, &ops)
    };
    for n in 0..35u32 {
        builder.push(
            format!("ctrl_collatz_or_trap_{n}"),
            collatz_or_trap_wasm.clone(),
            n.to_le_bytes().to_vec(),
            10_000,
        );
    }
    assert_eq!(builder.len(), 800);

    // 5. Exact fuel boundary sweeps: 50 distinct (wasm, input) programs * 4 fuel points = 200 cases.
    // Fuel points: 0, exact - 1, exact, exact + 100 (or exact + 101 if collision with earlier fuel).
    let mut fuel_targets: Vec<(String, Vec<u8>, Vec<u8>)> = Vec::with_capacity(50);

    // Minimal 1-instruction void function (only `End`, exact = 1)
    fuel_targets.push((
        "fuel_empty_void".to_string(),
        build_single_func_module(Some("check"), 0, false, 0, &[], false),
        Vec::new(),
    ));
    // Direct unreachable (exact = 1)
    fuel_targets.push((
        "fuel_unreachable".to_string(),
        build_check_i32(0, 0, &[OP_UNREACHABLE]),
        Vec::new(),
    ));
    // Single i32.const (exact = 2: const + end)
    fuel_targets.push((
        "fuel_const_only".to_string(),
        build_check_i32(0, 0, &[OP_I32_CONST, 42]),
        Vec::new(),
    ));
    // Loops with different iteration counts (distinct fuel boundaries!)
    for k in [1u32, 2, 3, 4, 5, 7, 10, 15, 25, 40] {
        fuel_targets.push((
            format!("fuel_sum_{k}"),
            sum_loop_wasm.clone(),
            k.to_le_bytes().to_vec(),
        ));
    }
    // Nested branches (all 5 paths)
    for sel in 0..5u32 {
        fuel_targets.push((
            format!("fuel_nested_br_{sel}"),
            nested_br_wasm.clone(),
            sel.to_le_bytes().to_vec(),
        ));
    }
    // If/else paths (0, 1, 2, 3)
    for sel in 0..4u32 {
        fuel_targets.push((
            format!("fuel_if_else_{sel}"),
            if_else_wasm.clone(),
            sel.to_le_bytes().to_vec(),
        ));
    }
    // Collatz paths (including 0 -> unreachable, 1 -> immediate exit, 6, 7, 9, 11, 27)
    for n in [0u32, 1, 2, 3, 6, 7, 9, 11, 14, 27] {
        fuel_targets.push((
            format!("fuel_collatz_{n}"),
            collatz_or_trap_wasm.clone(),
            n.to_le_bytes().to_vec(),
        ));
    }
    // Div/rem trap & ok exact fuel boundaries + ALU chains (fill to 50 targets)
    let extra_targets: [(u8, u32, u32); 18] = [
        (OP_I32_DIV_S, 0x8000_0000, 0xffff_ffff),
        (OP_I32_REM_S, 0x8000_0000, 0xffff_ffff),
        (OP_I32_DIV_U, 99, 0),
        (OP_I32_REM_U, 99, 0),
        (SymbolicAluOp::I32Add.opcode_byte(), 123, 456),
        (SymbolicAluOp::I32Sub.opcode_byte(), 123, 456),
        (SymbolicAluOp::I32Mul.opcode_byte(), 123, 456),
        (SymbolicAluOp::I32Xor.opcode_byte(), 123, 456),
        (SymbolicAluOp::I32And.opcode_byte(), 123, 456),
        (SymbolicAluOp::I32Or.opcode_byte(), 123, 456),
        (SymbolicAluOp::I32Shl.opcode_byte(), 123, 7),
        (SymbolicAluOp::I32ShrU.opcode_byte(), 0xf000_0000, 4),
        (SymbolicAluOp::I32Eq.opcode_byte(), 77, 77),
        (SymbolicAluOp::I32Ne.opcode_byte(), 77, 78),
        (SymbolicAluOp::I32LtU.opcode_byte(), 77, 78),
        (SymbolicAluOp::I32LeS.opcode_byte(), 0xffff_ffff, 0),
        (SymbolicAluOp::I32GeU.opcode_byte(), 0xffff_ffff, 0),
        (OP_I32_DIV_S, (-999i32) as u32, 13),
    ];
    for (idx, &(op, a, b)) in extra_targets.iter().enumerate() {
        let mut ops = vec![OP_NOP, OP_LOCAL_GET, 0];
        push_i32_const(&mut ops, b);
        ops.push(op);
        ops.push(OP_NOP);
        let wasm = build_check_i32(1, 0, &ops);
        fuel_targets.push((
            format!("fuel_op_{idx}"),
            wasm,
            a.to_le_bytes().to_vec(),
        ));
    }
    assert_eq!(fuel_targets.len(), 50);

    for (name, wasm, input) in fuel_targets {
        let module = parse_det_wasm(&wasm).expect("valid narrow wasm");
        let full = eval_module_bytes(&module, &input, 100_000);
        assert_ne!(
            full.outcome,
            VmOutcome::Trap(Trap::OutOfFuel),
            "fuel target {name} should terminate within 100_000 fuel"
        );
        let exact = full.fuel_used;
        assert!(exact >= 1, "every valid entry consumes at least 1 fuel");

        // 4 distinct fuel points: 0, exact - 1 (or 1 if exact == 1 -> use exact + 1), exact, exact + 100
        let f_zero = 0u64;
        let f_under = if exact > 1 { exact - 1 } else { exact + 1 };
        let f_exact = exact;
        let mut f_over = exact + 100;
        // Avoid colliding with any earlier case's fuel for the same (wasm, input)
        assert!(
            !builder.contains(&wasm, &input, f_exact),
            "fuel target {name} collided on exact fuel {f_exact}"
        );
        while builder.contains(&wasm, &input, f_over) {
            f_over += 1;
        }

        // Verify fuel boundary invariants directly on Rust side too
        let r0 = eval_module_bytes(&module, &input, f_zero);
        assert_eq!(r0.outcome, VmOutcome::Trap(Trap::OutOfFuel));
        assert_eq!(r0.fuel_used, 0);
        if exact > 1 {
            let ru = eval_module_bytes(&module, &input, exact - 1);
            assert_eq!(ru.outcome, VmOutcome::Trap(Trap::OutOfFuel));
            assert_eq!(ru.fuel_used, exact - 1);
        }
        let re = eval_module_bytes(&module, &input, exact);
        assert_eq!(re.outcome, full.outcome);
        assert_eq!(re.fuel_used, exact);
        let ro = eval_module_bytes(&module, &input, f_over);
        assert_eq!(ro.outcome, full.outcome);
        assert_eq!(ro.fuel_used, exact);

        builder.push(format!("{name}_f0"), wasm.clone(), input.clone(), f_zero);
        builder.push(format!("{name}_funder"), wasm.clone(), input.clone(), f_under);
        builder.push(format!("{name}_fexact"), wasm.clone(), input.clone(), f_exact);
        builder.push(format!("{name}_fover"), wasm, input, f_over);
    }

    assert_eq!(builder.len(), 1000, "must generate exactly 1,000 distinct cases");
    builder.cases
}

#[test]
fn lean_vs_rust_1000_case_differential_conformance() {
    let cli = ensure_conformance_cli();
    let cases = generate_1000_cases();
    assert_eq!(cases.len(), 1000);

    // Ensure every single one of the 1,000 cases parses cleanly in Rust (real VM execution, not rejections).
    for (idx, c) in cases.iter().enumerate() {
        assert!(
            parse_det_wasm(&c.wasm).is_ok(),
            "case #{idx} ({}) failed Rust parse_det_wasm",
            c.label
        );
    }

    let lean_lines = run_lean_batch(&cli, &cases);
    assert_eq!(lean_lines.len(), 1000);
    for (idx, line) in lean_lines.iter().enumerate() {
        assert!(
            !line.starts_with("ERR "),
            "case #{idx} ({}) failed Lean decodeNarrowWasm: {line}",
            cases[idx].label
        );
    }

    if let Err(msg) = compare_batch(&cases, &lean_lines) {
        panic!("differential conformance failed: {msg}");
    }

    let (mut ok_i32, mut ok_none, mut traps, mut total_fuel) = (0usize, 0usize, 0usize, 0u64);
    for line in &lean_lines {
        let mut parts = line.split_whitespace();
        match parts.next() {
            Some("OK_I32") => {
                ok_i32 += 1;
                let _val = parts.next();
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            Some("OK_NONE") => {
                ok_none += 1;
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            Some("TRAP") => {
                traps += 1;
                let _tag = parts.next();
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            other => panic!("unexpected Lean output tag: {other:?} in `{line}`"),
        }
    }
    eprintln!(
        "PASS: 1,000 / 1,000 Lean-vs-Rust DetWasm differential conformance cases matched identically (OK_I32={ok_i32}, OK_NONE={ok_none}, TRAP={traps}, total_fuel={total_fuel})."
    );
    assert_eq!(ok_i32 + ok_none + traps, 1000);
    assert!(ok_i32 > 700 && ok_none > 0 && traps > 100 && total_fuel > 10_000);
}

#[test]
fn negative_differential_catches_opcode_mutation_and_response_flip() {
    let cli = ensure_conformance_cli();
    let mut ops = vec![OP_LOCAL_GET, 0];
    push_i32_const(&mut ops, 7);
    ops.push(SymbolicAluOp::I32Add.opcode_byte());
    let wasm_add = build_check_i32(1, 0, &ops);

    let orig_case = ConformanceCase {
        label: "neg_add_base".to_string(),
        wasm: wasm_add.clone(),
        input: 40u32.to_le_bytes().to_vec(),
        fuel: 32,
    };
    let lean_lines = run_lean_batch(&cli, std::slice::from_ref(&orig_case));
    assert_eq!(lean_lines, vec!["OK_I32 47 4".to_string()]);
    assert!(compare_batch(std::slice::from_ref(&orig_case), &lean_lines).is_ok());

    // 1. Mutate 1 opcode byte (i32.add 0x6a -> i32.sub 0x6b) in the Rust-side binary.
    let mut mutated_wasm = wasm_add;
    let op_pos = mutated_wasm
        .iter()
        .rposition(|&b| b == SymbolicAluOp::I32Add.opcode_byte())
        .expect("locate i32.add opcode byte");
    mutated_wasm[op_pos] = SymbolicAluOp::I32Sub.opcode_byte();
    let mutated_case = ConformanceCase {
        label: "neg_mutated_opcode".to_string(),
        wasm: mutated_wasm,
        input: orig_case.input.clone(),
        fuel: orig_case.fuel,
    };
    let err_opcode = compare_batch(&[mutated_case], &lean_lines)
        .expect_err("comparator must reject mutated opcode");
    assert!(
        err_opcode.contains("OK_I32 33 4") && err_opcode.contains("OK_I32 47 4"),
        "unexpected opcode mismatch message: {err_opcode}"
    );

    // 2. Flip 1 Lean response's fuel_used (4 -> 5) while keeping outcome identical.
    let bad_fuel = vec!["OK_I32 47 5".to_string()];
    let err_fuel = compare_batch(std::slice::from_ref(&orig_case), &bad_fuel)
        .expect_err("comparator must reject fuel_used mismatch");
    assert!(
        err_fuel.contains("OK_I32 47 4") && err_fuel.contains("OK_I32 47 5"),
        "unexpected fuel mismatch message: {err_fuel}"
    );

    // 3. Flip 1 Lean response's outcome value (47 -> 48) while keeping fuel identical.
    let bad_val = vec!["OK_I32 48 4".to_string()];
    let err_val = compare_batch(&[orig_case], &bad_val)
        .expect_err("comparator must reject outcome value mismatch");
    assert!(
        err_val.contains("OK_I32 47 4") && err_val.contains("OK_I32 48 4"),
        "unexpected value mismatch message: {err_val}"
    );
}

const OP_I32_LOAD: u8 = 0x28;
const OP_I32_LOAD8_S: u8 = 0x2c;
const OP_I32_LOAD8_U: u8 = 0x2d;
const OP_I32_LOAD16_S: u8 = 0x2e;
const OP_I32_LOAD16_U: u8 = 0x2f;
const OP_I32_STORE: u8 = 0x36;
const OP_I32_STORE8: u8 = 0x3a;
const OP_I32_STORE16: u8 = 0x3b;
const OP_MEM_SIZE: u8 = 0x3f;
const OP_MEM_GROW: u8 = 0x40;
const OP_I32_LT_S: u8 = 0x48;
const OP_I32_GT_S: u8 = 0x4a;
const OP_I32_GT_U: u8 = 0x4b;
const OP_I32_LE_U: u8 = 0x4d;
const OP_I32_GE_S: u8 = 0x4e;
const OP_I32_SHR_S: u8 = 0x75;

fn push_memarg(out: &mut Vec<u8>, align: u32, offset: u32) {
    push_u32_leb(out, align);
    push_u32_leb(out, offset);
}

fn push_mem_copy(out: &mut Vec<u8>) {
    out.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]);
}

fn push_mem_fill(out: &mut Vec<u8>) {
    out.extend_from_slice(&[0xfc, 0x0b, 0x00]);
}

fn build_mem_module(
    param_count: u32,
    has_result: bool,
    extra_i32_locals: u32,
    mem_min: u32,
    mem_max: Option<u32>,
    export_mem: bool,
    body_ops: &[u8],
    data_segments: &[(u32, &[u8])],
) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();

    let mut type_sec = vec![1, 0x60];
    push_u32_leb(&mut type_sec, param_count);
    type_sec.extend(std::iter::repeat_n(WASM_I32, param_count as usize));
    if has_result {
        type_sec.push(1);
        type_sec.push(WASM_I32);
    } else {
        type_sec.push(0);
    }
    push_section(&mut m, 1, &type_sec);

    push_section(&mut m, 3, &[1, 0]);

    let mut mem_sec = vec![1];
    match mem_max {
        None => {
            mem_sec.push(0x00);
            push_u32_leb(&mut mem_sec, mem_min);
        }
        Some(max) => {
            mem_sec.push(0x01);
            push_u32_leb(&mut mem_sec, mem_min);
            push_u32_leb(&mut mem_sec, max);
        }
    }
    push_section(&mut m, 5, &mem_sec);

    let mut exp = Vec::new();
    push_u32_leb(&mut exp, if export_mem { 2 } else { 1 });
    push_u32_leb(&mut exp, 5);
    exp.extend_from_slice(b"check");
    exp.push(0x00);
    exp.push(0);
    if export_mem {
        push_u32_leb(&mut exp, 6);
        exp.extend_from_slice(b"memory");
        exp.push(0x02);
        exp.push(0);
    }
    push_section(&mut m, 7, &exp);

    let mut body = Vec::new();
    if extra_i32_locals == 0 {
        body.push(0);
    } else {
        body.push(1);
        push_u32_leb(&mut body, extra_i32_locals);
        body.push(WASM_I32);
    }
    body.extend_from_slice(body_ops);
    body.push(OP_END);

    let mut code = vec![1];
    push_u32_leb(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    push_section(&mut m, 10, &code);

    if !data_segments.is_empty() {
        let mut data = Vec::new();
        push_u32_leb(&mut data, data_segments.len() as u32);
        for &(offset, seg_bytes) in data_segments {
            push_u32_leb(&mut data, 0);
            push_i32_const(&mut data, offset);
            data.push(OP_END);
            push_u32_leb(&mut data, seg_bytes.len() as u32);
            data.extend_from_slice(seg_bytes);
        }
        push_section(&mut m, 11, &data);
    }

    m
}

fn run_lean_batch_with_prefix(
    cli_path: &Path,
    cases: &[ConformanceCase],
    prefix: Option<&str>,
) -> Vec<String> {
    let mut payload = String::with_capacity(cases.len() * 140);
    for c in cases {
        if let Some(p) = prefix {
            payload.push_str(p);
            payload.push(' ');
        }
        payload.push_str(&to_hex_lower(&c.wasm));
        payload.push(' ');
        payload.push_str(&to_hex_lower(&c.input));
        payload.push(' ');
        payload.push_str(&c.fuel.to_string());
        payload.push('\n');
    }

    let mut child = Command::new(cli_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn Lean conformance_cli");

    {
        let mut stdin = child.stdin.take().expect("open stdin");
        stdin
            .write_all(payload.as_bytes())
            .expect("write batch to conformance_cli");
    }

    let output = child.wait_with_output().expect("wait for conformance_cli");
    assert!(
        output.status.success(),
        "conformance_cli exited with {}:\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .expect("utf8 stdout")
        .lines()
        .map(str::to_owned)
        .collect()
}

fn generate_wasm_mem_cases() -> Vec<ConformanceCase> {
    let mut rng = SplitMix64::new(0x5752_454c_4150_5212);
    let mut builder = CaseBuilder::new();

    // 1. Load & store instructions (i32, 8s, 8u, 16s, 16u, store, store8, store16) + memarg offsets.
    let load_ops = [
        ("load32", OP_I32_LOAD, 2u32, 0u32),
        ("load32_off4", OP_I32_LOAD, 0u32, 4u32),
        ("load8s", OP_I32_LOAD8_S, 0u32, 1u32),
        ("load8u", OP_I32_LOAD8_U, 0u32, 1u32),
        ("load16s", OP_I32_LOAD16_S, 1u32, 2u32),
        ("load16u", OP_I32_LOAD16_U, 1u32, 2u32),
    ];
    let sample_inputs: [Vec<u8>; 4] = [
        vec![0x7f, 0x80, 0xff, 0x00, 0x12, 0x34, 0x56, 0x78],
        vec![0x01, 0x7f, 0x00, 0x80, 0xfe, 0xff, 0x80, 0x7f],
        vec![0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe, 0xba, 0xbe],
        vec![0x00, 0xff, 0x80, 0x7f, 0xff, 0xff, 0xff, 0xff],
    ];
    for (name, op, align, off) in load_ops {
        let mut ops = vec![OP_LOCAL_GET, 0, op];
        push_memarg(&mut ops, align, off);
        let wasm = build_mem_module(2, true, 0, 1, Some(2), true, &ops, &[]);
        for (i, inp) in sample_inputs.iter().enumerate() {
            builder.push(format!("mem_{name}_{i}"), wasm.clone(), inp.clone(), 128);
        }
    }

    // Store32 / Store8 / Store16 round-trip with read-back.
    {
        let mut ops = Vec::new();
        // store32 at 256: 0xdead_beef
        push_i32_const(&mut ops, 256);
        push_i32_const(&mut ops, 0xdead_beef);
        ops.push(OP_I32_STORE);
        push_memarg(&mut ops, 2, 0);
        // overwrite byte at 257 with 0x55
        push_i32_const(&mut ops, 256);
        push_i32_const(&mut ops, 0x1234_0055);
        ops.push(OP_I32_STORE8);
        push_memarg(&mut ops, 0, 1);
        // overwrite u16 at 258 with 0x99aa
        push_i32_const(&mut ops, 256);
        push_i32_const(&mut ops, 0x7777_99aa);
        ops.push(OP_I32_STORE16);
        push_memarg(&mut ops, 1, 2);
        // load32 back at 256
        push_i32_const(&mut ops, 256);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 2, 0);
        let wasm = build_mem_module(2, true, 0, 1, Some(1), false, &ops, &[]);
        builder.push("mem_store_roundtrip".to_string(), wasm, vec![1, 2, 3, 4], 128);
    }

    // 2. Section 11 active data segments (multiple segments, overlapping segments, input overwrite at 0).
    {
        let mut ops = Vec::new();
        // load32(0) ^ load32(4) ^ load32(1024)
        push_i32_const(&mut ops, 0);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 2, 0);
        push_i32_const(&mut ops, 4);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 2, 0);
        ops.push(SymbolicAluOp::I32Xor.opcode_byte());
        push_i32_const(&mut ops, 1024);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 2, 0);
        ops.push(SymbolicAluOp::I32Xor.opcode_byte());
        let segs: [(u32, &[u8]); 3] = [
            (0, &[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]),
            (2, &[0xaa, 0xbb]),
            (1024, &[0xfe, 0xca, 0xef, 0xbe]),
        ];
        let wasm = build_mem_module(2, true, 0, 1, Some(2), true, &ops, &segs);
        builder.push("mem_data_seg_empty_input".to_string(), wasm.clone(), Vec::new(), 128);
        builder.push(
            "mem_data_seg_partial_overwrite".to_string(),
            wasm,
            vec![0x99, 0x88, 0x77],
            128,
        );
    }

    // 3. memory.size & memory.grow (success, delta=0, exceeds max, u32 overflow, grow from 0 pages).
    {
        let mut ops = Vec::new();
        // s0 = memory.size (1)
        ops.extend_from_slice(&[OP_MEM_SIZE, 0x00, OP_LOCAL_SET, 2]);
        // g1 = memory.grow(1) -> returns 1, now 2 pages
        push_i32_const(&mut ops, 1);
        ops.extend_from_slice(&[OP_MEM_GROW, 0x00, OP_LOCAL_SET, 3]);
        // write & read at offset 65536 (page 1)
        push_i32_const(&mut ops, 65536);
        push_i32_const(&mut ops, 0x1357_2468);
        ops.push(OP_I32_STORE);
        push_memarg(&mut ops, 2, 0);
        // g2 = memory.grow(0) -> returns 2
        push_i32_const(&mut ops, 0);
        ops.extend_from_slice(&[OP_MEM_GROW, 0x00, OP_DROP]);
        // g3 = memory.grow(1) -> exceeds max=2 -> returns -1 (0xffff_ffff)
        push_i32_const(&mut ops, 1);
        ops.extend_from_slice(&[OP_MEM_GROW, 0x00, OP_LOCAL_SET, 4]);
        // g4 = memory.grow(0xffff_ffff) -> u32 overflow -> returns -1
        push_i32_const(&mut ops, 0xffff_ffff);
        ops.extend_from_slice(&[OP_MEM_GROW, 0x00, OP_LOCAL_SET, 5]);
        // return (s0 + g1 + memory.size) ^ g3 ^ g4 ^ load(65536)
        ops.extend_from_slice(&[
            OP_LOCAL_GET, 2,
            OP_LOCAL_GET, 3,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_MEM_SIZE, 0x00,
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_LOCAL_GET, 4,
            SymbolicAluOp::I32Xor.opcode_byte(),
            OP_LOCAL_GET, 5,
            SymbolicAluOp::I32Xor.opcode_byte(),
        ]);
        push_i32_const(&mut ops, 65536);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 2, 0);
        ops.push(SymbolicAluOp::I32Xor.opcode_byte());
        let wasm = build_mem_module(2, true, 4, 1, Some(2), true, &ops, &[]);
        builder.push("mem_size_grow_limits".to_string(), wasm, Vec::new(), 256);
    }
    // Grow from 0 pages to 1 page and write/read.
    {
        let mut ops = Vec::new();
        push_i32_const(&mut ops, 1);
        ops.extend_from_slice(&[OP_MEM_GROW, 0x00, OP_DROP]);
        push_i32_const(&mut ops, 0);
        push_i32_const(&mut ops, 424242);
        ops.push(OP_I32_STORE);
        push_memarg(&mut ops, 2, 0);
        push_i32_const(&mut ops, 0);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 2, 0);
        let wasm = build_mem_module(0, true, 0, 0, None, false, &ops, &[]);
        builder.push("mem_grow_from_zero".to_string(), wasm.clone(), Vec::new(), 128);
        // Non-empty input into mem_min=0 traps OutOfBounds at fuel=0!
        builder.push("mem_min0_nonempty_oob".to_string(), wasm, vec![1], 128);
    }

    // 4. OutOfBounds traps (load/store at boundary, u32 wraparound ea=0xffff_ffff+1, entry ABI mismatches).
    let oob_cases: [(&str, u32, u32, u8, u32); 6] = [
        ("oob_load32_end", 65533, 0, OP_I32_LOAD, 2),
        ("oob_load32_wrap", 0xffff_ffff, 1, OP_I32_LOAD, 0),
        ("oob_load8u_end", 65536, 0, OP_I32_LOAD8_U, 0),
        ("oob_load16s_end", 65535, 0, OP_I32_LOAD16_S, 0),
        ("ok_load32_last", 65532, 0, OP_I32_LOAD, 2),
        ("ok_load8u_last", 65535, 0, OP_I32_LOAD8_U, 0),
    ];
    for (name, base, off, op, align) in oob_cases {
        let mut ops = Vec::new();
        push_i32_const(&mut ops, base);
        ops.push(op);
        push_memarg(&mut ops, align, off);
        let wasm = build_mem_module(0, true, 0, 1, Some(1), false, &ops, &[]);
        builder.push(format!("mem_{name}"), wasm, Vec::new(), 64);
    }
    // Store OOB
    {
        let mut ops = Vec::new();
        push_i32_const(&mut ops, 65534);
        push_i32_const(&mut ops, 0x1234_5678);
        ops.push(OP_I32_STORE);
        push_memarg(&mut ops, 2, 0);
        push_i32_const(&mut ops, 0);
        let wasm = build_mem_module(0, true, 0, 1, Some(1), false, &ops, &[]);
        builder.push("mem_oob_store32".to_string(), wasm, Vec::new(), 64);
    }
    // Entry ABI: 1-param (len), 0-param (), 2-param (ptr, len), 3-param (TypeMismatch)
    {
        let w1 = build_mem_module(1, true, 0, 1, Some(1), false, &[OP_LOCAL_GET, 0], &[]);
        builder.push("mem_abi_1param".to_string(), w1, vec![1, 2, 3, 4, 5], 64);
        let w3 = build_mem_module(3, true, 0, 1, Some(1), false, &[OP_LOCAL_GET, 0], &[]);
        builder.push("mem_abi_3param_mismatch".to_string(), w3, vec![1, 2], 64);
    }

    // 5. Bulk memory.copy (non-overlapping, overlapping dst>src, overlapping dst<src, n=0 at end, OOB, bulk fuel boundaries!).
    let copy_configs: [(&str, u32, u32, u32, u32); 6] = [
        ("copy_disjoint", 0, 64, 16, 64),
        ("copy_overlap_fwd", 4, 2, 8, 2),
        ("copy_overlap_bwd", 2, 4, 8, 4),
        ("copy_zero_end", 65536, 65536, 0, 0),
        ("copy_oob_src", 65520, 0, 32, 0),
        ("copy_oob_dst", 0, 65520, 32, 0),
    ];
    let init_pattern: Vec<u8> = (0..32u8).map(|i| i.wrapping_mul(7).wrapping_add(1)).collect();
    for (name, src, dst, len, read_at) in copy_configs {
        let mut ops = Vec::new();
        push_i32_const(&mut ops, dst);
        push_i32_const(&mut ops, src);
        push_i32_const(&mut ops, len);
        push_mem_copy(&mut ops);
        push_i32_const(&mut ops, read_at);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 0, 0);
        let wasm = build_mem_module(2, true, 0, 1, Some(1), false, &ops, &[]);
        let parsed = parse_det_wasm(&wasm).expect("valid copy wasm");
        let full = eval_module_bytes(&parsed, &init_pattern, 10_000);
        let exact = full.fuel_used;
        builder.push(format!("mem_{name}_exact"), wasm.clone(), init_pattern.clone(), exact);
        if exact > 1 {
            builder.push(format!("mem_{name}_exact_m1"), wasm.clone(), init_pattern.clone(), exact - 1);
        }
        if len > 1 && exact > len as u64 + 1 {
            builder.push(
                format!("mem_{name}_pre_bulk"),
                wasm.clone(),
                init_pattern.clone(),
                exact - len as u64,
            );
        }
        builder.push(format!("mem_{name}_over"), wasm, init_pattern.clone(), exact + 50);
    }

    // 6. Bulk memory.fill (non-zero byte masking, n=0 at end, OOB, bulk fuel boundaries, OutOfFuel before OOB!).
    let fill_configs: [(&str, u32, u32, u32, u32); 5] = [
        ("fill_normal", 128, 0x1234_56ab, 32, 132),
        ("fill_zero_end", 65536, 0xff, 0, 0),
        ("fill_large_256", 256, 0x5a, 256, 508),
        ("fill_oob", 65500, 0xee, 64, 0),
        ("fill_oof_before_oob", 999_999, 0xcc, 500, 0),
    ];
    for (name, dst, val, len, read_at) in fill_configs {
        let mut ops = Vec::new();
        push_i32_const(&mut ops, dst);
        push_i32_const(&mut ops, val);
        push_i32_const(&mut ops, len);
        push_mem_fill(&mut ops);
        push_i32_const(&mut ops, read_at);
        ops.push(OP_I32_LOAD);
        push_memarg(&mut ops, 0, 0);
        let wasm = build_mem_module(0, true, 0, 1, Some(1), false, &ops, &[]);
        let parsed = parse_det_wasm(&wasm).expect("valid fill wasm");
        let full = eval_module_bytes(&parsed, &[], 10_000);
        let exact = full.fuel_used;
        builder.push(format!("mem_{name}_f0"), wasm.clone(), Vec::new(), 0);
        builder.push(format!("mem_{name}_exact"), wasm.clone(), Vec::new(), exact);
        if exact > 1 {
            builder.push(format!("mem_{name}_exact_m1"), wasm.clone(), Vec::new(), exact - 1);
        }
        if name == "fill_oof_before_oob" {
            // Budget 100 < 500: must trap OutOfFuel (fuel_used=100) BEFORE OutOfBounds!
            builder.push(format!("mem_{name}_budget100"), wasm.clone(), Vec::new(), 100);
        }
        builder.push(format!("mem_{name}_over"), wasm, Vec::new(), exact + 25);
    }

    // 7. Extra i32 ALU ops (lt_s, gt_s, gt_u, le_u, ge_s, shr_s) across signed/unsigned edge pairs.
    let extra_alu: [(&str, u8); 6] = [
        ("lt_s", OP_I32_LT_S),
        ("gt_s", OP_I32_GT_S),
        ("gt_u", OP_I32_GT_U),
        ("le_u", OP_I32_LE_U),
        ("ge_s", OP_I32_GE_S),
        ("shr_s", OP_I32_SHR_S),
    ];
    let signed_pairs: [(u32, u32); 10] = [
        (0, 0),
        (0, 1),
        (0xffff_ffff, 0),
        (0x8000_0000, 1),
        (0x8000_0000, 16),
        (0x8000_0000, 31),
        (0x8000_0000, 32),
        (0x7fff_ffff, 0x8000_0000),
        (0xffff_ffff, 16),
        (0x1234_5678, 33),
    ];
    for (name, op) in extra_alu {
        for (i, &(a, b)) in signed_pairs.iter().enumerate() {
            let mut ops = Vec::new();
            push_i32_const(&mut ops, 0);
            ops.push(OP_I32_LOAD);
            push_memarg(&mut ops, 2, 0);
            push_i32_const(&mut ops, 4);
            ops.push(OP_I32_LOAD);
            push_memarg(&mut ops, 2, 0);
            ops.push(op);
            let wasm = build_mem_module(2, true, 0, 1, Some(1), false, &ops, &[]);
            let mut inp = Vec::with_capacity(8);
            inp.extend_from_slice(&a.to_le_bytes());
            inp.extend_from_slice(&b.to_le_bytes());
            builder.push(format!("mem_alu_{name}_{i}"), wasm, inp, 64);
        }
    }

    // 8. Exact Q16 signed fixed-point multiply `(a * b) >> 16` in pure i32 wasm.mem.
    let q16_mul_wasm = {
        // Input: [a: i32, b: i32] at offset 0, 4.
        // Locals: 0=ptr, 1=len, 2=a, 3=b, 4=ah, 5=al, 6=bh, 7=bl
        let mut ops = Vec::new();
        ops.extend_from_slice(&[OP_I32_CONST, 0, OP_I32_LOAD]);
        push_memarg(&mut ops, 2, 0);
        ops.extend_from_slice(&[OP_LOCAL_TEE, 2, OP_I32_CONST, 16, OP_I32_SHR_S, OP_LOCAL_SET, 4]);
        ops.extend_from_slice(&[OP_LOCAL_GET, 2]);
        push_i32_const(&mut ops, 0xffff);
        ops.extend_from_slice(&[SymbolicAluOp::I32And.opcode_byte(), OP_LOCAL_SET, 5]);
        ops.extend_from_slice(&[OP_I32_CONST, 4, OP_I32_LOAD]);
        push_memarg(&mut ops, 2, 0);
        ops.extend_from_slice(&[OP_LOCAL_TEE, 3, OP_I32_CONST, 16, OP_I32_SHR_S, OP_LOCAL_SET, 6]);
        ops.extend_from_slice(&[OP_LOCAL_GET, 3]);
        push_i32_const(&mut ops, 0xffff);
        ops.extend_from_slice(&[SymbolicAluOp::I32And.opcode_byte(), OP_LOCAL_SET, 7]);
        // ((ah * bh) << 16) + (ah * bl) + (al * bh) + ((al * bl) >>> 16)
        ops.extend_from_slice(&[
            OP_LOCAL_GET, 4, OP_LOCAL_GET, 6, SymbolicAluOp::I32Mul.opcode_byte(),
            OP_I32_CONST, 16, SymbolicAluOp::I32Shl.opcode_byte(),
            OP_LOCAL_GET, 4, OP_LOCAL_GET, 7, SymbolicAluOp::I32Mul.opcode_byte(),
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_LOCAL_GET, 5, OP_LOCAL_GET, 6, SymbolicAluOp::I32Mul.opcode_byte(),
            SymbolicAluOp::I32Add.opcode_byte(),
            OP_LOCAL_GET, 5, OP_LOCAL_GET, 7, SymbolicAluOp::I32Mul.opcode_byte(),
            OP_I32_CONST, 16, SymbolicAluOp::I32ShrU.opcode_byte(),
            SymbolicAluOp::I32Add.opcode_byte(),
        ]);
        build_mem_module(2, true, 6, 1, Some(1), false, &ops, &[])
    };
    let q16_corners: [(i32, i32); 12] = [
        (0, 0),
        (65536, 65536),
        (-65536, 32768),
        (-1, -1),
        (-1, 1),
        (i32::MIN, 65536),
        (i32::MAX, -65536),
        (i32::MIN, i32::MIN),
        (123_456, -78_910),
        (-987_654, -4_096),
        (rng.next_u32() as i32, rng.next_u32() as i32),
        (rng.next_u32() as i32, rng.next_u32() as i32),
    ];
    for (i, &(a, b)) in q16_corners.iter().enumerate() {
        let mut inp = Vec::with_capacity(8);
        inp.extend_from_slice(&a.to_le_bytes());
        inp.extend_from_slice(&b.to_le_bytes());
        let expected = ((i64::from(a) * i64::from(b)) >> 16) as i32 as u32;
        let parsed = parse_det_wasm(&q16_mul_wasm).expect("parse q16_mul");
        let run = eval_module_bytes(&parsed, &inp, 256);
        assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(expected))));
        builder.push(format!("mem_q16_mul_{i}"), q16_mul_wasm.clone(), inp, 256);
    }

    builder.cases
}

#[test]
fn lean_vs_rust_wasm_mem_differential_conformance() {
    let cli = ensure_conformance_cli();
    let cases = generate_wasm_mem_cases();
    assert!(cases.len() >= 150, "expected >=150 wasm.mem conformance cases, got {}", cases.len());

    for (idx, c) in cases.iter().enumerate() {
        assert!(
            parse_det_wasm(&c.wasm).is_ok(),
            "wasm.mem case #{idx} ({}) failed Rust parse_det_wasm",
            c.label
        );
    }

    // Verify BOTH auto-dispatch protocol AND explicit `MEM ` prefix protocol match Rust bit-for-bit!
    let lean_auto = run_lean_batch_with_prefix(&cli, &cases, None);
    let lean_mem = run_lean_batch_with_prefix(&cli, &cases, Some("MEM"));
    assert_eq!(lean_auto, lean_mem, "auto-dispatch and explicit MEM mode must match identically");

    if let Err(msg) = compare_batch(&cases, &lean_mem) {
        panic!("wasm.mem differential conformance failed: {msg}");
    }

    let (mut ok_i32, mut traps, mut total_fuel) = (0usize, 0usize, 0u64);
    for line in &lean_mem {
        let mut parts = line.split_whitespace();
        match parts.next() {
            Some("OK_I32") => {
                ok_i32 += 1;
                let _v = parts.next();
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            Some("TRAP") => {
                traps += 1;
                let _t = parts.next();
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            other => panic!("unexpected Lean wasm.mem output tag: {other:?} in `{line}`"),
        }
    }
    eprintln!(
        "PASS: {} / {} Lean-vs-Rust wasm.mem differential conformance cases matched identically (OK_I32={ok_i32}, TRAP={traps}, total_fuel={total_fuel}).",
        cases.len(),
        cases.len()
    );
    assert!(ok_i32 > 100 && traps > 25 && total_fuel > 1_000);
}
