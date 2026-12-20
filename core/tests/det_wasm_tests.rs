use std::collections::HashSet;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use holw_core::isa::{decode_alu, eval_alu, AluOp, ALU_TABLE};
use holw_core::sha256::{from_hex, sha256, to_hex};
use holw_core::wasm::{
    eval_export, eval_module_bytes, parse_det_wasm, ParseError, Trap, Val, VmOutcome,
    DEFAULT_MAX_MEM_PAGES, MAX_MEM_PAGES,
};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "holw_core_test_{}_{}_{}",
        tag,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn wat_to_wasm(wat: &str) -> Vec<u8> {
    let dir = temp_dir("wat");
    let wat_path = dir.join("m.wat");
    let wasm_path = dir.join("m.wasm");
    fs::write(&wat_path, wat).expect("write wat");
    let out = Command::new("wat2wasm")
        .arg(&wat_path)
        .arg("-o")
        .arg(&wasm_path)
        .output()
        .expect("invoke wat2wasm");
    assert!(
        out.status.success(),
        "wat2wasm failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = fs::read(&wasm_path).expect("read wasm");
    let _ = fs::remove_dir_all(&dir);
    bytes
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

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn single_func_module(params: &[u8], result: Option<u8>, body_ops: &[u8]) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut type_sec = vec![1, 0x60];
    push_u32_leb(&mut type_sec, params.len() as u32);
    type_sec.extend_from_slice(params);
    if let Some(r) = result {
        type_sec.push(1);
        type_sec.push(r);
    } else {
        type_sec.push(0);
    }
    push_section(&mut m, 1, &type_sec);
    push_section(&mut m, 3, &[1, 0]);
    let mut exp = vec![1, 4];
    exp.extend_from_slice(b"main");
    exp.push(0x00);
    exp.push(0);
    push_section(&mut m, 7, &exp);
    let mut body = vec![0];
    body.extend_from_slice(body_ops);
    body.push(0x0b);
    let mut code = vec![1];
    push_u32_leb(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    push_section(&mut m, 10, &code);
    m
}

#[test]
fn sha256_nist_vectors_and_hex() {
    assert_eq!(
        to_hex(&sha256(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        to_hex(&sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        to_hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let million_a = vec![b'a'; 1_000_000];
    assert_eq!(
        to_hex(&sha256(&million_a)),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );

    let h = sha256(b"holw-det-vm");
    let hex = to_hex(&h);
    assert_eq!(from_hex(&hex), Some(h));
    assert_eq!(from_hex(&hex.to_uppercase()), Some(h));
    assert_eq!(from_hex("deadbeef"), None);
    assert_eq!(from_hex(&format!("{}00", hex)), None);
    assert_eq!(
        from_hex("zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
        None
    );
}

fn ref_alu_i32_1(op: AluOp, a: u32) -> Val {
    match op {
        AluOp::I32Eqz => Val::I32(u32::from(a == 0)),
        AluOp::I32Clz => Val::I32(a.leading_zeros()),
        AluOp::I32Ctz => Val::I32(a.trailing_zeros()),
        AluOp::I32Popcnt => Val::I32(a.count_ones()),
        AluOp::I64ExtendI32S => Val::I64((a as i32 as i64) as u64),
        AluOp::I64ExtendI32U => Val::I64(u64::from(a)),
        AluOp::I32Extend8S => Val::I32((a as i8 as i32) as u32),
        AluOp::I32Extend16S => Val::I32((a as i16 as i32) as u32),
        _ => unreachable!(),
    }
}

fn ref_alu_i64_1(op: AluOp, a: u64) -> Val {
    match op {
        AluOp::I64Eqz => Val::I32(u32::from(a == 0)),
        AluOp::I64Clz => Val::I64(u64::from(a.leading_zeros())),
        AluOp::I64Ctz => Val::I64(u64::from(a.trailing_zeros())),
        AluOp::I64Popcnt => Val::I64(u64::from(a.count_ones())),
        AluOp::I32WrapI64 => Val::I32(a as u32),
        AluOp::I64Extend8S => Val::I64((a as i8 as i64) as u64),
        AluOp::I64Extend16S => Val::I64((a as i16 as i64) as u64),
        AluOp::I64Extend32S => Val::I64((a as i32 as i64) as u64),
        _ => unreachable!(),
    }
}

fn ref_alu_i32_2(op: AluOp, a: u32, b: u32) -> Result<Val, Trap> {
    let v = match op {
        AluOp::I32Eq => u32::from(a == b),
        AluOp::I32Ne => u32::from(a != b),
        AluOp::I32LtS => u32::from((a as i32) < (b as i32)),
        AluOp::I32LtU => u32::from(a < b),
        AluOp::I32GtS => u32::from((a as i32) > (b as i32)),
        AluOp::I32GtU => u32::from(a > b),
        AluOp::I32LeS => u32::from((a as i32) <= (b as i32)),
        AluOp::I32LeU => u32::from(a <= b),
        AluOp::I32GeS => u32::from((a as i32) >= (b as i32)),
        AluOp::I32GeU => u32::from(a >= b),
        AluOp::I32Add => a.wrapping_add(b),
        AluOp::I32Sub => a.wrapping_sub(b),
        AluOp::I32Mul => a.wrapping_mul(b),
        AluOp::I32DivS => {
            let (x, y) = (a as i32, b as i32);
            if y == 0 {
                return Err(Trap::DivByZero);
            }
            if x == i32::MIN && y == -1 {
                return Err(Trap::IntOverflow);
            }
            x.wrapping_div(y) as u32
        }
        AluOp::I32DivU => {
            if b == 0 {
                return Err(Trap::DivByZero);
            }
            a / b
        }
        AluOp::I32RemS => {
            let (x, y) = (a as i32, b as i32);
            if y == 0 {
                return Err(Trap::DivByZero);
            }
            if x == i32::MIN && y == -1 {
                0
            } else {
                x.wrapping_rem(y) as u32
            }
        }
        AluOp::I32RemU => {
            if b == 0 {
                return Err(Trap::DivByZero);
            }
            a % b
        }
        AluOp::I32And => a & b,
        AluOp::I32Or => a | b,
        AluOp::I32Xor => a ^ b,
        AluOp::I32Shl => a.wrapping_shl(b & 31),
        AluOp::I32ShrS => ((a as i32).wrapping_shr(b & 31)) as u32,
        AluOp::I32ShrU => a.wrapping_shr(b & 31),
        AluOp::I32Rotl => a.rotate_left(b & 31),
        AluOp::I32Rotr => a.rotate_right(b & 31),
        _ => unreachable!(),
    };
    Ok(Val::I32(v))
}

fn ref_alu_i64_2(op: AluOp, a: u64, b: u64) -> Result<Val, Trap> {
    match op {
        AluOp::I64Eq => Ok(Val::I32(u32::from(a == b))),
        AluOp::I64Ne => Ok(Val::I32(u32::from(a != b))),
        AluOp::I64LtS => Ok(Val::I32(u32::from((a as i64) < (b as i64)))),
        AluOp::I64LtU => Ok(Val::I32(u32::from(a < b))),
        AluOp::I64GtS => Ok(Val::I32(u32::from((a as i64) > (b as i64)))),
        AluOp::I64GtU => Ok(Val::I32(u32::from(a > b))),
        AluOp::I64LeS => Ok(Val::I32(u32::from((a as i64) <= (b as i64)))),
        AluOp::I64LeU => Ok(Val::I32(u32::from(a <= b))),
        AluOp::I64GeS => Ok(Val::I32(u32::from((a as i64) >= (b as i64)))),
        AluOp::I64GeU => Ok(Val::I32(u32::from(a >= b))),
        AluOp::I64Add => Ok(Val::I64(a.wrapping_add(b))),
        AluOp::I64Sub => Ok(Val::I64(a.wrapping_sub(b))),
        AluOp::I64Mul => Ok(Val::I64(a.wrapping_mul(b))),
        AluOp::I64DivS => {
            let (x, y) = (a as i64, b as i64);
            if y == 0 {
                return Err(Trap::DivByZero);
            }
            if x == i64::MIN && y == -1 {
                return Err(Trap::IntOverflow);
            }
            Ok(Val::I64(x.wrapping_div(y) as u64))
        }
        AluOp::I64DivU => {
            if b == 0 {
                return Err(Trap::DivByZero);
            }
            Ok(Val::I64(a / b))
        }
        AluOp::I64RemS => {
            let (x, y) = (a as i64, b as i64);
            if y == 0 {
                return Err(Trap::DivByZero);
            }
            if x == i64::MIN && y == -1 {
                Ok(Val::I64(0))
            } else {
                Ok(Val::I64(x.wrapping_rem(y) as u64))
            }
        }
        AluOp::I64RemU => {
            if b == 0 {
                return Err(Trap::DivByZero);
            }
            Ok(Val::I64(a % b))
        }
        AluOp::I64And => Ok(Val::I64(a & b)),
        AluOp::I64Or => Ok(Val::I64(a | b)),
        AluOp::I64Xor => Ok(Val::I64(a ^ b)),
        AluOp::I64Shl => Ok(Val::I64(a.wrapping_shl((b & 63) as u32))),
        AluOp::I64ShrS => Ok(Val::I64(((a as i64).wrapping_shr((b & 63) as u32)) as u64)),
        AluOp::I64ShrU => Ok(Val::I64(a.wrapping_shr((b & 63) as u32))),
        AluOp::I64Rotl => Ok(Val::I64(a.rotate_left((b & 63) as u32))),
        AluOp::I64Rotr => Ok(Val::I64(a.rotate_right((b & 63) as u32))),
        _ => unreachable!(),
    }
}

#[test]
fn exhaustive_alu_table_and_edge_values() {
    assert_eq!(ALU_TABLE.len(), 66);
    let mut seen_bytes = HashSet::new();
    let mut seen_names = HashSet::new();

    let edges32: &[u32] = &[
        0,
        1,
        2,
        7,
        31,
        32,
        33,
        63,
        0x7f,
        0x80,
        0x7fff,
        0x8000,
        0x1234_5678,
        i32::MAX as u32,
        i32::MIN as u32,
        u32::MAX,
    ];
    let edges64: &[u64] = &[
        0,
        1,
        2,
        7,
        31,
        32,
        63,
        64,
        65,
        127,
        0x80,
        0x8000,
        0x8000_0000,
        0x0123_4567_89ab_cdef,
        i64::MAX as u64,
        i64::MIN as u64,
        u64::MAX,
    ];

    for spec in ALU_TABLE {
        assert!(seen_bytes.insert(spec.byte), "duplicate opcode byte {:#x}", spec.byte);
        assert!(seen_names.insert(spec.sym_name), "duplicate sym_name {}", spec.sym_name);
        assert_eq!(decode_alu(spec.byte), Some(spec.op));

        let is_i64_in = spec.sym_name.starts_with("i64.")
            && !matches!(spec.op, AluOp::I64ExtendI32S | AluOp::I64ExtendI32U)
            || spec.op == AluOp::I32WrapI64;

        let res_type_byte = match spec.op {
            AluOp::I64Eqz
            | AluOp::I64Eq
            | AluOp::I64Ne
            | AluOp::I64LtS
            | AluOp::I64LtU
            | AluOp::I64GtS
            | AluOp::I64GtU
            | AluOp::I64LeS
            | AluOp::I64LeU
            | AluOp::I64GeS
            | AluOp::I64GeU
            | AluOp::I32WrapI64 => 0x7f,
            _ if spec.sym_name.starts_with("i64.") => 0x7e,
            _ => 0x7f,
        };

        let in_byte = if is_i64_in { 0x7e } else { 0x7f };
        let wasm = if spec.arity == 1 {
            single_func_module(&[in_byte], Some(res_type_byte), &[0x20, 0, spec.byte])
        } else {
            single_func_module(&[in_byte, in_byte], Some(res_type_byte), &[0x20, 0, 0x20, 1, spec.byte])
        };
        let module = parse_det_wasm(&wasm).expect("parse alu module");

        if spec.arity == 1 && !is_i64_in {
            for &a in edges32 {
                let expected = ref_alu_i32_1(spec.op, a);
                let mut st = vec![Val::I32(a)];
                assert_eq!(eval_alu(spec.op, &mut st), Ok(()));
                assert_eq!(st, vec![expected], "eval_alu mismatch for {}", spec.sym_name);
                let run = eval_export(&module, "main", &[Val::I32(a)], None, 100);
                assert_eq!(run.outcome, VmOutcome::Ok(Some(expected)), "vm mismatch for {}", spec.sym_name);
            }
        } else if spec.arity == 1 && is_i64_in {
            for &a in edges64 {
                let expected = ref_alu_i64_1(spec.op, a);
                let mut st = vec![Val::I64(a)];
                assert_eq!(eval_alu(spec.op, &mut st), Ok(()));
                assert_eq!(st, vec![expected], "eval_alu mismatch for {}", spec.sym_name);
                let run = eval_export(&module, "main", &[Val::I64(a)], None, 100);
                assert_eq!(run.outcome, VmOutcome::Ok(Some(expected)), "vm mismatch for {}", spec.sym_name);
            }
        } else if spec.arity == 2 && !is_i64_in {
            for &a in edges32 {
                for &b in edges32 {
                    let expected = ref_alu_i32_2(spec.op, a, b);
                    let mut st = vec![Val::I32(a), Val::I32(b)];
                    match expected {
                        Ok(v) => {
                            assert_eq!(eval_alu(spec.op, &mut st), Ok(()));
                            assert_eq!(st, vec![v], "eval_alu {} ({a:#x}, {b:#x})", spec.sym_name);
                            let run = eval_export(&module, "main", &[Val::I32(a), Val::I32(b)], None, 100);
                            assert_eq!(run.outcome, VmOutcome::Ok(Some(v)));
                        }
                        Err(t) => {
                            assert_eq!(eval_alu(spec.op, &mut st), Err(t));
                            let run = eval_export(&module, "main", &[Val::I32(a), Val::I32(b)], None, 100);
                            assert_eq!(run.outcome, VmOutcome::Trap(t));
                        }
                    }
                }
            }
        } else {
            for &a in edges64 {
                for &b in edges64 {
                    let expected = ref_alu_i64_2(spec.op, a, b);
                    let mut st = vec![Val::I64(a), Val::I64(b)];
                    match expected {
                        Ok(v) => {
                            assert_eq!(eval_alu(spec.op, &mut st), Ok(()));
                            assert_eq!(st, vec![v], "eval_alu {} ({a:#x}, {b:#x})", spec.sym_name);
                            let run = eval_export(&module, "main", &[Val::I64(a), Val::I64(b)], None, 100);
                            assert_eq!(run.outcome, VmOutcome::Ok(Some(v)));
                        }
                        Err(t) => {
                            assert_eq!(eval_alu(spec.op, &mut st), Err(t));
                            let run = eval_export(&module, "main", &[Val::I64(a), Val::I64(b)], None, 100);
                            assert_eq!(run.outcome, VmOutcome::Trap(t));
                        }
                    }
                }
            }
        }
    }

    assert_eq!(seen_bytes.len(), 66);

    let mut st = vec![Val::I32(i32::MIN as u32), Val::I32(u32::MAX)];
    assert_eq!(eval_alu(AluOp::I32RemS, &mut st), Ok(()));
    assert_eq!(st, vec![Val::I32(0)]);

    let mut st = vec![Val::I64(i64::MIN as u64), Val::I64(u64::MAX)];
    assert_eq!(eval_alu(AluOp::I64RemS, &mut st), Ok(()));
    assert_eq!(st, vec![Val::I64(0)]);

    let mut st = vec![Val::I32(i32::MIN as u32), Val::I32(u32::MAX)];
    assert_eq!(eval_alu(AluOp::I32DivS, &mut st), Err(Trap::IntOverflow));

    let mut st = vec![Val::I64(i64::MIN as u64), Val::I64(u64::MAX)];
    assert_eq!(eval_alu(AluOp::I64DivS, &mut st), Err(Trap::IntOverflow));

    let mut empty = Vec::new();
    assert_eq!(eval_alu(AluOp::I32Add, &mut empty), Err(Trap::StackUnderflow));
    let mut bad = vec![Val::I64(1), Val::I32(2)];
    assert_eq!(eval_alu(AluOp::I32Add, &mut bad), Err(Trap::TypeMismatch));
}

#[test]
fn control_flow_stack_unwinding_and_calls() {
    let wasm = wat_to_wasm(
        r#"
        (module
          (type $bin (func (param i32 i32) (result i32)))
          (type $un (func (param i32) (result i32)))
          (table 4 funcref)
          (elem (i32.const 1) $add $sub)
          (global $g (mut i32) (i32.const 10))
          (global $c i32 (i32.const 5))

          (func $add (type $bin) (i32.add (local.get 0) (local.get 1)))
          (func $sub (type $bin) (i32.sub (local.get 0) (local.get 1)))

          ;; Block result with intermediate junk discarded on br 0
          (func (export "block_br_unwind") (param i32) (result i32)
            (i32.const 100)
            (block (result i32)
              (i32.const 999)
              (i32.const 888)
              (local.get 0)
              (br 0)
              (drop)
            )
            (i32.add)
          )

          ;; Loop with result type: br 0 re-enters loop discarding stack items, fallthrough yields result
          (func (export "loop_result") (param $n i32) (result i32)
            (local $acc i32)
            (loop $L (result i32)
              (local.set $acc (i32.add (local.get $acc) (local.get $n)))
              (local.set $n (i32.sub (local.get $n) (i32.const 1)))
              (if (local.get $n)
                (then
                  (i32.const 777)
                  (br $L)
                )
              )
              (local.get $acc)
            )
          )

          ;; br_table dispatch
          (func (export "dispatch_table") (param i32) (result i32)
            (block $d
              (block $c
                (block $b
                  (block $a
                    (local.get 0)
                    (br_table $a $b $c $d)
                  )
                  (return (i32.const 11))
                )
                (return (i32.const 22))
              )
              (return (i32.const 33))
            )
            (i32.const 44)
          )

          ;; Recursive fibonacci + caller stack preservation on early return
          (func $fib (export "fib") (param i32) (result i32)
            (if (i32.le_s (local.get 0) (i32.const 1))
              (then (return (local.get 0)))
            )
            (i32.add
              (call $fib (i32.sub (local.get 0) (i32.const 1)))
              (call $fib (i32.sub (local.get 0) (i32.const 2)))
            )
          )

          ;; call_indirect + globals + select
          (func (export "indirect") (param $idx i32) (param $a i32) (param $b i32) (result i32)
            (global.set $g (i32.add (global.get $g) (global.get $c)))
            (i32.add
              (call_indirect (type $bin) (local.get $a) (local.get $b) (local.get $idx))
              (select (global.get $g) (i32.const 0) (i32.const 1))
            )
          )

          (func (export "indirect_bad_sig") (param $idx i32) (result i32)
            (call_indirect (type $un) (i32.const 1) (local.get $idx))
          )

          ;; Extreme signed LEB128 i32/i64 constants + else branch br + block i64 unwind
          (func (export "edge_consts_and_else_br") (param i32) (result i64)
            (local $acc i64)
            (local.set $acc
              (block (result i64)
                (i32.const -2147483648)
                (i64.const -9223372036854775808)
                (br 0)
              )
            )
            (if (result i64) (local.get 0)
              (then (i64.const 9223372036854775807))
              (else
                (i32.const 2147483647)
                (i64.add (local.get $acc) (i64.const -1))
                (br 0)
              )
            )
          )

          (func $inf (export "inf_rec") (call $inf))
          (func (export "trap_unreach") (unreachable))
        )
        "#,
    );
    let m = parse_det_wasm(&wasm).expect("parse control flow module");

    assert_eq!(eval_export(&m, "block_br_unwind", &[Val::I32(23)], None, 1000).outcome, VmOutcome::Ok(Some(Val::I32(123))));
    assert_eq!(eval_export(&m, "loop_result", &[Val::I32(10)], None, 1000).outcome, VmOutcome::Ok(Some(Val::I32(55))));
    assert_eq!(
        eval_export(&m, "edge_consts_and_else_br", &[Val::I32(1)], None, 1000).outcome,
        VmOutcome::Ok(Some(Val::I64(i64::MAX as u64)))
    );
    assert_eq!(
        eval_export(&m, "edge_consts_and_else_br", &[Val::I32(0)], None, 1000).outcome,
        VmOutcome::Ok(Some(Val::I64((i64::MIN as u64).wrapping_add(u64::MAX))))
    );
    assert_eq!(eval_export(&m, "no_such_export", &[], None, 1000).outcome, VmOutcome::Trap(Trap::BadFunc));
    assert_eq!(eval_export(&m, "fib", &[Val::I64(1)], None, 1000).outcome, VmOutcome::Trap(Trap::TypeMismatch));
    assert_eq!(eval_export(&m, "dispatch_table", &[Val::I32(0)], None, 1000).outcome, VmOutcome::Ok(Some(Val::I32(11))));
    assert_eq!(eval_export(&m, "dispatch_table", &[Val::I32(1)], None, 1000).outcome, VmOutcome::Ok(Some(Val::I32(22))));
    assert_eq!(eval_export(&m, "dispatch_table", &[Val::I32(2)], None, 1000).outcome, VmOutcome::Ok(Some(Val::I32(33))));
    assert_eq!(eval_export(&m, "dispatch_table", &[Val::I32(99)], None, 1000).outcome, VmOutcome::Ok(Some(Val::I32(44))));
    assert_eq!(eval_export(&m, "fib", &[Val::I32(10)], None, 100_000).outcome, VmOutcome::Ok(Some(Val::I32(55))));

    assert_eq!(
        eval_export(&m, "indirect", &[Val::I32(1), Val::I32(30), Val::I32(12)], None, 1000).outcome,
        VmOutcome::Ok(Some(Val::I32(57)))
    );
    assert_eq!(
        eval_export(&m, "indirect", &[Val::I32(2), Val::I32(30), Val::I32(12)], None, 1000).outcome,
        VmOutcome::Ok(Some(Val::I32(33)))
    );
    assert_eq!(
        eval_export(&m, "indirect", &[Val::I32(0), Val::I32(1), Val::I32(2)], None, 1000).outcome,
        VmOutcome::Trap(Trap::BadIndirectCall)
    );
    assert_eq!(
        eval_export(&m, "indirect", &[Val::I32(9), Val::I32(1), Val::I32(2)], None, 1000).outcome,
        VmOutcome::Trap(Trap::BadIndirectCall)
    );
    assert_eq!(
        eval_export(&m, "indirect_bad_sig", &[Val::I32(1)], None, 1000).outcome,
        VmOutcome::Trap(Trap::BadIndirectCall)
    );
    assert_eq!(
        eval_export(&m, "inf_rec", &[], None, 100_000).outcome,
        VmOutcome::Trap(Trap::CallDepthExceeded)
    );
    assert_eq!(
        eval_export(&m, "trap_unreach", &[], None, 100).outcome,
        VmOutcome::Trap(Trap::Unreachable)
    );

    let full = eval_export(&m, "fib", &[Val::I32(7)], None, 100_000);
    assert_eq!(full.outcome, VmOutcome::Ok(Some(Val::I32(13))));
    let exact = eval_export(&m, "fib", &[Val::I32(7)], None, full.fuel_used);
    assert_eq!(exact.outcome, VmOutcome::Ok(Some(Val::I32(13))));
    let short = eval_export(&m, "fib", &[Val::I32(7)], None, full.fuel_used - 1);
    assert_eq!(short.outcome, VmOutcome::Trap(Trap::OutOfFuel));
}

#[test]
fn memory_loads_stores_data_grow_bulk_and_oob() {
    let wasm = wat_to_wasm(
        r#"
        (module
          (memory 1 3)
          (data (i32.const 16) "\80\ff\01\80\ef\be\ad\de")

          (func (export "loads32") (result i32)
            (i32.add
              (i32.add (i32.load8_s (i32.const 16)) (i32.load8_u (i32.const 16)))
              (i32.add (i32.load16_s (i32.const 18)) (i32.load16_u (i32.const 18)))
            )
          )

          (func (export "loads64") (result i64)
            (i64.add
              (i64.add (i64.load8_s (i32.const 16)) (i64.load8_u (i32.const 16)))
              (i64.add
                (i64.add (i64.load16_s (i32.const 18)) (i64.load16_u (i32.const 18)))
                (i64.add (i64.load32_s (i32.const 20)) (i64.load32_u (i32.const 20)))
              )
            )
          )

          (func (export "stores_and_read") (result i64)
            (i32.store (i32.const 64) (i32.const 0x11223344))
            (i32.store8 (i32.const 64) (i32.const 0xaa))
            (i32.store16 (i32.const 66) (i32.const 0xbbcc))
            (i64.store (i32.const 72) (i64.const 0x0102030405060708))
            (i64.store8 (i32.const 72) (i64.const 0xff))
            (i64.store16 (i32.const 74) (i64.const 0xeeff))
            (i64.store32 (i32.const 76) (i64.const 0xdeadbeef))
            (i64.add (i64.extend_i32_u (i32.load (i32.const 64))) (i64.load (i32.const 72)))
          )

          (func (export "grow_test") (result i32)
            (local $a i32)
            (local $b i32)
            (local.set $a (memory.grow (i32.const 2)))
            (local.set $b (memory.grow (i32.const 1)))
            (i32.add
              (i32.shl (local.get $a) (i32.const 16))
              (i32.add (i32.shl (memory.size) (i32.const 8)) (i32.and (local.get $b) (i32.const 0xff)))
            )
          )

          (func (export "oob_end") (result i32)
            (i32.load (i32.const 65533))
          )

          (func (export "oob_wrap") (result i32)
            (i32.load offset=1 (i32.const -1))
          )

          (func (export "bulk_ops") (result i32)
            (memory.fill (i32.const 100) (i32.const 0x5a) (i32.const 8))
            (memory.copy (i32.const 104) (i32.const 100) (i32.const 8))
            (i32.load (i32.const 108))
          )
        )
        "#,
    );
    let m = parse_det_wasm(&wasm).expect("parse memory module");

    // load8_s(0x80) = -128, load8_u(0x80) = 128 -> sum 0
    // load16_s(0x8001) = -32767, load16_u(0x8001) = 32769 -> sum 2
    assert_eq!(eval_export(&m, "loads32", &[], None, 10_000).outcome, VmOutcome::Ok(Some(Val::I32(2))));

    // load32_s(0xdeadbeef) + load32_u(0xdeadbeef)
    let expected64 = (i64::from(0x80u8 as i8)
        + i64::from(0x80u8)
        + i64::from(0x8001u16 as i16)
        + i64::from(0x8001u16)
        + i64::from(0xdead_beefu32 as i32)
        + i64::from(0xdead_beefu32)) as u64;
    assert_eq!(eval_export(&m, "loads64", &[], None, 10_000).outcome, VmOutcome::Ok(Some(Val::I64(expected64))));

    let expected_store = 0xbbcc_33aau64.wrapping_add(0xdead_beef_eeff_07ffu64);
    assert_eq!(
        eval_export(&m, "stores_and_read", &[], None, 10_000).outcome,
        VmOutcome::Ok(Some(Val::I64(expected_store)))
    );

    // grow(2) -> old 1, size -> 3, grow(1) exceeds max 3 -> -1 (0xff)
    let grow = eval_export(&m, "grow_test", &[], None, 10_000);
    assert_eq!(grow.outcome, VmOutcome::Ok(Some(Val::I32((1 << 16) | (3 << 8) | 0xff))));
    assert_eq!(grow.memory.len(), 3 * 65_536);

    assert_eq!(eval_export(&m, "oob_end", &[], None, 10_000).outcome, VmOutcome::Trap(Trap::OutOfBounds));
    assert_eq!(eval_export(&m, "oob_wrap", &[], None, 10_000).outcome, VmOutcome::Trap(Trap::OutOfBounds));
    assert_eq!(eval_export(&m, "bulk_ops", &[], None, 10_000).outcome, VmOutcome::Ok(Some(Val::I32(0x5a5a_5a5a))));
}

#[test]
fn eval_module_bytes_conventions() {
    let mem_wasm = wat_to_wasm(
        r#"
        (module
          (memory 1)
          (func (export "check") (param $len i32) (result i32)
            (local $i i32)
            (local $sum i32)
            (block $done
              (loop $lp
                (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
                (local.set $sum (i32.add (local.get $sum) (i32.load8_u (local.get $i))))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $lp)
              )
            )
            (local.get $sum)
          )
        )
        "#,
    );
    let mem_mod = parse_det_wasm(&mem_wasm).expect("parse mem check");
    let res = eval_module_bytes(&mem_mod, &[1, 2, 3, 4, 5], 10_000);
    assert_eq!(res.outcome, VmOutcome::Ok(Some(Val::I32(15))));

    let nomem_wasm = wat_to_wasm(
        r#"
        (module
          (func (export "run") (param i32) (result i32)
            (i32.mul (local.get 0) (i32.const 3))
          )
        )
        "#,
    );
    let nomem_mod = parse_det_wasm(&nomem_wasm).expect("parse nomem run");
    let res2 = eval_module_bytes(&nomem_mod, &14u32.to_le_bytes(), 1000);
    assert_eq!(res2.outcome, VmOutcome::Ok(Some(Val::I32(42))));

    let search_wasm = wat_to_wasm(
        r#"
        (module
          (memory (export "memory") 1)
          (func (export "other") (param i32) (result i32) (i32.const 99))
          (func (export "search") (param i32) (result i32) (local.get 0))
        )
        "#,
    );
    let search_mod = parse_det_wasm(&search_wasm).expect("parse search");
    assert_eq!(
        eval_module_bytes(&search_mod, b"hello", 10_000).outcome,
        VmOutcome::Ok(Some(Val::I32(5)))
    );

    let first_wasm = wat_to_wasm(
        r#"
        (module
          (memory (export "memory") 1)
          (func (export "custom_entry") (param i32) (result i32) (i32.add (local.get 0) (i32.const 10)))
        )
        "#,
    );
    let first_mod = parse_det_wasm(&first_wasm).expect("parse first");
    assert_eq!(
        eval_module_bytes(&first_mod, b"abc", 10_000).outcome,
        VmOutcome::Ok(Some(Val::I32(13)))
    );
    let oversized = vec![0u8; 65_537];
    assert_eq!(
        eval_module_bytes(&first_mod, &oversized, 10_000).outcome,
        VmOutcome::Trap(Trap::OutOfBounds)
    );
}

#[test]
fn parser_rejects_floats_imports_and_extensions() {
    assert_eq!(parse_det_wasm(b"bad").unwrap_err(), ParseError::BadHeader);

    let import_wasm = wat_to_wasm(
        r#"
        (module
          (import "env" "f" (func $f (result i32)))
          (func (export "main") (result i32) (call $f))
        )
        "#,
    );
    assert_eq!(parse_det_wasm(&import_wasm).unwrap_err(), ParseError::ForbiddenImport);

    for ftype in [0x7du8, 0x7cu8] {
        let m = single_func_module(&[ftype], None, &[]);
        assert_eq!(parse_det_wasm(&m).unwrap_err(), ParseError::ForbiddenFloat);
    }

    let float_ops: Vec<u8> = [0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44]
        .into_iter()
        .chain(0x5b..=0x66)
        .chain(0x8b..=0xa6)
        .chain(0xa8..=0xab)
        .chain(0xae..=0xbf)
        .collect();
    for op in float_ops {
        let m = single_func_module(&[], None, &[op]);
        assert_eq!(parse_det_wasm(&m).unwrap_err(), ParseError::ForbiddenFloat, "opcode {op:#x}");
    }

    let fc_float = single_func_module(&[], None, &[0xfc, 0x00]);
    assert_eq!(parse_det_wasm(&fc_float).unwrap_err(), ParseError::ForbiddenFloat);

    // Unsupported integer SIMD opcode (e.g. i8x16.shuffle = 0xfd 0x0d) -> ForbiddenExtension(0xfd)
    let unsupported_simd = single_func_module(&[], None, &[0xfd, 0x0d]);
    assert_eq!(
        parse_det_wasm(&unsupported_simd).unwrap_err(),
        ParseError::ForbiddenExtension(0xfd)
    );

    // Float SIMD opcodes (f32x4.*, f64x2.*, float-to-int saturating conversions) -> ForbiddenFloat
    for float_sub in [
        0x13u32, 0x14, 0x1f, 0x20, 0x21, 0x22, 0x41, 0x46, 0x47, 0x4c, 0x5e, 0x5f, 0x67, 0x6a,
        0x74, 0x75, 0x7a, 0x94, 0xe0, 0xe4, 0xe6, 0xeb, 0xec, 0xf0, 0xf7, 0xf8, 0xff,
    ] {
        let mut ops = vec![0xfd];
        push_u32_leb(&mut ops, float_sub);
        let m = single_func_module(&[], None, &ops);
        assert_eq!(
            parse_det_wasm(&m).unwrap_err(),
            ParseError::ForbiddenFloat,
            "float SIMD sub-opcode {float_sub:#x}"
        );
    }

    let threads = single_func_module(&[], None, &[0xfe, 0x00]);
    assert_eq!(parse_det_wasm(&threads).unwrap_err(), ParseError::ForbiddenExtension(0xfe));

    let unknown = single_func_module(&[], None, &[0xff]);
    assert_eq!(parse_det_wasm(&unknown).unwrap_err(), ParseError::UnsupportedOpcode(0xff));

    // Exceeding hard MAX_MEM_PAGES = 4096 rejected at parse time
    let mut big_mem = b"\0asm\x01\0\0\0".to_vec();
    let mut mem_sec = vec![1, 0x00];
    push_u32_leb(&mut mem_sec, MAX_MEM_PAGES + 1);
    push_section(&mut big_mem, 5, &mem_sec);
    assert!(matches!(parse_det_wasm(&big_mem), Err(ParseError::BadModule(_))));

    // Exceeding DEFAULT_MAX_MEM_PAGES = 64 parses cleanly (<= 4096) and fails deterministically under default 4 MiB config
    let mut over_default = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut over_default, 1, &[1, 0x60, 0, 1, 0x7f]);
    push_section(&mut over_default, 3, &[1, 0]);
    let mut mem_sec65 = vec![1, 0x00];
    push_u32_leb(&mut mem_sec65, DEFAULT_MAX_MEM_PAGES + 1);
    push_section(&mut over_default, 5, &mem_sec65);
    push_section(&mut over_default, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    push_section(&mut over_default, 10, &[1, 4, 0, 0x41, 1, 0x0b]);
    let m65 = parse_det_wasm(&over_default).expect("65-page module parses under 256 MiB ceiling");
    assert_eq!(
        eval_module_bytes(&m65, &[], 1_000_000).outcome,
        VmOutcome::Trap(Trap::OutOfBounds)
    );
}

#[test]
fn wat2wasm_live_float_module_rejected() {
    let wasm = wat_to_wasm(
        r#"
        (module
          (func (export "fadd") (param f32 f32) (result f32)
            (f32.add (local.get 0) (local.get 1))
          )
        )
        "#,
    );
    assert_eq!(parse_det_wasm(&wasm).unwrap_err(), ParseError::ForbiddenFloat);
}

#[test]
fn rustc_live_nostd_sort_determinism() {
    let dir = temp_dir("rustc_sort");
    let src_path = dir.join("sort.rs");
    let wasm_path = dir.join("sort.wasm");

    fs::write(
        &src_path,
        r#"#![no_std]
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicU32, Ordering};

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

static BUF: [AtomicU32; 12] = [
    AtomicU32::new(42),
    AtomicU32::new(7),
    AtomicU32::new(999),
    AtomicU32::new(0),
    AtomicU32::new(13),
    AtomicU32::new(13),
    AtomicU32::new(100_000),
    AtomicU32::new(3),
    AtomicU32::new(2),
    AtomicU32::new(1),
    AtomicU32::new(55),
    AtomicU32::new(8),
];

#[no_mangle]
pub extern "C" fn buf_ptr() -> u32 {
    BUF.as_ptr() as usize as u32
}

#[no_mangle]
pub extern "C" fn sort_u32(len: usize) -> u32 {
    let n = if len <= BUF.len() { len } else { BUF.len() };
    let mut i = 1usize;
    while i < n {
        let key = BUF[i].load(Ordering::Relaxed);
        let mut j = i;
        while j > 0 {
            let prev = BUF[j - 1].load(Ordering::Relaxed);
            if prev <= key {
                break;
            }
            BUF[j].store(prev, Ordering::Relaxed);
            j -= 1;
        }
        BUF[j].store(key, Ordering::Relaxed);
        i += 1;
    }
    let mut checksum = 0u32;
    let mut k = 0usize;
    while k < n {
        checksum = checksum
            .wrapping_mul(31)
            .wrapping_add(BUF[k].load(Ordering::Relaxed));
        k += 1;
    }
    checksum
}
"#,
    )
    .expect("write rust source");

    let output = Command::new("rustc")
        .args([
            "--target",
            "wasm32-unknown-unknown",
            "-O",
            "--crate-type",
            "cdylib",
        ])
        .arg(&src_path)
        .arg("-o")
        .arg(&wasm_path)
        .output()
        .expect("invoke rustc");
    assert!(
        output.status.success(),
        "rustc failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    let wasm_bytes = fs::read(&wasm_path).expect("read compiled wasm");
    let _ = fs::remove_dir_all(&dir);

    let module = parse_det_wasm(&wasm_bytes).expect("parse rustc wasm");

    let ptr_res = eval_export(&module, "buf_ptr", &[], None, 100_000);
    let VmOutcome::Ok(Some(Val::I32(buf_addr))) = ptr_res.outcome else {
        panic!("unexpected buf_ptr outcome: {:?}", ptr_res.outcome);
    };
    let buf_addr = buf_addr as usize;

    let input_nums: [u32; 12] = [42, 7, 999, 0, 13, 13, 100_000, 3, 2, 1, 55, 8];
    let mut expected = input_nums;
    expected.sort();
    let expected_checksum = expected
        .iter()
        .fold(0u32, |acc, &x| acc.wrapping_mul(31).wrapping_add(x));

    let mut baseline_fuel = None;
    for _ in 0..5 {
        let res = eval_export(
            &module,
            "sort_u32",
            &[Val::I32(input_nums.len() as u32)],
            None,
            100_000,
        );
        assert_eq!(res.outcome, VmOutcome::Ok(Some(Val::I32(expected_checksum))));
        let got: Vec<u32> = res.memory[buf_addr..buf_addr + input_nums.len() * 4]
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect();
        assert_eq!(got, expected);
        match baseline_fuel {
            None => baseline_fuel = Some(res.fuel_used),
            Some(prev) => assert_eq!(res.fuel_used, prev, "fuel_used must be deterministic"),
        }
    }
    assert!(baseline_fuel.unwrap() > 0);
}

#[test]
fn perf_260_byte_checker_parse_and_run_under_5us() {
    let checker_wasm = wat_to_wasm(
        r#"
        (module
          (global $salt i32 (i32.const 0x27d4eb2d))
          (func $mix (param $v i32) (param $k i32) (result i32)
            (local $t i32)
            (local.set $t (i32.xor (local.get $v) (i32.mul (local.get $k) (i32.const 0x9e3779b9))))
            (local.set $t (i32.rotl (i32.add (local.get $t) (i32.const 0x7f4a7c15)) (i32.const 7)))
            (local.set $t (i32.xor (local.get $t) (i32.shr_u (local.get $t) (i32.const 13))))
            (i32.mul (i32.xor (local.get $t) (global.get $salt)) (i32.const 0x85ebca6b))
          )
          (func $verify_bits (param $a i32) (param $b i64) (result i32)
            (local $c i32)
            (local $lo i32)
            (local.set $lo (i32.wrap_i64 (local.get $b)))
            (local.set $c (i32.add (i32.popcnt (local.get $a)) (i32.wrap_i64 (i64.popcnt (local.get $b)))))
            (if (result i32) (i32.lt_u (local.get $c) (i32.const 6))
              (then (i32.const 0))
              (else
                (if (result i32) (i32.gt_u (i32.clz (local.get $a)) (i32.const 24))
                  (then (i32.const 0))
                  (else
                    (if (result i32) (i32.gt_u (i32.ctz (local.get $lo)) (i32.const 24))
                      (then (i32.const 0))
                      (else (i32.ne (i32.and (local.get $a) (local.get $lo)) (i32.const -1)))
                    )
                  )
                )
              )
            )
          )
          (func (export "check") (param $x i32) (result i32)
            (local $acc i32)
            (local $i i32)
            (local $h i64)
            (local.set $acc (call $mix (local.get $x) (i32.const 1)))
            (local.set $h (i64.extend_i32_u (local.get $acc)))
            (block $done
              (loop $lp
                (br_if $done (i32.ge_u (local.get $i) (i32.const 5)))
                (local.set $acc (call $mix (local.get $acc) (i32.add (local.get $i) (i32.const 2))))
                (local.set $h
                  (i64.xor
                    (i64.rotl (local.get $h) (i64.const 9))
                    (i64.mul (i64.extend_i32_u (local.get $acc)) (i64.const 0x100000001b3))
                  )
                )
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $lp)
              )
            )
            (call $verify_bits (local.get $acc) (local.get $h))
          )
        )
        "#,
    );
    assert!(
        (240..=285).contains(&checker_wasm.len()),
        "checker size was {} bytes",
        checker_wasm.len()
    );

    let input = 0x1234_5678u32.to_le_bytes();
    let expected = eval_module_bytes(&parse_det_wasm(&checker_wasm).unwrap(), &input, 10_000);
    assert_eq!(expected.outcome, VmOutcome::Ok(Some(Val::I32(1))));
    assert!(expected.fuel_used > 100);

    for _ in 0..200 {
        let m = parse_det_wasm(black_box(&checker_wasm)).unwrap();
        let r = eval_module_bytes(&m, black_box(&input), 10_000);
        assert_eq!(r.outcome, expected.outcome);
        black_box(r.fuel_used);
    }

    let batches = 100usize;
    let per_batch = 100usize;
    let total_iters = batches * per_batch;
    let mut batch_ns = Vec::with_capacity(batches);
    let mut parse_batch_ns = Vec::with_capacity(batches);
    let mut run_batch_ns = Vec::with_capacity(batches);
    let mut checksum = 0u64;

    for _ in 0..batches {
        let t0 = Instant::now();
        for _ in 0..per_batch {
            let m = parse_det_wasm(black_box(&checker_wasm)).unwrap();
            let r = eval_module_bytes(&m, black_box(&input), 10_000);
            assert_eq!(r.outcome, expected.outcome);
            checksum = checksum.wrapping_add(r.fuel_used);
        }
        batch_ns.push(t0.elapsed().as_nanos() as u64 / per_batch as u64);

        let tp0 = Instant::now();
        for _ in 0..per_batch {
            let m = parse_det_wasm(black_box(&checker_wasm)).unwrap();
            black_box(m);
        }
        parse_batch_ns.push(tp0.elapsed().as_nanos() as u64 / per_batch as u64);

        let pre = parse_det_wasm(&checker_wasm).unwrap();
        let tr0 = Instant::now();
        for _ in 0..per_batch {
            let r = eval_module_bytes(black_box(&pre), black_box(&input), 10_000);
            assert_eq!(r.outcome, expected.outcome);
            black_box(r.fuel_used);
        }
        run_batch_ns.push(tr0.elapsed().as_nanos() as u64 / per_batch as u64);
    }
    assert_eq!(checksum, expected.fuel_used * (total_iters as u64));

    batch_ns.sort_unstable();
    parse_batch_ns.sort_unstable();
    run_batch_ns.sort_unstable();
    let median_ns = batch_ns[batches / 2];
    let p95_ns = batch_ns[(batches * 95) / 100];
    let min_ns = batch_ns[0];
    let max_ns = batch_ns[batches - 1];
    eprintln!(
        "checker_bytes={} iters={} fuel_used={} min={}ns median={}ns ({:.3}us) p95={}ns max={}ns parse_p50={}ns run_p50={}ns",
        checker_wasm.len(),
        total_iters,
        expected.fuel_used,
        min_ns,
        median_ns,
        median_ns as f64 / 1000.0,
        p95_ns,
        max_ns,
        parse_batch_ns[batches / 2],
        run_batch_ns[batches / 2]
    );

    #[cfg(not(debug_assertions))]
    assert!(
        median_ns < 5_000,
        "expected median parse+run latency < 5000ns, got {}ns",
        median_ns
    );
}

#[test]
fn wat2wasm_live_v128_simd_integer_subset_and_float_rejection() {
    let wasm = wat_to_wasm(
        r#"
        (module
          (memory 1 1)
          (global $mask v128 (v128.const i32x4 0xffffffff 0 0xffffffff 0))

          (func (export "simd_all") (param $off i32) (result i32)
            (local $a v128)
            (local $b v128)
            (local $c v128)
            ;; v128.load + v128.const + i32x4.add/sub/mul
            (local.set $a (v128.load (local.get $off)))
            (local.set $b (v128.const i32x4 10 -20 30 -40))
            (local.set $c (i32x4.add (local.get $a) (local.get $b)))
            (local.set $c (i32x4.sub (local.get $c) (i32x4.splat (i32.const 1))))
            (local.set $c (i32x4.mul (local.get $c) (v128.const i32x4 2 3 4 5)))
            ;; shifts + bitwise + bitselect + replace_lane + select + drop
            (local.set $c (i32x4.shl (local.get $c) (i32.const 1)))
            (local.set $c (i32x4.shr_s (local.get $c) (i32.const 1)))
            (local.set $c (i32x4.shr_u (local.get $c) (i32.const 0)))
            (local.set $c
              (v128.bitselect
                (v128.xor (local.get $c) (v128.not (local.get $b)))
                (v128.or (v128.and (local.get $c) (local.get $b)) (local.get $a))
                (global.get $mask)
              )
            )
            (local.set $c (select (local.get $c) (local.get $a) (i32.const 1)))
            (drop (i32x4.eq (local.get $a) (local.get $b)))
            (drop (i32x4.ne (local.get $a) (local.get $b)))
            (drop (i32x4.lt_s (local.get $a) (local.get $b)))
            (drop (i32x4.lt_u (local.get $a) (local.get $b)))
            (local.set $c (i32x4.replace_lane 2 (local.get $c) (i32.const 777)))
            (v128.store offset=64 (i32.const 0) (local.get $c))
            (i32.add
              (i32.add (i32x4.extract_lane 0 (local.get $c)) (i32x4.extract_lane 1 (local.get $c)))
              (i32.add (i32x4.extract_lane 2 (local.get $c)) (i32x4.extract_lane 3 (local.get $c)))
            )
          )

          (func (export "oob_v128_load") (result v128)
            (v128.load (i32.const 65521))
          )

          (func (export "oob_v128_store")
            (v128.store (i32.const 65521) (i32x4.splat (i32.const 1)))
          )

          (func (export "ret_v128") (param $x v128) (result v128)
            (i32x4.add (local.get $x) (v128.const i32x4 1 2 3 4))
          )
        )
        "#,
    );
    let m = parse_det_wasm(&wasm).expect("parse live wat2wasm v128 module");

    let mut init = Vec::new();
    for lane in [5i32, -3, 12, -100] {
        init.extend_from_slice(&lane.to_le_bytes());
    }
    let run = eval_export(&m, "simd_all", &[Val::I32(0)], Some(&init), 10_000);
    // Compute exact expected result in Rust
    let a = [5u32, (-3i32) as u32, 12, (-100i32) as u32];
    let b = [10u32, (-20i32) as u32, 30, (-40i32) as u32];
    let mul_c = [2u32, 3, 4, 5];
    let mask = [u32::MAX, 0, u32::MAX, 0];
    let mut c = [0u32; 4];
    for i in 0..4 {
        let mut x = a[i].wrapping_add(b[i]).wrapping_sub(1).wrapping_mul(mul_c[i]);
        x = ((x.wrapping_shl(1) as i32).wrapping_shr(1)) as u32;
        let left = x ^ !b[i];
        let right = (x & b[i]) | a[i];
        c[i] = (left & mask[i]) | (right & !mask[i]);
    }
    c[2] = 777;
    let expected_sum = c[0].wrapping_add(c[1]).wrapping_add(c[2]).wrapping_add(c[3]);
    assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(expected_sum))));
    for (i, &expected) in c.iter().enumerate() {
        let stored = u32::from_le_bytes(run.memory[64 + i * 4..68 + i * 4].try_into().unwrap());
        assert_eq!(stored, expected);
    }

    assert_eq!(
        eval_export(&m, "oob_v128_load", &[], None, 10_000).outcome,
        VmOutcome::Trap(Trap::OutOfBounds)
    );
    assert_eq!(
        eval_export(&m, "oob_v128_store", &[], None, 10_000).outcome,
        VmOutcome::Trap(Trap::OutOfBounds)
    );

    let mut in_v = [0u8; 16];
    in_v[0..4].copy_from_slice(&10u32.to_le_bytes());
    in_v[4..8].copy_from_slice(&20u32.to_le_bytes());
    in_v[8..12].copy_from_slice(&30u32.to_le_bytes());
    in_v[12..16].copy_from_slice(&40u32.to_le_bytes());
    let mut exp_v = [0u8; 16];
    exp_v[0..4].copy_from_slice(&11u32.to_le_bytes());
    exp_v[4..8].copy_from_slice(&22u32.to_le_bytes());
    exp_v[8..12].copy_from_slice(&33u32.to_le_bytes());
    exp_v[12..16].copy_from_slice(&44u32.to_le_bytes());
    assert_eq!(
        eval_export(&m, "ret_v128", &[Val::V128(in_v)], None, 10_000).outcome,
        VmOutcome::Ok(Some(Val::V128(exp_v)))
    );

    // Float SIMD module compiled with wat2wasm MUST be rejected with ForbiddenFloat!
    let float_simd_wasm = wat_to_wasm(
        r#"
        (module
          (func (export "bad") (param v128 v128) (result v128)
            (f32x4.add (local.get 0) (local.get 1))
          )
        )
        "#,
    );
    assert_eq!(
        parse_det_wasm(&float_simd_wasm).unwrap_err(),
        ParseError::ForbiddenFloat
    );
    let f64x2_wasm = wat_to_wasm(
        r#"
        (module
          (func (export "bad64") (param v128 v128) (result v128)
            (f64x2.mul (local.get 0) (local.get 1))
          )
        )
        "#,
    );
    assert_eq!(
        parse_det_wasm(&f64x2_wasm).unwrap_err(),
        ParseError::ForbiddenFloat
    );

    // Verify `Kernel::verify_ops` (`ProofOp::WasmEval`) + `.holb` encode/decode + canonical hashing
    // work cleanly on `wasm.simd` modules returning both `i32` (using v128 internally) and `v128`.
    let simd_i32_wasm = wat_to_wasm(
        r#"
        (module
          (func (export "check") (param i32) (result i32)
            (i32x4.extract_lane 3
              (i32x4.add (i32x4.splat (local.get 0)) (v128.const i32x4 1 2 3 4))
            )
          )
        )
        "#,
    );
    let simd_v128_wasm = wat_to_wasm(
        r#"
        (module
          (func (export "check") (param v128) (result v128)
            (i32x4.mul (local.get 0) (v128.const i32x4 2 3 4 5))
          )
        )
        "#,
    );
    let mut k = holw_core::hol::Kernel::new();
    let h_i32 = k.register_wasm_module(simd_i32_wasm);
    let h_v128 = k.register_wasm_module(simd_v128_wasm);

    let op_i32 = holw_core::hol::ProofOp::WasmEval {
        wasm_hash: h_i32,
        input_bytes: 100u32.to_le_bytes().to_vec(),
        fuel: 64,
    };
    let (h1, thm1) = k
        .verify_ops(std::slice::from_ref(&op_i32))
        .expect("WasmEval on v128->i32 module");
    let holb1 = holw_core::holb::encode_holb(k.arena(), &[op_i32]).expect("encode_holb i32");
    let (h1_rt, thm1_rt) = k.verify_holb(&holb1).expect("re-verify i32");
    assert_eq!((h1, thm1.concl), (h1_rt, thm1_rt.concl));

    let op_v128 = holw_core::hol::ProofOp::WasmEval {
        wasm_hash: h_v128,
        input_bytes: in_v.to_vec(),
        fuel: 64,
    };
    let (h2, thm2) = k
        .verify_ops(std::slice::from_ref(&op_v128))
        .expect("WasmEval on v128->v128 module");
    let holb2 = holw_core::holb::encode_holb(k.arena(), &[op_v128]).expect("encode_holb v128");
    let (h2_rt, _) = k.verify_holb(&holb2).expect("re-verify v128");
    assert_eq!(h2, h2_rt);
    let refl_op = holw_core::hol::ProofOp::Refl(thm2.concl);
    let refl_holb = holw_core::holb::encode_holb(k.arena(), &[refl_op]).expect("encode_holb refl");
    let _ = k.verify_holb(&refl_holb).expect("verify Refl over V128 OutcomeLit");
}
