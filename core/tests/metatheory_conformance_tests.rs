#[allow(dead_code)]
#[path = "../../tests/fixtures/reader.rs"]
mod fixture_reader;

use std::fs;

use fixture_reader::{to_hex, DetWasmFixtureCase, FixtureStore};
use holw_core::wasm::{
    eval_module_bytes, eval_module_bytes_with_config, parse_det_wasm, RunResult, Trap, Val,
    VmMemoryConfig, VmOutcome, PAGE_ALLOC_FUEL,
};
use holw_core::wasm_axioms::SymbolicAluOp;

fn to_hex_lower(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    to_hex(bytes)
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
        VmOutcome::Ok(Some(Val::V128(v))) => {
            format!("OK_V128 {} {}", to_hex_lower(&v), res.fuel_used)
        }
        VmOutcome::Trap(t) => format!("TRAP {} {}", trap_tag(t), res.fuel_used),
    }
}

fn compare_fixture_batch(cases: &[DetWasmFixtureCase]) -> Result<(), String> {
    for (idx, case) in cases.iter().enumerate() {
        let rust_line = match parse_det_wasm(&case.wasm) {
            Ok(module) => {
                let legacy = eval_module_bytes_with_config(
                    &module,
                    &case.input,
                    case.fuel,
                    VmMemoryConfig::legacy_v1(),
                );
                let pages = (legacy.memory.len() / 65_536) as u64;
                let page_fuel = pages.saturating_mul(PAGE_ALLOC_FUEL);
                let metered = eval_module_bytes(
                    &module,
                    &case.input,
                    case.fuel.saturating_add(page_fuel),
                );
                if metered.outcome != legacy.outcome
                    || metered.fuel_used != legacy.fuel_used.saturating_add(page_fuel)
                    || metered.memory != legacy.memory
                {
                    return Err(format!(
                        "metered vs legacy_v1 delta mismatch at case #{idx} ({}): metered=({:?}, {}) vs legacy=({:?}, {}) + {pages}*{}",
                        case.label,
                        metered.outcome,
                        metered.fuel_used,
                        legacy.outcome,
                        legacy.fuel_used,
                        PAGE_ALLOC_FUEL
                    ));
                }
                format_rust_run(&legacy)
            }
            Err(err) => format!("ERR {err:?}"),
        };
        if rust_line != case.expected_output {
            return Err(format!(
                "mismatch at case #{idx} ({}): rust=`{rust_line}` vs fixture=`{}` (fuel={})",
                case.label, case.expected_output, case.fuel
            ));
        }
    }
    Ok(())
}

#[test]
fn lean_vs_rust_1000_case_differential_conformance() {
    let store = FixtureStore::workspace();
    let cases = store
        .load_detwasm_suite("detwasm_narrow")
        .expect("load detwasm_narrow fixture suite");
    assert_eq!(cases.len(), 1000);

    for (idx, c) in cases.iter().enumerate() {
        assert!(
            parse_det_wasm(&c.wasm).is_ok(),
            "case #{idx} ({}) failed Rust parse_det_wasm",
            c.label
        );
        assert!(
            !c.expected_output.starts_with("ERR "),
            "case #{idx} ({}) had decode error in fixture: {}",
            c.label,
            c.expected_output
        );
    }

    if let Err(msg) = compare_fixture_batch(&cases) {
        panic!("DetWasm narrow fixture conformance failed: {msg}");
    }

    let (mut ok_i32, mut ok_none, mut traps, mut total_fuel) = (0usize, 0usize, 0usize, 0u64);
    for c in &cases {
        let mut parts = c.expected_output.split_whitespace();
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
            other => panic!(
                "unexpected fixture output tag: {other:?} in `{}`",
                c.expected_output
            ),
        }
    }
    eprintln!(
        "PASS: 1,000 / 1,000 DetWasm narrow fixture conformance cases matched identically (OK_I32={ok_i32}, OK_NONE={ok_none}, TRAP={traps}, total_fuel={total_fuel})."
    );
    assert_eq!(ok_i32 + ok_none + traps, 1000);
    assert!(ok_i32 > 700 && ok_none > 0 && traps > 100 && total_fuel > 10_000);
}

#[test]
fn negative_differential_catches_opcode_mutation_and_response_flip() {
    let store = FixtureStore::workspace();
    let cases = store
        .load_detwasm_suite("detwasm_narrow_negative_base")
        .expect("load detwasm_narrow_negative_base");
    assert_eq!(cases.len(), 1);
    let orig_case = &cases[0];
    assert_eq!(orig_case.expected_output, "OK_I32 47 4");
    assert!(compare_fixture_batch(&cases).is_ok());

    // 1. Mutate 1 opcode byte (i32.add 0x6a -> i32.sub 0x6b) in the wasm bytes.
    let mut mutated_case = orig_case.clone();
    let op_pos = mutated_case
        .wasm
        .iter()
        .rposition(|&b| b == SymbolicAluOp::I32Add.opcode_byte())
        .expect("locate i32.add opcode byte");
    mutated_case.wasm[op_pos] = SymbolicAluOp::I32Sub.opcode_byte();
    let err_opcode = compare_fixture_batch(&[mutated_case])
        .expect_err("comparator must reject mutated opcode");
    assert!(
        err_opcode.contains("OK_I32 33 4") && err_opcode.contains("OK_I32 47 4"),
        "unexpected opcode mismatch message: {err_opcode}"
    );

    // 2. Shift fuel_used by +1 (4 -> 5) and -1 (4 -> 3) while keeping outcome identical.
    let mut bad_fuel_plus = orig_case.clone();
    bad_fuel_plus.expected_output = "OK_I32 47 5".to_string();
    let err_fuel = compare_fixture_batch(&[bad_fuel_plus])
        .expect_err("comparator must reject fuel delta of +1");
    assert!(
        err_fuel.contains("OK_I32 47 4") && err_fuel.contains("OK_I32 47 5"),
        "unexpected fuel mismatch message: {err_fuel}"
    );

    let mut bad_fuel_minus = orig_case.clone();
    bad_fuel_minus.expected_output = "OK_I32 47 3".to_string();
    assert!(
        compare_fixture_batch(&[bad_fuel_minus]).is_err(),
        "comparator must reject fuel delta of -1"
    );

    // 3. Flip expected outcome value (47 -> 48) while keeping fuel identical.
    let mut bad_val = orig_case.clone();
    bad_val.expected_output = "OK_I32 48 4".to_string();
    let err_val = compare_fixture_batch(&[bad_val])
        .expect_err("comparator must reject outcome value mismatch");
    assert!(
        err_val.contains("OK_I32 47 4") && err_val.contains("OK_I32 48 4"),
        "unexpected value mismatch message: {err_val}"
    );

    // 4. Removing a case from the DetWasm fixture TSV must fail immediately.
    let raw = fs::read_to_string(store.dir().join("detwasm_narrow.tsv"))
        .expect("read detwasm_narrow.tsv");
    let lines: Vec<&str> = raw.lines().collect();
    let truncated = format!("{}\n", lines[..lines.len() - 1].join("\n"));
    let err_removed = store
        .parse_detwasm_suite_str("detwasm_narrow", &truncated, 1000)
        .expect_err("removed DetWasm case must fail case count check");
    assert!(
        err_removed.contains("case count mismatch"),
        "unexpected removed-case error: {err_removed}"
    );
}

#[test]
fn lean_vs_rust_wasm_mem_differential_conformance() {
    let store = FixtureStore::workspace();
    let cases = store
        .load_detwasm_suite("detwasm_mem")
        .expect("load detwasm_mem fixture suite");
    assert_eq!(cases.len(), 155);

    for (idx, c) in cases.iter().enumerate() {
        assert!(
            parse_det_wasm(&c.wasm).is_ok(),
            "wasm.mem case #{idx} ({}) failed Rust parse_det_wasm",
            c.label
        );
    }

    if let Err(msg) = compare_fixture_batch(&cases) {
        panic!("wasm.mem fixture conformance failed: {msg}");
    }

    let (mut ok_i32, mut traps, mut total_fuel) = (0usize, 0usize, 0u64);
    for c in &cases {
        let mut parts = c.expected_output.split_whitespace();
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
            other => panic!(
                "unexpected wasm.mem fixture output tag: {other:?} in `{}`",
                c.expected_output
            ),
        }
    }
    eprintln!(
        "PASS: {} / {} wasm.mem fixture conformance cases matched identically (OK_I32={ok_i32}, TRAP={traps}, total_fuel={total_fuel}).",
        cases.len(),
        cases.len()
    );
    assert!(ok_i32 > 100 && traps > 25 && total_fuel > 1_000);
}

#[test]
fn lean_vs_rust_wasm_simd_differential_conformance() {
    let store = FixtureStore::workspace();
    let cases = store
        .load_detwasm_suite("detwasm_simd")
        .expect("load detwasm_simd fixture suite");
    assert_eq!(cases.len(), 250);

    for (idx, c) in cases.iter().enumerate() {
        assert!(
            parse_det_wasm(&c.wasm).is_ok(),
            "wasm.simd case #{idx} ({}) failed Rust parse_det_wasm",
            c.label
        );
    }

    if let Err(msg) = compare_fixture_batch(&cases) {
        panic!("wasm.simd fixture conformance failed: {msg}");
    }

    let (mut ok_v128, mut ok_i32, mut ok_none, mut traps, mut total_fuel) =
        (0usize, 0usize, 0usize, 0usize, 0u64);
    for c in &cases {
        let mut parts = c.expected_output.split_whitespace();
        match parts.next() {
            Some("OK_V128") => {
                ok_v128 += 1;
                let _hex = parts.next();
                let fuel = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
                if c.label.starts_with("simd_q16x4_fma_") && c.fuel == 512 {
                    assert!(
                        fuel < 60,
                        "expected 4-lane Q16 SIMD fuel < 60 for {}, got {fuel}",
                        c.label
                    );
                }
                total_fuel += fuel;
            }
            Some("OK_I32") => {
                ok_i32 += 1;
                let _v = parts.next();
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            Some("OK_NONE") => {
                ok_none += 1;
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            Some("TRAP") => {
                traps += 1;
                let _t = parts.next();
                total_fuel += parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
            other => panic!(
                "unexpected wasm.simd fixture output tag: {other:?} in `{}`",
                c.expected_output
            ),
        }
    }
    eprintln!(
        "PASS: {} / {} wasm.simd fixture conformance cases matched identically (OK_V128={ok_v128}, OK_I32={ok_i32}, OK_NONE={ok_none}, TRAP={traps}, total_fuel={total_fuel}).",
        cases.len(),
        cases.len()
    );
    assert_eq!(ok_v128 + ok_i32 + ok_none + traps, cases.len());
    assert!(ok_v128 > 180 && ok_i32 >= 16 && ok_none >= 2 && traps >= 30 && total_fuel > 3_000);
}

#[test]
fn lean_vs_rust_wasm_simd_decode_rejection_and_negative_mutation() {
    let store = FixtureStore::workspace();

    // 1. Decode-rejection parity: 12 float SIMD -> ForbiddenFloat, 6 unsupported 0xfd -> ForbiddenExtension(253).
    let reject_cases = store
        .load_detwasm_suite("detwasm_simd_reject")
        .expect("load detwasm_simd_reject fixture suite");
    assert_eq!(reject_cases.len(), 18);
    if let Err(msg) = compare_fixture_batch(&reject_cases) {
        panic!("wasm.simd decode rejection parity failed: {msg}");
    }
    assert_eq!(
        reject_cases
            .iter()
            .filter(|c| c.expected_output == "ERR ForbiddenFloat")
            .count(),
        12
    );
    assert_eq!(
        reject_cases
            .iter()
            .filter(|c| c.expected_output == "ERR ForbiddenExtension(253)")
            .count(),
        6
    );

    // 2. Negative mutation checks on a real v128 program:
    //    mutating i32x4.add (0xae 0x01) -> i32x4.sub (0xb1 0x01), flipping a v128 lane, or shifting fuel MUST fail!
    let neg_cases = store
        .load_detwasm_suite("detwasm_simd_negative_base")
        .expect("load detwasm_simd_negative_base");
    assert_eq!(neg_cases.len(), 1);
    let orig_case = &neg_cases[0];
    assert_eq!(
        orig_case.expected_output,
        "OK_V128 0b00000016000000210000002c000000 4"
    );
    assert!(compare_fixture_batch(&neg_cases).is_ok());

    // 2a. Mutate i32x4.add sub-opcode byte (0xae -> 0xb1 = i32x4.sub)
    let mut mutated_case = orig_case.clone();
    let pos = mutated_case
        .wasm
        .windows(3)
        .rposition(|w| w == [0xfd, 0xae, 0x01])
        .expect("locate i32x4.add encoding");
    mutated_case.wasm[pos + 1] = 0xb1;
    let err_op = compare_fixture_batch(&[mutated_case])
        .expect_err("comparator must reject mutated SIMD opcode");
    assert!(
        err_op.contains("09000000120000001b00000024000000")
            && err_op.contains("0b00000016000000210000002c000000"),
        "unexpected SIMD opcode mismatch: {err_op}"
    );

    // 2b. Flip 1 byte in lane 0 of the v128 hex response (SIMD lane flip)
    let mut bad_lane = orig_case.clone();
    bad_lane.expected_output = "OK_V128 0c00000016000000210000002c000000 4".to_string();
    assert!(
        compare_fixture_batch(&[bad_lane]).is_err(),
        "comparator must reject SIMD lane flip"
    );

    // 2c. Shift fuel_used by +1 (4 -> 5) and -1 (4 -> 3)
    let mut bad_fuel_plus = orig_case.clone();
    bad_fuel_plus.expected_output = "OK_V128 0b00000016000000210000002c000000 5".to_string();
    assert!(
        compare_fixture_batch(&[bad_fuel_plus]).is_err(),
        "comparator must reject SIMD fuel delta of +1"
    );

    let mut bad_fuel_minus = orig_case.clone();
    bad_fuel_minus.expected_output = "OK_V128 0b00000016000000210000002c000000 3".to_string();
    assert!(
        compare_fixture_batch(&[bad_fuel_minus]).is_err(),
        "comparator must reject SIMD fuel delta of -1"
    );
}
