#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::time::Instant;

use archive_discovery::falsify::{
    falsify, CheckerCase, FalsifyConfig, FalsifyTarget, FalsifyVerdict, DEFAULT_FALSIFY_SEED,
};
use archive_provers::holes::{HType, HTerm};
use archive_theories::bv::{
    C_BV32_ADD, C_BV32_EQ, C_BV32_ONE, C_BV32_ZERO, C_BV64_ADD, C_BV64_ONE, C_BV64_ZERO, TY_BV32,
    TY_BV64,
};
use holw_sdk::v2::V2_TY_IND;
use wrela_ir::{compile_wrela_file, elaborate_program, parse_program};

fn app2(c: u32, a: HTerm, b: HTerm) -> HTerm {
    HTerm::app(HTerm::app(HTerm::Const(c, vec![]), a), b)
}

#[test]
fn falsify_hol_goal_finds_counterexample_and_shrinks_deterministically() {
    let bv32 = HType::App(TY_BV32, vec![]);
    let x = HTerm::FVar(0, bv32.clone());
    // False claim: bv32_add(x, 1) == 0  (false for x = 0, true only for x = 0xffffffff)
    let goal = app2(
        C_BV32_EQ,
        app2(C_BV32_ADD, x, HTerm::Const(C_BV32_ONE, vec![])),
        HTerm::Const(C_BV32_ZERO, vec![]),
    );
    let cfg = FalsifyConfig::default();
    let r1 = falsify(&FalsifyTarget::HolGoal(goal.clone()), &cfg);
    let r2 = falsify(&FalsifyTarget::HolGoal(goal), &cfg);
    assert_eq!(r1.verdict, FalsifyVerdict::CounterexampleFound);
    assert_eq!(r1.verdict.exit_code(), 1);
    assert_eq!(r1.samples_tested, r2.samples_tested);
    assert_eq!(r1.shrink_steps, r2.shrink_steps);
    assert_eq!(r1.counterexample, r2.counterexample);
    let ce = r1.counterexample.expect("counterexample");
    assert_eq!(ce.kind, "bindings");
    assert_eq!(ce.bindings, vec![("v0".to_string(), "0x00000000".to_string())]);
}

#[test]
fn falsify_hol_goal_bv64_hex_encoding_and_true_property_passes() {
    let bv64 = HType::App(TY_BV64, vec![]);
    let x = HTerm::FVar(0, bv64.clone());
    let y = HTerm::FVar(1, bv64.clone());
    // True claim: bv64_add(x, y) == bv64_add(y, x)
    let comm = HTerm::eq_typed(
        bv64.clone(),
        app2(C_BV64_ADD, x.clone(), y.clone()),
        app2(C_BV64_ADD, y, x.clone()),
    );
    let cfg = FalsifyConfig::default();
    let t0 = Instant::now();
    let rep = falsify(&FalsifyTarget::HolGoal(comm), &cfg);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "PERF_GATE_FALSIFY: samples={} elapsed_ms={:.3}",
        rep.samples_tested, elapsed_ms
    );
    assert_eq!(rep.verdict, FalsifyVerdict::NoCounterexampleFound);
    assert_eq!(rep.verdict.exit_code(), 0);
    assert_eq!(rep.samples_tested, cfg.max_samples);
    assert!(
        elapsed_ms <= 200.0,
        "falsify perf gate failed: {elapsed_ms:.3} ms > 200 ms"
    );

    // JSON encodes seed > 2^53 as "0x..." string (Lock 2 §3.1)
    let json = rep.to_json();
    assert!(json.contains(&format!(r#""seed":"0x{:016x}""#, DEFAULT_FALSIFY_SEED)));

    // Unsupported fragment (`ind`) -> exit 2
    let ind_goal = HTerm::eq_typed(
        HType::App(V2_TY_IND, vec![]),
        HTerm::FVar(0, HType::App(V2_TY_IND, vec![])),
        HTerm::FVar(1, HType::App(V2_TY_IND, vec![])),
    );
    let unsup = falsify(&FalsifyTarget::HolGoal(ind_goal), &cfg);
    assert_eq!(unsup.verdict, FalsifyVerdict::UnsupportedFragment);
    assert_eq!(unsup.verdict.exit_code(), 2);

    // Zero budget -> Timeout (exit 2), NEVER truncated no_counterexample_found!
    let zero_cfg = FalsifyConfig {
        budget_ms: 0,
        ..cfg
    };
    let bv64_false = HTerm::eq_typed(
        bv64,
        app2(C_BV64_ADD, x, HTerm::Const(C_BV64_ONE, vec![])),
        HTerm::Const(C_BV64_ZERO, vec![]),
    );
    let to = falsify(&FalsifyTarget::HolGoal(bv64_false), &zero_cfg);
    assert_eq!(to.verdict, FalsifyVerdict::Timeout);
    assert_eq!(to.verdict.exit_code(), 2);
}

#[test]
fn falsify_checker_catches_false_accept_trap_and_accepts_sound_reject() {
    // 1. Always-accept ChkISA program: HALT 1 -> [22, 1, 0, 0]
    let always_accept = vec![22u8, 1, 0, 0];
    let corpus = vec![CheckerCase {
        claim_pkg: vec![0x01, 0x02, 0x03],
        cert: vec![0xAA, 0xBB, 0xCC, 0xDD],
        expect_accept: false,
    }];
    let rep = falsify(
        &FalsifyTarget::Checker {
            code: always_accept,
            corpus: corpus.clone(),
        },
        &FalsifyConfig::default(),
    );
    assert_eq!(rep.verdict, FalsifyVerdict::CounterexampleFound);
    let ce = rep.counterexample.expect("ce");
    assert_eq!(ce.expected, "reject");
    assert_eq!(ce.actual, "accept");
    // Cert shrinks down to empty!
    assert_eq!(ce.raw_input_hex, "");

    // 2. Trapping ChkISA program: DIVU r0, r0, r0 -> [5, 0, 0, 0] (0/0 => TRAP_DIV_ZERO)
    let div_zero = vec![5u8, 0, 0, 0];
    let rep_trap = falsify(
        &FalsifyTarget::Checker {
            code: div_zero,
            corpus: corpus.clone(),
        },
        &FalsifyConfig::default(),
    );
    assert_eq!(rep_trap.verdict, FalsifyVerdict::CounterexampleFound);
    assert_eq!(rep_trap.counterexample.expect("ce").actual, "trap");

    // 3. Sound reject ChkISA program: HALT 0 -> [22, 0, 0, 0]
    let always_reject = vec![22u8, 0, 0, 0];
    let rep_ok = falsify(
        &FalsifyTarget::Checker {
            code: always_reject,
            corpus,
        },
        &FalsifyConfig {
            max_samples: 256,
            ..FalsifyConfig::default()
        },
    );
    assert_eq!(rep_ok.verdict, FalsifyVerdict::NoCounterexampleFound);
}

#[test]
fn falsify_machine_passes_seats_and_catches_broken_invariant() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf();
    let seats_path = root.join("specs/contracts/seats.wrela");
    let prog = compile_wrela_file(&seats_path).expect("compile seats.wrela");
    let seats = prog.machines.values().next().expect("Seats machine");
    let rep_ok = falsify(
        &FalsifyTarget::Machine(seats.clone()),
        &FalsifyConfig {
            max_samples: 128,
            ..FalsifyConfig::default()
        },
    );
    assert_eq!(rep_ok.verdict, FalsifyVerdict::NoCounterexampleFound);

    // Broken machine whose invariant `count <= 1` can be violated by two `inc` events
    let broken_src = r#"
machine BrokenCounter {
  state count: U32 = 0
  on inc() {
    next count = count + 1
    reply Ok
  }
  invariant small: count <= 1
}
"#;
    let ast = parse_program(broken_src).expect("parse broken");
    let ir_prog = elaborate_program(&ast).expect("elab broken");
    let broken_m = ir_prog.machines.values().next().expect("BrokenCounter");
    let rep_bad = falsify(
        &FalsifyTarget::Machine(broken_m.clone()),
        &FalsifyConfig::default(),
    );
    assert_eq!(rep_bad.verdict, FalsifyVerdict::CounterexampleFound);
    let ce = rep_bad.counterexample.expect("event_trace");
    assert_eq!(ce.kind, "event_trace");
    assert!(!ce.trace.is_empty());
}
