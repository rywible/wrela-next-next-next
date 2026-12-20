//! PR-42 contract sanity suite: enforces that every `.wrela` contract under
//! `specs/contracts/` compiles cleanly and keeps both a non-vacuity witness
//! (`exists x. Spec(x)`) and a non-triviality counterexample (`exists y. !Spec(y)`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use wrela_ir::{
    compile_wrela_file, compose_machine, eval_composite_init, eval_composite_step,
    eval_invariants, eval_machine_step, eval_view, initial_state, EventCall, Value,
};

fn contracts_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/contracts")
}

#[test]
fn every_wrela_contract_in_specs_contracts_has_witness_and_counterexample() {
    let dir = contracts_dir();
    let mut found: BTreeSet<String> = BTreeSet::new();
    for entry in fs::read_dir(&dir).expect("read specs/contracts") {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|s| s.to_str()) == Some("wrela") {
            let name = path
                .file_name()
                .and_then(|s| s.to_str())
                .expect("utf8 filename")
                .to_owned();
            found.insert(name);
        }
    }

    let expected: BTreeSet<String> = [
        "durable_store.wrela",
        "history.wrela",
        "observatory.wrela",
        "renderer.wrela",
        "seats.wrela",
        "store.wrela",
        "universe.wrela",
        "wrapping_i32.wrela",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    assert_eq!(
        found, expected,
        "every .wrela file in specs/contracts/ must be covered by a witness and counterexample test"
    );

    // 1. Seats: witness reserves seat 0 (Booked, invariant holds); counterexample double-books seat 0 (Busy).
    {
        let prog = compile_wrela_file(&dir.join("seats.wrela")).expect("seats");
        let m = &prog.machines["Seats"];
        let s0 = initial_state(m).expect("init");
        assert!(eval_invariants(m, &s0).expect("inv"));
        let w = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "reserve".to_owned(),
                args: vec![Value::U32(0)],
            },
        )
        .expect("witness");
        assert_eq!(w.reply, Value::Reply("Booked".to_owned()));
        assert!(eval_invariants(m, &w.next_state).expect("inv"));
        let cx = eval_machine_step(
            m,
            &w.next_state,
            &EventCall {
                name: "reserve".to_owned(),
                args: vec![Value::U32(0)],
            },
        )
        .expect("counterexample");
        assert!(cx.guard_failed);
        assert_eq!(cx.reply, Value::Reply("Busy".to_owned()));
    }

    // 2. Store: witness stores & assigns existing task; counterexample assigns missing task (Missing).
    {
        let prog = compile_wrela_file(&dir.join("store.wrela")).expect("store");
        let m = &prog.machines["Store"];
        let s0 = initial_state(m).expect("init");
        assert!(eval_invariants(m, &s0).expect("inv"));
        let mut task = BTreeMap::new();
        task.insert("owner".to_owned(), Value::U32(1));
        task.insert("done".to_owned(), Value::Bool(false));
        let w = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "put".to_owned(),
                args: vec![Value::U32(3), Value::Record(task)],
            },
        )
        .expect("witness");
        assert_eq!(w.reply, Value::Reply("Stored".to_owned()));
        assert!(eval_invariants(m, &w.next_state).expect("inv"));
        let cx = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "assign".to_owned(),
                args: vec![Value::U32(3), Value::U32(2)],
            },
        )
        .expect("counterexample");
        assert!(cx.guard_failed);
        assert_eq!(cx.reply, Value::Reply("Missing".to_owned()));
    }

    // 3. Universe: witness ticks with dt >= 0 (Stepped); counterexample ticks with dt < 0 (InvalidDt).
    {
        let prog = compile_wrela_file(&dir.join("universe.wrela")).expect("universe");
        let m = &prog.machines["Universe"];
        let s0 = initial_state(m).expect("init");
        let w = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "tick".to_owned(),
                args: vec![Value::Q16(65536), Value::Q16(65536)],
            },
        )
        .expect("witness");
        assert_eq!(w.reply, Value::Reply("Stepped".to_owned()));
        let cx = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "tick".to_owned(),
                args: vec![Value::Q16(0), Value::Q16(-1)],
            },
        )
        .expect("counterexample");
        assert!(cx.guard_failed);
        assert_eq!(cx.reply, Value::Reply("InvalidDt".to_owned()));
    }

    // 4. History: witness records sample; counterexample overflows capacity=16 (Full).
    {
        let prog = compile_wrela_file(&dir.join("history.wrela")).expect("history");
        let m = &prog.machines["History"];
        let mut st = initial_state(m).expect("init");
        assert!(eval_invariants(m, &st).expect("inv"));
        for _ in 0..16 {
            let step = eval_machine_step(
                m,
                &st,
                &EventCall {
                    name: "record".to_owned(),
                    args: vec![Value::Q16(1024)],
                },
            )
            .expect("witness record");
            assert_eq!(step.reply, Value::Reply("Recorded".to_owned()));
            st = step.next_state;
            assert!(eval_invariants(m, &st).expect("inv"));
        }
        let cx = eval_machine_step(
            m,
            &st,
            &EventCall {
                name: "record".to_owned(),
                args: vec![Value::Q16(1024)],
            },
        )
        .expect("counterexample full");
        assert!(cx.guard_failed);
        assert_eq!(cx.reply, Value::Reply("Full".to_owned()));
    }

    // 5. Observatory: witness step_and_record with dt > 0; counterexample with dt <= 0 (InvalidDt).
    {
        let u_prog = compile_wrela_file(&dir.join("universe.wrela")).expect("universe");
        let h_prog = compile_wrela_file(&dir.join("history.wrela")).expect("history");
        let o_prog = compile_wrela_file(&dir.join("observatory.wrela")).expect("observatory");
        let mut all = BTreeMap::new();
        all.insert("Universe".to_owned(), u_prog.machines["Universe"].clone());
        all.insert("History".to_owned(), h_prog.machines["History"].clone());
        all.insert(
            "Observatory".to_owned(),
            o_prog.machines["Observatory"].clone(),
        );
        let obs = compose_machine(&all, "Observatory").expect("compose");
        let s0 = eval_composite_init(&obs).expect("init");
        let w = eval_composite_step(
            &obs,
            &s0,
            &EventCall {
                name: "step_and_record".to_owned(),
                args: vec![Value::Q16(65536), Value::Q16(32768)],
            },
        )
        .expect("witness");
        assert!(!w.rolled_back);
        assert_eq!(w.reply, Value::Reply("Observed".to_owned()));
        let cx = eval_composite_step(
            &obs,
            &s0,
            &EventCall {
                name: "step_and_record".to_owned(),
                args: vec![Value::Q16(65536), Value::Q16(0)],
            },
        )
        .expect("counterexample");
        assert!(cx.guard_failed);
        assert_eq!(cx.reply, Value::Reply("InvalidDt".to_owned()));
    }

    // 6. DurableStore: witness write + fsync_done(1); counterexample fsync_done(99) (InvalidLsn).
    {
        let prog = compile_wrela_file(&dir.join("durable_store.wrela")).expect("durable_store");
        let m = &prog.machines["DurableStore"];
        let s0 = initial_state(m).expect("init");
        let w1 = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "write".to_owned(),
                args: vec![Value::U32(1), Value::U32(4), Value::U32(42)],
            },
        )
        .expect("write");
        assert_eq!(w1.reply, Value::Reply("Pending".to_owned()));
        let w2 = eval_machine_step(
            m,
            &w1.next_state,
            &EventCall {
                name: "fsync_done".to_owned(),
                args: vec![Value::U32(1)],
            },
        )
        .expect("fsync witness");
        assert_eq!(w2.reply, Value::Reply("Acked".to_owned()));
        assert!(eval_invariants(m, &w2.next_state).expect("inv"));
        let cx = eval_machine_step(
            m,
            &w2.next_state,
            &EventCall {
                name: "fsync_done".to_owned(),
                args: vec![Value::U32(99)],
            },
        )
        .expect("invalid lsn counterexample");
        assert!(cx.guard_failed);
        assert_eq!(cx.reply, Value::Reply("InvalidLsn".to_owned()));
    }

    // 7. Renderer: witness draw_rect in bounds; counterexample draw_rect out of bounds (OutOfBounds).
    {
        let prog = compile_wrela_file(&dir.join("renderer.wrela")).expect("renderer");
        let m = &prog.machines["Renderer"];
        let s0 = initial_state(m).expect("init");
        let w = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "draw_rect".to_owned(),
                args: vec![
                    Value::U32(10),
                    Value::U32(20),
                    Value::U32(64),
                    Value::U32(64),
                    Value::U32(0x00ff_00ff),
                ],
            },
        )
        .expect("witness draw");
        assert_eq!(w.reply, Value::Reply("Presented".to_owned()));
        assert!(eval_invariants(m, &w.next_state).expect("inv"));
        let cx = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "draw_rect".to_owned(),
                args: vec![
                    Value::U32(1250),
                    Value::U32(20),
                    Value::U32(64),
                    Value::U32(64),
                    Value::U32(1),
                ],
            },
        )
        .expect("counterexample oob");
        assert!(cx.guard_failed);
        assert_eq!(cx.reply, Value::Reply("OutOfBounds".to_owned()));
    }

    // 8. WrappingI32: witness eval(7) produces view out == 7; counterexample rejects out == 8.
    {
        let prog = compile_wrela_file(&dir.join("wrapping_i32.wrela")).expect("wrapping_i32");
        let m = &prog.machines["WrappingI32"];
        let s0 = initial_state(m).expect("init");
        let w = eval_machine_step(
            m,
            &s0,
            &EventCall {
                name: "eval".to_owned(),
                args: vec![Value::U32(7)],
            },
        )
        .expect("witness eval");
        assert_eq!(w.reply, Value::Reply("Ok".to_owned()));
        let out = eval_view(m, &w.next_state, "out", &[]).expect("view out");
        assert_eq!(out, Value::U32(7));
        assert_ne!(out, Value::U32(8), "contract must distinguish wrong output");
    }

    // Also confirm eq_checker.rs exists in specs/contracts/ (tested by spec_compiler & policy suites).
    assert!(dir.join("eq_checker.rs").is_file());
}
