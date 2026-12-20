#![forbid(unsafe_code)]

pub mod ast;
pub mod compose;
pub mod eval;
pub mod explain;
pub mod ir;
pub mod lexer;
pub mod parser;
pub mod typecheck;

use std::fmt;
use std::path::Path;

pub use ast::{CmpOp, OptDirection, ProgramAst};
pub use compose::{
    check_acyclic_views, compose_machine, compose_program, eval_composite_init,
    eval_composite_step, eval_composite_trace, eval_composite_view, validate_state_ownership,
    ComposeError, CompositeMachine, CompositeStepOutcome, CompositeTraceOutcome,
};
pub use eval::{
    eval_invariants, eval_machine_step, eval_machine_step_allowed, eval_machine_trace, eval_view,
    initial_state, EvalError, EventCall, MachineState, StepOutcome, TraceOutcome, Value,
};
pub use explain::{explain, explain_deploy, explain_program, format_expr};
pub use ir::{
    AccuracyContract, ChoiceDomain, DeployObjective, DeploySpec, DeployTarget, EventDecl, Guard,
    Invariant, IrBinaryOp, IrExpr, IrExprKind, IrType, IrUnaryOp, MachineIr, PartDecl,
    PartEventCall, ProgramIr, ProofObligation, ResourceLimit, StateField, Transition,
    TransitionUpdate, UnderspecChoice, ViewDecl,
};
pub use lexer::{lex, LexError, Span, Token, TokenKind};
pub use parser::{parse_program, ParseError};
pub use typecheck::{elaborate_program, TypeError};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WrelaError {
    Io(String),
    Parse(ParseError),
    Type(TypeError),
}

impl fmt::Display for WrelaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(s) => write!(f, "io error: {s}"),
            Self::Parse(e) => write!(f, "{e}"),
            Self::Type(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for WrelaError {}

impl From<ParseError> for WrelaError {
    fn from(e: ParseError) -> Self {
        Self::Parse(e)
    }
}

impl From<TypeError> for WrelaError {
    fn from(e: TypeError) -> Self {
        Self::Type(e)
    }
}

pub fn compile_wrela_source(source: &str) -> Result<ProgramIr, WrelaError> {
    let ast = parse_program(source)?;
    let ir = elaborate_program(&ast)?;
    Ok(ir)
}

pub fn compile_wrela_file(path: &Path) -> Result<ProgramIr, WrelaError> {
    let src = std::fs::read_to_string(path).map_err(|e| WrelaError::Io(e.to_string()))?;
    compile_wrela_source(&src)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::PathBuf;

    use crate::{
        compile_wrela_file, compile_wrela_source, eval_invariants, eval_machine_step_allowed,
        eval_machine_trace, eval_view, explain, explain_program, initial_state, DeployTarget,
        EventCall, IrType, Value,
    };

    fn seats_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/machines/seats.wrela")
    }

    #[test]
    fn parses_typechecks_explains_and_interprets_seats_wrela() {
        let prog = compile_wrela_file(&seats_path()).expect("compile seats.wrela");
        assert_eq!(prog.machines.len(), 1);
        assert_eq!(prog.deploys.len(), 1);

        let seats = &prog.machines["Seats"];
        assert_eq!(seats.types["Seat"], IrType::Range { start: 0, end: 3 });
        assert_eq!(seats.reply_variants, vec!["Booked", "Busy", "Released"]);
        assert_eq!(seats.finite_state_count(), Some(16));
        assert_eq!(seats.finite_event_count(), Some(8));
        assert_eq!(seats.finite_transition_count(), Some(128));

        let deploy = &prog.deploys[0];
        assert_eq!(deploy.machine, "Seats");
        assert_eq!(deploy.target, DeployTarget::WasmNarrow);
        assert_eq!(deploy.limits[0].metric, "code_size");
        assert_eq!(deploy.limits[0].normalized_value, 2048);
        assert_eq!(
            deploy.objective.as_ref().and_then(|o| o.budget_fuel),
            Some(1_000_000)
        );

        let dumped = explain(seats);
        assert!(dumped.contains("domain: finite (|S| = 16, |E| = 8, |S x E| = 128)"));
        assert!(dumped.contains("replies: [Booked=0, Busy=1, Released=2]"));
        assert!(dumped.contains("step_refinement: exhaustive forward simulation (128 state x event cases)"));
        assert!(dumped.contains("live_migration: abs_new(migrate(r)) == abs_old(r) across 16 states"));
        assert_eq!(dumped, explain(seats), "explain must be deterministic");
        assert!(explain_program(&prog).contains("deploy Seats on wasm.narrow"));

        // Architecture doc trace: reserve(2); reserve(2); release(2) -> Booked, Busy, Released, back to {}.
        let trace = vec![
            EventCall {
                name: "reserve".to_owned(),
                args: vec![Value::U32(2)],
            },
            EventCall {
                name: "reserve".to_owned(),
                args: vec![Value::U32(2)],
            },
            EventCall {
                name: "release".to_owned(),
                args: vec![Value::U32(2)],
            },
        ];
        let out = eval_machine_trace(seats, &trace).expect("eval seats trace");
        assert_eq!(
            out.replies,
            vec![
                Value::Reply("Booked".to_owned()),
                Value::Reply("Busy".to_owned()),
                Value::Reply("Released".to_owned()),
            ]
        );
        assert_eq!(out.final_state["taken"], Value::Set(BTreeSet::new()));
        let expected_free_all: BTreeSet<Value> = (0..=3).map(Value::U32).collect();
        assert_eq!(
            eval_view(seats, &out.final_state, "free", &[]).expect("eval free"),
            Value::Set(expected_free_all)
        );
    }

    #[test]
    fn supports_pr12_extensions_choose_part_contract_map_q16_history() {
        let src = r#"
            machine Tasks {
              type Id
              type User
              type Task = { owner: User, done: Bool }
              state tasks: Map<Id, Task> = {}
              view open(owner: User) = { id for (id, t) in tasks if t.owner == owner and not t.done }
              on put(id: Id, task: Task) {
                next tasks[id] = task
                reply Stored
              }
              on remove(id: Id) {
                next tasks = tasks.without(id)
                reply Removed
              }
            }

            machine Particle {
              state x: Q16 = 0
              state v: Q16 = 0
              view position = x
              part log: History<Q16>
              contract accuracy {
                require abs(x - x) <= 1
              }
              on tick(a: Q16, dt: Q16) {
                next x = x + v * dt
                next v = v + a * dt
                reply Stepped
              }
            }

            machine Allocator {
              type Slot = 0..3
              state used: Set<Slot> = {}
              view free = Slot.all - used
              invariant used <= Slot.all
              on alloc_any() {
                require free != {} else Full
                choose s in free
                next used = used + {s}
                reply Ok
              }
            }
        "#;
        let prog = compile_wrela_source(src).expect("compile extended machines");
        assert_eq!(prog.machines.len(), 3);
        assert_eq!(prog.machines["Particle"].parts.len(), 1);
        assert_eq!(prog.machines["Particle"].contracts.len(), 1);

        let alloc = &prog.machines["Allocator"];
        let init = initial_state(alloc).expect("init alloc");
        assert!(eval_invariants(alloc, &init).expect("inv"));
        let allowed = eval_machine_step_allowed(
            alloc,
            &init,
            &EventCall {
                name: "alloc_any".to_owned(),
                args: vec![],
            },
        )
        .expect("nondeterministic choose");
        assert_eq!(allowed.len(), 4, "choose s in free has 4 valid outcomes");
        assert!(explain(alloc).contains("choose s in view.free"));
    }

    #[test]
    fn rejects_invalid_types_and_duplicate_next_updates() {
        let bad = r#"
            machine Bad {
              type Seat = 0..3
              state taken: Set<Seat> = {}
              on oops(s: Seat) {
                next taken = taken + {s}
                next taken = taken - {s}
                reply Done
              }
            }
        "#;
        assert!(compile_wrela_source(bad).is_err());

        let bad_guard = r#"
            machine BadGuard {
              type Seat = 0..3
              state taken: Set<Seat> = {}
              on oops(s: Seat) {
                require s else Err
                reply Done
              }
            }
        "#;
        assert!(compile_wrela_source(bad_guard).is_err());
    }

    #[test]
    fn compiles_explains_and_composes_pr12_archive_machines() {
        use std::collections::BTreeMap;

        use crate::{
            compose_machine, eval_composite_init, eval_composite_step, eval_composite_view,
        };

        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/machines");
        let store_prog = compile_wrela_file(&dir.join("store.wrela")).expect("compile store.wrela");
        let universe_prog =
            compile_wrela_file(&dir.join("universe.wrela")).expect("compile universe.wrela");
        let history_prog =
            compile_wrela_file(&dir.join("history.wrela")).expect("compile history.wrela");
        let obs_prog =
            compile_wrela_file(&dir.join("observatory.wrela")).expect("compile observatory.wrela");

        assert_eq!(store_prog.deploys[0].target, DeployTarget::WasmMem);
        assert_eq!(universe_prog.deploys[0].target, DeployTarget::WasmMem);
        assert_eq!(obs_prog.deploys[0].target, DeployTarget::WasmMem);

        let store = &store_prog.machines["Store"];
        assert!(explain(store).contains("view open(owner: 0..7)"));

        // Execute Store IR interpreter: put, assign (owner change), complete, remove, view open.
        let mut task0 = BTreeMap::new();
        task0.insert("owner".to_owned(), Value::U32(1));
        task0.insert("done".to_owned(), Value::Bool(false));
        let store_trace = vec![
            EventCall {
                name: "put".to_owned(),
                args: vec![Value::U32(5), Value::Record(task0)],
            },
            EventCall {
                name: "assign".to_owned(),
                args: vec![Value::U32(5), Value::U32(2)],
            },
            EventCall {
                name: "complete".to_owned(),
                args: vec![Value::U32(5)],
            },
            EventCall {
                name: "remove".to_owned(),
                args: vec![Value::U32(5)],
            },
        ];
        let store_out = eval_machine_trace(store, &store_trace).expect("eval store trace");
        assert_eq!(
            store_out.replies,
            vec![
                Value::Reply("Stored".to_owned()),
                Value::Reply("Assigned".to_owned()),
                Value::Reply("Completed".to_owned()),
                Value::Reply("Removed".to_owned()),
            ]
        );
        assert_eq!(
            eval_view(store, &store_out.final_state, "open", &[Value::U32(2)]).expect("view open"),
            Value::Set(BTreeSet::new())
        );

        // Execute Universe IR interpreter: verify x uses OLD velocity!
        let universe = &universe_prog.machines["Universe"];
        assert!(explain(universe).contains("accuracy_contract(euler_accuracy)"));
        let u_trace = vec![
            EventCall {
                name: "tick".to_owned(),
                args: vec![Value::Q16(65536), Value::Q16(65536)], // a=1.0, dt=1.0: x=0+0*1=0, v=0+1*1=1
            },
            EventCall {
                name: "tick".to_owned(),
                args: vec![Value::Q16(65536), Value::Q16(65536)], // x=0+1*1=1, v=1+1*1=2
            },
        ];
        let u_out = eval_machine_trace(universe, &u_trace).expect("eval universe");
        assert_eq!(u_out.final_state["x"], Value::Q16(65536));
        assert_eq!(u_out.final_state["v"], Value::Q16(131072));

        // Compose Observatory from Universe + History and verify flattening, cross-part views, and rollback!
        let mut all_machines = BTreeMap::new();
        all_machines.insert("Universe".to_owned(), universe.clone());
        all_machines.insert(
            "History".to_owned(),
            history_prog.machines["History"].clone(),
        );
        all_machines.insert(
            "Observatory".to_owned(),
            obs_prog.machines["Observatory"].clone(),
        );

        let obs = compose_machine(&all_machines, "Observatory").expect("compose Observatory");
        let obs_explain = explain(&obs.flattened);
        assert!(obs_explain.contains("state universe::x: Q16 = 0"));
        assert!(obs_explain.contains("state history::count: U32 = 0"));
        assert!(obs_explain.contains("view drift: Q16 = (view.current_position - view.last_recorded)"));

        let mut st = eval_composite_init(&obs).expect("init Observatory");
        // Fill all 16 history slots via step_and_record(a=1.0, dt=0.5).
        for i in 0..16u32 {
            let res = eval_composite_step(
                &obs,
                &st,
                &EventCall {
                    name: "step_and_record".to_owned(),
                    args: vec![Value::Q16(65536), Value::Q16(32768)],
                },
            )
            .expect("step_and_record");
            assert!(!res.rolled_back, "step {i} must commit");
            assert_eq!(res.reply, Value::Reply("Observed".to_owned()));
            st = res.next_state;
        }
        assert_eq!(
            eval_composite_view(&obs, &st, "recorded_count", &[]).expect("recorded_count"),
            Value::U32(16)
        );
        let pos_before_full =
            eval_composite_view(&obs, &st, "current_position", &[]).expect("current_position");

        // 17th step_and_record: universe.tick succeeds, THEN history.record hits Full -> ATOMIC ROLLBACK!
        let rolled = eval_composite_step(
            &obs,
            &st,
            &EventCall {
                name: "step_and_record".to_owned(),
                args: vec![Value::Q16(65536), Value::Q16(32768)],
            },
        )
        .expect("17th step triggers rollback");
        assert!(rolled.rolled_back);
        assert!(rolled.guard_failed);
        assert_eq!(rolled.failed_part.as_deref(), Some("history"));
        assert_eq!(rolled.reply, Value::Reply("Full".to_owned()));
        assert_eq!(rolled.next_state, st, "universe::x and universe::v must not leak");
        assert_eq!(
            eval_composite_view(&obs, &rolled.next_state, "current_position", &[]).expect("pos"),
            pos_before_full
        );
    }
}
