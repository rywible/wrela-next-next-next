#![forbid(unsafe_code)]

pub mod ast;
pub mod eval;
pub mod explain;
pub mod ir;
pub mod lexer;
pub mod parser;
pub mod typecheck;

use std::fmt;
use std::path::Path;

pub use ast::{CmpOp, OptDirection, ProgramAst};
pub use eval::{
    eval_invariants, eval_machine_step, eval_machine_step_allowed, eval_machine_trace, eval_view,
    initial_state, EvalError, EventCall, MachineState, StepOutcome, TraceOutcome, Value,
};
pub use explain::{explain, explain_deploy, explain_program, format_expr};
pub use ir::{
    AccuracyContract, ChoiceDomain, DeployObjective, DeploySpec, DeployTarget, EventDecl, Guard,
    Invariant, IrBinaryOp, IrExpr, IrExprKind, IrType, IrUnaryOp, MachineIr, PartDecl, ProgramIr,
    ProofObligation, ResourceLimit, StateField, Transition, TransitionUpdate, UnderspecChoice,
    ViewDecl,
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
}
