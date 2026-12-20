//! Deterministic `.wrela` lexical/parse/typecheck/effect-contract checker and
//! depth-ordered BFS state-space explorer (PR-41).
//!
//! Because BFS explores states in strictly non-decreasing trace depth (`0, 1, 2, ...`),
//! the first counterexample found for any violated guard, invariant, or effect-ordering
//! rule is provably a shortest concrete counterexample trace within the explored bound.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use wrela_ir::{
    elaborate_program, eval_machine_step_allowed, format_expr, initial_state, parse_program,
    source_line_at, EmittedEffect, EventCall, EventDecl, Invariant, IrExpr, IrExprKind, IrType,
    MachineIr, MachineState, ProgramIr, Span, TransitionUpdate, Value,
};

pub const CHECK_SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagnosticSeverity {
    Error,
    Warning,
}

impl DiagnosticSeverity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DiagnosticKind {
    MissingRequireGuard,
    InvariantViolation,
    EffectViolation,
    TypeError,
    ParseError,
}

impl DiagnosticKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MissingRequireGuard => "missing_require_guard",
            Self::InvariantViolation => "invariant_violation",
            Self::EffectViolation => "effect_violation",
            Self::TypeError => "type_error",
            Self::ParseError => "parse_error",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceSpan {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub end_line: usize,
    pub end_column: usize,
    pub source_line: String,
}

impl SourceSpan {
    pub fn from_span(file: impl Into<String>, source: &str, span: Span) -> Self {
        let loc = span.resolve_in_source(source);
        Self {
            file: file.into(),
            line: loc.line,
            column: loc.column,
            end_line: loc.end_line,
            end_column: loc.end_column,
            source_line: loc.source_line,
        }
    }

    pub fn at_line_col(file: impl Into<String>, source: &str, line: usize, column: usize) -> Self {
        let line = line.max(1);
        let column = column.max(1);
        let source_line = source_line_at(source, line);
        let end_column = source_line.len().max(column);
        Self {
            file: file.into(),
            line,
            column,
            end_line: line,
            end_column,
            source_line,
        }
    }

    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"file":"#);
        push_json_str(out, &self.file);
        let _ = write!(
            out,
            r#","line":{},"column":{},"end_line":{},"end_column":{},"source_line":"#,
            self.line, self.column, self.end_line, self.end_column
        );
        push_json_str(out, &self.source_line);
        out.push('}');
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedEffectTrace {
    pub name: String,
    pub args: Vec<String>,
}

impl EmittedEffectTrace {
    pub fn from_ir(eff: &EmittedEffect) -> Self {
        Self {
            name: eff.name.clone(),
            args: eff.args.iter().map(format_value).collect(),
        }
    }

    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"name":"#);
        push_json_str(out, &self.name);
        out.push_str(r#","args":["#);
        for (i, a) in self.args.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_json_str(out, a);
        }
        out.push_str("]}");
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CounterexampleStep {
    pub step: usize,
    pub event: String,
    pub args: Vec<String>,
    pub state_before: BTreeMap<String, String>,
    pub state_after: BTreeMap<String, String>,
    pub emitted_effects: Vec<EmittedEffectTrace>,
}

impl CounterexampleStep {
    pub fn push_json(&self, out: &mut String) {
        let _ = write!(out, r#"{{"step":{},"event":"#, self.step);
        push_json_str(out, &self.event);
        out.push_str(r#","args":["#);
        for (i, a) in self.args.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_json_str(out, a);
        }
        out.push_str(r#"],"state_before":"#);
        push_string_map_json(out, &self.state_before);
        out.push_str(r#","state_after":"#);
        push_string_map_json(out, &self.state_after);
        out.push_str(r#","emitted_effects":["#);
        for (i, ef) in self.emitted_effects.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            ef.push_json(out);
        }
        out.push_str("]}");
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckDiagnostic {
    pub code: String,
    pub severity: DiagnosticSeverity,
    pub kind: DiagnosticKind,
    pub clause_name: String,
    pub span: SourceSpan,
    pub message: String,
    pub counterexample_trace: Vec<CounterexampleStep>,
}

impl CheckDiagnostic {
    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"code":"#);
        push_json_str(out, &self.code);
        out.push_str(r#","severity":"#);
        push_json_str(out, self.severity.as_str());
        out.push_str(r#","kind":"#);
        push_json_str(out, self.kind.as_str());
        out.push_str(r#","clause_name":"#);
        push_json_str(out, &self.clause_name);
        out.push_str(r#","span":"#);
        self.span.push_json(out);
        out.push_str(r#","message":"#);
        push_json_str(out, &self.message);
        out.push_str(r#","counterexample_trace":["#);
        for (i, step) in self.counterexample_trace.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            step.push_json(out);
        }
        out.push_str("]}");
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractSummary {
    pub effect_equiv: String,
    pub state_fields: usize,
    pub events: usize,
    pub invariants: Vec<String>,
    pub effects: Vec<String>,
    pub buffers: Vec<String>,
    pub contracts: Vec<String>,
}

impl ContractSummary {
    pub fn from_ir(prog: &ProgramIr, ir: &MachineIr) -> Self {
        Self {
            effect_equiv: prog.effective_effect_equiv(&ir.name).to_string(),
            state_fields: ir.state_fields.len(),
            events: ir.events.len(),
            invariants: ir.invariants.iter().map(|i| i.name.clone()).collect(),
            effects: ir.effects.iter().map(|e| e.name.clone()).collect(),
            buffers: ir.buffers.iter().map(|b| b.name.clone()).collect(),
            contracts: ir.contracts.iter().map(|c| c.name.clone()).collect(),
        }
    }

    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"effect_equiv":"#);
        push_json_str(out, &self.effect_equiv);
        let _ = write!(
            out,
            r#","state_fields":{},"events":{},"invariants":"#,
            self.state_fields, self.events
        );
        push_str_array_json(out, &self.invariants);
        out.push_str(r#","effects":"#);
        push_str_array_json(out, &self.effects);
        out.push_str(r#","buffers":"#);
        push_str_array_json(out, &self.buffers);
        out.push_str(r#","contracts":"#);
        push_str_array_json(out, &self.contracts);
        out.push('}');
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MachineCheckConfig {
    pub max_depth: usize,
    pub max_states: usize,
    pub max_transitions: usize,
}

impl Default for MachineCheckConfig {
    fn default() -> Self {
        Self {
            max_depth: 6,
            max_states: 256,
            max_transitions: 2_048,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckReport {
    pub schema_version: u32,
    pub ok: bool,
    pub machine: String,
    pub file: String,
    pub states_explored: usize,
    pub transitions_explored: usize,
    pub max_depth_reached: usize,
    pub exhaustive: bool,
    pub contract_summary: Option<ContractSummary>,
    pub diagnostics: Vec<CheckDiagnostic>,
}

impl CheckReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(1024);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"ok":{},"machine":"#,
            self.schema_version,
            if self.ok { "true" } else { "false" }
        );
        push_json_str(&mut out, &self.machine);
        out.push_str(r#","file":"#);
        push_json_str(&mut out, &self.file);
        let _ = write!(
            out,
            r#","states_explored":{},"transitions_explored":{},"max_depth_reached":{},"exhaustive":{},"contract_summary":"#,
            self.states_explored,
            self.transitions_explored,
            self.max_depth_reached,
            if self.exhaustive { "true" } else { "false" }
        );
        match &self.contract_summary {
            Some(cs) => cs.push_json(&mut out),
            None => out.push_str("null"),
        }
        out.push_str(r#","diagnostics":["#);
        for (i, d) in self.diagnostics.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            d.push_json(&mut out);
        }
        out.push_str("]}\n");
        out
    }

    pub fn to_text(&self) -> String {
        let mut out = String::new();
        if self.ok {
            let _ = writeln!(
                out,
                "CHECK_OK machine={} file={} states_explored={} transitions_explored={} max_depth={} exhaustive={}",
                self.machine,
                self.file,
                self.states_explored,
                self.transitions_explored,
                self.max_depth_reached,
                self.exhaustive
            );
            if let Some(ref cs) = self.contract_summary {
                let _ = writeln!(
                    out,
                    "  contract: effect_equiv={} state_fields={} events={} invariants={} effects={} buffers={}",
                    cs.effect_equiv,
                    cs.state_fields,
                    cs.events,
                    cs.invariants.len(),
                    cs.effects.len(),
                    cs.buffers.len()
                );
            }
        } else {
            let _ = writeln!(
                out,
                "CHECK_FAILED machine={} file={} diagnostics={} states_explored={} transitions_explored={}",
                self.machine,
                self.file,
                self.diagnostics.len(),
                self.states_explored,
                self.transitions_explored
            );
            for d in &self.diagnostics {
                let _ = writeln!(
                    out,
                    "  [{}] {} ({}) at {}:{}:{}: {}",
                    d.code,
                    d.kind.as_str(),
                    d.clause_name,
                    d.span.file,
                    d.span.line,
                    d.span.column,
                    d.message
                );
                if !d.span.source_line.is_empty() {
                    let _ = writeln!(out, "    | {}", d.span.source_line);
                }
                if !d.counterexample_trace.is_empty() {
                    let _ = writeln!(
                        out,
                        "    counterexample (len={}):",
                        d.counterexample_trace.len()
                    );
                    for s in &d.counterexample_trace {
                        let _ = writeln!(
                            out,
                            "      step {}: {}({})",
                            s.step,
                            s.event,
                            s.args.join(", ")
                        );
                    }
                }
            }
        }
        out
    }
}

/// Checks a `.wrela` file on disk with lexical/parse/typecheck/effect-contract
/// checks and depth-ordered BFS state-space exploration.
pub fn check_wrela_file(path: &Path, config: MachineCheckConfig) -> Result<CheckReport, String> {
    let source =
        fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    Ok(check_wrela_source(&path.to_string_lossy(), &source, config))
}

/// Checks `.wrela` source text (with its logical file path for exact spans).
pub fn check_wrela_source(
    file_path: &str,
    source: &str,
    config: MachineCheckConfig,
) -> CheckReport {
    let ast = match parse_program(source) {
        Ok(ast) => ast,
        Err(e) => {
            let span = SourceSpan::at_line_col(file_path, source, e.line, e.col);
            return CheckReport {
                schema_version: CHECK_SCHEMA_VERSION,
                ok: false,
                machine: "<parse_error>".to_owned(),
                file: file_path.to_owned(),
                states_explored: 0,
                transitions_explored: 0,
                max_depth_reached: 0,
                exhaustive: false,
                contract_summary: None,
                diagnostics: vec![CheckDiagnostic {
                    code: "E_PARSE".to_owned(),
                    severity: DiagnosticSeverity::Error,
                    kind: DiagnosticKind::ParseError,
                    clause_name: "syntax".to_owned(),
                    span,
                    message: e.message,
                    counterexample_trace: Vec::new(),
                }],
            };
        }
    };

    let prog = match elaborate_program(&ast) {
        Ok(p) => p,
        Err(e) => {
            let span = match e.span {
                Some(sp) => SourceSpan::from_span(file_path, source, sp),
                None => SourceSpan::at_line_col(file_path, source, 1, 1),
            };
            let machine = ast
                .machines
                .first()
                .map_or_else(|| "<type_error>".to_owned(), |m| m.name.clone());
            return CheckReport {
                schema_version: CHECK_SCHEMA_VERSION,
                ok: false,
                machine,
                file: file_path.to_owned(),
                states_explored: 0,
                transitions_explored: 0,
                max_depth_reached: 0,
                exhaustive: false,
                contract_summary: None,
                diagnostics: vec![CheckDiagnostic {
                    code: "E_TYPE".to_owned(),
                    severity: DiagnosticSeverity::Error,
                    kind: DiagnosticKind::TypeError,
                    clause_name: "typecheck".to_owned(),
                    span,
                    message: e.message,
                    counterexample_trace: Vec::new(),
                }],
            };
        }
    };

    let primary = prog
        .deploys
        .first()
        .and_then(|d| prog.machines.get(&d.machine))
        .or_else(|| prog.machines.values().next());
    let Some(ir) = primary else {
        return CheckReport {
            schema_version: CHECK_SCHEMA_VERSION,
            ok: false,
            machine: "<empty>".to_owned(),
            file: file_path.to_owned(),
            states_explored: 0,
            transitions_explored: 0,
            max_depth_reached: 0,
            exhaustive: false,
            contract_summary: None,
            diagnostics: vec![CheckDiagnostic {
                code: "E_EMPTY_PROGRAM".to_owned(),
                severity: DiagnosticSeverity::Error,
                kind: DiagnosticKind::ParseError,
                clause_name: "program".to_owned(),
                span: SourceSpan::at_line_col(file_path, source, 1, 1),
                message: "wrela source contains no machine declarations".to_owned(),
                counterexample_trace: Vec::new(),
            }],
        };
    };

    check_machine_ir(file_path, source, &prog, ir, config)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
struct EffectProtocolState {
    highest_wal_lsn: u32,
    highest_fsync_lsn: u32,
    durable_lsn: u32,
}

#[derive(Debug, Clone)]
struct BfsNode {
    state: MachineState,
    eff_state: EffectProtocolState,
    trace: Vec<CounterexampleStep>,
}

/// Runs depth-ordered BFS over `ir`, verifying every `require` guard, state
/// `invariant`, accuracy `contract`, and effect-ordering/crash-safety invariant.
pub fn check_machine_ir(
    file_path: &str,
    source: &str,
    prog: &ProgramIr,
    ir: &MachineIr,
    config: MachineCheckConfig,
) -> CheckReport {
    let summary = ContractSummary::from_ir(prog, ir);
    let init = match initial_state(ir) {
        Ok(s) => s,
        Err(e) => {
            return CheckReport {
                schema_version: CHECK_SCHEMA_VERSION,
                ok: false,
                machine: ir.name.clone(),
                file: file_path.to_owned(),
                states_explored: 0,
                transitions_explored: 0,
                max_depth_reached: 0,
                exhaustive: false,
                contract_summary: Some(summary),
                diagnostics: vec![CheckDiagnostic {
                    code: "E_INIT".to_owned(),
                    severity: DiagnosticSeverity::Error,
                    kind: DiagnosticKind::InvariantViolation,
                    clause_name: "initial_state".to_owned(),
                    span: SourceSpan::from_span(file_path, source, ir.span),
                    message: format!("failed to evaluate initial state: {e}"),
                    counterexample_trace: Vec::new(),
                }],
            };
        }
    };

    let mut diagnostics = Vec::new();
    let mut seen_diag_keys: BTreeSet<(DiagnosticKind, String)> = BTreeSet::new();

    // Depth 0: check invariants & accuracy contracts on initial state.
    for inv in &ir.invariants {
        if !eval_single_invariant_holds(ir, &init, inv) {
            push_unique_diag(
                &mut diagnostics,
                &mut seen_diag_keys,
                CheckDiagnostic {
                    code: "E_INVARIANT_VIOLATION".to_owned(),
                    severity: DiagnosticSeverity::Error,
                    kind: DiagnosticKind::InvariantViolation,
                    clause_name: inv.name.clone(),
                    span: SourceSpan::from_span(file_path, source, inv.span),
                    message: format!(
                        "invariant `{}` ({}) does not hold in initial state",
                        inv.name,
                        format_expr(&inv.expr)
                    ),
                    counterexample_trace: Vec::new(),
                },
            );
        }
    }
    for c in &ir.contracts {
        for cl in &c.clauses {
            if !eval_bool_clause(ir, &init, cl) {
                push_unique_diag(
                    &mut diagnostics,
                    &mut seen_diag_keys,
                    CheckDiagnostic {
                        code: "E_CONTRACT_VIOLATION".to_owned(),
                        severity: DiagnosticSeverity::Error,
                        kind: DiagnosticKind::InvariantViolation,
                        clause_name: c.name.clone(),
                        span: SourceSpan::from_span(file_path, source, c.span),
                        message: format!(
                            "contract `{}` clause `{}` does not hold in initial state",
                            c.name,
                            format_expr(cl)
                        ),
                        counterexample_trace: Vec::new(),
                    },
                );
            }
        }
    }

    let machine_consts = collect_machine_u32_consts(ir);
    let is_wal_machine = ir.effects.iter().any(|e| e.name == "WalAppend")
        && ir.effects.iter().any(|e| e.name == "Fsync")
        && ir.effects.iter().any(|e| e.name == "Respond");

    let mut visited: BTreeSet<(MachineState, EffectProtocolState)> = BTreeSet::new();
    let mut queue: VecDeque<BfsNode> = VecDeque::new();
    let init_eff = EffectProtocolState::default();
    visited.insert((init.clone(), init_eff));
    queue.push_back(BfsNode {
        state: init,
        eff_state: init_eff,
        trace: Vec::new(),
    });

    let mut states_explored = 0usize;
    let mut transitions_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut truncated = false;

    while let Some(node) = queue.pop_front() {
        states_explored += 1;
        let depth = node.trace.len();
        max_depth_reached = max_depth_reached.max(depth);
        if depth >= config.max_depth {
            truncated = true;
            continue;
        }
        if transitions_explored >= config.max_transitions {
            truncated = true;
            break;
        }

        let state_before_str = format_state_map(&node.state);

        for ev in &ir.events {
            let arg_tuples = generate_event_args(ir, ev, &node.state, &machine_consts);
            if arg_tuples.is_empty() {
                continue;
            }
            for args in arg_tuples {
                if transitions_explored >= config.max_transitions {
                    truncated = true;
                    break;
                }
                transitions_explored += 1;
                let call = EventCall {
                    name: ev.name.clone(),
                    args: args.clone(),
                };
                let args_str: Vec<String> = args.iter().map(format_value).collect();

                match eval_machine_step_allowed(ir, &node.state, &call) {
                    Err(eval_err) => {
                        let failing_span = locate_runtime_failure_span(ev, &eval_err.message);
                        let mut trace = node.trace.clone();
                        trace.push(CounterexampleStep {
                            step: trace.len() + 1,
                            event: ev.name.clone(),
                            args: args_str,
                            state_before: state_before_str.clone(),
                            state_after: state_before_str.clone(),
                            emitted_effects: Vec::new(),
                        });
                        push_unique_diag(
                            &mut diagnostics,
                            &mut seen_diag_keys,
                            CheckDiagnostic {
                                code: "E_MISSING_REQUIRE_GUARD".to_owned(),
                                severity: DiagnosticSeverity::Error,
                                kind: DiagnosticKind::MissingRequireGuard,
                                clause_name: ev.name.clone(),
                                span: SourceSpan::from_span(file_path, source, failing_span),
                                message: format!(
                                    "event `{}` failed without a protecting `require` guard: {}",
                                    ev.name, eval_err.message
                                ),
                                counterexample_trace: trace,
                            },
                        );
                    }
                    Ok(outcomes) => {
                        for outcome in outcomes {
                            let build_trace = |outcome: &wrela_ir::StepOutcome| {
                                let mut next_trace = node.trace.clone();
                                next_trace.push(CounterexampleStep {
                                    step: next_trace.len() + 1,
                                    event: ev.name.clone(),
                                    args: args_str.clone(),
                                    state_before: state_before_str.clone(),
                                    state_after: format_state_map(&outcome.next_state),
                                    emitted_effects: outcome
                                        .effects
                                        .iter()
                                        .map(EmittedEffectTrace::from_ir)
                                        .collect(),
                                });
                                next_trace
                            };

                            let mut step_violated = false;

                            if !outcome.guard_failed {
                                // Check declared range bounds on state fields.
                                for sf in &ir.state_fields {
                                    if let (
                                        IrType::Range { start, end },
                                        Some(Value::U32(val)),
                                    ) = (&sf.ty, outcome.next_state.get(&sf.name))
                                    {
                                        if *val < *start || *val > *end {
                                            step_violated = true;
                                            let tr_span = ev
                                                .transitions
                                                .iter()
                                                .find(|t| t.field == sf.name)
                                                .map_or(ev.span, |t| t.span);
                                            push_unique_diag(
                                                &mut diagnostics,
                                                &mut seen_diag_keys,
                                                CheckDiagnostic {
                                                    code: "E_MISSING_REQUIRE_GUARD".to_owned(),
                                                    severity: DiagnosticSeverity::Error,
                                                    kind: DiagnosticKind::MissingRequireGuard,
                                                    clause_name: ev.name.clone(),
                                                    span: SourceSpan::from_span(
                                                        file_path, source, tr_span,
                                                    ),
                                                    message: format!(
                                                        "event `{}` assigned `{}` = {val} outside range `{}..{}` without a `require` guard",
                                                        ev.name, sf.name, start, end
                                                    ),
                                                    counterexample_trace: build_trace(&outcome),
                                                },
                                            );
                                        }
                                    }
                                }

                                // Check every declared state invariant.
                                for inv in &ir.invariants {
                                    if !eval_single_invariant_holds(ir, &outcome.next_state, inv) {
                                        step_violated = true;
                                        let trace_snap = build_trace(&outcome);
                                        if event_missing_guard_for_params(ev) {
                                            push_unique_diag(
                                                &mut diagnostics,
                                                &mut seen_diag_keys,
                                                CheckDiagnostic {
                                                    code: "E_MISSING_REQUIRE_GUARD".to_owned(),
                                                    severity: DiagnosticSeverity::Error,
                                                    kind: DiagnosticKind::MissingRequireGuard,
                                                    clause_name: ev.name.clone(),
                                                    span: SourceSpan::from_span(
                                                        file_path, source, ev.span,
                                                    ),
                                                    message: format!(
                                                        "event `{}` lacks a `require` guard preventing violation of invariant `{}` ({})",
                                                        ev.name,
                                                        inv.name,
                                                        format_expr(&inv.expr)
                                                    ),
                                                    counterexample_trace: trace_snap.clone(),
                                                },
                                            );
                                        }
                                        push_unique_diag(
                                            &mut diagnostics,
                                            &mut seen_diag_keys,
                                            CheckDiagnostic {
                                                code: "E_INVARIANT_VIOLATION".to_owned(),
                                                severity: DiagnosticSeverity::Error,
                                                kind: DiagnosticKind::InvariantViolation,
                                                clause_name: inv.name.clone(),
                                                span: SourceSpan::from_span(
                                                    file_path, source, inv.span,
                                                ),
                                                message: format!(
                                                    "invariant `{}` ({}) violated after event `{}`",
                                                    inv.name,
                                                    format_expr(&inv.expr),
                                                    ev.name
                                                ),
                                                counterexample_trace: trace_snap,
                                            },
                                        );
                                    }
                                }

                                // Check declared accuracy contract clauses.
                                for c in &ir.contracts {
                                    for cl in &c.clauses {
                                        if !eval_bool_clause(ir, &outcome.next_state, cl) {
                                            step_violated = true;
                                            push_unique_diag(
                                                &mut diagnostics,
                                                &mut seen_diag_keys,
                                                CheckDiagnostic {
                                                    code: "E_CONTRACT_VIOLATION".to_owned(),
                                                    severity: DiagnosticSeverity::Error,
                                                    kind: DiagnosticKind::InvariantViolation,
                                                    clause_name: c.name.clone(),
                                                    span: SourceSpan::from_span(
                                                        file_path, source, c.span,
                                                    ),
                                                    message: format!(
                                                        "contract `{}` clause `{}` violated after event `{}`",
                                                        c.name,
                                                        format_expr(cl),
                                                        ev.name
                                                    ),
                                                    counterexample_trace: build_trace(&outcome),
                                                },
                                            );
                                        }
                                    }
                                }
                            }

                            // Check effect-ordering, crash-safety, and dirty-rect bounds invariants.
                            let mut next_eff = node.eff_state;
                            if !outcome.guard_failed {
                                if is_wal_machine {
                                    if let Some(diag) = check_wal_effects(
                                        file_path,
                                        source,
                                        ev,
                                        &outcome.effects,
                                        &mut next_eff,
                                        || build_trace(&outcome),
                                    ) {
                                        step_violated = true;
                                        push_unique_diag(
                                            &mut diagnostics,
                                            &mut seen_diag_keys,
                                            diag,
                                        );
                                    }
                                }
                                if let Some(diag) = check_present_frame_effects(
                                    file_path,
                                    source,
                                    ev,
                                    &outcome.effects,
                                    || build_trace(&outcome),
                                ) {
                                    step_violated = true;
                                    push_unique_diag(&mut diagnostics, &mut seen_diag_keys, diag);
                                }
                            }

                            if !step_violated && visited.len() < config.max_states {
                                let key = (outcome.next_state.clone(), next_eff);
                                if visited.insert(key) {
                                    let next_trace = build_trace(&outcome);
                                    queue.push_back(BfsNode {
                                        state: outcome.next_state,
                                        eff_state: next_eff,
                                        trace: next_trace,
                                    });
                                }
                            } else if !step_violated && visited.len() >= config.max_states {
                                truncated = true;
                            }
                        }
                    }
                }
            }
        }
    }

    let finite_exhaustive = !truncated
        && ir
            .finite_state_count()
            .is_some_and(|n| visited.len() as u64 <= n && queue.is_empty());

    CheckReport {
        schema_version: CHECK_SCHEMA_VERSION,
        ok: diagnostics.is_empty(),
        machine: ir.name.clone(),
        file: file_path.to_owned(),
        states_explored,
        transitions_explored,
        max_depth_reached,
        exhaustive: finite_exhaustive,
        contract_summary: Some(summary),
        diagnostics,
    }
}

fn push_unique_diag(
    out: &mut Vec<CheckDiagnostic>,
    seen: &mut BTreeSet<(DiagnosticKind, String)>,
    diag: CheckDiagnostic,
) {
    if seen.insert((diag.kind, diag.clause_name.clone())) {
        out.push(diag);
    }
}

fn check_wal_effects(
    file_path: &str,
    source: &str,
    ev: &EventDecl,
    effects: &[EmittedEffect],
    eff_state: &mut EffectProtocolState,
    build_trace: impl FnOnce() -> Vec<CounterexampleStep>,
) -> Option<CheckDiagnostic> {
    for (idx, eff) in effects.iter().enumerate() {
        let emit_span = ev.emits.get(idx).map_or(ev.span, |e| e.span);
        match eff.name.as_str() {
            "WalAppend" => {
                if let Some(Value::U32(lsn)) = eff.args.first() {
                    eff_state.highest_wal_lsn = eff_state.highest_wal_lsn.max(*lsn);
                }
            }
            "Fsync" => {
                if let Some(Value::U32(upto)) = eff.args.first() {
                    if *upto > eff_state.highest_wal_lsn {
                        return Some(CheckDiagnostic {
                            code: "E_EFFECT_REORDERED_FSYNC".to_owned(),
                            severity: DiagnosticSeverity::Error,
                            kind: DiagnosticKind::EffectViolation,
                            clause_name: "wal_before_fsync".to_owned(),
                            span: SourceSpan::from_span(file_path, source, emit_span),
                            message: format!(
                                "reordered `emit Fsync({upto})` before `WalAppend` reached LSN {upto} (highest={})",
                                eff_state.highest_wal_lsn
                            ),
                            counterexample_trace: build_trace(),
                        });
                    }
                    eff_state.highest_fsync_lsn = eff_state.highest_fsync_lsn.max(*upto);
                }
            }
            "Respond" => {
                let status = match eff.args.get(1) {
                    Some(Value::U32(s)) => *s,
                    _ => 1,
                };
                if status == 1 {
                    if ev.name != "fsync_done" {
                        return Some(CheckDiagnostic {
                            code: "E_EFFECT_CRASH_UNSAFE".to_owned(),
                            severity: DiagnosticSeverity::Error,
                            kind: DiagnosticKind::EffectViolation,
                            clause_name: "durable_before_reply".to_owned(),
                            span: SourceSpan::from_span(file_path, source, emit_span),
                            message: format!(
                                "event `{}` emits `Respond(Ok)` before `fsync_done`, violating crash-recovery durability",
                                ev.name
                            ),
                            counterexample_trace: build_trace(),
                        });
                    }
                    let upto = match eff.args.first() {
                        Some(Value::U32(u)) => *u,
                        _ => 0,
                    };
                    if upto > eff_state.highest_fsync_lsn {
                        return Some(CheckDiagnostic {
                            code: "E_EFFECT_CRASH_UNSAFE".to_owned(),
                            severity: DiagnosticSeverity::Error,
                            kind: DiagnosticKind::EffectViolation,
                            clause_name: "durable_before_reply".to_owned(),
                            span: SourceSpan::from_span(file_path, source, emit_span),
                            message: format!(
                                "`Respond(Ok)` acknowledges LSN {upto} without a preceding `Fsync` covering LSN {upto} (highest_fsync_lsn={})",
                                eff_state.highest_fsync_lsn
                            ),
                            counterexample_trace: build_trace(),
                        });
                    }
                    eff_state.durable_lsn = eff_state.durable_lsn.max(upto);
                }
            }
            _ => {}
        }
    }
    if ev.name == "crash" {
        eff_state.highest_wal_lsn = eff_state.durable_lsn;
        eff_state.highest_fsync_lsn = eff_state.durable_lsn;
    }
    None
}

fn check_present_frame_effects(
    file_path: &str,
    source: &str,
    ev: &EventDecl,
    effects: &[EmittedEffect],
    build_trace: impl FnOnce() -> Vec<CounterexampleStep>,
) -> Option<CheckDiagnostic> {
    for (idx, eff) in effects.iter().enumerate() {
        if eff.name == "PresentFrame" && eff.args.len() >= 7 {
            let emit_span = ev.emits.get(idx).map_or(ev.span, |e| e.span);
            if let (
                Value::U32(w),
                Value::U32(h),
                Value::U32(dx),
                Value::U32(dy),
                Value::U32(dw),
                Value::U32(dh),
            ) = (
                &eff.args[1],
                &eff.args[2],
                &eff.args[3],
                &eff.args[4],
                &eff.args[5],
                &eff.args[6],
            ) {
                if dx.saturating_add(*dw) > *w || dy.saturating_add(*dh) > *h {
                    return Some(CheckDiagnostic {
                        code: "E_EFFECT_DIRTY_RECT_OOB".to_owned(),
                        severity: DiagnosticSeverity::Error,
                        kind: DiagnosticKind::EffectViolation,
                        clause_name: "dirty_rect_bounds".to_owned(),
                        span: SourceSpan::from_span(file_path, source, emit_span),
                        message: format!(
                            "`PresentFrame` dirty rect ({dx},{dy},{dw}x{dh}) exceeds framebuffer bounds {w}x{h}"
                        ),
                        counterexample_trace: build_trace(),
                    });
                }
            }
        }
    }
    None
}

fn eval_single_invariant_holds(ir: &MachineIr, state: &MachineState, inv: &Invariant) -> bool {
    eval_bool_clause(ir, state, &inv.expr)
}

fn eval_bool_clause(ir: &MachineIr, state: &MachineState, expr: &IrExpr) -> bool {
    matches!(wrela_ir::eval_bool_expr(ir, state, expr), Ok(true))
}

fn locate_runtime_failure_span(ev: &EventDecl, message: &str) -> Span {
    if message.contains("map key") {
        for tr in &ev.transitions {
            let has_get = match &tr.update {
                TransitionUpdate::Assign(e) => expr_contains_map_get(e),
                TransitionUpdate::MapPut { key, value } => {
                    expr_contains_map_get(key) || expr_contains_map_get(value)
                }
                TransitionUpdate::PartFieldAssign { value, .. } => expr_contains_map_get(value),
            };
            if has_get {
                return tr.span;
            }
        }
    }
    if message.contains("division by zero") || message.contains("remainder by zero") {
        if let Some(tr) = ev.transitions.first() {
            return tr.span;
        }
    }
    ev.span
}

fn expr_contains_map_get(expr: &IrExpr) -> bool {
    match &expr.kind {
        IrExprKind::MapGet { .. } => true,
        IrExprKind::SetLit(es)
        | IrExprKind::ViewCall { args: es, .. }
        | IrExprKind::PartViewCall { args: es, .. }
        | IrExprKind::BuiltinCall { args: es, .. } => es.iter().any(expr_contains_map_get),
        IrExprKind::RecordLit(fields) => fields.values().any(expr_contains_map_get),
        IrExprKind::FieldAccess { base, .. } | IrExprKind::Unary { expr: base, .. } => {
            expr_contains_map_get(base)
        }
        IrExprKind::MapWithout { map, key } => {
            expr_contains_map_get(map) || expr_contains_map_get(key)
        }
        IrExprKind::Binary { lhs, rhs, .. } => {
            expr_contains_map_get(lhs) || expr_contains_map_get(rhs)
        }
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_map_get(cond)
                || expr_contains_map_get(then_branch)
                || expr_contains_map_get(else_branch)
        }
        IrExprKind::SetComp {
            elem,
            source,
            filter,
            ..
        } => {
            expr_contains_map_get(elem)
                || expr_contains_map_get(source)
                || filter.as_deref().is_some_and(expr_contains_map_get)
        }
        _ => false,
    }
}

fn event_missing_guard_for_params(ev: &EventDecl) -> bool {
    if ev.guards.is_empty() && !ev.params.is_empty() {
        return true;
    }
    let mut guarded_params = BTreeSet::new();
    for g in &ev.guards {
        collect_param_refs(&g.cond, &mut guarded_params);
    }
    let mut used_params = BTreeSet::new();
    for tr in &ev.transitions {
        match &tr.update {
            TransitionUpdate::Assign(e) => collect_param_refs(e, &mut used_params),
            TransitionUpdate::MapPut { key, value } => {
                collect_param_refs(key, &mut used_params);
                collect_param_refs(value, &mut used_params);
            }
            TransitionUpdate::PartFieldAssign { value, .. } => {
                collect_param_refs(value, &mut used_params);
            }
        }
    }
    used_params.iter().any(|p| !guarded_params.contains(p))
}

fn collect_param_refs(expr: &IrExpr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        IrExprKind::ParamVar(n) => {
            out.insert(n.clone());
        }
        IrExprKind::SetLit(es)
        | IrExprKind::ViewCall { args: es, .. }
        | IrExprKind::PartViewCall { args: es, .. }
        | IrExprKind::BuiltinCall { args: es, .. } => {
            for e in es {
                collect_param_refs(e, out);
            }
        }
        IrExprKind::RecordLit(fields) => {
            for e in fields.values() {
                collect_param_refs(e, out);
            }
        }
        IrExprKind::FieldAccess { base, .. } | IrExprKind::Unary { expr: base, .. } => {
            collect_param_refs(base, out);
        }
        IrExprKind::MapGet { map, key } | IrExprKind::MapWithout { map, key } => {
            collect_param_refs(map, out);
            collect_param_refs(key, out);
        }
        IrExprKind::Binary { lhs, rhs, .. } => {
            collect_param_refs(lhs, out);
            collect_param_refs(rhs, out);
        }
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_param_refs(cond, out);
            collect_param_refs(then_branch, out);
            collect_param_refs(else_branch, out);
        }
        IrExprKind::SetComp {
            elem,
            source,
            filter,
            ..
        } => {
            collect_param_refs(elem, out);
            collect_param_refs(source, out);
            if let Some(f) = filter {
                collect_param_refs(f, out);
            }
        }
        _ => {}
    }
}

fn collect_machine_u32_consts(ir: &MachineIr) -> Vec<u32> {
    let mut set = BTreeSet::new();
    for sf in &ir.state_fields {
        collect_expr_u32_consts(&sf.init, &mut set);
    }
    for inv in &ir.invariants {
        collect_expr_u32_consts(&inv.expr, &mut set);
    }
    for ev in &ir.events {
        for g in &ev.guards {
            collect_expr_u32_consts(&g.cond, &mut set);
        }
    }
    set.into_iter().take(6).collect()
}

fn collect_expr_u32_consts(expr: &IrExpr, out: &mut BTreeSet<u32>) {
    match &expr.kind {
        IrExprKind::IntLit(v) if *v >= 0 && *v <= i64::from(u32::MAX) => {
            out.insert(*v as u32);
        }
        IrExprKind::Unary { expr, .. } | IrExprKind::FieldAccess { base: expr, .. } => {
            collect_expr_u32_consts(expr, out);
        }
        IrExprKind::Binary { lhs, rhs, .. }
        | IrExprKind::MapGet { map: lhs, key: rhs }
        | IrExprKind::MapWithout { map: lhs, key: rhs } => {
            collect_expr_u32_consts(lhs, out);
            collect_expr_u32_consts(rhs, out);
        }
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_u32_consts(cond, out);
            collect_expr_u32_consts(then_branch, out);
            collect_expr_u32_consts(else_branch, out);
        }
        IrExprKind::SetLit(es)
        | IrExprKind::ViewCall { args: es, .. }
        | IrExprKind::PartViewCall { args: es, .. }
        | IrExprKind::BuiltinCall { args: es, .. } => {
            for e in es {
                collect_expr_u32_consts(e, out);
            }
        }
        _ => {}
    }
}

fn generate_event_args(
    ir: &MachineIr,
    ev: &EventDecl,
    state: &MachineState,
    machine_consts: &[u32],
) -> Vec<Vec<Value>> {
    if ev.params.is_empty() {
        return vec![Vec::new()];
    }
    let state_u32s: Vec<u32> = state
        .values()
        .filter_map(|v| match v {
            Value::U32(n) => Some(*n),
            _ => None,
        })
        .collect();

    // Small finite event parameter domains are enumerated exhaustively.
    let total_finite_cards: Option<u64> = ev.params.iter().try_fold(1u64, |acc, (_, ty)| {
        acc.checked_mul(ty.finite_cardinality()?)
    });
    if let Some(card) = total_finite_cards {
        if card <= 16 {
            let mut tuples = vec![Vec::new()];
            for (_, ty) in &ev.params {
                let vals = enumerate_finite_values(ty);
                let mut next = Vec::new();
                for t in &tuples {
                    for v in &vals {
                        let mut c = t.clone();
                        c.push(v.clone());
                        next.push(c);
                    }
                }
                tuples = next;
            }
            return tuples;
        }
    }

    // For large/unbounded domains, generate compact boundary-aware tuples (<= 12 per event).
    let mut per_param: Vec<Vec<Value>> = Vec::with_capacity(ev.params.len());
    for (pname, pty) in &ev.params {
        per_param.push(sample_param_values(
            ir,
            pname,
            pty,
            state,
            &state_u32s,
            machine_consts,
        ));
    }

    // Always start with the base vector (index 0 for every parameter), then vary each
    // parameter across its boundary samples so OOB/off-by-one bugs trigger at depth 1
    // without Cartesian explosion.
    let mut tuples: Vec<Vec<Value>> = Vec::new();
    let base: Vec<Value> = per_param.iter().map(|vs| vs[0].clone()).collect();
    tuples.push(base.clone());

    if ev.params.len() <= 2 {
        let mut prod = vec![Vec::new()];
        for vs in &per_param {
            let mut next = Vec::new();
            for t in &prod {
                for v in vs.iter().take(4) {
                    let mut c = t.clone();
                    c.push(v.clone());
                    next.push(c);
                    if next.len() >= 12 {
                        break;
                    }
                }
                if next.len() >= 12 {
                    break;
                }
            }
            prod = next;
        }
        for t in prod {
            if !tuples.contains(&t) {
                tuples.push(t);
            }
        }
    } else {
        // Multi-parameter events (e.g., write(req_id, key, val), draw_rect(x, y, w, h, color)):
        // include base + single-parameter boundary perturbations + pairwise width/height probes.
        for (idx, vs) in per_param.iter().enumerate() {
            for v in vs.iter().skip(1) {
                let mut t = base.clone();
                t[idx] = v.clone();
                if !tuples.contains(&t) {
                    tuples.push(t);
                }
            }
        }
        // Also try setting first two params simultaneously to non-zero samples (catches x + w > width).
        if per_param.len() >= 4 {
            let mut t = base.clone();
            if let Some(v0) = per_param[0].last() {
                t[0] = v0.clone();
            }
            if let Some(v2) = per_param[2].get(1) {
                t[2] = v2.clone();
            }
            if !tuples.contains(&t) {
                tuples.push(t);
            }
            let mut t2 = base;
            if let Some(v1) = per_param[1].last() {
                t2[1] = v1.clone();
            }
            if let Some(v3) = per_param[3].get(1) {
                t2[3] = v3.clone();
            }
            if !tuples.contains(&t2) {
                tuples.push(t2);
            }
        }
    }
    tuples.truncate(12);
    tuples
}

fn enumerate_finite_values(ty: &IrType) -> Vec<Value> {
    match ty {
        IrType::Bool => vec![Value::Bool(false), Value::Bool(true)],
        IrType::Range { start, end } => (*start..=*end).map(Value::U32).collect(),
        IrType::Enum { variants, .. } => variants.iter().cloned().map(Value::Reply).collect(),
        IrType::Unit => vec![Value::Unit],
        _ => vec![Value::U32(0)],
    }
}

fn sample_param_values(
    _ir: &MachineIr,
    pname: &str,
    ty: &IrType,
    state: &MachineState,
    state_u32s: &[u32],
    machine_consts: &[u32],
) -> Vec<Value> {
    match ty {
        IrType::Bool => vec![Value::Bool(false), Value::Bool(true)],
        IrType::Range { start, end } => {
            let mut vals = vec![*start];
            if *start < *end {
                vals.push(start + 1);
            }
            if *end > *start + 1 {
                vals.push(*end);
            }
            vals.into_iter().map(Value::U32).collect()
        }
        IrType::U32 => {
            let mut vals: Vec<u32> = vec![0, 1];
            // Add state-targeted boundary probes (e.g., lsn+1, width, height, capacity).
            if let Some(Value::U32(lsn)) = state.get("lsn") {
                push_unique_u32(&mut vals, lsn.saturating_add(1));
            }
            if (pname == "x" || pname == "w") && state.contains_key("width") {
                if let Some(Value::U32(w)) = state.get("width") {
                    push_unique_u32(&mut vals, *w);
                    push_unique_u32(&mut vals, w.saturating_add(1));
                }
            }
            if (pname == "y" || pname == "h") && state.contains_key("height") {
                if let Some(Value::U32(h)) = state.get("height") {
                    push_unique_u32(&mut vals, *h);
                    push_unique_u32(&mut vals, h.saturating_add(1));
                }
            }
            for &sv in state_u32s.iter().take(2) {
                push_unique_u32(&mut vals, sv.saturating_add(1));
            }
            for &c in machine_consts.iter().take(2) {
                if c > 1 {
                    push_unique_u32(&mut vals, c);
                }
            }
            vals.truncate(4);
            vals.into_iter().map(Value::U32).collect()
        }
        IrType::Q16 => vec![Value::Q16(65536), Value::Q16(0), Value::Q16(-65536)],
        IrType::Enum { variants, .. } => variants
            .iter()
            .take(4)
            .cloned()
            .map(Value::Reply)
            .collect(),
        IrType::Record { fields, .. } => {
            let mut rec0 = BTreeMap::new();
            let mut rec1 = BTreeMap::new();
            for (fname, fty) in fields {
                let sv = sample_param_values(_ir, fname, fty, state, state_u32s, machine_consts);
                rec0.insert(fname.clone(), sv[0].clone());
                rec1.insert(fname.clone(), sv.last().cloned().unwrap_or(sv[0].clone()));
            }
            if rec0 == rec1 {
                vec![Value::Record(rec0)]
            } else {
                vec![Value::Record(rec0), Value::Record(rec1)]
            }
        }
        IrType::Unit => vec![Value::Unit],
        _ => vec![Value::U32(0)],
    }
}

fn push_unique_u32(v: &mut Vec<u32>, x: u32) {
    if !v.contains(&x) {
        v.push(x);
    }
}

pub fn format_value(val: &Value) -> String {
    match val {
        Value::Bool(b) => b.to_string(),
        Value::U32(n) => n.to_string(),
        Value::Q16(q) => format!("{q}"),
        Value::Reply(r) => r.clone(),
        Value::Unit => "()".to_owned(),
        Value::Set(items) => {
            let parts: Vec<String> = items.iter().map(format_value).collect();
            format!("{{{}}}", parts.join(", "))
        }
        Value::Map(entries) => {
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", format_value(k), format_value(v)))
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
        Value::Record(fields) => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", format_value(v)))
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
    }
}

fn format_state_map(state: &MachineState) -> BTreeMap<String, String> {
    state
        .iter()
        .map(|(k, v)| (k.clone(), format_value(v)))
        .collect()
}

pub fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn push_str_array_json(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, item);
    }
    out.push(']');
}

pub fn push_string_map_json(out: &mut String, map: &BTreeMap<String, String>) {
    out.push('{');
    for (i, (k, v)) in map.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, k);
        out.push(':');
        push_json_str(out, v);
    }
    out.push('}');
}
