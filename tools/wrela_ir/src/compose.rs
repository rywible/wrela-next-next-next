use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::eval::{
    eval_expr, eval_invariants, eval_machine_step, eval_view, initial_state, EmittedEffect,
    EvalError, EventCall, MachineState, Value,
};
use crate::ir::{
    AccuracyContract, BufferDecl, ChoiceDomain, EffectDecl, EmitStmt, EventDecl, Guard, Invariant,
    IrExpr, IrExprKind, IrType, MachineIr, PartEventCall, ProgramIr, ProofObligation, StateField,
    Transition, TransitionUpdate, UnderspecChoice, ViewDecl,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComposeError {
    UnknownMachine(String),
    UnknownPartMachine {
        parent: String,
        part: String,
        machine: String,
    },
    DuplicatePartName {
        parent: String,
        part: String,
    },
    CyclicPartHierarchy {
        cycle: Vec<String>,
    },
    IllegalStateWrite {
        machine: String,
        event: String,
        part: String,
        field: String,
    },
    IllegalPrivateStateRead {
        machine: String,
        part: String,
        field: String,
    },
    DuplicateStateOwnership {
        field: String,
        first_owner: String,
        second_owner: String,
    },
    UnknownPartView {
        parent: String,
        part: String,
        view: String,
    },
    UnknownPartEvent {
        parent: String,
        part: String,
        event: String,
    },
    PartTypeMismatch {
        context: String,
        expected: String,
        actual: String,
    },
    CyclicView {
        cycle: Vec<String>,
    },
}

impl fmt::Display for ComposeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownMachine(m) => write!(f, "compose error: unknown machine `{m}`"),
            Self::UnknownPartMachine {
                parent,
                part,
                machine,
            } => write!(
                f,
                "compose error: part `{part}` in `{parent}` references unknown machine `{machine}`"
            ),
            Self::DuplicatePartName { parent, part } => {
                write!(f, "compose error: duplicate part `{part}` in `{parent}`")
            }
            Self::CyclicPartHierarchy { cycle } => {
                write!(f, "compose error: cyclic part hierarchy: {}", cycle.join(" -> "))
            }
            Self::IllegalStateWrite {
                machine,
                event,
                part,
                field,
            } => write!(
                f,
                "compose error: event `{machine}.{event}` illegally writes private state `{part}.{field}`"
            ),
            Self::IllegalPrivateStateRead {
                machine,
                part,
                field,
            } => write!(
                f,
                "compose error: `{machine}` illegally reads private state `{part}.{field}` directly (use a view)"
            ),
            Self::DuplicateStateOwnership {
                field,
                first_owner,
                second_owner,
            } => write!(
                f,
                "compose error: state field `{field}` claimed by both `{first_owner}` and `{second_owner}`"
            ),
            Self::UnknownPartView { parent, part, view } => write!(
                f,
                "compose error: `{parent}` references unknown view `{part}.{view}`"
            ),
            Self::UnknownPartEvent {
                parent,
                part,
                event,
            } => write!(
                f,
                "compose error: `{parent}` calls unknown event `{part}.{event}`"
            ),
            Self::PartTypeMismatch {
                context,
                expected,
                actual,
            } => write!(
                f,
                "compose error: type mismatch in {context}: expected `{expected}`, got `{actual}`"
            ),
            Self::CyclicView { cycle } => {
                write!(f, "compose error: cyclic view dependency: {}", cycle.join(" -> "))
            }
        }
    }
}

impl std::error::Error for ComposeError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositeMachine {
    pub root_name: String,
    pub state_owners: BTreeMap<String, String>,
    pub flattened: MachineIr,
    pub view_order: Vec<String>,
    pub parts: BTreeMap<String, CompositeMachine>,
    pub root_events: BTreeMap<String, EventDecl>,
    pub root_own_fields: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositeStepOutcome {
    pub next_state: MachineState,
    pub reply: Value,
    pub effects: Vec<EmittedEffect>,
    pub views: BTreeMap<String, Value>,
    pub guard_failed: bool,
    pub rolled_back: bool,
    pub failed_part: Option<String>,
    pub invariant_failed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositeTraceOutcome {
    pub steps: Vec<CompositeStepOutcome>,
    pub final_state: MachineState,
    pub replies: Vec<Value>,
    pub effects: Vec<EmittedEffect>,
}

pub fn validate_state_ownership(
    claims: &[(String, String)],
) -> Result<BTreeMap<String, String>, ComposeError> {
    let mut owners = BTreeMap::new();
    for (field, owner) in claims {
        if let Some(prev) = owners.insert(field.clone(), owner.clone()) {
            return Err(ComposeError::DuplicateStateOwnership {
                field: field.clone(),
                first_owner: prev,
                second_owner: owner.clone(),
            });
        }
    }
    Ok(owners)
}

fn collect_view_deps_expr(expr: &IrExpr, deps: &mut BTreeSet<String>) {
    match &expr.kind {
        IrExprKind::ViewCall { name, args } => {
            deps.insert(name.clone());
            for a in args {
                collect_view_deps_expr(a, deps);
            }
        }
        IrExprKind::PartViewCall { part, view, args } => {
            deps.insert(format!("{part}::{view}"));
            for a in args {
                collect_view_deps_expr(a, deps);
            }
        }
        IrExprKind::SetLit(es) | IrExprKind::BuiltinCall { args: es, .. } => {
            for e in es {
                collect_view_deps_expr(e, deps);
            }
        }
        IrExprKind::RecordLit(fields) => {
            for e in fields.values() {
                collect_view_deps_expr(e, deps);
            }
        }
        IrExprKind::SetComp {
            elem,
            source,
            filter,
            ..
        } => {
            collect_view_deps_expr(elem, deps);
            collect_view_deps_expr(source, deps);
            if let Some(f) = filter {
                collect_view_deps_expr(f, deps);
            }
        }
        IrExprKind::FieldAccess { base, .. } | IrExprKind::Unary { expr: base, .. } => {
            collect_view_deps_expr(base, deps);
        }
        IrExprKind::MapGet { map: a, key: b }
        | IrExprKind::MapWithout { map: a, key: b }
        | IrExprKind::Binary { lhs: a, rhs: b, .. } => {
            collect_view_deps_expr(a, deps);
            collect_view_deps_expr(b, deps);
        }
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_view_deps_expr(cond, deps);
            collect_view_deps_expr(then_branch, deps);
            collect_view_deps_expr(else_branch, deps);
        }
        IrExprKind::BoolLit(_)
        | IrExprKind::IntLit(_)
        | IrExprKind::EmptySet(_)
        | IrExprKind::EmptyMap { .. }
        | IrExprKind::DomainAll(_)
        | IrExprKind::StateVar(_)
        | IrExprKind::ParamVar(_)
        | IrExprKind::LocalVar(_)
        | IrExprKind::PartStateRef { .. }
        | IrExprKind::ReplyVariant(_) => {}
    }
}

pub fn check_acyclic_views(machine: &MachineIr) -> Result<Vec<String>, ComposeError> {
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for v in &machine.views {
        let mut deps = BTreeSet::new();
        collect_view_deps_expr(&v.body, &mut deps);
        graph.insert(v.name.clone(), deps);
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Color {
        White,
        Gray,
        Black,
    }

    let mut colors: BTreeMap<String, Color> =
        graph.keys().map(|k| (k.clone(), Color::White)).collect();
    let mut order = Vec::with_capacity(graph.len());
    let mut stack = Vec::new();

    fn dfs(
        node: &str,
        graph: &BTreeMap<String, BTreeSet<String>>,
        colors: &mut BTreeMap<String, Color>,
        stack: &mut Vec<String>,
        order: &mut Vec<String>,
    ) -> Result<(), ComposeError> {
        colors.insert(node.to_owned(), Color::Gray);
        stack.push(node.to_owned());
        if let Some(deps) = graph.get(node) {
            for dep in deps {
                match colors.get(dep).copied() {
                    Some(Color::Gray) => {
                        let start = stack.iter().position(|s| s == dep).unwrap_or(0);
                        let mut cycle = stack[start..].to_vec();
                        cycle.push(dep.clone());
                        return Err(ComposeError::CyclicView { cycle });
                    }
                    Some(Color::White) => dfs(dep, graph, colors, stack, order)?,
                    Some(Color::Black) | None => {}
                }
            }
        }
        stack.pop();
        colors.insert(node.to_owned(), Color::Black);
        order.push(node.to_owned());
        Ok(())
    }

    let nodes: Vec<String> = graph.keys().cloned().collect();
    for node in nodes {
        if colors.get(&node) == Some(&Color::White) {
            dfs(&node, &graph, &mut colors, &mut stack, &mut order)?;
        }
    }
    Ok(order)
}

fn types_compatible(actual: &IrType, expected: &IrType) -> bool {
    if actual == expected {
        return true;
    }
    match (actual, expected) {
        (IrType::Range { .. }, IrType::U32) | (IrType::U32, IrType::Range { .. }) => true,
        (IrType::Range { start: s1, end: e1 }, IrType::Range { start: s2, end: e2 }) => {
            s1 == s2 && e1 == e2
        }
        (IrType::Set(a), IrType::Set(b)) => types_compatible(a, b),
        (IrType::Map { key: k1, value: v1 }, IrType::Map { key: k2, value: v2 }) => {
            types_compatible(k1, k2) && types_compatible(v1, v2)
        }
        _ => false,
    }
}

fn namespace_expr(prefix: &str, expr: &IrExpr) -> IrExpr {
    let kind = match &expr.kind {
        IrExprKind::StateVar(name) => IrExprKind::StateVar(format!("{prefix}::{name}")),
        IrExprKind::ViewCall { name, args } => IrExprKind::ViewCall {
            name: format!("{prefix}::{name}"),
            args: args.iter().map(|a| namespace_expr(prefix, a)).collect(),
        },
        IrExprKind::PartViewCall { part, view, args } => IrExprKind::PartViewCall {
            part: format!("{prefix}::{part}"),
            view: view.clone(),
            args: args.iter().map(|a| namespace_expr(prefix, a)).collect(),
        },
        IrExprKind::PartStateRef { part, field } => IrExprKind::PartStateRef {
            part: format!("{prefix}::{part}"),
            field: field.clone(),
        },
        IrExprKind::SetLit(es) => {
            IrExprKind::SetLit(es.iter().map(|e| namespace_expr(prefix, e)).collect())
        }
        IrExprKind::RecordLit(fields) => IrExprKind::RecordLit(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), namespace_expr(prefix, v)))
                .collect(),
        ),
        IrExprKind::SetComp {
            elem,
            binders,
            source,
            filter,
        } => IrExprKind::SetComp {
            elem: Box::new(namespace_expr(prefix, elem)),
            binders: binders.clone(),
            source: Box::new(namespace_expr(prefix, source)),
            filter: filter.as_ref().map(|f| Box::new(namespace_expr(prefix, f))),
        },
        IrExprKind::FieldAccess { base, field } => IrExprKind::FieldAccess {
            base: Box::new(namespace_expr(prefix, base)),
            field: field.clone(),
        },
        IrExprKind::MapGet { map, key } => IrExprKind::MapGet {
            map: Box::new(namespace_expr(prefix, map)),
            key: Box::new(namespace_expr(prefix, key)),
        },
        IrExprKind::MapWithout { map, key } => IrExprKind::MapWithout {
            map: Box::new(namespace_expr(prefix, map)),
            key: Box::new(namespace_expr(prefix, key)),
        },
        IrExprKind::BuiltinCall { name, args } => IrExprKind::BuiltinCall {
            name: name.clone(),
            args: args.iter().map(|a| namespace_expr(prefix, a)).collect(),
        },
        IrExprKind::Unary { op, expr: inner } => IrExprKind::Unary {
            op: *op,
            expr: Box::new(namespace_expr(prefix, inner)),
        },
        IrExprKind::Binary { op, lhs, rhs } => IrExprKind::Binary {
            op: *op,
            lhs: Box::new(namespace_expr(prefix, lhs)),
            rhs: Box::new(namespace_expr(prefix, rhs)),
        },
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => IrExprKind::If {
            cond: Box::new(namespace_expr(prefix, cond)),
            then_branch: Box::new(namespace_expr(prefix, then_branch)),
            else_branch: Box::new(namespace_expr(prefix, else_branch)),
        },
        other => other.clone(),
    };
    IrExpr::new(kind, expr.ty.clone())
}

fn resolve_part_refs_expr(
    parent_name: &str,
    parts: &BTreeMap<String, CompositeMachine>,
    expr: &IrExpr,
) -> Result<IrExpr, ComposeError> {
    match &expr.kind {
        IrExprKind::PartStateRef { part, field } => Err(ComposeError::IllegalPrivateStateRead {
            machine: parent_name.to_owned(),
            part: part.clone(),
            field: field.clone(),
        }),
        IrExprKind::PartViewCall { part, view, args } => {
            let child = parts.get(part).ok_or_else(|| ComposeError::UnknownPartView {
                parent: parent_name.to_owned(),
                part: part.clone(),
                view: view.clone(),
            })?;
            let child_view = child
                .flattened
                .views
                .iter()
                .find(|v| v.name == *view)
                .ok_or_else(|| ComposeError::UnknownPartView {
                    parent: parent_name.to_owned(),
                    part: part.clone(),
                    view: view.clone(),
                })?;
            if args.len() != child_view.params.len() {
                return Err(ComposeError::PartTypeMismatch {
                    context: format!("view `{part}.{view}` in `{parent_name}`"),
                    expected: format!("{} args", child_view.params.len()),
                    actual: format!("{} args", args.len()),
                });
            }
            let mut resolved_args = Vec::with_capacity(args.len());
            for (arg, (_, pty)) in args.iter().zip(child_view.params.iter()) {
                let ra = resolve_part_refs_expr(parent_name, parts, arg)?;
                if !types_compatible(&ra.ty, pty) {
                    return Err(ComposeError::PartTypeMismatch {
                        context: format!("view `{part}.{view}` argument in `{parent_name}`"),
                        expected: pty.to_string(),
                        actual: ra.ty.to_string(),
                    });
                }
                resolved_args.push(ra);
            }
            Ok(IrExpr::new(
                IrExprKind::ViewCall {
                    name: format!("{part}::{view}"),
                    args: resolved_args,
                },
                child_view.ret_ty.clone(),
            ))
        }
        IrExprKind::ViewCall { name, args } => {
            let mut resolved = Vec::with_capacity(args.len());
            for a in args {
                resolved.push(resolve_part_refs_expr(parent_name, parts, a)?);
            }
            Ok(IrExpr::new(
                IrExprKind::ViewCall {
                    name: name.clone(),
                    args: resolved,
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::SetLit(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(resolve_part_refs_expr(parent_name, parts, e)?);
            }
            Ok(IrExpr::new(IrExprKind::SetLit(out), expr.ty.clone()))
        }
        IrExprKind::RecordLit(fields) => {
            let mut out = BTreeMap::new();
            for (k, v) in fields {
                out.insert(k.clone(), resolve_part_refs_expr(parent_name, parts, v)?);
            }
            Ok(IrExpr::new(IrExprKind::RecordLit(out), expr.ty.clone()))
        }
        IrExprKind::SetComp {
            elem,
            binders,
            source,
            filter,
        } => {
            let re = resolve_part_refs_expr(parent_name, parts, elem)?;
            let rs = resolve_part_refs_expr(parent_name, parts, source)?;
            let rf = match filter {
                Some(f) => Some(Box::new(resolve_part_refs_expr(parent_name, parts, f)?)),
                None => None,
            };
            Ok(IrExpr::new(
                IrExprKind::SetComp {
                    elem: Box::new(re),
                    binders: binders.clone(),
                    source: Box::new(rs),
                    filter: rf,
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::FieldAccess { base, field } => {
            let rb = resolve_part_refs_expr(parent_name, parts, base)?;
            Ok(IrExpr::new(
                IrExprKind::FieldAccess {
                    base: Box::new(rb),
                    field: field.clone(),
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::MapGet { map, key } => {
            let rm = resolve_part_refs_expr(parent_name, parts, map)?;
            let rk = resolve_part_refs_expr(parent_name, parts, key)?;
            Ok(IrExpr::new(
                IrExprKind::MapGet {
                    map: Box::new(rm),
                    key: Box::new(rk),
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::MapWithout { map, key } => {
            let rm = resolve_part_refs_expr(parent_name, parts, map)?;
            let rk = resolve_part_refs_expr(parent_name, parts, key)?;
            Ok(IrExpr::new(
                IrExprKind::MapWithout {
                    map: Box::new(rm),
                    key: Box::new(rk),
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::BuiltinCall { name, args } => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(resolve_part_refs_expr(parent_name, parts, a)?);
            }
            Ok(IrExpr::new(
                IrExprKind::BuiltinCall {
                    name: name.clone(),
                    args: out,
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::Unary { op, expr: inner } => {
            let ri = resolve_part_refs_expr(parent_name, parts, inner)?;
            Ok(IrExpr::new(
                IrExprKind::Unary {
                    op: *op,
                    expr: Box::new(ri),
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::Binary { op, lhs, rhs } => {
            let rl = resolve_part_refs_expr(parent_name, parts, lhs)?;
            let rr = resolve_part_refs_expr(parent_name, parts, rhs)?;
            Ok(IrExpr::new(
                IrExprKind::Binary {
                    op: *op,
                    lhs: Box::new(rl),
                    rhs: Box::new(rr),
                },
                expr.ty.clone(),
            ))
        }
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let rc = resolve_part_refs_expr(parent_name, parts, cond)?;
            let rt = resolve_part_refs_expr(parent_name, parts, then_branch)?;
            let re = resolve_part_refs_expr(parent_name, parts, else_branch)?;
            Ok(IrExpr::new(
                IrExprKind::If {
                    cond: Box::new(rc),
                    then_branch: Box::new(rt),
                    else_branch: Box::new(re),
                },
                expr.ty.clone(),
            ))
        }
        _ => Ok(expr.clone()),
    }
}

fn check_event_ownership_and_resolve(
    root: &MachineIr,
    own_fields: &BTreeSet<String>,
    parts: &BTreeMap<String, CompositeMachine>,
    ev: &EventDecl,
) -> Result<EventDecl, ComposeError> {
    let mut choices = Vec::with_capacity(ev.choices.len());
    for ch in &ev.choices {
        let domain = match &ch.domain {
            ChoiceDomain::SetExpr(e) => {
                ChoiceDomain::SetExpr(resolve_part_refs_expr(&root.name, parts, e)?)
            }
            ChoiceDomain::FiniteType(t) => ChoiceDomain::FiniteType(t.clone()),
        };
        let filter = match &ch.filter {
            Some(f) => Some(resolve_part_refs_expr(&root.name, parts, f)?),
            None => None,
        };
        choices.push(UnderspecChoice {
            var: ch.var.clone(),
            ty: ch.ty.clone(),
            domain,
            filter,
        });
    }

    let mut guards = Vec::with_capacity(ev.guards.len());
    for g in &ev.guards {
        guards.push(Guard {
            cond: resolve_part_refs_expr(&root.name, parts, &g.cond)?,
            fail_reply: resolve_part_refs_expr(&root.name, parts, &g.fail_reply)?,
            span: g.span,
        });
    }

    let mut transitions = Vec::with_capacity(ev.transitions.len());
    for tr in &ev.transitions {
        match &tr.update {
            TransitionUpdate::PartFieldAssign { part, field, .. } => {
                return Err(ComposeError::IllegalStateWrite {
                    machine: root.name.clone(),
                    event: ev.name.clone(),
                    part: part.clone(),
                    field: field.clone(),
                });
            }
            TransitionUpdate::Assign(val) => {
                if !own_fields.contains(&tr.field) {
                    let (part, field) = split_qualified_field(&tr.field);
                    return Err(ComposeError::IllegalStateWrite {
                        machine: root.name.clone(),
                        event: ev.name.clone(),
                        part,
                        field,
                    });
                }
                transitions.push(Transition {
                    field: tr.field.clone(),
                    update: TransitionUpdate::Assign(resolve_part_refs_expr(
                        &root.name, parts, val,
                    )?),
                    span: tr.span,
                });
            }
            TransitionUpdate::MapPut { key, value } => {
                if !own_fields.contains(&tr.field) {
                    let (part, field) = split_qualified_field(&tr.field);
                    return Err(ComposeError::IllegalStateWrite {
                        machine: root.name.clone(),
                        event: ev.name.clone(),
                        part,
                        field,
                    });
                }
                transitions.push(Transition {
                    field: tr.field.clone(),
                    update: TransitionUpdate::MapPut {
                        key: resolve_part_refs_expr(&root.name, parts, key)?,
                        value: resolve_part_refs_expr(&root.name, parts, value)?,
                    },
                    span: tr.span,
                });
            }
        }
    }

    let mut part_calls = Vec::with_capacity(ev.part_calls.len());
    for pc in &ev.part_calls {
        let child = parts.get(&pc.part).ok_or_else(|| ComposeError::UnknownPartEvent {
            parent: root.name.clone(),
            part: pc.part.clone(),
            event: pc.event.clone(),
        })?;
        let child_ev = child
            .flattened
            .events
            .iter()
            .find(|e| e.name == pc.event)
            .ok_or_else(|| ComposeError::UnknownPartEvent {
                parent: root.name.clone(),
                part: pc.part.clone(),
                event: pc.event.clone(),
            })?;
        if pc.args.len() != child_ev.params.len() {
            return Err(ComposeError::PartTypeMismatch {
                context: format!("event call `{}.{}` in `{}`", pc.part, pc.event, root.name),
                expected: format!("{} args", child_ev.params.len()),
                actual: format!("{} args", pc.args.len()),
            });
        }
        let mut resolved_args = Vec::with_capacity(pc.args.len());
        for (arg, (_, pty)) in pc.args.iter().zip(child_ev.params.iter()) {
            let ra = resolve_part_refs_expr(&root.name, parts, arg)?;
            if !types_compatible(&ra.ty, pty) {
                return Err(ComposeError::PartTypeMismatch {
                    context: format!(
                        "event call `{}.{}` argument in `{}`",
                        pc.part, pc.event, root.name
                    ),
                    expected: pty.to_string(),
                    actual: ra.ty.to_string(),
                });
            }
            resolved_args.push(ra);
        }
        part_calls.push(PartEventCall {
            part: pc.part.clone(),
            event: pc.event.clone(),
            args: resolved_args,
        });
    }

    let mut emits = Vec::with_capacity(ev.emits.len());
    for em in &ev.emits {
        let mut resolved_args = Vec::with_capacity(em.args.len());
        for a in &em.args {
            resolved_args.push(resolve_part_refs_expr(&root.name, parts, a)?);
        }
        emits.push(EmitStmt {
            effect: em.effect.clone(),
            args: resolved_args,
            span: em.span,
        });
    }

    let reply = resolve_part_refs_expr(&root.name, parts, &ev.reply)?;
    Ok(EventDecl {
        name: ev.name.clone(),
        params: ev.params.clone(),
        choices,
        guards,
        part_calls,
        transitions,
        emits,
        reply,
        span: ev.span,
    })
}

fn split_qualified_field(raw: &str) -> (String, String) {
    if let Some((p, f)) = raw.split_once("::") {
        (p.to_owned(), f.to_owned())
    } else if let Some((p, f)) = raw.split_once('.') {
        (p.to_owned(), f.to_owned())
    } else {
        ("<external>".to_owned(), raw.to_owned())
    }
}

fn namespace_event(prefix: &str, ev: &EventDecl) -> EventDecl {
    EventDecl {
        name: format!("{prefix}::{}", ev.name),
        params: ev.params.clone(),
        choices: ev
            .choices
            .iter()
            .map(|c| UnderspecChoice {
                var: c.var.clone(),
                ty: c.ty.clone(),
                domain: match &c.domain {
                    ChoiceDomain::SetExpr(e) => ChoiceDomain::SetExpr(namespace_expr(prefix, e)),
                    ChoiceDomain::FiniteType(t) => ChoiceDomain::FiniteType(t.clone()),
                },
                filter: c.filter.as_ref().map(|f| namespace_expr(prefix, f)),
            })
            .collect(),
        guards: ev
            .guards
            .iter()
            .map(|g| Guard {
                cond: namespace_expr(prefix, &g.cond),
                fail_reply: namespace_expr(prefix, &g.fail_reply),
                span: g.span,
            })
            .collect(),
        part_calls: ev
            .part_calls
            .iter()
            .map(|pc| PartEventCall {
                part: format!("{prefix}::{}", pc.part),
                event: pc.event.clone(),
                args: pc.args.iter().map(|a| namespace_expr(prefix, a)).collect(),
            })
            .collect(),
        transitions: ev
            .transitions
            .iter()
            .map(|tr| Transition {
                field: format!("{prefix}::{}", tr.field),
                update: match &tr.update {
                    TransitionUpdate::Assign(e) => {
                        TransitionUpdate::Assign(namespace_expr(prefix, e))
                    }
                    TransitionUpdate::MapPut { key, value } => TransitionUpdate::MapPut {
                        key: namespace_expr(prefix, key),
                        value: namespace_expr(prefix, value),
                    },
                    TransitionUpdate::PartFieldAssign { part, field, value } => {
                        TransitionUpdate::PartFieldAssign {
                            part: format!("{prefix}::{part}"),
                            field: field.clone(),
                            value: namespace_expr(prefix, value),
                        }
                    }
                },
                span: tr.span,
            })
            .collect(),
        emits: ev
            .emits
            .iter()
            .map(|em| EmitStmt {
                effect: format!("{prefix}::{}", em.effect),
                args: em.args.iter().map(|a| namespace_expr(prefix, a)).collect(),
                span: em.span,
            })
            .collect(),
        reply: namespace_expr(prefix, &ev.reply),
        span: ev.span,
    }
}

fn compose_recursive(
    machines: &BTreeMap<String, MachineIr>,
    root_name: &str,
    visiting: &mut Vec<String>,
) -> Result<CompositeMachine, ComposeError> {
    if let Some(pos) = visiting.iter().position(|n| n == root_name) {
        let mut cycle = visiting[pos..].to_vec();
        cycle.push(root_name.to_owned());
        return Err(ComposeError::CyclicPartHierarchy { cycle });
    }
    let root = machines
        .get(root_name)
        .ok_or_else(|| ComposeError::UnknownMachine(root_name.to_owned()))?;

    visiting.push(root_name.to_owned());

    let mut parts: BTreeMap<String, CompositeMachine> = BTreeMap::new();
    for p in &root.parts {
        if parts.contains_key(&p.name) {
            visiting.pop();
            return Err(ComposeError::DuplicatePartName {
                parent: root.name.clone(),
                part: p.name.clone(),
            });
        }
        if !machines.contains_key(&p.machine) {
            visiting.pop();
            return Err(ComposeError::UnknownPartMachine {
                parent: root.name.clone(),
                part: p.name.clone(),
                machine: p.machine.clone(),
            });
        }
        let child = compose_recursive(machines, &p.machine, visiting)?;
        parts.insert(p.name.clone(), child);
    }

    visiting.pop();

    // Strict ownership tracking across root and all composed parts.
    let mut ownership_claims: Vec<(String, String)> = Vec::new();
    let mut root_own_fields = BTreeSet::new();
    for f in &root.state_fields {
        root_own_fields.insert(f.name.clone());
        ownership_claims.push((f.name.clone(), root.name.clone()));
    }
    for (part_name, child) in &parts {
        for (child_field, child_owner) in &child.state_owners {
            let qualified = format!("{part_name}::{child_field}");
            let owner_path = format!("{part_name}::{child_owner}");
            ownership_claims.push((qualified, owner_path));
        }
    }
    let state_owners = validate_state_ownership(&ownership_claims)?;

    // Flatten types, state fields, effects, buffers, views, invariants, contracts, replies, and events.
    let mut types = root.types.clone();
    let mut state_fields: Vec<StateField> = Vec::new();
    let mut effects: Vec<EffectDecl> = root.effects.clone();
    let mut buffers: Vec<BufferDecl> = root.buffers.clone();
    let mut views: Vec<ViewDecl> = Vec::new();
    let mut invariants: Vec<Invariant> = Vec::new();
    let mut contracts: Vec<AccuracyContract> = Vec::new();
    let mut reply_set: BTreeSet<String> = root.reply_variants.iter().cloned().collect();
    let mut events: Vec<EventDecl> = Vec::new();

    for f in &root.state_fields {
        state_fields.push(StateField {
            name: f.name.clone(),
            ty: f.ty.clone(),
            init: resolve_part_refs_expr(&root.name, &parts, &f.init)?,
        });
    }

    for (part_name, child) in &parts {
        for (tname, tty) in &child.flattened.types {
            types.insert(format!("{part_name}::{tname}"), tty.clone());
        }
        for sf in &child.flattened.state_fields {
            state_fields.push(StateField {
                name: format!("{part_name}::{}", sf.name),
                ty: sf.ty.clone(),
                init: namespace_expr(part_name, &sf.init),
            });
        }
        for ef in &child.flattened.effects {
            effects.push(EffectDecl {
                name: format!("{part_name}::{}", ef.name),
                params: ef.params.clone(),
            });
        }
        for buf in &child.flattened.buffers {
            buffers.push(BufferDecl {
                name: format!("{part_name}::{}", buf.name),
                elem_ty: buf.elem_ty,
                elem_count: buf.elem_count,
                size_bytes: buf.size_bytes,
                min_wasm_pages: buf.min_wasm_pages,
            });
        }
        for v in &child.flattened.views {
            views.push(ViewDecl {
                name: format!("{part_name}::{}", v.name),
                params: v.params.clone(),
                ret_ty: v.ret_ty.clone(),
                body: namespace_expr(part_name, &v.body),
            });
        }
        for inv in &child.flattened.invariants {
            invariants.push(Invariant {
                name: format!("{part_name}::{}", inv.name),
                expr: namespace_expr(part_name, &inv.expr),
                span: inv.span,
            });
        }
        for c in &child.flattened.contracts {
            contracts.push(AccuracyContract {
                name: format!("{part_name}::{}", c.name),
                clauses: c
                    .clauses
                    .iter()
                    .map(|cl| namespace_expr(part_name, cl))
                    .collect(),
                effect_equiv: c.effect_equiv,
                effect_equiv_span: c.effect_equiv_span,
                span: c.span,
            });
        }
        for rv in &child.flattened.reply_variants {
            reply_set.insert(rv.clone());
        }
        for ev in &child.flattened.events {
            events.push(namespace_event(part_name, ev));
        }
    }

    for v in &root.views {
        let resolved_body = resolve_part_refs_expr(&root.name, &parts, &v.body)?;
        let ret_ty = match &v.ret_ty {
            IrType::Opaque(tag) if tag.contains('.') => resolved_body.ty.clone(),
            other => {
                if !types_compatible(&resolved_body.ty, other) {
                    return Err(ComposeError::PartTypeMismatch {
                        context: format!("view `{}` in `{}`", v.name, root.name),
                        expected: other.to_string(),
                        actual: resolved_body.ty.to_string(),
                    });
                }
                other.clone()
            }
        };
        views.push(ViewDecl {
            name: v.name.clone(),
            params: v.params.clone(),
            ret_ty,
            body: resolved_body,
        });
    }

    for inv in &root.invariants {
        invariants.push(Invariant {
            name: inv.name.clone(),
            expr: resolve_part_refs_expr(&root.name, &parts, &inv.expr)?,
            span: inv.span,
        });
    }

    for c in &root.contracts {
        let mut clauses = Vec::with_capacity(c.clauses.len());
        for cl in &c.clauses {
            clauses.push(resolve_part_refs_expr(&root.name, &parts, cl)?);
        }
        contracts.push(AccuracyContract {
            name: c.name.clone(),
            clauses,
            effect_equiv: c.effect_equiv,
            effect_equiv_span: c.effect_equiv_span,
            span: c.span,
        });
    }

    let mut root_events = BTreeMap::new();
    for ev in &root.events {
        let checked = check_event_ownership_and_resolve(root, &root_own_fields, &parts, ev)?;
        root_events.insert(checked.name.clone(), checked.clone());
        events.push(checked);
    }

    if !invariants.is_empty() {
        reply_set.insert("InvariantViolated".to_owned());
    }

    let mut flattened = MachineIr {
        name: root.name.clone(),
        types,
        reply_variants: reply_set.into_iter().collect(),
        state_fields,
        effects,
        buffers,
        effect_equiv: root.effect_equiv,
        views,
        invariants,
        parts: root.parts.clone(),
        contracts,
        events,
        proof_obligations: Vec::new(),
        span: root.span,
    };

    let view_order = check_acyclic_views(&flattened)?;

    let finite_states = flattened.finite_state_count();
    let finite_cases = flattened.finite_transition_count();
    let mut obligations = Vec::new();
    if !flattened.invariants.is_empty() {
        obligations.push(ProofObligation::InitInvariant);
    }
    obligations.push(ProofObligation::StepRefinement { finite_cases });
    for v in &flattened.views {
        obligations.push(ProofObligation::ViewSoundness {
            view_name: v.name.clone(),
            finite_states,
        });
    }
    for inv in &flattened.invariants {
        obligations.push(ProofObligation::InvariantPreservation {
            invariant_name: inv.name.clone(),
            finite_cases,
        });
    }
    obligations.push(ProofObligation::LiveMigration { finite_states });
    for c in &flattened.contracts {
        obligations.push(ProofObligation::AccuracyContract {
            contract_name: c.name.clone(),
        });
    }
    if !flattened.effects.is_empty() {
        obligations.push(ProofObligation::EffectTraceRefinement {
            contract: flattened.effect_equiv,
        });
    }
    for buf in &flattened.buffers {
        obligations.push(ProofObligation::BufferBounds {
            buffer_name: buf.name.clone(),
            size_bytes: buf.size_bytes,
            min_wasm_pages: buf.min_wasm_pages,
        });
    }
    flattened.proof_obligations = obligations;

    Ok(CompositeMachine {
        root_name: root.name.clone(),
        state_owners,
        flattened,
        view_order,
        parts,
        root_events,
        root_own_fields,
    })
}

pub fn compose_machine(
    machines: &BTreeMap<String, MachineIr>,
    root_name: &str,
) -> Result<CompositeMachine, ComposeError> {
    let mut visiting = Vec::new();
    compose_recursive(machines, root_name, &mut visiting)
}

pub fn compose_program(
    program: &ProgramIr,
    root_name: &str,
) -> Result<CompositeMachine, ComposeError> {
    compose_machine(&program.machines, root_name)
}

pub fn eval_composite_init(composite: &CompositeMachine) -> Result<MachineState, EvalError> {
    initial_state(&composite.flattened)
}

pub fn eval_composite_view(
    composite: &CompositeMachine,
    state: &MachineState,
    view_name: &str,
    args: &[Value],
) -> Result<Value, EvalError> {
    eval_view(&composite.flattened, state, view_name, args)
}

fn eval_composite_nullary_views(
    composite: &CompositeMachine,
    state: &MachineState,
) -> Result<BTreeMap<String, Value>, EvalError> {
    let mut views = BTreeMap::new();
    for v in &composite.flattened.views {
        if v.params.is_empty() {
            views.insert(
                v.name.clone(),
                eval_view(&composite.flattened, state, &v.name, &[])?,
            );
        }
    }
    Ok(views)
}

fn extract_part_state(state: &MachineState, part_name: &str) -> MachineState {
    let prefix = format!("{part_name}::");
    let mut sub = BTreeMap::new();
    for (k, v) in state {
        if let Some(rest) = k.strip_prefix(&prefix) {
            sub.insert(rest.to_owned(), v.clone());
        }
    }
    sub
}

fn write_part_state(state: &mut MachineState, part_name: &str, sub: &MachineState) {
    let prefix = format!("{part_name}::");
    for (k, v) in sub {
        state.insert(format!("{prefix}{k}"), v.clone());
    }
}

pub fn eval_composite_step(
    composite: &CompositeMachine,
    state: &MachineState,
    event: &EventCall,
) -> Result<CompositeStepOutcome, EvalError> {
    let snapshot = state.clone();

    // 1. Namespaced child pass-through event (`part::event`).
    if let Some((part_name, child_ev_name)) = event.name.split_once("::") {
        let child = composite.parts.get(part_name).ok_or_else(|| EvalError {
            message: format!("unknown part `{part_name}` in event `{}`", event.name),
        })?;
        let sub_state = extract_part_state(&snapshot, part_name);
        let child_res = eval_composite_step(
            child,
            &sub_state,
            &EventCall {
                name: child_ev_name.to_owned(),
                args: event.args.clone(),
            },
        )?;
        if child_res.guard_failed || child_res.rolled_back {
            let views = eval_composite_nullary_views(composite, &snapshot)?;
            return Ok(CompositeStepOutcome {
                next_state: snapshot,
                reply: child_res.reply,
                effects: Vec::new(),
                views,
                guard_failed: true,
                rolled_back: true,
                failed_part: Some(part_name.to_owned()),
                invariant_failed: child_res.invariant_failed,
            });
        }
        let mut candidate = snapshot.clone();
        write_part_state(&mut candidate, part_name, &child_res.next_state);
        if !eval_invariants(&composite.flattened, &candidate)? {
            let views = eval_composite_nullary_views(composite, &snapshot)?;
            return Ok(CompositeStepOutcome {
                next_state: snapshot,
                reply: Value::Reply("InvariantViolated".to_owned()),
                effects: Vec::new(),
                views,
                guard_failed: true,
                rolled_back: true,
                failed_part: Some(part_name.to_owned()),
                invariant_failed: true,
            });
        }
        let views = eval_composite_nullary_views(composite, &candidate)?;
        let effects = child_res
            .effects
            .into_iter()
            .map(|e| EmittedEffect {
                name: format!("{part_name}::{}", e.name),
                args: e.args,
            })
            .collect();
        return Ok(CompositeStepOutcome {
            next_state: candidate,
            reply: child_res.reply,
            effects,
            views,
            guard_failed: false,
            rolled_back: false,
            failed_part: None,
            invariant_failed: false,
        });
    }

    // 2. Leaf machine without parts delegates directly to `eval_machine_step` + invariant rollback.
    if composite.parts.is_empty() {
        let step = eval_machine_step(&composite.flattened, &snapshot, event)?;
        if step.guard_failed {
            return Ok(CompositeStepOutcome {
                next_state: snapshot,
                reply: step.reply,
                effects: Vec::new(),
                views: step.views,
                guard_failed: true,
                rolled_back: true,
                failed_part: None,
                invariant_failed: false,
            });
        }
        if !eval_invariants(&composite.flattened, &step.next_state)? {
            let views = eval_composite_nullary_views(composite, &snapshot)?;
            return Ok(CompositeStepOutcome {
                next_state: snapshot,
                reply: Value::Reply("InvariantViolated".to_owned()),
                effects: Vec::new(),
                views,
                guard_failed: true,
                rolled_back: true,
                failed_part: None,
                invariant_failed: true,
            });
        }
        return Ok(CompositeStepOutcome {
            next_state: step.next_state,
            reply: step.reply,
            effects: step.effects,
            views: step.views,
            guard_failed: false,
            rolled_back: false,
            failed_part: None,
            invariant_failed: false,
        });
    }

    // 3. Composite root event: evaluate against a single snapshot with atomic multi-part rollback.
    let ev = composite.root_events.get(&event.name).ok_or_else(|| EvalError {
        message: format!("unknown event `{}`", event.name),
    })?;
    if event.args.len() != ev.params.len() {
        return Err(EvalError {
            message: format!(
                "event `{}` expects {} arguments, got {}",
                event.name,
                ev.params.len(),
                event.args.len()
            ),
        });
    }

    let mut params = BTreeMap::new();
    for ((pname, pty), arg) in ev.params.iter().zip(event.args.iter()) {
        if let (IrType::Range { start, end }, Value::U32(v)) = (pty, arg) {
            if *v < *start || *v > *end {
                return Err(EvalError {
                    message: format!(
                        "event `{}` arg `{pname}` = {v} out of range `{start}..{end}`",
                        event.name
                    ),
                });
            }
        }
        params.insert(pname.clone(), arg.clone());
    }
    let locals = BTreeMap::new();

    for g in &ev.guards {
        match eval_expr(&composite.flattened, &snapshot, &params, &locals, &g.cond)? {
            Value::Bool(true) => {}
            Value::Bool(false) => {
                let fail_reply =
                    eval_expr(&composite.flattened, &snapshot, &params, &locals, &g.fail_reply)?;
                let views = eval_composite_nullary_views(composite, &snapshot)?;
                return Ok(CompositeStepOutcome {
                    next_state: snapshot,
                    reply: fail_reply,
                    effects: Vec::new(),
                    views,
                    guard_failed: true,
                    rolled_back: true,
                    failed_part: None,
                    invariant_failed: false,
                });
            }
            other => {
                return Err(EvalError {
                    message: format!("guard evaluated to non-bool `{other:?}`"),
                });
            }
        }
    }

    let mut candidate = snapshot.clone();

    // Apply root-owned state updates evaluated against the pre-event snapshot.
    for tr in &ev.transitions {
        match &tr.update {
            TransitionUpdate::Assign(expr) => {
                let val = eval_expr(&composite.flattened, &snapshot, &params, &locals, expr)?;
                candidate.insert(tr.field.clone(), val);
            }
            TransitionUpdate::MapPut { key, value } => {
                let k = eval_expr(&composite.flattened, &snapshot, &params, &locals, key)?;
                let v = eval_expr(&composite.flattened, &snapshot, &params, &locals, value)?;
                let entry = candidate.get_mut(&tr.field).ok_or_else(|| EvalError {
                    message: format!("missing state map `{}`", tr.field),
                })?;
                match entry {
                    Value::Map(m) => {
                        m.insert(k, v);
                    }
                    other => {
                        return Err(EvalError {
                            message: format!("state `{}` is not a map: `{other:?}`", tr.field),
                        });
                    }
                }
            }
            TransitionUpdate::PartFieldAssign { part, field, .. } => {
                return Err(EvalError {
                    message: format!(
                        "illegal direct write to private part state `{part}.{field}`"
                    ),
                });
            }
        }
    }

    // Execute every child part call; roll back ALL mutations and effects atomically if any child fails.
    let mut collected_effects = Vec::new();
    for pc in &ev.part_calls {
        let child = composite.parts.get(&pc.part).ok_or_else(|| EvalError {
            message: format!("unknown part `{}`", pc.part),
        })?;
        let mut call_args = Vec::with_capacity(pc.args.len());
        for a in &pc.args {
            call_args.push(eval_expr(
                &composite.flattened,
                &snapshot,
                &params,
                &locals,
                a,
            )?);
        }
        let sub_state = extract_part_state(&candidate, &pc.part);
        let child_res = eval_composite_step(
            child,
            &sub_state,
            &EventCall {
                name: pc.event.clone(),
                args: call_args,
            },
        )?;
        if child_res.guard_failed || child_res.rolled_back {
            let views = eval_composite_nullary_views(composite, &snapshot)?;
            return Ok(CompositeStepOutcome {
                next_state: snapshot,
                reply: child_res.reply,
                effects: Vec::new(),
                views,
                guard_failed: true,
                rolled_back: true,
                failed_part: Some(pc.part.clone()),
                invariant_failed: child_res.invariant_failed,
            });
        }
        write_part_state(&mut candidate, &pc.part, &child_res.next_state);
        for ef in child_res.effects {
            collected_effects.push(EmittedEffect {
                name: format!("{}::{}", pc.part, ef.name),
                args: ef.args,
            });
        }
    }

    for em in &ev.emits {
        let mut eval_args = Vec::with_capacity(em.args.len());
        for a in &em.args {
            eval_args.push(eval_expr(
                &composite.flattened,
                &snapshot,
                &params,
                &locals,
                a,
            )?);
        }
        collected_effects.push(EmittedEffect {
            name: em.effect.clone(),
            args: eval_args,
        });
    }

    // Verify ALL composite and child invariants before committing.
    if !eval_invariants(&composite.flattened, &candidate)? {
        let views = eval_composite_nullary_views(composite, &snapshot)?;
        return Ok(CompositeStepOutcome {
            next_state: snapshot,
            reply: Value::Reply("InvariantViolated".to_owned()),
            effects: Vec::new(),
            views,
            guard_failed: true,
            rolled_back: true,
            failed_part: None,
            invariant_failed: true,
        });
    }

    let reply = eval_expr(&composite.flattened, &snapshot, &params, &locals, &ev.reply)?;
    let views = eval_composite_nullary_views(composite, &candidate)?;
    Ok(CompositeStepOutcome {
        next_state: candidate,
        reply,
        effects: collected_effects,
        views,
        guard_failed: false,
        rolled_back: false,
        failed_part: None,
        invariant_failed: false,
    })
}

pub fn eval_composite_trace(
    composite: &CompositeMachine,
    events: &[EventCall],
) -> Result<CompositeTraceOutcome, EvalError> {
    let mut state = eval_composite_init(composite)?;
    if !eval_invariants(&composite.flattened, &state)? {
        return Err(EvalError {
            message: "initial composite state violates invariant".to_owned(),
        });
    }
    let mut steps = Vec::with_capacity(events.len());
    let mut replies = Vec::with_capacity(events.len());
    let mut effects = Vec::new();
    for ev in events {
        let step = eval_composite_step(composite, &state, ev)?;
        state = step.next_state.clone();
        replies.push(step.reply.clone());
        effects.extend(step.effects.iter().cloned());
        steps.push(step);
    }
    Ok(CompositeTraceOutcome {
        steps,
        final_state: state,
        replies,
        effects,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{compile_wrela_source, explain};

    #[test]
    fn rejects_direct_write_to_child_part_private_state() {
        let src = r#"
            machine Child {
              state secret: U32 = 0
              view value: U32 = secret
              on bump() {
                next secret = secret + 1
                reply Ok
              }
            }

            machine BadParent {
              part c: Child
              on tamper() {
                next c.secret = 99
                reply Tampered
              }
            }
        "#;
        let prog = compile_wrela_source(src).expect("parse+typecheck");
        let err = compose_program(&prog, "BadParent")
            .expect_err("direct write to child part state must be rejected");
        assert_eq!(
            err,
            ComposeError::IllegalStateWrite {
                machine: "BadParent".to_owned(),
                event: "tamper".to_owned(),
                part: "c".to_owned(),
                field: "secret".to_owned(),
            }
        );
    }

    #[test]
    fn rejects_duplicate_state_ownership() {
        let claims = vec![
            ("shared_slot".to_owned(), "part_a".to_owned()),
            ("shared_slot".to_owned(), "part_b".to_owned()),
        ];
        let err = validate_state_ownership(&claims)
            .expect_err("duplicate ownership must be rejected");
        assert_eq!(
            err,
            ComposeError::DuplicateStateOwnership {
                field: "shared_slot".to_owned(),
                first_owner: "part_a".to_owned(),
                second_owner: "part_b".to_owned(),
            }
        );
    }

    #[test]
    fn rejects_private_state_read_bypassing_views() {
        let src = r#"
            machine Child {
              state hidden: U32 = 7
              view visible: U32 = hidden
              on noop() { reply Ok }
            }

            machine SnoopingParent {
              part c: Child
              view leaked: U32 = c.hidden
              on noop() { reply Ok }
            }
        "#;
        let prog = compile_wrela_source(src).expect("parse+typecheck");
        let err = compose_program(&prog, "SnoopingParent")
            .expect_err("reading child private state directly must be rejected");
        assert_eq!(
            err,
            ComposeError::IllegalPrivateStateRead {
                machine: "SnoopingParent".to_owned(),
                part: "c".to_owned(),
                field: "hidden".to_owned(),
            }
        );
    }

    #[test]
    fn rejects_cyclic_view_dependencies() {
        let src = r#"
            machine A {
              state x: U32 = 1
              view va: U32 = x
              on noop() { reply Ok }
            }
            machine B {
              part a: A
              view v1: U32 = a.va
              view v2: U32 = v1
              on noop() { reply Ok }
            }
        "#;
        let mut prog = compile_wrela_source(src).expect("compile");
        // Inject a cross-view cycle: v1 -> v2 -> v1 in B.
        let b = prog.machines.get_mut("B").expect("B");
        b.views[0].body = IrExpr::new(
            IrExprKind::ViewCall {
                name: "v2".to_owned(),
                args: vec![],
            },
            IrType::U32,
        );
        let err = compose_program(&prog, "B").expect_err("cyclic view must be rejected");
        assert!(matches!(err, ComposeError::CyclicView { ref cycle } if cycle.len() >= 3));
    }

    #[test]
    fn atomic_multi_part_rollback_leaves_zero_partial_mutations() {
        let src = r#"
            machine Counter {
              state n: U32 = 0
              view val: U32 = n
              on inc() {
                next n = n + 1
                reply IncOk
              }
            }

            machine CapLog {
              state count: U32 = 0
              view recorded: U32 = count
              invariant count <= 2
              on append(v: U32) {
                require count < 2 else Full
                next count = count + 1
                reply Logged
              }
            }

            machine Pair {
              part counter: Counter
              part log: CapLog
              view total: U32 = counter.val + log.recorded
              invariant counter.val == log.recorded
              on step() {
                counter.inc()
                log.append(counter.val)
                reply Stepped
              }
            }
        "#;
        let prog = compile_wrela_source(src).expect("compile Pair");
        let comp = compose_program(&prog, "Pair").expect("compose Pair");
        let dumped = explain(&comp.flattened);
        assert!(dumped.contains("state counter::n: U32 = 0"));
        assert!(dumped.contains("state log::count: U32 = 0"));
        assert!(dumped.contains("view total: U32 = (view.counter::val + view.log::recorded)"));

        let s0 = eval_composite_init(&comp).expect("init");
        let r1 = eval_composite_step(
            &comp,
            &s0,
            &EventCall {
                name: "step".to_owned(),
                args: vec![],
            },
        )
        .expect("step 1");
        assert!(!r1.rolled_back);
        assert_eq!(r1.reply, Value::Reply("Stepped".to_owned()));
        assert_eq!(r1.next_state["counter::n"], Value::U32(1));
        assert_eq!(r1.next_state["log::count"], Value::U32(1));

        let r2 = eval_composite_step(
            &comp,
            &r1.next_state,
            &EventCall {
                name: "step".to_owned(),
                args: vec![],
            },
        )
        .expect("step 2");
        assert!(!r2.rolled_back);
        assert_eq!(r2.next_state["counter::n"], Value::U32(2));
        assert_eq!(r2.next_state["log::count"], Value::U32(2));

        // Step 3: `counter.inc()` succeeds first, THEN `log.append(...)` fails `count < 2` -> Full!
        // Atomic rollback MUST revert `counter::n` back to 2 (zero partial mutation!).
        let r3 = eval_composite_step(
            &comp,
            &r2.next_state,
            &EventCall {
                name: "step".to_owned(),
                args: vec![],
            },
        )
        .expect("step 3 rollback");
        assert!(r3.rolled_back);
        assert!(r3.guard_failed);
        assert_eq!(r3.failed_part.as_deref(), Some("log"));
        assert_eq!(r3.reply, Value::Reply("Full".to_owned()));
        assert_eq!(
            r3.next_state, r2.next_state,
            "atomic rollback must restore BOTH counter and log states identically"
        );
        assert_eq!(r3.next_state["counter::n"], Value::U32(2));
        assert_eq!(r3.next_state["log::count"], Value::U32(2));
    }

    #[test]
    fn atomic_rollback_on_composite_invariant_violation() {
        let src = r#"
            machine Mover {
              state pos: Q16 = 0
              view position: Q16 = pos
              on move_by(dx: Q16) {
                next pos = pos + dx
                reply Moved
              }
            }

            machine Audit {
              state writes: U32 = 0
              view count: U32 = writes
              on bump() {
                next writes = writes + 1
                reply Bumped
              }
            }

            machine BoundedMover {
              part mover: Mover
              part audit: Audit
              invariant mover.position <= 100
              on advance(dx: Q16) {
                mover.move_by(dx)
                audit.bump()
                reply Advanced
              }
            }
        "#;
        let prog = compile_wrela_source(src).expect("compile BoundedMover");
        let comp = compose_program(&prog, "BoundedMover").expect("compose BoundedMover");
        let s0 = eval_composite_init(&comp).expect("init");

        let r1 = eval_composite_step(
            &comp,
            &s0,
            &EventCall {
                name: "advance".to_owned(),
                args: vec![Value::Q16(60)],
            },
        )
        .expect("advance 60");
        assert!(!r1.rolled_back);
        assert_eq!(r1.next_state["mover::pos"], Value::Q16(60));
        assert_eq!(r1.next_state["audit::writes"], Value::U32(1));

        // Advancing by 60 more makes pos=120 > 100: BOTH child events succeed, then composite invariant fails!
        // BOTH mover::pos and audit::writes MUST roll back atomically!
        let r2 = eval_composite_step(
            &comp,
            &r1.next_state,
            &EventCall {
                name: "advance".to_owned(),
                args: vec![Value::Q16(60)],
            },
        )
        .expect("advance 60 violates invariant");
        assert!(r2.rolled_back);
        assert!(r2.invariant_failed);
        assert_eq!(r2.reply, Value::Reply("InvariantViolated".to_owned()));
        assert_eq!(r2.next_state, r1.next_state);
        assert_eq!(r2.next_state["mover::pos"], Value::Q16(60));
        assert_eq!(r2.next_state["audit::writes"], Value::U32(1));
    }
}
