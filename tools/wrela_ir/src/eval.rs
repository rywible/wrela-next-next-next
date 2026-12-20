use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ir::{
    ChoiceDomain, EventDecl, IrBinaryOp, IrExpr, IrExprKind, IrType, IrUnaryOp, MachineIr,
    TransitionUpdate,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    U32(u32),
    Q16(i32),
    Set(BTreeSet<Value>),
    Map(BTreeMap<Value, Value>),
    Record(BTreeMap<String, Value>),
    Reply(String),
    Unit,
}

pub type MachineState = BTreeMap<String, Value>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventCall {
    pub name: String,
    pub args: Vec<Value>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedEffect {
    pub name: String,
    pub args: Vec<Value>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepOutcome {
    pub next_state: MachineState,
    pub reply: Value,
    pub effects: Vec<EmittedEffect>,
    pub views: BTreeMap<String, Value>,
    pub guard_failed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceOutcome {
    pub steps: Vec<StepOutcome>,
    pub final_state: MachineState,
    pub replies: Vec<Value>,
    pub effects: Vec<EmittedEffect>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalError {
    pub message: String,
}

impl EvalError {
    fn new(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
        }
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "eval error: {}", self.message)
    }
}

impl std::error::Error for EvalError {}

pub fn initial_state(ir: &MachineIr) -> Result<MachineState, EvalError> {
    let mut state = BTreeMap::new();
    let empty = BTreeMap::new();
    for field in &ir.state_fields {
        let val = eval_expr(ir, &state, &empty, &empty, &field.init)?;
        state.insert(field.name.clone(), val);
    }
    Ok(state)
}

pub fn eval_view(
    ir: &MachineIr,
    state: &MachineState,
    view_name: &str,
    args: &[Value],
) -> Result<Value, EvalError> {
    let view = ir
        .views
        .iter()
        .find(|v| v.name == view_name)
        .ok_or_else(|| EvalError::new(format!("unknown view `{view_name}`")))?;
    if args.len() != view.params.len() {
        return Err(EvalError::new(format!(
            "view `{view_name}` expects {} arguments, got {}",
            view.params.len(),
            args.len()
        )));
    }
    let mut params = BTreeMap::new();
    for ((pname, _), arg) in view.params.iter().zip(args.iter()) {
        params.insert(pname.clone(), arg.clone());
    }
    let locals = BTreeMap::new();
    eval_expr(ir, state, &params, &locals, &view.body)
}

pub fn eval_invariants(ir: &MachineIr, state: &MachineState) -> Result<bool, EvalError> {
    for inv in &ir.invariants {
        if !eval_bool_expr(ir, state, &inv.expr)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn eval_bool_expr(
    ir: &MachineIr,
    state: &MachineState,
    expr: &IrExpr,
) -> Result<bool, EvalError> {
    let empty = BTreeMap::new();
    match eval_expr(ir, state, &empty, &empty, expr)? {
        Value::Bool(b) => Ok(b),
        other => Err(EvalError::new(format!(
            "boolean clause evaluated to non-bool `{other:?}`"
        ))),
    }
}

fn eval_nullary_views(
    ir: &MachineIr,
    state: &MachineState,
) -> Result<BTreeMap<String, Value>, EvalError> {
    let mut views = BTreeMap::new();
    for v in &ir.views {
        if v.params.is_empty() {
            views.insert(v.name.clone(), eval_view(ir, state, &v.name, &[])?);
        }
    }
    Ok(views)
}

fn domain_values(ty: &IrType) -> Result<Vec<Value>, EvalError> {
    match ty {
        IrType::Bool => Ok(vec![Value::Bool(false), Value::Bool(true)]),
        IrType::Range { start, end } => Ok((*start..=*end).map(Value::U32).collect()),
        IrType::Enum { variants, .. } => {
            Ok(variants.iter().cloned().map(Value::Reply).collect())
        }
        other => Err(EvalError::new(format!(
            "cannot enumerate infinite domain `{other}`"
        ))),
    }
}

fn expand_choice_envs(
    ir: &MachineIr,
    state: &MachineState,
    params: &BTreeMap<String, Value>,
    ev: &EventDecl,
) -> Result<Vec<BTreeMap<String, Value>>, EvalError> {
    let mut envs = vec![BTreeMap::new()];
    for ch in &ev.choices {
        let mut next_envs = Vec::new();
        for env in &envs {
            let candidates: Vec<Value> = match &ch.domain {
                ChoiceDomain::SetExpr(e) => match eval_expr(ir, state, params, env, e)? {
                    Value::Set(s) => s.into_iter().collect(),
                    other => {
                        return Err(EvalError::new(format!(
                            "`choose {}` domain evaluated to non-set `{other:?}`",
                            ch.var
                        )));
                    }
                },
                ChoiceDomain::FiniteType(ty) => domain_values(ty)?,
            };
            for cand in candidates {
                let mut extended = env.clone();
                extended.insert(ch.var.clone(), cand);
                let ok = match &ch.filter {
                    Some(f) => match eval_expr(ir, state, params, &extended, f)? {
                        Value::Bool(b) => b,
                        other => {
                            return Err(EvalError::new(format!(
                                "`choose {}` filter evaluated to non-bool `{other:?}`",
                                ch.var
                            )));
                        }
                    },
                    None => true,
                };
                if ok {
                    next_envs.push(extended);
                }
            }
        }
        envs = next_envs;
    }
    Ok(envs)
}

fn expr_mentions_any_local(expr: &IrExpr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    match &expr.kind {
        IrExprKind::LocalVar(n) => names.contains(n),
        IrExprKind::SetLit(es)
        | IrExprKind::ViewCall { args: es, .. }
        | IrExprKind::PartViewCall { args: es, .. }
        | IrExprKind::BuiltinCall { args: es, .. } => {
            es.iter().any(|e| expr_mentions_any_local(e, names))
        }
        IrExprKind::RecordLit(fields) => fields
            .values()
            .any(|e| expr_mentions_any_local(e, names)),
        IrExprKind::SetComp { elem, source, filter, .. } => {
            expr_mentions_any_local(elem, names)
                || expr_mentions_any_local(source, names)
                || filter.as_ref().is_some_and(|f| expr_mentions_any_local(f, names))
        }
        IrExprKind::FieldAccess { base, .. } | IrExprKind::Unary { expr: base, .. } => {
            expr_mentions_any_local(base, names)
        }
        IrExprKind::MapGet { map: a, key: b }
        | IrExprKind::MapWithout { map: a, key: b }
        | IrExprKind::Binary { lhs: a, rhs: b, .. } => {
            expr_mentions_any_local(a, names) || expr_mentions_any_local(b, names)
        }
        IrExprKind::If { cond, then_branch, else_branch } => {
            expr_mentions_any_local(cond, names)
                || expr_mentions_any_local(then_branch, names)
                || expr_mentions_any_local(else_branch, names)
        }
        _ => false,
    }
}

pub fn eval_machine_step_allowed(
    ir: &MachineIr,
    state: &MachineState,
    event: &EventCall,
) -> Result<Vec<StepOutcome>, EvalError> {
    let ev = ir
        .events
        .iter()
        .find(|e| e.name == event.name)
        .ok_or_else(|| EvalError::new(format!("unknown event `{}`", event.name)))?;
    if event.args.len() != ev.params.len() {
        return Err(EvalError::new(format!(
            "event `{}` expects {} arguments, got {}",
            event.name,
            ev.params.len(),
            event.args.len()
        )));
    }
    let mut params = BTreeMap::new();
    for ((pname, pty), arg) in ev.params.iter().zip(event.args.iter()) {
        if let (IrType::Range { start, end }, Value::U32(v)) = (pty, arg) {
            if *v < *start || *v > *end {
                return Err(EvalError::new(format!(
                    "event `{}` arg `{pname}` = {v} out of range `{start}..{end}`",
                    event.name
                )));
            }
        }
        params.insert(pname.clone(), arg.clone());
    }

    let choice_names: BTreeSet<String> = ev.choices.iter().map(|c| c.var.clone()).collect();
    let empty_locals = BTreeMap::new();
    for g in &ev.guards {
        if !expr_mentions_any_local(&g.cond, &choice_names) {
            match eval_expr(ir, state, &params, &empty_locals, &g.cond)? {
                Value::Bool(true) => {}
                Value::Bool(false) => {
                    let fail_reply = eval_expr(ir, state, &params, &empty_locals, &g.fail_reply)?;
                    let views = eval_nullary_views(ir, state)?;
                    return Ok(vec![StepOutcome {
                        next_state: state.clone(),
                        reply: fail_reply,
                        effects: Vec::new(),
                        views,
                        guard_failed: true,
                    }]);
                }
                other => {
                    return Err(EvalError::new(format!(
                        "guard evaluated to non-bool `{other:?}`"
                    )));
                }
            }
        }
    }

    let choice_envs = expand_choice_envs(ir, state, &params, ev)?;
    if choice_envs.is_empty() {
        return Err(EvalError::new(format!(
            "event `{}` has no valid `choose` assignment",
            event.name
        )));
    }

    let mut outcomes = Vec::with_capacity(choice_envs.len());
    for locals in choice_envs {
        let mut failed: Option<Value> = None;
        for g in &ev.guards {
            if !expr_mentions_any_local(&g.cond, &choice_names) {
                continue;
            }
            match eval_expr(ir, state, &params, &locals, &g.cond)? {
                Value::Bool(true) => {}
                Value::Bool(false) => {
                    failed = Some(eval_expr(ir, state, &params, &locals, &g.fail_reply)?);
                    break;
                }
                other => {
                    return Err(EvalError::new(format!(
                        "guard evaluated to non-bool `{other:?}`"
                    )));
                }
            }
        }
        if let Some(fail_reply) = failed {
            let views = eval_nullary_views(ir, state)?;
            outcomes.push(StepOutcome {
                next_state: state.clone(),
                reply: fail_reply,
                effects: Vec::new(),
                views,
                guard_failed: true,
            });
            continue;
        }

        // Atomic commit: evaluate every `next` expression against the pre-event snapshot `state`.
        let mut next_state = state.clone();
        for tr in &ev.transitions {
            match &tr.update {
                TransitionUpdate::Assign(expr) => {
                    let val = eval_expr(ir, state, &params, &locals, expr)?;
                    next_state.insert(tr.field.clone(), val);
                }
                TransitionUpdate::MapPut { key, value } => {
                    let k = eval_expr(ir, state, &params, &locals, key)?;
                    let v = eval_expr(ir, state, &params, &locals, value)?;
                    let entry = next_state.get_mut(&tr.field).ok_or_else(|| {
                        EvalError::new(format!("missing state map `{}`", tr.field))
                    })?;
                    match entry {
                        Value::Map(m) => {
                            m.insert(k, v);
                        }
                        other => {
                            return Err(EvalError::new(format!(
                                "state `{}` is not a map: `{other:?}`",
                                tr.field
                            )));
                        }
                    }
                }
                TransitionUpdate::PartFieldAssign { part, field, .. } => {
                    return Err(EvalError::new(format!(
                        "illegal direct write to part state `{part}.{field}` outside `{part}` events"
                    )));
                }
            }
        }
        let mut effects = Vec::with_capacity(ev.emits.len());
        for em in &ev.emits {
            let mut eval_args = Vec::with_capacity(em.args.len());
            for a in &em.args {
                eval_args.push(eval_expr(ir, state, &params, &locals, a)?);
            }
            effects.push(EmittedEffect {
                name: em.effect.clone(),
                args: eval_args,
            });
        }
        let reply = eval_expr(ir, state, &params, &locals, &ev.reply)?;
        let views = eval_nullary_views(ir, &next_state)?;
        outcomes.push(StepOutcome {
            next_state,
            reply,
            effects,
            views,
            guard_failed: false,
        });
    }
    Ok(outcomes)
}

pub fn eval_machine_step(
    ir: &MachineIr,
    state: &MachineState,
    event: &EventCall,
) -> Result<StepOutcome, EvalError> {
    let mut outcomes = eval_machine_step_allowed(ir, state, event)?;
    Ok(outcomes.remove(0))
}

pub fn eval_machine_trace(
    ir: &MachineIr,
    events: &[EventCall],
) -> Result<TraceOutcome, EvalError> {
    let mut state = initial_state(ir)?;
    if !eval_invariants(ir, &state)? {
        return Err(EvalError::new("initial state violates invariant"));
    }
    let mut steps = Vec::with_capacity(events.len());
    let mut replies = Vec::with_capacity(events.len());
    let mut effects = Vec::new();
    for ev in events {
        let step = eval_machine_step(ir, &state, ev)?;
        if !eval_invariants(ir, &step.next_state)? {
            return Err(EvalError::new(format!(
                "event `{}` violated invariant",
                ev.name
            )));
        }
        state = step.next_state.clone();
        replies.push(step.reply.clone());
        effects.extend(step.effects.iter().cloned());
        steps.push(step);
    }
    Ok(TraceOutcome {
        steps,
        final_state: state,
        replies,
        effects,
    })
}

pub(crate) fn eval_expr(
    ir: &MachineIr,
    state: &MachineState,
    params: &BTreeMap<String, Value>,
    locals: &BTreeMap<String, Value>,
    expr: &IrExpr,
) -> Result<Value, EvalError> {
    match &expr.kind {
        IrExprKind::BoolLit(b) => Ok(Value::Bool(*b)),
        IrExprKind::IntLit(v) => match expr.ty {
            IrType::Q16 => Ok(Value::Q16(*v as i32)),
            IrType::Unit => Ok(Value::Unit),
            _ => Ok(Value::U32(*v as u32)),
        },
        IrExprKind::EmptySet(_) => Ok(Value::Set(BTreeSet::new())),
        IrExprKind::EmptyMap { .. } => Ok(Value::Map(BTreeMap::new())),
        IrExprKind::DomainAll(ty) => {
            let vals = domain_values(ty)?;
            Ok(Value::Set(vals.into_iter().collect()))
        }
        IrExprKind::SetLit(elems) => {
            let mut set = BTreeSet::new();
            for e in elems {
                set.insert(eval_expr(ir, state, params, locals, e)?);
            }
            Ok(Value::Set(set))
        }
        IrExprKind::RecordLit(fields) => {
            let mut rec = BTreeMap::new();
            for (fname, fexpr) in fields {
                rec.insert(fname.clone(), eval_expr(ir, state, params, locals, fexpr)?);
            }
            Ok(Value::Record(rec))
        }
        IrExprKind::SetComp {
            elem,
            binders,
            source,
            filter,
        } => {
            let src = eval_expr(ir, state, params, locals, source)?;
            let mut out = BTreeSet::new();
            match (src, binders.as_slice()) {
                (Value::Set(items), [(b, _)]) => {
                    for item in items {
                        let mut ext = locals.clone();
                        ext.insert(b.clone(), item);
                        let keep = match filter {
                            Some(f) => match eval_expr(ir, state, params, &ext, f)? {
                                Value::Bool(ok) => ok,
                                other => {
                                    return Err(EvalError::new(format!(
                                        "non-bool filter `{other:?}`"
                                    )));
                                }
                            },
                            None => true,
                        };
                        if keep {
                            out.insert(eval_expr(ir, state, params, &ext, elem)?);
                        }
                    }
                }
                (Value::Map(map), [(kb, _), (vb, _)]) => {
                    for (k, v) in map {
                        let mut ext = locals.clone();
                        ext.insert(kb.clone(), k);
                        ext.insert(vb.clone(), v);
                        let keep = match filter {
                            Some(f) => match eval_expr(ir, state, params, &ext, f)? {
                                Value::Bool(ok) => ok,
                                other => {
                                    return Err(EvalError::new(format!(
                                        "non-bool filter `{other:?}`"
                                    )));
                                }
                            },
                            None => true,
                        };
                        if keep {
                            out.insert(eval_expr(ir, state, params, &ext, elem)?);
                        }
                    }
                }
                (other, _) => {
                    return Err(EvalError::new(format!(
                        "unsupported comprehension source `{other:?}`"
                    )));
                }
            }
            Ok(Value::Set(out))
        }
        IrExprKind::StateVar(name) => state
            .get(name)
            .cloned()
            .ok_or_else(|| EvalError::new(format!("missing state variable `{name}`"))),
        IrExprKind::ParamVar(name) => params
            .get(name)
            .cloned()
            .ok_or_else(|| EvalError::new(format!("missing parameter `{name}`"))),
        IrExprKind::LocalVar(name) => locals
            .get(name)
            .cloned()
            .ok_or_else(|| EvalError::new(format!("missing local `{name}`"))),
        IrExprKind::ViewCall { name, args } => {
            let mut eval_args = Vec::with_capacity(args.len());
            for a in args {
                eval_args.push(eval_expr(ir, state, params, locals, a)?);
            }
            eval_view(ir, state, name, &eval_args)
        }
        IrExprKind::PartViewCall { part, view, .. } => Err(EvalError::new(format!(
            "unresolved part view `{part}.{view}` requires composition"
        ))),
        IrExprKind::PartStateRef { part, field } => Err(EvalError::new(format!(
            "illegal direct access to private part state `{part}.{field}`"
        ))),
        IrExprKind::ReplyVariant(v) => Ok(Value::Reply(v.clone())),
        IrExprKind::FieldAccess { base, field } => {
            match eval_expr(ir, state, params, locals, base)? {
                Value::Record(fields) => fields
                    .get(field)
                    .cloned()
                    .ok_or_else(|| EvalError::new(format!("missing record field `{field}`"))),
                other => Err(EvalError::new(format!(
                    "field access `.{field}` on non-record `{other:?}`"
                ))),
            }
        }
        IrExprKind::MapGet { map, key } => {
            let mv = eval_expr(ir, state, params, locals, map)?;
            let kv = eval_expr(ir, state, params, locals, key)?;
            match mv {
                Value::Map(m) => m
                    .get(&kv)
                    .cloned()
                    .ok_or_else(|| EvalError::new(format!("missing map key `{kv:?}`"))),
                other => Err(EvalError::new(format!("indexing non-map `{other:?}`"))),
            }
        }
        IrExprKind::MapWithout { map, key } => {
            let mv = eval_expr(ir, state, params, locals, map)?;
            let kv = eval_expr(ir, state, params, locals, key)?;
            match mv {
                Value::Map(mut m) => {
                    m.remove(&kv);
                    Ok(Value::Map(m))
                }
                other => Err(EvalError::new(format!("`without` on non-map `{other:?}`"))),
            }
        }
        IrExprKind::BuiltinCall { name, args } if name == "abs" && args.len() == 1 => {
            match eval_expr(ir, state, params, locals, &args[0])? {
                Value::Q16(x) => Ok(Value::Q16(x.wrapping_abs())),
                Value::U32(x) => Ok(Value::U32(x)),
                other => Err(EvalError::new(format!("`abs` on `{other:?}`"))),
            }
        }
        IrExprKind::BuiltinCall { name, .. } => {
            Err(EvalError::new(format!("unknown builtin `{name}`")))
        }
        IrExprKind::Unary { op, expr } => {
            let v = eval_expr(ir, state, params, locals, expr)?;
            match (op, v) {
                (IrUnaryOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                (IrUnaryOp::Neg, Value::Q16(x)) => Ok(Value::Q16(x.wrapping_neg())),
                (IrUnaryOp::Neg, Value::U32(x)) => Ok(Value::U32(x.wrapping_neg())),
                (_, other) => Err(EvalError::new(format!(
                    "invalid unary `{op:?}` on `{other:?}`"
                ))),
            }
        }
        IrExprKind::Binary { op, lhs, rhs } => {
            let lv = eval_expr(ir, state, params, locals, lhs)?;
            let rv = eval_expr(ir, state, params, locals, rhs)?;
            eval_binary(*op, lv, rv)
        }
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => match eval_expr(ir, state, params, locals, cond)? {
            Value::Bool(true) => eval_expr(ir, state, params, locals, then_branch),
            Value::Bool(false) => eval_expr(ir, state, params, locals, else_branch),
            other => Err(EvalError::new(format!("`if` cond non-bool `{other:?}`"))),
        },
    }
}

fn eval_binary(op: IrBinaryOp, lv: Value, rv: Value) -> Result<Value, EvalError> {
    match (op, lv, rv) {
        (IrBinaryOp::And, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a && b)),
        (IrBinaryOp::Or, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a || b)),
        (IrBinaryOp::Eq, a, b) => Ok(Value::Bool(a == b)),
        (IrBinaryOp::Ne, a, b) => Ok(Value::Bool(a != b)),
        (IrBinaryOp::Lt, Value::U32(a), Value::U32(b)) => Ok(Value::Bool(a < b)),
        (IrBinaryOp::Le, Value::U32(a), Value::U32(b)) => Ok(Value::Bool(a <= b)),
        (IrBinaryOp::Gt, Value::U32(a), Value::U32(b)) => Ok(Value::Bool(a > b)),
        (IrBinaryOp::Ge, Value::U32(a), Value::U32(b)) => Ok(Value::Bool(a >= b)),
        (IrBinaryOp::Lt, Value::Q16(a), Value::Q16(b)) => Ok(Value::Bool(a < b)),
        (IrBinaryOp::Le, Value::Q16(a), Value::Q16(b)) => Ok(Value::Bool(a <= b)),
        (IrBinaryOp::Gt, Value::Q16(a), Value::Q16(b)) => Ok(Value::Bool(a > b)),
        (IrBinaryOp::Ge, Value::Q16(a), Value::Q16(b)) => Ok(Value::Bool(a >= b)),
        (IrBinaryOp::Add, Value::U32(a), Value::U32(b)) => Ok(Value::U32(a.wrapping_add(b))),
        (IrBinaryOp::Sub, Value::U32(a), Value::U32(b)) => Ok(Value::U32(a.wrapping_sub(b))),
        (IrBinaryOp::Mul, Value::U32(a), Value::U32(b)) => Ok(Value::U32(a.wrapping_mul(b))),
        (IrBinaryOp::Div, Value::U32(a), Value::U32(b)) => a
            .checked_div(b)
            .map(Value::U32)
            .ok_or_else(|| EvalError::new("division by zero")),
        (IrBinaryOp::Rem, Value::U32(a), Value::U32(b)) => a
            .checked_rem(b)
            .map(Value::U32)
            .ok_or_else(|| EvalError::new("remainder by zero")),
        (IrBinaryOp::Add, Value::Q16(a), Value::Q16(b)) => Ok(Value::Q16(a.wrapping_add(b))),
        (IrBinaryOp::Sub, Value::Q16(a), Value::Q16(b)) => Ok(Value::Q16(a.wrapping_sub(b))),
        (IrBinaryOp::Mul, Value::Q16(a), Value::Q16(b)) => {
            let prod = (i64::from(a) * i64::from(b)) >> 16;
            Ok(Value::Q16(prod as i32))
        }
        (IrBinaryOp::SetUnion, Value::Set(a), Value::Set(b)) => {
            Ok(Value::Set(a.union(&b).cloned().collect()))
        }
        (IrBinaryOp::SetDiff, Value::Set(a), Value::Set(b)) => {
            Ok(Value::Set(a.difference(&b).cloned().collect()))
        }
        (IrBinaryOp::SetSubsetEq, Value::Set(a), Value::Set(b)) => {
            Ok(Value::Bool(a.is_subset(&b)))
        }
        (IrBinaryOp::SetIn, elem, Value::Set(set)) => Ok(Value::Bool(set.contains(&elem))),
        (IrBinaryOp::SetNotIn, elem, Value::Set(set)) => Ok(Value::Bool(!set.contains(&elem))),
        (IrBinaryOp::MapIn, key, Value::Map(map)) => Ok(Value::Bool(map.contains_key(&key))),
        (IrBinaryOp::MapNotIn, key, Value::Map(map)) => Ok(Value::Bool(!map.contains_key(&key))),
        (op, a, b) => Err(EvalError::new(format!(
            "invalid binary `{op:?}` on `{a:?}` and `{b:?}`"
        ))),
    }
}
