use std::fmt::Write as _;

use crate::ast::{CmpOp, OptDirection};
use crate::ir::{
    ChoiceDomain, DeploySpec, IrBinaryOp, IrExpr, IrExprKind, IrUnaryOp, MachineIr, ProgramIr,
    ProofObligation, TransitionUpdate,
};

pub fn explain(machine: &MachineIr) -> String {
    let mut out = String::with_capacity(1024);
    let _ = writeln!(out, "machine {} {{", machine.name);

    match (
        machine.finite_state_count(),
        machine.finite_event_count(),
        machine.finite_transition_count(),
    ) {
        (Some(s), Some(e), Some(t)) => {
            let _ = writeln!(
                out,
                "  domain: finite (|S| = {s}, |E| = {e}, |S x E| = {t})"
            );
        }
        _ => {
            let _ = writeln!(out, "  domain: unbounded");
        }
    }

    if !machine.types.is_empty() {
        let _ = writeln!(out, "  types:");
        for (name, ty) in &machine.types {
            match ty.finite_cardinality() {
                Some(card) => {
                    let _ = writeln!(out, "    type {name} = {ty} [cardinality={card}]");
                }
                None => {
                    let _ = writeln!(out, "    type {name} = {ty}");
                }
            }
        }
    }

    if !machine.reply_variants.is_empty() {
        let tagged: Vec<String> = machine
            .reply_variants
            .iter()
            .enumerate()
            .map(|(i, v)| format!("{v}={i}"))
            .collect();
        let _ = writeln!(out, "  replies: [{}]", tagged.join(", "));
    }

    if !machine.parts.is_empty() {
        let _ = writeln!(out, "  parts:");
        for p in &machine.parts {
            if p.type_args.is_empty() {
                let _ = writeln!(out, "    part {}: {}", p.name, p.machine);
            } else {
                let args: Vec<String> = p.type_args.iter().map(ToString::to_string).collect();
                let _ = writeln!(
                    out,
                    "    part {}: {}<{}>",
                    p.name,
                    p.machine,
                    args.join(", ")
                );
            }
        }
    }

    let _ = writeln!(out, "  state:");
    for f in &machine.state_fields {
        let _ = writeln!(
            out,
            "    state {}: {} = {}",
            f.name,
            f.ty,
            format_expr(&f.init)
        );
    }

    if !machine.buffers.is_empty() {
        let _ = writeln!(out, "  buffers:");
        for buf in &machine.buffers {
            let _ = writeln!(
                out,
                "    buffer {}: {}[{}] (size_bytes={}, min_pages={})",
                buf.name, buf.elem_ty, buf.elem_count, buf.size_bytes, buf.min_wasm_pages
            );
        }
    }

    if !machine.effects.is_empty() {
        let _ = writeln!(out, "  effects (effect_equiv={}):", machine.effect_equiv);
        for ef in &machine.effects {
            let ps: Vec<String> = ef
                .params
                .iter()
                .map(|(n, t)| format!("{n}: {t}"))
                .collect();
            let _ = writeln!(out, "    effect {}({})", ef.name, ps.join(", "));
        }
    }

    if !machine.views.is_empty() {
        let _ = writeln!(out, "  views:");
        for v in &machine.views {
            if v.params.is_empty() {
                let _ = writeln!(
                    out,
                    "    view {}: {} = {}",
                    v.name,
                    v.ret_ty,
                    format_expr(&v.body)
                );
            } else {
                let ps: Vec<String> = v
                    .params
                    .iter()
                    .map(|(n, t)| format!("{n}: {t}"))
                    .collect();
                let _ = writeln!(
                    out,
                    "    view {}({}): {} = {}",
                    v.name,
                    ps.join(", "),
                    v.ret_ty,
                    format_expr(&v.body)
                );
            }
        }
    }

    if !machine.invariants.is_empty() {
        let _ = writeln!(out, "  invariants:");
        for inv in &machine.invariants {
            let _ = writeln!(out, "    invariant {}: {}", inv.name, format_expr(&inv.expr));
        }
    }

    if !machine.contracts.is_empty() {
        let _ = writeln!(out, "  contracts:");
        for c in &machine.contracts {
            let mut parts: Vec<String> = c.clauses.iter().map(format_expr).collect();
            if let Some(eq) = c.effect_equiv {
                parts.push(format!("effect_equiv {eq}"));
            }
            let _ = writeln!(out, "    contract {}: [{}]", c.name, parts.join("; "));
        }
    }

    let _ = writeln!(out, "  events:");
    for ev in &machine.events {
        let ps: Vec<String> = ev
            .params
            .iter()
            .map(|(n, t)| format!("{n}: {t}"))
            .collect();
        let _ = writeln!(out, "    on {}({}) {{", ev.name, ps.join(", "));
        for ch in &ev.choices {
            let dom = match &ch.domain {
                ChoiceDomain::SetExpr(e) => format!("in {}", format_expr(e)),
                ChoiceDomain::FiniteType(t) => format!(": {t}"),
            };
            match &ch.filter {
                Some(f) => {
                    let _ = writeln!(
                        out,
                        "      choose {} {} where {}",
                        ch.var,
                        dom,
                        format_expr(f)
                    );
                }
                None => {
                    let _ = writeln!(out, "      choose {} {}", ch.var, dom);
                }
            }
        }
        for g in &ev.guards {
            let _ = writeln!(
                out,
                "      require {} else {}",
                format_expr(&g.cond),
                format_expr(&g.fail_reply)
            );
        }
        for pc in &ev.part_calls {
            let args: Vec<String> = pc.args.iter().map(format_expr).collect();
            let _ = writeln!(out, "      {}.{}({})", pc.part, pc.event, args.join(", "));
        }
        for tr in &ev.transitions {
            match &tr.update {
                TransitionUpdate::Assign(e) => {
                    let _ = writeln!(out, "      next {} = {}", tr.field, format_expr(e));
                }
                TransitionUpdate::MapPut { key, value } => {
                    let _ = writeln!(
                        out,
                        "      next {}[{}] = {}",
                        tr.field,
                        format_expr(key),
                        format_expr(value)
                    );
                }
                TransitionUpdate::PartFieldAssign { part, field, value } => {
                    let _ = writeln!(
                        out,
                        "      next {part}.{field} = {}",
                        format_expr(value)
                    );
                }
            }
        }
        for em in &ev.emits {
            let args: Vec<String> = em.args.iter().map(format_expr).collect();
            let _ = writeln!(out, "      emit {}({})", em.effect, args.join(", "));
        }
        let _ = writeln!(out, "      reply {}", format_expr(&ev.reply));
        let _ = writeln!(out, "    }}");
    }

    let _ = writeln!(out, "  proof_obligations:");
    for ob in &machine.proof_obligations {
        match ob {
            ProofObligation::InitInvariant => {
                let _ = writeln!(out, "    - init_invariant: init satisfies all invariants");
            }
            ProofObligation::StepRefinement {
                finite_cases: Some(n),
            } => {
                let _ = writeln!(
                    out,
                    "    - step_refinement: exhaustive forward simulation ({n} state x event cases)"
                );
            }
            ProofObligation::StepRefinement { finite_cases: None } => {
                let _ = writeln!(
                    out,
                    "    - step_refinement: universal forward simulation (symbolic)"
                );
            }
            ProofObligation::ViewSoundness {
                view_name,
                finite_states: Some(n),
            } => {
                let _ = writeln!(
                    out,
                    "    - view_soundness({view_name}): decoder matches equation over {n} states"
                );
            }
            ProofObligation::ViewSoundness {
                view_name,
                finite_states: None,
            } => {
                let _ = writeln!(
                    out,
                    "    - view_soundness({view_name}): decoder matches equation (symbolic)"
                );
            }
            ProofObligation::InvariantPreservation {
                invariant_name,
                finite_cases: Some(n),
            } => {
                let _ = writeln!(
                    out,
                    "    - invariant_preservation({invariant_name}): preserved across {n} cases"
                );
            }
            ProofObligation::InvariantPreservation {
                invariant_name,
                finite_cases: None,
            } => {
                let _ = writeln!(
                    out,
                    "    - invariant_preservation({invariant_name}): preserved universally"
                );
            }
            ProofObligation::LiveMigration {
                finite_states: Some(n),
            } => {
                let _ = writeln!(
                    out,
                    "    - live_migration: abs_new(migrate(r)) == abs_old(r) across {n} states"
                );
            }
            ProofObligation::LiveMigration {
                finite_states: None,
            } => {
                let _ = writeln!(
                    out,
                    "    - live_migration: abs_new(migrate(r)) == abs_old(r) (symbolic)"
                );
            }
            ProofObligation::AccuracyContract { contract_name } => {
                let _ = writeln!(
                    out,
                    "    - accuracy_contract({contract_name}): bounded error check"
                );
            }
            ProofObligation::EffectTraceRefinement { contract } => {
                let _ = writeln!(
                    out,
                    "    - effect_trace_refinement: effect_equiv {contract}"
                );
            }
            ProofObligation::BufferBounds {
                buffer_name,
                size_bytes,
                min_wasm_pages,
            } => {
                let _ = writeln!(
                    out,
                    "    - buffer_bounds({buffer_name}): linear memory {size_bytes} bytes ({min_wasm_pages} pages)"
                );
            }
        }
    }

    let _ = writeln!(out, "}}");
    out
}

pub fn explain_deploy(deploy: &DeploySpec) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "deploy {} on {} {{", deploy.machine, deploy.target);
    for lim in &deploy.limits {
        let op = match lim.op {
            CmpOp::Le => "<=",
            CmpOp::Lt => "<",
            CmpOp::Ge => ">=",
            CmpOp::Gt => ">",
            CmpOp::Eq => "==",
        };
        match &lim.unit {
            Some(u) => {
                let _ = writeln!(
                    out,
                    "  require {} {} {} {} (normalized={})",
                    lim.metric, op, lim.raw_value, u, lim.normalized_value
                );
            }
            None => {
                let _ = writeln!(out, "  require {} {} {}", lim.metric, op, lim.raw_value);
            }
        }
    }
    if let Some(eq) = deploy.effect_equiv {
        let _ = writeln!(out, "  effect_equiv {eq}");
    }
    if let Some(obj) = &deploy.objective {
        let dir = match obj.direction {
            OptDirection::Maximize => "maximize",
            OptDirection::Minimize => "minimize",
        };
        match obj.budget_fuel {
            Some(b) => {
                let _ = writeln!(
                    out,
                    "  {dir} {} over {} within {} fuel",
                    obj.metric, obj.workload, b
                );
            }
            None => {
                let _ = writeln!(out, "  {dir} {} over {}", obj.metric, obj.workload);
            }
        }
    }
    let _ = writeln!(out, "}}");
    out
}

pub fn explain_program(program: &ProgramIr) -> String {
    let mut out = String::new();
    for m in program.machines.values() {
        out.push_str(&explain(m));
    }
    for d in &program.deploys {
        out.push_str(&explain_deploy(d));
    }
    out
}

pub fn format_expr(expr: &IrExpr) -> String {
    match &expr.kind {
        IrExprKind::BoolLit(b) => b.to_string(),
        IrExprKind::IntLit(v) => v.to_string(),
        IrExprKind::EmptySet(_) => "{}".to_owned(),
        IrExprKind::EmptyMap { .. } => "{}".to_owned(),
        IrExprKind::DomainAll(ty) => format!("all({ty})"),
        IrExprKind::SetLit(elems) => {
            let parts: Vec<String> = elems.iter().map(format_expr).collect();
            format!("{{{}}}", parts.join(", "))
        }
        IrExprKind::RecordLit(fields) => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", format_expr(v)))
                .collect();
            format!("{{ {} }}", parts.join(", "))
        }
        IrExprKind::SetComp {
            elem,
            binders,
            source,
            filter,
        } => {
            let bs: Vec<&str> = binders.iter().map(|(b, _)| b.as_str()).collect();
            let bstr = if bs.len() == 1 {
                bs[0].to_owned()
            } else {
                format!("({})", bs.join(", "))
            };
            match filter {
                Some(f) => format!(
                    "{{ {} for {bstr} in {} if {} }}",
                    format_expr(elem),
                    format_expr(source),
                    format_expr(f)
                ),
                None => format!(
                    "{{ {} for {bstr} in {} }}",
                    format_expr(elem),
                    format_expr(source)
                ),
            }
        }
        IrExprKind::StateVar(n) | IrExprKind::ParamVar(n) | IrExprKind::LocalVar(n) => n.clone(),
        IrExprKind::ViewCall { name, args } => {
            if args.is_empty() {
                format!("view.{name}")
            } else {
                let a: Vec<String> = args.iter().map(format_expr).collect();
                format!("view.{name}({})", a.join(", "))
            }
        }
        IrExprKind::PartViewCall { part, view, args } => {
            if args.is_empty() {
                format!("{part}.view.{view}")
            } else {
                let a: Vec<String> = args.iter().map(format_expr).collect();
                format!("{part}.view.{view}({})", a.join(", "))
            }
        }
        IrExprKind::PartStateRef { part, field } => format!("{part}.{field}"),
        IrExprKind::ReplyVariant(v) => v.clone(),
        IrExprKind::FieldAccess { base, field } => format!("{}.{field}", format_expr(base)),
        IrExprKind::MapGet { map, key } => format!("{}[{}]", format_expr(map), format_expr(key)),
        IrExprKind::MapWithout { map, key } => {
            format!("{}.without({})", format_expr(map), format_expr(key))
        }
        IrExprKind::BuiltinCall { name, args } => {
            let a: Vec<String> = args.iter().map(format_expr).collect();
            format!("{name}({})", a.join(", "))
        }
        IrExprKind::Unary { op, expr } => match op {
            IrUnaryOp::Not => format!("(not {})", format_expr(expr)),
            IrUnaryOp::Neg => format!("(-{})", format_expr(expr)),
        },
        IrExprKind::Binary { op, lhs, rhs } => {
            let sym = match op {
                IrBinaryOp::Or => "or",
                IrBinaryOp::And => "and",
                IrBinaryOp::Eq => "==",
                IrBinaryOp::Ne => "!=",
                IrBinaryOp::Lt => "<",
                IrBinaryOp::Le => "<=",
                IrBinaryOp::Gt => ">",
                IrBinaryOp::Ge => ">=",
                IrBinaryOp::Add => "+",
                IrBinaryOp::Sub => "-",
                IrBinaryOp::Mul => "*",
                IrBinaryOp::Div => "/",
                IrBinaryOp::Rem => "%",
                IrBinaryOp::SetUnion => "union",
                IrBinaryOp::SetDiff => "diff",
                IrBinaryOp::SetSubsetEq => "subseteq",
                IrBinaryOp::SetIn | IrBinaryOp::MapIn => "in",
                IrBinaryOp::SetNotIn | IrBinaryOp::MapNotIn => "not in",
            };
            format!("({} {sym} {})", format_expr(lhs), format_expr(rhs))
        }
        IrExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(if {} then {} else {})",
            format_expr(cond),
            format_expr(then_branch),
            format_expr(else_branch)
        ),
    }
}
