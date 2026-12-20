use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ast::{
    BinaryOp, BufferElemAst, ChooseDomainAst, CmpOp, DeployAst, DeployClauseAst, EffectEquivAst,
    EventStmtAst, ExprAst, MachineAst, MachineItemAst, NextTargetAst, ProgramAst, TypeDefAst,
    TypeExprAst, UnaryOp,
};
use crate::ir::{
    AccuracyContract, BufferDecl, BufferElemType, ChoiceDomain, DeployObjective, DeploySpec,
    DeployTarget, EffectDecl, EffectEquivContract, EmitStmt, EventDecl, Guard, Invariant,
    IrBinaryOp, IrExpr, IrExprKind, IrType, IrUnaryOp, MachineIr, PartDecl, PartEventCall,
    ProgramIr, ProofObligation, ResourceLimit, StateField, Transition, TransitionUpdate,
    UnderspecChoice, ViewDecl,
};
use crate::lexer::Span;

const WASM_PAGE_BYTES: u64 = 65_536;
const MAX_WASM_MEM_PAGES: u32 = 4096;
const MAX_BUFFER_BYTES: u64 = (MAX_WASM_MEM_PAGES as u64) * WASM_PAGE_BYTES;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeError {
    pub message: String,
    pub span: Option<Span>,
}

impl TypeError {
    fn new(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
            span: None,
        }
    }

    fn at(span: Span, msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
            span: Some(span),
        }
    }

    fn with_span(mut self, span: Span) -> Self {
        if self.span.is_none() {
            self.span = Some(span);
        }
        self
    }
}

impl fmt::Display for TypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "type error: {}", self.message)
    }
}

impl std::error::Error for TypeError {}

pub fn elaborate_program(ast: &ProgramAst) -> Result<ProgramIr, TypeError> {
    let mut machines = BTreeMap::new();
    for m in &ast.machines {
        if machines.contains_key(&m.name) {
            return Err(TypeError::new(format!("duplicate machine `{}`", m.name)));
        }
        let ir = elaborate_machine(m, &machines)?;
        machines.insert(ir.name.clone(), ir);
    }

    let mut deploys = Vec::with_capacity(ast.deploys.len());
    for d in &ast.deploys {
        let machine = machines.get(&d.machine).ok_or_else(|| {
            TypeError::new(format!("deploy references unknown machine `{}`", d.machine))
        })?;
        let deploy = elaborate_deploy(d)?;
        // Validate declared buffer sizes against any `require memory <= ...` deploy limit.
        let total_buf_bytes: u64 = machine.buffers.iter().map(|b| b.size_bytes).sum();
        for lim in &deploy.limits {
            if lim.metric == "memory" && matches!(lim.op, CmpOp::Le | CmpOp::Lt) {
                let fits = match lim.op {
                    CmpOp::Le => total_buf_bytes <= lim.normalized_value,
                    CmpOp::Lt => total_buf_bytes < lim.normalized_value,
                    _ => true,
                };
                if !fits {
                    return Err(TypeError::new(format!(
                        "machine `{}` buffers require {} bytes, exceeding deploy memory limit {}",
                        machine.name, total_buf_bytes, lim.normalized_value
                    )));
                }
            }
        }
        // Reject conflicting opt-in `effect_equiv` between machine contract and deploy block.
        if let Some(deploy_eq) = deploy.effect_equiv {
            let machine_declared = machine.contracts.iter().find_map(|c| c.effect_equiv);
            if let Some(mach_eq) = machine_declared {
                if mach_eq != deploy_eq {
                    return Err(TypeError::new(format!(
                        "conflicting effect_equiv for `{}`: machine contract declares `{mach_eq}`, deploy declares `{deploy_eq}`",
                        machine.name
                    )));
                }
            }
        }
        deploys.push(deploy);
    }

    Ok(ProgramIr { machines, deploys })
}

fn lower_effect_equiv(ast: EffectEquivAst) -> Result<EffectEquivContract, TypeError> {
    match ast {
        EffectEquivAst::Exact => Ok(EffectEquivContract::Exact),
        EffectEquivAst::DurableBeforeReply { max_batch_ticks } => {
            if max_batch_ticks == 0 {
                return Err(TypeError::new(
                    "`durable_before_reply` requires `max_batch_ticks >= 1`",
                ));
            }
            Ok(EffectEquivContract::DurableBeforeReply { max_batch_ticks })
        }
        EffectEquivAst::DirtyRect { pixel_tolerance } => {
            if pixel_tolerance > 255 {
                return Err(TypeError::new(
                    "`dirty_rect` requires `pixel_tolerance <= 255`",
                ));
            }
            Ok(EffectEquivContract::DirtyRect { pixel_tolerance })
        }
    }
}

fn elaborate_deploy(ast: &DeployAst) -> Result<DeploySpec, TypeError> {
    let target = match ast.target.as_str() {
        "wasm.narrow" => DeployTarget::WasmNarrow,
        "wasm.mem" => DeployTarget::WasmMem,
        "wasm.simd" => DeployTarget::WasmSimd,
        other => DeployTarget::Custom(other.to_owned()),
    };

    let mut limits = Vec::new();
    let mut objective = None;
    let mut effect_equiv = None;
    let mut effect_equiv_span = None;
    for clause in &ast.clauses {
        match clause {
            DeployClauseAst::Require {
                metric,
                op,
                limit,
                unit,
                span,
            } => {
                let mult = match unit.as_deref() {
                    Some("KiB") => 1024u64,
                    Some("MiB") => 1024 * 1024,
                    Some("B") | Some("fuel") | Some("ms") | Some("us") | None => 1,
                    Some(u) => {
                        return Err(TypeError::at(
                            *span,
                            format!("unknown unit `{u}` in deploy limit for `{metric}`"),
                        ));
                    }
                };
                let normalized_value = limit.checked_mul(mult).ok_or_else(|| {
                    TypeError::at(*span, format!("resource limit overflow for `{metric}`"))
                })?;
                limits.push(ResourceLimit {
                    metric: metric.clone(),
                    op: *op,
                    normalized_value,
                    raw_value: *limit,
                    unit: unit.clone(),
                });
            }
            DeployClauseAst::Objective {
                direction,
                metric,
                workload,
                budget,
                span,
            } => {
                if objective.is_some() {
                    return Err(TypeError::at(
                        *span,
                        format!("multiple optimization objectives in deploy for `{}`", ast.machine),
                    ));
                }
                let budget_fuel = match budget {
                    Some((v, unit)) if unit == "fuel" => Some(*v),
                    Some((_, unit)) => {
                        return Err(TypeError::at(
                            *span,
                            format!("unsupported objective budget unit `{unit}` (expected `fuel`)"),
                        ));
                    }
                    None => None,
                };
                objective = Some(DeployObjective {
                    direction: *direction,
                    metric: metric.clone(),
                    workload: workload.clone(),
                    budget_fuel,
                });
            }
            DeployClauseAst::EffectEquiv { policy, span } => {
                if effect_equiv.is_some() {
                    return Err(TypeError::at(
                        *span,
                        format!("duplicate `effect_equiv` clause in deploy for `{}`", ast.machine),
                    ));
                }
                effect_equiv = Some(lower_effect_equiv(*policy).map_err(|e| e.with_span(*span))?);
                effect_equiv_span = Some(*span);
            }
        }
    }

    Ok(DeploySpec {
        machine: ast.machine.clone(),
        target,
        limits,
        objective,
        effect_equiv,
        effect_equiv_span,
        span: ast.span,
    })
}

struct MachineEnv<'a> {
    name: String,
    types: BTreeMap<String, IrType>,
    state_types: BTreeMap<String, IrType>,
    effect_sigs: BTreeMap<String, Vec<(String, IrType)>>,
    part_machines: BTreeMap<String, String>,
    known_machines: &'a BTreeMap<String, MachineIr>,
    view_sigs: BTreeMap<String, (Vec<(String, IrType)>, IrType)>,
    reply_variants: BTreeSet<String>,
}

impl<'a> MachineEnv<'a> {
    fn resolve_type(&self, ty: &TypeExprAst) -> Result<IrType, TypeError> {
        match ty {
            TypeExprAst::Range { start, end } => {
                if *start < 0 || *end < *start || *end > u32::MAX as i64 {
                    return Err(TypeError::new(format!(
                        "invalid finite range `{start}..{end}`"
                    )));
                }
                Ok(IrType::Range {
                    start: *start as u32,
                    end: *end as u32,
                })
            }
            TypeExprAst::Named { name, args } => match (name.as_str(), args.as_slice()) {
                ("Bool", []) => Ok(IrType::Bool),
                ("U32", []) => Ok(IrType::U32),
                ("Q16", []) => Ok(IrType::Q16),
                ("Unit", []) => Ok(IrType::Unit),
                ("Set", [elem]) => Ok(IrType::Set(Box::new(self.resolve_type(elem)?))),
                ("Map", [k, v]) => Ok(IrType::Map {
                    key: Box::new(self.resolve_type(k)?),
                    value: Box::new(self.resolve_type(v)?),
                }),
                ("History", [elem]) => Ok(IrType::History(Box::new(self.resolve_type(elem)?))),
                (n, []) => {
                    if let Some(resolved) = self.types.get(n) {
                        Ok(resolved.clone())
                    } else {
                        Err(TypeError::new(format!("unknown type `{n}`")))
                    }
                }
                (n, _) => Err(TypeError::new(format!(
                    "unexpected type arguments for `{n}`"
                ))),
            },
        }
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
            (IrType::Set(a), IrType::Set(b)) => Self::types_compatible(a, b),
            (
                IrType::Map { key: k1, value: v1 },
                IrType::Map { key: k2, value: v2 },
            ) => Self::types_compatible(k1, k2) && Self::types_compatible(v1, v2),
            _ => false,
        }
    }

    fn typecheck_expr(
        &self,
        expr: &ExprAst,
        expected: Option<&IrType>,
        params: &BTreeMap<String, IrType>,
        locals: &BTreeMap<String, IrType>,
        allow_reply_ident: bool,
    ) -> Result<IrExpr, TypeError> {
        match expr {
            ExprAst::Bool(b) => Ok(IrExpr::new(IrExprKind::BoolLit(*b), IrType::Bool)),
            ExprAst::Int(v) => {
                let ty = match expected {
                    Some(IrType::Q16) => IrType::Q16,
                    Some(IrType::Range { start, end }) => {
                        if *v < i64::from(*start) || *v > i64::from(*end) {
                            return Err(TypeError::new(format!(
                                "integer literal `{v}` out of range `{start}..{end}`"
                            )));
                        }
                        IrType::Range {
                            start: *start,
                            end: *end,
                        }
                    }
                    _ => IrType::U32,
                };
                Ok(IrExpr::new(IrExprKind::IntLit(*v), ty))
            }
            ExprAst::EmptyBraces => match expected {
                Some(IrType::Set(elem)) => Ok(IrExpr::new(
                    IrExprKind::EmptySet((**elem).clone()),
                    IrType::Set(elem.clone()),
                )),
                Some(IrType::Map { key, value }) => Ok(IrExpr::new(
                    IrExprKind::EmptyMap {
                        key_ty: (**key).clone(),
                        val_ty: (**value).clone(),
                    },
                    IrType::Map {
                        key: key.clone(),
                        value: value.clone(),
                    },
                )),
                _ => Err(TypeError::new(
                    "empty `{}` literal requires a known `Set<T>` or `Map<K, V>` type",
                )),
            },
            ExprAst::Ident(name) => {
                if let Some(ty) = locals.get(name) {
                    return Ok(IrExpr::new(IrExprKind::LocalVar(name.clone()), ty.clone()));
                }
                if let Some(ty) = params.get(name) {
                    return Ok(IrExpr::new(IrExprKind::ParamVar(name.clone()), ty.clone()));
                }
                if let Some(ty) = self.state_types.get(name) {
                    return Ok(IrExpr::new(IrExprKind::StateVar(name.clone()), ty.clone()));
                }
                if let Some((sig_params, ret_ty)) = self.view_sigs.get(name) {
                    if !sig_params.is_empty() {
                        return Err(TypeError::new(format!(
                            "parameterized view `{name}` requires {} arguments",
                            sig_params.len()
                        )));
                    }
                    return Ok(IrExpr::new(
                        IrExprKind::ViewCall {
                            name: name.clone(),
                            args: Vec::new(),
                        },
                        ret_ty.clone(),
                    ));
                }
                if allow_reply_ident && self.reply_variants.contains(name) {
                    return Ok(IrExpr::new(
                        IrExprKind::ReplyVariant(name.clone()),
                        IrType::Enum {
                            name: format!("{}Reply", self.name),
                            variants: self.reply_variants.iter().cloned().collect(),
                        },
                    ));
                }
                Err(TypeError::new(format!("unknown identifier `{name}`")))
            }
            ExprAst::SetLit(elems) => {
                let elem_hint = match expected {
                    Some(IrType::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                if elems.is_empty() {
                    let elem_ty = elem_hint.cloned().ok_or_else(|| {
                        TypeError::new("cannot infer element type of empty set literal")
                    })?;
                    return Ok(IrExpr::new(
                        IrExprKind::EmptySet(elem_ty.clone()),
                        IrType::Set(Box::new(elem_ty)),
                    ));
                }
                let mut typed = Vec::with_capacity(elems.len());
                let first = self.typecheck_expr(&elems[0], elem_hint, params, locals, false)?;
                let elem_ty = elem_hint.cloned().unwrap_or_else(|| first.ty.clone());
                if !Self::types_compatible(&first.ty, &elem_ty) {
                    return Err(TypeError::new(format!(
                        "set element type mismatch: expected `{elem_ty}`, got `{}`",
                        first.ty
                    )));
                }
                typed.push(first);
                for e in &elems[1..] {
                    let te = self.typecheck_expr(e, Some(&elem_ty), params, locals, false)?;
                    if !Self::types_compatible(&te.ty, &elem_ty) {
                        return Err(TypeError::new(format!(
                            "set element type mismatch: expected `{elem_ty}`, got `{}`",
                            te.ty
                        )));
                    }
                    typed.push(te);
                }
                Ok(IrExpr::new(
                    IrExprKind::SetLit(typed),
                    IrType::Set(Box::new(elem_ty)),
                ))
            }
            ExprAst::RecordLit(fields) => {
                let expected_record = match expected {
                    Some(IrType::Record { name, fields: exp_fields }) => {
                        Some((name.clone(), exp_fields.clone()))
                    }
                    _ => None,
                };
                let mut typed_fields = BTreeMap::new();
                let mut field_types = BTreeMap::new();
                for (fname, fexpr) in fields {
                    if typed_fields.contains_key(fname) {
                        return Err(TypeError::new(format!(
                            "duplicate field `{fname}` in record literal"
                        )));
                    }
                    let fhint = expected_record
                        .as_ref()
                        .and_then(|(_, ef)| ef.get(fname));
                    let tf = self.typecheck_expr(fexpr, fhint, params, locals, false)?;
                    if let Some(exp_ty) = fhint {
                        if !Self::types_compatible(&tf.ty, exp_ty) {
                            return Err(TypeError::new(format!(
                                "record field `{fname}` mismatch: expected `{exp_ty}`, got `{}`",
                                tf.ty
                            )));
                        }
                    }
                    field_types.insert(fname.clone(), fhint.cloned().unwrap_or_else(|| tf.ty.clone()));
                    typed_fields.insert(fname.clone(), tf);
                }
                let rec_ty = match expected_record {
                    Some((rname, exp_fields)) => {
                        if exp_fields.len() != typed_fields.len()
                            || !exp_fields.keys().all(|k| typed_fields.contains_key(k))
                        {
                            return Err(TypeError::new(format!(
                                "record literal fields do not match record `{rname}`"
                            )));
                        }
                        IrType::Record {
                            name: rname,
                            fields: exp_fields,
                        }
                    }
                    None => IrType::Record {
                        name: "Record".to_owned(),
                        fields: field_types,
                    },
                };
                Ok(IrExpr::new(IrExprKind::RecordLit(typed_fields), rec_ty))
            }
            ExprAst::SetComp {
                elem,
                binders,
                source,
                filter,
            } => {
                let src = self.typecheck_expr(source, None, params, locals, false)?;
                let mut inner_locals = locals.clone();
                let mut typed_binders = Vec::new();
                match (&src.ty, binders.as_slice()) {
                    (IrType::Set(elem_ty), [b]) => {
                        inner_locals.insert(b.clone(), (**elem_ty).clone());
                        typed_binders.push((b.clone(), (**elem_ty).clone()));
                    }
                    (IrType::Map { key, value }, [kb, vb]) => {
                        inner_locals.insert(kb.clone(), (**key).clone());
                        inner_locals.insert(vb.clone(), (**value).clone());
                        typed_binders.push((kb.clone(), (**key).clone()));
                        typed_binders.push((vb.clone(), (**value).clone()));
                    }
                    _ => {
                        return Err(TypeError::new(format!(
                            "comprehension binders {:?} do not match source type `{}`",
                            binders, src.ty
                        )));
                    }
                }
                let typed_filter = match filter {
                    Some(f) => {
                        let tf =
                            self.typecheck_expr(f, Some(&IrType::Bool), params, &inner_locals, false)?;
                        if tf.ty != IrType::Bool {
                            return Err(TypeError::new(format!(
                                "comprehension filter must be `Bool`, got `{}`",
                                tf.ty
                            )));
                        }
                        Some(Box::new(tf))
                    }
                    None => None,
                };
                let typed_elem = self.typecheck_expr(elem, None, params, &inner_locals, false)?;
                let elem_ty = typed_elem.ty.clone();
                Ok(IrExpr::new(
                    IrExprKind::SetComp {
                        elem: Box::new(typed_elem),
                        binders: typed_binders,
                        source: Box::new(src),
                        filter: typed_filter,
                    },
                    IrType::Set(Box::new(elem_ty)),
                ))
            }
            ExprAst::Field { base, field } => {
                if let ExprAst::Ident(ident_name) = base.as_ref() {
                    if field == "all" {
                        if let Some(domain_ty) = self.types.get(ident_name) {
                            if domain_ty.finite_cardinality().is_none() {
                                return Err(TypeError::new(format!(
                                    "`{ident_name}.all` requires a finite domain type"
                                )));
                            }
                            return Ok(IrExpr::new(
                                IrExprKind::DomainAll(domain_ty.clone()),
                                IrType::Set(Box::new(domain_ty.clone())),
                            ));
                        }
                    }
                    if let Some(child_machine_name) = self.part_machines.get(ident_name) {
                        if let Some(child_ir) = self.known_machines.get(child_machine_name) {
                            if let Some(v) = child_ir.views.iter().find(|v| v.name == *field) {
                                if !v.params.is_empty() {
                                    return Err(TypeError::new(format!(
                                        "part view `{ident_name}.{field}` requires {} arguments",
                                        v.params.len()
                                    )));
                                }
                                return Ok(IrExpr::new(
                                    IrExprKind::PartViewCall {
                                        part: ident_name.clone(),
                                        view: field.clone(),
                                        args: Vec::new(),
                                    },
                                    v.ret_ty.clone(),
                                ));
                            }
                            if let Some(sf) = child_ir.state_fields.iter().find(|s| s.name == *field) {
                                return Ok(IrExpr::new(
                                    IrExprKind::PartStateRef {
                                        part: ident_name.clone(),
                                        field: field.clone(),
                                    },
                                    sf.ty.clone(),
                                ));
                            }
                            return Err(TypeError::new(format!(
                                "part `{ident_name}` (`{child_machine_name}`) has no view `{field}`"
                            )));
                        }
                        let ty = expected
                            .cloned()
                            .unwrap_or_else(|| IrType::Opaque(format!("{ident_name}.{field}")));
                        return Ok(IrExpr::new(
                            IrExprKind::PartViewCall {
                                part: ident_name.clone(),
                                view: field.clone(),
                                args: Vec::new(),
                            },
                            ty,
                        ));
                    }
                }
                let tb = self.typecheck_expr(base, None, params, locals, false)?;
                let fty = match &tb.ty {
                    IrType::Record { name, fields } => fields
                        .get(field)
                        .ok_or_else(|| {
                            TypeError::new(format!("record `{name}` has no field `{field}`"))
                        })?
                        .clone(),
                    other => {
                        return Err(TypeError::new(format!(
                            "cannot access field `.{field}` on type `{other}`"
                        )));
                    }
                };
                Ok(IrExpr::new(
                    IrExprKind::FieldAccess {
                        base: Box::new(tb),
                        field: field.clone(),
                    },
                    fty,
                ))
            }
            ExprAst::Index { base, key } => {
                let tb = self.typecheck_expr(base, None, params, locals, false)?;
                match &tb.ty {
                    IrType::Map { key: kty, value } => {
                        let tk = self.typecheck_expr(key, Some(kty), params, locals, false)?;
                        if !Self::types_compatible(&tk.ty, kty) {
                            return Err(TypeError::new(format!(
                                "map key type mismatch: expected `{kty}`, got `{}`",
                                tk.ty
                            )));
                        }
                        let vty = (**value).clone();
                        Ok(IrExpr::new(
                            IrExprKind::MapGet {
                                map: Box::new(tb),
                                key: Box::new(tk),
                            },
                            vty,
                        ))
                    }
                    other => Err(TypeError::new(format!(
                        "cannot index into non-map type `{other}`"
                    ))),
                }
            }
            ExprAst::Call { callee, args } => match callee.as_ref() {
                ExprAst::Field { base, field } if matches!(base.as_ref(), ExprAst::Ident(p) if self.part_machines.contains_key(p)) => {
                    let ExprAst::Ident(part_name) = base.as_ref() else {
                        unreachable!()
                    };
                    let child_machine_name = &self.part_machines[part_name];
                    if let Some(child_ir) = self.known_machines.get(child_machine_name) {
                        let v = child_ir
                            .views
                            .iter()
                            .find(|v| v.name == *field)
                            .ok_or_else(|| {
                                TypeError::new(format!(
                                    "part `{part_name}` (`{child_machine_name}`) has no view `{field}`"
                                ))
                            })?;
                        if args.len() != v.params.len() {
                            return Err(TypeError::new(format!(
                                "part view `{part_name}.{field}` expects {} arguments, got {}",
                                v.params.len(),
                                args.len()
                            )));
                        }
                        let mut typed_args = Vec::with_capacity(args.len());
                        for (arg, (_, pty)) in args.iter().zip(v.params.iter()) {
                            let ta = self.typecheck_expr(arg, Some(pty), params, locals, false)?;
                            if !Self::types_compatible(&ta.ty, pty) {
                                return Err(TypeError::new(format!(
                                    "part view `{part_name}.{field}` argument mismatch: expected `{pty}`, got `{}`",
                                    ta.ty
                                )));
                            }
                            typed_args.push(ta);
                        }
                        return Ok(IrExpr::new(
                            IrExprKind::PartViewCall {
                                part: part_name.clone(),
                                view: field.clone(),
                                args: typed_args,
                            },
                            v.ret_ty.clone(),
                        ));
                    }
                    let mut typed_args = Vec::with_capacity(args.len());
                    for arg in args {
                        typed_args.push(self.typecheck_expr(arg, None, params, locals, false)?);
                    }
                    let ty = expected
                        .cloned()
                        .unwrap_or_else(|| IrType::Opaque(format!("{part_name}.{field}")));
                    Ok(IrExpr::new(
                        IrExprKind::PartViewCall {
                            part: part_name.clone(),
                            view: field.clone(),
                            args: typed_args,
                        },
                        ty,
                    ))
                }
                ExprAst::Field { base, field } if field == "without" => {
                    if args.len() != 1 {
                        return Err(TypeError::new("`without` takes exactly 1 argument"));
                    }
                    let tb = self.typecheck_expr(base, None, params, locals, false)?;
                    match &tb.ty {
                        IrType::Map { key: kty, value } => {
                            let tk =
                                self.typecheck_expr(&args[0], Some(kty), params, locals, false)?;
                            if !Self::types_compatible(&tk.ty, kty) {
                                return Err(TypeError::new(format!(
                                    "`without` key mismatch: expected `{kty}`, got `{}`",
                                    tk.ty
                                )));
                            }
                            let mty = IrType::Map {
                                key: kty.clone(),
                                value: value.clone(),
                            };
                            Ok(IrExpr::new(
                                IrExprKind::MapWithout {
                                    map: Box::new(tb),
                                    key: Box::new(tk),
                                },
                                mty,
                            ))
                        }
                        other => Err(TypeError::new(format!(
                            "`without` is only valid on `Map`, got `{other}`"
                        ))),
                    }
                }
                ExprAst::Ident(name) => {
                    if let Some((sig_params, ret_ty)) = self.view_sigs.get(name) {
                        if args.len() != sig_params.len() {
                            return Err(TypeError::new(format!(
                                "view `{name}` expects {} arguments, got {}",
                                sig_params.len(),
                                args.len()
                            )));
                        }
                        let mut typed_args = Vec::with_capacity(args.len());
                        for (arg, (_, pty)) in args.iter().zip(sig_params.iter()) {
                            let ta = self.typecheck_expr(arg, Some(pty), params, locals, false)?;
                            if !Self::types_compatible(&ta.ty, pty) {
                                return Err(TypeError::new(format!(
                                    "view `{name}` argument mismatch: expected `{pty}`, got `{}`",
                                    ta.ty
                                )));
                            }
                            typed_args.push(ta);
                        }
                        return Ok(IrExpr::new(
                            IrExprKind::ViewCall {
                                name: name.clone(),
                                args: typed_args,
                            },
                            ret_ty.clone(),
                        ));
                    }
                    if name == "abs" && args.len() == 1 {
                        let ta = self.typecheck_expr(&args[0], expected, params, locals, false)?;
                        if !ta.ty.is_numeric() {
                            return Err(TypeError::new(format!(
                                "`abs` requires numeric argument, got `{}`",
                                ta.ty
                            )));
                        }
                        let ty = ta.ty.clone();
                        return Ok(IrExpr::new(
                            IrExprKind::BuiltinCall {
                                name: "abs".to_owned(),
                                args: vec![ta],
                            },
                            ty,
                        ));
                    }
                    Err(TypeError::new(format!("unknown callable `{name}`")))
                }
                _ => Err(TypeError::new("unsupported call target in expression")),
            },
            ExprAst::Unary { op, expr } => match op {
                UnaryOp::Not => {
                    let te =
                        self.typecheck_expr(expr, Some(&IrType::Bool), params, locals, false)?;
                    if te.ty != IrType::Bool {
                        return Err(TypeError::new(format!(
                            "`not` requires `Bool`, got `{}`",
                            te.ty
                        )));
                    }
                    Ok(IrExpr::new(
                        IrExprKind::Unary {
                            op: IrUnaryOp::Not,
                            expr: Box::new(te),
                        },
                        IrType::Bool,
                    ))
                }
                UnaryOp::Neg => {
                    let te = self.typecheck_expr(expr, expected, params, locals, false)?;
                    if !te.ty.is_numeric() {
                        return Err(TypeError::new(format!(
                            "unary `-` requires numeric operand, got `{}`",
                            te.ty
                        )));
                    }
                    let ty = te.ty.clone();
                    Ok(IrExpr::new(
                        IrExprKind::Unary {
                            op: IrUnaryOp::Neg,
                            expr: Box::new(te),
                        },
                        ty,
                    ))
                }
            },
            ExprAst::Binary { op, lhs, rhs } => {
                self.typecheck_binary(*op, lhs, rhs, expected, params, locals)
            }
            ExprAst::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let tc = self.typecheck_expr(cond, Some(&IrType::Bool), params, locals, false)?;
                if tc.ty != IrType::Bool {
                    return Err(TypeError::new(format!(
                        "`if` condition must be `Bool`, got `{}`",
                        tc.ty
                    )));
                }
                let tt = self.typecheck_expr(
                    then_branch,
                    expected,
                    params,
                    locals,
                    allow_reply_ident,
                )?;
                let te = self.typecheck_expr(
                    else_branch,
                    Some(&tt.ty),
                    params,
                    locals,
                    allow_reply_ident,
                )?;
                if !Self::types_compatible(&tt.ty, &te.ty) {
                    return Err(TypeError::new(format!(
                        "`if` branches have incompatible types `{}` and `{}`",
                        tt.ty, te.ty
                    )));
                }
                let ty = tt.ty.clone();
                Ok(IrExpr::new(
                    IrExprKind::If {
                        cond: Box::new(tc),
                        then_branch: Box::new(tt),
                        else_branch: Box::new(te),
                    },
                    ty,
                ))
            }
        }
    }

    fn typecheck_binary(
        &self,
        op: BinaryOp,
        lhs: &ExprAst,
        rhs: &ExprAst,
        expected: Option<&IrType>,
        params: &BTreeMap<String, IrType>,
        locals: &BTreeMap<String, IrType>,
    ) -> Result<IrExpr, TypeError> {
        match op {
            BinaryOp::And | BinaryOp::Or => {
                let tl = self.typecheck_expr(lhs, Some(&IrType::Bool), params, locals, false)?;
                let tr = self.typecheck_expr(rhs, Some(&IrType::Bool), params, locals, false)?;
                if tl.ty != IrType::Bool || tr.ty != IrType::Bool {
                    return Err(TypeError::new(format!(
                        "logical operator requires `Bool` operands, got `{}` and `{}`",
                        tl.ty, tr.ty
                    )));
                }
                let ir_op = if op == BinaryOp::And {
                    IrBinaryOp::And
                } else {
                    IrBinaryOp::Or
                };
                Ok(IrExpr::new(
                    IrExprKind::Binary {
                        op: ir_op,
                        lhs: Box::new(tl),
                        rhs: Box::new(tr),
                    },
                    IrType::Bool,
                ))
            }
            BinaryOp::In | BinaryOp::NotIn => {
                let tr = self.typecheck_expr(rhs, None, params, locals, false)?;
                let (elem_ty, is_map) = match &tr.ty {
                    IrType::Set(inner) => (inner.as_ref().clone(), false),
                    IrType::Map { key, .. } => (key.as_ref().clone(), true),
                    other => {
                        return Err(TypeError::new(format!(
                            "membership `in` requires `Set<T>` or `Map<K, V>` on right-hand side, got `{other}`"
                        )));
                    }
                };
                let tl = self.typecheck_expr(lhs, Some(&elem_ty), params, locals, false)?;
                if !Self::types_compatible(&tl.ty, &elem_ty) {
                    return Err(TypeError::new(format!(
                        "membership element mismatch: expected `{elem_ty}`, got `{}`",
                        tl.ty
                    )));
                }
                let ir_op = match (op, is_map) {
                    (BinaryOp::In, false) => IrBinaryOp::SetIn,
                    (BinaryOp::NotIn, false) => IrBinaryOp::SetNotIn,
                    (BinaryOp::In, true) => IrBinaryOp::MapIn,
                    (BinaryOp::NotIn, true) => IrBinaryOp::MapNotIn,
                    _ => unreachable!(),
                };
                Ok(IrExpr::new(
                    IrExprKind::Binary {
                        op: ir_op,
                        lhs: Box::new(tl),
                        rhs: Box::new(tr),
                    },
                    IrType::Bool,
                ))
            }
            BinaryOp::Add | BinaryOp::Sub => {
                let tl = self.typecheck_expr(lhs, expected, params, locals, false)?;
                let tr = self.typecheck_expr(rhs, Some(&tl.ty), params, locals, false)?;
                match (&tl.ty, &tr.ty) {
                    (IrType::Set(a), IrType::Set(b)) if Self::types_compatible(a, b) => {
                        let ir_op = if op == BinaryOp::Add {
                            IrBinaryOp::SetUnion
                        } else {
                            IrBinaryOp::SetDiff
                        };
                        let ty = tl.ty.clone();
                        Ok(IrExpr::new(
                            IrExprKind::Binary {
                                op: ir_op,
                                lhs: Box::new(tl),
                                rhs: Box::new(tr),
                            },
                            ty,
                        ))
                    }
                    (a, b) if a.is_numeric() && Self::types_compatible(a, b) => {
                        let ir_op = if op == BinaryOp::Add {
                            IrBinaryOp::Add
                        } else {
                            IrBinaryOp::Sub
                        };
                        let ty = if *a == IrType::Q16 || *b == IrType::Q16 {
                            IrType::Q16
                        } else {
                            IrType::U32
                        };
                        Ok(IrExpr::new(
                            IrExprKind::Binary {
                                op: ir_op,
                                lhs: Box::new(tl),
                                rhs: Box::new(tr),
                            },
                            ty,
                        ))
                    }
                    (a, b) => Err(TypeError::new(format!(
                        "incompatible operands `{a}` and `{b}` for `{op:?}`"
                    ))),
                }
            }
            BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
                let tl = self.typecheck_expr(lhs, expected, params, locals, false)?;
                let tr = self.typecheck_expr(rhs, Some(&tl.ty), params, locals, false)?;
                if !tl.ty.is_numeric() || !Self::types_compatible(&tl.ty, &tr.ty) {
                    return Err(TypeError::new(format!(
                        "arithmetic operator `{op:?}` requires matching numeric types, got `{}` and `{}`",
                        tl.ty, tr.ty
                    )));
                }
                let ir_op = match op {
                    BinaryOp::Mul => IrBinaryOp::Mul,
                    BinaryOp::Div => IrBinaryOp::Div,
                    BinaryOp::Rem => IrBinaryOp::Rem,
                    _ => unreachable!(),
                };
                let ty = if tl.ty == IrType::Q16 || tr.ty == IrType::Q16 {
                    IrType::Q16
                } else {
                    IrType::U32
                };
                Ok(IrExpr::new(
                    IrExprKind::Binary {
                        op: ir_op,
                        lhs: Box::new(tl),
                        rhs: Box::new(tr),
                    },
                    ty,
                ))
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                let (tl, tr) = if matches!(lhs, ExprAst::EmptyBraces) {
                    let tr = self.typecheck_expr(rhs, None, params, locals, false)?;
                    let tl = self.typecheck_expr(lhs, Some(&tr.ty), params, locals, false)?;
                    (tl, tr)
                } else {
                    let tl = self.typecheck_expr(lhs, None, params, locals, false)?;
                    let tr = self.typecheck_expr(rhs, Some(&tl.ty), params, locals, false)?;
                    (tl, tr)
                };
                if !Self::types_compatible(&tl.ty, &tr.ty) {
                    return Err(TypeError::new(format!(
                        "equality operands have incompatible types `{}` and `{}`",
                        tl.ty, tr.ty
                    )));
                }
                let ir_op = if op == BinaryOp::Eq {
                    IrBinaryOp::Eq
                } else {
                    IrBinaryOp::Ne
                };
                Ok(IrExpr::new(
                    IrExprKind::Binary {
                        op: ir_op,
                        lhs: Box::new(tl),
                        rhs: Box::new(tr),
                    },
                    IrType::Bool,
                ))
            }
            BinaryOp::Le | BinaryOp::Lt | BinaryOp::Ge | BinaryOp::Gt => {
                let tl = self.typecheck_expr(lhs, None, params, locals, false)?;
                let tr = self.typecheck_expr(rhs, Some(&tl.ty), params, locals, false)?;
                if op == BinaryOp::Le {
                    if let (IrType::Set(a), IrType::Set(b)) = (&tl.ty, &tr.ty) {
                        if Self::types_compatible(a, b) {
                            return Ok(IrExpr::new(
                                IrExprKind::Binary {
                                    op: IrBinaryOp::SetSubsetEq,
                                    lhs: Box::new(tl),
                                    rhs: Box::new(tr),
                                },
                                IrType::Bool,
                            ));
                        }
                    }
                }
                if !tl.ty.is_numeric() || !Self::types_compatible(&tl.ty, &tr.ty) {
                    return Err(TypeError::new(format!(
                        "ordering comparison `{op:?}` requires compatible numeric (or `<=` set) types, got `{}` and `{}`",
                        tl.ty, tr.ty
                    )));
                }
                let ir_op = match op {
                    BinaryOp::Lt => IrBinaryOp::Lt,
                    BinaryOp::Le => IrBinaryOp::Le,
                    BinaryOp::Gt => IrBinaryOp::Gt,
                    BinaryOp::Ge => IrBinaryOp::Ge,
                    _ => unreachable!(),
                };
                Ok(IrExpr::new(
                    IrExprKind::Binary {
                        op: ir_op,
                        lhs: Box::new(tl),
                        rhs: Box::new(tr),
                    },
                    IrType::Bool,
                ))
            }
        }
    }
}

fn collect_reply_variants_from_expr(expr: &ExprAst, out: &mut BTreeSet<String>) {
    match expr {
        ExprAst::Ident(name) => {
            if name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                out.insert(name.clone());
            }
        }
        ExprAst::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_reply_variants_from_expr(then_branch, out);
            collect_reply_variants_from_expr(else_branch, out);
        }
        _ => {}
    }
}

fn elaborate_machine(
    ast: &MachineAst,
    known_machines: &BTreeMap<String, MachineIr>,
) -> Result<MachineIr, TypeError> {
    let mut env = MachineEnv {
        name: ast.name.clone(),
        types: BTreeMap::new(),
        state_types: BTreeMap::new(),
        effect_sigs: BTreeMap::new(),
        part_machines: BTreeMap::new(),
        known_machines,
        view_sigs: BTreeMap::new(),
        reply_variants: BTreeSet::new(),
    };

    // Pass 1: register type declarations.
    for item in &ast.items {
        if let MachineItemAst::TypeDecl { name, def, .. } = item {
            if env.types.contains_key(name) {
                return Err(TypeError::new(format!("duplicate type `{name}`")));
            }
            let resolved = match def {
                None => IrType::Opaque(name.clone()),
                Some(TypeDefAst::Range { start, end }) => {
                    if *start < 0 || *end < *start || *end > u32::MAX as i64 {
                        return Err(TypeError::new(format!(
                            "invalid range `{start}..{end}` for type `{name}`"
                        )));
                    }
                    IrType::Range {
                        start: *start as u32,
                        end: *end as u32,
                    }
                }
                Some(TypeDefAst::Enum(variants)) => IrType::Enum {
                    name: name.clone(),
                    variants: variants.clone(),
                },
                Some(TypeDefAst::Record(fields)) => {
                    let mut map = BTreeMap::new();
                    for (fname, fty) in fields {
                        let rty = env.resolve_type(fty)?;
                        if map.insert(fname.clone(), rty).is_some() {
                            return Err(TypeError::new(format!(
                                "duplicate field `{fname}` in record `{name}`"
                            )));
                        }
                    }
                    IrType::Record {
                        name: name.clone(),
                        fields: map,
                    }
                }
                Some(TypeDefAst::Alias(te)) => env.resolve_type(te)?,
            };
            env.types.insert(name.clone(), resolved);
        }
    }

    // Pass 2: collect state field signatures, effect declarations, buffer declarations,
    // part declarations, and reply variants.
    let mut effects = Vec::new();
    let mut buffers = Vec::new();
    let mut seen_buffers = BTreeSet::new();
    for item in &ast.items {
        match item {
            MachineItemAst::StateDecl { name, ty, .. } => {
                if env.state_types.contains_key(name) {
                    return Err(TypeError::new(format!("duplicate state field `{name}`")));
                }
                if seen_buffers.contains(name) {
                    return Err(TypeError::new(format!(
                        "state field `{name}` collides with buffer `{name}`"
                    )));
                }
                let rty = env.resolve_type(ty)?;
                env.state_types.insert(name.clone(), rty);
            }
            MachineItemAst::EffectDecl { name, params, .. } => {
                if env.effect_sigs.contains_key(name) {
                    return Err(TypeError::new(format!("duplicate effect `{name}`")));
                }
                let mut param_list = Vec::with_capacity(params.len());
                let mut seen_param = BTreeSet::new();
                for p in params {
                    if !seen_param.insert(p.name.clone()) {
                        return Err(TypeError::new(format!(
                            "duplicate parameter `{}` in effect `{name}`",
                            p.name
                        )));
                    }
                    let pty = env.resolve_type(&p.ty)?;
                    param_list.push((p.name.clone(), pty));
                }
                env.effect_sigs.insert(name.clone(), param_list.clone());
                effects.push(EffectDecl {
                    name: name.clone(),
                    params: param_list,
                });
            }
            MachineItemAst::BufferDecl {
                name,
                elem_ty,
                count,
                ..
            } => {
                if !seen_buffers.insert(name.clone()) {
                    return Err(TypeError::new(format!("duplicate buffer `{name}`")));
                }
                if env.state_types.contains_key(name) {
                    return Err(TypeError::new(format!(
                        "buffer `{name}` collides with state field `{name}`"
                    )));
                }
                if *count == 0 {
                    return Err(TypeError::new(format!(
                        "buffer `{name}` must have positive element count"
                    )));
                }
                let ir_elem = match elem_ty {
                    BufferElemAst::Bytes => BufferElemType::Bytes,
                    BufferElemAst::U32 => BufferElemType::U32,
                    BufferElemAst::U64 => BufferElemType::U64,
                };
                let size_bytes = count.checked_mul(ir_elem.byte_width()).ok_or_else(|| {
                    TypeError::new(format!("buffer `{name}` byte size overflow"))
                })?;
                if size_bytes > MAX_BUFFER_BYTES {
                    return Err(TypeError::new(format!(
                        "buffer `{name}` size ({size_bytes} bytes) exceeds DetVm 256 MiB limit ({MAX_BUFFER_BYTES} bytes)"
                    )));
                }
                let min_wasm_pages = size_bytes.div_ceil(WASM_PAGE_BYTES) as u32;
                buffers.push(BufferDecl {
                    name: name.clone(),
                    elem_ty: ir_elem,
                    elem_count: *count,
                    size_bytes,
                    min_wasm_pages,
                });
            }
            MachineItemAst::PartDecl { name, machine, .. } => {
                if env.part_machines.contains_key(name) {
                    return Err(TypeError::new(format!("duplicate part `{name}`")));
                }
                env.part_machines.insert(name.clone(), machine.clone());
            }
            MachineItemAst::EventDecl { stmts, .. } => {
                for st in stmts {
                    match st {
                        EventStmtAst::Require {
                            else_reply: Some(e),
                            ..
                        } => collect_reply_variants_from_expr(e, &mut env.reply_variants),
                        EventStmtAst::Require {
                            else_reply: None, ..
                        } => {
                            env.reply_variants.insert("Rejected".to_owned());
                        }
                        EventStmtAst::Reply { value, .. } => {
                            collect_reply_variants_from_expr(value, &mut env.reply_variants);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    let empty_env = BTreeMap::new();

    // Pass 3: elaborate state initializers.
    let mut state_fields = Vec::new();
    for item in &ast.items {
        if let MachineItemAst::StateDecl { name, init, .. } = item {
            let expected_ty = env.state_types[name].clone();
            let typed_init =
                env.typecheck_expr(init, Some(&expected_ty), &empty_env, &empty_env, false)?;
            if !MachineEnv::types_compatible(&typed_init.ty, &expected_ty) {
                return Err(TypeError::new(format!(
                    "state `{name}` initializer has type `{}`, expected `{expected_ty}`",
                    typed_init.ty
                )));
            }
            state_fields.push(StateField {
                name: name.clone(),
                ty: expected_ty,
                init: typed_init,
            });
        }
    }

    // Pass 4: elaborate views (in declaration order so later views can reference earlier views).
    let mut views = Vec::new();
    for item in &ast.items {
        if let MachineItemAst::ViewDecl {
            name,
            params,
            ret_ty,
            body,
            ..
        } = item
        {
            if env.view_sigs.contains_key(name) {
                return Err(TypeError::new(format!("duplicate view `{name}`")));
            }
            let mut param_list = Vec::with_capacity(params.len());
            let mut param_map = BTreeMap::new();
            for p in params {
                let pty = env.resolve_type(&p.ty)?;
                if param_map.insert(p.name.clone(), pty.clone()).is_some() {
                    return Err(TypeError::new(format!(
                        "duplicate parameter `{}` in view `{name}`",
                        p.name
                    )));
                }
                param_list.push((p.name.clone(), pty));
            }
            let expected = match ret_ty {
                Some(rt) => Some(env.resolve_type(rt)?),
                None => None,
            };
            let typed_body =
                env.typecheck_expr(body, expected.as_ref(), &param_map, &empty_env, false)?;
            if let Some(exp) = &expected {
                if !MachineEnv::types_compatible(&typed_body.ty, exp) {
                    return Err(TypeError::new(format!(
                        "view `{name}` body has type `{}`, expected `{exp}`",
                        typed_body.ty
                    )));
                }
            }
            let actual_ret = expected.unwrap_or_else(|| typed_body.ty.clone());
            env.view_sigs
                .insert(name.clone(), (param_list.clone(), actual_ret.clone()));
            views.push(ViewDecl {
                name: name.clone(),
                params: param_list,
                ret_ty: actual_ret,
                body: typed_body,
            });
        }
    }

    // Pass 5: elaborate invariants, parts, contracts, and events.
    let mut invariants = Vec::new();
    let mut parts = Vec::new();
    let mut contracts = Vec::new();
    let mut events = Vec::new();
    let mut seen_events = BTreeSet::new();
    let mut declared_effect_equiv: Option<EffectEquivContract> = None;

    let reply_ty = if env.reply_variants.is_empty() {
        IrType::Unit
    } else {
        IrType::Enum {
            name: format!("{}Reply", env.name),
            variants: env.reply_variants.iter().cloned().collect(),
        }
    };

    for item in &ast.items {
        match item {
            MachineItemAst::InvariantDecl { name, expr, span } => {
                let te = env
                    .typecheck_expr(expr, Some(&IrType::Bool), &empty_env, &empty_env, false)
                    .map_err(|e| e.with_span(*span))?;
                if te.ty != IrType::Bool {
                    return Err(TypeError::at(
                        *span,
                        format!("invariant must have type `Bool`, got `{}`", te.ty),
                    ));
                }
                let inv_name = name
                    .clone()
                    .unwrap_or_else(|| format!("inv_{}", invariants.len()));
                invariants.push(Invariant {
                    name: inv_name,
                    expr: te,
                    span: *span,
                });
            }
            MachineItemAst::PartDecl {
                name,
                machine,
                type_args,
                ..
            } => {
                let mut resolved_args = Vec::with_capacity(type_args.len());
                for ta in type_args {
                    resolved_args.push(env.resolve_type(ta)?);
                }
                parts.push(PartDecl {
                    name: name.clone(),
                    machine: machine.clone(),
                    type_args: resolved_args,
                });
            }
            MachineItemAst::ContractDecl {
                name,
                clauses,
                effect_equiv,
                effect_equiv_span,
                span,
            } => {
                let mut typed_clauses = Vec::with_capacity(clauses.len());
                for c in clauses {
                    let tc = env
                        .typecheck_expr(c, Some(&IrType::Bool), &empty_env, &empty_env, false)
                        .map_err(|e| e.with_span(*span))?;
                    if tc.ty != IrType::Bool {
                        return Err(TypeError::at(
                            *span,
                            format!("contract clause must have type `Bool`, got `{}`", tc.ty),
                        ));
                    }
                    typed_clauses.push(tc);
                }
                let ir_eq = match effect_equiv {
                    Some(eq) => {
                        let lowered = lower_effect_equiv(*eq).map_err(|e| {
                            e.with_span(effect_equiv_span.unwrap_or(*span))
                        })?;
                        if let Some(prev) = declared_effect_equiv {
                            if prev != lowered {
                                return Err(TypeError::at(
                                    effect_equiv_span.unwrap_or(*span),
                                    format!(
                                        "conflicting effect_equiv declarations in machine `{}`: `{prev}` vs `{lowered}`",
                                        env.name
                                    ),
                                ));
                            }
                        }
                        declared_effect_equiv = Some(lowered);
                        Some(lowered)
                    }
                    None => None,
                };
                let cname = name
                    .clone()
                    .unwrap_or_else(|| format!("contract_{}", contracts.len()));
                contracts.push(AccuracyContract {
                    name: cname,
                    clauses: typed_clauses,
                    effect_equiv: ir_eq,
                    effect_equiv_span: *effect_equiv_span,
                    span: *span,
                });
            }
            MachineItemAst::EventDecl {
                name,
                params,
                stmts,
                span: event_span,
            } => {
                if !seen_events.insert(name.clone()) {
                    return Err(TypeError::new(format!("duplicate event `{name}`")));
                }
                let mut param_list = Vec::with_capacity(params.len());
                let mut param_map = BTreeMap::new();
                for p in params {
                    let pty = env.resolve_type(&p.ty)?;
                    if param_map.insert(p.name.clone(), pty.clone()).is_some() {
                        return Err(TypeError::new(format!(
                            "duplicate parameter `{}` in event `{name}`",
                            p.name
                        )));
                    }
                    param_list.push((p.name.clone(), pty));
                }

                let mut locals = BTreeMap::new();
                let mut choices = Vec::new();
                let mut guards = Vec::new();
                let mut part_calls = Vec::new();
                let mut transitions = Vec::new();
                let mut emits = Vec::new();
                let mut assigned_fields = BTreeSet::new();
                let mut reply_expr: Option<IrExpr> = None;

                for stmt in stmts {
                    match stmt {
                        EventStmtAst::Choose {
                            var,
                            domain,
                            filter,
                            ..
                        } => {
                            let (var_ty, ir_domain) = match domain {
                                ChooseDomainAst::InExpr(e) => {
                                    let te =
                                        env.typecheck_expr(e, None, &param_map, &locals, false)?;
                                    match &te.ty {
                                        IrType::Set(inner) => {
                                            ((**inner).clone(), ChoiceDomain::SetExpr(te))
                                        }
                                        other => {
                                            return Err(TypeError::new(format!(
                                                "`choose {var} in` requires `Set<T>`, got `{other}`"
                                            )));
                                        }
                                    }
                                }
                                ChooseDomainAst::OfType(t) => {
                                    let rty = env.resolve_type(t)?;
                                    (rty.clone(), ChoiceDomain::FiniteType(rty))
                                }
                            };
                            locals.insert(var.clone(), var_ty.clone());
                            let typed_filter = match filter {
                                Some(f) => {
                                    let tf = env.typecheck_expr(
                                        f,
                                        Some(&IrType::Bool),
                                        &param_map,
                                        &locals,
                                        false,
                                    )?;
                                    if tf.ty != IrType::Bool {
                                        return Err(TypeError::new(format!(
                                            "`choose` filter must be `Bool`, got `{}`",
                                            tf.ty
                                        )));
                                    }
                                    Some(tf)
                                }
                                None => None,
                            };
                            choices.push(UnderspecChoice {
                                var: var.clone(),
                                ty: var_ty,
                                domain: ir_domain,
                                filter: typed_filter,
                            });
                        }
                        EventStmtAst::Require {
                            cond,
                            else_reply,
                            span: stmt_span,
                        } => {
                            let tc = env
                                .typecheck_expr(
                                    cond,
                                    Some(&IrType::Bool),
                                    &param_map,
                                    &locals,
                                    false,
                                )
                                .map_err(|e| e.with_span(*stmt_span))?;
                            if tc.ty != IrType::Bool {
                                return Err(TypeError::at(
                                    *stmt_span,
                                    format!("`require` condition must be `Bool`, got `{}`", tc.ty),
                                ));
                            }
                            let fail_reply = match else_reply {
                                Some(er) => env
                                    .typecheck_expr(
                                        er,
                                        Some(&reply_ty),
                                        &param_map,
                                        &locals,
                                        true,
                                    )
                                    .map_err(|e| e.with_span(*stmt_span))?,
                                None => IrExpr::new(
                                    IrExprKind::ReplyVariant("Rejected".to_owned()),
                                    reply_ty.clone(),
                                ),
                            };
                            guards.push(Guard {
                                cond: tc,
                                fail_reply,
                                span: *stmt_span,
                            });
                        }
                        EventStmtAst::Next {
                            target,
                            value,
                            span: stmt_span,
                        } => match target {
                            NextTargetAst::Field(field) => {
                                let field_ty = env.state_types.get(field).ok_or_else(|| {
                                    TypeError::at(
                                        *stmt_span,
                                        format!("`next {field}` references unknown state field"),
                                    )
                                })?;
                                if !assigned_fields.insert(field.clone()) {
                                    return Err(TypeError::at(
                                        *stmt_span,
                                        format!("duplicate `next {field}` update in event `{name}`"),
                                    ));
                                }
                                let tv = env
                                    .typecheck_expr(
                                        value,
                                        Some(field_ty),
                                        &param_map,
                                        &locals,
                                        false,
                                    )
                                    .map_err(|e| e.with_span(*stmt_span))?;
                                if !MachineEnv::types_compatible(&tv.ty, field_ty) {
                                    return Err(TypeError::at(
                                        *stmt_span,
                                        format!(
                                            "`next {field}` has type `{}`, expected `{field_ty}`",
                                            tv.ty
                                        ),
                                    ));
                                }
                                transitions.push(Transition {
                                    field: field.clone(),
                                    update: TransitionUpdate::Assign(tv),
                                    span: *stmt_span,
                                });
                            }
                            NextTargetAst::Index { field, key } => {
                                let field_ty = env.state_types.get(field).ok_or_else(|| {
                                    TypeError::at(
                                        *stmt_span,
                                        format!("`next {field}[...]` references unknown state field"),
                                    )
                                })?;
                                let (kty, vty) = match field_ty {
                                    IrType::Map { key, value } => (key.as_ref(), value.as_ref()),
                                    other => {
                                        return Err(TypeError::at(
                                            *stmt_span,
                                            format!("`next {field}[...]` requires `Map`, got `{other}`"),
                                        ));
                                    }
                                };
                                let tk = env
                                    .typecheck_expr(key, Some(kty), &param_map, &locals, false)
                                    .map_err(|e| e.with_span(*stmt_span))?;
                                let tv = env
                                    .typecheck_expr(value, Some(vty), &param_map, &locals, false)
                                    .map_err(|e| e.with_span(*stmt_span))?;
                                if !MachineEnv::types_compatible(&tk.ty, kty) {
                                    return Err(TypeError::at(
                                        *stmt_span,
                                        format!(
                                            "map key mismatch in `next {field}[...]`: expected `{kty}`, got `{}`",
                                            tk.ty
                                        ),
                                    ));
                                }
                                if !MachineEnv::types_compatible(&tv.ty, vty) {
                                    return Err(TypeError::at(
                                        *stmt_span,
                                        format!(
                                            "map value mismatch in `next {field}[...]`: expected `{vty}`, got `{}`",
                                            tv.ty
                                        ),
                                    ));
                                }
                                transitions.push(Transition {
                                    field: field.clone(),
                                    update: TransitionUpdate::MapPut { key: tk, value: tv },
                                    span: *stmt_span,
                                });
                            }
                            NextTargetAst::PartField { part, field } => {
                                if !env.part_machines.contains_key(part) {
                                    return Err(TypeError::at(
                                        *stmt_span,
                                        format!("`next {part}.{field}` references unknown part `{part}`"),
                                    ));
                                }
                                let field_hint = env
                                    .known_machines
                                    .get(&env.part_machines[part])
                                    .and_then(|cm| cm.state_fields.iter().find(|s| s.name == *field))
                                    .map(|s| s.ty.clone());
                                let tv = env
                                    .typecheck_expr(
                                        value,
                                        field_hint.as_ref(),
                                        &param_map,
                                        &locals,
                                        false,
                                    )
                                    .map_err(|e| e.with_span(*stmt_span))?;
                                transitions.push(Transition {
                                    field: format!("{part}.{field}"),
                                    update: TransitionUpdate::PartFieldAssign {
                                        part: part.clone(),
                                        field: field.clone(),
                                        value: tv,
                                    },
                                    span: *stmt_span,
                                });
                            }
                        },
                        EventStmtAst::PartCall {
                            part, event, args, ..
                        } => {
                            let child_machine_name = env.part_machines.get(part).ok_or_else(|| {
                                TypeError::new(format!(
                                    "event call `{part}.{event}(...)` references unknown part `{part}`"
                                ))
                            })?;
                            let mut typed_args = Vec::with_capacity(args.len());
                            if let Some(child_ir) = env.known_machines.get(child_machine_name) {
                                let cev = child_ir
                                    .events
                                    .iter()
                                    .find(|e| e.name == *event)
                                    .ok_or_else(|| {
                                        TypeError::new(format!(
                                            "part `{part}` (`{child_machine_name}`) has no event `{event}`"
                                        ))
                                    })?;
                                if args.len() != cev.params.len() {
                                    return Err(TypeError::new(format!(
                                        "part event `{part}.{event}` expects {} arguments, got {}",
                                        cev.params.len(),
                                        args.len()
                                    )));
                                }
                                for (arg, (_, pty)) in args.iter().zip(cev.params.iter()) {
                                    let ta = env.typecheck_expr(
                                        arg,
                                        Some(pty),
                                        &param_map,
                                        &locals,
                                        false,
                                    )?;
                                    if !MachineEnv::types_compatible(&ta.ty, pty) {
                                        return Err(TypeError::new(format!(
                                            "part event `{part}.{event}` argument mismatch: expected `{pty}`, got `{}`",
                                            ta.ty
                                        )));
                                    }
                                    typed_args.push(ta);
                                }
                            } else {
                                for arg in args {
                                    typed_args.push(env.typecheck_expr(
                                        arg,
                                        None,
                                        &param_map,
                                        &locals,
                                        false,
                                    )?);
                                }
                            }
                            part_calls.push(PartEventCall {
                                part: part.clone(),
                                event: event.clone(),
                                args: typed_args,
                            });
                        }
                        EventStmtAst::Emit {
                            effect,
                            args,
                            span: stmt_span,
                        } => {
                            let sig = env.effect_sigs.get(effect).ok_or_else(|| {
                                TypeError::at(
                                    *stmt_span,
                                    format!("`emit {effect}` references undeclared effect `{effect}`"),
                                )
                            })?;
                            if args.len() != sig.len() {
                                return Err(TypeError::at(
                                    *stmt_span,
                                    format!(
                                        "effect `{effect}` expects {} arguments, got {}",
                                        sig.len(),
                                        args.len()
                                    ),
                                ));
                            }
                            let mut typed_args = Vec::with_capacity(args.len());
                            for (arg, (pname, pty)) in args.iter().zip(sig.iter()) {
                                let ta = env
                                    .typecheck_expr(arg, Some(pty), &param_map, &locals, false)
                                    .map_err(|e| e.with_span(*stmt_span))?;
                                if !MachineEnv::types_compatible(&ta.ty, pty) {
                                    return Err(TypeError::at(
                                        *stmt_span,
                                        format!(
                                            "effect `{effect}` field `{pname}` mismatch: expected `{pty}`, got `{}`",
                                            ta.ty
                                        ),
                                    ));
                                }
                                typed_args.push(ta);
                            }
                            emits.push(EmitStmt {
                                effect: effect.clone(),
                                args: typed_args,
                                span: *stmt_span,
                            });
                        }
                        EventStmtAst::Reply {
                            value,
                            span: stmt_span,
                        } => {
                            if reply_expr.is_some() {
                                return Err(TypeError::at(
                                    *stmt_span,
                                    format!("duplicate `reply` statement in event `{name}`"),
                                ));
                            }
                            let tr = env
                                .typecheck_expr(value, Some(&reply_ty), &param_map, &locals, true)
                                .map_err(|e| e.with_span(*stmt_span))?;
                            reply_expr = Some(tr);
                        }
                    }
                }

                let reply = reply_expr
                    .unwrap_or_else(|| IrExpr::new(IrExprKind::IntLit(0), IrType::Unit));
                events.push(EventDecl {
                    name: name.clone(),
                    params: param_list,
                    choices,
                    guards,
                    part_calls,
                    transitions,
                    emits,
                    reply,
                    span: *event_span,
                });
            }
            MachineItemAst::TypeDecl { .. }
            | MachineItemAst::StateDecl { .. }
            | MachineItemAst::EffectDecl { .. }
            | MachineItemAst::BufferDecl { .. }
            | MachineItemAst::ViewDecl { .. } => {}
        }
    }

    let effect_equiv = declared_effect_equiv.unwrap_or(EffectEquivContract::Exact);

    let mut ir = MachineIr {
        name: ast.name.clone(),
        types: env.types,
        reply_variants: env.reply_variants.into_iter().collect(),
        state_fields,
        effects,
        buffers,
        effect_equiv,
        views,
        invariants,
        parts,
        contracts,
        events,
        proof_obligations: Vec::new(),
        span: ast.span,
    };

    let finite_states = ir.finite_state_count();
    let finite_cases = ir.finite_transition_count();

    let mut obligations = Vec::new();
    if !ir.invariants.is_empty() {
        obligations.push(ProofObligation::InitInvariant);
    }
    obligations.push(ProofObligation::StepRefinement { finite_cases });
    for v in &ir.views {
        obligations.push(ProofObligation::ViewSoundness {
            view_name: v.name.clone(),
            finite_states,
        });
    }
    for inv in &ir.invariants {
        obligations.push(ProofObligation::InvariantPreservation {
            invariant_name: inv.name.clone(),
            finite_cases,
        });
    }
    obligations.push(ProofObligation::LiveMigration { finite_states });
    for c in &ir.contracts {
        obligations.push(ProofObligation::AccuracyContract {
            contract_name: c.name.clone(),
        });
    }
    if !ir.effects.is_empty() {
        obligations.push(ProofObligation::EffectTraceRefinement {
            contract: ir.effect_equiv,
        });
    }
    for buf in &ir.buffers {
        obligations.push(ProofObligation::BufferBounds {
            buffer_name: buf.name.clone(),
            size_bytes: buf.size_bytes,
            min_wasm_pages: buf.min_wasm_pages,
        });
    }
    ir.proof_obligations = obligations;

    Ok(ir)
}
