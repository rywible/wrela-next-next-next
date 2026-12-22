//! Stage 5 deterministic elaborator (`ProgramAst` + `hol_use_forms` + `opt(PDF2)` -> `MIR2` + `SourceMap`).
//!
//! Enforces Lock 2 §1.1–§1.4 & §6.7:
//! - Resolves `use d.n [as a]` ONLY via `(formula use.<alias> ...)` over `C_MIR_USE_PIN = 0x3020_0050`
//!   (NEVER reads `archive/catalog/curated/`). Missing pin -> `E_UNPINNED_DOMAIN_MATH`.
//! - Rejects unpinned inline domain math calls with `E_UNPINNED_DOMAIN_MATH`.
//! - Rejects forbidden overrides (`E_OVERRIDE_FORBIDDEN`), duplicate overrides (`E_DUPLICATE_OVERRIDE`),
//!   `evict != reject` without `silent_eviction` (`E_EVICT_WITHOUT_OVERRIDE`), and deploy vs machine
//!   `effect_equiv` mismatch (`E_EFFECT_EQUIV_MISMATCH`).
//! - Desugars legacy `effect_equiv` into canonical `OverrideEntry { law_id: 9, ... }`.
//! - Deterministic canonical expression typing matching `C_MIR_WF`.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use super::hash_v2::hex_to_digest128;
use super::lexer_parser::{
    AstBinaryOp, AstUnaryOp, AuthAst, ChooseDomAst, EventStmtAst, ExprAst, MachineAst,
    MachineItemAst, NextTargetAst, OverrideSpecAst, ParamAst, Pos, ProgramAst, TypeDefAst,
    TypeExprAst,
};
use super::mir2::{
    law_from_name, override_allowed, validate_mir_wf, BufferEntry, BuiltinId, ChoiceDom,
    ChoiceEntry, ContractEntry, DeployEntry, EffectEntry, EmitEntry, ErrorSpan, EventAuth,
    EventEntry, EvictPolicy, GuardEntry, InvEntry, LimitEntry, MirBinaryOp, MirExpr, MirExprKind,
    MirMachine, MirRelaxation, MirScenario, MirType, MirUnaryOp, ObjectiveEntry, OverrideEntry,
    OverrideSpec, Param, PartCallEntry, PartEntry, ProjectDefaults, ScenarioStep, SourceMap,
    SourceMapEntry, StateEntry, Strength, TransitionEntry, TransitionKind, TypeEntry, UsePin,
    ViewEntry, LAW_EXACT_EFFECT_ORDER,
};

pub const C_MIR_USE_PIN: u32 = 0x3020_0050;

/// Parse a pinned use form string. Supports BOTH:
/// 1. Full `.hol` v2 s-expr `(formula use.<alias> (app ... (const 0x30200050) ...))`
///    or compact form `(formula use.<alias> <domain> <name> <0xconst_ext> <def_hash_256hex> <sanity_256hex>...)`
/// 2. Key-value pinned form emitted by tooling.
pub fn parse_hol_use_pin_form(form: &str) -> Result<UsePin, ErrorSpan> {
    let trimmed = form.trim();
    if !trimmed.starts_with("(formula use.") || !trimmed.ends_with(')') {
        return Err(ErrorSpan::new(
            "E_UNPINNED_DOMAIN_MATH",
            0,
            0,
            "use pin must be a `(formula use.<alias> ...)` form",
        ));
    }
    let inner = &trimmed[1..trimmed.len() - 1];
    let parts: Vec<&str> = inner.split_whitespace().collect();
    if parts.len() < 7 || parts[0] != "formula" || !parts[1].starts_with("use.") {
        return Err(ErrorSpan::new(
            "E_UNPINNED_DOMAIN_MATH",
            0,
            0,
            "malformed `(formula use.<alias> ...)` form",
        ));
    }
    let alias = parts[1]["use.".len()..].to_string();
    // Accept optional `0x30200050` tag right after `use.<alias>`
    let off = if parts.get(2) == Some(&"0x30200050") || parts.get(2) == Some(&"0x3020_0050") {
        3
    } else {
        2
    };
    if parts.len() < off + 5 {
        return Err(ErrorSpan::new(
            "E_UNPINNED_DOMAIN_MATH",
            0,
            0,
            "incomplete use pin fields",
        ));
    }
    let domain = parts[off].to_string();
    let name = parts[off + 1].to_string();
    let ext_s = parts[off + 2];
    let const_ext = parse_hex_u32(ext_s).ok_or_else(|| {
        ErrorSpan::new(
            "E_UNPINNED_DOMAIN_MATH",
            0,
            0,
            format!("invalid const_ext `{ext_s}` in use pin"),
        )
    })?;
    let def_hash = hex_to_digest128(parts[off + 3]).ok_or_else(|| {
        ErrorSpan::new(
            "E_UNPINNED_DOMAIN_MATH",
            0,
            0,
            "invalid 256-hex def_hash in use pin",
        )
    })?;
    let mut sanity_thms = Vec::new();
    for &sh in &parts[off + 4..] {
        let d = hex_to_digest128(sh).ok_or_else(|| {
            ErrorSpan::new(
                "E_UNPINNED_DOMAIN_MATH",
                0,
                0,
                "invalid 256-hex sanity_thm in use pin",
            )
        })?;
        sanity_thms.push(d);
    }
    sanity_thms.sort();
    sanity_thms.dedup();
    if sanity_thms.is_empty() {
        return Err(ErrorSpan::new(
            "E_UNPINNED_DOMAIN_MATH",
            0,
            0,
            "use pin requires at least 1 sanity theorem",
        ));
    }
    Ok(UsePin {
        alias,
        domain,
        name,
        const_ext,
        def_hash,
        sanity_thms,
    })
}

fn parse_hex_u32(s: &str) -> Option<u32> {
    let hex = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X"))?;
    let clean: String = hex.chars().filter(|&c| c != '_').collect();
    u32::from_str_radix(&clean, 16).ok()
}

pub fn format_hol_use_pin_form(u: &UsePin) -> String {
    let mut s = format!(
        "(formula use.{} 0x{:08x} {} {} 0x{:08x} {}",
        u.alias,
        C_MIR_USE_PIN,
        u.domain,
        u.name,
        u.const_ext,
        super::hash_v2::bytes_to_hex(&u.def_hash)
    );
    for thm in &u.sanity_thms {
        s.push(' ');
        s.push_str(&super::hash_v2::bytes_to_hex(thm));
    }
    s.push(')');
    s
}

/// Elaborate a parsed `.wrela` program into `(MirMachine, SourceMap)` for the primary machine.
pub fn elaborate_wrela(
    prog: &ProgramAst,
    hol_use_forms: &[String],
    pdf2_bytes: Option<&[u8]>,
) -> Result<(MirMachine, SourceMap), ErrorSpan> {
    let mut pin_index: BTreeMap<(String, String), UsePin> = BTreeMap::new();
    let mut pin_by_alias: BTreeMap<String, UsePin> = BTreeMap::new();
    for form in hol_use_forms {
        let pin = parse_hol_use_pin_form(form)?;
        pin_index.insert((pin.domain.clone(), pin.name.clone()), pin.clone());
        pin_by_alias.insert(pin.alias.clone(), pin);
    }

    // Resolve top-level `use d.n [as a]`
    let mut resolved_uses: BTreeMap<String, UsePin> = BTreeMap::new();
    for u in &prog.uses {
        let mut pin = pin_index
            .get(&(u.domain.clone(), u.name.clone()))
            .or_else(|| pin_by_alias.get(&u.alias))
            .cloned()
            .ok_or_else(|| {
                ErrorSpan::new(
                    "E_UNPINNED_DOMAIN_MATH",
                    u.pos.line,
                    u.pos.col,
                    format!(
                        "use `{}.{}` (as `{}`) has no pinned `(formula use.{})` in .hol",
                        u.domain, u.name, u.alias, u.alias
                    ),
                )
            })?;
        if pin.domain != u.domain || pin.name != u.name {
            return Err(ErrorSpan::new(
                "E_UNPINNED_DOMAIN_MATH",
                u.pos.line,
                u.pos.col,
                format!(
                    "use pin mismatch for `{}`: expected `{}.{}`, got `{}.{}`",
                    u.alias, u.domain, u.name, pin.domain, pin.name
                ),
            ));
        }
        pin.alias = u.alias.clone();
        resolved_uses.insert(u.alias.clone(), pin);
    }

    // Build ProjectDefaults map from inline declarations and optional PDF2 bytes
    let mut pdf_map: BTreeMap<String, ([u8; 128], ProjectDefaults)> = BTreeMap::new();
    if let Some(raw) = pdf2_bytes {
        let pd = ProjectDefaults::decode(raw)?;
        let dig = pd.digest()?;
        pdf_map.insert(pd.name.clone(), (dig, pd));
    }
    for pd_ast in &prog.project_defaults {
        let mut extras = Vec::new();
        for (dom, pred, rpos) in &pd_ast.requires {
            let pin = pin_index
                .get(&(dom.clone(), pred.clone()))
                .cloned()
                .ok_or_else(|| {
                    ErrorSpan::new(
                        "E_UNPINNED_DOMAIN_MATH",
                        rpos.line,
                        rpos.col,
                        format!("project_defaults `{}` require `{dom}.{pred}` is unpinned", pd_ast.name),
                    )
                })?;
            extras.push(pin);
        }
        extras.sort_by(|a, b| a.alias.as_bytes().cmp(b.alias.as_bytes()));
        let pd = ProjectDefaults {
            name: pd_ast.name.clone(),
            extras,
        };
        let dig = pd.digest()?;
        pdf_map.insert(pd.name.clone(), (dig, pd));
    }

    // Select primary machine (matching Stage 4 selection rule)
    let primary: &MachineAst = if let Some(d) = prog.deploys.first() {
        prog.machines
            .iter()
            .find(|m| m.name == d.machine)
            .ok_or_else(|| {
                ErrorSpan::new(
                    "E_ELAB",
                    d.pos.line,
                    d.pos.col,
                    format!("deploy references unknown machine `{}`", d.machine),
                )
            })?
    } else {
        prog.machines.first().ok_or_else(|| {
            ErrorSpan::new("E_ELAB", 1, 1, "no machine declaration found in .wrela")
        })?
    };

    let mut source_map = SourceMap::default();
    source_map.entries.push(SourceMapEntry {
        kind: "machine".into(),
        name: primary.name.clone(),
        line: primary.pos.line,
        col: primary.pos.col,
        raw_value: None,
        unit: None,
    });

    // Resolve defaults
    let defaults_name = primary
        .defaults_name
        .clone()
        .unwrap_or_else(|| "SafeDefaultsV1".to_string());
    let defaults_digest = if defaults_name == "SafeDefaultsV1" {
        [0u8; 128]
    } else if let Some((dig, _)) = pdf_map.get(&defaults_name) {
        *dig
    } else {
        return Err(ErrorSpan::new(
            "ERR_DEFAULTS_WEAKENED",
            primary.pos.line,
            primary.pos.col,
            format!("unknown project_defaults `{defaults_name}` (missing PDF2)"),
        ));
    };

    let strength = primary.strength.unwrap_or(Strength::ExactIo);

    // 1. Resolve type declarations (sorted by name)
    let mut types_map: BTreeMap<String, MirType> = BTreeMap::new();
    // First pass: register opaque/enum/range/primitive names
    for item in &primary.items {
        if let MachineItemAst::TypeDecl { name, def, pos } = item {
            source_map.entries.push(SourceMapEntry {
                kind: "type".into(),
                name: name.clone(),
                line: pos.line,
                col: pos.col,
                raw_value: None,
                unit: None,
            });
            let ty = match def {
                None => MirType::Opaque(name.clone()),
                Some(TypeDefAst::Range { lo, hi }) => {
                    if lo > hi {
                        return Err(ErrorSpan::new("E_ELAB", pos.line, pos.col, "range lo > hi"));
                    }
                    MirType::Range { lo: *lo, hi: *hi }
                }
                Some(TypeDefAst::Enum(vs)) => MirType::Enum {
                    name: name.clone(),
                    variants: vs.clone(),
                },
                Some(TypeDefAst::Alias(_)) | Some(TypeDefAst::Record(_)) => {
                    MirType::Opaque(name.clone())
                }
            };
            types_map.insert(name.clone(), ty);
        }
    }
    // Second pass: resolve aliases and record fields
    for item in &primary.items {
        if let MachineItemAst::TypeDecl { name, def, pos } = item {
            match def {
                Some(TypeDefAst::Alias(te)) => {
                    let resolved = resolve_type_expr(te, &types_map, *pos)?;
                    types_map.insert(name.clone(), resolved);
                }
                Some(TypeDefAst::Record(fs)) => {
                    let mut rec_fields: BTreeMap<String, MirType> = BTreeMap::new();
                    for (fn_, fte) in fs {
                        let resolved = resolve_type_expr(fte, &types_map, *pos)?;
                        rec_fields.insert(fn_.clone(), resolved);
                    }
                    types_map.insert(
                        name.clone(),
                        MirType::Record {
                            name: name.clone(),
                            fields: rec_fields.into_iter().collect(),
                        },
                    );
                }
                _ => {}
            }
        }
    }

    // 2. Collect parts, buffers, effects, reply variants (declaration order)
    let mut parts = Vec::new();
    let mut part_names = BTreeSet::new();
    let mut buffers = Vec::new();
    let mut effects = Vec::new();
    let mut effect_map: BTreeMap<String, Vec<Param>> = BTreeMap::new();

    for item in &primary.items {
        match item {
            MachineItemAst::PartDecl {
                name,
                machine,
                type_args,
                strength: ps,
                allowed_effects,
                pos,
            } => {
                let mut resolved_args = Vec::new();
                for ta in type_args {
                    resolved_args.push(resolve_type_expr(ta, &types_map, *pos)?);
                }
                part_names.insert(name.clone());
                parts.push(PartEntry {
                    name: name.clone(),
                    machine: machine.clone(),
                    type_args: resolved_args,
                    strength: ps.unwrap_or(Strength::ExactIo),
                    allowed_effects: allowed_effects.clone(),
                });
            }
            MachineItemAst::BufferDecl {
                name,
                elem,
                count,
                ..
            } => {
                let size_bytes = count.saturating_mul(elem.byte_width());
                let min_wasm_pages = if size_bytes == 0 {
                    1
                } else {
                    size_bytes.div_ceil(65_536) as u32
                };
                buffers.push(BufferEntry {
                    name: name.clone(),
                    elem: *elem,
                    elem_count: *count,
                    size_bytes,
                    min_wasm_pages,
                });
            }
            MachineItemAst::EffectDecl { name, params, .. } => {
                let ps = resolve_params(params, &types_map)?;
                effect_map.insert(name.clone(), ps.clone());
                effects.push(EffectEntry {
                    name: name.clone(),
                    params: ps,
                });
            }
            _ => {}
        }
    }

    // Collect reply variants in exact declaration order across all events
    let mut reply_variants: Vec<String> = Vec::new();
    let mut reply_set: BTreeSet<String> = BTreeSet::new();
    let mut push_reply_variant = |v: &str| {
        if reply_set.insert(v.to_string()) {
            reply_variants.push(v.to_string());
        }
    };
    for item in &primary.items {
        if let MachineItemAst::EventDecl { auth, stmts, .. } = item {
            if let AuthAst::Guarded { fail_reply, .. } = auth {
                push_reply_variant(fail_reply);
            }
            for st in stmts {
                match st {
                    EventStmtAst::Require {
                        else_reply: Some(e),
                        ..
                    } => {
                        if let Some(rv) = extract_reply_variant_ident(e) {
                            push_reply_variant(&rv);
                        }
                    }
                    EventStmtAst::Reply { value, .. } => {
                        if let Some(rv) = extract_reply_variant_ident(value) {
                            push_reply_variant(&rv);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let reply_ty = if reply_variants.is_empty() {
        MirType::Unit
    } else {
        MirType::Enum {
            name: format!("{}Reply", primary.name),
            variants: reply_variants.clone(),
        }
    };

    // 3. State declarations (declaration order)
    let mut state_map: BTreeMap<String, MirType> = BTreeMap::new();
    let mut states = Vec::new();
    for item in &primary.items {
        if let MachineItemAst::StateDecl { name, ty, pos, .. } = item {
            let rty = resolve_type_expr(ty, &types_map, *pos)?;
            state_map.insert(name.clone(), rty);
        }
    }

    // Collect view signatures (first pass) so mutually referenced views type cleanly
    let mut view_sigs: BTreeMap<String, (Vec<Param>, Option<MirType>)> = BTreeMap::new();
    for item in &primary.items {
        if let MachineItemAst::ViewDecl {
            name,
            params,
            ret_ty,
            pos,
            ..
        } = item
        {
            let ps = resolve_params(params, &types_map)?;
            let rt = match ret_ty {
                Some(t) => Some(resolve_type_expr(t, &types_map, *pos)?),
                None => None,
            };
            view_sigs.insert(name.clone(), (ps, rt));
        }
    }

    // Companion machine view/state tables (for multi-machine files like Observatory + Universe + History)
    let mut part_view_types: BTreeMap<(String, String), MirType> = BTreeMap::new();
    let mut part_state_types: BTreeMap<(String, String), MirType> = BTreeMap::new();
    for part in &parts {
        if let Some(pm) = prog.machines.iter().find(|m| m.name == part.machine) {
            let mut ptypes = BTreeMap::new();
            for pi in &pm.items {
                if let MachineItemAst::TypeDecl { name, def, pos } = pi {
                    let ty = match def {
                        Some(TypeDefAst::Range { lo, hi }) => MirType::Range { lo: *lo, hi: *hi },
                        Some(TypeDefAst::Alias(te)) => {
                            resolve_type_expr(te, &ptypes, *pos).unwrap_or(MirType::U32)
                        }
                        _ => MirType::Opaque(name.clone()),
                    };
                    ptypes.insert(name.clone(), ty);
                }
            }
            for pi in &pm.items {
                match pi {
                    MachineItemAst::ViewDecl {
                        name,
                        ret_ty: Some(rt),
                        pos,
                        ..
                    } => {
                        if let Ok(rty) = resolve_type_expr(rt, &ptypes, *pos) {
                            part_view_types.insert((part.name.clone(), name.clone()), rty);
                        }
                    }
                    MachineItemAst::StateDecl { name, ty, pos, .. } => {
                        if let Ok(rty) = resolve_type_expr(ty, &ptypes, *pos) {
                            part_state_types.insert((part.name.clone(), name.clone()), rty);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let mut ctx = ElabCtx {
        types: &types_map,
        states: &state_map,
        parts: &part_names,
        part_view_types: &part_view_types,
        part_state_types: &part_state_types,
        views: BTreeMap::new(),
        uses: &resolved_uses,
        reply_variants: &reply_set,
        reply_ty: &reply_ty,
    };
    for (vn, (ps, rt)) in &view_sigs {
        ctx.views.insert(
            vn.clone(),
            (ps.clone(), rt.clone().unwrap_or(MirType::U32)),
        );
    }

    // Elaborate state initializers
    for item in &primary.items {
        if let MachineItemAst::StateDecl {
            name,
            ty,
            is_secret,
            is_durable,
            cap,
            evict,
            init,
            pos,
        } = item
        {
            let rty = resolve_type_expr(ty, &types_map, *pos)?;
            let init_expr = ctx.elab_expr(init, &BTreeMap::new(), &BTreeMap::new(), Some(&rty), *pos)?;
            states.push(StateEntry {
                name: name.clone(),
                ty: rty,
                is_secret: *is_secret,
                is_durable: *is_durable,
                cap: *cap,
                evict: *evict,
                init: init_expr,
            });
        }
    }

    // 4. Views (declaration order)
    let mut views = Vec::new();
    for item in &primary.items {
        if let MachineItemAst::ViewDecl {
            name,
            params,
            ret_ty,
            body,
            pos,
        } = item
        {
            let ps = resolve_params(params, &types_map)?;
            let mut pmap = BTreeMap::new();
            for p in &ps {
                pmap.insert(p.name.clone(), p.ty.clone());
            }
            let expected = match ret_ty {
                Some(t) => Some(resolve_type_expr(t, &types_map, *pos)?),
                None => None,
            };
            let body_expr = ctx.elab_expr(body, &pmap, &BTreeMap::new(), expected.as_ref(), *pos)?;
            let final_ret = expected.unwrap_or_else(|| body_expr.ty.clone());
            ctx.views.insert(name.clone(), (ps.clone(), final_ret.clone()));
            views.push(ViewEntry {
                name: name.clone(),
                params: ps,
                ret: final_ret,
                body: body_expr,
            });
        }
    }

    // 5. Invariants (declaration order)
    let mut invariants = Vec::new();
    let mut unnamed_inv_idx = 0usize;
    for item in &primary.items {
        if let MachineItemAst::InvariantDecl { name, expr, pos } = item {
            let iname = match name {
                Some(n) => n.clone(),
                None => {
                    let n = format!("inv_{unnamed_inv_idx}");
                    unnamed_inv_idx += 1;
                    source_map.entries.push(SourceMapEntry {
                        kind: "unnamed_invariant".into(),
                        name: n.clone(),
                        line: pos.line,
                        col: pos.col,
                        raw_value: None,
                        unit: None,
                    });
                    n
                }
            };
            let ex = ctx.elab_expr(expr, &BTreeMap::new(), &BTreeMap::new(), Some(&MirType::Bool), *pos)?;
            invariants.push(InvEntry {
                name: iname,
                expr: ex,
            });
        }
    }

    // 6. Contracts & Overrides (sorted by law_id, legacy effect_equiv desugared)
    let mut contracts = Vec::new();
    let mut unnamed_c_idx = 0usize;
    let mut overrides_map: BTreeMap<u8, OverrideEntry> = BTreeMap::new();
    let mut machine_effect_equiv: Option<OverrideSpec> = None;

    for item in &primary.items {
        match item {
            MachineItemAst::ContractDecl {
                name,
                clauses,
                effect_equiv,
                pos,
            } => {
                let cname = match name {
                    Some(n) => n.clone(),
                    None => {
                        let n = format!("contract_{unnamed_c_idx}");
                        unnamed_c_idx += 1;
                        n
                    }
                };
                if let Some(eq_ast) = effect_equiv {
                    let spec = ctx.elab_override_spec(eq_ast, *pos)?;
                    machine_effect_equiv = Some(spec.clone());
                    overrides_map.insert(
                        LAW_EXACT_EFFECT_ORDER,
                        OverrideEntry {
                            law_id: LAW_EXACT_EFFECT_ORDER,
                            spec,
                            reason: "legacy effect_equiv".to_string(),
                        },
                    );
                }
                let mut eclauses = Vec::new();
                for cl in clauses {
                    eclauses.push(ctx.elab_expr(
                        cl,
                        &BTreeMap::new(),
                        &BTreeMap::new(),
                        Some(&MirType::Bool),
                        *pos,
                    )?);
                }
                contracts.push(ContractEntry {
                    name: cname,
                    clauses: eclauses,
                });
            }
            MachineItemAst::OverrideDecl {
                law_name,
                spec,
                reason,
                pos,
            } => {
                let law_id = law_from_name(law_name).ok_or_else(|| {
                    ErrorSpan::new(
                        "E_OVERRIDE_FORBIDDEN",
                        pos.line,
                        pos.col,
                        format!("unknown SafeDefaultsV1 law `{law_name}`"),
                    )
                })?;
                let espec = ctx.elab_override_spec(spec, *pos)?;
                if !override_allowed(law_id, espec.tag()) {
                    return Err(ErrorSpan::new(
                        "E_OVERRIDE_FORBIDDEN",
                        pos.line,
                        pos.col,
                        format!(
                            "override `{}` is forbidden for law `{law_name}`",
                            espec.tag()
                        ),
                    ));
                }
                if overrides_map.contains_key(&law_id) {
                    return Err(ErrorSpan::new(
                        "E_DUPLICATE_OVERRIDE",
                        pos.line,
                        pos.col,
                        format!("duplicate override for law `{law_name}`"),
                    ));
                }
                if law_id == LAW_EXACT_EFFECT_ORDER {
                    machine_effect_equiv = Some(espec.clone());
                }
                overrides_map.insert(
                    law_id,
                    OverrideEntry {
                        law_id,
                        spec: espec,
                        reason: reason.clone(),
                    },
                );
            }
            _ => {}
        }
    }

    // Check deploy blocks for primary machine & effect_equiv parity
    let mut deploys = Vec::new();
    for d in &prog.deploys {
        if d.machine != primary.name {
            continue;
        }
        if let Some(deq) = &d.effect_equiv {
            let dspec = ctx.elab_override_spec(deq, d.pos)?;
            if let Some(meq) = &machine_effect_equiv {
                if meq != &dspec {
                    return Err(ErrorSpan::new(
                        "E_EFFECT_EQUIV_MISMATCH",
                        d.pos.line,
                        d.pos.col,
                        "deploy-level effect_equiv disagrees with machine override",
                    ));
                }
            } else {
                overrides_map.insert(
                    LAW_EXACT_EFFECT_ORDER,
                    OverrideEntry {
                        law_id: LAW_EXACT_EFFECT_ORDER,
                        spec: dspec,
                        reason: "legacy effect_equiv".to_string(),
                    },
                );
            }
        }
        let mut limits = Vec::new();
        for lim in &d.limits {
            source_map.entries.push(SourceMapEntry {
                kind: "deploy_limit".into(),
                name: lim.metric.clone(),
                line: lim.pos.line,
                col: lim.pos.col,
                raw_value: Some(lim.raw_value),
                unit: lim.unit.clone(),
            });
            limits.push(LimitEntry {
                metric: lim.metric.clone(),
                op: lim.op,
                normalized_value: lim.normalized_value,
            });
        }
        let objective = d.objective.as_ref().map(|o| ObjectiveEntry {
            dir: o.dir,
            metric: o.metric.clone(),
            workload: o.workload.clone(),
            budget_fuel: o.budget_fuel,
        });
        deploys.push(DeployEntry {
            target: d.target.clone(),
            limits,
            objective,
        });
    }

    let overrides: Vec<OverrideEntry> = overrides_map.into_values().collect();
    let has_silent_eviction = overrides
        .iter()
        .any(|o| matches!(o.spec, OverrideSpec::SilentEviction));

    for s in &states {
        if s.evict != EvictPolicy::Reject && !has_silent_eviction {
            return Err(ErrorSpan::new(
                "E_EVICT_WITHOUT_OVERRIDE",
                primary.pos.line,
                primary.pos.col,
                format!(
                    "state `{}` declares `evict {}` without `override BoundedState with silent_eviction`",
                    s.name,
                    s.evict.as_str()
                ),
            ));
        }
    }

    // 7. Events (declaration order)
    let mut events = Vec::new();
    let mut event_param_types: BTreeMap<String, Vec<MirType>> = BTreeMap::new();
    for item in &primary.items {
        if let MachineItemAst::EventDecl {
            name,
            auth,
            fuel_bound,
            alloc_bound,
            params,
            stmts,
            pos,
        } = item
        {
            let ps = resolve_params(params, &types_map)?;
            let mut pmap = BTreeMap::new();
            for p in &ps {
                pmap.insert(p.name.clone(), p.ty.clone());
            }
            event_param_types.insert(name.clone(), ps.iter().map(|p| p.ty.clone()).collect());

            let eauth = match auth {
                AuthAst::Internal => EventAuth::Internal,
                AuthAst::Public | AuthAst::ImplicitStage4 => EventAuth::Public,
                AuthAst::Guarded { pred, fail_reply } => EventAuth::Guarded {
                    pred: ctx.elab_expr(pred, &pmap, &BTreeMap::new(), Some(&MirType::Bool), *pos)?,
                    fail_reply: fail_reply.clone(),
                },
            };

            let mut locals = BTreeMap::new();
            let mut choices = Vec::new();
            let mut guards = Vec::new();
            let mut part_calls = Vec::new();
            let mut transitions = Vec::new();
            let mut emits = Vec::new();
            let mut reply = None;

            for st in stmts {
                match st {
                    EventStmtAst::Choose {
                        var,
                        domain,
                        filter,
                        pos: spos,
                    } => {
                        let (dom, elem_ty) = match domain {
                            ChooseDomAst::SetExpr(se) => {
                                let ese = ctx.elab_expr(se, &pmap, &locals, None, *spos)?;
                                let et = match &ese.ty {
                                    MirType::Set(inner) => (**inner).clone(),
                                    _ => MirType::U32,
                                };
                                (ChoiceDom::SetExpr(ese), et)
                            }
                            ChooseDomAst::FiniteType(te) => {
                                let rt = resolve_type_expr(te, &types_map, *spos)?;
                                (ChoiceDom::FiniteType(rt.clone()), rt)
                            }
                        };
                        locals.insert(var.clone(), elem_ty.clone());
                        let ef = match filter {
                            Some(f) => Some(ctx.elab_expr(
                                f,
                                &pmap,
                                &locals,
                                Some(&MirType::Bool),
                                *spos,
                            )?),
                            None => None,
                        };
                        choices.push(ChoiceEntry {
                            var: var.clone(),
                            ty: elem_ty,
                            dom,
                            filter: ef,
                        });
                    }
                    EventStmtAst::Require {
                        cond,
                        else_reply,
                        pos: spos,
                    } => {
                        let c = ctx.elab_expr(
                            cond,
                            &pmap,
                            &locals,
                            Some(&MirType::Bool),
                            *spos,
                        )?;
                        let fr = match else_reply {
                            Some(r) => {
                                ctx.elab_expr(r, &pmap, &locals, Some(&reply_ty), *spos)?
                            }
                            None => MirExpr::new(MirExprKind::BoolLit(false), MirType::Bool),
                        };
                        guards.push(GuardEntry {
                            cond: c,
                            fail_reply: fr,
                        });
                    }
                    EventStmtAst::PartCall {
                        part,
                        event,
                        args,
                        pos: spos,
                    } => {
                        let mut eargs = Vec::new();
                        for a in args {
                            eargs.push(ctx.elab_expr(a, &pmap, &locals, None, *spos)?);
                        }
                        part_calls.push(PartCallEntry {
                            part: part.clone(),
                            event: event.clone(),
                            args: eargs,
                        });
                    }
                    EventStmtAst::Next {
                        target,
                        value,
                        pos: spos,
                    } => match target {
                        NextTargetAst::Field(f) => {
                            let expected = state_map.get(f).cloned();
                            let v = ctx.elab_expr(
                                value,
                                &pmap,
                                &locals,
                                expected.as_ref(),
                                *spos,
                            )?;
                            transitions.push(TransitionEntry {
                                field: f.clone(),
                                kind: TransitionKind::Assign(v),
                            });
                        }
                        NextTargetAst::Index { field, key } => {
                            let (k_ty, v_ty) = match state_map.get(field) {
                                Some(MirType::Map(k, v)) => (Some((**k).clone()), Some((**v).clone())),
                                _ => (None, None),
                            };
                            let ek =
                                ctx.elab_expr(key, &pmap, &locals, k_ty.as_ref(), *spos)?;
                            let ev =
                                ctx.elab_expr(value, &pmap, &locals, v_ty.as_ref(), *spos)?;
                            transitions.push(TransitionEntry {
                                field: field.clone(),
                                kind: TransitionKind::MapPut { key: ek, val: ev },
                            });
                        }
                        NextTargetAst::PartField { part, field } => {
                            let expected =
                                part_state_types.get(&(part.clone(), field.clone())).cloned();
                            let ev = ctx.elab_expr(
                                value,
                                &pmap,
                                &locals,
                                expected.as_ref(),
                                *spos,
                            )?;
                            transitions.push(TransitionEntry {
                                field: format!("{part}.{field}"),
                                kind: TransitionKind::PartFieldAssign {
                                    part: part.clone(),
                                    pfield: field.clone(),
                                    val: ev,
                                },
                            });
                        }
                    },
                    EventStmtAst::Emit {
                        effect,
                        args,
                        pos: spos,
                    } => {
                        let eparams = effect_map.get(effect).ok_or_else(|| {
                            ErrorSpan::new(
                                "E_UNKNOWN_EFFECT",
                                spos.line,
                                spos.col,
                                format!("unknown effect `{effect}`"),
                            )
                        })?;
                        let mut eargs = Vec::new();
                        for (idx, a) in args.iter().enumerate() {
                            let expected = eparams.get(idx).map(|p| &p.ty);
                            eargs.push(ctx.elab_expr(a, &pmap, &locals, expected, *spos)?);
                        }
                        emits.push(EmitEntry {
                            effect: effect.clone(),
                            args: eargs,
                        });
                    }
                    EventStmtAst::Reply { value, pos: spos } => {
                        reply = Some(ctx.elab_expr(
                            value,
                            &pmap,
                            &locals,
                            Some(&reply_ty),
                            *spos,
                        )?);
                    }
                }
            }

            let reply = reply.unwrap_or_else(|| MirExpr::new(MirExprKind::BoolLit(true), MirType::Unit));
            events.push(EventEntry {
                name: name.clone(),
                auth: eauth,
                fuel_bound: *fuel_bound,
                alloc_bound: *alloc_bound,
                params: ps,
                choices,
                guards,
                part_calls,
                transitions,
                emits,
                reply,
            });
        }
    }

    // 8. Scenarios (`witness`/`forbid`, §6.7) & Relaxations (§6.7)
    let mut scenarios = Vec::new();
    let mut relaxations = Vec::new();
    for item in &primary.items {
        match item {
            MachineItemAst::ScenarioDecl {
                kind,
                name,
                steps,
                assertion,
                pos,
            } => {
                let mut esteps = Vec::new();
                for (ev, args) in steps {
                    let ptys = event_param_types.get(ev);
                    let mut eargs = Vec::new();
                    for (idx, a) in args.iter().enumerate() {
                        let exp = ptys.and_then(|v| v.get(idx));
                        eargs.push(ctx.elab_expr(a, &BTreeMap::new(), &BTreeMap::new(), exp, *pos)?);
                    }
                    esteps.push(ScenarioStep {
                        event: ev.clone(),
                        args: eargs,
                    });
                }
                let eassert = ctx.elab_expr(
                    assertion,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    Some(&MirType::Bool),
                    *pos,
                )?;
                scenarios.push(MirScenario {
                    kind: *kind,
                    name: name.clone(),
                    steps: esteps,
                    assertion: eassert,
                });
            }
            MachineItemAst::RelaxationDecl {
                kind,
                name,
                condition,
                reason,
                pos,
            } => {
                let econd = ctx.elab_expr(
                    condition,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    Some(&MirType::Bool),
                    *pos,
                )?;
                relaxations.push(MirRelaxation {
                    kind: *kind,
                    name: name.clone(),
                    condition: econd,
                    reason: reason.clone(),
                });
            }
            _ => {}
        }
    }

    let uses: Vec<UsePin> = resolved_uses.into_values().collect();
    let types: Vec<TypeEntry> = types_map
        .into_iter()
        .map(|(name, ty)| TypeEntry { name, ty })
        .collect();

    let machine = MirMachine {
        name: primary.name.clone(),
        strength,
        defaults_name,
        defaults_digest,
        uses,
        types,
        reply_variants,
        parts,
        states,
        buffers,
        effects,
        views,
        invariants,
        contracts,
        overrides,
        events,
        deploys,
        scenarios,
        relaxations,
    };
    validate_mir_wf(&machine)?;
    Ok((machine, source_map))
}

fn extract_reply_variant_ident(e: &ExprAst) -> Option<String> {
    match e {
        ExprAst::Ident(s) | ExprAst::ReplyHash(s) => Some(s.clone()),
        _ => None,
    }
}

fn resolve_params(
    params: &[ParamAst],
    types: &BTreeMap<String, MirType>,
) -> Result<Vec<Param>, ErrorSpan> {
    let mut out = Vec::with_capacity(params.len());
    for p in params {
        let ty = resolve_type_expr(&p.ty, types, p.pos)?;
        out.push(Param {
            name: p.name.clone(),
            ty,
            is_secret: p.is_secret,
        });
    }
    Ok(out)
}

pub fn resolve_type_expr(
    te: &TypeExprAst,
    types: &BTreeMap<String, MirType>,
    pos: Pos,
) -> Result<MirType, ErrorSpan> {
    match te {
        TypeExprAst::Range { lo, hi } => {
            if lo > hi {
                return Err(ErrorSpan::new("E_ELAB", pos.line, pos.col, "range lo > hi"));
            }
            Ok(MirType::Range { lo: *lo, hi: *hi })
        }
        TypeExprAst::Named { name, args } => match name.as_str() {
            "Bool" if args.is_empty() => Ok(MirType::Bool),
            "U32" if args.is_empty() => Ok(MirType::U32),
            "U64" if args.is_empty() => Ok(MirType::U64),
            "Q16" if args.is_empty() => Ok(MirType::Q16),
            "Bytes" if args.is_empty() => Ok(MirType::Bytes),
            "Unit" if args.is_empty() => Ok(MirType::Unit),
            "Set" if args.len() == 1 => {
                Ok(MirType::Set(Box::new(resolve_type_expr(&args[0], types, pos)?)))
            }
            "Map" if args.len() == 2 => Ok(MirType::Map(
                Box::new(resolve_type_expr(&args[0], types, pos)?),
                Box::new(resolve_type_expr(&args[1], types, pos)?),
            )),
            "Queue" if args.len() == 1 => Ok(MirType::Queue(Box::new(resolve_type_expr(
                &args[0], types, pos,
            )?))),
            "Log" if args.len() == 1 => {
                Ok(MirType::Log(Box::new(resolve_type_expr(&args[0], types, pos)?)))
            }
            "List" if args.len() == 1 => {
                Ok(MirType::List(Box::new(resolve_type_expr(&args[0], types, pos)?)))
            }
            "Option" if args.len() == 1 => Ok(MirType::Option(Box::new(resolve_type_expr(
                &args[0], types, pos,
            )?))),
            "History" if args.len() == 1 => Ok(MirType::History(Box::new(resolve_type_expr(
                &args[0], types, pos,
            )?))),
            other => {
                if let Some(t) = types.get(other) {
                    Ok(t.clone())
                } else {
                    Ok(MirType::Opaque(other.to_string()))
                }
            }
        },
    }
}

struct ElabCtx<'a> {
    types: &'a BTreeMap<String, MirType>,
    states: &'a BTreeMap<String, MirType>,
    parts: &'a BTreeSet<String>,
    part_view_types: &'a BTreeMap<(String, String), MirType>,
    part_state_types: &'a BTreeMap<(String, String), MirType>,
    views: BTreeMap<String, (Vec<Param>, MirType)>,
    uses: &'a BTreeMap<String, UsePin>,
    reply_variants: &'a BTreeSet<String>,
    reply_ty: &'a MirType,
}

impl<'a> ElabCtx<'a> {
    fn elab_override_spec(&self, spec: &OverrideSpecAst, pos: Pos) -> Result<OverrideSpec, ErrorSpan> {
        match spec {
            OverrideSpecAst::WrappingMod(bits) => {
                if !matches!(bits, 8 | 16 | 32 | 64) {
                    return Err(ErrorSpan::new(
                        "E_OVERRIDE_FORBIDDEN",
                        pos.line,
                        pos.col,
                        "wrapping_mod bits must be in {8, 16, 32, 64}",
                    ));
                }
                Ok(OverrideSpec::WrappingMod { bits: *bits })
            }
            OverrideSpecAst::AbsErr(a, b, bound) => {
                let ea = self.elab_expr(a, &BTreeMap::new(), &BTreeMap::new(), None, pos)?;
                let eb = self.elab_expr(b, &BTreeMap::new(), &BTreeMap::new(), Some(&ea.ty), pos)?;
                Ok(OverrideSpec::AbsErr {
                    impl_expr: ea,
                    exact_expr: eb,
                    bound: *bound,
                })
            }
            OverrideSpecAst::RelErr(a, b, num, den) => {
                if *den == 0 {
                    return Err(ErrorSpan::new(
                        "E_OVERRIDE_FORBIDDEN",
                        pos.line,
                        pos.col,
                        "rel_err denominator must be > 0",
                    ));
                }
                let ea = self.elab_expr(a, &BTreeMap::new(), &BTreeMap::new(), None, pos)?;
                let eb = self.elab_expr(b, &BTreeMap::new(), &BTreeMap::new(), Some(&ea.ty), pos)?;
                Ok(OverrideSpec::RelErr {
                    impl_expr: ea,
                    exact_expr: eb,
                    num: *num,
                    den: *den,
                })
            }
            OverrideSpecAst::DurableBeforeReply(ticks) => Ok(OverrideSpec::DurableBeforeReply {
                max_batch_ticks: *ticks,
            }),
            OverrideSpecAst::DirtyRect(tol) => Ok(OverrideSpec::DirtyRect {
                pixel_tolerance: *tol,
            }),
            OverrideSpecAst::EphemeralCache => Ok(OverrideSpec::EphemeralCache),
            OverrideSpecAst::BrowserLocalOnly => Ok(OverrideSpec::BrowserLocalOnly),
            OverrideSpecAst::SilentEviction => Ok(OverrideSpec::SilentEviction),
            OverrideSpecAst::RedactedExport { domain, name } => {
                let alias = self
                    .uses
                    .values()
                    .find(|u| &u.domain == domain && &u.name == name)
                    .map(|u| u.alias.clone())
                    .ok_or_else(|| {
                        ErrorSpan::new(
                            "E_UNPINNED_DOMAIN_MATH",
                            pos.line,
                            pos.col,
                            format!("redacted_export via `{domain}.{name}` is not a pinned use"),
                        )
                    })?;
                Ok(OverrideSpec::RedactedExport { via_alias: alias })
            }
            OverrideSpecAst::TotalDiv(dz) => Ok(OverrideSpec::TotalDiv { div_zero: *dz }),
        }
    }

    fn elab_expr(
        &self,
        e: &ExprAst,
        params: &BTreeMap<String, MirType>,
        locals: &BTreeMap<String, MirType>,
        expected: Option<&MirType>,
        pos: Pos,
    ) -> Result<MirExpr, ErrorSpan> {
        match e {
            ExprAst::Bool(b) => Ok(MirExpr::new(MirExprKind::BoolLit(*b), MirType::Bool)),
            ExprAst::Int(v) => {
                let ty = match expected {
                    Some(t) if t.is_numeric() => t.clone(),
                    _ => MirType::U32,
                };
                Ok(MirExpr::new(MirExprKind::IntLit(*v), ty))
            }
            ExprAst::Bytes(b) => Ok(MirExpr::new(MirExprKind::BytesLit(b.clone()), MirType::Bytes)),
            ExprAst::ReplyHash(rv) => Ok(MirExpr::new(
                MirExprKind::ReplyVariant(rv.clone()),
                self.reply_ty.clone(),
            )),
            ExprAst::EmptyBraces => match expected {
                Some(t @ MirType::Set(_)) => Ok(MirExpr::new(MirExprKind::EmptySet, t.clone())),
                Some(t @ MirType::Map(_, _)) => Ok(MirExpr::new(MirExprKind::EmptyMap, t.clone())),
                Some(t) if t.is_seq() => Ok(MirExpr::new(MirExprKind::EmptySeq, t.clone())),
                _ => Ok(MirExpr::new(
                    MirExprKind::EmptySet,
                    MirType::Set(Box::new(MirType::U32)),
                )),
            },
            ExprAst::TypedEmptySet(te) => {
                let inner = resolve_type_expr(te, self.types, pos)?;
                Ok(MirExpr::new(MirExprKind::EmptySet, MirType::Set(Box::new(inner))))
            }
            ExprAst::TypedEmptyMap(ke, ve) => {
                let k = resolve_type_expr(ke, self.types, pos)?;
                let v = resolve_type_expr(ve, self.types, pos)?;
                Ok(MirExpr::new(
                    MirExprKind::EmptyMap,
                    MirType::Map(Box::new(k), Box::new(v)),
                ))
            }
            ExprAst::TypedDomainAll(te) => {
                let t = resolve_type_expr(te, self.types, pos)?;
                Ok(MirExpr::new(MirExprKind::DomainAll, MirType::Set(Box::new(t))))
            }
            ExprAst::TypedEmptySeq(te) => {
                let t = resolve_type_expr(te, self.types, pos)?;
                if !t.is_seq() {
                    return Err(ErrorSpan::new(
                        "E_TYPE",
                        pos.line,
                        pos.col,
                        "empty_seq<T> requires Queue|Log|List|History",
                    ));
                }
                Ok(MirExpr::new(MirExprKind::EmptySeq, t))
            }
            ExprAst::Ident(id) => {
                if let Some(t) = locals.get(id) {
                    return Ok(MirExpr::new(MirExprKind::LocalVar(id.clone()), t.clone()));
                }
                if let Some(t) = params.get(id) {
                    return Ok(MirExpr::new(MirExprKind::ParamVar(id.clone()), t.clone()));
                }
                if let Some(t) = self.states.get(id) {
                    return Ok(MirExpr::new(MirExprKind::StateVar(id.clone()), t.clone()));
                }
                if let Some((vp, rt)) = self.views.get(id) {
                    if vp.is_empty() {
                        return Ok(MirExpr::new(MirExprKind::ViewCall(id.clone(), Vec::new()), rt.clone()));
                    }
                }
                if self.reply_variants.contains(id) {
                    return Ok(MirExpr::new(
                        MirExprKind::ReplyVariant(id.clone()),
                        self.reply_ty.clone(),
                    ));
                }
                if let Some(t @ MirType::Enum { variants, .. }) = expected {
                    if variants.contains(id) {
                        return Ok(MirExpr::new(
                            MirExprKind::ReplyVariant(id.clone()),
                            t.clone(),
                        ));
                    }
                }
                for t in self.types.values() {
                    if let MirType::Enum { variants, .. } = t {
                        if variants.contains(id) {
                            return Ok(MirExpr::new(
                                MirExprKind::ReplyVariant(id.clone()),
                                t.clone(),
                            ));
                        }
                    }
                }
                Err(ErrorSpan::new(
                    "E_UNKNOWN_IDENT",
                    pos.line,
                    pos.col,
                    format!("unknown identifier `{id}`"),
                ))
            }
            ExprAst::SetLit(xs) => {
                let elem_exp = match expected {
                    Some(MirType::Set(inner)) => Some((**inner).clone()),
                    _ => None,
                };
                let mut exs = Vec::with_capacity(xs.len());
                for x in xs {
                    exs.push(self.elab_expr(x, params, locals, elem_exp.as_ref(), pos)?);
                }
                let ety = elem_exp
                    .or_else(|| exs.first().map(|x| x.ty.clone()))
                    .unwrap_or(MirType::U32);
                Ok(MirExpr::new(MirExprKind::SetLit(exs), MirType::Set(Box::new(ety))))
            }
            ExprAst::RecordLit(fs) => {
                let rec_ty = match expected {
                    Some(t @ MirType::Record { .. }) => Some(t.clone()),
                    _ => {
                        let keys: BTreeSet<&str> = fs.iter().map(|(k, _)| k.as_str()).collect();
                        self.types.values().find(|t| {
                            if let MirType::Record { fields, .. } = t {
                                let tkeys: BTreeSet<&str> =
                                    fields.iter().map(|(k, _)| k.as_str()).collect();
                                tkeys == keys
                            } else {
                                false
                            }
                        }).cloned()
                    }
                };
                let field_exp: BTreeMap<String, MirType> = match &rec_ty {
                    Some(MirType::Record { fields, .. }) => fields.iter().cloned().collect(),
                    _ => BTreeMap::new(),
                };
                let mut sorted: BTreeMap<String, MirExpr> = BTreeMap::new();
                for (k, v) in fs {
                    let ev = self.elab_expr(v, params, locals, field_exp.get(k), pos)?;
                    sorted.insert(k.clone(), ev);
                }
                let ty = rec_ty.unwrap_or_else(|| MirType::Record {
                    name: "AnonRecord".into(),
                    fields: sorted.iter().map(|(k, v)| (k.clone(), v.ty.clone())).collect(),
                });
                Ok(MirExpr::new(MirExprKind::RecordLit(sorted.into_iter().collect()), ty))
            }
            ExprAst::SetComp {
                elem,
                binders,
                src,
                filter,
            } => {
                let esrc = self.elab_expr(src, params, locals, None, pos)?;
                let mut inner_locals = locals.clone();
                let mut typed_binders = Vec::new();
                match (&esrc.ty, binders.len()) {
                    (MirType::Map(k, v), 2) => {
                        let kt = match &binders[0].1 {
                            Some(t) => resolve_type_expr(t, self.types, pos)?,
                            None => (**k).clone(),
                        };
                        let vt = match &binders[1].1 {
                            Some(t) => resolve_type_expr(t, self.types, pos)?,
                            None => (**v).clone(),
                        };
                        inner_locals.insert(binders[0].0.clone(), kt.clone());
                        inner_locals.insert(binders[1].0.clone(), vt.clone());
                        typed_binders.push((binders[0].0.clone(), kt));
                        typed_binders.push((binders[1].0.clone(), vt));
                    }
                    (MirType::Set(t), 1) => {
                        let et = match &binders[0].1 {
                            Some(te) => resolve_type_expr(te, self.types, pos)?,
                            None => (**t).clone(),
                        };
                        inner_locals.insert(binders[0].0.clone(), et.clone());
                        typed_binders.push((binders[0].0.clone(), et));
                    }
                    _ => {
                        for (bn, bt) in binders {
                            let rt = match bt {
                                Some(te) => resolve_type_expr(te, self.types, pos)?,
                                None => MirType::U32,
                            };
                            inner_locals.insert(bn.clone(), rt.clone());
                            typed_binders.push((bn.clone(), rt));
                        }
                    }
                }
                let eelem = self.elab_expr(elem, params, &inner_locals, None, pos)?;
                let efilt = match filter {
                    Some(f) => Some(Box::new(self.elab_expr(
                        f,
                        params,
                        &inner_locals,
                        Some(&MirType::Bool),
                        pos,
                    )?)),
                    None => None,
                };
                let ret_ty = MirType::Set(Box::new(eelem.ty.clone()));
                Ok(MirExpr::new(
                    MirExprKind::SetComp {
                        elem: Box::new(eelem),
                        binders: typed_binders,
                        src: Box::new(esrc),
                        filter: efilt,
                    },
                    ret_ty,
                ))
            }
            ExprAst::Field { base, field } => {
                // `Type.all` -> DomainAll
                if let ExprAst::Ident(tname) = base.as_ref() {
                    if field == "all" {
                        if let Some(ty) = self.types.get(tname) {
                            return Ok(MirExpr::new(
                                MirExprKind::DomainAll,
                                MirType::Set(Box::new(ty.clone())),
                            ));
                        }
                    }
                    // `part.view` (0-arg part view) or `part.state_field`
                    if self.parts.contains(tname) {
                        if let Some(vt) = self.part_view_types.get(&(tname.clone(), field.clone())) {
                            return Ok(MirExpr::new(
                                MirExprKind::PartViewCall(tname.clone(), field.clone(), Vec::new()),
                                vt.clone(),
                            ));
                        }
                        if let Some(st) = self.part_state_types.get(&(tname.clone(), field.clone())) {
                            return Ok(MirExpr::new(
                                MirExprKind::PartStateRef(tname.clone(), field.clone()),
                                st.clone(),
                            ));
                        }
                        // Standalone part view reference (e.g. `observatory.wrela` alone)
                        let rty = expected.cloned().unwrap_or(MirType::U32);
                        return Ok(MirExpr::new(
                            MirExprKind::PartViewCall(tname.clone(), field.clone(), Vec::new()),
                            rty,
                        ));
                    }
                }
                let eb = self.elab_expr(base, params, locals, None, pos)?;
                let fty = match &eb.ty {
                    MirType::Record { fields, .. } => fields
                        .iter()
                        .find(|(k, _)| k == field)
                        .map(|(_, t)| t.clone())
                        .ok_or_else(|| {
                            ErrorSpan::new(
                                "E_UNKNOWN_FIELD",
                                pos.line,
                                pos.col,
                                format!("unknown record field `{field}`"),
                            )
                        })?,
                    _ => expected.cloned().unwrap_or(MirType::U32),
                };
                Ok(MirExpr::new(
                    MirExprKind::FieldAccess(Box::new(eb), field.clone()),
                    fty,
                ))
            }
            ExprAst::Index { base, key } => {
                let eb = self.elab_expr(base, params, locals, None, pos)?;
                let (k_ty, v_ty) = match &eb.ty {
                    MirType::Map(k, v) => (Some((**k).clone()), (**v).clone()),
                    _ => (None, expected.cloned().unwrap_or(MirType::U32)),
                };
                let ek = self.elab_expr(key, params, locals, k_ty.as_ref(), pos)?;
                Ok(MirExpr::new(
                    MirExprKind::MapGet(Box::new(eb), Box::new(ek)),
                    v_ty,
                ))
            }
            ExprAst::Call { callee, args } => match callee.as_ref() {
                ExprAst::Field { base, field } => {
                    if field == "without" && args.len() == 1 {
                        let em = self.elab_expr(base, params, locals, None, pos)?;
                        let k_ty = match &em.ty {
                            MirType::Map(k, _) => Some((**k).clone()),
                            _ => None,
                        };
                        let ek = self.elab_expr(&args[0], params, locals, k_ty.as_ref(), pos)?;
                        let ty = em.ty.clone();
                        return Ok(MirExpr::new(
                            MirExprKind::MapWithout(Box::new(em), Box::new(ek)),
                            ty,
                        ));
                    }
                    if let ExprAst::Ident(pname) = base.as_ref() {
                        if self.parts.contains(pname) {
                            let mut eargs = Vec::new();
                            for a in args {
                                eargs.push(self.elab_expr(a, params, locals, None, pos)?);
                            }
                            let rty = self
                                .part_view_types
                                .get(&(pname.clone(), field.clone()))
                                .cloned()
                                .or_else(|| expected.cloned())
                                .unwrap_or(MirType::U32);
                            return Ok(MirExpr::new(
                                MirExprKind::PartViewCall(pname.clone(), field.clone(), eargs),
                                rty,
                            ));
                        }
                    }
                    Err(ErrorSpan::new(
                        "E_UNPINNED_DOMAIN_MATH",
                        pos.line,
                        pos.col,
                        format!("unsupported method call `.{field}`"),
                    ))
                }
                ExprAst::Ident(fname) => {
                    if fname == "map_without" && args.len() == 2 {
                        let em = self.elab_expr(&args[0], params, locals, None, pos)?;
                        let k_ty = match &em.ty {
                            MirType::Map(k, _) => Some((**k).clone()),
                            _ => None,
                        };
                        let ek = self.elab_expr(&args[1], params, locals, k_ty.as_ref(), pos)?;
                        let ty = em.ty.clone();
                        return Ok(MirExpr::new(
                            MirExprKind::MapWithout(Box::new(em), Box::new(ek)),
                            ty,
                        ));
                    }
                    if let Some(bid) = BuiltinId::from_str_name(fname) {
                        let mut eargs = Vec::new();
                        for a in args {
                            eargs.push(self.elab_expr(a, params, locals, None, pos)?);
                        }
                        let rty = match bid {
                            BuiltinId::Abs | BuiltinId::Min | BuiltinId::Max => eargs
                                .first()
                                .map(|x| x.ty.clone())
                                .unwrap_or(MirType::U32),
                            BuiltinId::Len => MirType::U32,
                            BuiltinId::Keys => match eargs.first().map(|x| &x.ty) {
                                Some(MirType::Map(k, _)) => MirType::Set(k.clone()),
                                _ => MirType::Set(Box::new(MirType::U32)),
                            },
                            BuiltinId::Contains => MirType::Bool,
                        };
                        return Ok(MirExpr::new(MirExprKind::BuiltinCall(bid, eargs), rty));
                    }
                    if let Some((vparams, rty)) = self.views.get(fname) {
                        let mut eargs = Vec::new();
                        for (idx, a) in args.iter().enumerate() {
                            let exp = vparams.get(idx).map(|p| &p.ty);
                            eargs.push(self.elab_expr(a, params, locals, exp, pos)?);
                        }
                        return Ok(MirExpr::new(
                            MirExprKind::ViewCall(fname.clone(), eargs),
                            rty.clone(),
                        ));
                    }
                    if self.uses.contains_key(fname) {
                        let mut eargs = Vec::new();
                        for a in args {
                            eargs.push(self.elab_expr(a, params, locals, None, pos)?);
                        }
                        let rty = expected
                            .cloned()
                            .or_else(|| eargs.first().map(|a| a.ty.clone()))
                            .unwrap_or(MirType::U32);
                        return Ok(MirExpr::new(
                            MirExprKind::PinnedMathCall(fname.clone(), eargs),
                            rty,
                        ));
                    }
                    Err(ErrorSpan::new(
                        "E_UNPINNED_DOMAIN_MATH",
                        pos.line,
                        pos.col,
                        format!(
                            "call to unpinned function `{fname}`: inline domain math is forbidden; add `use <domain>.<name>` with a pinned `.hol` form"
                        ),
                    ))
                }
                _ => Err(ErrorSpan::new(
                    "E_UNPINNED_DOMAIN_MATH",
                    pos.line,
                    pos.col,
                    "indirect function calls are forbidden",
                )),
            },
            ExprAst::Unary { op, expr } => {
                let mop = match op {
                    AstUnaryOp::Not => MirUnaryOp::Not,
                    AstUnaryOp::Neg => MirUnaryOp::Neg,
                };
                let exp = match mop {
                    MirUnaryOp::Not => Some(&MirType::Bool),
                    MirUnaryOp::Neg => expected,
                };
                let ex = self.elab_expr(expr, params, locals, exp, pos)?;
                let rty = if mop == MirUnaryOp::Not {
                    MirType::Bool
                } else {
                    ex.ty.clone()
                };
                Ok(MirExpr::new(MirExprKind::Unary(mop, Box::new(ex)), rty))
            }
            ExprAst::Binary { op, lhs, rhs } => {
                let (el, er, mop, rty) = self.elab_binary(*op, lhs, rhs, params, locals, expected, pos)?;
                Ok(MirExpr::new(
                    MirExprKind::Binary(mop, Box::new(el), Box::new(er)),
                    rty,
                ))
            }
            ExprAst::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let ec = self.elab_expr(cond, params, locals, Some(&MirType::Bool), pos)?;
                let et = self.elab_expr(then_branch, params, locals, expected, pos)?;
                let ef = self.elab_expr(else_branch, params, locals, Some(&et.ty), pos)?;
                let ty = et.ty.clone();
                Ok(MirExpr::new(
                    MirExprKind::If(Box::new(ec), Box::new(et), Box::new(ef)),
                    ty,
                ))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_binary(
        &self,
        op: AstBinaryOp,
        lhs: &ExprAst,
        rhs: &ExprAst,
        params: &BTreeMap<String, MirType>,
        locals: &BTreeMap<String, MirType>,
        expected: Option<&MirType>,
        pos: Pos,
    ) -> Result<(MirExpr, MirExpr, MirBinaryOp, MirType), ErrorSpan> {
        match op {
            AstBinaryOp::Or | AstBinaryOp::And => {
                let el = self.elab_expr(lhs, params, locals, Some(&MirType::Bool), pos)?;
                let er = self.elab_expr(rhs, params, locals, Some(&MirType::Bool), pos)?;
                let mop = if op == AstBinaryOp::Or {
                    MirBinaryOp::Or
                } else {
                    MirBinaryOp::And
                };
                Ok((el, er, mop, MirType::Bool))
            }
            AstBinaryOp::In | AstBinaryOp::NotIn | AstBinaryOp::InKeys | AstBinaryOp::NotInKeys => {
                let er0 = self.elab_expr(rhs, params, locals, None, pos)?;
                let (elem_ty, is_map) = match &er0.ty {
                    MirType::Map(k, _) => (Some((**k).clone()), true),
                    MirType::Set(t) => (Some((**t).clone()), false),
                    _ => (None, matches!(op, AstBinaryOp::InKeys | AstBinaryOp::NotInKeys)),
                };
                let el = self.elab_expr(lhs, params, locals, elem_ty.as_ref(), pos)?;
                let er = if !is_map
                    && matches!(rhs, ExprAst::SetLit(_))
                    && er0.ty != MirType::Set(Box::new(el.ty.clone()))
                {
                    let expected_set = MirType::Set(Box::new(el.ty.clone()));
                    self.elab_expr(rhs, params, locals, Some(&expected_set), pos)?
                } else {
                    er0
                };
                let mop = match (op, is_map) {
                    (AstBinaryOp::In, false) => MirBinaryOp::SetIn,
                    (AstBinaryOp::NotIn, false) => MirBinaryOp::SetNotIn,
                    (AstBinaryOp::In | AstBinaryOp::InKeys, true) => MirBinaryOp::MapIn,
                    (AstBinaryOp::NotIn | AstBinaryOp::NotInKeys, true) => MirBinaryOp::MapNotIn,
                    (AstBinaryOp::InKeys, false) => MirBinaryOp::MapIn,
                    (AstBinaryOp::NotInKeys, false) => MirBinaryOp::MapNotIn,
                    _ => unreachable!(),
                };
                Ok((el, er, mop, MirType::Bool))
            }
            AstBinaryOp::SubsetEq => {
                let el = self.elab_expr(lhs, params, locals, None, pos)?;
                let er = self.elab_expr(rhs, params, locals, Some(&el.ty), pos)?;
                Ok((el, er, MirBinaryOp::SetSubsetEq, MirType::Bool))
            }
            AstBinaryOp::Union | AstBinaryOp::Diff => {
                let el = self.elab_expr(lhs, params, locals, expected, pos)?;
                let er = self.elab_expr(rhs, params, locals, Some(&el.ty), pos)?;
                let mop = if op == AstBinaryOp::Union {
                    MirBinaryOp::SetUnion
                } else {
                    MirBinaryOp::SetDiff
                };
                let ty = el.ty.clone();
                Ok((el, er, mop, ty))
            }
            AstBinaryOp::Add | AstBinaryOp::Sub => {
                let el = self.elab_expr(lhs, params, locals, expected, pos)?;
                let er = self.elab_expr(rhs, params, locals, Some(&el.ty), pos)?;
                let is_set = matches!(el.ty, MirType::Set(_)) || matches!(er.ty, MirType::Set(_));
                let mop = match (op, is_set) {
                    (AstBinaryOp::Add, true) => MirBinaryOp::SetUnion,
                    (AstBinaryOp::Sub, true) => MirBinaryOp::SetDiff,
                    (AstBinaryOp::Add, false) => MirBinaryOp::Add,
                    (AstBinaryOp::Sub, false) => MirBinaryOp::Sub,
                    _ => unreachable!(),
                };
                let ty = if matches!(el.ty, MirType::U32) && er.ty.is_numeric() && matches!(lhs, ExprAst::Int(_)) {
                    er.ty.clone()
                } else {
                    el.ty.clone()
                };
                Ok((el, er, mop, ty))
            }
            AstBinaryOp::Mul | AstBinaryOp::Div | AstBinaryOp::Rem => {
                let el = self.elab_expr(lhs, params, locals, expected, pos)?;
                let er = self.elab_expr(rhs, params, locals, Some(&el.ty), pos)?;
                let mop = match op {
                    AstBinaryOp::Mul => MirBinaryOp::Mul,
                    AstBinaryOp::Div => MirBinaryOp::Div,
                    AstBinaryOp::Rem => MirBinaryOp::Rem,
                    _ => unreachable!(),
                };
                let ty = el.ty.clone();
                Ok((el, er, mop, ty))
            }
            AstBinaryOp::Eq | AstBinaryOp::Ne | AstBinaryOp::Lt | AstBinaryOp::Le | AstBinaryOp::Gt | AstBinaryOp::Ge => {
                let el = self.elab_expr(lhs, params, locals, None, pos)?;
                let er = self.elab_expr(rhs, params, locals, Some(&el.ty), pos)?;
                let is_set = matches!(el.ty, MirType::Set(_)) || matches!(er.ty, MirType::Set(_));
                let mop = match op {
                    AstBinaryOp::Eq => MirBinaryOp::Eq,
                    AstBinaryOp::Ne => MirBinaryOp::Ne,
                    AstBinaryOp::Lt => MirBinaryOp::Lt,
                    AstBinaryOp::Le if is_set => MirBinaryOp::SetSubsetEq,
                    AstBinaryOp::Le => MirBinaryOp::Le,
                    AstBinaryOp::Gt => MirBinaryOp::Gt,
                    AstBinaryOp::Ge => MirBinaryOp::Ge,
                    _ => unreachable!(),
                };
                Ok((el, er, mop, MirType::Bool))
            }
        }
    }
}
