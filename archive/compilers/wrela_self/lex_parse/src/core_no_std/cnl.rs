//! Strict Bijective Controlled Natural Language (CNL) renderer & parser (`T01..T37`).
//!
//! Matches Lock 2 §2, §6.7, and `specs/contracts/cnl_grammar.hol` (`0x3022_xxxx`):
//! - Lexical disjointness: backticks wrap all identifiers, types, and infix expressions;
//!   override/relaxation reasons use `"..."` with only `\"` and `\\` escapes.
//! - LL(1) prefix-disjoint templates `T01..T37`, with `## Explicit Relaxations` surfaced
//!   prominently at the very top right after T01.
//! - 8-level infix precedence (`0..=7`), with `in_keys`/`not_in_keys` distinct from `in`/`not_in`.
//! - Strict full-mode bijection:
//!   `parse_cnl(render_cnl(ir, Full)) == Ok(ir)` AND `render_cnl(parse_cnl(s)?, Full) == s`,
//!   rejecting any tampered derived line (`T25`/`T27`), T29 row, non-zero hidden count, or
//!   non-canonical formatting.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::fmt::Write as _;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use super::hash_v2::{bytes_to_hex, hex_to_bytes, hex_to_digest128};
use super::mir2::{
    is_valid_ident, is_valid_reason, law_bucket, law_from_name, law_name, validate_mir_wf,
    BufferElem, BufferEntry, BuiltinId, ChoiceDom, ChoiceEntry, CmpOp, ContractEntry, DeployEntry,
    EffectEntry, EmitEntry, ErrorSpan, EventAuth, EventEntry, EvictPolicy, GuardEntry, InvEntry,
    LimitEntry, MirBinaryOp, MirExpr, MirExprKind, MirMachine, MirRelaxation, MirScenario,
    MirType, MirUnaryOp, ObjectiveEntry, OptDirection, OverrideEntry, OverrideSpec, Param,
    PartCallEntry, PartEntry, RelaxationKind, ScenarioKind, ScenarioStep, StateEntry, Strength,
    TransitionEntry, TransitionKind, TypeEntry, UsePin, ViewEntry,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CnlMode {
    Full = 0,
    Concise = 1,
}

impl CnlMode {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Full),
            1 => Some(Self::Concise),
            _ => None,
        }
    }
}

// ============================================================================
// Renderer (`C_CNL_RENDER`, `0x3022_0030`)
// ============================================================================

pub fn render_cnl(
    m: &MirMachine,
    mode: CnlMode,
    hidden_line_indices: &[u32],
    example_rows: &[String],
) -> Result<String, ErrorSpan> {
    validate_mir_wf(m)?;
    let hidden_set: BTreeSet<u32> = if mode == CnlMode::Concise {
        hidden_line_indices.iter().copied().collect()
    } else {
        BTreeSet::new()
    };

    let mut out = String::with_capacity(2048);

    // T01: Header
    let dig_str = if m.defaults_digest == [0u8; 128] {
        "0".to_string()
    } else {
        bytes_to_hex(&m.defaults_digest)
    };
    let _ = writeln!(
        out,
        "# Machine `{}` (defaults: `{}` @ `{}`, strength: `{}`).",
        m.name,
        m.defaults_name,
        dig_str,
        m.strength.as_str()
    );

    // Top-of-prose Explicit Relaxations (`0x3022_0078`, ALWAYS emitted right after T01)
    out.push_str("## Explicit Relaxations\n");
    if m.overrides.is_empty() && m.relaxations.is_empty() {
        // T27
        out.push_str("- No overrides; all 14 SafeDefaultsV1 laws hold.\n");
    } else {
        // T26
        for ov in &m.overrides {
            let _ = writeln!(
                out,
                "- Overrides `{}` with `{}` because \"{}\".",
                law_name(ov.law_id).unwrap_or("UnknownLaw"),
                render_override_spec_cnl(&ov.spec),
                escape_reason(&ov.reason)
            );
        }
        // T31..T35
        for rx in &m.relaxations {
            let _ = writeln!(
                out,
                "- Relax {} `{}` when `{}` because \"{}\".",
                rx.kind.as_str(),
                rx.name,
                render_expr_cnl(&rx.condition),
                escape_reason(&rx.reason)
            );
        }
    }

    // ## Domain Math (T03)
    if !m.uses.is_empty() {
        out.push_str("## Domain Math\n");
        for u in &m.uses {
            let mut laws = String::new();
            for (i, s) in u.sanity_thms.iter().enumerate() {
                if i > 0 {
                    laws.push(',');
                }
                laws.push_str(&bytes_to_hex(s));
            }
            let _ = writeln!(
                out,
                "- Uses verified definition `{}.{}` as `{}` (const `0x{:08x}`, pinned `{}`, laws `{}`).",
                u.domain,
                u.name,
                u.alias,
                u.const_ext,
                bytes_to_hex(&u.def_hash),
                laws
            );
        }
    }

    // ## Types (T05 / T06 / T07)
    if !m.types.is_empty() {
        out.push_str("## Types\n");
        for t in &m.types {
            match &t.ty {
                MirType::Enum { name, variants } if name == &t.name => {
                    let vs = variants
                        .iter()
                        .map(|v| format!("`{v}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let _ = writeln!(out, "- Enum type `{}` has variants: {vs}.", t.name);
                }
                MirType::Record { name, fields } if name == &t.name => {
                    let fs = fields
                        .iter()
                        .map(|(k, ft)| format!("`{k}`: `{}`", render_type_cnl(ft)))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let _ = writeln!(out, "- Record type `{}` has fields: {fs}.", t.name);
                }
                other => {
                    if let MirType::Enum { name, .. } | MirType::Record { name, .. } = other {
                        if !m.types.iter().any(|def| def.name == *name && def.ty == *other) {
                            return Err(ErrorSpan::new("E_CNL_TYPE", 0, 0, "alias lacks a matching type declaration"));
                        }
                    }
                    let _ = writeln!(
                        out,
                        "- Alias type `{}` is `{}`.",
                        t.name,
                        render_type_cnl(other)
                    );
                }
            }
        }
    }

    // ## Parts (T04)
    if !m.parts.is_empty() {
        out.push_str("## Parts\n");
        for p in &m.parts {
            let mspec = if p.type_args.is_empty() {
                p.machine.clone()
            } else {
                let tas = p
                    .type_args
                    .iter()
                    .map(render_type_cnl)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{}<{tas}>", p.machine)
            };
            let allows = format!("[{}]", p.allowed_effects.join(", "));
            let _ = writeln!(
                out,
                "- Composes isolated part `{}` of `{mspec}` (strength: `{}`, allows: `{allows}`).",
                p.name,
                p.strength.as_str()
            );
        }
    }

    // ## State (T08 / T09)
    if !m.states.is_empty() {
        out.push_str("## State\n");
        for s in &m.states {
            let prefix = if s.is_secret {
                "- Secret state "
            } else {
                "- State "
            };
            let dur = if s.is_durable { "yes" } else { "no" };
            let cap = match s.cap {
                Some(c) => format!("{c}"),
                None => "none".to_string(),
            };
            let _ = writeln!(
                out,
                "{prefix}`{}` of type `{}` starts at `{}` (durable: `{dur}`, cap: `{cap}`, evict: `{}`).",
                s.name,
                render_type_cnl(&s.ty),
                render_expr_cnl(&s.init),
                s.evict.as_str()
            );
        }
    }

    // ## Buffers (T10)
    if !m.buffers.is_empty() {
        out.push_str("## Buffers\n");
        for b in &m.buffers {
            let _ = writeln!(
                out,
                "- Buffer `{}` holds `{}` elements of `{}` (`{}` bytes, min `{}` pages).",
                b.name,
                b.elem_count,
                b.elem.as_str(),
                b.size_bytes,
                b.min_wasm_pages
            );
        }
    }

    // ## Effects (T11)
    if !m.effects.is_empty() {
        out.push_str("## Effects\n");
        for ef in &m.effects {
            let _ = writeln!(
                out,
                "- Effect `{}`({}) is permitted.",
                ef.name,
                render_params_cnl(&ef.params)
            );
        }
    }

    // ## Views (T12)
    if !m.views.is_empty() {
        out.push_str("## Views\n");
        for v in &m.views {
            let _ = writeln!(
                out,
                "- View `{}`({}) returning `{}` equals `{}`.",
                v.name,
                render_params_cnl(&v.params),
                render_type_cnl(&v.ret),
                render_expr_cnl(&v.body)
            );
        }
    }

    // ## Rules (T13/T14/T15 + T16..T22)
    if !m.events.is_empty() {
        out.push_str("## Rules\n");
        for ev in &m.events {
            let bounds = if ev.fuel_bound == 0 && ev.alloc_bound == 0 {
                String::new()
            } else {
                format!(
                    " within `{}` fuel and `{}` bytes",
                    ev.fuel_bound, ev.alloc_bound
                )
            };
            let params = render_params_cnl(&ev.params);
            match &ev.auth {
                EventAuth::Internal => {
                    let _ = writeln!(out, "### Internal event `{}`({params}){bounds}", ev.name);
                }
                EventAuth::Public => {
                    let _ = writeln!(out, "### Public event `{}`({params}){bounds}", ev.name);
                }
                EventAuth::Guarded { pred, fail_reply } => {
                    let _ = writeln!(
                        out,
                        "### Guarded event `{}`({params}) when `{}` else `{}`{bounds}",
                        ev.name,
                        render_expr_cnl(pred),
                        fail_reply
                    );
                }
            }
            // Fixed IR statement order: choices -> guards -> part_calls -> transitions -> emits -> reply
            for ch in &ev.choices {
                let dom_s = match &ch.dom {
                    ChoiceDom::SetExpr(e) => render_expr_cnl(e),
                    ChoiceDom::FiniteType(t) => render_type_cnl(t),
                };
                let filt_s = match &ch.filter {
                    Some(f) => format!(" where `{}`", render_expr_cnl(f)),
                    None => String::new(),
                };
                let _ = writeln!(
                    out,
                    "  - Choose `{}` of type `{}` from `{dom_s}`{filt_s}.",
                    ch.var,
                    render_type_cnl(&ch.ty)
                );
            }
            for g in &ev.guards {
                let _ = writeln!(
                    out,
                    "  - Require `{}`; otherwise change nothing and reply `{}`.",
                    render_expr_cnl(&g.cond),
                    render_expr_cnl(&g.fail_reply)
                );
            }
            for pc in &ev.part_calls {
                let _ = writeln!(
                    out,
                    "  - Invoke part `{}`.`{}`({}).",
                    pc.part,
                    pc.event,
                    render_args_cnl(&pc.args)
                );
            }
            for tr in &ev.transitions {
                match &tr.kind {
                    TransitionKind::Assign(e) => {
                        let _ = writeln!(
                            out,
                            "  - Set field `{}` to `{}`.",
                            tr.field,
                            render_expr_cnl(e)
                        );
                    }
                    TransitionKind::MapPut { key, val } => {
                        let _ = writeln!(
                            out,
                            "  - Set entry `{}` of `{}` to `{}`.",
                            render_expr_cnl(key),
                            tr.field,
                            render_expr_cnl(val)
                        );
                    }
                    TransitionKind::PartFieldAssign { part, pfield, val } => {
                        let _ = writeln!(
                            out,
                            "  - Set field `{part}.{pfield}` to `{}`.",
                            render_expr_cnl(val)
                        );
                    }
                }
            }
            for em in &ev.emits {
                let _ = writeln!(
                    out,
                    "  - Emit effect `{}`({}).",
                    em.effect,
                    render_args_cnl(&em.args)
                );
            }
            let _ = writeln!(out, "  - Reply `{}`.", render_expr_cnl(&ev.reply));
        }
    }

    // Track hideable clause index across Invariants (T23) + Defaults (T25) in concise mode
    let mut hideable_idx = 0u32;
    let mut hidden_actual = 0u32;

    // ## Invariants (T23)
    if !m.invariants.is_empty() {
        let mut lines = Vec::new();
        for inv in &m.invariants {
            let idx = hideable_idx;
            hideable_idx += 1;
            if hidden_set.contains(&idx) {
                hidden_actual += 1;
                continue;
            }
            lines.push(format!(
                "- Always maintain `{}`: `{}`.\n",
                inv.name,
                render_expr_cnl(&inv.expr)
            ));
        }
        if !lines.is_empty() {
            out.push_str("## Invariants\n");
            for l in lines {
                out.push_str(&l);
            }
        }
    }

    // ## Contracts (T24)
    if !m.contracts.is_empty() {
        out.push_str("## Contracts\n");
        for c in &m.contracts {
            let cls = c
                .clauses
                .iter()
                .map(|cl| format!("`{}`", render_expr_cnl(cl)))
                .collect::<Vec<_>>()
                .join("; ");
            let _ = writeln!(out, "- Contract `{}` requires {cls}.", c.name);
        }
    }

    // ## Scenarios (T36 / T37)
    if !m.scenarios.is_empty() {
        out.push_str("## Scenarios\n");
        for sc in &m.scenarios {
            let steps_s = sc
                .steps
                .iter()
                .map(|st| {
                    let args_s = st
                        .args
                        .iter()
                        .map(render_expr_cnl)
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("{}({args_s})", st.event)
                })
                .collect::<Vec<_>>()
                .join("; ");
            match sc.kind {
                ScenarioKind::Witness => {
                    let _ = writeln!(
                        out,
                        "- Witness scenario `{}` via [{steps_s}] expects `{}`.",
                        sc.name,
                        render_expr_cnl(&sc.assertion)
                    );
                }
                ScenarioKind::Forbid => {
                    let _ = writeln!(
                        out,
                        "- Forbid scenario `{}` via [{steps_s}] forbids `{}`.",
                        sc.name,
                        render_expr_cnl(&sc.assertion)
                    );
                }
            }
        }
    }

    // ## Defaults (T25, derived: un-overridden laws 1..=14 in law_id order)
    let ov_laws: BTreeSet<u8> = m.overrides.iter().map(|o| o.law_id).collect();
    let mut def_lines = Vec::new();
    for law_id in 1..=14u8 {
        if ov_laws.contains(&law_id) {
            continue;
        }
        let idx = hideable_idx;
        hideable_idx += 1;
        if hidden_set.contains(&idx) {
            hidden_actual += 1;
            continue;
        }
        def_lines.push(format!(
            "- Enforces default `{}` (`{}`).\n",
            law_name(law_id).unwrap_or("UnknownLaw"),
            law_bucket(law_id)
        ));
    }
    if !def_lines.is_empty() {
        out.push_str("## Defaults\n");
        for l in def_lines {
            out.push_str(&l);
        }
    }

    // ## Deployment (T28)
    if !m.deploys.is_empty() {
        out.push_str("## Deployment\n");
        for d in &m.deploys {
            let lims = if d.limits.is_empty() {
                "none".to_string()
            } else {
                d.limits
                    .iter()
                    .map(|l| format!("{} {} {}", l.metric, l.op.as_str(), l.normalized_value))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let obj = match &d.objective {
                None => "none".to_string(),
                Some(o) => {
                    let bud = match o.budget_fuel {
                        Some(f) => format!(" within {f} fuel"),
                        None => String::new(),
                    };
                    format!("{} {} over {}{bud}", o.dir.as_str(), o.metric, o.workload)
                }
            };
            let _ = writeln!(
                out,
                "- Deploy on `{}`: require `{lims}`; objective `{obj}`.",
                d.target
            );
        }
    }

    // ## Examples (T29; concise mode ONLY)
    if mode == CnlMode::Concise && !example_rows.is_empty() {
        out.push_str("## Examples\n");
        for row in example_rows {
            out.push_str(row);
            if !row.ends_with('\n') {
                out.push('\n');
            }
        }
    }

    // T30: Provenance (NO computed mir=<hash>)
    let rvs = m
        .reply_variants
        .iter()
        .map(|v| format!("`{v}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let mode_s = match mode {
        CnlMode::Full => "full",
        CnlMode::Concise => "concise",
    };
    let _ = writeln!(
        out,
        "> Provenance: replies=[{rvs}] hidden=`{hidden_actual}` mode=`{mode_s}`."
    );

    Ok(out)
}

pub fn escape_reason(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c => out.push(c),
        }
    }
    out
}

pub fn render_params_cnl(params: &[Param]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let inner = params
        .iter()
        .map(|p| {
            let sep = if p.is_secret { ": secret " } else { ": " };
            format!("{}{sep}{}", p.name, render_type_cnl(&p.ty))
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("`{inner}`")
}

pub fn render_args_cnl(args: &[MirExpr]) -> String {
    if args.is_empty() {
        return String::new();
    }
    let inner = args
        .iter()
        .map(render_expr_cnl)
        .collect::<Vec<_>>()
        .join(", ");
    format!("`{inner}`")
}

pub fn render_type_cnl(ty: &MirType) -> String {
    match ty {
        MirType::Bool => "Bool".into(),
        MirType::U32 => "U32".into(),
        MirType::U64 => "U64".into(),
        MirType::Q16 => "Q16".into(),
        MirType::Bytes => "Bytes".into(),
        MirType::Unit => "Unit".into(),
        MirType::Range { lo, hi } => format!("{lo}..{hi}"),
        MirType::Set(t) => format!("Set<{}>", render_type_cnl(t)),
        MirType::Map(k, v) => format!("Map<{}, {}>", render_type_cnl(k), render_type_cnl(v)),
        MirType::Queue(t) => format!("Queue<{}>", render_type_cnl(t)),
        MirType::Log(t) => format!("Log<{}>", render_type_cnl(t)),
        MirType::List(t) => format!("List<{}>", render_type_cnl(t)),
        MirType::Option(t) => format!("Option<{}>", render_type_cnl(t)),
        MirType::History(t) => format!("History<{}>", render_type_cnl(t)),
        MirType::Enum { name, .. } | MirType::Record { name, .. } | MirType::Opaque(name) => {
            name.clone()
        }
    }
}

pub fn render_override_spec_cnl(spec: &OverrideSpec) -> String {
    match spec {
        OverrideSpec::WrappingMod { bits } => format!("wrapping_mod({bits})"),
        OverrideSpec::AbsErr {
            impl_expr,
            exact_expr,
            bound,
        } => format!(
            "abs_err({}, {}, {bound})",
            render_expr_cnl(impl_expr),
            render_expr_cnl(exact_expr)
        ),
        OverrideSpec::RelErr {
            impl_expr,
            exact_expr,
            num,
            den,
        } => format!(
            "rel_err({}, {}, {num}, {den})",
            render_expr_cnl(impl_expr),
            render_expr_cnl(exact_expr)
        ),
        OverrideSpec::DurableBeforeReply { max_batch_ticks } => {
            format!("durable_before_reply(max_batch_ticks={max_batch_ticks})")
        }
        OverrideSpec::DirtyRect { pixel_tolerance } => {
            format!("dirty_rect(pixel_tolerance={pixel_tolerance})")
        }
        OverrideSpec::EphemeralCache => "ephemeral_cache".into(),
        OverrideSpec::BrowserLocalOnly => "browser_local_only".into(),
        OverrideSpec::SilentEviction => "silent_eviction".into(),
        OverrideSpec::RedactedExport { via_alias } => {
            format!("redacted_export(via={via_alias})")
        }
        OverrideSpec::TotalDiv { div_zero } => format!("total_div(div_zero={div_zero})"),
    }
}

pub fn expr_prec(e: &MirExpr) -> u8 {
    match &e.kind {
        MirExprKind::If(_, _, _) => 0,
        MirExprKind::Binary(op, _, _) => op.precedence(),
        MirExprKind::Unary(MirUnaryOp::Not, _) => 3,
        _ => 7,
    }
}

pub fn render_expr_cnl(e: &MirExpr) -> String {
    render_expr_prec(e, 0)
}

fn render_expr_prec(e: &MirExpr, min_prec: u8) -> String {
    let my_prec = expr_prec(e);
    let inner = match &e.kind {
        MirExprKind::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        MirExprKind::IntLit(v) => format!("{v}"),
        MirExprKind::EmptySet => match &e.ty {
            MirType::Set(t) => format!("empty_set<{}>", render_type_cnl(t)),
            _ => "empty_set<Unit>".into(),
        },
        MirExprKind::EmptyMap => match &e.ty {
            MirType::Map(k, v) => {
                format!("empty_map<{},{}>", render_type_cnl(k), render_type_cnl(v))
            }
            _ => "empty_map<Unit,Unit>".into(),
        },
        MirExprKind::DomainAll => match &e.ty {
            MirType::Set(t) => format!("all<{}>", render_type_cnl(t)),
            other => format!("all<{}>", render_type_cnl(other)),
        },
        MirExprKind::SetLit(xs) => {
            let s = xs
                .iter()
                .map(|x| render_expr_prec(x, 0))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{{{s}}}")
        }
        MirExprKind::RecordLit(fs) => {
            let s = fs
                .iter()
                .map(|(k, v)| format!("{k}: {}", render_expr_prec(v, 0)))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{{{s}}}")
        }
        MirExprKind::SetComp {
            elem,
            binders,
            src,
            filter,
        } => {
            let bs = binders
                .iter()
                .map(|(bn, bt)| format!("{bn}: {}", render_type_cnl(bt)))
                .collect::<Vec<_>>()
                .join(", ");
            let fs = match filter {
                Some(f) => format!(" where {}", render_expr_prec(f, 0)),
                None => String::new(),
            };
            format!(
                "{{{} | {bs} in {}{fs}}}",
                render_expr_prec(elem, 0),
                render_expr_prec(src, 0)
            )
        }
        MirExprKind::StateVar(s) | MirExprKind::ParamVar(s) | MirExprKind::LocalVar(s) => s.clone(),
        MirExprKind::ViewCall(n, args) | MirExprKind::PinnedMathCall(n, args) => {
            let a = args
                .iter()
                .map(|x| render_expr_prec(x, 0))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{n}({a})")
        }
        MirExprKind::PartViewCall(p, v, args) => {
            let a = args
                .iter()
                .map(|x| render_expr_prec(x, 0))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{p}.{v}({a})")
        }
        MirExprKind::ReplyVariant(v) => format!("#{v}"),
        MirExprKind::FieldAccess(b, f) => {
            let bs = render_expr_prec(b, 7);
            format!("{bs}.{f}")
        }
        MirExprKind::MapGet(m, k) => {
            let ms = render_expr_prec(m, 7);
            let ks = render_expr_prec(k, 0);
            format!("{ms}[{ks}]")
        }
        MirExprKind::MapWithout(m, k) => {
            format!(
                "map_without({}, {})",
                render_expr_prec(m, 0),
                render_expr_prec(k, 0)
            )
        }
        MirExprKind::BuiltinCall(id, args) => {
            let a = args
                .iter()
                .map(|x| render_expr_prec(x, 0))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({a})", id.as_str())
        }
        MirExprKind::Unary(MirUnaryOp::Not, x) => {
            format!("not {}", render_expr_prec(x, 3))
        }
        MirExprKind::Unary(MirUnaryOp::Neg, x) => {
            format!("-{}", render_expr_prec(x, 7))
        }
        MirExprKind::Binary(op, l, r) => {
            let p = op.precedence();
            let l_min = if op.is_non_assoc() { p + 1 } else { p };
            let r_min = p + 1;
            format!(
                "{} {} {}",
                render_expr_prec(l, l_min),
                op.cnl_symbol(),
                render_expr_prec(r, r_min)
            )
        }
        MirExprKind::If(c, t, f) => {
            format!(
                "if {} then {} else {}",
                render_expr_prec(c, 0),
                render_expr_prec(t, 0),
                render_expr_prec(f, 0)
            )
        }
        MirExprKind::PartStateRef(p, f) => format!("{p}.{f}"),
        MirExprKind::BytesLit(b) => {
            if b.is_empty() {
                "\"\"".to_string()
            } else {
                format!("bytes_hex(\"{}\")", bytes_to_hex(b))
            }
        }
        MirExprKind::EmptySeq => format!("empty_seq<{}>", render_type_cnl(&e.ty)),
    };

    if my_prec < min_prec {
        format!("({inner})")
    } else {
        inner
    }
}

// ============================================================================
// Strict Full-Mode LL(1) CNL Parser (`lp_parse_cnl`)
// ============================================================================

pub fn parse_cnl(src: &str) -> Result<MirMachine, ErrorSpan> {
    if src.is_empty() || !src.ends_with('\n') || src.contains('\r') {
        return Err(ErrorSpan::new(
            "E_CNL_FORMAT",
            1,
            1,
            "CNL must be non-empty LF-terminated text without CR",
        ));
    }
    let lines: Vec<&str> = src[..src.len() - 1].split('\n').collect();
    if lines.is_empty() {
        return Err(ErrorSpan::new("E_CNL_FORMAT", 1, 1, "empty CNL"));
    }
    for (idx, line) in lines.iter().enumerate() {
        if line.ends_with(' ') || line.ends_with('\t') {
            return Err(ErrorSpan::new(
                "E_CNL_TRAILING_WS",
                (idx + 1) as u32,
                line.len() as u32,
                "trailing whitespace forbidden in CNL",
            ));
        }
    }

    let mut cur = 0usize;

    // 1. T01 Header
    let (name, defaults_name, defaults_digest, strength) = parse_t01(lines[cur], 1)?;
    cur += 1;

    // 2. Top-of-prose `## Explicit Relaxations` (mandatory)
    if cur >= lines.len() || lines[cur] != "## Explicit Relaxations" {
        return Err(ErrorSpan::new(
            "E_CNL_SECTION",
            (cur + 1) as u32,
            1,
            "expected `## Explicit Relaxations` immediately after T01 header",
        ));
    }
    cur += 1;

    let mut raw_overrides: Vec<(u8, String, String, u32)> = Vec::new();
    let mut raw_relaxations: Vec<(RelaxationKind, String, String, String, u32)> = Vec::new();
    let mut saw_t27 = false;

    while cur < lines.len() && !lines[cur].starts_with("## ") && !lines[cur].starts_with("> Provenance: ") {
        let ln = (cur + 1) as u32;
        let line = lines[cur];
        if line == "- No overrides; all 14 SafeDefaultsV1 laws hold." {
            if saw_t27 || !raw_overrides.is_empty() || !raw_relaxations.is_empty() {
                return Err(ErrorSpan::new(
                    "E_CNL_DERIVED_TAMPER",
                    ln,
                    1,
                    "T27 contradicts overrides/relaxations or is duplicated",
                ));
            }
            saw_t27 = true;
        } else if let Some(rest) = line.strip_prefix("- Overrides ") {
            if saw_t27 {
                return Err(ErrorSpan::new(
                    "E_CNL_DERIVED_TAMPER",
                    ln,
                    1,
                    "T26 cannot appear with T27",
                ));
            }
            let (law_id, spec_s, reason) = parse_t26(rest, ln)?;
            raw_overrides.push((law_id, spec_s, reason, ln));
        } else if let Some(rest) = line.strip_prefix("- Relax ") {
            if saw_t27 {
                return Err(ErrorSpan::new(
                    "E_CNL_DERIVED_TAMPER",
                    ln,
                    1,
                    "T31..T35 cannot appear with T27",
                ));
            }
            let (kind, rname, cond_s, reason) = parse_t31_35(rest, ln)?;
            raw_relaxations.push((kind, rname, cond_s, reason, ln));
        } else {
            return Err(ErrorSpan::new(
                "E_CNL_TEMPLATE",
                ln,
                1,
                format!("unexpected line in Explicit Relaxations: `{line}`"),
            ));
        }
        cur += 1;
    }
    if raw_overrides.is_empty() && raw_relaxations.is_empty() && !saw_t27 {
        return Err(ErrorSpan::new(
            "E_CNL_DERIVED_TAMPER",
            (cur + 1) as u32,
            1,
            "missing derived T27 line when machine has zero overrides/relaxations",
        ));
    }

    // 3. Parse remaining sections in strict canonical order
    const SECTION_ORDER: &[&str] = &[
        "Domain Math",
        "Types",
        "Parts",
        "State",
        "Buffers",
        "Effects",
        "Views",
        "Rules",
        "Invariants",
        "Contracts",
        "Scenarios",
        "Defaults",
        "Deployment",
    ];
    let mut next_sec_idx = 0usize;

    let mut uses: Vec<UsePin> = Vec::new();
    let mut raw_types: Vec<(String, RawTypeDef, u32)> = Vec::new();
    let mut raw_parts: Vec<(String, String, Vec<String>, Strength, Vec<String>, u32)> = Vec::new();
    let mut raw_states: Vec<RawState> = Vec::new();
    let mut buffers: Vec<BufferEntry> = Vec::new();
    let mut raw_effects: Vec<(String, String, u32)> = Vec::new();
    let mut raw_views: Vec<(String, String, String, String, u32)> = Vec::new();
    let mut raw_events: Vec<RawEvent> = Vec::new();
    let mut raw_invariants: Vec<(String, String, u32)> = Vec::new();
    let mut raw_contracts: Vec<(String, Vec<String>, u32)> = Vec::new();
    let mut raw_scenarios: Vec<RawScenario> = Vec::new();
    let mut seen_defaults_t25: Vec<(u8, String, u32)> = Vec::new();
    let mut deploys: Vec<DeployEntry> = Vec::new();

    while cur < lines.len() && !lines[cur].starts_with("> Provenance: ") {
        let ln = (cur + 1) as u32;
        let line = lines[cur];
        let Some(sec_name) = line.strip_prefix("## ") else {
            return Err(ErrorSpan::new(
                "E_CNL_SECTION",
                ln,
                1,
                format!("expected `## <Section>` or `> Provenance: `, found `{line}`"),
            ));
        };
        if sec_name == "Examples" {
            return Err(ErrorSpan::new(
                "E_CNL_FULL_MODE",
                ln,
                1,
                "T29 Examples section is forbidden in full-mode CNL",
            ));
        }
        let Some(sec_pos) = SECTION_ORDER.iter().position(|&s| s == sec_name) else {
            return Err(ErrorSpan::new(
                "E_CNL_SECTION",
                ln,
                1,
                format!("unknown CNL section `{sec_name}`"),
            ));
        };
        if sec_pos < next_sec_idx {
            return Err(ErrorSpan::new(
                "E_CNL_SECTION_ORDER",
                ln,
                1,
                format!("out-of-order or duplicate section `{sec_name}`"),
            ));
        }
        next_sec_idx = sec_pos + 1;
        cur += 1;

        let sec_start = cur;
        match sec_name {
            "Domain Math" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    uses.push(parse_t03(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Types" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_types.push(parse_t05_06_07(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Parts" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_parts.push(parse_t04(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "State" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_states.push(parse_t08_09(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Buffers" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    buffers.push(parse_t10(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Effects" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_effects.push(parse_t11(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Views" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_views.push(parse_t12(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Rules" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    let ev = parse_event_block(&lines, &mut cur)?;
                    raw_events.push(ev);
                }
            }
            "Invariants" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_invariants.push(parse_t23(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Contracts" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_contracts.push(parse_t24(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Scenarios" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    raw_scenarios.push(parse_t36_37(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Defaults" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    seen_defaults_t25.push(parse_t25(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            "Deployment" => {
                while cur < lines.len() && !is_section_or_prov(lines[cur]) {
                    deploys.push(parse_t28(lines[cur], (cur + 1) as u32)?);
                    cur += 1;
                }
            }
            _ => unreachable!(),
        }
        if cur == sec_start {
            return Err(ErrorSpan::new(
                "E_CNL_EMPTY_SECTION",
                ln,
                1,
                format!("empty section `{sec_name}` is non-canonical"),
            ));
        }
    }

    // 4. T30 Provenance (must be exact last line, hidden=0, mode=full)
    if cur != lines.len() - 1 {
        return Err(ErrorSpan::new(
            "E_CNL_PROVENANCE",
            (cur + 1) as u32,
            1,
            "expected final T30 `> Provenance:` line",
        ));
    }
    let reply_variants = parse_t30_full(lines[cur], (cur + 1) as u32)?;

    // 5. Verify derived T25 lines match exact un-overridden laws 1..=14!
    let ov_law_set: BTreeSet<u8> = raw_overrides.iter().map(|(l, _, _, _)| *l).collect();
    let expected_t25: Vec<(u8, &'static str)> = (1..=14u8)
        .filter(|l| !ov_law_set.contains(l))
        .map(|l| (l, law_bucket(l)))
        .collect();
    if seen_defaults_t25.len() != expected_t25.len() {
        return Err(ErrorSpan::new(
            "E_CNL_DERIVED_TAMPER",
            (cur + 1) as u32,
            1,
            format!(
                "T25 Defaults count mismatch: expected {}, got {}",
                expected_t25.len(),
                seen_defaults_t25.len()
            ),
        ));
    }
    for ((got_id, got_bkt, ln), (exp_id, exp_bkt)) in seen_defaults_t25.iter().zip(expected_t25.iter()) {
        if got_id != exp_id || got_bkt != exp_bkt {
            return Err(ErrorSpan::new(
                "E_CNL_DERIVED_TAMPER",
                *ln,
                1,
                format!(
                    "tampered derived T25 line: expected law {exp_id} ({exp_bkt}), got {got_id} ({got_bkt})"
                ),
            ));
        }
    }

    // 6. Resolve types, declarations, and expressions into canonical typed MirMachine
    let mut type_map: BTreeMap<String, MirType> = BTreeMap::new();
    for (tn, rtd, _) in &raw_types {
        let placeholder = match rtd {
            RawTypeDef::Enum(vs) => MirType::Enum {
                name: tn.clone(),
                variants: vs.clone(),
            },
            RawTypeDef::Record(_) => MirType::Opaque(tn.clone()),
            RawTypeDef::Alias(_) => MirType::Opaque(tn.clone()),
        };
        type_map.insert(tn.clone(), placeholder);
    }
    let reply_ty = if reply_variants.is_empty() {
        MirType::Unit
    } else {
        MirType::Enum {
            name: format!("{name}Reply"),
            variants: reply_variants.clone(),
        }
    };
    if let MirType::Enum { name, .. } = &reply_ty {
        type_map.entry(name.clone()).or_insert_with(|| reply_ty.clone());
    }
    // Resolve aliases and records
    let mut types = Vec::with_capacity(raw_types.len());
    for (tn, rtd, ln) in &raw_types {
        let ty = match rtd {
            RawTypeDef::Enum(vs) => MirType::Enum {
                name: tn.clone(),
                variants: vs.clone(),
            },
            RawTypeDef::Alias(ts) => parse_cnl_type(ts, &type_map, *ln)?,
            RawTypeDef::Record(fs) => {
                let mut rfs = Vec::with_capacity(fs.len());
                for (fn_, fts) in fs {
                    rfs.push((fn_.clone(), parse_cnl_type(fts, &type_map, *ln)?));
                }
                MirType::Record {
                    name: tn.clone(),
                    fields: rfs,
                }
            }
        };
        type_map.insert(tn.clone(), ty.clone());
        types.push(TypeEntry {
            name: tn.clone(),
            ty,
        });
    }

    // A sorted alias may precede its nominal record declaration.
    for (entry, (_, raw, ln)) in types.iter_mut().zip(&raw_types) {
        if let RawTypeDef::Alias(ts) = raw {
            entry.ty = parse_cnl_type(ts, &type_map, *ln)?;
            type_map.insert(entry.name.clone(), entry.ty.clone());
        }
    }

    // Parts
    let mut parts = Vec::with_capacity(raw_parts.len());
    let mut part_names = BTreeSet::new();
    for (pn, pm, tas, ps, aes, ln) in raw_parts {
        let mut rtas = Vec::with_capacity(tas.len());
        for ta in &tas {
            rtas.push(parse_cnl_type(ta, &type_map, ln)?);
        }
        part_names.insert(pn.clone());
        parts.push(PartEntry {
            name: pn,
            machine: pm,
            type_args: rtas,
            strength: ps,
            allowed_effects: aes,
        });
    }

    // States (resolve types first)
    let mut state_map: BTreeMap<String, MirType> = BTreeMap::new();
    let mut state_tys = Vec::with_capacity(raw_states.len());
    for rs in &raw_states {
        let ty = parse_cnl_type(&rs.ty_s, &type_map, rs.ln)?;
        state_map.insert(rs.name.clone(), ty.clone());
        state_tys.push(ty);
    }

    // Effects
    let mut effects = Vec::with_capacity(raw_effects.len());
    let mut effect_map: BTreeMap<String, Vec<Param>> = BTreeMap::new();
    for (en, ps_s, ln) in raw_effects {
        let ps = parse_cnl_params(&ps_s, &type_map, ln)?;
        effect_map.insert(en.clone(), ps.clone());
        effects.push(EffectEntry { name: en, params: ps });
    }

    // Views signatures first
    let mut view_sigs: BTreeMap<String, (Vec<Param>, MirType)> = BTreeMap::new();
    let mut parsed_view_hdrs = Vec::with_capacity(raw_views.len());
    for (vn, ps_s, ret_s, body_s, ln) in raw_views {
        let ps = parse_cnl_params(&ps_s, &type_map, ln)?;
        let ret = parse_cnl_type(&ret_s, &type_map, ln)?;
        view_sigs.insert(vn.clone(), (ps.clone(), ret.clone()));
        parsed_view_hdrs.push((vn, ps, ret, body_s, ln));
    }

    let use_aliases: BTreeSet<String> = uses.iter().map(|u| u.alias.clone()).collect();

    let ectx = CnlExprCtx {
        types: &type_map,
        states: &state_map,
        parts: &part_names,
        views: &view_sigs,
        use_aliases: &use_aliases,
        reply_ty: &reply_ty,
    };

    // State initializers
    let mut states = Vec::with_capacity(raw_states.len());
    for (rs, ty) in raw_states.into_iter().zip(state_tys.into_iter()) {
        let init = ectx.parse_expr(&rs.init_s, &BTreeMap::new(), &BTreeMap::new(), Some(&ty), rs.ln)?;
        states.push(StateEntry {
            name: rs.name,
            ty,
            is_secret: rs.is_secret,
            is_durable: rs.is_durable,
            cap: rs.cap,
            evict: rs.evict,
            init,
        });
    }

    // Views bodies
    let mut views = Vec::with_capacity(parsed_view_hdrs.len());
    for (vn, ps, ret, body_s, ln) in parsed_view_hdrs {
        let pmap: BTreeMap<String, MirType> = ps.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
        let body = ectx.parse_expr(&body_s, &pmap, &BTreeMap::new(), Some(&ret), ln)?;
        views.push(ViewEntry {
            name: vn,
            params: ps,
            ret,
            body,
        });
    }

    // Invariants
    let mut invariants = Vec::with_capacity(raw_invariants.len());
    for (iname, expr_s, ln) in raw_invariants {
        let expr = ectx.parse_expr(&expr_s, &BTreeMap::new(), &BTreeMap::new(), Some(&MirType::Bool), ln)?;
        invariants.push(InvEntry { name: iname, expr });
    }

    // Contracts
    let mut contracts = Vec::with_capacity(raw_contracts.len());
    for (cname, cl_ss, ln) in raw_contracts {
        let mut clauses = Vec::with_capacity(cl_ss.len());
        for cls in cl_ss {
            clauses.push(ectx.parse_expr(&cls, &BTreeMap::new(), &BTreeMap::new(), Some(&MirType::Bool), ln)?);
        }
        contracts.push(ContractEntry {
            name: cname,
            clauses,
        });
    }

    // Overrides
    let mut overrides = Vec::with_capacity(raw_overrides.len());
    for (law_id, spec_s, reason, ln) in raw_overrides {
        let spec = parse_cnl_override_spec(&spec_s, &ectx, ln)?;
        overrides.push(OverrideEntry {
            law_id,
            spec,
            reason,
        });
    }

    // Events
    let mut events = Vec::with_capacity(raw_events.len());
    let mut ev_param_tys: BTreeMap<String, Vec<MirType>> = BTreeMap::new();
    for rev in raw_events {
        let ps = parse_cnl_params(&rev.params_s, &type_map, rev.ln)?;
        let pmap: BTreeMap<String, MirType> = ps.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
        ev_param_tys.insert(rev.name.clone(), ps.iter().map(|p| p.ty.clone()).collect());
        let auth = match rev.auth {
            RawEventAuth::Internal => EventAuth::Internal,
            RawEventAuth::Public => EventAuth::Public,
            RawEventAuth::Guarded(pred_s, fail_reply) => EventAuth::Guarded {
                pred: ectx.parse_expr(&pred_s, &pmap, &BTreeMap::new(), Some(&MirType::Bool), rev.ln)?,
                fail_reply,
            },
        };
        let mut locals = BTreeMap::new();
        let mut choices = Vec::new();
        for ch in rev.choices {
            let ty = parse_cnl_type(&ch.ty_s, &type_map, ch.ln)?;
            // Determine whether dom_s is FiniteType or SetExpr:
            // FiniteType requires a genuinely finite type (never an Opaque fallback on a state/param/local var!).
            let dom = match parse_cnl_type_strict(&ch.dom_s, &type_map) {
                Ok(ft)
                    if ft.is_finite()
                        && !state_map.contains_key(&ch.dom_s)
                        && !pmap.contains_key(&ch.dom_s)
                        && !locals.contains_key(&ch.dom_s) =>
                {
                    ChoiceDom::FiniteType(ft)
                }
                _ => ChoiceDom::SetExpr(ectx.parse_expr(
                    &ch.dom_s,
                    &pmap,
                    &locals,
                    Some(&MirType::Set(Box::new(ty.clone()))),
                    ch.ln,
                )?),
            };
            locals.insert(ch.var.clone(), ty.clone());
            let filter = match ch.filter_s {
                Some(fs) => Some(ectx.parse_expr(&fs, &pmap, &locals, Some(&MirType::Bool), ch.ln)?),
                None => None,
            };
            choices.push(ChoiceEntry {
                var: ch.var,
                ty,
                dom,
                filter,
            });
        }
        let mut guards = Vec::new();
        for (cs, frs, ln) in rev.guards {
            let cond = ectx.parse_expr(&cs, &pmap, &locals, Some(&MirType::Bool), ln)?;
            let fail_reply = ectx.parse_expr(&frs, &pmap, &locals, Some(&reply_ty), ln)?;
            guards.push(GuardEntry { cond, fail_reply });
        }
        let mut part_calls = Vec::new();
        for (p, e, args_s, ln) in rev.part_calls {
            let args = ectx.parse_expr_list(&args_s, &pmap, &locals, &[], ln)?;
            part_calls.push(PartCallEntry {
                part: p,
                event: e,
                args,
            });
        }
        let mut transitions = Vec::new();
        for rtr in rev.transitions {
            match rtr {
                RawTransition::Field(field, val_s, ln) => {
                    if let Some((part, pfield)) = field.split_once('.') {
                        let val = ectx.parse_expr(&val_s, &pmap, &locals, None, ln)?;
                        transitions.push(TransitionEntry {
                            field: field.clone(),
                            kind: TransitionKind::PartFieldAssign {
                                part: part.to_string(),
                                pfield: pfield.to_string(),
                                val,
                            },
                        });
                    } else {
                        let exp = state_map.get(&field);
                        let val = ectx.parse_expr(&val_s, &pmap, &locals, exp, ln)?;
                        transitions.push(TransitionEntry {
                            field,
                            kind: TransitionKind::Assign(val),
                        });
                    }
                }
                RawTransition::Entry(key_s, field, val_s, ln) => {
                    let (kt, vt) = match state_map.get(&field) {
                        Some(MirType::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                        _ => (None, None),
                    };
                    let key = ectx.parse_expr(&key_s, &pmap, &locals, kt, ln)?;
                    let val = ectx.parse_expr(&val_s, &pmap, &locals, vt, ln)?;
                    transitions.push(TransitionEntry {
                        field,
                        kind: TransitionKind::MapPut { key, val },
                    });
                }
            }
        }
        let mut emits = Vec::new();
        for (ef, args_s, ln) in rev.emits {
            let exp_tys: Vec<MirType> = effect_map
                .get(&ef)
                .map(|ps| ps.iter().map(|p| p.ty.clone()).collect())
                .unwrap_or_default();
            let args = ectx.parse_expr_list(&args_s, &pmap, &locals, &exp_tys, ln)?;
            emits.push(EmitEntry { effect: ef, args });
        }
        let reply = ectx.parse_expr(&rev.reply_s, &pmap, &locals, Some(&reply_ty), rev.reply_ln)?;
        events.push(EventEntry {
            name: rev.name,
            auth,
            fuel_bound: rev.fuel_bound,
            alloc_bound: rev.alloc_bound,
            params: ps,
            choices,
            guards,
            part_calls,
            transitions,
            emits,
            reply,
        });
    }

    // Scenarios
    let mut scenarios = Vec::with_capacity(raw_scenarios.len());
    for rsc in raw_scenarios {
        let mut steps = Vec::new();
        for (ev, args_s) in rsc.steps {
            let exp_tys = ev_param_tys.get(&ev).cloned().unwrap_or_default();
            let args = ectx.parse_expr_list(&args_s, &BTreeMap::new(), &BTreeMap::new(), &exp_tys, rsc.ln)?;
            steps.push(ScenarioStep { event: ev, args });
        }
        let assertion = ectx.parse_expr(
            &rsc.assert_s,
            &BTreeMap::new(),
            &BTreeMap::new(),
            Some(&MirType::Bool),
            rsc.ln,
        )?;
        scenarios.push(MirScenario {
            kind: rsc.kind,
            name: rsc.name,
            steps,
            assertion,
        });
    }

    // Relaxations
    let mut relaxations = Vec::with_capacity(raw_relaxations.len());
    for (kind, rname, cond_s, reason, ln) in raw_relaxations {
        let condition = ectx.parse_expr(
            &cond_s,
            &BTreeMap::new(),
            &BTreeMap::new(),
            Some(&MirType::Bool),
            ln,
        )?;
        relaxations.push(MirRelaxation {
            kind,
            name: rname,
            condition,
            reason,
        });
    }

    let machine = MirMachine {
        name,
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

    // Strict canonicality check (`render(parse(s)) == s`, Lock 2 §2.4):
    let rerendered = render_cnl(&machine, CnlMode::Full, &[], &[])?;
    if rerendered != src {
        return Err(ErrorSpan::new(
            "E_CNL_NON_CANONICAL",
            1,
            1,
            "parsed CNL does not match canonical rendering byte-for-byte",
        ));
    }
    Ok(machine)
}

fn is_section_or_prov(line: &str) -> bool {
    line.starts_with("## ") || line.starts_with("> Provenance: ")
}

// ============================================================================
// Template Line Parsers (`T01..T37`)
// ============================================================================

fn take_backtick<'a>(s: &'a str, ln: u32) -> Result<(&'a str, &'a str), ErrorSpan> {
    let rest = s
        .strip_prefix('`')
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected opening backtick"))?;
    let end = rest
        .find('`')
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected closing backtick"))?;
    Ok((&rest[..end], &rest[end + 1..]))
}

fn take_lit<'a>(s: &'a str, lit: &str, ln: u32) -> Result<&'a str, ErrorSpan> {
    s.strip_prefix(lit).ok_or_else(|| {
        ErrorSpan::new(
            "E_CNL_SYNTAX",
            ln,
            1,
            format!("expected `{lit}` in CNL template"),
        )
    })
}

fn take_quoted_reason<'a>(s: &'a str, ln: u32) -> Result<(String, &'a str), ErrorSpan> {
    let rest = take_lit(s, "\"", ln)?;
    let bytes = rest.as_bytes();
    let mut out = String::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            if !is_valid_reason(&out) {
                return Err(ErrorSpan::new("E_CNL_REASON", ln, 1, "invalid reason string"));
            }
            return Ok((out, &rest[i + 1..]));
        }
        if bytes[i] == b'\\' {
            if i + 1 >= bytes.len() {
                return Err(ErrorSpan::new("E_CNL_REASON", ln, 1, "unterminated escape"));
            }
            match bytes[i + 1] {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                _ => {
                    return Err(ErrorSpan::new(
                        "E_CNL_REASON",
                        ln,
                        1,
                        "only \\\" and \\\\ escapes allowed in CNL reason",
                    ));
                }
            }
            i += 2;
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    Err(ErrorSpan::new("E_CNL_REASON", ln, 1, "unterminated reason quote"))
}

fn parse_t01(line: &str, ln: u32) -> Result<(String, String, [u8; 128], Strength), ErrorSpan> {
    let rest = take_lit(line, "# Machine ", ln)?;
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " (defaults: ", ln)?;
    let (dname, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " @ ", ln)?;
    let (dig_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, ", strength: ", ln)?;
    let (st_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, ").", ln)?;
    if !rest.is_empty() {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "trailing text in T01"));
    }
    let dig = if dig_s == "0" {
        [0u8; 128]
    } else {
        hex_to_digest128(dig_s)
            .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid defaults digest in T01"))?
    };
    let strength = Strength::from_str_name(st_s)
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid strength in T01"))?;
    Ok((name.to_string(), dname.to_string(), dig, strength))
}

fn parse_t03(line: &str, ln: u32) -> Result<UsePin, ErrorSpan> {
    let rest = take_lit(line, "- Uses verified definition ", ln)?;
    let (dn, rest) = take_backtick(rest, ln)?;
    let (domain, name) = dn
        .split_once('.')
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected domain.name in T03"))?;
    let rest = take_lit(rest, " as ", ln)?;
    let (alias, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " (const ", ln)?;
    let (ext_s, rest) = take_backtick(rest, ln)?;
    let const_ext = ext_s
        .strip_prefix("0x")
        .and_then(|h| u32::from_str_radix(h, 16).ok())
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid const_ext in T03"))?;
    let rest = take_lit(rest, ", pinned ", ln)?;
    let (def_s, rest) = take_backtick(rest, ln)?;
    let def_hash = hex_to_digest128(def_s)
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid def_hash in T03"))?;
    let rest = take_lit(rest, ", laws ", ln)?;
    let (laws_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, ").", ln)?;
    if !rest.is_empty() {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "trailing text in T03"));
    }
    let mut sanity_thms = Vec::new();
    for part in laws_s.split(',') {
        let d = hex_to_digest128(part)
            .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid sanity_thm in T03"))?;
        sanity_thms.push(d);
    }
    Ok(UsePin {
        alias: alias.to_string(),
        domain: domain.to_string(),
        name: name.to_string(),
        const_ext,
        def_hash,
        sanity_thms,
    })
}

fn parse_t04(
    line: &str,
    ln: u32,
) -> Result<(String, String, Vec<String>, Strength, Vec<String>, u32), ErrorSpan> {
    let rest = take_lit(line, "- Composes isolated part ", ln)?;
    let (pname, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " of ", ln)?;
    let (mspec, rest) = take_backtick(rest, ln)?;
    let (machine, type_args) = if let Some(lt) = mspec.find('<') {
        let inner = mspec
            .strip_suffix('>')
            .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "unclosed < in T04"))?;
        let args = split_top_level(&inner[lt + 1..], ',');
        (mspec[..lt].to_string(), args)
    } else {
        (mspec.to_string(), Vec::new())
    };
    let rest = take_lit(rest, " (strength: ", ln)?;
    let (st_s, rest) = take_backtick(rest, ln)?;
    let strength = Strength::from_str_name(st_s)
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid strength in T04"))?;
    let rest = take_lit(rest, ", allows: ", ln)?;
    let (al_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, ").", ln)?;
    if !rest.is_empty() {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "trailing text in T04"));
    }
    let al_inner = al_s
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected [...] in T04 allows"))?;
    let allowed = if al_inner.is_empty() {
        Vec::new()
    } else {
        al_inner.split(", ").map(String::from).collect()
    };
    Ok((pname.to_string(), machine, type_args, strength, allowed, ln))
}

enum RawTypeDef {
    Alias(String),
    Enum(Vec<String>),
    Record(Vec<(String, String)>),
}

fn parse_t05_06_07(line: &str, ln: u32) -> Result<(String, RawTypeDef, u32), ErrorSpan> {
    if let Some(rest) = line.strip_prefix("- Alias type ") {
        let (n, rest) = take_backtick(rest, ln)?;
        let rest = take_lit(rest, " is ", ln)?;
        let (t, rest) = take_backtick(rest, ln)?;
        if rest != "." {
            return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `.` in T05"));
        }
        return Ok((n.to_string(), RawTypeDef::Alias(t.to_string()), ln));
    }
    if let Some(rest) = line.strip_prefix("- Enum type ") {
        let (n, rest) = take_backtick(rest, ln)?;
        let mut rest = take_lit(rest, " has variants: ", ln)?;
        let mut vs = Vec::new();
        loop {
            let (v, r) = take_backtick(rest, ln)?;
            vs.push(v.to_string());
            if let Some(next) = r.strip_prefix(", ") {
                rest = next;
            } else if r == "." {
                break;
            } else {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid T06 variants"));
            }
        }
        return Ok((n.to_string(), RawTypeDef::Enum(vs), ln));
    }
    if let Some(rest) = line.strip_prefix("- Record type ") {
        let (n, rest) = take_backtick(rest, ln)?;
        let mut rest = take_lit(rest, " has fields: ", ln)?;
        let mut fs = Vec::new();
        loop {
            let (fn_, r) = take_backtick(rest, ln)?;
            let r = take_lit(r, ": ", ln)?;
            let (ft, r) = take_backtick(r, ln)?;
            fs.push((fn_.to_string(), ft.to_string()));
            if let Some(next) = r.strip_prefix(", ") {
                rest = next;
            } else if r == "." {
                break;
            } else {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid T07 fields"));
            }
        }
        return Ok((n.to_string(), RawTypeDef::Record(fs), ln));
    }
    Err(ErrorSpan::new("E_CNL_TEMPLATE", ln, 1, "expected T05/T06/T07 in Types"))
}

struct RawState {
    name: String,
    ty_s: String,
    init_s: String,
    is_secret: bool,
    is_durable: bool,
    cap: Option<u64>,
    evict: EvictPolicy,
    ln: u32,
}

fn parse_t08_09(line: &str, ln: u32) -> Result<RawState, ErrorSpan> {
    let (is_secret, rest) = if let Some(r) = line.strip_prefix("- Secret state ") {
        (true, r)
    } else if let Some(r) = line.strip_prefix("- State ") {
        (false, r)
    } else {
        return Err(ErrorSpan::new("E_CNL_TEMPLATE", ln, 1, "expected T08/T09 in State"));
    };
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " of type ", ln)?;
    let (ty_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " starts at ", ln)?;
    let (init_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " (durable: ", ln)?;
    let (dur_s, rest) = take_backtick(rest, ln)?;
    let is_durable = match dur_s {
        "yes" => true,
        "no" => false,
        _ => return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid durable flag")),
    };
    let rest = take_lit(rest, ", cap: ", ln)?;
    let (cap_s, rest) = take_backtick(rest, ln)?;
    let cap = if cap_s == "none" {
        None
    } else {
        Some(
            cap_s
                .parse::<u64>()
                .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid cap int"))?,
        )
    };
    let rest = take_lit(rest, ", evict: ", ln)?;
    let (ev_s, rest) = take_backtick(rest, ln)?;
    let evict = EvictPolicy::from_str_name(ev_s)
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid evict policy"))?;
    if rest != ")." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `).` in T08/T09"));
    }
    Ok(RawState {
        name: name.to_string(),
        ty_s: ty_s.to_string(),
        init_s: init_s.to_string(),
        is_secret,
        is_durable,
        cap,
        evict,
        ln,
    })
}

fn parse_t10(line: &str, ln: u32) -> Result<BufferEntry, ErrorSpan> {
    let rest = take_lit(line, "- Buffer ", ln)?;
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " holds ", ln)?;
    let (cnt_s, rest) = take_backtick(rest, ln)?;
    let elem_count = cnt_s
        .parse::<u64>()
        .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid buffer count"))?;
    let rest = take_lit(rest, " elements of ", ln)?;
    let (el_s, rest) = take_backtick(rest, ln)?;
    let elem = BufferElem::from_str_name(el_s)
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid buffer elem"))?;
    let rest = take_lit(rest, " (", ln)?;
    let (sz_s, rest) = take_backtick(rest, ln)?;
    let size_bytes = sz_s
        .parse::<u64>()
        .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid buffer size"))?;
    let rest = take_lit(rest, " bytes, min ", ln)?;
    let (pg_s, rest) = take_backtick(rest, ln)?;
    let min_wasm_pages = pg_s
        .parse::<u32>()
        .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid buffer pages"))?;
    if rest != " pages)." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected ` pages).` in T10"));
    }
    Ok(BufferEntry {
        name: name.to_string(),
        elem,
        elem_count,
        size_bytes,
        min_wasm_pages,
    })
}

fn parse_t11(line: &str, ln: u32) -> Result<(String, String, u32), ErrorSpan> {
    let rest = take_lit(line, "- Effect ", ln)?;
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, "(", ln)?;
    let (params_s, rest) = if let Some(after) = rest.strip_prefix(')') {
        ("", after)
    } else {
        let (p, r) = take_backtick(rest, ln)?;
        let r = take_lit(r, ")", ln)?;
        (p, r)
    };
    if rest != " is permitted." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected ` is permitted.` in T11"));
    }
    Ok((name.to_string(), params_s.to_string(), ln))
}

fn parse_t12(line: &str, ln: u32) -> Result<(String, String, String, String, u32), ErrorSpan> {
    let rest = take_lit(line, "- View ", ln)?;
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, "(", ln)?;
    let (params_s, rest) = if let Some(after) = rest.strip_prefix(')') {
        ("", after)
    } else {
        let (p, r) = take_backtick(rest, ln)?;
        let r = take_lit(r, ")", ln)?;
        (p, r)
    };
    let rest = take_lit(rest, " returning ", ln)?;
    let (ret_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " equals ", ln)?;
    let (body_s, rest) = take_backtick(rest, ln)?;
    if rest != "." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `.` in T12"));
    }
    Ok((
        name.to_string(),
        params_s.to_string(),
        ret_s.to_string(),
        body_s.to_string(),
        ln,
    ))
}

enum RawEventAuth {
    Internal,
    Public,
    Guarded(String, String),
}

struct RawChoice {
    var: String,
    ty_s: String,
    dom_s: String,
    filter_s: Option<String>,
    ln: u32,
}

enum RawTransition {
    Field(String, String, u32),
    Entry(String, String, String, u32),
}

struct RawEvent {
    name: String,
    auth: RawEventAuth,
    fuel_bound: u64,
    alloc_bound: u64,
    params_s: String,
    choices: Vec<RawChoice>,
    guards: Vec<(String, String, u32)>,
    part_calls: Vec<(String, String, String, u32)>,
    transitions: Vec<RawTransition>,
    emits: Vec<(String, String, u32)>,
    reply_s: String,
    reply_ln: u32,
    ln: u32,
}

fn parse_event_block(lines: &[&str], cur: &mut usize) -> Result<RawEvent, ErrorSpan> {
    let ln = (*cur + 1) as u32;
    let line = lines[*cur];
    let (kind_tag, rest) = if let Some(r) = line.strip_prefix("### Public event ") {
        (1u8, r)
    } else if let Some(r) = line.strip_prefix("### Guarded event ") {
        (2u8, r)
    } else if let Some(r) = line.strip_prefix("### Internal event ") {
        (0u8, r)
    } else {
        return Err(ErrorSpan::new(
            "E_CNL_TEMPLATE",
            ln,
            1,
            "expected T13/T14/T15 event header in Rules",
        ));
    };
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, "(", ln)?;
    let (params_s, mut rest) = if let Some(after) = rest.strip_prefix(')') {
        ("", after)
    } else {
        let (p, r) = take_backtick(rest, ln)?;
        let r = take_lit(r, ")", ln)?;
        (p, r)
    };
    let auth = if kind_tag == 2 {
        let r = take_lit(rest, " when ", ln)?;
        let (pred, r) = take_backtick(r, ln)?;
        let r = take_lit(r, " else ", ln)?;
        let (fr, r) = take_backtick(r, ln)?;
        rest = r;
        RawEventAuth::Guarded(pred.to_string(), fr.to_string())
    } else if kind_tag == 1 {
        RawEventAuth::Public
    } else {
        RawEventAuth::Internal
    };
    let (fuel_bound, alloc_bound) = if rest.is_empty() {
        (0, 0)
    } else {
        let r = take_lit(rest, " within ", ln)?;
        let (fs, r) = take_backtick(r, ln)?;
        let r = take_lit(r, " fuel and ", ln)?;
        let (as_, r) = take_backtick(r, ln)?;
        let r = take_lit(r, " bytes", ln)?;
        if !r.is_empty() {
            return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "trailing text in event header"));
        }
        let f = fs
            .parse::<u64>()
            .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid fuel_bound"))?;
        let a = as_
            .parse::<u64>()
            .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid alloc_bound"))?;
        (f, a)
    };
    *cur += 1;

    let mut choices = Vec::new();
    let mut guards = Vec::new();
    let mut part_calls = Vec::new();
    let mut transitions = Vec::new();
    let mut emits = Vec::new();
    let mut reply_s = None;
    let mut reply_ln = ln;

    while *cur < lines.len() && lines[*cur].starts_with("  - ") {
        let sln = (*cur + 1) as u32;
        let sl = lines[*cur];
        if let Some(r) = sl.strip_prefix("  - Choose ") {
            let (var, r) = take_backtick(r, sln)?;
            let r = take_lit(r, " of type ", sln)?;
            let (ty_s, r) = take_backtick(r, sln)?;
            let r = take_lit(r, " from ", sln)?;
            let (dom_s, r) = take_backtick(r, sln)?;
            let filter_s = if let Some(after) = r.strip_prefix(" where ") {
                let (fs, end) = take_backtick(after, sln)?;
                if end != "." {
                    return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "expected `.` in T17"));
                }
                Some(fs.to_string())
            } else if r == "." {
                None
            } else {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "invalid T17"));
            };
            choices.push(RawChoice {
                var: var.to_string(),
                ty_s: ty_s.to_string(),
                dom_s: dom_s.to_string(),
                filter_s,
                ln: sln,
            });
        } else if let Some(r) = sl.strip_prefix("  - Require ") {
            let (c, r) = take_backtick(r, sln)?;
            let r = take_lit(r, "; otherwise change nothing and reply ", sln)?;
            let (fr, r) = take_backtick(r, sln)?;
            if r != "." {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "expected `.` in T16"));
            }
            guards.push((c.to_string(), fr.to_string(), sln));
        } else if let Some(r) = sl.strip_prefix("  - Invoke part ") {
            let (p, r) = take_backtick(r, sln)?;
            let r = take_lit(r, ".", sln)?;
            let (e, r) = take_backtick(r, sln)?;
            let r = take_lit(r, "(", sln)?;
            let (args_s, r) = if let Some(after) = r.strip_prefix(')') {
                ("", after)
            } else {
                let (a, after) = take_backtick(r, sln)?;
                let after = take_lit(after, ")", sln)?;
                (a, after)
            };
            if r != "." {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "expected `.` in T20"));
            }
            part_calls.push((p.to_string(), e.to_string(), args_s.to_string(), sln));
        } else if let Some(r) = sl.strip_prefix("  - Set field ") {
            let (f, r) = take_backtick(r, sln)?;
            let r = take_lit(r, " to ", sln)?;
            let (v, r) = take_backtick(r, sln)?;
            if r != "." {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "expected `.` in T18"));
            }
            transitions.push(RawTransition::Field(f.to_string(), v.to_string(), sln));
        } else if let Some(r) = sl.strip_prefix("  - Set entry ") {
            let (k, r) = take_backtick(r, sln)?;
            let r = take_lit(r, " of ", sln)?;
            let (f, r) = take_backtick(r, sln)?;
            let r = take_lit(r, " to ", sln)?;
            let (v, r) = take_backtick(r, sln)?;
            if r != "." {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "expected `.` in T19"));
            }
            transitions.push(RawTransition::Entry(
                k.to_string(),
                f.to_string(),
                v.to_string(),
                sln,
            ));
        } else if let Some(r) = sl.strip_prefix("  - Emit effect ") {
            let (ef, r) = take_backtick(r, sln)?;
            let r = take_lit(r, "(", sln)?;
            let (args_s, r) = if let Some(after) = r.strip_prefix(')') {
                ("", after)
            } else {
                let (a, after) = take_backtick(r, sln)?;
                let after = take_lit(after, ")", sln)?;
                (a, after)
            };
            if r != "." {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "expected `.` in T21"));
            }
            emits.push((ef.to_string(), args_s.to_string(), sln));
        } else if let Some(r) = sl.strip_prefix("  - Reply ") {
            let (e, r) = take_backtick(r, sln)?;
            if r != "." {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", sln, 1, "expected `.` in T22"));
            }
            reply_s = Some(e.to_string());
            reply_ln = sln;
        } else {
            return Err(ErrorSpan::new(
                "E_CNL_TEMPLATE",
                sln,
                1,
                format!("unknown event statement line: `{sl}`"),
            ));
        }
        *cur += 1;
    }

    let reply_s = reply_s.ok_or_else(|| {
        ErrorSpan::new("E_CNL_TEMPLATE", ln, 1, "event missing `  - Reply ` T22 line")
    })?;

    Ok(RawEvent {
        name: name.to_string(),
        auth,
        fuel_bound,
        alloc_bound,
        params_s: params_s.to_string(),
        choices,
        guards,
        part_calls,
        transitions,
        emits,
        reply_s,
        reply_ln,
        ln,
    })
}

fn parse_t23(line: &str, ln: u32) -> Result<(String, String, u32), ErrorSpan> {
    let rest = take_lit(line, "- Always maintain ", ln)?;
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, ": ", ln)?;
    let (expr, rest) = take_backtick(rest, ln)?;
    if rest != "." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `.` in T23"));
    }
    Ok((name.to_string(), expr.to_string(), ln))
}

fn parse_t24(line: &str, ln: u32) -> Result<(String, Vec<String>, u32), ErrorSpan> {
    let rest = take_lit(line, "- Contract ", ln)?;
    let (name, rest) = take_backtick(rest, ln)?;
    let mut rest = take_lit(rest, " requires ", ln)?;
    let mut cls = Vec::new();
    if rest == "." {
        return Ok((name.to_string(), cls, ln));
    }
    loop {
        let (cl, r) = take_backtick(rest, ln)?;
        cls.push(cl.to_string());
        if let Some(next) = r.strip_prefix("; ") {
            rest = next;
        } else if r == "." {
            break;
        } else {
            return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid T24 clauses"));
        }
    }
    Ok((name.to_string(), cls, ln))
}

fn parse_t25(line: &str, ln: u32) -> Result<(u8, String, u32), ErrorSpan> {
    let rest = take_lit(line, "- Enforces default ", ln)?;
    let (lname, rest) = take_backtick(rest, ln)?;
    let law_id = law_from_name(lname)
        .ok_or_else(|| ErrorSpan::new("E_CNL_DERIVED_TAMPER", ln, 1, "unknown law in T25"))?;
    let rest = take_lit(rest, " (", ln)?;
    let (bkt, rest) = take_backtick(rest, ln)?;
    if rest != ")." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `).` in T25"));
    }
    Ok((law_id, bkt.to_string(), ln))
}

fn parse_t26(rest: &str, ln: u32) -> Result<(u8, String, String), ErrorSpan> {
    let (lname, rest) = take_backtick(rest, ln)?;
    let law_id = law_from_name(lname)
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "unknown law in T26"))?;
    let rest = take_lit(rest, " with ", ln)?;
    let (spec_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " because ", ln)?;
    let (reason, rest) = take_quoted_reason(rest, ln)?;
    if rest != "." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `.` in T26"));
    }
    Ok((law_id, spec_s.to_string(), reason))
}

fn parse_t31_35(
    rest: &str,
    ln: u32,
) -> Result<(RelaxationKind, String, String, String), ErrorSpan> {
    let sp = rest
        .find(' ')
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "missing relaxation kind"))?;
    let kind = RelaxationKind::from_str_name(&rest[..sp])
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "unknown relaxation kind"))?;
    let rest = &rest[sp + 1..];
    let (rname, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " when ", ln)?;
    let (cond_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " because ", ln)?;
    let (reason, rest) = take_quoted_reason(rest, ln)?;
    if rest != "." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `.` in T31..T35"));
    }
    Ok((kind, rname.to_string(), cond_s.to_string(), reason))
}

struct RawScenario {
    kind: ScenarioKind,
    name: String,
    steps: Vec<(String, String)>,
    assert_s: String,
    ln: u32,
}

fn parse_t36_37(line: &str, ln: u32) -> Result<RawScenario, ErrorSpan> {
    let (kind, rest, kw) = if let Some(r) = line.strip_prefix("- Witness scenario ") {
        (ScenarioKind::Witness, r, "] expects ")
    } else if let Some(r) = line.strip_prefix("- Forbid scenario ") {
        (ScenarioKind::Forbid, r, "] forbids ")
    } else {
        return Err(ErrorSpan::new("E_CNL_TEMPLATE", ln, 1, "expected T36/T37 in Scenarios"));
    };
    let (name, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, " via [", ln)?;
    let sep_pos = rest
        .find(kw)
        .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "missing expects/forbids in T36/T37"))?;
    let steps_str = &rest[..sep_pos];
    let after = &rest[sep_pos + kw.len()..];
    let (assert_s, end) = take_backtick(after, ln)?;
    if end != "." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `.` in T36/T37"));
    }
    let mut steps = Vec::new();
    if !steps_str.is_empty() {
        for raw_step in split_top_level(steps_str, ';') {
            let st = raw_step.trim();
            let lp = st
                .find('(')
                .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "missing `(` in scenario step"))?;
            let inner = st
                .strip_suffix(')')
                .ok_or_else(|| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "missing `)` in scenario step"))?;
            steps.push((st[..lp].to_string(), inner[lp + 1..].to_string()));
        }
    }
    Ok(RawScenario {
        kind,
        name: name.to_string(),
        steps,
        assert_s: assert_s.to_string(),
        ln,
    })
}

fn parse_t28(line: &str, ln: u32) -> Result<DeployEntry, ErrorSpan> {
    let rest = take_lit(line, "- Deploy on ", ln)?;
    let (target, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, ": require ", ln)?;
    let (lims_s, rest) = take_backtick(rest, ln)?;
    let rest = take_lit(rest, "; objective ", ln)?;
    let (obj_s, rest) = take_backtick(rest, ln)?;
    if rest != "." {
        return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `.` in T28"));
    }
    let mut limits = Vec::new();
    if lims_s != "none" {
        for part in lims_s.split(", ") {
            let toks: Vec<&str> = part.split(' ').collect();
            if toks.len() != 3 {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid limit in T28"));
            }
            let op = match toks[1] {
                "<=" => CmpOp::Le,
                "<" => CmpOp::Lt,
                ">=" => CmpOp::Ge,
                ">" => CmpOp::Gt,
                "==" => CmpOp::Eq,
                _ => return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid CmpOp in T28")),
            };
            let normalized_value = toks[2]
                .parse::<u64>()
                .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid limit value in T28"))?;
            limits.push(LimitEntry {
                metric: toks[0].to_string(),
                op,
                normalized_value,
            });
        }
    }
    let objective = if obj_s == "none" {
        None
    } else {
        let toks: Vec<&str> = obj_s.split(' ').collect();
        if toks.len() != 4 && toks.len() != 7 {
            return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid objective in T28"));
        }
        let dir = match toks[0] {
            "maximize" => OptDirection::Maximize,
            "minimize" => OptDirection::Minimize,
            _ => return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid dir in T28")),
        };
        if toks[2] != "over" {
            return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "expected `over` in T28"));
        }
        let budget_fuel = if toks.len() == 7 {
            if toks[4] != "within" || toks[6] != "fuel" {
                return Err(ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid budget in T28"));
            }
            Some(
                toks[5]
                    .parse::<u64>()
                    .map_err(|_| ErrorSpan::new("E_CNL_SYNTAX", ln, 1, "invalid budget int"))?,
            )
        } else {
            None
        };
        Some(ObjectiveEntry {
            dir,
            metric: toks[1].to_string(),
            workload: toks[3].to_string(),
            budget_fuel,
        })
    };
    Ok(DeployEntry {
        target: target.to_string(),
        limits,
        objective,
    })
}

fn parse_t30_full(line: &str, ln: u32) -> Result<Vec<String>, ErrorSpan> {
    let rest = take_lit(line, "> Provenance: replies=[", ln)?;
    let close = rest
        .find("] hidden=")
        .ok_or_else(|| ErrorSpan::new("E_CNL_PROVENANCE", ln, 1, "malformed T30 provenance"))?;
    let rvs_str = &rest[..close];
    let after = &rest[close + "] hidden=".len()..];
    let (hid_s, after) = take_backtick(after, ln)?;
    let after = take_lit(after, " mode=", ln)?;
    let (mode_s, after) = take_backtick(after, ln)?;
    if after != "." {
        return Err(ErrorSpan::new("E_CNL_PROVENANCE", ln, 1, "expected `.` in T30"));
    }
    if hid_s != "0" || mode_s != "full" {
        return Err(ErrorSpan::new(
            "E_CNL_FULL_MODE",
            ln,
            1,
            "parse_cnl only accepts full mode with hidden=0",
        ));
    }
    let mut rvs = Vec::new();
    if !rvs_str.is_empty() {
        let mut r = rvs_str;
        loop {
            let (v, next) = take_backtick(r, ln)?;
            rvs.push(v.to_string());
            if let Some(rem) = next.strip_prefix(", ") {
                r = rem;
            } else if next.is_empty() {
                break;
            } else {
                return Err(ErrorSpan::new("E_CNL_PROVENANCE", ln, 1, "invalid reply list in T30"));
            }
        }
    }
    Ok(rvs)
}

// ============================================================================
// CNL Type, Param, OverrideSpec, and Infix Expression Parsers
// ============================================================================

fn parse_cnl_params(
    s: &str,
    types: &BTreeMap<String, MirType>,
    ln: u32,
) -> Result<Vec<Param>, ErrorSpan> {
    if s.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for part in split_top_level(s, ',') {
        let p = part.trim();
        let (pname, rest) = p
            .split_once(": ")
            .ok_or_else(|| ErrorSpan::new("E_CNL_PARAM", ln, 1, "expected `name: Type`"))?;
        let (is_secret, ty_s) = if let Some(after) = rest.strip_prefix("secret ") {
            (true, after)
        } else {
            (false, rest)
        };
        let ty = parse_cnl_type(ty_s, types, ln)?;
        out.push(Param {
            name: pname.to_string(),
            ty,
            is_secret,
        });
    }
    Ok(out)
}

fn parse_cnl_type(
    s: &str,
    types: &BTreeMap<String, MirType>,
    ln: u32,
) -> Result<MirType, ErrorSpan> {
    parse_cnl_type_strict(s, types)
        .map_err(|msg| ErrorSpan::new("E_CNL_TYPE", ln, 1, msg))
}

fn parse_cnl_type_strict(s: &str, types: &BTreeMap<String, MirType>) -> Result<MirType, String> {
    let s = s.trim();
    match s {
        "Bool" => return Ok(MirType::Bool),
        "U32" => return Ok(MirType::U32),
        "U64" => return Ok(MirType::U64),
        "Q16" => return Ok(MirType::Q16),
        "Bytes" => return Ok(MirType::Bytes),
        "Unit" => return Ok(MirType::Unit),
        _ => {}
    }
    if let Some((a, b)) = s.split_once("..") {
        if let (Ok(lo), Ok(hi)) = (a.parse::<u64>(), b.parse::<u64>()) {
            return Ok(MirType::Range { lo, hi });
        }
    }
    if let Some(lt) = s.find('<') {
        let inner = s.strip_suffix('>').ok_or("unclosed `<` in type")?;
        let args = split_top_level(&inner[lt + 1..], ',');
        return match (&s[..lt], args.len()) {
            ("Set", 1) => Ok(MirType::Set(Box::new(parse_cnl_type_strict(&args[0], types)?))),
            ("Map", 2) => Ok(MirType::Map(
                Box::new(parse_cnl_type_strict(&args[0], types)?),
                Box::new(parse_cnl_type_strict(&args[1], types)?),
            )),
            ("Queue", 1) => Ok(MirType::Queue(Box::new(parse_cnl_type_strict(
                &args[0], types,
            )?))),
            ("Log", 1) => Ok(MirType::Log(Box::new(parse_cnl_type_strict(&args[0], types)?))),
            ("List", 1) => Ok(MirType::List(Box::new(parse_cnl_type_strict(
                &args[0], types,
            )?))),
            ("Option", 1) => Ok(MirType::Option(Box::new(parse_cnl_type_strict(
                &args[0], types,
            )?))),
            ("History", 1) => Ok(MirType::History(Box::new(parse_cnl_type_strict(
                &args[0], types,
            )?))),
            _ => Err(format!("unknown generic type `{s}`")),
        };
    }
    if let Some(t) = types.get(s) {
        return Ok(t.clone());
    }
    if is_valid_ident(s) {
        return Ok(MirType::Opaque(s.to_string()));
    }
    Err(format!("invalid type `{s}`"))
}

fn parse_cnl_override_spec(
    s: &str,
    ectx: &CnlExprCtx<'_>,
    ln: u32,
) -> Result<OverrideSpec, ErrorSpan> {
    if s == "ephemeral_cache" {
        return Ok(OverrideSpec::EphemeralCache);
    }
    if s == "browser_local_only" {
        return Ok(OverrideSpec::BrowserLocalOnly);
    }
    if s == "silent_eviction" {
        return Ok(OverrideSpec::SilentEviction);
    }
    let lp = s
        .find('(')
        .ok_or_else(|| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid override spec"))?;
    let inner = s
        .strip_suffix(')')
        .ok_or_else(|| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "unclosed override spec"))?;
    let body = &inner[lp + 1..];
    match &s[..lp] {
        "wrapping_mod" => Ok(OverrideSpec::WrappingMod {
            bits: body
                .parse::<u32>()
                .map_err(|_| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid wrapping_mod bits"))?,
        }),
        "abs_err" => {
            let parts = split_top_level(body, ',');
            if parts.len() != 3 {
                return Err(ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "abs_err needs 3 args"));
            }
            let a = ectx.parse_expr(parts[0].trim(), &BTreeMap::new(), &BTreeMap::new(), None, ln)?;
            let b = ectx.parse_expr(
                parts[1].trim(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                Some(&a.ty),
                ln,
            )?;
            let bound = parts[2]
                .trim()
                .parse::<u64>()
                .map_err(|_| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid abs_err bound"))?;
            Ok(OverrideSpec::AbsErr {
                impl_expr: a,
                exact_expr: b,
                bound,
            })
        }
        "rel_err" => {
            let parts = split_top_level(body, ',');
            if parts.len() != 4 {
                return Err(ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "rel_err needs 4 args"));
            }
            let a = ectx.parse_expr(parts[0].trim(), &BTreeMap::new(), &BTreeMap::new(), None, ln)?;
            let b = ectx.parse_expr(
                parts[1].trim(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                Some(&a.ty),
                ln,
            )?;
            let num = parts[2]
                .trim()
                .parse::<u64>()
                .map_err(|_| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid rel_err num"))?;
            let den = parts[3]
                .trim()
                .parse::<u64>()
                .map_err(|_| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid rel_err den"))?;
            Ok(OverrideSpec::RelErr {
                impl_expr: a,
                exact_expr: b,
                num,
                den,
            })
        }
        "durable_before_reply" => {
            let ticks = body
                .strip_prefix("max_batch_ticks=")
                .and_then(|v| v.parse::<u32>().ok())
                .ok_or_else(|| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid max_batch_ticks"))?;
            Ok(OverrideSpec::DurableBeforeReply {
                max_batch_ticks: ticks,
            })
        }
        "dirty_rect" => {
            let tol = body
                .strip_prefix("pixel_tolerance=")
                .and_then(|v| v.parse::<u32>().ok())
                .ok_or_else(|| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid pixel_tolerance"))?;
            Ok(OverrideSpec::DirtyRect {
                pixel_tolerance: tol,
            })
        }
        "redacted_export" => {
            let alias = body
                .strip_prefix("via=")
                .ok_or_else(|| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid redacted_export"))?;
            Ok(OverrideSpec::RedactedExport {
                via_alias: alias.to_string(),
            })
        }
        "total_div" => {
            let dz = body
                .strip_prefix("div_zero=")
                .and_then(|v| v.parse::<i64>().ok())
                .ok_or_else(|| ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "invalid div_zero"))?;
            Ok(OverrideSpec::TotalDiv { div_zero: dz })
        }
        _ => Err(ErrorSpan::new("E_CNL_OVERRIDE", ln, 1, "unknown override spec")),
    }
}

fn split_top_level(s: &str, sep: char) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut depth_paren = 0usize;
    let mut depth_brack = 0usize;
    let mut depth_brace = 0usize;
    let mut depth_angle = 0usize;
    let mut in_str = false;
    let mut esc = false;
    for c in s.chars() {
        if in_str {
            cur.push(c);
            if esc {
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => {
                in_str = true;
                cur.push(c);
            }
            '(' => {
                depth_paren += 1;
                cur.push(c);
            }
            ')' => {
                depth_paren = depth_paren.saturating_sub(1);
                cur.push(c);
            }
            '[' => {
                depth_brack += 1;
                cur.push(c);
            }
            ']' => {
                depth_brack = depth_brack.saturating_sub(1);
                cur.push(c);
            }
            '{' => {
                depth_brace += 1;
                cur.push(c);
            }
            '}' => {
                depth_brace = depth_brace.saturating_sub(1);
                cur.push(c);
            }
            '<' => {
                depth_angle += 1;
                cur.push(c);
            }
            '>' => {
                depth_angle = depth_angle.saturating_sub(1);
                cur.push(c);
            }
            c if c == sep
                && depth_paren == 0
                && depth_brack == 0
                && depth_brace == 0
                && depth_angle == 0 =>
            {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

// ============================================================================
// CNL Expression Lexer + Precedence Parser (levels 0..=7)
// ============================================================================

struct CnlExprCtx<'a> {
    types: &'a BTreeMap<String, MirType>,
    states: &'a BTreeMap<String, MirType>,
    parts: &'a BTreeSet<String>,
    views: &'a BTreeMap<String, (Vec<Param>, MirType)>,
    use_aliases: &'a BTreeSet<String>,
    reply_ty: &'a MirType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CTok {
    Ident(String),
    Int(u64),
    Str(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Dot,
    DotDot,
    Pipe,
    Hash,
    EqEq,
    BangEq,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eof,
}

fn lex_cnl_expr(s: &str, ln: u32) -> Result<Vec<CTok>, ErrorSpan> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        if b[i] == b' ' || b[i] == b'\t' {
            i += 1;
            continue;
        }
        if b[i] == b'"' {
            i += 1;
            let mut st = String::new();
            let mut closed = false;
            while i < b.len() {
                if b[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
                st.push(b[i] as char);
                i += 1;
            }
            if !closed {
                return Err(ErrorSpan::new("E_CNL_EXPR", ln, 1, "unterminated string"));
            }
            out.push(CTok::Str(st));
            continue;
        }
        if b[i].is_ascii_alphabetic() || b[i] == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            out.push(CTok::Ident(s[start..i].to_string()));
            continue;
        }
        if b[i].is_ascii_digit() {
            let mut v = 0u64;
            while i < b.len() && b[i].is_ascii_digit() {
                v = v
                    .checked_mul(10)
                    .and_then(|x| x.checked_add(u64::from(b[i] - b'0')))
                    .ok_or_else(|| ErrorSpan::new("E_CNL_EXPR", ln, 1, "int overflow"))?;
                i += 1;
            }
            out.push(CTok::Int(v));
            continue;
        }
        let nxt = b.get(i + 1).copied();
        let (tok, adv) = match (b[i], nxt) {
            (b'.', Some(b'.')) => (CTok::DotDot, 2),
            (b'=', Some(b'=')) => (CTok::EqEq, 2),
            (b'!', Some(b'=')) => (CTok::BangEq, 2),
            (b'<', Some(b'=')) => (CTok::Le, 2),
            (b'>', Some(b'=')) => (CTok::Ge, 2),
            (b'(', _) => (CTok::LParen, 1),
            (b')', _) => (CTok::RParen, 1),
            (b'{', _) => (CTok::LBrace, 1),
            (b'}', _) => (CTok::RBrace, 1),
            (b'[', _) => (CTok::LBracket, 1),
            (b']', _) => (CTok::RBracket, 1),
            (b',', _) => (CTok::Comma, 1),
            (b':', _) => (CTok::Colon, 1),
            (b'.', _) => (CTok::Dot, 1),
            (b'|', _) => (CTok::Pipe, 1),
            (b'#', _) => (CTok::Hash, 1),
            (b'<', _) => (CTok::Lt, 1),
            (b'>', _) => (CTok::Gt, 1),
            (b'+', _) => (CTok::Plus, 1),
            (b'-', _) => (CTok::Minus, 1),
            (b'*', _) => (CTok::Star, 1),
            (b'/', _) => (CTok::Slash, 1),
            (b'%', _) => (CTok::Percent, 1),
            _ => {
                return Err(ErrorSpan::new(
                    "E_CNL_EXPR",
                    ln,
                    1,
                    format!("unexpected char `{}` in CNL expr", b[i] as char),
                ));
            }
        };
        i += adv;
        out.push(tok);
    }
    out.push(CTok::Eof);
    Ok(out)
}

impl<'a> CnlExprCtx<'a> {
    fn parse_expr(
        &self,
        s: &str,
        params: &BTreeMap<String, MirType>,
        locals: &BTreeMap<String, MirType>,
        expected: Option<&MirType>,
        ln: u32,
    ) -> Result<MirExpr, ErrorSpan> {
        let toks = lex_cnl_expr(s, ln)?;
        let mut p = CnlExprParser {
            ctx: self,
            params,
            locals,
            toks,
            idx: 0,
            ln,
        };
        let e = p.parse_expr(expected)?;
        if p.peek() != &CTok::Eof {
            return Err(ErrorSpan::new(
                "E_CNL_EXPR",
                ln,
                1,
                format!("trailing tokens in CNL expr `{s}`"),
            ));
        }
        Ok(e)
    }

    fn parse_expr_list(
        &self,
        s: &str,
        params: &BTreeMap<String, MirType>,
        locals: &BTreeMap<String, MirType>,
        expected: &[MirType],
        ln: u32,
    ) -> Result<Vec<MirExpr>, ErrorSpan> {
        if s.trim().is_empty() {
            return Ok(Vec::new());
        }
        let parts = split_top_level(s, ',');
        let mut out = Vec::with_capacity(parts.len());
        for (idx, part) in parts.iter().enumerate() {
            out.push(self.parse_expr(part, params, locals, expected.get(idx), ln)?);
        }
        Ok(out)
    }
}

struct CnlExprParser<'a> {
    ctx: &'a CnlExprCtx<'a>,
    params: &'a BTreeMap<String, MirType>,
    locals: &'a BTreeMap<String, MirType>,
    toks: Vec<CTok>,
    idx: usize,
    ln: u32,
}

impl<'a> CnlExprParser<'a> {
    fn peek(&self) -> &CTok {
        &self.toks[self.idx.min(self.toks.len() - 1)]
    }

    fn peek_n(&self, n: usize) -> &CTok {
        &self.toks[(self.idx + n).min(self.toks.len() - 1)]
    }

    fn bump(&mut self) -> CTok {
        let t = self.peek().clone();
        if self.idx + 1 < self.toks.len() {
            self.idx += 1;
        }
        t
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if matches!(self.peek(), CTok::Ident(s) if s == kw) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(), ErrorSpan> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            Err(ErrorSpan::new("E_CNL_EXPR", self.ln, 1, format!("expected `{kw}`")))
        }
    }

    fn expect(&mut self, t: CTok) -> Result<(), ErrorSpan> {
        if self.peek() == &t {
            self.bump();
            Ok(())
        } else {
            Err(ErrorSpan::new(
                "E_CNL_EXPR",
                self.ln,
                1,
                format!("expected {t:?}, found {:?}", self.peek()),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<String, ErrorSpan> {
        match self.bump() {
            CTok::Ident(s) => Ok(s),
            other => Err(ErrorSpan::new(
                "E_CNL_EXPR",
                self.ln,
                1,
                format!("expected ident, found {other:?}"),
            )),
        }
    }

    fn parse_inline_type(&mut self) -> Result<MirType, ErrorSpan> {
        if let CTok::Int(lo) = *self.peek() {
            self.bump();
            self.expect(CTok::DotDot)?;
            let hi = match self.bump() {
                CTok::Int(h) => h,
                _ => return Err(ErrorSpan::new("E_CNL_TYPE", self.ln, 1, "expected range hi")),
            };
            return Ok(MirType::Range { lo, hi });
        }
        let name = self.expect_ident()?;
        match name.as_str() {
            "Bool" => Ok(MirType::Bool),
            "U32" => Ok(MirType::U32),
            "U64" => Ok(MirType::U64),
            "Q16" => Ok(MirType::Q16),
            "Bytes" => Ok(MirType::Bytes),
            "Unit" => Ok(MirType::Unit),
            "Set" => {
                self.expect(CTok::Lt)?;
                let t = self.parse_inline_type()?;
                self.expect(CTok::Gt)?;
                Ok(MirType::Set(Box::new(t)))
            }
            "Map" => {
                self.expect(CTok::Lt)?;
                let k = self.parse_inline_type()?;
                self.expect(CTok::Comma)?;
                let v = self.parse_inline_type()?;
                self.expect(CTok::Gt)?;
                Ok(MirType::Map(Box::new(k), Box::new(v)))
            }
            "Queue" => {
                self.expect(CTok::Lt)?;
                let t = self.parse_inline_type()?;
                self.expect(CTok::Gt)?;
                Ok(MirType::Queue(Box::new(t)))
            }
            "Log" => {
                self.expect(CTok::Lt)?;
                let t = self.parse_inline_type()?;
                self.expect(CTok::Gt)?;
                Ok(MirType::Log(Box::new(t)))
            }
            "List" => {
                self.expect(CTok::Lt)?;
                let t = self.parse_inline_type()?;
                self.expect(CTok::Gt)?;
                Ok(MirType::List(Box::new(t)))
            }
            "Option" => {
                self.expect(CTok::Lt)?;
                let t = self.parse_inline_type()?;
                self.expect(CTok::Gt)?;
                Ok(MirType::Option(Box::new(t)))
            }
            "History" => {
                self.expect(CTok::Lt)?;
                let t = self.parse_inline_type()?;
                self.expect(CTok::Gt)?;
                Ok(MirType::History(Box::new(t)))
            }
            other => Ok(self
                .ctx
                .types
                .get(other)
                .cloned()
                .unwrap_or_else(|| MirType::Opaque(other.to_string()))),
        }
    }

    fn parse_expr(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        if self.eat_kw("if") {
            let c = self.parse_expr(Some(&MirType::Bool))?;
            self.expect_kw("then")?;
            let t = self.parse_expr(expected)?;
            self.expect_kw("else")?;
            let f = self.parse_expr(Some(&t.ty))?;
            let ty = t.ty.clone();
            return Ok(MirExpr::new(
                MirExprKind::If(Box::new(c), Box::new(t), Box::new(f)),
                ty,
            ));
        }
        self.parse_or(expected)
    }

    fn parse_or(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        let mut lhs = self.parse_and(expected)?;
        while self.eat_kw("or") {
            let rhs = self.parse_and(Some(&MirType::Bool))?;
            lhs = MirExpr::new(
                MirExprKind::Binary(MirBinaryOp::Or, Box::new(lhs), Box::new(rhs)),
                MirType::Bool,
            );
        }
        Ok(lhs)
    }

    fn parse_and(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        let mut lhs = self.parse_not(expected)?;
        while self.eat_kw("and") {
            let rhs = self.parse_not(Some(&MirType::Bool))?;
            lhs = MirExpr::new(
                MirExprKind::Binary(MirBinaryOp::And, Box::new(lhs), Box::new(rhs)),
                MirType::Bool,
            );
        }
        Ok(lhs)
    }

    fn parse_not(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        if self.eat_kw("not") {
            let inner = self.parse_not(Some(&MirType::Bool))?;
            return Ok(MirExpr::new(
                MirExprKind::Unary(MirUnaryOp::Not, Box::new(inner)),
                MirType::Bool,
            ));
        }
        self.parse_cmp(expected)
    }

    fn parse_cmp(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        let lhs = self.parse_add(expected)?;
        let op = match self.peek() {
            CTok::EqEq => Some(MirBinaryOp::Eq),
            CTok::BangEq => Some(MirBinaryOp::Ne),
            CTok::Lt => Some(MirBinaryOp::Lt),
            CTok::Le => Some(MirBinaryOp::Le),
            CTok::Gt => Some(MirBinaryOp::Gt),
            CTok::Ge => Some(MirBinaryOp::Ge),
            CTok::Ident(s) => match s.as_str() {
                "in" => Some(MirBinaryOp::SetIn),
                "not_in" => Some(MirBinaryOp::SetNotIn),
                "in_keys" => Some(MirBinaryOp::MapIn),
                "not_in_keys" => Some(MirBinaryOp::MapNotIn),
                "subseteq" => Some(MirBinaryOp::SetSubsetEq),
                _ => None,
            },
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let rhs_exp = match op {
                MirBinaryOp::SetIn | MirBinaryOp::SetNotIn => {
                    Some(MirType::Set(Box::new(lhs.ty.clone())))
                }
                MirBinaryOp::MapIn | MirBinaryOp::MapNotIn => None,
                _ => Some(lhs.ty.clone()),
            };
            let mut rhs = self.parse_add(rhs_exp.as_ref())?;
            let mut lhs = lhs;
            // Refine IntLit lhs type from rhs if needed (e.g. `2 not_in seen_mine_tags`)
            if matches!(lhs.kind, MirExprKind::IntLit(_)) {
                match (&op, &rhs.ty) {
                    (MirBinaryOp::SetIn | MirBinaryOp::SetNotIn, MirType::Set(et))
                        if et.is_numeric() =>
                    {
                        lhs.ty = (**et).clone();
                    }
                    (MirBinaryOp::MapIn | MirBinaryOp::MapNotIn, MirType::Map(kt, _))
                        if kt.is_numeric() =>
                    {
                        lhs.ty = (**kt).clone();
                    }
                    (_, rt) if rt.is_numeric() => {
                        lhs.ty = rt.clone();
                    }
                    _ => {}
                }
            }
            if matches!(rhs.kind, MirExprKind::IntLit(_)) && lhs.ty.is_numeric() {
                rhs.ty = lhs.ty.clone();
            }
            Ok(MirExpr::new(
                MirExprKind::Binary(op, Box::new(lhs), Box::new(rhs)),
                MirType::Bool,
            ))
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        let mut lhs = self.parse_mul(expected)?;
        loop {
            let op = match self.peek() {
                CTok::Plus => Some(MirBinaryOp::Add),
                CTok::Minus => Some(MirBinaryOp::Sub),
                CTok::Ident(s) if s == "union" => Some(MirBinaryOp::SetUnion),
                CTok::Ident(s) if s == "diff" => Some(MirBinaryOp::SetDiff),
                _ => None,
            };
            if let Some(op) = op {
                self.bump();
                let rhs = self.parse_mul(Some(&lhs.ty))?;
                let ty = lhs.ty.clone();
                lhs = MirExpr::new(MirExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), ty);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        let mut lhs = self.parse_unary(expected)?;
        loop {
            let op = match self.peek() {
                CTok::Star => Some(MirBinaryOp::Mul),
                CTok::Slash => Some(MirBinaryOp::Div),
                CTok::Percent => Some(MirBinaryOp::Rem),
                _ => None,
            };
            if let Some(op) = op {
                self.bump();
                let rhs = self.parse_unary(Some(&lhs.ty))?;
                let ty = lhs.ty.clone();
                lhs = MirExpr::new(MirExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), ty);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        if self.peek() == &CTok::Minus {
            self.bump();
            // Negative integer literal vs unary neg
            if let CTok::Int(v) = *self.peek() {
                self.bump();
                let iv = if v == (i64::MAX as u64) + 1 {
                    i64::MIN
                } else {
                    -(v as i64)
                };
                let ty = match expected {
                    Some(t) if t.is_numeric() => t.clone(),
                    _ => MirType::U32,
                };
                return Ok(MirExpr::new(MirExprKind::IntLit(iv), ty));
            }
            let inner = self.parse_unary(expected)?;
            let ty = inner.ty.clone();
            return Ok(MirExpr::new(
                MirExprKind::Unary(MirUnaryOp::Neg, Box::new(inner)),
                ty,
            ));
        }
        self.parse_postfix(expected)
    }

    fn parse_postfix(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        let mut expr = self.parse_atom(expected)?;
        loop {
            match self.peek() {
                CTok::Dot => {
                    self.bump();
                    let field = self.expect_ident()?;
                    let fty = match &expr.ty {
                        MirType::Record { fields, .. } => fields
                            .iter()
                            .find(|(k, _)| k == &field)
                            .map(|(_, t)| t.clone())
                            .unwrap_or(MirType::U32),
                        _ => expected.cloned().unwrap_or(MirType::U32),
                    };
                    expr = MirExpr::new(MirExprKind::FieldAccess(Box::new(expr), field), fty);
                }
                CTok::LBracket => {
                    self.bump();
                    let (k_exp, v_ty) = match &expr.ty {
                        MirType::Map(k, v) => (Some(k.as_ref()), (**v).clone()),
                        _ => (None, expected.cloned().unwrap_or(MirType::U32)),
                    };
                    let key = self.parse_expr(k_exp)?;
                    self.expect(CTok::RBracket)?;
                    expr = MirExpr::new(MirExprKind::MapGet(Box::new(expr), Box::new(key)), v_ty);
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_atom(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        match self.peek().clone() {
            CTok::LParen => {
                self.bump();
                let e = self.parse_expr(expected)?;
                self.expect(CTok::RParen)?;
                Ok(e)
            }
            CTok::Int(v) => {
                self.bump();
                let ty = match expected {
                    Some(t) if t.is_numeric() => t.clone(),
                    _ => MirType::U32,
                };
                Ok(MirExpr::new(MirExprKind::IntLit(v as i64), ty))
            }
            CTok::Str(s) => {
                self.bump();
                if !s.is_empty() {
                    return Err(ErrorSpan::new(
                        "E_CNL_EXPR",
                        self.ln,
                        1,
                        "non-empty bytes must use bytes_hex(\"...\") in CNL",
                    ));
                }
                Ok(MirExpr::new(MirExprKind::BytesLit(Vec::new()), MirType::Bytes))
            }
            CTok::Hash => {
                self.bump();
                let rv = self.expect_ident()?;
                let ty = if let Some(t @ MirType::Enum { variants, .. }) = expected {
                    if variants.contains(&rv) {
                        t.clone()
                    } else if let MirType::Enum { variants: rvs, .. } = self.ctx.reply_ty {
                        if rvs.contains(&rv) {
                            self.ctx.reply_ty.clone()
                        } else {
                            self.ctx
                                .types
                                .values()
                                .find(|t| matches!(t, MirType::Enum { variants, .. } if variants.contains(&rv)))
                                .cloned()
                                .unwrap_or_else(|| self.ctx.reply_ty.clone())
                        }
                    } else {
                        self.ctx.reply_ty.clone()
                    }
                } else if let MirType::Enum { variants: rvs, .. } = self.ctx.reply_ty {
                    if rvs.contains(&rv) {
                        self.ctx.reply_ty.clone()
                    } else {
                        self.ctx
                            .types
                            .values()
                            .find(|t| matches!(t, MirType::Enum { variants, .. } if variants.contains(&rv)))
                            .cloned()
                            .unwrap_or_else(|| self.ctx.reply_ty.clone())
                    }
                } else {
                    self.ctx.reply_ty.clone()
                };
                Ok(MirExpr::new(MirExprKind::ReplyVariant(rv), ty))
            }
            CTok::LBrace => self.parse_brace(expected),
            CTok::Ident(ref s) => match s.as_str() {
                "true" => {
                    self.bump();
                    Ok(MirExpr::new(MirExprKind::BoolLit(true), MirType::Bool))
                }
                "false" => {
                    self.bump();
                    Ok(MirExpr::new(MirExprKind::BoolLit(false), MirType::Bool))
                }
                "bytes_hex" if self.peek_n(1) == &CTok::LParen => {
                    self.bump();
                    self.bump();
                    let hex = match self.bump() {
                        CTok::Str(h) => h,
                        _ => return Err(ErrorSpan::new("E_CNL_EXPR", self.ln, 1, "expected hex string")),
                    };
                    self.expect(CTok::RParen)?;
                    let raw = hex_to_bytes(&hex)
                        .ok_or_else(|| ErrorSpan::new("E_CNL_EXPR", self.ln, 1, "invalid hex"))?;
                    Ok(MirExpr::new(MirExprKind::BytesLit(raw), MirType::Bytes))
                }
                "empty_set" if self.peek_n(1) == &CTok::Lt => {
                    self.bump();
                    self.bump();
                    let t = self.parse_inline_type()?;
                    self.expect(CTok::Gt)?;
                    Ok(MirExpr::new(MirExprKind::EmptySet, MirType::Set(Box::new(t))))
                }
                "empty_map" if self.peek_n(1) == &CTok::Lt => {
                    self.bump();
                    self.bump();
                    let k = self.parse_inline_type()?;
                    self.expect(CTok::Comma)?;
                    let v = self.parse_inline_type()?;
                    self.expect(CTok::Gt)?;
                    Ok(MirExpr::new(
                        MirExprKind::EmptyMap,
                        MirType::Map(Box::new(k), Box::new(v)),
                    ))
                }
                "all" if self.peek_n(1) == &CTok::Lt => {
                    self.bump();
                    self.bump();
                    let t = self.parse_inline_type()?;
                    self.expect(CTok::Gt)?;
                    Ok(MirExpr::new(MirExprKind::DomainAll, MirType::Set(Box::new(t))))
                }
                "empty_seq" if self.peek_n(1) == &CTok::Lt => {
                    self.bump();
                    self.bump();
                    let t = self.parse_inline_type()?;
                    self.expect(CTok::Gt)?;
                    Ok(MirExpr::new(MirExprKind::EmptySeq, t))
                }
                "map_without" if self.peek_n(1) == &CTok::LParen => {
                    self.bump();
                    self.bump();
                    let m = self.parse_expr(None)?;
                    self.expect(CTok::Comma)?;
                    let kt = match &m.ty {
                        MirType::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    };
                    let k = self.parse_expr(kt)?;
                    self.expect(CTok::RParen)?;
                    let ty = m.ty.clone();
                    Ok(MirExpr::new(
                        MirExprKind::MapWithout(Box::new(m), Box::new(k)),
                        ty,
                    ))
                }
                _ => self.parse_ident_or_call(expected),
            },
            other => Err(ErrorSpan::new(
                "E_CNL_EXPR",
                self.ln,
                1,
                format!("unexpected token {other:?} in CNL expr"),
            )),
        }
    }

    fn parse_ident_or_call(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        let id = self.expect_ident()?;
        // PartViewCall `p.v(args)` or PartStateRef `p.f`
        if self.ctx.parts.contains(&id) && self.peek() == &CTok::Dot {
            self.bump();
            let member = self.expect_ident()?;
            if self.peek() == &CTok::LParen {
                self.bump();
                let mut args = Vec::new();
                while self.peek() != &CTok::RParen {
                    args.push(self.parse_expr(None)?);
                    if self.peek() == &CTok::Comma {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect(CTok::RParen)?;
                let ty = expected.cloned().unwrap_or(MirType::U32);
                return Ok(MirExpr::new(MirExprKind::PartViewCall(id, member, args), ty));
            } else {
                let ty = expected.cloned().unwrap_or(MirType::U32);
                return Ok(MirExpr::new(MirExprKind::PartStateRef(id, member), ty));
            }
        }
        // Call: Builtin / ViewCall / PinnedMathCall
        if self.peek() == &CTok::LParen {
            self.bump();
            let mut args = Vec::new();
            let vparams = self.ctx.views.get(&id).map(|(ps, _)| ps.as_slice());
            let mut idx = 0usize;
            while self.peek() != &CTok::RParen {
                let exp = vparams.and_then(|ps| ps.get(idx)).map(|p| &p.ty);
                args.push(self.parse_expr(exp)?);
                idx += 1;
                if self.peek() == &CTok::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(CTok::RParen)?;
            if let Some(bid) = BuiltinId::from_str_name(&id) {
                let rty = match bid {
                    BuiltinId::Abs | BuiltinId::Min | BuiltinId::Max => {
                        args.first().map(|x| x.ty.clone()).unwrap_or(MirType::U32)
                    }
                    BuiltinId::Len => MirType::U32,
                    BuiltinId::Keys => match args.first().map(|x| &x.ty) {
                        Some(MirType::Map(k, _)) => MirType::Set(k.clone()),
                        _ => MirType::Set(Box::new(MirType::U32)),
                    },
                    BuiltinId::Contains => MirType::Bool,
                };
                return Ok(MirExpr::new(MirExprKind::BuiltinCall(bid, args), rty));
            }
            if let Some((_, rty)) = self.ctx.views.get(&id) {
                return Ok(MirExpr::new(MirExprKind::ViewCall(id, args), rty.clone()));
            }
            if self.ctx.use_aliases.contains(&id) {
                let rty = expected
                    .cloned()
                    .or_else(|| args.first().map(|x| x.ty.clone()))
                    .unwrap_or(MirType::U32);
                return Ok(MirExpr::new(MirExprKind::PinnedMathCall(id, args), rty));
            }
            return Err(ErrorSpan::new(
                "E_UNPINNED_DOMAIN_MATH",
                self.ln,
                1,
                format!("unknown call target `{id}` in CNL"),
            ));
        }
        // Var: Local > Param > State
        if let Some(t) = self.locals.get(&id) {
            return Ok(MirExpr::new(MirExprKind::LocalVar(id), t.clone()));
        }
        if let Some(t) = self.params.get(&id) {
            return Ok(MirExpr::new(MirExprKind::ParamVar(id), t.clone()));
        }
        if let Some(t) = self.ctx.states.get(&id) {
            return Ok(MirExpr::new(MirExprKind::StateVar(id), t.clone()));
        }
        Err(ErrorSpan::new(
            "E_CNL_EXPR",
            self.ln,
            1,
            format!("unknown variable `{id}` in CNL expr"),
        ))
    }

    fn parse_brace(&mut self, expected: Option<&MirType>) -> Result<MirExpr, ErrorSpan> {
        self.expect(CTok::LBrace)?;
        // RecordLit `{ k: v, ... }`
        if matches!(self.peek(), CTok::Ident(_)) && self.peek_n(1) == &CTok::Colon {
            let rec_ty = match expected {
                Some(t @ MirType::Record { .. }) => Some(t.clone()),
                _ => None,
            };
            let field_map: BTreeMap<String, MirType> = match &rec_ty {
                Some(MirType::Record { fields, .. }) => fields.iter().cloned().collect(),
                _ => BTreeMap::new(),
            };
            let mut fs = Vec::new();
            while self.peek() != &CTok::RBrace {
                let k = self.expect_ident()?;
                self.expect(CTok::Colon)?;
                let v = self.parse_expr(field_map.get(&k))?;
                fs.push((k, v));
                if self.peek() == &CTok::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(CTok::RBrace)?;
            let ty = rec_ty.unwrap_or_else(|| {
                let keys: BTreeSet<&str> = fs.iter().map(|(k, _)| k.as_str()).collect();
                self.ctx
                    .types
                    .values()
                    .find(|t| {
                        if let MirType::Record { fields, .. } = t {
                            let tkeys: BTreeSet<&str> =
                                fields.iter().map(|(k, _)| k.as_str()).collect();
                            tkeys == keys
                        } else {
                            false
                        }
                    })
                    .cloned()
                    .unwrap_or_else(|| MirType::Record {
                        name: "AnonRecord".into(),
                        fields: fs.iter().map(|(k, v)| (k.clone(), v.ty.clone())).collect(),
                    })
            });
            return Ok(MirExpr::new(MirExprKind::RecordLit(fs), ty));
        }

        // Look ahead for `|` at top level inside `{ ... }` -> SetComp
        let mut scan = self.idx;
        let mut depth = 0usize;
        let mut is_comp = false;
        while scan < self.toks.len() {
            match &self.toks[scan] {
                CTok::LBrace | CTok::LParen | CTok::LBracket => depth += 1,
                CTok::RBrace => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                CTok::RParen | CTok::RBracket => depth = depth.saturating_sub(1),
                CTok::Pipe if depth == 0 => {
                    is_comp = true;
                    break;
                }
                _ => {}
            }
            scan += 1;
        }
        if is_comp {
            // Parse binders first by saving elem tokens, then parse elem with binder locals in scope!
            let elem_start = self.idx;
            let mut elem_end = scan;
            let _ = &mut elem_end;
            self.idx = scan + 1;
            let mut binders = Vec::new();
            let mut inner_locals = self.locals.clone();
            loop {
                let bn = self.expect_ident()?;
                self.expect(CTok::Colon)?;
                let bt = self.parse_inline_type()?;
                inner_locals.insert(bn.clone(), bt.clone());
                binders.push((bn, bt));
                if self.peek() == &CTok::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect_kw("in")?;
            let src = self.parse_expr(None)?;
            let filter = if self.eat_kw("where") {
                let mut fparser = CnlExprParser {
                    ctx: self.ctx,
                    params: self.params,
                    locals: &inner_locals,
                    toks: self.toks[self.idx..].to_vec(),
                    idx: 0,
                    ln: self.ln,
                };
                let fe = fparser.parse_expr(Some(&MirType::Bool))?;
                self.idx += fparser.idx;
                Some(Box::new(fe))
            } else {
                None
            };
            self.expect(CTok::RBrace)?;
            let mut elem_toks = self.toks[elem_start..elem_end].to_vec();
            elem_toks.push(CTok::Eof);
            let mut eparser = CnlExprParser {
                ctx: self.ctx,
                params: self.params,
                locals: &inner_locals,
                toks: elem_toks,
                idx: 0,
                ln: self.ln,
            };
            let elem = eparser.parse_expr(None)?;
            let ret_ty = MirType::Set(Box::new(elem.ty.clone()));
            return Ok(MirExpr::new(
                MirExprKind::SetComp {
                    elem: Box::new(elem),
                    binders,
                    src: Box::new(src),
                    filter,
                },
                ret_ty,
            ));
        }

        // SetLit `{ e1, e2, ... }`
        let elem_exp = match expected {
            Some(MirType::Set(inner)) => Some(inner.as_ref()),
            _ => None,
        };
        let mut xs = Vec::new();
        while self.peek() != &CTok::RBrace {
            xs.push(self.parse_expr(elem_exp)?);
            if self.peek() == &CTok::Comma {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(CTok::RBrace)?;
        let ety = elem_exp
            .cloned()
            .or_else(|| xs.first().map(|x| x.ty.clone()))
            .unwrap_or(MirType::U32);
        Ok(MirExpr::new(MirExprKind::SetLit(xs), MirType::Set(Box::new(ety))))
    }
}
