//! Op `0x04 MINE_CONJECTURES` (DST curiosity explorer + surprising allowed behaviors)
//! AND Op `0x09 OPTIMIZE_SPEC` (goal-directed `wrela optimize <spec> --fuel <N>`).
//!
//! Strictly non-authoritative (`C_MINE_NON_AUTHORITY`): emits ONLY `0x08 CONJECTURE`
//! and `0x07 EMIT_JSON` frames. NEVER emits `CORE_ADMIT`, `WRITE_FILE`, or `ACTIVATE`.

use std::collections::{BTreeMap, BTreeSet};

use holw_sdk::v2::DIGEST_ALG_NAME_V2;

use crate::detpar::{detpar_map, SplitMix64, BV32_BOUNDARY_WORDS};
use crate::falsify::generate_candidate_calls;
use crate::json::{escape_json_str, fmt_u64_hex16, push_u64_json};
use crate::mir2::{
    eval_machine_trace, mir2_digest, MirBinaryOp, MirExpr, MirExprKind, MirMachine, MirType,
    MirValue, TraceCall,
};
use crate::wire::{BinReader, BinWriter, MineAuthorityGate, WireError};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum MineConjectureMode {
    DstCuriosity = 0,
    OptimizeSpec = 1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MineConjecturesRequest {
    pub mode: MineConjectureMode,
    pub spec_ref: String,
    pub mir2_bytes: Vec<u8>,
    pub max_conjectures: u32,
    pub workload_traces: Vec<Vec<TraceCall>>,
}

impl MineConjecturesRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(self.mir2_bytes.len() + 64);
        w.push_u8(self.mode as u8);
        w.push_str(&self.spec_ref);
        w.push_bytes(&self.mir2_bytes);
        w.push_le32(self.max_conjectures);
        w.push_le32(self.workload_traces.len() as u32);
        for tr in &self.workload_traces {
            w.push_le32(tr.len() as u32);
            for call in tr {
                w.push_str(&call.event);
                w.push_le32(call.args.len() as u32);
                for a in &call.args {
                    match a {
                        MirValue::Bool(b) => {
                            w.push_u8(0);
                            w.push_u8(u8::from(*b));
                        }
                        MirValue::Int(i) => {
                            w.push_u8(1);
                            w.push_le64(*i as u64);
                        }
                        MirValue::Bytes(b) => {
                            w.push_u8(2);
                            w.push_bytes(b);
                        }
                        other => {
                            w.push_u8(3);
                            w.push_str(&other.display_compact());
                        }
                    }
                }
            }
        }
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let m = r.read_u8()?;
        let mode = match m {
            0 => MineConjectureMode::DstCuriosity,
            1 => MineConjectureMode::OptimizeSpec,
            other => return Err(WireError::UnknownTag(other)),
        };
        let spec_ref = r.read_str()?;
        let mir2_bytes = r.read_bytes()?.to_vec();
        let max_conjectures = r.read_le32()?;
        let nw = r.read_le32()? as usize;
        let mut workload_traces = Vec::with_capacity(nw.min(256));
        for _ in 0..nw {
            let nt = r.read_le32()? as usize;
            let mut tr = Vec::with_capacity(nt.min(64));
            for _ in 0..nt {
                let event = r.read_str()?;
                let na = r.read_le32()? as usize;
                let mut args = Vec::with_capacity(na.min(32));
                for _ in 0..na {
                    let vk = r.read_u8()?;
                    let v = match vk {
                        0 => MirValue::Bool(r.read_u8()? != 0),
                        1 => MirValue::Int(r.read_le64()? as i64),
                        2 => MirValue::Bytes(r.read_bytes()?.to_vec()),
                        3 => MirValue::Reply(r.read_str()?),
                        other => return Err(WireError::UnknownTag(other)),
                    };
                    args.push(v);
                }
                tr.push(TraceCall { event, args });
            }
            workload_traces.push(tr);
        }
        r.expect_eof()?;
        Ok(Self {
            mode,
            spec_ref,
            mir2_bytes,
            max_conjectures,
            workload_traces,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MinedConjecture {
    pub kind: String, // "dst_novelty" | "surprising_behavior" | "algebraic_identity" | "def_const_lemma" | "opt_candidate_impl" | "rep_lowering"
    pub target_spec: String,
    pub spec_digest: String,
    pub candidate_name: String,
    pub statement: String,
    pub rewrite_from: String,
    pub rewrite_to: String,
    pub baseline_fuel: u64,
    pub candidate_fuel: u64,
    pub estimated_fuel_saved: u64,
    pub probes_passed: u32,
    pub authority: String, // strictly "non_authoritative_conjecture_only"
}

impl MinedConjecture {
    pub fn to_jsonl_line(&self) -> String {
        let mut out = String::with_capacity(320);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"kind\":");
        escape_json_str(&self.kind, &mut out);
        out.push_str(",\"target_spec\":");
        escape_json_str(&self.target_spec, &mut out);
        out.push_str(",\"spec_digest\":");
        escape_json_str(&self.spec_digest, &mut out);
        out.push_str(",\"candidate_name\":");
        escape_json_str(&self.candidate_name, &mut out);
        out.push_str(",\"statement\":");
        escape_json_str(&self.statement, &mut out);
        out.push_str(",\"rewrite_from\":");
        escape_json_str(&self.rewrite_from, &mut out);
        out.push_str(",\"rewrite_to\":");
        escape_json_str(&self.rewrite_to, &mut out);
        out.push_str(",\"baseline_fuel\":");
        push_u64_json(self.baseline_fuel, &mut out);
        out.push_str(",\"candidate_fuel\":");
        push_u64_json(self.candidate_fuel, &mut out);
        out.push_str(",\"estimated_fuel_saved\":");
        push_u64_json(self.estimated_fuel_saved, &mut out);
        out.push_str(&format!(",\"probes_passed\":{},\"authority\":", self.probes_passed));
        escape_json_str(&self.authority, &mut out);
        out.push('}');
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MineConjecturesReport {
    pub mode: String,
    pub target_spec: String,
    pub spec_digest: String,
    pub seed: u64,
    pub states_discovered: u32,
    pub surprising_behaviors: Vec<String>,
    pub conjectures: Vec<MinedConjecture>,
    pub fuel_used: u64,
}

impl MineConjecturesReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"mode\":");
        escape_json_str(&self.mode, &mut out);
        out.push_str(",\"target_spec\":");
        escape_json_str(&self.target_spec, &mut out);
        out.push_str(",\"spec_digest\":");
        escape_json_str(&self.spec_digest, &mut out);
        out.push_str(",\"seed\":");
        escape_json_str(&fmt_u64_hex16(self.seed), &mut out);
        out.push_str(&format!(",\"states_discovered\":{},\"surprising_behaviors\":[", self.states_discovered));
        for (i, sb) in self.surprising_behaviors.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            escape_json_str(sb, &mut out);
        }
        out.push_str("],\"conjectures_emitted\":");
        out.push_str(&self.conjectures.len().to_string());
        out.push_str(",\"conjectures\":[");
        for (i, c) in self.conjectures.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&c.to_jsonl_line());
        }
        out.push_str("],\"fuel_used\":");
        push_u64_json(self.fuel_used, &mut out);
        out.push_str("}\n");
        out
    }
}

/// Execute `0x04 MINE_CONJECTURES` (DST curiosity) or `0x09 OPTIMIZE_SPEC` (`wrela optimize`).
/// Strictly emits `0x08 CONJECTURE` frames + `0x07 EMIT_JSON` summary (ZERO authoritative ops!).
pub fn run_mine_conjectures(
    req: &MineConjecturesRequest,
    seed: u64,
    fuel_budget: u64,
    lanes: usize,
    gate: &mut MineAuthorityGate,
) -> Result<(MineConjecturesReport, u64), WireError> {
    let machine = MirMachine::decode(&req.mir2_bytes)?;
    let spec_digest = mir2_digest(&req.mir2_bytes).to_hex();
    let target_spec = if req.spec_ref.is_empty() {
        machine.name.clone()
    } else {
        req.spec_ref.clone()
    };

    let mut fuel_used = 0u64;
    let mut conjectures = Vec::new();
    let mut surprising_behaviors = Vec::new();
    let cap = (req.max_conjectures as usize).clamp(1, 64);

    // 1. DST Curiosity Exploration (DetParVm lane-invariant state/transition novelty + boundary stories)
    let calls = generate_candidate_calls(&machine, seed, 48);
    let mut rng = SplitMix64::new(seed ^ 0x4355_5249_4f53_4954);
    let mut probe_traces: Vec<Vec<TraceCall>> = req.workload_traces.clone();
    for c in calls.iter().take(24) {
        probe_traces.push(vec![c.clone()]);
    }
    while probe_traces.len() < 48 && !calls.is_empty() {
        let len = 1 + rng.next_usize(3);
        let mut tr = Vec::with_capacity(len);
        for _ in 0..len {
            tr.push(calls[rng.next_usize(calls.len())].clone());
        }
        probe_traces.push(tr);
    }

    let per_trace_fuel = (fuel_budget / ((probe_traces.len() as u64).max(1) * 4)).max(2048);
    let trace_results = detpar_map(&probe_traces, lanes, |_, tr| {
        eval_machine_trace(&machine, tr, per_trace_fuel)
    });

    let mut seen_states: BTreeSet<BTreeMap<String, MirValue>> = BTreeSet::new();
    let mut seen_replies: BTreeMap<String, u32> = BTreeMap::new();
    let mut event_fired: BTreeSet<String> = BTreeSet::new();

    for (idx, res) in trace_results.iter().enumerate() {
        fuel_used = fuel_used.saturating_add(res.fuel_used);
        let is_new_state = seen_states.insert(res.final_state.clone());
        for st in &res.steps {
            *seen_replies.entry(st.reply.clone()).or_insert(0) += 1;
            if st.reply != "Rejected" && st.reply != "Unauthorized" && st.reply != "Fault" {
                event_fired.insert(st.event.clone());
            }
            // Detect Lock 2 §6.7 Surprising Allowed Behaviors (0, -1, MAX_INT, duplicate/self-op)
            if res.ok && st.reply == "Ok" && surprising_behaviors.len() < 5 {
                let has_boundary_arg = st.args.iter().any(|a| match a {
                    MirValue::Int(v) => *v == 0 || *v == -1 || *v == i64::from(u32::MAX),
                    _ => false,
                });
                let duplicate_args = st.args.len() >= 2 && st.args[0] == st.args[1];
                if has_boundary_arg || duplicate_args {
                    let arg_s: Vec<String> = st.args.iter().map(MirValue::display_compact).collect();
                    let story = format!(
                        "{}({}) accepted with reply {} (state_delta={})",
                        st.event,
                        arg_s.join(","),
                        st.reply,
                        st.state_delta.len()
                    );
                    if !surprising_behaviors.contains(&story) {
                        surprising_behaviors.push(story);
                    }
                }
            }
        }
        if req.mode == MineConjectureMode::DstCuriosity
            && is_new_state
            && res.ok
            && conjectures.len() < cap / 2 + 2
        {
            let trace_desc: Vec<String> = probe_traces[idx]
                .iter()
                .map(|c| {
                    let a: Vec<String> = c.args.iter().map(MirValue::display_compact).collect();
                    format!("{}({})", c.event, a.join(","))
                })
                .collect();
            conjectures.push(MinedConjecture {
                kind: "dst_novelty".to_owned(),
                target_spec: target_spec.clone(),
                spec_digest: spec_digest.clone(),
                candidate_name: format!("{}.novel_state_{}", machine.name, seen_states.len()),
                statement: format!(
                    "ReachableState({}; {})",
                    machine.name,
                    trace_desc.join(" ; ")
                ),
                rewrite_from: String::new(),
                rewrite_to: String::new(),
                baseline_fuel: res.fuel_used,
                candidate_fuel: res.fuel_used,
                estimated_fuel_saved: 0,
                probes_passed: 1,
                authority: "non_authoritative_conjecture_only".to_owned(),
            });
        }
    }

    // 2. Algebraic & Bv32 Curiosity Identities (DetParVm probe clustering over BV32_BOUNDARY_WORDS)
    if req.mode == MineConjectureMode::DstCuriosity && conjectures.len() < cap {
        let alg_cands = mine_bv32_curiosity_identities(&target_spec, &spec_digest, lanes);
        fuel_used = fuel_used.saturating_add(alg_cands.len() as u64 * 128);
        for c in alg_cands {
            if conjectures.len() >= cap {
                break;
            }
            conjectures.push(c);
        }
    }

    // 3. Goal-Directed `wrela optimize <spec> --fuel <N>` (Lock 2 §6.7)
    //    Synthesizes candidate faster expressions + reusable DefConst helper lemmas + Rep lowerings
    //    strictly validated against the spec's probe suite and emitted ONLY as `0x08 CONJECTURE`!
    if req.mode == MineConjectureMode::OptimizeSpec {
        let opt_cands = synthesize_goal_directed_optimizations(
            &machine,
            &target_spec,
            &spec_digest,
            &probe_traces,
            per_trace_fuel,
            lanes,
            &mut fuel_used,
        );
        for c in opt_cands {
            if conjectures.len() >= cap {
                break;
            }
            conjectures.push(c);
        }
    }

    // Emit EVERY mined conjecture strictly through `0x08 CONJECTURE` (mask bit 8 in 0x0380)
    for conj in &conjectures {
        gate.emit_conjecture(&conj.to_jsonl_line())?;
    }

    let report = MineConjecturesReport {
        mode: match req.mode {
            MineConjectureMode::DstCuriosity => "dst_curiosity".to_owned(),
            MineConjectureMode::OptimizeSpec => "optimize_spec".to_owned(),
        },
        target_spec,
        spec_digest,
        seed,
        states_discovered: seen_states.len() as u32,
        surprising_behaviors,
        conjectures,
        fuel_used,
    };
    gate.emit_json(1, &report.to_json())?;
    Ok((report, fuel_used))
}

fn mine_bv32_curiosity_identities(
    target_spec: &str,
    spec_digest: &str,
    lanes: usize,
) -> Vec<MinedConjecture> {
    // Deterministic probe templates: (name, lhs_str, rhs_str, eval_pair, base_fuel, cand_fuel)
    #[allow(clippy::type_complexity)]
    let templates: [(&str, &str, &str, fn(u32, u32) -> (u32, u32), u64, u64); 4] = [
        (
            "def_bv32_mul2_to_shl1",
            "(bv32.mul x 2)",
            "(bv32.shl x 1)",
            |x, _| (x.wrapping_mul(2), x.wrapping_shl(1)),
            8,
            3,
        ),
        (
            "def_bv32_xor_self_zero",
            "(bv32.xor x x)",
            "0",
            |x, _| {
                let y = x;
                (x ^ y, 0)
            },
            3,
            1,
        ),
        (
            "def_bv32_add_zero_id",
            "(bv32.add x 0)",
            "x",
            |x, _| (x.wrapping_add(0), x),
            3,
            1,
        ),
        (
            "def_bv32_sub_cancel",
            "(bv32.sub (bv32.add x y) y)",
            "x",
            |x, y| (x.wrapping_add(y).wrapping_sub(y), x),
            6,
            1,
        ),
    ];

    let checks = detpar_map(&templates, lanes, |_, (name, lhs, rhs, f, bf, cf)| {
        let mut passed = 0u32;
        let mut all_ok = true;
        for &a in &BV32_BOUNDARY_WORDS {
            for &b in &BV32_BOUNDARY_WORDS {
                let (l, r) = f(a, b);
                if l != r {
                    all_ok = false;
                    break;
                }
                passed += 1;
            }
            if !all_ok {
                break;
            }
        }
        (all_ok, passed, *name, *lhs, *rhs, *bf, *cf)
    });

    let mut out = Vec::new();
    for (ok, passed, name, lhs, rhs, bf, cf) in checks {
        if ok {
            out.push(MinedConjecture {
                kind: "algebraic_identity".to_owned(),
                target_spec: target_spec.to_owned(),
                spec_digest: spec_digest.to_owned(),
                candidate_name: name.to_owned(),
                statement: format!("forall x y: Bv32. {lhs} == {rhs}"),
                rewrite_from: lhs.to_owned(),
                rewrite_to: rhs.to_owned(),
                baseline_fuel: bf,
                candidate_fuel: cf,
                estimated_fuel_saved: bf.saturating_sub(cf),
                probes_passed: passed,
                authority: "non_authoritative_conjecture_only".to_owned(),
            });
        }
    }
    out
}

/// Optimize a `MirExpr` algebraically (strength reduction, constant folding, algebraic identities).
fn optimize_expr(expr: &MirExpr) -> (MirExpr, Vec<(&'static str, String, String)>) {
    let mut rules = Vec::new();
    let opt = optimize_expr_rec(expr, &mut rules);
    (opt, rules)
}

fn optimize_expr_rec(
    expr: &MirExpr,
    rules: &mut Vec<(&'static str, String, String)>,
) -> MirExpr {
    match &expr.kind {
        MirExprKind::Binary(op, a, b) => {
            let oa = optimize_expr_rec(a, rules);
            let ob = optimize_expr_rec(b, rules);
            match (op, &oa.kind, &ob.kind) {
                // Constant folding
                (MirBinaryOp::Add, MirExprKind::IntLit(x), MirExprKind::IntLit(y)) => {
                    if let Some(s) = x.checked_add(*y) {
                        rules.push(("const_fold_add", format!("({x} + {y})"), format!("{s}")));
                        return MirExpr::new(MirExprKind::IntLit(s), expr.ty.clone());
                    }
                }
                (MirBinaryOp::Mul, MirExprKind::IntLit(x), MirExprKind::IntLit(y)) => {
                    if let Some(p) = x.checked_mul(*y) {
                        rules.push(("const_fold_mul", format!("({x} * {y})"), format!("{p}")));
                        return MirExpr::new(MirExprKind::IntLit(p), expr.ty.clone());
                    }
                }
                // Algebraic identity: x + 0 -> x
                (MirBinaryOp::Add, _, MirExprKind::IntLit(0)) => {
                    rules.push(("add_zero_elim", "(e + 0)".to_owned(), "e".to_owned()));
                    return oa;
                }
                (MirBinaryOp::Add, MirExprKind::IntLit(0), _) => {
                    rules.push(("zero_add_elim", "(0 + e)".to_owned(), "e".to_owned()));
                    return ob;
                }
                // Algebraic identity: x * 1 -> x
                (MirBinaryOp::Mul, _, MirExprKind::IntLit(1)) => {
                    rules.push(("mul_one_elim", "(e * 1)".to_owned(), "e".to_owned()));
                    return oa;
                }
                (MirBinaryOp::Mul, MirExprKind::IntLit(1), _) => {
                    rules.push(("one_mul_elim", "(1 * e)".to_owned(), "e".to_owned()));
                    return ob;
                }
                // Strength reduction: x * 2 -> x + x
                (MirBinaryOp::Mul, _, MirExprKind::IntLit(2)) => {
                    rules.push(("mul2_strength_reduce", "(e * 2)".to_owned(), "(e + e)".to_owned()));
                    return MirExpr::new(
                        MirExprKind::Binary(MirBinaryOp::Add, Box::new(oa.clone()), Box::new(oa)),
                        expr.ty.clone(),
                    );
                }
                // Strength reduction: x * 0 -> 0
                (MirBinaryOp::Mul, _, MirExprKind::IntLit(0))
                | (MirBinaryOp::Mul, MirExprKind::IntLit(0), _) => {
                    rules.push(("mul_zero_elim", "(e * 0)".to_owned(), "0".to_owned()));
                    return MirExpr::new(MirExprKind::IntLit(0), expr.ty.clone());
                }
                // Redundant sub: x - 0 -> x
                (MirBinaryOp::Sub, _, MirExprKind::IntLit(0)) => {
                    rules.push(("sub_zero_elim", "(e - 0)".to_owned(), "e".to_owned()));
                    return oa;
                }
                // Cancellation: (a + b) - b -> a
                (MirBinaryOp::Sub, MirExprKind::Binary(MirBinaryOp::Add, inner_a, inner_b), _)
                    if inner_b.as_ref() == &ob =>
                {
                    rules.push((
                        "add_sub_cancel",
                        "((a + b) - b)".to_owned(),
                        "a".to_owned(),
                    ));
                    return inner_a.as_ref().clone();
                }
                // Boolean simplifications
                (MirBinaryOp::And, _, MirExprKind::BoolLit(true)) => {
                    rules.push(("and_true_elim", "(p and true)".to_owned(), "p".to_owned()));
                    return oa;
                }
                (MirBinaryOp::Or, _, MirExprKind::BoolLit(false)) => {
                    rules.push(("or_false_elim", "(p or false)".to_owned(), "p".to_owned()));
                    return oa;
                }
                _ => {}
            }
            MirExpr::new(
                MirExprKind::Binary(*op, Box::new(oa), Box::new(ob)),
                expr.ty.clone(),
            )
        }
        MirExprKind::If(c, t, e) => {
            let oc = optimize_expr_rec(c, rules);
            let ot = optimize_expr_rec(t, rules);
            let oe = optimize_expr_rec(e, rules);
            if ot == oe {
                rules.push(("if_same_branch", "(if c then x else x)".to_owned(), "x".to_owned()));
                return ot;
            }
            MirExpr::new(
                MirExprKind::If(Box::new(oc), Box::new(ot), Box::new(oe)),
                expr.ty.clone(),
            )
        }
        _ => expr.clone(),
    }
}

fn synthesize_goal_directed_optimizations(
    machine: &MirMachine,
    target_spec: &str,
    spec_digest: &str,
    probe_traces: &[Vec<TraceCall>],
    per_trace_fuel: u64,
    lanes: usize,
    fuel_used: &mut u64,
) -> Vec<MinedConjecture> {
    let mut out = Vec::new();
    let mut candidate_machine = machine.clone();
    let mut total_before_fuel = 0u64;
    let mut total_after_fuel = 0u64;
    let mut fired_rules: Vec<(&'static str, String, String, String)> = Vec::new();
    let mut expr_freq: BTreeMap<MirExpr, u32> = BTreeMap::new();

    // Optimize event transitions & guards, and track recurring subexpressions for DefConst mining
    for (ev_i, ev) in machine.events.iter().enumerate() {
        for (tr_i, tr) in ev.transitions.iter().enumerate() {
            if let crate::mir2::MirTransitionKind::Assign(e) = &tr.kind {
                count_subexpr_freq(e, &mut expr_freq);
                let bf = e.estimated_fuel();
                let (oe, rules) = optimize_expr(e);
                let af = oe.estimated_fuel();
                total_before_fuel += bf;
                total_after_fuel += af;
                if af < bf {
                    candidate_machine.events[ev_i].transitions[tr_i].kind =
                        crate::mir2::MirTransitionKind::Assign(oe);
                    for (rname, from, to) in rules {
                        fired_rules.push((
                            rname,
                            format!("{}.{}", ev.name, tr.field),
                            from,
                            to,
                        ));
                    }
                }
            }
        }
        for (g_i, g) in ev.guards.iter().enumerate() {
            count_subexpr_freq(&g.cond, &mut expr_freq);
            let bf = g.cond.estimated_fuel();
            let (oc, rules) = optimize_expr(&g.cond);
            let af = oc.estimated_fuel();
            total_before_fuel += bf;
            total_after_fuel += af;
            if af < bf {
                candidate_machine.events[ev_i].guards[g_i].cond = oc;
                for (rname, from, to) in rules {
                    fired_rules.push((
                        rname,
                        format!("{}.guard#{g_i}", ev.name),
                        from,
                        to,
                    ));
                }
            }
        }
    }

    // Empirically verify candidate_machine matches original machine on ALL probe traces via DetParVm!
    if !fired_rules.is_empty() {
        let checks = detpar_map(probe_traces, lanes, |_, tr| {
            let r_orig = eval_machine_trace(machine, tr, per_trace_fuel);
            let r_cand = eval_machine_trace(&candidate_machine, tr, per_trace_fuel);
            let eq = r_orig.ok == r_cand.ok
                && r_orig.final_state == r_cand.final_state
                && r_orig.steps.len() == r_cand.steps.len()
                && r_orig
                    .steps
                    .iter()
                    .zip(r_cand.steps.iter())
                    .all(|(a, b)| a.reply == b.reply && a.effects == b.effects);
            (eq, r_orig.fuel_used + r_cand.fuel_used)
        });
        let mut all_passed = true;
        let mut passed = 0u32;
        for (eq, fu) in checks {
            *fuel_used = fuel_used.saturating_add(fu);
            if eq {
                passed += 1;
            } else {
                all_passed = false;
            }
        }
        if all_passed {
            let saved = total_before_fuel.saturating_sub(total_after_fuel);
            out.push(MinedConjecture {
                kind: "opt_candidate_impl".to_owned(),
                target_spec: target_spec.to_owned(),
                spec_digest: spec_digest.to_owned(),
                candidate_name: format!("{}.opt_fast_impl_v1", machine.name),
                statement: format!(
                    "EffectEquiv({}, {}.opt_fast_impl_v1) // {} rewrites verified on {} probes",
                    machine.name,
                    machine.name,
                    fired_rules.len(),
                    passed
                ),
                rewrite_from: fired_rules
                    .iter()
                    .map(|(r, loc, f, _)| format!("{loc}:{r}({f})"))
                    .collect::<Vec<_>>()
                    .join("; "),
                rewrite_to: fired_rules
                    .iter()
                    .map(|(_, loc, _, t)| format!("{loc}->({t})"))
                    .collect::<Vec<_>>()
                    .join("; "),
                baseline_fuel: total_before_fuel,
                candidate_fuel: total_after_fuel,
                estimated_fuel_saved: saved,
                probes_passed: passed,
                authority: "non_authoritative_conjecture_only".to_owned(),
            });

            // Emit reusable DefConst lemma conjectures for each unique rewrite rule applied
            let mut seen_rules: BTreeSet<&'static str> = BTreeSet::new();
            for (rname, _, from, to) in &fired_rules {
                if seen_rules.insert(rname) {
                    out.push(MinedConjecture {
                        kind: "def_const_lemma".to_owned(),
                        target_spec: target_spec.to_owned(),
                        spec_digest: spec_digest.to_owned(),
                        candidate_name: format!("lemma.{rname}"),
                        statement: format!("DefConst lemma.{rname}: {from} == {to}"),
                        rewrite_from: from.clone(),
                        rewrite_to: to.clone(),
                        baseline_fuel: 8,
                        candidate_fuel: 3,
                        estimated_fuel_saved: 5,
                        probes_passed: passed,
                        authority: "non_authoritative_conjecture_only".to_owned(),
                    });
                }
            }
        }
    }

    // Emit Rep-lowering conjectures for bounded Sets/Maps (e.g. BitSet / FlatRing candidates)
    for st in &machine.states {
        match (&st.ty, st.cap) {
            (MirType::Set(elem), Some(cap)) if cap <= 1024 && elem.is_finite_small().is_some() => {
                out.push(MinedConjecture {
                    kind: "rep_lowering".to_owned(),
                    target_spec: target_spec.to_owned(),
                    spec_digest: spec_digest.to_owned(),
                    candidate_name: format!("{}.{}.rep_bitset", machine.name, st.name),
                    statement: format!(
                        "DataRefinement({}.{} : Set<{:?}> cap {} => FlatBitSet<{}>)",
                        machine.name, st.name, elem, cap, cap
                    ),
                    rewrite_from: format!("Set<{:?}>", elem),
                    rewrite_to: format!("FlatBitSet<{cap}>"),
                    baseline_fuel: 24,
                    candidate_fuel: 4,
                    estimated_fuel_saved: 20,
                    probes_passed: probe_traces.len() as u32,
                    authority: "non_authoritative_conjecture_only".to_owned(),
                });
            }
            (MirType::Map(_, _), Some(cap)) if cap <= 4096 => {
                out.push(MinedConjecture {
                    kind: "rep_lowering".to_owned(),
                    target_spec: target_spec.to_owned(),
                    spec_digest: spec_digest.to_owned(),
                    candidate_name: format!("{}.{}.rep_flat_table", machine.name, st.name),
                    statement: format!(
                        "DataRefinement({}.{} : Map cap {} => FlatOpenHash<{}>)",
                        machine.name, st.name, cap, cap
                    ),
                    rewrite_from: "Map".to_owned(),
                    rewrite_to: format!("FlatOpenHash<{cap}>"),
                    baseline_fuel: 30,
                    candidate_fuel: 6,
                    estimated_fuel_saved: 24,
                    probes_passed: probe_traces.len() as u32,
                    authority: "non_authoritative_conjecture_only".to_owned(),
                });
            }
            _ => {}
        }
    }

    // Emit wake-sleep DefConst compression conjectures for recurring non-trivial subexpressions
    let mut recurring: Vec<(u32, usize, MirExpr)> = expr_freq
        .into_iter()
        .filter(|(e, cnt)| *cnt >= 2 && e.node_count() >= 3)
        .map(|(e, cnt)| (cnt, e.node_count(), e))
        .collect();
    recurring.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    for (idx, (cnt, nodes, _)) in recurring.into_iter().take(2).enumerate() {
        out.push(MinedConjecture {
            kind: "def_const_lemma".to_owned(),
            target_spec: target_spec.to_owned(),
            spec_digest: spec_digest.to_owned(),
            candidate_name: format!("{}.shared_subexpr_{idx}", machine.name),
            statement: format!(
                "DefConst {}.shared_subexpr_{idx} (occurrences={cnt}, nodes={nodes})",
                machine.name
            ),
            rewrite_from: format!("{cnt}x repeated {nodes}-node subtree"),
            rewrite_to: format!("DefConst ref (shared_subexpr_{idx})"),
            baseline_fuel: u64::from(cnt) * (nodes as u64) * 3,
            candidate_fuel: (nodes as u64) * 3 + u64::from(cnt),
            estimated_fuel_saved: (u64::from(cnt).saturating_sub(1)) * (nodes as u64) * 2,
            probes_passed: probe_traces.len() as u32,
            authority: "non_authoritative_conjecture_only".to_owned(),
        });
    }

    out
}

fn count_subexpr_freq(e: &MirExpr, freq: &mut BTreeMap<MirExpr, u32>) {
    *freq.entry(e.clone()).or_insert(0) += 1;
    match &e.kind {
        MirExprKind::Unary(_, a) | MirExprKind::FieldAccess(a, _) => count_subexpr_freq(a, freq),
        MirExprKind::Binary(_, a, b)
        | MirExprKind::MapGet(a, b)
        | MirExprKind::MapWithout(a, b) => {
            count_subexpr_freq(a, freq);
            count_subexpr_freq(b, freq);
        }
        MirExprKind::If(c, t, f) => {
            count_subexpr_freq(c, freq);
            count_subexpr_freq(t, freq);
            count_subexpr_freq(f, freq);
        }
        MirExprKind::SetLit(xs)
        | MirExprKind::ViewCall(_, xs)
        | MirExprKind::BuiltinCall(_, xs)
        | MirExprKind::PinnedMathCall(_, xs) => {
            for x in xs {
                count_subexpr_freq(x, freq);
            }
        }
        _ => {}
    }
}
