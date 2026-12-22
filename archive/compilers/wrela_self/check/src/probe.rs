//! Automatic Spec-Cached `wrela probe` (Lock 2 §6.7):
//! - Keyed by `spec_digest = H("WRELA-V2-MIR\0", mir2_bytes)` (`0 ms` cache hit on unchanged specs)
//! - Bounded symbolic / SMT-style solver with clean fallback to deterministic native DST on timeout
//! - Deterministic in-memory Spec DST over `PosixDisk` crash schedules & `NetChaos` inputs
//! - Hard compile errors for: vacuous specs, dead/unreachable `on` transitions,
//!   failed inline `witness`, violated inline `forbid`, degenerate/monkey's-paw contracts,
//!   unmarked Differential Ambiguity (`y1 != y2` outside `choose`/`approx`),
//!   non-`terminal` deadlocks/stuck states, and `PosixDisk` durability violations
//! - Top 3–5 plain-English `"Surprising Allowed Behaviors"` boundary stories + `--strict` fail-closed gate.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use holw_sdk::v2::Digest128;

use crate::dossier::{
    FailureDossier, FailureKind, MinimalCounterexample, TraceStepSummary,
};
use crate::mir2::{
    eval_event_all_outcomes, eval_expr, eval_invariants, init_state, EventEntry, MirExpr,
    MirExprKind, MirMachine, MirRelaxation, MirState, MirType, MirVal, SafeLaw, ScenarioKind,
    StepOutcome,
};
use crate::wire::{digest_alg_json_field, json_escape, DEFAULT_SEED};

// ============================================================================
// Configuration & Cache
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeConfig {
    pub seed: u64,
    pub strict: bool,
    pub max_bfs_states: usize,
    pub max_bfs_depth: usize,
    pub smt_step_budget: u64,
    pub dst_rounds: usize,
    pub dst_steps_per_round: usize,
    pub cache_dir: Option<PathBuf>,
}

impl Default for ProbeConfig {
    fn default() -> Self {
        Self {
            seed: DEFAULT_SEED,
            strict: false,
            max_bfs_states: 256,
            max_bfs_depth: 8,
            smt_step_budget: 20_000,
            dst_rounds: 24,
            dst_steps_per_round: 16,
            cache_dir: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeFinding {
    pub code: String,
    pub summary: String,
    pub event: Option<String>,
    pub counterexample: MinimalCounterexample,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SurprisingBehavior {
    pub behavior_id: String,
    pub event: String,
    pub boundary_args: Vec<String>,
    pub story: String,
    pub allowed_by_annotation: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeReport {
    pub spec_digest: Digest128,
    pub ok: bool,
    pub strict: bool,
    pub cache_hit: bool,
    pub smt_fallback_to_dst: bool,
    pub states_explored: usize,
    pub dst_crash_schedules_tested: usize,
    pub elapsed_ms: u64,
    pub errors: Vec<ProbeFinding>,
    pub surprising_behaviors: Vec<SurprisingBehavior>,
    pub dossier: Option<FailureDossier>,
}

impl ProbeReport {
    pub fn render_json(&self) -> String {
        let errs: Vec<String> = self
            .errors
            .iter()
            .map(|e| {
                format!(
                    "{{\"code\":{},\"summary\":{},\"event\":{}}}",
                    json_escape(&e.code),
                    json_escape(&e.summary),
                    match &e.event {
                        Some(ev) => json_escape(ev),
                        None => "null".to_string(),
                    }
                )
            })
            .collect();
        let stories: Vec<String> = self
            .surprising_behaviors
            .iter()
            .map(|s| {
                let args: Vec<String> = s.boundary_args.iter().map(|a| json_escape(a)).collect();
                format!(
                    "{{\"behavior_id\":{},\"event\":{},\"boundary_args\":[{}],\"story\":{},\"allowed_by_annotation\":{}}}",
                    json_escape(&s.behavior_id),
                    json_escape(&s.event),
                    args.join(","),
                    json_escape(&s.story),
                    s.allowed_by_annotation
                )
            })
            .collect();
        format!(
            "{{\"schema_version\":1,\"digest_alg\":{},\"spec_digest\":{},\"ok\":{},\"strict\":{},\"cache_hit\":{},\"smt_fallback_to_dst\":{},\"states_explored\":{},\"dst_crash_schedules_tested\":{},\"elapsed_ms\":{},\"errors\":[{}],\"surprising_allowed_behaviors\":[{}]}}\n",
            json_escape(digest_alg_json_field()),
            json_escape(&self.spec_digest.to_hex()),
            self.ok,
            self.strict,
            self.cache_hit,
            self.smt_fallback_to_dst,
            self.states_explored,
            self.dst_crash_schedules_tested,
            self.elapsed_ms,
            errs.join(","),
            stories.join(","),
        )
    }

    pub fn render_prose(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "wrela probe ({}, strict={}, cache_hit={}, states={}, dst_crashes={}, {} ms): {}",
            &self.spec_digest.to_hex()[..16],
            self.strict,
            self.cache_hit,
            self.states_explored,
            self.dst_crash_schedules_tested,
            self.elapsed_ms,
            if self.ok { "PASS" } else { "FAIL" }
        ));
        if self.smt_fallback_to_dst {
            lines.push("  Note: bounded SMT budget reached; fell back cleanly to deterministic native DST.".to_string());
        }
        for err in &self.errors {
            lines.push(format!("  ERROR [{}]: {}", err.code, err.summary));
        }
        if !self.surprising_behaviors.is_empty() {
            lines.push("  Surprising Allowed Behaviors:".to_string());
            for (idx, sb) in self.surprising_behaviors.iter().enumerate() {
                let status = if sb.allowed_by_annotation {
                    "acknowledged"
                } else {
                    "unannotated"
                };
                lines.push(format!(
                    "    {}. [{} | {}] {}",
                    idx + 1,
                    sb.behavior_id,
                    status,
                    sb.story
                ));
            }
        }
        let mut out = lines.join("\n");
        out.push('\n');
        out
    }
}

/// Deterministic in-memory + optional on-disk spec-digest cache for `0 ms` unchanged-spec hits.
#[derive(Debug, Default)]
pub struct ProbeCache {
    mem: BTreeMap<(Digest128, bool, u64), ProbeReport>,
}

impl ProbeCache {
    pub fn new() -> Self {
        Self::default()
    }

    fn disk_path(dir: &Path, spec_digest: &Digest128, strict: bool, seed: u64) -> PathBuf {
        let mode = if strict { "strict" } else { "default" };
        dir.join(format!(
            "{}_{}_{:016x}.probe.cache",
            spec_digest.sha512_hex(),
            mode,
            seed
        ))
    }

    pub fn get(
        &self,
        spec_digest: &Digest128,
        cfg: &ProbeConfig,
    ) -> Option<ProbeReport> {
        if let Some(cached) = self.mem.get(&(*spec_digest, cfg.strict, cfg.seed)) {
            let mut hit = cached.clone();
            hit.cache_hit = true;
            hit.elapsed_ms = 0;
            return Some(hit);
        }
        if let Some(dir) = &cfg.cache_dir {
            let path = Self::disk_path(dir, spec_digest, cfg.strict, cfg.seed);
            if let Ok(raw) = fs::read_to_string(&path) {
                if let Some(mut rep) = decode_cache_file(&raw, spec_digest, cfg.strict) {
                    rep.cache_hit = true;
                    rep.elapsed_ms = 0;
                    return Some(rep);
                }
            }
        }
        None
    }

    pub fn put(&mut self, cfg: &ProbeConfig, report: &ProbeReport) {
        self.mem
            .insert((report.spec_digest, cfg.strict, cfg.seed), report.clone());
        if let Some(dir) = &cfg.cache_dir {
            let _ = fs::create_dir_all(dir);
            let path = Self::disk_path(dir, &report.spec_digest, cfg.strict, cfg.seed);
            let tmp = dir.join(format!(
                ".{}.tmp",
                path.file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("probe")
            ));
            let encoded = encode_cache_file(report);
            if fs::write(&tmp, encoded).is_ok() {
                let _ = fs::rename(&tmp, &path);
            }
        }
    }
}

fn encode_cache_file(r: &ProbeReport) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "WRELA-PROBE-CACHE-V1|{}|{}|{}|{}|{}|{}\n",
        r.spec_digest.to_hex(),
        u8::from(r.ok),
        u8::from(r.strict),
        u8::from(r.smt_fallback_to_dst),
        r.states_explored,
        r.dst_crash_schedules_tested,
    ));
    for e in &r.errors {
        out.push_str(&format!(
            "ERR|{}|{}|{}\n",
            e.code,
            e.event.as_deref().unwrap_or(""),
            e.summary.replace('\n', " ")
        ));
    }
    for s in &r.surprising_behaviors {
        out.push_str(&format!(
            "SURP|{}|{}|{}|{}|{}\n",
            s.behavior_id,
            s.event,
            u8::from(s.allowed_by_annotation),
            s.boundary_args.join(","),
            s.story.replace('\n', " ")
        ));
    }
    out
}

fn decode_cache_file(raw: &str, expected_digest: &Digest128, strict: bool) -> Option<ProbeReport> {
    let mut lines = raw.lines();
    let hdr = lines.next()?;
    let parts: Vec<&str> = hdr.split('|').collect();
    if parts.len() != 7 || parts[0] != "WRELA-PROBE-CACHE-V1" {
        return None;
    }
    if parts[1] != expected_digest.to_hex() {
        return None;
    }
    let ok = parts[2] == "1";
    let cached_strict = parts[3] == "1";
    if cached_strict != strict {
        return None;
    }
    let smt_fallback_to_dst = parts[4] == "1";
    let states_explored = parts[5].parse::<usize>().ok()?;
    let dst_crash_schedules_tested = parts[6].parse::<usize>().ok()?;

    let mut errors = Vec::new();
    let mut surprising_behaviors = Vec::new();
    for line in lines {
        if let Some(rest) = line.strip_prefix("ERR|") {
            let ep: Vec<&str> = rest.splitn(3, '|').collect();
            if ep.len() == 3 {
                errors.push(ProbeFinding {
                    code: ep[0].to_string(),
                    event: if ep[1].is_empty() {
                        None
                    } else {
                        Some(ep[1].to_string())
                    },
                    summary: ep[2].to_string(),
                    counterexample: MinimalCounterexample::default(),
                });
            }
        } else if let Some(rest) = line.strip_prefix("SURP|") {
            let sp: Vec<&str> = rest.splitn(5, '|').collect();
            if sp.len() == 5 {
                let boundary_args = if sp[3].is_empty() {
                    Vec::new()
                } else {
                    sp[3].split(',').map(str::to_string).collect()
                };
                surprising_behaviors.push(SurprisingBehavior {
                    behavior_id: sp[0].to_string(),
                    event: sp[1].to_string(),
                    allowed_by_annotation: sp[2] == "1",
                    boundary_args,
                    story: sp[4].to_string(),
                });
            }
        }
    }

    Some(ProbeReport {
        spec_digest: *expected_digest,
        ok,
        strict,
        cache_hit: true,
        smt_fallback_to_dst,
        states_explored,
        dst_crash_schedules_tested,
        elapsed_ms: 0,
        errors,
        surprising_behaviors,
        dossier: None,
    })
}

// ============================================================================
// SplitMix64 Deterministic PRNG (zero OS RNG)
// ============================================================================

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

// ============================================================================
// Main Entry Point: `run_probe`
// ============================================================================

pub fn run_probe(
    machine: &MirMachine,
    cfg: &ProbeConfig,
    cache: Option<&mut ProbeCache>,
) -> ProbeReport {
    let spec_digest = machine.spec_digest();
    if let Some(c) = cache.as_deref() {
        if let Some(hit) = c.get(&spec_digest, cfg) {
            return hit;
        }
    }

    let t0 = Instant::now();
    let mut errors: Vec<ProbeFinding> = Vec::new();
    let mut smt_steps_left = cfg.smt_step_budget;
    let mut smt_fallback_to_dst = false;

    // 1. Initial state & vacuity check.
    let s0 = match init_state(machine) {
        Ok(st) => st,
        Err(e) => {
            errors.push(ProbeFinding {
                code: "E_PROBE_VACUOUS".to_string(),
                summary: format!("initial state failed to evaluate: {e:?}"),
                event: None,
                counterexample: MinimalCounterexample::default(),
            });
            return finalize_probe(
                machine,
                spec_digest,
                cfg,
                false,
                0,
                0,
                t0,
                errors,
                Vec::new(),
                cache,
            );
        }
    };

    match eval_invariants(machine, &s0) {
        Ok(Some(inv)) => {
            errors.push(ProbeFinding {
                code: "E_PROBE_VACUOUS".to_string(),
                summary: format!("vacuous spec: initial state violates invariant `{inv}`"),
                event: None,
                counterexample: MinimalCounterexample {
                    bindings: state_bindings(&s0),
                    trace: Vec::new(),
                },
            });
        }
        Err(e) => {
            errors.push(ProbeFinding {
                code: "E_PROBE_VACUOUS".to_string(),
                summary: format!("vacuous spec: invariant evaluation failed on init ({e:?})"),
                event: None,
                counterexample: MinimalCounterexample::default(),
            });
        }
        Ok(None) => {}
    }

    // 2. Bounded symbolic / SMT-style reachability BFS across boundary + domain tuples.
    let mut visited: BTreeSet<MirState> = BTreeSet::new();
    let mut queue: VecDeque<(MirState, Vec<TraceStepSummary>)> = VecDeque::new();
    visited.insert(s0.clone());
    queue.push_back((s0.clone(), Vec::new()));

    let mut event_accepted_count: BTreeMap<String, usize> = BTreeMap::new();
    let mut event_distinct_outputs: BTreeMap<String, BTreeSet<(MirState, MirVal, usize)>> =
        BTreeMap::new();
    let mut event_state_changed: BTreeMap<String, bool> = BTreeMap::new();
    let mut event_emitted: BTreeMap<String, bool> = BTreeMap::new();
    let mut ambiguity_reported: BTreeSet<String> = BTreeSet::new();
    let mut deadlock_found: Option<(MirState, Vec<TraceStepSummary>)> = None;
    let mut invariant_violation_found = false;

    for ev in &machine.events {
        event_accepted_count.insert(ev.name.clone(), 0);
        event_distinct_outputs.insert(ev.name.clone(), BTreeSet::new());
        event_state_changed.insert(ev.name.clone(), false);
        event_emitted.insert(ev.name.clone(), false);
    }

    let explicit_ambig_allowed: BTreeSet<String> = machine
        .relaxations
        .iter()
        .filter_map(|rx| match rx {
            MirRelaxation::Choose { event, .. } | MirRelaxation::Approx { event, .. } => {
                Some(event.clone())
            }
            _ => None,
        })
        .collect();

    while let Some((cur_state, trace)) = queue.pop_front() {
        if smt_steps_left == 0 {
            smt_fallback_to_dst = true;
            break;
        }
        let mut any_event_succeeded_here = false;

        for ev in &machine.events {
            let arg_tuples = generate_event_arg_tuples(ev, 24);
            for args in arg_tuples {
                if smt_steps_left == 0 {
                    smt_fallback_to_dst = true;
                    break;
                }
                smt_steps_left -= 1;

                let outcomes = match eval_event_all_outcomes(machine, &cur_state, ev, &args, 8) {
                    Ok(o) => o,
                    Err(_) => continue,
                };

                // Check unmarked Differential Ambiguity (`y1 != y2` outside `choose`/`approx`).
                let accepted_outcomes: Vec<&StepOutcome> =
                    outcomes.iter().filter(|o| o.accepted).collect();
                if accepted_outcomes.len() > 1
                    && !explicit_ambig_allowed.contains(&ev.name)
                    && !ambiguity_reported.contains(&ev.name)
                {
                    let first = accepted_outcomes[0];
                    if let Some(diff) = accepted_outcomes.iter().skip(1).find(|o| {
                        o.next_state != first.next_state
                            || o.reply != first.reply
                            || o.effects != first.effects
                    }) {
                        ambiguity_reported.insert(ev.name.clone());
                        errors.push(ProbeFinding {
                            code: "E_PROBE_DIFFERENTIAL_AMBIGUITY".to_string(),
                            summary: format!(
                                "unmarked differential ambiguity in `{}`: two distinct legal outcomes ({} vs {}) without explicit `choose` or `approx`",
                                ev.name,
                                first.reply.display_compact(),
                                diff.reply.display_compact()
                            ),
                            event: Some(ev.name.clone()),
                            counterexample: MinimalCounterexample {
                                bindings: arg_bindings(ev, &args),
                                trace: trace.clone(),
                            },
                        });
                    }
                }

                for outcome in outcomes {
                    if !outcome.accepted {
                        continue;
                    }
                    any_event_succeeded_here = true;
                    *event_accepted_count.entry(ev.name.clone()).or_insert(0) += 1;
                    if outcome.next_state != cur_state {
                        event_state_changed.insert(ev.name.clone(), true);
                    }
                    if !outcome.effects.is_empty() {
                        event_emitted.insert(ev.name.clone(), true);
                    }
                    event_distinct_outputs
                        .entry(ev.name.clone())
                        .or_default()
                        .insert((
                            outcome.next_state.clone(),
                            outcome.reply.clone(),
                            outcome.effects.len(),
                        ));

                    if !invariant_violation_found {
                        if let Ok(Some(inv)) = eval_invariants(machine, &outcome.next_state) {
                            invariant_violation_found = true;
                            let mut bad_trace = trace.clone();
                            bad_trace.push(TraceStepSummary {
                                step: bad_trace.len() as u32,
                                event: ev.name.clone(),
                                args: args.iter().map(MirVal::display_compact).collect(),
                                reply: outcome.reply.display_compact(),
                            });
                            errors.push(ProbeFinding {
                                code: "E_PROBE_INVARIANT_VIOLATED".to_string(),
                                summary: format!(
                                    "invariant `{inv}` violated after event `{}`",
                                    ev.name
                                ),
                                event: Some(ev.name.clone()),
                                counterexample: MinimalCounterexample {
                                    bindings: state_bindings(&outcome.next_state),
                                    trace: bad_trace,
                                },
                            });
                        }
                    }

                    if trace.len() < cfg.max_bfs_depth
                        && visited.len() < cfg.max_bfs_states
                        && visited.insert(outcome.next_state.clone())
                    {
                        let mut next_trace = trace.clone();
                        next_trace.push(TraceStepSummary {
                            step: next_trace.len() as u32,
                            event: ev.name.clone(),
                            args: args.iter().map(MirVal::display_compact).collect(),
                            reply: outcome.reply.display_compact(),
                        });
                        queue.push_back((outcome.next_state, next_trace));
                    }
                }
            }
            if smt_fallback_to_dst {
                break;
            }
        }

        // Check non-`terminal` deadlock / stuck state.
        if !smt_fallback_to_dst
            && !machine.events.is_empty()
            && !any_event_succeeded_here
            && deadlock_found.is_none()
            && !is_declared_terminal_state(machine, &cur_state)
        {
            deadlock_found = Some((cur_state, trace));
        }
    }

    // 3. Vacuity, dead transitions, degenerate / monkey's-paw contracts, and non-terminal deadlocks.
    let total_accepts: usize = event_accepted_count.values().sum();
    if !machine.events.is_empty() && total_accepts == 0 && !smt_fallback_to_dst {
        errors.push(ProbeFinding {
            code: "E_PROBE_VACUOUS".to_string(),
            summary: "vacuous spec: zero events can succeed from any reachable state".to_string(),
            event: None,
            counterexample: MinimalCounterexample {
                bindings: state_bindings(&s0),
                trace: Vec::new(),
            },
        });
    } else if !smt_fallback_to_dst {
        for ev in &machine.events {
            let count = event_accepted_count.get(&ev.name).copied().unwrap_or(0);
            if count == 0 {
                errors.push(ProbeFinding {
                    code: "E_PROBE_DEAD_TRANSITION".to_string(),
                    summary: format!(
                        "dead/unreachable `on` transition `{}`: guard/auth never satisfied",
                        ev.name
                    ),
                    event: Some(ev.name.clone()),
                    counterexample: MinimalCounterexample::default(),
                });
            }
        }
    }

    // Degenerate / monkey's-paw check:
    // Flag contracts where all events either always return constant empty/Err or produce
    // zero state mutations and zero effects across all explored inputs when states exist.
    if !machine.events.is_empty() && !smt_fallback_to_dst {
        let all_noop = machine.events.iter().all(|ev| {
            !event_state_changed.get(&ev.name).copied().unwrap_or(false)
                && !event_emitted.get(&ev.name).copied().unwrap_or(false)
                && event_distinct_outputs
                    .get(&ev.name)
                    .is_none_or(|s| s.len() <= 1)
        });
        let has_constant_empty_reply = machine.events.iter().any(|ev| {
            matches!(ev.reply.kind, MirExprKind::EmptySeq | MirExprKind::EmptySet)
                && ev.transitions.is_empty()
                && ev.emits.is_empty()
        });
        if (all_noop && (!machine.states.is_empty() || has_constant_empty_reply))
            || has_constant_empty_reply
        {
            let deg_events: Vec<String> = machine
                .events
                .iter()
                .filter(|ev| {
                    ev.transitions.is_empty()
                        && ev.emits.is_empty()
                        && event_distinct_outputs
                            .get(&ev.name)
                            .is_none_or(|s| s.len() <= 1)
                })
                .map(|ev| ev.name.clone())
                .collect();
            errors.push(ProbeFinding {
                code: "E_PROBE_DEGENERATE_CONTRACT".to_string(),
                summary: format!(
                    "degenerate/monkey's-paw contract: events [{}] return constant empty/unchanging output with zero state/effect progress",
                    deg_events.join(", ")
                ),
                event: deg_events.first().cloned(),
                counterexample: MinimalCounterexample::default(),
            });
        }
    }

    if let Some((dead_st, dead_trace)) = deadlock_found {
        // Avoid double-reporting initial vacuity as deadlock if 0 transitions ever succeeded.
        if total_accepts > 0 {
            errors.push(ProbeFinding {
                code: "E_PROBE_DEADLOCK".to_string(),
                summary: "non-`terminal` deadlock: reached a stuck state with no enabled `on` transitions and no matching `terminal` predicate".to_string(),
                event: None,
                counterexample: MinimalCounterexample {
                    bindings: state_bindings(&dead_st),
                    trace: dead_trace,
                },
            });
        }
    }

    // 4. Inline `witness` and `forbid` scenarios (Lock 2 §6.7).
    let mut witnessed_events_args: BTreeSet<(String, Vec<String>)> = BTreeSet::new();
    for sc in &machine.scenarios {
        let mut st = s0.clone();
        let mut trace = Vec::new();
        let mut all_steps_ok = true;
        let empty = BTreeMap::new();
        let mut fuel = 100_000u64;

        for (step_idx, step) in sc.steps.iter().enumerate() {
            let ev = match machine.events.iter().find(|e| e.name == step.event) {
                Some(e) => e,
                None => {
                    all_steps_ok = false;
                    break;
                }
            };
            let mut arg_vals = Vec::with_capacity(step.args.len());
            for a in &step.args {
                match eval_expr(machine, &st, &empty, &empty, a, &mut fuel) {
                    Ok(v) => arg_vals.push(v),
                    Err(_) => {
                        all_steps_ok = false;
                        break;
                    }
                }
            }
            if !all_steps_ok {
                break;
            }
            let arg_strs: Vec<String> = arg_vals.iter().map(MirVal::display_compact).collect();
            let outcomes = eval_event_all_outcomes(machine, &st, ev, &arg_vals, 4);
            match outcomes.ok().and_then(|mut v| v.drain(..).next()) {
                Some(out) => {
                    if sc.kind == ScenarioKind::Witness && out.accepted {
                        witnessed_events_args.insert((ev.name.clone(), arg_strs.clone()));
                    }
                    trace.push(TraceStepSummary {
                        step: step_idx as u32,
                        event: ev.name.clone(),
                        args: arg_strs,
                        reply: out.reply.display_compact(),
                    });
                    st = out.next_state;
                    if sc.kind == ScenarioKind::Witness && !out.accepted {
                        all_steps_ok = false;
                    }
                }
                None => {
                    all_steps_ok = false;
                    break;
                }
            }
        }

        let pred_holds = matches!(
            eval_expr(machine, &st, &empty, &empty, &sc.predicate, &mut fuel),
            Ok(MirVal::Bool(true))
        );

        match sc.kind {
            ScenarioKind::Witness => {
                if !all_steps_ok || !pred_holds {
                    errors.push(ProbeFinding {
                        code: "E_PROBE_WITNESS_FAILED".to_string(),
                        summary: format!(
                            "inline `witness {}` failed (steps_ok={}, expect_holds={})",
                            sc.name, all_steps_ok, pred_holds
                        ),
                        event: sc.steps.last().map(|s| s.event.clone()),
                        counterexample: MinimalCounterexample {
                            bindings: state_bindings(&st),
                            trace,
                        },
                    });
                }
            }
            ScenarioKind::Forbid => {
                // Triggered either on the explicit scenario trace OR on any reachable state!
                let reachable_hit = visited.iter().find(|vst| {
                    let mut f2 = 50_000u64;
                    matches!(
                        eval_expr(machine, vst, &empty, &empty, &sc.predicate, &mut f2),
                        Ok(MirVal::Bool(true))
                    )
                });
                if pred_holds || reachable_hit.is_some() {
                    let bad_st = if pred_holds {
                        &st
                    } else {
                        reachable_hit.unwrap_or(&st)
                    };
                    errors.push(ProbeFinding {
                        code: "E_PROBE_FORBID_VIOLATED".to_string(),
                        summary: format!(
                            "inline `forbid {}` triggered: forbidden predicate became true",
                            sc.name
                        ),
                        event: sc.steps.last().map(|s| s.event.clone()),
                        counterexample: MinimalCounterexample {
                            bindings: state_bindings(bad_st),
                            trace,
                        },
                    });
                }
            }
        }
    }

    // 5. Native deterministic Spec DST over `PosixDisk` crash schedules & `NetChaos` inputs.
    let dst_crashes = run_native_spec_dst(machine, &s0, cfg, &mut errors);

    // 6. Surface top 3–5 plain-English "Surprising Allowed Behaviors" boundary stories.
    let surprising = discover_surprising_behaviors(machine, &s0, &witnessed_events_args);

    // 7. `--strict` gate: fail closed on any unannotated / unwitnessed surprising behavior!
    if cfg.strict {
        for sb in &surprising {
            if !sb.allowed_by_annotation {
                errors.push(ProbeFinding {
                    code: "E_PROBE_STRICT_SURPRISING_BEHAVIOR".to_string(),
                    summary: format!(
                        "--strict rejected unannotated surprising behavior `{}`: {}",
                        sb.behavior_id, sb.story
                    ),
                    event: Some(sb.event.clone()),
                    counterexample: MinimalCounterexample {
                        bindings: vec![("behavior_id".to_string(), sb.behavior_id.clone())],
                        trace: Vec::new(),
                    },
                });
            }
        }
    }

    finalize_probe(
        machine,
        spec_digest,
        cfg,
        smt_fallback_to_dst,
        visited.len(),
        dst_crashes,
        t0,
        errors,
        surprising,
        cache,
    )
}

#[allow(clippy::too_many_arguments)]
fn finalize_probe(
    machine: &MirMachine,
    spec_digest: Digest128,
    cfg: &ProbeConfig,
    smt_fallback_to_dst: bool,
    states_explored: usize,
    dst_crash_schedules_tested: usize,
    t0: Instant,
    errors: Vec<ProbeFinding>,
    surprising_behaviors: Vec<SurprisingBehavior>,
    cache: Option<&mut ProbeCache>,
) -> ProbeReport {
    let ok = errors.is_empty();
    let dossier = if let Some(first) = errors.first() {
        let kind = if first.code == "E_PROBE_DEGENERATE_CONTRACT" {
            FailureKind::DegenerateSpecWarning {
                degenerate_events: errors
                    .iter()
                    .filter_map(|e| e.event.clone())
                    .take(6)
                    .collect(),
                reason: first.summary.clone(),
            }
        } else {
            FailureKind::UnsatisfiableSpec {
                conflicting_clauses: errors
                    .iter()
                    .map(|e| format!("{}: {}", e.code, e.summary))
                    .take(6)
                    .collect(),
            }
        };
        let mut d = FailureDossier::new("check", &first.code, kind, &first.summary);
        d.minimal_counterexample = first.counterexample.clone();
        d.expected = "non-vacuous, deadlock-free, unambiguous spec passing all witnesses/forbids"
            .to_string();
        d.actual = first.summary.clone();
        d.repro_cmd = format!(
            "wrela probe {} --seed 0x{:016x}{} --json",
            machine.name,
            cfg.seed,
            if cfg.strict { " --strict" } else { "" }
        );
        Some(d)
    } else {
        None
    };

    let report = ProbeReport {
        spec_digest,
        ok,
        strict: cfg.strict,
        cache_hit: false,
        smt_fallback_to_dst,
        states_explored,
        dst_crash_schedules_tested,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        errors,
        surprising_behaviors,
        dossier,
    };

    if let Some(c) = cache {
        c.put(cfg, &report);
    }
    report
}

// ============================================================================
// Native In-Memory Spec DST (`PosixDisk` Crash Recovery + `NetChaos` Inputs)
// ============================================================================

/// Simulates a `PosixDisk` power-loss crash: `durable` fields persist from disk,
/// while volatile fields reset to their initial values from `init_state`.
fn posix_disk_crash(machine: &MirMachine, current: &MirState, init: &MirState) -> MirState {
    let mut recovered = init.clone();
    for s in &machine.states {
        if s.durable {
            if let Some(v) = current.get(&s.name) {
                recovered.insert(s.name.clone(), v.clone());
            }
        }
    }
    recovered
}

fn run_native_spec_dst(
    machine: &MirMachine,
    init: &MirState,
    cfg: &ProbeConfig,
    errors: &mut Vec<ProbeFinding>,
) -> usize {
    if machine.events.is_empty() {
        return 0;
    }
    let mut rng = SplitMix64::new(cfg.seed);
    let mut crash_schedules_tested = 0usize;
    let durable_override = machine.has_override(SafeLaw::DurableOnAck).is_some();
    let has_durable_field = machine.states.iter().any(|s| s.durable);
    let mut durability_reported = false;

    for _round in 0..cfg.dst_rounds {
        let mut cur = init.clone();
        let mut last_ev_args: Option<(usize, Vec<MirVal>)> = None;

        for step in 0..cfg.dst_steps_per_round {
            // NetChaos: 25% chance to replay duplicate retry of previous event+args.
            let (ev_idx, args) = if step > 0 && (rng.next_u64() & 3) == 0 {
                if let Some((prev_i, prev_a)) = &last_ev_args {
                    (*prev_i, prev_a.clone())
                } else {
                    let idx = (rng.next_u64() as usize) % machine.events.len();
                    (idx, random_chaos_args(&machine.events[idx], &mut rng))
                }
            } else {
                let idx = (rng.next_u64() as usize) % machine.events.len();
                (idx, random_chaos_args(&machine.events[idx], &mut rng))
            };
            last_ev_args = Some((ev_idx, args.clone()));

            let ev = &machine.events[ev_idx];
            let outcomes = match eval_event_all_outcomes(machine, &cur, ev, &args, 2) {
                Ok(o) => o,
                Err(_) => continue,
            };
            let Some(out) = outcomes.into_iter().next() else {
                continue;
            };
            if !out.accepted {
                continue;
            }
            cur = out.next_state;

            // PosixDisk crash injection: inject power-loss after Acked/Committed replies
            // or every 4th step, and verify durable recovery preserves all invariants!
            let is_ack_reply = matches!(
                &out.reply,
                MirVal::Reply(r) if r == "Acked" || r == "Committed"
            );
            if is_ack_reply || (rng.next_u64() & 3) == 0 {
                crash_schedules_tested += 1;
                let crashed = posix_disk_crash(machine, &cur, init);
                if is_ack_reply && !durable_override && !has_durable_field && !durability_reported {
                    durability_reported = true;
                    errors.push(ProbeFinding {
                        code: "E_PROBE_DURABILITY_VIOLATION".to_string(),
                        summary: format!(
                            "PosixDisk crash after `{}` reply in `{}` lost all state: no `durable` field and no DurableOnAck override",
                            out.reply.display_compact(),
                            ev.name
                        ),
                        event: Some(ev.name.clone()),
                        counterexample: MinimalCounterexample {
                            bindings: state_bindings(&crashed),
                            trace: vec![TraceStepSummary {
                                step: step as u32,
                                event: ev.name.clone(),
                                args: args.iter().map(MirVal::display_compact).collect(),
                                reply: out.reply.display_compact(),
                            }],
                        },
                    });
                } else if let Ok(Some(inv)) = eval_invariants(machine, &crashed) {
                    if !durability_reported {
                        durability_reported = true;
                        errors.push(ProbeFinding {
                            code: "E_PROBE_DURABILITY_VIOLATION".to_string(),
                            summary: format!(
                                "PosixDisk crash-recovery state violated invariant `{inv}` after `{}`",
                                ev.name
                            ),
                            event: Some(ev.name.clone()),
                            counterexample: MinimalCounterexample {
                                bindings: state_bindings(&crashed),
                                trace: vec![TraceStepSummary {
                                    step: step as u32,
                                    event: ev.name.clone(),
                                    args: args.iter().map(MirVal::display_compact).collect(),
                                    reply: out.reply.display_compact(),
                                }],
                            },
                        });
                    }
                }
                cur = crashed;
            }
        }
    }
    crash_schedules_tested
}

// ============================================================================
// Boundary Stories: Top 3-5 "Surprising Allowed Behaviors"
// ============================================================================

fn discover_surprising_behaviors(
    machine: &MirMachine,
    init: &MirState,
    witnessed: &BTreeSet<(String, Vec<String>)>,
) -> Vec<SurprisingBehavior> {
    let allowed_ids: BTreeSet<String> = machine
        .relaxations
        .iter()
        .filter_map(|rx| match rx {
            MirRelaxation::AllowBehavior { behavior_id, .. } => Some(behavior_id.clone()),
            _ => None,
        })
        .collect();

    let mut stories: Vec<SurprisingBehavior> = Vec::new();
    let mut seen_ids: BTreeSet<String> = BTreeSet::new();

    for ev in &machine.events {
        // 1. Boundary integer probes: 0, -1, MAX_INT
        for (tag, val, desc) in [
            ("zero_input", 0i64, "zero (0)"),
            ("negative_input", -1i64, "negative (-1)"),
            ("max_int_input", i64::from(u32::MAX), "MAX_INT (4294967295)"),
        ] {
            let has_int_param = ev.params.iter().any(|p| is_int_type(&p.ty));
            if !has_int_param {
                continue;
            }
            let args: Vec<MirVal> = ev
                .params
                .iter()
                .map(|p| {
                    if is_int_type(&p.ty) {
                        clamp_boundary_for_type(val, &p.ty)
                    } else {
                        default_val_for_type(&p.ty)
                    }
                })
                .collect();
            if val < 0
                && !args.iter().any(|a| matches!(a, MirVal::Int(x) if *x < 0))
            {
                continue;
            }
            if val == i64::from(u32::MAX)
                && !args
                    .iter()
                    .any(|a| matches!(a, MirVal::Int(x) if *x >= i64::from(u32::MAX)))
            {
                continue;
            }
            if let Ok(outcomes) = eval_event_all_outcomes(machine, init, ev, &args, 1) {
                if let Some(out) = outcomes.first() {
                    if out.accepted {
                        let bid = format!("{}:{}", ev.name, tag);
                        let arg_strs: Vec<String> =
                            args.iter().map(MirVal::display_compact).collect();
                        if seen_ids.insert(bid.clone()) {
                            let is_ok = allowed_ids.contains(&bid)
                                || witnessed.contains(&(ev.name.clone(), arg_strs.clone()));
                            stories.push(SurprisingBehavior {
                                behavior_id: bid,
                                event: ev.name.clone(),
                                boundary_args: arg_strs.clone(),
                                story: format!(
                                    "`{}({})` accepts {} boundary input and replies {}",
                                    ev.name,
                                    arg_strs.join(", "),
                                    desc,
                                    out.reply.display_compact()
                                ),
                                allowed_by_annotation: is_ok,
                            });
                        }
                    }
                }
            }
        }

        // 2. Self-operation / equal arguments (`from == to`)
        if ev.params.len() >= 2 && ev.params[0].ty == ev.params[1].ty {
            let shared = sample_nonzero_val(&ev.params[0].ty);
            let mut args: Vec<MirVal> = ev
                .params
                .iter()
                .map(|p| sample_nonzero_val(&p.ty))
                .collect();
            args[0] = shared.clone();
            args[1] = shared;
            if let Ok(outcomes) = eval_event_all_outcomes(machine, init, ev, &args, 1) {
                if let Some(out) = outcomes.first() {
                    if out.accepted {
                        let bid = format!("{}:from_eq_to", ev.name);
                        let arg_strs: Vec<String> =
                            args.iter().map(MirVal::display_compact).collect();
                        if seen_ids.insert(bid.clone()) {
                            let is_ok = allowed_ids.contains(&bid)
                                || witnessed.contains(&(ev.name.clone(), arg_strs.clone()));
                            stories.push(SurprisingBehavior {
                                behavior_id: bid,
                                event: ev.name.clone(),
                                boundary_args: arg_strs.clone(),
                                story: format!(
                                    "`{}({})` allows identical `{}` == `{}` (self-operation) and replies {}",
                                    ev.name,
                                    arg_strs.join(", "),
                                    ev.params[0].name,
                                    ev.params[1].name,
                                    out.reply.display_compact()
                                ),
                                allowed_by_annotation: is_ok,
                            });
                        }
                    }
                }
            }
        }

        // 3. Duplicate back-to-back retry acceptance
        let args: Vec<MirVal> = ev
            .params
            .iter()
            .map(|p| sample_nonzero_val(&p.ty))
            .collect();
        if let Ok(o1) = eval_event_all_outcomes(machine, init, ev, &args, 1) {
            if let Some(first) = o1.first().filter(|o| o.accepted) {
                if let Ok(o2) = eval_event_all_outcomes(machine, &first.next_state, ev, &args, 1) {
                    if let Some(second) = o2.first().filter(|o| o.accepted) {
                        let bid = format!("{}:duplicate_retry", ev.name);
                        let arg_strs: Vec<String> =
                            args.iter().map(MirVal::display_compact).collect();
                        if seen_ids.insert(bid.clone()) {
                            let is_ok = allowed_ids.contains(&bid)
                                || witnessed.contains(&(ev.name.clone(), arg_strs.clone()));
                            stories.push(SurprisingBehavior {
                                behavior_id: bid,
                                event: ev.name.clone(),
                                boundary_args: arg_strs.clone(),
                                story: format!(
                                    "Retrying `{}({})` twice in a row succeeds both times (reply {}) with no duplicate-request guard",
                                    ev.name,
                                    arg_strs.join(", "),
                                    second.reply.display_compact()
                                ),
                                allowed_by_annotation: is_ok,
                            });
                        }
                    }
                }
            }
        }
    }

    // Cap at top 5 deterministic stories (Lock 2 §6.7: top 3–5).
    stories.truncate(5);
    stories
}

// ============================================================================
// Helpers
// ============================================================================

fn is_declared_terminal_state(machine: &MirMachine, state: &MirState) -> bool {
    let empty = BTreeMap::new();
    for rx in &machine.relaxations {
        if let MirRelaxation::Terminal { predicate, .. } = rx {
            let mut fuel = 50_000u64;
            if matches!(
                eval_expr(machine, state, &empty, &empty, predicate, &mut fuel),
                Ok(MirVal::Bool(true))
            ) {
                return true;
            }
        }
    }
    false
}

fn is_int_type(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::U32 | MirType::U64 | MirType::Q16 | MirType::Range { .. }
    )
}

fn clamp_boundary_for_type(val: i64, ty: &MirType) -> MirVal {
    match ty {
        MirType::Range { lo, hi } => MirVal::Int(val.clamp(*lo, *hi)),
        MirType::U32 => MirVal::Int(val.clamp(0, i64::from(u32::MAX))),
        _ => MirVal::Int(val),
    }
}

fn default_val_for_type(ty: &MirType) -> MirVal {
    match ty {
        MirType::Bool => MirVal::Bool(false),
        MirType::U32 | MirType::U64 | MirType::Q16 => MirVal::Int(0),
        MirType::Range { lo, .. } => MirVal::Int(*lo),
        MirType::Bytes => MirVal::Bytes(Vec::new()),
        MirType::Unit => MirVal::Unit,
        MirType::Enum { variants, .. } => {
            MirVal::Reply(variants.first().cloned().unwrap_or_default())
        }
        MirType::Set(_) => MirVal::Set(BTreeSet::new()),
        MirType::Map(_, _) => MirVal::Map(BTreeMap::new()),
        _ => MirVal::Seq(Vec::new()),
    }
}

fn sample_nonzero_val(ty: &MirType) -> MirVal {
    match ty {
        MirType::Bool => MirVal::Bool(true),
        MirType::U32 | MirType::U64 | MirType::Q16 => MirVal::Int(1),
        MirType::Range { lo, hi } => MirVal::Int((*lo + 1).min(*hi)),
        MirType::Bytes => MirVal::Bytes(vec![b'a']),
        _ => default_val_for_type(ty),
    }
}

fn boundary_values_for_param(ty: &MirType) -> Vec<MirVal> {
    match ty {
        MirType::Bool => vec![MirVal::Bool(false), MirVal::Bool(true)],
        MirType::Range { lo, hi } => {
            let mut v = vec![*lo];
            if *lo < *hi {
                v.push(*lo + 1);
            }
            if *hi != *lo {
                v.push(*hi);
            }
            v.into_iter().map(MirVal::Int).collect()
        }
        MirType::U32 => vec![
            MirVal::Int(0),
            MirVal::Int(1),
            MirVal::Int(2),
            MirVal::Int(i64::from(u32::MAX)),
        ],
        MirType::U64 | MirType::Q16 => vec![
            MirVal::Int(0),
            MirVal::Int(1),
            MirVal::Int(-1),
            MirVal::Int(i64::MAX),
        ],
        MirType::Bytes => vec![MirVal::Bytes(Vec::new()), MirVal::Bytes(b"x".to_vec())],
        MirType::Enum { variants, .. } => variants
            .iter()
            .take(4)
            .map(|v| MirVal::Reply(v.clone()))
            .collect(),
        _ => vec![default_val_for_type(ty)],
    }
}

fn generate_event_arg_tuples(ev: &EventEntry, cap: usize) -> Vec<Vec<MirVal>> {
    if ev.params.is_empty() {
        return vec![Vec::new()];
    }
    let mut tuples: Vec<Vec<MirVal>> = vec![Vec::new()];
    for p in &ev.params {
        let vals = boundary_values_for_param(&p.ty);
        let mut next = Vec::new();
        for t in &tuples {
            for v in &vals {
                let mut t2 = t.clone();
                t2.push(v.clone());
                next.push(t2);
                if next.len() >= cap {
                    break;
                }
            }
            if next.len() >= cap {
                break;
            }
        }
        tuples = next;
    }
    tuples
}

fn random_chaos_args(ev: &EventEntry, rng: &mut SplitMix64) -> Vec<MirVal> {
    ev.params
        .iter()
        .map(|p| {
            let cands = boundary_values_for_param(&p.ty);
            if cands.is_empty() {
                default_val_for_type(&p.ty)
            } else {
                let idx = (rng.next_u64() as usize) % cands.len();
                cands[idx].clone()
            }
        })
        .collect()
}

fn state_bindings(st: &MirState) -> Vec<(String, String)> {
    st.iter()
        .take(6)
        .map(|(k, v)| (k.clone(), v.display_compact()))
        .collect()
}

fn arg_bindings(ev: &EventEntry, args: &[MirVal]) -> Vec<(String, String)> {
    ev.params
        .iter()
        .zip(args.iter())
        .take(6)
        .map(|(p, a)| (p.name.clone(), a.display_compact()))
        .collect()
}

pub fn make_bool_expr_state_eq_int(field: &str, val: i64, ty: MirType) -> MirExpr {
    MirExpr::binary(
        crate::mir2::MirBinaryOp::Eq,
        MirExpr::state_var(field, ty.clone()),
        MirExpr::int_lit(val, ty),
        MirType::Bool,
    )
}
