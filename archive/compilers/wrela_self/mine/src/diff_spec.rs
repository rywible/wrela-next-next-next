//! Op `0x02 DIFF_SPEC` (Lock 2 §6.4): `old_mir2 || new_mir2 || le32 max_depth`
//! -> distinguishing traces that genuinely replay (`ReportedTracesReplay`),
//! delete-one-clause salience candidates, and verified T29 example rows (`<= 250 ms`).

use holw_sdk::v2::DIGEST_ALG_NAME_V2;

use crate::detpar::detpar_map;
use crate::falsify::generate_candidate_calls;
use crate::json::{escape_json_str, push_u64_json};
use crate::mir2::{eval_machine_trace, mir2_digest, MirMachine, MirValue, TraceCall};
use crate::wire::{BinReader, BinWriter, MineAuthorityGate, WireError};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffSpecRequest {
    pub old_mir2: Vec<u8>,
    pub new_mir2: Vec<u8>,
    pub max_depth: u32,
}

impl DiffSpecRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(self.old_mir2.len() + self.new_mir2.len() + 16);
        w.push_bytes(&self.old_mir2);
        w.push_bytes(&self.new_mir2);
        w.push_le32(self.max_depth);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let old_mir2 = r.read_bytes()?.to_vec();
        let new_mir2 = r.read_bytes()?.to_vec();
        let max_depth = r.read_le32()?;
        r.expect_eof()?;
        Ok(Self {
            old_mir2,
            new_mir2,
            max_depth,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DistinguishingTrace {
    pub steps: Vec<String>,
    pub old_reply: String,
    pub new_reply: String,
    pub old_ok: bool,
    pub new_ok: bool,
    pub reason: String,
    pub replayed_verified: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SalienceCandidate {
    pub clause_index: u32,
    pub clause_name: String,
    pub salient: bool,
    pub witness_trace: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffSpecReport {
    pub old_digest: String,
    pub new_digest: String,
    pub distinguishing_traces: Vec<DistinguishingTrace>,
    pub salience_candidates: Vec<SalienceCandidate>,
    pub example_rows: Vec<String>,
    pub fuel_used: u64,
}

impl DiffSpecReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"old_mir_digest\":");
        escape_json_str(&self.old_digest, &mut out);
        out.push_str(",\"new_mir_digest\":");
        escape_json_str(&self.new_digest, &mut out);
        out.push_str(",\"distinguishing_traces\":[");
        for (i, dt) in self.distinguishing_traces.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"steps\":[");
            for (j, st) in dt.steps.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                escape_json_str(st, &mut out);
            }
            out.push_str("],\"old_reply\":");
            escape_json_str(&dt.old_reply, &mut out);
            out.push_str(",\"new_reply\":");
            escape_json_str(&dt.new_reply, &mut out);
            out.push_str(&format!(
                ",\"old_ok\":{},\"new_ok\":{},\"reason\":",
                dt.old_ok, dt.new_ok
            ));
            escape_json_str(&dt.reason, &mut out);
            out.push_str(&format!(",\"replayed_verified\":{}}}", dt.replayed_verified));
        }
        out.push_str("],\"salience_candidates\":[");
        for (i, sc) in self.salience_candidates.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&format!("{{\"clause_index\":{},\"clause_name\":", sc.clause_index));
            escape_json_str(&sc.clause_name, &mut out);
            out.push_str(&format!(",\"salient\":{},\"witness_trace\":", sc.salient));
            match &sc.witness_trace {
                None => out.push_str("null"),
                Some(w) => escape_json_str(w, &mut out),
            }
            out.push('}');
        }
        out.push_str("],\"example_rows\":[");
        for (i, row) in self.example_rows.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            escape_json_str(row, &mut out);
        }
        out.push_str("],\"fuel_used\":");
        push_u64_json(self.fuel_used, &mut out);
        out.push_str("}\n");
        out
    }
}

fn fmt_call(c: &TraceCall) -> String {
    let args: Vec<String> = c.args.iter().map(MirValue::display_compact).collect();
    format!("{}({})", c.event, args.join(","))
}

/// Execute `0x02 DIFF_SPEC` deterministically across `lanes` (`DetParVm` invariant).
pub fn run_diff_spec(
    req: &DiffSpecRequest,
    seed: u64,
    fuel_budget: u64,
    lanes: usize,
    gate: &mut MineAuthorityGate,
) -> Result<(DiffSpecReport, u64), WireError> {
    let old_m = MirMachine::decode(&req.old_mir2)?;
    let new_m = MirMachine::decode(&req.new_mir2)?;
    let old_digest = mir2_digest(&req.old_mir2).to_hex();
    let new_digest = mir2_digest(&req.new_mir2).to_hex();

    let depth_cap = req.max_depth.clamp(1, 4) as usize;
    let mut single_calls = generate_candidate_calls(&old_m, seed, 32);
    for c in generate_candidate_calls(&new_m, seed ^ 0x55, 32) {
        if !single_calls.contains(&c) {
            single_calls.push(c);
        }
    }

    // Build deterministic BFS trace suite up to max_depth
    let mut traces: Vec<Vec<TraceCall>> = Vec::new();
    for c in single_calls.iter().take(24) {
        traces.push(vec![c.clone()]);
    }
    if depth_cap >= 2 {
        'd2: for a in single_calls.iter().take(10) {
            for b in single_calls.iter().take(10) {
                if traces.len() >= 96 {
                    break 'd2;
                }
                traces.push(vec![a.clone(), b.clone()]);
            }
        }
    }

    let per_trace_fuel = (fuel_budget / ((traces.len() as u64).max(1) * 4)).max(2048);

    // 1. Distinguishing traces via DetParVm
    let pairs = detpar_map(&traces, lanes, |_, tr| {
        let r_old = eval_machine_trace(&old_m, tr, per_trace_fuel);
        let r_new = eval_machine_trace(&new_m, tr, per_trace_fuel);
        (r_old, r_new)
    });

    let mut fuel_used = 0u64;
    let mut distinguishing = Vec::new();
    let mut example_rows = Vec::new();

    for (idx, (r_old, r_new)) in pairs.into_iter().enumerate() {
        fuel_used = fuel_used
            .saturating_add(r_old.fuel_used)
            .saturating_add(r_new.fuel_used);

        let old_replies: Vec<String> = r_old.steps.iter().map(|s| s.reply.clone()).collect();
        let new_replies: Vec<String> = r_new.steps.iter().map(|s| s.reply.clone()).collect();
        let old_effs: Vec<_> = r_old.steps.iter().map(|s| &s.effects).collect();
        let new_effs: Vec<_> = r_new.steps.iter().map(|s| &s.effects).collect();

        let reason = if r_old.ok != r_new.ok {
            Some("invariant_or_law_status_changed")
        } else if old_replies != new_replies {
            Some("reply_changed")
        } else if old_effs != new_effs {
            Some("effects_changed")
        } else if r_old.final_state != r_new.final_state {
            Some("final_state_changed")
        } else {
            None
        };

        if let Some(rsn) = reason {
            if distinguishing.len() < 8 {
                // ReportedTracesReplay: independently replay both specs on this trace!
                let check_old = eval_machine_trace(&old_m, &traces[idx], per_trace_fuel);
                let check_new = eval_machine_trace(&new_m, &traces[idx], per_trace_fuel);
                fuel_used = fuel_used
                    .saturating_add(check_old.fuel_used)
                    .saturating_add(check_new.fuel_used);
                let check_old_replies: Vec<_> =
                    check_old.steps.iter().map(|s| &s.reply).collect();
                let check_new_replies: Vec<_> =
                    check_new.steps.iter().map(|s| &s.reply).collect();
                let check_old_effs: Vec<_> =
                    check_old.steps.iter().map(|s| &s.effects).collect();
                let check_new_effs: Vec<_> =
                    check_new.steps.iter().map(|s| &s.effects).collect();
                let verified = check_old.ok != check_new.ok
                    || check_old.final_state != check_new.final_state
                    || check_old_replies != check_new_replies
                    || check_old_effs != check_new_effs;

                distinguishing.push(DistinguishingTrace {
                    steps: traces[idx].iter().map(fmt_call).collect(),
                    old_reply: old_replies.last().cloned().unwrap_or_default(),
                    new_reply: new_replies.last().cloned().unwrap_or_default(),
                    old_ok: r_old.ok,
                    new_ok: r_new.ok,
                    reason: rsn.to_owned(),
                    replayed_verified: verified,
                });
            }
        }

        // Collect Lock 2 §2.2 T29 verified example rows for `new_m`
        if r_new.ok && example_rows.len() < 6 {
            if let Some(last) = r_new.steps.last() {
                let k = example_rows.len() + 1;
                let call_str = fmt_call(&traces[idx][traces[idx].len() - 1]);
                let eff_str = if last.effects.is_empty() {
                    "none".to_owned()
                } else {
                    last.effects
                        .iter()
                        .map(|(en, _)| en.as_str())
                        .collect::<Vec<_>>()
                        .join(",")
                };
                let delta_str = if last.state_delta.is_empty() {
                    "unchanged".to_owned()
                } else {
                    last.state_delta
                        .iter()
                        .map(|(f, v)| format!("{f}={}", v.display_compact()))
                        .collect::<Vec<_>>()
                        .join(",")
                };
                example_rows.push(format!(
                    "| `{k}` | `{call_str}` | `{}; {eff_str}` | `{delta_str}` |",
                    last.reply
                ));
            }
        }
    }

    // 2. Delete-one-clause salience candidates over `new_m.invariants` and event guards
    let mut salience_candidates = Vec::new();
    let mut clause_idx = 0u32;

    for (inv_i, inv) in new_m.invariants.iter().enumerate() {
        let mut ablated = new_m.clone();
        ablated.invariants.remove(inv_i);
        let mut witness = None;
        for tr in traces.iter().take(48) {
            let r_base = eval_machine_trace(&new_m, tr, per_trace_fuel);
            let r_abl = eval_machine_trace(&ablated, tr, per_trace_fuel);
            fuel_used = fuel_used
                .saturating_add(r_base.fuel_used)
                .saturating_add(r_abl.fuel_used);
            if r_base.ok != r_abl.ok {
                witness = Some(tr.iter().map(fmt_call).collect::<Vec<_>>().join("; "));
                break;
            }
        }
        salience_candidates.push(SalienceCandidate {
            clause_index: clause_idx,
            clause_name: format!("invariant:{}", inv.name),
            salient: witness.is_some(),
            witness_trace: witness,
        });
        clause_idx += 1;
    }

    for (ev_i, ev) in new_m.events.iter().enumerate() {
        for g_i in 0..ev.guards.len() {
            let mut ablated = new_m.clone();
            ablated.events[ev_i].guards.remove(g_i);
            let mut witness = None;
            for tr in traces.iter().take(48) {
                let r_base = eval_machine_trace(&new_m, tr, per_trace_fuel);
                let r_abl = eval_machine_trace(&ablated, tr, per_trace_fuel);
                fuel_used = fuel_used
                    .saturating_add(r_base.fuel_used)
                    .saturating_add(r_abl.fuel_used);
                let b_rep = r_base.steps.last().map(|s| &s.reply);
                let a_rep = r_abl.steps.last().map(|s| &s.reply);
                if b_rep != a_rep || r_base.final_state != r_abl.final_state {
                    witness = Some(tr.iter().map(fmt_call).collect::<Vec<_>>().join("; "));
                    break;
                }
            }
            salience_candidates.push(SalienceCandidate {
                clause_index: clause_idx,
                clause_name: format!("guard:{}#{g_i}", ev.name),
                salient: witness.is_some(),
                witness_trace: witness,
            });
            clause_idx += 1;
        }
    }

    let report = DiffSpecReport {
        old_digest,
        new_digest,
        distinguishing_traces: distinguishing,
        salience_candidates,
        example_rows,
        fuel_used,
    };
    gate.emit_json(1, &report.to_json())?;
    Ok((report, fuel_used))
}
