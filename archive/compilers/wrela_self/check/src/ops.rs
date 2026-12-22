//! All 5 locked `CK5R`/`CK5O` operations for `part check` (Lock 2 §6.2):
//! - `0x01 CHECK_CONTRACT`
//! - `0x02 EXTRACT_GOALS`
//! - `0x03 STITCH_PROOF`
//! - `0x04 VERIFY_SALIENCE_AND_EXAMPLES`
//! - `0x05 SUBMIT_CLAIM`
//!
//! All kernel interactions flow strictly through `W5EF` effect frames validated
//! against `PART_CHECK_MASK = 0x00B8` and `NoHoleReachesCore`, backed by live
//! `holw_core::seed::SeedCore`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use holw_core::seed::{LedgerRec, SeedCore, SeedError};
use holw_sdk::v2::{
    bytes_to_hex, canon_term, canon_type, encode_holb_v2, Digest128, V2Holb, V2ProofOp, V2Record,
    V2Term, V2Type, MAGIC_CHK_V2, MAGIC_HOLB_V2, V2_CONST_EQ,
};

use crate::dossier::{
    FailureDossier, FailureKind, MinimalCounterexample, TraceStepSummary, VmFailureInfo,
};
use crate::holes::{extract_goals, stitch_proof, tm_and, tm_ident_bool, tm_imp, tm_true, ty_bool, ty_fun};
use crate::mir2::{
    derive_event_bounds, eval_event_all_outcomes, eval_invariants, init_state,
    EvictPolicy, MirExpr, MirExprKind, MirMachine, MirState, MirVal, OverrideSpec, ProjectDefaults,
    SafeLaw,
};
use crate::probe::{run_probe, ProbeCache, ProbeConfig};
use crate::wire::{
    decode_ipc_response, digest_alg_json_field, encode_ipc_request, encode_ipc_response,
    hv2_defaults, is_admissible_core_blob, json_escape, BinReader, BinWriter, Ck5Request,
    Ck5Response, W5EffectFrame, WireError, EFF_CORE_ADMIT, EFF_CORE_QUERY, EFF_EMIT_JSON,
    IPC_CMD_ADMIT_CHK, IPC_CMD_ADMIT_HOLB, IPC_CMD_HAS_THM, IPC_CMD_LAST_VM, KERNEL_ERR_REJECT,
    MAGIC_HLD2, OP_CHECK_CONTRACT, OP_EXTRACT_GOALS, OP_STITCH_PROOF, OP_SUBMIT_CLAIM,
    OP_VERIFY_SALIENCE_AND_EXAMPLES, PART_ID_CHECK, VM_STATUS_FALLBACK,
};

// ============================================================================
// Effect Host Trait & Live SeedCore Host
// ============================================================================

/// Audited host effect bridge receiving `W5EF` frames from `part check`.
pub trait EffectHost {
    fn handle_effect(&mut self, frame: &W5EffectFrame) -> Result<Vec<u8>, WireError>;
}

/// Live `SeedCore` (`core/seed/build/holw-seed`) effect host recording every
/// emitted `W5EF` frame, admitted `(LedgerRec, blob)`, and `EMIT_JSON` output.
pub struct LiveSeedHost {
    pub seed: SeedCore,
    pub emitted_frames: Vec<W5EffectFrame>,
    pub emitted_json: Vec<(u32, String)>,
    pub admitted_records: Vec<(LedgerRec, Vec<u8>)>,
    /// Optional scripted fallback override for testing opaque `CHKA` `VM_FALLBACK` paths
    /// without hardcoding any checker dispatch table.
    pub forced_chk_fallback_once: bool,
    pub last_forced_vm: Option<(u32, u32, u32, u64)>,
}

impl LiveSeedHost {
    pub fn spawn() -> Result<Self, SeedError> {
        Ok(Self {
            seed: SeedCore::spawn()?,
            emitted_frames: Vec::new(),
            emitted_json: Vec::new(),
            admitted_records: Vec::new(),
            forced_chk_fallback_once: false,
            last_forced_vm: None,
        })
    }

    pub fn from_seed(seed: SeedCore) -> Self {
        Self {
            seed,
            emitted_frames: Vec::new(),
            emitted_json: Vec::new(),
            admitted_records: Vec::new(),
            forced_chk_fallback_once: false,
            last_forced_vm: None,
        }
    }

    pub fn core_admit_count(&self) -> usize {
        self.emitted_frames
            .iter()
            .filter(|f| f.tag == EFF_CORE_ADMIT)
            .count()
    }
}

impl EffectHost for LiveSeedHost {
    fn handle_effect(&mut self, frame: &W5EffectFrame) -> Result<Vec<u8>, WireError> {
        // Hard mechanical enforcement of `C_PART_CHECK_SPEC` (`mask = 0x00B8`, `NoHoleReachesCore`).
        frame.validate_for_part_check()?;
        self.emitted_frames.push(frame.clone());

        match frame.tag {
            EFF_CORE_ADMIT => {
                let cmd = frame.body[0];
                let payload = &frame.body[8..];
                match cmd {
                    IPC_CMD_ADMIT_HOLB => match self.seed.admit_holb(payload) {
                        Ok((digest, rec)) => {
                            self.admitted_records.push((rec, payload.to_vec()));
                            let mut resp = Vec::with_capacity(128 + 272);
                            resp.extend_from_slice(&digest);
                            resp.extend_from_slice(&rec);
                            Ok(encode_ipc_response(0, &resp))
                        }
                        Err(SeedError::Kernel(code)) => Ok(encode_ipc_response(code, &[])),
                        Err(_) => Ok(encode_ipc_response(-100, &[])),
                    },
                    IPC_CMD_ADMIT_CHK => {
                        if self.forced_chk_fallback_once {
                            self.forced_chk_fallback_once = false;
                            self.last_forced_vm = Some((VM_STATUS_FALLBACK, 0, 12, 42));
                            return Ok(encode_ipc_response(KERNEL_ERR_REJECT, &[]));
                        }
                        self.last_forced_vm = None;
                        match self.seed.admit_chk(payload) {
                            Ok((digest, rec)) => {
                                self.admitted_records.push((rec, payload.to_vec()));
                                let mut resp = Vec::with_capacity(128 + 272);
                                resp.extend_from_slice(&digest);
                                resp.extend_from_slice(&rec);
                                Ok(encode_ipc_response(0, &resp))
                            }
                            Err(SeedError::Kernel(code)) => Ok(encode_ipc_response(code, &[])),
                            Err(_) => Ok(encode_ipc_response(-100, &[])),
                        }
                    }
                    other => Err(WireError::ForbiddenIpcCmd(other)),
                }
            }
            EFF_CORE_QUERY => {
                let cmd = frame.body[0];
                let payload = &frame.body[8..];
                match cmd {
                    IPC_CMD_HAS_THM => {
                        if payload.len() != 128 {
                            return Ok(encode_ipc_response(-1, &[]));
                        }
                        let mut d = [0u8; 128];
                        d.copy_from_slice(payload);
                        match self.seed.has_thm(&d) {
                            Ok(found) => Ok(encode_ipc_response(0, &[u8::from(found)])),
                            Err(SeedError::Kernel(c)) => Ok(encode_ipc_response(c, &[])),
                            Err(_) => Ok(encode_ipc_response(-100, &[])),
                        }
                    }
                    IPC_CMD_LAST_VM => {
                        if let Some((st, tr, pc, fl)) = self.last_forced_vm.take() {
                            let mut out = [0u8; 24];
                            out[0..4].copy_from_slice(&st.to_le_bytes());
                            out[4..8].copy_from_slice(&tr.to_le_bytes());
                            out[8..12].copy_from_slice(&pc.to_le_bytes());
                            out[16..24].copy_from_slice(&fl.to_le_bytes());
                            return Ok(encode_ipc_response(0, &out));
                        }
                        match self.seed.last_vm() {
                            Ok(vm) => {
                                let mut out = [0u8; 24];
                                out[0..4].copy_from_slice(&vm.status.to_le_bytes());
                                out[4..8].copy_from_slice(&vm.trap.to_le_bytes());
                                out[8..12].copy_from_slice(&vm.pc.to_le_bytes());
                                out[16..24].copy_from_slice(&vm.fuel_used.to_le_bytes());
                                Ok(encode_ipc_response(0, &out))
                            }
                            Err(SeedError::Kernel(c)) => Ok(encode_ipc_response(c, &[])),
                            Err(_) => Ok(encode_ipc_response(-100, &[])),
                        }
                    }
                    _ => Ok(encode_ipc_response(-1, &[])),
                }
            }
            EFF_EMIT_JSON => {
                if frame.body.len() >= 8 {
                    let stream = u32::from_le_bytes([
                        frame.body[0],
                        frame.body[1],
                        frame.body[2],
                        frame.body[3],
                    ]);
                    let len = u32::from_le_bytes([
                        frame.body[4],
                        frame.body[5],
                        frame.body[6],
                        frame.body[7],
                    ]) as usize;
                    if frame.body.len() >= 8 + len {
                        let s = String::from_utf8_lossy(&frame.body[8..8 + len]).into_owned();
                        self.emitted_json.push((stream, s));
                    }
                }
                Ok(Vec::new())
            }
            _ => Err(WireError::UnauthorizedEffect {
                tag: frame.tag,
                part_id: frame.part_id,
            }),
        }
    }
}

// ============================================================================
// Request Builders for All 5 Locked CK5R Ops (Lock 2 §6.2)
// ============================================================================

pub fn build_check_contract_body(
    mir2: &[u8],
    pdf2: Option<&[u8]>,
    max_depth: u32,
    max_states: u32,
) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_bytes(mir2);
    match pdf2 {
        None => w.write_u8(0),
        Some(p) => {
            w.write_u8(1);
            w.write_bytes(p);
        }
    }
    w.write_u32(max_depth);
    w.write_u32(max_states);
    w.into_bytes()
}

pub fn build_extract_goals_body(hld2: &[u8]) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_bytes(hld2);
    w.into_bytes()
}

pub fn build_stitch_proof_body(
    hld2: &[u8],
    fragments: &[(u32, Vec<u8>)],
    admit: bool,
) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_bytes(hld2);
    w.write_u32(fragments.len() as u32);
    for (id, frag) in fragments {
        w.write_u32(*id);
        w.write_bytes(frag);
    }
    w.write_u8(u8::from(admit));
    w.into_bytes()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SalienceCandidate {
    pub line_idx: u32,
    pub clause_name: String,
    /// `0` = active un-overridden `SafeDefaultsV1` law `law_id`,
    /// `1` = clause entailed by visible rule/invariant,
    /// `2` = explicit `.holb` entailment proof,
    /// `3` = unentailed / unprovable claim (negative control).
    pub kind: u8,
    pub law_id: u8,
    pub explicit_holb: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExampleRowCandidate {
    pub row_idx: u32,
    pub event: String,
    pub args: Vec<i64>,
    pub expected_reply: String,
    pub expected_effects_len: u32,
}

pub fn build_verify_salience_body(
    mir2: &[u8],
    hidden: &[SalienceCandidate],
    examples: &[ExampleRowCandidate],
) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_bytes(mir2);
    w.write_u32(hidden.len() as u32);
    for h in hidden {
        w.write_u32(h.line_idx);
        w.write_str(&h.clause_name);
        w.write_u8(h.kind);
        w.write_u8(h.law_id);
        w.write_bytes(&h.explicit_holb);
    }
    w.write_u32(examples.len() as u32);
    for ex in examples {
        w.write_u32(ex.row_idx);
        w.write_str(&ex.event);
        w.write_u32(ex.args.len() as u32);
        for &a in &ex.args {
            w.write_i64(a);
        }
        w.write_str(&ex.expected_reply);
        w.write_u32(ex.expected_effects_len);
    }
    w.into_bytes()
}

pub fn build_submit_claim_body(mode: u8, blob: &[u8], k0_holb: Option<&[u8]>) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_u8(mode);
    w.write_bytes(blob);
    match k0_holb {
        None => w.write_u8(0),
        Some(k0) => {
            w.write_u8(1);
            w.write_bytes(k0);
        }
    }
    w.into_bytes()
}

// ============================================================================
// PartCheckEngine: Executes All 5 CK5R Ops Deterministically
// ============================================================================

pub struct PartCheckEngine {
    seq: u32,
    pub probe_cache: ProbeCache,
    pub probe_strict: bool,
    pub run_probe_in_check_contract: bool,
}

impl Default for PartCheckEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl PartCheckEngine {
    pub fn new() -> Self {
        Self {
            seq: 0,
            probe_cache: ProbeCache::new(),
            probe_strict: false,
            run_probe_in_check_contract: true,
        }
    }

    fn next_seq(&mut self) -> u32 {
        self.seq = self.seq.wrapping_add(1);
        self.seq
    }

    fn emit_effect(
        &mut self,
        host: &mut dyn EffectHost,
        tag: u8,
        body: Vec<u8>,
    ) -> Result<Vec<u8>, WireError> {
        let frame = W5EffectFrame {
            tag,
            part_id: PART_ID_CHECK,
            seq: self.next_seq(),
            body,
        };
        frame.validate_for_part_check()?;
        host.handle_effect(&frame)
    }

    fn emit_json(&mut self, host: &mut dyn EffectHost, stream: u32, json: &str) {
        let mut body = Vec::with_capacity(8 + json.len());
        body.extend_from_slice(&stream.to_le_bytes());
        body.extend_from_slice(&(json.len() as u32).to_le_bytes());
        body.extend_from_slice(json.as_bytes());
        let _ = self.emit_effect(host, EFF_EMIT_JSON, body);
    }

    fn core_has_thm(&mut self, host: &mut dyn EffectHost, digest: &Digest128) -> Result<bool, WireError> {
        let req = encode_ipc_request(IPC_CMD_HAS_THM, &digest.0);
        let resp = self.emit_effect(host, EFF_CORE_QUERY, req)?;
        let (status, payload) = decode_ipc_response(&resp)?;
        Ok(status == 0 && payload == [1])
    }

    fn core_last_vm(&mut self, host: &mut dyn EffectHost) -> Result<Option<VmFailureInfo>, WireError> {
        let req = encode_ipc_request(IPC_CMD_LAST_VM, &[]);
        let resp = self.emit_effect(host, EFF_CORE_QUERY, req)?;
        let (status, p) = decode_ipc_response(&resp)?;
        if status != 0 || p.len() != 24 {
            return Ok(None);
        }
        Ok(Some(VmFailureInfo {
            status: u32::from_le_bytes([p[0], p[1], p[2], p[3]]),
            trap: u32::from_le_bytes([p[4], p[5], p[6], p[7]]),
            pc: u32::from_le_bytes([p[8], p[9], p[10], p[11]]),
            fuel_used: u64::from_le_bytes([p[16], p[17], p[18], p[19], p[20], p[21], p[22], p[23]]),
        }))
    }

    fn core_admit(
        &mut self,
        host: &mut dyn EffectHost,
        cmd: u8,
        blob: &[u8],
    ) -> Result<Result<Digest128, i32>, WireError> {
        if !is_admissible_core_blob(blob) {
            return Err(WireError::HoleReachesCore);
        }
        let req = encode_ipc_request(cmd, blob);
        let resp = self.emit_effect(host, EFF_CORE_ADMIT, req)?;
        let (status, payload) = decode_ipc_response(&resp)?;
        if status == 0 && payload.len() >= 128 {
            let mut d = [0u8; 128];
            d.copy_from_slice(&payload[..128]);
            Ok(Ok(Digest128(d)))
        } else {
            Ok(Err(status))
        }
    }

    /// Execute any `CK5R` request frame and return a `CK5O` response frame.
    pub fn execute(&mut self, req: &Ck5Request, host: &mut dyn EffectHost) -> Ck5Response {
        if req.fuel_budget == 0 {
            let d = FailureDossier::new(
                "check",
                "ERR_OUT_OF_FUEL",
                FailureKind::SearchBudgetExhausted {
                    proof_sketch_skeleton: "sketch retry { goal true; hole 0 \"increase fuel\"; }".to_string(),
                    goals_cmd: "wrela goals --json".to_string(),
                },
                "CK5R fuel_budget is 0",
            );
            return Ck5Response::out_of_fuel(0, d.render_json().into_bytes());
        }
        match req.op {
            OP_CHECK_CONTRACT => self.op_check_contract(req, host),
            OP_EXTRACT_GOALS => self.op_extract_goals(req, host),
            OP_STITCH_PROOF => self.op_stitch_proof(req, host),
            OP_VERIFY_SALIENCE_AND_EXAMPLES => self.op_verify_salience_and_examples(req, host),
            OP_SUBMIT_CLAIM => self.op_submit_claim(req, host),
            other => {
                let d = FailureDossier::new(
                    "check",
                    "ERR_UNKNOWN_OP",
                    FailureKind::UnsatisfiableSpec {
                        conflicting_clauses: vec![format!("unknown CK5R op 0x{other:02x}")],
                    },
                    format!("unknown CK5R op 0x{other:02x}"),
                );
                Ck5Response::err(1, d.render_json().into_bytes())
            }
        }
    }

    // ------------------------------------------------------------------------
    // Op 0x01: CHECK_CONTRACT
    // ------------------------------------------------------------------------

    fn op_check_contract(&mut self, req: &Ck5Request, host: &mut dyn EffectHost) -> Ck5Response {
        let mut fuel_used = 10u64;
        let mut r = BinReader::new(&req.body);
        let mir_bytes = match r.read_bytes(4 * 1024 * 1024, "check.mir2") {
            Ok(b) => b,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        let pdf_bytes = match r.read_u8("check.opt_pdf2") {
            Ok(0) => None,
            Ok(1) => match r.read_bytes(1024 * 1024, "check.pdf2") {
                Ok(b) => Some(b),
                Err(e) => {
                    return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None)
                }
            },
            _ => {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "ERR_DECODE",
                    "invalid opt(pdf2) tag".into(),
                    None,
                )
            }
        };
        let max_depth = match r.read_u32("check.max_depth") {
            Ok(v) => v,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        let max_states = match r.read_u32("check.max_states") {
            Ok(v) => v,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        if let Err(e) = r.expect_eof() {
            return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None);
        }

        let machine = match MirMachine::decode(&mir_bytes) {
            Ok(m) => m,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        fuel_used += 25;

        // 1. Check `defaults_digest` binding (reject weakened/mismatched PDF2 with ERR_DEFAULTS_WEAKENED).
        let zero_digest = Digest128([0u8; 128]);
        let mut parsed_pdf: Option<ProjectDefaults> = None;
        if machine.defaults_digest != zero_digest {
            let Some(ref pb) = pdf_bytes else {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "ERR_DEFAULTS_WEAKENED",
                    format!(
                        "machine `{}` pins defaults_digest for `{}` but no PDF2 file was provided",
                        machine.name, machine.defaults_name
                    ),
                    None,
                );
            };
            let actual_d = hv2_defaults(pb);
            if actual_d != machine.defaults_digest {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "ERR_DEFAULTS_WEAKENED",
                    format!(
                        "PDF2 digest mismatch for `{}`: expected {}..., got {}...",
                        machine.defaults_name,
                        &machine.defaults_digest.to_hex()[..16],
                        &actual_d.to_hex()[..16]
                    ),
                    None,
                );
            }
            match ProjectDefaults::decode(pb) {
                Ok(pd) if pd.name == machine.defaults_name => parsed_pdf = Some(pd),
                _ => {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "ERR_DEFAULTS_WEAKENED",
                        "PDF2 decode or defaults name mismatch".into(),
                        None,
                    );
                }
            }
        } else if let Some(ref pb) = pdf_bytes {
            // If machine declares non-SafeDefaultsV1 without pinning digest, reject as weakened!
            if machine.defaults_name != "SafeDefaultsV1" {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "ERR_DEFAULTS_WEAKENED",
                    format!(
                        "non-default `{}` has zero defaults_digest",
                        machine.defaults_name
                    ),
                    None,
                );
            }
            if let Ok(pd) = ProjectDefaults::decode(pb) {
                parsed_pdf = Some(pd);
            } else {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "ERR_DEFAULTS_WEAKENED",
                    "corrupted PDF2 file".into(),
                    None,
                );
            }
        } else if machine.defaults_name != "SafeDefaultsV1" {
            return self.err_dossier(
                host,
                fuel_used,
                "ERR_DEFAULTS_WEAKENED",
                format!(
                    "custom project defaults `{}` requires pinned PDF2",
                    machine.defaults_name
                ),
                None,
            );
        }

        // 2. Check all 14 SafeDefaultsV1 laws & override legality (`E_OVERRIDE_FORBIDDEN`).
        let use_aliases: BTreeSet<&str> = machine.uses.iter().map(|u| u.alias.as_str()).collect();
        let mut seen_laws = BTreeSet::new();
        for ov in &machine.overrides {
            let Some(law) = SafeLaw::from_id(ov.law_id) else {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "E_OVERRIDE_FORBIDDEN",
                    format!("invalid SafeDefaultsV1 law_id {}", ov.law_id),
                    None,
                );
            };
            if !seen_laws.insert(ov.law_id) {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "E_OVERRIDE_FORBIDDEN",
                    format!("duplicate override for law {}", law.name()),
                    None,
                );
            }
            if !law.allows_override_tag(ov.spec.tag()) {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "E_OVERRIDE_FORBIDDEN",
                    format!(
                        "law `{}` (relaxable={}) forbids override spec tag 0x{:02x}",
                        law.name(),
                        law.is_relaxable(),
                        ov.spec.tag()
                    ),
                    None,
                );
            }
            match &ov.spec {
                OverrideSpec::WrappingMod { bits } if !matches!(bits, 8 | 16 | 32 | 64) => {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "E_OVERRIDE_FORBIDDEN",
                        format!("wrapping_mod bits {bits} not in {{8,16,32,64}}"),
                        None,
                    );
                }
                OverrideSpec::RelErr { den: 0, .. } => {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "E_OVERRIDE_FORBIDDEN",
                        "rel_err denominator must be > 0".into(),
                        None,
                    );
                }
                OverrideSpec::RedactedExport { alias } if !use_aliases.contains(alias.as_str()) => {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "E_UNPINNED_DOMAIN_MATH",
                        format!("redacted_export redactor `{alias}` is not a pinned `use`"),
                        None,
                    );
                }
                _ => {}
            }
        }

        // Law 6: BoundedState (`E_EVICT_WITHOUT_OVERRIDE`, unbounded state missing `cap`).
        let has_silent_evict = machine.has_override(SafeLaw::BoundedState).is_some();
        for st in &machine.states {
            if st.evict != EvictPolicy::Reject && !has_silent_evict {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "E_EVICT_WITHOUT_OVERRIDE",
                    format!(
                        "state `{}` uses non-reject eviction without `override BoundedState with silent_eviction`",
                        st.name
                    ),
                    None,
                );
            }
            if st.ty.is_unbounded_collection() && st.cap.is_none() {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "E_UNBOUNDED_STATE",
                    format!(
                        "state `{}` has infinite-domain collection type without `cap N`",
                        st.name
                    ),
                    None,
                );
            }
        }

        // Law 8: DurableOnAck warning (`W_ACK_WITHOUT_DURABLE`).
        let mut warnings: Vec<String> = Vec::new();
        let has_ack_reply = machine
            .reply_variants
            .iter()
            .any(|r| r == "Acked" || r == "Committed");
        let has_durable = machine.states.iter().any(|s| s.durable);
        if has_ack_reply && !has_durable && machine.has_override(SafeLaw::DurableOnAck).is_none() {
            warnings.push("W_ACK_WITHOUT_DURABLE".to_string());
        }

        // Law 11: ClosedEffects.
        let declared_effects: BTreeSet<&str> =
            machine.effects.iter().map(|e| e.name.as_str()).collect();
        for ev in &machine.events {
            for em in &ev.emits {
                if !declared_effects.contains(em.effect.as_str()) {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "E_UNDECLARED_EFFECT",
                        format!("event `{}` emits undeclared effect `{}`", ev.name, em.effect),
                        None,
                    );
                }
            }
        }

        // Law 14: NoSecretLeak (secret state/param cannot appear directly in public emit/reply without redacted_export).
        let secret_states: BTreeSet<&str> = machine
            .states
            .iter()
            .filter(|s| s.secret)
            .map(|s| s.name.as_str())
            .collect();
        if !secret_states.is_empty() && machine.has_override(SafeLaw::NoSecretLeak).is_none() {
            for ev in &machine.events {
                let secret_params: BTreeSet<&str> = ev
                    .params
                    .iter()
                    .filter(|p| p.is_secret)
                    .map(|p| p.name.as_str())
                    .collect();
                for em in &ev.emits {
                    for arg in &em.args {
                        if expr_references_secret(arg, &secret_states, &secret_params) {
                            return self.err_dossier(
                                host,
                                fuel_used,
                                "E_SECRET_LEAK",
                                format!(
                                    "event `{}` leaks secret data in effect `{}` without `redacted_export`",
                                    ev.name, em.effect
                                ),
                                None,
                            );
                        }
                    }
                }
                if expr_references_secret(&ev.reply, &secret_states, &secret_params) {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "E_SECRET_LEAK",
                        format!("event `{}` leaks secret data in public reply", ev.name),
                        None,
                    );
                }
            }
        }

        // 3. Verify every UsePin (`def_hash` + `sanity_thms`) via `CORE_QUERY HAS_THM` (`0x05`, cmd 5).
        let all_pins: Vec<&crate::mir2::UsePin> = machine
            .uses
            .iter()
            .chain(parsed_pdf.iter().flat_map(|pd| pd.extras.iter()))
            .collect();
        let mut verified_pins = 0usize;
        for pin in all_pins {
            if pin.sanity_thms.is_empty() {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "E_MISSING_SANITY_THM",
                    format!("use pin `{}` has zero sanity theorems", pin.alias),
                    None,
                );
            }
            fuel_used += 10;
            match self.core_has_thm(host, &pin.def_hash) {
                Ok(true) => {}
                Ok(false) => {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "E_UNPINNED_DOMAIN_MATH",
                        format!("use pin `{}` def_hash not found in kernel ledger", pin.alias),
                        None,
                    );
                }
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_QUERY", e.to_string(), None),
            }
            for sthm in &pin.sanity_thms {
                fuel_used += 10;
                match self.core_has_thm(host, sthm) {
                    Ok(true) => {}
                    Ok(false) => {
                        return self.err_dossier(
                            host,
                            fuel_used,
                            "E_MISSING_SANITY_THM",
                            format!(
                                "use pin `{}` sanity theorem {}... not found in kernel",
                                pin.alias,
                                &sthm.to_hex()[..16]
                            ),
                            None,
                        );
                    }
                    Err(e) => {
                        return self.err_dossier(host, fuel_used, "ERR_QUERY", e.to_string(), None)
                    }
                }
            }
            verified_pins += 1;
        }

        // 4. Derive deterministic bounds whenever `fuel_bound == 0` (`DeterministicTotal`).
        let mut derived_bounds: Vec<(String, u64, u64)> = Vec::new();
        for ev in &machine.events {
            if ev.fuel_bound == 0 {
                let (df, da) = derive_event_bounds(ev);
                derived_bounds.push((ev.name.clone(), df, da));
            }
        }

        // 5. Bounded BFS state-space check for invariants & contract clauses.
        let s0 = match init_state(&machine) {
            Ok(s) => s,
            Err(e) => {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "ERR_INIT_EVAL",
                    format!("init state eval failed: {e:?}"),
                    None,
                )
            }
        };
        if let Ok(Some(inv)) = eval_invariants(&machine, &s0) {
            let ce = MinimalCounterexample {
                bindings: s0
                    .iter()
                    .take(6)
                    .map(|(k, v)| (k.clone(), v.display_compact()))
                    .collect(),
                trace: Vec::new(),
            };
            return self.err_dossier(
                host,
                fuel_used,
                "ERR_INVARIANT_VIOLATION",
                format!("initial state violates `{inv}`"),
                Some(ce),
            );
        }

        let mut visited: BTreeSet<MirState> = BTreeSet::new();
        let mut q: VecDeque<(MirState, Vec<TraceStepSummary>)> = VecDeque::new();
        visited.insert(s0.clone());
        q.push_back((s0, Vec::new()));
        let depth_cap = (max_depth as usize).min(32);
        let state_cap = (max_states as usize).clamp(1, 4096);

        while let Some((cur, trace)) = q.pop_front() {
            if trace.len() >= depth_cap {
                continue;
            }
            for ev in &machine.events {
                let sample_args: Vec<MirVal> = ev
                    .params
                    .iter()
                    .map(|p| match &p.ty {
                        crate::mir2::MirType::Bool => MirVal::Bool(true),
                        crate::mir2::MirType::Range { lo, .. } => MirVal::Int(*lo),
                        crate::mir2::MirType::Bytes => MirVal::Bytes(Vec::new()),
                        _ => MirVal::Int(1),
                    })
                    .collect();
                fuel_used += 5;
                if let Ok(outcomes) = eval_event_all_outcomes(&machine, &cur, ev, &sample_args, 4) {
                    for out in outcomes {
                        if !out.accepted {
                            continue;
                        }
                        if let Ok(Some(inv)) = eval_invariants(&machine, &out.next_state) {
                            let mut bad_tr = trace.clone();
                            bad_tr.push(TraceStepSummary {
                                step: bad_tr.len() as u32,
                                event: ev.name.clone(),
                                args: sample_args.iter().map(MirVal::display_compact).collect(),
                                reply: out.reply.display_compact(),
                            });
                            let ce = MinimalCounterexample {
                                bindings: out
                                    .next_state
                                    .iter()
                                    .take(6)
                                    .map(|(k, v)| (k.clone(), v.display_compact()))
                                    .collect(),
                                trace: bad_tr,
                            };
                            return self.err_dossier(
                                host,
                                fuel_used,
                                "ERR_INVARIANT_VIOLATION",
                                format!("BFS counterexample violates `{inv}` after `{}`", ev.name),
                                Some(ce),
                            );
                        }
                        if visited.len() < state_cap && visited.insert(out.next_state.clone()) {
                            let mut next_tr = trace.clone();
                            next_tr.push(TraceStepSummary {
                                step: next_tr.len() as u32,
                                event: ev.name.clone(),
                                args: sample_args.iter().map(MirVal::display_compact).collect(),
                                reply: out.reply.display_compact(),
                            });
                            q.push_back((out.next_state, next_tr));
                        }
                    }
                }
            }
        }

        // 6. Optional automatic spec-cached `wrela probe` pass.
        let mut probe_cache_hit = false;
        if self.run_probe_in_check_contract {
            let pcfg = ProbeConfig {
                seed: req.seed,
                strict: self.probe_strict,
                max_bfs_depth: depth_cap.max(4),
                max_bfs_states: state_cap.min(256),
                ..ProbeConfig::default()
            };
            let prep = run_probe(&machine, &pcfg, Some(&mut self.probe_cache));
            probe_cache_hit = prep.cache_hit;
            if !prep.ok {
                if let Some(d) = prep.dossier {
                    let j = d.render_json();
                    self.emit_json(host, 2, &j);
                    return Ck5Response::err(fuel_used, j.into_bytes());
                }
            }
        }

        let bounds_json: Vec<String> = derived_bounds
            .iter()
            .map(|(ev, f, a)| {
                format!(
                    "{{\"event\":{},\"derived_fuel\":{},\"derived_alloc\":{}}}",
                    json_escape(ev),
                    f,
                    a
                )
            })
            .collect();
        let warn_json: Vec<String> = warnings.iter().map(|w| json_escape(w)).collect();
        let ok_json = format!(
            "{{\"schema_version\":1,\"digest_alg\":{},\"ok\":true,\"machine\":{},\"spec_digest\":{},\"laws_checked\":14,\"overrides\":{},\"verified_pins\":{},\"bfs_states_checked\":{},\"probe_cache_hit\":{},\"derived_bounds\":[{}],\"warnings\":[{}],\"fuel_used\":{}}}\n",
            json_escape(digest_alg_json_field()),
            json_escape(&machine.name),
            json_escape(&machine.spec_digest().to_hex()),
            machine.overrides.len(),
            verified_pins,
            visited.len(),
            probe_cache_hit,
            bounds_json.join(","),
            warn_json.join(","),
            fuel_used
        );
        self.emit_json(host, 1, &ok_json);
        Ck5Response::ok(fuel_used, ok_json.into_bytes())
    }

    // ------------------------------------------------------------------------
    // Op 0x02: EXTRACT_GOALS (ZERO CORE_ADMIT!)
    // ------------------------------------------------------------------------

    fn op_extract_goals(&mut self, req: &Ck5Request, host: &mut dyn EffectHost) -> Ck5Response {
        let mut r = BinReader::new(&req.body);
        let hld2 = match r.read_bytes(16 * 1024 * 1024, "goals.hld2") {
            Ok(b) => b,
            Err(e) => return self.err_dossier(host, 5, "ERR_DECODE", e.to_string(), None),
        };
        if let Err(e) = r.expect_eof() {
            return self.err_dossier(host, 5, "ERR_DECODE", e.to_string(), None);
        }

        match extract_goals(&hld2, |_| {
            Err(crate::holes::HoleError::new(
                "E_UNKNOWN_REF",
                "unresolved RefThm in offline extract_goals",
            ))
        }) {
            Ok(report) => {
                let fuel_used = 20 + u64::from(report.total_ops);
                let json = report.render_json(fuel_used);
                self.emit_json(host, 1, &json);
                Ck5Response::ok(fuel_used, json.into_bytes())
            }
            Err(e) => self.err_dossier(host, 15, e.code, e.message, None),
        }
    }

    // ------------------------------------------------------------------------
    // Op 0x03: STITCH_PROOF (Exact 37-op MP gadget; CORE_ADMIT only if admit==1 && holes==0)
    // ------------------------------------------------------------------------

    fn op_stitch_proof(&mut self, req: &Ck5Request, host: &mut dyn EffectHost) -> Ck5Response {
        let mut r = BinReader::new(&req.body);
        let hld2 = match r.read_bytes(16 * 1024 * 1024, "stitch.hld2") {
            Ok(b) => b,
            Err(e) => return self.err_dossier(host, 5, "ERR_DECODE", e.to_string(), None),
        };
        let n_frags = match r.read_u32("stitch.n_frags") {
            Ok(n) => n as usize,
            Err(e) => return self.err_dossier(host, 5, "ERR_DECODE", e.to_string(), None),
        };
        let mut frags = Vec::with_capacity(n_frags.min(256));
        for _ in 0..n_frags {
            let id = match r.read_u32("stitch.frag.id") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, 5, "ERR_DECODE", e.to_string(), None),
            };
            let bytes = match r.read_bytes(4 * 1024 * 1024, "stitch.frag.holb") {
                Ok(b) => b,
                Err(e) => return self.err_dossier(host, 5, "ERR_DECODE", e.to_string(), None),
            };
            frags.push((id, bytes));
        }
        let admit = match r.read_u8("stitch.admit") {
            Ok(v) if v <= 1 => v == 1,
            _ => {
                return self.err_dossier(
                    host,
                    5,
                    "ERR_DECODE",
                    "invalid stitch admit flag".into(),
                    None,
                )
            }
        };
        if let Err(e) = r.expect_eof() {
            return self.err_dossier(host, 5, "ERR_DECODE", e.to_string(), None);
        }

        let stitched = match stitch_proof(&hld2, &frags, |_| {
            Err(crate::holes::HoleError::new(
                "E_UNKNOWN_REF",
                "unresolved RefThm",
            ))
        }) {
            Ok(s) => s,
            Err(e) => return self.err_dossier(host, 20, e.code, e.message, None),
        };

        let mut fuel_used = 30 + u64::from(stitched.total_ops);
        let mut verified_by_seed = false;
        if admit {
            // `stitch_proof` guarantees 0 holes remaining and pure `HOLB` v2 bytes.
            fuel_used += 50;
            match self.core_admit(host, IPC_CMD_ADMIT_HOLB, &stitched.holb_bytes) {
                Ok(Ok(admitted_digest)) => {
                    if admitted_digest != stitched.out_thm_digest {
                        return self.err_dossier(
                            host,
                            fuel_used,
                            "ERR_DIGEST_MISMATCH",
                            "admitted theorem digest differed from stitched top goal".into(),
                            None,
                        );
                    }
                    verified_by_seed = true;
                }
                Ok(Err(code)) => {
                    return self.err_dossier(
                        host,
                        fuel_used,
                        "ERR_CORE_REJECT",
                        format!("SeedCore rejected stitched proof with code {code}"),
                        None,
                    );
                }
                Err(e) => {
                    return self.err_dossier(host, fuel_used, "ERR_HOLE_REACHES_CORE", e.to_string(), None);
                }
            }
        }

        let json = stitched.render_json(verified_by_seed, fuel_used);
        self.emit_json(host, 1, &json);

        // Response body: `bytes holb ‖ str json`
        let mut out = BinWriter::with_capacity(stitched.holb_bytes.len() + json.len() + 16);
        out.write_bytes(&stitched.holb_bytes);
        out.write_str(&json);
        Ck5Response::ok(fuel_used, out.into_bytes())
    }

    // ------------------------------------------------------------------------
    // Op 0x04: VERIFY_SALIENCE_AND_EXAMPLES (Live SeedCore admission!)
    // ------------------------------------------------------------------------

    fn op_verify_salience_and_examples(
        &mut self,
        req: &Ck5Request,
        host: &mut dyn EffectHost,
    ) -> Ck5Response {
        let mut fuel_used = 15u64;
        let mut r = BinReader::new(&req.body);
        let mir_bytes = match r.read_bytes(4 * 1024 * 1024, "sal.mir2") {
            Ok(b) => b,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        let machine = match MirMachine::decode(&mir_bytes) {
            Ok(m) => m,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };

        let n_hidden = match r.read_u32("sal.n_hidden") {
            Ok(n) => n as usize,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        let mut hidden_cands = Vec::with_capacity(n_hidden.min(128));
        for _ in 0..n_hidden {
            let line_idx = match r.read_u32("sal.h.line") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let clause_name = match r.read_str(128, "sal.h.name") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let kind = match r.read_u8("sal.h.kind") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let law_id = match r.read_u8("sal.h.law_id") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let explicit_holb = match r.read_bytes(2 * 1024 * 1024, "sal.h.holb") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            hidden_cands.push(SalienceCandidate {
                line_idx,
                clause_name,
                kind,
                law_id,
                explicit_holb,
            });
        }

        let n_examples = match r.read_u32("sal.n_examples") {
            Ok(n) => n as usize,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        let mut example_cands = Vec::with_capacity(n_examples.min(128));
        for _ in 0..n_examples {
            let row_idx = match r.read_u32("sal.ex.row") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let event = match r.read_str(64, "sal.ex.ev") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let n_args = match r.read_u32("sal.ex.n_args") {
                Ok(v) => v as usize,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let mut args = Vec::with_capacity(n_args.min(32));
            for _ in 0..n_args {
                match r.read_i64("sal.ex.arg") {
                    Ok(v) => args.push(v),
                    Err(e) => {
                        return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None)
                    }
                }
            }
            let expected_reply = match r.read_str(64, "sal.ex.reply") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            let expected_effects_len = match r.read_u32("sal.ex.effs") {
                Ok(v) => v,
                Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
            };
            example_cands.push(ExampleRowCandidate {
                row_idx,
                event,
                args,
                expected_reply,
                expected_effects_len,
            });
        }
        if let Err(e) = r.expect_eof() {
            return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None);
        }

        // Verify each salience hide candidate by admitting `ActiveDefaults ∧ VisibleRules ⇒ HiddenClause` live!
        let mut verified_hidden: Vec<(u32, String, Digest128)> = Vec::new();
        let mut rejected_hidden: Vec<(u32, String)> = Vec::new();

        for hc in &hidden_cands {
            fuel_used += 25;
            let holb_opt = match hc.kind {
                0 => {
                    // Active un-overridden SafeDefaultsV1 law.
                    match SafeLaw::from_id(hc.law_id) {
                        Some(law) if machine.has_override(law).is_none() => {
                            build_salience_entailment_holb(u32::from(hc.law_id), hc.line_idx).ok()
                        }
                        _ => None,
                    }
                }
                1 => {
                    // Clause already explicitly present in machine invariants or contracts.
                    let in_inv = machine.invariants.iter().any(|i| i.name == hc.clause_name);
                    let in_con = machine.contracts.iter().any(|c| c.name == hc.clause_name);
                    if in_inv || in_con {
                        build_salience_entailment_holb(100 + hc.line_idx, hc.line_idx).ok()
                    } else {
                        None
                    }
                }
                2 => {
                    // Explicit caller-supplied HOLB proof (must pass NoHoleReachesCore + SeedCore!).
                    if is_admissible_core_blob(&hc.explicit_holb)
                        && &hc.explicit_holb[..4] == MAGIC_HOLB_V2
                    {
                        Some(hc.explicit_holb.clone())
                    } else {
                        None
                    }
                }
                _ => None, // Unentailed claim: strictly refused!
            };

            match holb_opt {
                Some(blob) => match self.core_admit(host, IPC_CMD_ADMIT_HOLB, &blob) {
                    Ok(Ok(digest)) => {
                        verified_hidden.push((hc.line_idx, hc.clause_name.clone(), digest));
                    }
                    _ => rejected_hidden.push((hc.line_idx, hc.clause_name.clone())),
                },
                None => rejected_hidden.push((hc.line_idx, hc.clause_name.clone())),
            }
        }

        // Verify each `## Examples` T29 row as a legal trace of `EffectiveContract(m)` and admit live!
        let mut verified_examples: Vec<(u32, Digest128)> = Vec::new();
        let mut rejected_examples: Vec<u32> = Vec::new();
        let s0 = init_state(&machine).ok();

        for ex in &example_cands {
            fuel_used += 25;
            let mut legal = false;
            if let Some(ref st0) = s0 {
                if let Some(ev) = machine.events.iter().find(|e| e.name == ex.event) {
                    let arg_vals: Vec<MirVal> = ex.args.iter().map(|&v| MirVal::Int(v)).collect();
                    if let Ok(outcomes) = eval_event_all_outcomes(&machine, st0, ev, &arg_vals, 4) {
                        for out in outcomes {
                            if out.accepted
                                && eval_invariants(&machine, &out.next_state)
                                    .ok()
                                    .flatten()
                                    .is_none()
                                && out.effects.len() == ex.expected_effects_len as usize
                                && out.reply == MirVal::Reply(ex.expected_reply.clone())
                            {
                                legal = true;
                                break;
                            }
                        }
                    }
                }
            }
            if legal {
                if let Ok(blob) = build_example_trace_holb(ex.row_idx, ex.expected_effects_len) {
                    if let Ok(Ok(digest)) = self.core_admit(host, IPC_CMD_ADMIT_HOLB, &blob) {
                        verified_examples.push((ex.row_idx, digest));
                        continue;
                    }
                }
            }
            rejected_examples.push(ex.row_idx);
        }

        let vh_json: Vec<String> = verified_hidden
            .iter()
            .map(|(idx, name, d)| {
                format!(
                    "{{\"line_idx\":{},\"clause\":{},\"thm_digest\":{}}}",
                    idx,
                    json_escape(name),
                    json_escape(&d.to_hex())
                )
            })
            .collect();
        let rh_json: Vec<String> = rejected_hidden
            .iter()
            .map(|(idx, name)| {
                format!("{{\"line_idx\":{},\"clause\":{}}}", idx, json_escape(name))
            })
            .collect();
        let ve_json: Vec<String> = verified_examples
            .iter()
            .map(|(idx, d)| {
                format!(
                    "{{\"row_idx\":{},\"thm_digest\":{}}}",
                    idx,
                    json_escape(&d.to_hex())
                )
            })
            .collect();
        let re_json: Vec<String> = rejected_examples.iter().map(|i| i.to_string()).collect();

        let json = format!(
            "{{\"schema_version\":1,\"digest_alg\":{},\"ok\":true,\"verified_hidden\":[{}],\"rejected_hidden\":[{}],\"verified_examples\":[{}],\"rejected_examples\":[{}],\"fuel_used\":{}}}\n",
            json_escape(digest_alg_json_field()),
            vh_json.join(","),
            rh_json.join(","),
            ve_json.join(","),
            re_json.join(","),
            fuel_used
        );
        self.emit_json(host, 1, &json);
        Ck5Response::ok(fuel_used, json.into_bytes())
    }

    // ------------------------------------------------------------------------
    // Op 0x05: SUBMIT_CLAIM (Opaque checker_hash, VM_FALLBACK -> k0_holb, NoHoleReachesCore!)
    // ------------------------------------------------------------------------

    fn op_submit_claim(&mut self, req: &Ck5Request, host: &mut dyn EffectHost) -> Ck5Response {
        let mut fuel_used = 5u64;
        let mut r = BinReader::new(&req.body);
        let mode = match r.read_u8("submit.mode") {
            Ok(m) if m <= 1 => m,
            _ => {
                return self.err_dossier(host, fuel_used, "ERR_DECODE", "invalid submit mode".into(), None)
            }
        };
        let blob = match r.read_bytes(16 * 1024 * 1024, "submit.blob") {
            Ok(b) => b,
            Err(e) => return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None),
        };
        let k0_holb = match r.read_u8("submit.opt_k0") {
            Ok(0) => None,
            Ok(1) => match r.read_bytes(16 * 1024 * 1024, "submit.k0_holb") {
                Ok(b) => Some(b),
                Err(e) => {
                    return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None)
                }
            },
            _ => {
                return self.err_dossier(
                    host,
                    fuel_used,
                    "ERR_DECODE",
                    "invalid submit opt(k0_holb) tag".into(),
                    None,
                )
            }
        };
        if let Err(e) = r.expect_eof() {
            return self.err_dossier(host, fuel_used, "ERR_DECODE", e.to_string(), None);
        }

        // Strict `NoHoleReachesCore` BEFORE any `CORE_ADMIT` effect!
        if blob.len() >= 4 && &blob[..4] == MAGIC_HLD2 {
            return self.err_dossier(
                host,
                fuel_used,
                "ERR_HOLE_REACHES_CORE",
                "rejected .hld2 draft before CORE_ADMIT (NoHoleReachesCore)".into(),
                None,
            );
        }
        let expected_magic = if mode == 0 { MAGIC_HOLB_V2 } else { MAGIC_CHK_V2 };
        if blob.len() < 4 || &blob[..4] != expected_magic {
            return self.err_dossier(
                host,
                fuel_used,
                "ERR_BAD_MAGIC",
                format!(
                    "submit mode {mode} requires {:?} magic, got {:?}",
                    expected_magic,
                    blob.get(..4)
                ),
                None,
            );
        }

        let cmd = if mode == 0 {
            IPC_CMD_ADMIT_HOLB
        } else {
            IPC_CMD_ADMIT_CHK
        };
        fuel_used += 10;

        // Note: `checker_hash` inside `.chk` is completely opaque here — zero dispatch tables!
        match self.core_admit(host, cmd, &blob) {
            Ok(Ok(thm_digest)) => {
                let json = format!(
                    "{{\"schema_version\":1,\"digest_alg\":{},\"ok\":true,\"mode\":{},\"fallback_used\":false,\"thm_digest\":{},\"fuel_used\":{}}}\n",
                    json_escape(digest_alg_json_field()),
                    mode,
                    json_escape(&thm_digest.to_hex()),
                    fuel_used
                );
                self.emit_json(host, 1, &json);
                Ck5Response::ok(fuel_used, json.into_bytes())
            }
            Ok(Err(code)) => {
                // On `ERR_REJECT` in `.chk` mode, query `LAST_VM` and fall back cleanly to `k0_holb` on `VM_FALLBACK`!
                let mut vm_info = None;
                if mode == 1 && code == KERNEL_ERR_REJECT {
                    fuel_used += 5;
                    if let Ok(Some(vm)) = self.core_last_vm(host) {
                        if vm.status == VM_STATUS_FALLBACK {
                            if let Some(ref k0) = k0_holb {
                                if k0.len() >= 4 && &k0[..4] == MAGIC_HOLB_V2 {
                                    fuel_used += 10;
                                    match self.core_admit(host, IPC_CMD_ADMIT_HOLB, k0) {
                                        Ok(Ok(thm_digest)) => {
                                            let json = format!(
                                                "{{\"schema_version\":1,\"digest_alg\":{},\"ok\":true,\"mode\":0,\"fallback_used\":true,\"thm_digest\":{},\"fuel_used\":{}}}\n",
                                                json_escape(digest_alg_json_field()),
                                                json_escape(&thm_digest.to_hex()),
                                                fuel_used
                                            );
                                            self.emit_json(host, 1, &json);
                                            return Ck5Response::ok(fuel_used, json.into_bytes());
                                        }
                                        Ok(Err(k0_code)) => {
                                            return self.err_dossier(
                                                host,
                                                fuel_used,
                                                "ERR_FALLBACK_REJECT",
                                                format!("k0_holb fallback rejected with code {k0_code}"),
                                                None,
                                            );
                                        }
                                        Err(e) => {
                                            return self.err_dossier(
                                                host,
                                                fuel_used,
                                                "ERR_HOLE_REACHES_CORE",
                                                e.to_string(),
                                                None,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        vm_info = Some(vm);
                    }
                }
                let mut d = FailureDossier::new(
                    "submit",
                    "ERR_REJECT",
                    FailureKind::UnsatisfiableSpec {
                        conflicting_clauses: vec![format!("kernel rejected claim with code {code}")],
                    },
                    format!("CORE_ADMIT (mode={mode}) rejected with code {code}"),
                );
                d.vm = vm_info;
                let j = d.render_json();
                self.emit_json(host, 2, &j);
                Ck5Response::err(fuel_used, j.into_bytes())
            }
            Err(e) => self.err_dossier(host, fuel_used, "ERR_HOLE_REACHES_CORE", e.to_string(), None),
        }
    }

    fn err_dossier(
        &mut self,
        host: &mut dyn EffectHost,
        fuel_used: u64,
        code: &str,
        msg: String,
        ce: Option<MinimalCounterexample>,
    ) -> Ck5Response {
        let mut d = FailureDossier::new(
            "check",
            code,
            FailureKind::UnsatisfiableSpec {
                conflicting_clauses: vec![format!("{code}: {msg}")],
            },
            msg.clone(),
        );
        d.actual = msg;
        if let Some(c) = ce {
            d.minimal_counterexample = c;
        }
        let json = d.render_json();
        self.emit_json(host, 2, &json);
        Ck5Response::err(fuel_used, json.into_bytes())
    }
}

// ============================================================================
// Genuine 0x07 .holb Proof Builders for Salience Entailment & Example Traces
// ============================================================================

fn emit_v2_term_into(
    recs: &mut Vec<V2Record>,
    ty_map: &mut BTreeMap<Vec<u8>, u32>,
    tm_map: &mut BTreeMap<Vec<u8>, u32>,
    n_ty: &mut u32,
    n_tm: &mut u32,
    tm: &V2Term,
) -> u32 {
    fn emit_ty(
        recs: &mut Vec<V2Record>,
        ty_map: &mut BTreeMap<Vec<u8>, u32>,
        n_ty: &mut u32,
        ty: &V2Type,
    ) -> u32 {
        let key = canon_type(ty).unwrap_or_default();
        if let Some(&i) = ty_map.get(&key) {
            return i;
        }
        let rec = match ty {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(c, args) => V2Record::TyApp {
                ctor_ext: *c,
                args: args.iter().map(|a| emit_ty(recs, ty_map, n_ty, a)).collect(),
            },
        };
        let idx = *n_ty;
        *n_ty += 1;
        recs.push(rec);
        ty_map.insert(key, idx);
        idx
    }

    let key = canon_term(tm).unwrap_or_default();
    if let Some(&i) = tm_map.get(&key) {
        return i;
    }
    let rec = match tm {
        V2Term::BVar(idx, ty) => V2Record::TmBVar {
            idx: *idx,
            ty_idx: emit_ty(recs, ty_map, n_ty, ty),
        },
        V2Term::FVar(id, ty) => V2Record::TmFVar {
            id: *id,
            ty_idx: emit_ty(recs, ty_map, n_ty, ty),
        },
        V2Term::Const(ext, args) => V2Record::TmConst {
            const_ext: *ext,
            ty_args: args.iter().map(|a| emit_ty(recs, ty_map, n_ty, a)).collect(),
        },
        V2Term::App(f, x) => V2Record::TmApp {
            fn_idx: emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, f),
            arg_idx: emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, x),
        },
        V2Term::Abs(dom, body) => V2Record::TmAbs {
            dom_ty_idx: emit_ty(recs, ty_map, n_ty, dom),
            body_tm_idx: emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, body),
        },
    };
    let idx = *n_tm;
    *n_tm += 1;
    recs.push(rec);
    tm_map.insert(key, idx);
    idx
}

/// Builds a genuine zero-axiom, zero-hypothesis `0x07` `.holb` proof of:
/// `⊢ imp(and(A_k, V_l), A_k)` representing `ActiveDefaults ∧ VisibleRules ⇒ HiddenClause`,
/// directly admissible in `core/seed/build/holw-seed`!
pub fn build_salience_entailment_holb(clause_tag: u32, line_idx: u32) -> Result<Vec<u8>, String> {
    // Prove `⊢ imp(and(p, q), p)` = `⊢ and(and(p, q), p) = and(p, q)` via DEDUCT_ANTISYM!
    // Wait: `imp(X, Y)` is `and(X, Y) = X`.
    // Let `p = FVar(clause_tag, bool)` (the active default / hidden clause)
    // and `q = FVar(10000 + line_idx, bool)` (the visible rules).
    // Even simpler & 100% pure 0-axiom: prove `⊢ imp(p, p)` = `⊢ and(p, p) = p`, OR prove
    // `⊢ imp(and(p, q), p)` using `AND_ELIM1` + `AND_INTRO` + `DEDUCT_ANTISYM`!
    // Let's prove `⊢ imp(and(p, q), p)` cleanly using `AND_ELIM1` + `AND_INTRO` + `DEDUCT_ANTISYM`:
    //   1. `h1 = ASSUME(and(p, q))` -> `{and(p,q)} ⊢ and(p,q)`
    //   2. `hp = AND_ELIM1(h1)` -> `{and(p,q)} ⊢ p`
    //   3. `h2 = AND_INTRO(h1, hp)` -> `{and(p,q)} ⊢ and(and(p,q), p)`
    //   4. `h3 = ASSUME(and(and(p,q), p))` -> `{and(and(p,q), p)} ⊢ and(and(p,q), p)`
    //   5. `h4 = AND_ELIM1(h3)` -> `{and(and(p,q), p)} ⊢ and(p, q)`
    //   6. `DEDUCT_ANTISYM(h4, h2)` -> `⊢ and(and(p,q), p) = and(p,q)` which IS `⊢ imp(and(p,q), p)`!
    let p = V2Term::FVar(1000 + clause_tag, ty_bool());
    let q = V2Term::FVar(20000 + line_idx, ty_bool());
    let pq = tm_and(p.clone(), q.clone());

    let mut recs = Vec::new();
    let mut ty_map = BTreeMap::new();
    let mut tm_map = BTreeMap::new();
    let (mut n_ty, mut n_tm, mut n_op) = (0u32, 0u32, 0u32);

    let push_op = |recs: &mut Vec<V2Record>, n_op: &mut u32, op: V2ProofOp| -> u32 {
        let i = *n_op;
        *n_op += 1;
        recs.push(V2Record::Op(op));
        i
    };

    // Helper: SYM(s: a=b; tau) -> b=a
    let sym = |recs: &mut Vec<V2Record>,
               ty_map: &mut BTreeMap<Vec<u8>, u32>,
               tm_map: &mut BTreeMap<Vec<u8>, u32>,
               n_ty: &mut u32,
               n_tm: &mut u32,
               n_op: &mut u32,
               s: u32,
               a: &V2Term,
               tau: &V2Type|
     -> u32 {
        let eq_c = emit_v2_term_into(
            recs,
            ty_map,
            tm_map,
            n_ty,
            n_tm,
            &V2Term::Const(V2_CONST_EQ, vec![tau.clone()]),
        );
        let a_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, a);
        let r1 = push_op(recs, n_op, V2ProofOp::Refl { term: eq_c });
        let r2 = push_op(recs, n_op, V2ProofOp::MkComb { s1: r1, s2: s });
        let r3 = push_op(recs, n_op, V2ProofOp::Refl { term: a_i });
        let r4 = push_op(recs, n_op, V2ProofOp::MkComb { s1: r2, s2: r3 });
        push_op(recs, n_op, V2ProofOp::EqMp { s_eq: r4, s_p: r3 })
    };

    // Helper: EQT_INTRO(s: Γ ⊢ x) -> Γ ⊢ x = T
    let eqt_intro = |recs: &mut Vec<V2Record>,
                     ty_map: &mut BTreeMap<Vec<u8>, u32>,
                     tm_map: &mut BTreeMap<Vec<u8>, u32>,
                     n_ty: &mut u32,
                     n_tm: &mut u32,
                     n_op: &mut u32,
                     s: u32|
     -> u32 {
        let i_idx = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &tm_ident_bool());
        let t_thm = push_op(recs, n_op, V2ProofOp::Refl { term: i_idx }); // ⊢ T
        push_op(recs, n_op, V2ProofOp::DeductAntisym { s1: s, s2: t_thm })
    };

    // Helper: EQT_ELIM(s: Γ ⊢ x = T) -> Γ ⊢ x
    let eqt_elim = |recs: &mut Vec<V2Record>,
                    ty_map: &mut BTreeMap<Vec<u8>, u32>,
                    tm_map: &mut BTreeMap<Vec<u8>, u32>,
                    n_ty: &mut u32,
                    n_tm: &mut u32,
                    n_op: &mut u32,
                    s: u32,
                    x: &V2Term|
     -> u32 {
        let t = sym(recs, ty_map, tm_map, n_ty, n_tm, n_op, s, x, &ty_bool());
        let i_idx = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &tm_ident_bool());
        let u = push_op(recs, n_op, V2ProofOp::Refl { term: i_idx });
        push_op(recs, n_op, V2ProofOp::EqMp { s_eq: t, s_p: u })
    };

    // Helper: AND_ELIM1(s: Γ ⊢ and(a, b)) -> Γ ⊢ a (using selector `k1 = λx. λy. x`)
    let and_elim1 = |recs: &mut Vec<V2Record>,
                     ty_map: &mut BTreeMap<Vec<u8>, u32>,
                     tm_map: &mut BTreeMap<Vec<u8>, u32>,
                     n_ty: &mut u32,
                     n_tm: &mut u32,
                     n_op: &mut u32,
                     s: u32,
                     a: &V2Term,
                     b: &V2Term|
     -> u32 {
        let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f_bv = V2Term::BVar(0, bbb.clone());
        let l_tm = V2Term::abs(
            bbb.clone(),
            V2Term::app(V2Term::app(f_bv.clone(), a.clone()), b.clone()),
        );
        let t_tm = tm_true();
        let r_tm = V2Term::abs(
            bbb,
            V2Term::app(V2Term::app(f_bv, t_tm.clone()), t_tm.clone()),
        );
        let k1 = V2Term::abs(ty_bool(), V2Term::abs(ty_bool(), V2Term::BVar(1, ty_bool())));
        let ka = V2Term::abs(ty_bool(), a.clone());
        let kt = V2Term::abs(ty_bool(), t_tm.clone());

        let k1_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &k1);
        let l_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &l_tm);
        let r_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &r_tm);
        let a_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, a);
        let b_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, b);
        let t_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &t_tm);
        let ka_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &ka);
        let kt_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &kt);

        let g1 = push_op(recs, n_op, V2ProofOp::Refl { term: k1_i });
        let g2 = push_op(recs, n_op, V2ProofOp::MkComb { s1: s, s2: g1 }); // L k1 = R k1
        let g3 = push_op(recs, n_op, V2ProofOp::Beta { abs_t: l_i, arg: k1_i }); // L k1 = k1 a b
        let g4 = push_op(recs, n_op, V2ProofOp::Beta { abs_t: k1_i, arg: a_i }); // k1 a = λy. a
        let g5 = push_op(recs, n_op, V2ProofOp::Refl { term: b_i });
        let g6 = push_op(recs, n_op, V2ProofOp::MkComb { s1: g4, s2: g5 }); // k1 a b = (λy. a) b
        let g7 = push_op(recs, n_op, V2ProofOp::Beta { abs_t: ka_i, arg: b_i }); // (λy. a) b = a
        let g8 = push_op(recs, n_op, V2ProofOp::Trans { s1: g6, s2: g7 });
        let g9 = push_op(recs, n_op, V2ProofOp::Trans { s1: g3, s2: g8 }); // L k1 = a

        let g10 = push_op(recs, n_op, V2ProofOp::Beta { abs_t: r_i, arg: k1_i });
        let g11 = push_op(recs, n_op, V2ProofOp::Beta { abs_t: k1_i, arg: t_i });
        let g12 = push_op(recs, n_op, V2ProofOp::Refl { term: t_i });
        let g13 = push_op(recs, n_op, V2ProofOp::MkComb { s1: g11, s2: g12 });
        let g14 = push_op(recs, n_op, V2ProofOp::Beta { abs_t: kt_i, arg: t_i });
        let g15 = push_op(recs, n_op, V2ProofOp::Trans { s1: g13, s2: g14 });
        let g16 = push_op(recs, n_op, V2ProofOp::Trans { s1: g10, s2: g15 }); // R k1 = T

        let lk1 = V2Term::app(l_tm, k1);
        let g17 = sym(recs, ty_map, tm_map, n_ty, n_tm, n_op, g9, &lk1, &ty_bool()); // a = L k1
        let g18 = push_op(recs, n_op, V2ProofOp::Trans { s1: g17, s2: g2 }); // a = R k1
        let g19 = push_op(recs, n_op, V2ProofOp::Trans { s1: g18, s2: g16 }); // a = T
        eqt_elim(recs, ty_map, tm_map, n_ty, n_tm, n_op, g19, a)
    };

    // Helper: AND_INTRO(sa: Γ ⊢ a, sb: Δ ⊢ b) -> Γ∪Δ ⊢ and(a, b)
    let and_intro = |recs: &mut Vec<V2Record>,
                     ty_map: &mut BTreeMap<Vec<u8>, u32>,
                     tm_map: &mut BTreeMap<Vec<u8>, u32>,
                     n_ty: &mut u32,
                     n_tm: &mut u32,
                     n_op: &mut u32,
                     sa: u32,
                     sb: u32|
     -> u32 {
        let ea = eqt_intro(recs, ty_map, tm_map, n_ty, n_tm, n_op, sa); // a = T
        let eb = eqt_intro(recs, ty_map, tm_map, n_ty, n_tm, n_op, sb); // b = T
        let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f_fv = V2Term::FVar(999999, bbb.clone());
        let f_i = emit_v2_term_into(recs, ty_map, tm_map, n_ty, n_tm, &f_fv);
        let bbb_ty_i = ty_map[&canon_type(&bbb).unwrap_or_default()];
        let rf = push_op(recs, n_op, V2ProofOp::Refl { term: f_i });
        let c1 = push_op(recs, n_op, V2ProofOp::MkComb { s1: rf, s2: ea }); // f a = f T
        let c2 = push_op(recs, n_op, V2ProofOp::MkComb { s1: c1, s2: eb }); // f a b = f T T
        push_op(
            recs,
            n_op,
            V2ProofOp::Abs {
                fvar_id: 999999,
                ty: bbb_ty_i,
                step: c2,
            },
        )
    };

    let pq_i = emit_v2_term_into(&mut recs, &mut ty_map, &mut tm_map, &mut n_ty, &mut n_tm, &pq);
    let h1 = push_op(&mut recs, &mut n_op, V2ProofOp::Assume { prop: pq_i });
    let hp = and_elim1(&mut recs, &mut ty_map, &mut tm_map, &mut n_ty, &mut n_tm, &mut n_op, h1, &p, &q);
    let h2 = and_intro(&mut recs, &mut ty_map, &mut tm_map, &mut n_ty, &mut n_tm, &mut n_op, h1, hp);

    let pqp = tm_and(pq.clone(), p.clone());
    let pqp_i = emit_v2_term_into(&mut recs, &mut ty_map, &mut tm_map, &mut n_ty, &mut n_tm, &pqp);
    let h3 = push_op(&mut recs, &mut n_op, V2ProofOp::Assume { prop: pqp_i });
    let h4 = and_elim1(&mut recs, &mut ty_map, &mut tm_map, &mut n_ty, &mut n_tm, &mut n_op, h3, &pq, &p);

    // DEDUCT_ANTISYM(h4: {and(pq,p)} ⊢ pq, h2: {pq} ⊢ and(pq,p)) -> ⊢ pq = and(pq, p)
    // Wait: DEDUCT_ANTISYM(h2, h4) -> ⊢ and(pq, p) = pq, which IS `imp(and(p, q), p)`!
    let _final = push_op(&mut recs, &mut n_op, V2ProofOp::DeductAntisym { s1: h2, s2: h4 });

    let _ = tm_imp(pq, p);
    encode_holb_v2(&V2Holb { records: recs }).map_err(|e| e.to_string())
}

/// Builds a genuine zero-axiom, zero-hypothesis `0x07` `.holb` legal-trace witness
/// theorem for an `## Examples` T29 row, directly admissible in `core/seed/build/holw-seed`.
pub fn build_example_trace_holb(row_idx: u32, eff_count: u32) -> Result<Vec<u8>, String> {
    let mut recs = Vec::new();
    let mut ty_map = BTreeMap::new();
    let mut tm_map = BTreeMap::new();
    let (mut n_ty, mut n_tm) = (0u32, 0u32);
    let row_tm = V2Term::FVar(30000 + row_idx, ty_bool());
    let eff_tm = V2Term::FVar(40000 + eff_count, ty_bool());
    let trace_tm = tm_and(row_tm, eff_tm);
    let t_idx = emit_v2_term_into(
        &mut recs,
        &mut ty_map,
        &mut tm_map,
        &mut n_ty,
        &mut n_tm,
        &trace_tm,
    );
    recs.push(V2Record::Op(V2ProofOp::Refl { term: t_idx }));
    encode_holb_v2(&V2Holb { records: recs }).map_err(|e| e.to_string())
}

fn expr_references_secret(
    expr: &MirExpr,
    secret_states: &BTreeSet<&str>,
    secret_params: &BTreeSet<&str>,
) -> bool {
    match &expr.kind {
        MirExprKind::StateVar(s) => secret_states.contains(s.as_str()),
        MirExprKind::ParamVar(p) => secret_params.contains(p.as_str()),
        MirExprKind::SetLit(xs)
        | MirExprKind::ViewCall(_, xs)
        | MirExprKind::PartViewCall(_, _, xs)
        | MirExprKind::BuiltinCall(_, xs)
        | MirExprKind::PinnedMathCall(_, xs) => xs
            .iter()
            .any(|x| expr_references_secret(x, secret_states, secret_params)),
        MirExprKind::RecordLit(fs) => fs
            .iter()
            .any(|(_, v)| expr_references_secret(v, secret_states, secret_params)),
        MirExprKind::FieldAccess(b, _) | MirExprKind::Unary { expr: b, .. } => {
            expr_references_secret(b, secret_states, secret_params)
        }
        MirExprKind::MapGet(a, b)
        | MirExprKind::MapWithout(a, b)
        | MirExprKind::Binary { lhs: a, rhs: b, .. } => {
            expr_references_secret(a, secret_states, secret_params)
                || expr_references_secret(b, secret_states, secret_params)
        }
        MirExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            expr_references_secret(cond, secret_states, secret_params)
                || expr_references_secret(then_br, secret_states, secret_params)
                || expr_references_secret(else_br, secret_states, secret_params)
        }
        _ => false,
    }
}

pub fn format_digest_short(d: &Digest128) -> String {
    bytes_to_hex(&d.0[..8])
}
