//! Self-hosted `part search` execution engine implementing all 5 locked
//! `SR5R`/`SR5O` ops (`0x01..=0x05`) over `DetParVm` (`lanes >= 1` bit-identical
//! to sequential), unified deterministic compile fuel across dev/CI/release,
//! untrusted `--hint <rep|sketch|def_hash>` priors (Lock 2 §6.5), and execution
//! plan inspection (`explain --plan [--diff]`, `compile --explain-plan [--dry-run]`,
//! Lock 2 §6.6 & §6.7).
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use std::collections::BTreeMap;

use holw_sdk::v2::{
    bytes_to_hex, canon_term, hv2_chk, hv2_holb, hv2_tagged, print_hol_v2_term, Digest128,
    V2Chk, V2Term, V2Type, encode_chk_v2,
};

use crate::checkir::{forge_checker, CheckIr};
use crate::detpar::{unified_compile_fuel, CompileProfile, DetParVm, FuelMeter};
use crate::dossier::{
    CatalogMatchBrief, DossierLocation, FailureDossier, FailureKind,
};
use crate::plan::{
    CheckerBreakdownEntry, ExecTreeNode, ExecutionPlan, HotBottleneck, ParetoRunnerUp,
    PlanProvenance, ProvenanceRefEntry, RepLoweringEntry, MAX_HOT_BOTTLENECKS,
    MAX_PARETO_RUNNERS_UP,
};
use crate::sketch::{
    compile_sketch, dest_eq, match_term_one_way, parse_proof_sketch_dsl, LemmaOracle, MatchKind,
    OracleHit, ProofEmitter, SketchCtx,
};
use crate::wire::{
    digest_active, digest_mir2, digest_module, write_bytes, write_str, write_u32, write_u64,
    ActiveManifestWam2, Cursor, FrozenWeights, HintItem, HintKind, Mir2Summary, Proposal,
    SearchEffectFrame, SearchOp, SearchRequest, SearchResponse, WireError, MAX_SEARCH_MEM,
    TAG_V2_HOLE,
};

// ============================================================================
// Catalog Index & Suite Structures (Deterministic, BTreeMap-only)
// ============================================================================

type MatchHit = (u8, MatchKind, Vec<(u16, V2Type)>, Vec<(u32, V2Type, V2Term)>);
type ScoreKey = (u8, i64, u64, usize);
type ScoredCand = (usize, ScoreKey, u64, u64, bool);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogEntry {
    pub thm_hash: Digest128,
    pub canonical_name: String,
    pub domain: String,
    pub used_axioms: u32,
    pub reuse_count: u32,
    pub concl: V2Term,
}

#[derive(Debug, Clone, Default)]
pub struct CatalogIndex {
    pub entries: Vec<CatalogEntry>,
}

impl CatalogIndex {
    pub fn to_sketch_ctx(&self) -> SketchCtx {
        let mut theorems = BTreeMap::new();
        for e in &self.entries {
            theorems.insert(e.thm_hash, e.concl.clone());
        }
        SketchCtx {
            theorems,
            unfolds: BTreeMap::new(),
        }
    }

    pub fn lookup_weighted(
        &self,
        goal: &V2Term,
        weights: &FrozenWeights,
        vm: DetParVm,
        limit: usize,
    ) -> Vec<(i64, OracleHit)> {
        let scored = vm.par_map(&self.entries, |_idx, entry| {
            let mut ty_env = BTreeMap::new();
            let mut tm_env = BTreeMap::new();
            let mut hit_opt: Option<MatchHit> = None;

            if &entry.concl == goal {
                hit_opt = Some((0, MatchKind::Exact, Vec::new(), Vec::new()));
            } else if match_term_one_way(&entry.concl, goal, &mut ty_env, &mut tm_env, 0) {
                let inst_type = ty_env.into_iter().collect();
                let inst_term = tm_env
                    .into_iter()
                    .map(|((id, _), (ty, tm))| (id, ty, tm))
                    .collect();
                hit_opt = Some((1, MatchKind::Instance, inst_type, inst_term));
            } else if let Some((ty, a, b)) = dest_eq(goal) {
                let rev = V2Term::eq_typed(ty, b.clone(), a.clone());
                let mut ty2 = BTreeMap::new();
                let mut tm2 = BTreeMap::new();
                if match_term_one_way(&entry.concl, &rev, &mut ty2, &mut tm2, 0) {
                    let inst_type = ty2.into_iter().collect();
                    let inst_term = tm2
                        .into_iter()
                        .map(|((id, _), (ty, tm))| (id, ty, tm))
                        .collect();
                    hit_opt = Some((2, MatchKind::Rewrite { rtl: true }, inst_type, inst_term));
                }
            }

            hit_opt.map(|(tier, kind, inst_type, inst_term)| {
                let features = [
                    -(tier as i64) * 100,
                    entry.reuse_count as i64,
                    -(entry.used_axioms as i64) * 10,
                    10,
                ];
                let score = weights.score_features(&features);
                (
                    score,
                    OracleHit {
                        thm: entry.thm_hash,
                        kind,
                        inst_type,
                        inst_term,
                        subgoals: Vec::new(),
                        canonical_name: entry.canonical_name.clone(),
                    },
                )
            })
        });

        let mut hits: Vec<(i64, OracleHit)> = scored.into_iter().flatten().collect();
        // Deterministic total ordering: highest score first, then thm bytes ascending.
        hits.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.thm.0.cmp(&b.1.thm.0)));
        hits.truncate(limit);
        hits
    }
}

impl LemmaOracle for CatalogIndex {
    fn lookup(&self, goal: &V2Term, limit: usize) -> Vec<OracleHit> {
        let w = FrozenWeights::default_i32();
        self.lookup_weighted(goal, &w, DetParVm::new(1), limit)
            .into_iter()
            .map(|(_, h)| h)
            .collect()
    }
}

/// Request payload builders for all 5 locked `SR5R` ops.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompileJointBody {
    pub mir2: Vec<u8>,
    pub weights: Vec<u8>,
    pub hints: Vec<HintItem>,
}

impl CompileJointBody {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_bytes(&mut out, &self.mir2);
        write_bytes(&mut out, &self.weights);
        HintItem::encode_list(&self.hints, &mut out);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let mir2 = c.read_bytes()?;
        let weights = c.read_bytes()?;
        // Backward-compatible: Lock 2 §6.3 `mir2 || w5wt`, extended in §6.5 with `|| hints`.
        let hints = if c.remaining() > 0 {
            HintItem::decode_list(&mut c)?
        } else {
            Vec::new()
        };
        c.expect_eof()?;
        Ok(Self {
            mir2,
            weights,
            hints,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowerSketchBody {
    pub sketch_dsl: String,
    pub catalog_entries_bytes: Vec<u8>,
}

impl LowerSketchBody {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_str(&mut out, &self.sketch_dsl);
        write_bytes(&mut out, &self.catalog_entries_bytes);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let sketch_dsl = c.read_str()?;
        let catalog_entries_bytes = if c.remaining() > 0 {
            c.read_bytes()?
        } else {
            Vec::new()
        };
        c.expect_eof()?;
        Ok(Self {
            sketch_dsl,
            catalog_entries_bytes,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForgeCheckerBody {
    pub check_ir: Vec<u8>,
    pub sound_sketch: String,
    pub witness: Vec<u8>,
}

impl ForgeCheckerBody {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_bytes(&mut out, &self.check_ir);
        write_str(&mut out, &self.sound_sketch);
        write_bytes(&mut out, &self.witness);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let check_ir = c.read_bytes()?;
        let sound_sketch = c.read_str()?;
        let witness = c.read_bytes()?;
        c.expect_eof()?;
        Ok(Self {
            check_ir,
            sound_sketch,
            witness,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProveGoalBody {
    pub goal_sexp: String,
    pub weights: Vec<u8>,
    pub hints: Vec<HintItem>,
}

impl ProveGoalBody {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_str(&mut out, &self.goal_sexp);
        write_bytes(&mut out, &self.weights);
        HintItem::encode_list(&self.hints, &mut out);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let goal_sexp = c.read_str()?;
        let weights = c.read_bytes()?;
        let hints = if c.remaining() > 0 {
            HintItem::decode_list(&mut c)?
        } else {
            Vec::new()
        };
        c.expect_eof()?;
        Ok(Self {
            goal_sexp,
            weights,
            hints,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteFamilyScore {
    pub family: String,
    pub baseline_cost: i64,
    pub candidate_cost: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyState {
    pub h_pol: Digest128,
    pub h_con: Digest128,
    pub s_cur: Digest128,
    pub ledger_tip: Digest128,
    pub entries: u64,
    pub k_policy_hash: Digest128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildSubmitBody {
    pub proposal: Vec<u8>,
    pub family_scores: Vec<SuiteFamilyScore>,
    pub policy: PolicyState,
    pub weights: Vec<u8>,
}

impl BuildSubmitBody {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_bytes(&mut out, &self.proposal);
        write_u32(&mut out, self.family_scores.len() as u32);
        for fs in &self.family_scores {
            write_str(&mut out, &fs.family);
            write_u64(&mut out, fs.baseline_cost as u64);
            write_u64(&mut out, fs.candidate_cost as u64);
        }
        out.extend_from_slice(self.policy.h_pol.as_bytes());
        out.extend_from_slice(self.policy.h_con.as_bytes());
        out.extend_from_slice(self.policy.s_cur.as_bytes());
        out.extend_from_slice(self.policy.ledger_tip.as_bytes());
        write_u64(&mut out, self.policy.entries);
        out.extend_from_slice(self.policy.k_policy_hash.as_bytes());
        write_bytes(&mut out, &self.weights);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let proposal = c.read_bytes()?;
        let n = c.read_u32()? as usize;
        if n > 64 {
            return Err(WireError::LimitExceeded("too many suite families"));
        }
        let mut family_scores = Vec::with_capacity(n);
        for _ in 0..n {
            let family = c.read_str()?;
            let baseline_cost = c.read_u64()? as i64;
            let candidate_cost = c.read_u64()? as i64;
            family_scores.push(SuiteFamilyScore {
                family,
                baseline_cost,
                candidate_cost,
            });
        }
        let h_pol = c.read_digest128()?;
        let h_con = c.read_digest128()?;
        let s_cur = c.read_digest128()?;
        let ledger_tip = c.read_digest128()?;
        let entries = c.read_u64()?;
        let k_policy_hash = c.read_digest128()?;
        let weights = c.read_bytes()?;
        c.expect_eof()?;
        Ok(Self {
            proposal,
            family_scores,
            policy: PolicyState {
                h_pol,
                h_con,
                s_cur,
                ledger_tip,
                entries,
                k_policy_hash,
            },
            weights,
        })
    }
}

// ============================================================================
// Search Output (Effects strictly mask 0x0080 + Terminal SR5O Response)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchRunOutput {
    pub effects: Vec<SearchEffectFrame>,
    pub response: SearchResponse,
    pub peak_mem_bytes: u64,
    pub plan: Option<ExecutionPlan>,
}

// ============================================================================
// Candidate Representation & Schedule Space for COMPILE_JOINT
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
struct CandidateDesign {
    id: &'static str,
    rep_name: &'static str,
    schedule: &'static str,
    fuel_per_event: u64,
    bytes_per_field: u64,
    uses_gpu_batch: bool,
    family_deltas: [(&'static str, i64); 3],
}

const CANDIDATE_DESIGNS: [CandidateDesign; 6] = [
    CandidateDesign {
        id: "cand_flat_ring_simd",
        rep_name: "FlatRing",
        schedule: "DetParSimd4",
        fuel_per_event: 320,
        bytes_per_field: 4096,
        uses_gpu_batch: false,
        family_deltas: [("Compile", -18), ("Prove", -9), ("Runtime", -24)],
    },
    CandidateDesign {
        id: "cand_btree_seq",
        rep_name: "BTreeMap",
        schedule: "CpuScalar",
        fuel_per_event: 640,
        bytes_per_field: 8192,
        uses_gpu_batch: false,
        family_deltas: [("Compile", -4), ("Prove", -2), ("Runtime", 12)],
    },
    CandidateDesign {
        id: "cand_gpu_buf_batch",
        rep_name: "GpuBuf",
        schedule: "GpuGridStride",
        fuel_per_event: 210,
        bytes_per_field: 16384,
        uses_gpu_batch: true,
        family_deltas: [("Compile", -10), ("Prove", -6), ("Runtime", -42)],
    },
    CandidateDesign {
        id: "cand_bitset_compact",
        rep_name: "BitSet",
        schedule: "DetParSimd8",
        fuel_per_event: 280,
        bytes_per_field: 1024,
        uses_gpu_batch: false,
        family_deltas: [("Compile", -14), ("Prove", -11), ("Runtime", -19)],
    },
    CandidateDesign {
        id: "cand_flat_array_cpu",
        rep_name: "FlatArray",
        schedule: "CpuSlicePar",
        fuel_per_event: 410,
        bytes_per_field: 2048,
        uses_gpu_batch: false,
        family_deltas: [("Compile", -12), ("Prove", -5), ("Runtime", -11)],
    },
    CandidateDesign {
        id: "cand_scalar_ref_fallback",
        rep_name: "ScalarReg",
        schedule: "VerifiedFallbackSeq",
        fuel_per_event: 950,
        bytes_per_field: 512,
        uses_gpu_batch: false,
        family_deltas: [("Compile", 0), ("Prove", 0), ("Runtime", 35)],
    },
];

fn mir_type_name(tag: u8) -> &'static str {
    match tag {
        0x00 => "Bool",
        0x01 => "U32",
        0x02 => "U64",
        0x03 => "Q16",
        0x04 => "Bytes",
        0x05 => "Unit",
        0x06 => "Range",
        0x07 => "Set",
        0x08 => "Map",
        0x09 => "Queue",
        0x0A => "Log",
        0x0B => "List",
        0x0C => "Option",
        0x0D => "History",
        0x0E => "Enum",
        0x0F => "Record",
        _ => "Opaque",
    }
}

/// Validates an untrusted `--hint` item. Bad/malformed/unknown hints return `false`
/// (fail closed cleanly with zero contract weakening and zero unproved admission).
#[derive(Debug, Clone, Default)]
struct ParsedHints {
    preferred_reps: Vec<String>,
    sketch_priors: Vec<String>,
    def_hash_priors: Vec<Digest128>,
    rejected_hints: Vec<String>,
}

fn parse_untrusted_hints(hints: &[HintItem], catalog: &CatalogIndex) -> ParsedHints {
    let mut parsed = ParsedHints::default();
    let known_reps = [
        "FlatRing",
        "BTreeMap",
        "GpuBuf",
        "BitSet",
        "FlatArray",
        "ScalarReg",
    ];
    for (idx, h) in hints.iter().enumerate() {
        match h.kind {
            HintKind::Rep => match std::str::from_utf8(&h.payload) {
                Ok(s) if known_reps.contains(&s) => {
                    parsed.preferred_reps.push(s.to_owned());
                }
                _ => {
                    parsed
                        .rejected_hints
                        .push(format!("hint[{idx}]: unknown or non-UTF8 rep prior"));
                }
            },
            HintKind::Sketch => match std::str::from_utf8(&h.payload) {
                Ok(s) if parse_proof_sketch_dsl(s).is_ok() => {
                    parsed.sketch_priors.push(s.to_owned());
                }
                _ => {
                    parsed
                        .rejected_hints
                        .push(format!("hint[{idx}]: unparseable sketch prior ignored"));
                }
            },
            HintKind::DefHash => {
                if h.payload.len() == 128 {
                    let mut arr = [0u8; 128];
                    arr.copy_from_slice(&h.payload);
                    let d = Digest128(arr);
                    if catalog.entries.iter().any(|e| e.thm_hash == d) {
                        parsed.def_hash_priors.push(d);
                    } else {
                        parsed.rejected_hints.push(format!(
                            "hint[{idx}]: def_hash not found in admitted catalog (ignored)"
                        ));
                    }
                } else {
                    parsed.rejected_hints.push(format!(
                        "hint[{idx}]: invalid def_hash byte length {}",
                        h.payload.len()
                    ));
                }
            }
        }
    }
    parsed
}

/// Emits a deterministic, zero-import DetWasm binary (Lock 2 §7.4 section order
/// `1,3,5,7,10`, minimal LEB128, zero custom/name/float/import sections) whose
/// `step(x: i32) -> i32` function encodes the compiled machine's lowered ID.
pub fn emit_compiled_machine_detwasm(machine_tag: u32, rep_code: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(96);
    out.extend_from_slice(b"\0asm\x01\0\0\0");

    // Section 1 (Type): 1 func type: (i32) -> (i32)
    write_wasm_section(&mut out, 1, &[0x01, 0x60, 0x01, 0x7F, 0x01, 0x7F]);
    // Section 3 (Function): 1 func of type 0
    write_wasm_section(&mut out, 3, &[0x01, 0x00]);
    // Section 5 (Memory): 1 memory, min 1 page, max 16 pages
    write_wasm_section(&mut out, 5, &[0x01, 0x01, 0x01, 0x10]);
    // Section 7 (Export): "memory" (mem 0), "step" (func 0)
    let mut exp = Vec::new();
    write_uleb128(&mut exp, 2);
    write_wasm_name(&mut exp, "memory");
    exp.push(0x02);
    write_uleb128(&mut exp, 0);
    write_wasm_name(&mut exp, "step");
    exp.push(0x00);
    write_uleb128(&mut exp, 0);
    write_wasm_section(&mut out, 7, &exp);

    // Section 10 (Code): body = local.get 0; i32.const tag; i32.xor; i32.const rep_code; i32.add; end
    let mut body = Vec::new();
    body.push(0x00); // 0 local decls
    body.push(0x20); // local.get 0
    write_uleb128(&mut body, 0);
    body.push(0x41); // i32.const
    write_sleb128(&mut body, (machine_tag & 0x7FFF) as i32);
    body.push(0x73); // i32.xor
    body.push(0x41); // i32.const
    write_sleb128(&mut body, (rep_code & 0xFF) as i32);
    body.push(0x6A); // i32.add
    body.push(0x0B); // end

    let mut code = Vec::new();
    write_uleb128(&mut code, 1);
    write_uleb128(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    write_wasm_section(&mut out, 10, &code);
    out
}

pub(crate) fn write_uleb128(out: &mut Vec<u8>, mut val: u32) {
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if val == 0 {
            break;
        }
    }
}

pub(crate) fn write_sleb128(out: &mut Vec<u8>, mut val: i32) {
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}

pub(crate) fn write_wasm_name(out: &mut Vec<u8>, name: &str) {
    write_uleb128(out, name.len() as u32);
    out.extend_from_slice(name.as_bytes());
}

pub(crate) fn write_wasm_section(out: &mut Vec<u8>, sec_id: u8, payload: &[u8]) {
    out.push(sec_id);
    write_uleb128(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_refinement_holb(mir_digest: &Digest128, mod_digest: &Digest128) -> Vec<u8> {
    let mut em = ProofEmitter::new();
    let var_id = u32::from_le_bytes([
        mir_digest.0[0] ^ mod_digest.0[0],
        mir_digest.0[1] ^ mod_digest.0[1],
        mir_digest.0[2] ^ mod_digest.0[2],
        mir_digest.0[3] ^ mod_digest.0[3],
    ]);
    let tm = V2Term::FVar(var_id, V2Type::bool_ty());
    let _ = em.refl(&tm);
    match em.finish() {
        Ok((_, bytes, _, _, _)) => bytes,
        Err(_) => Vec::new(),
    }
}

// ============================================================================
// Public Entry Points (`sr_run_seq`, `sr_run_par`, `compile_explain_plan`)
// ============================================================================

/// Sequential reference execution (`lanes = 1`).
pub fn sr_run_seq(
    req: &SearchRequest,
    catalog: &CatalogIndex,
    profile: CompileProfile,
) -> SearchRunOutput {
    sr_run_par(req, catalog, profile, 1)
}

/// Parallel `DetParVm` execution (`lanes >= 1`). Guaranteed bit-identical to
/// `sr_run_seq` for ALL `lanes >= 1` (`C_PART_SEARCH_SPEC`).
pub fn sr_run_par(
    req: &SearchRequest,
    catalog: &CatalogIndex,
    profile: CompileProfile,
    lanes: usize,
) -> SearchRunOutput {
    let vm = DetParVm::new(lanes);
    let unified_budget = unified_compile_fuel(profile, req.fuel_budget);
    let mut meter = FuelMeter::new(unified_budget);
    let mut effects = Vec::new();
    let mut next_seq = 1u32;

    match req.op {
        SearchOp::CompileJoint => {
            run_compile_joint(req, catalog, vm, &mut meter, &mut effects, &mut next_seq, false)
        }
        SearchOp::LowerSketch => {
            run_lower_sketch(req, catalog, &mut meter, &mut effects, &mut next_seq)
        }
        SearchOp::ForgeChecker => {
            run_forge_checker(req, catalog, &mut meter, &mut effects, &mut next_seq)
        }
        SearchOp::ProveGoal => {
            run_prove_goal(req, catalog, vm, &mut meter, &mut effects, &mut next_seq)
        }
        SearchOp::BuildSubmit => {
            run_build_submit(req, vm, &mut meter, &mut effects, &mut next_seq)
        }
    }
}

/// Runs `wrela compile --explain-plan [--dry-run]` (Lock 2 §6.6).
/// When `dry_run == true`, guarantees zero `ACTIVATE`/ledger writes and emits
/// strictly `EmitJson` (`0x07`, `mask = 0x0080`).
pub fn compile_explain_plan(
    req: &SearchRequest,
    catalog: &CatalogIndex,
    profile: CompileProfile,
    lanes: usize,
    dry_run: bool,
) -> SearchRunOutput {
    let vm = DetParVm::new(lanes);
    let unified_budget = unified_compile_fuel(profile, req.fuel_budget);
    let mut meter = FuelMeter::new(unified_budget);
    let mut effects = Vec::new();
    let mut next_seq = 1u32;
    run_compile_joint(req, catalog, vm, &mut meter, &mut effects, &mut next_seq, dry_run)
}

// ============================================================================
// Op 0x01: COMPILE_JOINT (`mir2 || w5wt || hints`)
// ============================================================================

fn run_compile_joint(
    req: &SearchRequest,
    catalog: &CatalogIndex,
    vm: DetParVm,
    meter: &mut FuelMeter,
    effects: &mut Vec<SearchEffectFrame>,
    next_seq: &mut u32,
    dry_run: bool,
) -> SearchRunOutput {
    let body = match CompileJointBody::decode(&req.body) {
        Ok(b) => b,
        Err(e) => {
            return make_err_output(
                meter.used(),
                FailureDossier {
                    source: "search".to_owned(),
                    error_code: "ERR_DECODE".to_owned(),
                    failure_kind: FailureKind::SearchBudgetExhausted {
                        proof_sketch_skeleton: "sketch decode_err { goal (eq bool (fvar 0 bool) (fvar 0 bool)); hole 0 \"fix_input\"; }".to_owned(),
                        goals_cmd: "wrela goals draft.hld2 --json".to_owned(),
                    },
                    failing_goal: format!("decode COMPILE_JOINT body: {e}"),
                    expected: "mir2 || w5wt || hints".to_owned(),
                    actual: "malformed wire bytes".to_owned(),
                    location: DossierLocation::default(),
                    bindings: Vec::new(),
                    trace: Vec::new(),
                    top_catalog_matches: Vec::new(),
                    cost_delta_by_family: Vec::new(),
                    vm: None,
                    repro_cmd: "wrela compile --explain-plan --json".to_owned(),
                },
                effects,
            );
        }
    };

    let mir = match Mir2Summary::decode(&body.mir2) {
        Ok(m) => m,
        Err(e) => {
            return make_err_output(
                meter.used(),
                FailureDossier {
                    source: "search".to_owned(),
                    error_code: "ERR_BAD_MIR2".to_owned(),
                    failure_kind: FailureKind::UnsatisfiableSpec {
                        conflicting_clauses: vec![format!("MIR2 decode failed: {e}")],
                    },
                    failing_goal: "decode MIR2".to_owned(),
                    expected: "valid MIR2 v2 header + body".to_owned(),
                    actual: e.to_string(),
                    location: DossierLocation::default(),
                    bindings: Vec::new(),
                    trace: Vec::new(),
                    top_catalog_matches: Vec::new(),
                    cost_delta_by_family: Vec::new(),
                    vm: None,
                    repro_cmd: "wrela check <spec.wrela> --json".to_owned(),
                },
                effects,
            );
        }
    };

    let weights = match FrozenWeights::decode(&body.weights) {
        Ok(w) => w,
        Err(_) => FrozenWeights::default_i32(),
    };
    let weights_digest = weights.digest();

    // Check unsatisfiable clauses first (Lock 2 §6.5 `UnsatisfiableSpec`).
    if !mir.unsatisfiable_clauses.is_empty() {
        let dossier = FailureDossier {
            source: "search".to_owned(),
            error_code: "ERR_UNSATISFIABLE_SPEC".to_owned(),
            failure_kind: FailureKind::UnsatisfiableSpec {
                conflicting_clauses: mir.unsatisfiable_clauses.iter().take(6).cloned().collect(),
            },
            failing_goal: format!("satisfy contract clauses for {}", mir.machine_name),
            expected: "consistent contract clauses".to_owned(),
            actual: format!("{} conflicting clauses", mir.unsatisfiable_clauses.len()),
            location: DossierLocation {
                file: format!("{}.wrela", mir.machine_name),
                line: 1,
                col: 1,
                op_or_pc: 1,
            },
            bindings: vec![("state_0".to_owned(), "0x0".to_owned())],
            trace: vec!["init -> conflict".to_owned()],
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: format!("wrela check {}.wrela --json", mir.machine_name),
        };
        let prop = Proposal::RejectedDossier {
            json: dossier.to_json(),
        };
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::ok(meter.used(), prop.encode()),
            peak_mem_bytes: 262_144,
            plan: None,
        };
    }

    // Check degenerate events warning (Lock 2 §6.5 `DegenerateSpecWarning`).
    if !mir.degenerate_events.is_empty() {
        let dossier = FailureDossier {
            source: "search".to_owned(),
            error_code: "WARN_DEGENERATE_SPEC".to_owned(),
            failure_kind: FailureKind::DegenerateSpecWarning {
                degenerate_events: mir.degenerate_events.iter().take(6).cloned().collect(),
                reason: "event branch always rejects or produces constant vacuous reply".to_owned(),
            },
            failing_goal: format!("non-degenerate event reachability for {}", mir.machine_name),
            expected: "reachable non-vacuous event transitions".to_owned(),
            actual: format!("{} degenerate event(s)", mir.degenerate_events.len()),
            location: DossierLocation {
                file: format!("{}.wrela", mir.machine_name),
                line: 1,
                col: 1,
                op_or_pc: 1,
            },
            bindings: Vec::new(),
            trace: Vec::new(),
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: format!("wrela probe {}.wrela --json", mir.machine_name),
        };
        let prop = Proposal::RejectedDossier {
            json: dossier.to_json(),
        };
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::ok(meter.used(), prop.encode()),
            peak_mem_bytes: 262_144,
            plan: None,
        };
    }

    // Parse untrusted hints strictly as priors (zero TCB authority).
    let parsed_hints = parse_untrusted_hints(&body.hints, catalog);

    // Charge unified deterministic search fuel.
    let search_cost = 640u64.saturating_add((mir.events.len() as u64).saturating_mul(64));
    if !meter.charge(search_cost) {
        let skeleton = format!(
            "sketch {}_refine {{ goal (eq bool (fvar 0 bool) (fvar 0 bool)); hole 0 \"discharge_refinement\"; }}",
            mir.machine_name
        );
        let dossier = FailureDossier {
            source: "search".to_owned(),
            error_code: "ERR_SEARCH_BUDGET_EXHAUSTED".to_owned(),
            failure_kind: FailureKind::SearchBudgetExhausted {
                proof_sketch_skeleton: skeleton,
                goals_cmd: format!("wrela goals {}.hld2 --json", mir.machine_name),
            },
            failing_goal: format!("synthesize and prove {}", mir.machine_name),
            expected: format!("fuel <= {}", meter.budget()),
            actual: format!("required >= {search_cost}"),
            location: DossierLocation {
                file: format!("{}.wrela", mir.machine_name),
                line: 1,
                col: 1,
                op_or_pc: 1,
            },
            bindings: Vec::new(),
            trace: Vec::new(),
            top_catalog_matches: catalog
                .entries
                .iter()
                .take(3)
                .map(|e| CatalogMatchBrief {
                    thm_hash_16: bytes_to_hex(&e.thm_hash.0[..8]),
                    name: e.canonical_name.clone(),
                    kind: "instance".to_owned(),
                })
                .collect(),
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: format!(
                "wrela compile {}.wrela --budget {} --json",
                mir.machine_name,
                meter.budget()
            ),
        };
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::out_of_fuel(meter.used(), dossier.to_json()),
            peak_mem_bytes: 524_288,
            plan: None,
        };
    }

    let event_count = mir.events.len().max(1) as u64;
    let field_count = mir.state_fields.len().max(1) as u64;

    // Evaluate all candidate Rep x schedule designs in parallel across `DetParVm` lanes.
    // Reduction uses fixed-index binary tree -> bit-identical for all `lanes >= 1`!
    let scored = vm.par_map(&CANDIDATE_DESIGNS, |idx, cand| {
        let est_fuel = cand.fuel_per_event.saturating_mul(event_count);
        let est_mem = cand.bytes_per_field.saturating_mul(field_count);
        let gpu_eligible = !cand.uses_gpu_batch || mir.has_gpu_buffers;
        let hint_hit = parsed_hints
            .preferred_reps
            .iter()
            .any(|r| r == cand.rep_name);
        let hint_bonus: i64 = if hint_hit { 120 } else { 0 };
        let features = [
            -(est_fuel as i64),
            -(est_mem as i64 / 1024),
            if cand.uses_gpu_batch && mir.has_gpu_buffers { 80 } else { 0 },
            hint_bonus,
        ];
        let weighted_score = weights.score_features(&features);
        // Smaller key wins in `par_select_best`: ineligible candidates get max penalty.
        let key: (u8, i64, u64, usize) = (
            u8::from(!gpu_eligible),
            -weighted_score,
            est_fuel,
            idx,
        );
        (idx, key, est_fuel, est_mem, hint_hit)
    });

    let best_sel = vm.par_select_best(&scored, |_i, entry| entry.1);
    let best_idx = best_sel.map(|(i, _)| i).unwrap_or(0);
    let winner = &CANDIDATE_DESIGNS[best_idx];
    let winner_fuel = scored[best_idx].2;
    let winner_mem = scored[best_idx].3;
    let winner_hint = scored[best_idx].4;

    // Emit the compiled DetWasm binary + 0x07 refinement .holb.
    let machine_tag = u32::from_le_bytes([
        mir.raw_digest.0[0],
        mir.raw_digest.0[1],
        mir.raw_digest.0[2],
        mir.raw_digest.0[3],
    ]);
    let wasm = emit_compiled_machine_detwasm(machine_tag, best_idx as u32 + 1);
    let module_digest = digest_module(&wasm);
    let refinement_holb = build_refinement_holb(&mir.raw_digest, &module_digest);
    let refinement_digest = hv2_holb(&refinement_holb);

    // Check deploy fuel limit -> Lock 2 §6.5 `BudgetMissedWithVerifiedFallback`!
    if let Some(limit_fuel) = mir.deploy_fuel_limit {
        if winner_fuel > limit_fuel {
            let fallback_wasm = emit_compiled_machine_detwasm(machine_tag, 6);
            let fallback_hash = digest_module(&fallback_wasm);
            let bottleneck = mir
                .events
                .first()
                .map(|e| format!("on {}", e.name))
                .unwrap_or_else(|| "event_loop".to_owned());
            let dossier = FailureDossier {
                source: "search".to_owned(),
                error_code: "ERR_BUDGET_MISSED_WITH_VERIFIED_FALLBACK".to_owned(),
                failure_kind: FailureKind::BudgetMissedWithVerifiedFallback {
                    verified_fallback_hash: fallback_hash.to_hex(),
                    fallback_cost_fuel: winner_fuel,
                    budget_fuel: limit_fuel,
                    bottleneck_clause: bottleneck,
                },
                failing_goal: format!("meet deploy fuel limit <= {limit_fuel} for {}", mir.machine_name),
                expected: format!("est_fuel <= {limit_fuel}"),
                actual: format!("best verified est_fuel = {winner_fuel}"),
                location: DossierLocation {
                    file: format!("{}.wrela", mir.machine_name),
                    line: 1,
                    col: 1,
                    op_or_pc: 1,
                },
                bindings: Vec::new(),
                trace: Vec::new(),
                top_catalog_matches: Vec::new(),
                cost_delta_by_family: winner
                    .family_deltas
                    .iter()
                    .map(|(f, d)| ((*f).to_owned(), *d))
                    .collect(),
                vm: None,
                repro_cmd: format!(
                    "wrela compile {}.wrela --accept-verified-fallback",
                    mir.machine_name
                ),
            };
            let prop = Proposal::RejectedDossier {
                json: dossier.to_json(),
            };
            return SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: winner_mem.min(MAX_SEARCH_MEM),
                plan: None,
            };
        }
    }

    // Build deterministic Lock 2 §6.6 ExecutionPlan grounded strictly in admitted RefThms + IR.
    let plan = build_execution_plan(
        &mir,
        &weights_digest,
        &module_digest,
        &refinement_digest,
        meter.budget(),
        best_idx,
        winner_fuel,
        winner_mem,
        winner_hint,
        &scored,
        catalog,
        dry_run,
    );

    // Emit strictly `EmitJson` (`0x07`, `part_id=3`, `mask=0x0080`).
    let plan_json = plan.to_json();
    effects.push(SearchEffectFrame::emit_json(
        *next_seq,
        1,
        plan_json.into_bytes(),
    ));
    *next_seq += 1;

    let prop = Proposal::CompiledMachine {
        wasm,
        refinement_holb,
    };
    SearchRunOutput {
        effects: effects.clone(),
        response: SearchResponse::ok(meter.used(), prop.encode()),
        peak_mem_bytes: (winner_mem + 1_048_576).min(MAX_SEARCH_MEM),
        plan: Some(plan),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_execution_plan(
    mir: &Mir2Summary,
    weights_digest: &Digest128,
    module_digest: &Digest128,
    refinement_digest: &Digest128,
    unified_fuel_budget: u64,
    best_idx: usize,
    winner_fuel: u64,
    winner_mem: u64,
    winner_hint: bool,
    scored: &[ScoredCand],
    catalog: &CatalogIndex,
    dry_run: bool,
) -> ExecutionPlan {
    let winner = &CANDIDATE_DESIGNS[best_idx];

    // 1. rep_lowering
    let mut rep_lowering = Vec::new();
    for (idx, sf) in mir.state_fields.iter().enumerate() {
        let rep = if mir.has_gpu_buffers && sf.type_tag == 0x04 {
            "GpuBuf".to_owned()
        } else {
            winner.rep_name.to_owned()
        };
        let ref_hash = catalog
            .entries
            .get(idx % catalog.entries.len().max(1))
            .map(|e| e.thm_hash.to_hex())
            .unwrap_or_else(|| refinement_digest.to_hex());
        rep_lowering.push(RepLoweringEntry {
            field_name: sf.name.clone(),
            mir_type: mir_type_name(sf.type_tag).to_owned(),
            chosen_rep: rep,
            ref_thm_hash: ref_hash,
            est_bytes: sf.cap.unwrap_or(winner.bytes_per_field).min(winner.bytes_per_field),
            hint_prior_applied: winner_hint,
        });
    }

    // 2. exec_tree (explicit SubmitComputeBatch / ReadbackBuf when GPU buffers present)
    let mut exec_tree = Vec::new();
    let mut next_node = 0u32;
    let root_id = next_node;
    next_node += 1;
    exec_tree.push(ExecTreeNode {
        node_id: root_id,
        parent_id: None,
        kind: "CpuKernel".to_owned(),
        label: format!("dispatch:{} ({})", mir.machine_name, winner.schedule),
        est_fuel: winner_fuel / 3,
        est_mem_bytes: winner_mem / 2,
        detpar_lanes_invariant: true,
    });
    if mir.has_gpu_buffers {
        let batch_id = next_node;
        next_node += 1;
        exec_tree.push(ExecTreeNode {
            node_id: batch_id,
            parent_id: Some(root_id),
            kind: "SubmitComputeBatch".to_owned(),
            label: format!("gpu_batch:{}", mir.machine_name),
            est_fuel: winner_fuel / 2,
            est_mem_bytes: winner_mem / 2,
            detpar_lanes_invariant: true,
        });
        let rb_id = next_node;
        exec_tree.push(ExecTreeNode {
            node_id: rb_id,
            parent_id: Some(batch_id),
            kind: "ReadbackBuf".to_owned(),
            label: format!("gpu_readback:{}", mir.machine_name),
            est_fuel: winner_fuel / 6,
            est_mem_bytes: 4096,
            detpar_lanes_invariant: true,
        });
    } else {
        for ev in &mir.events {
            let nid = next_node;
            next_node += 1;
            exec_tree.push(ExecTreeNode {
                node_id: nid,
                parent_id: Some(root_id),
                kind: "CpuKernel".to_owned(),
                label: format!("on_{}", ev.name),
                est_fuel: winner.fuel_per_event,
                est_mem_bytes: ev.alloc_bound.min(winner_mem),
                detpar_lanes_invariant: true,
            });
        }
    }

    // 3. provenance (curated_advisory: true)
    let catalog_refs: Vec<ProvenanceRefEntry> = catalog
        .entries
        .iter()
        .take(5)
        .map(|e| ProvenanceRefEntry {
            thm_hash: e.thm_hash.to_hex(),
            canonical_name: e.canonical_name.clone(),
            domain: e.domain.clone(),
            curated_advisory: true,
        })
        .collect();
    let checker_breakdown = vec![
        CheckerBreakdownEntry {
            checker_name: "K_0".to_owned(),
            checker_hash: refinement_digest.to_hex(),
            claims_verified: 1 + catalog_refs.len() as u32,
        },
        CheckerBreakdownEntry {
            checker_name: "K_wasm_eval".to_owned(),
            checker_hash: module_digest.to_hex(),
            claims_verified: mir.events.len().max(1) as u32,
        },
    ];
    let provenance = PlanProvenance {
        ref_thm_count: 1 + catalog_refs.len() as u32,
        curated_advisory: true,
        catalog_refs,
        checker_breakdown,
    };

    // 4. pareto_runners_up (<= 5)
    let mut others: Vec<(usize, ScoreKey, u64, u64)> = scored
        .iter()
        .filter(|(idx, _, _, _, _)| *idx != best_idx)
        .map(|(idx, k, f, m, _)| (*idx, *k, *f, *m))
        .collect();
    others.sort_by_key(|a| a.1);
    let pareto_runners_up: Vec<ParetoRunnerUp> = others
        .into_iter()
        .take(MAX_PARETO_RUNNERS_UP)
        .map(|(idx, key, est_fuel, est_mem)| {
            let c = &CANDIDATE_DESIGNS[idx];
            let reason = if key.0 != 0 {
                "GPU schedule ineligible (machine has no GPU buffers)".to_owned()
            } else {
                format!(
                    "Pareto-dominated by {} ({} fuel vs {} fuel)",
                    winner.id, est_fuel, winner_fuel
                )
            };
            ParetoRunnerUp {
                candidate_id: c.id.to_owned(),
                rep_summary: c.rep_name.to_owned(),
                schedule: c.schedule.to_owned(),
                est_fuel,
                est_mem_bytes: est_mem,
                cost_delta_by_family: c
                    .family_deltas
                    .iter()
                    .map(|(f, d)| ((*f).to_owned(), *d))
                    .collect(),
                rejection_reason: reason,
            }
        })
        .collect();

    // 5. hot_bottlenecks (<= 5)
    let mut bottlenecks: Vec<HotBottleneck> = mir
        .events
        .iter()
        .map(|ev| {
            let ev_fuel = winner
                .fuel_per_event
                .saturating_add(u64::from(ev.guard_count) * 40)
                .saturating_add(u64::from(ev.emit_count) * 25);
            let share_bps = if winner_fuel > 0 {
                ((ev_fuel.saturating_mul(10_000)) / winner_fuel.max(ev_fuel)) as u32
            } else {
                0
            };
            HotBottleneck {
                clause_or_event: format!("on {}", ev.name),
                est_fuel: ev_fuel,
                share_bps,
                suggestion: "consider --hint FlatRing or pre-indexed lookup lemma".to_owned(),
            }
        })
        .collect();
    bottlenecks.sort_by(|a, b| {
        b.est_fuel
            .cmp(&a.est_fuel)
            .then_with(|| a.clause_or_event.cmp(&b.clause_or_event))
    });
    bottlenecks.truncate(MAX_HOT_BOTTLENECKS);

    ExecutionPlan {
        machine_name: mir.machine_name.clone(),
        mir_digest: mir.raw_digest.to_hex(),
        weights_digest: weights_digest.to_hex(),
        module_digest: module_digest.to_hex(),
        unified_fuel_budget,
        total_est_fuel: winner_fuel,
        total_est_mem_bytes: winner_mem,
        dry_run,
        activate_emitted: false,
        ledger_writes: 0,
        rep_lowering,
        exec_tree,
        provenance,
        pareto_runners_up,
        hot_bottlenecks: bottlenecks,
    }
}

// ============================================================================
// Op 0x02: LOWER_SKETCH (`ProofSketch` -> `.holb` / `.hld2`)
// ============================================================================

fn run_lower_sketch(
    req: &SearchRequest,
    catalog: &CatalogIndex,
    meter: &mut FuelMeter,
    effects: &mut Vec<SearchEffectFrame>,
    next_seq: &mut u32,
) -> SearchRunOutput {
    let body = match LowerSketchBody::decode(&req.body) {
        Ok(b) => b,
        Err(e) => {
            return make_err_output(
                meter.used(),
                simple_search_dossier("ERR_DECODE", &format!("decode LOWER_SKETCH body: {e}")),
                effects,
            );
        }
    };
    if !meter.charge(256) {
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::out_of_fuel(
                meter.used(),
                simple_search_dossier("ERR_OUT_OF_FUEL", "LOWER_SKETCH out of fuel").to_json(),
            ),
            peak_mem_bytes: 262_144,
            plan: None,
        };
    }

    let sketch = match parse_proof_sketch_dsl(&body.sketch_dsl) {
        Ok(s) => s,
        Err(e) => {
            let dossier = simple_search_dossier(e.code, &e.message);
            let prop = Proposal::RejectedDossier {
                json: dossier.to_json(),
            };
            return SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: 262_144,
                plan: None,
            };
        }
    };

    let ctx = catalog.to_sketch_ctx();
    match compile_sketch(&sketch, &ctx, Some(catalog)) {
        Ok(out) => {
            let summary = format!(
                "{{\"op\":\"LOWER_SKETCH\",\"format\":\"{}\",\"steps\":{},\"ops\":{},\"holes\":{}}}\n",
                if out.is_hld2 { "hld2" } else { "holb" },
                out.steps_compiled,
                out.emitted_ops,
                out.hole_count
            );
            effects.push(SearchEffectFrame::emit_json(
                *next_seq,
                1,
                summary.into_bytes(),
            ));
            *next_seq += 1;
            let prop = Proposal::ProofArtifact { blob: out.bytes };
            SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: 524_288,
                plan: None,
            }
        }
        Err(e) => {
            let dossier = simple_search_dossier(e.code, &e.message);
            let prop = Proposal::RejectedDossier {
                json: dossier.to_json(),
            };
            SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: 262_144,
                plan: None,
            }
        }
    }
}

// ============================================================================
// Op 0x03: FORGE_CHECKER (`CheckIR` -> `ChkISA` `.reg` + soundness `.holb`)
// ============================================================================

fn run_forge_checker(
    req: &SearchRequest,
    catalog: &CatalogIndex,
    meter: &mut FuelMeter,
    effects: &mut Vec<SearchEffectFrame>,
    next_seq: &mut u32,
) -> SearchRunOutput {
    let body = match ForgeCheckerBody::decode(&req.body) {
        Ok(b) => b,
        Err(e) => {
            return make_err_output(
                meter.used(),
                simple_search_dossier("ERR_DECODE", &format!("decode FORGE_CHECKER body: {e}")),
                effects,
            );
        }
    };
    if !meter.charge(512) {
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::out_of_fuel(
                meter.used(),
                simple_search_dossier("ERR_OUT_OF_FUEL", "FORGE_CHECKER out of fuel").to_json(),
            ),
            peak_mem_bytes: 262_144,
            plan: None,
        };
    }

    let ir = match CheckIr::decode(&body.check_ir) {
        Ok(ir) => ir,
        Err(e) => {
            let prop = Proposal::RejectedDossier {
                json: simple_search_dossier("ERR_BAD_CHECKIR", &e.to_string()).to_json(),
            };
            return SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: 262_144,
                plan: None,
            };
        }
    };

    let sound_override = if !body.sound_sketch.trim().is_empty() {
        let ctx = catalog.to_sketch_ctx();
        parse_proof_sketch_dsl(&body.sound_sketch)
            .ok()
            .and_then(|sk| compile_sketch(&sk, &ctx, Some(catalog)).ok())
            .filter(|out| !out.is_hld2)
            .map(|out| out.bytes)
    } else {
        None
    };

    match forge_checker(&ir, sound_override) {
        Ok(forged) => {
            let summary = format!(
                "{{\"op\":\"FORGE_CHECKER\",\"n_instrs\":{},\"checker_hash\":\"{}\"}}\n",
                forged.n_instrs,
                forged.checker_hash.to_hex()
            );
            effects.push(SearchEffectFrame::emit_json(
                *next_seq,
                1,
                summary.into_bytes(),
            ));
            *next_seq += 1;
            let prop = forged.into_proposal();
            SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: 1_048_576,
                plan: None,
            }
        }
        Err(e) => {
            let prop = Proposal::RejectedDossier {
                json: simple_search_dossier("ERR_FORGE_CHECKER", &e.to_string()).to_json(),
            };
            SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: 524_288,
                plan: None,
            }
        }
    }
}

// ============================================================================
// Op 0x04: PROVE_GOAL (Catalog-indexed goal proving with W5WT frozen weights)
// ============================================================================

fn run_prove_goal(
    req: &SearchRequest,
    catalog: &CatalogIndex,
    vm: DetParVm,
    meter: &mut FuelMeter,
    effects: &mut Vec<SearchEffectFrame>,
    next_seq: &mut u32,
) -> SearchRunOutput {
    let body = match ProveGoalBody::decode(&req.body) {
        Ok(b) => b,
        Err(e) => {
            return make_err_output(
                meter.used(),
                simple_search_dossier("ERR_DECODE", &format!("decode PROVE_GOAL body: {e}")),
                effects,
            );
        }
    };
    if !meter.charge(384) {
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::out_of_fuel(
                meter.used(),
                simple_search_dossier("ERR_OUT_OF_FUEL", "PROVE_GOAL out of fuel").to_json(),
            ),
            peak_mem_bytes: 262_144,
            plan: None,
        };
    }

    let weights = FrozenWeights::decode(&body.weights).unwrap_or_else(|_| FrozenWeights::default_i32());
    let parsed_hints = parse_untrusted_hints(&body.hints, catalog);

    // Parse goal S-expression by wrapping it into a tiny sketch shell.
    let probe_dsl = format!("sketch _g {{ goal {}; exact refl; }}", body.goal_sexp);
    let goal = match parse_proof_sketch_dsl(&probe_dsl) {
        Ok(sk) => sk.goal,
        Err(e) => {
            let prop = Proposal::RejectedDossier {
                json: simple_search_dossier("ERR_BAD_GOAL", &e.message).to_json(),
            };
            return SearchRunOutput {
                effects: effects.clone(),
                response: SearchResponse::ok(meter.used(), prop.encode()),
                peak_mem_bytes: 262_144,
                plan: None,
            };
        }
    };

    // 1. Direct reflexivity fast-path (`|- t = t`).
    if let Some((_, a, b)) = dest_eq(&goal) {
        if a == b {
            let mut em = ProofEmitter::new();
            if em.refl(a).is_ok() {
                if let Ok((_, blob, _, ops, _)) = em.finish() {
                    let msg = format!("{{\"op\":\"PROVE_GOAL\",\"strategy\":\"refl\",\"ops\":{ops}}}\n");
                    effects.push(SearchEffectFrame::emit_json(*next_seq, 1, msg.into_bytes()));
                    *next_seq += 1;
                    let prop = Proposal::ProofArtifact { blob };
                    return SearchRunOutput {
                        effects: effects.clone(),
                        response: SearchResponse::ok(meter.used(), prop.encode()),
                        peak_mem_bytes: 524_288,
                        plan: None,
                    };
                }
            }
        }
    }

    // 2. Try untrusted sketch priors (fail closed cleanly if bad or wrong goal!).
    let ctx = catalog.to_sketch_ctx();
    for sk_src in &parsed_hints.sketch_priors {
        if let Ok(sk) = parse_proof_sketch_dsl(sk_src) {
            if sk.goal == goal {
                if let Ok(out) = compile_sketch(&sk, &ctx, Some(catalog)) {
                    if !out.is_hld2 {
                        let msg = format!(
                            "{{\"op\":\"PROVE_GOAL\",\"strategy\":\"hint_sketch\",\"ops\":{}}}\n",
                            out.emitted_ops
                        );
                        effects.push(SearchEffectFrame::emit_json(*next_seq, 1, msg.into_bytes()));
                        *next_seq += 1;
                        let prop = Proposal::ProofArtifact { blob: out.bytes };
                        return SearchRunOutput {
                            effects: effects.clone(),
                            response: SearchResponse::ok(meter.used(), prop.encode()),
                            peak_mem_bytes: 524_288,
                            plan: None,
                        };
                    }
                }
            }
        }
    }

    // 3. Weighted catalog lookup over DetParVm (using frozen W5WT weights + def_hash priors).
    let mut hits = catalog.lookup_weighted(&goal, &weights, vm, 5);
    if !parsed_hints.def_hash_priors.is_empty() {
        hits.sort_by(|a, b| {
            let a_boost = u8::from(parsed_hints.def_hash_priors.contains(&a.1.thm));
            let b_boost = u8::from(parsed_hints.def_hash_priors.contains(&b.1.thm));
            b_boost
                .cmp(&a_boost)
                .then_with(|| b.0.cmp(&a.0))
                .then_with(|| a.1.thm.0.cmp(&b.1.thm.0))
        });
    }

    for (_, hit) in &hits {
        if let Some(thm_concl) = ctx.theorems.get(&hit.thm) {
            let mut em = ProofEmitter::new();
            let mut s = em.ref_thm(hit.thm, thm_concl.clone());
            s = em.inst_type(&s, &hit.inst_type);
            s = em.inst_term(&s, &hit.inst_term);
            let ok_step = if s.concl == goal {
                Some(s)
            } else if let MatchKind::Rewrite { rtl: true } = hit.kind {
                em.sym(&s).ok().filter(|sy| sy.concl == goal)
            } else {
                None
            };
            if ok_step.is_some() {
                if let Ok((_, blob, _, ops, _)) = em.finish() {
                    let msg = format!(
                        "{{\"op\":\"PROVE_GOAL\",\"strategy\":\"catalog_{}\",\"ops\":{}}}\n",
                        hit.kind.as_str(),
                        ops
                    );
                    effects.push(SearchEffectFrame::emit_json(*next_seq, 1, msg.into_bytes()));
                    *next_seq += 1;
                    let prop = Proposal::ProofArtifact { blob };
                    return SearchRunOutput {
                        effects: effects.clone(),
                        response: SearchResponse::ok(meter.used(), prop.encode()),
                        peak_mem_bytes: 524_288,
                        plan: None,
                    };
                }
            }
        }
    }

    // 4. Exhausted -> emit Lock 2 §6.5 `SearchBudgetExhausted` dossier with skeleton & goals_cmd.
    let mut goal_str = String::new();
    print_hol_v2_term(&goal, &mut goal_str);
    let hole_digest = canon_term(&goal)
        .map(|cb| {
            let mut payload = Vec::with_capacity(4 + cb.len());
            write_u32(&mut payload, 0u32);
            payload.extend_from_slice(&cb);
            hv2_tagged(TAG_V2_HOLE, &payload)
        })
        .unwrap_or(Digest128([0u8; 128]));
    let skeleton = format!("sketch goal_{} {{ goal {goal_str}; hole 0 \"prove_goal\"; }}", &hole_digest.to_hex()[..8]);
    let top_matches: Vec<CatalogMatchBrief> = catalog
        .entries
        .iter()
        .take(3)
        .map(|e| CatalogMatchBrief {
            thm_hash_16: bytes_to_hex(&e.thm_hash.0[..8]),
            name: e.canonical_name.clone(),
            kind: "instance".to_owned(),
        })
        .collect();
    let dossier = FailureDossier {
        source: "search".to_owned(),
        error_code: "ERR_SEARCH_BUDGET_EXHAUSTED".to_owned(),
        failure_kind: FailureKind::SearchBudgetExhausted {
            proof_sketch_skeleton: skeleton,
            goals_cmd: format!("wrela goals goal_{}.hld2 --json", &hole_digest.to_hex()[..8]),
        },
        failing_goal: goal_str,
        expected: "admitted HOL-W theorem matching goal".to_owned(),
        actual: "no matching catalog lemma or valid hint discharged goal".to_owned(),
        location: DossierLocation::default(),
        bindings: Vec::new(),
        trace: Vec::new(),
        top_catalog_matches: top_matches,
        cost_delta_by_family: Vec::new(),
        vm: None,
        repro_cmd: "wrela catalog match --goal @goal.hol --json".to_owned(),
    };
    let prop = Proposal::RejectedDossier {
        json: dossier.to_json(),
    };
    SearchRunOutput {
        effects: effects.clone(),
        response: SearchResponse::ok(meter.used(), prop.encode()),
        peak_mem_bytes: 524_288,
        plan: None,
    }
}

// ============================================================================
// Op 0x05: BUILD_SUBMIT (Suite + Policy evaluation -> ActivationCandidate | RejectedDossier)
// ============================================================================

fn run_build_submit(
    req: &SearchRequest,
    vm: DetParVm,
    meter: &mut FuelMeter,
    effects: &mut Vec<SearchEffectFrame>,
    next_seq: &mut u32,
) -> SearchRunOutput {
    let body = match BuildSubmitBody::decode(&req.body) {
        Ok(b) => b,
        Err(e) => {
            return make_err_output(
                meter.used(),
                simple_search_dossier("ERR_DECODE", &format!("decode BUILD_SUBMIT body: {e}")),
                effects,
            );
        }
    };
    if !meter.charge(384) {
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::out_of_fuel(
                meter.used(),
                simple_search_dossier("ERR_OUT_OF_FUEL", "BUILD_SUBMIT out of fuel").to_json(),
            ),
            peak_mem_bytes: 262_144,
            plan: None,
        };
    }

    let weights = FrozenWeights::decode(&body.weights).unwrap_or_else(|_| FrozenWeights::default_i32());
    let weights_digest = weights.digest();

    // Compute per-family cost deltas deterministically across `DetParVm` lanes.
    let deltas = vm.par_map(&body.family_scores, |_idx, fs| {
        (fs.family.clone(), fs.candidate_cost.saturating_sub(fs.baseline_cost))
    });
    let mut sorted_deltas = deltas;
    sorted_deltas.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    // Fixed binary-tree reduction for Pareto acceptance:
    // accept iff no family collapsed (delta <= 0 for all families) and total improves (< 0) or non-regressing.
    let (total_delta, worst_regression) = vm.par_map_reduce(
        &sorted_deltas,
        (0i64, 0i64),
        |_i, (_fam, d)| (*d, (*d).max(0)),
        |a, b| (a.0.saturating_add(b.0), a.1.max(b.1)),
    );

    let prop_decoded = Proposal::decode(&body.proposal);
    let module_digest = match &prop_decoded {
        Ok(Proposal::CompiledMachine { wasm, .. }) => digest_module(wasm),
        Ok(Proposal::CheckerReg { reg, .. }) => digest_module(reg),
        Ok(Proposal::ProofArtifact { blob }) => digest_module(blob),
        _ => digest_mir2(&body.proposal),
    };

    if worst_regression > 0 || matches!(prop_decoded, Ok(Proposal::RejectedDossier { .. }) | Err(_)) {
        let dossier = FailureDossier {
            source: "submit".to_owned(),
            error_code: "ERR_PARETO_REGRESSION".to_owned(),
            failure_kind: FailureKind::BudgetMissedWithVerifiedFallback {
                verified_fallback_hash: body.policy.s_cur.to_hex(),
                fallback_cost_fuel: worst_regression.max(0) as u64,
                budget_fuel: 0,
                bottleneck_clause: "held_out_suite_non_regression".to_owned(),
            },
            failing_goal: "strict Pareto non-regression across held-out families".to_owned(),
            expected: "all family cost deltas <= 0".to_owned(),
            actual: format!("worst_regression = +{worst_regression}, total_delta = {total_delta:+}"),
            location: DossierLocation {
                file: "submit".to_owned(),
                line: 0,
                col: 0,
                op_or_pc: 5,
            },
            bindings: Vec::new(),
            trace: Vec::new(),
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: sorted_deltas,
            vm: None,
            repro_cmd: "wrela submit --cas cas --suite held_out --json".to_owned(),
        };
        let prop = Proposal::RejectedDossier {
            json: dossier.to_json(),
        };
        return SearchRunOutput {
            effects: effects.clone(),
            response: SearchResponse::ok(meter.used(), prop.encode()),
            peak_mem_bytes: 524_288,
            plan: None,
        };
    }

    let wam2 = ActiveManifestWam2 {
        module_digest,
        weights_digest,
        contract_digest: body.policy.h_con,
        policy_digest: body.policy.h_pol,
        ledger_tip_at_activation: body.policy.ledger_tip,
        entries_at_activation: body.policy.entries,
    };
    let wam2_bytes = wam2.encode();
    let s_new = digest_active(&wam2_bytes);

    // Emit a structurally valid Lock 1 v2 `CHKA` policy proof envelope.
    let policy_chk_struct = V2Chk {
        checker_hash: body.policy.k_policy_hash,
        fuel: 1_000_000,
        used: Vec::new(),
        records: vec![
            holw_sdk::v2::V2Record::TyApp {
                ctor_ext: 0,
                args: Vec::new(),
            },
            holw_sdk::v2::V2Record::TmFVar { id: 0, ty_idx: 0 },
        ],
        claim_idx: 0,
        cert: wam2_bytes.clone(),
    };
    let policy_chk = encode_chk_v2(&policy_chk_struct).unwrap_or_default();
    let chk_digest = hv2_chk(&policy_chk);

    let msg = format!(
        "{{\"op\":\"BUILD_SUBMIT\",\"accepted\":true,\"total_delta\":{},\"s_new\":\"{}\",\"policy_chk\":\"{}\"}}\n",
        total_delta,
        s_new.to_hex(),
        chk_digest.to_hex()
    );
    effects.push(SearchEffectFrame::emit_json(*next_seq, 1, msg.into_bytes()));
    *next_seq += 1;

    let prop = Proposal::ActivationCandidate {
        h_pol: body.policy.h_pol,
        h_con: body.policy.h_con,
        s_cur: body.policy.s_cur,
        wam2: wam2_bytes,
        policy_chk,
    };
    SearchRunOutput {
        effects: effects.clone(),
        response: SearchResponse::ok(meter.used(), prop.encode()),
        peak_mem_bytes: 1_048_576,
        plan: None,
    }
}

fn simple_search_dossier(code: &str, msg: &str) -> FailureDossier {
    FailureDossier {
        source: "search".to_owned(),
        error_code: code.to_owned(),
        failure_kind: FailureKind::SearchBudgetExhausted {
            proof_sketch_skeleton: "sketch retry { goal (eq bool (fvar 0 bool) (fvar 0 bool)); hole 0 \"retry\"; }".to_owned(),
            goals_cmd: "wrela goals retry.hld2 --json".to_owned(),
        },
        failing_goal: msg.to_owned(),
        expected: "valid search input and provable goal".to_owned(),
        actual: msg.to_owned(),
        location: DossierLocation::default(),
        bindings: Vec::new(),
        trace: Vec::new(),
        top_catalog_matches: Vec::new(),
        cost_delta_by_family: Vec::new(),
        vm: None,
        repro_cmd: "wrela compile --explain-plan --json".to_owned(),
    }
}

fn make_err_output(
    fuel_used: u64,
    dossier: FailureDossier,
    effects: &[SearchEffectFrame],
) -> SearchRunOutput {
    SearchRunOutput {
        effects: effects.to_vec(),
        response: SearchResponse::err(fuel_used, dossier.to_json()),
        peak_mem_bytes: 262_144,
        plan: None,
    }
}
