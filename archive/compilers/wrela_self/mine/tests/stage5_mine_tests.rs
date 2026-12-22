//! Stage 5 Milestone 2 (`PR-58`) comprehensive test suite for **`part mine`** (`wrela-self-mine`).
//!
//! Verifies:
//! 1. All 8 locked `MN5R`/`MN5O` ops + `0x09 OPTIMIZE_SPEC` (`wrela optimize <spec> --fuel <N>`)
//! 2. All 8 Lock 2 §6.4 performance gates
//! 3. Strict `C_MINE_NON_AUTHORITY` (`mask = 0x0380`) + negative controls (tags 0..6 & `archive/catalog/curated/`)
//! 4. `DetParVm` lane invariance (`lanes ∈ {1, 2, 4, 8}`) & `ReportedTracesReplay`
//! 5. Standalone zero-import DetWasm `MN5R`/`MN5O` module (`part_abi_version == 5`, `part_alloc`, `part_step`)
//! 6. Live `0x07` proofs admitted in `core/seed/build/holw-seed` (`0x3027_xxxx`) + cold `holw-seed replay`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use holw_core::seed::SeedCore;
use holw_sdk::detwasm::parse_det_wasm;
use holw_sdk::v2::{
    canon_term, encode_holb_v2, parse_hol_v2, print_hol_v2_file, sha512, Digest128, HolV2File,
    HolV2Form, V2Holb, V2ProofOp, V2Record, V2Term, V2Type, ALLOWED_AXIOMS_V2,
};

use wrela_self_mine::catalog_match::{
    CatalogMatchMode, CatalogMatchRequest, DiscriminationIndex, Uix2Entry, Uix2Index,
};
use wrela_self_mine::catalog_op::{CatalogOpRequest, CatalogSubOp};
use wrela_self_mine::checker_bench::CheckerBenchRequest;
use wrela_self_mine::chkisa::{
    chk_halt, chk_instr, chk_movi, ChkVmOut, TRAP_MEM_OOB, VM_TRAP,
};
use wrela_self_mine::diagnose_proof::DiagnoseProofRequest;
use wrela_self_mine::diff_spec::DiffSpecRequest;
use wrela_self_mine::falsify::{CheckerCase, FalsifyRequest, FalsifyTarget};
use wrela_self_mine::json::parse_json;
use wrela_self_mine::mine_conjectures::{MineConjectureMode, MineConjecturesRequest};
use wrela_self_mine::mir2::{
    MirBinaryOp, MirEventEntry, MirExpr, MirExprKind, MirGuard, MirInvEntry, MirMachine, MirParam,
    MirStateEntry, MirTransition, MirTransitionKind, MirType, MirValue, TraceCall,
};
use wrela_self_mine::profile_archive::{ArchiveEntrySample, ProfileArchiveRequest};
use wrela_self_mine::proofs::admit_stage5_mine_proofs;
use wrela_self_mine::wasm_module::{
    compile_part_mine_wasm, part_mine_module_digest, MineWasmRunner,
};
use wrela_self_mine::wire::{
    EffectTag, MineAuthorityGate, MineOp, Mn5rRequest, ResponseStatus, WireError,
    AUTHORITATIVE_EFFECT_MASK, DEFAULT_MINE_SEED, MINE_EFFECT_MASK, PART_ID_MINE,
};
use wrela_self_mine::{execute_mn5r_par, execute_mn5r_seq};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr58_{tag}_{pid}_{n}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("mkdir temp");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Build a sample `MIR2` spec with algebraic optimization opportunities (`x * 2 + 0`,
/// `((c + amt) - amt)`, bounded `Set` cap 64) for `optimize`, `diff-spec`, and `falsify`.
fn sample_ledger_machine(buggy_invariant: bool, tighter_guard: bool) -> MirMachine {
    let mut m = MirMachine::empty("TokenVault");
    m.states.push(MirStateEntry {
        name: "balance".to_owned(),
        ty: MirType::Range { lo: 0, hi: 1000 },
        flags: 0,
        cap: None,
        evict: 0,
        init: MirExpr::new(MirExprKind::IntLit(10), MirType::Range { lo: 0, hi: 1000 }),
    });
    m.states.push(MirStateEntry {
        name: "seen_ids".to_owned(),
        ty: MirType::Set(Box::new(MirType::Range { lo: 0, hi: 63 })),
        flags: 0,
        cap: Some(64),
        evict: 0,
        init: MirExpr::new(
            MirExprKind::EmptySet,
            MirType::Set(Box::new(MirType::Range { lo: 0, hi: 63 })),
        ),
    });

    // Invariant: balance <= 100 (buggy_invariant=true lets deposit push balance past 100!)
    m.invariants.push(MirInvEntry {
        name: "balance_bounded".to_owned(),
        expr: MirExpr::new(
            MirExprKind::Binary(
                MirBinaryOp::Le,
                Box::new(MirExpr::new(
                    MirExprKind::StateVar("balance".to_owned()),
                    MirType::U32,
                )),
                Box::new(MirExpr::new(
                    MirExprKind::IntLit(if buggy_invariant { 50 } else { 1000 }),
                    MirType::U32,
                )),
            ),
            MirType::Bool,
        ),
    });

    // Event: deposit(amt: 0..100)
    // Computes: balance + (amt * 2 + 0)  [strength-reducible & zero-eliminable for `wrela optimize`!]
    let amt_var = MirExpr::new(MirExprKind::ParamVar("amt".to_owned()), MirType::U32);
    let bal_var = MirExpr::new(MirExprKind::StateVar("balance".to_owned()), MirType::U32);
    let amt_mul2 = MirExpr::new(
        MirExprKind::Binary(
            MirBinaryOp::Mul,
            Box::new(amt_var.clone()),
            Box::new(MirExpr::new(MirExprKind::IntLit(2), MirType::U32)),
        ),
        MirType::U32,
    );
    let amt_mul2_plus0 = MirExpr::new(
        MirExprKind::Binary(
            MirBinaryOp::Add,
            Box::new(amt_mul2),
            Box::new(MirExpr::new(MirExprKind::IntLit(0), MirType::U32)),
        ),
        MirType::U32,
    );
    let next_bal = MirExpr::new(
        MirExprKind::Binary(
            MirBinaryOp::Add,
            Box::new(bal_var.clone()),
            Box::new(amt_mul2_plus0),
        ),
        MirType::Range { lo: 0, hi: 1000 },
    );

    let mut guards = Vec::new();
    // Guard: balance + amt * 2 <= limit
    let limit = if tighter_guard { 200 } else { 500 };
    guards.push(MirGuard {
        cond: MirExpr::new(
            MirExprKind::Binary(
                MirBinaryOp::Le,
                Box::new(MirExpr::new(
                    MirExprKind::Binary(
                        MirBinaryOp::Add,
                        Box::new(bal_var.clone()),
                        Box::new(MirExpr::new(
                            MirExprKind::Binary(
                                MirBinaryOp::Mul,
                                Box::new(amt_var),
                                Box::new(MirExpr::new(MirExprKind::IntLit(2), MirType::U32)),
                            ),
                            MirType::U32,
                        )),
                    ),
                    MirType::U32,
                )),
                Box::new(MirExpr::new(MirExprKind::IntLit(limit), MirType::U32)),
            ),
            MirType::Bool,
        ),
        fail_reply: MirExpr::new(
            MirExprKind::ReplyVariant("Rejected".to_owned()),
            MirType::Opaque("Reply".to_owned()),
        ),
    });

    m.events.push(MirEventEntry {
        name: "deposit".to_owned(),
        auth: 1,
        auth_pred: None,
        fuel_bound: 10_000,
        alloc_bound: 4096,
        params: vec![MirParam {
            name: "amt".to_owned(),
            ty: MirType::Range { lo: 0, hi: 100 },
            is_secret: false,
        }],
        guards,
        transitions: vec![MirTransition {
            field: "balance".to_owned(),
            kind: MirTransitionKind::Assign(next_bal),
        }],
        emits: Vec::new(),
        reply: MirExpr::new(
            MirExprKind::ReplyVariant("Ok".to_owned()),
            MirType::Opaque("Reply".to_owned()),
        ),
    });

    // Event: withdraw(amt: 0..100)
    let w_amt = MirExpr::new(MirExprKind::ParamVar("amt".to_owned()), MirType::U32);
    m.events.push(MirEventEntry {
        name: "withdraw".to_owned(),
        auth: 1,
        auth_pred: None,
        fuel_bound: 10_000,
        alloc_bound: 4096,
        params: vec![MirParam {
            name: "amt".to_owned(),
            ty: MirType::Range { lo: 0, hi: 100 },
            is_secret: false,
        }],
        guards: vec![MirGuard {
            cond: MirExpr::new(
                MirExprKind::Binary(
                    MirBinaryOp::Ge,
                    Box::new(bal_var.clone()),
                    Box::new(w_amt.clone()),
                ),
                MirType::Bool,
            ),
            fail_reply: MirExpr::new(
                MirExprKind::ReplyVariant("Rejected".to_owned()),
                MirType::Opaque("Reply".to_owned()),
            ),
        }],
        transitions: vec![MirTransition {
            field: "balance".to_owned(),
            kind: MirTransitionKind::Assign(MirExpr::new(
                MirExprKind::Binary(
                    MirBinaryOp::Sub,
                    Box::new(bal_var),
                    Box::new(w_amt),
                ),
                MirType::Range { lo: 0, hi: 1000 },
            )),
        }],
        emits: Vec::new(),
        reply: MirExpr::new(
            MirExprKind::ReplyVariant("Ok".to_owned()),
            MirType::Opaque("Reply".to_owned()),
        ),
    });

    m
}

/// Build a simple ChkISA checker program: accepts iff `cert[0] == 0xAA`, else rejects.
/// If `buggy_accept_all = true`, always accepts (triggers false-positive detection!).
fn build_sample_chkisa_checker(buggy_accept_all: bool) -> Vec<u8> {
    let mut code = Vec::new();
    if buggy_accept_all {
        code.extend_from_slice(&chk_halt(1)); // VM_ACCEPT always!
        return code;
    }
    // r0 = 128; r1 = ld32(r0+0) = claim_len; r2 = 136; r3 = r2 + r1 (cert_off)
    // r4 = ld8(r3+0); r5 = 0xAA; r6 = (r4 == r5); jz r6 -> reject(pc=8); halt(1); halt(0)
    code.extend_from_slice(&chk_movi(0, 128)); // pc 0
    code.extend_from_slice(&chk_instr(15, 1, 0, 0)); // pc 1: r1 = ld32[128]
    code.extend_from_slice(&chk_movi(2, 136)); // pc 2
    code.extend_from_slice(&chk_instr(2, 3, 2, 1)); // pc 3: r3 = 136 + claim_len
    code.extend_from_slice(&chk_instr(14, 4, 3, 0)); // pc 4: r4 = ld8[cert_off]
    code.extend_from_slice(&chk_movi(5, 0xAA)); // pc 5
    code.extend_from_slice(&chk_instr(12, 6, 4, 5)); // pc 6: r6 = (r4 == 0xAA)
    code.extend_from_slice(&[20, 6, 9, 0]); // pc 7: jz r6 -> pc 9
    code.extend_from_slice(&chk_halt(1)); // pc 8: ACCEPT
    code.extend_from_slice(&chk_halt(0)); // pc 9: REJECT
    code
}

/// Build a 1,000-entry `UIX2` corpus for `0x03 CATALOG_MATCH` warm perf test (`<= 10 ms`).
fn build_1000_entry_uix2() -> (Uix2Index, V2Term) {
    let ty_bv32 = V2Type::app(0x3013_0002, vec![]);
    let c_add = V2Term::const0(0x3013_0010);
    let mut entries = Vec::with_capacity(1000);

    for i in 0u32..1000 {
        let term = if i == 42 {
            // Pattern: bv32.add(FVar(1), FVar(2)) == bv32.add(FVar(2), FVar(1))
            let x = V2Term::FVar(1, ty_bv32.clone());
            let y = V2Term::FVar(2, ty_bv32.clone());
            V2Term::eq_typed(
                ty_bv32.clone(),
                V2Term::app(V2Term::app(c_add.clone(), x.clone()), y.clone()),
                V2Term::app(V2Term::app(c_add.clone(), y), x),
            )
        } else {
            // Distinct concrete equations over unique const IDs
            let c_k = V2Term::const0(0x3090_0000 + i);
            let x = V2Term::FVar(1, ty_bv32.clone());
            V2Term::eq_typed(
                ty_bv32.clone(),
                V2Term::app(c_k.clone(), x.clone()),
                V2Term::app(c_k, x),
            )
        };
        let canon = canon_term(&term).expect("canon term");
        let mut digest = [0u8; 128];
        digest[0..4].copy_from_slice(&i.to_le_bytes());
        digest[4] = 0x58;
        entries.push(Uix2Entry {
            thm: Digest128(digest),
            used_axioms: i % 3,
            reuse_count: if i == 42 { 99 } else { i % 10 },
            entry_id: u64::from(i),
            canon,
        });
    }

    let uix2 = Uix2Index {
        ledger_tip: Digest128([0x42u8; 128]),
        mech_sha512: sha512(b"stage5-mine-1000-corpus"),
        entries,
    };

    // Rigid goal: bv32.add(FVar(7), FVar(9)) == bv32.add(FVar(9), FVar(7))
    let g_x = V2Term::FVar(7, ty_bv32.clone());
    let g_y = V2Term::FVar(9, ty_bv32.clone());
    let goal = V2Term::eq_typed(
        ty_bv32,
        V2Term::app(V2Term::app(c_add.clone(), g_x.clone()), g_y.clone()),
        V2Term::app(V2Term::app(c_add, g_y), g_x),
    );
    (uix2, goal)
}

// ============================================================================
// TEST 1: All 8 Locked MN5R/MN5O Ops + `wrela optimize` + Perf Gates
// ============================================================================

#[test]
fn test_all_8_ops_plus_optimize_and_perf_gates() {
    let root = repo_root();

    // --- Op 0x01 FALSIFY (HolGoal + Checker + Machine + ReportedTracesReplay) ---
    let buggy_m = sample_ledger_machine(true, false);
    let buggy_mir2 = buggy_m.encode();
    let falsify_req = Mn5rRequest::new(
        MineOp::Falsify,
        5_000_000,
        DEFAULT_MINE_SEED,
        FalsifyRequest {
            target: FalsifyTarget::Machine {
                target_ref: "TokenVault.buggy".to_owned(),
                mir2_bytes: buggy_mir2,
            },
            max_samples: 256,
            shrink_steps: 64,
            max_depth: 3,
        }
        .encode(),
    );
    let t0 = Instant::now();
    let exec1 = execute_mn5r_seq(&falsify_req).expect("op 0x01 FALSIFY");
    let ms_falsify = t0.elapsed().as_millis();
    assert_eq!(exec1.response.status, ResponseStatus::Ok);
    let j1 = parse_json(&String::from_utf8_lossy(&exec1.response.body)).expect("parse falsify json");
    assert_eq!(j1.get("verdict").and_then(|v| v.as_str()), Some("counterexample_found"));
    assert_eq!(
        j1.get("counterexample")
            .and_then(|c| c.get("replayed_verified"))
            .and_then(|v| v.as_bool()),
        Some(true),
        "ReportedTracesReplay must hold for FALSIFY"
    );
    assert!(ms_falsify <= 200, "FALSIFY exceeded 200 ms gate: {ms_falsify} ms");

    // Also test FALSIFY on a false HolGoal (`bv32.add(x, 1) == x`) and buggy ChkISA checker
    let ty_bv32 = V2Type::app(0x3013_0002, vec![]);
    let false_goal = V2Term::eq_typed(
        ty_bv32.clone(),
        V2Term::app(
            V2Term::app(V2Term::const0(0x3013_0010), V2Term::FVar(1, ty_bv32.clone())),
            V2Term::FVar(2, ty_bv32.clone()),
        ),
        V2Term::FVar(1, ty_bv32),
    );
    let hol_falsify_exec = execute_mn5r_seq(&Mn5rRequest::new(
        MineOp::Falsify,
        1_000_000,
        DEFAULT_MINE_SEED,
        FalsifyRequest {
            target: FalsifyTarget::HolGoal {
                goal_ref: "bv32_false_eq".to_owned(),
                term: false_goal,
            },
            max_samples: 64,
            shrink_steps: 32,
            max_depth: 1,
        }
        .encode(),
    ))
    .expect("hol falsify");
    let j1_hol = parse_json(&String::from_utf8_lossy(&hol_falsify_exec.response.body)).expect("json");
    assert_eq!(j1_hol.get("verdict").and_then(|v| v.as_str()), Some("counterexample_found"));

    let chk_falsify_exec = execute_mn5r_seq(&Mn5rRequest::new(
        MineOp::Falsify,
        1_000_000,
        DEFAULT_MINE_SEED,
        FalsifyRequest {
            target: FalsifyTarget::Checker {
                target_ref: "buggy_accept_all.chkisa".to_owned(),
                code: build_sample_chkisa_checker(true),
                corpus: vec![CheckerCase {
                    claim_pkg: vec![1, 2, 3],
                    cert: vec![0x00],
                    expect_accept: false,
                }],
            },
            max_samples: 16,
            shrink_steps: 0,
            max_depth: 1,
        }
        .encode(),
    ))
    .expect("checker falsify");
    let j1_chk = parse_json(&String::from_utf8_lossy(&chk_falsify_exec.response.body)).expect("json");
    assert_eq!(j1_chk.get("verdict").and_then(|v| v.as_str()), Some("counterexample_found"));

    // --- Op 0x02 DIFF_SPEC ---
    let old_m = sample_ledger_machine(false, false);
    let new_m = sample_ledger_machine(false, true);
    let diff_req = Mn5rRequest::new(
        MineOp::DiffSpec,
        5_000_000,
        DEFAULT_MINE_SEED,
        DiffSpecRequest {
            old_mir2: old_m.encode(),
            new_mir2: new_m.encode(),
            max_depth: 2,
        }
        .encode(),
    );
    let t0 = Instant::now();
    let exec2 = execute_mn5r_seq(&diff_req).expect("op 0x02 DIFF_SPEC");
    let ms_diff = t0.elapsed().as_millis();
    assert_eq!(exec2.response.status, ResponseStatus::Ok);
    let j2 = parse_json(&String::from_utf8_lossy(&exec2.response.body)).expect("parse diff json");
    let dtraces = j2
        .get("distinguishing_traces")
        .and_then(|v| v.as_arr())
        .expect("distinguishing_traces");
    assert!(!dtraces.is_empty(), "expected >= 1 distinguishing trace");
    assert_eq!(
        dtraces[0].get("replayed_verified").and_then(|v| v.as_bool()),
        Some(true),
        "ReportedTracesReplay must hold for DIFF_SPEC"
    );
    assert!(
        !j2.get("salience_candidates").and_then(|v| v.as_arr()).unwrap_or(&[]).is_empty(),
        "expected delete-one-clause salience candidates"
    );
    assert!(
        !j2.get("example_rows").and_then(|v| v.as_arr()).unwrap_or(&[]).is_empty(),
        "expected T29 verified example rows"
    );
    assert!(ms_diff <= 250, "DIFF_SPEC exceeded 250 ms gate: {ms_diff} ms");

    // --- Op 0x03 CATALOG_MATCH (warm discrimination-tree query on 1,000 entries <= 10 ms) ---
    let (uix2, goal_term) = build_1000_entry_uix2();
    let warm_index = DiscriminationIndex::build(uix2.clone());
    let t0 = Instant::now();
    let warm_report = warm_index.query(&goal_term, CatalogMatchMode::All, 7, 10, 1_000_000);
    let ms_match_warm = t0.elapsed().as_millis();
    assert!(!warm_report.hits.is_empty(), "expected instance match hit");
    assert_eq!(warm_report.hits[0].entry_id, 42);
    assert!(ms_match_warm <= 10, "CATALOG_MATCH warm exceeded 10 ms gate: {ms_match_warm} ms");

    // Also run full wire MN5R op 0x03 end-to-end
    let match_req = Mn5rRequest::new(
        MineOp::CatalogMatch,
        1_000_000,
        DEFAULT_MINE_SEED,
        CatalogMatchRequest {
            goal_canon: canon_term(&goal_term).expect("canon goal"),
            uix2_bytes: uix2.encode(),
            mode: CatalogMatchMode::All,
            max_axioms: 7,
            limit: 10,
        }
        .encode(),
    );
    let exec3 = execute_mn5r_seq(&match_req).expect("op 0x03 CATALOG_MATCH");
    assert_eq!(exec3.response.status, ResponseStatus::Ok);

    // --- Op 0x04 MINE_CONJECTURES (DST curiosity explorer) + 0x09 OPTIMIZE_SPEC (`wrela optimize`) ---
    let curiosity_req = Mn5rRequest::new(
        MineOp::MineConjectures,
        5_000_000,
        DEFAULT_MINE_SEED,
        MineConjecturesRequest {
            mode: MineConjectureMode::DstCuriosity,
            spec_ref: "specs/contracts/token_vault.wrela".to_owned(),
            mir2_bytes: old_m.encode(),
            max_conjectures: 16,
            workload_traces: Vec::new(),
        }
        .encode(),
    );
    let t0 = Instant::now();
    let exec4 = execute_mn5r_seq(&curiosity_req).expect("op 0x04 MINE_CONJECTURES");
    let ms_mine = t0.elapsed().as_millis();
    assert!(
        exec4.effects.iter().any(|f| f.tag == EffectTag::Conjecture),
        "DST curiosity must emit 0x08 CONJECTURE frames"
    );

    let optimize_req = Mn5rRequest::new(
        MineOp::OptimizeSpec,
        5_000_000,
        DEFAULT_MINE_SEED,
        MineConjecturesRequest {
            mode: MineConjectureMode::OptimizeSpec,
            spec_ref: "specs/contracts/token_vault.wrela".to_owned(),
            mir2_bytes: old_m.encode(),
            max_conjectures: 16,
            workload_traces: vec![vec![
                TraceCall {
                    event: "deposit".to_owned(),
                    args: vec![MirValue::Int(15)],
                },
                TraceCall {
                    event: "withdraw".to_owned(),
                    args: vec![MirValue::Int(5)],
                },
            ]],
        }
        .encode(),
    );
    let t0 = Instant::now();
    let exec_opt = execute_mn5r_seq(&optimize_req).expect("op 0x09 OPTIMIZE_SPEC");
    let ms_opt = t0.elapsed().as_millis();
    assert_eq!(exec_opt.response.status, ResponseStatus::Ok);
    let opt_conj_frames: Vec<String> = exec_opt
        .effects
        .iter()
        .filter(|f| f.tag == EffectTag::Conjecture)
        .map(|f| String::from_utf8_lossy(&f.body).to_string())
        .collect();
    assert!(
        opt_conj_frames.len() >= 3,
        "wrela optimize must emit candidate impl + DefConst lemmas + Rep lowering as 0x08 CONJECTURE"
    );
    for f in &exec_opt.effects {
        assert!(f.tag.is_allowed_for_mine(), "strict non-authority violated");
    }

    // --- Op 0x05 CATALOG_OP (sync, query, show, queue, validate) ---
    let mech_bytes = fs::read(root.join("tests/fixtures/stage5/mine/sample_catalog.jsonl"))
        .expect("read fixture sample_catalog.jsonl");
    let curated_bytes = fs::read(root.join("tests/fixtures/stage5/mine/sample_curated_card.json"))
        .expect("read fixture sample_curated_card.json");

    let t0 = Instant::now();
    let exec5_sync = execute_mn5r_seq(&Mn5rRequest::new(
        MineOp::CatalogOp,
        1_000_000,
        DEFAULT_MINE_SEED,
        CatalogOpRequest {
            sub_op: CatalogSubOp::Sync,
            out_path: "archive/catalog/mechanical.jsonl".to_owned(),
            filter: String::new(),
            max_axioms: 7,
            limit: 20,
            mechanical_jsonl: mech_bytes.clone(),
            curated_cards: Vec::new(),
        }
        .encode(),
    ))
    .expect("catalog sync");
    let ms_cat_sync = t0.elapsed().as_millis();
    assert!(exec5_sync.effects.iter().any(|f| f.tag == EffectTag::CatalogEntry));
    assert!(ms_cat_sync <= 250, "CATALOG_OP sync exceeded 250 ms: {ms_cat_sync} ms");

    let t0 = Instant::now();
    let exec5_query = execute_mn5r_seq(&Mn5rRequest::new(
        MineOp::CatalogOp,
        1_000_000,
        DEFAULT_MINE_SEED,
        CatalogOpRequest {
            sub_op: CatalogSubOp::Query,
            out_path: "-".to_owned(),
            filter: "bv32".to_owned(),
            max_axioms: 7,
            limit: 10,
            mechanical_jsonl: mech_bytes.clone(),
            curated_cards: vec![("curated/bv32/0101.json".to_owned(), curated_bytes.clone())],
        }
        .encode(),
    ))
    .expect("catalog query");
    let ms_cat_query = t0.elapsed().as_millis();
    assert!(ms_cat_query <= 50, "CATALOG_OP query exceeded 50 ms: {ms_cat_query} ms");
    assert_eq!(exec5_query.response.status, ResponseStatus::Ok);

    // Sub-ops show, queue (blinded!), validate
    for sub in [CatalogSubOp::Show, CatalogSubOp::Queue, CatalogSubOp::Validate] {
        let ex = execute_mn5r_seq(&Mn5rRequest::new(
            MineOp::CatalogOp,
            1_000_000,
            DEFAULT_MINE_SEED,
            CatalogOpRequest {
                sub_op: sub,
                out_path: "-".to_owned(),
                filter: "bv32.add_comm".to_owned(),
                max_axioms: 7,
                limit: 10,
                mechanical_jsonl: mech_bytes.clone(),
                curated_cards: vec![("curated/bv32/0101.json".to_owned(), curated_bytes.clone())],
            }
            .encode(),
        ))
        .expect("catalog subop");
        assert_eq!(ex.response.status, ResponseStatus::Ok);
        let j = parse_json(&String::from_utf8_lossy(&ex.response.body)).expect("json");
        if sub == CatalogSubOp::Queue {
            assert_eq!(j.get("blinded").and_then(|v| v.as_bool()), Some(true));
        }
        if sub == CatalogSubOp::Validate {
            assert_eq!(j.get("ok").and_then(|v| v.as_bool()), Some(true));
        }
    }

    // --- Op 0x06 PROFILE_ARCHIVE (<= 250 ms) ---
    let samples: Vec<ArchiveEntrySample> = (0u64..1000)
        .map(|i| ArchiveEntrySample {
            entry_id: i,
            thm_hash_16: format!("{i:016x}"),
            family: match i % 4 {
                0 => "Seats",
                1 => "Bv32",
                2 => "DetVm",
                _ => "Policy",
            }
            .to_owned(),
            proof_ops: ((i * 37) % 500 + 10) as u32,
            replay_fuel: (i * 113) % 50_000 + 100,
            reuse_count: ((i * 19) % 120) as u32,
            used_fallback: i % 11 == 0,
        })
        .collect();
    let t0 = Instant::now();
    let exec6 = execute_mn5r_seq(&Mn5rRequest::new(
        MineOp::ProfileArchive,
        1_000_000,
        DEFAULT_MINE_SEED,
        ProfileArchiveRequest { top_k: 5, samples }.encode(),
    ))
    .expect("op 0x06 PROFILE_ARCHIVE");
    let ms_profile = t0.elapsed().as_millis();
    assert_eq!(exec6.response.status, ResponseStatus::Ok);
    assert!(ms_profile <= 250, "PROFILE_ARCHIVE exceeded 250 ms: {ms_profile} ms");

    // --- Op 0x07 DIAGNOSE_PROOF (<= 50-line Lock 2 §5.4 dossier, <= 100 ms) ---
    // Start from a valid encoded HOLB v2 and corrupt its Refl term index to 99 to test diagnosis
    let mut bad_holb = encode_holb_v2(&V2Holb {
        records: vec![
            V2Record::TyApp {
                ctor_ext: 0,
                args: vec![],
            },
            V2Record::TmFVar { id: 1, ty_idx: 0 },
            V2Record::Op(V2ProofOp::Refl { term: 0 }),
        ],
    })
    .expect("encode base holb");
    let n = bad_holb.len();
    bad_holb[n - 4..n].copy_from_slice(&99u32.to_le_bytes());
    let t0 = Instant::now();
    let exec7 = execute_mn5r_seq(&Mn5rRequest::new(
        MineOp::DiagnoseProof,
        1_000_000,
        DEFAULT_MINE_SEED,
        DiagnoseProofRequest {
            file_label: "broken.holb".to_owned(),
            blob: bad_holb,
            vm_out: Some(ChkVmOut {
                status: VM_TRAP,
                trap: TRAP_MEM_OOB,
                pc: 17,
                fuel_used: 42,
            }),
            snapshot_slice: b"0101010101010101:bv32.add_comm\n".to_vec(),
        }
        .encode(),
    ))
    .expect("op 0x07 DIAGNOSE_PROOF");
    let ms_diagnose = t0.elapsed().as_millis();
    let dossier_str = String::from_utf8_lossy(&exec7.response.body).to_string();
    let line_count = dossier_str.lines().count();
    assert_eq!(line_count, 14, "Lock 2 §5.4 compact dossier must be exactly 14 lines (<= 50)");
    assert!(ms_diagnose <= 100, "DIAGNOSE_PROOF exceeded 100 ms: {ms_diagnose} ms");
    let j7 = parse_json(&dossier_str).expect("dossier valid json");
    assert_eq!(j7.get("error_code").and_then(|v| v.as_str()), Some("ERR_DECODE"));

    // --- Op 0x08 CHECKER_BENCH (ChkISA corpus bench <= 1 s) ---
    let checker_code = build_sample_chkisa_checker(false);
    let corpus: Vec<CheckerCase> = (0..128)
        .map(|i| CheckerCase {
            claim_pkg: vec![0x01, 0x02, (i & 0xff) as u8, 0x04],
            cert: vec![if i % 2 == 0 { 0xAA } else { 0x55 }, (i & 0xff) as u8],
            expect_accept: i % 2 == 0,
        })
        .collect();
    let t0 = Instant::now();
    let exec8 = execute_mn5r_seq(&Mn5rRequest::new(
        MineOp::CheckerBench,
        10_000_000,
        DEFAULT_MINE_SEED,
        CheckerBenchRequest {
            checker_name: "K_sample_tag_aa".to_owned(),
            code: checker_code,
            per_case_fuel: 1000,
            baseline_k0_fuel: 25_600,
            corpus,
        }
        .encode(),
    ))
    .expect("op 0x08 CHECKER_BENCH");
    let ms_bench = t0.elapsed().as_millis();
    assert_eq!(exec8.response.status, ResponseStatus::Ok);
    let j8 = parse_json(&String::from_utf8_lossy(&exec8.response.body)).expect("parse bench json");
    assert_eq!(j8.get("false_positives").and_then(|v| v.as_u64()), Some(0));
    assert_eq!(j8.get("accepted").and_then(|v| v.as_u64()), Some(64));
    assert_eq!(j8.get("rejected").and_then(|v| v.as_u64()), Some(64));
    assert!(ms_bench <= 1000, "CHECKER_BENCH exceeded 1 s gate: {ms_bench} ms");

    println!("\n=== PR-58 `part mine` Performance Summary ===");
    println!("0x01 FALSIFY        : {ms_falsify} ms (gate <= 200 ms)");
    println!("0x02 DIFF_SPEC      : {ms_diff} ms (gate <= 250 ms)");
    println!("0x03 CATALOG_MATCH  : {ms_match_warm} ms warm / 1000 entries (gate <= 10 ms)");
    println!("0x04 MINE_CONJ (DST): {ms_mine} ms");
    println!("0x09 OPTIMIZE_SPEC  : {ms_opt} ms ({} conjectures emitted)", opt_conj_frames.len());
    println!("0x05 CATALOG_OP sync: {ms_cat_sync} ms (gate <= 250 ms) | query: {ms_cat_query} ms (gate <= 50 ms)");
    println!("0x06 PROFILE_ARCHIVE: {ms_profile} ms / 1000 entries (gate <= 250 ms)");
    println!("0x07 DIAGNOSE_PROOF : {ms_diagnose} ms ({line_count} lines <= 50, gate <= 100 ms)");
    println!("0x08 CHECKER_BENCH  : {ms_bench} ms / 128 cases (gate <= 1000 ms)");
    println!("\n=== `wrela optimize <spec> --fuel 5000000` Emitted 0x08 CONJECTURE Frames ===");
    for (i, line) in opt_conj_frames.iter().enumerate() {
        println!("  [{i}] {line}");
    }
}

// ============================================================================
// TEST 2: Strict `C_MINE_NON_AUTHORITY` Negative Controls (mask = 0x0380)
// ============================================================================

#[test]
fn test_mine_non_authority_negative_controls() {
    assert_eq!(MINE_EFFECT_MASK, 0x0380);
    assert_eq!(AUTHORITATIVE_EFFECT_MASK, 0x005C);
    assert_eq!(MINE_EFFECT_MASK & AUTHORITATIVE_EFFECT_MASK, 0);

    // Every disallowed tag (0x00..=0x06) MUST fail closed!
    for forbidden_tag in [
        EffectTag::Exit,
        EffectTag::ReadFile,
        EffectTag::WriteFile,
        EffectTag::CoreAdmit,
        EffectTag::CoreRegisterChecker,
        EffectTag::CoreQuery,
        EffectTag::Activate,
    ] {
        let mut gate = MineAuthorityGate::new();
        let res = gate.try_emit_raw(PART_ID_MINE, forbidden_tag as u8, vec![1, 2, 3]);
        assert_eq!(
            res,
            Err(WireError::ForbiddenMineTag {
                tag: forbidden_tag as u8
            }),
            "tag {:?} MUST be rejected by C_MINE_NON_AUTHORITY",
            forbidden_tag
        );
        assert!(gate.frames().is_empty(), "zero frames recorded on rejection");
    }

    // Forged part_id (e.g. pretending to be coordinator=0 or check=2) MUST fail closed!
    for forged_part in [0u8, 1, 2, 3, 5] {
        let mut gate = MineAuthorityGate::new();
        let res = gate.try_emit_raw(forged_part, EffectTag::EmitJson as u8, vec![]);
        assert!(matches!(res, Err(WireError::UnauthorizedPart { .. })));
    }

    // CATALOG_ENTRY targeting `archive/catalog/curated/` or any protected path MUST fail closed!
    let forbidden_paths = [
        "archive/catalog/curated",
        "archive/catalog/curated/",
        "archive/catalog/curated/bv32/0101010101010101.json",
        "core/seed/main.c",
        "specs/contracts/wrela_compiler.wrela",
        "verification/soundness.v",
        "AGENTS.md",
        "cas/v2/active.ptr",
        "../outside.jsonl",
        "/etc/passwd",
        ".git/config",
    ];
    for bad_path in forbidden_paths {
        let mut gate = MineAuthorityGate::new();
        let res = gate.emit_catalog_entry(bad_path, b"data");
        assert!(
            matches!(res, Err(WireError::ForbiddenCatalogPath(_))),
            "expected ForbiddenCatalogPath for '{bad_path}', got {res:?}"
        );

        // Also test via full MN5R CATALOG_OP sync
        let exec = execute_mn5r_seq(&Mn5rRequest::new(
            MineOp::CatalogOp,
            100_000,
            DEFAULT_MINE_SEED,
            CatalogOpRequest {
                sub_op: CatalogSubOp::Sync,
                out_path: bad_path.to_owned(),
                filter: String::new(),
                max_axioms: 7,
                limit: 10,
                mechanical_jsonl: Vec::new(),
                curated_cards: Vec::new(),
            }
            .encode(),
        ))
        .expect("exec returns Err dossier rather than emitting frame");
        assert_eq!(exec.response.status, ResponseStatus::Err);
        assert!(
            exec.effects.is_empty(),
            "ZERO W5EF frames may be emitted on forbidden path '{bad_path}'"
        );
    }
}

// ============================================================================
// TEST 3: `DetParVm` Bit-Identical Lane Invariance Across lanes ∈ {1, 2, 4, 8}
// ============================================================================

#[test]
fn test_detpar_lane_invariance_1_2_4_8() {
    let buggy = sample_ledger_machine(true, false);
    let clean = sample_ledger_machine(false, false);
    let tight = sample_ledger_machine(false, true);

    let requests = [
        Mn5rRequest::new(
            MineOp::Falsify,
            5_000_000,
            DEFAULT_MINE_SEED,
            FalsifyRequest {
                target: FalsifyTarget::Machine {
                    target_ref: "TokenVault.buggy".to_owned(),
                    mir2_bytes: buggy.encode(),
                },
                max_samples: 128,
                shrink_steps: 32,
                max_depth: 3,
            }
            .encode(),
        ),
        Mn5rRequest::new(
            MineOp::DiffSpec,
            5_000_000,
            DEFAULT_MINE_SEED,
            DiffSpecRequest {
                old_mir2: clean.encode(),
                new_mir2: tight.encode(),
                max_depth: 2,
            }
            .encode(),
        ),
        Mn5rRequest::new(
            MineOp::OptimizeSpec,
            5_000_000,
            DEFAULT_MINE_SEED,
            MineConjecturesRequest {
                mode: MineConjectureMode::OptimizeSpec,
                spec_ref: "TokenVault".to_owned(),
                mir2_bytes: clean.encode(),
                max_conjectures: 16,
                workload_traces: Vec::new(),
            }
            .encode(),
        ),
        Mn5rRequest::new(
            MineOp::CheckerBench,
            5_000_000,
            DEFAULT_MINE_SEED,
            CheckerBenchRequest {
                checker_name: "K_detpar".to_owned(),
                code: build_sample_chkisa_checker(false),
                per_case_fuel: 1000,
                baseline_k0_fuel: 10_000,
                corpus: (0..32)
                    .map(|i| CheckerCase {
                        claim_pkg: vec![1, 2, i],
                        cert: vec![if i % 2 == 0 { 0xAA } else { 0x00 }],
                        expect_accept: i % 2 == 0,
                    })
                    .collect(),
            }
            .encode(),
        ),
    ];

    for req in &requests {
        let base = execute_mn5r_par(req, 1).expect("lanes=1");
        let base_resp_bytes = base.response.encode().expect("encode base");
        let base_eff_bytes: Vec<Vec<u8>> = base
            .effects
            .iter()
            .map(|e| e.encode().expect("encode ef"))
            .collect();
        for lanes in [2usize, 4, 8] {
            let par = execute_mn5r_par(req, lanes).expect("lanes=par");
            assert_eq!(
                par.response.encode().expect("encode par"),
                base_resp_bytes,
                "MN5O response mismatch for {:?} at lanes={lanes}",
                req.op
            );
            let par_eff_bytes: Vec<Vec<u8>> = par
                .effects
                .iter()
                .map(|e| e.encode().expect("encode ef"))
                .collect();
            assert_eq!(
                par_eff_bytes, base_eff_bytes,
                "W5EF effect stream mismatch for {:?} at lanes={lanes}",
                req.op
            );
        }
    }
}

// ============================================================================
// TEST 4: Standalone Zero-Import DetWasm `MN5R`/`MN5O` Module Execution
// ============================================================================

#[test]
fn test_standalone_detwasm_mn5r_mn5o_module() {
    let wasm = compile_part_mine_wasm().expect("compile standalone DetWasm");
    let parsed = parse_det_wasm(&wasm).expect("parse_det_wasm must pass");
    assert_eq!(parsed.func_count(), 4, "three ABI entry points plus the private path validator");
    let mod_digest = part_mine_module_digest(&wasm);
    assert_eq!(mod_digest.to_hex().len(), 256);

    // Deterministic compilation: compiling twice produces bit-identical bytes
    let wasm2 = compile_part_mine_wasm().expect("second compile");
    assert_eq!(wasm, wasm2);

    let mut runner = MineWasmRunner::from_wasm_bytes(&wasm).expect("spawn DetWasmRunner");
    assert_eq!(runner.abi_version().expect("abi"), 5);

    let mut gate = MineAuthorityGate::new();

    // Run all 9 ops through the live DetWasm persistent instance!
    for op in [
        MineOp::Falsify,
        MineOp::DiffSpec,
        MineOp::CatalogMatch,
        MineOp::MineConjectures,
        MineOp::CatalogOp,
        MineOp::ProfileArchive,
        MineOp::DiagnoseProof,
        MineOp::CheckerBench,
        MineOp::OptimizeSpec,
    ] {
        let body = if op == MineOp::CatalogOp {
            // sub_op = 0 (sync), safe out_path = "-"
            CatalogOpRequest {
                sub_op: CatalogSubOp::Sync,
                out_path: "-".to_owned(),
                filter: String::new(),
                max_axioms: 7,
                limit: 5,
                mechanical_jsonl: Vec::new(),
                curated_cards: Vec::new(),
            }
            .encode()
        } else {
            b"stage5-mine-detwasm-payload".to_vec()
        };
        let req = Mn5rRequest::new(op, 100_000, DEFAULT_MINE_SEED, body);
        let resp = runner
            .execute(&req, &mut gate)
            .unwrap_or_else(|e| panic!("DetWasm op {:?} failed: {e}", op));
        assert_eq!(resp.status, ResponseStatus::Ok, "op {:?}", op);
        assert!(resp.fuel_used > 0);
    }

    // Verify ALL emitted W5EF frames from DetWasm satisfy C_MINE_NON_AUTHORITY (mask = 0x0380)
    assert!(gate.frames().iter().any(|f| f.tag == EffectTag::EmitJson));
    assert!(gate.frames().iter().any(|f| f.tag == EffectTag::Conjecture));
    assert!(gate.frames().iter().any(|f| f.tag == EffectTag::CatalogEntry));
    for f in gate.frames() {
        assert_eq!(f.part_id, PART_ID_MINE);
        assert!(f.tag.is_allowed_for_mine());
    }

    // Negative control INSIDE DetWasm: `CATALOG_OP sync` targeting `archive/catalog/curated/x.json`
    // MUST fail closed inside Wasm linear memory without emitting ANY W5EF frame!
    let prev_count = gate.frames().len();
    for sub_op in [CatalogSubOp::Sync, CatalogSubOp::Query, CatalogSubOp::Show,
                   CatalogSubOp::Queue, CatalogSubOp::Validate] {
        for out_path in ["../escape", "/absolute", "core/seed/hol.c", "archive/catalog/curated",
                         "safe/../specs", "safe\\file", "bad\0path", ".git/config"] {
            let body = CatalogOpRequest {
                sub_op, out_path: out_path.to_owned(), filter: String::new(), max_axioms: 7,
                limit: 5, mechanical_jsonl: Vec::new(), curated_cards: Vec::new(),
            }.encode();
            let req = Mn5rRequest::new(MineOp::CatalogOp, 100_000, DEFAULT_MINE_SEED, body);
            let resp = runner.execute(&req, &mut gate).expect("reject before dispatch");
            assert_eq!(resp.status, ResponseStatus::Err, "{sub_op:?}: {out_path:?}");
            assert_eq!(gate.frames().len(), prev_count);
        }
    }
    let bad_sync = Mn5rRequest::new(
        MineOp::CatalogOp,
        100_000,
        DEFAULT_MINE_SEED,
        CatalogOpRequest {
            sub_op: CatalogSubOp::Sync,
            out_path: "archive/catalog/curated/evil.json".to_owned(),
            filter: String::new(),
            max_axioms: 7,
            limit: 5,
            mechanical_jsonl: Vec::new(),
            curated_cards: Vec::new(),
        }
        .encode(),
    );
    let bad_resp = runner.execute(&bad_sync, &mut gate).expect("detwasm fail closed");
    assert_eq!(bad_resp.status, ResponseStatus::Err);
    assert_eq!(
        gate.frames().len(),
        prev_count,
        "DetWasm MUST emit ZERO W5EF frames when targeting archive/catalog/curated/"
    );
    let err_dossier = String::from_utf8_lossy(&bad_resp.body);
    assert!(err_dossier.contains("E_FORBIDDEN_CURATED_PATH"));
    assert_eq!(err_dossier.lines().count(), 14);

    // Out-of-fuel inside DetWasm: fuel_budget = 0 -> MN5O status = OUT_OF_FUEL
    let oof_req = Mn5rRequest::new(MineOp::Falsify, 0, DEFAULT_MINE_SEED, vec![1, 2, 3]);
    let oof_resp = runner.execute(&oof_req, &mut gate).expect("detwasm oof");
    assert_eq!(oof_resp.status, ResponseStatus::OutOfFuel);

    println!(
        "\n=== DetWasm `part_mine.wasm` ===\nbytes={} | WRELA-V2-MODULE={}",
        wasm.len(),
        mod_digest.to_hex()
    );
}

// ============================================================================
// TEST 5: Live `0x07` Proofs in `core/seed/build/holw-seed` + Cold `replay`
// ============================================================================

#[test]
fn test_live_seedcore_0x07_proofs_and_cold_replay() {
    let root = repo_root();
    let seed_bin = root.join("core/seed/build/holw-seed");
    let tmp = TempDir::new("seed_replay");
    let cas_dir = tmp.path().join("cas");
    fs::create_dir_all(&cas_dir).expect("mkdir cas");

    let mut seed = SeedCore::spawn().expect("spawn live core/seed/build/holw-seed");
    let report = admit_stage5_mine_proofs(&root, &mut seed, Some(&cas_dir))
        .expect("admit Stage 5 PR-58 0x07 proofs live in SeedCore");

    for thm in [
        &report.thm_mine_par_invariance,
        &report.thm_mine_non_authority,
        &report.thm_mine_forbids_authoritative,
        &report.thm_part_mine_spec,
    ] {
        assert_eq!(
            thm.used_axioms & !ALLOWED_AXIOMS_V2,
            0,
            "{} exceeded 0x07 axioms: 0x{:x}",
            thm.name,
            thm.used_axioms
        );
        assert!(
            seed.has_thm(&thm.digest.0).expect("has_thm"),
            "{} not present in SeedCore",
            thm.name
        );
    }
    seed.close().expect("close SeedCore");

    // Cold independent genesis replay via `core/seed/build/holw-seed replay --cas <dir>`!
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas", cas_dir.to_str().unwrap()])
        .output()
        .expect("run cold holw-seed replay");
    assert!(
        replay_out.status.success(),
        "cold holw-seed replay FAILED: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout);
    let expected_tip_hex = report.ledger_tip.to_hex();
    assert!(
        replay_stdout.contains(&expected_tip_hex),
        "cold replay tip mismatch: got `{replay_stdout}`, expected `{expected_tip_hex}`"
    );

    // Verify every key theorem with independent `holw-seed has-thm --cas <dir> <256hex>`!
    for thm in [
        &report.thm_mine_par_invariance,
        &report.thm_mine_non_authority,
        &report.thm_mine_forbids_authoritative,
        &report.thm_part_mine_spec,
    ] {
        let hex = thm.digest.to_hex();
        let st = Command::new(&seed_bin)
            .args(["has-thm", "--cas", cas_dir.to_str().unwrap(), &hex])
            .status()
            .expect("run holw-seed has-thm");
        assert!(
            st.success(),
            "cold holw-seed has-thm FAILED for {} ({hex})",
            thm.name
        );
    }

    println!("\n=== Live `core/seed/build/holw-seed` 0x07 Proof Digests (`0x3027_xxxx`) ===");
    println!("entries_admitted : {}", report.entries_admitted);
    println!("ledger_tip       : {}", report.ledger_tip.to_hex());
    println!(
        "THM_MINE_PAR_INVARIANCE        (axioms=0x{:02x}): {}",
        report.thm_mine_par_invariance.used_axioms,
        report.thm_mine_par_invariance.digest.to_hex()
    );
    println!(
        "THM_MINE_NON_AUTHORITY         (axioms=0x{:02x}): {}",
        report.thm_mine_non_authority.used_axioms,
        report.thm_mine_non_authority.digest.to_hex()
    );
    println!(
        "THM_MINE_FORBIDS_AUTHORITATIVE (axioms=0x{:02x}): {}",
        report.thm_mine_forbids_authoritative.used_axioms,
        report.thm_mine_forbids_authoritative.digest.to_hex()
    );
    println!(
        "THM_PART_MINE_SPEC             (axioms=0x{:02x}): {}",
        report.thm_part_mine_spec.used_axioms,
        report.thm_part_mine_spec.digest.to_hex()
    );
    println!("cold holw-seed replay          : PASS ({})", replay_stdout.trim());
}

// ============================================================================
// TEST 6: Static Hygiene (`wrela/mine.wrela`, `proofs/`, zero HashMap/unwrap/legacy core)
// ============================================================================

#[test]
fn test_mine_static_hygiene_and_pinned_hol() {
    let crate_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mine_wrela = fs::read_to_string(crate_dir.join("wrela/mine.wrela"))
        .expect("read wrela/mine.wrela");
    assert!(mine_wrela.contains("machine Mine strength non_authoritative defaults SafeDefaultsV1"));
    assert!(mine_wrela.contains("effect EmitJson"));
    assert!(mine_wrela.contains("effect Conjecture"));
    assert!(mine_wrela.contains("effect CatalogEntry"));
    assert!(!mine_wrela.contains("effect CoreAdmit"));
    assert!(!mine_wrela.contains("effect Activate"));
    assert!(!mine_wrela.contains("effect WriteFile"));

    // Verify `proofs/mine_spec_proofs.hol` parses cleanly with pin verification
    let expected_hol = wrela_self_mine::proofs::canonical_mine_proofs_hol().expect("gen hol");
    let hol_path = crate_dir.join("proofs/mine_spec_proofs.hol");
    let hol_src = fs::read_to_string(&hol_path).expect("read proofs/mine_spec_proofs.hol");
    assert_eq!(hol_src, expected_hol, "mine_spec_proofs.hol must match canonical_mine_proofs_hol()");
    let parsed: HolV2File = parse_hol_v2(&hol_src, true).expect("verify mine_spec_proofs.hol pin");
    assert_eq!(print_hol_v2_file(&parsed), hol_src);
    assert!(parsed.forms.iter().any(|f| matches!(
        f,
        HolV2Form::Def { ext_id, .. } if (*ext_id & 0xffff_0000) == 0x3027_0000
    )));

    // Verify ZERO HashMap/HashSet, ZERO holw_core::{hol,core,cas}, ZERO unsafe, ZERO unwrap/panic! in src/
    let src_dir = crate_dir.join("src");
    for entry in fs::read_dir(&src_dir).expect("read src/") {
        let p = entry.expect("dir entry").path();
        if p.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let text = fs::read_to_string(&p).expect("read rs");
        let name = p.file_name().unwrap().to_string_lossy();
        assert!(!text.contains("HashMap"), "forbidden HashMap in src/{name}");
        assert!(!text.contains("HashSet"), "forbidden HashSet in src/{name}");
        assert!(!text.contains("holw_core::hol"), "forbidden holw_core::hol in src/{name}");
        assert!(!text.contains("holw_core::core"), "forbidden holw_core::core in src/{name}");
        assert!(!text.contains("holw_core::cas"), "forbidden holw_core::cas in src/{name}");
        assert!(!text.contains("unwrap("), "forbidden unwrap( in src/{name}");
        assert!(!text.contains("expect("), "forbidden expect( in src/{name}");
        assert!(!text.contains("panic!("), "forbidden panic!( in src/{name}");
        assert!(!text.contains("todo!("), "forbidden todo!( in src/{name}");
        assert!(!text.contains("unimplemented!("), "forbidden unimplemented!( in src/{name}");
        assert!(!text.contains("unreachable!("), "forbidden unreachable!( in src/{name}");
    }
}
