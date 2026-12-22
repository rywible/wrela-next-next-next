//! Stage 5 Milestone 1 — `PR-56` (`wrela-self-check`, `0x3025_xxxx`) Verification Suite.
//!
//! Covers:
//! 1. Standalone zero-import DetWasm `CK5R`/`CK5O` module (`mask=0x00B8`, `NoHoleReachesCore`)
//! 2. All 5 locked `CK5R` ops (`CHECK_CONTRACT`, `EXTRACT_GOALS`, `STITCH_PROOF` 37-op MP gadget,
//!    `VERIFY_SALIENCE_AND_EXAMPLES`, `SUBMIT_CLAIM` with opaque `checker_hash` & `VM_FALLBACK`)
//! 3. Automatic spec-cached `wrela probe` (`0 ms` cache hit, fresh `<= 2 s`, PosixDisk/NetChaos DST,
//!    all negative controls, top 3-5 Surprising Allowed Behaviors + `--strict`)
//! 4. Typed `FailureKind` compact dossiers (`<= 50` lines, dual `--json` & `--prose`)
//! 5. Live `0x07` proofs in `core/seed/build/holw-seed` (`0x3025_xxxx` + `0x3023_0102` `C_PART_CHECK_SPEC`)
//!    + cold `holw-seed replay` PASS
//! 6. Perf gates (`goals`/`stitch <= 50 ms` on 1,000-op draft, `submit <= 1 ms/claim`, `probe` 0 ms cached / <= 2 s fresh).

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use holw_sdk::detwasm::parse_det_wasm;
use holw_sdk::v2::{parse_hol_v2, Digest128, V2ProofOp, V2Record, V2Term, ALLOWED_AXIOMS_V2};

use wrela_self_check::dossier::{
    CatalogMatchBrief, DossierLocation, FailureDossier, FailureKind, MinimalCounterexample,
    TraceStepSummary, VmFailureInfo, MAX_DOSSIER_LINES,
};
use wrela_self_check::holes::{
    encode_hld2, extract_goals, stitch_proof, tm_ident_bool, tm_true, ty_bool, ty_fun, Hld2Draft,
    Hld2Record, HoleOp,
};
use wrela_self_check::mir2::{
    ChoiceDomain, ChoiceEntry, EffectEntry, EmitEntry, EventAuth, EventEntry, EvictPolicy,
    GuardEntry, InvEntry, MirBinaryOp, MirExpr, MirExprKind, MirMachine, MirRelaxation,
    MirScenario, MirType, MirVal, OverrideEntry, OverrideSpec, Param, ProjectDefaults, SafeLaw,
    ScenarioKind, ScenarioStep, StateEntry, TransitionEntry, TransitionKind, UsePin,
};
use wrela_self_check::ops::{
    build_check_contract_body, build_extract_goals_body, build_stitch_proof_body,
    build_submit_claim_body, build_verify_salience_body, ExampleRowCandidate, LiveSeedHost,
    PartCheckEngine, SalienceCandidate,
};
use wrela_self_check::probe::{run_probe, ProbeCache, ProbeConfig};
use wrela_self_check::proofs::{
    admit_and_verify_part_check_proofs, generate_part_check_0x3025_hol, V2HolbBuilder,
};
use wrela_self_check::wasm_part::{emit_part_check_detwasm, PartCheckWasmRunner};
use wrela_self_check::wire::{
    Ck5Request, CK_STATUS_ERR, CK_STATUS_OK, DEFAULT_SEED, EFF_CORE_ADMIT, EFF_CORE_QUERY,
    OP_CHECK_CONTRACT, OP_EXTRACT_GOALS, OP_STITCH_PROOF, OP_SUBMIT_CLAIM,
    OP_VERIFY_SALIENCE_AND_EXAMPLES, PART_ABI_VERSION, PART_CHECK_MASK,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

fn sample_refl_holb(fvar_id: u32) -> Vec<u8> {
    let mut b = V2HolbBuilder::new();
    let fv = b.tm(&V2Term::FVar(fvar_id, ty_bool()));
    b.op(V2ProofOp::Refl { term: fv });
    b.finish().expect("encode refl holb")
}

fn sample_imp_tt_frag() -> Vec<u8> {
    let t = tm_true();
    let i_tm = tm_ident_bool();
    let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
    let f_bv = V2Term::BVar(0, bbb.clone());
    let l_tm = V2Term::abs(bbb, V2Term::app(V2Term::app(f_bv, t.clone()), t));

    let mut b = V2HolbBuilder::new();
    let i_i = b.tm(&i_tm);
    let s_t = b.op(V2ProofOp::Refl { term: i_i });
    let l_i = b.tm(&l_tm);
    let s_and_tt = b.op(V2ProofOp::Refl { term: l_i });
    b.op(V2ProofOp::DeductAntisym {
        s1: s_and_tt,
        s2: s_t,
    });
    b.finish().expect("encode imp(T,T) frag")
}

fn sample_two_hole_draft() -> Vec<u8> {
    let t = tm_true();
    let mut b = V2HolbBuilder::new();
    let t_i = b.tm(&t);
    let mut recs: Vec<Hld2Record> = b.into_records().into_iter().map(Hld2Record::V2).collect();
    // step 0: ASSUME(T)
    recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Assume { prop: t_i })));
    // step 1: HOLE 0 ({T} ⊢ T)
    recs.push(Hld2Record::Hole(HoleOp {
        hole_id: 0,
        hyps: vec![t_i],
        concl: t_i,
        label: "hole_left".to_string(),
    }));
    // step 2: HOLE 1 ({T} ⊢ T)
    recs.push(Hld2Record::Hole(HoleOp {
        hole_id: 1,
        hyps: vec![t_i],
        concl: t_i,
        label: "hole_right".to_string(),
    }));
    // step 3: DEDUCT_ANTISYM(1, 2) -> ⊢ T = T (empty hyps!)
    recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::DeductAntisym {
        s1: 1,
        s2: 2,
    })));
    encode_hld2(&Hld2Draft { records: recs }).expect("encode 2-hole draft")
}



/// Builds a clean, healthy, non-vacuous counter/ledger machine for positive testing.
fn healthy_counter_machine() -> MirMachine {
    let mut m = MirMachine::empty("HealthyCounter");
    m.reply_variants = vec!["Ok".into(), "Rejected".into(), "Acked".into()];
    m.effects.push(EffectEntry {
        name: "LogCount".into(),
        params: vec![Param {
            name: "v".into(),
            ty: MirType::Range { lo: 0, hi: 10 },
            is_secret: false,
        }],
    });
    m.states.push(StateEntry {
        name: "count".into(),
        ty: MirType::Range { lo: 0, hi: 10 },
        secret: false,
        durable: true,
        cap: None,
        evict: EvictPolicy::Reject,
        init: MirExpr::int_lit(0, MirType::Range { lo: 0, hi: 10 }),
    });
    m.invariants.push(InvEntry {
        name: "count_bounded".into(),
        expr: MirExpr::binary(
            MirBinaryOp::Le,
            MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
            MirExpr::int_lit(10, MirType::Range { lo: 0, hi: 10 }),
            MirType::Bool,
        ),
    });
    // Event `inc(delta: 1..2)` increments count when count + delta <= 10.
    m.events.push(EventEntry {
        name: "inc".into(),
        auth: EventAuth::Public,
        fuel_bound: 0, // intentionally 0 to exercise bound derivation!
        alloc_bound: 0,
        params: vec![Param {
            name: "delta".into(),
            ty: MirType::Range { lo: 1, hi: 2 },
            is_secret: false,
        }],
        choices: Vec::new(),
        guards: vec![GuardEntry {
            cond: MirExpr::binary(
                MirBinaryOp::Le,
                MirExpr::binary(
                    MirBinaryOp::Add,
                    MirExpr::state_var("count", MirType::U64),
                    MirExpr::param_var("delta", MirType::U64),
                    MirType::U64,
                ),
                MirExpr::int_lit(10, MirType::U64),
                MirType::Bool,
            ),
            fail_reply: MirExpr::reply("Rejected"),
        }],
        part_calls: Vec::new(),
        transitions: vec![TransitionEntry {
            field: "count".into(),
            kind: TransitionKind::Assign(MirExpr::binary(
                MirBinaryOp::Add,
                MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
                MirExpr::param_var("delta", MirType::Range { lo: 1, hi: 2 }),
                MirType::Range { lo: 0, hi: 10 },
            )),
        }],
        emits: vec![EmitEntry {
            effect: "LogCount".into(),
            args: vec![MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 })],
        }],
        reply: MirExpr::reply("Acked"),
    });
    // Event `reset()` resets count back to 0 when count > 0 (prevents deadlock at count == 10!).
    m.events.push(EventEntry {
        name: "reset".into(),
        auth: EventAuth::Public,
        fuel_bound: 5000,
        alloc_bound: 4096,
        params: Vec::new(),
        choices: Vec::new(),
        guards: vec![GuardEntry {
            cond: MirExpr::binary(
                MirBinaryOp::Gt,
                MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
                MirExpr::int_lit(0, MirType::Range { lo: 0, hi: 10 }),
                MirType::Bool,
            ),
            fail_reply: MirExpr::reply("Rejected"),
        }],
        part_calls: Vec::new(),
        transitions: vec![TransitionEntry {
            field: "count".into(),
            kind: TransitionKind::Assign(MirExpr::int_lit(0, MirType::Range { lo: 0, hi: 10 })),
        }],
        emits: Vec::new(),
        reply: MirExpr::reply("Ok"),
    });
    // Inline `witness` and `forbid` scenarios:
    m.scenarios.push(MirScenario {
        kind: ScenarioKind::Witness,
        name: "happy_inc_and_reset".into(),
        steps: vec![
            ScenarioStep {
                event: "inc".into(),
                args: vec![MirExpr::int_lit(2, MirType::Range { lo: 1, hi: 2 })],
            },
            ScenarioStep {
                event: "reset".into(),
                args: Vec::new(),
            },
        ],
        predicate: MirExpr::binary(
            MirBinaryOp::Eq,
            MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
            MirExpr::int_lit(0, MirType::Range { lo: 0, hi: 10 }),
            MirType::Bool,
        ),
    });
    m.scenarios.push(MirScenario {
        kind: ScenarioKind::Forbid,
        name: "never_exceeds_ten".into(),
        steps: vec![ScenarioStep {
            event: "inc".into(),
            args: vec![MirExpr::int_lit(2, MirType::Range { lo: 1, hi: 2 })],
        }],
        predicate: MirExpr::binary(
            MirBinaryOp::Gt,
            MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
            MirExpr::int_lit(10, MirType::Range { lo: 0, hi: 10 }),
            MirType::Bool,
        ),
    });
    m
}

// ============================================================================
// TEST 1: Standalone Zero-Import DetWasm `part check` Module (`CK5R`/`CK5O`)
// ============================================================================

#[test]
fn test_detwasm_part_check_module_abi_mask_and_no_hole_reaches_core() {
    let wasm = emit_part_check_detwasm();
    parse_det_wasm(&wasm).expect("valid zero-import DetWasm binary");

    // Verify Lock 2 §7.4 section ordering (1, 3, 5, 6, 7, 10) and zero import/custom sections.
    assert_eq!(&wasm[..8], b"\0asm\x01\0\0\0");
    let mut pos = 8usize;
    let mut sec_ids = Vec::new();
    while pos < wasm.len() {
        let id = wasm[pos];
        pos += 1;
        let mut sz = 0u32;
        let mut shift = 0u32;
        loop {
            let b = wasm[pos];
            pos += 1;
            sz |= u32::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                break;
            }
            shift += 7;
        }
        sec_ids.push(id);
        pos += sz as usize;
    }
    assert_eq!(sec_ids, vec![1, 3, 5, 6, 7, 10], "exact section order, zero imports/custom");

    let mut runner = PartCheckWasmRunner::instantiate().expect("instantiate part_check DetWasm");
    assert_eq!(runner.abi_version().unwrap(), PART_ABI_VERSION);
    let p1 = runner.alloc(13).unwrap();
    let p2 = runner.alloc(17).unwrap();
    assert!(p1 > 0 && (p1 & 7) == 0);
    assert!(p2 > p1 && (p2 & 7) == 0);
    assert_eq!(runner.alloc(2 * 1024 * 1024).unwrap(), 0, "OOM returns 0");

    let mut vm = holw_sdk::detwasm::DetWasmInstance::from_bytes(
        &wasm,
        holw_sdk::detwasm::VmMemoryConfig::with_max_pages(4096),
    ).unwrap();
    let base = vm.call_i32_1("part_alloc", 256, 10_000).unwrap();
    let output = base + 128;
    let mut frame = [0u8; 16];
    frame[..4].copy_from_slice(b"W5IN");
    frame[4] = 2;
    vm.memory_write(base as u32, &frame).unwrap();
    for (ptr, len, out, cap, error) in [
        (0, 16, output, 64, -1),
        (-4, 16, output, 64, -1),
        (base, -1, output, 64, -1),
        (base, 16, -4, 64, -2),
        (base, 16, output, -1, -2),
        (base, 16, base + 8, 64, -2),
        (base, 16, output, 64, -1), // unsolicited reply
    ] {
        assert_eq!(vm.call_i32_4("part_step", ptr, len, out, cap, 100_000).unwrap(), error);
    }

    // 1. Live HOLB submission through DetWasm trampoline -> SeedCore!
    let mut host = LiveSeedHost::spawn().expect("spawn live SeedCore");
    let holb = sample_refl_holb(77);
    let req = Ck5Request {
        op: OP_SUBMIT_CLAIM,
        fuel_budget: 1_000_000,
        seed: DEFAULT_SEED,
        body: build_submit_claim_body(0, &holb, None),
    };
    let (resp, effs) = runner.run_request(&req, &mut host).expect("run HOLB submit in DetWasm");
    assert_eq!(resp.status, CK_STATUS_OK);
    assert_eq!(resp.body.len(), 128, "returned 128-byte admitted theorem digest");
    assert_eq!(effs.len(), 1);
    assert_eq!(effs[0].tag, EFF_CORE_ADMIT);
    assert_eq!((PART_CHECK_MASK >> effs[0].tag) & 1, 1);

    // 2. Opaque CHKA submission with VM_FALLBACK -> DetWasm queries LAST_VM and falls back to k0_holb!
    host.forced_chk_fallback_once = true;
    let mut fake_chk = b"CHKA\x02\x02\x00\x00".to_vec();
    fake_chk.extend_from_slice(&[0xABu8; 160]);
    let k0_holb = sample_refl_holb(88);
    let req_fb = Ck5Request {
        op: OP_SUBMIT_CLAIM,
        fuel_budget: 1_000_000,
        seed: DEFAULT_SEED,
        body: build_submit_claim_body(1, &fake_chk, Some(&k0_holb)),
    };
    let (resp_fb, effs_fb) = runner
        .run_request(&req_fb, &mut host)
        .expect("run CHKA fallback in DetWasm");
    assert_eq!(resp_fb.status, CK_STATUS_OK);
    assert_eq!(resp_fb.body.len(), 128);
    assert_eq!(effs_fb.len(), 3, "CHKA admit -> LAST_VM query -> k0_holb admit");
    assert_eq!(effs_fb[0].tag, EFF_CORE_ADMIT);
    assert_eq!(effs_fb[1].tag, EFF_CORE_QUERY);
    assert_eq!(effs_fb[2].tag, EFF_CORE_ADMIT);

    // 3. NEGATIVE CONTROL (in-Wasm NoHoleReachesCore): `.hld2` rejected with ZERO CORE_ADMIT!
    let hld2 = sample_two_hole_draft();
    let req_hole = Ck5Request {
        op: OP_SUBMIT_CLAIM,
        fuel_budget: 1_000_000,
        seed: DEFAULT_SEED,
        body: build_submit_claim_body(0, &hld2, None),
    };
    let (resp_hole, effs_hole) = runner
        .run_request(&req_hole, &mut host)
        .expect("run HLD2 negative control in DetWasm");
    assert_eq!(resp_hole.status, CK_STATUS_ERR);
    assert!(effs_hole.is_empty(), "NoHoleReachesCore: ZERO W5EF emitted on .hld2!");

    // 4. EXTRACT_GOALS through DetWasm -> OK with ZERO CORE_ADMIT!
    let req_goals = Ck5Request {
        op: OP_EXTRACT_GOALS,
        fuel_budget: 1_000_000,
        seed: DEFAULT_SEED,
        body: build_extract_goals_body(&hld2),
    };
    let (resp_g, effs_g) = runner.run_request(&req_goals, &mut host).expect("goals in DetWasm");
    assert_eq!(resp_g.status, CK_STATUS_OK);
    assert!(effs_g.is_empty(), "EXTRACT_GOALS must emit ZERO CORE_ADMIT");

    println!(
        "DetWasm part_check verified: size={} bytes, module_digest={}..., total_wasm_fuel={}",
        runner.wasm_bytes.len(),
        &runner.module_digest.to_hex()[..16],
        runner.total_fuel_consumed()
    );
}

// ============================================================================
// TEST 2: Op 0x01 CHECK_CONTRACT (14 laws, PDF2 binding, UsePins, BFS, bounds)
// ============================================================================

#[test]
fn test_op01_check_contract_laws_overrides_pins_bounds_and_negatives() {
    let mut host = LiveSeedHost::spawn().expect("spawn SeedCore");
    let mut eng = PartCheckEngine::new();

    // Admit real UsePin def_hash + sanity_thm in live SeedCore first.
    let def_blob = sample_refl_holb(101);
    let sanity_blob = sample_refl_holb(102);
    let (def_d, _) = host.seed.admit_holb(&def_blob).expect("admit def");
    let (san_d, _) = host.seed.admit_holb(&sanity_blob).expect("admit sanity");

    let pd = ProjectDefaults {
        name: "AcmeDefaults".into(),
        extras: vec![UsePin {
            alias: "conserve_val".into(),
            domain: "finance".into(),
            name: "conserve_val".into(),
            const_ext: 0x302A_0001,
            def_hash: Digest128(def_d),
            sanity_thms: vec![Digest128(san_d)],
        }],
    };
    let pdf2_bytes = pd.encode();

    let mut m = healthy_counter_machine();
    m.defaults_name = "AcmeDefaults".into();
    m.defaults_digest = pd.digest();
    m.uses.push(UsePin {
        alias: "add_safe".into(),
        domain: "arith".into(),
        name: "add_safe".into(),
        const_ext: 0x302A_0002,
        def_hash: Digest128(def_d),
        sanity_thms: vec![Digest128(san_d)],
    });
    let mir2_bytes = m.encode();

    // Positive check: passes all 14 laws, PDF2 binding, UsePin CORE_QUERY HAS_THM, BFS, bound derivation!
    let req_ok = Ck5Request {
        op: OP_CHECK_CONTRACT,
        fuel_budget: 5_000_000,
        seed: DEFAULT_SEED,
        body: build_check_contract_body(&mir2_bytes, Some(&pdf2_bytes), 6, 128),
    };
    let resp_ok = eng.execute(&req_ok, &mut host);
    assert_eq!(
        resp_ok.status,
        CK_STATUS_OK,
        "expected OK, got: {}",
        String::from_utf8_lossy(&resp_ok.body)
    );
    let ok_str = String::from_utf8(resp_ok.body).unwrap();
    assert!(ok_str.contains("\"laws_checked\":14"));
    assert!(ok_str.contains("\"verified_pins\":2"));
    assert!(ok_str.contains("\"event\":\"inc\""), "derived bound for fuel_bound==0");
    assert!(host.emitted_frames.iter().any(|f| f.tag == EFF_CORE_QUERY));

    // Negative 1: weakened / tampered PDF2 -> ERR_DEFAULTS_WEAKENED!
    let mut weakened_pd = pd.clone();
    weakened_pd.extras.clear();
    let weakened_pdf2 = weakened_pd.encode();
    let req_weak = Ck5Request {
        op: OP_CHECK_CONTRACT,
        fuel_budget: 5_000_000,
        seed: DEFAULT_SEED,
        body: build_check_contract_body(&mir2_bytes, Some(&weakened_pdf2), 4, 64),
    };
    let resp_weak = eng.execute(&req_weak, &mut host);
    assert_eq!(resp_weak.status, CK_STATUS_ERR);
    assert!(
        String::from_utf8_lossy(&resp_weak.body).contains("ERR_DEFAULTS_WEAKENED"),
        "weakened PDF2 must fail with ERR_DEFAULTS_WEAKENED"
    );

    // Negative 2: forbidden override on non-relaxable law (all 7 non-relaxable laws!) -> E_OVERRIDE_FORBIDDEN
    for non_relax_law in [
        SafeLaw::AtomicStep,
        SafeLaw::DeterministicTotal,
        SafeLaw::ValidMigration,
        SafeLaw::FailClosedExternal,
        SafeLaw::ClosedEffects,
        SafeLaw::StrictIsolation,
        SafeLaw::ExplicitAuthorization,
    ] {
        let mut bad_m = healthy_counter_machine();
        bad_m.overrides.push(OverrideEntry {
            law_id: non_relax_law.id(),
            spec: OverrideSpec::SilentEviction,
            reason: "attempt illegal relaxation".into(),
        });
        let req_bad = Ck5Request {
            op: OP_CHECK_CONTRACT,
            fuel_budget: 5_000_000,
            seed: DEFAULT_SEED,
            body: build_check_contract_body(&bad_m.encode(), None, 4, 64),
        };
        let resp_bad = eng.execute(&req_bad, &mut host);
        assert_eq!(resp_bad.status, CK_STATUS_ERR);
        assert!(String::from_utf8_lossy(&resp_bad.body).contains("E_OVERRIDE_FORBIDDEN"));
    }

    // Negative 3: evict fifo without SilentEviction override -> E_EVICT_WITHOUT_OVERRIDE
    let mut bad_evict = healthy_counter_machine();
    bad_evict.states.push(StateEntry {
        name: "cache".into(),
        ty: MirType::Map(Box::new(MirType::U64), Box::new(MirType::U64)),
        secret: false,
        durable: false,
        cap: Some(16),
        evict: EvictPolicy::Fifo,
        init: MirExpr::new(
            MirExprKind::EmptyMap,
            MirType::Map(Box::new(MirType::U64), Box::new(MirType::U64)),
        ),
    });
    let resp_evict = eng.execute(
        &Ck5Request {
            op: OP_CHECK_CONTRACT,
            fuel_budget: 5_000_000,
            seed: DEFAULT_SEED,
            body: build_check_contract_body(&bad_evict.encode(), None, 4, 64),
        },
        &mut host,
    );
    assert_eq!(resp_evict.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_evict.body).contains("E_EVICT_WITHOUT_OVERRIDE"));

    // Negative 4: unpinned / missing theorem hash in UsePin -> E_UNPINNED_DOMAIN_MATH
    let mut bad_pin = healthy_counter_machine();
    bad_pin.uses.push(UsePin {
        alias: "ghost_fn".into(),
        domain: "math".into(),
        name: "ghost_fn".into(),
        const_ext: 0x302A_9999,
        def_hash: Digest128([0xEE; 128]),
        sanity_thms: vec![Digest128(san_d)],
    });
    let resp_pin = eng.execute(
        &Ck5Request {
            op: OP_CHECK_CONTRACT,
            fuel_budget: 5_000_000,
            seed: DEFAULT_SEED,
            body: build_check_contract_body(&bad_pin.encode(), None, 4, 64),
        },
        &mut host,
    );
    assert_eq!(resp_pin.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_pin.body).contains("E_UNPINNED_DOMAIN_MATH"));

    // Negative 5: BFS invariant counterexample
    let mut bad_inv = healthy_counter_machine();
    bad_inv.events[0].guards.clear(); // remove count + delta <= 10 guard -> invariant breaks!
    bad_inv.states[0].init = MirExpr::int_lit(9, MirType::Range { lo: 0, hi: 20 });
    bad_inv.states[0].ty = MirType::Range { lo: 0, hi: 20 };
    bad_inv.events[0].transitions[0].kind = TransitionKind::Assign(MirExpr::binary(
        MirBinaryOp::Add,
        MirExpr::state_var("count", MirType::U64),
        MirExpr::int_lit(2, MirType::U64),
        MirType::U64,
    ));
    let resp_inv = eng.execute(
        &Ck5Request {
            op: OP_CHECK_CONTRACT,
            fuel_budget: 5_000_000,
            seed: DEFAULT_SEED,
            body: build_check_contract_body(&bad_inv.encode(), None, 4, 64),
        },
        &mut host,
    );
    assert_eq!(resp_inv.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_inv.body).contains("ERR_INVARIANT_VIOLATION"));

    // Negative 6: secret state emitted publicly -> E_SECRET_LEAK
    let mut bad_sec = healthy_counter_machine();
    bad_sec.states[0].secret = true;
    let resp_sec = eng.execute(
        &Ck5Request {
            op: OP_CHECK_CONTRACT,
            fuel_budget: 5_000_000,
            seed: DEFAULT_SEED,
            body: build_check_contract_body(&bad_sec.encode(), None, 4, 64),
        },
        &mut host,
    );
    assert_eq!(resp_sec.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_sec.body).contains("E_SECRET_LEAK"));
}

// ============================================================================
// TEST 3: Op 0x02 EXTRACT_GOALS & Op 0x03 STITCH_PROOF (37-op MP gadget + 1000-op perf gate)
// ============================================================================

#[test]
fn test_op02_extract_goals_and_op03_stitch_proof_37op_mp_gadget_live_seed_and_perf() {
    let mut host = LiveSeedHost::spawn().expect("spawn SeedCore");
    let mut eng = PartCheckEngine::new();

    let draft = sample_two_hole_draft();
    let frag = sample_imp_tt_frag();

    // 1. EXTRACT_GOALS: zero CORE_ADMIT!
    let before_admits = host.core_admit_count();
    let resp_g = eng.execute(
        &Ck5Request {
            op: OP_EXTRACT_GOALS,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_extract_goals_body(&draft),
        },
        &mut host,
    );
    assert_eq!(resp_g.status, CK_STATUS_OK);
    assert_eq!(host.core_admit_count(), before_admits, "EXTRACT_GOALS emitted 0 CORE_ADMIT");
    let g_str = String::from_utf8(resp_g.body).unwrap();
    assert!(g_str.contains("\"skeleton_valid\":true"));
    assert!(g_str.contains("\"label\":\"hole_left\""));
    assert!(g_str.contains("\"label\":\"hole_right\""));

    // 2. STITCH_PROOF with admit=0 -> zero CORE_ADMIT!
    let resp_s0 = eng.execute(
        &Ck5Request {
            op: OP_STITCH_PROOF,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_stitch_proof_body(&draft, &[(0, frag.clone()), (1, frag.clone())], false),
        },
        &mut host,
    );
    assert_eq!(resp_s0.status, CK_STATUS_OK);
    assert_eq!(host.core_admit_count(), before_admits, "admit=0 emitted 0 CORE_ADMIT");

    // 3. STITCH_PROOF with admit=1 -> admits pure HOLB live in SeedCore with 0 axioms!
    let resp_s1 = eng.execute(
        &Ck5Request {
            op: OP_STITCH_PROOF,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_stitch_proof_body(&draft, &[(0, frag.clone()), (1, frag.clone())], true),
        },
        &mut host,
    );
    assert_eq!(resp_s1.status, CK_STATUS_OK);
    assert_eq!(host.core_admit_count(), before_admits + 1);
    let stitched_direct = stitch_proof(&draft, &[(0, frag.clone()), (1, frag.clone())], |_| {
        Err(wrela_self_check::holes::HoleError::new("E_REF", "unused"))
    })
    .expect("direct stitch");
    // Verify exact 37-op MP gadget count:
    // draft has 2 non-hole ops (ASSUME, DEDUCT_ANTISYM) + 2 frags (3 ops each = 6)
    // + hole 0 MP (37 ops) + hole 1 MP (37 - 8 reused constant ops g1/g10..g16 = 29 ops) = 74 ops!
    assert_eq!(stitched_direct.total_ops, 74, "exact 37-op MP gadget + first-emission constant reuse");
    let (ax, _) = host
        .seed
        .thm_canon(&stitched_direct.out_thm_digest.0)
        .expect("SeedCore has stitched thm");
    assert_eq!(ax, 0, "stitched theorem uses 0 axioms");

    // 4. Negative controls: missing hole, duplicate fill, wrong goal, DEF_CONST in fragment.
    let resp_miss = eng.execute(
        &Ck5Request {
            op: OP_STITCH_PROOF,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_stitch_proof_body(&draft, &[(0, frag.clone())], true),
        },
        &mut host,
    );
    assert_eq!(resp_miss.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_miss.body).contains("E_MISSING_HOLE"));

    let resp_dup = eng.execute(
        &Ck5Request {
            op: OP_STITCH_PROOF,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_stitch_proof_body(&draft, &[(0, frag.clone()), (0, frag.clone())], true),
        },
        &mut host,
    );
    assert_eq!(resp_dup.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_dup.body).contains("E_DUPLICATE_FILL"));

    let wrong_frag = sample_refl_holb(999);
    let resp_wrong = eng.execute(
        &Ck5Request {
            op: OP_STITCH_PROOF,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_stitch_proof_body(&draft, &[(0, wrong_frag), (1, frag.clone())], true),
        },
        &mut host,
    );
    assert_eq!(resp_wrong.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_wrong.body).contains("E_FRAGMENT_GOAL"));

    let mut def_frag_b = V2HolbBuilder::new();
    let t_i = def_frag_b.tm(&tm_true());
    def_frag_b.op(V2ProofOp::DefConst {
        ext_id: 0x3025_9999,
        arity: 0,
        rhs: t_i,
    });
    let def_frag = def_frag_b.finish().unwrap();
    let resp_def = eng.execute(
        &Ck5Request {
            op: OP_STITCH_PROOF,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_stitch_proof_body(&draft, &[(0, def_frag), (1, frag.clone())], true),
        },
        &mut host,
    );
    assert_eq!(resp_def.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_def.body).contains("E_FRAGMENT_DEFINES"));
    assert_eq!(host.core_admit_count(), before_admits + 1, "zero extra admits on failures");

    // 5. PERF GATE: 1,000-op draft `goals` <= 50 ms AND `stitch` <= 50 ms!
    let t = tm_true();
    let mut b1000 = V2HolbBuilder::new();
    let t_idx = b1000.tm(&t);
    let mut recs1000: Vec<Hld2Record> = b1000
        .into_records()
        .into_iter()
        .map(Hld2Record::V2)
        .collect();
    // 997 REFL(T) steps + ASSUME(T) + HOLE 0 ({T} ⊢ T) + DEDUCT_ANTISYM -> 1,000 ops exact!
    for _ in 0..997 {
        recs1000.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Refl { term: t_idx })));
    }
    recs1000.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Assume { prop: t_idx })));
    recs1000.push(Hld2Record::Hole(HoleOp {
        hole_id: 0,
        hyps: vec![t_idx],
        concl: t_idx,
        label: "perf_hole".to_string(),
    }));
    recs1000.push(Hld2Record::V2(V2Record::Op(V2ProofOp::DeductAntisym {
        s1: 998,
        s2: 997,
    })));
    let draft1000 = encode_hld2(&Hld2Draft { records: recs1000 }).unwrap();

    let tg = Instant::now();
    let goals1000 = extract_goals(&draft1000, |_| {
        Err(wrela_self_check::holes::HoleError::new("E_REF", "unused"))
    })
    .unwrap();
    let goals_ms = tg.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(goals1000.total_ops, 1000);

    let ts = Instant::now();
    let stitched1000 = stitch_proof(&draft1000, &[(0, frag)], |_| {
        Err(wrela_self_check::holes::HoleError::new("E_REF", "unused"))
    })
    .unwrap();
    let stitch_ms = ts.elapsed().as_secs_f64() * 1000.0;

    // Admit the 1,000-op stitched proof live in SeedCore too!
    host.seed
        .admit_holb(&stitched1000.holb_bytes)
        .expect("SeedCore admits 1000-op stitched proof");

    println!(
        "PERF [1000-op draft]: goals={goals_ms:.3} ms (<= 50 ms), stitch={stitch_ms:.3} ms (<= 50 ms), out_ops={}",
        stitched1000.total_ops
    );
    assert!(goals_ms <= 50.0, "goals took {goals_ms:.3} ms > 50 ms");
    assert!(stitch_ms <= 50.0, "stitch took {stitch_ms:.3} ms > 50 ms");
}

// ============================================================================
// TEST 4: Op 0x04 VERIFY_SALIENCE_AND_EXAMPLES (Live SeedCore + Negative Controls)
// ============================================================================

#[test]
fn test_op04_verify_salience_and_examples_live_seed_and_negative_controls() {
    let mut host = LiveSeedHost::spawn().expect("spawn SeedCore");
    let mut eng = PartCheckEngine::new();
    let m = healthy_counter_machine();
    let mir2 = m.encode();
    let hld2 = sample_two_hole_draft();

    let hidden_cands = vec![
        // Valid: active un-overridden law 4 (AtomicStep)
        SalienceCandidate {
            line_idx: 10,
            clause_name: "AtomicStep".into(),
            kind: 0,
            law_id: SafeLaw::AtomicStep.id(),
            explicit_holb: Vec::new(),
        },
        // Valid: visible invariant `count_bounded`
        SalienceCandidate {
            line_idx: 11,
            clause_name: "count_bounded".into(),
            kind: 1,
            law_id: 0,
            explicit_holb: Vec::new(),
        },
        // NEGATIVE CONTROL 1: unentailed claim (`kind = 3`) -> MUST BE REJECTED!
        SalienceCandidate {
            line_idx: 12,
            clause_name: "unverified_hidden_clause".into(),
            kind: 3,
            law_id: 0,
            explicit_holb: Vec::new(),
        },
        // NEGATIVE CONTROL 2: `.hld2` draft passed as explicit proof -> MUST BE REJECTED!
        SalienceCandidate {
            line_idx: 13,
            clause_name: "hole_draft_hide".into(),
            kind: 2,
            law_id: 0,
            explicit_holb: hld2,
        },
    ];

    let example_cands = vec![
        // Valid T29 row: `inc(2)` from init (`count=0`) -> `Acked`, 1 effect (`LogCount`)
        ExampleRowCandidate {
            row_idx: 0,
            event: "inc".into(),
            args: vec![MirVal::Int(2)],
            expected_reply: "Acked".into(),
            expected_effects_len: 1,
        },
        // NEGATIVE CONTROL: forged/illegal row (`reset()` from `count=0` fails guard!) -> REJECTED!
        ExampleRowCandidate {
            row_idx: 1,
            event: "reset".into(),
            args: Vec::new(),
            expected_reply: "Ok".into(),
            expected_effects_len: 0,
        },
    ];

    let req = Ck5Request {
        op: OP_VERIFY_SALIENCE_AND_EXAMPLES,
        fuel_budget: 2_000_000,
        seed: DEFAULT_SEED,
        body: build_verify_salience_body(&mir2, &hidden_cands, &example_cands),
    };
    let resp = eng.execute(&req, &mut host);
    assert_eq!(resp.status, CK_STATUS_OK);
    let json = String::from_utf8(resp.body).unwrap();
    assert!(json.contains("\"clause\":\"AtomicStep\""));
    assert!(json.contains("\"clause\":\"count_bounded\""));
    assert!(json.contains("\"rejected_hidden\":[{\"line_idx\":12,\"clause\":\"unverified_hidden_clause\"},{\"line_idx\":13,\"clause\":\"hole_draft_hide\"}]"));
    assert!(json.contains("\"verified_examples\":[{\"row_idx\":0"));
    assert!(json.contains("\"rejected_examples\":[1]"));
    assert_eq!(host.core_admit_count(), 3, "2 verified salience hides + 1 verified example admitted live in SeedCore");
}

// ============================================================================
// TEST 5: Op 0x05 SUBMIT_CLAIM (Opaque fallback, NoHoleReachesCore, <= 1 ms/claim perf)
// ============================================================================

#[test]
fn test_op05_submit_claim_opaque_fallback_negative_and_perf() {
    let mut host = LiveSeedHost::spawn().expect("spawn SeedCore");
    let mut eng = PartCheckEngine::new();

    // 1. Negative control: `.hld2` rejected with ERR_HOLE_REACHES_CORE & 0 CORE_ADMIT!
    let hld2 = sample_two_hole_draft();
    let resp_hole = eng.execute(
        &Ck5Request {
            op: OP_SUBMIT_CLAIM,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_submit_claim_body(0, &hld2, None),
        },
        &mut host,
    );
    assert_eq!(resp_hole.status, CK_STATUS_ERR);
    assert!(String::from_utf8_lossy(&resp_hole.body).contains("ERR_HOLE_REACHES_CORE"));
    assert_eq!(host.core_admit_count(), 0);

    // 2. Opaque CHKA with VM_FALLBACK -> clean fallback to k0_holb!
    host.forced_chk_fallback_once = true;
    let mut opaque_chk = b"CHKA\x02\x02\x00\x00".to_vec();
    opaque_chk.extend_from_slice(&[0x5Cu8; 160]);
    let k0 = sample_refl_holb(555);
    let resp_fb = eng.execute(
        &Ck5Request {
            op: OP_SUBMIT_CLAIM,
            fuel_budget: 1_000_000,
            seed: DEFAULT_SEED,
            body: build_submit_claim_body(1, &opaque_chk, Some(&k0)),
        },
        &mut host,
    );
    assert_eq!(resp_fb.status, CK_STATUS_OK);
    assert!(String::from_utf8_lossy(&resp_fb.body).contains("\"fallback_used\":true"));

    // 3. PERF GATE: submit overhead <= 1.0 ms/claim across 100 claims!
    let blobs: Vec<Vec<u8>> = (0..100u32).map(|i| sample_refl_holb(10_000 + i)).collect();
    let t0 = Instant::now();
    for blob in &blobs {
        let r = eng.execute(
            &Ck5Request {
                op: OP_SUBMIT_CLAIM,
                fuel_budget: 1_000_000,
                seed: DEFAULT_SEED,
                body: build_submit_claim_body(0, blob, None),
            },
            &mut host,
        );
        assert_eq!(r.status, CK_STATUS_OK);
    }
    let avg_ms = (t0.elapsed().as_secs_f64() * 1000.0) / (blobs.len() as f64);
    println!("PERF [submit]: avg={avg_ms:.4} ms/claim over {} claims (<= 1.0 ms/claim)", blobs.len());
    assert!(avg_ms <= 1.0, "submit overhead {avg_ms:.4} ms/claim > 1.0 ms/claim");
}

// ============================================================================
// TEST 6: Automatic Spec-Cached `wrela probe` (0 ms cache, <= 2 s fresh, DST, --strict, 9 negatives)
// ============================================================================

#[test]
fn test_wrela_probe_cache_0ms_dst_strict_and_all_negative_controls() {
    let tmp_cache = std::env::temp_dir().join(format!("wrela_pr56_probe_cache_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_cache);

    // 1. Healthy spec: fresh run <= 2 s + second run hits cache in 0 ms (in-memory AND disk)!
    let healthy = healthy_counter_machine();
    let cfg = ProbeConfig {
        cache_dir: Some(tmp_cache.clone()),
        ..ProbeConfig::default()
    };
    let mut cache = ProbeCache::new();
    let rep_fresh = run_probe(&healthy, &cfg, Some(&mut cache));
    assert!(rep_fresh.ok, "healthy machine should pass probe: {}", rep_fresh.render_prose());
    assert!(!rep_fresh.cache_hit);
    assert!(rep_fresh.elapsed_ms <= 2000, "fresh probe took {} ms > 2000 ms", rep_fresh.elapsed_ms);
    assert!(rep_fresh.dst_crash_schedules_tested > 0);

    let rep_mem_hit = run_probe(&healthy, &cfg, Some(&mut cache));
    assert!(rep_mem_hit.ok);
    assert!(rep_mem_hit.cache_hit);
    assert_eq!(rep_mem_hit.elapsed_ms, 0, "in-memory cache hit must be 0 ms");

    // Cold in-memory cache still hits disk cache in 0 ms!
    let mut cold_cache = ProbeCache::new();
    let rep_disk_hit = run_probe(&healthy, &cfg, Some(&mut cold_cache));
    assert!(rep_disk_hit.ok);
    assert!(rep_disk_hit.cache_hit);
    assert_eq!(rep_disk_hit.elapsed_ms, 0, "disk cache hit must be 0 ms");
    let cache_entry = fs::read_dir(&tmp_cache).unwrap().next().unwrap().unwrap().path();
    fs::write(cache_entry, b"false 0 0\n").unwrap();
    let repaired = run_probe(&healthy, &cfg, Some(&mut ProbeCache::new()));
    assert!(!repaired.cache_hit);
    assert_eq!(repaired.states_explored, rep_fresh.states_explored);
    let reduced = ProbeConfig { max_bfs_depth: 1, ..cfg.clone() };
    assert!(!run_probe(&healthy, &reduced, Some(&mut cache)).cache_hit);
    let _ = fs::remove_dir_all(&tmp_cache);

    println!(
        "PERF [wrela probe]: fresh={} ms (<= 2000 ms), cached={} ms (== 0 ms), states={}, dst_crashes={}",
        rep_fresh.elapsed_ms, rep_mem_hit.elapsed_ms, rep_fresh.states_explored, rep_fresh.dst_crash_schedules_tested
    );

    // 2. NEGATIVE 1: Vacuous spec (initial state violates invariant)
    let mut vac = healthy_counter_machine();
    vac.states[0].init = MirExpr::int_lit(99, MirType::Range { lo: 0, hi: 100 });
    let rep_vac = run_probe(&vac, &ProbeConfig::default(), None);
    assert!(!rep_vac.ok);
    assert!(rep_vac.errors.iter().any(|e| e.code == "E_PROBE_VACUOUS"));

    // 3. NEGATIVE 2: Dead / unreachable `on` transition
    let mut dead = healthy_counter_machine();
    dead.events.push(EventEntry {
        name: "impossible_op".into(),
        auth: EventAuth::Public,
        fuel_bound: 1000,
        alloc_bound: 4096,
        params: Vec::new(),
        choices: Vec::new(),
        guards: vec![GuardEntry {
            cond: MirExpr::bool_lit(false),
            fail_reply: MirExpr::reply("Rejected"),
        }],
        part_calls: Vec::new(),
        transitions: Vec::new(),
        emits: Vec::new(),
        reply: MirExpr::reply("Ok"),
    });
    let rep_dead = run_probe(&dead, &ProbeConfig::default(), None);
    assert!(!rep_dead.ok);
    assert!(rep_dead.errors.iter().any(|e| e.code == "E_PROBE_DEAD_TRANSITION"));

    // 4. NEGATIVE 3: Failed inline `witness`
    let mut bad_wit = healthy_counter_machine();
    bad_wit.scenarios[0].predicate = MirExpr::binary(
        MirBinaryOp::Eq,
        MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
        MirExpr::int_lit(7, MirType::Range { lo: 0, hi: 10 }),
        MirType::Bool,
    );
    let rep_wit = run_probe(&bad_wit, &ProbeConfig::default(), None);
    assert!(!rep_wit.ok);
    assert!(rep_wit.errors.iter().any(|e| e.code == "E_PROBE_WITNESS_FAILED"));

    // 5. NEGATIVE 4: Triggered inline `forbid`
    let mut bad_forbid = healthy_counter_machine();
    bad_forbid.scenarios[1].predicate = MirExpr::binary(
        MirBinaryOp::Eq,
        MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
        MirExpr::int_lit(2, MirType::Range { lo: 0, hi: 10 }),
        MirType::Bool,
    );
    let rep_forbid = run_probe(&bad_forbid, &ProbeConfig::default(), None);
    assert!(!rep_forbid.ok);
    assert!(rep_forbid.errors.iter().any(|e| e.code == "E_PROBE_FORBID_VIOLATED"));

    // 6. NEGATIVE 5: Degenerate / monkey's-paw constant-`[]` contract
    let mut deg = MirMachine::empty("MonkeysPaw");
    deg.events.push(EventEntry {
        name: "query".into(),
        auth: EventAuth::Public,
        fuel_bound: 1000,
        alloc_bound: 4096,
        params: vec![Param {
            name: "x".into(),
            ty: MirType::U32,
            is_secret: false,
        }],
        choices: Vec::new(),
        guards: Vec::new(),
        part_calls: Vec::new(),
        transitions: Vec::new(),
        emits: Vec::new(),
        reply: MirExpr::new(MirExprKind::EmptySeq, MirType::List(Box::new(MirType::U32))),
    });
    let rep_deg = run_probe(&deg, &ProbeConfig::default(), None);
    assert!(!rep_deg.ok);
    assert!(rep_deg.errors.iter().any(|e| e.code == "E_PROBE_DEGENERATE_CONTRACT"));

    // 7. NEGATIVE 6: Unmarked Differential Ambiguity (`y1 != y2` outside `choose`/`approx`)
    let mut ambig = healthy_counter_machine();
    ambig.events[0].choices.push(ChoiceEntry {
        var: "pick".into(),
        ty: MirType::Range { lo: 1, hi: 2 },
        domain: ChoiceDomain::FiniteType(MirType::Range { lo: 1, hi: 2 }),
        filter: None,
    });
    ambig.events[0].transitions[0].kind = TransitionKind::Assign(MirExpr::binary(
        MirBinaryOp::Add,
        MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
        MirExpr::local_var("pick", MirType::Range { lo: 1, hi: 2 }),
        MirType::Range { lo: 0, hi: 10 },
    ));
    let rep_ambig = run_probe(&ambig, &ProbeConfig::default(), None);
    assert!(!rep_ambig.ok);
    assert!(rep_ambig.errors.iter().any(|e| e.code == "E_PROBE_DIFFERENTIAL_AMBIGUITY"));

    // Adding explicit `choose` relaxation resolves Differential Ambiguity!
    ambig.relaxations.push(MirRelaxation::Choose {
        event: "inc".into(),
        reason: "explicitly allow picking 1 or 2".into(),
    });
    let rep_ambig_ok = run_probe(&ambig, &ProbeConfig::default(), None);
    assert!(
        !rep_ambig_ok
            .errors
            .iter()
            .any(|e| e.code == "E_PROBE_DIFFERENTIAL_AMBIGUITY"),
        "explicit `choose` should allow intentional nondeterminism"
    );

    // 8. NEGATIVE 7: Non-`terminal` deadlock / stuck state
    let mut dl = healthy_counter_machine();
    dl.events.retain(|e| e.name == "inc"); // remove `reset` -> stuck forever at count == 10!
    dl.scenarios.clear();
    let rep_dl = run_probe(&dl, &ProbeConfig::default(), None);
    assert!(!rep_dl.ok);
    assert!(rep_dl.errors.iter().any(|e| e.code == "E_PROBE_DEADLOCK"));

    // Adding explicit `terminal` relaxation resolves deadlock!
    dl.relaxations.push(MirRelaxation::Terminal {
        name: "counter_full".into(),
        predicate: MirExpr::binary(
            MirBinaryOp::Ge,
            MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
            MirExpr::int_lit(9, MirType::Range { lo: 0, hi: 10 }),
            MirType::Bool,
        ),
        reason: "counter halts once full".into(),
    });
    let rep_dl_ok = run_probe(&dl, &ProbeConfig::default(), None);
    assert!(
        !rep_dl_ok.errors.iter().any(|e| e.code == "E_PROBE_DEADLOCK"),
        "explicit `terminal` predicate resolves deadlock: {}",
        rep_dl_ok.render_prose()
    );

    // 9. NEGATIVE 8: PosixDisk crash durability violation (`Acked` reply with no `durable` field)
    let mut nodur = healthy_counter_machine();
    nodur.states[0].durable = false;
    let rep_nodur = run_probe(&nodur, &ProbeConfig::default(), None);
    assert!(!rep_nodur.ok);
    assert!(rep_nodur
        .errors
        .iter()
        .any(|e| e.code == "E_PROBE_DURABILITY_VIOLATION"));

    // 10. NEGATIVE 9: Surprising Allowed Behaviors (0, -1, MAX_INT, from==to, retries) + `--strict`!
    let mut transfer = MirMachine::empty("LedgerTransfer");
    transfer.states.push(StateEntry {
        name: "total_ops".into(),
        ty: MirType::U64,
        secret: false,
        durable: true,
        cap: None,
        evict: EvictPolicy::Reject,
        init: MirExpr::int_lit(0, MirType::U64),
    });
    transfer.events.push(EventEntry {
        name: "transfer".into(),
        auth: EventAuth::Public,
        fuel_bound: 5000,
        alloc_bound: 4096,
        params: vec![
            Param {
                name: "from".into(),
                ty: MirType::U64,
                is_secret: false,
            },
            Param {
                name: "to".into(),
                ty: MirType::U64,
                is_secret: false,
            },
            Param {
                name: "amount".into(),
                ty: MirType::U64,
                is_secret: false,
            },
        ],
        choices: Vec::new(),
        guards: Vec::new(),
        part_calls: Vec::new(),
        transitions: vec![TransitionEntry {
            field: "total_ops".into(),
            kind: TransitionKind::Assign(MirExpr::binary(
                MirBinaryOp::Add,
                MirExpr::state_var("total_ops", MirType::U64),
                MirExpr::int_lit(1, MirType::U64),
                MirType::U64,
            )),
        }],
        emits: Vec::new(),
        reply: MirExpr::reply("Ok"),
    });

    let rep_stories = run_probe(&transfer, &ProbeConfig::default(), None);
    assert!(rep_stories.ok, "non-strict surfaces stories without failing");
    assert!(
        (3..=5).contains(&rep_stories.surprising_behaviors.len()),
        "expected 3..=5 surprising stories, got {}",
        rep_stories.surprising_behaviors.len()
    );
    let prose_stories = rep_stories.render_prose();
    assert!(prose_stories.contains("Surprising Allowed Behaviors:"));

    // Under `--strict`, unannotated surprising behaviors FAIL CLOSED!
    let strict_cfg = ProbeConfig {
        strict: true,
        ..ProbeConfig::default()
    };
    let rep_strict_fail = run_probe(&transfer, &strict_cfg, None);
    assert!(!rep_strict_fail.ok);
    assert!(rep_strict_fail
        .errors
        .iter()
        .any(|e| e.code == "E_PROBE_STRICT_SURPRISING_BEHAVIOR"));

    // Annotating every surfaced behavior with `allow_behavior` makes `--strict` PASS!
    for sb in &rep_stories.surprising_behaviors {
        transfer.relaxations.push(MirRelaxation::AllowBehavior {
            behavior_id: sb.behavior_id.clone(),
            reason: "explicitly audited boundary behavior".into(),
        });
    }
    let rep_strict_pass = run_probe(&transfer, &strict_cfg, None);
    assert!(
        rep_strict_pass.ok,
        "--strict must pass when all behaviors have allow_behavior: {}",
        rep_strict_pass.render_prose()
    );

    // 11. SMT timeout clean fallback to native DST
    let timeout_cfg = ProbeConfig {
        smt_step_budget: 1,
        ..ProbeConfig::default()
    };
    let rep_timeout = run_probe(&healthy, &timeout_cfg, None);
    assert!(rep_timeout.smt_fallback_to_dst);
    assert!(rep_timeout.dst_crash_schedules_tested > 0);
}

// ============================================================================
// TEST 7: Typed `FailureKind` Compact Dossiers (`<= 50` lines, `--json` & `--prose`)
// ============================================================================

#[test]
fn test_typed_failure_kind_dossiers_under_50_lines_json_and_prose() {
    let fallback_hash = "ab".repeat(128);
    let cases = vec![
        FailureDossier {
            source: "check".into(),
            error_code: "ERR_INVARIANT_VIOLATION".into(),
            failure_kind: FailureKind::UnsatisfiableSpec {
                conflicting_clauses: vec!["inv: count <= 10".into(), "event: inc (+2)".into()],
            },
            failing_goal: "count <= 10".into(),
            expected: "true".into(),
            actual: "false (count=11)".into(),
            location: DossierLocation {
                file: "specs/contracts/counter.wrela".into(),
                line: 24,
                col: 5,
                op_or_pc: 0,
            },
            minimal_counterexample: MinimalCounterexample {
                bindings: vec![("count".into(), "11".into())],
                trace: vec![TraceStepSummary {
                    step: 0,
                    event: "inc".into(),
                    args: vec!["2".into()],
                    reply: "#Ok".into(),
                }],
            },
            top_catalog_matches: vec![CatalogMatchBrief {
                thm_hash_16: "0123456789abcdef".into(),
                name: "nat.le_add".into(),
                kind: "instance".into(),
            }],
            cost_delta_by_family: vec![("Seats".into(), -12)],
            vm: None,
            repro_cmd: "wrela check specs/contracts/counter.wrela --json".into(),
        },
        FailureDossier {
            source: "submit".into(),
            error_code: "ERR_BUDGET_MISSED".into(),
            failure_kind: FailureKind::BudgetMissedWithVerifiedFallback {
                verified_fallback_hash: fallback_hash.clone(),
                fallback_cost_fuel: 90_000_000,
                budget_fuel: 50_000_000,
                bottleneck_clause: "event run_check: loop fuel".into(),
            },
            failing_goal: "fuel_used <= 50_000_000".into(),
            expected: "<= 50000000".into(),
            actual: "90000000".into(),
            location: DossierLocation::default(),
            minimal_counterexample: MinimalCounterexample::default(),
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: vec![("Check".into(), 40_000_000)],
            vm: Some(VmFailureInfo {
                status: 3,
                trap: 4,
                pc: 17,
                fuel_used: 90_000_000,
            }),
            repro_cmd: "wrela compile --accept-verified-fallback".into(),
        },
        FailureDossier {
            source: "check".into(),
            error_code: "ERR_SEARCH_EXHAUSTED".into(),
            failure_kind: FailureKind::SearchBudgetExhausted {
                proof_sketch_skeleton: "sketch s { goal (= a b); hole 0 \"close_eq\"; }".into(),
                goals_cmd: "wrela goals draft.hld2 --json".into(),
            },
            failing_goal: "(= a b)".into(),
            expected: "closed .holb".into(),
            actual: "1 hole remaining".into(),
            location: DossierLocation::default(),
            minimal_counterexample: MinimalCounterexample::default(),
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: "wrela goals draft.hld2 --json".into(),
        },
        FailureDossier {
            source: "check".into(),
            error_code: "E_PROBE_DEGENERATE_CONTRACT".into(),
            failure_kind: FailureKind::DegenerateSpecWarning {
                degenerate_events: vec!["query".into()],
                reason: "always returns constant empty []".into(),
            },
            failing_goal: "non-degenerate contract".into(),
            expected: "nontrivial behavior".into(),
            actual: "constant []".into(),
            location: DossierLocation::default(),
            minimal_counterexample: MinimalCounterexample::default(),
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: "wrela probe MonkeysPaw --json".into(),
        },
    ];

    for d in &cases {
        let j = d.render_json();
        let p = d.render_prose();
        assert!(
            j.lines().count() <= MAX_DOSSIER_LINES,
            "JSON dossier exceeded 50 lines ({})",
            j.lines().count()
        );
        assert!(
            p.lines().count() <= MAX_DOSSIER_LINES,
            "Prose dossier exceeded 50 lines ({})",
            p.lines().count()
        );
        assert_eq!(j, d.render_json(), "JSON deterministic");
        assert_eq!(p, d.render_prose(), "Prose deterministic");
        assert!(j.contains(d.failure_kind.variant_name()));
        assert!(p.contains(d.failure_kind.variant_name()));
    }
    assert!(cases[1].render_json().contains(&fallback_hash));
    assert!(cases[1].render_prose().contains("--accept-verified-fallback"));
    assert!(cases[2].render_json().contains("proof_sketch_skeleton"));
    assert!(cases[2].render_json().contains("wrela goals draft.hld2 --json"));
}

// ============================================================================
// TEST 8: Live `0x07` Proofs in `core/seed/build/holw-seed` (`0x3025_xxxx`) + Cold Replay
// ============================================================================

#[test]
fn test_live_seed_core_0x07_proofs_0x3025_and_cold_replay() {
    let root = repo_root();

    // 1. Verify pinned `0x3025_xxxx` `.hol` file roundtrips & validates its v2 pin,
    //    and verify `wrela/check.wrela` + `tests/fixtures/stage5/check/part_check_0x3025_expected.json`.
    let hol_txt = generate_part_check_0x3025_hol().expect("generate part_check_0x3025.hol");
    let parsed = parse_hol_v2(&hol_txt, true).expect("verify 0x3025 .hol v2 pin");
    assert_eq!(parsed.forms.len(), 10);
    let check_wrela =
        fs::read_to_string(root.join("archive/compilers/wrela_self/check/wrela/check.wrela"))
            .expect("read wrela/check.wrela");
    assert!(check_wrela.contains("machine Check strength one_sided_sound defaults SafeDefaultsV1"));
    assert!(check_wrela.contains("no_hole_reaches_core"));
    assert!(check_wrela.contains("witness happy_check_and_submit"));
    assert!(check_wrela.contains("forbid hole_draft_submission"));
    let fixture_json =
        fs::read_to_string(root.join("tests/fixtures/stage5/check/part_check_0x3025_expected.json"))
            .expect("read fixture metadata");
    assert!(fixture_json.contains("\"effect_mask_hex\": \"0x00B8\""));
    assert!(fixture_json.contains("\"id_block\": \"0x3025_xxxx\""));

    // 2. Admit real `specs/contracts/wrela_compiler.hol` `0x3023_0102` (`C_PART_CHECK_SPEC`)
    //    AND all `0x3025_xxxx` soundness theorems live in `core/seed/build/holw-seed`,
    //    plus cold `SeedCore::replay_record` AND standalone `holw-seed replay --cas` CLI PASS!
    let bundle = admit_and_verify_part_check_proofs(&root)
        .expect("admit and verify PR-56 0x3025 proofs live in holw-seed");

    assert_eq!(bundle.max_axioms & !ALLOWED_AXIOMS_V2, 0, "used_axioms <= 0x07");
    assert_eq!(bundle.cold_replay_tip, bundle.ledger_tip, "cold replay tip bit-identical");
    assert_eq!(bundle.cold_replay_entries, bundle.total_entries);
    assert!(bundle.cli_cold_replay_ok, "standalone holw-seed replay --cas PASS");

    println!("=== PR-56 LIVE SEEDCORE 0x07 PROOF BUNDLE (0x3025_xxxx) ===");
    println!("total_entries            = {}", bundle.total_entries);
    println!("max_axioms               = 0x{:02x} (<= 0x07)", bundle.max_axioms);
    println!("ledger_tip               = {}", bundle.ledger_tip.to_hex());
    println!("cold_replay_tip          = {}", bundle.cold_replay_tip.to_hex());
    println!("cli_cold_replay_ok       = {}", bundle.cli_cold_replay_ok);
    println!("C_PART_CHECK_SPEC(0x30230102) = {}", bundle.c_part_check_spec_def_thm.to_hex());
    assert_eq!(bundle.skipped_legacy_prelude, 0);
    assert_ne!(bundle.thm_part_mask_2_eq_00b8, bundle.thm_part_mask_2_neq_4);
    assert_ne!(bundle.thm_no_hole_accepts_holb, bundle.thm_no_hole_rejects_hld2);
    assert_ne!(bundle.thm_no_hole_accepts_chka, bundle.thm_no_hole_rejects_hld2);
    assert_ne!(bundle.thm_prov_holw_concrete_valid, bundle.thm_prov_holw_rejects_malformed);
    println!("thm_salience_entailment  = {}", bundle.thm_salience_entailment.to_hex());
    println!("thm_example_trace_legal  = {}", bundle.thm_example_trace_legal.to_hex());
    println!("thm_stitch_mp_nontrivial = {}", bundle.thm_stitch_mp_nontrivial.to_hex());
}
