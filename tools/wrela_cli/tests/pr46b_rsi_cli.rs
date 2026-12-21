use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::{run_rsi_submit_on_core, seed_fresh_store_with_theories, RsiSuiteSpec};
use archive_policy::{
    certify_and_admit_checker, default_calibrated_band_for, emit_swar3_wasm, parse_json_value,
    prepare_verification_domain, training_pairs, CertContext, CheckerStack, SubmitMode, SEP_BASES,
};
use archive_prelude::admit_prelude;
use archive_provers::{
    admit_prov_holw, build_checker_vm_input, build_poly34_wchk, encode_poly34_cert,
    generate_poly34_benchmark_corpus, poly34_claim_bytes_and_hash, register_k1_poly34_checker,
    search_k2_schedule, K1_POLY34_DEFAULT_FUEL,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermKind};
use holw_core::holb::encode_holb;
use holw_core::relation::Relationship;
use holw_sdk::detwasm::{Val, VmOutcome};
use holw_sdk::{mk_eval_eq_term, mk_le32_input, ProofBuilder, WasmBuilder};
use mini_rust_to_wasm::{admit_eq_checker_spec, compile_file_to_wasm, load_eq_checker_spec};
use wrela_cli::rsi_cli::{RsiCommand, DEFAULT_WORKTREE_CAS_DIR};
use wrela_cli::{parse_cli_args, CliCommand};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr46b_cli_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn wrela_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wrela")
}

fn run_wrela(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(wrela_bin())
        .args(args)
        .output()
        .expect("spawn wrela binary");
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    (code, stdout, stderr)
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

#[test]
fn cli_parse_defaults_cas_to_worktree_local_and_supports_help() {
    let args: Vec<String> = ["wrela", "submit", "--suite", "default", "--json"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let CliCommand::Rsi(RsiCommand::Submit {
        cas_dir,
        suite,
        mode,
        json,
        ..
    }) = parse_cli_args(&args).expect("parse submit")
    else {
        panic!("expected RsiCommand::Submit");
    };
    assert_eq!(cas_dir, PathBuf::from(DEFAULT_WORKTREE_CAS_DIR));
    assert_eq!(suite, "default");
    assert_eq!(mode, SubmitMode::Auto);
    assert!(json);

    let prof_args: Vec<String> = ["wrela", "profile-archive", "--json"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let CliCommand::Rsi(RsiCommand::ProfileArchive {
        cas_dir: p_cas,
        limit,
        json: p_json,
    }) = parse_cli_args(&prof_args).expect("parse profile-archive")
    else {
        panic!("expected RsiCommand::ProfileArchive");
    };
    assert_eq!(p_cas, PathBuf::from(DEFAULT_WORKTREE_CAS_DIR));
    assert_eq!(limit, 10);
    assert!(p_json);

    for sub in ["submit", "profile-archive", "diagnose-proof", "checker-bench"] {
        let (code, stdout, stderr) = run_wrela(&[sub, "--help"]);
        assert_eq!(code, 0, "{sub} --help failed: {stderr}");
        assert!(stdout.contains("usage: wrela"));
    }
}

#[test]
fn cli_submit_accepts_pareto_upgrade_and_map_elites_lemma_and_rejects_regressions() {
    let root = temp_dir("submit_e2e");
    let cas_dir = root.join("cas");
    let base_json_path = root.join("baseline.json");

    // Seed baseline CAS with theories + eq_checker_v0
    let spec_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/contracts/eq_checker.rs");
    let v0_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/checkers/eq_checker_v0.rs");
    let spec = load_eq_checker_spec(&spec_path).expect("load spec");
    let v0_wasm = compile_file_to_wasm(&v0_path).expect("compile v0");
    let train = training_pairs();

    {
        let mut core = Core::open(&cas_dir).expect("open cas");
        seed_fresh_store_with_theories(&mut core).expect("seed theories");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let _v0 = certify_and_admit_checker(&mut core, &ctx, "v0".into(), v0_wasm.clone(), None)
            .expect("certify v0");
    }

    // Capture baseline snapshot via live `wrela submit --json`
    let cas_s = cas_dir.to_string_lossy().into_owned();
    let (code0, out0, err0) = run_wrela(&["submit", "--cas", &cas_s, "--suite", "default", "--json"]);
    assert!(
        code0 == 0 || code0 == 1,
        "unexpected submit exit code {code0}: {err0}"
    );
    let parsed0 = parse_json_value(&out0).expect("valid baseline submit JSON");
    assert_eq!(
        parsed0
            .as_obj()
            .and_then(|o| o.get("genesis_replay"))
            .and_then(|g| g.as_obj())
            .and_then(|g| g.get("ok"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    fs::write(&base_json_path, &out0).expect("write baseline.json");
    let base_s = base_json_path.to_string_lossy().into_owned();

    // 1. Re-submitting unchanged CAS against itself -> REJECT (exit 1, valid JSON)
    let (code_same, out_same, _) = run_wrela(&[
        "submit",
        "--cas",
        &cas_s,
        "--suite",
        "default",
        "--baseline",
        &base_s,
        "--json",
    ]);
    assert_eq!(code_same, 1, "unchanged CAS must be rejected");
    let p_same = parse_json_value(&out_same).expect("valid JSON on rejection");
    assert_eq!(
        p_same
            .as_obj()
            .and_then(|o| o.get("accepted"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    // 2. Admit a pure deductive DefConst stepping-stone lemma -> ACCEPT in --mode lemma
    {
        let mut core = Core::open(&cas_dir).expect("reopen cas");
        let mut a = HolArena::new();
        let tu32 = a.ty_u32();
        let bv0 = a.mk_bvar(0, tu32);
        let id_fn = a.mk_abs(tu32, bv0);
        let holb = encode_holb(
            &a,
            &[ProofOp::DefConst {
                id: 0x46B0_0001,
                ty_arity: 0,
                rhs: id_fn,
            }],
        )
        .expect("encode DefConst");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit DefConst");
    }

    let (code_lem, out_lem, err_lem) = run_wrela(&[
        "submit",
        "--cas",
        &cas_s,
        "--suite",
        "default",
        "--baseline",
        &base_s,
        "--mode",
        "lemma",
        "--json",
    ]);
    assert_eq!(
        code_lem, 0,
        "MAP-Elites DefConst lemma should be accepted: stdout={out_lem} stderr={err_lem}"
    );
    let p_lem = parse_json_value(&out_lem).expect("valid lemma JSON");
    assert_eq!(
        p_lem
            .as_obj()
            .and_then(|o| o.get("accepted"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        p_lem
            .as_obj()
            .and_then(|o| o.get("map_elites_niche"))
            .and_then(|n| n.as_obj())
            .and_then(|n| n.get("novel"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );

    // 3. Promote genuine Pareto-winning fast checker (`emit_swar3_wasm`) via real Refines -> ACCEPT in --mode upgrade!
    let fast_wasm = emit_swar3_wasm(SEP_BASES[0], true, true).expect("emit swar3");
    {
        let mut core = Core::open(&cas_dir).expect("reopen cas for upgrade");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let v0 = certify_and_admit_checker(&mut core, &ctx, "v0".into(), v0_wasm, None)
            .expect("v0 certified");
        let mut stack = CheckerStack::new(v0);
        stack
            .try_promote(&mut core, &ctx, "swar3".into(), fast_wasm, None)
            .expect("promote swar3");
    }

    let (code_up, out_up, err_up) = run_wrela(&[
        "submit",
        "--cas",
        &cas_s,
        "--suite",
        "default",
        "--baseline",
        &base_s,
        "--mode",
        "upgrade",
        "--json",
    ]);
    assert_eq!(
        code_up, 0,
        "Pareto upgrade with real GodelSwitch should be accepted: stdout={out_up} stderr={err_up}"
    );
    let p_up = parse_json_value(&out_up).expect("valid upgrade JSON");
    let up_obj = p_up.as_obj().expect("object");
    assert_eq!(up_obj.get("accepted").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(
        up_obj.get("pareto_dominates").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        up_obj
            .get("godel_switch")
            .and_then(|g| g.as_obj())
            .and_then(|g| g.get("verified"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        up_obj
            .get("godel_switch")
            .and_then(|g| g.as_obj())
            .and_then(|g| g.get("activated"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        up_obj.get("conditional_bridges").and_then(|v| v.as_u64()),
        Some(0)
    );

    // 4. Corrupt CAS replay -> REJECT with exit 1 AND valid JSON on stdout!
    let bad_cas = root.join("missing_cas");
    let bad_s = bad_cas.to_string_lossy().into_owned();
    let (code_bad, out_bad, _) =
        run_wrela(&["submit", "--cas", &bad_s, "--suite", "default", "--json"]);
    assert_eq!(code_bad, 1);
    let p_bad = parse_json_value(&out_bad).expect("corrupt/missing CAS must still emit JSON");
    assert_eq!(
        p_bad
            .as_obj()
            .and_then(|o| o.get("genesis_replay"))
            .and_then(|g| g.as_obj())
            .and_then(|g| g.get("ok"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    let replayed = Core::replay(&cas_dir).expect("clean genesis replay after submit");
    assert!(replayed.entries().len() >= 10);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn cli_profile_diagnose_and_checker_bench_live_json_determinism_and_replay() {
    let root = temp_dir("all_four_live");
    let cas_dir = root.join("cas");
    let cas_s = cas_dir.to_string_lossy().into_owned();

    let (wchk_path, bad_holb_path, good_holb_path, evil_wasm_path, k2_wasm_path, corpus_dir) = {
        let mut core = Core::open(&cas_dir).expect("open cas");
        let h = admit_prov_holw(&mut core).expect("admit prov_holw");
        let k1 = register_k1_poly34_checker(&mut core, &h).expect("register K_1");

        let pairs = generate_poly34_benchmark_corpus(4, 6);
        let (wchk, _) =
            build_poly34_wchk(k1.checker_id, K1_POLY34_DEFAULT_FUEL, &pairs[0].0, &pairs[0].1)
                .expect("build wchk");
        core.admit(&wchk, Relationship::Theorem)
            .expect("admit wchk");
        let wchk_path = root.join("valid.wchk");
        fs::write(&wchk_path, &wchk).expect("write valid.wchk");

        let mut a = HolArena::new();
        let u1 = a.intern_term(TermKind::U32Lit(1));
        let u2 = a.intern_term(TermKind::U32Lit(2));
        let good_holb = encode_holb(&a, &[ProofOp::Refl(u1)]).expect("good holb");
        let bad_holb = encode_holb(
            &a,
            &[ProofOp::Refl(u1), ProofOp::Refl(u2), ProofOp::Trans(0, 1)],
        )
        .expect("bad holb");
        let good_holb_path = root.join("good.holb");
        let bad_holb_path = root.join("bad.holb");
        fs::write(&good_holb_path, &good_holb).expect("write good.holb");
        fs::write(&bad_holb_path, &bad_holb).expect("write bad.holb");

        let mut evil_wasm = Vec::new();
        evil_wasm.extend_from_slice(b"\0asm\x01\0\0\0");
        evil_wasm.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
        evil_wasm.extend_from_slice(&[3, 2, 1, 0]);
        evil_wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
        evil_wasm.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
        evil_wasm.extend_from_slice(&[10, 6, 1, 4, 0, 0x41, 1, 0x0b]);
        let evil_wasm_path = root.join("evil.wasm");
        fs::write(&evil_wasm_path, &evil_wasm).expect("write evil.wasm");

        let (_, k2_wasm, _) = search_k2_schedule().expect("search K_2");
        let k2_wasm_path = root.join("k2.wasm");
        fs::write(&k2_wasm_path, &k2_wasm).expect("write k2.wasm");

        let corpus_dir = root.join("corpus");
        fs::create_dir_all(&corpus_dir).expect("create corpus");
        let mut jsonl = String::new();
        for (idx, (p, q)) in pairs.iter().enumerate() {
            let (cb, ch) = poly34_claim_bytes_and_hash(p, q).expect("claim");
            let cert = encode_poly34_cert(&p.eval_34_probes());
            let inp = build_checker_vm_input(&ch, &cb, &cert);
            jsonl.push_str(&format!(
                "{{\"id\":\"pos_{idx}\",\"expected_accept\":true,\"input_hex\":\"{}\"}}\n",
                hex_encode(&inp)
            ));
            let mut bad_p = p.eval_34_probes();
            bad_p[0] = bad_p[0].wrapping_add(1);
            let bad_inp = build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&bad_p));
            jsonl.push_str(&format!(
                "{{\"id\":\"neg_{idx}\",\"expected_accept\":false,\"input_hex\":\"{}\"}}\n",
                hex_encode(&bad_inp)
            ));
        }
        fs::write(corpus_dir.join("corpus.jsonl"), jsonl).expect("write corpus.jsonl");

        (
            wchk_path,
            bad_holb_path,
            good_holb_path,
            evil_wasm_path,
            k2_wasm_path,
            corpus_dir,
        )
    };

    // 1. profile-archive (deterministic across two runs)
    let (pc1, po1, pe1) = run_wrela(&["profile-archive", "--cas", &cas_s, "--limit", "5", "--json"]);
    let (pc2, po2, _) = run_wrela(&["profile-archive", "--cas", &cas_s, "--limit", "5", "--json"]);
    assert_eq!(pc1, 0, "profile-archive stderr: {pe1}");
    assert_eq!(pc2, 0);
    assert_eq!(po1, po2, "profile-archive JSON must be deterministic");
    assert!(parse_json_value(&po1).is_ok());

    // 2. diagnose-proof (.holb good/bad + .wchk good)
    let (dc_good, do_good, _) = run_wrela(&[
        "diagnose-proof",
        &good_holb_path.to_string_lossy(),
        "--cas",
        &cas_s,
        "--json",
    ]);
    assert_eq!(dc_good, 0);
    assert_eq!(
        parse_json_value(&do_good)
            .expect("json")
            .as_obj()
            .and_then(|o| o.get("ok"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );

    let (dc_bad, do_bad, _) = run_wrela(&[
        "diagnose-proof",
        &bad_holb_path.to_string_lossy(),
        "--cas",
        &cas_s,
        "--json",
    ]);
    assert_eq!(dc_bad, 1);
    let p_bad = parse_json_value(&do_bad).expect("bad holb JSON");
    assert_eq!(
        p_bad
            .as_obj()
            .and_then(|o| o.get("failing_op_index"))
            .and_then(|v| v.as_u64()),
        Some(2)
    );

    let (dc_wchk, do_wchk, de_wchk) = run_wrela(&[
        "diagnose-proof",
        &wchk_path.to_string_lossy(),
        "--cas",
        &cas_s,
        "--json",
    ]);
    assert_eq!(dc_wchk, 0, "valid wchk stderr: {de_wchk} stdout: {do_wchk}");
    assert_eq!(
        parse_json_value(&do_wchk)
            .expect("wchk json")
            .as_obj()
            .and_then(|o| o.get("format"))
            .and_then(|v| v.as_str()),
        Some("wchk")
    );

    // 3. checker-bench (evil -> exit 1 with false_positives > 0; K_2 -> exit 0 with speedup > 1)
    let corpus_s = corpus_dir.to_string_lossy().into_owned();
    let (bc_evil, bo_evil, _) = run_wrela(&[
        "checker-bench",
        &evil_wasm_path.to_string_lossy(),
        "--corpus",
        &corpus_s,
        "--cas",
        &cas_s,
        "--json",
    ]);
    assert_eq!(bc_evil, 1);
    assert_eq!(
        parse_json_value(&bo_evil)
            .expect("evil bench json")
            .as_obj()
            .and_then(|o| o.get("sound_on_corpus"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    let (bc_k2, bo_k2, be_k2) = run_wrela(&[
        "checker-bench",
        &k2_wasm_path.to_string_lossy(),
        "--corpus",
        &corpus_s,
        "--cas",
        &cas_s,
        "--json",
    ]);
    assert_eq!(bc_k2, 0, "K_2 bench failed: {be_k2}");
    let p_k2 = parse_json_value(&bo_k2).expect("K_2 bench json");
    assert_eq!(
        p_k2.as_obj()
            .and_then(|o| o.get("sound_on_corpus"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    assert!(
        p_k2.as_obj()
            .and_then(|o| o.get("check_fuel_speedup"))
            .and_then(|v| v.as_f64())
            .unwrap_or(0.0)
            > 1.0
    );

    // Verify CAS was never mutated by read-only CLI tools and replays cleanly from genesis
    let replayed = Core::replay(Path::new(&cas_dir)).expect("genesis replay");
    assert_eq!(replayed.conditional_checker_bridges().len(), 0);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn cli_submit_hardening_rejects_lemma_bypass_bad_baselines_inflated_fuel_trapping_and_slower_workers() {
    let root = temp_dir("submit_hardening");
    let spec_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/contracts/eq_checker.rs");
    let v0_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/checkers/eq_checker_v0.rs");
    let spec = load_eq_checker_spec(&spec_path).expect("load spec");
    let v0_wasm = compile_file_to_wasm(&v0_path).expect("compile v0");
    let fast_wasm = emit_swar3_wasm(SEP_BASES[0], true, true).expect("emit swar3");
    let train = training_pairs();

    // --- 1. `--mode lemma` with upgrade artifact MUST be rejected (`lemma_mode_with_upgrade_artifact`) ---
    let cas_lemma_bypass = root.join("cas_lemma_bypass");
    {
        let mut core = Core::open(&cas_lemma_bypass).expect("open cas");
        seed_fresh_store_with_theories(&mut core).expect("seed theories");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let _v0 = certify_and_admit_checker(&mut core, &ctx, "v0".into(), v0_wasm.clone(), None)
            .expect("certify v0");
    }
    let cas_lb_s = cas_lemma_bypass.to_string_lossy().into_owned();
    let (c0, base_v0_json, _) = run_wrela(&["submit", "--cas", &cas_lb_s, "--suite", "default", "--json"]);
    assert!(c0 == 0 || c0 == 1);
    let base_v0_path = root.join("base_v0.json");
    fs::write(&base_v0_path, &base_v0_json).expect("write base_v0");
    let base_v0_s = base_v0_path.to_string_lossy().into_owned();

    // Promote swar3 upgrade artifact into CAS
    {
        let mut core = Core::open(&cas_lemma_bypass).expect("reopen cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let v0 = certify_and_admit_checker(&mut core, &ctx, "v0".into(), v0_wasm.clone(), None)
            .expect("v0");
        let mut stack = CheckerStack::new(v0);
        stack
            .try_promote(&mut core, &ctx, "swar3".into(), fast_wasm.clone(), None)
            .expect("promote swar3");
    }

    let (code_lb, out_lb, _) = run_wrela(&[
        "submit",
        "--cas",
        &cas_lb_s,
        "--suite",
        "default",
        "--baseline",
        &base_v0_s,
        "--mode",
        "lemma",
        "--json",
    ]);
    assert_eq!(code_lb, 1, "lemma mode with upgrade artifact must exit 1");
    let p_lb = parse_json_value(&out_lb).expect("valid JSON on lemma bypass rejection");
    assert_eq!(
        p_lb.as_obj().and_then(|o| o.get("accepted")).and_then(|v| v.as_bool()),
        Some(false)
    );
    assert_eq!(
        p_lb.as_obj().and_then(|o| o.get("reason")).and_then(|v| v.as_str()),
        Some("lemma_mode_with_upgrade_artifact")
    );

    // --- 2. Cross-suite and empty-family `--baseline` MUST be rejected cleanly ---
    let cross_suite_path = root.join("bad_cross_suite.json");
    let cross_suite_json = base_v0_json.replace("\"heldout-v1\"", "\"other-suite-v9\"");
    fs::write(&cross_suite_path, &cross_suite_json).expect("write cross suite");
    let (code_cs, out_cs, _) = run_wrela(&[
        "submit",
        "--cas",
        &cas_lb_s,
        "--suite",
        "default",
        "--baseline",
        &cross_suite_path.to_string_lossy(),
        "--json",
    ]);
    assert_eq!(code_cs, 1, "cross-suite baseline must be rejected");
    let p_cs = parse_json_value(&out_cs).expect("valid JSON on cross-suite rejection");
    assert_eq!(
        p_cs.as_obj().and_then(|o| o.get("accepted")).and_then(|v| v.as_bool()),
        Some(false)
    );
    assert!(
        p_cs.as_obj()
            .and_then(|o| o.get("reason"))
            .and_then(|v| v.as_str())
            .is_some_and(|r| r.starts_with("invalid_baseline:")),
        "unexpected reason: {out_cs}"
    );

    let empty_fam_path = root.join("bad_empty_fam.json");
    fs::write(
        &empty_fam_path,
        r#"{"suite":"heldout-v1","per_family":[],"exec_fuel":{"after":999999}}"#,
    )
    .expect("write empty fam");
    let (code_ef, out_ef, _) = run_wrela(&[
        "submit",
        "--cas",
        &cas_lb_s,
        "--suite",
        "default",
        "--baseline",
        &empty_fam_path.to_string_lossy(),
        "--json",
    ]);
    assert_eq!(code_ef, 1, "empty-family baseline must be rejected");
    let p_ef = parse_json_value(&out_ef).expect("valid JSON on empty-family rejection");
    assert_eq!(
        p_ef.as_obj().and_then(|o| o.get("accepted")).and_then(|v| v.as_bool()),
        Some(false)
    );
    assert!(
        p_ef.as_obj()
            .and_then(|o| o.get("reason"))
            .and_then(|v| v.as_str())
            .is_some_and(|r| r.starts_with("invalid_baseline:")),
        "unexpected reason: {out_ef}"
    );

    // --- 3. Newly added SLOWER worker on top of fast baseline MUST NOT be masked by min(cost) ---
    let cas_slower = root.join("cas_slower_worker");
    {
        let mut core = Core::open(&cas_slower).expect("open slower cas");
        seed_fresh_store_with_theories(&mut core).expect("seed theories");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let _fast =
            certify_and_admit_checker(&mut core, &ctx, "swar3".into(), fast_wasm.clone(), None)
                .expect("certify swar3 baseline");
    }
    let cas_sl_s = cas_slower.to_string_lossy().into_owned();
    let (_, base_fast_json, _) =
        run_wrela(&["submit", "--cas", &cas_sl_s, "--suite", "default", "--json"]);
    let base_fast_path = root.join("base_fast.json");
    fs::write(&base_fast_path, &base_fast_json).expect("write base_fast");
    let base_fast_s = base_fast_path.to_string_lossy().into_owned();

    // Now add slower `v0_wasm` as a new SoundChecker on top of fast `swar3`
    {
        let mut core = Core::open(&cas_slower).expect("reopen slower cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let _slow = certify_and_admit_checker(&mut core, &ctx, "v0".into(), v0_wasm, None)
            .expect("certify slower v0");
    }
    let (code_sl, out_sl, _) = run_wrela(&[
        "submit",
        "--cas",
        &cas_sl_s,
        "--suite",
        "default",
        "--baseline",
        &base_fast_s,
        "--mode",
        "auto",
        "--json",
    ]);
    assert_eq!(code_sl, 1, "slower newly-added worker must be rejected in auto mode");
    let p_sl = parse_json_value(&out_sl).expect("valid JSON on slower worker");
    let sl_obj = p_sl.as_obj().expect("obj");
    assert_eq!(sl_obj.get("accepted").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        sl_obj.get("effective_mode").and_then(|v| v.as_str()),
        Some("upgrade"),
        "slower newly-added worker must trigger upgrade mode, not be masked as lemma"
    );
    assert_eq!(
        sl_obj
            .get("godel_switch")
            .and_then(|g| g.as_obj())
            .and_then(|g| g.get("checked"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        sl_obj
            .get("godel_switch")
            .and_then(|g| g.as_obj())
            .and_then(|g| g.get("verified"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    // --- 4. Newly added TRAPPING worker MUST trigger `family_collapse: wasm_rewrite` ---
    let cas_trap = root.join("cas_trap_worker");
    {
        let mut core = Core::open(&cas_trap).expect("open trap cas");
        seed_fresh_store_with_theories(&mut core).expect("seed theories");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let _fast =
            certify_and_admit_checker(&mut core, &ctx, "swar3".into(), fast_wasm, None)
                .expect("certify swar3");
    }
    let cas_tr_s = cas_trap.to_string_lossy().into_owned();
    let (_, base_tr_json, _) =
        run_wrela(&["submit", "--cas", &cas_tr_s, "--suite", "default", "--json"]);
    let base_tr_path = root.join("base_tr.json");
    fs::write(&base_tr_path, &base_tr_json).expect("write base_tr");
    let base_tr_s = base_tr_path.to_string_lossy().into_owned();

    // Admit a SoundChecker whose Wasm succeeds on input 0 (`spec`) but traps (`unreachable`) on held-out pairs!
    {
        let mut core = Core::open(&cas_trap).expect("reopen trap cas");
        let mut wb = WasmBuilder::with_export("check");
        // if local.get 0 == 0 { /* ok */ } else { unreachable }; return 1
        wb.local_get(0).i32_eqz().if_void();
        wb.else_();
        wb.unreachable();
        wb.end();
        wb.i32_const(1);
        let trap_wasm = wb.finish_narrow_verified().expect("valid trapping wasm");
        let trap_hash = core.put_wasm(&trap_wasm).expect("put trap wasm");

        // Define 1-case spec on input 0 and prove `SoundChecker` for `trap_hash`
        let spec_id = 0x46B0_9901u32;
        let spec_holb = {
            let mut a = HolArena::new();
            let ty_h = a.ty_hash();
            let ty_u64 = a.ty_u64();
            let m = a.mk_bvar(1, ty_h);
            let f = a.mk_bvar(0, ty_u64);
            let inp0 = mk_le32_input(&mut a, 0);
            let eq0 = mk_eval_eq_term(&mut a, m, inp0, f, VmOutcome::Ok(Some(Val::I32(1))));
            let abs_f = a.mk_abs(ty_u64, eq0);
            let rhs = a.mk_abs(ty_h, abs_f);
            let mut pb = ProofBuilder::new(&mut a);
            pb.def_const(spec_id, 0, rhs);
            pb.encode_holb().expect("encode trap spec")
        };
        let spec_thm = core
            .admit(&spec_holb, Relationship::Theorem)
            .expect("admit trap spec")
            .thm_hash;
        let sound_holb = {
            let mut a = HolArena::new();
            let ty_b = a.ty_bool();
            let ty_h = a.ty_hash();
            let ty_u64 = a.ty_u64();
            let m_lit = a.intern_term(TermKind::HashLit(trap_hash));
            let f_lit = a.intern_term(TermKind::U64Lit(64));
            let m_bv = a.mk_bvar(1, ty_h);
            let f_bv = a.mk_bvar(0, ty_u64);
            let inp0 = mk_le32_input(&mut a, 0);
            let spec_body =
                mk_eval_eq_term(&mut a, m_bv, inp0, f_bv, VmOutcome::Ok(Some(Val::I32(1))));
            let spec_abs_f = a.mk_abs(ty_u64, spec_body);
            let spec_rhs = a.mk_abs(ty_h, spec_abs_f);
            let mid_abs_body =
                mk_eval_eq_term(&mut a, m_lit, inp0, f_bv, VmOutcome::Ok(Some(Val::I32(1))));
            let mid_abs = a.mk_abs(ty_u64, mid_abs_body);
            let c = a.mk_const0(spec_id);
            let cm = a.mk_app(c, m_lit);
            let spec_app = a.mk_app(cm, f_lit);
            let mut pb = ProofBuilder::new(&mut a);
            let sdef = pb.ref_thm(spec_thm);
            let rm = pb.refl(m_lit);
            let c1 = pb.mk_comb(sdef, rm);
            let b1 = pb.beta_reduce(spec_rhs, m_lit);
            let t1 = pb.trans(c1, b1);
            let rf = pb.refl(f_lit);
            let c2 = pb.mk_comb(t1, rf);
            let b2 = pb.beta_reduce(mid_abs, f_lit);
            let unfold = pb.trans(c2, b2);
            let ev = pb.wasm_eval(trap_hash, 0u32.to_le_bytes().to_vec(), 64);
            let fold = pb.sym(unfold, spec_app, ty_b);
            let _ = pb.eq_mp(fold, ev);
            pb.encode_holb().expect("encode trap sound holb")
        };
        core.admit(
            &sound_holb,
            Relationship::SoundChecker {
                checker_hash: trap_hash,
                spec_hash: spec_thm,
            },
        )
        .expect("admit trap SoundChecker");
    }

    let (code_tr, out_tr, _) = run_wrela(&[
        "submit",
        "--cas",
        &cas_tr_s,
        "--suite",
        "default",
        "--baseline",
        &base_tr_s,
        "--mode",
        "auto",
        "--json",
    ]);
    assert_eq!(code_tr, 1, "newly added trapping worker must be rejected");
    let p_tr = parse_json_value(&out_tr).expect("valid JSON on trapping worker");
    assert_eq!(
        p_tr.as_obj().and_then(|o| o.get("accepted")).and_then(|v| v.as_bool()),
        Some(false)
    );
    assert!(
        p_tr.as_obj()
            .and_then(|o| o.get("reason"))
            .and_then(|v| v.as_str())
            .is_some_and(|r| r.contains("family_collapse") && r.contains("wasm_rewrite")),
        "trapping worker must trigger family_collapse on wasm_rewrite, got: {out_tr}"
    );

    // --- 5. Inflated baseline `check_fuel` MUST NOT inflate GodelSwitch `inc_fuel` ---
    let cas_chk = root.join("cas_checker_inc_fuel");
    {
        let mut core = Core::open(&cas_chk).expect("open checker cas");
        let h = admit_prov_holw(&mut core).expect("admit prov_holw");
        let _k1 = register_k1_poly34_checker(&mut core, &h).expect("register K_1");
    }
    let cas_chk_replayed = Core::replay(&cas_chk).expect("replay checker cas");
    let suite = RsiSuiteSpec::default_heldout();
    let band = default_calibrated_band_for(&suite.cost_model);

    // Honest cold baseline report (empty CAS)
    let empty_core = Core::in_memory();
    let honest_base_rep = run_rsi_submit_on_core(
        &empty_core,
        cas_chk.clone(),
        &suite,
        None,
        SubmitMode::Auto,
        &band,
    )
    .expect("honest cold baseline");
    let honest_base = honest_base_rep.after_snapshot.clone();
    let mut inflated_base = honest_base.clone();
    inflated_base.metrics.check_fuel = 999_999_999_999;

    let rep_honest = run_rsi_submit_on_core(
        &cas_chk_replayed,
        cas_chk.clone(),
        &suite,
        Some(honest_base),
        SubmitMode::Upgrade,
        &band,
    )
    .expect("submit K_1 with honest baseline");
    let rep_inflated = run_rsi_submit_on_core(
        &cas_chk_replayed,
        cas_chk.clone(),
        &suite,
        Some(inflated_base),
        SubmitMode::Upgrade,
        &band,
    )
    .expect("submit K_1 with inflated baseline");
    assert!(rep_honest.godel_switch.checked);
    assert_eq!(
        rep_inflated.godel_switch.continue_upper_bound,
        rep_honest.godel_switch.continue_upper_bound,
        "inflating baseline check_fuel must not alter GodelSwitch continue_upper_bound"
    );
    assert_eq!(
        rep_inflated.godel_switch.install_lower_bound,
        rep_honest.godel_switch.install_lower_bound,
        "inflating baseline check_fuel must not alter GodelSwitch install_lower_bound"
    );

    let _ = fs::remove_dir_all(&root);
}
