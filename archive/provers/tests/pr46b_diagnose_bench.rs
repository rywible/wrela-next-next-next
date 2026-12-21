use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_policy::parse_json_value;
use archive_prelude::admit_prelude;
use archive_provers::{
    bench_checker_bytes, bench_checker_file, build_checker_vm_input, build_poly34_wchk,
    diagnose_proof_bytes, emit_k1_poly34_checker_wasm, encode_poly34_cert,
    generate_poly34_benchmark_corpus, poly34_claim_bytes_and_hash, prove_poly34_agrees_k0_holb,
    register_k1_poly34_checker, resolve_checker_by_hash, resolve_checker_id_by_hash,
    search_k2_schedule, CheckerBenchCase, DiagnoseReport, Poly34Expr, ProofFormat,
    DEFAULT_CHECKER_BENCH_FUEL, K1_POLY34_DEFAULT_FUEL,
};
use archive_theories::detvm_k1::admit_k1_unconditional_soundness;
use archive_theories::detvm_sem::admit_detvm_sem;
use archive_theories::prov_holw::{
    admit_checker_eval_rollout_switch_dominance, admit_prov_holw,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermKind, MAX_AST_DEPTH};
use holw_core::holb::{encode_holb, encode_wchk};
use holw_core::relation::Relationship;
use holw_core::sha256::{sha256, to_hex};
use holw_sdk::{C_AND, C_TRUE};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr46b_provers_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_i32_leb(out: &mut Vec<u8>, val: i32) {
    let mut v = i64::from(val);
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            break;
        }
    }
}

fn wrap_mem_check_module(body: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"\0asm\x01\0\0\0");
    out.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
    out.extend_from_slice(&[3, 2, 1, 0]);
    out.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
    out.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
    let mut func_body = vec![0];
    func_body.extend_from_slice(body);
    func_body.push(0x0b);
    let mut sec = vec![1];
    push_u32_leb(&mut sec, func_body.len() as u32);
    sec.extend_from_slice(&func_body);
    out.push(10);
    push_u32_leb(&mut out, sec.len() as u32);
    out.extend_from_slice(&sec);
    out
}

fn build_always_accept_evil_wasm() -> Vec<u8> {
    wrap_mem_check_module(&[0x41, 1])
}

fn build_mem_write_then_trap_wasm() -> Vec<u8> {
    let mut body = Vec::new();
    body.push(0x41);
    push_i32_leb(&mut body, 0x200);
    body.push(0x41);
    push_i32_leb(&mut body, 0x1122_3344);
    body.extend_from_slice(&[0x36, 2, 0]); // i32.store align=2 offset=0
    body.push(0x41);
    push_i32_leb(&mut body, 42);
    body.push(0x00); // unreachable
    wrap_mem_check_module(&body)
}

#[test]
fn diagnose_holb_pinpoints_exact_failing_op_and_expected_vs_actual_terms_types() {
    // 1. Valid proof succeeds
    let mut a = HolArena::new();
    let t0 = a.intern_term(TermKind::U32Lit(7));
    let good_holb = encode_holb(&a, &[ProofOp::Refl(t0), ProofOp::Trans(0, 0)]).expect("good holb");
    let rep_ok = diagnose_proof_bytes(&good_holb, Some(ProofFormat::Holb), None, None);
    assert!(rep_ok.is_ok());
    let DiagnoseReport::Holb(h_ok) = rep_ok else {
        panic!("expected holb report");
    };
    assert_eq!(h_ok.total_ops, 2);
    assert!(h_ok.failing_op_index.is_none());
    assert!(h_ok.thm_hash.is_some());
    assert_eq!(h_ok.canonical_statement.as_deref(), Some("7u32 = 7u32"));

    // 2. Trans mismatch at exact op index 2 (7u32 = 7u32 vs 8u32 = 8u32)
    let mut a2 = HolArena::new();
    let u7 = a2.intern_term(TermKind::U32Lit(7));
    let u8 = a2.intern_term(TermKind::U32Lit(8));
    let bad_trans = encode_holb(
        &a2,
        &[ProofOp::Refl(u7), ProofOp::Refl(u8), ProofOp::Trans(0, 1)],
    )
    .expect("bad trans holb");
    let rep_trans = diagnose_proof_bytes(&bad_trans, Some(ProofFormat::Holb), None, None);
    assert!(!rep_trans.is_ok());
    let DiagnoseReport::Holb(h_trans) = rep_trans else {
        panic!("expected holb report");
    };
    assert_eq!(h_trans.failing_op_index, Some(2));
    assert_eq!(h_trans.failing_op_name.as_deref(), Some("Trans"));
    assert_eq!(h_trans.expected_term.as_deref(), Some("7u32"));
    assert_eq!(h_trans.actual_term.as_deref(), Some("8u32"));
    assert_eq!(h_trans.expected_type.as_deref(), Some("u32"));
    assert_eq!(h_trans.actual_type.as_deref(), Some("u32"));
    assert_eq!(h_trans.stack_depth, 2);
    let parsed_trans = parse_json_value(&h_trans.to_json()).expect("valid JSON");
    assert_eq!(
        parsed_trans
            .as_obj()
            .and_then(|o| o.get("failing_op_index"))
            .and_then(|v| v.as_u64()),
        Some(2)
    );

    // 3. MkComb type mismatch (function u32 -> u32 applied to bool) at exact op index 2
    let mut a3 = HolArena::new();
    let tu32 = a3.ty_u32();
    let b = a3.ty_bool();
    let bv0 = a3.mk_bvar(0, tu32);
    let id_u32 = a3.mk_abs(tu32, bv0);
    let tr = a3.mk_true();
    let bad_comb = encode_holb(
        &a3,
        &[
            ProofOp::Refl(id_u32),
            ProofOp::Refl(tr),
            ProofOp::MkComb(0, 1),
        ],
    )
    .expect("bad comb holb");
    let DiagnoseReport::Holb(h_comb) =
        diagnose_proof_bytes(&bad_comb, Some(ProofFormat::Holb), None, None)
    else {
        panic!("expected holb report");
    };
    assert!(!h_comb.ok);
    assert_eq!(h_comb.failing_op_index, Some(2));
    assert_eq!(h_comb.failing_op_name.as_deref(), Some("MkComb"));
    assert_eq!(h_comb.expected_type.as_deref(), Some("u32"));
    assert_eq!(h_comb.actual_type.as_deref(), Some("bool"));
    let _ = b;

    // 4. Assume non-bool term at op index 0
    let mut a4 = HolArena::new();
    let u5 = a4.intern_term(TermKind::U32Lit(5));
    let bad_assume = encode_holb(&a4, &[ProofOp::Assume(u5)]).expect("bad assume");
    let DiagnoseReport::Holb(h_assume) =
        diagnose_proof_bytes(&bad_assume, Some(ProofFormat::Holb), None, None)
    else {
        panic!("expected holb report");
    };
    assert!(!h_assume.ok);
    assert_eq!(h_assume.failing_op_index, Some(0));
    assert_eq!(h_assume.failing_op_name.as_deref(), Some("Assume"));
    assert_eq!(h_assume.expected_type.as_deref(), Some("bool"));
    assert_eq!(h_assume.actual_type.as_deref(), Some("u32"));
    assert_eq!(h_assume.actual_term.as_deref(), Some("5u32"));
}

#[test]
fn diagnose_wchk_pinpoints_exact_failing_pc_stack_and_memory_diff() {
    let mut core = Core::in_memory();
    let h = admit_prov_holw(&mut core).expect("admit prov_holw");
    let k1 = register_k1_poly34_checker(&mut core, &h).expect("register K_1");
    assert_eq!(core.conditional_checker_bridges().len(), 0);

    let coeffs = [3u32, 5, 7, 11];
    let p = Poly34Expr::horner(&coeffs);
    let q = Poly34Expr::split_horner_sum(&coeffs, 99);
    let (valid_wchk, expected_hash) =
        build_poly34_wchk(k1.checker_id, K1_POLY34_DEFAULT_FUEL, &p, &q).expect("build wchk");

    // 1. Valid .wchk passes cleanly
    let DiagnoseReport::Wchk(w_ok) =
        diagnose_proof_bytes(&valid_wchk, Some(ProofFormat::Wchk), Some(&core), None)
    else {
        panic!("expected wchk report");
    };
    assert!(w_ok.ok, "valid wchk failed: {:?}", w_ok.error);
    assert_eq!(w_ok.return_code, Some(1));
    assert_eq!(w_ok.thm_hash, Some(expected_hash));
    assert_eq!(w_ok.checker_hash, Some(k1.checker_hash));

    // 2. Mutated cert byte causes K_1 to return Reject(0) with exact PC & opcode
    let mut bad_wchk = valid_wchk.clone();
    let last_idx = bad_wchk.len() - 1;
    bad_wchk[last_idx] ^= 0x01;
    let DiagnoseReport::Wchk(w_rej) =
        diagnose_proof_bytes(&bad_wchk, Some(ProofFormat::Wchk), Some(&core), None)
    else {
        panic!("expected wchk report");
    };
    assert!(!w_rej.ok);
    assert_eq!(w_rej.return_code, Some(0));
    assert!(w_rej.failing_pc.is_some());
    assert!(w_rej.failing_opcode.is_some());
    assert!(w_rej.fuel_used > 0);
    assert!(parse_json_value(&w_rej.to_json()).is_ok());

    // 3. Trapping checker via --checker-hash pinpoints exact PC=4 (unreachable), stack=["i32:42"],
    // and memory_diff at offset 0x200 with 44332211 LE bytes!
    let trap_wasm = build_mem_write_then_trap_wasm();
    let trap_hash = core.put_wasm(&trap_wasm).expect("put trapping wasm");
    let mut a = HolArena::new();
    let tr = a.mk_true();
    let trap_wchk = encode_wchk(&a, 1, 10_000, tr, &[], &[], b"cert").expect("encode wchk");
    let DiagnoseReport::Wchk(w_trap) = diagnose_proof_bytes(
        &trap_wchk,
        Some(ProofFormat::Wchk),
        Some(&core),
        Some(trap_hash),
    ) else {
        panic!("expected wchk report");
    };
    assert!(!w_trap.ok);
    assert_eq!(w_trap.checker_hash, Some(trap_hash));
    assert_eq!(w_trap.failing_pc, Some(4));
    assert_eq!(w_trap.failing_opcode.as_deref(), Some("unreachable"));
    assert_eq!(w_trap.trap.as_deref(), Some("Unreachable"));
    assert_eq!(w_trap.stack, vec!["i32:42".to_owned()]);
    assert_eq!(w_trap.memory_diff.len(), 1);
    assert_eq!(w_trap.memory_diff[0].offset, 0x200);
    assert_eq!(w_trap.memory_diff[0].len, 4);
    assert_eq!(w_trap.memory_diff[0].before_hex, "00000000");
    assert_eq!(w_trap.memory_diff[0].after_hex, "44332211");
    let parsed_trap = parse_json_value(&w_trap.to_json()).expect("valid trap JSON");
    assert_eq!(
        parsed_trap
            .as_obj()
            .and_then(|o| o.get("failing_pc"))
            .and_then(|v| v.as_u64()),
        Some(4)
    );
}

#[test]
fn dynamic_checker_hash_order_independence_for_unconditional_k1_and_k2() {
    let k1_wasm = emit_k1_poly34_checker_wasm().expect("emit K_1");
    let (_, k2_wasm, _) = search_k2_schedule().expect("search K_2");
    let hash_k1 = sha256(&k1_wasm);
    let hash_k2 = sha256(&k2_wasm);
    assert_ne!(hash_k1, hash_k2);

    let coeffs = [7u32, 11, 19, 23, 31];
    let p = Poly34Expr::horner(&coeffs);
    let q = Poly34Expr::split_horner_sum(&coeffs, 42);
    let (valid_claim_bytes, valid_claim_hash) =
        poly34_claim_bytes_and_hash(&p, &q).expect("claim");
    let valid_cert = encode_poly34_cert(&p.eval_34_probes());
    let valid_input = build_checker_vm_input(&valid_claim_hash, &valid_claim_bytes, &valid_cert);
    let mut bad_probes = p.eval_34_probes();
    bad_probes[5] = bad_probes[5].wrapping_add(1);
    let reject_input = build_checker_vm_input(
        &valid_claim_hash,
        &valid_claim_bytes,
        &encode_poly34_cert(&bad_probes),
    );
    let mut fa = HolArena::new();
    let tr = fa.mk_true();
    let fb_bytes = holw_core::holb::encode_term_canonical(&fa, tr).expect("fb bytes");
    let fb_hash = holw_core::holb::hash_thm_concl(&fa, tr).expect("fb hash");
    let fallback_input = build_checker_vm_input(&fb_hash, &fb_bytes, &valid_cert);

    let register_direct = |core: &mut Core, wasm: &[u8]| -> (u32, [u8; 32]) {
        let h = admit_prov_holw(core).expect("admit prov_holw");
        let sem = admit_detvm_sem(core, &h).expect("admit detvm_sem");
        let wh = core.put_wasm(wasm).expect("put wasm");
        let sound = admit_k1_unconditional_soundness(
            core,
            &sem,
            wh,
            wasm,
            &valid_input,
            K1_POLY34_DEFAULT_FUEL,
            &reject_input,
            &fallback_input,
        )
        .expect("unconditional soundness");
        let (sw, _) = admit_checker_eval_rollout_switch_dominance(
            core, wh, [0u8; 32], 10_000, 10, 25, 4, 2, 4, 200, 1,
        )
        .expect("switch");
        let (cid, _) = core
            .register_checker(wh, sound, sw, 0)
            .expect("register checker");
        (cid, wh)
    };

    let mut cas1 = Core::in_memory();
    let (id1_k1, _) = register_direct(&mut cas1, &k1_wasm);
    let (id1_k2, _) = register_direct(&mut cas1, &k2_wasm);
    assert_eq!((id1_k1, id1_k2), (1, 2));
    assert_eq!(cas1.conditional_checker_bridges().len(), 0);

    let mut cas2 = Core::in_memory();
    let (id2_k2, _) = register_direct(&mut cas2, &k2_wasm);
    let (id2_k1, _) = register_direct(&mut cas2, &k1_wasm);
    assert_eq!((id2_k2, id2_k1), (1, 2));
    assert_eq!(cas2.conditional_checker_bridges().len(), 0);

    assert_eq!(resolve_checker_id_by_hash(&cas1, &hash_k1), Some(1));
    assert_eq!(resolve_checker_id_by_hash(&cas1, &hash_k2), Some(2));
    assert_eq!(resolve_checker_id_by_hash(&cas2, &hash_k1), Some(2));
    assert_eq!(resolve_checker_id_by_hash(&cas2, &hash_k2), Some(1));
    assert_eq!(
        resolve_checker_by_hash(&cas1, &hash_k2).map(|r| r.checker_hash),
        Some(hash_k2)
    );
    assert_eq!(
        resolve_checker_by_hash(&cas2, &hash_k2).map(|r| r.checker_hash),
        Some(hash_k2)
    );
}

#[test]
fn checker_bench_catches_k_evil_and_validates_fast_k2_speedup_and_fallbacks() {
    let mut cas = Core::in_memory();
    let h = admit_prov_holw(&mut cas).expect("admit prov_holw");
    let k1 = register_k1_poly34_checker(&mut cas, &h).expect("register K_1");
    let (_, k2_wasm, _) = search_k2_schedule().expect("search K_2");
    let evil_wasm = build_always_accept_evil_wasm();

    let pairs = generate_poly34_benchmark_corpus(4, 6);
    let mut cases = Vec::new();
    for (idx, (p, q)) in pairs.iter().enumerate() {
        let (cb, ch) = poly34_claim_bytes_and_hash(p, q).expect("claim");
        let cert = encode_poly34_cert(&p.eval_34_probes());
        let inp = build_checker_vm_input(&ch, &cb, &cert);
        cases.push(CheckerBenchCase {
            id: format!("pos_{idx:02}"),
            claim_label: Some(format!("poly34_pos_{idx}")),
            expected_accept: true,
            cert_bytes: cert.len(),
            input_bytes: inp,
            baseline_fuel: None,
            baseline_proof_ops: None,
        });

        let mut bad_probes = p.eval_34_probes();
        bad_probes[idx % 34] = bad_probes[idx % 34].wrapping_add(1);
        let bad_cert = encode_poly34_cert(&bad_probes);
        let bad_inp = build_checker_vm_input(&ch, &cb, &bad_cert);
        cases.push(CheckerBenchCase {
            id: format!("neg_{idx:02}"),
            claim_label: Some(format!("poly34_neg_{idx}")),
            expected_accept: false,
            cert_bytes: bad_cert.len(),
            input_bytes: bad_inp,
            baseline_fuel: None,
            baseline_proof_ops: None,
        });
    }

    // Add a non-polynomial claim that triggers Fallback (2) on K_2
    let mut fa = HolArena::new();
    let tr = fa.mk_true();
    let fb_cb = holw_core::holb::encode_term_canonical(&fa, tr).expect("fb bytes");
    let fb_ch = holw_core::holb::hash_thm_concl(&fa, tr).expect("fb hash");
    let fb_inp = build_checker_vm_input(&fb_ch, &fb_cb, &[0u8; 4]);
    cases.push(CheckerBenchCase {
        id: "fb_00".to_owned(),
        claim_label: Some("non_poly_fallback".to_owned()),
        expected_accept: false,
        cert_bytes: 4,
        input_bytes: fb_inp,
        baseline_fuel: None,
        baseline_proof_ops: None,
    });

    // 1. Always-accepting K_evil.wasm is caught immediately!
    let evil_rep = bench_checker_bytes(
        "K_evil.wasm",
        &evil_wasm,
        &cases,
        Some(&cas),
        DEFAULT_CHECKER_BENCH_FUEL,
    )
    .expect("bench evil");
    assert!(!evil_rep.sound_on_corpus);
    assert_eq!(evil_rep.false_positives, evil_rep.negative_cases);
    assert!(evil_rep.false_positives > 0);
    let parsed_evil = parse_json_value(&evil_rep.to_json()).expect("valid evil JSON");
    assert_eq!(
        parsed_evil
            .as_obj()
            .and_then(|o| o.get("sound_on_corpus"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    // 2. Valid fast K_2 checker passes with 0 false positives, reports fallback rate & speedup > 1.0!
    let k2_rep = bench_checker_bytes(
        "K_2.wasm",
        &k2_wasm,
        &cases,
        Some(&cas),
        DEFAULT_CHECKER_BENCH_FUEL,
    )
    .expect("bench K_2");
    assert!(k2_rep.sound_on_corpus);
    assert_eq!(k2_rep.false_positives, 0);
    assert_eq!(k2_rep.true_positives, 4);
    assert_eq!(k2_rep.fallbacks, 1);
    assert!(k2_rep.fallback_rate > 0.0);
    assert!(
        k2_rep.check_fuel_speedup > 1.0,
        "K_2 should beat K_1 baseline fuel, got {:.3}x",
        k2_rep.check_fuel_speedup
    );
    assert_eq!(k2_rep.baseline_checkers.len(), 1);
    assert_eq!(k2_rep.baseline_checkers[0].checker_hash, k1.checker_hash);
    assert!(parse_json_value(&k2_rep.to_json()).is_ok());

    let (_, _, k0_ops) =
        prove_poly34_agrees_k0_holb(&h, &pairs[0].0, &pairs[0].1).expect("k0 ops");
    assert!(k0_ops > 100);
}

#[test]
fn perf_gate_diagnose_proof_1000_ops_under_100ms() {
    let mut a = HolArena::new();
    let u42 = a.intern_term(TermKind::U32Lit(42));
    let mut ops = Vec::with_capacity(1000);
    ops.push(ProofOp::Refl(u42));
    for i in 0..999 {
        ops.push(ProofOp::Trans(i as u32, 0));
    }
    let holb = encode_holb(&a, &ops).expect("encode 1000-op holb");

    const RUNS: usize = 7;
    let mut times_ms = Vec::with_capacity(RUNS);
    for _ in 0..RUNS {
        let t0 = Instant::now();
        let rep = diagnose_proof_bytes(&holb, Some(ProofFormat::Holb), None, None);
        let ms = t0.elapsed().as_secs_f64() * 1_000.0;
        assert!(rep.is_ok());
        let DiagnoseReport::Holb(h) = rep else {
            panic!("expected holb");
        };
        assert_eq!(h.total_ops, 1000);
        times_ms.push(ms);
    }
    times_ms.sort_by(|a, b| a.total_cmp(b));
    let median = times_ms[RUNS / 2];
    println!(
        "PERF diagnose-proof (1000-op .holb, {RUNS} runs): median={median:.2}ms range=[{:.2}..{:.2}]ms",
        times_ms[0],
        times_ms[RUNS - 1]
    );
    if !cfg!(debug_assertions) {
        assert!(
            median <= 100.0,
            "diagnose-proof 1000-op median {median:.2}ms exceeded 100ms gate"
        );
    }
}

#[test]
fn perf_gate_checker_bench_100_claims_under_1000ms() {
    let dir = temp_dir("perf_bench_100");
    let (_, k2_wasm, _) = search_k2_schedule().expect("search K_2");
    let wasm_path = dir.join("k2.wasm");
    fs::write(&wasm_path, &k2_wasm).expect("write k2.wasm");

    let corpus_dir = dir.join("corpus");
    fs::create_dir_all(&corpus_dir).expect("create corpus dir");
    let pairs = generate_poly34_benchmark_corpus(80, 4);
    let mut jsonl = String::new();
    for (idx, (p, q)) in pairs.iter().enumerate() {
        let (cb, ch) = poly34_claim_bytes_and_hash(p, q).expect("claim");
        let cert = encode_poly34_cert(&p.eval_34_probes());
        let inp = build_checker_vm_input(&ch, &cb, &cert);
        jsonl.push_str(&format!(
            "{{\"id\":\"pos_{idx:03}\",\"expected_accept\":true,\"input_hex\":\"{}\",\"baseline_fuel\":400000,\"claim_label\":\"p_{idx}\"}}\n",
            hex_encode(&inp)
        ));
    }
    for (idx, (p, q)) in pairs.iter().take(20).enumerate() {
        let (cb, ch) = poly34_claim_bytes_and_hash(p, q).expect("claim");
        let mut bad_probes = p.eval_34_probes();
        bad_probes[idx % 34] = bad_probes[idx % 34].wrapping_add(3);
        let bad_cert = encode_poly34_cert(&bad_probes);
        let inp = build_checker_vm_input(&ch, &cb, &bad_cert);
        jsonl.push_str(&format!(
            "{{\"id\":\"neg_{idx:03}\",\"expected_accept\":false,\"input_hex\":\"{}\",\"baseline_fuel\":400000,\"claim_label\":\"n_{idx}\"}}\n",
            hex_encode(&inp)
        ));
    }
    fs::write(corpus_dir.join("corpus.jsonl"), jsonl).expect("write corpus.jsonl");

    const RUNS: usize = 7;
    let mut times_ms = Vec::with_capacity(RUNS);
    for _ in 0..RUNS {
        let t0 = Instant::now();
        let rep = bench_checker_file(&wasm_path, &corpus_dir, None, DEFAULT_CHECKER_BENCH_FUEL)
            .expect("bench 100 claims");
        let ms = t0.elapsed().as_secs_f64() * 1_000.0;
        assert_eq!(rep.total_cases, 100);
        assert_eq!(rep.true_positives, 80);
        assert_eq!(rep.true_negatives, 20);
        assert_eq!(rep.false_positives, 0);
        assert!(rep.sound_on_corpus);
        assert!(rep.check_fuel_speedup > 1.0);
        assert_eq!(to_hex(&rep.proto_wasm_hash).len(), 64);
        times_ms.push(ms);
    }
    times_ms.sort_by(|a, b| a.total_cmp(b));
    let median = times_ms[RUNS / 2];
    println!(
        "PERF checker-bench (100 claims, {RUNS} runs): median={median:.2}ms range=[{:.2}..{:.2}]ms",
        times_ms[0],
        times_ms[RUNS - 1]
    );
    if !cfg!(debug_assertions) {
        assert!(
            median <= 1_000.0,
            "checker-bench 100-claim median {median:.2}ms exceeded 1000ms gate"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn diagnose_proof_catches_deftype_core_ctx_const_collision_and_beta_depth_cap() {
    // 1. RefThm(truth) sets `used_external_ctx = true`, then DefType tries to reuse C_AND from core_ctx!
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).expect("admit prelude");

    let mut arena = HolArena::new();
    let ty_b = arena.ty_bool();
    let c_true = arena.mk_const0(C_TRUE);
    let pred = arena.mk_abs(ty_b, c_true); // \x:bool. TRUE
    let b_step_0 = ProofOp::RefThm(prelude.refs.truth); // 0: |- TRUE
    let b_step_1 = ProofOp::Beta {
        abs: pred,
        arg: c_true,
    }; // 1: |- (\x. TRUE) TRUE = TRUE
    let b_step_2 = ProofOp::Refl(pred); // unused helper? Better: Sym(1) via EqMp directly:
    let _ = b_step_2;
    let pred_app = arena.mk_app(pred, c_true);
    let eq_c = arena.mk_eq_const(ty_b);
    let r_eq = ProofOp::Refl(eq_c); // 2: |- (=) = (=)
    let mk1 = ProofOp::MkComb(2, 1); // 3: |- (=) ((\x. TRUE) TRUE) = (=) TRUE
    let r_app = ProofOp::Refl(pred_app); // 4: |- (\x. TRUE) TRUE = (\x. TRUE) TRUE
    let mk2 = ProofOp::MkComb(3, 4); // 5: |- ((\x. TRUE) TRUE = (\x. TRUE) TRUE) = (TRUE = (\x. TRUE) TRUE)
    let sym = ProofOp::EqMp {
        eq_thm: 5,
        p_thm: 4,
    }; // 6: |- TRUE = (\x. TRUE) TRUE
    let wit = ProofOp::EqMp {
        eq_thm: 6,
        p_thm: 0,
    }; // 7: |- (\x. TRUE) TRUE (witness `P x`!)
    let base_ops = vec![b_step_0, b_step_1, r_eq, mk1, r_app, mk2, sym, wit];
    let mut abs_ops = base_ops.clone();
    abs_ops.push(ProofOp::DefType {
        ty_id: 0x5555_0001,
        ty_arity: 0,
        abs_id: C_AND, // Collides with C_AND already defined in core_ctx!
        rep_id: 0x5555_0002,
        witness_thm: 7,
    });
    let holb_abs_collision =
        encode_holb(&arena, &abs_ops).expect("encode DefType abs collision holb");

    assert!(
        core.admit(&holb_abs_collision, Relationship::Theorem).is_err(),
        "Core::admit must reject DefType abs_id collision with C_AND"
    );
    let rep_abs = diagnose_proof_bytes(
        &holb_abs_collision,
        Some(ProofFormat::Holb),
        Some(&core),
        None,
    );
    assert!(!rep_abs.is_ok(), "diagnose-proof must reject DefType abs_id collision");
    let DiagnoseReport::Holb(h_abs) = rep_abs else {
        panic!("expected holb report");
    };
    assert_eq!(h_abs.failing_op_index, Some(8));
    assert_eq!(h_abs.failing_op_name.as_deref(), Some("DefType"));
    assert!(
        h_abs
            .error
            .as_deref()
            .is_some_and(|e| e.contains("DuplicateConst")),
        "expected DuplicateConst error, got {:?}",
        h_abs.error
    );

    // Also test rep_id colliding with C_AND
    let mut rep_ops = base_ops;
    rep_ops.push(ProofOp::DefType {
        ty_id: 0x5555_0003,
        ty_arity: 0,
        abs_id: 0x5555_0004,
        rep_id: C_AND,
        witness_thm: 7,
    });
    let holb_rep_collision =
        encode_holb(&arena, &rep_ops).expect("encode DefType rep collision holb");
    let rep_rep = diagnose_proof_bytes(
        &holb_rep_collision,
        Some(ProofFormat::Holb),
        Some(&core),
        None,
    );
    assert!(!rep_rep.is_ok(), "diagnose-proof must reject DefType rep_id collision");

    // 2. Beta depth cap: both `abs` (depth ~600) and `arg` (depth ~600) are <= MAX_AST_DEPTH (1024),
    //    but beta-substituting `arg` into `body` yields depth ~1200 > MAX_AST_DEPTH!
    let mut b_arena = HolArena::new();
    let tu32 = b_arena.ty_u32();
    let f_ty = b_arena.ty_fun(tu32, tu32);
    let id_fn = {
        let bv = b_arena.mk_bvar(0, tu32);
        b_arena.mk_abs(tu32, bv)
    };
    let mut deep_body = b_arena.mk_bvar(0, tu32);
    let mut deep_arg = b_arena.intern_term(TermKind::U32Lit(1));
    let half_depth = (MAX_AST_DEPTH as usize / 2) + 40;
    for _ in 0..half_depth {
        deep_body = b_arena.mk_app(id_fn, deep_body);
        deep_arg = b_arena.mk_app(id_fn, deep_arg);
    }
    let _ = f_ty;
    let abs_deep = b_arena.mk_abs(tu32, deep_body);
    let beta_overflow_holb = encode_holb(
        &b_arena,
        &[ProofOp::Beta {
            abs: abs_deep,
            arg: deep_arg,
        }],
    )
    .expect("encode Beta depth overflow holb");

    let mut fresh_core = Core::in_memory();
    assert!(
        fresh_core
            .admit(&beta_overflow_holb, Relationship::Theorem)
            .is_err(),
        "Core::admit must reject Beta exceeding MAX_AST_DEPTH"
    );
    let rep_beta = diagnose_proof_bytes(&beta_overflow_holb, Some(ProofFormat::Holb), None, None);
    assert!(
        !rep_beta.is_ok(),
        "diagnose-proof must reject Beta exceeding MAX_AST_DEPTH"
    );
    let DiagnoseReport::Holb(h_beta) = rep_beta else {
        panic!("expected holb report");
    };
    assert_eq!(h_beta.failing_op_index, Some(0));
    assert_eq!(h_beta.failing_op_name.as_deref(), Some("Beta"));
    assert!(
        h_beta
            .error
            .as_deref()
            .is_some_and(|e| e.contains("ast depth limit exceeded")),
        "expected ast depth limit exceeded error, got {:?}",
        h_beta.error
    );
}
