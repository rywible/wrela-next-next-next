//! Stage 4 PR-49 Shard C: Live C99 `SeedCore` E2E test for `K_wasm_eval`
//! (Genuine, Non-Vacuous, Phase-2-Verified `ChkISA` DetWasm evaluator checker).
//!
//! Verifies live against `core/seed/build/holw-seed`:
//! 1. `SeedCore::defgraph() == PIN_REFLECT_DEFGRAPH`
//! 2. Mandatory `0x07` non-vacuity disproof `⊢ ¬(C_DW_EVAL seats_prog ... OkI32(999))`
//!    admitted with `hyps = 0`, `used_axioms <= 0x07`, and present in `SeedCore`
//! 3. Live `SeedCore::register_checker` of `K_wasm_eval` with exact `0x07` soundness proof
//! 4. Live `SeedCore::admit_chk` for all 5 DetWasm cases (`Seats`, `Store`, `Universe`,
//!    `Universe(OutOfFuel)`, `Trap(DivByZero)`), matching `holw_sdk::detwasm::eval_export`
//!    bit-for-bit
//! 5. All 6 negative controls rejected live:
//!    - NC1: `-10` 1-byte bytecode tamper on `register_checker`
//!    - NC2: `-12` wrong outcome in claim
//!    - NC3: `-12` forged trace step in `cert`
//!    - NC4: `-12` program & `init_mem` substitution attack in `cert`
//!    - NC5: `-12` missing/tampered Rule 5.4 `ctx`
//!    - NC6: `-12` `vm_status=2` (`VM_FALLBACK`) on non-DetWasm claim
//! 6. Cold genesis `holw-seed replay --cas` + `holw-seed has-thm --cas` exit `0`!

use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use archive_theories::logic::TheoryArena;
use checker_forge::k_wasm_eval::{
    encode_kwasm_cert, encode_vm_outcome, forge_kwasm_eval_checker, mk_dw_eval_claim,
    register_kwasm_sigs, trace_detwasm_case,
};
use checker_forge::{
    admit_cf_ram_theorems, admit_reflected_hol_theorems, build_v2_chk_blob, build_v2_reg_blob,
    sync_core_to_seed, verify_soundness_template_exact, write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::core::Core;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::detwasm::{eval_export, parse_det_wasm};
use holw_sdk::v2::{hash_v2_thm_from_legacy, Digest128, ALLOWED_AXIOMS_V2};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr49_kwasm_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

#[test]
fn pr49_kwasm_eval_chkisa_live_seed_e2e() {
    let t_start = Instant::now();
    let legacy_cas = make_temp_dir("legacy");
    let v2_cas = make_temp_dir("v2");

    // 1. Bootstrap legacy Core + CheckerForgeBundle + ReflectedHol + RAM
    let mut core = Core::open(&legacy_cas).expect("Core::open");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("CheckerForgeBundle::admit");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit_reflected_hol_theorems");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit_cf_ram_theorems");

    let pin_digest_rust = compute_pin_reflect_defgraph(&core).expect("PIN_REFLECT_DEFGRAPH");

    // 2. Forge K_wasm_eval (0x301E theory + 0x07 non-vacuity disproof + 5 reflected
    //    C_PROV_HOLW_V2 packages + 36-opcode Phase-2 dispatch While loop + exact 0x07 soundness!)
    let t_forge = Instant::now();
    let forged = forge_kwasm_eval_checker(&mut core, &bundle, &rhol, &ram)
        .expect("forge_kwasm_eval_checker");
    let forge_secs = t_forge.elapsed().as_secs_f64();

    let code = &forged.compiled.compiled.code;
    let n_instrs = code.len() / 4;
    let checker_hash = forged.compiled.compiled.checker_hash;
    let sound_thm_legacy = forged.soundness_thm;

    verify_soundness_template_exact(&core, sound_thm_legacy, code)
        .expect("verify_soundness_template_exact");
    let sound_obj = core
        .kernel()
        .get_thm(&sound_thm_legacy)
        .expect("soundness theorem");
    assert!(sound_obj.hyps.is_empty(), "soundness theorem must have 0 hyps");
    assert_eq!(
        sound_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2,
        0,
        "soundness theorem must be <= 0x07"
    );

    // Verify 0x07 non-vacuity disproof in legacy Core
    let disproof_legacy = forged.theory.non_vacuity_disproof;
    let disproof_obj = core
        .kernel()
        .get_thm(&disproof_legacy)
        .expect("non-vacuity disproof theorem");
    assert!(
        disproof_obj.hyps.is_empty(),
        "non-vacuity disproof must have 0 hyps"
    );
    assert_eq!(
        disproof_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2,
        0,
        "non-vacuity disproof must be <= 0x07"
    );

    let sound_ref_thms = core
        .entries()
        .iter()
        .find(|e| e.thm_hash == sound_thm_legacy)
        .and_then(|e| {
            let cas = holw_core::cas::CasStore::open(&legacy_cas).ok()?;
            let blob = cas.get_holb(&e.proof_hash).ok()?;
            let mut a = holw_core::hol::HolArena::new();
            let ops = holw_core::holb::decode_holb(&mut a, &blob).ok()?;
            Some(
                ops.iter()
                    .filter(|op| matches!(op, holw_core::hol::ProofOp::RefThm(_)))
                    .count(),
            )
        })
        .unwrap_or(0);

    println!(
        "K_wasm_eval forged in {forge_secs:.2}s: instrs={n_instrs}, opcodes={}, sig_ctx_bytes={}, sound_ref_thms={sound_ref_thms}, checker_hash={}, sound_axioms=0x{:02x}, disproof_axioms=0x{:02x}, legacy_entries={}",
        forged.compiled.opcode_count,
        forged.pkg_bundle.sig_ctx0_prefix.len(),
        hex128(&checker_hash.0),
        sound_obj.used_axioms.0,
        disproof_obj.used_axioms.0,
        core.entries().len()
    );

    // 3. Spawn live C99 `core/seed/build/holw-seed` and sync legacy Core
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);

    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must match PIN_REFLECT_DEFGRAPH"
    );

    let disproof_v2 = *sync
        .legacy_to_v2
        .get(&disproof_legacy)
        .expect("non-vacuity disproof v2 hash");
    assert!(
        seed.has_thm(&disproof_v2.0)
            .expect("has_thm non-vacuity disproof"),
        "SeedCore must hold 0x07 non-vacuity disproof"
    );
    println!(
        "Non-vacuity disproof verified live in SeedCore: v2_hash={}",
        hex128(&disproof_v2.0)
    );

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&sound_thm_legacy)
        .expect("soundness v2 hash");
    assert!(seed.has_thm(&sound_thm_v2.0).expect("has_thm sound"));

    let mut all_records = sync.records;

    // Build shared claim arena + per-case `(ctx_v2, claim_tm, cert_bytes)`
    let mut claim_arena = TheoryArena::new();
    register_kwasm_sigs(&mut claim_arena);

    let mut case_claims = Vec::with_capacity(forged.corpus.len());
    let mut case_certs = Vec::with_capacity(forged.corpus.len());
    let mut case_ctxs: Vec<Vec<Digest128>> = Vec::with_capacity(forged.corpus.len());

    for (idx, case) in forged.corpus.iter().enumerate() {
        // Bit-for-bit oracle verification against `holw_sdk::detwasm::eval_export`
        let parsed = parse_det_wasm(&case.wasm_module).expect("parse_det_wasm");
        let run = eval_export(
            &parsed,
            "run",
            &case.args,
            Some(&case.init_mem),
            case.fuel_limit,
        );
        let oracle_out = run.outcome;
        assert_eq!(
            oracle_out, case.expected_outcome,
            "case {} eval_export mismatch",
            case.name
        );
        let oracle_code = encode_vm_outcome(oracle_out).expect("encode_vm_outcome");
        assert_eq!(oracle_code, case.expected_code);

        let (_st, _res, trace) = trace_detwasm_case(case).expect("trace_detwasm_case");
        let cert = encode_kwasm_cert(case, &trace);
        let claim_tm = mk_dw_eval_claim(
            &mut claim_arena,
            &case.prog_bytes,
            &case.init_input,
            case.fuel_limit,
            case.expected_code,
        );
        let ctx_v2: Vec<Digest128> = forged.pkg_bundle.ctx_hashes[idx]
            .iter()
            .map(|h| *sync.legacy_to_v2.get(h).expect("ctx thm v2"))
            .collect();
        case_claims.push(claim_tm);
        case_certs.push(cert);
        case_ctxs.push(ctx_v2);
    }

    const CHK_FUEL: u64 = 5_000_000;

    // 4. Negative control 1: 1-byte bytecode tamper MUST be rejected by `register_checker` (-10)!
    {
        let mut bad_code = code.clone();
        bad_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &bad_code,
            sound_thm_v2,
            CHK_FUEL,
            &case_ctxs[0],
            &claim_arena,
            case_claims[0],
            &case_certs[0],
        )
        .expect("bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("NC1: 1-byte bytecode tamper must be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-10)),
            "NC1 expected SeedError::Kernel(-10), got {err:?}"
        );
        println!("NC1 PASS (1-byte bytecode tamper rejected): {err}");
    }

    // 5. Positive live `SeedCore::register_checker`!
    let reg_blob = build_v2_reg_blob(
        code,
        sound_thm_v2,
        CHK_FUEL,
        &case_ctxs[0],
        &claim_arena,
        case_claims[0],
        &case_certs[0],
    )
    .expect("build_v2_reg_blob");
    let (reg_hash, reg_rec) = seed.register_checker(&reg_blob).expect("register_checker");
    assert_eq!(reg_hash, checker_hash.0);
    all_records.push((reg_rec, reg_blob));

    // 6. Positive live `SeedCore::admit_chk` for ALL 5 DetWasm cases!
    let mut admitted_v2_hashes = Vec::with_capacity(forged.corpus.len());
    for (idx, case) in forged.corpus.iter().enumerate() {
        let chk_blob = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &case_ctxs[idx],
            &claim_arena,
            case_claims[idx],
            &case_certs[idx],
        )
        .expect("build_v2_chk_blob");
        let t_chk = Instant::now();
        let (d_admitted, chk_rec) = seed.admit_chk(&chk_blob).expect("admit_chk");
        let chk_ms = t_chk.elapsed().as_secs_f64() * 1000.0;
        let d_expected =
            hash_v2_thm_from_legacy(&claim_arena, case_claims[idx]).expect("hash claim");
        assert_eq!(
            d_admitted, d_expected.0,
            "case {} admitted hash mismatch",
            case.name
        );
        assert!(seed.has_thm(&d_admitted).expect("has_thm admitted"));
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 1, "case {} must VM_ACCEPT (1)", case.name);
        println!(
            "Live admit_chk PASS [{idx}] {}: {chk_ms:.2} ms (fuel_used={}, cert={}B, thm={})",
            case.name,
            vm_out.fuel_used,
            case_certs[idx].len(),
            &hex128(&d_admitted)[..24]
        );
        all_records.push((chk_rec, chk_blob));
        admitted_v2_hashes.push(d_admitted);
    }

    // 7. Remaining 5 Negative Controls (NC2..NC6) rejected live by `SeedCore::admit_chk` (-12)!
    // NC2: wrong expected outcome in claim
    {
        let c0 = &forged.corpus[0];
        let wrong_claim = mk_dw_eval_claim(
            &mut claim_arena,
            &c0.prog_bytes,
            &c0.init_input,
            c0.fuel_limit,
            c0.expected_code + 4,
        );
        let bad_chk = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &case_ctxs[0],
            &claim_arena,
            wrong_claim,
            &case_certs[0],
        )
        .expect("NC2 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC2 wrong outcome must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "NC2 expected Kernel(-12), got {err:?}"
        );
        let vm_out = seed.last_vm().expect("NC2 last_vm");
        assert_eq!(vm_out.status, 0, "NC2 must VM_REJECT (0)");
        println!("NC2 PASS (wrong outcome rejected): {err}, vm_status={}", vm_out.status);
    }

    // NC3: forged trace step in `cert`
    {
        let mut bad_cert = case_certs[0].clone();
        let last_idx = bad_cert.len() - 1;
        bad_cert[last_idx] ^= 0x01;
        let bad_chk = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &case_ctxs[0],
            &claim_arena,
            case_claims[0],
            &bad_cert,
        )
        .expect("NC3 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC3 forged trace step must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "NC3 expected Kernel(-12), got {err:?}"
        );
        let vm_out = seed.last_vm().expect("NC3 last_vm");
        assert_eq!(vm_out.status, 0, "NC3 must VM_REJECT (0)");
        println!("NC3 PASS (forged trace step rejected): {err}, vm_status={}", vm_out.status);
    }

    // NC4: program & `init_mem` substitution attack in `cert`
    {
        // 4a: flip 1 byte in `cert.prog_bytes` (offset 12)
        let mut bad_prog_cert = case_certs[0].clone();
        bad_prog_cert[12] ^= 0x01;
        let bad_chk_p = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &case_ctxs[0],
            &claim_arena,
            case_claims[0],
            &bad_prog_cert,
        )
        .expect("NC4a bad_chk");
        let err_p = seed
            .admit_chk(&bad_chk_p)
            .expect_err("NC4a prog substitution must fail");
        assert!(
            matches!(err_p, SeedError::Kernel(-12)),
            "NC4a expected Kernel(-12), got {err_p:?}"
        );
        let vm_p = seed.last_vm().expect("NC4a last_vm");
        assert_eq!(vm_p.status, 0, "NC4a must VM_REJECT (0)");

        // 4b: flip 1 byte in `cert.init_bytes` (offset 12 + prog_len)
        let mut bad_init_cert = case_certs[0].clone();
        let init_off = 12 + forged.corpus[0].prog_bytes.len();
        bad_init_cert[init_off] ^= 0x01;
        let bad_chk_i = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &case_ctxs[0],
            &claim_arena,
            case_claims[0],
            &bad_init_cert,
        )
        .expect("NC4b bad_chk");
        let err_i = seed
            .admit_chk(&bad_chk_i)
            .expect_err("NC4b init_mem substitution must fail");
        assert!(
            matches!(err_i, SeedError::Kernel(-12)),
            "NC4b expected Kernel(-12), got {err_i:?}"
        );
        let vm_i = seed.last_vm().expect("NC4b last_vm");
        assert_eq!(vm_i.status, 0, "NC4b must VM_REJECT (0)");
        println!(
            "NC4 PASS (prog & init_mem substitution rejected): prog={err_p}(vm={}), init={err_i}(vm={})",
            vm_p.status, vm_i.status
        );
    }

    // NC5: missing/tampered Rule 5.4 `ctx`
    {
        let mut bad_ctx = case_ctxs[0].clone();
        bad_ctx[0] = disproof_v2;
        let bad_chk = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &bad_ctx,
            &claim_arena,
            case_claims[0],
            &case_certs[0],
        )
        .expect("NC5 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC5 tampered ctx must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "NC5 expected Kernel(-12), got {err:?}"
        );
        let vm_out = seed.last_vm().expect("NC5 last_vm");
        assert_eq!(vm_out.status, 0, "NC5 must VM_REJECT (0)");
        println!("NC5 PASS (tampered Rule 5.4 ctx rejected): {err}, vm_status={}", vm_out.status);
    }

    // NC6: non-DetWasm claim MUST cleanly return `VM_FALLBACK` (`vm_status = 2`, `-12`)!
    {
        let t_tm = holw_sdk::mk_c_true(&mut claim_arena);
        let b_ty = claim_arena.ty_bool();
        let non_dw_claim = claim_arena.mk_eq_typed(b_ty, t_tm, t_tm);
        let bad_chk = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &case_ctxs[0],
            &claim_arena,
            non_dw_claim,
            &[],
        )
        .expect("NC6 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC6 non-DetWasm must fallback");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "NC6 expected Kernel(-12), got {err:?}"
        );
        let vm_out = seed.last_vm().expect("NC6 last_vm");
        assert_eq!(vm_out.status, 2, "NC6 must VM_FALLBACK (2)");
        println!("NC6 PASS (non-DetWasm Fallback rejected): {err}, vm_status={}", vm_out.status);
    }

    let (live_tip, live_entries) = seed.tip().expect("live tip");
    seed.close().expect("close SeedCore");

    // 8. Cold genesis `holw-seed replay --cas` + `holw-seed has-thm --cas` (all 7 read-only CLI checks in parallel) exit 0!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../core/seed/build/holw-seed");
    let has_thm_targets: Vec<(&str, String)> = std::iter::once(("non_vacuity_disproof", disproof_v2.0))
        .chain(
            forged
                .corpus
                .iter()
                .zip(admitted_v2_hashes.iter())
                .map(|(c, &d)| (c.name, d)),
        )
        .map(|(label, d)| (label, hex128(&d)))
        .collect();
    let replay_stdout = std::thread::scope(|s| {
        let replay_handle = {
            let seed_bin = &seed_bin;
            let v2_cas = &v2_cas;
            s.spawn(move || {
                let replay_out = Command::new(seed_bin)
                    .args(["replay", "--cas"])
                    .arg(v2_cas)
                    .output()
                    .expect("holw-seed replay");
                assert!(
                    replay_out.status.success(),
                    "holw-seed replay failed: {}",
                    String::from_utf8_lossy(&replay_out.stderr)
                );
                String::from_utf8_lossy(&replay_out.stdout).trim().to_string()
            })
        };
        let handles: Vec<_> = has_thm_targets
            .iter()
            .map(|(label, hex_d)| {
                let seed_bin = &seed_bin;
                let v2_cas = &v2_cas;
                s.spawn(move || {
                    let has_out = Command::new(seed_bin)
                        .args(["has-thm", "--cas"])
                        .arg(v2_cas)
                        .arg(hex_d)
                        .output()
                        .expect("holw-seed has-thm");
                    assert!(
                        has_out.status.success(),
                        "holw-seed has-thm failed for {label}"
                    );
                })
            })
            .collect();
        let replay_stdout = replay_handle.join().expect("replay worker panicked");
        for h in handles {
            h.join().expect("has-thm worker panicked");
        }
        replay_stdout
    });
    assert_eq!(
        replay_stdout,
        format!("tip {} entries {}", hex128(&live_tip), live_entries)
    );

    println!(
        "Cold genesis `holw-seed replay --cas` + `has-thm` PASS: {replay_stdout} (total_wall={:.2}s)",
        t_start.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
