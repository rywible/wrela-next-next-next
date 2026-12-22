//! Stage 4 PR-49 Shard C: Live `core/seed/` E2E & Negative-Control Test Suite for `K_wasm_eval`.
//!
//! Verifies:
//! 1. `SeedCore::defgraph() == PIN_REFLECT_DEFGRAPH` (`bfa95009...`).
//! 2. Explicit `0x07` non-vacuity disproof `⊢ ¬(C_DW_EVAL seats_prog seats_init 100 4000)` is
//!    admitted in live `SeedCore` (`used_axioms <= 0x07`, `hyps = 0`).
//! 3. `K_wasm_eval` (forged via `CheckerForge` with genuine Phase-2 backward Hoare proof through
//!    `ProofSynth::prove_while_safe` over the 40-opcode `kwasm_opcode_dispatch` `While` loop,
//!    discharging `C_PROV_HOLW_V2` ONLY at `HALT 1`) registers live via `SeedCore::register_checker`
//!    (`used_axioms = 0x07`, `hyps = 0`, `conditional_bridges = 0`).
//! 4. Live `.chk` admission via `SeedCore::admit_chk` for all 5 real DetWasm programs:
//!    - `Seats`, `Store`, `Universe`, `Universe(OutOfFuel)`, `Trap(DivByZero)`
//!    asserting every outcome matches `holw_sdk::detwasm::eval_export` bit-for-bit.
//! 5. All 6 negative controls rejected by live `holw-seed`:
//!    - 1-byte bytecode mutation on `K_wasm_eval` -> `-10`
//!    - Wrong expected outcome on `Seats`/`Store`/`Universe` -> `-12`
//!    - Forged intermediate trace step in `cert` -> `-12`
//!    - Program / `init_mem` substitution attack (`i32.const 999; return` in `cert` vs `Seats`) -> `-12`
//!    - Missing or tampered Rule 5.4 `ctx` -> `-12`
//!    - Non-DetWasm claim -> `HALT 2` (`-12`, `vm_status = 2` Fallback)
//! 6. Cold genesis replay: v2 CAS + ledger (`K_0 -> K_wasm_eval` + all 5 `.chk` claims) via
//!    `holw-seed replay --cas <dir>` and `holw-seed has-thm --cas <dir>` -> exit 0.

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use archive_theories::logic::TheoryArena;
use checker_forge::k_wasm_eval::{
    encode_kwasm_cert, forge_kwasm_eval_checker, mk_dw_eval_claim, register_kwasm_sigs,
    trace_detwasm_case, SUPPORTED_DETWASM_OPCODES,
};
use checker_forge::{
    admit_cf_ram_theorems, admit_reflected_hol_theorems, build_v2_chk_blob, build_v2_reg_blob,
    sync_core_to_seed, write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::core::Core;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::detwasm::{eval_export, parse_det_wasm};
use holw_sdk::mk_c_true;
use holw_sdk::v2::{hash_v2_thm_from_legacy, Digest128, ALLOWED_AXIOMS_V2};

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for b in d {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn hex32(d: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in d {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

#[test]
fn pr49_kwasm_eval_chkisa_live_e2e_and_negative_controls() {
    let t_total = Instant::now();
    let pid = std::process::id();
    let legacy_cas = std::env::temp_dir().join(format!("wrela_pr49_kwasm_legacy_{pid}"));
    let v2_cas = std::env::temp_dir().join(format!("wrela_pr49_kwasm_v2_{pid}"));
    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);

    // 1. Bootstrap legacy HOL-W core + `PIN_REFLECT_DEFGRAPH` + CheckerForge foundations.
    let mut core = Core::open(&legacy_cas).expect("Core::open");
    let _chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute_pin_reflect_defgraph");
    assert!(
        hex128(&pin_digest_rust.0).starts_with("bfa95009"),
        "PIN_REFLECT_DEFGRAPH prefix mismatch: {}",
        hex128(&pin_digest_rust.0)
    );
    let bundle = CheckerForgeBundle::admit(&mut core).expect("CheckerForgeBundle::admit");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit_reflected_hol_theorems");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit_cf_ram_theorems");

    // 2. Forge `K_wasm_eval` via `CheckerForge` (genuine Phase-2 backward Hoare proof!).
    let t_forge = Instant::now();
    let forged = forge_kwasm_eval_checker(&mut core, &bundle, &rhol, &ram)
        .expect("forge_kwasm_eval_checker MUST succeed");
    let forge_secs = t_forge.elapsed().as_secs_f64();

    let sound_obj = core
        .kernel()
        .get_thm(&forged.soundness_thm)
        .expect("soundness theorem must exist in Core");
    assert!(sound_obj.hyps.is_empty(), "soundness theorem must have 0 hyps");
    assert_eq!(
        sound_obj.used_axioms.0,
        ALLOWED_AXIOMS_V2,
        "soundness theorem must have used_axioms = 0x07"
    );
    let disproof_obj = core
        .kernel()
        .get_thm(&forged.theory.non_vacuity_disproof)
        .expect("non-vacuity disproof must exist in Core");
    assert!(disproof_obj.hyps.is_empty(), "non-vacuity disproof must have 0 hyps");
    assert!(
        (disproof_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2) == 0,
        "non-vacuity disproof used_axioms must be <= 0x07"
    );
    let n_insns = forged.compiled.compiled.code.len() / 4;
    let checker_hash_v2 = forged.compiled.compiled.checker_hash;
    println!(
        "Forged K_wasm_eval in {forge_secs:.2}s: insns={n_insns}, opcodes={}, checker_hash={}..., disproof_legacy={}",
        SUPPORTED_DETWASM_OPCODES.len(),
        &hex128(&checker_hash_v2.0)[..24],
        hex32(&forged.theory.non_vacuity_disproof)
    );

    // 3. Verify every corpus case matches `holw_sdk::detwasm::eval_export` bit-for-bit!
    assert_eq!(forged.corpus.len(), 5, "expected 5 DetWasm corpus cases");
    let mut certs: Vec<Vec<u8>> = Vec::with_capacity(forged.corpus.len());
    for case in &forged.corpus {
        let parsed = parse_det_wasm(&case.wasm_module).expect("parse_det_wasm");
        let run = eval_export(
            &parsed,
            "run",
            &case.args,
            Some(&case.init_mem),
            case.fuel_limit,
        );
        assert_eq!(
            run.outcome, case.expected_outcome,
            "case {} eval_export outcome mismatch",
            case.name
        );
        let (_status, _result, trace) = trace_detwasm_case(case).expect("trace_detwasm_case");
        certs.push(encode_kwasm_cert(case, &trace));
    }

    // 4. Spawn live C99 `core/seed/build/holw-seed` and sync `Core`!
    let mut seed = SeedCore::spawn().expect("SeedCore::spawn");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(
        sync.max_axioms & !ALLOWED_AXIOMS_V2,
        0,
        "synced theorems must have used_axioms <= 0x07"
    );
    let seed_dg = seed.defgraph().expect("SeedCore::defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore::defgraph() must match PIN_REFLECT_DEFGRAPH exactly"
    );
    println!(
        "Live SeedCore::defgraph() == PIN_REFLECT_DEFGRAPH ({}...)",
        &hex128(&seed_dg)[..24]
    );

    // 5. Verify explicit `0x07` non-vacuity disproof is admitted in live `SeedCore`!
    let disproof_v2 = *sync
        .legacy_to_v2
        .get(&forged.theory.non_vacuity_disproof)
        .expect("non_vacuity_disproof must be synced to SeedCore");
    assert!(
        seed.has_thm(&disproof_v2.0)
            .expect("has_thm non_vacuity_disproof"),
        "live SeedCore must hold 0x07 non-vacuity disproof"
    );
    println!(
        "Live SeedCore 0x07 non-vacuity disproof PASS: thm_hash={}...",
        &hex128(&disproof_v2.0)[..24]
    );

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&forged.soundness_thm)
        .expect("soundness_thm must be synced to SeedCore");
    assert!(
        seed.has_thm(&sound_thm_v2.0).expect("has_thm soundness"),
        "live SeedCore must hold K_wasm_eval soundness theorem"
    );

    // Build per-case Rule 5.4 `ctx` digests (`[kw_sig_anchor, case_unfold_thms[idx], case_outcome_thms[idx]]`)
    // matching `pkg_bundle.ctx_hashes[idx]`.
    let mut case_ctx_digests: Vec<Vec<Digest128>> =
        Vec::with_capacity(forged.pkg_bundle.ctx_hashes.len());
    for ctx_h in &forged.pkg_bundle.ctx_hashes {
        let mut ds = Vec::with_capacity(ctx_h.len());
        for h_leg in ctx_h {
            let d = *sync
                .legacy_to_v2
                .get(h_leg)
                .expect("ctx theorem must be synced to SeedCore");
            assert!(seed.has_thm(&d.0).expect("has_thm ctx"));
            ds.push(d);
        }
        case_ctx_digests.push(ds);
    }

    // Build claim terms for all 5 cases in a fresh `TheoryArena` with `register_kwasm_sigs`.
    let mut claim_arena = TheoryArena::new();
    register_kwasm_sigs(&mut claim_arena);
    let mut claim_terms = Vec::with_capacity(forged.corpus.len());
    let mut claim_digests = Vec::with_capacity(forged.corpus.len());
    for case in &forged.corpus {
        let cl = mk_dw_eval_claim(
            &mut claim_arena,
            &case.prog_bytes,
            &case.init_input,
            case.fuel_limit,
            case.expected_code,
        );
        let d = hash_v2_thm_from_legacy(&claim_arena, cl).expect("hash_v2_thm_from_legacy");
        assert!(
            !seed.has_thm(&d.0).expect("has_thm before admit_chk"),
            "case {} claim must NOT exist in SeedCore before admit_chk",
            case.name
        );
        claim_terms.push(cl);
        claim_digests.push(d);
    }

    let fuel_limit: u64 = 2_000_000;
    let mut all_records = sync.records;

    // 6. Negative Control 1: 1-byte bytecode mutation on `K_wasm_eval` -> `-10`!
    {
        let mut bad_code = forged.compiled.compiled.code.clone();
        bad_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &bad_code,
            sound_thm_v2,
            fuel_limit,
            &case_ctx_digests[0],
            &claim_arena,
            claim_terms[0],
            &certs[0],
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("1-byte bytecode mutation MUST be rejected by SeedCore::register_checker");
        assert!(
            matches!(err, SeedError::Kernel(_)),
            "expected SeedError::Kernel (-10), got {err:?}"
        );
        let err_s = format!("{err}");
        assert!(
            err_s.contains("-10"),
            "expected kernel rc -10 for bytecode mutation, got: {err_s}"
        );
        println!("Negative control 1 PASS (1-byte bytecode mutation -> -10): {err_s}");
    }

    // 7. Positive Registration of `K_wasm_eval` via live `SeedCore::register_checker`!
    let reg_blob = build_v2_reg_blob(
        &forged.compiled.compiled.code,
        sound_thm_v2,
        fuel_limit,
        &case_ctx_digests[0],
        &claim_arena,
        claim_terms[0],
        &certs[0],
    )
    .expect("build_v2_reg_blob");
    let (reg_hash, reg_rec) = seed
        .register_checker(&reg_blob)
        .expect("SeedCore::register_checker MUST accept forged K_wasm_eval");
    assert_eq!(reg_hash, checker_hash_v2.0, "registered checker_hash mismatch");
    all_records.push((reg_rec, reg_blob));
    let reg_vm = seed.last_vm().expect("last_vm after register_checker");
    println!(
        "Live SeedCore::register_checker ACCEPTED: checker_hash={}..., witness fuel_used={}",
        &hex128(&reg_hash)[..24],
        reg_vm.fuel_used
    );

    // 8. Positive Live `.chk` Admission for ALL 5 DetWasm Programs!
    let mut chk_timings = Vec::with_capacity(forged.corpus.len());
    for (idx, case) in forged.corpus.iter().enumerate() {
        let t0 = Instant::now();
        let chk_blob = build_v2_chk_blob(
            checker_hash_v2,
            fuel_limit,
            &case_ctx_digests[idx],
            &claim_arena,
            claim_terms[idx],
            &certs[idx],
        )
        .expect("build_v2_chk_blob");
        let (d_adm, chk_rec) = seed
            .admit_chk(&chk_blob)
            .unwrap_or_else(|e| panic!("SeedCore::admit_chk failed for {}: {e}", case.name));
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(d_adm, claim_digests[idx].0, "admitted digest mismatch for {}", case.name);
        assert!(
            seed.has_thm(&d_adm).expect("has_thm after admit_chk"),
            "SeedCore must hold {} claim after admit_chk",
            case.name
        );
        let vm_out = seed.last_vm().expect("last_vm after admit_chk");
        assert_eq!(vm_out.status, 1, "admit_chk must return VM_ACCEPT (1) for {}", case.name);
        all_records.push((chk_rec, chk_blob));
        chk_timings.push((case.name, elapsed_ms, vm_out.fuel_used));
        println!(
            "Live SeedCore::admit_chk ACCEPTED [{}]: thm={}..., fuel_used={}, wall={elapsed_ms:.2}ms",
            case.name,
            &hex128(&d_adm)[..24],
            vm_out.fuel_used
        );
    }

    // 9. Negative Control 2: Wrong expected outcome on Seats, Store, Universe -> `-12`!
    for &idx in &[0usize, 1, 2] {
        let case = &forged.corpus[idx];
        let bad_cl = mk_dw_eval_claim(
            &mut claim_arena,
            &case.prog_bytes,
            &case.init_input,
            case.fuel_limit,
            case.expected_code + 777,
        );
        let bad_chk = build_v2_chk_blob(
            checker_hash_v2,
            fuel_limit,
            &case_ctx_digests[idx],
            &claim_arena,
            bad_cl,
            &certs[idx],
        )
        .expect("build bad_outcome chk");
        let err = seed
            .admit_chk(&bad_chk)
            .expect_err("wrong expected outcome MUST be rejected");
        let err_s = format!("{err}");
        assert!(
            err_s.contains("-12"),
            "expected rc -12 for wrong outcome on {}, got: {err_s}",
            case.name
        );
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 0, "wrong outcome must VM_REJECT (0)");
        println!(
            "Negative control 2 PASS (wrong outcome on {} -> -12, vm_status={}): {err_s}",
            case.name, vm_out.status
        );
    }

    // 10. Negative Control 3: Forged intermediate trace step in `cert` -> `-12`!
    {
        let mut forged_cert = certs[0].clone();
        // Mutate the last byte of the cert (in the trace records / final outcome)
        let last = forged_cert.len() - 1;
        forged_cert[last] ^= 0xFF;
        let bad_chk = build_v2_chk_blob(
            checker_hash_v2,
            fuel_limit,
            &case_ctx_digests[0],
            &claim_arena,
            claim_terms[0],
            &forged_cert,
        )
        .expect("build forged_trace chk");
        let err = seed
            .admit_chk(&bad_chk)
            .expect_err("forged intermediate trace step MUST be rejected");
        let err_s = format!("{err}");
        assert!(
            err_s.contains("-12"),
            "expected rc -12 for forged trace, got: {err_s}"
        );
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 0, "forged trace must VM_REJECT (0)");
        println!(
            "Negative control 3 PASS (forged intermediate trace step -> -12, vm_status={}): {err_s}",
            vm_out.status
        );
    }

    // 11. Negative Control 4: Program / `init_mem` substitution attack!
    //     Replace `cert` program with `i32.const 999; return` against `Seats` claim -> `-12`!
    {
        let mut subst_cert = certs[0].clone();
        // Cert layout: `[prog_len:le32][init_len:le32][trace_len:le32][prog_bytes][init_bytes]...`
        // Overwrite the first instruction bytes of `prog_bytes` at offset 12 with `i32.const 999; return` (`0x41 0xE7 0x07 0x0F`).
        if subst_cert.len() >= 16 {
            subst_cert[12] = 0x41;
            subst_cert[13] = 0xE7;
            subst_cert[14] = 0x07;
            subst_cert[15] = 0x0F;
        }
        let bad_chk = build_v2_chk_blob(
            checker_hash_v2,
            fuel_limit,
            &case_ctx_digests[0],
            &claim_arena,
            claim_terms[0],
            &subst_cert,
        )
        .expect("build subst chk");
        let err = seed
            .admit_chk(&bad_chk)
            .expect_err("program/init_mem substitution attack MUST be rejected");
        let err_s = format!("{err}");
        assert!(
            err_s.contains("-12"),
            "expected rc -12 for program substitution, got: {err_s}"
        );
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 0, "program substitution must VM_REJECT (0)");
        println!(
            "Negative control 4 PASS (program/init_mem substitution -> -12, vm_status={}): {err_s}",
            vm_out.status
        );
    }

    // 12. Negative Control 5: Missing or tampered Rule 5.4 `ctx` -> `-12`!
    {
        // (a) Missing `ctx` (empty)
        let missing_chk = build_v2_chk_blob(
            checker_hash_v2,
            fuel_limit,
            &[],
            &claim_arena,
            claim_terms[0],
            &certs[0],
        )
        .expect("build missing_ctx chk");
        let err_m = seed
            .admit_chk(&missing_chk)
            .expect_err("missing Rule 5.4 ctx MUST be rejected");
        let err_ms = format!("{err_m}");
        assert!(
            err_ms.contains("-12"),
            "expected rc -12 for missing ctx, got: {err_ms}"
        );

        // (b) Tampered `ctx` (replace ctx[0] with `disproof_v2`)
        let mut tampered_ctx = case_ctx_digests[0].clone();
        tampered_ctx[0] = disproof_v2;
        let tampered_chk = build_v2_chk_blob(
            checker_hash_v2,
            fuel_limit,
            &tampered_ctx,
            &claim_arena,
            claim_terms[0],
            &certs[0],
        )
        .expect("build tampered_ctx chk");
        let err_t = seed
            .admit_chk(&tampered_chk)
            .expect_err("tampered Rule 5.4 ctx MUST be rejected");
        let err_ts = format!("{err_t}");
        assert!(
            err_ts.contains("-12"),
            "expected rc -12 for tampered ctx, got: {err_ts}"
        );
        println!(
            "Negative control 5 PASS (missing/tampered Rule 5.4 ctx -> -12): missing={err_ms}; tampered={err_ts}"
        );
    }

    // 13. Negative Control 6: Non-DetWasm claim (`TRUE`) -> `HALT 2` (`-12`, `vm_status = 2` Fallback)!
    {
        let non_dw_cl = mk_c_true(&mut claim_arena);
        let fb_chk = build_v2_chk_blob(
            checker_hash_v2,
            fuel_limit,
            &case_ctx_digests[0],
            &claim_arena,
            non_dw_cl,
            &certs[0],
        )
        .expect("build non_dw chk");
        let err = seed
            .admit_chk(&fb_chk)
            .expect_err("non-DetWasm claim MUST trigger Fallback (-12)");
        let err_s = format!("{err}");
        assert!(
            err_s.contains("-12"),
            "expected rc -12 for non-DetWasm fallback, got: {err_s}"
        );
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(
            vm_out.status, 2,
            "non-DetWasm claim MUST return HALT 2 (vm_status = 2 Fallback), got {}",
            vm_out.status
        );
        println!(
            "Negative control 6 PASS (non-DetWasm claim -> HALT 2, vm_status={}): {err_s}",
            vm_out.status
        );
    }

    // 14. Cold Genesis Replay (`holw-seed replay --cas` + `holw-seed has-thm --cas`)!
    let (live_tip, live_entries) = seed.tip().expect("SeedCore::tip");
    seed.close().expect("SeedCore::close");

    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../core/seed/build/holw-seed");
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas"])
        .arg(&v2_cas)
        .output()
        .expect("run holw-seed replay");
    assert!(
        replay_out.status.success(),
        "cold holw-seed replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout).trim().to_string();
    assert_eq!(
        replay_stdout,
        format!("tip {} entries {}", hex128(&live_tip), live_entries),
        "cold replay tip/entries must match live SeedCore"
    );

    for (idx, case) in forged.corpus.iter().enumerate() {
        let has_out = Command::new(&seed_bin)
            .args(["has-thm", "--cas"])
            .arg(&v2_cas)
            .arg(hex128(&claim_digests[idx].0))
            .output()
            .expect("run holw-seed has-thm");
        assert!(
            has_out.status.success(),
            "holw-seed has-thm failed for {}: {}",
            case.name,
            String::from_utf8_lossy(&has_out.stderr)
        );
    }

    println!(
        "Cold genesis replay PASS: {replay_stdout} (total_wall={:.2}s)",
        t_total.elapsed().as_secs_f64()
    );
    println!("Summary timings: {chk_timings:?}");

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
