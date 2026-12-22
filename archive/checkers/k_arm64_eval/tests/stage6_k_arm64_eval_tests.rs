//! Stage 6 M1 `PR-62` Step 2: Live C99 `core/seed/build/holw-seed` E2E test,
//! `>= 10x` vs `K_0` perf gate, ALL 6+ negative controls, and cold genesis
//! `holw-seed replay --cas` verification for `K_arm64_eval` (`0x303C_xxxx`).

use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use archive_theories::logic::TheoryArena;
use checker_forge::{
    admit_cf_ram_theorems, admit_reflected_hol_theorems, build_v2_chk_blob, build_v2_reg_blob,
    sync_core_to_seed, verify_soundness_template_exact, write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::core::Core;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::v2::{hash_v2_thm_from_legacy, Digest128, ALLOWED_AXIOMS_V2};
use k_arm64_eval::{
    build_k0_direct_holb_v2, find_text_section_bounds, forge_karm64_eval_checker,
    mk_arm64_eval_claim, register_karm64_sigs, Wk6cBlockRec, Wk6cCertSpec,
    CERT_KIND_CONTAINER_ABI, CERT_KIND_CT_TAINT, CERT_KIND_EVAL_TRACE, CERT_KIND_LOWER_SIM,
};
use target_linux_arm64::lower::{
    compile_ct_leaky_binary, compile_durable_store_machine, compile_guarded_div_binary, CtLeakKind,
};
use target_linux_arm64::LinuxArm64Spec;

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr62_karm64_{tag}_{}_{nanos}",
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
fn pr62_k_arm64_eval_live_seed_e2e_perf_and_negative_controls() {
    let t_start = Instant::now();
    let legacy_cas = make_temp_dir("legacy");
    let v2_cas = make_temp_dir("v2");

    // 1. Load & pin-verify `specs/targets/linux_arm64/{isa.hol,syscalls.hol}`
    let spec = LinuxArm64Spec::load_workspace_default().expect("load linux_arm64 spec");
    assert_eq!(spec.isa_rows.len(), 58);
    assert_eq!(spec.syscall_rows.len(), 20);

    // 2. Bootstrap legacy Core + CheckerForgeBundle + ReflectedHol + RAM
    let mut core = Core::open(&legacy_cas).expect("Core::open");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("CheckerForgeBundle::admit");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit_reflected_hol_theorems");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit_cf_ram_theorems");

    let pin_digest_rust = compute_pin_reflect_defgraph(&core).expect("PIN_REFLECT_DEFGRAPH");

    // 3. Forge `K_arm64_eval` (`0x303C_xxxx` theory + non-vacuity disproof + 5 reflected
    //    `C_PROV_HOLW_V2` packages + 4-loop `CheckIR -> ChkISA` + exact `0x07` soundness!)
    let t_forge = Instant::now();
    let forged = forge_karm64_eval_checker(&mut core, &bundle, &rhol, &ram, &spec)
        .expect("forge_karm64_eval_checker");
    let forge_secs = t_forge.elapsed().as_secs_f64();

    let code = &forged.compiled.compiled.code;
    let n_instrs = code.len() / 4;
    let checker_hash = forged.checker_hash;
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

    println!(
        "K_arm64_eval forged in {forge_secs:.2}s: instrs={n_instrs}, loops={}, sig_ctx_bytes={}, checker_hash={}, sound_axioms=0x{:02x}, disproof_axioms=0x{:02x}, legacy_entries={}",
        forged.compiled.compiled.loops.len(),
        forged.pkg_bundle.shared_sig_ctx_prefix.len(),
        hex128(&checker_hash.0),
        sound_obj.used_axioms.0,
        disproof_obj.used_axioms.0,
        core.entries().len()
    );

    // 4. Spawn live C99 `core/seed/build/holw-seed` and sync legacy Core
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

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&sound_thm_legacy)
        .expect("soundness v2 hash");
    assert!(seed.has_thm(&sound_thm_v2.0).expect("has_thm sound"));

    let mut all_records = sync.records;

    // Build shared claim arena + per-case `(ctx_v2, claim_tm, cert_bytes)`
    let mut claim_arena = TheoryArena::new();
    register_karm64_sigs(&mut claim_arena);
    let mut case_ctxs: Vec<Vec<Digest128>> = Vec::with_capacity(forged.corpus.len());
    for (idx, _) in forged.corpus.iter().enumerate() {
        let ctx_v2: Vec<Digest128> = forged.pkg_bundle.ctx_hashes[idx]
            .iter()
            .map(|h| *sync.legacy_to_v2.get(h).expect("ctx thm v2"))
            .collect();
        assert_eq!(ctx_v2.len(), 4, "Rule 5.4 ctx[0..2] + case_thm[3]");
        case_ctxs.push(ctx_v2);
    }

    let mut case_claims = Vec::with_capacity(forged.corpus.len());
    let mut case_certs = Vec::with_capacity(forged.corpus.len());
    for case in &forged.corpus {
        case_claims.push(mk_arm64_eval_claim(&mut claim_arena, case.case_id, true));
        case_certs.push(case.cert_bytes.clone());
    }

    const CHK_FUEL: u64 = 10_000_000;

    // 5. NC1a: 1-byte bytecode tamper on `register_checker` MUST fail (-10)!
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
        .expect("NC1a bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("NC1a: 1-byte bytecode tamper must be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-10)),
            "NC1a expected Kernel(-10), got {err:?}"
        );
        println!("NC1a PASS (1-byte bytecode tamper rejected): {err}");
    }

    // 6. Positive live `SeedCore::register_checker`!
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

    // 7. Positive live `SeedCore::admit_chk` for ALL 5 ARM64 corpus cases!
    let mut admitted_v2_hashes = Vec::with_capacity(forged.corpus.len());
    let mut chk_blobs = Vec::with_capacity(forged.corpus.len());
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
            "Live admit_chk PASS [{idx}] {}: {chk_ms:.3} ms (fuel_used={}, cert={}B, thm={})",
            case.name,
            vm_out.fuel_used,
            case_certs[idx].len(),
            &hex128(&d_admitted)[..24]
        );
        all_records.push((chk_rec, chk_blob.clone()));
        chk_blobs.push(chk_blob);
        admitted_v2_hashes.push(d_admitted);
    }

    // 8. Perf Gate: `K_arm64_eval` (`admit_chk`) MUST beat `K_0` (`admit_holb`) by `>= 10x` on live `SeedCore`!
    {
        let mut k0_holbs = Vec::with_capacity(forged.corpus.len());
        for case in &forged.corpus {
            let (holb_v2, _cl, _a) =
                build_k0_direct_holb_v2(&core, &bundle, &forged.theory, case, &sync.legacy_to_v2)
                    .expect("build_k0_direct_holb_v2");
            k0_holbs.push(holb_v2);
        }

        const BENCH_ITERS: usize = 5;
        // Warmup 1 pass
        for b in &k0_holbs {
            let _ = seed.admit_holb(b).expect("warmup k0");
        }
        for b in &chk_blobs {
            let _ = seed.admit_chk(b).expect("warmup chk");
        }

        let t_k0 = Instant::now();
        for _ in 0..BENCH_ITERS {
            for b in &k0_holbs {
                let _ = seed.admit_holb(b).expect("bench k0");
            }
        }
        let k0_ms = t_k0.elapsed().as_secs_f64() * 1000.0;

        let t_chk = Instant::now();
        for _ in 0..BENCH_ITERS {
            for b in &chk_blobs {
                let _ = seed.admit_chk(b).expect("bench chk");
            }
        }
        let chk_ms = t_chk.elapsed().as_secs_f64() * 1000.0;
        let speedup = k0_ms / chk_ms.max(1e-6);
        println!(
            "Perf Gate (live SeedCore, {BENCH_ITERS}x5 corpus): K_0={k0_ms:.2} ms vs K_arm64_eval={chk_ms:.2} ms => speedup={speedup:.2}x (gate >= 10.0x)"
        );
        assert!(
            speedup >= 10.0,
            "K_arm64_eval speedup {speedup:.2}x < 10.0x gate (K_0={k0_ms:.2}ms, K_arm64_eval={chk_ms:.2}ms)"
        );
    }

    let non_arm64_claim = {
        let t_tm = holw_sdk::mk_c_true(&mut claim_arena);
        let b_ty = claim_arena.ty_bool();
        claim_arena.mk_eq_typed(b_ty, t_tm, t_tm)
    };

    // 9. ALL 6+ Negative Controls live in `SeedCore` (ALL MUST fail closed)!
    let assert_reject = |seed: &mut SeedCore,
                         label: &str,
                         ctx: &[Digest128],
                         claim: holw_core::hol::TermId,
                         cert: &[u8],
                         expected_vm_status: u32| {
        let bad_chk = build_v2_chk_blob(checker_hash, CHK_FUEL, ctx, &claim_arena, claim, cert)
            .expect("build bad_chk");
        let err = seed
            .admit_chk(&bad_chk)
            .expect_err(&format!("{label}: MUST reject"));
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{label}: expected Kernel(-12), got {err:?}"
        );
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(
            vm_out.status, expected_vm_status,
            "{label}: expected vm_status={expected_vm_status}, got {}",
            vm_out.status
        );
        println!("{label} PASS (rejected): {err}, vm_status={}", vm_out.status);
    };

    // NC1b: 1-byte ELF64 image tamper AND 1-byte WK6C cert header tamper -> REJECT
    {
        let mut bad_elf_cert = case_certs[0].clone();
        let elf_off = 32 + 128; // inside ELF64 image
        bad_elf_cert[elf_off] ^= 0x01;
        assert_reject(&mut seed, "NC1b-elf", &case_ctxs[0], case_claims[0], &bad_elf_cert, 0);

        let mut bad_hdr_cert = case_certs[0].clone();
        bad_hdr_cert[20] ^= 0x01; // inside WK6C header
        assert_reject(&mut seed, "NC1b-cert", &case_ctxs[0], case_claims[0], &bad_hdr_cert, 0);
    }

    // NC2a & NC2b: Out-of-subset ARM64 word (`NOP` 0xD503_201F) AND instruction writing `x18` (`MOVZ X18, #1` 0xD280_0032)
    // Patched directly into `.text` (leaving ELF64 valid so Loop 3 decoder catches it!).
    {
        let base_elf = forged.corpus[0].binary.image.bytes.clone();
        let (text_off, text_len) = find_text_section_bounds(&base_elf).expect("text bounds");

        // NC2a: Out-of-subset NOP word
        let mut nop_elf = base_elf.clone();
        nop_elf[text_off..text_off + 4].copy_from_slice(&0xD503_201Fu32.to_le_bytes());
        let (nop_cert, _, _) = (Wk6cCertSpec {
            cert_kind: CERT_KIND_EVAL_TRACE,
            flags: 0,
            img: nop_elf,
            code_start_off: text_off as u32,
            code_len_bytes: text_len as u32,
            blocks: vec![Wk6cBlockRec {
                pc_off: 0,
                len_bytes: text_len as u32,
                ir_block_id: 0,
                exit_tag: 0,
            }],
            init_reg_secret_mask: 0,
            init_stack_secret_mask: 0,
            ct_slice_start_off: 0,
            ct_slice_len_bytes: 0,
        })
        .encode();
        assert_reject(&mut seed, "NC2a-out-of-subset", &case_ctxs[0], case_claims[0], &nop_cert, 0);

        // NC2b: Instruction touching reserved `x18` (`MOVZ X18, #1` = 0xD280_0032)
        let mut x18_elf = base_elf;
        x18_elf[text_off..text_off + 4].copy_from_slice(&0xD280_0032u32.to_le_bytes());
        let (x18_cert, _, _) = (Wk6cCertSpec {
            cert_kind: CERT_KIND_EVAL_TRACE,
            flags: 0,
            img: x18_elf,
            code_start_off: text_off as u32,
            code_len_bytes: text_len as u32,
            blocks: vec![Wk6cBlockRec {
                pc_off: 0,
                len_bytes: text_len as u32,
                ir_block_id: 0,
                exit_tag: 0,
            }],
            init_reg_secret_mask: 0,
            init_stack_secret_mask: 0,
            ct_slice_start_off: 0,
            ct_slice_len_bytes: 0,
        })
        .encode();
        assert_reject(&mut seed, "NC2b-x18-write", &case_ctxs[0], case_claims[0], &x18_cert, 0);
    }

    // NC3: Unguarded `UDIV`/`SDIV` where trap semantics are required -> REJECT!
    {
        let unguarded = compile_guarded_div_binary(&spec, 100, 7, -100, 7, false)
            .expect("compile unguarded udiv/sdiv");
        let (bad_div_cert, _, _) =
            Wk6cCertSpec::from_compiled(&unguarded, CERT_KIND_LOWER_SIM).encode();
        assert_reject(&mut seed, "NC3-unguarded-udiv-sdiv", &case_ctxs[3], case_claims[3], &bad_div_cert, 0);
    }

    // NC4: Secret-dependent `B_COND`, `CBZ`, indexed `LDR`, and `UDIV` -> ALL REJECT!
    for (tag, kind) in [
        ("NC4a-secret-bcond", CtLeakKind::SecretBranchBCond),
        ("NC4b-secret-cbz", CtLeakKind::SecretBranchCbz),
        ("NC4c-secret-ldr", CtLeakKind::SecretIndexedLoad),
        ("NC4d-secret-udiv", CtLeakKind::SecretUdiv),
    ] {
        let leak_bin = compile_ct_leaky_binary(&spec, kind).expect("compile ct leak");
        let (leak_cert, _, _) =
            Wk6cCertSpec::from_compiled(&leak_bin, CERT_KIND_CT_TAINT).encode();
        assert_reject(&mut seed, tag, &case_ctxs[4], case_claims[4], &leak_cert, 0);
    }

    // NC5: Missing `fsync(tmp)` AND missing `fsync(dir)` in `DurableStore` -> BOTH REJECT!
    for (tag, fsync_tmp, fsync_dir) in [
        ("NC5a-missing-fsync-tmp", false, true),
        ("NC5b-missing-fsync-dir", true, false),
    ] {
        let bad_dur = compile_durable_store_machine(
            &spec,
            "/tmp",
            "wrela_nc5.tmp",
            "wrela_nc5.bin",
            b"DATA",
            fsync_tmp,
            fsync_dir,
        )
        .expect("compile bad durable");
        let (bad_dur_cert, _, _) =
            Wk6cCertSpec::from_compiled(&bad_dur, CERT_KIND_CONTAINER_ABI).encode();
        assert_reject(&mut seed, tag, &case_ctxs[2], case_claims[2], &bad_dur_cert, 0);
    }

    // NC6: Missing / tampered Rule 5.4 `ctx[0..2]` -> ALL REJECT!
    {
        for idx in 0..3 {
            let mut bad_ctx = case_ctxs[0].clone();
            bad_ctx[idx] = disproof_v2;
            assert_reject(
                &mut seed,
                &format!("NC6-tampered-ctx{idx}"),
                &bad_ctx,
                case_claims[0],
                &case_certs[0],
                0,
            );
        }
        // Missing ctx (only 2 entries instead of 4)
        assert_reject(
            &mut seed,
            "NC6-missing-ctx2",
            &case_ctxs[0][..2],
            case_claims[0],
            &case_certs[0],
            0,
        );
    }

    // NC7: Non-ARM64 claim (`TRUE = TRUE`, empty cert) -> `VM_FALLBACK` (`vm_status = 2`)!
    assert_reject(&mut seed, "NC7-non-arm64-fallback", &case_ctxs[0], non_arm64_claim, &[], 2);

    let (live_tip, live_entries) = seed.tip().expect("live tip");
    seed.close().expect("close SeedCore");

    // 10. Cold genesis `core/seed/build/holw-seed replay --cas` + `has-thm --cas` exit 0!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../core/seed/build/holw-seed");

    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas"])
        .arg(&v2_cas)
        .output()
        .expect("holw-seed replay");
    assert!(
        replay_out.status.success(),
        "holw-seed replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout).trim().to_string();
    assert_eq!(
        replay_stdout,
        format!("tip {} entries {}", hex128(&live_tip), live_entries)
    );

    for (label, d) in std::iter::once(("non_vacuity_disproof", disproof_v2.0)).chain(
        forged
            .corpus
            .iter()
            .zip(admitted_v2_hashes.iter())
            .map(|(c, &d)| (c.name, d)),
    ) {
        let has_out = Command::new(&seed_bin)
            .args(["has-thm", "--cas"])
            .arg(&v2_cas)
            .arg(hex128(&d))
            .output()
            .expect("holw-seed has-thm");
        assert!(
            has_out.status.success(),
            "holw-seed has-thm failed for {label}"
        );
    }

    println!(
        "Cold genesis `holw-seed replay --cas` + `has-thm` PASS: {replay_stdout} (total_wall={:.2}s)",
        t_start.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
