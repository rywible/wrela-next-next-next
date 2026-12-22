//! Stage 6 M1 `PR-61` Step 2: Live C99 `SeedCore` E2E test, `>= 10x` `K_0` vs `K_x86_64_eval`
//! benchmark, all mandatory negative controls, and cold genesis `holw-seed replay --cas`!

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
use k_x86_64_eval::forge_kx86_64_eval_checker;
use k_x86_64_eval::theory::{build_k0_claim_v2_holb, mk_x64_claim, register_kx64_sigs};
use k_x86_64_eval::wk6c::{
    Wk6cCert, CERT_KIND_CONTAINER_ABI, CERT_KIND_CT_TAINT, WK6C_HEADER_LEN,
};
use target_linux_x86_64::elf::{validate_elf64, PF_R, PF_W, PF_X};
use target_linux_x86_64::isa::Reg;
use target_linux_x86_64::machines::{
    build_durable_store_elf64_variant, build_leaky_branch_elf64, build_leaky_div_elf64,
    build_leaky_load_elf64, DurableProtocolConfig,
};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr61_kx64_{tag}_{}_{nanos}",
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
fn pr61_k_x86_64_eval_live_seed_e2e_perf_and_negative_controls() {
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

    // 2. Forge K_x86_64_eval (0x303B theory + 0x07 non-vacuity disproof + 4 WK6C reflected pkgs +
    //    CheckIR -> ChkISA checker + exact 0x07 soundness_template(&code)!)
    let t_forge = Instant::now();
    let forged =
        forge_kx86_64_eval_checker(&mut core, &bundle, &rhol, &ram).expect("forge_kx86_64_eval");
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

    let disproof_legacy = forged.theory.non_vacuity_disproof;
    let disproof_obj = core
        .kernel()
        .get_thm(&disproof_legacy)
        .expect("non-vacuity disproof");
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
        "K_x86_64_eval forged in {forge_secs:.2}s: instrs={n_instrs}, sig_ctx_bytes={}, checker_hash={}, sound_axioms=0x{:02x}, disproof_axioms=0x{:02x}, legacy_entries={}",
        forged.pkgs.sig_ctx_prefix.len(),
        &hex128(&checker_hash.0)[..32],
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
        .expect("disproof v2 hash");
    assert!(
        seed.has_thm(&disproof_v2.0).expect("has_thm disproof"),
        "SeedCore must hold 0x07 non-vacuity disproof"
    );

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&sound_thm_legacy)
        .expect("soundness v2 hash");
    assert!(seed.has_thm(&sound_thm_v2.0).expect("has_thm sound"));

    let case_ctxs: Vec<Vec<Digest128>> = forged
        .pkgs
        .ctx_hashes
        .iter()
        .map(|hs| {
            hs.iter()
                .map(|h| *sync.legacy_to_v2.get(h).expect("ctx thm v2"))
                .collect()
        })
        .collect();

    let mut claim_arena = TheoryArena::new();
    register_kx64_sigs(&mut claim_arena);
    let mut case_claims = Vec::with_capacity(forged.corpus.len());
    let mut case_certs = Vec::with_capacity(forged.corpus.len());
    for case in &forged.corpus {
        let cl = mk_x64_claim(
            &mut claim_arena,
            case.cert_kind,
            case.img_len,
            case.img_hash & 0xFFFF,
            case.expected_fold,
        );
        // Verify none of the 4 claims are pre-admitted in SeedCore!
        let d_pre = hash_v2_thm_from_legacy(&claim_arena, cl).expect("hash claim");
        assert!(
            !seed.has_thm(&d_pre.0).expect("has_thm pre"),
            "case {} must NOT be pre-admitted before admit_chk!",
            case.name
        );
        case_claims.push(cl);
        case_certs.push(case.cert.encode());
    }

    const CHK_FUEL: u64 = 10_000_000;

    // 4. Negative Control 1: 1-byte tampered ChkISA bytecode on `register_checker` -> Kernel(-10)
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
            "NC1 expected Kernel(-10), got {err:?}"
        );
        println!("NC1 PASS (1-byte ChkISA bytecode tamper rejected): {err}");
    }

    // 5. Positive live `SeedCore::register_checker`
    let mut all_records = sync.records.clone();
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

    // 6. Positive live `SeedCore::admit_chk` for ALL 4 canonical cases + `K_0` vs `K_x86_64_eval` benchmark!
    let mut admitted_v2_hashes = Vec::with_capacity(forged.corpus.len());
    let mut chk_total_secs = 0.0f64;
    let mut k0_total_secs = 0.0f64;

    // Spawn a second fresh `SeedCore` synced to identical prerequisite state for clean `K_0` timing!
    let mut seed_k0 = SeedCore::spawn().expect("spawn seed_k0");
    for (_, blob) in &sync.records {
        let _ = seed_k0.admit_holb(blob).expect("seed_k0 replay prereq");
    }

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
        let chk_secs = t_chk.elapsed().as_secs_f64();
        chk_total_secs += chk_secs;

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

        // Standalone K_0 proof timed live on `seed_k0` admitting the EXACT SAME `Digest128`!
        let (k0_blob, k0_ops) =
            build_k0_claim_v2_holb(&core, &bundle, &forged.theory, case, &sync.legacy_to_v2)
                .expect("build_k0_claim_v2_holb");
        let t_k0 = Instant::now();
        let (d_k0, _) = seed_k0.admit_holb(&k0_blob).expect("seed_k0 admit_holb");
        let k0_secs = t_k0.elapsed().as_secs_f64();
        k0_total_secs += k0_secs;
        assert_eq!(
            d_k0, d_admitted,
            "K_0 and K_x86_64_eval must admit identical theorem Digest128"
        );

        let ratio = k0_secs / chk_secs.max(1e-9);
        println!(
            "Live admit_chk PASS [{idx}] {} (kind={}): K_x86_64_eval={:.3}ms (fuel={}) vs K_0={:.3}ms ({k0_ops} ops, {}B) -> {:.1}x speedup (cert={}B, thm={})",
            case.name,
            case.cert_kind,
            chk_secs * 1000.0,
            vm_out.fuel_used,
            k0_secs * 1000.0,
            k0_blob.len(),
            ratio,
            case_certs[idx].len(),
            &hex128(&d_admitted)[..24]
        );
        all_records.push((chk_rec, chk_blob));
        admitted_v2_hashes.push(d_admitted);
    }
    seed_k0.close().expect("close seed_k0");

    let overall_speedup = k0_total_secs / chk_total_secs.max(1e-9);
    println!(
        "PERF GATE: total K_0={:.3}ms vs K_x86_64_eval={:.3}ms -> speedup={overall_speedup:.1}x (required >= 10.0x)",
        k0_total_secs * 1000.0,
        chk_total_secs * 1000.0
    );
    assert!(
        overall_speedup >= 10.0,
        "K_x86_64_eval speedup {overall_speedup:.2}x must be >= 10.0x vs K_0!"
    );

    // 7. Mandatory Negative Controls (ALL MUST fail closed with `SeedError::Kernel(-12)`!)
    // NC2: 1-byte tampered ELF64 / WK6C cert -> VM_REJECT (0)
    {
        let mut bad_cert = case_certs[0].clone();
        bad_cert[WK6C_HEADER_LEN + 64] ^= 0x01;
        let bad_chk = build_v2_chk_blob(
            checker_hash, CHK_FUEL, &case_ctxs[0], &claim_arena, case_claims[0], &bad_cert,
        )
        .expect("NC2 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC2 must fail");
        assert!(matches!(err, SeedError::Kernel(-12)));
        let vm = seed.last_vm().expect("NC2 last_vm");
        assert_eq!(vm.status, 0, "NC2 must VM_REJECT (0)");
        println!("NC2 PASS (1-byte ELF64/cert tamper rejected): {err}, vm_status={}", vm.status);
    }

    // NC3: Out-of-subset x86_64 opcode (AVX VZEROUPPER `0xC5 0xF8 0x77`) patched into `.text`
    //      with recomputed FNV-1a checksum so it reaches the single-pass 58-op decoder! -> VM_REJECT (0)
    {
        let mut bad_img = forged.corpus[0].elf.bytes.clone();
        let layout = validate_elf64(&bad_img).expect("layout");
        bad_img[layout.text_off] = 0xC5;
        bad_img[layout.text_off + 1] = 0xF8;
        bad_img[layout.text_off + 2] = 0x77;
        let bad_cert = Wk6cCert::from_raw_parts(
            bad_img,
            forged.corpus[0].cert_kind,
            &forged.corpus[0].cert.block_map[8..],
            0,
        )
        .encode();
        let bad_chk = build_v2_chk_blob(
            checker_hash, CHK_FUEL, &case_ctxs[0], &claim_arena, case_claims[0], &bad_cert,
        )
        .expect("NC3 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC3 out-of-subset opcode must fail");
        assert!(matches!(err, SeedError::Kernel(-12)));
        let vm = seed.last_vm().expect("NC3 last_vm");
        assert_eq!(vm.status, 0, "NC3 must VM_REJECT (0)");
        println!("NC3 PASS (out-of-subset AVX opcode 0xC5 rejected by 58-op decoder): {err}, vm_status={}", vm.status);
    }

    // NC4: Secret-dependent Jcc, secret-indexed LOAD, and secret DIV (`cert_kind=3`, secret RDI) -> ALL 3 VM_REJECT (0)
    {
        let secret_rdi_mask = 1u32 << (Reg::Rdi as u32);
        for (label, built) in [
            ("secret_jcc", build_leaky_branch_elf64().expect("leaky branch")),
            ("secret_load", build_leaky_load_elf64().expect("leaky load")),
            ("secret_div", build_leaky_div_elf64().expect("leaky div")),
        ] {
            let bad_cert = Wk6cCert::from_elf64(&built.bytes, CERT_KIND_CT_TAINT, secret_rdi_mask)
                .expect("leaky cert")
                .encode();
            let bad_chk = build_v2_chk_blob(
                checker_hash, CHK_FUEL, &case_ctxs[2], &claim_arena, case_claims[2], &bad_cert,
            )
            .expect("NC4 bad_chk");
            let err = seed.admit_chk(&bad_chk).expect_err(&format!("NC4 {label} must fail"));
            assert!(matches!(err, SeedError::Kernel(-12)));
            let vm = seed.last_vm().expect("NC4 last_vm");
            assert_eq!(vm.status, 0, "NC4 {label} must VM_REJECT (0)");
            println!("NC4 PASS ({label} rejected by CT_TAINT fixpoint): {err}, vm_status={}", vm.status);
        }
    }

    // NC5: Missing `fsync(dir)` and missing `fsync(tmp)` in DurableStore (`cert_kind=4`) -> BOTH VM_REJECT (0)
    {
        for (label, cfg) in [
            (
                "missing_fsync_dir",
                DurableProtocolConfig {
                    include_fsync_tmp: true,
                    include_fsync_dir: false,
                },
            ),
            (
                "missing_fsync_tmp",
                DurableProtocolConfig {
                    include_fsync_tmp: false,
                    include_fsync_dir: true,
                },
            ),
        ] {
            let built = build_durable_store_elf64_variant(b"stage6-durable", cfg)
                .expect("dur variant");
            let bad_cert = Wk6cCert::from_elf64(&built.bytes, CERT_KIND_CONTAINER_ABI, 0)
                .expect("dur cert")
                .encode();
            let bad_chk = build_v2_chk_blob(
                checker_hash, CHK_FUEL, &case_ctxs[3], &claim_arena, case_claims[3], &bad_cert,
            )
            .expect("NC5 bad_chk");
            let err = seed.admit_chk(&bad_chk).expect_err(&format!("NC5 {label} must fail"));
            assert!(matches!(err, SeedError::Kernel(-12)));
            let vm = seed.last_vm().expect("NC5 last_vm");
            assert_eq!(vm.status, 0, "NC5 {label} must VM_REJECT (0)");
            println!("NC5 PASS ({label} rejected by PosixDisk durability automaton): {err}, vm_status={}", vm.status);
        }
    }

    // NC6: Tampered Rule 5.4 `ctx[0..2]` -> VM_REJECT (0)
    {
        let mut bad_ctx = case_ctxs[0].clone();
        bad_ctx[0] = disproof_v2;
        let bad_chk = build_v2_chk_blob(
            checker_hash, CHK_FUEL, &bad_ctx, &claim_arena, case_claims[0], &case_certs[0],
        )
        .expect("NC6 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC6 tampered ctx must fail");
        assert!(matches!(err, SeedError::Kernel(-12)));
        let vm = seed.last_vm().expect("NC6 last_vm");
        assert_eq!(vm.status, 0, "NC6 must VM_REJECT (0)");
        println!("NC6 PASS (tampered Rule 5.4 ctx rejected): {err}, vm_status={}", vm.status);
    }

    // NC7: W^X violation (`PF_W | PF_X` on `.text` Phdr) + executable `PT_GNU_STACK` -> VM_REJECT (0)
    {
        let mut wx_img = forged.corpus[0].elf.bytes.clone();
        // Phdr 1 (`.text` RX) starts at offset 64 + 56 = 120; p_flags is at +4 (offset 124).
        let wx_flags = (PF_R | PF_W | PF_X).to_le_bytes();
        wx_img[124..128].copy_from_slice(&wx_flags);
        let bad_cert = Wk6cCert::from_raw_parts(
            wx_img,
            forged.corpus[0].cert_kind,
            &forged.corpus[0].cert.block_map[8..],
            0,
        )
        .encode();
        let bad_chk = build_v2_chk_blob(
            checker_hash, CHK_FUEL, &case_ctxs[0], &claim_arena, case_claims[0], &bad_cert,
        )
        .expect("NC7 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC7 W^X violation must fail");
        assert!(matches!(err, SeedError::Kernel(-12)));
        let vm = seed.last_vm().expect("NC7 last_vm");
        assert_eq!(vm.status, 0, "NC7 must VM_REJECT (0)");
        println!("NC7 PASS (W^X violation rejected by ELF64 validator): {err}, vm_status={}", vm.status);
    }

    // NC8: Non-x86_64 claim with empty cert -> VM_FALLBACK (2)
    {
        let t_tm = holw_sdk::mk_c_true(&mut claim_arena);
        let b_ty = claim_arena.ty_bool();
        let non_x64_claim = claim_arena.mk_eq_typed(b_ty, t_tm, t_tm);
        let bad_chk = build_v2_chk_blob(
            checker_hash, CHK_FUEL, &case_ctxs[0], &claim_arena, non_x64_claim, &[],
        )
        .expect("NC8 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC8 empty cert must fallback");
        assert!(matches!(err, SeedError::Kernel(-12)));
        let vm = seed.last_vm().expect("NC8 last_vm");
        assert_eq!(vm.status, 2, "NC8 must VM_FALLBACK (2)");
        println!("NC8 PASS (empty cert returns VM_FALLBACK): {err}, vm_status={}", vm.status);
    }

    let (live_tip, live_entries) = seed.tip().expect("live tip");
    seed.close().expect("close SeedCore");

    // 8. Cold genesis `holw-seed replay --cas` + `holw-seed has-thm --cas` exit 0!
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
        assert!(has_out.status.success(), "holw-seed has-thm failed for {label}");
    }

    println!(
        "Cold genesis `holw-seed replay --cas` + `has-thm` PASS: {replay_stdout} (total_wall={:.2}s)",
        t_start.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
