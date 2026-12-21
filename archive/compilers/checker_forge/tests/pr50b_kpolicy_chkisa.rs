//! Stage 4 PR-50b End-to-End Integration & Perf Gate Test (`archive-proofs`):
//!
//! 1. Validates `specs/policy/policy_laws.hol` (`ActivateAuthorized = 0x301A_0100`).
//! 2. Compiles real C99 `specs/policy/launcher.c` + `core/seed/hash.c` (`-std=c99 -Wall -Wextra -Werror -O2`).
//! 3. Admits PR-47 reflection theories + `CheckerForgeBundle` + compact `0x07` Policy Law Bridge
//!    (`0x301F_xxxx`, `H_policy_cert_sound`, `used_axioms <= 0x07`, `hyps = 0`).
//! 4. Compiles `K_policy` on `ChkISA` via `CheckerForge` and synthesizes its genuine `0x07`
//!    soundness proof matching `soundness_template(&code)` byte-for-byte (`conditional_bridges = 0`).
//! 5. Syncs into live `core/seed/build/holw-seed` (`defgraph == PIN_REFLECT_DEFGRAPH`), registers
//!    `K_policy`, executes live `cold_install` (`S_zero -> S_1`) and `ProvedUpgrade` (`S_1 -> S_2`)
//!    with atomic `active.ptr` swaps by compiled `launcher`, verifies all 7+ negative controls fail
//!    closed (`-12` / `-10`) with `active.ptr` untouched, verifies cold genesis replay
//!    (`holw-seed replay --cas`), and asserts median activation `.chk` verification latency `<= 50 ms`.

use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use checker_forge::k_policy::{
    admit_policy_bridge, build_k_policy_checker, mk_activate_claim, synthesize_k_policy_soundness,
    validate_policy_laws_hol, PolicyCert, STATE_LEN,
};
use checker_forge::{
    build_v2_chk_blob, build_v2_reg_blob, sync_core_to_seed, verify_soundness_template_exact,
    write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, CONST_EQ};
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::v2::{hash_v2_thm_from_legacy, ALLOWED_AXIOMS_V2};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("wrela_pr50b_{tag}_{pid}_{nanos}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn hex_bytes(bs: &[u8]) -> String {
    let mut s = String::with_capacity(bs.len() * 2);
    for &b in bs {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn mk_state(tag: u8) -> [u8; STATE_LEN] {
    let mut out = [0u8; STATE_LEN];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = tag.wrapping_add((i as u8).wrapping_mul(7));
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn run_launcher(
    launcher_bin: &PathBuf,
    cas_dir: &PathBuf,
    ptr_path: &PathBuf,
    seed_bin: &PathBuf,
    h_pol: &[u8; STATE_LEN],
    h_con: &[u8; STATE_LEN],
    s_cur: &[u8; STATE_LEN],
    s_new: &[u8; STATE_LEN],
    target: &str,
) -> std::process::Output {
    Command::new(launcher_bin)
        .arg("--cas")
        .arg(cas_dir)
        .arg("--pointer")
        .arg(ptr_path)
        .arg("--holw-seed")
        .arg(seed_bin)
        .arg("--policy")
        .arg(hex_bytes(h_pol))
        .arg("--contract")
        .arg(hex_bytes(h_con))
        .arg("--cur")
        .arg(hex_bytes(s_cur))
        .arg("--new")
        .arg(hex_bytes(s_new))
        .arg("--target")
        .arg(target)
        .output()
        .expect("spawn compiled launcher")
}

#[test]
fn pr50b_kpolicy_chkisa_live_launcher_e2e_and_perf() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let policy_hol_path = repo_root.join("specs/policy/policy_laws.hol");
    let policy_hol_src =
        std::fs::read_to_string(&policy_hol_path).expect("read specs/policy/policy_laws.hol");
    validate_policy_laws_hol(&policy_hol_src).expect("validate policy_laws.hol");

    let seed_bin = repo_root.join("core/seed/build/holw-seed");
    assert!(
        seed_bin.is_file(),
        "expected compiled holw-seed binary at {}",
        seed_bin.display()
    );

    let tmp_dir = make_temp_dir("kpolicy_e2e");
    let legacy_cas = tmp_dir.join("legacy_cas");
    let v2_cas = tmp_dir.join("v2_cas");
    let ptr_path = tmp_dir.join("active.ptr");
    let launcher_bin = tmp_dir.join("launcher");
    std::fs::create_dir_all(&legacy_cas).expect("create legacy_cas");

    // 1. Compile real C99 `specs/policy/launcher.c` + `core/seed/hash.c`!
    let cc_out = Command::new("cc")
        .args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-O2"])
        .arg(format!("-I{}", repo_root.join("core/seed").display()))
        .arg(format!("-I{}", repo_root.join("specs/policy").display()))
        .arg(repo_root.join("specs/policy/launcher.c"))
        .arg(repo_root.join("core/seed/hash.c"))
        .arg("-o")
        .arg(&launcher_bin)
        .output()
        .expect("invoke cc for launcher.c");
    assert!(
        cc_out.status.success(),
        "compiling launcher.c failed: stderr={}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    println!("Compiled specs/policy/launcher.c -> {}", launcher_bin.display());

    // 2. Admit PR-47 reflection theories + CheckerForgeBundle + Policy Bridge (`0x301F_xxxx`)!
    let mut core = Core::open(&legacy_cas).expect("open legacy CAS core");
    let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute PIN_REFLECT_DEFGRAPH");

    let bundle =
        CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("admit CheckerForgeBundle");
    let bridge = admit_policy_bridge(&mut core, &bundle).expect("admit_policy_bridge");
    let kp = build_k_policy_checker(&bridge).expect("build_k_policy_checker");

    let instr_count = kp.compiled.code.len() / 4;
    let checker_hash_hex = hex_bytes(&kp.compiled.checker_hash.0);
    println!(
        "K_policy compiled: instrs={}, bytes={}, checker_hash={}...",
        instr_count,
        kp.compiled.code.len(),
        &checker_hash_hex[..32]
    );

    // 3. Synthesize genuine `0x07` soundness proof targeting `soundness_template(&code)`!
    let t_synth = Instant::now();
    let sound_thm_legacy = synthesize_k_policy_soundness(&mut core, &bundle, &bridge, &kp)
        .expect("synthesize_k_policy_soundness");
    let synth_ms = t_synth.elapsed().as_secs_f64() * 1000.0;

    verify_soundness_template_exact(&core, sound_thm_legacy, &kp.compiled.code)
        .expect("verify_soundness_template_exact");
    let sound_thm_obj = core
        .kernel()
        .get_thm(&sound_thm_legacy)
        .expect("soundness thm in kernel");
    assert!(sound_thm_obj.hyps.is_empty(), "soundness thm must have 0 hyps");
    assert_eq!(
        sound_thm_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2,
        0,
        "soundness thm used_axioms must be <= 0x07"
    );
    println!(
        "Synthesized K_policy soundness theorem in {:.1} ms: used_axioms=0x{:02x}, hyps=0, conditional_bridges=0, legacy_entries={}",
        synth_ms,
        sound_thm_obj.used_axioms.0,
        core.entries().len()
    );

    // 4. Sync into live `SeedCore` (`core/seed/build/holw-seed`)!
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);

    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must match PIN_REFLECT_DEFGRAPH exactly"
    );
    println!(
        "Live SeedCore defgraph == PIN_REFLECT_DEFGRAPH ({}...)",
        &hex_bytes(&seed_dg)[..32]
    );

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&sound_thm_legacy)
        .expect("sound_thm v2 digest");
    let h_policy_cert_sound_v2 = *sync
        .legacy_to_v2
        .get(&bridge.h_policy_cert_sound)
        .expect("h_policy_cert_sound v2 digest");
    assert!(seed.has_thm(&sound_thm_v2.0).expect("has_thm sound"));
    assert!(
        seed.has_thm(&h_policy_cert_sound_v2.0)
            .expect("has_thm h_policy_cert_sound")
    );

    let mut all_records = sync.records;

    let h_pol = mk_state(0x11);
    let h_con = mk_state(0x22);
    let s_zero = [0u8; STATE_LEN];
    let s_1 = mk_state(0xA1);
    let s_2 = mk_state(0xB2);
    let s_bad = mk_state(0xEE);

    let cert_cold = PolicyCert {
        snap_epoch: 1,
        cur_epoch: 0,
        chain_prev: s_zero,
        chain_next: s_1,
        migration_ok: 0, // cold_install allowed when S_cur == 0
        cold_install: 1,
        vd_lower: 1000,
        vd_upper: 900,
        cum_risk_num: 1,
        cum_risk_den: 100,
        budget_num: 1,
        budget_den: 50,
        tamper_flags: 0,
        ref_thm_isolated: 1,
        used_axioms: 0x07,
    };

    let cert_upg = PolicyCert {
        snap_epoch: 2,
        cur_epoch: 1,
        chain_prev: s_1,
        chain_next: s_2,
        migration_ok: 1,
        cold_install: 0,
        vd_lower: 2500,
        vd_upper: 2400,
        cum_risk_num: 3,
        cum_risk_den: 200,
        budget_num: 1,
        budget_den: 50,
        tamper_flags: 0,
        ref_thm_isolated: 1,
        used_axioms: 0x07,
    };

    let mut claim_arena = HolArena::new();
    let cl_cold = mk_activate_claim(&mut claim_arena, &h_pol, &h_con, &s_zero, &s_1);
    let cl_upg = mk_activate_claim(&mut claim_arena, &h_pol, &h_con, &s_1, &s_2);
    let cl_bad = mk_activate_claim(&mut claim_arena, &h_pol, &h_con, &s_2, &s_bad);

    let fuel_budget: u64 = 100_000;

    // Negative Control A: 1-byte `K_policy` bytecode mutation MUST be rejected by `register_checker`!
    {
        let mut mutated_code = kp.compiled.code.clone();
        mutated_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &mutated_code,
            sound_thm_v2,
            fuel_budget,
            &[h_policy_cert_sound_v2],
            &claim_arena,
            cl_cold,
            &cert_cold.encode(),
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("1-byte mutated K_policy bytecode MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(_)),
            "expected SeedError::Kernel for mutated bytecode, got {err:?}"
        );
        println!("Negative PASS (1-byte bytecode mutation): {err}");
    }

    // 5. Register `K_policy` via `SeedCore::register_checker`!
    let reg_blob = build_v2_reg_blob(
        &kp.compiled.code,
        sound_thm_v2,
        fuel_budget,
        &[h_policy_cert_sound_v2],
        &claim_arena,
        cl_cold,
        &cert_cold.encode(),
    )
    .expect("build_v2_reg_blob");
    let (reg_hash, reg_rec) = seed
        .register_checker(&reg_blob)
        .expect("SeedCore::register_checker MUST accept K_policy");
    assert_eq!(reg_hash, kp.compiled.checker_hash.0);
    let vm_reg = seed.last_vm().expect("last_vm after register");
    assert_eq!(vm_reg.status, 1, "register witness must VM_ACCEPT (1)");
    all_records.push((reg_rec, reg_blob));
    println!(
        "Live SeedCore::register_checker ACCEPTED K_policy: hash={}..., witness_fuel={}",
        &hex_bytes(&reg_hash)[..16],
        vm_reg.fuel_used
    );

    // 6. Live Activation 1 (`cold_install`: `S_zero -> S_1`) + real `launcher` atomic swap!
    let d_cold_expected =
        hash_v2_thm_from_legacy(&claim_arena, cl_cold).expect("hash cl_cold");
    let chk_cold = build_v2_chk_blob(
        kp.compiled.checker_hash,
        fuel_budget,
        &[h_policy_cert_sound_v2],
        &claim_arena,
        cl_cold,
        &cert_cold.encode(),
    )
    .expect("build chk_cold");
    let (d_cold, rec_cold) = seed
        .admit_chk(&chk_cold)
        .expect("SeedCore::admit_chk cold_install MUST succeed");
    assert_eq!(d_cold, d_cold_expected.0);
    assert_eq!(seed.last_vm().expect("last_vm cold").status, 1);
    all_records.push((rec_cold, chk_cold));

    write_v2_cas_ledger(&v2_cas, &all_records).expect("write v2_cas after cold_install");
    let s_1_hex = hex_bytes(&s_1);
    let out_cold = run_launcher(
        &launcher_bin,
        &v2_cas,
        &ptr_path,
        &seed_bin,
        &h_pol,
        &h_con,
        &s_zero,
        &s_1,
        &s_1_hex,
    );
    assert!(
        out_cold.status.success(),
        "launcher cold_install failed: status={:?}, stderr={}",
        out_cold.status,
        String::from_utf8_lossy(&out_cold.stderr)
    );
    let ptr_val_1 = std::fs::read_to_string(&ptr_path).expect("read active.ptr after cold_install");
    assert_eq!(ptr_val_1, s_1_hex, "active.ptr must atomically equal S_1");
    println!("Live Activation 1 (cold_install S_zero -> S_1) PASS: active.ptr = {}...", &ptr_val_1[..16]);

    // 7. Live Activation 2 (`ProvedUpgrade`: `S_1 -> S_2`) + real `launcher` atomic swap!
    let d_upg_expected =
        hash_v2_thm_from_legacy(&claim_arena, cl_upg).expect("hash cl_upg");
    let chk_upg = build_v2_chk_blob(
        kp.compiled.checker_hash,
        fuel_budget,
        &[h_policy_cert_sound_v2],
        &claim_arena,
        cl_upg,
        &cert_upg.encode(),
    )
    .expect("build chk_upg");
    let (d_upg, rec_upg) = seed
        .admit_chk(&chk_upg)
        .expect("SeedCore::admit_chk ProvedUpgrade MUST succeed");
    assert_eq!(d_upg, d_upg_expected.0);
    assert_eq!(seed.last_vm().expect("last_vm upg").status, 1);
    all_records.push((rec_upg, chk_upg));

    write_v2_cas_ledger(&v2_cas, &all_records).expect("write v2_cas after ProvedUpgrade");
    let s_2_hex = hex_bytes(&s_2);
    let out_upg = run_launcher(
        &launcher_bin,
        &v2_cas,
        &ptr_path,
        &seed_bin,
        &h_pol,
        &h_con,
        &s_1,
        &s_2,
        &s_2_hex,
    );
    assert!(
        out_upg.status.success(),
        "launcher ProvedUpgrade failed: status={:?}, stderr={}",
        out_upg.status,
        String::from_utf8_lossy(&out_upg.stderr)
    );
    let ptr_val_2 = std::fs::read_to_string(&ptr_path).expect("read active.ptr after ProvedUpgrade");
    assert_eq!(ptr_val_2, s_2_hex, "active.ptr must atomically update to S_2");
    println!("Live Activation 2 (ProvedUpgrade S_1 -> S_2) PASS: active.ptr = {}...", &ptr_val_2[..16]);

    // 8. ALL 7+ NEGATIVE CONTROLS (MUST FAIL CLOSED with `active.ptr` untouched)!
    let base_bad = PolicyCert {
        snap_epoch: 3,
        cur_epoch: 2,
        chain_prev: s_2,
        chain_next: s_bad,
        migration_ok: 1,
        cold_install: 0,
        vd_lower: 3000,
        vd_upper: 2900,
        cum_risk_num: 1,
        cum_risk_den: 100,
        budget_num: 1,
        budget_den: 50,
        tamper_flags: 0,
        ref_thm_isolated: 1,
        used_axioms: 0x07,
    };

    let neg_cases: Vec<(&str, PolicyCert)> = vec![
        (
            "1. stale snapshot (snap_epoch < cur_epoch)",
            PolicyCert { snap_epoch: 1, cur_epoch: 2, ..base_bad.clone() },
        ),
        (
            "2. broken hash chain (chain_prev != S_cur)",
            PolicyCert { chain_prev: s_1, ..base_bad.clone() },
        ),
        (
            "3. unverified migration (migration_ok = 0 on non-zero S_cur)",
            PolicyCert { migration_ok: 0, ..base_bad.clone() },
        ),
        (
            "4. failed rollout dominance (vd_lower <= vd_upper)",
            PolicyCert { vd_lower: 2900, vd_upper: 2900, ..base_bad.clone() },
        ),
        (
            "5. cumulative dyadic risk exceeds budget",
            PolicyCert { cum_risk_num: 3, cum_risk_den: 100, budget_num: 1, budget_den: 50, ..base_bad.clone() },
        ),
        (
            "6. governance tamper flag set (tamper_flags != 0)",
            PolicyCert { tamper_flags: 1, ..base_bad.clone() },
        ),
        (
            "7a. broken RefThm isolation (ref_thm_isolated = 0)",
            PolicyCert { ref_thm_isolated: 0, ..base_bad.clone() },
        ),
        (
            "7b. used_axioms > 0x07 (used_axioms = 0x08)",
            PolicyCert { used_axioms: 0x08, ..base_bad.clone() },
        ),
    ];

    for (label, bad_cert) in &neg_cases {
        let bad_chk = build_v2_chk_blob(
            kp.compiled.checker_hash,
            fuel_budget,
            &[h_policy_cert_sound_v2],
            &claim_arena,
            cl_bad,
            &bad_cert.encode(),
        )
        .expect("build neg chk");
        let err = seed
            .admit_chk(&bad_chk)
            .unwrap_err();
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{label}: expected SeedError::Kernel(-12), got {err:?}"
        );
        let vm_out = seed.last_vm().expect("last_vm neg");
        assert_eq!(vm_out.status, 0, "{label}: expected VM_REJECT (0), got {}", vm_out.status);
        println!("Negative PASS ({label}): {err}, vm_status=0");
    }

    // Negative Control 8a: missing Rule 5.4 `ctx[0]` (`used = []`)!
    {
        let bad_chk = build_v2_chk_blob(
            kp.compiled.checker_hash,
            fuel_budget,
            &[],
            &claim_arena,
            cl_bad,
            &base_bad.encode(),
        )
        .expect("build missing ctx0 chk");
        let err = seed.admit_chk(&bad_chk).expect_err("missing ctx[0] MUST be rejected");
        assert!(matches!(err, SeedError::Kernel(-12)), "got {err:?}");
        assert_eq!(seed.last_vm().expect("last_vm").status, 0);
        println!("Negative PASS (8a. missing Rule 5.4 ctx[0]): {err}");
    }

    // Negative Control 8b: tampered Rule 5.4 `ctx[0]` (`used = [sound_thm_v2]`)!
    {
        let bad_chk = build_v2_chk_blob(
            kp.compiled.checker_hash,
            fuel_budget,
            &[sound_thm_v2],
            &claim_arena,
            cl_bad,
            &base_bad.encode(),
        )
        .expect("build tampered ctx0 chk");
        let err = seed.admit_chk(&bad_chk).expect_err("tampered ctx[0] MUST be rejected");
        assert!(matches!(err, SeedError::Kernel(-12)), "got {err:?}");
        assert_eq!(seed.last_vm().expect("last_vm").status, 0);
        println!("Negative PASS (8b. tampered Rule 5.4 ctx[0]): {err}");
    }

    // Negative Control 9: non-policy claim (`(x0:Bool) = (x0:Bool)`) -> `VM_FALLBACK (2)`!
    {
        let mut fb_arena = HolArena::new();
        let bty = fb_arena.ty_bool();
        let x0 = fb_arena.mk_fvar(0, bty);
        let eq_c = fb_arena.mk_const(CONST_EQ, vec![bty]);
        let eq_x0 = fb_arena.mk_app(eq_c, x0);
        let non_policy_cl = fb_arena.mk_app(eq_x0, x0);
        let fb_chk = build_v2_chk_blob(
            kp.compiled.checker_hash,
            fuel_budget,
            &[h_policy_cert_sound_v2],
            &fb_arena,
            non_policy_cl,
            &base_bad.encode(),
        )
        .expect("build fallback chk");
        let err = seed.admit_chk(&fb_chk).expect_err("non-policy claim MUST Fallback");
        assert!(matches!(err, SeedError::Kernel(-12)), "got {err:?}");
        assert_eq!(
            seed.last_vm().expect("last_vm fallback").status,
            2,
            "non-policy claim must halt with VM_FALLBACK (2)"
        );
        println!("Negative PASS (9. non-policy claim Fallback HALT 2): {err}");
    }

    // Verify `launcher` REJECTS unadmitted `S_bad` AND leaves `active.ptr` untouched (`S_2`)!
    let s_bad_hex = hex_bytes(&s_bad);
    let out_bad = run_launcher(
        &launcher_bin,
        &v2_cas,
        &ptr_path,
        &seed_bin,
        &h_pol,
        &h_con,
        &s_2,
        &s_bad,
        &s_bad_hex,
    );
    assert!(
        !out_bad.status.success(),
        "launcher MUST exit non-zero for unadmitted S_bad"
    );
    let ptr_after_neg = std::fs::read_to_string(&ptr_path).expect("read active.ptr after neg");
    assert_eq!(
        ptr_after_neg, s_2_hex,
        "active.ptr MUST remain untouched (S_2) after failed negative controls"
    );
    println!("Negative PASS (launcher rejects unadmitted S_bad, active.ptr untouched == S_2)");

    // 9. Perf Gate (PR-50b Perf): median `K_policy` `.chk` verification latency over 10 runs <= 50 ms!
    let mut latencies_ms = Vec::with_capacity(10);
    let mut prev_state = s_2;
    for i in 0..10u8 {
        let next_state = mk_state(0xC0u8.wrapping_add(i));
        let cert_i = PolicyCert {
            snap_epoch: 10 + u64::from(i),
            cur_epoch: 9 + u64::from(i),
            chain_prev: prev_state,
            chain_next: next_state,
            migration_ok: 1,
            cold_install: 0,
            vd_lower: 5000 + u64::from(i),
            vd_upper: 4000,
            cum_risk_num: 1,
            cum_risk_den: 100,
            budget_num: 1,
            budget_den: 50,
            tamper_flags: 0,
            ref_thm_isolated: 1,
            used_axioms: 0x07,
        };
        let mut perf_arena = HolArena::new();
        let cl_i = mk_activate_claim(&mut perf_arena, &h_pol, &h_con, &prev_state, &next_state);
        let chk_i = build_v2_chk_blob(
            kp.compiled.checker_hash,
            fuel_budget,
            &[h_policy_cert_sound_v2],
            &perf_arena,
            cl_i,
            &cert_i.encode(),
        )
        .expect("build perf chk");

        let t0 = Instant::now();
        let (_d_i, rec_i) = seed.admit_chk(&chk_i).expect("perf admit_chk");
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        latencies_ms.push(dt_ms);
        all_records.push((rec_i, chk_i));
        prev_state = next_state;
    }
    latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let median_ms = (latencies_ms[4] + latencies_ms[5]) / 2.0;
    println!(
        "PR-50b Perf Gate: K_policy .chk verification over 10 live SeedCore runs: median={:.3} ms (min={:.3} ms, max={:.3} ms, budget<=50.0 ms)",
        median_ms, latencies_ms[0], latencies_ms[9]
    );
    assert!(
        median_ms <= 50.0,
        "PR-50b perf gate failed: median {:.3} ms > 50.0 ms",
        median_ms
    );

    let (live_tip, live_entries) = seed.tip().expect("live tip");
    assert_eq!(live_entries as usize, all_records.len());
    seed.close().expect("close SeedCore");

    // 10. Cold Genesis Replay (`holw-seed replay --cas <v2_cas>`)!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write final v2_cas");
    let replay_out = Command::new(&seed_bin)
        .arg("replay")
        .arg("--cas")
        .arg(&v2_cas)
        .output()
        .expect("run holw-seed replay");
    assert!(
        replay_out.status.success(),
        "holw-seed replay failed: stderr={}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout)
        .trim()
        .to_string();
    let expected_replay = format!("tip {} entries {}", hex_bytes(&live_tip), live_entries);
    assert_eq!(
        replay_stdout, expected_replay,
        "cold genesis replay tip/entries must match live SeedCore"
    );
    println!("Cold genesis replay PASS: {replay_stdout}");

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
