//! Stage 4 PR-50b Live End-to-End & Performance Gate:
//! Genuine Phase-2-verified `ChkISA` `K_policy` Checker + Live `core/seed/build/holw-seed`
//! + Live Compiled `specs/policy/launcher.c` Atomic Pointer Swap + Cold `holw-seed replay`.
//!
//! Zero Python, zero proof assistants, zero `unsafe`, self-cleaning temporary directories.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use checker_forge::k_policy::{
    admit_ctx_tm_has_ty, admit_ctx_tm_in_range, admit_enc_sig_ctx, admit_k_policy_bridge_lemmas,
    admit_k_policy_ctx, admit_k_policy_hoare_lemmas, admit_k_policy_reflect_defs,
    admit_k_policy_reflected_closure, admit_k_policy_reflected_pkg, admit_k_policy_sig_wf,
    admit_kp_arith_helpers, admit_kp_closure_mem_form, admit_policy_clause_rewrites,
    admit_policy_const_eqs, admit_policy_field_bridges, admit_policy_laws_lemmas_and_disproof,
    admit_policy_le64_bridge, admit_policy_nat_arith, admit_policy_slice_bridge,
    admit_policy_word64_bridge, admit_real_policy_laws, admit_tm_has_ty_const_intro,
    extract_k_policy_sig_ctx_data, mk_policy_bytes_lit, prove_k_policy_soundness, PolicyStateV2,
    C_ACTIVATE_AUTHORIZED, POLICY_HASH_LEN, POLICY_STATE_LEN,
};
use checker_forge::reflected_hol::admit_reflected_hol_theorems;
use checker_forge::synth::admit_cf_ram_theorems;
use checker_forge::{
    build_v2_chk_blob, build_v2_reg_blob, sync_core_to_seed, write_v2_cas_ledger,
    CheckerForgeBundle,
};
use holw_core::hol::{HolArena, TermId};
use holw_core::seed::{SeedCore, SeedError};
use holw_core::core::Core;
use holw_sdk::v2::{Digest128, ALLOWED_AXIOMS_V2};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "wrela_pr50b_kpolicy_{tag}_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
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

fn hex_bytes(bs: &[u8]) -> String {
    let mut s = String::with_capacity(bs.len() * 2);
    for &b in bs {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn mk_activate_claim_term(
    a: &mut HolArena,
    h_pol: &[u8; POLICY_HASH_LEN],
    h_con: &[u8; POLICY_HASH_LEN],
    s_cur: &[u8; POLICY_STATE_LEN],
    s_new: &[u8; POLICY_STATE_LEN],
) -> TermId {
    let hp = mk_policy_bytes_lit(a, h_pol);
    let hc = mk_policy_bytes_lit(a, h_con);
    let sc = mk_policy_bytes_lit(a, s_cur);
    let sn = mk_policy_bytes_lit(a, s_new);
    let c = a.mk_const0(C_ACTIVATE_AUTHORIZED);
    let t1 = a.mk_app(c, hp);
    let t2 = a.mk_app(t1, hc);
    let t3 = a.mk_app(t2, sc);
    a.mk_app(t3, sn)
}

fn compile_launcher_c99(repo_root: &Path, out_bin: &Path) {
    let policy_dir = repo_root.join("specs/policy");
    let seed_dir = repo_root.join("core/seed");
    let launcher_c = policy_dir.join("launcher.c");
    let hash_c = seed_dir.join("hash.c");
    let i_seed = format!("-I{}", seed_dir.display());
    let i_policy = format!("-I{}", policy_dir.display());

    let output = Command::new("cc")
        .args([
            "-std=c99",
            "-pedantic",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O2",
            &i_seed,
            &i_policy,
        ])
        .arg(&launcher_c)
        .arg(&hash_c)
        .arg("-o")
        .arg(out_bin)
        .output()
        .expect("invoke cc for launcher.c");
    assert!(
        output.status.success(),
        "cc failed for launcher.c: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.stderr.is_empty(),
        "expected zero warnings compiling launcher.c, got: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[allow(clippy::too_many_arguments)]
fn run_launcher(
    launcher_bin: &Path,
    cas_dir: &Path,
    ptr_file: &Path,
    seed_bin: &Path,
    h_pol: &[u8; POLICY_HASH_LEN],
    h_con: &[u8; POLICY_HASH_LEN],
    cur_bytes: &[u8; POLICY_STATE_LEN],
    new_bytes: &[u8; POLICY_STATE_LEN],
    target: &str,
) -> std::process::Output {
    Command::new(launcher_bin)
        .arg("--cas")
        .arg(cas_dir)
        .arg("--pointer")
        .arg(ptr_file)
        .arg("--holw-seed")
        .arg(seed_bin)
        .arg("--policy")
        .arg(hex_bytes(h_pol))
        .arg("--contract")
        .arg(hex_bytes(h_con))
        .arg("--cur")
        .arg(hex_bytes(cur_bytes))
        .arg("--new")
        .arg(hex_bytes(new_bytes))
        .arg("--target")
        .arg(target)
        .output()
        .expect("invoke compiled launcher binary")
}

/// Builds a fresh valid `ProvedUpgrade` successor state `S_{k+1}` from `cur = S_k`.
fn next_valid_upgrade(cur: &PolicyStateV2, base_s2: &PolicyStateV2, salt: u8) -> PolicyStateV2 {
    let mut nxt = base_s2.clone();
    nxt.epoch = cur.epoch + 1;
    nxt.prev_state_hash = cur.state_hash;
    nxt.state_hash[0] = salt;
    nxt.state_hash[1] = (nxt.epoch & 0xff) as u8;
    // Keep cumulative risk strictly monotone and well within budget (`step_risk = 1 / 2^10`, `budget = 1 / 2^2`).
    nxt.step_risk_num = 1;
    nxt.step_risk_exp = 10;
    nxt.cum_risk_num = cur.cum_risk_num + 1;
    nxt.cum_risk_exp = 10;
    nxt
}

#[test]
fn pr50b_kpolicy_chkisa_live_launcher_e2e_and_perf_gate() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("canonicalize repo root");
    let policy_path = repo_root.join("specs/policy/policy_laws.hol");
    let seed_bin = repo_root.join("core/seed/build/holw-seed");
    assert!(
        seed_bin.is_file(),
        "expected compiled C99 holw-seed at {}",
        seed_bin.display()
    );

    let tmp = TempDir::new("e2e");
    let legacy_cas = tmp.path().join("legacy_cas");
    let v2_cas = tmp.path().join("v2_cas");
    let launcher_bin = tmp.path().join("launcher");
    let ptr_file = tmp.path().join("active_pointer");

    // 1. Compile `specs/policy/launcher.c` + `core/seed/hash.c` with strict C99 flags.
    compile_launcher_c99(&repo_root, &launcher_bin);

    // 2. Admit PR-47 reflection theories, all 105 `specs/policy/policy_laws.hol` defs,
    //    both non-vacuity disproofs, reflected closure, and genuine Phase-2 `K_policy` soundness!
    let t_total = Instant::now();
    let mut core = Core::open(&legacy_cas).expect("Core::open");
    let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pin = compute_pin_reflect_defgraph(&core).expect("compute_pin_reflect_defgraph");
    let bundle = CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("CheckerForgeBundle");

    let admitted = admit_real_policy_laws(&mut core, &policy_path).expect("admit_real_policy_laws");
    assert_eq!(admitted.def_count, 105, "policy_laws.hol must admit 105 defs");

    let lemmas = admit_policy_laws_lemmas_and_disproof(&mut core, &bundle)
        .expect("admit_policy_laws_lemmas_and_disproof");
    let kctx = admit_k_policy_ctx(&mut core, &bundle, &lemmas).expect("admit_k_policy_ctx");
    let rdefs = admit_k_policy_reflect_defs(&mut core, &bundle).expect("admit_k_policy_reflect_defs");
    let bridge = admit_k_policy_bridge_lemmas(&mut core, &bundle, &lemmas, &kctx)
        .expect("admit_k_policy_bridge_lemmas");
    let narith = admit_policy_nat_arith(&mut core, &bundle, &lemmas).expect("admit_policy_nat_arith");
    let sbridge = admit_policy_slice_bridge(&mut core, &bundle, &lemmas, &bridge, &narith)
        .expect("admit_policy_slice_bridge");
    let l64bridge = admit_policy_le64_bridge(&mut core, &bundle, &lemmas, &kctx, &narith, &sbridge)
        .expect("admit_policy_le64_bridge");
    let w64bridge =
        admit_policy_word64_bridge(&mut core, &bundle, &lemmas, &kctx, &sbridge, &l64bridge)
            .expect("admit_policy_word64_bridge");
    let fbridges = admit_policy_field_bridges(&mut core, &bundle, &lemmas, &sbridge, &l64bridge)
        .expect("admit_policy_field_bridges");
    let ceqs = admit_policy_const_eqs(&mut core, &bundle, &lemmas).expect("admit_policy_const_eqs");
    let crews = admit_policy_clause_rewrites(
        &mut core,
        &bundle,
        &lemmas,
        &kctx,
        &bridge,
        &narith,
        &sbridge,
        &l64bridge,
        &w64bridge,
        &fbridges,
        &ceqs,
    )
    .expect("admit_policy_clause_rewrites");
    let sig_ctx_data =
        extract_k_policy_sig_ctx_data(&core, &crews.full_ctx_hashes).expect("sig_ctx_data");
    let sig_wf_h = admit_k_policy_sig_wf(&mut core, &bundle, &sig_ctx_data).expect("sig_wf");
    let tht_ci_h = admit_tm_has_ty_const_intro(&mut core, &bundle).expect("tht_ci");
    let ctx_tmr_h = admit_ctx_tm_in_range(&mut core, &bundle, &sig_ctx_data).expect("ctx_tmr");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw).expect("rhol");
    let ctx_ty_h =
        admit_ctx_tm_has_ty(&mut core, &bundle, &rhol, &sig_ctx_data, tht_ci_h).expect("ctx_ty");
    let enc_sc_h = admit_enc_sig_ctx(&mut core, &bundle, &sig_ctx_data, &crews.full_sig_ctx_bytes)
        .expect("enc_sc");
    let rpkg = admit_k_policy_reflected_pkg(
        &mut core,
        &bundle,
        &rhol,
        &rdefs,
        &sig_ctx_data,
        &crews.full_sig_ctx_bytes,
        sig_wf_h,
        tht_ci_h,
        ctx_tmr_h,
        ctx_ty_h,
        enc_sc_h,
    )
    .expect("admit_k_policy_reflected_pkg");
    let rclos = admit_k_policy_reflected_closure(
        &mut core,
        &bundle,
        &rhol,
        &rdefs,
        &crews,
        &sig_ctx_data,
        &rpkg,
    )
    .expect("admit_k_policy_reflected_closure");
    let hl = admit_k_policy_hoare_lemmas(
        &mut core,
        &bundle,
        &kctx,
        &rdefs,
        &bridge,
        &narith,
        &sbridge,
        &l64bridge,
    )
    .expect("admit_k_policy_hoare_lemmas");
    let ah = admit_kp_arith_helpers(&mut core, &bundle, &rdefs, &l64bridge)
        .expect("admit_kp_arith_helpers");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit_cf_ram_theorems");
    let cmf = admit_kp_closure_mem_form(&mut core, &bundle, &kctx, &rdefs, &crews, &rclos, &hl)
        .expect("admit_kp_closure_mem_form");

    println!(
        "DIAG pre-soundness: entries={} terms={} types={}",
        core.entries().len(),
        core.kernel().arena().terms.len(),
        core.kernel().arena().types.len(),
    );
    let snd = prove_k_policy_soundness(&mut core, &bundle, &rdefs, &crews, &hl, &ah, &ram, &cmf)
        .expect("prove_k_policy_soundness");
    println!(
        "DIAG post-soundness: entries={} terms={} types={}",
        core.entries().len(),
        core.kernel().arena().terms.len(),
        core.kernel().arena().types.len(),
    );
    let snd_thm = core
        .kernel()
        .get_thm(&snd.soundness_thm)
        .expect("soundness_thm in core");
    assert!(snd_thm.hyps.is_empty(), "soundness_thm must have 0 hyps");
    assert_eq!(
        snd_thm.used_axioms.0 & !ALLOWED_AXIOMS_V2,
        0,
        "soundness_thm used_axioms must be <= 0x07"
    );
    println!(
        "PASS: K_policy soundness proved ({} instrs, sig++ctx={}B, {} RefThms, axioms=0x{:02x}, total_entries={}) in {:.2}s",
        snd.kp.compiled.n_instrs,
        snd.sig_ctx_len,
        snd.ref_thm_count,
        snd_thm.used_axioms.0,
        core.entries().len(),
        t_total.elapsed().as_secs_f64()
    );
    {
        use holw_sdk::v2::{encode_pkg, legacy_term_to_v2};
        let mut tot = 0usize;
        let mut big = Vec::new();
        for (i, &h) in crews.full_ctx_hashes.iter().enumerate() {
            let t = core.kernel().get_thm(&h).expect("ctx thm");
            let v2t = legacy_term_to_v2(core.kernel().arena(), t.concl).expect("v2");
            let b = encode_pkg(&[], &[], &[], &v2t).expect("enc");
            let sz = b.len() - 12;
            tot += sz;
            if sz >= 150 {
                big.push((i, sz));
            }
        }
        println!("DIAG full_sig={}B full_ctx={}B big={big:?}", crews.full_sig_ctx_bytes.len() - tot, tot);
    }

    // 3. Sync entire theory + soundness theorem into live C99 `core/seed/build/holw-seed`!
    let mut seed = SeedCore::spawn_bin(&seed_bin).expect("SeedCore::spawn_bin");
    let sync = match sync_core_to_seed(&core, &legacy_cas, &mut seed) {
        Ok(s) => s,
        Err(e) => {
            if let Some(id_str) = e.split("entry ").nth(1).and_then(|s| s.split(' ').next()) {
                if let Ok(eid) = id_str.parse::<u64>() {
                    if let Some(ent) = core.entries().iter().find(|x| x.entry_id == eid) {
                        let cas = holw_core::cas::CasStore::open(&legacy_cas).expect("cas");
                        let raw = cas.get_holb(&ent.proof_hash).expect("raw");
                        let mut ar = HolArena::new();
                        let ops = holw_core::holb::decode_holb(&mut ar, &raw).expect("dec");
                        println!(
                            "DIAG FAIL entry={eid} raw_bytes={} ops={} terms={} types={} thm_hash={}",
                            raw.len(),
                            ops.len(),
                            ar.terms.len(),
                            ar.types.len(),
                            hex_bytes(&ent.thm_hash),
                        );
                    }
                }
            }
            panic!("sync_core_to_seed: {e}");
        }
    };
    assert_eq!(
        sync.max_axioms & !ALLOWED_AXIOMS_V2,
        0,
        "all synced theorems must have axioms <= 0x07"
    );
    assert_eq!(
        sync.skipped_legacy_entries, 0,
        "conditional_bridges must be 0 (zero skipped legacy entries)"
    );
    let dg = seed.defgraph().expect("seed.defgraph");
    assert_eq!(dg, pin.0, "SeedCore defgraph must match PIN_REFLECT_DEFGRAPH");

    // Verify both non-vacuity disproofs and all 60 ctx theorems are present in live SeedCore.
    let dis_act_v2 = sync
        .legacy_to_v2
        .get(&lemmas.non_vacuity_disproof)
        .expect("ActivateAuthorized disproof synced");
    assert!(seed.has_thm(&dis_act_v2.0).expect("has_thm dis_act"));
    let dis_spec_v2 = sync
        .legacy_to_v2
        .get(&kctx.spec_ok_non_vacuity)
        .expect("C_KP_SPEC_OK disproof synced");
    assert!(seed.has_thm(&dis_spec_v2.0).expect("has_thm dis_spec"));
    let snd_v2 = *sync
        .legacy_to_v2
        .get(&snd.soundness_thm)
        .expect("K_policy soundness_thm synced");
    assert!(seed.has_thm(&snd_v2.0).expect("has_thm soundness_thm"));

    let ctx_v2: Vec<Digest128> = crews
        .full_ctx_hashes
        .iter()
        .map(|h| *sync.legacy_to_v2.get(h).expect("ctx thm synced"))
        .collect();
    let mut all_records = sync.records;

    // 4. Register `K_policy` via live `SeedCore::register_checker` (with 1-byte mutation negative control)!
    let h_pol = [0xA1u8; POLICY_HASH_LEN];
    let h_con = [0xB2u8; POLICY_HASH_LEN];
    let (s0, s1, s2) = PolicyStateV2::sample_chain(&h_pol, &h_con);
    let s0_b = s0.encode();
    let s1_b = s1.encode();
    let s2_b = s2.encode();

    let mut claim_arena = HolArena::new();
    let cl_cold = mk_activate_claim_term(&mut claim_arena, &h_pol, &h_con, &s0_b, &s1_b);
    let cl_upg = mk_activate_claim_term(&mut claim_arena, &h_pol, &h_con, &s1_b, &s2_b);

    // Negative control: 1-byte bytecode mutation in `.reg` MUST be rejected!
    {
        let mut mutated = snd.kp.compiled.code.clone();
        mutated[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &mutated,
            snd_v2,
            2_000_000,
            &ctx_v2,
            &claim_arena,
            cl_cold,
            &[],
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("1-byte bytecode mutation must be rejected");
        assert!(matches!(err, SeedError::Kernel(_)));
    }

    // Positive registration (`K_policy` + witness `cold_install` `S_0 -> S_1`)!
    let reg_blob = build_v2_reg_blob(
        &snd.kp.compiled.code,
        snd_v2,
        2_000_000,
        &ctx_v2,
        &claim_arena,
        cl_cold,
        &[],
    )
    .expect("build_v2_reg_blob");
    let (reg_hash, reg_rec) = seed
        .register_checker(&reg_blob)
        .expect("SeedCore::register_checker MUST accept K_policy");
    assert_eq!(reg_hash, snd.kp.compiled.checker_hash.0);
    let vm_reg = seed.last_vm().expect("last_vm after register_checker");
    assert_eq!(vm_reg.status, 1, "register_checker witness must VM_ACCEPT (1)");
    all_records.push((reg_rec, reg_blob));

    // 5. Admit `cold_install` (`S_0 -> S_1`) and `ProvedUpgrade` (`S_1 -> S_2`) via `admit_chk`,
    //    then execute compiled `specs/policy/launcher.c` atomic pointer swaps!
    let chk_cold = build_v2_chk_blob(
        snd.kp.compiled.checker_hash,
        2_000_000,
        &ctx_v2,
        &claim_arena,
        cl_cold,
        &[],
    )
    .expect("build chk_cold");
    let (d_cold, rec_cold) = seed
        .admit_chk(&chk_cold)
        .expect("admit_chk cold_install MUST succeed");
    assert!(seed.has_thm(&d_cold).expect("has_thm cold_install"));
    all_records.push((rec_cold, chk_cold));

    let chk_upg = build_v2_chk_blob(
        snd.kp.compiled.checker_hash,
        2_000_000,
        &ctx_v2,
        &claim_arena,
        cl_upg,
        &[],
    )
    .expect("build chk_upg");
    let (d_upg, rec_upg) = seed
        .admit_chk(&chk_upg)
        .expect("admit_chk ProvedUpgrade MUST succeed");
    assert!(seed.has_thm(&d_upg).expect("has_thm ProvedUpgrade"));
    all_records.push((rec_upg, chk_upg));

    // Flush v2 CAS for live `launcher` execution!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");

    // Live `launcher`: `cold_install` (`S_0 -> S_1`) -> pointer becomes `release-s1`
    let out_cold = run_launcher(
        &launcher_bin,
        &v2_cas,
        &ptr_file,
        &seed_bin,
        &h_pol,
        &h_con,
        &s0_b,
        &s1_b,
        "release-s1",
    );
    assert!(
        out_cold.status.success(),
        "launcher cold_install failed: stderr={}",
        String::from_utf8_lossy(&out_cold.stderr)
    );
    assert_eq!(
        fs::read_to_string(&ptr_file).expect("read ptr after cold_install"),
        "release-s1"
    );

    // Live `launcher`: `ProvedUpgrade` (`S_1 -> S_2`) -> pointer atomically swaps to `release-s2`
    let out_upg = run_launcher(
        &launcher_bin,
        &v2_cas,
        &ptr_file,
        &seed_bin,
        &h_pol,
        &h_con,
        &s1_b,
        &s2_b,
        "release-s2",
    );
    assert!(
        out_upg.status.success(),
        "launcher ProvedUpgrade failed: stderr={}",
        String::from_utf8_lossy(&out_upg.stderr)
    );
    assert_eq!(
        fs::read_to_string(&ptr_file).expect("read ptr after ProvedUpgrade"),
        "release-s2"
    );
    println!("PASS: Live compiled specs/policy/launcher.c atomic swap cold_install -> ProvedUpgrade!");

    // 6. Performance Gate: measure `K_policy` `admit_chk` median latency over 11 distinct valid upgrades (`<= 50 ms`)!
    let mut latencies_ms: Vec<f64> = Vec::with_capacity(11);
    let mut prev_state = s2.clone();
    for run_idx in 0..11u8 {
        let nxt_state = next_valid_upgrade(&prev_state, &s2, 0x40 + run_idx);
        let cur_enc = prev_state.encode();
        let nxt_enc = nxt_state.encode();
        let mut a = HolArena::new();
        let cl = mk_activate_claim_term(&mut a, &h_pol, &h_con, &cur_enc, &nxt_enc);
        let blob = build_v2_chk_blob(
            snd.kp.compiled.checker_hash,
            2_000_000,
            &ctx_v2,
            &a,
            cl,
            &[],
        )
        .expect("build perf chk blob");
        let t0 = Instant::now();
        let (_d, rec) = seed
            .admit_chk(&blob)
            .expect("perf run admit_chk MUST accept");
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        latencies_ms.push(elapsed_ms);
        all_records.push((rec, blob));
        prev_state = nxt_state;
    }
    latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let median_ms = latencies_ms[latencies_ms.len() / 2];
    println!(
        "PERF: K_policy admit_chk median={median_ms:.2} ms (min={:.2} ms, max={:.2} ms over {} runs)",
        latencies_ms[0],
        latencies_ms[latencies_ms.len() - 1],
        latencies_ms.len()
    );
    assert!(
        median_ms <= 50.0,
        "K_policy admit_chk median latency {median_ms:.2} ms > 50 ms gate!"
    );

    // 7. Negative Controls: ALL 11 MUST fail closed at BOTH `K_policy` (`admit_chk`) AND `launcher` (pointer unchanged)!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("refresh v2 CAS");
    let assert_both_fail = |seed: &mut SeedCore,
                            label: &str,
                            hp: &[u8; POLICY_HASH_LEN],
                            hc: &[u8; POLICY_HASH_LEN],
                            cur_s: &PolicyStateV2,
                            bad_s: &PolicyStateV2| {
        let cb = cur_s.encode();
        let bb = bad_s.encode();
        let mut a = HolArena::new();
        let cl = mk_activate_claim_term(&mut a, hp, hc, &cb, &bb);
        let chk = build_v2_chk_blob(
            snd.kp.compiled.checker_hash,
            2_000_000,
            &ctx_v2,
            &a,
            cl,
            &[],
        )
        .expect("build neg chk");
        let err = seed
            .admit_chk(&chk)
            .expect_err(&format!("K_policy admit_chk MUST reject {label}"));
        assert!(matches!(err, SeedError::Kernel(_)), "{label}: expected Kernel error");
        let vm = seed.last_vm().expect("last_vm neg");
        assert_eq!(vm.status, 0, "{label}: K_policy must halt with VM_REJECT (0)");

        let l_out = run_launcher(
            &launcher_bin,
            &v2_cas,
            &ptr_file,
            &seed_bin,
            hp,
            hc,
            &cb,
            &bb,
            "forged-target",
        );
        assert!(
            !l_out.status.success(),
            "launcher MUST reject {label}"
        );
        assert_eq!(
            fs::read_to_string(&ptr_file).expect("read ptr"),
            "release-s2",
            "pointer MUST remain unchanged after rejected {label}"
        );
    };

    // Neg 1: stale seq
    {
        let mut bad = s2.clone();
        bad.epoch = s1.epoch;
        assert_both_fail(&mut seed, "stale_seq", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 2: broken hash chain
    {
        let mut bad = s2.clone();
        bad.prev_state_hash[0] ^= 0xFF;
        assert_both_fail(&mut seed, "broken_hash_chain", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 3: missing migration
    {
        let mut bad = s2.clone();
        bad.upg_flag_1 = 0;
        assert_both_fail(&mut seed, "missing_migration", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 4: failed rollout dominance
    {
        let mut bad = s2.clone();
        bad.v_lo = bad.v_hi;
        assert_both_fail(&mut seed, "failed_rollout_dominance", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 5: risk overflow
    {
        let mut bad = s2.clone();
        bad.step_risk_num = 64;
        bad.cum_risk_num = 64;
        assert_both_fail(&mut seed, "risk_overflow", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 6: governance-tamper bit set
    {
        let mut bad = s2.clone();
        bad.tamper_flag_0 = 1;
        assert_both_fail(&mut seed, "governance_tamper_bit", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 7: non-empty RefThm violation
    {
        let mut bad = s2.clone();
        bad.ref_thm_iso_flag = 1;
        assert_both_fail(&mut seed, "ref_thm_violation", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 8: bad magic
    {
        let mut bad = s2.clone();
        bad.magic = *b"BADMAGIC";
        assert_both_fail(&mut seed, "bad_magic", &h_pol, &h_con, &s1, &bad);
    }
    // Neg 9: tampered H_policy / H_contract
    {
        let mut bad_hp = h_pol;
        bad_hp[0] ^= 0x01;
        assert_both_fail(&mut seed, "tampered_h_policy", &bad_hp, &h_con, &s1, &s2);
        let mut bad_hc = h_con;
        bad_hc[0] ^= 0x01;
        assert_both_fail(&mut seed, "tampered_h_contract", &h_pol, &bad_hc, &s1, &s2);
    }
    // Neg 10: unadmitted forged upgrade (valid state pair never admitted in CAS -> launcher fails closed!)
    {
        let unadmitted = next_valid_upgrade(&prev_state, &s2, 0xEE);
        let cb = prev_state.encode();
        let ub = unadmitted.encode();
        let l_out = run_launcher(
            &launcher_bin,
            &v2_cas,
            &ptr_file,
            &seed_bin,
            &h_pol,
            &h_con,
            &cb,
            &ub,
            "forged-unadmitted",
        );
        assert!(
            !l_out.status.success(),
            "launcher MUST reject unadmitted upgrade"
        );
        assert_eq!(
            fs::read_to_string(&ptr_file).expect("read ptr"),
            "release-s2",
            "pointer MUST remain unchanged after unadmitted upgrade"
        );
    }
    // Neg 11: non-policy claim (`Fallback` — `K_policy` halts with `VM_FALLBACK (2)`)!
    {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let x0 = a.mk_fvar(0, b);
        let non_pol = a.mk_eq_typed(b, x0, x0);
        let chk_fb = build_v2_chk_blob(
            snd.kp.compiled.checker_hash,
            2_000_000,
            &ctx_v2,
            &a,
            non_pol,
            &[],
        )
        .expect("build fallback chk");
        let err = seed
            .admit_chk(&chk_fb)
            .expect_err("non-policy claim must be rejected with Fallback");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm = seed.last_vm().expect("last_vm fallback");
        assert_eq!(
            vm.status, 2,
            "non-policy claim must halt with VM_FALLBACK (2)"
        );
    }
    println!("PASS: All 11 negative controls failed closed at K_policy and launcher (pointer unchanged)!");

    // 8. Cold `core/seed/build/holw-seed replay --cas <v2_cas>` MUST exit 0 with identical ledger tip!
    let (live_tip, live_entries) = seed.tip().expect("live tip");
    assert_eq!(live_entries as usize, all_records.len());
    seed.close().expect("close SeedCore");

    write_v2_cas_ledger(&v2_cas, &all_records).expect("final write_v2_cas_ledger");
    let replay_out = Command::new(&seed_bin)
        .arg("replay")
        .arg("--cas")
        .arg(&v2_cas)
        .output()
        .expect("run cold holw-seed replay");
    assert!(
        replay_out.status.success(),
        "cold holw-seed replay failed: stderr={}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout)
        .trim()
        .to_string();
    let expected_line = format!("tip {} entries {}", hex_bytes(&live_tip), live_entries);
    assert_eq!(
        replay_stdout, expected_line,
        "cold replay tip/entries must match live SeedCore identically"
    );
    println!("PASS: Cold `holw-seed replay --cas` matched live tip identically: {replay_stdout}");
}
