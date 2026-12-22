//! Stage 4 PR-49 Shard A2 Live E2E Test: Genuine Non-Vacuous Phase-2-Verified
//! ChkISA `K_1` (`Poly34` 34-probe) and `K_2` (`Poly34` Horner certificate) Checkers
//! against live C99 `core/seed/build/holw-seed`.
//!
//! Verifies end-to-end:
//! 1. `SeedCore::defgraph() == PIN_REFLECT_DEFGRAPH` (`used_axioms <= 0x07`, `hyps = 0`).
//! 2. Non-vacuity disproof `⊢ ¬C_P34_EQUIV(x+1, x+2)` admitted & verified live (`0x07`, `hyps = 0`).
//! 3. Genuine Phase-2-verified `K_1` and `K_2` soundness theorems synthesized via `CheckerForge`
//!    (reusing `Poly34SharedProofs` via `RefThm`) and registered live (`SeedCore::register_checker`).
//! 4. ALL 5 mandatory negative controls rejected live on BOTH `K_1` and `K_2`:
//!    - NC1 (`-10`): 1-byte bytecode mutation on `K_1` & `K_2`.
//!    - NC2 (`-12`, `vm_status=0`): `x & 63` impostor (`C_P34_AND63`).
//!    - NC3 (`-12`, `vm_status=0`): false polynomial (`x+1 == x+2`) & 1-byte mutated certificate.
//!    - NC4 (`-12`, `vm_status=0`): missing Rule 5.4 `ctx` & tampered Rule 5.4 `ctx`.
//!    - NC5 (`-12`, `vm_status=2`): non-`Poly34` fallback (`x = x` on `Bool`).
//! 5. 30-claim `Poly34` corpus & `>= 10.0x` speedup perf gate: live `SeedCore` admission
//!    time for `K_0` (direct `.holb`), `K_1` (`.chk`), and `K_2` (`.chk`), asserting BOTH
//!    `k0_ms / k1_ms >= 10.0` AND `k0_ms / k2_ms >= 10.0`.
//! 6. Cold genesis `holw-seed replay --cas` + `holw-seed has-thm --cas` exit `0` with
//!    exact `tip` & `entries` match.

use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use archive_theories::logic::TheoryArena;
use checker_forge::k_poly34::{
    admit_poly34_shared_proofs, build_k1_poly34_checker, build_k2_horner_checker,
    build_poly34_30_claim_corpus, encode_k1_cert, encode_k2_horner_cert, mk_p34_equiv,
    prove_poly34_claim_k0, register_p34_sigs, synthesize_k1_soundness, synthesize_k2_soundness,
    PolyExpr,
};
use checker_forge::{
    admit_cf_ram_theorems, build_v2_chk_blob, build_v2_reg_blob, sync_core_to_seed,
    verify_soundness_template_exact, write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, Digest128, V2Error, ALLOWED_AXIOMS_V2,
};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr49_poly34_{tag}_{}_{nanos}",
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

fn build_p34_claim_arena(lhs: &PolyExpr, rhs: &PolyExpr) -> (TheoryArena, holw_core::hol::TermId) {
    let mut a = TheoryArena::new();
    register_p34_sigs(&mut a);
    let lp = lhs.to_hol_term(&mut a);
    let rq = rhs.to_hol_term(&mut a);
    let cl = mk_p34_equiv(&mut a, lp, rq);
    (a, cl)
}

#[test]
fn pr49_poly34_k1_k2_live_seed_e2e_and_perf_gate() {
    let t_start = Instant::now();
    let legacy_cas = make_temp_dir("legacy");
    let v2_cas = make_temp_dir("v2");

    // 1. Admit shared Poly34 theory, non-vacuity disproofs, and genuine Phase-2 soundness
    //    proofs for BOTH `K_1` and `K_2` (reusing `shared` via `RefThm`).
    let mut core = Core::open(&legacy_cas).expect("open legacy Core");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("admit bundle");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit ram");
    let shared = admit_poly34_shared_proofs(&mut core, &bundle, &ram).expect("admit shared");

    let k1 = build_k1_poly34_checker(&shared.rctx.sig_ctx_bytes).expect("build K_1");
    let k2 = build_k2_horner_checker(&shared.rctx.sig_ctx_bytes).expect("build K_2");

    let h_k1 = synthesize_k1_soundness(&mut core, &bundle, &ram, &shared, &k1)
        .expect("synthesize K_1 soundness");
    let h_k2 = synthesize_k2_soundness(&mut core, &bundle, &ram, &shared, &k2)
        .expect("synthesize K_2 soundness");

    verify_soundness_template_exact(&core, h_k1, &k1.compiled.code).expect("verify K_1 template");
    verify_soundness_template_exact(&core, h_k2, &k2.compiled.code).expect("verify K_2 template");

    let k1_obj = core.kernel().get_thm(&h_k1).expect("K_1 thm");
    let k2_obj = core.kernel().get_thm(&h_k2).expect("K_2 thm");
    assert_eq!(k1_obj.used_axioms.0 & !0x07, 0);
    assert_eq!(k2_obj.used_axioms.0 & !0x07, 0);
    assert!(k1_obj.hyps.is_empty());
    assert!(k2_obj.hyps.is_empty());

    let disproof_obj = core
        .kernel()
        .get_thm(&shared.disproofs.disproof_x1_eq_x2)
        .expect("disproof thm");
    assert_eq!(disproof_obj.used_axioms.0 & !0x07, 0);
    assert!(disproof_obj.hyps.is_empty());

    println!(
        "Synthesized K_1 ({} instrs, axioms=0x{:02x}) & K_2 ({} instrs, axioms=0x{:02x}) in {:.2}s",
        k1.compiled.code.len() / 4,
        k1_obj.used_axioms.0,
        k2.compiled.code.len() / 4,
        k2_obj.used_axioms.0,
        t_start.elapsed().as_secs_f64()
    );

    // 2. Sync base CAS ledger into TWO live `SeedCore` instances:
    //    - `seed` for live `K_1` & `K_2` registration, negative controls, 30-claim `.chk`, and cold replay
    //    - `seed_k0` for live `K_0` 30-claim direct `.holb` admission timing
    let base_entry_count = core.entries().len();
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute_pin_reflect_defgraph");

    let mut seed = SeedCore::spawn().expect("spawn live holw-seed (K_1/K_2)");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);
    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must match PIN_REFLECT_DEFGRAPH"
    );

    let mut seed_k0 = SeedCore::spawn().expect("spawn live holw-seed (K_0)");
    let mut sync_k0 =
        sync_core_to_seed(&core, &legacy_cas, &mut seed_k0).expect("sync_core_to_seed (K_0)");
    assert_eq!(sync_k0.max_axioms & !ALLOWED_AXIOMS_V2, 0);

    // Verify non-vacuity disproofs are admitted live in `seed` with `used_axioms <= 0x07`.
    let disproof_v2 = *sync
        .legacy_to_v2
        .get(&shared.disproofs.disproof_x1_eq_x2)
        .expect("disproof v2 digest");
    assert!(seed.has_thm(&disproof_v2.0).expect("has_thm disproof"));
    let (disproof_ax, _) = seed.thm_canon(&disproof_v2.0).expect("thm_canon disproof");
    assert_eq!(disproof_ax & !ALLOWED_AXIOMS_V2, 0);
    println!(
        "Non-vacuity disproof `⊢ ¬C_P34_EQUIV(x+1, x+2)` VERIFIED live: thm_hash={}, used_axioms=0x{:02x}",
        hex128(&disproof_v2.0),
        disproof_ax
    );

    let sound_k1_v2 = *sync.legacy_to_v2.get(&h_k1).expect("K_1 sound v2");
    let sound_k2_v2 = *sync.legacy_to_v2.get(&h_k2).expect("K_2 sound v2");
    assert!(seed.has_thm(&sound_k1_v2.0).expect("has_thm K_1 sound"));
    assert!(seed.has_thm(&sound_k2_v2.0).expect("has_thm K_2 sound"));

    let ctx_digests: Vec<Digest128> = shared
        .rctx
        .ctx_hashes
        .iter()
        .map(|h| *sync.legacy_to_v2.get(h).expect("ctx thm v2"))
        .collect();
    let mut all_records = sync.records;

    // Build 30-claim Poly34 corpus and pick claim 0 as registration smoke witness.
    let corpus = build_poly34_30_claim_corpus();
    assert_eq!(corpus.len(), 30);
    let (smoke_arena, smoke_cl) = build_p34_claim_arena(&corpus[0].lhs, &corpus[0].rhs);
    let smoke_cert_k1 = encode_k1_cert(&corpus[0].probes);
    let smoke_cert_k2 = encode_k2_horner_cert(&corpus[0].coeffs_desc);
    const CHK_FUEL: u64 = 2_000_000;

    // 3. Negative Control 1 (`-10`): 1-byte bytecode mutation on BOTH `K_1` and `K_2`.
    for (name, code, sound_v2, cert) in [
        ("K_1", &k1.compiled.code, sound_k1_v2, &smoke_cert_k1),
        ("K_2", &k2.compiled.code, sound_k2_v2, &smoke_cert_k2),
    ] {
        let mut bad_code = code.clone();
        bad_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &bad_code,
            sound_v2,
            CHK_FUEL,
            &ctx_digests,
            &smoke_arena,
            smoke_cl,
            cert,
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("1-byte bytecode mutation must be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-10)),
            "{name} NC1 expected Kernel(-10), got {err:?}"
        );
        println!("NC1 PASS ({name} 1-byte bytecode tamper rejected): {err}");
    }

    // 4. Register BOTH `K_1` and `K_2` live!
    let reg_k1 = build_v2_reg_blob(
        &k1.compiled.code,
        sound_k1_v2,
        CHK_FUEL,
        &ctx_digests,
        &smoke_arena,
        smoke_cl,
        &smoke_cert_k1,
    )
    .expect("build reg_k1");
    let (k1_hash, k1_rec) = seed.register_checker(&reg_k1).expect("register K_1");
    assert_eq!(k1_hash, k1.compiled.checker_hash.0);
    all_records.push((k1_rec, reg_k1));

    let reg_k2 = build_v2_reg_blob(
        &k2.compiled.code,
        sound_k2_v2,
        CHK_FUEL,
        &ctx_digests,
        &smoke_arena,
        smoke_cl,
        &smoke_cert_k2,
    )
    .expect("build reg_k2");
    let (k2_hash, k2_rec) = seed.register_checker(&reg_k2).expect("register K_2");
    assert_eq!(k2_hash, k2.compiled.checker_hash.0);
    all_records.push((k2_rec, reg_k2));

    println!(
        "Registered K_1 ({} instrs, hash={})",
        k1.compiled.code.len() / 4,
        hex128(&k1_hash)
    );
    println!(
        "Registered K_2 ({} instrs, hash={})",
        k2.compiled.code.len() / 4,
        hex128(&k2_hash)
    );

    // 5. Negative Controls 2..5 live on BOTH `K_1` and `K_2`:
    let (and63_arena, and63_cl) = build_p34_claim_arena(&PolyExpr::Var, &PolyExpr::And63);
    let and63_cert_k1 = encode_k1_cert(&PolyExpr::Var.probes34());
    let and63_cert_k2 = encode_k2_horner_cert(&[1, 0]);

    let e_x1 = PolyExpr::add(PolyExpr::Var, PolyExpr::Lit(1));
    let e_x2 = PolyExpr::add(PolyExpr::Var, PolyExpr::Lit(2));
    let (false_arena, false_cl) = build_p34_claim_arena(&e_x1, &e_x2);
    let false_cert_k1 = encode_k1_cert(&e_x1.probes34());
    let false_cert_k2 = encode_k2_horner_cert(&[1, 1]);

    let mut bad_cert_k1 = smoke_cert_k1.clone();
    bad_cert_k1[8] ^= 0x01;
    let mut bad_cert_k2 = smoke_cert_k2.clone();
    bad_cert_k2[8] ^= 0x01;

    let mut tampered_ctx = ctx_digests.clone();
    tampered_ctx[0] = disproof_v2;

    let (non_p34_arena, non_p34_cl) = {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let x = a.mk_fvar(0, b);
        let eq = a.mk_eq_typed(b, x, x);
        (a, eq)
    };

    for (name, chash, cert_ok, cert_and63, cert_false, cert_mut) in [
        (
            "K_1",
            k1.compiled.checker_hash,
            &smoke_cert_k1,
            &and63_cert_k1,
            &false_cert_k1,
            &bad_cert_k1,
        ),
        (
            "K_2",
            k2.compiled.checker_hash,
            &smoke_cert_k2,
            &and63_cert_k2,
            &false_cert_k2,
            &bad_cert_k2,
        ),
    ] {
        // NC2: `x & 63` impostor (`-12`, `vm_status=0`)
        let chk_nc2 = build_v2_chk_blob(
            chash,
            CHK_FUEL,
            &ctx_digests,
            &and63_arena,
            and63_cl,
            cert_and63,
        )
        .expect("build NC2");
        let err = seed.admit_chk(&chk_nc2).expect_err("NC2 must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} NC2 expected Kernel(-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm NC2");
        assert_eq!(vm.status, 0, "{name} NC2 must VM_REJECT (0)");
        println!("NC2 PASS ({name} x&63 impostor rejected): {err}, vm_status={}", vm.status);

        // NC3a: false polynomial `x+1 == x+2` (`-12`, `vm_status=0`)
        let chk_nc3a = build_v2_chk_blob(
            chash,
            CHK_FUEL,
            &ctx_digests,
            &false_arena,
            false_cl,
            cert_false,
        )
        .expect("build NC3a");
        let err = seed.admit_chk(&chk_nc3a).expect_err("NC3a must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} NC3a expected Kernel(-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm NC3a");
        assert_eq!(vm.status, 0, "{name} NC3a must VM_REJECT (0)");

        // NC3b: mutated cert on valid claim (`-12`, `vm_status=0`)
        let chk_nc3b = build_v2_chk_blob(
            chash,
            CHK_FUEL,
            &ctx_digests,
            &smoke_arena,
            smoke_cl,
            cert_mut,
        )
        .expect("build NC3b");
        let err = seed.admit_chk(&chk_nc3b).expect_err("NC3b must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} NC3b expected Kernel(-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm NC3b");
        assert_eq!(vm.status, 0, "{name} NC3b must VM_REJECT (0)");
        println!(
            "NC3 PASS ({name} false poly & mutated cert rejected): {err}, vm_status={}",
            vm.status
        );

        // NC4a: missing Rule 5.4 `ctx` (`-12`, `vm_status=0`)
        let chk_nc4a = build_v2_chk_blob(chash, CHK_FUEL, &[], &smoke_arena, smoke_cl, cert_ok)
            .expect("build NC4a");
        let err = seed.admit_chk(&chk_nc4a).expect_err("NC4a must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} NC4a expected Kernel(-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm NC4a");
        assert_eq!(vm.status, 0, "{name} NC4a must VM_REJECT (0)");

        // NC4b: tampered Rule 5.4 `ctx` (`-12`, `vm_status=0`)
        let chk_nc4b = build_v2_chk_blob(
            chash,
            CHK_FUEL,
            &tampered_ctx,
            &smoke_arena,
            smoke_cl,
            cert_ok,
        )
        .expect("build NC4b");
        let err = seed.admit_chk(&chk_nc4b).expect_err("NC4b must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} NC4b expected Kernel(-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm NC4b");
        assert_eq!(vm.status, 0, "{name} NC4b must VM_REJECT (0)");
        println!(
            "NC4 PASS ({name} missing & tampered ctx rejected): {err}, vm_status={}",
            vm.status
        );

        // NC5: non-Poly34 claim fallback (`-12`, `vm_status=2`)
        let chk_nc5 = build_v2_chk_blob(
            chash,
            CHK_FUEL,
            &ctx_digests,
            &non_p34_arena,
            non_p34_cl,
            cert_ok,
        )
        .expect("build NC5");
        let err = seed.admit_chk(&chk_nc5).expect_err("NC5 must fail");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} NC5 expected Kernel(-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm NC5");
        assert_eq!(vm.status, 2, "{name} NC5 must VM_FALLBACK (2)");
        println!(
            "NC5 PASS ({name} non-Poly34 fallback rejected): {err}, vm_status={}",
            vm.status
        );
    }

    // 6. 30-claim `Poly34` corpus & `>= 10.0x` Speedup vs `K_0` Perf Gate!
    //    First generate all 30 `K_0` proofs in legacy `core` and transcode their `.holb` blobs.
    let mut k0_claim_legacy_hashes = Vec::with_capacity(30);
    for claim in &corpus {
        let (h_cl, _) = prove_poly34_claim_k0(&mut core, &bundle, &shared.p34, &shared.eval, claim)
            .expect("prove_poly34_claim_k0");
        k0_claim_legacy_hashes.push(h_cl);
    }
    let cas_store = CasStore::open(&legacy_cas).expect("open CasStore");
    let k0_entries = &core.entries()[base_entry_count..];
    let mut k0_v2_blobs: Vec<([u8; 32], Vec<u8>)> = Vec::with_capacity(k0_entries.len());
    for entry in k0_entries {
        let legacy_blob = cas_store
            .get_holb(&entry.proof_hash)
            .expect("read K_0 holb");
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob).expect("decode K_0 holb");
        let v2_blob = encode_holb_v2_from_legacy(&arena, &ops, |h| {
            if let Some(&d) = sync_k0.legacy_to_v2.get(h) {
                return Ok(d);
            }
            let thm = core
                .kernel()
                .get_thm(h)
                .ok_or_else(|| V2Error::InvalidArg("missing K_0 prereq".into()))?;
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
        })
        .expect("transcode K_0 holb v2");
        let thm = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .expect("K_0 thm in kernel");
        let d_v2 =
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl).expect("hash K_0 thm v2");
        sync_k0.legacy_to_v2.insert(entry.thm_hash, d_v2);
        k0_v2_blobs.push((entry.thm_hash, v2_blob));
    }

    // Time live `K_0` admission into `seed_k0` across all 30 claims!
    let t_k0 = Instant::now();
    for (_, blob) in &k0_v2_blobs {
        seed_k0.admit_holb(blob).expect("seed_k0 admit_holb");
    }
    let k0_ms = t_k0.elapsed().as_secs_f64() * 1_000.0;
    for h_cl in &k0_claim_legacy_hashes {
        let d = sync_k0.legacy_to_v2.get(h_cl).expect("K_0 claim v2");
        assert!(seed_k0.has_thm(&d.0).expect("seed_k0 has_thm claim"));
    }
    seed_k0.close().expect("close seed_k0");

    // Pre-build all 30 `K_1` and `K_2` `.chk` blobs and expected claim digests.
    let mut expected_claim_digests = Vec::with_capacity(30);
    let mut k1_chk_blobs = Vec::with_capacity(30);
    let mut k2_chk_blobs = Vec::with_capacity(30);
    for claim in &corpus {
        let (a, cl) = build_p34_claim_arena(&claim.lhs, &claim.rhs);
        let d_exp = hash_v2_thm_from_legacy(&a, cl).expect("hash claim v2");
        expected_claim_digests.push(d_exp);

        let cert1 = encode_k1_cert(&claim.probes);
        let chk1 = build_v2_chk_blob(
            k1.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &a,
            cl,
            &cert1,
        )
        .expect("build K_1 chk");
        k1_chk_blobs.push(chk1);

        let cert2 = encode_k2_horner_cert(&claim.coeffs_desc);
        let chk2 = build_v2_chk_blob(
            k2.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &a,
            cl,
            &cert2,
        )
        .expect("build K_2 chk");
        k2_chk_blobs.push(chk2);
    }

    // Time live `K_1` admission across all 30 claims!
    let t_k1 = Instant::now();
    let mut k1_results = Vec::with_capacity(30);
    for chk1 in &k1_chk_blobs {
        let res = seed.admit_chk(chk1).expect("seed admit_chk K_1");
        k1_results.push(res);
    }
    let k1_ms = t_k1.elapsed().as_secs_f64() * 1_000.0;
    for ((d_adm, rec), (d_exp, chk1)) in k1_results
        .into_iter()
        .zip(expected_claim_digests.iter().zip(k1_chk_blobs))
    {
        assert_eq!(d_adm, d_exp.0, "K_1 admitted digest mismatch");
        all_records.push((rec, chk1));
    }

    // Time live `K_2` admission across all 30 claims!
    let t_k2 = Instant::now();
    let mut k2_results = Vec::with_capacity(30);
    for chk2 in &k2_chk_blobs {
        let res = seed.admit_chk(chk2).expect("seed admit_chk K_2");
        k2_results.push(res);
    }
    let k2_ms = t_k2.elapsed().as_secs_f64() * 1_000.0;
    for ((d_adm, rec), (d_exp, chk2)) in k2_results
        .into_iter()
        .zip(expected_claim_digests.iter().zip(k2_chk_blobs))
    {
        assert_eq!(d_adm, d_exp.0, "K_2 admitted digest mismatch");
        all_records.push((rec, chk2));
    }

    let k1_speedup = k0_ms / k1_ms;
    let k2_speedup = k0_ms / k2_ms;
    println!(
        "30-claim Poly34 live SeedCore perf: K_0={k0_ms:.2} ms ({} .holb), K_1={k1_ms:.2} ms ({k1_speedup:.2}x), K_2={k2_ms:.2} ms ({k2_speedup:.2}x)",
        k0_v2_blobs.len()
    );
    assert!(
        k1_speedup >= 10.0,
        "K_1 speedup {k1_speedup:.2}x must be >= 10.0x vs K_0"
    );
    assert!(
        k2_speedup >= 10.0,
        "K_2 speedup {k2_speedup:.2}x must be >= 10.0x vs K_0"
    );

    let (live_tip, live_entries) = seed.tip().expect("live tip");
    seed.close().expect("close live SeedCore");

    // 7. Cold genesis `holw-seed replay --cas` + `holw-seed has-thm --cas`!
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
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout)
        .trim()
        .to_string();
    assert_eq!(
        replay_stdout,
        format!("tip {} entries {}", hex128(&live_tip), live_entries),
        "cold replay tip/entries mismatch"
    );

    // Check `has-thm --cas` for non-vacuity disproof and all 30 claims.
    let disproof_has = Command::new(&seed_bin)
        .args(["has-thm", "--cas"])
        .arg(&v2_cas)
        .arg(hex128(&disproof_v2.0))
        .output()
        .expect("holw-seed has-thm disproof");
    assert!(disproof_has.status.success(), "has-thm disproof failed");
    for d in &expected_claim_digests {
        let out = Command::new(&seed_bin)
            .args(["has-thm", "--cas"])
            .arg(&v2_cas)
            .arg(hex128(&d.0))
            .output()
            .expect("holw-seed has-thm claim");
        assert!(out.status.success(), "has-thm claim failed");
    }

    println!(
        "Cold genesis `holw-seed replay --cas` + 31 `has-thm` PASS: {replay_stdout} (total wall={:.2}s)",
        t_start.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}

#[test]
fn debug_entry_1826() {
    let legacy_cas = make_temp_dir("dbg1826");
    let mut core = Core::open(&legacy_cas).expect("open");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("bundle");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("ram");
    let shared = admit_poly34_shared_proofs(&mut core, &bundle, &ram).expect("shared");
    println!("after shared: {} entries", core.entries().len());
    let k1 = build_k1_poly34_checker(&shared.rctx.sig_ctx_bytes).expect("k1");
    let _h_k1 = synthesize_k1_soundness(&mut core, &bundle, &ram, &shared, &k1).expect("h_k1");
    println!("after k1: {} entries", core.entries().len());
    let mut seed = SeedCore::spawn().expect("spawn");
    match sync_core_to_seed(&core, &legacy_cas, &mut seed) {
        Ok(s) => println!("k1 sync OK: {} records", s.records.len()),
        Err(e) => {
            println!("k1 sync ERR: {e}");
            let cas = CasStore::open(&legacy_cas).expect("cas");
            for idx in 1820..core.entries().len().min(1835) {
                let ent = &core.entries()[idx];
                let blob = cas.get_holb(&ent.proof_hash).expect("holb");
                let mut a = HolArena::new();
                let ops = decode_holb(&mut a, &blob).expect("dec");
                println!("entry {idx}: entry_id={}, proof_bytes={}, n_ops={}", ent.entry_id, blob.len(), ops.len());
            }
        }
    }
    let _ = seed.close();
    let _ = std::fs::remove_dir_all(&legacy_cas);
}

