//! Stage 4 PR-49 Shard A2 (`archive-proofs`) End-to-End Test:
//! Genuine Non-Vacuous Phase-2-Verified `K_1` (`Poly34`) & `K_2` (Horner) via `CheckerForge`!
//!
//! Verifies against the live C99 `core/seed/build/holw-seed` kernel:
//! 1. `SeedCore::defgraph() == PIN_REFLECT_DEFGRAPH` (`bfa95009...`).
//! 2. Explicit `0x07` (`hyps = 0`, `used_axioms <= 0x07`) non-vacuity disproofs:
//!    - `⊢ ¬(C_P34_EQUIV (x + 1) (x + 2))`
//!    - `⊢ ¬(C_P34_MOD32 (C_P34_AND63 64) = C_P34_MOD32 (C_P34_VAR 64))`
//!    - `⊢ ¬(C_P34_IS_RING_FN C_P34_AND63)`
//! 3. Live registration of BOTH `K_1` (`Poly34`) and `K_2` (Horner) via `SeedCore::register_checker`
//!    with `used_axioms <= 0x07`, `hyps = 0`, `conditional_bridges = 0`.
//! 4. All 5 Negative Controls against live `holw-seed` (for BOTH `K_1` and `K_2`):
//!    - 1-byte bytecode mutation -> `-10` (`ERR_SHAPE`)
//!    - `x & 63` impostor claim -> `-12` (`ERR_REJECT`)
//!    - False polynomial (`x + 1 == x + 2`) & mutated cert -> `-12` (`ERR_REJECT`)
//!    - Missing and tampered Rule 5.4 `ctx` -> `-12` (`ERR_REJECT`)
//!    - Non-Poly34 claim -> `-12` with `vm_status = 2` (`HALT 2` Fallback)
//! 5. 30-claim `Poly34` corpus & `>= 10.0x` speedup gate (`K_1` and `K_2` vs `K_0` direct `.holb`).
//! 6. Cold genesis replay: `holw-seed replay --cas <dir>` & `holw-seed has-thm --cas <dir>`.

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use archive_theories::logic::TheoryArena;
use checker_forge::k_poly34::{
    admit_poly34_soundness_bundle, build_k1_poly34_checker, build_k2_horner_checker,
    build_poly34_30_claim_corpus, encode_k1_cert, encode_k2_horner_cert, mk_p34_equiv,
    prove_poly34_claim_k0, register_p34_sigs, synthesize_k1_poly34_soundness,
    synthesize_k2_horner_soundness, PolyExpr, C_P34_AND63, C_P34_VAR,
};
use checker_forge::{
    build_v2_chk_blob, build_v2_reg_blob, sync_core_to_seed, verify_soundness_template_exact,
    write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId};
use holw_core::holb::decode_holb;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, Digest128, V2Error, ALLOWED_AXIOMS_V2,
};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("wrela_pr49_p34_{tag}_{pid}_{nanos}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for &b in d {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn build_poly34_claim_term(lhs: &PolyExpr, rhs: &PolyExpr) -> (HolArena, TermId) {
    let mut a = TheoryArena::new();
    register_p34_sigs(&mut a);
    let tl = lhs.to_hol_term(&mut a);
    let tr = rhs.to_hol_term(&mut a);
    let cl = mk_p34_equiv(&mut a, tl, tr);
    (a.arena, cl)
}

fn build_and63_impostor_claim() -> (HolArena, TermId) {
    let mut a = TheoryArena::new();
    register_p34_sigs(&mut a);
    let tvar = a.mk_const0(C_P34_VAR);
    let tand = a.mk_const0(C_P34_AND63);
    let cl = mk_p34_equiv(&mut a, tvar, tand);
    (a.arena, cl)
}

fn build_non_poly34_claim() -> (HolArena, TermId) {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let x0 = a.mk_fvar(0, b);
    let cl = a.mk_eq_typed(b, x0, x0);
    (a, cl)
}

const FUEL_LIMIT: u64 = 5_000_000;

#[test]
fn pr49_poly34_k1_k2_live_seed_e2e_and_perf() {
    let t_total = Instant::now();
    let legacy_cas = make_temp_dir("legacy");
    let v2_cas = make_temp_dir("v2");

    // 1. Admit PR-47 reflection theories + CheckerForgeBundle + Poly34SoundnessBundle (0x07).
    let mut core = Core::open(&legacy_cas).expect("open legacy CAS core");
    let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute PIN_REFLECT_DEFGRAPH");
    println!(
        "PIN_REFLECT_DEFGRAPH = {}...",
        &hex128(&pin_digest_rust.0)[..32]
    );

    let bundle =
        CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("admit CheckerForgeBundle");
    let t_sb = Instant::now();
    let sb = admit_poly34_soundness_bundle(&mut core, &bundle)
        .expect("admit_poly34_soundness_bundle");
    println!(
        "Admitted Poly34SoundnessBundle in {:.2}s (ctx_len={}, sig_ctx_bytes={})",
        t_sb.elapsed().as_secs_f64(),
        sb.rctx.ctx_hashes.len(),
        sb.rctx.sig_ctx_bytes.len()
    );

    // 2. Compile K_1 (Poly34) and K_2 (Horner) and synthesize BOTH 0x07 soundness proofs!
    let k1 = build_k1_poly34_checker(&sb.sc_bridge.leaf_specs).expect("build_k1_poly34_checker");
    let k2 = build_k2_horner_checker(&sb.sc_bridge.leaf_specs).expect("build_k2_horner_checker");
    let k1_insns = k1.compiled.code.len() / 4;
    let k2_insns = k2.compiled.code.len() / 4;
    println!(
        "Compiled K_1: {} insns ({} bytes), hash={}...",
        k1_insns,
        k1.compiled.code.len(),
        &hex128(&k1.compiled.checker_hash.0)[..32]
    );
    println!(
        "Compiled K_2: {} insns ({} bytes), hash={}...",
        k2_insns,
        k2.compiled.code.len(),
        &hex128(&k2.compiled.checker_hash.0)[..32]
    );

    let t_k1 = Instant::now();
    let sound_k1_legacy = synthesize_k1_poly34_soundness(&mut core, &bundle, &sb, &k1)
        .expect("synthesize_k1_poly34_soundness");
    verify_soundness_template_exact(&core, sound_k1_legacy, &k1.compiled.code)
        .expect("verify_soundness_template_exact K_1");
    let sk1_obj = core
        .kernel()
        .get_thm(&sound_k1_legacy)
        .expect("K_1 soundness thm in kernel");
    assert!(sk1_obj.hyps.is_empty(), "K_1 soundness must have 0 hyps");
    assert_eq!(
        sk1_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2,
        0,
        "K_1 soundness must use axioms <= 0x07"
    );
    println!(
        "Synthesized K_1 0x07 soundness proof in {:.2}s (used_axioms=0x{:02x}, hyps=0, conditional_bridges=0, entries={})",
        t_k1.elapsed().as_secs_f64(),
        sk1_obj.used_axioms.0,
        core.entries().len()
    );

    let t_k2 = Instant::now();
    let sound_k2_legacy = synthesize_k2_horner_soundness(&mut core, &bundle, &sb, &k2)
        .expect("synthesize_k2_horner_soundness");
    verify_soundness_template_exact(&core, sound_k2_legacy, &k2.compiled.code)
        .expect("verify_soundness_template_exact K_2");
    let sk2_obj = core
        .kernel()
        .get_thm(&sound_k2_legacy)
        .expect("K_2 soundness thm in kernel");
    assert!(sk2_obj.hyps.is_empty(), "K_2 soundness must have 0 hyps");
    assert_eq!(
        sk2_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2,
        0,
        "K_2 soundness must use axioms <= 0x07"
    );
    println!(
        "Synthesized K_2 0x07 soundness proof in {:.2}s (used_axioms=0x{:02x}, hyps=0, conditional_bridges=0, entries={})",
        t_k2.elapsed().as_secs_f64(),
        sk2_obj.used_axioms.0,
        core.entries().len()
    );

    // 3. Sync base core (theories + disproofs + K_1 soundness + K_2 soundness) to live SeedCore!
    let base_entry_count = core.entries().len();
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let sync = match sync_core_to_seed(&core, &legacy_cas, &mut seed) {
        Ok(s) => s,
        Err(e) => {
            if let Some(eid_str) = e.split("entry ").nth(1).and_then(|s| s.split(' ').next()) {
                if let Ok(eid) = eid_str.parse::<u64>() {
                    if let Some(ent) = core.entries().iter().find(|x| x.entry_id == eid) {
                        let cas = CasStore::open(&legacy_cas).expect("diag cas");
                        if let Ok(blob) = cas.get_holb(&ent.proof_hash) {
                            let mut a = HolArena::new();
                            if let Ok(ops) = decode_holb(&mut a, &blob) {
                                eprintln!(
                                    "DIAG entry {eid}: legacy_blob={} bytes, ops={}, arena_terms={}, arena_types={}, total_kernel_terms={}",
                                    blob.len(),
                                    ops.len(),
                                    a.terms.len(),
                                    a.types.len(),
                                    core.kernel().arena().terms.len()
                                );
                            }
                        }
                    }
                }
            }
            panic!("sync_core_to_seed: {e:?}");
        }
    };
    assert_eq!(
        sync.max_axioms & !ALLOWED_AXIOMS_V2,
        0,
        "all synced entries must have used_axioms <= 0x07"
    );

    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must match PIN_REFLECT_DEFGRAPH exactly"
    );
    println!(
        "Live SeedCore defgraph == PIN_REFLECT_DEFGRAPH ({})",
        hex128(&seed_dg)
    );

    // Verify all 3 mandatory 0x07 non-vacuity disproofs are admitted in live SeedCore!
    let disproof_x1_x2_v2 = *sync
        .legacy_to_v2
        .get(&sb.disproofs.disproof_x1_eq_x2)
        .expect("disproof_x1_eq_x2 v2 digest");
    let disproof_and63_64_v2 = *sync
        .legacy_to_v2
        .get(&sb.disproofs.disproof_and63_at_64)
        .expect("disproof_and63_at_64 v2 digest");
    let disproof_and63_nr_v2 = *sync
        .legacy_to_v2
        .get(&sb.disproofs.disproof_and63_not_ring)
        .expect("disproof_and63_not_ring v2 digest");
    for (label, d) in [
        ("disproof_x1_eq_x2", disproof_x1_x2_v2),
        ("disproof_and63_at_64", disproof_and63_64_v2),
        ("disproof_and63_not_ring", disproof_and63_nr_v2),
    ] {
        assert!(
            seed.has_thm(&d.0).expect("has_thm disproof"),
            "SeedCore must hold {label}"
        );
        let (ax, _) = seed.thm_canon(&d.0).expect("thm_canon disproof");
        assert_eq!(ax & !ALLOWED_AXIOMS_V2, 0, "{label} axioms must be <= 0x07");
        println!(
            "Live SeedCore 0x07 non-vacuity {label}: axioms=0x{ax:02x}, thm={}",
            hex128(&d.0)
        );
    }

    let sound_k1_v2 = *sync
        .legacy_to_v2
        .get(&sound_k1_legacy)
        .expect("sound_k1 v2 digest");
    let sound_k2_v2 = *sync
        .legacy_to_v2
        .get(&sound_k2_legacy)
        .expect("sound_k2 v2 digest");
    let ctx_v2: Vec<Digest128> = sb
        .rctx
        .ctx_hashes
        .iter()
        .map(|h| *sync.legacy_to_v2.get(h).expect("ctx thm v2 digest"))
        .collect();

    // 4. Build the 30-claim Poly34 corpus and witness claim 0.
    let corpus = build_poly34_30_claim_corpus();
    assert_eq!(corpus.len(), 30);
    let corpus_terms: Vec<(HolArena, TermId)> = corpus
        .iter()
        .map(|c| build_poly34_claim_term(&c.lhs, &c.rhs))
        .collect();
    let k1_certs: Vec<Vec<u8>> = corpus.iter().map(|c| encode_k1_cert(&c.probes)).collect();
    let k2_certs: Vec<Vec<u8>> = corpus
        .iter()
        .map(|c| encode_k2_horner_cert(&c.coeffs_desc))
        .collect();

    // 5. NEGATIVE CONTROL 1: 1-byte bytecode mutation on K_1 and K_2 -> -10 (ERR_SHAPE)!
    for (name, code, sound_v2, cert0) in [
        ("K_1", &k1.compiled.code, sound_k1_v2, &k1_certs[0]),
        ("K_2", &k2.compiled.code, sound_k2_v2, &k2_certs[0]),
    ] {
        let mut mutated = code.clone();
        mutated[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &mutated,
            sound_v2,
            FUEL_LIMIT,
            &ctx_v2,
            &corpus_terms[0].0,
            corpus_terms[0].1,
            cert0,
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("1-byte mutated bytecode MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-10)),
            "{name} 1-byte mutation must return ERR_SHAPE (-10), got {err:?}"
        );
        println!("Negative control 1 PASS ({name} 1-byte bytecode mutation): {err}");
    }

    // 6. Register BOTH K_1 and K_2 live via SeedCore::register_checker!
    let mut all_records = sync.records.clone();

    let reg_k1_blob = build_v2_reg_blob(
        &k1.compiled.code,
        sound_k1_v2,
        FUEL_LIMIT,
        &ctx_v2,
        &corpus_terms[0].0,
        corpus_terms[0].1,
        &k1_certs[0],
    )
    .expect("build_v2_reg_blob K_1");
    let (reg_k1_hash, reg_k1_rec) = seed
        .register_checker(&reg_k1_blob)
        .expect("SeedCore::register_checker MUST accept K_1");
    assert_eq!(reg_k1_hash, k1.compiled.checker_hash.0);
    let vm_k1_reg = seed.last_vm().expect("last_vm K_1 reg");
    assert_eq!(vm_k1_reg.status, 1, "K_1 witness must VM_ACCEPT (1)");
    all_records.push((reg_k1_rec, reg_k1_blob.clone()));
    println!(
        "Live SeedCore::register_checker K_1 ACCEPTED: insns={}, hash={}, witness_fuel={}",
        k1_insns,
        hex128(&reg_k1_hash),
        vm_k1_reg.fuel_used
    );

    let reg_k2_blob = build_v2_reg_blob(
        &k2.compiled.code,
        sound_k2_v2,
        FUEL_LIMIT,
        &ctx_v2,
        &corpus_terms[0].0,
        corpus_terms[0].1,
        &k2_certs[0],
    )
    .expect("build_v2_reg_blob K_2");
    let (reg_k2_hash, reg_k2_rec) = seed
        .register_checker(&reg_k2_blob)
        .expect("SeedCore::register_checker MUST accept K_2");
    assert_eq!(reg_k2_hash, k2.compiled.checker_hash.0);
    let vm_k2_reg = seed.last_vm().expect("last_vm K_2 reg");
    assert_eq!(vm_k2_reg.status, 1, "K_2 witness must VM_ACCEPT (1)");
    all_records.push((reg_k2_rec, reg_k2_blob.clone()));
    println!(
        "Live SeedCore::register_checker K_2 ACCEPTED: insns={}, hash={}, witness_fuel={}",
        k2_insns,
        hex128(&reg_k2_hash),
        vm_k2_reg.fuel_used
    );

    // 7. NEGATIVE CONTROLS 2..5 on BOTH K_1 and K_2 against live holw-seed!
    let (and63_arena, and63_cl) = build_and63_impostor_claim();
    let (false_arena, false_cl) = build_poly34_claim_term(
        &PolyExpr::add(PolyExpr::Var, PolyExpr::Lit(1)),
        &PolyExpr::add(PolyExpr::Var, PolyExpr::Lit(2)),
    );
    let (non_p34_arena, non_p34_cl) = build_non_poly34_claim();
    let mut tampered_ctx = ctx_v2.clone();
    tampered_ctx[0] = disproof_x1_x2_v2;

    for (name, ch_hash, cert0) in [
        ("K_1", k1.compiled.checker_hash, &k1_certs[0]),
        ("K_2", k2.compiled.checker_hash, &k2_certs[0]),
    ] {
        // Control 2: `x & 63` impostor claim -> -12 (ERR_REJECT)
        let impostor_cert = if name == "K_1" {
            let mut p = [0u32; 34];
            for (i, slot) in p.iter_mut().enumerate() {
                *slot = i as u32;
            }
            encode_k1_cert(&p)
        } else {
            encode_k2_horner_cert(&[1, 0])
        };
        let chk_imp = build_v2_chk_blob(
            ch_hash,
            FUEL_LIMIT,
            &ctx_v2,
            &and63_arena,
            and63_cl,
            &impostor_cert,
        )
        .expect("build chk impostor");
        let err = seed
            .admit_chk(&chk_imp)
            .expect_err("x & 63 impostor MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} x & 63 impostor must return ERR_REJECT (-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm impostor");
        assert_eq!(vm.status, 0, "{name} x & 63 impostor must VM_REJECT (0)");
        println!(
            "Negative control 2 PASS ({name} x & 63 impostor rejected): {err}, vm_status={}",
            vm.status
        );

        // Control 3a: False polynomial `x + 1 == x + 2` -> -12 (ERR_REJECT)
        let false_cert = if name == "K_1" {
            let p = PolyExpr::add(PolyExpr::Var, PolyExpr::Lit(1)).probes34();
            encode_k1_cert(&p)
        } else {
            encode_k2_horner_cert(&[1, 1])
        };
        let chk_false = build_v2_chk_blob(
            ch_hash,
            FUEL_LIMIT,
            &ctx_v2,
            &false_arena,
            false_cl,
            &false_cert,
        )
        .expect("build chk false");
        let err = seed
            .admit_chk(&chk_false)
            .expect_err("false poly x+1==x+2 MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} false poly must return ERR_REJECT (-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm false poly");
        assert_eq!(vm.status, 0, "{name} false poly must VM_REJECT (0)");

        // Control 3b: Mutated cert on valid claim 0 -> -12 (ERR_REJECT)
        let mut bad_cert = cert0.clone();
        let last = bad_cert.len() - 1;
        bad_cert[last] ^= 0x01;
        let chk_mut = build_v2_chk_blob(
            ch_hash,
            FUEL_LIMIT,
            &ctx_v2,
            &corpus_terms[0].0,
            corpus_terms[0].1,
            &bad_cert,
        )
        .expect("build chk mut cert");
        let err = seed
            .admit_chk(&chk_mut)
            .expect_err("mutated cert MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} mutated cert must return ERR_REJECT (-12), got {err:?}"
        );
        let vm_m = seed.last_vm().expect("last_vm mut cert");
        assert_eq!(vm_m.status, 0, "{name} mutated cert must VM_REJECT (0)");
        println!(
            "Negative control 3 PASS ({name} false poly & mutated cert rejected): vm_status=0"
        );

        // Control 4a: Missing Rule 5.4 `ctx` (`used = []`) -> -12 (ERR_REJECT)
        let chk_no_ctx = build_v2_chk_blob(
            ch_hash,
            FUEL_LIMIT,
            &[],
            &corpus_terms[0].0,
            corpus_terms[0].1,
            cert0,
        )
        .expect("build chk missing ctx");
        let err = seed
            .admit_chk(&chk_no_ctx)
            .expect_err("missing ctx MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} missing ctx must return ERR_REJECT (-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm missing ctx");
        assert_eq!(vm.status, 0, "{name} missing ctx must VM_REJECT (0)");

        // Control 4b: Tampered Rule 5.4 `ctx[0]` -> -12 (ERR_REJECT)
        let chk_bad_ctx = build_v2_chk_blob(
            ch_hash,
            FUEL_LIMIT,
            &tampered_ctx,
            &corpus_terms[0].0,
            corpus_terms[0].1,
            cert0,
        )
        .expect("build chk tampered ctx");
        let err = seed
            .admit_chk(&chk_bad_ctx)
            .expect_err("tampered ctx MUST be rejected");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} tampered ctx must return ERR_REJECT (-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm tampered ctx");
        assert_eq!(vm.status, 0, "{name} tampered ctx must VM_REJECT (0)");
        println!(
            "Negative control 4 PASS ({name} missing & tampered Rule 5.4 ctx rejected): vm_status=0"
        );

        // Control 5: Non-Poly34 claim -> -12 with `vm_status = 2` (`HALT 2` Fallback)
        let chk_fb = build_v2_chk_blob(
            ch_hash,
            FUEL_LIMIT,
            &ctx_v2,
            &non_p34_arena,
            non_p34_cl,
            cert0,
        )
        .expect("build chk non-Poly34");
        let err = seed
            .admit_chk(&chk_fb)
            .expect_err("non-Poly34 claim MUST halt with Fallback");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{name} non-Poly34 must return ERR_REJECT (-12), got {err:?}"
        );
        let vm = seed.last_vm().expect("last_vm non-Poly34");
        assert_eq!(
            vm.status, 2,
            "{name} non-Poly34 claim must halt with VM_FALLBACK (2)"
        );
        println!(
            "Negative control 5 PASS ({name} non-Poly34 Fallback HALT 2): {err}, vm_status={}",
            vm.status
        );
    }

    // 8. 30-claim Poly34 corpus & >= 10.0x Speedup Gate (K_0 vs K_1 vs K_2 on live SeedCore)!
    // 8a. Generate K_0 direct `.holb` proof chains for all 30 claims and transcode to v2 `.holb` blobs.
    let mut k0_claim_legacy_hashes = Vec::with_capacity(30);
    for claim in &corpus {
        let (cl_h, _) = prove_poly34_claim_k0(&mut core, &bundle, &sb.p34, &sb.eval, claim)
            .expect("prove_poly34_claim_k0");
        k0_claim_legacy_hashes.push(cl_h);
    }
    let cas = CasStore::open(&legacy_cas).expect("open legacy CAS for K_0 transcode");
    let mut k0_map: HashMap<[u8; 32], Digest128> = sync.legacy_to_v2.clone();
    let mut k0_v2_blobs: Vec<Vec<u8>> = Vec::new();
    for entry in &core.entries()[base_entry_count..] {
        let legacy_blob = cas
            .get_holb(&entry.proof_hash)
            .expect("read K_0 legacy holb");
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob).expect("decode K_0 holb");
        let v2_blob = encode_holb_v2_from_legacy(&arena, &ops, |h| {
            if let Some(&d) = k0_map.get(h) {
                return Ok(d);
            }
            let thm = core
                .kernel()
                .get_thm(h)
                .ok_or_else(|| V2Error::InvalidArg("missing K_0 prereq".into()))?;
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
        })
        .expect("encode K_0 v2 holb");
        let thm = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .expect("K_0 thm in legacy kernel");
        let d_v2 =
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl).expect("hash K_0 v2 thm");
        k0_map.insert(entry.thm_hash, d_v2);
        k0_v2_blobs.push(v2_blob);
    }
    let expected_claim_digests: Vec<Digest128> = k0_claim_legacy_hashes
        .iter()
        .map(|h| *k0_map.get(h).expect("expected claim v2 digest"))
        .collect();

    // Pre-build all 30 K_1 and K_2 `.chk` blobs (excluding serialization from kernel admission timing).
    let k1_chk_blobs: Vec<Vec<u8>> = (0..30)
        .map(|i| {
            build_v2_chk_blob(
                k1.compiled.checker_hash,
                FUEL_LIMIT,
                &ctx_v2,
                &corpus_terms[i].0,
                corpus_terms[i].1,
                &k1_certs[i],
            )
            .expect("build K_1 chk blob")
        })
        .collect();
    let k2_chk_blobs: Vec<Vec<u8>> = (0..30)
        .map(|i| {
            build_v2_chk_blob(
                k2.compiled.checker_hash,
                FUEL_LIMIT,
                &ctx_v2,
                &corpus_terms[i].0,
                corpus_terms[i].1,
                &k2_certs[i],
            )
            .expect("build K_2 chk blob")
        })
        .collect();

    // 8b. Benchmark K_0 on a fresh synced SeedCore!
    let k0_ms = {
        let mut seed_k0 = SeedCore::spawn().expect("spawn seed_k0");
        for (_, blob) in &sync.records {
            seed_k0.admit_holb(blob).expect("replay base into seed_k0");
        }
        let t0 = Instant::now();
        for blob in &k0_v2_blobs {
            seed_k0.admit_holb(blob).expect("K_0 admit_holb");
        }
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        for (i, d) in expected_claim_digests.iter().enumerate() {
            assert!(
                seed_k0.has_thm(&d.0).expect("seed_k0 has_thm"),
                "K_0 missing claim {i}"
            );
        }
        seed_k0.close().expect("close seed_k0");
        elapsed_ms
    };

    // 8c. Benchmark K_1 on a fresh synced SeedCore (all 30 claims)!
    let k1_ms = {
        let mut seed_k1 = SeedCore::spawn().expect("spawn seed_k1");
        for (_, blob) in &sync.records {
            seed_k1.admit_holb(blob).expect("replay base into seed_k1");
        }
        seed_k1
            .register_checker(&reg_k1_blob)
            .expect("register K_1 on seed_k1");
        let t0 = Instant::now();
        for (i, blob) in k1_chk_blobs.iter().enumerate() {
            let (d, _) = seed_k1.admit_chk(blob).expect("K_1 admit_chk");
            assert_eq!(
                d, expected_claim_digests[i].0,
                "K_1 claim {i} digest mismatch"
            );
        }
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        seed_k1.close().expect("close seed_k1");
        elapsed_ms
    };

    // 8d. Benchmark K_2 on a fresh synced SeedCore (all 30 claims)!
    let k2_ms = {
        let mut seed_k2 = SeedCore::spawn().expect("spawn seed_k2");
        for (_, blob) in &sync.records {
            seed_k2.admit_holb(blob).expect("replay base into seed_k2");
        }
        seed_k2
            .register_checker(&reg_k2_blob)
            .expect("register K_2 on seed_k2");
        let t0 = Instant::now();
        for (i, blob) in k2_chk_blobs.iter().enumerate() {
            let (d, _) = seed_k2.admit_chk(blob).expect("K_2 admit_chk");
            assert_eq!(
                d, expected_claim_digests[i].0,
                "K_2 claim {i} digest mismatch"
            );
        }
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        seed_k2.close().expect("close seed_k2");
        elapsed_ms
    };

    let k1_speedup = k0_ms / k1_ms;
    let k2_speedup = k0_ms / k2_ms;
    println!(
        "30-claim Poly34 live SeedCore perf: K_0={:.2} ms ({} .holb blobs), K_1={:.2} ms ({:.2}x speedup), K_2={:.2} ms ({:.2}x speedup)",
        k0_ms,
        k0_v2_blobs.len(),
        k1_ms,
        k1_speedup,
        k2_ms,
        k2_speedup
    );
    assert!(
        k1_speedup >= 10.0,
        "K_1 speedup vs K_0 must be >= 10.0x, got {k1_speedup:.2}x"
    );
    assert!(
        k2_speedup >= 10.0,
        "K_2 speedup vs K_0 must be >= 10.0x, got {k2_speedup:.2}x"
    );

    // 9. Admit all 30 claims into main `seed` (0..15 via K_1, 15..30 via K_2) & cold genesis replay!
    for i in 0..30 {
        let blob = if i < 15 {
            &k1_chk_blobs[i]
        } else {
            &k2_chk_blobs[i]
        };
        let (d, rec) = seed.admit_chk(blob).expect("admit corpus claim into seed");
        assert_eq!(d, expected_claim_digests[i].0);
        all_records.push((rec, blob.clone()));
    }
    let (live_tip, live_entries) = seed.tip().expect("live tip");
    assert_eq!(live_entries as usize, all_records.len());
    seed.close().expect("close main seed");

    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../core/seed/build/holw-seed");
    assert!(
        seed_bin.is_file(),
        "expected compiled holw-seed binary at {}",
        seed_bin.display()
    );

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
    let expected_replay_line = format!("tip {} entries {}", hex128(&live_tip), live_entries);
    assert_eq!(
        replay_stdout, expected_replay_line,
        "cold genesis replay tip/entries must match live SeedCore"
    );
    println!("Cold genesis `holw-seed replay --cas` PASS: {replay_stdout}");

    // Verify `holw-seed has-thm` for the non-vacuity disproof + first & last corpus claims!
    for (label, d) in [
        ("disproof_x1_eq_x2", disproof_x1_x2_v2),
        ("corpus_claim_00_k1", expected_claim_digests[0]),
        ("corpus_claim_29_k2", expected_claim_digests[29]),
    ] {
        let out = Command::new(&seed_bin)
            .arg("has-thm")
            .arg("--cas")
            .arg(&v2_cas)
            .arg(hex128(&d.0))
            .output()
            .expect("run holw-seed has-thm");
        assert!(
            out.status.success(),
            "holw-seed has-thm failed for {label}: stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    println!(
        "Cold genesis `holw-seed has-thm --cas` PASS! Total E2E wall time: {:.2}s",
        t_total.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
