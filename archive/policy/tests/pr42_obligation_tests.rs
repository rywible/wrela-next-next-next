use archive_prelude::admit_prelude;
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermKind};
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::{mk_eval_eq_term, ProofBuilder, WasmBuilder};
use mini_rust_to_wasm::{
    admit_eq_checker_spec, compile_file_to_wasm, load_eq_checker_spec,
    prove_single_eq_checker_obligation, CheckerDomain,
};

use archive_policy::obligation::{
    expected_encoded_trace_spec_def_hash, EncodedTraceObligationSpec, Obligation,
    ObligationError, ProofScope, WasmAbi, C_STORE_TRACE_SPEC,
};
use archive_policy::domain::{training_pairs, CHECKER_FUEL};
use archive_policy::horizon::{certify_and_admit_checker, prepare_verification_domain, CertContext};

fn dummy_narrow_const(val: i32) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.i32_const(val);
    wb.finish_narrow_verified().expect("valid narrow wasm")
}

fn emit_mem_const(val: i32) -> Vec<u8> {
    let mut body = vec![0x00, 0x41];
    let mut v = val;
    loop {
        let b = (v & 0x7f) as u8;
        let sign = (b & 0x40) != 0;
        v >>= 7;
        let done = (v == 0 && !sign) || (v == -1 && sign);
        body.push(if done { b } else { b | 0x80 });
        if done {
            break;
        }
    }
    body.push(0x0b);

    let mut wasm = b"\0asm\x01\0\0\0".to_vec();
    wasm.extend_from_slice(&[1, 7, 1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
    wasm.extend_from_slice(&[3, 2, 1, 0]);
    wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
    let mut exp = vec![2, 3];
    exp.extend_from_slice(b"run");
    exp.extend_from_slice(&[0x00, 0, 6]);
    exp.extend_from_slice(b"memory");
    exp.extend_from_slice(&[0x02, 0]);
    wasm.push(7);
    wasm.push(exp.len() as u8);
    wasm.extend_from_slice(&exp);
    wasm.push(10);
    wasm.push((body.len() + 2) as u8);
    wasm.push(1);
    wasm.push(body.len() as u8);
    wasm.extend_from_slice(&body);
    wasm
}

fn admit_trace_spec_and_impl(
    core: &mut Core,
    spec_const_id: u32,
    wasm: &[u8],
    input_bytes: &[u8],
    expected_digest: u32,
) -> (Hash, Hash, u64, Hash) {
    let _ = admit_prelude(core).expect("prelude");
    let parsed = parse_det_wasm(wasm).expect("parse wasm");
    let run = eval_module_bytes(&parsed, input_bytes, 10_000);
    assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(expected_digest))));
    let mod_hash = core.put_wasm(wasm).expect("put wasm");

    let spec_holb = {
        let mut arena = HolArena::new();
        let ty_h = arena.ty_hash();
        let ty_u64 = arena.ty_u64();
        let m = arena.mk_bvar(1, ty_h);
        let f = arena.mk_bvar(0, ty_u64);
        let inp = arena.intern_bytes(input_bytes);
        let body = mk_eval_eq_term(
            &mut arena,
            m,
            inp,
            f,
            VmOutcome::Ok(Some(Val::I32(expected_digest))),
        );
        let abs_f = arena.mk_abs(ty_u64, body);
        let rhs = arena.mk_abs(ty_h, abs_f);
        let mut pb = ProofBuilder::new(&mut arena);
        pb.def_const(spec_const_id, 0, rhs);
        pb.encode_holb().expect("encode spec")
    };
    let spec_hash = core
        .admit(&spec_holb, Relationship::Theorem)
        .expect("admit spec")
        .thm_hash;

    let impl_holb = {
        let mut arena = HolArena::new();
        let ty_b = arena.ty_bool();
        let ty_h = arena.ty_hash();
        let ty_u64 = arena.ty_u64();
        let m_lit = arena.intern_term(TermKind::HashLit(mod_hash));
        let f_lit = arena.intern_term(TermKind::U64Lit(run.fuel_used));
        let inp = arena.intern_bytes(input_bytes);

        let m_bv = arena.mk_bvar(1, ty_h);
        let f_bv = arena.mk_bvar(0, ty_u64);
        let spec_body = mk_eval_eq_term(
            &mut arena,
            m_bv,
            inp,
            f_bv,
            VmOutcome::Ok(Some(Val::I32(expected_digest))),
        );
        let spec_abs_f = arena.mk_abs(ty_u64, spec_body);
        let spec_rhs = arena.mk_abs(ty_h, spec_abs_f);

        let body_m = mk_eval_eq_term(
            &mut arena,
            m_lit,
            inp,
            f_bv,
            VmOutcome::Ok(Some(Val::I32(expected_digest))),
        );
        let mid_abs = arena.mk_abs(ty_u64, body_m);
        let c = arena.mk_const(spec_const_id, Vec::new());
        let cm = arena.mk_app(c, m_lit);
        let spec_app = arena.mk_app(cm, f_lit);

        let mut pb = ProofBuilder::new(&mut arena);
        let sdef = pb.ref_thm(spec_hash);
        let rm = pb.refl(m_lit);
        let c1 = pb.mk_comb(sdef, rm);
        let b1 = pb.beta_reduce(spec_rhs, m_lit);
        let t1 = pb.trans(c1, b1);
        let rf = pb.refl(f_lit);
        let c2 = pb.mk_comb(t1, rf);
        let b2 = pb.beta_reduce(mid_abs, f_lit);
        let unfold = pb.trans(c2, b2);
        let ev = pb.wasm_eval(mod_hash, input_bytes.to_vec(), run.fuel_used);
        let fold = pb.sym(unfold, spec_app, ty_b);
        let _ = pb.eq_mp(fold, ev);
        pb.encode_holb().expect("encode impl")
    };
    let impl_thm = core
        .admit(
            &impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: mod_hash,
            },
        )
        .expect("admit impl")
        .thm_hash;

    let rb_holb = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(mod_hash, input_bytes.to_vec(), run.fuel_used);
        pb.encode_holb().expect("encode rb")
    };
    let _ = core
        .admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash: mod_hash,
                max_fuel: run.fuel_used,
            },
        )
        .expect("admit rb");

    (spec_hash, mod_hash, run.fuel_used, impl_thm)
}

#[test]
fn proof_scopes_are_strictly_distinct_and_roundtrip() {
    for &a in &ProofScope::ALL {
        assert_eq!(ProofScope::parse(a.as_str()).expect("parse scope"), a);
        for &b in &ProofScope::ALL {
            assert_eq!(a.satisfies(b), a == b);
        }
    }
    assert!(ProofScope::ConcreteWitness.is_trace_only());
    assert!(!ProofScope::FiniteDomain.is_trace_only());
    assert!(!ProofScope::ConcreteWitness.satisfies(ProofScope::FiniteDomain));
    assert!(!ProofScope::FiniteDomain.satisfies(ProofScope::UniversalFunction));
    assert!(!ProofScope::FiniteDomain.satisfies(ProofScope::ReachableStateInvariant));
    assert!(!ProofScope::FiniteDomain.satisfies(ProofScope::UniversalTraceRefinement));
    assert!(!ProofScope::ConcreteWitness.satisfies(ProofScope::UniversalTraceRefinement));
}

#[test]
fn rejects_mutated_trace_wrong_digest_undeclared_trace_only_and_wrong_abi() {
    let mut core = Core::in_memory();
    let wasm = emit_mem_const(77);
    let trace = b"trace-payload-v1";
    let (spec_hash, mod_hash, fuel, impl_thm) =
        admit_trace_spec_and_impl(&mut core, C_STORE_TRACE_SPEC, &wasm, trace, 77);

    let valid = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: "store".to_owned(),
        abi: WasmAbi::Mem,
        spec_const_id: C_STORE_TRACE_SPEC,
        input_bytes: trace,
        expected_digest: 77,
        trace_only_declared: true,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: mod_hash,
        candidate_fuel: fuel,
        fuel_cap: 10_000,
    })
    .expect("build valid trace obligation");
    let verified = valid.verify(&core).expect("valid trace obligation passes");
    assert_eq!(verified.scope, ProofScope::ConcreteWitness);
    assert_eq!(verified.spec_hash, spec_hash);
    assert_eq!(verified.primary_thm_hash, impl_thm);

    let undeclared = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: "store".to_owned(),
        abi: WasmAbi::Mem,
        spec_const_id: C_STORE_TRACE_SPEC,
        input_bytes: trace,
        expected_digest: 77,
        trace_only_declared: false,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: mod_hash,
        candidate_fuel: fuel,
        fuel_cap: 10_000,
    })
    .expect("build undeclared");
    assert!(matches!(
        undeclared.verify(&core),
        Err(ObligationError::UndeclaredTraceOnlyScope(_))
    ));

    let mutated_input = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: "store".to_owned(),
        abi: WasmAbi::Mem,
        spec_const_id: C_STORE_TRACE_SPEC,
        input_bytes: b"trace-payload-v2",
        expected_digest: 77,
        trace_only_declared: true,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: mod_hash,
        candidate_fuel: fuel,
        fuel_cap: 10_000,
    })
    .expect("build mutated input");
    assert!(matches!(
        mutated_input.verify(&core),
        Err(ObligationError::MissingTheorem { role: "spec", .. })
    ));

    let mut forged_trace_digest = valid.clone();
    if let archive_policy::obligation::ObligationDomain::EncodedTrace {
        ref mut trace_digest,
        ..
    } = forged_trace_digest.domain
    {
        trace_digest[0] ^= 0xff;
    }
    assert!(matches!(
        forged_trace_digest.verify(&core),
        Err(ObligationError::DomainMismatch(_))
    ));

    let mutated_digest = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: "store".to_owned(),
        abi: WasmAbi::Mem,
        spec_const_id: C_STORE_TRACE_SPEC,
        input_bytes: trace,
        expected_digest: 78,
        trace_only_declared: true,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: mod_hash,
        candidate_fuel: fuel,
        fuel_cap: 10_000,
    })
    .expect("build mutated digest");
    assert!(matches!(
        mutated_digest.verify(&core),
        Err(ObligationError::MissingTheorem { role: "spec", .. })
    ));

    let mut forged_obs_digest = valid.clone();
    if let archive_policy::obligation::ObligationDomain::EncodedTrace {
        ref mut expected_digest,
        ..
    } = forged_obs_digest.domain
    {
        *expected_digest = 78;
    }
    assert!(matches!(
        forged_obs_digest.verify(&core),
        Err(ObligationError::ObservationMismatch(_))
    ));

    let mut wrong_abi = valid.clone();
    wrong_abi.abi = WasmAbi::Narrow;
    assert!(matches!(
        wrong_abi.verify(&core),
        Err(ObligationError::AbiMismatch(_))
    ));

    let mut wrong_scope = valid.clone();
    wrong_scope.scope = ProofScope::FiniteDomain;
    assert!(matches!(
        wrong_scope.verify(&core),
        Err(ObligationError::ScopeMismatch {
            offered: ProofScope::ConcreteWitness,
            required: ProofScope::FiniteDomain
        })
    ));

    let other_mod = core.put_wasm(&emit_mem_const(77)).expect("same bytes");
    let other_wasm = emit_mem_const(99);
    let wrong_mod = core.put_wasm(&other_wasm).expect("put other mod");
    assert_eq!(other_mod, mod_hash);
    let mut wrong_mod_ob = valid.clone();
    wrong_mod_ob.candidate_module_hash = wrong_mod;
    assert!(matches!(
        wrong_mod_ob.verify(&core),
        Err(ObligationError::MissingTheorem { role: "implements", .. })
    ));

    let mut wrong_spec_ob = valid.clone();
    wrong_spec_ob.spec_hash =
        expected_encoded_trace_spec_def_hash(C_STORE_TRACE_SPEC, b"other", 77).unwrap();
    assert!(matches!(
        wrong_spec_ob.verify(&core),
        Err(ObligationError::MissingTheorem { role: "spec", .. })
    ));

    let narrow_mod = core.put_wasm(&dummy_narrow_const(77)).expect("put narrow");
    assert!(WasmAbi::Mem.verify_module_bytes(&core.get_wasm(&narrow_mod).unwrap()).is_err());
    assert!(WasmAbi::Narrow.verify_module_bytes(&core.get_wasm(&narrow_mod).unwrap()).is_ok());
}

#[test]
fn rejects_singleton_witness_offered_as_full_prog2_domain() {
    let train = training_pairs();
    let spec_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/contracts/eq_checker.rs");
    let v0_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../archive/checkers/eq_checker_v0.rs");
    let spec = load_eq_checker_spec(&spec_path).expect("load spec");
    let v0_wasm = compile_file_to_wasm(&v0_path).expect("compile v0");

    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).expect("prelude");
    let spec_hash = admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
    let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
    let v0_hash = core.put_wasm(&v0_wasm).expect("put v0");

    let first = prepared.domain.accepted[0];
    let singleton_holb = prove_single_eq_checker_obligation(
        &spec,
        v0_hash,
        first.lhs_hash,
        first.rhs_hash,
        &first.input_bytes,
        CHECKER_FUEL,
    )
    .expect("prove singleton");
    core.admit(
        &singleton_holb,
        Relationship::SoundChecker {
            checker_hash: v0_hash,
            spec_hash,
        },
    )
    .expect("core accepts structurally valid singleton SoundChecker");

    let singleton_domain = CheckerDomain {
        accepted: vec![first],
        rejected: Vec::new(),
    };
    assert!(matches!(
        Obligation::for_prog2_checker(&spec, singleton_domain, None, v0_hash, CHECKER_FUEL),
        Err(ObligationError::DomainMismatch(_))
    ));

    let full_ob = Obligation::for_prog2_checker(
        &spec,
        prepared.domain.clone(),
        None,
        v0_hash,
        CHECKER_FUEL,
    )
    .expect("build full domain obligation");
    assert!(matches!(
        full_ob.verify(&core),
        Err(ObligationError::MissingTheorem { role: "implements", .. })
    ));

    let ctx = CertContext {
        prelude: &prelude,
        spec: &spec,
        prepared: &prepared,
    };
    let verified_checker =
        certify_and_admit_checker(&mut core, &ctx, "v0".into(), v0_wasm, None)
            .expect("full domain certification");
    let checked = full_ob.verify(&core).expect("full domain obligation passes");
    assert_eq!(checked.scope, ProofScope::FiniteDomain);
    assert_eq!(checked.primary_thm_hash, verified_checker.sound_thm_hash);
}

#[test]
fn rejects_seats_128_finite_step_checks_alone_for_universal_trace_refinement() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).expect("prelude");
    let dummy_mod = core.put_wasm(&dummy_narrow_const(0)).expect("put dummy");

    let ref_cases: Vec<(u32, u32)> = (0..128u32).map(|i| (i, i)).collect();
    let bitset_cases: Vec<(u32, u32)> = (0..128u32).map(|i| (i, i)).collect();
    let seats_128 = Obligation::for_seats(archive_policy::obligation::SeatsObligationSpec {
        ref_cases: &ref_cases,
        bitset_cases: &bitset_cases,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: dummy_mod,
        candidate_fuel: 64,
        fuel_cap: 64,
        migration_required: false,
        migration: None,
    })
    .expect("build 128-case Seats FiniteDomain obligation");

    // 1. A 128-step FiniteDomain obligation cannot satisfy UniversalTraceRefinement.
    assert_eq!(seats_128.scope, ProofScope::FiniteDomain);
    assert!(matches!(
        seats_128.check_required_scope(ProofScope::UniversalTraceRefinement),
        Err(ObligationError::ScopeMismatch {
            offered: ProofScope::FiniteDomain,
            required: ProofScope::UniversalTraceRefinement
        })
    ));

    // 2. Relabeling a SeatsFinite128 obligation as UniversalTraceRefinement fails scope policy.
    let mut relabeled = seats_128.clone();
    relabeled.scope = ProofScope::UniversalTraceRefinement;
    assert!(matches!(
        relabeled.verify(&core),
        Err(ObligationError::ScopeMismatch {
            offered: ProofScope::FiniteDomain,
            required: ProofScope::UniversalTraceRefinement
        })
    ));

    // 3. UniversalTraceRefinementObligation rejects FiniteDomain scope and missing induction deps.
    let utr = archive_policy::obligation::UniversalTraceRefinementObligation {
        contract_id: "seats".to_owned(),
        expected_thm_hash: prelude.refs.truth,
        required_induction_deps: vec![prelude.refs.and_def],
        wasm_byte_bridge_theorems: Vec::new(),
    };
    assert!(matches!(
        utr.verify(&core, ProofScope::FiniteDomain, prelude.refs.truth),
        Err(ObligationError::ScopeMismatch {
            offered: ProofScope::FiniteDomain,
            required: ProofScope::UniversalTraceRefinement
        })
    ));
    assert!(matches!(
        utr.verify(&core, ProofScope::UniversalTraceRefinement, prelude.refs.truth),
        Err(ObligationError::DomainMismatch(_))
    ));
}

#[test]
fn pinned_pr35_checker_hashes_match_emitted_wasm() {
    #[allow(dead_code)]
    #[path = "../../checkers/probabilistic_checkers.rs"]
    mod pr35_checkers;

    use holw_core::sha256::sha256;
    use archive_policy::risk_ledger::{
        canonical_freivalds_checker_wasm_hash, canonical_sz_checker_wasm_hash,
    };

    let sz = pr35_checkers::emit_schwartz_zippel_checker_wasm().expect("emit sz");
    let fv = pr35_checkers::emit_freivalds_u16_checker_wasm().expect("emit fv");
    assert_eq!(sha256(&sz), canonical_sz_checker_wasm_hash());
    assert_eq!(sha256(&fv), canonical_freivalds_checker_wasm_hash());
}
