use holw_core::core::{Core, CoreError};
use holw_core::hol::{AxiomSet, HolArena, HolError, TermKind};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::{
    checker_spec_formula, mk_and_rhs, mk_c_and, mk_c_imp, mk_c_true, mk_imp_rhs,
    policy_surjective_formula, prove_policy_refines, prove_policy_surjective, prove_resource_bound,
    prove_sound_checker, prove_truth_table_implements, sdk_version, truth_table_spec_formula,
    CheckerCase, PreludeRefs, ProofBuilder, WasmBuilder, C_AND, C_IMP, C_TRUE,
};

fn admit_test_prelude(core: &mut Core) -> PreludeRefs {
    let mut a = HolArena::new();
    let true_rhs = a.mk_true();
    let mut pb = ProofBuilder::new(&mut a);
    pb.def_const(C_TRUE, 0, true_rhs);
    let true_def = core
        .admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
        .unwrap();
    assert_eq!(true_def.used_axioms, 0);

    let mut a = HolArena::new();
    let b = a.ty_bool();
    let bv0 = a.mk_bvar(0, b);
    let id_b = a.mk_abs(b, bv0);
    let c_true = mk_c_true(&mut a);
    let mut pb = ProofBuilder::new(&mut a);
    let td = pb.ref_thm(true_def.thm_hash);
    let td_sym = pb.sym(td, c_true, b);
    let r_id = pb.refl(id_b);
    pb.eq_mp(td_sym, r_id);
    let truth = core
        .admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
        .unwrap();
    assert_eq!(truth.used_axioms, 0);

    let mut a = HolArena::new();
    let and_rhs = mk_and_rhs(&mut a);
    let mut pb = ProofBuilder::new(&mut a);
    pb.def_const(C_AND, 0, and_rhs);
    let and_def = core
        .admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
        .unwrap();
    assert_eq!(and_def.used_axioms, 0);

    let mut a = HolArena::new();
    let imp_rhs = mk_imp_rhs(&mut a);
    let mut pb = ProofBuilder::new(&mut a);
    pb.def_const(C_IMP, 0, imp_rhs);
    let imp_def = core
        .admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
        .unwrap();
    assert_eq!(imp_def.used_axioms, 0);

    let mut a = HolArena::new();
    let b = a.ty_bool();
    let c_true = mk_c_true(&mut a);
    let p = a.mk_fvar(0, b);
    let imp_t_p = mk_c_imp(&mut a, c_true, p);
    let mut pb = ProofBuilder::new(&mut a);
    let th_truth = pb.ref_thm(truth.thm_hash);
    let th_and_def = pb.ref_thm(and_def.thm_hash);
    let th_imp_def = pb.ref_thm(imp_def.thm_hash);

    let a_imp = pb.assume(imp_t_p);
    let dir1 = pb.mp(a_imp, th_truth, c_true, p, th_truth, th_and_def, th_imp_def);

    let a_p = pb.assume(p);
    let th_and = pb.conj(th_truth, c_true, a_p, p, th_truth, th_and_def);
    let and_eq_t = pb.deduct(th_and, th_truth);
    let unfold = pb.unfold_imp(th_imp_def, c_true, p);
    let fold = pb.sym(unfold, imp_t_p, b);
    let dir2 = pb.eq_mp(fold, and_eq_t);
    pb.deduct(dir2, dir1);

    let imp_true = core
        .admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
        .unwrap();
    assert_eq!(imp_true.used_axioms, 0);

    PreludeRefs {
        true_def: true_def.thm_hash,
        truth: truth.thm_hash,
        and_def: and_def.thm_hash,
        imp_def: imp_def.thm_hash,
        imp_true: imp_true.thm_hash,
    }
}

fn admit_spec_from_formula(core: &mut Core, imp_true: Hash, formula_builder: impl FnOnce(&mut HolArena) -> holw_core::hol::TermId) -> Hash {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let formula = formula_builder(&mut a);
    let mut pb = ProofBuilder::new(&mut a);
    let base = pb.ref_thm(imp_true);
    pb.inst_term(base, vec![(0, b, formula)]);
    let entry = core
        .admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
        .unwrap();
    assert_eq!(entry.used_axioms, 0);
    entry.thm_hash
}

#[test]
fn sdk_version_is_v1() {
    assert_eq!(sdk_version(), 1);
}

#[test]
fn pure_hol_tactics_zero_axioms() {
    let mut core = Core::in_memory();
    let p = admit_test_prelude(&mut core);
    let mut a = HolArena::new();
    let ty_u32 = a.ty_u32();
    let t0 = a.intern_term(TermKind::U32Lit(10));
    let t1 = a.intern_term(TermKind::U32Lit(20));
    let t2 = a.intern_term(TermKind::U32Lit(30));
    let eq0 = a.mk_eq_typed(ty_u32, t0, t0);
    let eq1 = a.mk_eq_typed(ty_u32, t1, t1);
    let eq2 = a.mk_eq_typed(ty_u32, t2, t2);
    let eq12 = mk_c_and(&mut a, eq1, eq2);

    let mut pb = ProofBuilder::new(&mut a);
    let truth = pb.ref_thm(p.truth);
    let and_def = pb.ref_thm(p.and_def);
    let r0 = pb.refl(t0);
    let r1 = pb.refl(t1);
    let r2 = pb.refl(t2);
    let (all_th, _all_tm) = pb
        .conj_all(&[(r0, eq0), (r1, eq1), (r2, eq2)], truth, and_def)
        .unwrap();
    let left_th = pb.conj_elim_l(all_th, eq0, eq12, truth, and_def);
    let right_th = pb.conj_elim_r(all_th, eq0, eq12, truth, and_def);
    let mid_th = pb.conj_elim_l(right_th, eq1, eq2, truth, and_def);
    let last_th = pb.conj_elim_r(right_th, eq1, eq2, truth, and_def);
    let _rebuilt = pb.conj_all(&[(left_th, eq0), (mid_th, eq1), (last_th, eq2)], truth, and_def).unwrap();

    let holb = pb.encode_holb().unwrap();
    let entry = core.admit(&holb, Relationship::Theorem).unwrap();
    assert_eq!(entry.used_axioms, AxiomSet::EMPTY.0);
}

#[test]
fn wasm_builder_emits_valid_det_wasm() {
    let mut wb = WasmBuilder::new();
    wb.local_get(0)
        .i32_const(1)
        .i32_add()
        .i32_const(15)
        .i32_and();
    let bytes = wb.finish_verified().expect("valid DetWasm");
    let module = parse_det_wasm(&bytes).expect("reparse");
    for x in 0..16u32 {
        let r = eval_module_bytes(&module, &x.to_le_bytes(), 64);
        assert_eq!(r.outcome, VmOutcome::Ok(Some(Val::I32((x + 1) & 15))));
    }
}

#[test]
fn zero_axiom_implements_resource_policy_refines_and_checker_proofs() {
    let mut core = Core::in_memory();
    let prelude = admit_test_prelude(&mut core);

    let mut wb_inc = WasmBuilder::new();
    wb_inc
        .local_get(0)
        .i32_const(1)
        .i32_add()
        .i32_const(15)
        .i32_and();
    let inc_wasm = wb_inc.finish_verified().unwrap();
    let inc_hash = core.put_wasm(&inc_wasm).unwrap();
    let inc_table: [u32; 16] = std::array::from_fn(|x| ((x as u32) + 1) & 15);

    let inc_spec = admit_spec_from_formula(&mut core, prelude.imp_true, |a| {
        let m = a.mk_fvar(0, a.ty_hash());
        let f = a.mk_fvar(1, a.ty_u64());
        truth_table_spec_formula(a, m, f, &inc_table)
    });

    let impl_holb = prove_truth_table_implements(&prelude, inc_spec, inc_hash, &inc_table, 64).unwrap();
    let impl_entry = core
        .admit(
            &impl_holb,
            Relationship::Implements {
                spec_hash: inc_spec,
                module_hash: inc_hash,
            },
        )
        .unwrap();
    assert_eq!(impl_entry.used_axioms, AxiomSet::WASM_EVAL_REFL.0);
    assert_eq!(impl_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

    let rb_holb = prove_resource_bound(&prelude, inc_hash, &inc_table, 64).unwrap();
    let rb_entry = core
        .admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash: inc_hash,
                max_fuel: 64,
            },
        )
        .unwrap();
    assert_eq!(rb_entry.used_axioms, AxiomSet::WASM_EVAL_REFL.0);

    let mut bad_table = inc_table;
    bad_table[15] ^= 1;
    let bad_holb = prove_truth_table_implements(&prelude, inc_spec, inc_hash, &bad_table, 64).unwrap();
    let bad_res = core.admit(
        &bad_holb,
        Relationship::Implements {
            spec_hash: inc_spec,
            module_hash: inc_hash,
        },
    );
    assert!(matches!(bad_res, Err(CoreError::Hol(HolError::TermMismatch))));

    let policy_spec = admit_spec_from_formula(&mut core, prelude.imp_true, |a| {
        let m = a.mk_fvar(0, a.ty_hash());
        let f = a.mk_fvar(1, a.ty_u64());
        let ty_b = a.ty_bytes();
        let slots = std::array::from_fn(|op| a.mk_fvar(10 + op as u32, ty_b));
        policy_surjective_formula(a, m, f, &slots)
    });

    let mut wb_id = WasmBuilder::new();
    wb_id.local_get(0).i32_const(15).i32_and();
    let id_hash = core.put_wasm(&wb_id.finish_verified().unwrap()).unwrap();
    let id_pre: [u32; 16] = std::array::from_fn(|i| i as u32);
    let inc_pre: [u32; 16] = std::array::from_fn(|op| ((op as u32) + 15) & 15);

    let p0_holb = prove_policy_surjective(&prelude, policy_spec, id_hash, &id_pre, 64).unwrap();
    let p0_entry = core
        .admit(
            &p0_holb,
            Relationship::Implements {
                spec_hash: policy_spec,
                module_hash: id_hash,
            },
        )
        .unwrap();

    let p1_holb = prove_policy_surjective(&prelude, policy_spec, inc_hash, &inc_pre, 64).unwrap();
    let p1_entry = core
        .admit(
            &p1_holb,
            Relationship::Implements {
                spec_hash: policy_spec,
                module_hash: inc_hash,
            },
        )
        .unwrap();

    let ref_holb = prove_policy_refines(
        &prelude,
        p0_entry.thm_hash,
        id_hash,
        &id_pre,
        p1_entry.thm_hash,
        inc_hash,
        &inc_pre,
        64,
    )
    .unwrap();
    let ref_entry = core
        .admit(
            &ref_holb,
            Relationship::Refines {
                old_module_hash: id_hash,
                new_module_hash: inc_hash,
                spec_hash: policy_spec,
            },
        )
        .unwrap();
    assert_eq!(ref_entry.used_axioms, AxiomSet::WASM_EVAL_REFL.0);

    let mut wb_chk = WasmBuilder::new();
    wb_chk
        .local_get(0)
        .i32_const(15)
        .i32_and()
        .local_get(0)
        .i32_const(4)
        .i32_shr_u()
        .i32_const(15)
        .i32_and()
        .i32_eq();
    let chk_hash = core.put_wasm(&wb_chk.finish_verified().unwrap()).unwrap();
    let mut cases = Vec::new();
    for x in 0..16u32 {
        cases.push(CheckerCase {
            input_bytes: (x | (x << 4)).to_le_bytes(),
            expected_return: 1,
        });
        cases.push(CheckerCase {
            input_bytes: (x | ((x ^ 1) << 4)).to_le_bytes(),
            expected_return: 0,
        });
    }
    let chk_spec = admit_spec_from_formula(&mut core, prelude.imp_true, |a| {
        let c = a.mk_fvar(0, a.ty_hash());
        checker_spec_formula(a, c, 64, &cases).unwrap()
    });
    let chk_holb = prove_sound_checker(&prelude, chk_spec, chk_hash, &cases, 64).unwrap();
    let chk_entry = core
        .admit(
            &chk_holb,
            Relationship::SoundChecker {
                checker_hash: chk_hash,
                spec_hash: chk_spec,
            },
        )
        .unwrap();
    assert_eq!(
        chk_entry.used_axioms,
        AxiomSet::WASM_EVAL_REFL.union(AxiomSet::WASM_SMALL_STEP).0
    );
    assert_eq!(chk_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
}

#[test]
fn wasm_builder_narrow_profile_rejects_non_narrow_opcodes() {
    use holw_sdk::detwasm::ParseError;

    let mut wb_le = WasmBuilder::new();
    wb_le.local_get(0).i32_const(8).i32_le_u();
    assert!(wb_le.finish_verified().is_ok());
    assert_eq!(
        wb_le.finish_narrow_verified(),
        Err(ParseError::UnsupportedOpcode(0x4d))
    );

    let mut wb_gt = WasmBuilder::new();
    wb_gt.local_get(0).i32_const(8).i32_gt_u();
    assert!(wb_gt.finish_verified().is_ok());
    assert_eq!(
        wb_gt.finish_narrow_verified(),
        Err(ParseError::UnsupportedOpcode(0x4b))
    );

    let mut wb_ok = WasmBuilder::new();
    wb_ok.i32_const(8).local_get(0).i32_ge_u();
    assert!(wb_ok.finish_narrow_verified().is_ok());
}
