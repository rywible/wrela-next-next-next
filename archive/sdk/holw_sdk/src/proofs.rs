use holw_core::hol::{
    FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, CONST_WASM_DECODE_OK,
};
use holw_core::sha256::Hash;
use crate::detwasm::{Trap, Val, VmOutcome};
use holw_core::wasm_axioms::WasmAxiomKind;

use crate::proof::{
    intern_outcome_lit, mk_c_imp, mk_c_true, mk_conj_list, mk_eval_eq_term, mk_eval_wasm_term,
    mk_le32_input, PreludeRefs, ProofBuilder,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckerCase {
    pub input_bytes: [u8; 4],
    pub expected_return: u32,
}

pub fn truth_table_spec_formula(
    arena: &mut HolArena,
    module_term: TermId,
    fuel_term: TermId,
    table: &[u32; 16],
) -> TermId {
    let mut eqs = Vec::with_capacity(16);
    for (x, &y) in table.iter().enumerate() {
        let inp = mk_le32_input(arena, x as u32);
        eqs.push(mk_eval_eq_term(
            arena,
            module_term,
            inp,
            fuel_term,
            VmOutcome::Ok(Some(Val::I32(y))),
        ));
    }
    mk_conj_list(arena, &eqs).expect("16 truth-table equations")
}

pub fn policy_surjective_formula(
    arena: &mut HolArena,
    module_term: TermId,
    fuel_term: TermId,
    slot_terms: &[TermId; 16],
) -> TermId {
    let mut eqs = Vec::with_capacity(16);
    for (op, &slot_tm) in slot_terms.iter().enumerate() {
        eqs.push(mk_eval_eq_term(
            arena,
            module_term,
            slot_tm,
            fuel_term,
            VmOutcome::Ok(Some(Val::I32(op as u32))),
        ));
    }
    mk_conj_list(arena, &eqs).expect("16 policy surjectivity equations")
}

fn mk_decode_det_eq(arena: &mut HolArena, module_term: TermId) -> TermId {
    let dec = arena.mk_const0(CONST_WASM_DECODE_OK);
    let dm = arena.mk_app(dec, module_term);
    arena.mk_eq_typed(arena.ty_bool(), dm, dm)
}

fn mk_fuel_mono_inst_term(
    arena: &mut HolArena,
    module_term: TermId,
    input_term: TermId,
    f1: u64,
    f2: u64,
) -> TermId {
    let tf1 = arena.intern_term(TermKind::U64Lit(f1));
    let tf2 = arena.intern_term(TermKind::U64Lit(f2));
    let e1 = mk_eval_wasm_term(arena, module_term, input_term, tf1);
    let e2 = mk_eval_wasm_term(arena, module_term, input_term, tf2);
    let oof = intern_outcome_lit(arena, VmOutcome::Trap(Trap::OutOfFuel));
    let to = arena.ty_outcome();
    let eq1 = arena.mk_eq_typed(to, e1, oof);
    let eq2 = arena.mk_eq_typed(to, e2, oof);
    let ne1 = arena.mk_not(eq1);
    let ne2 = arena.mk_not(eq2);
    let hyp = arena.mk_and(ne1, ne2);
    let eq = arena.mk_eq_typed(to, e1, e2);
    arena.mk_imp(hyp, eq)
}

pub fn checker_spec_formula(
    arena: &mut HolArena,
    checker_term: TermId,
    checker_fuel: u64,
    cases: &[CheckerCase],
) -> Result<TermId, HolError> {
    if cases.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let f_tm = arena.intern_term(TermKind::U64Lit(checker_fuel));
    let f_zero = arena.intern_term(TermKind::U64Lit(0));
    let mut terms = Vec::with_capacity(cases.len() + 4);
    for c in cases {
        let inp = arena.intern_bytes(&c.input_bytes);
        terms.push(mk_eval_eq_term(
            arena,
            checker_term,
            inp,
            f_tm,
            VmOutcome::Ok(Some(Val::I32(c.expected_return))),
        ));
    }
    let bad_inp = arena.intern_bytes(&[]);
    terms.push(mk_eval_eq_term(
        arena,
        checker_term,
        bad_inp,
        f_tm,
        VmOutcome::Trap(Trap::TypeMismatch),
    ));
    let sample_inp = arena.intern_bytes(&cases[0].input_bytes);
    terms.push(mk_eval_eq_term(
        arena,
        checker_term,
        sample_inp,
        f_zero,
        VmOutcome::Trap(Trap::OutOfFuel),
    ));
    terms.push(mk_decode_det_eq(arena, checker_term));
    terms.push(mk_fuel_mono_inst_term(
        arena,
        checker_term,
        sample_inp,
        checker_fuel,
        checker_fuel.saturating_mul(2),
    ));
    mk_conj_list(arena, &terms)
}

fn bind_via_spec_imp_true(
    pb: &mut ProofBuilder<'_>,
    spec_hash: Hash,
    subst: Vec<(u32, holw_core::hol::TypeId, TermId)>,
    body_thm: u32,
    body_term: TermId,
) -> u32 {
    let b = pb.arena().ty_bool();
    let c_true = mk_c_true(pb.arena_mut());
    let spec_ref = pb.ref_thm(spec_hash);
    let spec_inst = pb.inst_term(spec_ref, subst);
    let imp_t_body = mk_c_imp(pb.arena_mut(), c_true, body_term);
    let rev = pb.sym(spec_inst, imp_t_body, b);
    let imp_thm = pb.eq_mp(rev, body_thm);
    pb.eq_mp(spec_inst, imp_thm)
}

pub fn prove_truth_table_implements(
    prelude: &PreludeRefs,
    spec_hash: Hash,
    module_hash: Hash,
    expected_table: &[u32; 16],
    max_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let m_lit = arena.intern_term(TermKind::HashLit(module_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(max_fuel));

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(16);
    for (x, &y) in expected_table.iter().enumerate() {
        let bytes = (x as u32).to_le_bytes().to_vec();
        let th = pb.wasm_eval(module_hash, bytes, max_fuel);
        let inp = mk_le32_input(pb.arena_mut(), x as u32);
        let eq = mk_eval_eq_term(
            pb.arena_mut(),
            m_lit,
            inp,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(y))),
        );
        items.push((th, eq));
    }
    let (conj_th, conj_tm) = pb.conj_all(&items, truth, and_def)?;
    let _final_th = bind_via_spec_imp_true(
        &mut pb,
        spec_hash,
        vec![(0, ty_h, m_lit), (1, ty_u64, f_lit)],
        conj_th,
        conj_tm,
    );
    pb.encode_holb()
}

pub fn prove_resource_bound(
    prelude: &PreludeRefs,
    module_hash: Hash,
    expected_table: &[u32; 16],
    max_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let m_lit = arena.intern_term(TermKind::HashLit(module_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(max_fuel));
    let f_zero = arena.intern_term(TermKind::U64Lit(0));

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(17);
    for (x, &y) in expected_table.iter().enumerate() {
        let bytes = (x as u32).to_le_bytes().to_vec();
        let th = pb.wasm_eval(module_hash, bytes, max_fuel);
        let inp = mk_le32_input(pb.arena_mut(), x as u32);
        let eq = mk_eval_eq_term(
            pb.arena_mut(),
            m_lit,
            inp,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(y))),
        );
        items.push((th, eq));
    }
    let z_th = pb.wasm_eval(module_hash, 0u32.to_le_bytes().to_vec(), 0);
    let z_inp = mk_le32_input(pb.arena_mut(), 0);
    let z_eq = mk_eval_eq_term(
        pb.arena_mut(),
        m_lit,
        z_inp,
        f_zero,
        VmOutcome::Trap(Trap::OutOfFuel),
    );
    items.push((z_th, z_eq));

    let _ = pb.conj_all(&items, truth, and_def)?;
    pb.encode_holb()
}

pub fn prove_policy_surjective(
    prelude: &PreludeRefs,
    policy_spec_hash: Hash,
    policy_hash: Hash,
    preimages: &[u32; 16],
    policy_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let ty_b = arena.ty_bytes();
    let m_lit = arena.intern_term(TermKind::HashLit(policy_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(policy_fuel));

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(16);
    let mut subst = Vec::with_capacity(18);
    subst.push((0, ty_h, m_lit));
    subst.push((1, ty_u64, f_lit));

    for (op, &slot) in preimages.iter().enumerate() {
        let bytes = slot.to_le_bytes().to_vec();
        let th = pb.wasm_eval(policy_hash, bytes, policy_fuel);
        let slot_tm = mk_le32_input(pb.arena_mut(), slot);
        let eq = mk_eval_eq_term(
            pb.arena_mut(),
            m_lit,
            slot_tm,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(op as u32))),
        );
        items.push((th, eq));
        subst.push((10 + op as u32, ty_b, slot_tm));
    }

    let (conj_th, conj_tm) = pb.conj_all(&items, truth, and_def)?;
    let _final_th = bind_via_spec_imp_true(&mut pb, policy_spec_hash, subst, conj_th, conj_tm);
    pb.encode_holb()
}

#[allow(clippy::too_many_arguments)]
pub fn prove_policy_refines(
    prelude: &PreludeRefs,
    old_thm_hash: Hash,
    old_policy_hash: Hash,
    old_preimages: &[u32; 16],
    new_thm_hash: Hash,
    new_policy_hash: Hash,
    new_preimages: &[u32; 16],
    policy_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let old_m = arena.intern_term(TermKind::HashLit(old_policy_hash));
    let new_m = arena.intern_term(TermKind::HashLit(new_policy_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(policy_fuel));

    let old_slots = old_preimages.map(|s| mk_le32_input(&mut arena, s));
    let new_slots = new_preimages.map(|s| mk_le32_input(&mut arena, s));
    let p_old = policy_surjective_formula(&mut arena, old_m, f_lit, &old_slots);
    let p_new = policy_surjective_formula(&mut arena, new_m, f_lit, &new_slots);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);
    let th_old = pb.ref_thm(old_thm_hash);
    let th_new = pb.ref_thm(new_thm_hash);
    let _ = pb.conj(th_old, p_old, th_new, p_new, truth, and_def);
    pb.encode_holb()
}

pub fn prove_sound_checker(
    prelude: &PreludeRefs,
    checker_spec_hash: Hash,
    checker_hash: Hash,
    cases: &[CheckerCase],
    checker_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    if cases.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let mut arena = HolArena::new();
    let ty_h = arena.ty_hash();
    let ty_b = arena.ty_bytes();
    let ty_u64 = arena.ty_u64();
    let c_lit = arena.intern_term(TermKind::HashLit(checker_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(checker_fuel));
    let f_zero = arena.intern_term(TermKind::U64Lit(0));
    let f_double = arena.intern_term(TermKind::U64Lit(checker_fuel.saturating_mul(2)));

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(cases.len() + 4);
    for case in cases {
        let th = pb.wasm_eval(checker_hash, case.input_bytes.to_vec(), checker_fuel);
        let inp = pb.arena_mut().intern_bytes(&case.input_bytes);
        let eq = mk_eval_eq_term(
            pb.arena_mut(),
            c_lit,
            inp,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(case.expected_return))),
        );
        items.push((th, eq));
    }

    let bad_th = pb.wasm_eval(checker_hash, Vec::new(), checker_fuel);
    let bad_inp = pb.arena_mut().intern_bytes(&[]);
    let bad_eq = mk_eval_eq_term(
        pb.arena_mut(),
        c_lit,
        bad_inp,
        f_lit,
        VmOutcome::Trap(Trap::TypeMismatch),
    );
    items.push((bad_th, bad_eq));

    let sample_bytes = cases[0].input_bytes.to_vec();
    let oof_th = pb.wasm_eval(checker_hash, sample_bytes, 0);
    let sample_inp = pb.arena_mut().intern_bytes(&cases[0].input_bytes);
    let oof_eq = mk_eval_eq_term(
        pb.arena_mut(),
        c_lit,
        sample_inp,
        f_zero,
        VmOutcome::Trap(Trap::OutOfFuel),
    );
    items.push((oof_th, oof_eq));

    let dec_ax = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::DecodeDeterminism));
    let dec_inst = pb.inst_term(dec_ax, vec![(0, ty_h, c_lit), (1, ty_h, c_lit)]);
    let c_eq_c = pb.refl(c_lit);
    let lhs_c_eq_c = pb.arena_mut().mk_eq_typed(ty_h, c_lit, c_lit);
    let dec_eq_tm = mk_decode_det_eq(pb.arena_mut(), c_lit);
    let dec_th = pb.mp_prim(dec_inst, c_eq_c, lhs_c_eq_c, dec_eq_tm);
    items.push((dec_th, dec_eq_tm));

    let fm_ax = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::FuelMonotonicity));
    let fm_th = pb.inst_term(
        fm_ax,
        vec![
            (0, ty_h, c_lit),
            (1, ty_b, sample_inp),
            (2, ty_u64, f_lit),
            (3, ty_u64, f_double),
        ],
    );
    let fm_tm = mk_fuel_mono_inst_term(
        pb.arena_mut(),
        c_lit,
        sample_inp,
        checker_fuel,
        checker_fuel.saturating_mul(2),
    );
    items.push((fm_th, fm_tm));

    let (conj_th, conj_tm) = pb.conj_all(&items, truth, and_def)?;
    let _final_th = bind_via_spec_imp_true(
        &mut pb,
        checker_spec_hash,
        vec![(0, ty_h, c_lit)],
        conj_th,
        conj_tm,
    );
    pb.encode_holb()
}
