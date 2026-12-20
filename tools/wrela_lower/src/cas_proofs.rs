use std::fmt;

use archive_prelude::{admit_prelude, PreludeHashes};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{HolArena, HolError, TermId, TermKind};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_core::wasm::{Trap, Val, VmOutcome};
use holw_sdk::{
    mk_c_and, mk_c_imp, mk_c_true, mk_conj_list, mk_eval_eq_term, mk_le32_input, PreludeRefs,
    ProofBuilder,
};
use wrela_ir::{DeploySpec, MachineIr};

use crate::abi::{all_128_cases, all_16_migration_cases, SeatsPlanKind};
use crate::seats_wasm::{
    lower_seats_bitset, lower_seats_migrate_bitset_to_ref, lower_seats_migrate_ref_to_bitset,
    lower_seats_reference, CompiledMigration, CompiledPlan,
};
use crate::verify::{
    check_deploy_limits, verify_seats_migration_exhaustive, verify_seats_plan_exhaustive,
    MigrationVerificationReport, StepVerificationReport, VerifyError, DEFAULT_MIGRATE_FUEL,
    DEFAULT_STEP_FUEL,
};

pub const C_WRELA_OR: u32 = 0x2000_0001;
pub const C_SEATS_REF_SPEC: u32 = 0x2000_0010;
pub const C_SEATS_BITSET_SPEC: u32 = 0x2000_0011;
pub const C_SEATS_SPEC: u32 = 0x2000_0012;
pub const C_SEATS_MIGRATE_SPEC: u32 = 0x2000_0013;
pub const C_SEATS_MIGRATE_BACK_SPEC: u32 = 0x2000_0014;

#[derive(Debug)]
pub enum AdmitError {
    Verify(VerifyError),
    Core(CoreError),
    Hol(HolError),
    ForbiddenAxioms(u32),
}

impl fmt::Display for AdmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verify(e) => write!(f, "verification failed: {e}"),
            Self::Core(e) => write!(f, "core error: {e}"),
            Self::Hol(e) => write!(f, "hol error: {e:?}"),
            Self::ForbiddenAxioms(mask) => write!(f, "forbidden axiom bits: 0x{mask:x}"),
        }
    }
}

impl std::error::Error for AdmitError {}

impl From<VerifyError> for AdmitError {
    fn from(e: VerifyError) -> Self {
        Self::Verify(e)
    }
}

impl From<CoreError> for AdmitError {
    fn from(e: CoreError) -> Self {
        Self::Core(e)
    }
}

impl From<HolError> for AdmitError {
    fn from(e: HolError) -> Self {
        Self::Hol(e)
    }
}

#[derive(Debug, Clone)]
pub struct SeatsSpecHashes {
    pub prelude: PreludeHashes,
    pub or_def: Hash,
    pub ref_spec: Hash,
    pub bitset_spec: Hash,
    pub shared_spec: Hash,
    pub migrate_spec: Hash,
    pub migrate_back_spec: Hash,
}

#[derive(Debug, Clone)]
pub struct SeatsAdmissionReport {
    pub specs: SeatsSpecHashes,
    pub ref_plan: CompiledPlan,
    pub bitset_plan: CompiledPlan,
    pub migrate_ref_to_bitset: CompiledMigration,
    pub migrate_bitset_to_ref: CompiledMigration,
    pub ref_hash: Hash,
    pub bitset_hash: Hash,
    pub migrate_hash: Hash,
    pub migrate_back_hash: Hash,
    pub ref_verify: StepVerificationReport,
    pub bitset_verify: StepVerificationReport,
    pub migrate_verify: MigrationVerificationReport,
    pub migrate_back_verify: MigrationVerificationReport,
    pub ref_implements_thm: Hash,
    pub bitset_implements_thm: Hash,
    pub refines_thm: Hash,
    pub migrate_implements_thm: Hash,
    pub migrate_back_implements_thm: Hash,
    pub ref_resource_bound_thm: Hash,
    pub bitset_resource_bound_thm: Hash,
    pub migrate_resource_bound_thm: Hash,
    pub non_foundational_axioms: u32,
}

fn mk_c_or_const(arena: &mut HolArena) -> TermId {
    arena.mk_const(C_WRELA_OR, Vec::new())
}

fn mk_c_or(arena: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c_or = mk_c_or_const(arena);
    let op = arena.mk_app(c_or, p);
    arena.mk_app(op, q)
}

fn mk_or_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let p = arena.mk_bvar(2, b);
    let q = arena.mk_bvar(1, b);
    let r = arena.mk_bvar(0, b);
    let pr = mk_c_imp(arena, p, r);
    let qr = mk_c_imp(arena, q, r);
    let qr_r = mk_c_imp(arena, qr, r);
    let body = mk_c_imp(arena, pr, qr_r);
    let lhs = arena.mk_abs(b, body);
    let c_true = mk_c_true(arena);
    let rhs = arena.mk_abs(b, c_true);
    let eq = arena.mk_eq_typed(bb, lhs, rhs);
    let abs_q = arena.mk_abs(b, eq);
    arena.mk_abs(b, abs_q)
}

fn mk_or_body_applied_p(arena: &mut HolArena, p: TermId) -> TermId {
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let q = arena.mk_bvar(1, b);
    let r = arena.mk_bvar(0, b);
    let pr = mk_c_imp(arena, p, r);
    let qr = mk_c_imp(arena, q, r);
    let qr_r = mk_c_imp(arena, qr, r);
    let body = mk_c_imp(arena, pr, qr_r);
    let lhs = arena.mk_abs(b, body);
    let c_true = mk_c_true(arena);
    let rhs = arena.mk_abs(b, c_true);
    let eq = arena.mk_eq_typed(bb, lhs, rhs);
    arena.mk_abs(b, eq)
}

fn unfold_or(pb: &mut ProofBuilder<'_>, or_def: u32, p: TermId, q: TermId) -> u32 {
    let or_rhs = mk_or_rhs(pb.arena_mut());
    let r_p = pb.refl(p);
    let c1 = pb.mk_comb(or_def, r_p);
    let b1 = pb.beta_reduce(or_rhs, p);
    let t1 = pb.trans(c1, b1);
    let r_q = pb.refl(q);
    let c2 = pb.mk_comb(t1, r_q);
    let mid = mk_or_body_applied_p(pb.arena_mut(), p);
    let b2 = pb.beta_reduce(mid, q);
    pb.trans(c2, b2)
}

#[allow(clippy::too_many_arguments)]
fn imp_intro(
    pb: &mut ProofBuilder<'_>,
    hyp_p: TermId,
    th_q: u32,
    q: TermId,
    truth: u32,
    and_def: u32,
    imp_def: u32,
) -> u32 {
    let b = pb.arena().ty_bool();
    let a_p = pb.assume(hyp_p);
    let th_and = pb.conj(a_p, hyp_p, th_q, q, truth, and_def);
    let and_pq = mk_c_and(pb.arena_mut(), hyp_p, q);
    let a_and = pb.assume(and_pq);
    let th_p = pb.conj_elim_l(a_and, hyp_p, q, truth, and_def);
    let and_eq_p = pb.deduct(th_and, th_p);
    let unfold = pb.unfold_imp(imp_def, hyp_p, q);
    let imp_pq = mk_c_imp(pb.arena_mut(), hyp_p, q);
    let fold = pb.sym(unfold, imp_pq, b);
    pb.eq_mp(fold, and_eq_p)
}

fn fresh_bool_fvar_id(arena: &HolArena, p: TermId, q: TermId) -> u32 {
    let b = arena.ty_bool();
    let mut id = 910_000u32;
    while arena.contains_fvar(p, id, b) || arena.contains_fvar(q, id, b) {
        id = id.wrapping_add(1);
    }
    id
}

#[allow(clippy::too_many_arguments)]
fn or_intro_l(
    pb: &mut ProofBuilder<'_>,
    th_p: u32,
    p: TermId,
    q: TermId,
    truth: u32,
    and_def: u32,
    imp_def: u32,
    or_def: u32,
) -> u32 {
    let b = pb.arena().ty_bool();
    let r_id = fresh_bool_fvar_id(pb.arena(), p, q);
    let r = pb.arena_mut().mk_fvar(r_id, b);
    let imp_pr = mk_c_imp(pb.arena_mut(), p, r);
    let imp_qr = mk_c_imp(pb.arena_mut(), q, r);
    let imp_qr_r = mk_c_imp(pb.arena_mut(), imp_qr, r);

    let a_pr = pb.assume(imp_pr);
    let th_r = pb.mp(a_pr, th_p, p, r, truth, and_def, imp_def);
    let th_qr_r = imp_intro(pb, imp_qr, th_r, r, truth, and_def, imp_def);
    let th_body = imp_intro(pb, imp_pr, th_qr_r, imp_qr_r, truth, and_def, imp_def);
    let body_eq_t = pb.deduct(th_body, truth);
    let abs_eq = pb.abs(r_id, b, body_eq_t);

    let unfold = unfold_or(pb, or_def, p, q);
    let or_pq = mk_c_or(pb.arena_mut(), p, q);
    let fold = pb.sym(unfold, or_pq, b);
    pb.eq_mp(fold, abs_eq)
}

#[allow(clippy::too_many_arguments)]
fn or_intro_r(
    pb: &mut ProofBuilder<'_>,
    p: TermId,
    th_q: u32,
    q: TermId,
    truth: u32,
    and_def: u32,
    imp_def: u32,
    or_def: u32,
) -> u32 {
    let b = pb.arena().ty_bool();
    let r_id = fresh_bool_fvar_id(pb.arena(), p, q);
    let r = pb.arena_mut().mk_fvar(r_id, b);
    let imp_pr = mk_c_imp(pb.arena_mut(), p, r);
    let imp_qr = mk_c_imp(pb.arena_mut(), q, r);
    let imp_qr_r = mk_c_imp(pb.arena_mut(), imp_qr, r);

    let a_qr = pb.assume(imp_qr);
    let th_r = pb.mp(a_qr, th_q, q, r, truth, and_def, imp_def);
    let th_qr_r = imp_intro(pb, imp_qr, th_r, r, truth, and_def, imp_def);
    let th_body = imp_intro(pb, imp_pr, th_qr_r, imp_qr_r, truth, and_def, imp_def);
    let body_eq_t = pb.deduct(th_body, truth);
    let abs_eq = pb.abs(r_id, b, body_eq_t);

    let unfold = unfold_or(pb, or_def, p, q);
    let or_pq = mk_c_or(pb.arena_mut(), p, q);
    let fold = pb.sym(unfold, or_pq, b);
    pb.eq_mp(fold, abs_eq)
}

fn mk_io_table_body(
    arena: &mut HolArena,
    module_term: TermId,
    fuel_term: TermId,
    cases: &[(u32, u32)],
) -> Result<TermId, HolError> {
    let mut eqs = Vec::with_capacity(cases.len());
    for &(inp_word, out_word) in cases {
        let inp = mk_le32_input(arena, inp_word);
        eqs.push(mk_eval_eq_term(
            arena,
            module_term,
            inp,
            fuel_term,
            VmOutcome::Ok(Some(Val::I32(out_word))),
        ));
    }
    mk_conj_list(arena, &eqs)
}

fn mk_io_table_spec_rhs(arena: &mut HolArena, cases: &[(u32, u32)]) -> Result<TermId, HolError> {
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let m = arena.mk_bvar(1, ty_h);
    let f = arena.mk_bvar(0, ty_u64);
    let body = mk_io_table_body(arena, m, f, cases)?;
    let abs_f = arena.mk_abs(ty_u64, body);
    Ok(arena.mk_abs(ty_h, abs_f))
}

fn mk_seats_shared_spec_rhs(arena: &mut HolArena) -> TermId {
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let m = arena.mk_bvar(1, ty_h);
    let f = arena.mk_bvar(0, ty_u64);
    let ref_c = arena.mk_const(C_SEATS_REF_SPEC, Vec::new());
    let bit_c = arena.mk_const(C_SEATS_BITSET_SPEC, Vec::new());
    let r1 = arena.mk_app(ref_c, m);
    let r2 = arena.mk_app(r1, f);
    let b1 = arena.mk_app(bit_c, m);
    let b2 = arena.mk_app(b1, f);
    let body = mk_c_or(arena, r2, b2);
    let abs_f = arena.mk_abs(ty_u64, body);
    arena.mk_abs(ty_h, abs_f)
}

fn mk_app2_const(arena: &mut HolArena, const_id: u32, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const(const_id, Vec::new());
    let ca = arena.mk_app(c, a);
    arena.mk_app(ca, b)
}

fn admit_or_reuse_const(
    core: &mut Core,
    const_id: u32,
    build_rhs: impl Fn(&mut HolArena) -> Result<TermId, HolError>,
) -> Result<Hash, AdmitError> {
    if core.kernel().arena().consts.contains_key(&const_id) {
        let mut arena = HolArena::new();
        let rhs = build_rhs(&mut arena)?;
        let ty = {
            let b = arena.ty_bool();
            if const_id == C_WRELA_OR {
                let bb = arena.ty_fun(b, b);
                arena.ty_fun(b, bb)
            } else {
                let ty_h = arena.ty_hash();
                let ty_u64 = arena.ty_u64();
                let fb = arena.ty_fun(ty_u64, b);
                arena.ty_fun(ty_h, fb)
            }
        };
        let lhs = arena.mk_const(const_id, Vec::new());
        let concl = arena.mk_eq_typed(ty, lhs, rhs);
        let expected = hash_thm_concl(&arena, concl)?;
        if core.kernel().get_thm(&expected).is_some() {
            return Ok(expected);
        }
    }
    let mut arena = HolArena::new();
    let rhs = build_rhs(&mut arena)?;
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(const_id, 0, rhs);
    let holb = pb.encode_holb()?;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok(entry.thm_hash)
}

pub fn admit_seats_specs(core: &mut Core, ir: &MachineIr) -> Result<SeatsSpecHashes, AdmitError> {
    let prelude = admit_prelude(core)?;
    let or_def = admit_or_reuse_const(core, C_WRELA_OR, |a| Ok(mk_or_rhs(a)))?;

    let ref_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Reference)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let bitset_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Bitset)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let mig_cases: Vec<(u32, u32)> = all_16_migration_cases(true)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();
    let mig_back_cases: Vec<(u32, u32)> = all_16_migration_cases(false)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();

    let ref_spec = admit_or_reuse_const(core, C_SEATS_REF_SPEC, |a| {
        mk_io_table_spec_rhs(a, &ref_cases)
    })?;
    let bitset_spec = admit_or_reuse_const(core, C_SEATS_BITSET_SPEC, |a| {
        mk_io_table_spec_rhs(a, &bitset_cases)
    })?;
    let shared_spec =
        admit_or_reuse_const(core, C_SEATS_SPEC, |a| Ok(mk_seats_shared_spec_rhs(a)))?;
    let migrate_spec = admit_or_reuse_const(core, C_SEATS_MIGRATE_SPEC, |a| {
        mk_io_table_spec_rhs(a, &mig_cases)
    })?;
    let migrate_back_spec = admit_or_reuse_const(core, C_SEATS_MIGRATE_BACK_SPEC, |a| {
        mk_io_table_spec_rhs(a, &mig_back_cases)
    })?;

    Ok(SeatsSpecHashes {
        prelude,
        or_def,
        ref_spec,
        bitset_spec,
        shared_spec,
        migrate_spec,
        migrate_back_spec,
    })
}

pub fn prove_io_table_implements(
    prelude: &PreludeRefs,
    spec_const_id: u32,
    spec_thm_hash: Hash,
    module_hash: Hash,
    cases: &[(u32, u32)],
    fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let ty_u64 = arena.ty_u64();
    let m_lit = arena.intern_term(TermKind::HashLit(module_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
    let spec_rhs = mk_io_table_spec_rhs(&mut arena, cases)?;
    let f_bv = arena.mk_bvar(0, ty_u64);
    let mid_body = mk_io_table_body(&mut arena, m_lit, f_bv, cases)?;
    let mid_abs = arena.mk_abs(ty_u64, mid_body);
    let spec_app = mk_app2_const(&mut arena, spec_const_id, m_lit, f_lit);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(cases.len());
    for &(inp_word, out_word) in cases {
        let th = pb.wasm_eval(module_hash, inp_word.to_le_bytes().to_vec(), fuel);
        let inp = mk_le32_input(pb.arena_mut(), inp_word);
        let eq = mk_eval_eq_term(
            pb.arena_mut(),
            m_lit,
            inp,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(out_word))),
        );
        items.push((th, eq));
    }
    let (conj_th, _conj_tm) = pb.conj_all(&items, truth, and_def)?;

    let th_def = pb.ref_thm(spec_thm_hash);
    let r_m = pb.refl(m_lit);
    let c1 = pb.mk_comb(th_def, r_m);
    let b1 = pb.beta_reduce(spec_rhs, m_lit);
    let t1 = pb.trans(c1, b1);
    let r_f = pb.refl(f_lit);
    let c2 = pb.mk_comb(t1, r_f);
    let b2 = pb.beta_reduce(mid_abs, f_lit);
    let unfold = pb.trans(c2, b2);
    let fold = pb.sym(unfold, spec_app, b);
    let _final = pb.eq_mp(fold, conj_th);
    pb.encode_holb()
}

pub fn prove_shared_seats_spec(
    specs: &SeatsSpecHashes,
    module_hash: Hash,
    fuel: u64,
    plan_impl_thm: Hash,
    is_reference: bool,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let ty_u64 = arena.ty_u64();
    let m_lit = arena.intern_term(TermKind::HashLit(module_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));

    let p_ref = mk_app2_const(&mut arena, C_SEATS_REF_SPEC, m_lit, f_lit);
    let p_bit = mk_app2_const(&mut arena, C_SEATS_BITSET_SPEC, m_lit, f_lit);
    let shared_rhs = mk_seats_shared_spec_rhs(&mut arena);

    let f_bv = arena.mk_bvar(0, ty_u64);
    let mid_ref = mk_app2_const(&mut arena, C_SEATS_REF_SPEC, m_lit, f_bv);
    let mid_bit = mk_app2_const(&mut arena, C_SEATS_BITSET_SPEC, m_lit, f_bv);
    let mid_body = mk_c_or(&mut arena, mid_ref, mid_bit);
    let mid_abs = arena.mk_abs(ty_u64, mid_body);
    let shared_app = mk_app2_const(&mut arena, C_SEATS_SPEC, m_lit, f_lit);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(specs.prelude.refs.truth);
    let and_def = pb.ref_thm(specs.prelude.refs.and_def);
    let imp_def = pb.ref_thm(specs.prelude.refs.imp_def);
    let or_def = pb.ref_thm(specs.or_def);
    let th_plan = pb.ref_thm(plan_impl_thm);

    let th_or = if is_reference {
        or_intro_l(&mut pb, th_plan, p_ref, p_bit, truth, and_def, imp_def, or_def)
    } else {
        or_intro_r(&mut pb, p_ref, th_plan, p_bit, truth, and_def, imp_def, or_def)
    };

    let th_def = pb.ref_thm(specs.shared_spec);
    let r_m = pb.refl(m_lit);
    let c1 = pb.mk_comb(th_def, r_m);
    let b1 = pb.beta_reduce(shared_rhs, m_lit);
    let t1 = pb.trans(c1, b1);
    let r_f = pb.refl(f_lit);
    let c2 = pb.mk_comb(t1, r_f);
    let b2 = pb.beta_reduce(mid_abs, f_lit);
    let unfold = pb.trans(c2, b2);
    let fold = pb.sym(unfold, shared_app, b);
    let _final = pb.eq_mp(fold, th_or);
    pb.encode_holb()
}

pub fn prove_seats_refines(
    prelude: &PreludeRefs,
    ref_shared_thm: Hash,
    ref_hash: Hash,
    ref_fuel: u64,
    bitset_shared_thm: Hash,
    bitset_hash: Hash,
    bitset_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let rm = arena.intern_term(TermKind::HashLit(ref_hash));
    let rf = arena.intern_term(TermKind::U64Lit(ref_fuel));
    let bm = arena.intern_term(TermKind::HashLit(bitset_hash));
    let bf = arena.intern_term(TermKind::U64Lit(bitset_fuel));

    let p_old = mk_app2_const(&mut arena, C_SEATS_SPEC, rm, rf);
    let p_new = mk_app2_const(&mut arena, C_SEATS_SPEC, bm, bf);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);
    let th_old = pb.ref_thm(ref_shared_thm);
    let th_new = pb.ref_thm(bitset_shared_thm);
    let _ = pb.conj(th_old, p_old, th_new, p_new, truth, and_def);
    pb.encode_holb()
}

pub fn prove_io_table_resource_bound(
    prelude: &PreludeRefs,
    module_hash: Hash,
    cases: &[(u32, u32)],
    max_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    if cases.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let mut arena = HolArena::new();
    let m_lit = arena.intern_term(TermKind::HashLit(module_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(max_fuel));
    let f_zero = arena.intern_term(TermKind::U64Lit(0));

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(cases.len() + 1);
    for &(inp_word, out_word) in cases {
        let th = pb.wasm_eval(module_hash, inp_word.to_le_bytes().to_vec(), max_fuel);
        let inp = mk_le32_input(pb.arena_mut(), inp_word);
        let eq = mk_eval_eq_term(
            pb.arena_mut(),
            m_lit,
            inp,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(out_word))),
        );
        items.push((th, eq));
    }
    let z_inp_word = cases[0].0;
    let z_th = pb.wasm_eval(module_hash, z_inp_word.to_le_bytes().to_vec(), 0);
    let z_inp = mk_le32_input(pb.arena_mut(), z_inp_word);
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

pub fn admit_seats_refinement_and_migration(
    core: &mut Core,
    ir: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<SeatsAdmissionReport, AdmitError> {
    let ref_plan = lower_seats_reference(ir).map_err(VerifyError::from)?;
    let bitset_plan = lower_seats_bitset(ir).map_err(VerifyError::from)?;
    let migrate_ref_to_bitset = lower_seats_migrate_ref_to_bitset().map_err(VerifyError::from)?;
    let migrate_bitset_to_ref = lower_seats_migrate_bitset_to_ref().map_err(VerifyError::from)?;

    if let Some(d) = deploy {
        check_deploy_limits(d, ref_plan.code_size)?;
        check_deploy_limits(d, bitset_plan.code_size)?;
        check_deploy_limits(d, migrate_ref_to_bitset.code_size)?;
    }

    let ref_verify =
        verify_seats_plan_exhaustive(ir, SeatsPlanKind::Reference, &ref_plan.wasm, DEFAULT_STEP_FUEL)?;
    let bitset_verify =
        verify_seats_plan_exhaustive(ir, SeatsPlanKind::Bitset, &bitset_plan.wasm, DEFAULT_STEP_FUEL)?;
    let migrate_verify =
        verify_seats_migration_exhaustive(&migrate_ref_to_bitset.wasm, true, DEFAULT_MIGRATE_FUEL)?;
    let migrate_back_verify =
        verify_seats_migration_exhaustive(&migrate_bitset_to_ref.wasm, false, DEFAULT_MIGRATE_FUEL)?;

    let specs = admit_seats_specs(core, ir)?;

    let ref_hash = core.put_wasm(&ref_plan.wasm)?;
    let bitset_hash = core.put_wasm(&bitset_plan.wasm)?;
    let migrate_hash = core.put_wasm(&migrate_ref_to_bitset.wasm)?;
    let migrate_back_hash = core.put_wasm(&migrate_bitset_to_ref.wasm)?;

    let ref_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Reference)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let bitset_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Bitset)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let mig_cases: Vec<(u32, u32)> = all_16_migration_cases(true)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();
    let mig_back_cases: Vec<(u32, u32)> = all_16_migration_cases(false)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();

    // Exact tight fuel bounds measured on exhaustive 128-case / 16-case verification.
    let ref_fuel = ref_verify.max_fuel;
    let bitset_fuel = bitset_verify.max_fuel;
    let mig_fuel = migrate_verify.max_fuel;
    let mig_back_fuel = migrate_back_verify.max_fuel;

    // 1. Plan-specific Implements proofs (128 cases each).
    let ref_plan_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_REF_SPEC,
        specs.ref_spec,
        ref_hash,
        &ref_cases,
        ref_fuel,
    )?;
    let ref_plan_thm = core
        .admit(
            &ref_plan_holb,
            Relationship::Implements {
                spec_hash: specs.ref_spec,
                module_hash: ref_hash,
            },
        )?
        .thm_hash;

    let bitset_plan_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_BITSET_SPEC,
        specs.bitset_spec,
        bitset_hash,
        &bitset_cases,
        bitset_fuel,
    )?;
    let bitset_plan_thm = core
        .admit(
            &bitset_plan_holb,
            Relationship::Implements {
                spec_hash: specs.bitset_spec,
                module_hash: bitset_hash,
            },
        )?
        .thm_hash;

    // 2. Shared Seats Implements proofs + Refines proof (reference -> bitset).
    let ref_shared_holb =
        prove_shared_seats_spec(&specs, ref_hash, ref_fuel, ref_plan_thm, true)?;
    let ref_implements_thm = core
        .admit(
            &ref_shared_holb,
            Relationship::Implements {
                spec_hash: specs.shared_spec,
                module_hash: ref_hash,
            },
        )?
        .thm_hash;

    let bitset_shared_holb =
        prove_shared_seats_spec(&specs, bitset_hash, bitset_fuel, bitset_plan_thm, false)?;
    let bitset_implements_thm = core
        .admit(
            &bitset_shared_holb,
            Relationship::Implements {
                spec_hash: specs.shared_spec,
                module_hash: bitset_hash,
            },
        )?
        .thm_hash;

    let refines_holb = prove_seats_refines(
        &specs.prelude.refs,
        ref_implements_thm,
        ref_hash,
        ref_fuel,
        bitset_implements_thm,
        bitset_hash,
        bitset_fuel,
    )?;
    let refines_thm = core
        .admit(
            &refines_holb,
            Relationship::Refines {
                old_module_hash: ref_hash,
                new_module_hash: bitset_hash,
                spec_hash: specs.shared_spec,
            },
        )?
        .thm_hash;

    // 3. Migration Implements proofs (16 states each).
    let mig_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_MIGRATE_SPEC,
        specs.migrate_spec,
        migrate_hash,
        &mig_cases,
        mig_fuel,
    )?;
    let migrate_implements_thm = core
        .admit(
            &mig_holb,
            Relationship::Implements {
                spec_hash: specs.migrate_spec,
                module_hash: migrate_hash,
            },
        )?
        .thm_hash;

    let mig_back_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_MIGRATE_BACK_SPEC,
        specs.migrate_back_spec,
        migrate_back_hash,
        &mig_back_cases,
        mig_back_fuel,
    )?;
    let migrate_back_implements_thm = core
        .admit(
            &mig_back_holb,
            Relationship::Implements {
                spec_hash: specs.migrate_back_spec,
                module_hash: migrate_back_hash,
            },
        )?
        .thm_hash;

    // 4. Tight ResourceBound proofs for reference, bitset, and migration modules.
    let ref_rb_holb =
        prove_io_table_resource_bound(&specs.prelude.refs, ref_hash, &ref_cases, ref_fuel)?;
    let ref_resource_bound_thm = core
        .admit(
            &ref_rb_holb,
            Relationship::ResourceBound {
                module_hash: ref_hash,
                max_fuel: ref_fuel,
            },
        )?
        .thm_hash;

    let bitset_rb_holb =
        prove_io_table_resource_bound(&specs.prelude.refs, bitset_hash, &bitset_cases, bitset_fuel)?;
    let bitset_resource_bound_thm = core
        .admit(
            &bitset_rb_holb,
            Relationship::ResourceBound {
                module_hash: bitset_hash,
                max_fuel: bitset_fuel,
            },
        )?
        .thm_hash;

    let mig_rb_holb =
        prove_io_table_resource_bound(&specs.prelude.refs, migrate_hash, &mig_cases, mig_fuel)?;
    let migrate_resource_bound_thm = core
        .admit(
            &mig_rb_holb,
            Relationship::ResourceBound {
                module_hash: migrate_hash,
                max_fuel: mig_fuel,
            },
        )?
        .thm_hash;

    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }
    if bad_axioms != 0 {
        return Err(AdmitError::ForbiddenAxioms(bad_axioms));
    }

    Ok(SeatsAdmissionReport {
        specs,
        ref_plan,
        bitset_plan,
        migrate_ref_to_bitset,
        migrate_bitset_to_ref,
        ref_hash,
        bitset_hash,
        migrate_hash,
        migrate_back_hash,
        ref_verify,
        bitset_verify,
        migrate_verify,
        migrate_back_verify,
        ref_implements_thm,
        bitset_implements_thm,
        refines_thm,
        migrate_implements_thm,
        migrate_back_implements_thm,
        ref_resource_bound_thm,
        bitset_resource_bound_thm,
        migrate_resource_bound_thm,
        non_foundational_axioms: bad_axioms,
    })
}
