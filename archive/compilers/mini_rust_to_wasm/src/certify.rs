use std::fmt;
use std::path::Path;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{HolArena, HolError, TermId, TermKind};
use holw_core::sha256::Hash;
use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use holw_sdk::{
    mk_c_and, mk_conj_list, mk_eval_eq_term, mk_eval_wasm_term, PreludeRefs, ProofBuilder,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CertError {
    Spec(String),
    Hol(HolError),
    Core(String),
    Wasm(String),
    EmptyDomain,
    UnsoundChecker {
        pair_index: usize,
        input_word: u32,
        checker_outcome: VmOutcome,
        lhs_outcome: VmOutcome,
        rhs_outcome: VmOutcome,
    },
    UnexpectedReject {
        pair_index: usize,
        input_word: u32,
        checker_outcome: VmOutcome,
    },
    UnexpectedAccept {
        pair_index: usize,
        input_word: u32,
        checker_outcome: VmOutcome,
    },
}

impl fmt::Display for CertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Spec(s) => write!(f, "spec: {s}"),
            Self::Hol(e) => write!(f, "hol: {e:?}"),
            Self::Core(s) => write!(f, "core: {s}"),
            Self::Wasm(s) => write!(f, "wasm: {s}"),
            Self::EmptyDomain => write!(f, "empty verification domain"),
            Self::UnsoundChecker {
                pair_index,
                input_word,
                checker_outcome,
                lhs_outcome,
                rhs_outcome,
            } => write!(
                f,
                "unsound checker on pair {pair_index} (word=0x{input_word:08x}): checker={checker_outcome:?}, lhs={lhs_outcome:?}, rhs={rhs_outcome:?}"
            ),
            Self::UnexpectedReject {
                pair_index,
                input_word,
                checker_outcome,
            } => write!(
                f,
                "checker rejected equivalent pair {pair_index} (word=0x{input_word:08x}): {checker_outcome:?}"
            ),
            Self::UnexpectedAccept {
                pair_index,
                input_word,
                checker_outcome,
            } => write!(
                f,
                "checker did not return Ok(I32(0)) on inequivalent pair {pair_index} (word=0x{input_word:08x}): {checker_outcome:?}"
            ),
        }
    }
}

impl std::error::Error for CertError {}

impl From<HolError> for CertError {
    fn from(e: HolError) -> Self {
        Self::Hol(e)
    }
}

#[derive(Debug, Clone)]
pub struct EqCheckerSpec {
    pub spec_thm_hash: Hash,
    pub fold_thm_hash: Hash,
    pub spec_const_id: u32,
    pub spec_holb: Vec<u8>,
    pub fold_holb: Vec<u8>,
}

fn build_eq_checker_fold_holb(
    spec_thm_hash: Hash,
    spec_const_id: u32,
) -> Result<(Vec<u8>, Hash), HolError> {
    let mut arena = HolArena::new();
    let (th, tb, tu, tbool) = (
        arena.ty_hash(),
        arena.ty_bytes(),
        arena.ty_u64(),
        arena.ty_bool(),
    );
    let vc = arena.mk_fvar(0, th);
    let vl = arena.mk_fvar(1, th);
    let vr = arena.mk_fvar(2, th);
    let vi = arena.mk_fvar(3, tb);
    let vf = arena.mk_fvar(4, tu);

    let mut pb = ProofBuilder::new(&mut arena);
    let s0 = pb.ref_thm(spec_thm_hash);

    let r_c = pb.refl(vc);
    let c1 = pb.mk_comb(s0, r_c);
    let lam0 = mk_spec_lam(pb.arena_mut(), None, None, None, None, None);
    let b1 = pb.beta(lam0, vc);
    let t1 = pb.trans(c1, b1);

    let r_l = pb.refl(vl);
    let c2 = pb.mk_comb(t1, r_l);
    let lam1 = mk_spec_lam(pb.arena_mut(), Some(vc), None, None, None, None);
    let b2 = pb.beta(lam1, vl);
    let t2 = pb.trans(c2, b2);

    let r_r = pb.refl(vr);
    let c3 = pb.mk_comb(t2, r_r);
    let lam2 = mk_spec_lam(pb.arena_mut(), Some(vc), Some(vl), None, None, None);
    let b3 = pb.beta(lam2, vr);
    let t3 = pb.trans(c3, b3);

    let r_i = pb.refl(vi);
    let c4 = pb.mk_comb(t3, r_i);
    let lam3 = mk_spec_lam(pb.arena_mut(), Some(vc), Some(vl), Some(vr), None, None);
    let b4 = pb.beta(lam3, vi);
    let t4 = pb.trans(c4, b4);

    let r_f = pb.refl(vf);
    let c5 = pb.mk_comb(t4, r_f);
    let lam4 = mk_spec_lam(
        pb.arena_mut(),
        Some(vc),
        Some(vl),
        Some(vr),
        Some(vi),
        None,
    );
    let b5 = pb.beta(lam4, vf);
    let t5 = pb.trans(c5, b5);

    let app_tm = mk_spec_app(pb.arena_mut(), spec_const_id, vc, vl, vr, vi, vf);
    let _fold = pb.sym(t5, app_tm, tbool);
    let holb = pb.encode_holb()?;

    let body = mk_spec_body(pb.arena_mut(), vc, vl, vr, vi, vf);
    let concl = pb.arena_mut().mk_eq_typed(tbool, body, app_tm);
    let fold_hash = holw_core::holb::hash_thm_concl(pb.arena(), concl)?;
    Ok((holb, fold_hash))
}

pub fn load_eq_checker_spec(spec_path: &Path) -> Result<EqCheckerSpec, CertError> {
    let compiled = spec_compiler::compile_file(spec_path)
        .map_err(|e| CertError::Spec(format!("{}: {e}", spec_path.display())))?;
    let expected_const_id = spec_compiler::spec_const_id("eq_checker_spec");
    let last = compiled
        .defs
        .last()
        .ok_or_else(|| CertError::Spec("compiled spec has no definitions".into()))?;
    if !last.is_intent || last.name != "eq_checker_spec" || last.const_id != expected_const_id {
        return Err(CertError::Spec(
            "expected final #[intent] definition to be `eq_checker_spec`".into(),
        ));
    }
    let (fold_holb, fold_thm_hash) =
        build_eq_checker_fold_holb(compiled.thm_hash, expected_const_id)?;
    Ok(EqCheckerSpec {
        spec_thm_hash: compiled.thm_hash,
        fold_thm_hash,
        spec_const_id: expected_const_id,
        spec_holb: compiled.holb,
        fold_holb,
    })
}

pub fn admit_eq_checker_spec(core: &mut Core, spec: &EqCheckerSpec) -> Result<Hash, CoreError> {
    if core.kernel().get_thm(&spec.spec_thm_hash).is_none() {
        core.admit(&spec.spec_holb, holw_core::relation::Relationship::Theorem)?;
    }
    if core.kernel().get_thm(&spec.fold_thm_hash).is_none() {
        let entry = core.admit(&spec.fold_holb, holw_core::relation::Relationship::Theorem)?;
        debug_assert_eq!(entry.thm_hash, spec.fold_thm_hash);
    }
    Ok(spec.spec_thm_hash)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EquivObligation {
    pub lhs_hash: Hash,
    pub rhs_hash: Hash,
    pub input_bytes: [u8; 4],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RejectObligation {
    pub input_bytes: [u8; 4],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerDomain {
    pub accepted: Vec<EquivObligation>,
    pub rejected: Vec<RejectObligation>,
}

fn mk_spec_body(
    arena: &mut HolArena,
    c: TermId,
    l: TermId,
    r: TermId,
    inp: TermId,
    fuel: TermId,
) -> TermId {
    let to = arena.ty_outcome();
    let ec = mk_eval_wasm_term(arena, c, inp, fuel);
    let one = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
    let req = arena.mk_eq_typed(to, ec, one);
    let el = mk_eval_wasm_term(arena, l, inp, fuel);
    let er = mk_eval_wasm_term(arena, r, inp, fuel);
    let ens = arena.mk_eq_typed(to, el, er);
    arena.mk_imp(req, ens)
}

fn mk_spec_app(
    arena: &mut HolArena,
    spec_const_id: u32,
    c: TermId,
    l: TermId,
    r: TermId,
    inp: TermId,
    fuel: TermId,
) -> TermId {
    let head = arena.mk_const0(spec_const_id);
    let a1 = arena.mk_app(head, c);
    let a2 = arena.mk_app(a1, l);
    let a3 = arena.mk_app(a2, r);
    let a4 = arena.mk_app(a3, inp);
    arena.mk_app(a4, fuel)
}

fn mk_spec_lam(
    arena: &mut HolArena,
    c: Option<TermId>,
    l: Option<TermId>,
    r: Option<TermId>,
    inp: Option<TermId>,
    fuel: Option<TermId>,
) -> TermId {
    let (th, tb, tu) = (arena.ty_hash(), arena.ty_bytes(), arena.ty_u64());
    let tc = c.unwrap_or_else(|| arena.mk_fvar(10, th));
    let tl = l.unwrap_or_else(|| arena.mk_fvar(11, th));
    let tr = r.unwrap_or_else(|| arena.mk_fvar(12, th));
    let ti = inp.unwrap_or_else(|| arena.mk_fvar(13, tb));
    let tf = fuel.unwrap_or_else(|| arena.mk_fvar(14, tu));
    let mut t = mk_spec_body(arena, tc, tl, tr, ti, tf);
    for (opt, fid, ty) in [
        (fuel, 14, tu),
        (inp, 13, tb),
        (r, 12, th),
        (l, 11, th),
        (c, 10, th),
    ] {
        if opt.is_none() {
            let ab = arena.abstract_fvar(t, fid, ty, 0);
            t = arena.mk_abs(ty, ab);
        }
    }
    t
}

#[derive(Clone, Copy)]
struct SpecializedPair {
    lhs_hash: Hash,
    rhs_hash: Hash,
    l_lit: TermId,
    r_lit: TermId,
    fold_clrf: u32,
}

struct SharedSpecCtx {
    spec_const_id: u32,
    checker_hash: Hash,
    c_lit: TermId,
    f_lit: TermId,
    fuel: u64,
    truth_prim: u32,
    r_fvar: u32,
    bbb: holw_core::hol::TypeId,
    fold_cf: u32,
}

impl SharedSpecCtx {
    fn init(
        pb: &mut ProofBuilder<'_>,
        spec: &EqCheckerSpec,
        checker_hash: Hash,
        fuel: u64,
    ) -> Self {
        let b = pb.arena().ty_bool();
        let bb = pb.arena_mut().ty_fun(b, b);
        let bbb = pb.arena_mut().ty_fun(b, bb);
        let bv0 = pb.arena_mut().mk_bvar(0, b);
        let id_b = pb.arena_mut().mk_abs(b, bv0);
        let truth_prim = pb.refl(id_b);

        let f_var = pb.arena_mut().mk_fvar(0, bbb);
        let r_fvar = pb.refl(f_var);

        let th = pb.arena().ty_hash();
        let tu = pb.arena().ty_u64();
        let c_lit = pb.arena_mut().intern_term(TermKind::HashLit(checker_hash));
        let f_lit = pb.arena_mut().intern_term(TermKind::U64Lit(fuel));

        let fold_ref = pb.ref_thm(spec.fold_thm_hash);
        let fold_cf = pb.inst_term(fold_ref, vec![(0, th, c_lit), (4, tu, f_lit)]);

        Self {
            spec_const_id: spec.spec_const_id,
            checker_hash,
            c_lit,
            f_lit,
            fuel,
            truth_prim,
            r_fvar,
            bbb,
            fold_cf,
        }
    }

    fn specialize_pair(
        &self,
        pb: &mut ProofBuilder<'_>,
        lhs_hash: Hash,
        rhs_hash: Hash,
    ) -> SpecializedPair {
        let th = pb.arena().ty_hash();
        let l_lit = pb.arena_mut().intern_term(TermKind::HashLit(lhs_hash));
        let r_lit = pb.arena_mut().intern_term(TermKind::HashLit(rhs_hash));
        let fold_clrf = pb.inst_term(self.fold_cf, vec![(1, th, l_lit), (2, th, r_lit)]);
        SpecializedPair {
            lhs_hash,
            rhs_hash,
            l_lit,
            r_lit,
            fold_clrf,
        }
    }

    fn prove_with_pair(
        &self,
        pb: &mut ProofBuilder<'_>,
        pair: SpecializedPair,
        input_bytes: &[u8],
    ) -> (u32, TermId) {
        let to = pb.arena().ty_outcome();
        let tb = pb.arena().ty_bytes();
        let inp_lit = pb.arena_mut().intern_bytes(input_bytes);

        let th_c = pb.wasm_eval(self.checker_hash, input_bytes.to_vec(), self.fuel);
        let th_l = pb.wasm_eval(pair.lhs_hash, input_bytes.to_vec(), self.fuel);
        let th_r = pb.wasm_eval(pair.rhs_hash, input_bytes.to_vec(), self.fuel);

        let eval_r_tm = mk_eval_wasm_term(pb.arena_mut(), pair.r_lit, inp_lit, self.f_lit);
        let th_r_sym = pb.sym(th_r, eval_r_tm, to);
        let th_p = pb.trans(th_l, th_r_sym);

        let q_eq_t = pb.deduct(th_c, self.truth_prim);
        let p_eq_t = pb.deduct(th_p, self.truth_prim);
        let fq = pb.mk_comb(self.r_fvar, q_eq_t);
        let fqp = pb.mk_comb(fq, p_eq_t);
        let and_qp = pb.abs(0, self.bbb, fqp);
        let imp_qp = pb.deduct(and_qp, th_c);

        let fold = pb.inst_term(pair.fold_clrf, vec![(3, tb, inp_lit)]);
        let thm = pb.eq_mp(fold, imp_qp);
        let app_tm = mk_spec_app(
            pb.arena_mut(),
            self.spec_const_id,
            self.c_lit,
            pair.l_lit,
            pair.r_lit,
            inp_lit,
            self.f_lit,
        );
        (thm, app_tm)
    }
}

pub fn prove_single_eq_checker_obligation(
    spec: &EqCheckerSpec,
    checker_hash: Hash,
    lhs_hash: Hash,
    rhs_hash: Hash,
    input_bytes: &[u8],
    fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let (th, tb, tu, to, b) = (
        arena.ty_hash(),
        arena.ty_bytes(),
        arena.ty_u64(),
        arena.ty_outcome(),
        arena.ty_bool(),
    );
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    let bv0 = arena.mk_bvar(0, b);
    let id_b = arena.mk_abs(b, bv0);
    let f_var = arena.mk_fvar(0, bbb);

    let c_lit = arena.intern_term(TermKind::HashLit(checker_hash));
    let l_lit = arena.intern_term(TermKind::HashLit(lhs_hash));
    let r_lit = arena.intern_term(TermKind::HashLit(rhs_hash));
    let inp_lit = arena.intern_bytes(input_bytes);
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
    let eval_r_tm = mk_eval_wasm_term(&mut arena, r_lit, inp_lit, f_lit);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth_prim = pb.refl(id_b);
    let th_c = pb.wasm_eval(checker_hash, input_bytes.to_vec(), fuel);
    let th_l = pb.wasm_eval(lhs_hash, input_bytes.to_vec(), fuel);
    let th_r = pb.wasm_eval(rhs_hash, input_bytes.to_vec(), fuel);
    let th_r_sym = pb.sym(th_r, eval_r_tm, to);
    let th_p = pb.trans(th_l, th_r_sym);

    let q_eq_t = pb.deduct(th_c, truth_prim);
    let p_eq_t = pb.deduct(th_p, truth_prim);
    let r_fvar = pb.refl(f_var);
    let fq = pb.mk_comb(r_fvar, q_eq_t);
    let fqp = pb.mk_comb(fq, p_eq_t);
    let and_qp = pb.abs(0, bbb, fqp);
    let imp_qp = pb.deduct(and_qp, th_c);

    let fold_ref = pb.ref_thm(spec.fold_thm_hash);
    let fold = pb.inst_term(
        fold_ref,
        vec![
            (0, th, c_lit),
            (1, th, l_lit),
            (2, th, r_lit),
            (3, tb, inp_lit),
            (4, tu, f_lit),
        ],
    );
    let _thm = pb.eq_mp(fold, imp_qp);
    pb.encode_holb()
}

pub fn checker_domain_formula(
    arena: &mut HolArena,
    spec_const_id: u32,
    checker_hash: Hash,
    domain: &CheckerDomain,
    fuel: u64,
) -> Result<TermId, HolError> {
    if domain.accepted.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let c_lit = arena.intern_term(TermKind::HashLit(checker_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
    let mut terms = Vec::with_capacity(domain.accepted.len() + domain.rejected.len());
    for ob in &domain.accepted {
        let l_lit = arena.intern_term(TermKind::HashLit(ob.lhs_hash));
        let r_lit = arena.intern_term(TermKind::HashLit(ob.rhs_hash));
        let inp_lit = arena.intern_bytes(&ob.input_bytes);
        terms.push(mk_spec_app(
            arena,
            spec_const_id,
            c_lit,
            l_lit,
            r_lit,
            inp_lit,
            f_lit,
        ));
    }
    for rej in &domain.rejected {
        let inp_lit = arena.intern_bytes(&rej.input_bytes);
        terms.push(mk_eval_eq_term(
            arena,
            c_lit,
            inp_lit,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(0))),
        ));
    }
    mk_conj_list(arena, &terms)
}

pub fn expected_checker_domain_thm_hash(
    spec: &EqCheckerSpec,
    checker_hash: Hash,
    domain: &CheckerDomain,
    fuel: u64,
) -> Result<Hash, HolError> {
    let mut arena = HolArena::new();
    let concl = checker_domain_formula(&mut arena, spec.spec_const_id, checker_hash, domain, fuel)?;
    holw_core::holb::hash_thm_concl(&arena, concl)
}

pub fn prove_sound_checker_domain(
    prelude: &PreludeRefs,
    spec: &EqCheckerSpec,
    checker_hash: Hash,
    domain: &CheckerDomain,
    fuel: u64,
) -> Result<Vec<u8>, HolError> {
    if domain.accepted.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let ctx = SharedSpecCtx::init(&mut pb, spec, checker_hash, fuel);
    let mut items = Vec::with_capacity(domain.accepted.len() + domain.rejected.len());

    let mut cached_pair: Option<SpecializedPair> = None;
    for ob in &domain.accepted {
        let pair = match cached_pair {
            Some(p) if p.lhs_hash == ob.lhs_hash && p.rhs_hash == ob.rhs_hash => p,
            _ => {
                let p = ctx.specialize_pair(&mut pb, ob.lhs_hash, ob.rhs_hash);
                cached_pair = Some(p);
                p
            }
        };
        items.push(ctx.prove_with_pair(&mut pb, pair, &ob.input_bytes));
    }

    for rej in &domain.rejected {
        let th = pb.wasm_eval(checker_hash, rej.input_bytes.to_vec(), fuel);
        let inp_lit = pb.arena_mut().intern_bytes(&rej.input_bytes);
        let tm = mk_eval_eq_term(
            pb.arena_mut(),
            ctx.c_lit,
            inp_lit,
            ctx.f_lit,
            VmOutcome::Ok(Some(Val::I32(0))),
        );
        items.push((th, tm));
    }

    let _ = pb.conj_all(&items, truth, and_def)?;
    pb.encode_holb()
}

pub fn prove_checker_resource_bound(
    prelude: &PreludeRefs,
    checker_hash: Hash,
    sample_accept_input: [u8; 4],
    sample_reject_input: [u8; 4],
    max_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let c_lit = arena.intern_term(TermKind::HashLit(checker_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(max_fuel));
    let f_zero = arena.intern_term(TermKind::U64Lit(0));

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let th_acc = pb.wasm_eval(checker_hash, sample_accept_input.to_vec(), max_fuel);
    let inp_acc = pb.arena_mut().intern_bytes(&sample_accept_input);
    let tm_acc = mk_eval_eq_term(
        pb.arena_mut(),
        c_lit,
        inp_acc,
        f_lit,
        VmOutcome::Ok(Some(Val::I32(1))),
    );

    let th_rej = pb.wasm_eval(checker_hash, sample_reject_input.to_vec(), max_fuel);
    let inp_rej = pb.arena_mut().intern_bytes(&sample_reject_input);
    let tm_rej = mk_eval_eq_term(
        pb.arena_mut(),
        c_lit,
        inp_rej,
        f_lit,
        VmOutcome::Ok(Some(Val::I32(0))),
    );

    let th_oof = pb.wasm_eval(checker_hash, sample_accept_input.to_vec(), 0);
    let tm_oof = mk_eval_eq_term(
        pb.arena_mut(),
        c_lit,
        inp_acc,
        f_zero,
        VmOutcome::Trap(Trap::OutOfFuel),
    );

    let _ = pb.conj_all(&[(th_acc, tm_acc), (th_rej, tm_rej), (th_oof, tm_oof)], truth, and_def)?;
    pb.encode_holb()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RefinesPair {
    pub old_sound_thm_hash: Hash,
    pub old_checker_hash: Hash,
    pub new_sound_thm_hash: Hash,
    pub new_checker_hash: Hash,
}

pub fn prove_checker_refines(
    prelude: &PreludeRefs,
    spec: &EqCheckerSpec,
    pair: RefinesPair,
    domain: &CheckerDomain,
    fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let p_old = checker_domain_formula(
        &mut arena,
        spec.spec_const_id,
        pair.old_checker_hash,
        domain,
        fuel,
    )?;
    let p_new = checker_domain_formula(
        &mut arena,
        spec.spec_const_id,
        pair.new_checker_hash,
        domain,
        fuel,
    )?;
    let _ = mk_c_and(&mut arena, p_old, p_new);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);
    let th_old = pb.ref_thm(pair.old_sound_thm_hash);
    let th_new = pb.ref_thm(pair.new_sound_thm_hash);
    let _ = pb.conj(th_old, p_old, th_new, p_new, truth, and_def);
    pb.encode_holb()
}

pub struct DomainCheckInput<'a> {
    pub pair_index: usize,
    pub lhs_wasm: &'a [u8],
    pub rhs_wasm: &'a [u8],
    pub lhs_hash: Hash,
    pub rhs_hash: Hash,
    pub input_bytes: [u8; 4],
    pub expect_equiv: bool,
}

pub fn precheck_checker_soundness(
    checker_wasm: &[u8],
    cases: &[DomainCheckInput<'_>],
    fuel: u64,
) -> Result<CheckerDomain, CertError> {
    if cases.is_empty() {
        return Err(CertError::EmptyDomain);
    }
    let checker_mod =
        parse_det_wasm(checker_wasm).map_err(|e| CertError::Wasm(format!("checker: {e:?}")))?;
    let mut accepted = Vec::new();
    let mut rejected = Vec::new();

    for case in cases {
        let word = u32::from_le_bytes(case.input_bytes);
        let c_run = eval_module_bytes(&checker_mod, &case.input_bytes, fuel);
        if case.expect_equiv {
            if c_run.outcome != VmOutcome::Ok(Some(Val::I32(1))) {
                return Err(CertError::UnexpectedReject {
                    pair_index: case.pair_index,
                    input_word: word,
                    checker_outcome: c_run.outcome,
                });
            }
            let lhs_mod =
                parse_det_wasm(case.lhs_wasm).map_err(|e| CertError::Wasm(format!("lhs: {e:?}")))?;
            let rhs_mod =
                parse_det_wasm(case.rhs_wasm).map_err(|e| CertError::Wasm(format!("rhs: {e:?}")))?;
            let l_run = eval_module_bytes(&lhs_mod, &case.input_bytes, fuel);
            let r_run = eval_module_bytes(&rhs_mod, &case.input_bytes, fuel);
            if l_run.outcome != r_run.outcome {
                return Err(CertError::UnsoundChecker {
                    pair_index: case.pair_index,
                    input_word: word,
                    checker_outcome: c_run.outcome,
                    lhs_outcome: l_run.outcome,
                    rhs_outcome: r_run.outcome,
                });
            }
            accepted.push(EquivObligation {
                lhs_hash: case.lhs_hash,
                rhs_hash: case.rhs_hash,
                input_bytes: case.input_bytes,
            });
        } else {
            if c_run.outcome == VmOutcome::Ok(Some(Val::I32(1))) {
                let lhs_mod = parse_det_wasm(case.lhs_wasm)
                    .map_err(|e| CertError::Wasm(format!("lhs: {e:?}")))?;
                let rhs_mod = parse_det_wasm(case.rhs_wasm)
                    .map_err(|e| CertError::Wasm(format!("rhs: {e:?}")))?;
                let l_run = eval_module_bytes(&lhs_mod, &case.input_bytes, fuel);
                let r_run = eval_module_bytes(&rhs_mod, &case.input_bytes, fuel);
                return Err(CertError::UnsoundChecker {
                    pair_index: case.pair_index,
                    input_word: word,
                    checker_outcome: c_run.outcome,
                    lhs_outcome: l_run.outcome,
                    rhs_outcome: r_run.outcome,
                });
            }
            if c_run.outcome != VmOutcome::Ok(Some(Val::I32(0))) {
                return Err(CertError::UnexpectedAccept {
                    pair_index: case.pair_index,
                    input_word: word,
                    checker_outcome: c_run.outcome,
                });
            }
            rejected.push(RejectObligation {
                input_bytes: case.input_bytes,
            });
        }
    }

    if accepted.is_empty() {
        return Err(CertError::EmptyDomain);
    }
    Ok(CheckerDomain { accepted, rejected })
}
