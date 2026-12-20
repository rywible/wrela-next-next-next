use archive_prelude::{admit_prelude, PreludeHashes};
use holw_core::core::Core;
use holw_core::hol::{HolArena, HolError, TermId, TermKind};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_core::wasm::{Val, VmOutcome};
use holw_sdk::{mk_eval_eq_term, PreludeRefs, ProofBuilder};

pub const C_STORE_TRACE_SPEC: u32 = 0x2000_0020;
pub const C_UNIVERSE_TRACE_SPEC: u32 = 0x2000_0030;

#[derive(Debug, Clone)]
pub struct TracePairAdmission {
    pub prelude: PreludeHashes,
    pub spec_const_id: u32,
    pub spec_hash: Hash,
    pub ref_hash: Hash,
    pub opt_hash: Hash,
    pub ref_implements_thm: Hash,
    pub opt_implements_thm: Hash,
    pub ref_resource_bound_thm: Hash,
    pub opt_resource_bound_thm: Hash,
    pub refines_holb: Vec<u8>,
    pub ref_fuel: u64,
    pub opt_fuel: u64,
}

fn mk_trace_spec_rhs(arena: &mut HolArena, input_bytes: &[u8], expected_digest: u32) -> TermId {
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let m = arena.mk_bvar(1, ty_h);
    let f = arena.mk_bvar(0, ty_u64);
    let inp = arena.intern_bytes(input_bytes);
    let body = mk_eval_eq_term(
        arena,
        m,
        inp,
        f,
        VmOutcome::Ok(Some(Val::I32(expected_digest))),
    );
    let abs_f = arena.mk_abs(ty_u64, body);
    arena.mk_abs(ty_h, abs_f)
}

fn mk_app2_const(arena: &mut HolArena, const_id: u32, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const(const_id, Vec::new());
    let ca = arena.mk_app(c, a);
    arena.mk_app(ca, b)
}

fn admit_or_reuse_trace_spec(
    core: &mut Core,
    const_id: u32,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<Hash, String> {
    if core.kernel().arena().consts.contains_key(&const_id) {
        let mut arena = HolArena::new();
        let rhs = mk_trace_spec_rhs(&mut arena, input_bytes, expected_digest);
        let b = arena.ty_bool();
        let ty_h = arena.ty_hash();
        let ty_u64 = arena.ty_u64();
        let fb = arena.ty_fun(ty_u64, b);
        let ty = arena.ty_fun(ty_h, fb);
        let lhs = arena.mk_const(const_id, Vec::new());
        let concl = arena.mk_eq_typed(ty, lhs, rhs);
        let expected = hash_thm_concl(&arena, concl).map_err(|e| format!("hash spec: {e:?}"))?;
        if core.kernel().get_thm(&expected).is_some() {
            return Ok(expected);
        }
    }
    let mut arena = HolArena::new();
    let rhs = mk_trace_spec_rhs(&mut arena, input_bytes, expected_digest);
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(const_id, 0, rhs);
    let holb = pb
        .encode_holb()
        .map_err(|e| format!("encode spec def: {e:?}"))?;
    let entry = core
        .admit(&holb, Relationship::Theorem)
        .map_err(|e| format!("admit spec def: {e}"))?;
    Ok(entry.thm_hash)
}

fn prove_trace_implements(
    spec_const_id: u32,
    spec_hash: Hash,
    module_hash: Hash,
    input_bytes: &[u8],
    expected_digest: u32,
    fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let ty_b = arena.ty_bool();
    let ty_u64 = arena.ty_u64();
    let m_lit = arena.intern_term(TermKind::HashLit(module_hash));
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
    let inp_term = arena.intern_bytes(input_bytes);

    let spec_rhs = mk_trace_spec_rhs(&mut arena, input_bytes, expected_digest);
    let f_bvar = arena.mk_bvar(0, ty_u64);
    let body_m = mk_eval_eq_term(
        &mut arena,
        m_lit,
        inp_term,
        f_bvar,
        VmOutcome::Ok(Some(Val::I32(expected_digest))),
    );
    let mid_abs = arena.mk_abs(ty_u64, body_m);
    let spec_app = mk_app2_const(&mut arena, spec_const_id, m_lit, f_lit);

    let mut pb = ProofBuilder::new(&mut arena);
    let spec_def = pb.ref_thm(spec_hash);
    let r_m = pb.refl(m_lit);
    let c1 = pb.mk_comb(spec_def, r_m);
    let b1 = pb.beta_reduce(spec_rhs, m_lit);
    let t1 = pb.trans(c1, b1);
    let r_f = pb.refl(f_lit);
    let c2 = pb.mk_comb(t1, r_f);
    let b2 = pb.beta_reduce(mid_abs, f_lit);
    let unfold = pb.trans(c2, b2);
    let ev = pb.wasm_eval(module_hash, input_bytes.to_vec(), fuel);
    let fold = pb.sym(unfold, spec_app, ty_b);
    let _ = pb.eq_mp(fold, ev);
    pb.encode_holb()
}

fn prove_trace_resource_bound(
    module_hash: Hash,
    input_bytes: &[u8],
    max_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    let _ = pb.wasm_eval(module_hash, input_bytes.to_vec(), max_fuel);
    pb.encode_holb()
}

#[allow(clippy::too_many_arguments)]
fn prove_trace_refines(
    prelude: &PreludeRefs,
    spec_const_id: u32,
    ref_impl_thm: Hash,
    ref_hash: Hash,
    ref_fuel: u64,
    opt_impl_thm: Hash,
    opt_hash: Hash,
    opt_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let rm = arena.intern_term(TermKind::HashLit(ref_hash));
    let rf = arena.intern_term(TermKind::U64Lit(ref_fuel));
    let om = arena.intern_term(TermKind::HashLit(opt_hash));
    let of = arena.intern_term(TermKind::U64Lit(opt_fuel));

    let p_old = mk_app2_const(&mut arena, spec_const_id, rm, rf);
    let p_new = mk_app2_const(&mut arena, spec_const_id, om, of);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);
    let th_old = pb.ref_thm(ref_impl_thm);
    let th_new = pb.ref_thm(opt_impl_thm);
    let _ = pb.conj(th_old, p_old, th_new, p_new, truth, and_def);
    pb.encode_holb()
}

#[allow(clippy::too_many_arguments)]
pub fn admit_trace_pair_proofs(
    core: &mut Core,
    spec_const_id: u32,
    ref_wasm: &[u8],
    ref_fuel: u64,
    opt_wasm: &[u8],
    opt_fuel: u64,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<TracePairAdmission, String> {
    let prelude = admit_prelude(core).map_err(|e| format!("admit prelude: {e}"))?;
    let spec_hash =
        admit_or_reuse_trace_spec(core, spec_const_id, input_bytes, expected_digest)?;

    let ref_hash = core
        .put_wasm(ref_wasm)
        .map_err(|e| format!("put ref wasm: {e}"))?;
    let opt_hash = core
        .put_wasm(opt_wasm)
        .map_err(|e| format!("put opt wasm: {e}"))?;

    let ref_impl_holb = prove_trace_implements(
        spec_const_id,
        spec_hash,
        ref_hash,
        input_bytes,
        expected_digest,
        ref_fuel,
    )
    .map_err(|e| format!("prove ref implements: {e:?}"))?;
    let ref_implements_thm = core
        .admit(
            &ref_impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: ref_hash,
            },
        )
        .map_err(|e| format!("admit ref implements: {e}"))?
        .thm_hash;

    let opt_impl_holb = prove_trace_implements(
        spec_const_id,
        spec_hash,
        opt_hash,
        input_bytes,
        expected_digest,
        opt_fuel,
    )
    .map_err(|e| format!("prove opt implements: {e:?}"))?;
    let opt_implements_thm = core
        .admit(
            &opt_impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: opt_hash,
            },
        )
        .map_err(|e| format!("admit opt implements: {e}"))?
        .thm_hash;

    let ref_rb_holb = prove_trace_resource_bound(ref_hash, input_bytes, ref_fuel)
        .map_err(|e| format!("prove ref resource bound: {e:?}"))?;
    let ref_resource_bound_thm = core
        .admit(
            &ref_rb_holb,
            Relationship::ResourceBound {
                module_hash: ref_hash,
                max_fuel: ref_fuel,
            },
        )
        .map_err(|e| format!("admit ref resource bound: {e}"))?
        .thm_hash;

    let opt_rb_holb = prove_trace_resource_bound(opt_hash, input_bytes, opt_fuel)
        .map_err(|e| format!("prove opt resource bound: {e:?}"))?;
    let opt_resource_bound_thm = core
        .admit(
            &opt_rb_holb,
            Relationship::ResourceBound {
                module_hash: opt_hash,
                max_fuel: opt_fuel,
            },
        )
        .map_err(|e| format!("admit opt resource bound: {e}"))?
        .thm_hash;

    let refines_holb = prove_trace_refines(
        &prelude.refs,
        spec_const_id,
        ref_implements_thm,
        ref_hash,
        ref_fuel,
        opt_implements_thm,
        opt_hash,
        opt_fuel,
    )
    .map_err(|e| format!("prove refines: {e:?}"))?;

    for entry in core.entries() {
        let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
        if bad != 0 {
            return Err(format!("forbidden axiom bits admitted: 0x{bad:x}"));
        }
    }

    Ok(TracePairAdmission {
        prelude,
        spec_const_id,
        spec_hash,
        ref_hash,
        opt_hash,
        ref_implements_thm,
        opt_implements_thm,
        ref_resource_bound_thm,
        opt_resource_bound_thm,
        refines_holb,
        ref_fuel,
        opt_fuel,
    })
}
