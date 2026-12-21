use holw_core::hol::{HolArena, HolError, TermId, TermKind};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{Val, VmOutcome};
use holw_sdk::{mk_eval_eq_term, PreludeRefs, ProofBuilder};

use crate::{
    build_const_def_proof, expected_const_def_thm_hash, mk_app2_const, ty_module_fuel_pred,
    ConstDefProof,
};

pub const C_STORE_TRACE_SPEC: u32 = 0x2000_0020;
pub const C_UNIVERSE_TRACE_SPEC: u32 = 0x2000_0030;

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

pub fn expected_trace_spec_thm_hash(
    const_id: u32,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<Hash, HolError> {
    expected_const_def_thm_hash(const_id, ty_module_fuel_pred, |a| {
        Ok(mk_trace_spec_rhs(a, input_bytes, expected_digest))
    })
}

pub fn prove_trace_spec_def(
    const_id: u32,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<ConstDefProof, HolError> {
    build_const_def_proof(const_id, ty_module_fuel_pred, |a| {
        Ok(mk_trace_spec_rhs(a, input_bytes, expected_digest))
    })
}

pub fn prove_trace_implements(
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

pub fn prove_trace_resource_bound(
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
pub fn prove_trace_refines(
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

#[cfg(test)]
mod tests {
    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_sdk::WasmBuilder;

    use crate::{
        prove_io_table_implements, prove_io_table_resource_bound, prove_io_table_spec_def,
        prove_or_def, prove_seats_refines, prove_seats_shared_spec_def, prove_shared_seats_spec,
        prove_trace_implements, prove_trace_refines, prove_trace_resource_bound,
        prove_trace_spec_def, SeatsSpecHashes, C_SEATS_BITSET_SPEC, C_SEATS_REF_SPEC,
        C_STORE_TRACE_SPEC,
    };

    fn emit_identity_wasm() -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("run");
        wb.local_get(0);
        wb.finish_narrow_verified().expect("valid wasm")
    }

    fn emit_add_zero_wasm() -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("run");
        wb.local_get(0).i32_const(0).i32_add();
        wb.finish_narrow_verified().expect("valid wasm")
    }

    #[test]
    fn read_only_provers_emit_admissible_io_table_and_trace_proofs() {
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");

        let mod_a = core.put_wasm(&emit_identity_wasm()).expect("put a");
        let mod_b = core.put_wasm(&emit_add_zero_wasm()).expect("put b");

        // 1. Seats-style I/O table + disjunctive shared spec + refines + resource bound
        let cases = [(0u32, 0u32), (1, 1), (7, 7)];
        let or_def = prove_or_def().expect("or def");
        let or_hash = core
            .admit(&or_def.holb, Relationship::Theorem)
            .expect("admit or")
            .thm_hash;
        assert_eq!(or_hash, or_def.expected_thm_hash);

        let ref_spec = prove_io_table_spec_def(C_SEATS_REF_SPEC, &cases).expect("ref spec");
        let ref_spec_hash = core
            .admit(&ref_spec.holb, Relationship::Theorem)
            .expect("admit ref spec")
            .thm_hash;
        assert_eq!(ref_spec_hash, ref_spec.expected_thm_hash);

        let bit_spec = prove_io_table_spec_def(C_SEATS_BITSET_SPEC, &cases).expect("bit spec");
        let bit_spec_hash = core
            .admit(&bit_spec.holb, Relationship::Theorem)
            .expect("admit bit spec")
            .thm_hash;
        assert_eq!(bit_spec_hash, bit_spec.expected_thm_hash);

        let shared_spec = prove_seats_shared_spec_def().expect("shared spec");
        let shared_spec_hash = core
            .admit(&shared_spec.holb, Relationship::Theorem)
            .expect("admit shared spec")
            .thm_hash;
        assert_eq!(shared_spec_hash, shared_spec.expected_thm_hash);

        let specs = SeatsSpecHashes {
            prelude,
            or_def: or_hash,
            ref_spec: ref_spec_hash,
            bitset_spec: bit_spec_hash,
            shared_spec: shared_spec_hash,
            migrate_spec: [0; 32],
            migrate_back_spec: [0; 32],
        };

        let a_impl = prove_io_table_implements(
            &prelude.refs,
            C_SEATS_REF_SPEC,
            ref_spec_hash,
            mod_a,
            &cases,
            64,
        )
        .expect("prove a impl");
        let a_impl_thm = core
            .admit(
                &a_impl,
                Relationship::Implements {
                    spec_hash: ref_spec_hash,
                    module_hash: mod_a,
                },
            )
            .expect("admit a impl")
            .thm_hash;

        let b_impl = prove_io_table_implements(
            &prelude.refs,
            C_SEATS_BITSET_SPEC,
            bit_spec_hash,
            mod_b,
            &cases,
            64,
        )
        .expect("prove b impl");
        let b_impl_thm = core
            .admit(
                &b_impl,
                Relationship::Implements {
                    spec_hash: bit_spec_hash,
                    module_hash: mod_b,
                },
            )
            .expect("admit b impl")
            .thm_hash;

        let a_shared =
            prove_shared_seats_spec(&specs, mod_a, 64, a_impl_thm, true).expect("a shared");
        let a_shared_thm = core
            .admit(
                &a_shared,
                Relationship::Implements {
                    spec_hash: shared_spec_hash,
                    module_hash: mod_a,
                },
            )
            .expect("admit a shared")
            .thm_hash;

        let b_shared =
            prove_shared_seats_spec(&specs, mod_b, 64, b_impl_thm, false).expect("b shared");
        let b_shared_thm = core
            .admit(
                &b_shared,
                Relationship::Implements {
                    spec_hash: shared_spec_hash,
                    module_hash: mod_b,
                },
            )
            .expect("admit b shared")
            .thm_hash;

        let refines = prove_seats_refines(
            &prelude.refs,
            a_shared_thm,
            mod_a,
            64,
            b_shared_thm,
            mod_b,
            64,
        )
        .expect("prove refines");
        let _ = core
            .admit(
                &refines,
                Relationship::Refines {
                    old_module_hash: mod_a,
                    new_module_hash: mod_b,
                    spec_hash: shared_spec_hash,
                },
            )
            .expect("admit refines");

        let rb = prove_io_table_resource_bound(&prelude.refs, mod_a, &cases, 64).expect("rb");
        let _ = core
            .admit(
                &rb,
                Relationship::ResourceBound {
                    module_hash: mod_a,
                    max_fuel: 64,
                },
            )
            .expect("admit rb");

        // 2. Trace spec + implements + resource bound + refines
        let trace_input = 42u32.to_le_bytes();
        let trace_spec =
            prove_trace_spec_def(C_STORE_TRACE_SPEC, &trace_input, 42).expect("trace spec");
        let trace_spec_hash = core
            .admit(&trace_spec.holb, Relationship::Theorem)
            .expect("admit trace spec")
            .thm_hash;
        assert_eq!(trace_spec_hash, trace_spec.expected_thm_hash);

        let ta =
            prove_trace_implements(C_STORE_TRACE_SPEC, trace_spec_hash, mod_a, &trace_input, 42, 64)
                .expect("ta");
        let ta_thm = core
            .admit(
                &ta,
                Relationship::Implements {
                    spec_hash: trace_spec_hash,
                    module_hash: mod_a,
                },
            )
            .expect("admit ta")
            .thm_hash;

        let tb =
            prove_trace_implements(C_STORE_TRACE_SPEC, trace_spec_hash, mod_b, &trace_input, 42, 64)
                .expect("tb");
        let tb_thm = core
            .admit(
                &tb,
                Relationship::Implements {
                    spec_hash: trace_spec_hash,
                    module_hash: mod_b,
                },
            )
            .expect("admit tb")
            .thm_hash;

        let trb = prove_trace_resource_bound(mod_a, &trace_input, 64).expect("trb");
        let _ = core
            .admit(
                &trb,
                Relationship::ResourceBound {
                    module_hash: mod_a,
                    max_fuel: 64,
                },
            )
            .expect("admit trb");

        let tref = prove_trace_refines(
            &prelude.refs,
            C_STORE_TRACE_SPEC,
            ta_thm,
            mod_a,
            64,
            tb_thm,
            mod_b,
            64,
        )
        .expect("tref");
        let _ = core
            .admit(
                &tref,
                Relationship::Refines {
                    old_module_hash: mod_a,
                    new_module_hash: mod_b,
                    spec_hash: trace_spec_hash,
                },
            )
            .expect("admit tref");

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }
    }
}
