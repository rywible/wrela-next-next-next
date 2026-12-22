#![forbid(unsafe_code)]

use holw_sdk::core::{Core, CoreError};
use holw_sdk::hol::{HolArena, HolError, TermId};
use holw_sdk::holb::hash_thm_concl;
use holw_sdk::relation::Relationship;
use holw_sdk::sha256::Hash;
use holw_sdk::{
    checker_spec_formula, mk_and_rhs, mk_c_imp, mk_c_true, mk_imp_rhs, policy_surjective_formula,
    truth_table_spec_formula, CheckerCase, PreludeRefs, ProofBuilder, C_AND, C_IMP, C_TRUE,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreludeIds {
    pub c_true: u32,
    pub c_and: u32,
    pub c_imp: u32,
}

pub const PRELUDE_IDS: PreludeIds = PreludeIds {
    c_true: C_TRUE,
    c_and: C_AND,
    c_imp: C_IMP,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreludeHashes {
    pub refs: PreludeRefs,
    pub policy_surjective_spec: Hash,
}

pub fn build_true_def_holb() -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let true_rhs = arena.mk_true();
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(C_TRUE, 0, true_rhs);
    pb.encode_holb()
}

pub fn build_truth_holb(true_def_hash: Hash) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let bv0 = arena.mk_bvar(0, b);
    let id_b = arena.mk_abs(b, bv0);
    let c_true = mk_c_true(&mut arena);
    let mut pb = ProofBuilder::new(&mut arena);
    let td = pb.ref_thm(true_def_hash);
    let td_sym = pb.sym(td, c_true, b);
    let r_id = pb.refl(id_b);
    pb.eq_mp(td_sym, r_id);
    pb.encode_holb()
}

pub fn build_and_def_holb() -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let and_rhs = mk_and_rhs(&mut arena);
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(C_AND, 0, and_rhs);
    pb.encode_holb()
}

pub fn build_imp_def_holb() -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let imp_rhs = mk_imp_rhs(&mut arena);
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(C_IMP, 0, imp_rhs);
    pb.encode_holb()
}

pub fn build_imp_true_holb(
    truth_hash: Hash,
    and_def_hash: Hash,
    imp_def_hash: Hash,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let c_true = mk_c_true(&mut arena);
    let p = arena.mk_fvar(0, b);
    let imp_t_p = mk_c_imp(&mut arena, c_true, p);

    let mut pb = ProofBuilder::new(&mut arena);
    let th_truth = pb.ref_thm(truth_hash);
    let th_and_def = pb.ref_thm(and_def_hash);
    let th_imp_def = pb.ref_thm(imp_def_hash);

    let a_imp = pb.assume(imp_t_p);
    let dir1 = pb.mp(a_imp, th_truth, c_true, p, th_truth, th_and_def, th_imp_def);

    let a_p = pb.assume(p);
    let th_and = pb.conj(th_truth, c_true, a_p, p, th_truth, th_and_def);
    let and_eq_t = pb.deduct(th_and, th_truth);
    let unfold = pb.unfold_imp(th_imp_def, c_true, p);
    let fold = pb.sym(unfold, imp_t_p, b);
    let dir2 = pb.eq_mp(fold, and_eq_t);
    pb.deduct(dir2, dir1);

    pb.encode_holb()
}

fn build_spec_holb(
    imp_true_hash: Hash,
    build_formula: impl FnOnce(&mut HolArena) -> Result<TermId, HolError>,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let formula = build_formula(&mut arena)?;
    let mut pb = ProofBuilder::new(&mut arena);
    let base = pb.ref_thm(imp_true_hash);
    pb.inst_term(base, vec![(0, b, formula)]);
    pb.encode_holb()
}

pub fn build_policy_surjective_spec_holb(imp_true_hash: Hash) -> Result<Vec<u8>, HolError> {
    build_spec_holb(imp_true_hash, |arena| {
        let m = arena.mk_fvar(0, arena.ty_hash());
        let f = arena.mk_fvar(1, arena.ty_u64());
        let ty_b = arena.ty_bytes();
        let slots = std::array::from_fn(|op| arena.mk_fvar(10 + op as u32, ty_b));
        Ok(policy_surjective_formula(arena, m, f, &slots))
    })
}

pub fn build_truth_table_spec_holb(
    imp_true_hash: Hash,
    table: &[u32; 16],
) -> Result<Vec<u8>, HolError> {
    build_spec_holb(imp_true_hash, |arena| {
        let m = arena.mk_fvar(0, arena.ty_hash());
        let f = arena.mk_fvar(1, arena.ty_u64());
        Ok(truth_table_spec_formula(arena, m, f, table))
    })
}

pub fn build_checker_spec_holb(
    imp_true_hash: Hash,
    cases: &[CheckerCase],
    checker_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    build_spec_holb(imp_true_hash, |arena| {
        let c = arena.mk_fvar(0, arena.ty_hash());
        checker_spec_formula(arena, c, checker_fuel, cases)
    })
}

fn expected_def_const_hash(
    build_concl: impl FnOnce(&mut HolArena) -> TermId,
) -> Result<Hash, HolError> {
    let mut arena = HolArena::new();
    let concl = build_concl(&mut arena);
    hash_thm_concl(&arena, concl)
}

fn admit_or_reuse_def_const(
    core: &mut Core,
    const_id: u32,
    build_holb: impl FnOnce() -> Result<Vec<u8>, HolError>,
    build_concl: impl FnOnce(&mut HolArena) -> TermId,
) -> Result<Hash, CoreError> {
    if core.kernel().arena().has_const(const_id) {
        let expected = expected_def_const_hash(build_concl)?;
        if core.kernel().get_thm(&expected).is_some() {
            return Ok(expected);
        }
    }
    let holb = build_holb()?;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok(entry.thm_hash)
}

pub fn admit_logic_prelude(core: &mut Core) -> Result<PreludeRefs, CoreError> {
    let true_def = admit_or_reuse_def_const(
        core,
        C_TRUE,
        build_true_def_holb,
        |a| {
            let lhs = mk_c_true(a);
            let rhs = a.mk_true();
            a.mk_eq_typed(a.ty_bool(), lhs, rhs)
        },
    )?;

    let truth_holb = build_truth_holb(true_def)?;
    let truth = core.admit(&truth_holb, Relationship::Theorem)?.thm_hash;

    let and_def = admit_or_reuse_def_const(
        core,
        C_AND,
        build_and_def_holb,
        |a| {
            let b = a.ty_bool();
            let bb = a.ty_fun(b, b);
            let bbb = a.ty_fun(b, bb);
            let lhs = a.mk_const(C_AND, Vec::new());
            let rhs = mk_and_rhs(a);
            a.mk_eq_typed(bbb, lhs, rhs)
        },
    )?;

    let imp_def = admit_or_reuse_def_const(
        core,
        C_IMP,
        build_imp_def_holb,
        |a| {
            let b = a.ty_bool();
            let bb = a.ty_fun(b, b);
            let bbb = a.ty_fun(b, bb);
            let lhs = a.mk_const(C_IMP, Vec::new());
            let rhs = mk_imp_rhs(a);
            a.mk_eq_typed(bbb, lhs, rhs)
        },
    )?;

    let imp_true_holb = build_imp_true_holb(truth, and_def, imp_def)?;
    let imp_true = core.admit(&imp_true_holb, Relationship::Theorem)?.thm_hash;

    Ok(PreludeRefs { true_def, truth, and_def, imp_def, imp_true })
}

pub fn admit_prelude(core: &mut Core) -> Result<PreludeHashes, CoreError> {
    let refs = admit_logic_prelude(core)?;
    let policy_spec_holb = build_policy_surjective_spec_holb(refs.imp_true)?;
    let policy_surjective_spec = core
        .admit(&policy_spec_holb, Relationship::Theorem)?
        .thm_hash;

    Ok(PreludeHashes {
        refs,
        policy_surjective_spec,
    })
}

pub fn admit_truth_table_spec(
    core: &mut Core,
    prelude: &PreludeHashes,
    table: &[u32; 16],
) -> Result<Hash, CoreError> {
    let holb = build_truth_table_spec_holb(prelude.refs.imp_true, table)?;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok(entry.thm_hash)
}

pub fn admit_checker_spec(
    core: &mut Core,
    prelude: &PreludeHashes,
    cases: &[CheckerCase],
    checker_fuel: u64,
) -> Result<Hash, CoreError> {
    let holb = build_checker_spec_holb(prelude.refs.imp_true, cases, checker_fuel)?;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok(entry.thm_hash)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_sdk::core::Core;
    use holw_sdk::hol::AxiomSet;
    use holw_sdk::CheckerCase;

    use super::{
        admit_checker_spec, admit_prelude, admit_truth_table_spec, PreludeIds, PRELUDE_IDS,
    };

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> std::path::PathBuf {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_prelude_test_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn prelude_and_specs_admit_with_zero_axioms_and_replay_cleanly() {
        assert_eq!(
            PRELUDE_IDS,
            PreludeIds {
                c_true: 100,
                c_and: 101,
                c_imp: 102,
            }
        );

        let dir = temp_cas("replay");
        let mut core = Core::open(&dir).expect("open cas");
        let hashes = admit_prelude(&mut core).expect("admit prelude");
        let hashes2 = admit_prelude(&mut core).expect("idempotent prelude");
        assert_eq!(hashes, hashes2);

        let t1: [u32; 16] = std::array::from_fn(|x| x as u32);
        let t2: [u32; 16] = std::array::from_fn(|x| ((x as u32) + 1) & 15);
        let s1 = admit_truth_table_spec(&mut core, &hashes, &t1).expect("spec 1");
        let s2 = admit_truth_table_spec(&mut core, &hashes, &t2).expect("spec 2");
        assert_ne!(s1, s2);

        let cases = [CheckerCase {
            input_bytes: 0u32.to_le_bytes(),
            expected_return: 1,
        }];
        let chk_spec = admit_checker_spec(&mut core, &hashes, &cases, 256).expect("checker spec");
        assert_ne!(chk_spec, hashes.policy_surjective_spec);

        for entry in core.entries() {
            assert_eq!(entry.used_axioms, AxiomSet::EMPTY.0);
        }

        let replayed = Core::replay(&dir).expect("clean replay");
        assert_eq!(replayed.entries().len(), core.entries().len());
        let _ = fs::remove_dir_all(&dir);
    }
}
