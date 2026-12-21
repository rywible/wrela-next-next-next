#[allow(dead_code)]
#[path = "../../checkers/probabilistic_checkers.rs"]
mod pr35_checkers;

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::time::Instant;

use archive_policy::{
    derive_freivalds_challenges_from_digest, derive_sz_challenges_from_digest,
    expected_continuation_utility_dominates_u64, expected_switch_utility_dominates,
    proof_scope_satisfies_minimum, reconstruct_risk_ledger_summary,
    tag_probabilistic_theorem_in_core, verify_activation_audit_log,
    verify_deductive_thm_isolation, verify_holb_deductive_isolation,
    verify_probabilistic_checker_binding, verify_probabilistic_claim_binding, ActivationError,
    ActivationMode, ActivationPatch,
    ActivationSnapshot, Activator, CalibratedErrorBand, CandidateCommitment, ChallengeReceipt,
    ContinuationRollout, CoreAdmitObligation, CostInterval, DyadicRisk, EscalationJobStatus,
    EscalationTrigger, MigrationProofStatus, Obligation, ObligationError, ObligationScope,
    OsHostEntropy, PatchKind, PinnedUtilityAnchor, ProbabilisticCheckerKind,
    ProbabilisticPromotionEvidence, ProofScope, RiskLedgerError, RiskPolicySpec, RolloutDeployment,
    ScriptedHostEntropy, SwitchCertificate, UtilityInterval, WasmAbi,
};
use archive_prelude::admit_prelude;
use archive_theories::godel_switch::{
    admit_switch_gate_base, mk_list_len, mk_nat_le, mk_nat_lt, mk_nat_mul, C_LIST_LEN, C_NAT_LE,
    C_NAT_LT, C_NAT_MUL,
};
use archive_theories::logic::{mk_app2, mk_c_forall, mk_c_not, mk_lam, mk_lam_many};
use archive_theories::nat_list::{admit_nat_list, mk_nat_suc, mk_nat_zero, ty_list, ty_nat};
use archive_theories::probability::{
    admit_probability_theories, admit_thm_prob, mk_count, mk_equiv_mpoly, mk_fin_range,
    mk_is_mat_mod, mk_is_mpoly_deg_le, mk_is_prime, mk_mat_mul_mod, mk_mat_vec_mod, mk_mk_mat,
    mk_mpoly_add, mk_mpoly_const, mk_mpoly_mul, mk_mpoly_sub, mk_mpoly_var, mk_nat_pow, mk_pr_le,
    mk_trial_space, prove_bignat_add, prove_bignat_lt, prove_bignat_suc,
    prove_freivalds_pow2_error_bound, prove_sz_pow2_error_bound, BigNat, ProbabilityTheoryHashes,
    C_ALL_PASS, C_COUNT, C_EQUIV_MPOLY, C_FIN_RANGE, C_IS_MPOLY_DEG_LE, C_IS_PRIME, C_MPOLY_CONST,
    C_NAT_POW, C_PR_LE, C_TRIAL_SPACE,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermKind};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, Hash};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::{
    mk_c_and, mk_c_imp, mk_c_true, mk_conj_list, mk_eval_eq_term, mk_le32_input, ProofBuilder,
    WasmBuilder,
};

const TEST_SPEC_CONST_ID: u32 = 0x2000_9936;
static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let n = TEMP_COUNTER.fetch_add(1, AtomicOrdering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("wrela_pr36_{tag}_{pid}_{n}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp cas dir");
    dir
}

/// Narrow DetWasm worker returning `x + 1` via a slightly slower or faster sequence.
fn emit_inc_worker_wasm(pad_nops: usize) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.local_get(0);
    for _ in 0..pad_nops {
        wb.i32_const(0).i32_add();
    }
    wb.i32_const(1).i32_add();
    wb.finish_narrow_verified().expect("valid narrow wasm")
}

/// Narrow DetWasm constant module returning `val`.
fn dummy_wasm(val: i32) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.i32_const(val);
    wb.finish_narrow_verified().expect("valid narrow wasm")
}

fn admit_candidate_module_binding(
    core: &mut Core,
    cand_hash: Hash,
    fuel: u64,
    target_bound_thm_hash: Hash,
) -> Hash {
    let prelude = admit_prelude(core).expect("admit prelude");
    let wasm = core.get_wasm(&cand_hash).expect("get cand wasm");
    let parsed = parse_det_wasm(&wasm).expect("parse cand wasm");
    let outcome = eval_module_bytes(&parsed, &[0u8; 4], fuel).outcome;
    let bind_holb = {
        let mut arena = HolArena::new();
        let ty_h = arena.ty_hash();
        let m_lit = arena.intern_term(TermKind::HashLit(cand_hash));
        let inp = arena.intern_bytes(&[0u8; 4]);
        let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
        let ev_tm = mk_eval_eq_term(&mut arena, m_lit, inp, f_lit, outcome);
        let tgt_lit = arena.intern_term(TermKind::HashLit(target_bound_thm_hash));
        let tag_tm = arena.mk_eq_typed(ty_h, tgt_lit, tgt_lit);
        let mut pb = ProofBuilder::new(&mut arena);
        let truth_step = pb.ref_thm(prelude.refs.truth);
        let and_def_step = pb.ref_thm(prelude.refs.and_def);
        let ev_step = pb.wasm_eval(cand_hash, vec![0u8; 4], fuel);
        let tag_step = pb.refl(tgt_lit);
        let _ = pb.conj(ev_step, ev_tm, tag_step, tag_tm, truth_step, and_def_step);
        pb.encode_holb().expect("encode candidate binding holb")
    };
    match core.admit(&bind_holb, Relationship::Theorem) {
        Ok(e) => e.thm_hash,
        Err(holw_core::core::CoreError::DuplicateEntry(h)) => h,
        Err(e) => panic!("admit candidate binding theorem: {e}"),
    }
}

/// Minimal DetWasm custom checker that always returns `1` for any input (used ONLY for
/// testing non-PR-35 risk-ledger unit negative controls where the PR-35 prover is mocked).
fn emit_custom_challenge_checker_wasm() -> Vec<u8> {
    let mut wasm = b"\0asm\x01\0\0\0".to_vec();
    // Type: (i32) -> i32
    wasm.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
    // Func: 1 func of type 0
    wasm.extend_from_slice(&[3, 2, 1, 0]);
    // Memory: 1 page min/max
    wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
    // Export: "check" func 0
    wasm.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
    // Code: i32.const 1; end
    wasm.extend_from_slice(&[10, 6, 1, 4, 0, 0x41, 1, 0x0b]);
    parse_det_wasm(&wasm).expect("valid custom checker wasm");
    wasm
}

fn admit_io_table_spec(core: &mut Core, spec_const_id: u32, cases: &[(u32, u32)]) -> Hash {
    let _ = admit_prelude(core).expect("admit prelude");
    let holb = {
        let mut arena = HolArena::new();
        let ty_h = arena.ty_hash();
        let ty_u64 = arena.ty_u64();
        let m = arena.mk_bvar(1, ty_h);
        let f = arena.mk_bvar(0, ty_u64);
        let mut eqs = Vec::with_capacity(cases.len());
        for &(inp_w, out_w) in cases {
            let inp = mk_le32_input(&mut arena, inp_w);
            eqs.push(mk_eval_eq_term(
                &mut arena,
                m,
                inp,
                f,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            ));
        }
        let body = mk_conj_list(&mut arena, &eqs).expect("conj");
        let abs_f = arena.mk_abs(ty_u64, body);
        let rhs = arena.mk_abs(ty_h, abs_f);
        let mut pb = ProofBuilder::new(&mut arena);
        pb.def_const(spec_const_id, 0, rhs);
        pb.encode_holb().expect("encode io spec")
    };
    core.admit(&holb, Relationship::Theorem)
        .expect("admit io spec")
        .thm_hash
}

fn admit_io_table_implements(
    core: &mut Core,
    spec_const_id: u32,
    spec_hash: Hash,
    wasm: &[u8],
    cases: &[(u32, u32)],
    fuel: u64,
) -> (Hash, Hash) {
    let prelude = admit_prelude(core).expect("admit prelude");
    let mod_hash = core.put_wasm(wasm).expect("put wasm");
    let parsed = parse_det_wasm(wasm).expect("parse wasm");
    for &(inp_w, out_w) in cases {
        let run = eval_module_bytes(&parsed, &inp_w.to_le_bytes(), fuel);
        assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(out_w))));
    }

    let impl_holb = {
        let mut arena = HolArena::new();
        let ty_b = arena.ty_bool();
        let ty_h = arena.ty_hash();
        let ty_u64 = arena.ty_u64();
        let m_lit = arena.intern_term(TermKind::HashLit(mod_hash));
        let f_lit = arena.intern_term(TermKind::U64Lit(fuel));

        let m_bv = arena.mk_bvar(1, ty_h);
        let f_bv = arena.mk_bvar(0, ty_u64);
        let mut spec_eqs = Vec::with_capacity(cases.len());
        let mut body_m_eqs = Vec::with_capacity(cases.len());
        for &(inp_w, out_w) in cases {
            let inp = mk_le32_input(&mut arena, inp_w);
            spec_eqs.push(mk_eval_eq_term(
                &mut arena,
                m_bv,
                inp,
                f_bv,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            ));
            body_m_eqs.push(mk_eval_eq_term(
                &mut arena,
                m_lit,
                inp,
                f_bv,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            ));
        }
        let spec_body = mk_conj_list(&mut arena, &spec_eqs).expect("conj");
        let spec_abs_f = arena.mk_abs(ty_u64, spec_body);
        let spec_rhs = arena.mk_abs(ty_h, spec_abs_f);

        let body_m = mk_conj_list(&mut arena, &body_m_eqs).expect("conj");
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

        let truth_step = pb.ref_thm(prelude.refs.truth);
        let and_def_step = pb.ref_thm(prelude.refs.and_def);
        let mut eval_steps = Vec::with_capacity(cases.len());
        for &(inp_w, out_w) in cases {
            let ev = pb.wasm_eval(mod_hash, inp_w.to_le_bytes().to_vec(), fuel);
            let inp = mk_le32_input(pb.arena_mut(), inp_w);
            let term = mk_eval_eq_term(
                pb.arena_mut(),
                m_lit,
                inp,
                f_lit,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            );
            eval_steps.push((ev, term));
        }
        let conj_step = {
            let mut iter = eval_steps.into_iter().rev();
            let (mut acc_step, mut acc_tm) = iter.next().expect("non-empty cases");
            for (lhs_step, lhs_tm) in iter {
                acc_step = pb.conj(lhs_step, lhs_tm, acc_step, acc_tm, truth_step, and_def_step);
                acc_tm = mk_c_and(pb.arena_mut(), lhs_tm, acc_tm);
            }
            acc_step
        };
        let fold = pb.sym(unfold, spec_app, ty_b);
        let _ = pb.eq_mp(fold, conj_step);
        pb.encode_holb().expect("encode impl holb")
    };
    let impl_thm = core
        .admit(
            &impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: mod_hash,
            },
        )
        .expect("admit implements")
        .thm_hash;
    (mod_hash, impl_thm)
}

#[allow(clippy::too_many_arguments)]
fn build_io_table_refines_holb(
    core: &mut Core,
    spec_const_id: u32,
    old_mod: Hash,
    old_fuel: u64,
    old_impl_thm: Hash,
    new_mod: Hash,
    new_fuel: u64,
    new_impl_thm: Hash,
    extra_ref_thm: Option<Hash>,
) -> Vec<u8> {
    let prelude = admit_prelude(core).expect("admit prelude");
    let mut arena = HolArena::new();
    let om = arena.intern_term(TermKind::HashLit(old_mod));
    let of = arena.intern_term(TermKind::U64Lit(old_fuel));
    let nm = arena.intern_term(TermKind::HashLit(new_mod));
    let nf = arena.intern_term(TermKind::U64Lit(new_fuel));
    let c = arena.mk_const(spec_const_id, Vec::new());
    let p_old = {
        let a = arena.mk_app(c, om);
        arena.mk_app(a, of)
    };
    let p_new = {
        let a = arena.mk_app(c, nm);
        arena.mk_app(a, nf)
    };
    let mut pb = ProofBuilder::new(&mut arena);
    let truth_step = pb.ref_thm(prelude.refs.truth);
    let and_def_step = pb.ref_thm(prelude.refs.and_def);
    let s_old = pb.ref_thm(old_impl_thm);
    let s_new = pb.ref_thm(new_impl_thm);
    let conj_step = pb.conj(s_old, p_old, s_new, p_new, truth_step, and_def_step);
    if let Some(tainted) = extra_ref_thm {
        // Deliberately weave `tainted` into the HOL derivation tree so both `.holb`
        // bytecode and admitted `used_thms` genuinely depend on `tainted`!
        let t_step = pb.ref_thm(tainted);
        let eq_step = pb.deduct(t_step, conj_step);
        let _ = pb.eq_mp(eq_step, t_step);
    }
    pb.encode_holb().expect("encode refines holb")
}

fn admit_real_pr35_sz_wasm_eval(
    core: &mut Core,
    challenge_digest: &Hash,
    prime: u64,
    trials: u64,
) -> (Hash, Hash) {
    let num_vars: usize = 2;
    let sz_wasm = pr35_checkers::emit_schwartz_zippel_checker_wasm().expect("emit sz checker");
    let p_ops = [
        pr35_checkers::RpnOp::Var(0),
        pr35_checkers::RpnOp::Var(1),
        pr35_checkers::RpnOp::Add,
        pr35_checkers::RpnOp::Var(0),
        pr35_checkers::RpnOp::Var(1),
        pr35_checkers::RpnOp::Sub,
        pr35_checkers::RpnOp::Mul,
    ];
    let q_ops = [
        pr35_checkers::RpnOp::Var(0),
        pr35_checkers::RpnOp::Var(0),
        pr35_checkers::RpnOp::Mul,
        pr35_checkers::RpnOp::Var(1),
        pr35_checkers::RpnOp::Var(1),
        pr35_checkers::RpnOp::Mul,
        pr35_checkers::RpnOp::Sub,
    ];
    let challenges =
        derive_sz_challenges_from_digest(challenge_digest, prime as u32, num_vars, trials as usize);
    let input =
        pr35_checkers::encode_sz_input(prime as u32, num_vars as u32, &p_ops, &q_ops, &challenges);
    let (verdict, fuel_used) =
        pr35_checkers::run_probabilistic_checker_wasm(&sz_wasm, &input, 500_000)
            .expect("run sz checker");
    assert_eq!(verdict, 1);

    let checker_wasm_hash = core.put_wasm(&sz_wasm).expect("put sz checker");
    let eval_holb = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(checker_wasm_hash, input, fuel_used);
        pb.encode_holb().expect("encode sz wasm_eval")
    };
    let wasm_eval_thm_hash = core
        .admit(&eval_holb, Relationship::Theorem)
        .expect("admit sz wasm_eval")
        .thm_hash;
    (wasm_eval_thm_hash, checker_wasm_hash)
}

/// Real PR-35 Schwartz-Zippel prover bound to a post-commit PR-36 `challenge_digest`
/// for explicit `(prime, trials, target_neg_log2)`:
/// proves `(x0 + x1) * (x0 - x1) == x0*x0 - x1*x1` over `F_prime` with `trials` rounds,
/// admitting both `target_bound_thm_hash` (via `schwartz_zippel_amplified_sound`) and
/// `wasm_eval_thm_hash` evaluated on `derive_sz_challenges_from_digest`.
fn prove_real_pr35_sz_with_params(
    core: &mut Core,
    th: &ProbabilityTheoryHashes,
    challenge_digest: &Hash,
    prime: u64,
    trials: u64,
    target_neg_log2: u16,
) -> (Hash, Hash, Hash, Hash) {
    let num_vars: usize = 2;
    let max_deg: u64 = 2;
    let prime_thm_hash = match prime {
        251 => th.pf.is_prime_251,
        65_521 => th.pf.is_prime_65521,
        other => panic!("unsupported test prime {other}"),
    };

    // 1. Admit target-specific HOL-W soundness theorem via `schwartz_zippel_amplified_sound`!
    let target_bound_thm_hash = admit_thm_prob(core, |tp| {
        let l = &th.fp.na.nl.logic;
        let na = &th.fp.na;
        let nat = ty_nat(tp.arena_mut());
        let lnat = ty_list(tp.arena_mut(), nat);
        let fty = tp.arena_mut().ty_fun(lnat, nat);
        let nz = mk_nat_zero(tp.arena_mut());
        let one_s = mk_nat_suc(tp.arena_mut(), nz);

        let q_tm = BigNat::from_u128(u128::from(prime)).to_nat_term(tp.arena_mut());
        let m_tm = BigNat::from_u128(num_vars as u128).to_nat_term(tp.arena_mut());
        let d_tm = BigNat::from_u128(u128::from(max_deg)).to_nat_term(tp.arena_mut());
        let k_tm = BigNat::from_u128(u128::from(trials)).to_nat_term(tp.arena_mut());
        let en_tm = BigNat::one().to_nat_term(tp.arena_mut());
        let two_tm = BigNat::from_u128(2).to_nat_term(tp.arena_mut());
        let t_tm = BigNat::from_u128(u128::from(target_neg_log2)).to_nat_term(tp.arena_mut());
        let ed_tm = mk_nat_pow(tp.arena_mut(), two_tm, t_tm);

        let pr_s = mk_is_prime(tp.arena_mut(), q_tm);
        let pr_step = tp.ref_thm_concl(prime_thm_hash, pr_s);
        let q_pos = prove_bignat_lt(tp, na, &BigNat::zero(), &BigNat::from_u128(u128::from(prime)));

        // Prove `IS_MPOLY_DEG_LE q 2 1 (MPOLY_VAR q idx)` for idx=0,1
        let prove_var = |tp: &mut archive_theories::logic::TheoryProof<'_>, idx: u128| {
            let i_bn = BigNat::from_u128(idx);
            let i_tm = i_bn.to_nat_term(tp.arena_mut());
            let f_tm = mk_mpoly_var(tp.arena_mut(), q_tm, i_tm);
            let i_lt_m = prove_bignat_lt(tp, na, &i_bn, &BigNat::from_u128(2));
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
            let hlt = mk_nat_lt(tp.arena_mut(), v2, v1);
            let mv = mk_mpoly_var(tp.arena_mut(), v0, v2);
            let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, one_s, mv);
            let i2 = mk_c_imp(tp.arena_mut(), hlt, g);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(th.sz.mpoly_var, s);
            let inst = tp.inst_term(r, vec![(0, nat, q_tm), (1, nat, m_tm), (2, nat, i_tm)]);
            let st_suc = tp.mp_many(l, inst, &[q_pos, i_lt_m]);
            let suc_eq = prove_bignat_suc(tp, na, &BigNat::zero());
            let im_c = tp.arena_mut().mk_const0(C_IS_MPOLY_DEG_LE);
            let rq = tp.refl(q_tm);
            let rm = tp.refl(m_tm);
            let rf = tp.refl(f_tm);
            let eq_g = tp.app_many_eq(im_c, &[rq, rm, suc_eq, rf]);
            let st = tp.eq_mp(eq_g, st_suc);
            (f_tm, st)
        };
        let (x0, sx0) = prove_var(tp, 0);
        let (x1, sx1) = prove_var(tp, 1);

        let one_bn = BigNat::one();
        let one_tm = one_bn.to_nat_term(tp.arena_mut());
        let prove_bin = |tp: &mut archive_theories::logic::TheoryProof<'_>,
                         is_add: bool,
                         fa: holw_core::hol::TermId,
                         fb: holw_core::hol::TermId,
                         d_bin: holw_core::hol::TermId,
                         sa: archive_theories::logic::Step,
                         sb: archive_theories::logic::Step| {
            let comb_c = if is_add {
                mk_mpoly_add(tp.arena_mut(), q_tm, fa, fb)
            } else {
                mk_mpoly_sub(tp.arena_mut(), q_tm, fa, fb)
            };
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let v3 = tp.arena_mut().mk_fvar(3, fty);
            let v4 = tp.arena_mut().mk_fvar(4, fty);
            let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
            let h1 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v3);
            let h2 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
            let comb = if is_add {
                mk_mpoly_add(tp.arena_mut(), v0, v3, v4)
            } else {
                mk_mpoly_sub(tp.arena_mut(), v0, v3, v4)
            };
            let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, comb);
            let i3 = mk_c_imp(tp.arena_mut(), h2, g);
            let i2 = mk_c_imp(tp.arena_mut(), h1, i3);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let thm_h = if is_add { th.sz.mpoly_add } else { th.sz.mpoly_sub };
            let r = tp.ref_thm_concl(thm_h, s);
            let inst = tp.inst_term(
                r,
                vec![
                    (0, nat, q_tm),
                    (1, nat, m_tm),
                    (2, nat, d_bin),
                    (3, fty, fa),
                    (4, fty, fb),
                ],
            );
            (comb_c, tp.mp_many(l, inst, &[q_pos, sa, sb]))
        };
        let prove_mul_1_1 = |tp: &mut archive_theories::logic::TheoryProof<'_>,
                             fa: holw_core::hol::TermId,
                             fb: holw_core::hol::TermId,
                             sa: archive_theories::logic::Step,
                             sb: archive_theories::logic::Step| {
            let f_tm = mk_mpoly_mul(tp.arena_mut(), q_tm, fa, fb);
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let v3 = tp.arena_mut().mk_fvar(3, nat);
            let v4 = tp.arena_mut().mk_fvar(4, fty);
            let v5 = tp.arena_mut().mk_fvar(5, fty);
            let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
            let h1 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
            let h2 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v3, v5);
            let d12 = archive_theories::godel_switch::mk_nat_add(tp.arena_mut(), v2, v3);
            let mfg = mk_mpoly_mul(tp.arena_mut(), v0, v4, v5);
            let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, d12, mfg);
            let i3 = mk_c_imp(tp.arena_mut(), h2, g);
            let i2 = mk_c_imp(tp.arena_mut(), h1, i3);
            let s = mk_c_imp(tp.arena_mut(), hp, i2);
            let r = tp.ref_thm_concl(th.sz.mpoly_mul, s);
            let inst = tp.inst_term(
                r,
                vec![
                    (0, nat, q_tm),
                    (1, nat, m_tm),
                    (2, nat, one_tm),
                    (3, nat, one_tm),
                    (4, fty, fa),
                    (5, fty, fb),
                ],
            );
            let st_add = tp.mp_many(l, inst, &[q_pos, sa, sb]);
            let add_eq = prove_bignat_add(tp, na, &one_bn, &one_bn);
            let im_c = tp.arena_mut().mk_const0(C_IS_MPOLY_DEG_LE);
            let rq = tp.refl(q_tm);
            let rm = tp.refl(m_tm);
            let rf = tp.refl(f_tm);
            let eq_g = tp.app_many_eq(im_c, &[rq, rm, add_eq, rf]);
            (f_tm, tp.eq_mp(eq_g, st_add))
        };

        // P = (x0 + x1) * (x0 - x1)
        let (x0_p_x1, s_add) = prove_bin(tp, true, x0, x1, one_tm, sx0, sx1);
        let (x0_m_x1, s_sub) = prove_bin(tp, false, x0, x1, one_tm, sx0, sx1);
        let (p_tm, sp) = prove_mul_1_1(tp, x0_p_x1, x0_m_x1, s_add, s_sub);
        // Q = x0 * x0 - x1 * x1
        let (x0_sq, s_x0sq) = prove_mul_1_1(tp, x0, x0, sx0, sx0);
        let (x1_sq, s_x1sq) = prove_mul_1_1(tp, x1, x1, sx1, sx1);
        let (qf_tm, sq) = prove_bin(tp, false, x0_sq, x1_sq, d_tm, s_x0sq, s_x1sq);

        let rat_step =
            prove_sz_pow2_error_bound(tp, &th.fp, max_deg, prime, trials, u32::from(target_neg_log2))
                .expect("exact BigNat error bound");

        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let v2 = tp.arena_mut().mk_fvar(2, nat);
        let v3 = tp.arena_mut().mk_fvar(3, fty);
        let v4 = tp.arena_mut().mk_fvar(4, fty);
        let v5 = tp.arena_mut().mk_fvar(5, nat);
        let v6 = tp.arena_mut().mk_fvar(6, nat);
        let v7 = tp.arena_mut().mk_fvar(7, nat);
        let h_pr = mk_is_prime(tp.arena_mut(), v0);
        let h_p = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v3);
        let h_q = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
        let eqv = mk_equiv_mpoly(tp.arena_mut(), v0, v1, v3, v4);
        let h_neq = mk_c_not(tp.arena_mut(), eqv);
        let dk = mk_nat_pow(tp.arena_mut(), v2, v5);
        let qk = mk_nat_pow(tp.arena_mut(), v0, v5);
        let lmul = mk_nat_mul(tp.arena_mut(), dk, v7);
        let rmul = mk_nat_mul(tp.arena_mut(), v6, qk);
        let h_rat = mk_nat_le(tp.arena_mut(), lmul, rmul);

        let wv = tp.arena_mut().mk_fvar(13, lnat);
        let pv = tp.arena_mut().mk_app(v3, wv);
        let qv = tp.arena_mut().mk_app(v4, wv);
        let pq_eq = tp.arena_mut().mk_eq_typed(nat, pv, qv);
        let ev_eq = mk_lam(tp.arena_mut(), 13, lnat, pq_eq);
        let fr = mk_fin_range(tp.arena_mut(), v0);
        let ts = mk_trial_space(tp.arena_mut(), nat, fr, v1);
        let tsk = mk_trial_space(tp.arena_mut(), lnat, ts, v5);
        let ap_c = tp.arena_mut().mk_const(C_ALL_PASS, vec![lnat]);
        let ap_f = tp.arena_mut().mk_app(ap_c, ev_eq);
        let l_ln = ty_list(tp.arena_mut(), lnat);
        let goal = mk_pr_le(tp.arena_mut(), l_ln, ap_f, tsk, v6, v7);

        let i5 = mk_c_imp(tp.arena_mut(), h_rat, goal);
        let i4 = mk_c_imp(tp.arena_mut(), h_neq, i5);
        let i3 = mk_c_imp(tp.arena_mut(), h_q, i4);
        let i2 = mk_c_imp(tp.arena_mut(), h_p, i3);
        let s = mk_c_imp(tp.arena_mut(), h_pr, i2);
        let r = tp.ref_thm_concl(th.sz.schwartz_zippel_amplified_sound, s);
        let inst = tp.inst_term(
            r,
            vec![
                (0, nat, q_tm),
                (1, nat, m_tm),
                (2, nat, d_tm),
                (3, fty, p_tm),
                (4, fty, qf_tm),
                (5, nat, k_tm),
                (6, nat, en_tm),
                (7, nat, ed_tm),
            ],
        );
        let step_imp = tp.mp_many(l, inst, &[pr_step, sp, sq]);
        let eqv_c = mk_equiv_mpoly(tp.arena_mut(), q_tm, m_tm, p_tm, qf_tm);
        let neq_c = mk_c_not(tp.arena_mut(), eqv_c);
        let a_neq = tp.assume(neq_c);
        let step_pr = tp.mp_many(l, step_imp, &[a_neq, rat_step]);
        tp.disch(l, neq_c, step_pr)
    })
    .expect("admit PR-35 SZ target bound theorem");

    // 2. Execute PR-35 Schwartz-Zippel DetWasm checker on exact post-commit challenges!
    let (wasm_eval_thm_hash, checker_wasm_hash) =
        admit_real_pr35_sz_wasm_eval(core, challenge_digest, prime, trials);

    (
        th.sz.schwartz_zippel_amplified_sound,
        target_bound_thm_hash,
        wasm_eval_thm_hash,
        checker_wasm_hash,
    )
}

/// Real PR-35 Schwartz-Zippel prover bound to a post-commit PR-36 `challenge_digest`:
/// proves `(x0 + x1) * (x0 - x1) == x0*x0 - x1*x1` over `F_65521` with `trials = 9`
/// (`(2 / 65521)^9 < 2^-135 <= 2^-target_neg_log2`).
fn prove_real_pr35_sz_bound_to_challenge(
    core: &mut Core,
    th: &ProbabilityTheoryHashes,
    challenge_digest: &Hash,
    target_neg_log2: u16,
) -> (Hash, Hash, Hash, Hash) {
    assert!(target_neg_log2 <= 135);
    prove_real_pr35_sz_with_params(core, th, challenge_digest, 65_521, 9, target_neg_log2)
}

/// Real PR-35 Freivalds prover bound to a post-commit PR-36 `challenge_digest`:
/// proves `0 * 0 == 0` for `n x n` zero matrices over `F_prime` with `trials` rounds
/// via `freivalds_amplified_sound` + `prove_freivalds_pow2_error_bound`, and executes
/// `emit_freivalds_u16_checker_wasm()` on `derive_freivalds_challenges_from_digest`.
fn prove_real_pr35_freivalds_with_params(
    core: &mut Core,
    th: &ProbabilityTheoryHashes,
    challenge_digest: &Hash,
    prime: u64,
    n: usize,
    trials: u64,
    target_neg_log2: u16,
) -> (Hash, Hash, Hash, Hash) {
    let prime_thm_hash = match prime {
        251 => th.pf.is_prime_251,
        65_521 => th.pf.is_prime_65521,
        other => panic!("unsupported test prime {other}"),
    };

    let target_bound_thm_hash = admit_thm_prob(core, |tp| {
        let l = &th.fp.na.nl.logic;
        let na = &th.fp.na;
        let nat = ty_nat(tp.arena_mut());
        let lnat = ty_list(tp.arena_mut(), nat);
        let mat_ty = ty_list(tp.arena_mut(), lnat);
        let n_n = tp.arena_mut().ty_fun(nat, nat);
        let fty = tp.arena_mut().ty_fun(nat, n_n);
        let nz = mk_nat_zero(tp.arena_mut());

        let q_tm = BigNat::from_u128(u128::from(prime)).to_nat_term(tp.arena_mut());
        let n_tm = BigNat::from_u128(n as u128).to_nat_term(tp.arena_mut());
        let k_tm = BigNat::from_u128(u128::from(trials)).to_nat_term(tp.arena_mut());
        let en_tm = BigNat::one().to_nat_term(tp.arena_mut());
        let two_tm = BigNat::from_u128(2).to_nat_term(tp.arena_mut());
        let t_tm = BigNat::from_u128(u128::from(target_neg_log2)).to_nat_term(tp.arena_mut());
        let ed_tm = mk_nat_pow(tp.arena_mut(), two_tm, t_tm);

        let pr_s = mk_is_prime(tp.arena_mut(), q_tm);
        let pr_step = tp.ref_thm_concl(prime_thm_hash, pr_s);
        let q_pos = prove_bignat_lt(tp, na, &BigNat::zero(), &BigNat::from_u128(u128::from(prime)));

        // Zero matrix `M = MK_MAT n (\i j. 0)` with `IS_MAT_MOD q n M`
        let vi = tp.arena_mut().mk_fvar(20, nat);
        let vj = tp.arena_mut().mk_fvar(21, nat);
        let f_inner = mk_lam(tp.arena_mut(), 21, nat, nz);
        let f_tm = mk_lam_many(tp.arena_mut(), &[(20, nat), (21, nat)], nz);
        let mat_tm = mk_mk_mat(tp.arena_mut(), n_tm, f_tm);

        let bnd_all = {
            let b1 = tp.beta(f_tm, vi);
            let r_vj = tp.refl(vj);
            let c1 = tp.mk_comb(b1, r_vj);
            let b2 = tp.beta(f_inner, vj);
            let app_eq = tp.trans(c1, b2);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let r_q = tp.refl(q_tm);
            let lt_eq = tp.app2_eq(lt_c, app_eq, r_q);
            let fij_lt = tp.eq_mp_rev(lt_eq, q_pos);
            let hi = mk_nat_lt(tp.arena_mut(), vi, n_tm);
            let hj = mk_nat_lt(tp.arena_mut(), vj, n_tm);
            let imp1 = tp.disch(l, hj, fij_lt);
            let imp2 = tp.disch(l, hi, imp1);
            let all_j = tp.forall_intro(l, 21, nat, imp2);
            tp.forall_intro(l, 20, nat, all_j)
        };
        let is_mat = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, fty);
            let v3 = tp.arena_mut().mk_fvar(3, nat);
            let v4 = tp.arena_mut().mk_fvar(4, nat);
            let app_f = mk_app2(tp.arena_mut(), v2, v3, v4);
            let hj_s = mk_nat_lt(tp.arena_mut(), v4, v1);
            let hlt_s = mk_nat_lt(tp.arena_mut(), app_f, v0);
            let hi_s = mk_nat_lt(tp.arena_mut(), v3, v1);
            let i2 = mk_c_imp(tp.arena_mut(), hj_s, hlt_s);
            let i1 = mk_c_imp(tp.arena_mut(), hi_s, i2);
            let a4 = mk_c_forall(tp.arena_mut(), 4, nat, i1);
            let h_bnd = mk_c_forall(tp.arena_mut(), 3, nat, a4);
            let mk_s = mk_mk_mat(tp.arena_mut(), v1, v2);
            let g = mk_is_mat_mod(tp.arena_mut(), v0, v1, mk_s);
            let s = mk_c_imp(tp.arena_mut(), h_bnd, g);
            let r = tp.ref_thm_concl(th.fv.is_mat_mod_mk_mat, s);
            let inst = tp.inst_term(r, vec![(0, nat, q_tm), (1, nat, n_tm), (2, fty, f_tm)]);
            tp.mp(l, inst, bnd_all)
        };

        let rat_step =
            prove_freivalds_pow2_error_bound(tp, &th.fp, prime, trials, u32::from(target_neg_log2))
                .expect("exact BigNat Freivalds error bound");

        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        let v2 = tp.arena_mut().mk_fvar(2, mat_ty);
        let v3 = tp.arena_mut().mk_fvar(3, mat_ty);
        let v4 = tp.arena_mut().mk_fvar(4, mat_ty);
        let v5 = tp.arena_mut().mk_fvar(5, nat);
        let v6 = tp.arena_mut().mk_fvar(6, nat);
        let v7 = tp.arena_mut().mk_fvar(7, nat);
        let h_pr = mk_is_prime(tp.arena_mut(), v0);
        let h_ma = mk_is_mat_mod(tp.arena_mut(), v0, v1, v2);
        let h_mb = mk_is_mat_mod(tp.arena_mut(), v0, v1, v3);
        let h_mc = mk_is_mat_mod(tp.arena_mut(), v0, v1, v4);
        let ab = mk_mat_mul_mod(tp.arena_mut(), v0, v1, v2, v3);
        let eq_ab = tp.arena_mut().mk_eq_typed(mat_ty, ab, v4);
        let h_neq = mk_c_not(tp.arena_mut(), eq_ab);
        let qk = mk_nat_pow(tp.arena_mut(), v0, v5);
        let rmul = mk_nat_mul(tp.arena_mut(), v6, qk);
        let h_rat = mk_nat_le(tp.arena_mut(), v7, rmul);

        let wr = tp.arena_mut().mk_fvar(12, lnat);
        let br = mk_mat_vec_mod(tp.arena_mut(), v0, v3, wr);
        let abr = mk_mat_vec_mod(tp.arena_mut(), v0, v2, br);
        let cr = mk_mat_vec_mod(tp.arena_mut(), v0, v4, wr);
        let ev_eq = tp.arena_mut().mk_eq_typed(lnat, abr, cr);
        let ev_fv = mk_lam(tp.arena_mut(), 12, lnat, ev_eq);
        let ap_c = tp.arena_mut().mk_const(C_ALL_PASS, vec![lnat]);
        let ap_f = tp.arena_mut().mk_app(ap_c, ev_fv);
        let fr = mk_fin_range(tp.arena_mut(), v0);
        let tsn = mk_trial_space(tp.arena_mut(), nat, fr, v1);
        let tsk = mk_trial_space(tp.arena_mut(), lnat, tsn, v5);
        let goal = mk_pr_le(tp.arena_mut(), mat_ty, ap_f, tsk, v6, v7);

        let i6 = mk_c_imp(tp.arena_mut(), h_rat, goal);
        let i5 = mk_c_imp(tp.arena_mut(), h_neq, i6);
        let i4 = mk_c_imp(tp.arena_mut(), h_mc, i5);
        let i3 = mk_c_imp(tp.arena_mut(), h_mb, i4);
        let i2 = mk_c_imp(tp.arena_mut(), h_ma, i3);
        let s = mk_c_imp(tp.arena_mut(), h_pr, i2);
        let r = tp.ref_thm_concl(th.fv.freivalds_amplified_sound, s);
        let inst = tp.inst_term(
            r,
            vec![
                (0, nat, q_tm),
                (1, nat, n_tm),
                (2, mat_ty, mat_tm),
                (3, mat_ty, mat_tm),
                (4, mat_ty, mat_tm),
                (5, nat, k_tm),
                (6, nat, en_tm),
                (7, nat, ed_tm),
            ],
        );
        let step_imp = tp.mp_many(l, inst, &[pr_step, is_mat, is_mat, is_mat]);
        let ab_c = mk_mat_mul_mod(tp.arena_mut(), q_tm, n_tm, mat_tm, mat_tm);
        let eq_c = tp.arena_mut().mk_eq_typed(mat_ty, ab_c, mat_tm);
        let neq_c = mk_c_not(tp.arena_mut(), eq_c);
        let a_neq = tp.assume(neq_c);
        let step_pr = tp.mp_many(l, step_imp, &[a_neq, rat_step]);
        tp.disch(l, neq_c, step_pr)
    })
    .expect("admit PR-35 Freivalds target bound theorem");

    let fv_wasm = pr35_checkers::emit_freivalds_u16_checker_wasm().expect("emit fv checker");
    let zero_mat = vec![0u16; n * n];
    let chals =
        derive_freivalds_challenges_from_digest(challenge_digest, prime as u32, n, trials as usize);
    let input = pr35_checkers::encode_freivalds_input(
        prime as u32,
        n as u32,
        &zero_mat,
        &zero_mat,
        &zero_mat,
        &chals,
    );
    let (verdict, fuel_used) =
        pr35_checkers::run_probabilistic_checker_wasm(&fv_wasm, &input, 500_000)
            .expect("run fv checker");
    assert_eq!(verdict, 1);

    let checker_wasm_hash = core.put_wasm(&fv_wasm).expect("put fv checker");
    let eval_holb = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(checker_wasm_hash, input, fuel_used);
        pb.encode_holb().expect("encode fv wasm_eval")
    };
    let wasm_eval_thm_hash = core
        .admit(&eval_holb, Relationship::Theorem)
        .expect("admit fv wasm_eval")
        .thm_hash;

    (
        th.fv.freivalds_amplified_sound,
        target_bound_thm_hash,
        wasm_eval_thm_hash,
        checker_wasm_hash,
    )
}

/// Helper that builds an uncertified always-accepting checker + two HashLit reflexivities,
/// used strictly by NC6 to verify production rejects this legacy backdoor.
fn admit_forged_hash_refl_bundle(
    core: &mut Core,
    challenge_digest: &Hash,
) -> (Hash, Hash, Hash, Hash) {
    let _ = admit_prelude(core).expect("admit prelude");
    let checker_wasm = emit_custom_challenge_checker_wasm();
    let checker_wasm_hash = core.put_wasm(&checker_wasm).expect("put forged checker");
    let mut input = b"pr36_challenge:".to_vec();
    input.extend_from_slice(challenge_digest);
    let parsed = parse_det_wasm(&checker_wasm).expect("parse forged checker");
    let run = eval_module_bytes(&parsed, &input, 50_000);
    assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(1))));
    let eval_holb = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(checker_wasm_hash, input, run.fuel_used);
        pb.encode_holb().expect("encode forged eval")
    };
    let wasm_eval_thm_hash = core
        .admit(&eval_holb, Relationship::Theorem)
        .expect("admit forged eval")
        .thm_hash;
    let snd_holb = {
        let mut arena = HolArena::new();
        let h_tm = arena.intern_term(TermKind::HashLit(sha256(b"pr36_forged_soundness")));
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.refl(h_tm);
        pb.encode_holb().expect("encode forged snd")
    };
    let snd_thm = core
        .admit(&snd_holb, Relationship::Theorem)
        .expect("admit forged snd")
        .thm_hash;
    let bnd_holb = {
        let mut arena = HolArena::new();
        let h_tm = arena.intern_term(TermKind::HashLit(*challenge_digest));
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.refl(h_tm);
        pb.encode_holb().expect("encode forged bnd")
    };
    let bnd_thm = core
        .admit(&bnd_holb, Relationship::Theorem)
        .expect("admit forged bnd")
        .thm_hash;
    (snd_thm, bnd_thm, wasm_eval_thm_hash, checker_wasm_hash)
}

fn default_deploy() -> RolloutDeployment {
    RolloutDeployment {
        check_overhead_fuel: 16,
        search_step_fuel: 100,
        cert_check_fuel: 100,
        migration_fuel: 50,
        install_fuel: 100,
        workload_cost_per_job: 1_000,
        job_reward: 1,
    }
}

// ============================================================================
// Unit Tests: Exact Dyadic Arithmetic, Scope Isolation, & Pinned Risk Policy
// ============================================================================

#[test]
fn pr36_exact_dyadic_risk_and_expected_utility_arithmetic() {
    // 1. Exact dyadic union-bound arithmetic at 2^-128, 2^-129, 2^-256 (zero float loss!)
    let eps128 = DyadicRisk::from_neg_log2(128);
    let eps129 = DyadicRisk::from_neg_log2(129);
    let eps256 = DyadicRisk::from_neg_log2(256);

    let sum_129_129 = eps129.checked_add(&eps129).expect("add 2^-129 + 2^-129");
    assert_eq!(sum_129_129, eps128);
    assert!(sum_129_129 <= eps128);

    let sum_three_129 = sum_129_129.checked_add(&eps129).expect("add 3*2^-129");
    assert!(sum_three_129 > eps128);
    assert_eq!(sum_three_129.to_string(), "3*2^-129");

    let sum_128_128 = eps128.checked_add(&eps128).expect("add 2^-128 + 2^-128");
    assert_eq!(sum_128_128, DyadicRisk::from_neg_log2(127));
    assert!(sum_128_128 > eps128);

    // Exact roundtrip at 2^-256
    let sum_256 = eps256.checked_add(&eps256).expect("add 2^-256 + 2^-256");
    assert_eq!(sum_256, DyadicRisk::from_neg_log2(255));
    assert_eq!(
        DyadicRisk::parse_canonical(&sum_three_129.encode_canonical()).unwrap(),
        sum_three_129
    );
    assert_eq!(
        sum_129_129.checked_sub(&eps129).expect("sub"),
        eps129
    );
    assert!(eps129.checked_sub(&eps128).is_none());

    // 2. Exact expected continuation utility: `(1 - eps) * V_fast - eps * L_bug > V_continue`
    let eps10 = DyadicRisk::from_neg_log2(10); // 1/1024
    // V_fast=200, V_continue=100, L_bug=1_000_000 -> (1-1/1024)*200 - 1_000_000/1024 < 100 -> false!
    assert!(!expected_continuation_utility_dominates_u64(200, 100, 1_000_000, &eps10).unwrap());
    // Same values at eps=2^-128 -> true!
    assert!(expected_switch_utility_dominates(200, 100, 1_000_000, &eps128).unwrap());
    // Boundary at eps = 2^-64 with L_bug = u64::MAX:
    // V_fast=101, V_continue=100 -> 2^64 * 1 vs (2^64 - 1 + 101) -> FALSE!
    let eps64 = DyadicRisk::from_neg_log2(64);
    assert!(!expected_continuation_utility_dominates_u64(101, 100, u64::MAX, &eps64).unwrap());
    // V_fast=102, V_continue=100 -> 2^64 * 2 > (2^64 - 1 + 102) -> TRUE!
    assert!(expected_continuation_utility_dominates_u64(102, 100, u64::MAX, &eps64).unwrap());

    // 3. Integration with PR-32 UtilityInterval (`V_D_lower(installNow)` vs `V_D_upper(continue)`):
    let zero_ci = CostInterval {
        point: 100,
        lower: 80,
        upper: 120,
        alpha_bps: 2_500,
        snapshot_hash: [0u8; 32],
    };
    let fast_iv = UtilityInterval {
        point: 2_000,
        lower: 1_500,
        upper: 2_500,
        cost_interval: zero_ci,
        peak_interval: zero_ci,
    };
    let inc_iv = UtilityInterval {
        point: 1_000,
        lower: 800,
        upper: 1_200,
        cost_interval: zero_ci,
        peak_interval: zero_ci,
    };
    assert!(!fast_iv
        .expected_utility_strictly_dominates(&inc_iv, 1_000_000, &eps10)
        .unwrap());
    assert!(fast_iv
        .expected_utility_strictly_dominates(&inc_iv, 1_000_000, &eps128)
        .unwrap());

    // 4. Strict ObligationScope / ProofScope isolation:
    let pb128 = ObligationScope::ProbabilisticBound {
        max_eps_neg_log2: 128,
    };
    let pb130 = ObligationScope::ProbabilisticBound {
        max_eps_neg_log2: 130,
    };
    let pb64 = ObligationScope::ProbabilisticBound {
        max_eps_neg_log2: 64,
    };
    assert!(pb128.is_probabilistic());
    assert!(!pb128.is_deductive());
    assert!(pb130.satisfies(pb128));
    assert!(pb128.satisfies(pb128));
    assert!(!pb64.satisfies(pb128));
    assert_eq!(
        ProofScope::parse(&pb128.to_string()).expect("parse ProbabilisticBound(128)"),
        pb128
    );
    assert!(ProofScope::parse("ProbabilisticBound(0)").is_err());
    for &ded in &ProofScope::ALL {
        assert!(ded.is_deductive());
        assert!(!ded.is_probabilistic());
        assert!(!pb128.satisfies(ded), "ProbabilisticBound must NEVER satisfy {ded}");
        assert!(!ded.satisfies(pb128));
        assert!(
            !proof_scope_satisfies_minimum(pb128, ded),
            "proof_scope_satisfies_minimum must reject ProbabilisticBound for deductive {ded}"
        );
    }

    // 5. Pinned RiskPolicySpec & PinnedUtilityAnchor tamper rejection:
    let mut policy = RiskPolicySpec::new(1_000_000, eps128.clone(), 10_000, 128).unwrap();
    let base_rules = sha256(b"base_rules");
    let util_dig = sha256(b"util_spec");
    let anchor =
        PinnedUtilityAnchor::with_risk_policy("seats", pb128, util_dig, base_rules, &policy)
            .unwrap();
    anchor.verify_risk_policy_binding(&base_rules, &policy).unwrap();
    // Tampering L_bug weakens policy -> rejected!
    policy.l_bug = 1;
    assert!(matches!(
        policy.verify_invariants(),
        Err(RiskLedgerError::RiskPolicyTampered { .. })
    ));
    let weakened = RiskPolicySpec::new(1, eps128, 10_000, 128).unwrap();
    assert!(anchor
        .verify_risk_policy_binding(&base_rules, &weakened)
        .is_err());
}

// ============================================================================
// Negative Control 1: Pre-Committed, Zero, Constant, Replayed, & Predictable Seeds
// ============================================================================

#[test]
fn pr36_negative_control_1_rejects_precommitted_predictable_and_replayed_challenge_seeds() {
    let mut core = Core::in_memory();
    let _ = admit_switch_gate_base(&mut core).expect("switch gate base");
    let th = admit_probability_theories(&mut core).expect("admit probability theories");
    let cases = [(0u32, 1u32), (1u32, 2u32), (7u32, 8u32)];
    let spec_hash = admit_io_table_spec(&mut core, TEST_SPEC_CONST_ID, &cases);
    let inc_wasm = emit_inc_worker_wasm(4);
    let cand_wasm = emit_inc_worker_wasm(0);
    let (inc_hash, _inc_impl) =
        admit_io_table_implements(&mut core, TEST_SPEC_CONST_ID, spec_hash, &inc_wasm, &cases, 64);
    let cand_hash = core.put_wasm(&cand_wasm).expect("put cand");
    let pol_hash = core.put_wasm(&dummy_wasm(99)).expect("put policy");

    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 10_000_000);
    let policy =
        RiskPolicySpec::new(1_000_000, DyadicRisk::from_neg_log2(128), 10_000, 128).unwrap();
    let mut act = Activator::new(snap0, vec![1])
        .with_risk_policy(policy)
        .unwrap();

    // Cold-install deductive incumbent first.
    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        64,
        64,
    )
    .unwrap();
    let cold_rec = act
        .cold_install(
            &mut core,
            "cold_inc".to_owned(),
            inc_hash,
            MigrationProofStatus::NotRequired,
            &cold_ob,
        )
        .expect("cold install");
    let prev_tip = cold_rec.record_hash().unwrap();

    // 1a. Reject drawing challenge without a prior commitment in Activator!
    let forged_uncommitted = CandidateCommitment::new(cand_hash, 1, prev_tip);
    let mut good_ent = ScriptedHostEntropy::from_host_salt(b"fresh_host_salt_a", 4);
    assert!(matches!(
        act.draw_host_challenge(&forged_uncommitted, &mut good_ent),
        Err(ActivationError::RiskLedger(
            RiskLedgerError::MissingPreCommitment(_)
        ))
    ));

    // Commit candidate legitimately (Step A).
    let commitment = act.commit_candidate(&core, cand_hash).expect("commit cand");

    // 1b. Reject zero, constant-byte, candidate-hash, sha256(candidate), commitment-digest,
    //     and prev_audit_hash predictable entropy sources!
    let bad_entropies: Vec<(&str, [u8; 32])> = vec![
        ("all_zeros", [0u8; 32]),
        ("all_constant_0xaa", [0xaa; 32]),
        ("equals_candidate_hash", cand_hash),
        ("sha256_candidate_hash", sha256(&cand_hash)),
        ("equals_commitment_digest", commitment.commitment_digest),
        ("sha256_commitment_digest", sha256(&commitment.commitment_digest)),
        ("equals_prev_audit_hash", prev_tip),
        ("sha256_prev_audit_hash", sha256(&prev_tip)),
    ];
    for (name, bad) in bad_entropies {
        let mut src = ScriptedHostEntropy::new(vec![bad]);
        let err = act.draw_host_challenge(&commitment, &mut src).unwrap_err();
        assert!(
            matches!(
                err,
                ActivationError::RiskLedger(RiskLedgerError::PredictableOrReplayedEntropy(_))
            ),
            "expected PredictableOrReplayedEntropy for {name}, got {err:?}"
        );
    }

    // 1c. Reject challenge_seq <= committed_at_seq (timestamp/sequence predating commitment)!
    let bad_seq_receipt = ChallengeReceipt {
        commitment: commitment.clone(),
        challenge_seq: commitment.committed_at_seq,
        raw_host_entropy: sha256(b"independent_entropy_1"),
        challenge_digest: ChallengeReceipt::compute_challenge_digest(
            &commitment.commitment_digest,
            &cand_hash,
            &sha256(b"independent_entropy_1"),
            &prev_tip,
        ),
    };
    assert!(matches!(
        bad_seq_receipt.verify(&BTreeSet::new()),
        Err(RiskLedgerError::InvalidChallengeOrder { .. })
    ));

    // 1d. Draw valid post-commit challenge, but attempt to pass a WasmEval proof evaluated
    //     on a DIFFERENT / pre-committed challenge digest -> MUST reject with zero mutation!
    let receipt = act
        .draw_host_challenge(&commitment, &mut good_ent)
        .expect("draw valid challenge");
    let wrong_challenge = sha256(b"precommitted_attacker_challenge");
    let (snd, bnd, wrong_eval, chk_wasm) =
        prove_real_pr35_sz_bound_to_challenge(&mut core, &th, &wrong_challenge, 128);
    let wrong_ev = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 128,
        blast_radius: 100,
        soundness_thm_hash: snd,
        target_bound_thm_hash: bnd,
        wasm_eval_thm_hash: wrong_eval,
        checker_wasm_hash: chk_wasm,
        challenge_receipt: receipt.clone(),
    };
    let wrong_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        snd,
        bnd,
        wrong_eval,
        chk_wasm,
        receipt.challenge_digest,
        "wrong_challenge_test".to_owned(),
    )
    .unwrap();
    act.sync_observation(&core, 0, 10_000_000);
    let snap = act.snapshot().clone();
    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    let patch = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "wrong_chal".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let out = rollout.evaluate(&deploy, &snap);
    let cert = SwitchCertificate::issue_with_obligation(&snap, &patch, &out, &wrong_ob).unwrap();
    let scores_before = core.scores().unwrap().len();
    let err = act
        .activate_probabilistic(
            &mut core, &deploy, &rollout, &patch, &cert, &wrong_ob, &wrong_ev, None, None,
        )
        .unwrap_err();
    assert!(matches!(
        err,
        ActivationError::RiskLedger(RiskLedgerError::ChallengeBindingMismatch(_))
    ));
    assert_eq!(core.scores().unwrap().len(), scores_before);

    // 1e. Succeed with the genuine challenge-bound proof, then reject REPLAYING the same
    //     32-byte host entropy nonce on a second candidate!
    let (snd2, bnd2, good_eval, chk_wasm2) =
        prove_real_pr35_sz_bound_to_challenge(&mut core, &th, &receipt.challenge_digest, 129);
    admit_candidate_module_binding(&mut core, cand_hash, 64, bnd2);
    let good_ev = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 129,
        blast_radius: 100,
        soundness_thm_hash: snd2,
        target_bound_thm_hash: bnd2,
        wasm_eval_thm_hash: good_eval,
        checker_wasm_hash: chk_wasm2,
        challenge_receipt: receipt.clone(),
    };
    let good_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        129,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        snd2,
        bnd2,
        good_eval,
        chk_wasm2,
        receipt.challenge_digest,
        "good_chal".to_owned(),
    )
    .unwrap();
    act.sync_observation(&core, 0, 10_000_000);
    let snap2 = act.snapshot().clone();
    let patch2 = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "good_chal_promote".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let out2 = rollout.evaluate(&deploy, &snap2);
    let cert2 = SwitchCertificate::issue_with_obligation(&snap2, &patch2, &out2, &good_ob).unwrap();
    act.activate_probabilistic(
        &mut core, &deploy, &rollout, &patch2, &cert2, &good_ob, &good_ev, None, None,
    )
    .expect("valid post-commit promotion succeeds");

    // Replay the exact same raw_host_entropy nonce on a new candidate -> REJECTED!
    let cand2_hash = core.put_wasm(&emit_inc_worker_wasm(1)).unwrap();
    let commit2 = act.commit_candidate(&core, cand2_hash).unwrap();
    let mut replay_src = ScriptedHostEntropy::new(vec![receipt.raw_host_entropy]);
    let replay_err = act.draw_host_challenge(&commit2, &mut replay_src).unwrap_err();
    assert!(matches!(
        replay_err,
        ActivationError::RiskLedger(RiskLedgerError::PredictableOrReplayedEntropy(_))
    ));
}

// ============================================================================
// Negative Control 2: Exact Cumulative Union Bound (`sum eps_i <= eps_budget`)
// ============================================================================

#[test]
fn pr36_negative_control_2_enforces_exact_union_bound_with_zero_mutation_on_overflow() {
    let mut core = Core::in_memory();
    let _ = admit_switch_gate_base(&mut core).expect("switch gate base");
    let th = admit_probability_theories(&mut core).expect("admit probability theories");
    let cases = [(0u32, 1u32), (2u32, 3u32)];
    let spec_hash = admit_io_table_spec(&mut core, TEST_SPEC_CONST_ID, &cases);
    let (inc_hash, _) = admit_io_table_implements(
        &mut core,
        TEST_SPEC_CONST_ID,
        spec_hash,
        &emit_inc_worker_wasm(38),
        &cases,
        128,
    );
    let c1_hash = core.put_wasm(&emit_inc_worker_wasm(14)).unwrap();
    let c2_hash = core.put_wasm(&emit_inc_worker_wasm(4)).unwrap();
    let c3_hash = core.put_wasm(&emit_inc_worker_wasm(0)).unwrap();
    let pol_hash = core.put_wasm(&dummy_wasm(77)).unwrap();

    // Pin exact budget = 2^-128!
    let budget = DyadicRisk::from_neg_log2(128);
    let policy = RiskPolicySpec::new(1_000_000, budget.clone(), 10_000, 128).unwrap();
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 20_000_000);
    let mut act = Activator::new(snap0, vec![1])
        .with_risk_policy(policy)
        .unwrap();

    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        128,
        128,
    )
    .unwrap();
    act.cold_install(
        &mut core,
        "cold_inc".to_owned(),
        inc_hash,
        MigrationProofStatus::NotRequired,
        &cold_ob,
    )
    .expect("cold install");

    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 500, 64, 100, 50, 100);
    let mut entropy = ScriptedHostEntropy::from_host_salt(b"union_bound_salt", 8);

    let mut try_promote = |core: &mut Core,
                           act: &mut Activator,
                           cand: Hash,
                           neg_log2: u16,
                           label: &str|
     -> Result<(), ActivationError> {
        let commit = act.commit_candidate(core, cand)?;
        let receipt = act.draw_host_challenge(&commit, &mut entropy)?;
        let (snd, bnd, eval, chk_wasm) =
            prove_real_pr35_sz_bound_to_challenge(core, &th, &receipt.challenge_digest, neg_log2);
        admit_candidate_module_binding(core, cand, 128, bnd);
        let ev = ProbabilisticPromotionEvidence {
            checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
            max_eps_neg_log2: neg_log2,
            blast_radius: 100,
            soundness_thm_hash: snd,
            target_bound_thm_hash: bnd,
            wasm_eval_thm_hash: eval,
            checker_wasm_hash: chk_wasm,
            challenge_receipt: receipt.clone(),
        };
        let ob = Obligation::for_probabilistic_bound(
            "inc_worker".to_owned(),
            neg_log2,
            WasmAbi::Narrow,
            cand,
            128,
            128,
            snd,
            bnd,
            eval,
            chk_wasm,
            receipt.challenge_digest,
            label.to_owned(),
        )
        .unwrap();
        act.sync_observation(core, 0, act.snapshot().remaining_horizon);
        let snap = act.snapshot().clone();
        let patch = ActivationPatch {
            candidate_module_hash: cand,
            label: label.to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out = rollout.evaluate(&deploy, &snap);
        let cert = SwitchCertificate::issue_with_obligation(&snap, &patch, &out, &ob).unwrap();
        act.activate_probabilistic(core, &deploy, &rollout, &patch, &cert, &ob, &ev, None, None)
            .map(|_| ())
    };

    // Promotion 1: eps = 2^-129 -> succeeds (cum = 2^-129 <= 2^-128)
    try_promote(&mut core, &mut act, c1_hash, 129, "prob_c1_2m129").expect("c1 passes");
    assert_eq!(
        act.risk_ledger().unwrap().cumulative_risk,
        DyadicRisk::from_neg_log2(129)
    );

    // Promotion 2: eps = 2^-129 -> succeeds (2^-129 + 2^-129 == 2^-128 <= 2^-128!)
    try_promote(&mut core, &mut act, c2_hash, 129, "prob_c2_2m129").expect("c2 passes");
    assert_eq!(act.risk_ledger().unwrap().cumulative_risk, budget);
    assert_eq!(
        act.risk_ledger().unwrap().remaining_budget(),
        DyadicRisk::zero()
    );

    // Promotion 3: adding another 2^-129 -> 3*2^-129 > 2^-128 -> REJECTED with ZERO audit mutation!
    let scores_before = core.scores().unwrap().len();
    let active_before = act.active_module_hash();
    let history_before = act.history().len();
    let err = try_promote(&mut core, &mut act, c3_hash, 129, "prob_c3_overflow").unwrap_err();
    assert!(matches!(
        err,
        ActivationError::RiskLedger(RiskLedgerError::RiskBudgetExceeded { .. })
    ));
    assert_eq!(core.scores().unwrap().len(), scores_before);
    assert_eq!(act.active_module_hash(), active_before);
    assert_eq!(act.history().len(), history_before);

    // Also verify `2^-128 + 2^-128 = 2^-127 > 2^-128` fails cleanly with ZERO audit mutation!
    let err_128 = try_promote(&mut core, &mut act, c3_hash, 128, "prob_c3_128_overflow").unwrap_err();
    assert!(matches!(
        err_128,
        ActivationError::RiskLedger(RiskLedgerError::RiskBudgetExceeded { .. })
    ));
    assert_eq!(core.scores().unwrap().len(), scores_before);
    assert_eq!(act.active_module_hash(), active_before);
    assert_eq!(act.history().len(), history_before);

    // Audit log replays cleanly with exact cumulative risk = 2^-128!
    let summary = reconstruct_risk_ledger_summary(&core).expect("verify replay");
    assert_eq!(summary.cumulative_risk_used, budget);
    assert_eq!(summary.remaining_risk_budget, Some(DyadicRisk::zero()));
    assert!(summary.risk_budget_ok);
}

// ============================================================================
// Negative Control 3: Deductive `RefThm` Chain Isolation (Direct + Transitive!)
// ============================================================================

#[test]
fn pr36_negative_control_3_rejects_direct_and_transitive_probabilistic_ref_thm_citations() {
    let mut core = Core::in_memory();
    let _ = admit_switch_gate_base(&mut core).expect("switch gate base");
    let _ = admit_prelude(&mut core).expect("admit prelude");
    let cases = [(0u32, 1u32), (3u32, 4u32)];
    let spec_hash = admit_io_table_spec(&mut core, TEST_SPEC_CONST_ID, &cases);
    let (inc_hash, inc_impl) = admit_io_table_implements(
        &mut core,
        TEST_SPEC_CONST_ID,
        spec_hash,
        &emit_inc_worker_wasm(3),
        &cases,
        64,
    );
    let (cand_hash, cand_impl) = admit_io_table_implements(
        &mut core,
        TEST_SPEC_CONST_ID,
        spec_hash,
        &emit_inc_worker_wasm(0),
        &cases,
        64,
    );
    let pol_hash = core.put_wasm(&dummy_wasm(55)).unwrap();

    // Admit a ProbabilisticBound theorem (e.g. a checker WasmEval) and tag it under ProbabilisticBound(128).
    let th = admit_probability_theories(&mut core).expect("admit probability theories");
    let chal = sha256(b"prob_isolation_chal");
    let (_, _, prob_thm, _) = prove_real_pr35_sz_bound_to_challenge(&mut core, &th, &chal, 128);
    tag_probabilistic_theorem_in_core(&mut core, prob_thm, 128, "sz_prob_thm")
        .expect("tag prob thm");

    let mut prob_set = BTreeSet::new();
    prob_set.insert(prob_thm);

    // 3a. Direct RefThm citation of `prob_thm` inside a deductive Refines `.holb` proof!
    let direct_holb = build_io_table_refines_holb(
        &mut core,
        TEST_SPEC_CONST_ID,
        inc_hash,
        64,
        inc_impl,
        cand_hash,
        64,
        cand_impl,
        Some(prob_thm),
    );
    assert!(
        matches!(
            verify_holb_deductive_isolation(&core, &direct_holb, &prob_set),
            Err(RiskLedgerError::DeductiveContamination {
                probabilistic_thm,
                ..
            }) if probabilistic_thm == prob_thm
        ),
        "direct .holb RefThm(prob_thm) must be rejected before Core::admit"
    );

    // 3b. Transitive 2-hop citation (`prob_thm` -> `helper_thm` -> `deductive_refines_holb`)!
    let helper_holb = {
        let mut arena = HolArena::new();
        let h_tm = arena.intern_term(TermKind::HashLit(sha256(b"pr36_tainted_helper")));
        let mut pb = ProofBuilder::new(&mut arena);
        let t_step = pb.ref_thm(prob_thm);
        let r_step = pb.refl(h_tm);
        let eq_step = pb.deduct(t_step, r_step);
        let _ = pb.eq_mp(eq_step, t_step);
        pb.encode_holb().expect("encode helper")
    };
    let helper_entry = core
        .admit(&helper_holb, Relationship::Theorem)
        .expect("admit intermediate helper");
    assert!(
        helper_entry.used_thms.contains(&prob_thm),
        "helper theorem must genuinely depend on prob_thm in Core"
    );
    let helper_thm = helper_entry.thm_hash;
    let transitive_holb = build_io_table_refines_holb(
        &mut core,
        TEST_SPEC_CONST_ID,
        inc_hash,
        64,
        inc_impl,
        cand_hash,
        64,
        cand_impl,
        Some(helper_thm),
    );
    assert!(
        matches!(
            verify_holb_deductive_isolation(&core, &transitive_holb, &prob_set),
            Err(RiskLedgerError::DeductiveContamination {
                probabilistic_thm,
                ..
            }) if probabilistic_thm == prob_thm
        ),
        "transitive .holb RefThm(helper -> prob_thm) must be rejected before Core::admit"
    );

    // 3c. Enforce inside Activator::activate: reject transitive contaminated `.holb` with ZERO Core mutation!
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 10_000_000);
    let mut act = Activator::new(snap0, vec![1]);
    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        64,
        64,
    )
    .unwrap();
    act.cold_install(
        &mut core,
        "cold_inc".to_owned(),
        inc_hash,
        MigrationProofStatus::NotRequired,
        &cold_ob,
    )
    .expect("cold install");

    let upgrade_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        Some(inc_hash),
        Some(64),
        cand_hash,
        64,
        64,
    )
    .unwrap();
    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    let snap1 = act.snapshot().clone();
    let patch = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "tainted_deductive_upgrade".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let out = rollout.evaluate(&deploy, &snap1);
    let cert = SwitchCertificate::issue_with_obligation(&snap1, &patch, &out, &upgrade_ob).unwrap();
    let entries_before = core.entries().len();
    let err = act
        .activate_with_obligation(
            &mut core,
            &deploy,
            &rollout,
            &patch,
            &cert,
            Some(CoreAdmitObligation {
                holb: &transitive_holb,
                relationship: upgrade_ob.expected_relationship(),
            }),
            &upgrade_ob,
        )
        .unwrap_err();
    assert!(matches!(
        err,
        ActivationError::RiskLedger(RiskLedgerError::DeductiveContamination {
            probabilistic_thm,
            ..
        }) if probabilistic_thm == prob_thm
    ));
    assert_eq!(core.entries().len(), entries_before);

    // 3d. Even if someone manually admitted the transitive theorem into Core directly,
    //     `Obligation::verify` and `verify_deductive_thm_isolation` STILL reject it!
    let tainted_entry = core
        .admit(&transitive_holb, upgrade_ob.expected_relationship())
        .expect("raw core admit");
    assert!(matches!(
        verify_deductive_thm_isolation(&core, tainted_entry.thm_hash, &prob_set),
        Err(RiskLedgerError::DeductiveContamination {
            probabilistic_thm,
            ..
        }) if probabilistic_thm == prob_thm
    ));
    assert!(matches!(
        upgrade_ob.verify(&core),
        Err(ObligationError::ProbabilisticContamination {
            probabilistic_thm,
            ..
        }) if probabilistic_thm == prob_thm
    ));
}

// ============================================================================
// Negative Control 4: Expected-Utility Rejection + Automatic Fallback & Escalation
// ============================================================================

#[test]
fn pr36_negative_control_4_expected_utility_rejection_and_automatic_fallback_escalation() {
    let mut core = Core::in_memory();
    let _ = admit_switch_gate_base(&mut core).expect("switch gate base");
    let th = admit_probability_theories(&mut core).expect("admit probability theories");
    let cases = [(0u32, 1u32), (5u32, 6u32)];
    let spec_hash = admit_io_table_spec(&mut core, TEST_SPEC_CONST_ID, &cases);
    let (inc_hash, _) = admit_io_table_implements(
        &mut core,
        TEST_SPEC_CONST_ID,
        spec_hash,
        &emit_inc_worker_wasm(4),
        &cases,
        64,
    );
    let cand_hash = core.put_wasm(&emit_inc_worker_wasm(0)).unwrap();
    let pol_hash = core.put_wasm(&dummy_wasm(33)).unwrap();

    // 4a. High catastrophic loss L_bug with weak eps=2^-10 rejects a faster candidate!
    let high_loss_policy = RiskPolicySpec::new(
        10_000_000_000, // L_bug = 10^10
        DyadicRisk::from_neg_log2(8),
        5_000,
        10,
    )
    .unwrap();
    let band = CalibratedErrorBand::pinned_synthetic("throughput_x86", 1_000);
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 10_000_000);
    let mut act = Activator::new(snap0, vec![1])
        .with_calibrated_band(band.clone())
        .with_risk_policy(high_loss_policy)
        .unwrap();

    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        64,
        64,
    )
    .unwrap();
    act.cold_install(
        &mut core,
        "cold_inc".to_owned(),
        inc_hash,
        MigrationProofStatus::NotRequired,
        &cold_ob,
    )
    .expect("cold install");

    let mut entropy = ScriptedHostEntropy::from_host_salt(b"nc4_salt", 6);
    let commit = act.commit_candidate(&core, cand_hash).unwrap();
    let receipt = act.draw_host_challenge(&commit, &mut entropy).unwrap();
    let (snd, bnd, eval, chk_wasm) =
        prove_real_pr35_sz_bound_to_challenge(&mut core, &th, &receipt.challenge_digest, 128);
    admit_candidate_module_binding(&mut core, cand_hash, 64, bnd);

    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    let ob_weak = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        10,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        snd,
        bnd,
        eval,
        chk_wasm,
        receipt.challenge_digest,
        "weak_eps10".to_owned(),
    )
    .unwrap();
    let ev_weak = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 10,
        blast_radius: 1_000,
        soundness_thm_hash: snd,
        target_bound_thm_hash: bnd,
        wasm_eval_thm_hash: eval,
        checker_wasm_hash: chk_wasm,
        challenge_receipt: receipt.clone(),
    };
    act.sync_observation(&core, 0, 10_000_000);
    let snap = act.snapshot().clone();
    let patch_weak = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "weak_eps_rejected".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let iv = rollout.evaluate_with_band(&deploy, &snap, &band);
    assert!(
        iv.interval_strictly_dominates(),
        "candidate beats incumbent on raw speed, so only eps * L_bug should block it"
    );
    let cert_weak =
        SwitchCertificate::issue_with_band_and_obligation(&snap, &patch_weak, &iv, &ob_weak)
            .unwrap();
    let err = act
        .activate_probabilistic(
            &mut core,
            &deploy,
            &rollout,
            &patch_weak,
            &cert_weak,
            &ob_weak,
            &ev_weak,
            None,
            None,
        )
        .unwrap_err();
    assert!(matches!(
        err,
        ActivationError::RiskLedger(RiskLedgerError::ExpectedUtilityNotBetter { .. })
    ));
    assert_eq!(act.active_module_hash(), inc_hash);

    // 4b. With tight eps=2^-128, expected utility dominates and promotion succeeds!
    let ob_tight = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        snd,
        bnd,
        eval,
        chk_wasm,
        receipt.challenge_digest,
        "tight_eps128".to_owned(),
    )
    .unwrap();
    let ev_tight = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 128,
        blast_radius: 1_000,
        soundness_thm_hash: snd,
        target_bound_thm_hash: bnd,
        wasm_eval_thm_hash: eval,
        checker_wasm_hash: chk_wasm,
        challenge_receipt: receipt,
    };
    let patch_tight = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "tight_eps128_ok".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert_tight =
        SwitchCertificate::issue_with_band_and_obligation(&snap, &patch_tight, &iv, &ob_tight)
            .unwrap();
    act.activate_probabilistic(
        &mut core,
        &deploy,
        &rollout,
        &patch_tight,
        &cert_tight,
        &ob_tight,
        &ev_tight,
        None,
        None,
    )
    .expect("tight eps=2^-128 succeeds");
    assert_eq!(act.active_module_hash(), cand_hash);

    // 4c. Blast-radius telemetry trips ceiling (6_000 > max_blast_radius=5_000) ->
    //     automatic audited fallback to eps=0 incumbent + queued ProofEscalationJob!
    let (fb_rec, job) = act
        .enforce_risk_ceiling_or_fallback(
            &mut core,
            "blast_radius_fallback".to_owned(),
            None,
            Some(6_000),
            ProofScope::FiniteDomain,
        )
        .expect("fallback call succeeds")
        .expect("blast radius tripped fallback");
    assert_eq!(fb_rec.activation_mode, ActivationMode::RiskFallbackToDeductive);
    assert_eq!(fb_rec.new_module_hash, inc_hash);
    assert_eq!(act.active_module_hash(), inc_hash);
    assert_eq!(job.candidate_module_hash, cand_hash);
    assert_eq!(job.current_eps_neg_log2, 128);
    assert_eq!(job.target_scope, ProofScope::FiniteDomain);
    assert_eq!(job.trigger_reason, EscalationTrigger::BlastRadiusCeiling);
    assert_eq!(job.status, EscalationJobStatus::Queued);

    let summary = reconstruct_risk_ledger_summary(&core).expect("verify fallback replay");
    assert_eq!(summary.active_module_hash, Some(inc_hash));
    assert_eq!(summary.active_incumbent_mode, "risk_fallback_to_deductive");
    assert_eq!(summary.queued_escalation_jobs.len(), 1);
    assert_eq!(summary.queued_escalation_jobs[0], job);
}

// ============================================================================
// Negative Control 5: Forged `⊢ TRUE`, Weaker Epsilon Bound, Wrong Checker Kind,
// and `(prime, trials)` Mismatch Rejected by ALL Verification Surfaces!
// ============================================================================

#[test]
fn pr36_negative_control_5_rejects_forged_true_weaker_eps_and_param_mismatch() {
    let mut core = Core::in_memory();
    let _ = admit_switch_gate_base(&mut core).expect("admit switch gate base");
    let prelude = admit_prelude(&mut core).expect("admit prelude");
    let truth_thm = prelude.refs.truth; // closed admitted `⊢ TRUE`!

    let cases = [(0u32, 1u32), (1u32, 2u32), (7u32, 8u32)];
    let spec_hash = admit_io_table_spec(&mut core, TEST_SPEC_CONST_ID, &cases);
    let inc_wasm = emit_inc_worker_wasm(4);
    let cand_wasm = emit_inc_worker_wasm(0);
    let (inc_hash, _) =
        admit_io_table_implements(&mut core, TEST_SPEC_CONST_ID, spec_hash, &inc_wasm, &cases, 64);
    let cand_hash = core.put_wasm(&cand_wasm).expect("put cand");
    let pol_hash = core.put_wasm(&dummy_wasm(91)).expect("put pol");

    let budget = DyadicRisk::from_neg_log2(128);
    let policy = RiskPolicySpec::new(1_000_000, budget, 10_000, 128).unwrap();
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 20_000_000);
    let mut act = Activator::new(snap0, vec![1])
        .with_risk_policy(policy)
        .unwrap();

    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        64,
        64,
    )
    .unwrap();
    act.cold_install(
        &mut core,
        "nc5_cold_inc".to_owned(),
        inc_hash,
        MigrationProofStatus::NotRequired,
        &cold_ob,
    )
    .expect("cold install");

    let prob_th = admit_probability_theories(&mut core).expect("admit PR-35 theories");
    let commitment = act.commit_candidate(&core, cand_hash).expect("commit cand");
    let mut ent = ScriptedHostEntropy::from_host_salt(b"nc5_structural_audit", 4);
    let receipt = act
        .draw_host_challenge(&commitment, &mut ent)
        .expect("draw host challenge");

    // Admit genuine PR-35 theorems bound to `receipt.challenge_digest`:
    // 1. SZ (prime=65521, trials=9, eps<=2^-128)
    let (sz_snd, sz_bnd_128_t9, sz_eval_65521_t9, sz_wasm) =
        prove_real_pr35_sz_with_params(&mut core, &prob_th, &receipt.challenge_digest, 65_521, 9, 128);
    // 2. SZ (prime=65521, trials=9, eps<=2^-64) — weaker than claimed 2^-128!
    let (_, sz_bnd_64_t9, _, _) =
        prove_real_pr35_sz_with_params(&mut core, &prob_th, &receipt.challenge_digest, 65_521, 9, 64);
    // 3. SZ (prime=65521, trials=10, eps<=2^-128) — different trials from `sz_eval_65521_t9`!
    let (_, sz_bnd_128_t10, _, _) =
        prove_real_pr35_sz_with_params(&mut core, &prob_th, &receipt.challenge_digest, 65_521, 10, 128);
    // 4. SZ WasmEval with different prime (`prime=251, trials=10`) bound to same `challenge_digest`!
    let (sz_eval_251_t10, _) =
        admit_real_pr35_sz_wasm_eval(&mut core, &receipt.challenge_digest, 251, 10);
    // 5. Real PR-35 Freivalds (prime=65521, n=2, trials=9, eps<=2^-128)!
    let (fv_snd, fv_bnd_128_t9, fv_eval_65521_t9, fv_wasm) = prove_real_pr35_freivalds_with_params(
        &mut core,
        &prob_th,
        &receipt.challenge_digest,
        65_521,
        2,
        9,
        128,
    );
    admit_candidate_module_binding(&mut core, cand_hash, 64, sz_bnd_128_t9);
    admit_candidate_module_binding(&mut core, cand_hash, 64, fv_bnd_128_t9);

    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    act.sync_observation(&core, 0, act.snapshot().remaining_horizon);
    let snap = act.snapshot().clone();
    let out = rollout.evaluate(&deploy, &snap);

    let mut check_forged_rejected =
        |label: &str,
         kind: ProbabilisticCheckerKind,
         claimed_eps: u16,
         snd: Hash,
         bnd: Hash,
         eval: Hash,
         chk_wasm: Hash,
         expect_obligation_reject: bool| {
            let scores_before = core.scores().unwrap().len();
            let active_before = act.active_module_hash();

            // Surface 1: `verify_probabilistic_checker_binding` MUST hard-reject!
            let bind_err = verify_probabilistic_checker_binding(
                &core,
                kind,
                chk_wasm,
                snd,
                bnd,
                eval,
                &receipt.challenge_digest,
                claimed_eps,
            )
            .expect_err(&format!("{label}: verify_probabilistic_checker_binding must reject"));
            assert!(
                matches!(bind_err, RiskLedgerError::ChallengeBindingMismatch(_)),
                "{label}: unexpected binding error {bind_err:?}"
            );

            // Surface 2: `Obligation::verify` MUST hard-reject!
            let ob = Obligation::for_probabilistic_bound(
                "inc_worker".to_owned(),
                claimed_eps,
                WasmAbi::Narrow,
                cand_hash,
                64,
                64,
                snd,
                bnd,
                eval,
                chk_wasm,
                receipt.challenge_digest,
                label.to_owned(),
            )
            .unwrap();
            if expect_obligation_reject {
                let ob_err = ob
                    .verify(&core)
                    .expect_err(&format!("{label}: Obligation::verify must reject"));
                assert!(
                    matches!(
                        ob_err,
                        ObligationError::SpecMismatch(_) | ObligationError::RelationshipMismatch(_)
                    ),
                    "{label}: unexpected Obligation::verify error {ob_err:?}"
                );
            }

            // Surface 3: `Activator::activate_probabilistic` AND `Activator::activate_with_obligation` MUST hard-reject!
            let patch = ActivationPatch {
                candidate_module_hash: cand_hash,
                label: format!("nc5_{label}"),
                kind: PatchKind::WorkerUpgrade,
                migration_status: MigrationProofStatus::NotRequired,
            };
            let cert =
                SwitchCertificate::issue_with_obligation(&snap, &patch, &out, &ob).unwrap();
            let ev = ProbabilisticPromotionEvidence {
                checker_kind: kind,
                max_eps_neg_log2: claimed_eps,
                blast_radius: 100,
                soundness_thm_hash: snd,
                target_bound_thm_hash: bnd,
                wasm_eval_thm_hash: eval,
                checker_wasm_hash: chk_wasm,
                challenge_receipt: receipt.clone(),
            };
            let act_err = act
                .activate_probabilistic(
                    &mut core, &deploy, &rollout, &patch, &cert, &ob, &ev, None, None,
                )
                .expect_err(&format!("{label}: activate_probabilistic must reject"));
            assert!(
                matches!(
                    act_err,
                    ActivationError::RiskLedger(RiskLedgerError::ChallengeBindingMismatch(_))
                ),
                "{label}: unexpected activate_probabilistic error {act_err:?}"
            );

            // Standard deductive `activate_with_obligation` must ALSO reject ProbabilisticBound!
            let ded_act_err = act
                .activate_with_obligation(&mut core, &deploy, &rollout, &patch, &cert, None, &ob)
                .expect_err(&format!("{label}: activate_with_obligation must reject"));
            assert!(
                matches!(
                    ded_act_err,
                    ActivationError::RiskLedger(RiskLedgerError::ScopeViolation(_))
                ),
                "{label}: unexpected activate_with_obligation error {ded_act_err:?}"
            );

            assert_eq!(
                core.scores().unwrap().len(),
                scores_before,
                "{label}: rejected attempt must not mutate audit scores"
            );
            assert_eq!(
                act.active_module_hash(),
                active_before,
                "{label}: rejected attempt must not change active module"
            );
        };

    // Attack 5a: Passing `⊢ TRUE` for `soundness_thm_hash`
    check_forged_rejected(
        "forged_true_soundness",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        truth_thm,
        sz_bnd_128_t9,
        sz_eval_65521_t9,
        sz_wasm,
        true,
    );

    // Attack 5b: Passing `⊢ TRUE` for `target_bound_thm_hash`
    check_forged_rejected(
        "forged_true_target_bound",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        sz_snd,
        truth_thm,
        sz_eval_65521_t9,
        sz_wasm,
        true,
    );

    // Attack 5b-both: Passing `⊢ TRUE` for BOTH soundness AND target_bound
    check_forged_rejected(
        "forged_true_both",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        truth_thm,
        truth_thm,
        sz_eval_65521_t9,
        sz_wasm,
        true,
    );

    // Attack 5c: Real PR-35 SZ theorem proved ONLY to `eps <= 2^-64` when claiming `ProbabilisticBound(128)`!
    check_forged_rejected(
        "weaker_eps_64_claiming_128",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        sz_snd,
        sz_bnd_64_t9,
        sz_eval_65521_t9,
        sz_wasm,
        true,
    );

    // Attack 5d-i: Real PR-35 Freivalds soundness + Freivalds target bound alongside SZ WasmEval when `checker_kind == SchwartzZippel`!
    check_forged_rejected(
        "freivalds_thms_with_sz_eval",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        fv_snd,
        fv_bnd_128_t9,
        sz_eval_65521_t9,
        sz_wasm,
        true,
    );

    // Attack 5d-ii: Real PR-35 SZ soundness + Freivalds target bound when `checker_kind == SchwartzZippel`!
    check_forged_rejected(
        "sz_soundness_with_freivalds_bound",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        sz_snd,
        fv_bnd_128_t9,
        sz_eval_65521_t9,
        sz_wasm,
        true,
    );

    // Attack 5d-iii: Full real PR-35 Freivalds bundle supplied when `checker_kind == SchwartzZippel`!
    check_forged_rejected(
        "freivalds_bundle_claiming_sz_kind",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        fv_snd,
        fv_bnd_128_t9,
        fv_eval_65521_t9,
        fv_wasm,
        false, // ObligationDomain::ProbabilisticClaim infers Freivalds (which IS valid for Freivalds); checker_kind mismatch is caught by verify_probabilistic_checker_binding & Activator!
    );

    // Attack 5e-i: Real PR-35 SZ target bound for `(prime=65521, trials=10)` alongside WasmEval for `(prime=65521, trials=9)`!
    check_forged_rejected(
        "sz_trials_mismatch_10_vs_9",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        sz_snd,
        sz_bnd_128_t10,
        sz_eval_65521_t9,
        sz_wasm,
        true,
    );

    // Attack 5e-ii: Real PR-35 SZ target bound for `(prime=65521, trials=10)` alongside WasmEval for `(prime=251, trials=10)`!
    check_forged_rejected(
        "sz_prime_mismatch_65521_vs_251",
        ProbabilisticCheckerKind::SchwartzZippel,
        128,
        sz_snd,
        sz_bnd_128_t10,
        sz_eval_251_t10,
        sz_wasm,
        true,
    );

    // Positive controls:
    // 1. Genuine Freivalds bundle PASSES when `checker_kind == Freivalds` AND passes `Obligation::verify`!
    verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::Freivalds,
        fv_wasm,
        fv_snd,
        fv_bnd_128_t9,
        fv_eval_65521_t9,
        &receipt.challenge_digest,
        128,
    )
    .expect("genuine Freivalds 2^-128 binding must succeed");
    let fv_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        fv_snd,
        fv_bnd_128_t9,
        fv_eval_65521_t9,
        fv_wasm,
        receipt.challenge_digest,
        "genuine_freivalds_128".to_owned(),
    )
    .unwrap();
    fv_ob
        .verify(&core)
        .expect("genuine Freivalds 2^-128 Obligation::verify must succeed");

    // 2. Genuine SZ `(prime=65521, trials=9, eps<=2^-128)` bundle PASSES all three surfaces!
    verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::SchwartzZippel,
        sz_wasm,
        sz_snd,
        sz_bnd_128_t9,
        sz_eval_65521_t9,
        &receipt.challenge_digest,
        128,
    )
    .expect("genuine SZ 2^-128 binding must succeed");
    let good_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        sz_snd,
        sz_bnd_128_t9,
        sz_eval_65521_t9,
        sz_wasm,
        receipt.challenge_digest,
        "genuine_sz_128".to_owned(),
    )
    .unwrap();
    good_ob
        .verify(&core)
        .expect("genuine SZ 2^-128 Obligation::verify must succeed");
    let good_patch = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "nc5_genuine_sz_128_ok".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let good_cert =
        SwitchCertificate::issue_with_obligation(&snap, &good_patch, &out, &good_ob).unwrap();
    let good_ev = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 128,
        blast_radius: 100,
        soundness_thm_hash: sz_snd,
        target_bound_thm_hash: sz_bnd_128_t9,
        wasm_eval_thm_hash: sz_eval_65521_t9,
        checker_wasm_hash: sz_wasm,
        challenge_receipt: receipt,
    };
    act.activate_probabilistic(
        &mut core,
        &deploy,
        &rollout,
        &good_patch,
        &good_cert,
        &good_ob,
        &good_ev,
        None,
        None,
    )
    .expect("genuine SZ 2^-128 activate_probabilistic must succeed");
    assert_eq!(act.active_module_hash(), cand_hash);
}

// ============================================================================
// Live E2E Test: Fresh On-Disk CAS + Real PR-35 SZ Prover + Fallback + Escalation
// + Deductive Re-Promotion + `wrela explain` + `holw-core replay`!
// ============================================================================

fn find_workspace_binary(name: &str) -> Option<PathBuf> {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.parent()?.parent()?;
    let profile_dir = if cfg!(debug_assertions) {
        "target/debug"
    } else {
        "target/release"
    };
    let bin = root.join(profile_dir).join(name);
    if bin.is_file() {
        return Some(bin);
    }
    None
}

#[test]
fn pr36_live_e2e_promotion_fallback_escalation_repromote_and_cli_replay() {
    let cas_dir = fresh_temp_dir("live_e2e");
    let mut core = Core::open(&cas_dir).expect("open fresh on-disk CAS");
    let _ = admit_switch_gate_base(&mut core).expect("admit switch gate base");

    // Step 1: Cold-install an eps=0 deductive incumbent in fresh on-disk CAS!
    let cases = [(0u32, 1u32), (1u32, 2u32), (41u32, 42u32)];
    let spec_hash = admit_io_table_spec(&mut core, TEST_SPEC_CONST_ID, &cases);
    let inc_wasm = emit_inc_worker_wasm(4);
    let cand_wasm = emit_inc_worker_wasm(0);
    let (inc_hash, inc_impl) =
        admit_io_table_implements(&mut core, TEST_SPEC_CONST_ID, spec_hash, &inc_wasm, &cases, 64);
    let cand_hash = core.put_wasm(&cand_wasm).expect("put candidate wasm");
    let pol_hash = core.put_wasm(&dummy_wasm(7)).expect("put policy wasm");

    let budget = DyadicRisk::from_neg_log2(128);
    let policy = RiskPolicySpec::new(1_000_000, budget.clone(), 5_000, 128).unwrap();
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 20_000_000);
    let mut act = Activator::new(snap0, vec![1])
        .with_risk_policy(policy)
        .unwrap();

    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        64,
        64,
    )
    .unwrap();
    let cold_rec = act
        .cold_install(
            &mut core,
            "step1_cold_deductive".to_owned(),
            inc_hash,
            MigrationProofStatus::NotRequired,
            &cold_ob,
        )
        .expect("cold install eps=0 incumbent");
    assert_eq!(cold_rec.activation_mode, ActivationMode::ColdInstall);

    // Step 2: Admit real PR-35 probability theories, commit candidate, draw real OS entropy
    //         from `/dev/urandom`, prove with real PR-35 Schwartz-Zippel eps<=2^-128 HOL-W prover
    //         bound to that exact post-commit challenge, and promote under ProbabilisticBound(128)!
    let prob_th = admit_probability_theories(&mut core).expect("admit PR-35 probability theories");
    let commitment = act
        .commit_candidate(&core, cand_hash)
        .expect("commit candidate before challenge");
    let mut os_entropy = OsHostEntropy;
    let receipt = act
        .draw_host_challenge(&commitment, &mut os_entropy)
        .expect("draw OS /dev/urandom host challenge");
    let (snd_thm, bnd_thm, eval_thm, chk_wasm) =
        prove_real_pr35_sz_bound_to_challenge(&mut core, &prob_th, &receipt.challenge_digest, 128);
    admit_candidate_module_binding(&mut core, cand_hash, 64, bnd_thm);

    let prob_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        snd_thm,
        bnd_thm,
        eval_thm,
        chk_wasm,
        receipt.challenge_digest,
        "pr35_sz_eps_2m128".to_owned(),
    )
    .unwrap();
    let prob_ev = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 128,
        blast_radius: 1_000,
        soundness_thm_hash: snd_thm,
        target_bound_thm_hash: bnd_thm,
        wasm_eval_thm_hash: eval_thm,
        checker_wasm_hash: chk_wasm,
        challenge_receipt: receipt,
    };
    act.sync_observation(&core, 0, act.snapshot().remaining_horizon);
    let snap1 = act.snapshot().clone();
    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    let patch_prob = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "step2_prob_sz_2m128".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let out1 = rollout.evaluate(&deploy, &snap1);
    let cert1 =
        SwitchCertificate::issue_with_obligation(&snap1, &patch_prob, &out1, &prob_ob).unwrap();
    let prob_rec = act
        .activate_probabilistic(
            &mut core,
            &deploy,
            &rollout,
            &patch_prob,
            &cert1,
            &prob_ob,
            &prob_ev,
            None,
            None,
        )
        .expect("promote under ProbabilisticBound(128)");
    assert_eq!(
        prob_rec.activation_mode,
        ActivationMode::ProbabilisticPromotion
    );
    assert_eq!(act.active_module_hash(), cand_hash);
    assert_eq!(act.risk_ledger().unwrap().cumulative_risk, budget);

    // Step 3: Risk cap reached (cumulative == 2^-128 == eps_budget) ->
    //         automatic audited fallback to eps=0 incumbent + queued ProofEscalationJob!
    let (fb_rec, queued_job) = act
        .enforce_risk_ceiling_or_fallback(
            &mut core,
            "step3_risk_cap_fallback".to_owned(),
            None,
            None,
            ProofScope::FiniteDomain,
        )
        .expect("enforce risk ceiling")
        .expect("risk ceiling reached must trigger automatic fallback");
    assert_eq!(fb_rec.activation_mode, ActivationMode::RiskFallbackToDeductive);
    assert_eq!(fb_rec.new_module_hash, inc_hash);
    assert_eq!(act.active_module_hash(), inc_hash);
    assert_eq!(
        queued_job.trigger_reason,
        EscalationTrigger::CumulativeRiskCeiling
    );
    assert_eq!(queued_job.status, EscalationJobStatus::Queued);

    // Inspect mid-flight disk replay at fallback state (confirms queued escalation job persisted!)
    let mid_replayed = Core::replay(&cas_dir).expect("mid replay");
    let mid_summary = reconstruct_risk_ledger_summary(&mid_replayed).expect("mid summary");
    assert_eq!(mid_summary.active_incumbent_mode, "risk_fallback_to_deductive");
    assert_eq!(mid_summary.queued_escalation_jobs.len(), 1);
    assert_eq!(mid_summary.cumulative_risk_used, budget);
    assert_eq!(mid_summary.remaining_risk_budget, Some(DyadicRisk::zero()));

    // Step 4: Discharge a real deductive eps=0 HOL-W proof (clean, zero probabilistic citations!)
    //         and re-promote the candidate under eps=0!
    let (_, cand_impl) =
        admit_io_table_implements(&mut core, TEST_SPEC_CONST_ID, spec_hash, &cand_wasm, &cases, 64);
    let clean_refines_holb = build_io_table_refines_holb(
        &mut core,
        TEST_SPEC_CONST_ID,
        inc_hash,
        64,
        inc_impl,
        cand_hash,
        64,
        cand_impl,
        None,
    );
    let ded_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        Some(inc_hash),
        Some(64),
        cand_hash,
        64,
        64,
    )
    .unwrap();
    act.sync_observation(&core, 0, act.snapshot().remaining_horizon);
    let snap2 = act.snapshot().clone();
    let patch_ded = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "step4_escalated_deductive".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let out2 = rollout.evaluate(&deploy, &snap2);
    let cert2 =
        SwitchCertificate::issue_with_obligation(&snap2, &patch_ded, &out2, &ded_ob).unwrap();
    let (repro_rec, discharged_job) = act
        .repromote_escalated_deductive(
            &mut core,
            &deploy,
            &rollout,
            &patch_ded,
            &cert2,
            Some(CoreAdmitObligation {
                holb: &clean_refines_holb,
                relationship: ded_ob.expected_relationship(),
            }),
            &ded_ob,
            queued_job.job_id,
            None,
            None,
        )
        .expect("repromote escalated deductive");
    assert_eq!(
        repro_rec.activation_mode,
        ActivationMode::DeductiveEscalationRepromote
    );
    assert_eq!(act.active_module_hash(), cand_hash);
    assert!(matches!(
        discharged_job.status,
        EscalationJobStatus::Discharged { .. }
    ));
    // Probabilistic risk allocation was freed!
    assert_eq!(act.risk_ledger().unwrap().cumulative_risk, DyadicRisk::zero());
    assert_eq!(act.risk_ledger().unwrap().remaining_budget(), budget);

    // Step 5: Full on-disk genesis replay & audit verification!
    let replayed = Core::replay(&cas_dir).expect("Core::replay from fresh on-disk CAS");
    for entry in replayed.entries() {
        assert_eq!(
            entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
            0,
            "zero non-foundational axioms permitted"
        );
    }
    let recs = verify_activation_audit_log(&replayed).expect("verify_activation_audit_log");
    assert_eq!(recs.len(), 4);
    assert_eq!(recs[0].activation_mode, ActivationMode::ColdInstall);
    assert_eq!(recs[1].activation_mode, ActivationMode::ProbabilisticPromotion);
    assert_eq!(recs[2].activation_mode, ActivationMode::RiskFallbackToDeductive);
    assert_eq!(
        recs[3].activation_mode,
        ActivationMode::DeductiveEscalationRepromote
    );
    let final_summary = reconstruct_risk_ledger_summary(&replayed).expect("final risk summary");
    assert!(final_summary.has_risk_ledger);
    assert!(final_summary.risk_budget_ok);
    assert_eq!(final_summary.cumulative_risk_used, DyadicRisk::zero());
    assert_eq!(final_summary.remaining_risk_budget, Some(budget.clone()));
    assert!(final_summary.queued_escalation_jobs.is_empty());
    assert_eq!(final_summary.discharged_escalation_jobs.len(), 1);
    assert_eq!(final_summary.deployed_artifacts.len(), 4);

    // Step 6: Replay directly from genesis in-process AND exercise live `holw-core` / `wrela`
    //         binaries for the active Cargo profile whenever built (`cargo build --workspace`).
    let replayed_core = Core::replay(&cas_dir).expect("in-process Core::replay from genesis");
    assert_eq!(replayed_core.entries().len(), core.entries().len());
    assert_eq!(replayed_core.wasm_count(), core.wasm_count());

    let holw_bin = find_workspace_binary("holw-core");
    let wrela_bin = find_workspace_binary("wrela");
    if let Some(holw_bin) = holw_bin {
        let out = Command::new(&holw_bin)
            .args(["replay", "--cas", &cas_dir.to_string_lossy()])
            .output()
            .expect("spawn holw-core replay");
        assert!(
            out.status.success(),
            "holw-core replay failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        println!("LIVE_HOLW_CORE_REPLAY: {}", stdout.trim());
        assert!(stdout.contains("OK: replayed"));
    }
    if let Some(wrela_bin) = wrela_bin {
        let seats_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../specs/contracts/seats.wrela");
        let rep_out = Command::new(&wrela_bin)
            .args(["replay", "--cas", &cas_dir.to_string_lossy()])
            .output()
            .expect("spawn wrela replay");
        assert!(
            rep_out.status.success(),
            "wrela replay failed: {}",
            String::from_utf8_lossy(&rep_out.stderr)
        );
        let rep_stdout = String::from_utf8_lossy(&rep_out.stdout);
        println!("LIVE_WRELA_REPLAY:\n{rep_stdout}");
        assert!(rep_stdout.contains("REPLAY_OK"));
        assert!(rep_stdout.contains("risk_budget_ok=true"));
        assert!(rep_stdout.contains("escalations=queued:0,discharged:1"));

        let exp_txt = Command::new(&wrela_bin)
            .args([
                "explain",
                &seats_path.to_string_lossy(),
                "--cas",
                &cas_dir.to_string_lossy(),
            ])
            .output()
            .expect("spawn wrela explain");
        assert!(
            exp_txt.status.success(),
            "wrela explain failed: {}",
            String::from_utf8_lossy(&exp_txt.stderr)
        );
        let exp_txt_s = String::from_utf8_lossy(&exp_txt.stdout);
        println!("LIVE_WRELA_EXPLAIN_TEXT_RISK_SECTION:");
        for line in exp_txt_s.lines() {
            if line.contains("Verified Risk Ledger")
                || line.contains("proof_scope:")
                || line.contains("cumulative_risk_used:")
                || line.contains("deployed_artifacts:")
                || line.contains("mode=")
            {
                println!("  {line}");
            }
        }
        assert!(exp_txt_s.contains("Verified Risk Ledger & Proof Scope"));
        assert!(exp_txt_s.contains("ProbabilisticBound(128)"));
        assert!(exp_txt_s.contains("remaining_risk_budget: 2^-128"));

        let exp_json = Command::new(&wrela_bin)
            .args([
                "explain",
                &seats_path.to_string_lossy(),
                "--json",
                "--cas",
                &cas_dir.to_string_lossy(),
            ])
            .output()
            .expect("spawn wrela explain --json");
        assert!(
            exp_json.status.success(),
            "wrela explain --json failed: {}",
            String::from_utf8_lossy(&exp_json.stderr)
        );
        let exp_json_s = String::from_utf8_lossy(&exp_json.stdout);
        if let Some(pos) = exp_json_s.find(r#""risk_ledger":"#) {
            println!("LIVE_WRELA_EXPLAIN_JSON_RISK_LEDGER: {}", exp_json_s[pos..].trim());
        }
        assert!(exp_json_s.contains(r#""risk_ledger":{"has_risk_ledger":true"#));
        assert!(exp_json_s.contains(r#""proved_eps":"eps=0""#));
        assert!(exp_json_s.contains(r#""remaining_risk_budget":"2^-128""#));
        assert!(exp_json_s.contains(r#""proved_eps":"eps<=2^-128""#));
    }

    let _ = fs::remove_dir_all(&cas_dir);
}

// ============================================================================
// Release Perf Gate (`--release --test-threads=1`, 9 runs each, <= +5.0 ms gate)
// ============================================================================

#[test]
fn pr36_release_activation_and_audit_perf_gate() {
    let w0 = emit_inc_worker_wasm(4);
    let w1 = emit_inc_worker_wasm(0);
    let p0 = dummy_wasm(100);
    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    let policy =
        RiskPolicySpec::new(1_000_000, DyadicRisk::from_neg_log2(128), 10_000, 128).unwrap();

    // Warmup
    {
        let mut core = Core::in_memory();
        let _ = admit_switch_gate_base(&mut core).unwrap();
        let h0 = core.put_wasm(&w0).unwrap();
        let h1 = core.put_wasm(&w1).unwrap();
        let hp = core.put_wasm(&p0).unwrap();
        let snap = ActivationSnapshot::from_core(&core, h0, hp, 0, 10_000_000);
        let mut act = Activator::new(snap.clone(), vec![1]);
        let patch = ActivationPatch {
            candidate_module_hash: h1,
            label: "warmup".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out = rollout.evaluate(&deploy, &snap);
        let cert = SwitchCertificate::issue(&snap, &patch, &out);
        let _ = act
            .activate(&mut core, &deploy, &rollout, &patch, &cert, None)
            .unwrap();
        let _ = verify_activation_audit_log(&core).unwrap();
    }

    const RUNS: usize = 9;
    let mut std_act_ms = Vec::with_capacity(RUNS);
    let mut std_ver_ms = Vec::with_capacity(RUNS);
    let mut pr36_act_ms = Vec::with_capacity(RUNS);
    let mut pr36_ver_ms = Vec::with_capacity(RUNS);

    for run in 0..RUNS {
        // 1. Standard Activator::activate + verify_activation_audit_log
        {
            let mut core = Core::in_memory();
            let _ = admit_switch_gate_base(&mut core).unwrap();
            let h0 = core.put_wasm(&w0).unwrap();
            let h1 = core.put_wasm(&w1).unwrap();
            let hp = core.put_wasm(&p0).unwrap();
            let snap = ActivationSnapshot::from_core(&core, h0, hp, 0, 10_000_000);
            let mut act = Activator::new(snap.clone(), vec![1]);
            let patch = ActivationPatch {
                candidate_module_hash: h1,
                label: format!("std_{run}"),
                kind: PatchKind::WorkerUpgrade,
                migration_status: MigrationProofStatus::NotRequired,
            };
            let t0 = Instant::now();
            let out = rollout.evaluate(&deploy, &snap);
            let cert = SwitchCertificate::issue(&snap, &patch, &out);
            let rec = act
                .activate(&mut core, &deploy, &rollout, &patch, &cert, None)
                .unwrap();
            std_act_ms.push(t0.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(rec.new_module_hash, h1);

            let t1 = Instant::now();
            let recs = verify_activation_audit_log(&core).unwrap();
            std_ver_ms.push(t1.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(recs.len(), 1);
        }

        // 2. PR-36 Probabilistic Promotion (commit + challenge + exact risk-ledger gate + v6 audit)
        {
            let mut core = Core::in_memory();
            let _ = admit_switch_gate_base(&mut core).unwrap();
            let th = admit_probability_theories(&mut core).unwrap();
            let h0 = core.put_wasm(&w0).unwrap();
            let h1 = core.put_wasm(&w1).unwrap();
            let hp = core.put_wasm(&p0).unwrap();
            let snap0 = ActivationSnapshot::from_core(&core, h0, hp, 0, 10_000_000);
            let mut act = Activator::new(snap0, vec![1])
                .with_risk_policy(policy.clone())
                .unwrap();
            let mut ent = ScriptedHostEntropy::from_host_salt(format!("perf_{run}").as_bytes(), 2);
            let commit = act.commit_candidate(&core, h1).unwrap();
            let receipt = act.draw_host_challenge(&commit, &mut ent).unwrap();
            let (snd, bnd, eval, chk_wasm) = prove_real_pr35_sz_bound_to_challenge(
                &mut core,
                &th,
                &receipt.challenge_digest,
                128,
            );
            admit_candidate_module_binding(&mut core, h1, 64, bnd);
            let ev = ProbabilisticPromotionEvidence {
                checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
                max_eps_neg_log2: 128,
                blast_radius: 100,
                soundness_thm_hash: snd,
                target_bound_thm_hash: bnd,
                wasm_eval_thm_hash: eval,
                checker_wasm_hash: chk_wasm,
                challenge_receipt: receipt.clone(),
            };
            let ob = Obligation::for_probabilistic_bound(
                "perf_worker".to_owned(),
                128,
                WasmAbi::Narrow,
                h1,
                64,
                64,
                snd,
                bnd,
                eval,
                chk_wasm,
                receipt.challenge_digest,
                "perf".to_owned(),
            )
            .unwrap();
            act.sync_observation(&core, 0, 10_000_000);
            let snap = act.snapshot().clone();
            let patch = ActivationPatch {
                candidate_module_hash: h1,
                label: format!("pr36_{run}"),
                kind: PatchKind::WorkerUpgrade,
                migration_status: MigrationProofStatus::NotRequired,
            };

            let t0 = Instant::now();
            let out = rollout.evaluate(&deploy, &snap);
            let cert = SwitchCertificate::issue_with_obligation(&snap, &patch, &out, &ob).unwrap();
            let rec = act
                .activate_probabilistic(&mut core, &deploy, &rollout, &patch, &cert, &ob, &ev, None, None)
                .unwrap();
            pr36_act_ms.push(t0.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(rec.new_module_hash, h1);

            let t1 = Instant::now();
            let recs = verify_activation_audit_log(&core).unwrap();
            pr36_ver_ms.push(t1.elapsed().as_nanos() as f64 / 1e6);
            assert_eq!(recs.len(), 1);
        }
    }

    std_act_ms.sort_by(|a, b| a.total_cmp(b));
    std_ver_ms.sort_by(|a, b| a.total_cmp(b));
    pr36_act_ms.sort_by(|a, b| a.total_cmp(b));
    pr36_ver_ms.sort_by(|a, b| a.total_cmp(b));

    let std_act_med = std_act_ms[RUNS / 2];
    let std_ver_med = std_ver_ms[RUNS / 2];
    let pr36_act_med = pr36_act_ms[RUNS / 2];
    let pr36_ver_med = pr36_ver_ms[RUNS / 2];
    let act_delta = pr36_act_med - std_act_med;
    let ver_delta = pr36_ver_med - std_ver_med;

    println!(
        "PR36_PERF_ACTIVATE: n={RUNS} std_med={std_act_med:.4}ms [{:.4}..{:.4}]ms | pr36_med={pr36_act_med:.4}ms [{:.4}..{:.4}]ms | delta={act_delta:+.4}ms",
        std_act_ms[0],
        std_act_ms[RUNS - 1],
        pr36_act_ms[0],
        pr36_act_ms[RUNS - 1],
    );
    println!(
        "PR36_PERF_VERIFY_AUDIT: n={RUNS} std_med={std_ver_med:.4}ms [{:.4}..{:.4}]ms | pr36_med={pr36_ver_med:.4}ms [{:.4}..{:.4}]ms | delta={ver_delta:+.4}ms",
        std_ver_ms[0],
        std_ver_ms[RUNS - 1],
        pr36_ver_ms[0],
        pr36_ver_ms[RUNS - 1],
    );

    if !cfg!(debug_assertions) {
        assert!(
            act_delta <= 5.0,
            "PR-36 activation added {act_delta:.4}ms (> +5.0ms fail gate)"
        );
        assert!(
            ver_delta <= 5.0,
            "PR-36 verify_activation_audit_log added {ver_delta:.4}ms (> +5.0ms fail gate)"
        );
    }
}

// ============================================================================
// Negative Control 6: Reject HashLit Reflexivity Backdoor, Spoofed Always-1
// Checker Wasm, and Polynomial / Matrix Payload Mismatch
// ============================================================================

#[test]
fn pr36_negative_control_6_rejects_hash_refl_spoofed_checker_and_payload_mismatch() {
    let mut core = Core::in_memory();
    let th = admit_probability_theories(&mut core).expect("admit probability theories");
    let cand_hash = core.put_wasm(&emit_inc_worker_wasm(0)).expect("put cand");
    let chal = sha256(b"nc6_strict_binding_challenge");

    // 6a. Two HashLit = HashLit reflexivities + digest-suffixed always-accepting checker
    //     MUST be rejected by BOTH verify_probabilistic_claim_binding and Obligation::verify!
    let (forged_snd, forged_bnd, forged_eval, forged_chk) =
        admit_forged_hash_refl_bundle(&mut core, &chal);
    let err_claim = verify_probabilistic_claim_binding(
        &core,
        forged_chk,
        forged_snd,
        forged_bnd,
        forged_eval,
        &chal,
        128,
    )
    .unwrap_err();
    assert!(
        matches!(err_claim, RiskLedgerError::ChallengeBindingMismatch(_)),
        "HashLit reflexivities must be rejected, got {err_claim:?}"
    );
    let forged_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        forged_snd,
        forged_bnd,
        forged_eval,
        forged_chk,
        chal,
        "forged_hash_refl".to_owned(),
    )
    .unwrap();
    assert!(
        forged_ob.verify(&core).is_err(),
        "Obligation::verify must reject HashLit reflexivity fallback"
    );

    // 6b. Real PR-35 SZ soundness & target-bound theorems paired with a spoofed always-1 checker
    //     Wasm (even given the exact SZ input bytes!) MUST be rejected!
    let (sz_snd, sz_bnd, sz_eval, sz_chk) =
        prove_real_pr35_sz_bound_to_challenge(&mut core, &th, &chal, 128);
    // Positive sanity check first
    verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::SchwartzZippel,
        sz_chk,
        sz_snd,
        sz_bnd,
        sz_eval,
        &chal,
        128,
    )
    .expect("real PR-35 SZ bundle must pass");

    let spoof_wasm = emit_custom_challenge_checker_wasm();
    let spoof_chk_hash = core.put_wasm(&spoof_wasm).expect("put spoof checker");
    let (_, valid_sz_input, _) =
        archive_policy::inspect_wasm_eval_accept_thm(&core, sz_eval).expect("inspect sz eval");
    let spoof_run = eval_module_bytes(
        &parse_det_wasm(&spoof_wasm).unwrap(),
        &valid_sz_input,
        50_000,
    );
    assert_eq!(spoof_run.outcome, VmOutcome::Ok(Some(Val::I32(1))));
    let spoof_eval_holb = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(spoof_chk_hash, valid_sz_input, spoof_run.fuel_used);
        pb.encode_holb().unwrap()
    };
    let spoof_eval_thm = core
        .admit(&spoof_eval_holb, Relationship::Theorem)
        .unwrap()
        .thm_hash;
    let err_spoof = verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::SchwartzZippel,
        spoof_chk_hash,
        sz_snd,
        sz_bnd,
        spoof_eval_thm,
        &chal,
        128,
    )
    .unwrap_err();
    assert!(
        matches!(err_spoof, RiskLedgerError::ChallengeBindingMismatch(_)),
        "spoofed always-1 checker wasm must be rejected, got {err_spoof:?}"
    );

    // 6c. Real PR-35 SZ theorems for (x0+x1)*(x0-x1) == x0^2 - x1^2 paired with canonical SZ
    //     checker evaluated on a DIFFERENT polynomial payload (0 == 0, same prime/vars/trials/chals!)
    //     MUST be rejected!
    let sz_chals = derive_sz_challenges_from_digest(&chal, 65_521, 2, 9);
    let diff_p_rpn = vec![pr35_checkers::RpnOp::Const(0)];
    let diff_q_rpn = vec![pr35_checkers::RpnOp::Const(0)];
    let diff_sz_input = pr35_checkers::encode_sz_input(65_521, 2, &diff_p_rpn, &diff_q_rpn, &sz_chals);
    let sz_wasm = pr35_checkers::emit_schwartz_zippel_checker_wasm().unwrap();
    let (v_diff_sz, fuel_diff_sz) =
        pr35_checkers::run_probabilistic_checker_wasm(&sz_wasm, &diff_sz_input, 500_000).unwrap();
    assert_eq!(v_diff_sz, 1);
    let diff_sz_eval_thm = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(sz_chk, diff_sz_input, fuel_diff_sz);
        core.admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
            .unwrap()
            .thm_hash
    };
    let err_sz_payload = verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::SchwartzZippel,
        sz_chk,
        sz_snd,
        sz_bnd,
        diff_sz_eval_thm,
        &chal,
        128,
    )
    .unwrap_err();
    assert!(
        matches!(err_sz_payload, RiskLedgerError::ChallengeBindingMismatch(_)),
        "SZ mismatched polynomial payload must be rejected, got {err_sz_payload:?}"
    );

    // 6d. Real PR-35 Freivalds theorems for 0 * 0 == 0 paired with canonical Freivalds checker
    //     evaluated on a DIFFERENT matrix payload (I * I == I, same prime/n/trials/chals!)
    //     MUST be rejected!
    let (fv_snd, fv_bnd, fv_eval, fv_chk) =
        prove_real_pr35_freivalds_with_params(&mut core, &th, &chal, 65_521, 2, 9, 128);
    verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::Freivalds,
        fv_chk,
        fv_snd,
        fv_bnd,
        fv_eval,
        &chal,
        128,
    )
    .expect("real PR-35 Freivalds bundle must pass");

    let fv_chals = derive_freivalds_challenges_from_digest(&chal, 65_521, 2, 9);
    let id_mat = vec![1u16, 0, 0, 1];
    let diff_fv_input =
        pr35_checkers::encode_freivalds_input(65_521, 2, &id_mat, &id_mat, &id_mat, &fv_chals);
    let fv_wasm = pr35_checkers::emit_freivalds_u16_checker_wasm().unwrap();
    let (v_diff_fv, fuel_diff_fv) =
        pr35_checkers::run_probabilistic_checker_wasm(&fv_wasm, &diff_fv_input, 500_000).unwrap();
    assert_eq!(v_diff_fv, 1);
    let diff_fv_eval_thm = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(fv_chk, diff_fv_input, fuel_diff_fv);
        core.admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
            .unwrap()
            .thm_hash
    };
    let err_fv_payload = verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::Freivalds,
        fv_chk,
        fv_snd,
        fv_bnd,
        diff_fv_eval_thm,
        &chal,
        128,
    )
    .unwrap_err();
    assert!(
        matches!(err_fv_payload, RiskLedgerError::ChallengeBindingMismatch(_)),
        "Freivalds mismatched matrix payload must be rejected, got {err_fv_payload:?}"
    );
}

// ============================================================================
// Negative Control 7: Reject Hostile Noncanonical HOL Definitions (`C_NAT_LE = TRUE`)
// Even When `C_IMP`, `C_AND`, `C_NOT`, and `C_PR_LE` Have Canonical RHSs
// ============================================================================

#[test]
fn pr36_negative_control_7_rejects_hostile_noncanonical_hol_definitions() {
    let mut core = Core::in_memory();
    let nl = admit_nat_list(&mut core).expect("admit canonical prelude + logic + nat_list");
    let true_thm_hash = nl.logic.prelude.refs.truth;

    // Helper: define a constant in `core` via ProofOp::DefConst and return its defining thm hash.
    let mut admit_def = |cid: u32,
                         ty_arity: u16,
                         build_rhs: &dyn Fn(&mut HolArena) -> holw_core::hol::TermId|
     -> Hash {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let rhs = build_rhs(pb.arena_mut());
        let _ = pb.def_const(cid, ty_arity, rhs);
        let holb = pb.encode_holb().expect("encode hostile def_const");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit hostile def_const")
            .thm_hash
    };

    // Hostile `C_NAT_LE := \a:Nat b:Nat. TRUE` makes canonical `C_PR_LE` vacuous!
    let hostile_nat_le_def = admit_def(C_NAT_LE, 0, &|a| {
        let nat = ty_nat(a);
        let t = mk_c_true(a);
        mk_lam_many(a, &[(0, nat), (1, nat)], t)
    });
    // Noncanonical stubs for the remaining PR-35 dependencies with matching HOL types:
    let _ = admit_def(C_NAT_MUL, 0, &|a| {
        let nat = ty_nat(a);
        let z = mk_nat_zero(a);
        mk_lam_many(a, &[(0, nat), (1, nat)], z)
    });
    let _ = admit_def(C_NAT_POW, 0, &|a| {
        let nat = ty_nat(a);
        let z = mk_nat_zero(a);
        mk_lam_many(a, &[(0, nat), (1, nat)], z)
    });
    let _ = admit_def(C_LIST_LEN, 1, &|a| {
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let z = mk_nat_zero(a);
        mk_lam(a, 0, l0, z)
    });
    let _ = admit_def(C_COUNT, 1, &|a| {
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let l0 = ty_list(a, tv0);
        let z = mk_nat_zero(a);
        mk_lam_many(a, &[(0, pty), (1, l0)], z)
    });
    let _ = admit_def(C_FIN_RANGE, 0, &|a| {
        let nat = ty_nat(a);
        let nil_n = a.mk_const(archive_theories::nat_list::C_NIL, vec![nat]);
        mk_lam(a, 0, nat, nil_n)
    });
    let _ = admit_def(C_TRIAL_SPACE, 1, &|a| {
        let tv0 = a.ty_var(0);
        let nat = ty_nat(a);
        let l0 = ty_list(a, tv0);
        let ll0 = ty_list(a, l0);
        let nil_ll = a.mk_const(archive_theories::nat_list::C_NIL, vec![l0]);
        let _ = ll0;
        mk_lam_many(a, &[(0, l0), (1, nat)], nil_ll)
    });
    let _ = admit_def(C_ALL_PASS, 1, &|a| {
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let l0 = ty_list(a, tv0);
        let t = mk_c_true(a);
        mk_lam_many(a, &[(0, pty), (1, l0)], t)
    });
    let _ = admit_def(C_IS_PRIME, 0, &|a| {
        let nat = ty_nat(a);
        let t = mk_c_true(a);
        mk_lam(a, 0, nat, t)
    });
    let _ = admit_def(C_IS_MPOLY_DEG_LE, 0, &|a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let mpoly_ty = a.ty_fun(lnat, nat);
        let t = mk_c_true(a);
        mk_lam_many(a, &[(0, nat), (1, nat), (2, nat), (3, mpoly_ty)], t)
    });
    let _ = admit_def(C_EQUIV_MPOLY, 0, &|a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let mpoly_ty = a.ty_fun(lnat, nat);
        let t = mk_c_true(a);
        mk_lam_many(a, &[(0, nat), (1, nat), (2, mpoly_ty), (3, mpoly_ty)], t)
    });
    let _ = admit_def(C_MPOLY_CONST, 0, &|a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let z = mk_nat_zero(a);
        mk_lam_many(a, &[(0, nat), (1, nat), (2, lnat)], z)
    });

    // Define `C_PR_LE` with its EXACT canonical RHS (passes any naive 4-constant check!).
    let canon_pr_le_def = admit_def(C_PR_LE, 1, &|a| {
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let pty = a.ty_fun(tv0, b);
        let l0 = ty_list(a, tv0);
        let vev = a.mk_fvar(0, pty);
        let vsp = a.mk_fvar(1, l0);
        let vnum = a.mk_fvar(2, nat);
        let vden = a.mk_fvar(3, nat);
        let cnt = mk_count(a, tv0, vev, vsp);
        let sz = mk_list_len(a, tv0, vsp);
        let lhs = mk_nat_mul(a, cnt, vden);
        let rhs_mul = mk_nat_mul(a, vnum, sz);
        let body = mk_nat_le(a, lhs, rhs_mul);
        mk_lam_many(a, &[(0, pty), (1, l0), (2, nat), (3, nat)], body)
    });

    // Helper: prove `PR_LE ev sp en ed` vacuously from `canon_pr_le_def` + `hostile_nat_le_def`!
    // Then discharge arbitrary antecedents with `imp_intro` (via `C_IMP` unfold or `nl.logic`).
    let prove_vacuous_pr_le = |pb: &mut ProofBuilder<'_>,
                               ev: holw_core::hol::TermId,
                               sp: holw_core::hol::TermId,
                               en: holw_core::hol::TermId,
                               ed: holw_core::hol::TermId,
                               elem_ty: holw_core::hol::TypeId|
     -> u32 {
        let pr_def = pb.ref_thm(canon_pr_le_def);
        let pr_inst = pb.inst_type(pr_def, vec![(0, elem_ty)]);
        let r_ev = pb.refl(ev);
        let s1 = pb.mk_comb(pr_inst, r_ev);
        let abs1 = {
            let tv0 = elem_ty;
            let b = pb.arena_mut().ty_bool();
            let nat = ty_nat(pb.arena_mut());
            let pty = pb.arena_mut().ty_fun(tv0, b);
            let l0 = ty_list(pb.arena_mut(), tv0);
            let vev = pb.arena_mut().mk_fvar(0, pty);
            let vsp = pb.arena_mut().mk_fvar(1, l0);
            let vnum = pb.arena_mut().mk_fvar(2, nat);
            let vden = pb.arena_mut().mk_fvar(3, nat);
            let cnt = mk_count(pb.arena_mut(), tv0, vev, vsp);
            let sz = mk_list_len(pb.arena_mut(), tv0, vsp);
            let lhs = mk_nat_mul(pb.arena_mut(), cnt, vden);
            let rhs_mul = mk_nat_mul(pb.arena_mut(), vnum, sz);
            let body = mk_nat_le(pb.arena_mut(), lhs, rhs_mul);
            mk_lam_many(pb.arena_mut(), &[(0, pty), (1, l0), (2, nat), (3, nat)], body)
        };
        let b1 = pb.beta(abs1, ev);
        let s1 = pb.trans(s1, b1);
        let r_sp = pb.refl(sp);
        let s2 = pb.mk_comb(s1, r_sp);
        let abs2 = {
            let tv0 = elem_ty;
            let nat = ty_nat(pb.arena_mut());
            let l0 = ty_list(pb.arena_mut(), tv0);
            let vsp = pb.arena_mut().mk_fvar(1, l0);
            let vnum = pb.arena_mut().mk_fvar(2, nat);
            let vden = pb.arena_mut().mk_fvar(3, nat);
            let cnt = mk_count(pb.arena_mut(), tv0, ev, vsp);
            let sz = mk_list_len(pb.arena_mut(), tv0, vsp);
            let lhs = mk_nat_mul(pb.arena_mut(), cnt, vden);
            let rhs_mul = mk_nat_mul(pb.arena_mut(), vnum, sz);
            let body = mk_nat_le(pb.arena_mut(), lhs, rhs_mul);
            mk_lam_many(pb.arena_mut(), &[(1, l0), (2, nat), (3, nat)], body)
        };
        let b2 = pb.beta(abs2, sp);
        let s2 = pb.trans(s2, b2);
        let r_en = pb.refl(en);
        let s3 = pb.mk_comb(s2, r_en);
        let abs3 = {
            let tv0 = elem_ty;
            let nat = ty_nat(pb.arena_mut());
            let vnum = pb.arena_mut().mk_fvar(2, nat);
            let vden = pb.arena_mut().mk_fvar(3, nat);
            let cnt = mk_count(pb.arena_mut(), tv0, ev, sp);
            let sz = mk_list_len(pb.arena_mut(), tv0, sp);
            let lhs = mk_nat_mul(pb.arena_mut(), cnt, vden);
            let rhs_mul = mk_nat_mul(pb.arena_mut(), vnum, sz);
            let body = mk_nat_le(pb.arena_mut(), lhs, rhs_mul);
            mk_lam_many(pb.arena_mut(), &[(2, nat), (3, nat)], body)
        };
        let b3 = pb.beta(abs3, en);
        let s3 = pb.trans(s3, b3);
        let r_ed = pb.refl(ed);
        let s4 = pb.mk_comb(s3, r_ed);
        let abs4 = {
            let tv0 = elem_ty;
            let nat = ty_nat(pb.arena_mut());
            let vden = pb.arena_mut().mk_fvar(3, nat);
            let cnt = mk_count(pb.arena_mut(), tv0, ev, sp);
            let sz = mk_list_len(pb.arena_mut(), tv0, sp);
            let lhs = mk_nat_mul(pb.arena_mut(), cnt, vden);
            let rhs_mul = mk_nat_mul(pb.arena_mut(), en, sz);
            let body = mk_nat_le(pb.arena_mut(), lhs, rhs_mul);
            mk_lam(pb.arena_mut(), 3, nat, body)
        };
        let b4 = pb.beta(abs4, ed);
        let s4 = pb.trans(s4, b4);
        // Now unfold hostile `C_NAT_LE lhs rhs_mul = TRUE`:
        let (lhs, rhs_mul) = {
            let cnt = mk_count(pb.arena_mut(), elem_ty, ev, sp);
            let sz = mk_list_len(pb.arena_mut(), elem_ty, sp);
            (
                mk_nat_mul(pb.arena_mut(), cnt, ed),
                mk_nat_mul(pb.arena_mut(), en, sz),
            )
        };
        let le_def = pb.ref_thm(hostile_nat_le_def);
        let r_lhs = pb.refl(lhs);
        let l1 = pb.mk_comb(le_def, r_lhs);
        let le_abs1 = {
            let nat = ty_nat(pb.arena_mut());
            let t = mk_c_true(pb.arena_mut());
            mk_lam_many(pb.arena_mut(), &[(0, nat), (1, nat)], t)
        };
        let lb1 = pb.beta(le_abs1, lhs);
        let l1 = pb.trans(l1, lb1);
        let r_rm = pb.refl(rhs_mul);
        let l2 = pb.mk_comb(l1, r_rm);
        let le_abs2 = {
            let nat = ty_nat(pb.arena_mut());
            let t = mk_c_true(pb.arena_mut());
            mk_lam(pb.arena_mut(), 1, nat, t)
        };
        let lb2 = pb.beta(le_abs2, rhs_mul);
        let l2 = pb.trans(l2, lb2);
        let pr_eq_true = pb.trans(s4, l2);
        let b = pb.arena_mut().ty_bool();
        let pr_tm = mk_pr_le(pb.arena_mut(), elem_ty, ev, sp, en, ed);
        let true_eq_pr = pb.sym(pr_eq_true, pr_tm, b);
        let t_thm = pb.ref_thm(true_thm_hash);
        pb.eq_mp(true_eq_pr, t_thm)
    };

    // Helper: discharge `hyp -> concl` using canonical `nl.logic.imp_intro` (`P |- Q` => `|- P -> Q`):
    // Using `imp_intro_a`: given `|- Q` and arbitrary bool `P`, prove `|- P -> Q`:
    //   `C_IMP P Q` = `C_AND P Q = P`; under `P`, `C_AND P Q = Q = TRUE`? Simpler:
    //   use `nl.logic.disch_thm`? Wait: `deduct_antisym` proves `|- P -> Q` directly via `imp_def`:
    //   Actually, `archive_theories::logic::TheoryProof::disch` is already public! Use it via
    //   `admit_thm_prob` or inline `imp_intro` from `nl.logic`.
    let imp_intro_from_true = |pb: &mut ProofBuilder<'_>,
                               hyp_tm: holw_core::hol::TermId,
                               concl_step: u32,
                               concl_tm: holw_core::hol::TermId|
     -> u32 {
        let b = pb.arena_mut().ty_bool();
        let and_c = pb.arena_mut().mk_const0(holw_sdk::C_AND);
        let imp_c = pb.arena_mut().mk_const0(holw_sdk::C_IMP);
        let and_pq = mk_c_and(pb.arena_mut(), hyp_tm, concl_tm);
        // 1. `P |- AND P Q`
        let a_p = pb.assume(hyp_tm);
        let t_thm = pb.ref_thm(true_thm_hash);
        let t_eq_p = pb.deduct(t_thm, a_p);
        let t_eq_q = pb.deduct(t_thm, concl_step);
        let r_and = pb.refl(and_c);
        let eq_and1 = pb.mk_comb(r_and, t_eq_p);
        let eq_and = pb.mk_comb(eq_and1, t_eq_q);
        let and_tt = pb.ref_thm(nl.logic.and_t_t);
        let p_entails_and_pq = pb.eq_mp(eq_and, and_tt);
        // 2. `AND P Q |- P` via `and_elim_l` + `mp`
        let a_and = pb.assume(and_pq);
        let el = pb.ref_thm(nl.logic.and_elim_l);
        let el_i = pb.inst_term(el, vec![(0, b, hyp_tm), (1, b, concl_tm)]);
        let and_eq_t = pb.deduct(a_and, t_thm);
        let r_imp = pb.refl(imp_c);
        let imp_1 = pb.mk_comb(r_imp, and_eq_t);
        let r_hyp = pb.refl(hyp_tm);
        let imp_eq_a = pb.mk_comb(imp_1, r_hyp);
        let imp_t_p = pb.eq_mp(imp_eq_a, el_i);
        let imp_true = pb.ref_thm(nl.logic.prelude.refs.imp_true);
        let imp_true_p = pb.inst_term(imp_true, vec![(0, b, hyp_tm)]);
        let and_entails_p = pb.eq_mp(imp_true_p, imp_t_p);
        // 3. `|- (AND P Q = P)` => `|- C_IMP P Q`
        let eq = pb.deduct(p_entails_and_pq, and_entails_p);
        let imp_eq = pb.ref_thm(nl.logic.imp_eq);
        let imp_eq_i = pb.inst_term(imp_eq, vec![(0, b, hyp_tm), (1, b, concl_tm)]);
        pb.eq_mp(imp_eq_i, eq)
    };

    // 7a. Prove the EXACT Schwartz-Zippel amplified soundness theorem shape vacuously!
    let hostile_sz_snd = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let nat = ty_nat(pb.arena_mut());
        let lnat = ty_list(pb.arena_mut(), nat);
        let mpoly_ty = pb.arena_mut().ty_fun(lnat, nat);
        let vq = pb.arena_mut().mk_fvar(0, nat);
        let vm = pb.arena_mut().mk_fvar(1, nat);
        let vd = pb.arena_mut().mk_fvar(2, nat);
        let vp = pb.arena_mut().mk_fvar(3, mpoly_ty);
        let vq_poly = pb.arena_mut().mk_fvar(4, mpoly_ty);
        let vk = pb.arena_mut().mk_fvar(5, nat);
        let ven = pb.arena_mut().mk_fvar(6, nat);
        let ved = pb.arena_mut().mk_fvar(7, nat);

        let vv = pb.arena_mut().mk_fvar(8, lnat);
        let pv = pb.arena_mut().mk_app(vp, vv);
        let qv = pb.arena_mut().mk_app(vq_poly, vv);
        let eq_pq = pb.arena_mut().mk_eq_typed(nat, pv, qv);
        let ev_single = mk_lam(pb.arena_mut(), 8, lnat, eq_pq);
        let ap_c = pb.arena_mut().mk_const(C_ALL_PASS, vec![lnat]);
        let ev_all = pb.arena_mut().mk_app(ap_c, ev_single);
        let fr_q = mk_fin_range(pb.arena_mut(), vq);
        let ts_m = mk_trial_space(pb.arena_mut(), nat, fr_q, vm);
        let ts_k = mk_trial_space(pb.arena_mut(), lnat, ts_m, vk);
        let llnat = ty_list(pb.arena_mut(), lnat);

        let mut cur_step = prove_vacuous_pr_le(&mut pb, ev_all, ts_k, ven, ved, llnat);
        let mut cur_tm = mk_pr_le(pb.arena_mut(), llnat, ev_all, ts_k, ven, ved);

        let h_prime = mk_is_prime(pb.arena_mut(), vq);
        let h_deg_p = mk_is_mpoly_deg_le(pb.arena_mut(), vq, vm, vd, vp);
        let h_deg_q = mk_is_mpoly_deg_le(pb.arena_mut(), vq, vm, vd, vq_poly);
        let eq_mp = mk_equiv_mpoly(pb.arena_mut(), vq, vm, vp, vq_poly);
        let h_neq = mk_c_not(pb.arena_mut(), eq_mp);
        let dk = mk_nat_pow(pb.arena_mut(), vd, vk);
        let qk = mk_nat_pow(pb.arena_mut(), vq, vk);
        let dk_ed = mk_nat_mul(pb.arena_mut(), dk, ved);
        let en_qk = mk_nat_mul(pb.arena_mut(), ven, qk);
        let h_rat = mk_nat_le(pb.arena_mut(), dk_ed, en_qk);
        for hyp in [h_rat, h_neq, h_deg_q, h_deg_p, h_prime] {
            cur_step = imp_intro_from_true(&mut pb, hyp, cur_step, cur_tm);
            cur_tm = mk_c_imp(pb.arena_mut(), hyp, cur_tm);
        }
        let _ = cur_step;
        let holb = pb.encode_holb().expect("encode hostile sz soundness");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit hostile sz soundness")
            .thm_hash
    };

    // 7b. Prove the EXACT Schwartz-Zippel target-bound theorem for (0 == 0, q=65521, m=2, k=9, 2^-128),
    //     explicitly depending on `hostile_sz_snd` via `RefThm`!
    let hostile_sz_bnd = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let nat = ty_nat(pb.arena_mut());
        let lnat = ty_list(pb.arena_mut(), nat);
        let mpoly_ty = pb.arena_mut().ty_fun(lnat, nat);

        // Encode numerals in pure unary/SUC/ZERO (`C_NAT_BIT0`/`BIT1` not even needed — use simple
        // `SUC` for small nums and `NAT_POW` for 2^128; wait: 65521 in unary exceeds depth, so
        // define `C_NAT_BIT0`/`C_NAT_BIT1` canonically or use small prime `q = 251, k = 17`!).
        let q_val = 251u64;
        let m_val = 2u64;
        let d_val = 1u64;
        let k_val = 17u64; // 251^17 > 2^135 > 2^128!
        let mk_unary = |a: &mut HolArena, n: u64| {
            let mut t = mk_nat_zero(a);
            for _ in 0..n {
                t = mk_nat_suc(a, t);
            }
            t
        };
        let tq = mk_unary(pb.arena_mut(), q_val);
        let tm_n = mk_unary(pb.arena_mut(), m_val);
        let td = mk_unary(pb.arena_mut(), d_val);
        let tk = mk_unary(pb.arena_mut(), k_val);
        let t0 = mk_nat_zero(pb.arena_mut());
        let t1 = mk_nat_suc(pb.arena_mut(), t0);
        let t2 = mk_nat_suc(pb.arena_mut(), t1);
        let t128 = mk_unary(pb.arena_mut(), 128);
        let t_pow2_128 = mk_nat_pow(pb.arena_mut(), t2, t128);
        let tp_poly = mk_mpoly_const(pb.arena_mut(), tq, t0);
        let tq_poly = mk_mpoly_const(pb.arena_mut(), tq, t0);

        let vv = pb.arena_mut().mk_fvar(8, lnat);
        let pv = pb.arena_mut().mk_app(tp_poly, vv);
        let qv = pb.arena_mut().mk_app(tq_poly, vv);
        let eq_pq = pb.arena_mut().mk_eq_typed(nat, pv, qv);
        let ev_single = mk_lam(pb.arena_mut(), 8, lnat, eq_pq);
        let ap_c = pb.arena_mut().mk_const(C_ALL_PASS, vec![lnat]);
        let ev_all = pb.arena_mut().mk_app(ap_c, ev_single);
        let fr_q = mk_fin_range(pb.arena_mut(), tq);
        let ts_m = mk_trial_space(pb.arena_mut(), nat, fr_q, tm_n);
        let ts_k = mk_trial_space(pb.arena_mut(), lnat, ts_m, tk);
        let llnat = ty_list(pb.arena_mut(), lnat);

        // Reference `hostile_sz_snd` so `thm_depends_on(core, bnd, snd)` is TRUE!
        let _snd_ref = pb.ref_thm(hostile_sz_snd);
        let _ = (td, mpoly_ty);
        let pr_step = prove_vacuous_pr_le(&mut pb, ev_all, ts_k, t1, t_pow2_128, llnat);
        let pr_tm = mk_pr_le(pb.arena_mut(), llnat, ev_all, ts_k, t1, t_pow2_128);
        let eq_mp2 = mk_equiv_mpoly(pb.arena_mut(), tq, tm_n, tp_poly, tq_poly);
        let h_neq = mk_c_not(pb.arena_mut(), eq_mp2);
        let bnd_step = imp_intro_from_true(&mut pb, h_neq, pr_step, pr_tm);
        // Ensure `hostile_sz_snd` stays in `used_thms` via `deduct` + `eq_mp`:
        let b = pb.arena_mut().ty_bool();
        let bnd_tm = mk_c_imp(pb.arena_mut(), h_neq, pr_tm);
        let t_thm = pb.ref_thm(true_thm_hash);
        let bnd_eq_t = pb.deduct(bnd_step, t_thm);
        let snd_eq_t = pb.deduct(_snd_ref, t_thm);
        let t_eq_bnd = pb.sym(bnd_eq_t, bnd_tm, b);
        let snd_eq_bnd = pb.trans(snd_eq_t, t_eq_bnd);
        let _final = pb.eq_mp(snd_eq_bnd, _snd_ref);
        let holb = pb.encode_holb().expect("encode hostile sz bound");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit hostile sz bound")
            .thm_hash
    };

    // Pair with the REAL canonical PR-35 SZ checker Wasm evaluated on exact matching `(0 == 0)`!
    let chal = sha256(b"nc7_hostile_hol_defs_challenge");
    let sz_wasm = pr35_checkers::emit_schwartz_zippel_checker_wasm().unwrap();
    let sz_chk = core.put_wasm(&sz_wasm).expect("put canonical sz wasm");
    let chals = derive_sz_challenges_from_digest(&chal, 251, 2, 17);
    let rpn0 = vec![pr35_checkers::RpnOp::Const(0)];
    let sz_inp = pr35_checkers::encode_sz_input(251, 2, &rpn0, &rpn0, &chals);
    let (v_ok, fuel_ok) =
        pr35_checkers::run_probabilistic_checker_wasm(&sz_wasm, &sz_inp, 500_000).unwrap();
    assert_eq!(v_ok, 1);
    let sz_eval_thm = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        let _ = pb.wasm_eval(sz_chk, sz_inp, fuel_ok);
        core.admit(&pb.encode_holb().unwrap(), Relationship::Theorem)
            .unwrap()
            .thm_hash
    };

    // ALL three entry points MUST reject because `C_NAT_LE` (and other PR-35 transitive defs)
    // do not match the canonical PR-35 HOL-W definition closure!
    let err_direct = verify_probabilistic_checker_binding(
        &core,
        ProbabilisticCheckerKind::SchwartzZippel,
        sz_chk,
        hostile_sz_snd,
        hostile_sz_bnd,
        sz_eval_thm,
        &chal,
        128,
    )
    .unwrap_err();
    assert!(
        matches!(err_direct, RiskLedgerError::ChallengeBindingMismatch(_)),
        "hostile C_NAT_LE=TRUE must be rejected by verify_probabilistic_checker_binding, got {err_direct:?}"
    );
    let err_claim = verify_probabilistic_claim_binding(
        &core,
        sz_chk,
        hostile_sz_snd,
        hostile_sz_bnd,
        sz_eval_thm,
        &chal,
        128,
    )
    .unwrap_err();
    assert!(
        matches!(err_claim, RiskLedgerError::ChallengeBindingMismatch(_)),
        "hostile C_NAT_LE=TRUE must be rejected by verify_probabilistic_claim_binding, got {err_claim:?}"
    );
    let cand_hash = core.put_wasm(&emit_inc_worker_wasm(0)).expect("put cand");
    let hostile_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        hostile_sz_snd,
        hostile_sz_bnd,
        sz_eval_thm,
        sz_chk,
        chal,
        "hostile_nat_le_true".to_owned(),
    )
    .unwrap();
    assert!(
        hostile_ob.verify(&core).is_err(),
        "Obligation::verify must reject hostile noncanonical C_NAT_LE=TRUE HOL definitions"
    );
}

#[test]
fn pr36_negative_control_8_rejects_trapping_divzero_and_unbound_candidate_with_valid_sz_proof() {
    let mut core = Core::in_memory();
    let _ = admit_switch_gate_base(&mut core).expect("admit switch gate base");
    let prob_th = admit_probability_theories(&mut core).expect("admit PR-35 theories");

    let cases = [(0u32, 1u32), (1u32, 2u32)];
    let spec_hash = admit_io_table_spec(&mut core, TEST_SPEC_CONST_ID, &cases);
    let (inc_hash, _) = admit_io_table_implements(
        &mut core,
        TEST_SPEC_CONST_ID,
        spec_hash,
        &emit_inc_worker_wasm(4),
        &cases,
        64,
    );
    let pol_hash = core.put_wasm(&dummy_wasm(77)).expect("put policy");

    let divzero_wasm = {
        let mut wb = WasmBuilder::with_export("check");
        wb.i32_const(1).i32_const(0).i32_div_s();
        wb.finish_verified().expect("valid divzero wasm")
    };
    let divzero_hash = core.put_wasm(&divzero_wasm).expect("put divzero wasm");
    let unbound_hash = core
        .put_wasm(&emit_inc_worker_wasm(0))
        .expect("put unbound wasm");

    let policy =
        RiskPolicySpec::new(1_000_000, DyadicRisk::from_neg_log2(128), 10_000, 128).unwrap();
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 20_000_000);
    let mut act = Activator::new(snap0, vec![1])
        .with_risk_policy(policy)
        .unwrap();

    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        TEST_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        64,
        64,
    )
    .unwrap();
    act.cold_install(
        &mut core,
        "nc8_cold_inc".to_owned(),
        inc_hash,
        MigrationProofStatus::NotRequired,
        &cold_ob,
    )
    .expect("cold install");

    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    let mut ent = ScriptedHostEntropy::from_host_salt(b"nc8_divzero_binding", 4);

    for (label, cand_hash, expected_substr) in [
        ("divzero_trap", divzero_hash, "trapped"),
        ("unbound_cand", unbound_hash, "no admitted"),
    ] {
        let commit = act.commit_candidate(&core, cand_hash).expect("commit cand");
        let receipt = act.draw_host_challenge(&commit, &mut ent).expect("draw chal");
        let (snd, bnd, eval, chk_wasm) =
            prove_real_pr35_sz_bound_to_challenge(&mut core, &prob_th, &receipt.challenge_digest, 128);
        let ob = Obligation::for_probabilistic_bound(
            "inc_worker".to_owned(),
            128,
            WasmAbi::Narrow,
            cand_hash,
            64,
            64,
            snd,
            bnd,
            eval,
            chk_wasm,
            receipt.challenge_digest,
            label.to_owned(),
        )
        .unwrap();
        assert!(
            ob.verify(&core).is_err(),
            "{label}: Obligation::verify must reject candidate without valid non-trapping binding"
        );

        let ev = ProbabilisticPromotionEvidence {
            checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
            max_eps_neg_log2: 128,
            blast_radius: 100,
            soundness_thm_hash: snd,
            target_bound_thm_hash: bnd,
            wasm_eval_thm_hash: eval,
            checker_wasm_hash: chk_wasm,
            challenge_receipt: receipt,
        };
        act.sync_observation(&core, 0, act.snapshot().remaining_horizon);
        let snap = act.snapshot().clone();
        let patch = ActivationPatch {
            candidate_module_hash: cand_hash,
            label: format!("nc8_{label}"),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out = rollout.evaluate(&deploy, &snap);
        let cert = SwitchCertificate::issue_with_obligation(&snap, &patch, &out, &ob).unwrap();

        let scores_before = core.scores().unwrap().len();
        let err = act
            .activate_probabilistic(
                &mut core, &deploy, &rollout, &patch, &cert, &ob, &ev, None, None,
            )
            .expect_err(&format!("{label}: activate_probabilistic must reject"));
        assert!(
            matches!(
                err,
                ActivationError::RiskLedger(RiskLedgerError::ChallengeBindingMismatch(ref m))
                    if m.contains(expected_substr)
            ),
            "{label}: expected ChallengeBindingMismatch containing `{expected_substr}`, got {err:?}"
        );
        assert_eq!(act.active_module_hash(), inc_hash);
        assert_eq!(core.scores().unwrap().len(), scores_before);
        assert_eq!(act.risk_ledger().unwrap().cumulative_risk, DyadicRisk::zero());
    }
}
