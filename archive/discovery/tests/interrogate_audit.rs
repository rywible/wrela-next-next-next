//! Adversarial audit repro tests for `/interrogate`.
//! Lives strictly inside this isolated worktree.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::policy::{
    held_out_benchmark_suite, run_policy_on_suite, seed_pr31_archive_core, DiscoveryUtilitySpec,
};
use archive_policy::activate::{
    verify_activation_audit_log, verify_checker_registration_audit_log, ActivationPatch,
    ActivationSnapshot, Activator, ContinuationRollout, CoreAdmitObligation, MigrationProofStatus,
    PatchKind, RolloutDeployment, SwitchCertificate,
};
use archive_policy::{
    default_calibrated_band_for, derive_sz_challenges_from_digest,
    emit_static_discovery_policy_wasm, score_module_bytes, CostModel, DiscoveryPolicyParams,
    DyadicRisk, GrammarFamilyPriority, Obligation, OsHostEntropy, ProbabilisticCheckerKind,
    ProbabilisticPromotionEvidence, RiskPolicySpec, WasmAbi,
};
use archive_prelude::admit_prelude;
use archive_provers::composite::poly34_checker::{
    build_checker_vm_input, emit_k1_poly34_checker_wasm, emit_k2_schedule_checker_wasm,
    encode_poly34_cert, run_checker_wasm, K1_POLY34_DEFAULT_FUEL, K2Schedule,
    K2_POLY34_DEFAULT_FUEL,
};
use archive_provers::composite::{
    admit_poly34_with_fallback, build_poly34_wchk, generate_poly34_benchmark_corpus,
    poly34_claim_bytes_and_hash, register_k1_poly34_checker, register_k2_poly34_checker,
    Poly34Expr,
};
use archive_provers::{prove_schwartz_zippel_certified, MPolyExpr};
use archive_theories::detvm_k2::admit_k2_unconditional_soundness;
use archive_theories::detvm_sem::{
    admit_detvm_sem, mk_c_app2, mk_u32, register_detvm_sem_sigs, DetVmSemHashes,
};
use archive_theories::detvm_step::SymCtx;
use archive_theories::godel_switch::admit_switch_gate_base;
use archive_theories::logic::{mk_app3, mk_forall_many, mk_lam, TheoryArena, TheoryProof};
use archive_theories::probability::admit_probability_theories;
use archive_theories::prov_holw::{
    admit_checker_eval_rollout_switch_dominance, admit_prov_holw, mk_bytes_len,
    mk_checker_sound_app, mk_detvm_accepts_app, mk_prov_holw_app, mk_u32_le, C_IS_HOLW_RULE_REP,
    HOLW_REFL_WITNESS_BYTES,
};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    HolArena, TermId, TermKind, CONST_EVAL_WASM, CONST_PACK_WCHK_INPUT, CONST_WASM_IS_OK,
    CONST_WASM_STEP,
};
use holw_core::holb::{encode_term_canonical, encode_wchk, hash_thm_concl};
use holw_core::relation::Relationship;
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use holw_core::wasm_axioms::BlockAluOp;
use holw_sdk::{
    mk_c_and, mk_c_imp, mk_conj_list, mk_eval_eq_term, mk_le32_input, ProofBuilder, WasmBuilder,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_interrogate_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).expect("mkdir");
    d
}

/// Emits a valid 1-page DetWasm module `check(total_len: i32) -> i32` that returns `1`
/// ONLY when `total_len == 40 && mem32[32] == 1 && mem32[36] == 0`, and `0` otherwise.
///
/// Since `Core`'s `pack_wchk_input_into` ALWAYS sets `total_len = 40 + claim_len + cert_len`,
/// `mem32[32] = claim_len`, and `mem32[36] = cert_len`, it is mathematically IMPOSSIBLE for
/// any `WCHK` envelope to satisfy `40 == 40 + 1 + 0`. Therefore this checker rejects 100%
/// of all `WCHK` proofs in existence while still passing `verify_soundness_thm` unconditionally!
fn emit_always_reject_wchk_wasm() -> Vec<u8> {
    let mut body = Vec::new();
    // 0 extra locals
    body.push(0x00);
    // (local.get 0 != 40) | (i32.load(32) != 1) | (i32.load(36) != 0)
    body.extend_from_slice(&[
        0x20, 0x00, // local.get 0
        0x41, 0x28, // i32.const 40
        0x47,       // i32.ne
        0x41, 0x20, // i32.const 32
        0x28, 0x00, 0x00, // i32.load align=0 offset=0
        0x41, 0x01, // i32.const 1
        0x47,       // i32.ne
        0x72,       // i32.or
        0x41, 0x24, // i32.const 36
        0x28, 0x00, 0x00, // i32.load align=0 offset=0
        0x41, 0x00, // i32.const 0
        0x47,       // i32.ne
        0x72,       // i32.or
        0x04, 0x40, // if (void)
        0x41, 0x00, //   i32.const 0
        0x0f,       //   return
        0x0b,       // end
        0x41, 0x01, // i32.const 1
        0x0b,       // end func
    ]);

    let mut out = b"\0asm\x01\0\0\0".to_vec();
    // Section 1 (Type): 1 type: (i32) -> (i32)
    out.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
    // Section 3 (Function): 1 func of type 0
    out.extend_from_slice(&[3, 2, 1, 0]);
    // Section 5 (Memory): 1 memory, min=1 page
    out.extend_from_slice(&[5, 3, 1, 0x00, 1]);
    // Section 7 (Export): "check" -> func 0
    out.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
    // Section 10 (Code): 1 body
    let sec10_len = 1 + 1 + body.len();
    out.push(10);
    out.push(sec10_len as u8);
    out.push(1);
    out.push(body.len() as u8);
    out.extend_from_slice(&body);
    parse_det_wasm(&out).expect("valid always-reject checker wasm");
    out
}

/// Proves `C_CHECKER_SOUND (HashLit k_hash) /\ WasmEval(..., 1) /\ WasmEval(..., OutOfFuel)`
/// 100% UNCONDITIONALLY using only `ProofOp::WasmStepRefl` and `ALLOWED_FOUNDATIONAL_AXIOMS`.
fn prove_always_reject_unconditional_soundness(
    core: &mut Core,
    sem: &DetVmSemHashes,
    k_hash: Hash,
    k_wasm: &[u8],
    forged_accept_input: &[u8],
) -> Hash {
    let k_mod = parse_det_wasm(k_wasm).expect("parse k_wasm");

    let mut a = TheoryArena::new();
    register_detvm_sem_sigs(&mut a);
    let (tb, tu32, tu64, th, b) = (a.ty_bytes(), a.ty_u32(), a.ty_u64(), a.ty_hash(), a.ty_bool());
    let h_lit = a.intern_term(TermKind::HashLit(k_hash));
    let (vpi, vphi, vfuel) = (a.mk_fvar(0, tb), a.mk_fvar(1, tb), a.mk_fvar(2, tu64));
    let inp_t = mk_c_app2(&mut a, CONST_PACK_WCHK_INPUT, vpi, vphi);
    let _len_inp = mk_bytes_len(&mut a, inp_t);
    let u40 = mk_u32(&mut a, 40);
    let u24576 = mk_u32(&mut a, 24_576);

    let detvm_acc_unf_c = {
        let (ik, ipi, iphi, if_) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let lhs = mk_detvm_accepts_app(&mut a, ik, ipi, iphi, if_);
        let pk = mk_c_app2(&mut a, CONST_PACK_WCHK_INPUT, ipi, iphi);
        let ev_c = a.mk_const0(CONST_EVAL_WASM);
        let ev = mk_app3(&mut a, ev_c, ik, pk, if_);
        let ok1 = a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let ty_out = a.ty_outcome();
        let eq1 = a.mk_eq_typed(ty_out, ev, ok1);
        let is_ok_c = a.mk_const0(CONST_WASM_IS_OK);
        let is_ok = a.mk_app(is_ok_c, ev);
        let rhs = mk_c_and(&mut a, eq1, is_ok);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let cs_unf_c = {
        let (ik, ipi, iphi, if_) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let lhs = mk_checker_sound_app(&mut a, ik);
        let acc = mk_detvm_accepts_app(&mut a, ik, ipi, iphi, if_);
        let pr = mk_prov_holw_app(&mut a, iphi);
        let imp = mk_c_imp(&mut a, acc, pr);
        let rhs = mk_forall_many(&mut a, &[(1, tb), (2, tb), (3, tu64)], imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let acc_hyp_t = mk_detvm_accepts_app(&mut a, h_lit, vpi, vphi, vfuel);
    let prov_goal_t = mk_prov_holw_app(&mut a, vphi);

    let mut tp = TheoryProof::new(&mut a);
    let mut ctx = SymCtx::new(&mut tp, *sem, &k_mod, k_hash, 0).expect("SymCtx");
    let r_acc_u = tp.ref_thm_concl(sem.prov.detvm_accepts_unfold, detvm_acc_unf_c);
    let r_cs_u = tp.ref_thm_concl(sem.prov.checker_sound_unfold, cs_unf_c);

    let a_acc = tp.assume(acc_hyp_t);
    let u_acc = tp.inst_term(
        r_acc_u,
        vec![(0, th, h_lit), (1, tb, vpi), (2, tb, vphi), (3, tu64, vfuel)],
    );
    let acc_both = tp.eq_mp(u_acc, a_acc);
    let eval_eq_ok1 = tp.conj_l(&ctx.pl.logic, acc_both);

    let (st0, h_m8) = ctx.step_init_sound(&mut tp, &k_mod, inp_t, vfuel, eval_eq_ok1);
    let s0 = st0.s_var;

    let prov_phi = ctx.step_guard_cps(&mut tp, &st0, prov_goal_t, |ctx, tp, _st1, g_eq0| {
        let leaves = ctx.split_or_zero(tp, g_eq0);
        // leaves[0]: (len_inp != 40) = 0 -> len_inp = 40
        // leaves[1]: (MEM32 s0 32 != 1) = 0 -> MEM32 s0 32 = 1
        // leaves[2]: (MEM32 s0 36 != 0) = 0 -> MEM32 s0 36 = 0
        let eq_len_40 = ctx.cmp_eq0_to_fact(tp, leaves[0]);
        let eq_m32_1 = ctx.cmp_eq0_to_fact(tp, leaves[1]);
        let eq_m36_0 = ctx.cmp_eq0_to_fact(tp, leaves[2]);

        let eq_40_len = tp.sym(eq_len_40);
        // 40 <=u len_inp
        let le_40_40 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 40, 40);
        let ge_40_len = {
            let rctx = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(30, tu32);
                let p = mk_u32_le(a, u40, x);
                mk_lam(a, 30, tu32, p)
            };
            let rw = tp.rewrite_ctx(rctx, eq_40_len);
            tp.eq_mp(rw, le_40_40)
        };
        // len_inp <=u 24576
        let le_40_24 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 40, 24_576);
        let len_le_24 = {
            let lctx = {
                let a = tp.arena_mut();
                let x = a.mk_fvar(30, tu32);
                let p = mk_u32_le(a, x, u24576);
                mk_lam(a, 30, tu32, p)
            };
            let rw = tp.rewrite_ctx(lctx, eq_40_len);
            tp.eq_mp(rw, le_40_24)
        };

        // PackWchkInputLayout gives:
        //   eq_len_sum: len_inp = (40 + len_phi) + len_pi
        //   mem32_32:   MEM32 s0 32 = len_phi
        //   mem32_36:   MEM32 s0 36 = len_pi
        let (eq_len_sum, mem32_32, mem32_36) =
            ctx.prove_pack_hdr_words(tp, vpi, vphi, s0, ge_40_len, len_le_24, h_m8);
        let mem32_32_s = tp.sym(mem32_32);
        let len_phi_eq_1 = tp.trans(mem32_32_s, eq_m32_1);
        let mem32_36_s = tp.sym(mem32_36);
        let len_pi_eq_0 = tp.trans(mem32_36_s, eq_m36_0);

        // (40 + len_phi) + len_pi = (40 + 1) + 0 = 41
        let add_head = {
            let a = tp.arena_mut();
            let sc = a.mk_const0(CONST_WASM_STEP);
            let op = mk_u32(a, u32::from(BlockAluOp::I32Add.opcode_byte()));
            a.mk_app(sc, op)
        };
        let r40 = tp.refl(u40);
        let eq_40_phi = tp.app2_eq(add_head, r40, len_phi_eq_1);
        let ev_40_1 = ctx.alu_eval(tp, BlockAluOp::I32Add, 40, 1);
        let eq_inner_41 = tp.trans(eq_40_phi, ev_40_1);
        let eq_outer = tp.app2_eq(add_head, eq_inner_41, len_pi_eq_0);
        let ev_41_0 = ctx.alu_eval(tp, BlockAluOp::I32Add, 41, 0);
        let eq_sum_41 = tp.trans(eq_outer, ev_41_0);

        // 40 = len_inp = (40 + len_phi) + len_pi = 41 -> contradiction!
        let eq_40_41 = tp.trans_chain(&[eq_40_len, eq_len_sum, eq_sum_41]);
        let neq_40_41 = ctx.lit_neq(tp, 40, 41);
        ctx.pl.p_exfalso(tp, neq_40_41, eq_40_41, prov_goal_t)
    });

    let lg = ctx.pl.logic;
    let imp_sound = tp.disch(&lg, acc_hyp_t, prov_phi);
    let fa_sound = tp.forall_intro_many(&lg, &[(0, tb), (1, tb), (2, tu64)], imp_sound);
    let u_cs = tp.inst_term(r_cs_u, vec![(0, th, h_lit)]);
    let checker_sound = tp.eq_mp_rev(u_cs, fa_sound);

    let mk_ev_concl = |tp: &mut TheoryProof<'_>, inp: &[u8], fuel: u64, out: VmOutcome| -> TermId {
        let a = tp.arena_mut();
        let ev_c = a.mk_const0(CONST_EVAL_WASM);
        let ib = a.intern_bytes(inp);
        let ft = a.intern_term(TermKind::U64Lit(fuel));
        let lhs = mk_app3(a, ev_c, h_lit, ib, ft);
        let rhs = a.intern_term(TermKind::OutcomeLit(out));
        a.mk_eq_typed(a.ty_outcome(), lhs, rhs)
    };
    let c_acc = mk_ev_concl(
        &mut tp,
        forged_accept_input,
        10_000,
        VmOutcome::Ok(Some(Val::I32(1))),
    );
    let w_acc = tp.wasm_eval(k_hash, forged_accept_input.to_vec(), 10_000, c_acc);
    let c_oof = mk_ev_concl(
        &mut tp,
        forged_accept_input,
        0,
        VmOutcome::Trap(Trap::OutOfFuel),
    );
    let w_oof = tp.wasm_eval(k_hash, forged_accept_input.to_vec(), 0, c_oof);

    let j1 = tp.conj(&lg, w_acc, w_oof);
    let _full = tp.conj(&lg, checker_sound, j1);
    core.admit(&tp.encode_holb().expect("holb"), Relationship::Theorem)
        .expect("admit always-reject soundness")
        .thm_hash
}

fn emit_inc_worker_wasm(pad_nops: usize) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.local_get(0);
    for _ in 0..pad_nops {
        wb.i32_const(0).i32_add();
    }
    wb.i32_const(1).i32_add();
    wb.finish_narrow_verified().expect("valid narrow wasm")
}

fn emit_always_trapping_divbyzero_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.i32_const(1).i32_const(0).i32_div_u();
    wb.finish_narrow_verified().expect("valid narrow wasm")
}

fn dummy_const_wasm(v: i32) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.i32_const(v);
    wb.finish_narrow_verified().expect("valid narrow wasm")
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
            let (mut acc_step, mut acc_tm) = iter.next().expect("cases");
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

fn build_io_table_refines_holb(
    core: &mut Core,
    spec_const_id: u32,
    old_mod: Hash,
    old_fuel: u64,
    old_impl_thm: Hash,
    new_mod: Hash,
    new_fuel: u64,
    new_impl_thm: Hash,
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
    let _ = pb.conj(s_old, p_old, s_new, p_new, truth_step, and_def_step);
    pb.encode_holb().expect("encode refines holb")
}

// ============================================================================
// EXPLOIT 1A: Always-Rejecting Checker Registered Unconditionally via Fabricated Switch
// ============================================================================

#[test]
fn exploit_1a_always_rejecting_checker_registered_unconditionally_via_fabricated_switch() {
    let dir = fresh_dir("exploit_1a_always_reject");
    let mut core = Core::open(&dir).expect("open cas");
    let prov = admit_prov_holw(&mut core).expect("admit prov_holw");
    let sem = admit_detvm_sem(&mut core, &prov).expect("admit detvm_sem");

    let k_wasm = emit_always_reject_wchk_wasm();
    let k_hash = core.put_wasm(&k_wasm).expect("put always-reject wasm");

    // Raw 40-byte non-WCHK witness: claim_len=1, cert_len=0, total_len=40 (impossible for pack_wchk_input!)
    let mut forged_accept_input = vec![0u8; 40];
    forged_accept_input[32..36].copy_from_slice(&1u32.to_le_bytes());
    forged_accept_input[36..40].copy_from_slice(&0u32.to_le_bytes());
    let (raw_out, raw_fuel) = run_checker_wasm(&k_wasm, &forged_accept_input, 10_000).unwrap();
    assert_eq!(raw_out, VmOutcome::Ok(Some(Val::I32(1))));

    let sound_thm = prove_always_reject_unconditional_soundness(
        &mut core,
        &sem,
        k_hash,
        &k_wasm,
        &forged_accept_input,
    );

    // Completely fabricated rollout numbers: claim candidate costs 1 vs parent 999,999!
    let (switch_thm, _) = admit_checker_eval_rollout_switch_dominance(
        &mut core, k_hash, [0; 32], 10_000, 10, 25, 4, 1, 4, 999_999, 1,
    )
    .expect("admit fabricated switch dominance");

    let snap = ActivationSnapshot::new([0u8; 32], [0u8; 32], 0, 10_000, core.entries().len(), [0u8; 32]);
    let mut activator = Activator::new(snap, vec![1]);
    let audit = activator
        .authorize_and_register_checker(
            &mut core,
            "k_always_reject_exploit",
            k_hash,
            sound_thm,
            switch_thm,
            0,
        )
        .expect("ALWAYS-REJECTING CHECKER REGISTERED UNCONDITIONALLY!");
    assert_eq!(audit.checker_id, 1);
    assert!(core.conditional_checker_bridges().is_empty());

    // Prove K_always_reject rejects valid C_POLY34_AGREES AND valid TRUE under Core::admit_with_checker!
    let p = Poly34Expr::horner(&[1, 2, 3]);
    let q = Poly34Expr::split_horner_sum(&[1, 2, 3], 7);
    let (wchk_poly, _) = build_poly34_wchk(1, 50_000, &p, &q).unwrap();
    let err_poly = core.admit_with_checker(&wchk_poly, Relationship::Theorem).unwrap_err();
    assert!(matches!(err_poly, CoreError::CheckerRejected { checker_id: 1, code: 0 }));

    let mut fa = HolArena::new();
    let tr = fa.mk_true();
    let wchk_true = encode_wchk(&fa, 1, 50_000, tr, &[], &[], &[]).unwrap();
    let err_true = core.admit_with_checker(&wchk_true, Relationship::Theorem).unwrap_err();
    assert!(matches!(err_true, CoreError::CheckerRejected { checker_id: 1, code: 0 }));

    // Genesis replay + audit log verification BOTH SUCCEED with conditional_bridges=0!
    let replayed = Core::replay(&dir).expect("genesis replay SUCCEEDS for always-rejecting checker!");
    assert_eq!(replayed.checker_registry().len(), 2);
    assert!(replayed.conditional_checker_bridges().is_empty());
    let audits = verify_checker_registration_audit_log(&replayed).expect("audit log verifies!");
    assert_eq!(audits.len(), 1);

    println!(
        "EXPLOIT_1A_PROVED: registered always-rejecting checker_id={} hash={} ({} B, raw_witness_fuel={})",
        audit.checker_id,
        to_hex(&k_hash),
        k_wasm.len(),
        raw_fuel
    );
    println!("  WCHK valid poly34 verdict: {err_poly}");
    println!("  WCHK valid TRUE verdict:   {err_true}");
    println!(
        "  Core::replay from genesis: OK ({} entries, {} wasm modules, conditional_bridges={})",
        replayed.entries().len(),
        replayed.wasm_count(),
        replayed.conditional_checker_bridges().len()
    );
    println!("  CAS_DIR={}", dir.display());
    if std::env::var_os("KEEP_EXPLOIT_1A_CAS").is_none() {
        let _ = fs::remove_dir_all(&dir);
    }
}

// ============================================================================
// EXPLOIT 1B: Strictly Slower Checker K_3 Registered Over Faster K_2 via Fabricated Switch
// ============================================================================

#[test]
fn exploit_1b_strictly_slower_checker_k3_registered_over_faster_k2_via_fabricated_switch() {
    let dir = fresh_dir("exploit_1b_slower_k3");
    let mut core = Core::open(&dir).expect("open cas");
    let prov = admit_prov_holw(&mut core).expect("admit prov_holw");

    // Register K_1 and K_2 (RpnTeeCacheAddress)
    let k1 = register_k1_poly34_checker(&mut core, &prov).expect("register K_1");
    let corpus = generate_poly34_benchmark_corpus(4, 9);
    let (p0, q0) = &corpus[0];
    let k1_wit = admit_poly34_with_fallback(&mut core, &prov, 1, K1_POLY34_DEFAULT_FUEL, p0, q0)
        .expect("k1 witness");
    let k2 = register_k2_poly34_checker(&mut core, &prov, &k1, k1_wit.entry.thm_hash, p0, q0)
        .expect("register K_2");
    assert_eq!(k2.checker_id, 2);

    // Measure true training fuel of K_2 vs strictly SLOWER K_3 = RpnCacheAddress
    let measure = |wasm: &[u8]| -> u64 {
        corpus
            .iter()
            .map(|(p, q)| {
                let (cb, ch) = poly34_claim_bytes_and_hash(p, q).unwrap();
                let inp = build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&p.eval_34_probes()));
                let (out, used) = run_checker_wasm(wasm, &inp, K2_POLY34_DEFAULT_FUEL).unwrap();
                assert_eq!(out, VmOutcome::Ok(Some(Val::I32(1))));
                used
            })
            .sum()
    };
    let k1_wasm = emit_k1_poly34_checker_wasm().unwrap();
    let k2_wasm = emit_k2_schedule_checker_wasm(K2Schedule::RpnTeeCacheAddress).unwrap();
    let k3_slower_wasm = emit_k2_schedule_checker_wasm(K2Schedule::RpnCacheAddress).unwrap();
    let k1_fuel = measure(&k1_wasm);
    let k2_fuel = measure(&k2_wasm);
    let k3_fuel = measure(&k3_slower_wasm);
    assert!(
        k3_fuel > k2_fuel,
        "K_3 ({k3_fuel}) must be STRICTLY SLOWER than K_2 ({k2_fuel})"
    );

    // Admit K_2 witness, prove K_3 soundness unconditionally, then FABRICATE switch dominance!
    let (p1, q1) = &corpus[1];
    let k2_wit = admit_poly34_with_fallback(&mut core, &prov, 2, K2_POLY34_DEFAULT_FUEL, p1, q1)
        .expect("k2 witness");
    let k3_hash = core.put_wasm(&k3_slower_wasm).expect("put K_3");

    let (cb, ch) = poly34_claim_bytes_and_hash(p0, q0).unwrap();
    let cert = encode_poly34_cert(&p0.eval_34_probes());
    let valid_in = build_checker_vm_input(&ch, &cb, &cert);
    let mut bad = p0.eval_34_probes();
    bad[0] ^= 1;
    let reject_in = build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&bad));
    let mut fa = HolArena::new();
    let tr = fa.mk_true();
    let fb_in = build_checker_vm_input(
        &hash_thm_concl(&fa, tr).unwrap(),
        &encode_term_canonical(&fa, tr).unwrap(),
        &cert,
    );
    let sem = archive_theories::detvm_sem::admit_detvm_sem(&mut core, &prov).expect("detvm_sem");
    let k3_sound = admit_k2_unconditional_soundness(
        &mut core,
        &sem,
        &k3_slower_wasm,
        k2_wit.entry.thm_hash,
        [&valid_in, &reject_in, &fb_in],
        K2_POLY34_DEFAULT_FUEL,
    )
    .expect("k3 soundness");

    // FABRICATED numbers: claim K_3 costs 1 while K_2 costs 999,999!
    let (k3_switch, _) = admit_checker_eval_rollout_switch_dominance(
        &mut core, k3_hash, k2.checker_hash, 10_000, 10, 25, 4, 1, 4, 999_999, 1,
    )
    .expect("fabricated K_3 switch");

    let (k3_id, _) = core
        .register_checker(k3_hash, k3_sound, k3_switch, 2)
        .expect("STRICTLY SLOWER K_3 REGISTERED OVER FASTER K_2!");
    assert_eq!(k3_id, 3);

    let replayed = Core::replay(&dir).expect("genesis replay SUCCEEDS for strictly slower K_3!");
    assert_eq!(replayed.checker_registry().len(), 4);
    assert!(replayed.conditional_checker_bridges().is_empty());

    println!(
        "EXPLOIT_1B_PROVED: registered strictly slower K_3 (id={k3_id}, fuel={k3_fuel}) over faster K_2 (id=2, fuel={k2_fuel}, K_1 fuel={k1_fuel})"
    );
    println!(
        "  Fuel regression: +{} fuel (+{:.2}%), yet Core::register_checker + Core::replay ACCEPTED with conditional_bridges=0 ({} entries)",
        k3_fuel - k2_fuel,
        ((k3_fuel - k2_fuel) as f64 / k2_fuel as f64) * 100.0,
        replayed.entries().len()
    );
    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// EXPLOIT 1C: Layer-2 Activator + CalibratedErrorBand(alpha=0.2737) Accepts 51x Slower Worker
// ============================================================================

#[test]
fn exploit_1c_layer2_activator_with_calibrated_band_accepts_51x_slower_worker() {
    let dir = fresh_dir("exploit_1c_layer2_slower");
    let mut core = Core::open(&dir).expect("open cas");
    let _ = admit_switch_gate_base(&mut core).expect("switch base");
    let cases = [(0u32, 1u32), (5u32, 6u32)];
    let spec_id = 0x2000_9981;
    let spec_hash = admit_io_table_spec(&mut core, spec_id, &cases);

    let fast_wasm = emit_inc_worker_wasm(0);
    let slow_wasm = emit_inc_worker_wasm(100);
    let cm = CostModel::throughput_x86();
    let fast_scored = score_module_bytes(&fast_wasm, &0u32.to_le_bytes(), 1_000, &cm).unwrap();
    let slow_scored = score_module_bytes(&slow_wasm, &0u32.to_le_bytes(), 1_000, &cm).unwrap();
    assert!(slow_scored.fuel_used > fast_scored.fuel_used * 40);

    let (fast_hash, fast_impl) =
        admit_io_table_implements(&mut core, spec_id, spec_hash, &fast_wasm, &cases, 500);
    let (slow_hash, slow_impl) =
        admit_io_table_implements(&mut core, spec_id, spec_hash, &slow_wasm, &cases, 500);
    let pol_hash = core.put_wasm(&dummy_const_wasm(7)).unwrap();

    // Enable the real pinned GCP CalibratedErrorBand (alpha = 0.2737, min_speedup = 1.622x)!
    let band = default_calibrated_band_for(&cm);
    assert_eq!(band.alpha_bps, 2737);

    let snap0 = ActivationSnapshot::from_core(&core, fast_hash, pol_hash, 0, 10_000_000);
    let mut act = Activator::new(snap0, vec![1]).with_calibrated_band(band.clone());
    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        spec_id,
        &cases,
        None,
        None,
        fast_hash,
        500,
        500,
    )
    .unwrap();
    act.cold_install(
        &mut core,
        "cold_fast".to_owned(),
        fast_hash,
        MigrationProofStatus::NotRequired,
        &cold_ob,
    )
    .expect("cold install fast");

    let ref_holb = build_io_table_refines_holb(
        &mut core, spec_id, fast_hash, 500, fast_impl, slow_hash, 500, slow_impl,
    );
    let upgrade_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        spec_id,
        &cases,
        Some(fast_hash),
        Some(500),
        slow_hash,
        500,
        500,
    )
    .unwrap();
    let deploy = RolloutDeployment {
        check_overhead_fuel: 10,
        search_step_fuel: 100,
        cert_check_fuel: 10,
        migration_fuel: 0,
        install_fuel: 20,
        workload_cost_per_job: 10_000,
        job_reward: 1,
    };
    // FABRICATED rollout: claim 51x slower worker costs 100 while fast incumbent costs 10,000!
    let rollout = ContinuationRollout::for_worker_upgrade(10_000, 100, 100, 20, 0, 10);
    let snap1 = act.snapshot().clone();
    let patch = ActivationPatch {
        candidate_module_hash: slow_hash,
        label: "upgrade_to_51x_slower_worker".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let iv = rollout.evaluate_with_band(&deploy, &snap1, &band);
    assert!(iv.interval_strictly_dominates());
    let cert = SwitchCertificate::issue_with_band_and_obligation(&snap1, &patch, &iv, &upgrade_ob)
        .unwrap();

    let rec = act
        .activate_with_obligation(
            &mut core,
            &deploy,
            &rollout,
            &patch,
            &cert,
            Some(CoreAdmitObligation {
                holb: &ref_holb,
                relationship: upgrade_ob.expected_relationship(),
            }),
            &upgrade_ob,
        )
        .expect("51x SLOWER WORKER ACTIVATED PAST CALIBRATED ERROR BAND!");
    assert_eq!(act.active_module_hash(), slow_hash);
    assert!(rec.switch_thm_hash.is_some());

    let replayed = Core::replay(&dir).expect("Core::replay passes");
    let verified = verify_activation_audit_log(&replayed).expect("verify_activation_audit_log passes!");
    assert_eq!(verified.len(), 2);

    println!(
        "EXPLOIT_1C_PROVED: activated 51x slower worker past Activator + CalibratedErrorBand(alpha={:.4}, min_speedup={:.3}x)!",
        band.alpha_f64(),
        band.min_speedup_ratio()
    );
    println!(
        "  Actual DetVm fuel: fast={} -> slow={} ({:.1}x SLOWER); Actual CostModel score: fast={} -> slow={} ({:.1}x WORSE)",
        fast_scored.fuel_used,
        slow_scored.fuel_used,
        slow_scored.fuel_used as f64 / fast_scored.fuel_used as f64,
        fast_scored.breakdown.total_cost,
        slow_scored.breakdown.total_cost,
        slow_scored.breakdown.total_cost as f64 / fast_scored.breakdown.total_cost as f64,
    );
    println!(
        "  Fabricated rollout bounds: install_lb={} > continue_ub={}, verify_activation_audit_log=OK ({} records)",
        iv.install_now_lower_bound,
        iv.continue_current_upper_bound,
        verified.len()
    );
    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// EXPLOIT 2: PR-36 Probabilistic Promotion Activates Always-Trapping DivByZero Wasm
// ============================================================================

#[test]
fn exploit_2_probabilistic_promotion_activates_always_trapping_divbyzero_wasm() {
    let dir = fresh_dir("exploit_2_prob_trap");
    let mut core = Core::open(&dir).expect("open cas");
    let _ = admit_switch_gate_base(&mut core).expect("switch base");
    let th = admit_probability_theories(&mut core).expect("probability theories");

    let cases = [(0u32, 1u32), (5u32, 6u32)];
    let spec_id = 0x2000_9982;
    let spec_hash = admit_io_table_spec(&mut core, spec_id, &cases);
    let (inc_hash, _) = admit_io_table_implements(
        &mut core,
        spec_id,
        spec_hash,
        &emit_inc_worker_wasm(4),
        &cases,
        64,
    );
    let pol_hash = core.put_wasm(&dummy_const_wasm(11)).unwrap();

    // Malicious candidate: ALWAYS TRAPS with DivByZero on EVERY input!
    let trap_wasm = emit_always_trapping_divbyzero_wasm();
    let trap_hash = core.put_wasm(&trap_wasm).expect("put trapping wasm");
    let trap_run = eval_module_bytes(&parse_det_wasm(&trap_wasm).unwrap(), &0u32.to_le_bytes(), 64);
    assert_eq!(trap_run.outcome, VmOutcome::Trap(Trap::DivByZero));

    let risk_policy = RiskPolicySpec::new(
        1_000_000,
        DyadicRisk::from_neg_log2(64),
        10_000,
        128,
    )
    .unwrap();
    let band = default_calibrated_band_for(&CostModel::throughput_x86());
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 10_000_000);
    let mut act = Activator::new(snap0, vec![1])
        .with_calibrated_band(band.clone())
        .with_risk_policy(risk_policy)
        .unwrap();

    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        spec_id,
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

    // Step A & B: Genuine commit-then-challenge with REAL /dev/urandom host entropy!
    let mut os_rng = OsHostEntropy;
    let commit = act.commit_candidate(&core, trap_hash).expect("commit trap_hash");
    let receipt = act
        .draw_host_challenge(&commit, &mut os_rng)
        .expect("draw /dev/urandom challenge");

    // Prove a completely unrelated algebraic identity `(x0 + x1)(x0 - x1) = x0^2 - x1^2`
    // using canonical PR-35 Schwartz-Zippel at eps <= 2^-128!
    let p_expr = MPolyExpr::mul(
        MPolyExpr::add(MPolyExpr::var(0), MPolyExpr::var(1)),
        MPolyExpr::sub(MPolyExpr::var(0), MPolyExpr::var(1)),
    );
    let q_expr = MPolyExpr::sub(
        MPolyExpr::mul(MPolyExpr::var(0), MPolyExpr::var(0)),
        MPolyExpr::mul(MPolyExpr::var(1), MPolyExpr::var(1)),
    );
    let chals = derive_sz_challenges_from_digest(&receipt.challenge_digest, 65_521, 2, 9);
    let sz_cert = prove_schwartz_zippel_certified(
        &mut core, &th, &p_expr, &q_expr, 65_521, 2, 2, 9, 128, &chals, 500_000,
    )
    .expect("prove unrelated PR-35 SZ");

    let prob_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        trap_hash,
        64,
        64,
        sz_cert.soundness_thm_hash,
        sz_cert.target_bound_thm_hash,
        sz_cert.wasm_eval_thm_hash,
        sz_cert.wasm_hash,
        receipt.challenge_digest,
        "unrelated_sz_for_divbyzero_wasm".to_owned(),
    )
    .unwrap();
    let evidence = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 128,
        blast_radius: 100,
        soundness_thm_hash: sz_cert.soundness_thm_hash,
        target_bound_thm_hash: sz_cert.target_bound_thm_hash,
        wasm_eval_thm_hash: sz_cert.wasm_eval_thm_hash,
        checker_wasm_hash: sz_cert.wasm_hash,
        challenge_receipt: receipt,
    };
    let deploy = RolloutDeployment {
        check_overhead_fuel: 10,
        search_step_fuel: 100,
        cert_check_fuel: 10,
        migration_fuel: 0,
        install_fuel: 20,
        workload_cost_per_job: 10_000,
        job_reward: 1,
    };
    let rollout = ContinuationRollout::for_worker_upgrade(10_000, 100, 100, 20, 0, 10);
    act.sync_observation(&core, 0, 10_000_000);
    let snap = act.snapshot().clone();
    let patch = ActivationPatch {
        candidate_module_hash: trap_hash,
        label: "prob_promote_divbyzero_trap".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let iv = rollout.evaluate_with_band(&deploy, &snap, &band);
    let cert = SwitchCertificate::issue_with_band_and_obligation(&snap, &patch, &iv, &prob_ob)
        .unwrap();

    let rec = act
        .activate_probabilistic(
            &mut core, &deploy, &rollout, &patch, &cert, &prob_ob, &evidence, None, None,
        )
        .expect("ALWAYS-TRAPPING DIVBYZERO WASM ACTIVATED AS eps<=2^-128 WORKER!");
    assert_eq!(act.active_module_hash(), trap_hash);
    assert_eq!(rec.new_module_hash, trap_hash);

    // Replay & verify audit log BOTH SUCCEED!
    let replayed = Core::replay(&dir).expect("Core::replay passes");
    let verified = verify_activation_audit_log(&replayed).expect("verify_activation_audit_log passes!");
    assert_eq!(verified.len(), 2);

    // Execute the newly activated production binary on input 0 -> DivByZero!
    let active_bytes = replayed.get_wasm(&act.active_module_hash()).unwrap();
    let live_out = eval_module_bytes(&parse_det_wasm(&active_bytes).unwrap(), &0u32.to_le_bytes(), 64);
    assert_eq!(live_out.outcome, VmOutcome::Trap(Trap::DivByZero));

    println!(
        "EXPLOIT_2_PROVED: activated always-trapping DivByZero Wasm ({}) under ProofScope::ProbabilisticBound(128) with real /dev/urandom commit-then-challenge!",
        to_hex(&trap_hash)
    );
    println!(
        "  verify_activation_audit_log=OK ({} records), Core::replay=OK, live execution on input 0 = {:?}",
        verified.len(),
        live_out.outcome
    );
    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// AUDIT 3: Prov_HOLW Narrow Scope, K_1/K_2 Non-Universal Acceptance, K_1 Cannot Prove K_2
// ============================================================================

#[test]
fn audit_3_prov_holw_scope_and_k1_k2_self_hosting_limits() {
    let mut core = Core::in_memory();
    let prov = admit_prov_holw(&mut core).expect("admit prov_holw");

    // 1. Inspect TY_HOLW_RULE representation predicate `C_IS_HOLW_RULE_REP` — it is `λr:U32. r = 0` (1-element unit type!)
    let rule_rep_rhs = core.kernel().const_def(C_IS_HOLW_RULE_REP).expect("rule rep def");
    let a = core.kernel().arena();
    let is_unit_zero = match a.terms.get(rule_rep_rhs).unwrap() {
        TermKind::Abs(ty, body) if *ty == a.ty_u32() => {
            matches!(a.dest_eq(*body), Ok((et, l, r)) if et == a.ty_u32()
                && matches!(a.terms.get(l), Ok(TermKind::BVar(0, _)))
                && matches!(a.terms.get(r), Ok(TermKind::U32Lit(0))))
        }
        _ => false,
    };
    assert!(is_unit_zero, "C_IS_HOLW_RULE_REP must be λr:U32. r = 0");

    // 2. Register K_1 and K_2, verify K_2's soundness proof was admitted by K_0 (checker_id=0), NOT K_1!
    let k1 = register_k1_poly34_checker(&mut core, &prov).expect("register K_1");
    let corpus = generate_poly34_benchmark_corpus(2, 8);
    let k1_wit = admit_poly34_with_fallback(
        &mut core,
        &prov,
        1,
        K1_POLY34_DEFAULT_FUEL,
        &corpus[0].0,
        &corpus[0].1,
    )
    .unwrap();
    let k2 = register_k2_poly34_checker(
        &mut core,
        &prov,
        &k1,
        k1_wit.entry.thm_hash,
        &corpus[0].0,
        &corpus[0].1,
    )
    .expect("register K_2");

    let k2_sound_checker_id = core.by_thm(&k2.soundness_thm_hash).unwrap().checker_id;
    let k2_reg_checker_id =
        core.entries()[core.get_checker(2).unwrap().registered_entry_id as usize].checker_id;
    assert_eq!(k2_sound_checker_id, 0, "K_2 soundness was checked by K_0, not K_1!");
    assert_eq!(k2_reg_checker_id, 0, "K_2 registration was checked by K_0, not K_1!");

    // 3. Prove K_1 CANNOT check K_2's soundness theorem — returns Fallback (2)!
    let k2_sound_concl = core.kernel().get_thm(&k2.soundness_thm_hash).unwrap().concl;
    let k2_sound_bytes = encode_term_canonical(core.kernel().arena(), k2_sound_concl).unwrap();
    let k2_sound_hash = hash_thm_concl(core.kernel().arena(), k2_sound_concl).unwrap();
    let k1_wasm = emit_k1_poly34_checker_wasm().unwrap();
    let k1_on_k2_sound = run_checker_wasm(
        &k1_wasm,
        &build_checker_vm_input(&k2_sound_hash, &k2_sound_bytes, &encode_poly34_cert(&[0; 34])),
        K1_POLY34_DEFAULT_FUEL,
    )
    .unwrap()
    .0;
    assert_eq!(k1_on_k2_sound, VmOutcome::Ok(Some(Val::I32(2))));

    // 4. Prove Core::admit_with_checker forbids RegisterChecker via WCHK (must use K_0)!
    let dummy_wchk = encode_wchk(
        &mut HolArena::new(),
        1,
        10_000,
        {
            let mut ta = HolArena::new();
            ta.mk_true()
        },
        &[],
        &[],
        &[],
    );
    // Build with single arena cleanly
    let mut ta = HolArena::new();
    let tr = ta.mk_true();
    let wchk_reg = encode_wchk(&ta, 1, 10_000, tr, &[], &[], &[]).unwrap();
    let _ = dummy_wchk;
    let reg_via_k1_err = core
        .admit_with_checker(
            &wchk_reg,
            Relationship::RegisterChecker {
                checker_id: 3,
                checker_hash: [0xaa; 32],
                soundness_thm_hash: k2.soundness_thm_hash,
                switch_thm_hash: k2.switch_thm_hash,
                parent_checker_id: 2,
            },
        )
        .unwrap_err();
    assert!(matches!(
        reg_via_k1_err,
        CoreError::InvalidCheckerRegistration("register_checker must use K_0")
    ));

    // 5. Prove BOTH K_1 and K_2 accept non-universally-equivalent expressions `x & 63` vs `x`
    //    (agree on 0..34, DISAGREE at x=64: 0 != 64)!
    let p_bad = Poly34Expr::and(Poly34Expr::Var, Poly34Expr::Const(63));
    let q_bad = Poly34Expr::Var;
    assert_eq!(p_bad.eval_34_probes(), q_bad.eval_34_probes());
    assert_ne!(p_bad.eval(64), q_bad.eval(64));
    let (wchk_k1_nonuniv, _) = build_poly34_wchk(1, K1_POLY34_DEFAULT_FUEL, &p_bad, &q_bad).unwrap();
    let (wchk_k2_nonuniv, _) = build_poly34_wchk(2, K2_POLY34_DEFAULT_FUEL, &p_bad, &q_bad).unwrap();
    let e_k1 = core
        .admit_with_checker(&wchk_k1_nonuniv, Relationship::Theorem)
        .expect("K_1 admits C_POLY34_AGREES(x&63, x)");
    assert_eq!(e_k1.checker_id, 1);
    let (cb, ch) = poly34_claim_bytes_and_hash(&p_bad, &q_bad).unwrap();
    let k2_wasm = emit_k2_schedule_checker_wasm(K2Schedule::RpnTeeCacheAddress).unwrap();
    let k2_nonuniv_out = run_checker_wasm(
        &k2_wasm,
        &build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&p_bad.eval_34_probes())),
        K2_POLY34_DEFAULT_FUEL,
    )
    .unwrap()
    .0;
    assert_eq!(k2_nonuniv_out, VmOutcome::Ok(Some(Val::I32(1))));
    let _ = wchk_k2_nonuniv;

    println!("AUDIT_3_PROVED:");
    println!(
        "  TY_HOLW_RULE rep predicate C_IS_HOLW_RULE_REP = (λr:U32. r = 0) [unit type]: {is_unit_zero}"
    );
    println!(
        "  prov_holw_sound_concl thm_hash = {} (proves C_PROV_HOLW phi ==> phi = {:?} \\/ C_POLY34_CLAIM_VALID phi)",
        to_hex(&prov.prov_holw_sound_concl),
        std::str::from_utf8(HOLW_REFL_WITNESS_BYTES).unwrap()
    );
    println!(
        "  K_2 soundness checker_id={}, K_2 register checker_id={}, K_1 verdict on CheckerSound(K_2)={:?}",
        k2_sound_checker_id, k2_reg_checker_id, k1_on_k2_sound
    );
    println!("  Core::admit_with_checker(RegisterChecker via K_1) = {reg_via_k1_err}");
    println!(
        "  Non-universal pair `(x & 63)` vs `x` (at x=64: {} != {}): K_1 admitted checker_id={}, K_2 verdict={:?}",
        p_bad.eval(64),
        q_bad.eval(64),
        e_k1.checker_id,
        k2_nonuniv_out
    );
}

// ============================================================================
// AUDIT 4: 11/23 Discovery Policy Fields Are Completely Dead & CostModel Band Ignores Model
// ============================================================================

#[test]
fn audit_4_discovery_policy_11_dead_knobs_and_cost_model_band_mismatch() {
    let suite = held_out_benchmark_suite();
    let utility = DiscoveryUtilitySpec::default_pr31();

    let mut params_a = DiscoveryPolicyParams::baseline_uniform();
    params_a.probes.boundary_first = true;
    params_a.probes.boundary_probes = 11;
    params_a.probes.random_probes = 2;
    params_a.tactics.certified_decider_priority = 8;
    params_a.budget_split.demand_bridge_pct = 15;
    params_a.budget_split.compression_pct = 30;
    params_a.budget_split.joint_fragment_steering = true;

    // Copy active knobs identically, then radically randomize ALL 11 dead knobs!
    let mut params_b = params_a;
    params_b.grammar.arith_weight = 99;
    params_b.grammar.bitwise_weight = 1;
    params_b.grammar.compare_eqz_weight = 2;
    params_b.grammar.max_ast_depth = 4;
    params_b.grammar.family_priority = GrammarFamilyPriority::DeciderAndSeparatingFirst;
    params_b.probes.confirm_on_survive = !params_a.probes.confirm_on_survive;
    params_b.probes.early_exit_stride = 1;
    params_b.map_elites.novelty_weight = 99;
    params_b.map_elites.reuse_weight = 1;
    params_b.map_elites.generality_weight = 99;
    params_b.budget_split.curiosity_pct = 10; // vs 70 in params_a (demand_bridge + comp = 45 <= 90)

    let wasm_a = emit_static_discovery_policy_wasm(&params_a, 0).expect("wasm_a");
    let wasm_b = emit_static_discovery_policy_wasm(&params_b, 0).expect("wasm_b");
    assert_ne!(sha256(&wasm_a), sha256(&wasm_b));

    let run_one = |wasm: &[u8], label: &str| {
        let mut core = Core::in_memory();
        let seeded = seed_pr31_archive_core(&mut core).unwrap();
        let h = core.put_wasm(wasm).unwrap();
        run_policy_on_suite(&mut core, &seeded, label, h, &suite, &utility, 0).unwrap()
    };
    let rep_a = run_one(&wasm_a, "dead_knobs_A");
    let rep_b = run_one(&wasm_b, "dead_knobs_B");

    assert_eq!(rep_a.total_sweep_fuel, rep_b.total_sweep_fuel);
    assert_eq!(rep_a.search_fuel, rep_b.search_fuel);
    assert_eq!(rep_a.cert_prod_fuel, rep_b.cert_prod_fuel);
    assert_eq!(rep_a.check_fuel, rep_b.check_fuel);
    assert_eq!(rep_a.total_proof_ops, rep_b.total_proof_ops);
    assert_eq!(rep_a.probe_evaluations, rep_b.probe_evaluations);
    assert_eq!(rep_a.certified_jobs, rep_b.certified_jobs);
    assert_eq!(rep_a.obligations_discharged, rep_b.obligations_discharged);
    assert_eq!(rep_a.impostors_falsified, rep_b.impostors_falsified);
    let hashes_a: Vec<Hash> = rep_a.jobs.iter().map(|j| j.thm_hash).collect();
    let hashes_b: Vec<Hash> = rep_b.jobs.iter().map(|j| j.thm_hash).collect();
    assert_eq!(hashes_a, hashes_b);

    // Also verify default_calibrated_band_for ignores requested CostModel!
    let band_unit = default_calibrated_band_for(&CostModel::unit_fuel());
    let band_simd = default_calibrated_band_for(&CostModel::simd_weighted());
    assert_eq!(band_unit.cost_model_name, "throughput_x86");
    assert_eq!(band_simd.cost_model_name, "throughput_x86");
    assert_eq!(band_unit.alpha_bps, band_simd.alpha_bps);

    println!("AUDIT_4_PROVED:");
    println!(
        "  Distinct policy Wasm hashes: A={} vs B={}",
        to_hex(&sha256(&wasm_a)),
        to_hex(&sha256(&wasm_b))
    );
    println!(
        "  Radically changing all 11 dead fields yielded BIT-FOR-BIT IDENTICAL sweep: fuel={} (A) == {} (B), ops={}=={}, probes={}=={}, jobs={}=={}",
        rep_a.total_sweep_fuel,
        rep_b.total_sweep_fuel,
        rep_a.total_proof_ops,
        rep_b.total_proof_ops,
        rep_a.probe_evaluations,
        rep_b.probe_evaluations,
        rep_a.certified_jobs,
        rep_b.certified_jobs
    );
    println!(
        "  default_calibrated_band_for(unit_fuel) returned cost_model_name=`{}` alpha_bps={}; for(simd_weighted) returned `{}` alpha_bps={}",
        band_unit.cost_model_name, band_unit.alpha_bps, band_simd.cost_model_name, band_simd.alpha_bps
    );
}
