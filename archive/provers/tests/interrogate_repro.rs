#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_policy::{
    default_calibrated_band_for, default_calibration_band_manifest,
    emit_adaptive_discovery_policy_wasm, emit_static_discovery_policy_wasm,
    eval_discovery_policy_wasm, verify_activation_audit_log, ActivationPatch, ActivationSnapshot,
    Activator, ChallengeReceipt, ContinuationRollout, CostModel, DiscoveryPolicyContext,
    DiscoveryPolicyParams, GrammarFamilyPriority, MigrationProofStatus, PatchKind,
    RolloutDeployment, SwitchCertificate, DISCOVERY_POLICY_FUEL,
};
use archive_provers::composite::{
    admit_poly34_with_fallback, build_checker_vm_input, build_poly34_wchk, encode_poly34_cert,
    generate_poly34_benchmark_corpus, poly34_claim_bytes_and_hash, register_k1_poly34_checker,
    register_k2_poly34_checker, run_checker_wasm, Poly34Expr, K1_POLY34_DEFAULT_FUEL,
    K2_POLY34_DEFAULT_FUEL,
};
use archive_theories::detvm_k2::admit_k2_unconditional_soundness;
use archive_theories::detvm_sem::{
    admit_bridge_ax, admit_detvm_sem, mk_c_and_many, mk_u32, mk_u32_lt, mk_vm_mem8,
    mk_wasm_bytes_app,
};
use archive_theories::detvm_step::{SymCtx, SymState};
use archive_theories::godel_switch::{admit_eval_rollout_switch_gate, SwitchRolloutProofSpec};
use archive_theories::logic::{
    mk_app3, mk_c_exists, mk_c_forall, mk_forall_many, mk_lam, LogicHashes, Step, TheoryArena,
    TheoryProof,
};
use archive_theories::prov_holw::{
    admit_prov_holw, mk_ast_parse_app, mk_bytes_get32, mk_bytes_get8, mk_bytes_len,
    mk_checker_sound_app, mk_detvm_accepts_app, mk_is_abs_u32_app, mk_is_abs_u32_body,
    mk_poly34_agrees_app, mk_poly34_agrees_body, mk_poly34_claim_valid_app,
    mk_poly34_claim_valid_body, mk_prov_holw_app, mk_u32_add, mk_u32_le, register_prov_holw_sigs,
    POLY34_PROBE_COUNT,
};
use holw_core::core::Core;
use holw_core::hol::{
    HolArena, TermId, TermKind, CONST_EVAL_WASM, CONST_PACK_WCHK_INPUT, CONST_WASM_STEP,
};
use holw_core::holb::{encode_term_canonical, hash_thm_concl, MAX_HOLB_BYTES};
use holw_core::relation::Relationship;
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use holw_core::wasm_axioms::{BlockAluOp, WasmBridgeAxiomKind};
use holw_sdk::mk_c_imp;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("holw_interrogate_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).expect("mkdir");
    d
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_i32_leb(out: &mut Vec<u8>, val: i32) {
    let mut v = i64::from(val);
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            break;
        }
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_1func_mem_wasm(body: &[u8]) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut out, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_section(&mut out, 3, &[1, 0]);
    push_section(&mut out, 5, &[1, 0x00, 1]);
    push_section(&mut out, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    let mut fbody = vec![0u8];
    fbody.extend_from_slice(body);
    fbody.push(0x0b);
    let mut code = vec![1];
    push_u32_leb(&mut code, fbody.len() as u32);
    code.extend_from_slice(&fbody);
    push_section(&mut out, 10, &code);
    parse_det_wasm(&out).expect("parse valid wasm");
    out
}

fn emit_ret0_if(b: &mut Vec<u8>) {
    b.extend_from_slice(&[0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b]);
}

/// Emits a 1-function checker that ignores `cert_bytes` and `claim_hash` completely,
/// accepts ONLY the single 41-byte claim `C_POLY34_AGREES (λx. 0) (λx. 0)`, and
/// rejects (`0`) every other theorem and every non-trivial polynomial!
fn emit_k_only_zero_eq_zero_wasm(claim41: &[u8]) -> Vec<u8> {
    assert_eq!(claim41.len(), 41);
    let mut b = Vec::new();
    b.push(0x20);
    push_u32_leb(&mut b, 0);
    b.push(0x41);
    push_i32_leb(&mut b, 24_576);
    b.push(0x4b); // i32.gt_u
    emit_ret0_if(&mut b);

    b.push(0x20);
    push_u32_leb(&mut b, 0);
    b.push(0x41);
    push_i32_leb(&mut b, 81);
    b.push(0x49); // i32.lt_u
    emit_ret0_if(&mut b);

    let checks: &[(u32, bool, u32)] = &[
        (32, true, 41),
        (40, false, u32::from(claim41[0])),
        (41, false, u32::from(claim41[1])),
        (42, false, u32::from(claim41[2])),
        (43, true, u32::from_le_bytes(claim41[3..7].try_into().unwrap())),
        (47, true, u32::from_le_bytes(claim41[7..11].try_into().unwrap())),
        (51, false, u32::from(claim41[11])),
        (52, false, u32::from(claim41[12])),
        (53, true, u32::from_le_bytes(claim41[13..17].try_into().unwrap())),
        (57, true, u32::from_le_bytes(claim41[17..21].try_into().unwrap())),
        (61, false, u32::from(claim41[21])),
        (62, true, u32::from_le_bytes(claim41[22..26].try_into().unwrap())),
        (66, false, u32::from(claim41[26])),
        (67, false, u32::from(claim41[27])),
        (68, true, u32::from_le_bytes(claim41[28..32].try_into().unwrap())),
        (72, true, u32::from_le_bytes(claim41[32..36].try_into().unwrap())),
        (76, false, u32::from(claim41[36])),
        (77, true, u32::from_le_bytes(claim41[37..41].try_into().unwrap())),
    ];
    for &(off, is_32, expected) in checks {
        b.push(0x41);
        push_i32_leb(&mut b, 0);
        if is_32 {
            b.extend_from_slice(&[0x28, 0x00]);
        } else {
            b.extend_from_slice(&[0x2d, 0x00]);
        }
        push_u32_leb(&mut b, off);
        b.push(0x41);
        push_i32_leb(&mut b, expected as i32);
        b.push(0x47); // i32.ne
        emit_ret0_if(&mut b);
    }
    b.extend_from_slice(&[0x41, 0x01]);
    build_1func_mem_wasm(&b)
}

fn admit_fabricated_switch_thm(
    core: &mut Core,
    candidate: Hash,
    parent: Hash,
) -> (Hash, SwitchRolloutProofSpec) {
    let spec = SwitchRolloutProofSpec {
        prev_snapshot_id: [0xaa; 32],
        prev_module_hash: parent,
        prev_policy_hash: [0xbb; 32],
        candidate_module_hash: candidate,
        patch_hash: [0xcc; 32],
        cert_digest: [0xdd; 32],
        search_cursor: 999_999,
        remaining_horizon: 1_000,
        check_overhead_fuel: 1,
        install_apply_cost: 0,
        install_extra_cost: 0,
        candidate_jobs_per_sweep: 1_000,
        candidate_cost_per_sweep: 1,
        continue_extra_cost: 998,
        current_jobs_per_sweep: 1,
        current_cost_per_sweep: 1_000_000,
        job_reward: 1,
        proven_install_lower_bound: 999_000,
        proven_continue_upper_bound: 0,
        migration_verified: true,
        is_policy_self_upgrade: false,
    };
    assert_eq!(spec.eval_install_now(), Some(999_000));
    assert_eq!(spec.eval_continue_current(), Some(0));
    let thm_hash = admit_eval_rollout_switch_gate(core, &spec).expect("admit fabricated switch");
    (thm_hash, spec)
}

fn c_and_many_steps(lg: &LogicHashes, tp: &mut TheoryProof<'_>, steps: &[Step]) -> Step {
    let mut cur = *steps.last().expect("non-empty steps");
    for &s in steps[..steps.len() - 1].iter().rev() {
        cur = tp.conj(lg, s, cur);
    }
    cur
}

fn rw_u32_le_lhs(tp: &mut TheoryProof<'_>, c_t: TermId, le_step: Step, eq_ab: Step) -> Step {
    let ctx = {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let x = a.mk_fvar(30, tu32);
        let body = mk_u32_le(a, x, c_t);
        mk_lam(a, 30, tu32, body)
    };
    let rw = tp.rewrite_ctx(ctx, eq_ab);
    tp.eq_mp(rw, le_step)
}

fn rw_u32_le_rhs(tp: &mut TheoryProof<'_>, a_t: TermId, le_step: Step, eq_bc: Step) -> Step {
    let ctx = {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let x = a.mk_fvar(30, tu32);
        let body = mk_u32_le(a, a_t, x);
        mk_lam(a, 30, tu32, body)
    };
    let rw = tp.rewrite_ctx(ctx, eq_bc);
    tp.eq_mp(rw, le_step)
}

fn rw_u32_lt_rhs(tp: &mut TheoryProof<'_>, a_t: TermId, lt_step: Step, eq_bc: Step) -> Step {
    let ctx = {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let x = a.mk_fvar(30, tu32);
        let body = mk_u32_lt(a, a_t, x);
        mk_lam(a, 30, tu32, body)
    };
    let rw = tp.rewrite_ctx(ctx, eq_bc);
    tp.eq_mp(rw, lt_step)
}

fn rw_get8_idx(tp: &mut TheoryProof<'_>, buf_t: TermId, eq_idx: Step, step: Step) -> Step {
    let (_, l, r) = tp.arena().dest_eq(step.concl).expect("rw_get8_idx eq");
    let (_, eq_from, _) = tp.arena().dest_eq(eq_idx.concl).expect("eq_idx eq");
    let g_from = {
        let a = tp.arena_mut();
        mk_bytes_get8(a, buf_t, eq_from)
    };
    let ctx = if l == g_from {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(30, tu32);
        let lhs = mk_bytes_get8(a, buf_t, vx);
        let body = a.mk_eq_typed(tu32, lhs, r);
        mk_lam(a, 30, tu32, body)
    } else {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(30, tu32);
        let rhs = mk_bytes_get8(a, buf_t, vx);
        let body = a.mk_eq_typed(tu32, l, rhs);
        mk_lam(a, 30, tu32, body)
    };
    let rw = tp.rewrite_ctx(ctx, eq_idx);
    tp.eq_mp(rw, step)
}

fn rw_get32_idx(tp: &mut TheoryProof<'_>, buf_t: TermId, eq_idx: Step, step: Step) -> Step {
    let (_, _l, r) = tp.arena().dest_eq(step.concl).expect("rw_get32_idx eq");
    let ctx = {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(30, tu32);
        let lhs = mk_bytes_get32(a, buf_t, vx);
        let body = a.mk_eq_typed(tu32, lhs, r);
        mk_lam(a, 30, tu32, body)
    };
    let rw = tp.rewrite_ctx(ctx, eq_idx);
    tp.eq_mp(rw, step)
}

fn rw_mem8_idx(tp: &mut TheoryProof<'_>, s_var: TermId, eq_idx: Step, step: Step) -> Step {
    let (_, _l, r) = tp.arena().dest_eq(step.concl).expect("rw_mem8_idx eq");
    let ctx = {
        let a = tp.arena_mut();
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(30, tu32);
        let lhs = mk_vm_mem8(a, s_var, vx);
        let body = a.mk_eq_typed(tu32, lhs, r);
        mk_lam(a, 30, tu32, body)
    };
    let rw = tp.rewrite_ctx(ctx, eq_idx);
    tp.eq_mp(rw, step)
}

fn mk_op_head(tp: &mut TheoryProof<'_>, op: BlockAluOp) -> TermId {
    let a = tp.arena_mut();
    let sc = a.mk_const0(CONST_WASM_STEP);
    let op_t = mk_u32(a, u32::from(op.opcode_byte()));
    a.mk_app(sc, op_t)
}

fn le_bytes_eq(tp: &mut TheoryProof<'_>, e0: Step, e1: Step, e2: Step, e3: Step) -> Step {
    let shl_h = mk_op_head(tp, BlockAluOp::I32Shl);
    let or_h = mk_op_head(tp, BlockAluOp::I32Or);
    let u8_t = mk_u32(tp.arena_mut(), 8);
    let u16_t = mk_u32(tp.arena_mut(), 16);
    let u24_t = mk_u32(tp.arena_mut(), 24);
    let r8 = tp.refl(u8_t);
    let r16 = tp.refl(u16_t);
    let r24 = tp.refl(u24_t);
    let p1 = tp.app2_eq(shl_h, e1, r8);
    let p2 = tp.app2_eq(shl_h, e2, r16);
    let p3 = tp.app2_eq(shl_h, e3, r24);
    let lo = tp.app2_eq(or_h, e0, p1);
    let hi = tp.app2_eq(or_h, p2, p3);
    tp.app2_eq(or_h, lo, hi)
}

fn le_add_len(
    ctx: &SymCtx,
    tp: &mut TheoryProof<'_>,
    base: u32,
    off: u32,
    len_phi: TermId,
    len_phi_eq_41: Step,
) -> Step {
    let add_s = {
        let eq = ctx.alu_eval(tp, BlockAluOp::I32Add, base, off);
        tp.sym(eq)
    };
    let u41_t = mk_u32(tp.arena_mut(), 41);
    let l = ctx.alu_eval(tp, BlockAluOp::I32LeU, base + off, 41);
    let l1 = rw_u32_le_lhs(tp, u41_t, l, add_s);
    let bo = {
        let a = tp.arena_mut();
        let bt = mk_u32(a, base);
        let ot = mk_u32(a, off);
        mk_u32_add(a, bt, ot)
    };
    let sym_len = tp.sym(len_phi_eq_41);
    let _ = len_phi;
    rw_u32_le_rhs(tp, bo, l1, sym_len)
}

#[test]
fn repro_switch_gate_registers_slower_checker_and_bogus_parent_witness() {
    let dir = fresh_dir("slower_checker");
    let (k2_hash, k3_hash, k2_fuel, k3_fuel, switch_spec) = {
        let mut core = Core::open(&dir).expect("open");
        let h = admit_prov_holw(&mut core).expect("prov_holw");
        let k1 = register_k1_poly34_checker(&mut core, &h).expect("reg k1");
        let wp = Poly34Expr::horner(&[1, 2, 3]);
        let wq = Poly34Expr::split_horner_sum(&[1, 2, 3], 5);
        let w1 = admit_poly34_with_fallback(
            &mut core,
            &h,
            k1.checker_id,
            K1_POLY34_DEFAULT_FUEL,
            &wp,
            &wq,
        )
        .expect("k1 witness");
        let k2 = register_k2_poly34_checker(&mut core, &h, &k1, w1.entry.thm_hash, &wp, &wq)
            .expect("reg k2");

        // K_3 = K2Schedule::RpnTee (strictly slower than K_2 = RpnTeeCacheAddress!)
        let k2_wasm = core.get_wasm(&k2.checker_hash).expect("get k2 wasm");
        let k3_wasm = archive_provers::composite::poly34_checker::emit_k2_schedule_checker_wasm(
            archive_provers::composite::poly34_checker::K2Schedule::RpnTee,
        )
        .expect("emit k3");
        let k3_hash = core.put_wasm(&k3_wasm).expect("put k3");
        assert_ne!(k2.checker_hash, k3_hash);

        let corpus = generate_poly34_benchmark_corpus(4, 9);
        let mut k2_fuel = 0u64;
        let mut k3_fuel = 0u64;
        for (p, q) in &corpus {
            let (cb, ch) = poly34_claim_bytes_and_hash(p, q).unwrap();
            let inp = build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&p.eval_34_probes()));
            k2_fuel += run_checker_wasm(&k2_wasm, &inp, K2_POLY34_DEFAULT_FUEL)
                .unwrap()
                .1;
            k3_fuel += run_checker_wasm(&k3_wasm, &inp, K2_POLY34_DEFAULT_FUEL)
                .unwrap()
                .1;
        }
        assert!(k3_fuel > k2_fuel, "expected K_3 slower than K_2");

        // Use a trivial constant `0 == 0` theorem under K_2 as parent_witness!
        let p0 = Poly34Expr::Const(0);
        let q0 = Poly34Expr::Const(0);
        let w2_trivial = admit_poly34_with_fallback(
            &mut core,
            &h,
            k2.checker_id,
            K2_POLY34_DEFAULT_FUEL,
            &p0,
            &q0,
        )
        .expect("trivial 0==0 under K_2");
        assert_eq!(w2_trivial.entry.checker_id, 2);

        let (cb, ch) = poly34_claim_bytes_and_hash(&corpus[0].0, &corpus[0].1).unwrap();
        let valid_in =
            build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&corpus[0].0.eval_34_probes()));
        let mut bad = corpus[0].0.eval_34_probes();
        bad[0] = bad[0].wrapping_add(1);
        let reject_in = build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&bad));
        let mut fa = HolArena::new();
        let tr = fa.mk_true();
        let fb_in = build_checker_vm_input(
            &hash_thm_concl(&fa, tr).unwrap(),
            &encode_term_canonical(&fa, tr).unwrap(),
            &encode_poly34_cert(&[0; 34]),
        );

        let sem = admit_detvm_sem(&mut core, &h).expect("sem");
        let k3_sound = admit_k2_unconditional_soundness(
            &mut core,
            &sem,
            &k3_wasm,
            w2_trivial.entry.thm_hash,
            [&valid_in, &reject_in, &fb_in],
            K2_POLY34_DEFAULT_FUEL,
        )
        .expect("k3 soundness");

        let (bogus_switch, spec) = admit_fabricated_switch_thm(&mut core, k3_hash, k2.checker_hash);
        let (k3_id, k3_entry) = core
            .register_checker(k3_hash, k3_sound, bogus_switch, 2)
            .expect("Core::register_checker accepted strictly slower K_3!");
        assert_eq!(k3_id, 3);
        println!(
            "REPRO_SLOWER_CHECKER: REGISTERED checker_id={k3_id} entry_id={} K2_fuel={k2_fuel} K3_fuel={k3_fuel} (+{} fuel SLOWER) claimed_iv={:?} claimed_cv={:?} fake_snap={} conditional_bridges={}",
            k3_entry.entry_id,
            k3_fuel - k2_fuel,
            spec.eval_install_now(),
            spec.eval_continue_current(),
            to_hex(&spec.prev_snapshot_id),
            core.conditional_checker_bridges().len(),
        );
        (k2.checker_hash, k3_hash, k2_fuel, k3_fuel, spec)
    };

    let replayed = Core::replay(&dir).expect("genesis replay accepts strictly slower K_3");
    println!(
        "REPRO_SLOWER_CHECKER_REPLAY: OK entries={} registry_len={} k2={} k3={} conditional_bridges={} k2_fuel={k2_fuel} k3_fuel={k3_fuel} fake_cursor={}",
        replayed.entries().len(),
        replayed.checker_registry().len(),
        to_hex(&k2_hash),
        to_hex(&k3_hash),
        replayed.conditional_checker_bridges().len(),
        switch_spec.search_cursor,
    );
    let _ = fs::remove_dir_all(&dir);
}

#[allow(clippy::too_many_arguments)]
fn walk_zero_only(
    ctx: &mut SymCtx,
    tp: &mut TheoryProof<'_>,
    st: SymState,
    s0_var: TermId,
    step_idx: &mut usize,
    tot_le: &mut Option<Step>,
    tot_ge: &mut Option<Step>,
    eqs: &mut Vec<Step>,
    h_m8_init: Step,
    vpi: TermId,
    vphi: TermId,
    pack_t: TermId,
    prov_phi_t: TermId,
    r_valid_u: Step,
    r_prov_valid: Step,
    r_abs_u: Step,
    r_ast_lit: Step,
    r_poly_u: Step,
) -> Step {
    let i = *step_idx;
    *step_idx += 1;
    if i == 20 {
        let lg = ctx.pl.logic;
        let tot_le_s = tot_le.expect("tot_le");
        let tot_ge_s = tot_ge.expect("tot_ge");
        let len_pack = mk_bytes_len(tp.arena_mut(), pack_t);
        let len_phi = mk_bytes_len(tp.arena_mut(), vphi);
        let u24576 = mk_u32(tp.arena_mut(), 24_576);
        let max_b = mk_u32(tp.arena_mut(), MAX_HOLB_BYTES as u32);
        let le_24_max = ctx.alu_eval(tp, BlockAluOp::I32LeU, 24_576, MAX_HOLB_BYTES as u32);
        let len_pack_le_max = ctx.le_trans(tp, len_pack, u24576, max_b, tot_le_s, le_24_max);
        let pack_layout = admit_bridge_ax(tp, WasmBridgeAxiomKind::PackWchkInputLayout);
        let pl_inst = ctx.pl.p_forall_elim_many(tp, pack_layout, &[vpi, vphi]);
        let pl_body = ctx.pl.p_imp_elim(tp, pl_inst, len_pack_le_max);
        let pl_parts = ctx.pl.p_and_split(tp, pl_body, 5);
        let hdr_cl = pl_parts[1];
        let fa_phi8 = pl_parts[3];

        let u32_t = mk_u32(tp.arena_mut(), 32);
        let u81_t = mk_u32(tp.arena_mut(), 81);
        let m32_eq_pack32 = {
            let m32_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::VmMem32Le);
            let b32_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::BytesGet32Le);
            let g_ok = ctx.alu_eval(tp, BlockAluOp::I32LeU, 32, 0xFFFF_FFFC);
            let m32_i = ctx.pl.p_forall_elim_many(tp, m32_ax, &[s0_var, u32_t]);
            let m32_def = ctx.pl.p_imp_elim(tp, m32_i, g_ok);
            let b32_i = ctx.pl.p_forall_elim_many(tp, b32_ax, &[pack_t, u32_t]);
            let b32_def = ctx.pl.p_imp_elim(tp, b32_i, g_ok);
            let mut bes = Vec::with_capacity(4);
            for k in 0u32..4 {
                let ak = mk_u32(tp.arena_mut(), 32 + k);
                let lt_k81 = ctx.alu_eval(tp, BlockAluOp::I32LtU, 32 + k, 81);
                let lt_k = ctx.lt_le_trans(tp, ak, u81_t, len_pack, lt_k81, tot_ge_s);
                let hi = ctx.pl.p_forall_elim(tp, h_m8_init, ak);
                let raw = ctx.pl.p_imp_elim(tp, hi, lt_k);
                if k == 0 {
                    bes.push(raw);
                } else {
                    let add_eq = ctx.alu_eval(tp, BlockAluOp::I32Add, 32, k);
                    let add_s = tp.sym(add_eq);
                    let e1 = rw_mem8_idx(tp, s0_var, add_s, raw);
                    let e2 = rw_get8_idx(tp, pack_t, add_s, e1);
                    bes.push(e2);
                }
            }
            let rhs_eq = le_bytes_eq(tp, bes[0], bes[1], bes[2], bes[3]);
            let b32_s = tp.sym(b32_def);
            tp.trans_chain(&[m32_def, rhs_eq, b32_s])
        };
        let len_phi_eq_41 = {
            let s1 = tp.sym(hdr_cl);
            let s2 = tp.sym(m32_eq_pack32);
            tp.trans_chain(&[s1, s2, eqs[0]])
        };
        let sym_len_phi_41 = tp.sym(len_phi_eq_41);

        let phi_get8 = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, idx: u32, eq_m8: Step| {
            let idx_t = mk_u32(tp.arena_mut(), idx);
            let lt_41 = ctx.alu_eval(tp, BlockAluOp::I32LtU, idx, 41);
            let lt_len = rw_u32_lt_rhs(tp, idx_t, lt_41, sym_len_phi_41);
            let pi = ctx.pl.p_forall_elim(tp, fa_phi8, idx_t);
            let p_eq = ctx.pl.p_imp_elim(tp, pi, lt_len);
            let add_eq = ctx.alu_eval(tp, BlockAluOp::I32Add, 40, idx);
            let pack_at = rw_get8_idx(tp, pack_t, add_eq, p_eq);
            let ak = mk_u32(tp.arena_mut(), 40 + idx);
            let lt_81 = ctx.alu_eval(tp, BlockAluOp::I32LtU, 40 + idx, 81);
            let lt_pack = ctx.lt_le_trans(tp, ak, u81_t, len_pack, lt_81, tot_ge_s);
            let hi = ctx.pl.p_forall_elim(tp, h_m8_init, ak);
            let m8_eq = ctx.pl.p_imp_elim(tp, hi, lt_pack);
            let sp = tp.sym(pack_at);
            let sm = tp.sym(m8_eq);
            tp.trans_chain(&[sp, sm, eq_m8])
        };

        let phi_get32 = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, idx: u32, eq_m32: Step| {
            let idx_t = mk_u32(tp.arena_mut(), idx);
            let b32_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::BytesGet32Le);
            let g_ok = ctx.alu_eval(tp, BlockAluOp::I32LeU, idx, 0xFFFF_FFFC);
            let bi = ctx.pl.p_forall_elim_many(tp, b32_ax, &[vphi, idx_t]);
            let b32_def = ctx.pl.p_imp_elim(tp, bi, g_ok);
            let m32_ax = admit_bridge_ax(tp, WasmBridgeAxiomKind::VmMem32Le);
            let g_m = ctx.alu_eval(tp, BlockAluOp::I32LeU, 40 + idx, 0xFFFF_FFFC);
            let a40i = mk_u32(tp.arena_mut(), 40 + idx);
            let mi = ctx.pl.p_forall_elim_many(tp, m32_ax, &[s0_var, a40i]);
            let m32_def = ctx.pl.p_imp_elim(tp, mi, g_m);
            let mut bes = Vec::with_capacity(4);
            for k in 0u32..4 {
                let ak = mk_u32(tp.arena_mut(), 40 + idx + k);
                let lt_81 = ctx.alu_eval(tp, BlockAluOp::I32LtU, 40 + idx + k, 81);
                let lt_pack = ctx.lt_le_trans(tp, ak, u81_t, len_pack, lt_81, tot_ge_s);
                let hi = ctx.pl.p_forall_elim(tp, h_m8_init, ak);
                let m_to_p = ctx.pl.p_imp_elim(tp, hi, lt_pack);
                let ik = mk_u32(tp.arena_mut(), idx + k);
                let lt_41 = ctx.alu_eval(tp, BlockAluOp::I32LtU, idx + k, 41);
                let lt_len = rw_u32_lt_rhs(tp, ik, lt_41, sym_len_phi_41);
                let pi = ctx.pl.p_forall_elim(tp, fa_phi8, ik);
                let p_to_phi = ctx.pl.p_imp_elim(tp, pi, lt_len);
                let add_p = ctx.alu_eval(tp, BlockAluOp::I32Add, 40, idx + k);
                let p_at = rw_get8_idx(tp, pack_t, add_p, p_to_phi);
                let raw = tp.trans(m_to_p, p_at);
                if k == 0 {
                    bes.push(raw);
                } else {
                    let am = ctx.alu_eval(tp, BlockAluOp::I32Add, 40 + idx, k);
                    let add_m = tp.sym(am);
                    let af = ctx.alu_eval(tp, BlockAluOp::I32Add, idx, k);
                    let add_f = tp.sym(af);
                    let r1 = rw_mem8_idx(tp, s0_var, add_m, raw);
                    let r2 = rw_get8_idx(tp, vphi, add_f, r1);
                    bes.push(r2);
                }
            }
            let rhs_eq = le_bytes_eq(tp, bes[0], bes[1], bes[2], bes[3]);
            let s_rhs = tp.sym(rhs_eq);
            let s_m32 = tp.sym(m32_def);
            tp.trans_chain(&[b32_def, s_rhs, s_m32, eq_m32])
        };

        let rw_add_g8 = |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, base: u32, off: u32, g: Step| {
            let eq = ctx.alu_eval(tp, BlockAluOp::I32Add, base, off);
            let add_s = tp.sym(eq);
            rw_get8_idx(tp, vphi, add_s, g)
        };
        let rw_add_g32 =
            |ctx: &mut SymCtx, tp: &mut TheoryProof<'_>, base: u32, off: u32, g: Step| {
                let eq = ctx.alu_eval(tp, BlockAluOp::I32Add, base, off);
                let add_s = tp.sym(eq);
                rw_get32_idx(tp, vphi, add_s, g)
            };

        let g_hdr0 = phi_get8(ctx, tp, 0, eqs[1]);
        let g_hdr1 = phi_get8(ctx, tp, 1, eqs[2]);
        let g_hdr2 = phi_get8(ctx, tp, 2, eqs[3]);
        let g_hdr3 = phi_get32(ctx, tp, 3, eqs[4]);
        let g_hdr7 = phi_get32(ctx, tp, 7, eqs[5]);

        let g_p0 = phi_get8(ctx, tp, 11, eqs[6]);
        let gp1_raw = phi_get8(ctx, tp, 12, eqs[7]);
        let g_p1 = rw_add_g8(ctx, tp, 11, 1, gp1_raw);
        let gp2_raw = phi_get32(ctx, tp, 13, eqs[8]);
        let g_p2 = rw_add_g32(ctx, tp, 11, 2, gp2_raw);
        let gp6_raw = phi_get32(ctx, tp, 17, eqs[9]);
        let g_p6 = rw_add_g32(ctx, tp, 11, 6, gp6_raw);
        let abs_p = {
            let c0 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 11, 24_576);
            let c1 = le_add_len(ctx, tp, 11, 10, len_phi, len_phi_eq_41);
            let body = c_and_many_steps(&lg, tp, &[c0, c1, g_p0, g_p1, g_p2, g_p6]);
            let tb = tp.arena().ty_bytes();
            let tu32 = tp.arena().ty_u32();
            let u11 = mk_u32(tp.arena_mut(), 11);
            let u = tp.inst_term(r_abs_u, vec![(0, tb, vphi), (1, tu32, u11)]);
            tp.eq_mp_rev(u, body)
        };

        let g_pl0 = phi_get8(ctx, tp, 21, eqs[10]);
        let g_pl1 = phi_get32(ctx, tp, 22, eqs[11]);
        let ast_p_raw = {
            let h0 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 21, 24_576);
            let h1 = le_add_len(ctx, tp, 21, 5, len_phi, len_phi_eq_41);
            let hyp = c_and_many_steps(&lg, tp, &[h0, h1, g_pl0]);
            let u21 = mk_u32(tp.arena_mut(), 21);
            let inst = tp.forall_elim_many(&lg, r_ast_lit, &[vphi, u21]);
            tp.mp(&lg, inst, hyp)
        };
        let ast_p = {
            let add26 = ctx.alu_eval(tp, BlockAluOp::I32Add, 21, 5);
            let add22 = ctx.alu_eval(tp, BlockAluOp::I32Add, 21, 1);
            let add22_s = tp.sym(add22);
            let g22_eq0 = rw_get32_idx(tp, vphi, add22_s, g_pl1);
            let c_end = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let ve = a.mk_fvar(30, tu32);
                let u21 = mk_u32(a, 21);
                let u1 = mk_u32(a, 1);
                let idx = mk_u32_add(a, u21, u1);
                let g = mk_bytes_get32(a, vphi, idx);
                let fn0 = mk_lam(a, 15, tu32, g);
                let ap = mk_ast_parse_app(a, vphi, u21, ve, fn0);
                mk_lam(a, 30, tu32, ap)
            };
            let rw1 = tp.rewrite_ctx(c_end, add26);
            let s1 = tp.eq_mp(rw1, ast_p_raw);
            let c_val = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let vv = a.mk_fvar(30, tu32);
                let u21 = mk_u32(a, 21);
                let u26 = mk_u32(a, 26);
                let fn0 = mk_lam(a, 15, tu32, vv);
                let ap = mk_ast_parse_app(a, vphi, u21, u26, fn0);
                mk_lam(a, 30, tu32, ap)
            };
            let rw2 = tp.rewrite_ctx(c_val, g22_eq0);
            tp.eq_mp(rw2, s1)
        };

        let g_q0 = phi_get8(ctx, tp, 26, eqs[12]);
        let gq1_raw = phi_get8(ctx, tp, 27, eqs[13]);
        let g_q1 = rw_add_g8(ctx, tp, 26, 1, gq1_raw);
        let gq2_raw = phi_get32(ctx, tp, 28, eqs[14]);
        let g_q2 = rw_add_g32(ctx, tp, 26, 2, gq2_raw);
        let gq6_raw = phi_get32(ctx, tp, 32, eqs[15]);
        let g_q6 = rw_add_g32(ctx, tp, 26, 6, gq6_raw);
        let abs_q = {
            let c0 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 26, 24_576);
            let c1 = le_add_len(ctx, tp, 26, 10, len_phi, len_phi_eq_41);
            let body = c_and_many_steps(&lg, tp, &[c0, c1, g_q0, g_q1, g_q2, g_q6]);
            let tb = tp.arena().ty_bytes();
            let tu32 = tp.arena().ty_u32();
            let u26 = mk_u32(tp.arena_mut(), 26);
            let u = tp.inst_term(r_abs_u, vec![(0, tb, vphi), (1, tu32, u26)]);
            tp.eq_mp_rev(u, body)
        };

        let g_ql0 = phi_get8(ctx, tp, 36, eqs[16]);
        let g_ql1 = phi_get32(ctx, tp, 37, eqs[17]);
        let ast_q_raw = {
            let h0 = ctx.alu_eval(tp, BlockAluOp::I32LeU, 36, 24_576);
            let h1 = le_add_len(ctx, tp, 36, 5, len_phi, len_phi_eq_41);
            let hyp = c_and_many_steps(&lg, tp, &[h0, h1, g_ql0]);
            let u36 = mk_u32(tp.arena_mut(), 36);
            let inst = tp.forall_elim_many(&lg, r_ast_lit, &[vphi, u36]);
            tp.mp(&lg, inst, hyp)
        };
        let ast_q = {
            let add41 = ctx.alu_eval(tp, BlockAluOp::I32Add, 36, 5);
            let add37 = ctx.alu_eval(tp, BlockAluOp::I32Add, 36, 1);
            let add37_s = tp.sym(add37);
            let g37_eq0 = rw_get32_idx(tp, vphi, add37_s, g_ql1);
            let c_end = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let ve = a.mk_fvar(30, tu32);
                let u36 = mk_u32(a, 36);
                let u1 = mk_u32(a, 1);
                let idx = mk_u32_add(a, u36, u1);
                let g = mk_bytes_get32(a, vphi, idx);
                let fn0 = mk_lam(a, 15, tu32, g);
                let ap = mk_ast_parse_app(a, vphi, u36, ve, fn0);
                mk_lam(a, 30, tu32, ap)
            };
            let rw1 = tp.rewrite_ctx(c_end, add41);
            let s1 = tp.eq_mp(rw1, ast_q_raw);
            let c_end2 = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let ve = a.mk_fvar(30, tu32);
                let u36 = mk_u32(a, 36);
                let u1 = mk_u32(a, 1);
                let idx = mk_u32_add(a, u36, u1);
                let g = mk_bytes_get32(a, vphi, idx);
                let fn0 = mk_lam(a, 15, tu32, g);
                let ap = mk_ast_parse_app(a, vphi, u36, ve, fn0);
                mk_lam(a, 30, tu32, ap)
            };
            let rw2 = tp.rewrite_ctx(c_end2, sym_len_phi_41);
            let s2 = tp.eq_mp(rw2, s1);
            let c_val = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let vv = a.mk_fvar(30, tu32);
                let u36 = mk_u32(a, 36);
                let fn0 = mk_lam(a, 15, tu32, vv);
                let ap = mk_ast_parse_app(a, vphi, u36, len_phi, fn0);
                mk_lam(a, 30, tu32, ap)
            };
            let rw3 = tp.rewrite_ctx(c_val, g37_eq0);
            tp.eq_mp(rw3, s2)
        };

        let ast_q_36 = {
            let add36 = ctx.alu_eval(tp, BlockAluOp::I32Add, 26, 10);
            let add36_s = tp.sym(add36);
            let c = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let vs = a.mk_fvar(30, tu32);
                let z = mk_u32(a, 0);
                let fn0 = mk_lam(a, 15, tu32, z);
                let ap = mk_ast_parse_app(a, vphi, vs, len_phi, fn0);
                mk_lam(a, 30, tu32, ap)
            };
            let rw = tp.rewrite_ctx(c, add36_s);
            tp.eq_mp(rw, ast_q)
        };

        let tu32 = tp.arena().ty_u32();
        let u32_u32 = tp.arena_mut().ty_fun(tu32, tu32);
        let zero_fn = {
            let a = tp.arena_mut();
            let z = mk_u32(a, 0);
            mk_lam(a, 15, tu32, z)
        };
        let agrees = {
            let mut eq34 = Vec::with_capacity(POLY34_PROBE_COUNT as usize);
            for x in 0..POLY34_PROBE_COUNT {
                let lx = mk_u32(tp.arena_mut(), x);
                let bx = tp.beta(zero_fn, lx);
                let bs = tp.sym(bx);
                eq34.push(tp.trans(bx, bs));
            }
            let conj34 = c_and_many_steps(&lg, tp, &eq34);
            let u = tp.inst_term(r_poly_u, vec![(0, u32_u32, zero_fn), (1, u32_u32, zero_fn)]);
            tp.eq_mp_rev(u, conj34)
        };

        let inner = c_and_many_steps(&lg, tp, &[abs_p, ast_p, abs_q, ast_q_36, agrees]);
        let pred_q = {
            let a = tp.arena_mut();
            let vq = a.mk_fvar(12, u32_u32);
            let u10 = mk_u32(a, 10);
            let u11 = mk_u32(a, 11);
            let u21 = mk_u32(a, 21);
            let mid = mk_u32(a, 26);
            let mid10 = mk_u32_add(a, mid, u10);
            let t0 = mk_is_abs_u32_app(a, vphi, u11);
            let t1 = mk_ast_parse_app(a, vphi, u21, mid, zero_fn);
            let t2 = mk_is_abs_u32_app(a, vphi, mid);
            let t3 = mk_ast_parse_app(a, vphi, mid10, len_phi, vq);
            let t4 = mk_poly34_agrees_app(a, zero_fn, vq);
            let body = mk_c_and_many(a, &[t0, t1, t2, t3, t4]);
            mk_lam(a, 12, u32_u32, body)
        };
        let step_q = tp.exists_intro(&lg, u32_u32, pred_q, zero_fn, inner);
        let pred_p = {
            let a = tp.arena_mut();
            let vp = a.mk_fvar(11, u32_u32);
            let vq = a.mk_fvar(12, u32_u32);
            let u10 = mk_u32(a, 10);
            let u11 = mk_u32(a, 11);
            let u21 = mk_u32(a, 21);
            let mid = mk_u32(a, 26);
            let mid10 = mk_u32_add(a, mid, u10);
            let t0 = mk_is_abs_u32_app(a, vphi, u11);
            let t1 = mk_ast_parse_app(a, vphi, u21, mid, vp);
            let t2 = mk_is_abs_u32_app(a, vphi, mid);
            let t3 = mk_ast_parse_app(a, vphi, mid10, len_phi, vq);
            let t4 = mk_poly34_agrees_app(a, vp, vq);
            let body = mk_c_and_many(a, &[t0, t1, t2, t3, t4]);
            let ex = mk_c_exists(a, 12, u32_u32, body);
            mk_lam(a, 11, u32_u32, ex)
        };
        let step_p = tp.exists_intro(&lg, u32_u32, pred_p, zero_fn, step_q);
        let pred_m = {
            let a = tp.arena_mut();
            let vm = a.mk_fvar(10, tu32);
            let vp = a.mk_fvar(11, u32_u32);
            let vq = a.mk_fvar(12, u32_u32);
            let u10 = mk_u32(a, 10);
            let u11 = mk_u32(a, 11);
            let u21 = mk_u32(a, 21);
            let mid10 = mk_u32_add(a, vm, u10);
            let t0 = mk_is_abs_u32_app(a, vphi, u11);
            let t1 = mk_ast_parse_app(a, vphi, u21, vm, vp);
            let t2 = mk_is_abs_u32_app(a, vphi, vm);
            let t3 = mk_ast_parse_app(a, vphi, mid10, len_phi, vq);
            let t4 = mk_poly34_agrees_app(a, vp, vq);
            let body = mk_c_and_many(a, &[t0, t1, t2, t3, t4]);
            let ex1 = mk_c_exists(a, 12, u32_u32, body);
            let ex2 = mk_c_exists(a, 11, u32_u32, ex1);
            mk_lam(a, 10, tu32, ex2)
        };
        let u26_t = mk_u32(tp.arena_mut(), 26);
        let step_m = tp.exists_intro(&lg, tu32, pred_m, u26_t, step_p);

        let u11_t = mk_u32(tp.arena_mut(), 11);
        let h0_raw = ctx.alu_eval(tp, BlockAluOp::I32LeU, 11, 41);
        let h0 = rw_u32_le_rhs(tp, u11_t, h0_raw, sym_len_phi_41);
        let h1_raw = ctx.alu_eval(tp, BlockAluOp::I32LeU, 41, 24_576);
        let h1 = rw_u32_le_lhs(tp, u24576, h1_raw, sym_len_phi_41);
        let full_v = c_and_many_steps(
            &lg,
            tp,
            &[h0, h1, g_hdr0, g_hdr1, g_hdr2, g_hdr3, g_hdr7, step_m],
        );
        let tb = tp.arena().ty_bytes();
        let vu = tp.inst_term(r_valid_u, vec![(0, tb, vphi)]);
        let valid = tp.eq_mp_rev(vu, full_v);
        let pv = tp.forall_elim(&lg, r_prov_valid, vphi);
        return tp.mp(&lg, pv, valid);
    }

    ctx.step_branch_split_cps(
        tp,
        &st,
        |ctx, tp, st_t, cond_ne0| ctx.kill_return_non1(tp, &st_t, Some(cond_ne0), prov_phi_t),
        |ctx, tp, st_f, cond_eq0| {
            let f = ctx.cmp_eq0_to_fact(tp, cond_eq0);
            if i == 0 {
                *tot_le = Some(f);
            } else if i == 1 {
                *tot_ge = Some(f);
            } else {
                eqs.push(f);
            }
            walk_zero_only(
                ctx, tp, st_f, s0_var, step_idx, tot_le, tot_ge, eqs, h_m8_init, vpi, vphi, pack_t,
                prov_phi_t, r_valid_u, r_prov_valid, r_abs_u, r_ast_lit, r_poly_u,
            )
        },
    )
}

#[test]
fn repro_k_only_zero_eq_zero_registers_unconditionally() {
    let dir = fresh_dir("k_zero_only");
    let p0 = Poly34Expr::Const(0);
    let q0 = Poly34Expr::Const(0);
    let (claim41, _) = poly34_claim_bytes_and_hash(&p0, &q0).expect("claim41");
    assert_eq!(claim41.len(), 41);
    let wasm = emit_k_only_zero_eq_zero_wasm(&claim41);
    let hash = sha256(&wasm);

    let bogus_cert = b"NOT_A_VALID_CERT_AT_ALL_00000000000000000";
    let accept_in = build_checker_vm_input(&[0xff; 32], &claim41, bogus_cert);
    let (o_acc, f_acc) = run_checker_wasm(&wasm, &accept_in, 50_000).unwrap();
    assert_eq!(o_acc, VmOutcome::Ok(Some(Val::I32(1))));

    let (real_p, real_q) = generate_poly34_benchmark_corpus(1, 4).remove(0);
    let (real_cb, real_ch) = poly34_claim_bytes_and_hash(&real_p, &real_q).unwrap();
    let real_in = build_checker_vm_input(
        &real_ch,
        &real_cb,
        &encode_poly34_cert(&real_p.eval_34_probes()),
    );
    let (o_real, _) = run_checker_wasm(&wasm, &real_in, 50_000).unwrap();
    assert_eq!(o_real, VmOutcome::Ok(Some(Val::I32(0))));

    {
        let mut core = Core::open(&dir).expect("open");
        let h = admit_prov_holw(&mut core).expect("prov_holw");
        let sem = admit_detvm_sem(&mut core, &h).expect("sem");
        let put_h = core.put_wasm(&wasm).expect("put");
        assert_eq!(put_h, hash);

        let mod_parsed = parse_det_wasm(&wasm).unwrap();
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (th, tb, tu32, tu64, b) = (
            a.ty_hash(),
            a.ty_bytes(),
            a.ty_u32(),
            a.ty_u64(),
            a.ty_bool(),
        );
        let u32_u32 = a.ty_fun(tu32, tu32);
        let h_lit = a.intern_term(TermKind::HashLit(hash));
        let vpi = a.mk_fvar(0, tb);
        let vphi = a.mk_fvar(1, tb);
        let vfuel = a.mk_fvar(2, tu64);
        let acc_hyp_t = mk_detvm_accepts_app(&mut a, h_lit, vpi, vphi, vfuel);
        let detvm_acc_u = {
            let kh = a.mk_fvar(0, th);
            let p = a.mk_fvar(1, tb);
            let ph = a.mk_fvar(2, tb);
            let f = a.mk_fvar(3, tu64);
            let lhs = mk_detvm_accepts_app(&mut a, kh, p, ph, f);
            let pk_c = a.mk_const0(CONST_PACK_WCHK_INPUT);
            let pk1 = a.mk_app(pk_c, p);
            let pk2 = a.mk_app(pk1, ph);
            let ev_c = a.mk_const0(CONST_EVAL_WASM);
            let ev = mk_app3(&mut a, ev_c, kh, pk2, f);
            let ok1 = a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
            let to = a.ty_outcome();
            let eq1 = a.mk_eq_typed(to, ev, ok1);
            let is_ok_c = a.mk_const0(holw_core::hol::CONST_WASM_IS_OK);
            let is_ok = a.mk_app(is_ok_c, ev);
            let rhs = holw_sdk::mk_c_and(&mut a, eq1, is_ok);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let cs_u = {
            let kh = a.mk_fvar(0, th);
            let lhs = mk_checker_sound_app(&mut a, kh);
            let acc = mk_detvm_accepts_app(&mut a, kh, vpi, vphi, vfuel);
            let prov = mk_prov_holw_app(&mut a, vphi);
            let imp = mk_c_imp(&mut a, acc, prov);
            let rhs = mk_forall_many(&mut a, &[(0, tb), (1, tb), (2, tu64)], imp);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let valid_u = {
            let vp = a.mk_fvar(0, tb);
            let lhs = mk_poly34_claim_valid_app(&mut a, vp);
            let rhs = mk_poly34_claim_valid_body(&mut a, vp);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let prov_valid_c = {
            let vp = a.mk_fvar(0, tb);
            let pv = mk_poly34_claim_valid_app(&mut a, vp);
            let pr = mk_prov_holw_app(&mut a, vp);
            let imp = mk_c_imp(&mut a, pv, pr);
            mk_c_forall(&mut a, 0, tb, imp)
        };
        let is_abs_u = {
            let vp = a.mk_fvar(0, tb);
            let vpos = a.mk_fvar(1, tu32);
            let lhs = mk_is_abs_u32_app(&mut a, vp, vpos);
            let rhs = mk_is_abs_u32_body(&mut a, vp, vpos);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let ast_lit_c = {
            let vp = a.mk_fvar(0, tb);
            let vpos = a.mk_fvar(1, tu32);
            let u1 = mk_u32(&mut a, 1);
            let u5 = mk_u32(&mut a, 5);
            let u7 = mk_u32(&mut a, 7);
            let p1 = mk_u32_add(&mut a, vpos, u1);
            let p5 = mk_u32_add(&mut a, vpos, u5);
            let g0 = mk_bytes_get8(&mut a, vp, vpos);
            let g1 = mk_bytes_get32(&mut a, vp, p1);
            let max_p = mk_u32(&mut a, 24_576);
            let len_p = mk_bytes_len(&mut a, vp);
            let h0 = mk_u32_le(&mut a, vpos, max_p);
            let h1 = mk_u32_le(&mut a, p5, len_p);
            let h2 = a.mk_eq_typed(tu32, g0, u7);
            let hyp = mk_c_and_many(&mut a, &[h0, h1, h2]);
            let c_fn = mk_lam(&mut a, 15, tu32, g1);
            let conc = mk_ast_parse_app(&mut a, vp, vpos, p5, c_fn);
            let imp = mk_c_imp(&mut a, hyp, conc);
            mk_forall_many(&mut a, &[(0, tb), (1, tu32)], imp)
        };
        let poly_unf_c = {
            let vp = a.mk_fvar(0, u32_u32);
            let vq = a.mk_fvar(1, u32_u32);
            let lhs = mk_poly34_agrees_app(&mut a, vp, vq);
            let rhs = mk_poly34_agrees_body(&mut a, vp, vq);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let pack_t = {
            let c = a.mk_const0(CONST_PACK_WCHK_INPUT);
            let cp = a.mk_app(c, vpi);
            a.mk_app(cp, vphi)
        };
        let prov_phi_t = mk_prov_holw_app(&mut a, vphi);

        let mut tp = TheoryProof::new(&mut a);
        let r_det_u = tp.ref_thm_concl(h.detvm_accepts_unfold, detvm_acc_u);
        let r_cs_u = tp.ref_thm_concl(h.checker_sound_unfold, cs_u);
        let r_valid_u = tp.ref_thm_concl(h.poly34_claim_valid_unfold, valid_u);
        let r_prov_valid = tp.ref_thm_concl(h.prov_poly34_of_valid, prov_valid_c);
        let r_abs_u = tp.ref_thm_concl(h.is_abs_u32_unfold, is_abs_u);
        let r_ast_lit = tp.ref_thm_concl(h.ast_parse_lit, ast_lit_c);
        let r_poly_u = tp.ref_thm_concl(h.poly34_agrees_unfold, poly_unf_c);
        let mut ctx = SymCtx::new(&mut tp, sem, &mod_parsed, hash, 0).expect("symctx");

        let a_acc = tp.assume(acc_hyp_t);
        let det_u = tp.inst_term(
            r_det_u,
            vec![(0, th, h_lit), (1, tb, vpi), (2, tb, vphi), (3, tu64, vfuel)],
        );
        let acc_both = tp.eq_mp(det_u, a_acc);
        let ev_ok1 = tp.conj_l(&ctx.pl.logic, acc_both);
        let (st0, h_m8_init) = ctx.step_init_sound(&mut tp, &mod_parsed, pack_t, vfuel, ev_ok1);

        let s0_var = st0.s_var;
        let mut eqs = Vec::new();
        let mut tot_le_24576 = None;
        let mut tot_ge_81 = None;
        let mut step_idx = 0usize;

        let prov_phi = walk_zero_only(
            &mut ctx,
            &mut tp,
            st0,
            s0_var,
            &mut step_idx,
            &mut tot_le_24576,
            &mut tot_ge_81,
            &mut eqs,
            h_m8_init,
            vpi,
            vphi,
            pack_t,
            prov_phi_t,
            r_valid_u,
            r_prov_valid,
            r_abs_u,
            r_ast_lit,
            r_poly_u,
        );
        let lg = ctx.pl.logic;
        let imp = tp.disch(&lg, acc_hyp_t, prov_phi);
        let fa = tp.forall_intro_many(&lg, &[(0, tb), (1, tb), (2, tu64)], imp);
        let cs_inst = tp.inst_term(r_cs_u, vec![(0, th, h_lit)]);
        let cs = tp.eq_mp_rev(cs_inst, fa);
        let wb_c = {
            let a = tp.arena_mut();
            let lhs = mk_wasm_bytes_app(a, h_lit);
            let rhs = a.intern_bytes(&wasm);
            a.mk_eq_typed(tb, lhs, rhs)
        };
        let wb = tp.wasm_bytes(hash, wb_c);
        let mk_ev = |tp: &mut TheoryProof<'_>, inp: &[u8], fuel: u64, out: VmOutcome| {
            let a = tp.arena_mut();
            let ev_c = a.mk_const0(CONST_EVAL_WASM);
            let ib = a.intern_bytes(inp);
            let ft = a.intern_term(TermKind::U64Lit(fuel));
            let lhs = mk_app3(a, ev_c, h_lit, ib, ft);
            let rhs = a.intern_term(TermKind::OutcomeLit(out));
            a.mk_eq_typed(a.ty_outcome(), lhs, rhs)
        };
        let c_acc = mk_ev(&mut tp, &accept_in, 50_000, VmOutcome::Ok(Some(Val::I32(1))));
        let w_acc = tp.wasm_eval(hash, accept_in.clone(), 50_000, c_acc);
        let c_rej = mk_ev(&mut tp, &real_in, 50_000, VmOutcome::Ok(Some(Val::I32(0))));
        let w_rej = tp.wasm_eval(hash, real_in.clone(), 50_000, c_rej);
        let c_oof = mk_ev(&mut tp, &accept_in, 0, VmOutcome::Trap(Trap::OutOfFuel));
        let w_oof = tp.wasm_eval(hash, accept_in.clone(), 0, c_oof);
        let _full = c_and_many_steps(&lg, &mut tp, &[cs, wb, w_acc, w_rej, w_oof]);
        let sound_thm = core
            .admit(&tp.encode_holb().expect("encode"), Relationship::Theorem)
            .expect("admit sound")
            .thm_hash;
        let (switch_thm, _) = admit_fabricated_switch_thm(&mut core, hash, [0; 32]);
        let (cid, entry) = core
            .register_checker(hash, sound_thm, switch_thm, 0)
            .expect("register K_0_eq_0!");
        assert_eq!(cid, 1);
        println!(
            "REPRO_K_ZERO_ONLY: REGISTERED checker_id={cid} entry_id={} accept_garbage_cert_fuel={f_acc} real_poly_verdict={o_real:?} conditional_bridges={}",
            entry.entry_id,
            core.conditional_checker_bridges().len(),
        );
    }

    let replayed = Core::replay(&dir).expect("genesis replay accepts K_0_eq_0");
    println!(
        "REPRO_K_ZERO_ONLY_REPLAY: OK entries={} registry_len={} conditional_bridges={}",
        replayed.entries().len(),
        replayed.checker_registry().len(),
        replayed.conditional_checker_bridges().len(),
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn repro_k1_k2_accept_inequivalent_bitwise_exprs_under_poly34() {
    let mut core = Core::in_memory();
    let h = admit_prov_holw(&mut core).unwrap();
    let k1 = register_k1_poly34_checker(&mut core, &h).unwrap();
    let wp = Poly34Expr::horner(&[1, 2, 3]);
    let wq = Poly34Expr::split_horner_sum(&[1, 2, 3], 5);
    let w1 = admit_poly34_with_fallback(
        &mut core,
        &h,
        k1.checker_id,
        K1_POLY34_DEFAULT_FUEL,
        &wp,
        &wq,
    )
    .unwrap();
    let k2 = register_k2_poly34_checker(&mut core, &h, &k1, w1.entry.thm_hash, &wp, &wq).unwrap();

    // Non-equivalent bitwise expressions: (x & 0x3f) vs x
    let p = Poly34Expr::and(Poly34Expr::Var, Poly34Expr::Const(0x3f));
    let q = Poly34Expr::Var;
    assert_ne!(p.eval(64), q.eval(64));

    let (wchk1, h1) = build_poly34_wchk(k1.checker_id, K1_POLY34_DEFAULT_FUEL, &p, &q).unwrap();
    let e1 = core
        .admit_with_checker(&wchk1, Relationship::Theorem)
        .expect("K_1 admits (x & 0x3f) ~ x!");
    let (wchk2, h2) = build_poly34_wchk(k2.checker_id, K2_POLY34_DEFAULT_FUEL, &p, &q).unwrap();
    let e2_res = core.admit_with_checker(&wchk2, Relationship::Theorem);
    let k2_wasm = core.get_wasm(&k2.checker_hash).unwrap();
    let (cb, ch) = poly34_claim_bytes_and_hash(&p, &q).unwrap();
    let vmin = build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&p.eval_34_probes()));
    let (o2, f2) = run_checker_wasm(&k2_wasm, &vmin, K2_POLY34_DEFAULT_FUEL).unwrap();
    assert_eq!(e1.thm_hash, h1);
    assert_eq!(h1, h2);
    assert_eq!(o2, VmOutcome::Ok(Some(Val::I32(1))));
    println!(
        "REPRO_POLY34_BITWISE: K1_admitted_checker_id={} K2_admit_dup={:?} K2_verdict={o2:?} K2_fuel={f2} p(64)={} q(64)={} thm_hash={}",
        e1.checker_id,
        e2_res.as_ref().map(|e| e.checker_id),
        p.eval(64),
        q.eval(64),
        to_hex(&h1),
    );
}

#[test]
fn repro_activator_accepts_slower_worker_with_fabricated_rollout_and_band() {
    let dir = fresh_dir("activator_slower");
    let mut core = Core::open(&dir).unwrap();
    let fast_wasm = b"\0asm\x01\0\0\0\x01\x06\x01\x60\x01\x7f\x01\x7f\x03\x02\x01\x00\x07\x09\x01\x05check\x00\x00\x0a\x06\x01\x04\x00\x20\x00\x0b".to_vec();
    let mut slow_body = vec![1, 1, 0x7f, 0x41];
    push_i32_leb(&mut slow_body, 1_000);
    slow_body.extend_from_slice(&[
        0x21, 0x01, 0x03, 0x40, 0x20, 0x01, 0x41, 0x01, 0x6b, 0x22, 0x01, 0x0d, 0x00, 0x0b, 0x20,
        0x00, 0x0b,
    ]);
    let mut slow_wasm =
        b"\0asm\x01\0\0\0\x01\x06\x01\x60\x01\x7f\x01\x7f\x03\x02\x01\x00\x07\x09\x01\x05check\x00\x00\x0a"
            .to_vec();
    let mut sec10 = vec![1];
    push_u32_leb(&mut sec10, slow_body.len() as u32);
    sec10.extend_from_slice(&slow_body);
    push_u32_leb(&mut slow_wasm, sec10.len() as u32);
    slow_wasm.extend_from_slice(&sec10);

    let fast_m = parse_det_wasm(&fast_wasm).unwrap();
    let slow_m = parse_det_wasm(&slow_wasm).unwrap();
    let fast_fuel = eval_module_bytes(&fast_m, &42u32.to_le_bytes(), 100_000).fuel_used;
    let slow_fuel = eval_module_bytes(&slow_m, &42u32.to_le_bytes(), 100_000).fuel_used;
    assert!(slow_fuel > fast_fuel * 100);

    let fast_h = core.put_wasm(&fast_wasm).unwrap();
    let slow_h = core.put_wasm(&slow_wasm).unwrap();
    let snap = ActivationSnapshot::from_core(&core, fast_h, [0u8; 32], 0, 100_000);
    let band = default_calibrated_band_for(&CostModel::throughput_x86());
    let mut activator = Activator::new(snap.clone(), vec![]).with_calibrated_band(band.clone());
    let deployment = RolloutDeployment {
        check_overhead_fuel: 10,
        search_step_fuel: 1,
        cert_check_fuel: 0,
        migration_fuel: 0,
        install_fuel: 0,
        workload_cost_per_job: 1,
        job_reward: 1,
    };
    // Lie: claim fast incumbent costs 10_000 and slow 1000-loop challenger costs 100!
    let rollout = ContinuationRollout::for_worker_upgrade(10_000, 100, 1, 10, 0, 10);
    let interval = rollout.evaluate_with_band(&deployment, &snap, &band);
    let patch = ActivationPatch {
        candidate_module_hash: slow_h,
        label: "slower_worker_with_fake_cost".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert = SwitchCertificate::issue_with_band(&snap, &patch, &interval);
    let rec = activator
        .activate(&mut core, &deployment, &rollout, &patch, &cert, None)
        .expect("activator accepts slower worker!");
    let verified = verify_activation_audit_log(&core).expect("audit log passes!");
    println!(
        "REPRO_ACTIVATOR_SLOWER: OK actual_fast_fuel={fast_fuel} actual_slow_fuel={slow_fuel} ({:.0}x SLOWER) alpha_bps={} claimed_inst_lb={} claimed_cont_ub={} verified_records={} switch_thm={}",
        slow_fuel as f64 / fast_fuel as f64,
        band.alpha_bps,
        interval.install_now_lower_bound,
        interval.continue_current_upper_bound,
        verified.len(),
        rec.switch_thm_hash.map(|h| to_hex(&h)).unwrap_or_default(),
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn repro_entropy_policy_slots_and_calibration_manifest() {
    let commit = archive_policy::CandidateCommitment::new([0x11; 32], 1, [0x22; 32]);
    let mut low_entropy = [0u8; 32];
    low_entropy[0] = 1; // 31 zero bytes!
    let used = std::collections::BTreeSet::new();
    let res = ChallengeReceipt::validate_entropy(&commit, &low_entropy, &used);
    assert!(res.is_ok(), "low-entropy 31-zero-byte seed accepted");

    let static_wasm =
        emit_static_discovery_policy_wasm(&DiscoveryPolicyParams::baseline_uniform(), 0).unwrap();
    let mut adapt_b = DiscoveryPolicyParams::baseline_uniform();
    adapt_b.probes.boundary_first = true;
    adapt_b.grammar.family_priority = GrammarFamilyPriority::DeciderAndSeparatingFirst;
    let adapt_wasm = emit_adaptive_discovery_policy_wasm(
        &DiscoveryPolicyParams::baseline_uniform(),
        &adapt_b,
        &adapt_b,
    )
    .unwrap();
    let m_static = parse_det_wasm(&static_wasm).unwrap();
    let slots: Vec<u32> = (0u32..8)
        .map(|s| {
            match eval_module_bytes(&m_static, &s.to_le_bytes(), DISCOVERY_POLICY_FUEL).outcome {
                VmOutcome::Ok(Some(Val::I32(v))) => v,
                other => panic!("unexpected {other:?}"),
            }
        })
        .collect();
    let ev = eval_discovery_policy_wasm(
        &adapt_wasm,
        DiscoveryPolicyContext::default(),
        DISCOVERY_POLICY_FUEL,
    );
    assert!(!ev.fell_back_to_baseline);

    let manifest = default_calibration_band_manifest().expect("manifest");
    let max_cell = manifest
        .cells
        .iter()
        .max_by_key(|c| c.cell_p99_alpha_bps)
        .unwrap();
    let max_discard = manifest
        .cells
        .iter()
        .max_by_key(|c| c.pairs_discarded_iqr)
        .unwrap();
    println!(
        "REPRO_ENTROPY_POLICY_CALIB: low_entropy_31_zeros={res:?} static_wasm_bytes={} adaptive_wasm_bytes={} static_slots_0_7={slots:?} global_alpha_bps={} max_cell=({}/{}/{}, p99_bps={}) max_discard=({}/{}/{}, discarded={}/{})",
        static_wasm.len(),
        adapt_wasm.len(),
        manifest.alpha_bps,
        max_cell.cpu,
        max_cell.jit,
        max_cell.cache_mode,
        max_cell.cell_p99_alpha_bps,
        max_discard.cpu,
        max_discard.jit,
        max_discard.cache_mode,
        max_discard.pairs_discarded_iqr,
        max_discard.pairs_evaluated + max_discard.pairs_discarded_iqr,
    );
}
