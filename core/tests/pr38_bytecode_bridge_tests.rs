#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    AxiomSet, FoundationalAxiomKind, HolArena, HolError, Kernel, ProofOp, TermId, TermKind,
    CONST_ENCODE_I32_LE, CONST_EVAL_WASM, CONST_OUTCOME_OK_I32, CONST_WASM_IS_OK,
    CONST_WASM_STEP,
};
use holw_core::holb::{decode_holb, encode_holb, HOLB_MAGIC};
use holw_core::isa::{decode_alu, ALU_TABLE};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_core::wasm::{
    eval_module_bytes, lift_straight_line_i32, parse_det_wasm, ParseError, Trap, Val,
    VmMemoryConfig, VmOutcome,
};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind, WasmBridgeAxiomKind};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("holw_pr38_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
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

fn build_i32_i32_wasm(extra_i32_locals: u32, body: &[u8]) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut out, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_section(&mut out, 3, &[1, 0]);
    push_section(&mut out, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    let mut fbody = Vec::new();
    if extra_i32_locals == 0 {
        push_u32_leb(&mut fbody, 0);
    } else {
        push_u32_leb(&mut fbody, 1);
        push_u32_leb(&mut fbody, extra_i32_locals);
        fbody.push(0x7f);
    }
    fbody.extend_from_slice(body);
    fbody.push(0x0b);
    let mut code = vec![1];
    push_u32_leb(&mut code, fbody.len() as u32);
    code.extend_from_slice(&fbody);
    push_section(&mut out, 10, &code);
    out
}

/// 10-instruction straight-line `.wasm` verifier (`(i32) -> (i32)`, 1 extra local, fuel = 11):
/// `((x * (3 - 2)) & (x * (3 - 2))) == 0`
fn wasm_verifier_10_ops() -> Vec<u8> {
    let mut body = Vec::new();
    body.extend_from_slice(&[
        0x20, 0x00, // 1. local.get 0
        0x41, 0x03, // 2. i32.const 3
        0x41, 0x02, // 3. i32.const 2
        0x6b,       // 4. i32.sub
        0x6c,       // 5. i32.mul
        0x22, 0x01, // 6. local.tee 1
        0x20, 0x01, // 7. local.get 1
        0x71,       // 8. i32.and
        0x41, 0x00, // 9. i32.const 0
        0x46,       // 10. i32.eq
    ]);
    build_i32_i32_wasm(1, &body)
}

/// Optimized 2-instruction `.wasm` verifier (`local.get 0; i32.eqz`, fuel = 3).
fn wasm_verifier_opt_2_ops() -> Vec<u8> {
    build_i32_i32_wasm(0, &[0x20, 0x00, 0x45])
}

fn mk_step(a: &mut HolArena, op: SymbolicAluOp, lhs: TermId, rhs: TermId) -> TermId {
    let c = a.mk_const0(CONST_WASM_STEP);
    let op_t = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    let t1 = a.mk_app(c, op_t);
    let t2 = a.mk_app(t1, lhs);
    a.mk_app(t2, rhs)
}

fn mk_eval_x(a: &mut HolArena, h: Hash, x: TermId, fuel: u64) -> TermId {
    let ev = a.mk_const0(CONST_EVAL_WASM);
    let enc = a.mk_const0(CONST_ENCODE_I32_LE);
    let enc_x = a.mk_app(enc, x);
    let h_t = a.intern_term(TermKind::HashLit(h));
    let f_t = a.intern_term(TermKind::U64Lit(fuel));
    let t1 = a.mk_app(ev, h_t);
    let t2 = a.mk_app(t1, enc_x);
    a.mk_app(t2, f_t)
}

fn mk_ok_i32(a: &mut HolArena, y: TermId) -> TermId {
    let c = a.mk_const0(CONST_OUTCOME_OK_I32);
    a.mk_app(c, y)
}

/// Builds a self-contained `.holb` proof (zero prelude dependencies, primitive `mk_and`/`mk_forall`)
/// of the universal productive equivalence between `wasm_verifier_10_ops` (fuel 11) and
/// `wasm_verifier_opt_2_ops` (fuel 3):
///
/// `⊢ ∀x: U32. EVAL_WASM(m1, ENCODE_I32_LE(x), 11) = EVAL_WASM(m2, ENCODE_I32_LE(x), 3) ∧ WASM_IS_OK(EVAL_WASM(m1, ENCODE_I32_LE(x), 11))`
fn build_self_contained_equiv_holb(m1: Hash, f1: u64, m2: Hash, f2: u64, include_is_ok: bool) -> Vec<u8> {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let u = a.ty_u32();
    let o = a.ty_outcome();
    let x = a.mk_fvar(0, u);
    let bv0 = a.mk_bvar(0, u);

    let c3 = a.intern_term(TermKind::U32Lit(3));
    let c2 = a.intern_term(TermKind::U32Lit(2));
    let c1 = a.intern_term(TermKind::U32Lit(1));
    let c0 = a.intern_term(TermKind::U32Lit(0));

    let sub32 = mk_step(&mut a, SymbolicAluOp::I32Sub, c3, c2);
    let t_x = mk_step(&mut a, SymbolicAluOp::I32Mul, x, sub32);
    let d1_bv0 = {
        let t_b = mk_step(&mut a, SymbolicAluOp::I32Mul, bv0, sub32);
        let and_b = mk_step(&mut a, SymbolicAluOp::I32And, t_b, t_b);
        mk_step(&mut a, SymbolicAluOp::I32Eq, and_b, c0)
    };
    let d2_x = mk_step(&mut a, SymbolicAluOp::I32Eqz, x, c0);
    let d2_bv0 = mk_step(&mut a, SymbolicAluOp::I32Eqz, bv0, c0);

    let eval1_bv0 = mk_eval_x(&mut a, m1, bv0, f1);
    let eval2_bv0 = mk_eval_x(&mut a, m2, bv0, f2);
    let eval1_x = mk_eval_x(&mut a, m1, x, f1);
    let eval2_x = mk_eval_x(&mut a, m2, x, f2);
    let ok_d1_bv0 = mk_ok_i32(&mut a, d1_bv0);
    let ok_d2_bv0 = mk_ok_i32(&mut a, d2_bv0);
    let lhs1 = a.mk_abs(u, eval1_bv0);
    let rhs1 = a.mk_abs(u, ok_d1_bv0);
    let lhs2 = a.mk_abs(u, eval2_bv0);
    let rhs2 = a.mk_abs(u, ok_d2_bv0);

    let ok_c = a.mk_const0(CONST_OUTCOME_OK_I32);
    let is_ok_c = a.mk_const0(CONST_WASM_IS_OK);
    let eq_o = a.mk_eq_const(o);
    let step_c = a.mk_const0(CONST_WASM_STEP);
    let mul_head = {
        let op = a.intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Mul.opcode_byte())));
        let m = a.mk_app(step_c, op);
        a.mk_app(m, x)
    };
    let eq_head = {
        let op = a.intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Eq.opcode_byte())));
        a.mk_app(step_c, op)
    };
    let eq_u = a.mk_eq_const(u);

    let mut ops = Vec::new();
    let mut emit = |op: ProofOp| -> u32 {
        let id = ops.len() as u32;
        ops.push(op);
        id
    };
    let sym = |ops: &mut Vec<ProofOp>, eq_th: u32, lhs_tm: TermId, eq_const: TermId| -> u32 {
        let mut e = |op: ProofOp| -> u32 {
            let id = ops.len() as u32;
            ops.push(op);
            id
        };
        let r_eq = e(ProofOp::Refl(eq_const));
        let c1_s = e(ProofOp::MkComb(r_eq, eq_th));
        let r_l = e(ProofOp::Refl(lhs_tm));
        let c2_s = e(ProofOp::MkComb(c1_s, r_l));
        e(ProofOp::EqMp { eq_thm: c2_s, p_thm: r_l })
    };

    // Bridge m1 at x -> eval1_x = OUTCOME_OK_I32(D1(x))
    let b1 = emit(ProofOp::WasmBridge { module_hash: m1, fuel: f1 });
    let rx = emit(ProofOp::Refl(x));
    let app1 = emit(ProofOp::MkComb(b1, rx));
    let bl1 = emit(ProofOp::Beta { abs: lhs1, arg: x });
    let br1 = emit(ProofOp::Beta { abs: rhs1, arg: x });
    let app_lhs1 = a.mk_app(lhs1, x);
    let bl1_s = sym(&mut ops, bl1, app_lhs1, eq_o);
    let t1 = ops.len() as u32;
    ops.push(ProofOp::Trans(bl1_s, app1));
    let e1_eq_d1 = ops.len() as u32;
    ops.push(ProofOp::Trans(t1, br1));

    // Bridge m2 at x -> eval2_x = OUTCOME_OK_I32(D2(x))
    let b2 = ops.len() as u32;
    ops.push(ProofOp::WasmBridge { module_hash: m2, fuel: f2 });
    let app2 = ops.len() as u32;
    ops.push(ProofOp::MkComb(b2, rx));
    let bl2 = ops.len() as u32;
    ops.push(ProofOp::Beta { abs: lhs2, arg: x });
    let br2 = ops.len() as u32;
    ops.push(ProofOp::Beta { abs: rhs2, arg: x });
    let app_lhs2 = a.mk_app(lhs2, x);
    let bl2_s = sym(&mut ops, bl2, app_lhs2, eq_o);
    let t2 = ops.len() as u32;
    ops.push(ProofOp::Trans(bl2_s, app2));
    let e2_eq_d2 = ops.len() as u32;
    ops.push(ProofOp::Trans(t2, br2));

    // Derive D1(x) = D2(x)
    let sub_eval = ops.len() as u32;
    ops.push(ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
        WasmAxiomKind::AluStepEval { op: SymbolicAluOp::I32Sub, a: 3, b: 2 },
    )));
    let r_mul = ops.len() as u32;
    ops.push(ProofOp::Refl(mul_head));
    let t_eq_mul1 = ops.len() as u32;
    ops.push(ProofOp::MkComb(r_mul, sub_eval));
    let mul_id = ops.len() as u32;
    ops.push(ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
        WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Mul),
    )));
    let t_eq_x = ops.len() as u32;
    ops.push(ProofOp::Trans(t_eq_mul1, mul_id));
    let and_id = ops.len() as u32;
    ops.push(ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
        WasmAxiomKind::AluIdentity(SymbolicAluOp::I32And),
    )));
    let and_tt = ops.len() as u32;
    ops.push(ProofOp::InstTerm { subst: vec![(0, u, t_x)], thm: and_id });
    let and_eq_x = ops.len() as u32;
    ops.push(ProofOp::Trans(and_tt, t_eq_x));
    let r_eqh = ops.len() as u32;
    ops.push(ProofOp::Refl(eq_head));
    let eq_arg = ops.len() as u32;
    ops.push(ProofOp::MkComb(r_eqh, and_eq_x));
    let r_c0 = ops.len() as u32;
    ops.push(ProofOp::Refl(c0));
    let d1_eq_eq0 = ops.len() as u32;
    ops.push(ProofOp::MkComb(eq_arg, r_c0));
    let eqz_id = ops.len() as u32;
    ops.push(ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
        WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Eqz),
    )));
    let eq0_eq_eqz = sym(&mut ops, eqz_id, d2_x, eq_u);
    let d1_eq_d2 = ops.len() as u32;
    ops.push(ProofOp::Trans(d1_eq_eq0, eq0_eq_eqz));

    // eval1_x = OUTCOME_OK_I32(D2(x)) = eval2_x
    let r_okc = ops.len() as u32;
    ops.push(ProofOp::Refl(ok_c));
    let ok_d_eq = ops.len() as u32;
    ops.push(ProofOp::MkComb(r_okc, d1_eq_d2));
    let e1_eq_ok2 = ops.len() as u32;
    ops.push(ProofOp::Trans(e1_eq_d1, ok_d_eq));
    let ok2_eq_e2 = sym(&mut ops, e2_eq_d2, eval2_x, eq_o);
    let e1_eq_e2 = ops.len() as u32;
    ops.push(ProofOp::Trans(e1_eq_ok2, ok2_eq_e2));

    let id_b = {
        let bv = a.mk_bvar(0, b);
        a.mk_abs(b, bv)
    };
    let truth_prim = ops.len() as u32;
    ops.push(ProofOp::Refl(id_b));

    let body_th = if include_is_ok {
        // WASM_IS_OK(eval1_x) via OkIsOk
        let ok_ax = ops.len() as u32;
        ops.push(ProofOp::FoundationalAxiom(FoundationalAxiomKind::WasmBridge(
            WasmBridgeAxiomKind::OkIsOk,
        )));
        let ok_d2 = ops.len() as u32;
        ops.push(ProofOp::InstTerm { subst: vec![(0, u, d2_x)], thm: ok_ax });
        let ok2_eq_e1 = sym(&mut ops, e1_eq_ok2, eval1_x, eq_o);
        let r_is_ok = ops.len() as u32;
        ops.push(ProofOp::Refl(is_ok_c));
        let is_ok_eq = ops.len() as u32;
        ops.push(ProofOp::MkComb(r_is_ok, ok2_eq_e1));
        let is_ok_e1 = ops.len() as u32;
        ops.push(ProofOp::EqMp { eq_thm: is_ok_eq, p_thm: ok_d2 });

        // Primitive conjunction: (e1_eq_e2 ∧ is_ok_e1) = (\f:b->b->b. f p q) = (\f. f T T)
        let bb = a.ty_fun(b, b);
        let bbb = a.ty_fun(b, bb);
        let f_var = a.mk_fvar(99, bbb);
        let p_eq_t = ops.len() as u32;
        ops.push(ProofOp::DeductAntisym(e1_eq_e2, truth_prim));
        let q_eq_t = ops.len() as u32;
        ops.push(ProofOp::DeductAntisym(is_ok_e1, truth_prim));
        let r_f = ops.len() as u32;
        ops.push(ProofOp::Refl(f_var));
        let fp = ops.len() as u32;
        ops.push(ProofOp::MkComb(r_f, p_eq_t));
        let fpq = ops.len() as u32;
        ops.push(ProofOp::MkComb(fp, q_eq_t));
        let conj_th = ops.len() as u32;
        ops.push(ProofOp::Abs { fvar_id: 99, ty: bbb, thm: fpq });
        conj_th
    } else {
        e1_eq_e2
    };

    // Primitive forall: (\x: U32. body) = (\x: U32. T)
    let body_eq_t = ops.len() as u32;
    ops.push(ProofOp::DeductAntisym(body_th, truth_prim));
    ops.push(ProofOp::Abs { fvar_id: 0, ty: u, thm: body_eq_t });

    let _ = c1;
    encode_holb(&a, &ops).expect("encode self-contained equiv holb")
}

#[test]
fn bridge_constants_axioms_and_symbolic_alu_op_alignment() {
    assert_eq!(AxiomSet::WASM_BYTECODE_BRIDGE, AxiomSet(1 << 5));
    assert_eq!(
        AxiomSet::WASM_BYTECODE_BRIDGE.0 & AxiomSet::WASM_SMALL_STEP.0,
        0,
        "WASM_BYTECODE_BRIDGE must never be folded under WASM_SMALL_STEP"
    );
    assert_eq!(
        ALLOWED_FOUNDATIONAL_AXIOMS,
        0x3f,
        "expected exact 6 approved foundational axiom bits (0x3f)"
    );

    let mut k = Kernel::new();
    let a = k.arena();
    assert_eq!(CONST_ENCODE_I32_LE, 6);
    assert_eq!(CONST_OUTCOME_OK_I32, 7);
    assert!(a.has_const(CONST_ENCODE_I32_LE));
    assert!(a.has_const(CONST_OUTCOME_OK_I32));
    assert_eq!(a.const_arity(CONST_ENCODE_I32_LE), Some(0));
    assert_eq!(a.const_arity(CONST_OUTCOME_OK_I32), Some(0));

    let enc_sig = a.const_sig(CONST_ENCODE_I32_LE).expect("enc sig");
    assert_eq!(a.dest_fun(enc_sig.ty), Ok((a.ty_u32(), a.ty_bytes())));
    let ok_sig = a.const_sig(CONST_OUTCOME_OK_I32).expect("ok sig");
    assert_eq!(a.dest_fun(ok_sig.ty), Ok((a.ty_u32(), a.ty_outcome())));

    // Both bridge grounding axioms emit strictly under WASM_BYTECODE_BRIDGE
    for bk in [WasmBridgeAxiomKind::OkIsOk, WasmBridgeAxiomKind::OkNeqOof] {
        let holb = encode_holb(
            &HolArena::new(),
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::WasmBridge(bk))],
        )
        .expect("encode bridge axiom");
        let (_, thm) = k.verify_holb(&holb).expect("verify bridge axiom");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms, AxiomSet::WASM_BYTECODE_BRIDGE);
        assert!(thm.used_modules.is_empty());
        assert_eq!(k.arena().type_of(thm.concl), Ok(k.arena().ty_bool()));
    }

    // All 14 SymbolicAluOps match ALU_TABLE bidirectionally; non-symbolic ops return None
    let mut matched = 0usize;
    for spec in ALU_TABLE {
        if let Some(sym) = SymbolicAluOp::from_alu_op(spec.op) {
            matched += 1;
            assert_eq!(sym.to_alu_op(), spec.op);
            assert_eq!(sym.opcode_byte(), spec.byte);
            assert_eq!(decode_alu(spec.byte), Some(spec.op));
            assert_eq!(sym.is_unary(), spec.arity == 1);
        }
    }
    assert_eq!(matched, SymbolicAluOp::ALL.len());
}

#[test]
fn lifts_all_14_symbolic_alu_ops_and_locals_with_exact_detvm_parity() {
    // Straight-line module using ALL 14 pure SymbolicAluOps + local.get/set/tee + i32.const + drop + nop
    let mut body = Vec::new();
    body.push(0x01); // nop
    body.extend_from_slice(&[0x20, 0x00]); // local.get 0
    body.extend_from_slice(&[0x22, 0x01]); // local.tee 1
    body.push(0x41);
    push_i32_leb(&mut body, 0x1357);
    body.push(0x6a); // i32.add
    body.extend_from_slice(&[0x21, 0x02]); // local.set 2
    body.extend_from_slice(&[0x20, 0x02]); // local.get 2
    body.extend_from_slice(&[0x20, 0x01]); // local.get 1
    body.push(0x6b); // i32.sub
    body.push(0x41);
    push_i32_leb(&mut body, 3);
    body.push(0x6c); // i32.mul
    body.extend_from_slice(&[0x20, 0x01]); // local.get 1
    body.push(0x73); // i32.xor
    body.push(0x41);
    push_i32_leb(&mut body, 0x0fff_0ff0);
    body.push(0x71); // i32.and
    body.extend_from_slice(&[0x20, 0x02]); // local.get 2
    body.push(0x72); // i32.or
    body.push(0x41);
    push_i32_leb(&mut body, 5);
    body.push(0x74); // i32.shl
    body.push(0x41);
    push_i32_leb(&mut body, 2);
    body.push(0x76); // i32.shr_u
    body.extend_from_slice(&[0x22, 0x03]); // local.tee 3
    body.extend_from_slice(&[0x20, 0x04]); // local.get 4 (zero-initialized!)
    body.push(0x1a); // drop
    // Chain all 6 comparisons (eq, ne, lt_u, le_s, ge_u, eqz) via xor/add
    body.extend_from_slice(&[0x20, 0x03, 0x41, 0x00, 0x46]); // i32.eq
    body.push(0x6a); // i32.add
    body.extend_from_slice(&[0x20, 0x03, 0x41, 0x07, 0x47]); // i32.ne
    body.push(0x73); // i32.xor
    body.extend_from_slice(&[0x20, 0x03, 0x20, 0x01, 0x49]); // i32.lt_u
    body.push(0x6a); // i32.add
    body.extend_from_slice(&[0x20, 0x03, 0x20, 0x02, 0x4c]); // i32.le_s
    body.push(0x6a); // i32.add
    body.extend_from_slice(&[0x20, 0x03, 0x20, 0x01, 0x4f]); // i32.ge_u
    body.push(0x6a); // i32.add
    body.extend_from_slice(&[0x20, 0x01, 0x45]); // i32.eqz
    body.push(0x6a); // i32.add

    let wasm = build_i32_i32_wasm(4, &body);
    let parsed = parse_det_wasm(&wasm).expect("parse all-14 wasm");
    let lifted = lift_straight_line_i32(&parsed, VmMemoryConfig::default_4mib())
        .expect("lift all-14 wasm");

    // Verify exact DetVm parity on 256 boundary + pseudo-random inputs
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut probes = vec![0u32, 1, 2, 7, 42, i32::MAX as u32, i32::MIN as u32, u32::MAX];
    while probes.len() < 256 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        probes.push(state as u32);
    }
    for x in probes {
        let expected = lifted.eval(x).expect("symbolic eval");
        let low = eval_module_bytes(&parsed, &x.to_le_bytes(), lifted.required_fuel - 1);
        assert_eq!(low.outcome, VmOutcome::Trap(Trap::OutOfFuel));
        let ok = eval_module_bytes(&parsed, &x.to_le_bytes(), lifted.required_fuel);
        assert_eq!(ok.outcome, VmOutcome::Ok(Some(Val::I32(expected))));
        assert_eq!(ok.fuel_used, lifted.required_fuel);
    }

    // Admit through Core via ProofOp::WasmBridge and verify closed theorem + metadata
    let mut core = Core::in_memory();
    let mh = core.put_wasm(&wasm).expect("put wasm");
    let holb = encode_holb(
        &HolArena::new(),
        &[ProofOp::WasmBridge {
            module_hash: mh,
            fuel: lifted.required_fuel,
        }],
    )
    .expect("encode bridge holb");
    let entry = core
        .admit(
            &holb,
            Relationship::ResourceBound {
                module_hash: mh,
                max_fuel: lifted.required_fuel,
            },
        )
        .expect("admit bridge resource bound");
    assert_eq!(entry.used_axioms, AxiomSet::WASM_BYTECODE_BRIDGE.0);
    assert_eq!(entry.used_modules, vec![mh]);
    let thm = core.kernel().get_thm(&entry.thm_hash).expect("thm present");
    assert!(thm.hyps.is_empty());
    assert!(!core.kernel().arena().terms.has_fvar(thm.concl));
}

#[test]
fn positive_universal_10op_verifier_and_2module_equiv_admit_and_replay() {
    let dir = fresh_temp_dir("equiv_replay");
    let (h1, h2, eq_thm_hash) = {
        let mut core = Core::open(&dir).expect("open cas");
        let h1 = core.put_wasm(&wasm_verifier_10_ops()).expect("put m1");
        let h2 = core.put_wasm(&wasm_verifier_opt_2_ops()).expect("put m2");
        let holb = build_self_contained_equiv_holb(h1, 11, h2, 3, true);
        let entry = core
            .admit(
                &holb,
                Relationship::Equivalent {
                    lhs_hash: h1,
                    rhs_hash: h2,
                },
            )
            .expect("admit universal productive equiv");
        assert_eq!(
            entry.used_axioms,
            AxiomSet::WASM_BYTECODE_BRIDGE.0 | AxiomSet::WASM_SMALL_STEP.0
        );
        assert_eq!(entry.used_modules.len(), 2);
        assert!(entry.used_modules.contains(&h1));
        assert!(entry.used_modules.contains(&h2));
        (h1, h2, entry.thm_hash)
    };

    let replayed = Core::replay(&dir).expect("clean-slate replay");
    assert_eq!(replayed.wasm_count(), 2);
    let e = replayed.by_thm(&eq_thm_hash).expect("replayed equiv entry");
    assert_eq!(
        e.relationship,
        Relationship::Equivalent {
            lhs_hash: h1,
            rhs_hash: h2,
        }
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_1_wrong_fuel_budget_rejected_with_complete_rollback() {
    let mut core = Core::in_memory();
    let mh = core.put_wasm(&wasm_verifier_10_ops()).expect("put m1");
    let pre_ty = core.kernel().arena().types.len();
    let pre_tm = core.kernel().arena().terms.len();

    for bad_fuel in [0u64, 1, 10] {
        let holb = encode_holb(
            &HolArena::new(),
            &[ProofOp::WasmBridge {
                module_hash: mh,
                fuel: bad_fuel,
            }],
        )
        .expect("encode");
        let err = core
            .admit(&holb, Relationship::Theorem)
            .expect_err("insufficient fuel must fail");
        assert!(matches!(
            err,
            CoreError::Hol(HolError::InvalidHolb("wasm bridge: insufficient fuel"))
        ));
        assert_eq!(core.kernel().arena().types.len(), pre_ty);
        assert_eq!(core.kernel().arena().terms.len(), pre_tm);
    }

    // Valid bridge proof at fuel=11 fails ResourceBound with max_fuel=10
    let ok_holb = encode_holb(
        &HolArena::new(),
        &[ProofOp::WasmBridge {
            module_hash: mh,
            fuel: 11,
        }],
    )
    .expect("encode ok");
    let err_rb = core
        .admit(
            &ok_holb,
            Relationship::ResourceBound {
                module_hash: mh,
                max_fuel: 10,
            },
        )
        .expect_err("max_fuel < bridge fuel must fail");
    assert!(matches!(err_rb, CoreError::UnboundRelationship(_)));
    assert_eq!(core.entries().len(), 0);
}

#[test]
fn negative_2_shared_out_of_fuel_and_non_productive_equiv_rejected() {
    let mut core = Core::in_memory();
    let m1 = core
        .put_wasm(&build_i32_i32_wasm(0, &[0x20, 0x00, 0x41, 0x01, 0x6a]))
        .expect("put x+1");
    let m2 = core
        .put_wasm(&build_i32_i32_wasm(0, &[0x20, 0x00, 0x41, 0x63, 0x6b]))
        .expect("put x-99");

    // Low fuel (0, 1, 2, 3) traps OutOfFuel on both modules -> WasmBridge rejects both!
    for f in [0u64, 1, 2, 3] {
        let h1 = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: m1, fuel: f }])
            .expect("enc1");
        let h2 = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: m2, fuel: f }])
            .expect("enc2");
        assert!(matches!(
            core.admit(&h1, Relationship::Theorem),
            Err(CoreError::Hol(HolError::InvalidHolb("wasm bridge: insufficient fuel")))
        ));
        assert!(matches!(
            core.admit(&h2, Relationship::Theorem),
            Err(CoreError::Hol(HolError::InvalidHolb("wasm bridge: insufficient fuel")))
        ));
    }

    // Even for genuinely equivalent modules, omitting WASM_IS_OK rejects Relationship::Equivalent!
    let v10 = core.put_wasm(&wasm_verifier_10_ops()).expect("put v10");
    let opt2 = core.put_wasm(&wasm_verifier_opt_2_ops()).expect("put opt2");
    let no_is_ok_holb = build_self_contained_equiv_holb(v10, 11, opt2, 3, false);
    assert!(
        matches!(
            core.admit(
                &no_is_ok_holb,
                Relationship::Equivalent {
                    lhs_hash: v10,
                    rhs_hash: opt2,
                }
            ),
            Err(CoreError::UnboundRelationship(_))
        ),
        "universal equivalence without explicit WASM_IS_OK conjunct must be rejected by Relationship::Equivalent"
    );
}

#[test]
fn negative_3_mutated_wasm_bytes_fail_equivalence_and_rollback() {
    let mut core = Core::in_memory();
    let orig = wasm_verifier_10_ops();
    let opt2 = wasm_verifier_opt_2_ops();
    let h_orig = core.put_wasm(&orig).expect("put orig");
    let h_opt2 = core.put_wasm(&opt2).expect("put opt2");

    // Mutate 1 constant byte: i32.const 3 -> i32.const 4
    let mut mut_const = orig.clone();
    let ci = mut_const.windows(2).position(|w| w == [0x41, 0x03]).expect("const 3");
    mut_const[ci + 1] = 0x04;
    let h_mc = core.put_wasm(&mut_const).expect("put mut_const");
    assert_ne!(h_mc, h_orig);

    // Mutate 1 opcode byte: i32.eq (0x46) -> i32.ne (0x47)
    let mut mut_op = orig;
    let oi = mut_op.iter().rposition(|&b| b == 0x46).expect("i32.eq");
    mut_op[oi] = 0x47;
    let h_mo = core.put_wasm(&mut_op).expect("put mut_op");
    assert_ne!(h_mo, h_orig);

    let pre_ty = core.kernel().arena().types.len();
    let pre_tm = core.kernel().arena().terms.len();

    for h_mut in [h_mc, h_mo] {
        let bad_holb = build_self_contained_equiv_holb(h_mut, 11, h_opt2, 3, true);
        let err = core
            .admit(
                &bad_holb,
                Relationship::Equivalent {
                    lhs_hash: h_mut,
                    rhs_hash: h_opt2,
                },
            )
            .expect_err("mutated module must fail equivalence proof");
        assert!(matches!(err, CoreError::Hol(HolError::TermMismatch)));
        assert_eq!(core.kernel().arena().types.len(), pre_ty);
        assert_eq!(core.kernel().arena().terms.len(), pre_tm);
    }
}

#[test]
fn negative_4_unsupported_trapping_memory_and_dag_bomb_modules_rejected() {
    let mut core = Core::in_memory();

    // 1. Trapping ALU ops: div_s, div_u, rem_s, rem_u
    for (name, op) in [
        ("div_s", 0x6du8),
        ("div_u", 0x6eu8),
        ("rem_s", 0x6fu8),
        ("rem_u", 0x70u8),
    ] {
        let wasm = build_i32_i32_wasm(0, &[0x20, 0x00, 0x41, 0x02, op]);
        let h = core.put_wasm(&wasm).expect("put div/rem");
        let holb = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: h, fuel: 100 }])
            .expect("enc");
        assert!(
            matches!(core.admit(&holb, Relationship::Theorem), Err(CoreError::Hol(HolError::InvalidHolb(_)))),
            "{name} must be rejected"
        );
    }

    // 2. unreachable, loop, block, if/else, call
    let bad_bodies: [(&str, Vec<u8>); 5] = [
        ("unreachable", vec![0x00]),
        ("loop", vec![0x03, 0x40, 0x0c, 0x00, 0x0b, 0x41, 0x00]),
        ("block", vec![0x02, 0x7f, 0x20, 0x00, 0x0b]),
        ("if_else", vec![0x20, 0x00, 0x04, 0x7f, 0x41, 0x01, 0x05, 0x41, 0x00, 0x0b]),
        ("stack_underflow", vec![0x1a, 0x20, 0x00]),
    ];
    for (name, body) in bad_bodies {
        let wasm = build_i32_i32_wasm(0, &body);
        let h = core.put_wasm(&wasm).expect("put bad body");
        let holb = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: h, fuel: 100 }])
            .expect("enc");
        assert!(
            matches!(core.admit(&holb, Relationship::Theorem), Err(CoreError::Hol(HolError::InvalidHolb(_)))),
            "{name} must be rejected"
        );
    }

    // 3. Call instruction rejected
    let mut call_wasm = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut call_wasm, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_section(&mut call_wasm, 3, &[2, 0, 0]);
    push_section(&mut call_wasm, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    push_section(&mut call_wasm, 10, &[2, 6, 0, 0x20, 0, 0x10, 1, 0x0b, 4, 0, 0x20, 0, 0x0b]);
    let h_call = core.put_wasm(&call_wasm).expect("put call wasm");
    let holb_call = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: h_call, fuel: 100 }])
        .expect("enc call");
    assert!(matches!(
        core.admit(&holb_call, Relationship::Theorem),
        Err(CoreError::Hol(HolError::InvalidHolb(_)))
    ));

    // 4. Module WITH linear memory (even with NO load/store!) MUST be rejected because
    //    eval_into_scratch passes input_bytes.len() instead of u32::from_le_bytes!
    let mut mem_no_ops = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut mem_no_ops, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_section(&mut mem_no_ops, 3, &[1, 0]);
    push_section(&mut mem_no_ops, 5, &[1, 0x00, 1]); // (memory 1)
    push_section(&mut mem_no_ops, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    push_section(&mut mem_no_ops, 10, &[1, 4, 0, 0x20, 0, 0x0b]);
    let h_mem = core.put_wasm(&mem_no_ops).expect("put mem_no_ops");
    let holb_mem = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: h_mem, fuel: 5000 }])
        .expect("enc mem");
    assert!(matches!(
        core.admit(&holb_mem, Relationship::Theorem),
        Err(CoreError::Hol(HolError::InvalidHolb("wasm bridge: module uses memory")))
    ));

    // 5. Module exceeding PR-37 max_mem_pages (mem_min = 65 > default 64) rejected with config limit!
    let mut big_mem = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut big_mem, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_section(&mut big_mem, 3, &[1, 0]);
    push_section(&mut big_mem, 5, &[1, 0x00, 65]); // 65 pages > 64 default cap
    push_section(&mut big_mem, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    push_section(&mut big_mem, 10, &[1, 4, 0, 0x20, 0, 0x0b]);
    let h_big = core.put_wasm(&big_mem).expect("put big_mem");
    let holb_big = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: h_big, fuel: 200_000 }])
        .expect("enc big");
    assert!(matches!(
        core.admit(&holb_big, Relationship::Theorem),
        Err(CoreError::Hol(HolError::InvalidHolb("wasm bridge: memory exceeds config limit")))
    ));

    // 6. Exponential DAG-doubling attack via `local.tee 1; local.get 1; i32.add` x 25 rejected cleanly!
    let mut bomb_body = vec![0x20, 0x00]; // local.get 0
    for _ in 0..25 {
        bomb_body.extend_from_slice(&[0x22, 0x01, 0x20, 0x01, 0x6a]);
    }
    let bomb_wasm = build_i32_i32_wasm(1, &bomb_body);
    let h_bomb = core.put_wasm(&bomb_wasm).expect("put bomb");
    let holb_bomb = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: h_bomb, fuel: 1000 }])
        .expect("enc bomb");
    assert!(matches!(
        core.admit(&holb_bomb, Relationship::Theorem),
        Err(CoreError::Hol(HolError::InvalidHolb("wasm bridge: symbolic expression exceeds complexity bound")))
    ));

    // 7. Wrong entry signature & non-i32 extra local & unknown module & float module
    let mut bad_sig = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut bad_sig, 1, &[1, 0x60, 0, 1, 0x7f]); // () -> (i32)
    push_section(&mut bad_sig, 3, &[1, 0]);
    push_section(&mut bad_sig, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    push_section(&mut bad_sig, 10, &[1, 4, 0, 0x41, 1, 0x0b]);
    let h_sig = core.put_wasm(&bad_sig).expect("put bad_sig");
    let holb_sig = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: h_sig, fuel: 10 }])
        .expect("enc bad_sig");
    assert!(matches!(
        core.admit(&holb_sig, Relationship::Theorem),
        Err(CoreError::Hol(HolError::InvalidHolb(_)))
    ));

    // Unknown module hash
    let unknown_holb = encode_holb(&HolArena::new(), &[ProofOp::WasmBridge { module_hash: [0xab; 32], fuel: 10 }])
        .expect("enc unknown");
    assert!(matches!(
        core.admit(&unknown_holb, Relationship::Theorem),
        Err(CoreError::Hol(HolError::UnknownWasmModule(_)))
    ));

    // Float module rejected via WasmParse
    let mut k = Kernel::new();
    let mut float_wasm = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut float_wasm, 1, &[1, 0x60, 1, 0x7d, 1, 0x7d]);
    let fh = k.register_wasm_module(float_wasm);
    assert_eq!(
        k.verify_ops(&[ProofOp::WasmBridge { module_hash: fh, fuel: 10 }]),
        Err(HolError::WasmParse(ParseError::ForbiddenFloat))
    );
}

#[test]
fn holb_tag_backward_compatibility_and_roundtrip() {
    let mut a = HolArena::new();
    let ops = vec![
        ProofOp::FoundationalAxiom(FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkIsOk)),
        ProofOp::FoundationalAxiom(FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkNeqOof)),
        ProofOp::WasmBridge { module_hash: [0x42; 32], fuel: 11 },
        ProofOp::WasmBytes { module_hash: [0x43; 32] },
        ProofOp::WasmStepRefl { module_hash: [0x44; 32], func_idx: 2, start_pc: 0, end_pc: 5 },
    ];
    let bytes = encode_holb(&a, &ops).expect("encode");
    let decoded = decode_holb(&mut a, &bytes).expect("decode");
    assert_eq!(decoded, ops);

    // Unknown axiom tag 27 and unknown op tag 18 still rejected cleanly
    let mut bad_ax = Vec::new();
    bad_ax.extend_from_slice(HOLB_MAGIC);
    bad_ax.extend_from_slice(&[1, 0, 0, 1, 12, 27]);
    assert_eq!(decode_holb(&mut a, &bad_ax), Err(HolError::UnknownAxiom(27)));

    let mut bad_op = Vec::new();
    bad_op.extend_from_slice(HOLB_MAGIC);
    bad_op.extend_from_slice(&[1, 0, 0, 1, 18]);
    assert_eq!(decode_holb(&mut a, &bad_op), Err(HolError::UnknownTag(18)));
}
