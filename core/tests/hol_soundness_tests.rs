use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use holw_core::hol::{
    AxiomSet, FoundationalAxiomKind, HolArena, HolError, Kernel, ProofOp, TermId, TermKind,
    TypeId, TypeKind, CONST_EQ, CONST_EVAL_WASM, CONST_WASM_STEP, TY_BOOL, TY_FUN,
};
use holw_core::holb::{decode_holb, encode_holb, encode_term_canonical, hash_thm_concl, HOLB_MAGIC};
use holw_core::isa::{decode_alu, ALU_TABLE};
use holw_core::sha256::Hash;
use holw_core::wasm::{eval_module_bytes, parse_det_wasm, ParseError, Trap, Val, VmOutcome};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind, WasmBridgeAxiomKind};

const C_TRUE: u32 = 100;
const C_AND: u32 = 101;
const C_IMP: u32 = 102;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "holw_hol_test_{}_{}_{}",
        tag,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn wat_to_wasm(wat: &str) -> Vec<u8> {
    let dir = temp_dir("wat");
    let wat_path = dir.join("m.wat");
    let wasm_path = dir.join("m.wasm");
    fs::write(&wat_path, wat).expect("write wat");
    let out = Command::new("wat2wasm")
        .arg(&wat_path)
        .arg("-o")
        .arg(&wasm_path)
        .output()
        .expect("invoke wat2wasm");
    assert!(
        out.status.success(),
        "wat2wasm failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = fs::read(&wasm_path).expect("read wasm");
    let _ = fs::remove_dir_all(&dir);
    bytes
}

struct ProofBuilder<'a> {
    arena: &'a mut HolArena,
    ops: Vec<ProofOp>,
}

impl<'a> ProofBuilder<'a> {
    fn new(arena: &'a mut HolArena) -> Self {
        Self { arena, ops: Vec::new() }
    }

    fn emit(&mut self, op: ProofOp) -> u32 {
        let idx = self.ops.len() as u32;
        self.ops.push(op);
        idx
    }

    fn refl(&mut self, t: TermId) -> u32 { self.emit(ProofOp::Refl(t)) }
    fn trans(&mut self, a: u32, b: u32) -> u32 { self.emit(ProofOp::Trans(a, b)) }
    fn mk_comb(&mut self, f: u32, a: u32) -> u32 { self.emit(ProofOp::MkComb(f, a)) }
    fn abs(&mut self, fvar_id: u32, ty: TypeId, thm: u32) -> u32 {
        self.emit(ProofOp::Abs { fvar_id, ty, thm })
    }
    fn beta(&mut self, abs: TermId, arg: TermId) -> u32 { self.emit(ProofOp::Beta { abs, arg }) }
    fn assume(&mut self, p: TermId) -> u32 { self.emit(ProofOp::Assume(p)) }
    fn eq_mp(&mut self, eq_thm: u32, p_thm: u32) -> u32 { self.emit(ProofOp::EqMp { eq_thm, p_thm }) }
    fn deduct(&mut self, a: u32, b: u32) -> u32 { self.emit(ProofOp::DeductAntisym(a, b)) }

    fn sym(&mut self, eq_thm: u32, lhs: TermId, ty: TypeId) -> u32 {
        let eq_c = self.arena.mk_const(CONST_EQ, vec![ty]);
        let r_eq = self.refl(eq_c);
        let c1 = self.mk_comb(r_eq, eq_thm);
        let r_lhs = self.refl(lhs);
        let c2 = self.mk_comb(c1, r_lhs);
        self.eq_mp(c2, r_lhs)
    }

    fn mk_and_rhs(&mut self, c_true: TermId) -> TermId {
        let b = self.arena.ty_bool();
        let bb = self.arena.ty_fun(b, b);
        let bbb = self.arena.ty_fun(b, bb);
        let p = self.arena.mk_bvar(2, b);
        let q = self.arena.mk_bvar(1, b);
        let f = self.arena.mk_bvar(0, bbb);
        let fp = self.arena.mk_app(f, p);
        let fpq = self.arena.mk_app(fp, q);
        let lhs = self.arena.mk_abs(bbb, fpq);
        let ft = self.arena.mk_app(f, c_true);
        let ftt = self.arena.mk_app(ft, c_true);
        let rhs = self.arena.mk_abs(bbb, ftt);
        let pty = self.arena.ty_fun(bbb, b);
        let eq = self.arena.mk_eq_typed(pty, lhs, rhs);
        let abs_q = self.arena.mk_abs(b, eq);
        self.arena.mk_abs(b, abs_q)
    }

    fn mk_and_body_applied_p(&mut self, c_true: TermId, p: TermId) -> TermId {
        let b = self.arena.ty_bool();
        let bb = self.arena.ty_fun(b, b);
        let bbb = self.arena.ty_fun(b, bb);
        let q = self.arena.mk_bvar(1, b);
        let f = self.arena.mk_bvar(0, bbb);
        let fp = self.arena.mk_app(f, p);
        let fpq = self.arena.mk_app(fp, q);
        let lhs = self.arena.mk_abs(bbb, fpq);
        let ft = self.arena.mk_app(f, c_true);
        let ftt = self.arena.mk_app(ft, c_true);
        let rhs = self.arena.mk_abs(bbb, ftt);
        let pty = self.arena.ty_fun(bbb, b);
        let eq = self.arena.mk_eq_typed(pty, lhs, rhs);
        self.arena.mk_abs(b, eq)
    }

    fn mk_and_expanded(&mut self, c_true: TermId, p: TermId, q: TermId) -> (TermId, TermId, TermId) {
        let b = self.arena.ty_bool();
        let bb = self.arena.ty_fun(b, b);
        let bbb = self.arena.ty_fun(b, bb);
        let f = self.arena.mk_bvar(0, bbb);
        let fp = self.arena.mk_app(f, p);
        let fpq = self.arena.mk_app(fp, q);
        let lhs = self.arena.mk_abs(bbb, fpq);
        let ft = self.arena.mk_app(f, c_true);
        let ftt = self.arena.mk_app(ft, c_true);
        let rhs = self.arena.mk_abs(bbb, ftt);
        let pty = self.arena.ty_fun(bbb, b);
        let eq = self.arena.mk_eq_typed(pty, lhs, rhs);
        (lhs, rhs, eq)
    }

    fn unfold_and(&mut self, and_def: u32, and_rhs: TermId, c_true: TermId, p: TermId, q: TermId) -> u32 {
        let r_p = self.refl(p);
        let c1 = self.mk_comb(and_def, r_p);
        let b1 = self.beta(and_rhs, p);
        let t1 = self.trans(c1, b1);
        let r_q = self.refl(q);
        let c2 = self.mk_comb(t1, r_q);
        let mid_abs = self.mk_and_body_applied_p(c_true, p);
        let b2 = self.beta(mid_abs, q);
        self.trans(c2, b2)
    }

    fn mk_imp_rhs(&mut self, c_and: TermId) -> TermId {
        let b = self.arena.ty_bool();
        let p = self.arena.mk_bvar(1, b);
        let q = self.arena.mk_bvar(0, b);
        let ap = self.arena.mk_app(c_and, p);
        let apq = self.arena.mk_app(ap, q);
        let eq = self.arena.mk_eq_typed(b, apq, p);
        let abs_q = self.arena.mk_abs(b, eq);
        self.arena.mk_abs(b, abs_q)
    }

    fn unfold_imp(&mut self, imp_def: u32, imp_rhs: TermId, c_and: TermId, p: TermId, q: TermId) -> u32 {
        let b = self.arena.ty_bool();
        let r_p = self.refl(p);
        let c1 = self.mk_comb(imp_def, r_p);
        let b1 = self.beta(imp_rhs, p);
        let t1 = self.trans(c1, b1);
        let r_q = self.refl(q);
        let c2 = self.mk_comb(t1, r_q);
        let bv0 = self.arena.mk_bvar(0, b);
        let ap = self.arena.mk_app(c_and, p);
        let apq = self.arena.mk_app(ap, bv0);
        let eq = self.arena.mk_eq_typed(b, apq, p);
        let mid_abs = self.arena.mk_abs(b, eq);
        let b2 = self.beta(mid_abs, q);
        self.trans(c2, b2)
    }

    #[allow(clippy::too_many_arguments)]
    fn conj(
        &mut self,
        th_p: u32,
        p: TermId,
        th_q: u32,
        q: TermId,
        truth: u32,
        c_true: TermId,
        c_and: TermId,
        and_def: u32,
        and_rhs: TermId,
    ) -> u32 {
        let b = self.arena.ty_bool();
        let bb = self.arena.ty_fun(b, b);
        let bbb = self.arena.ty_fun(b, bb);
        let p_eq_t = self.deduct(th_p, truth);
        let q_eq_t = self.deduct(th_q, truth);
        let f_var = self.arena.mk_fvar(900, bbb);
        let r_f = self.refl(f_var);
        let fp = self.mk_comb(r_f, p_eq_t);
        let fpq = self.mk_comb(fp, q_eq_t);
        let abs_eq = self.abs(900, bbb, fpq);
        let unfold = self.unfold_and(and_def, and_rhs, c_true, p, q);
        let ap = self.arena.mk_app(c_and, p);
        let and_pq = self.arena.mk_app(ap, q);
        let fold = self.sym(unfold, and_pq, b);
        self.eq_mp(fold, abs_eq)
    }

    #[allow(clippy::too_many_arguments)]
    fn conj_elim_r(
        &mut self,
        th_and: u32,
        p: TermId,
        q: TermId,
        truth: u32,
        c_true: TermId,
        and_def: u32,
        and_rhs: TermId,
    ) -> u32 {
        let b = self.arena.ty_bool();
        let unfold = self.unfold_and(and_def, and_rhs, c_true, p, q);
        let lam_eq = self.eq_mp(unfold, th_and);

        let bv0 = self.arena.mk_bvar(0, b);
        let id_b = self.arena.mk_abs(b, bv0);
        let snd_fn = self.arena.mk_abs(b, id_b);
        let r_snd = self.refl(snd_fn);
        let app_eq = self.mk_comb(lam_eq, r_snd);

        let (lhs_lam, rhs_lam, _) = self.mk_and_expanded(c_true, p, q);

        let l1 = self.beta(lhs_lam, snd_fn);
        let snd_p = self.beta(snd_fn, p);
        let r_q = self.refl(q);
        let l2 = self.mk_comb(snd_p, r_q);
        let l3 = self.beta(id_b, q);
        let l12 = self.trans(l1, l2);
        let lhs_red = self.trans(l12, l3);
        let lhs_app = self.arena.mk_app(lhs_lam, snd_fn);
        let lhs_sym = self.sym(lhs_red, lhs_app, b);

        let r1 = self.beta(rhs_lam, snd_fn);
        let snd_t = self.beta(snd_fn, c_true);
        let r_t = self.refl(c_true);
        let r2 = self.mk_comb(snd_t, r_t);
        let r3 = self.beta(id_b, c_true);
        let r12 = self.trans(r1, r2);
        let rhs_red = self.trans(r12, r3);

        let step1 = self.trans(lhs_sym, app_eq);
        let q_eq_t = self.trans(step1, rhs_red);
        let t_eq_q = self.sym(q_eq_t, q, b);
        self.eq_mp(t_eq_q, truth)
    }

    #[allow(clippy::too_many_arguments)]
    fn mp(
        &mut self,
        th_imp: u32,
        th_p: u32,
        p: TermId,
        q: TermId,
        truth: u32,
        c_true: TermId,
        c_and: TermId,
        and_def: u32,
        and_rhs: TermId,
        imp_def: u32,
        imp_rhs: TermId,
    ) -> u32 {
        let b = self.arena.ty_bool();
        let unfold = self.unfold_imp(imp_def, imp_rhs, c_and, p, q);
        let and_eq_p = self.eq_mp(unfold, th_imp);
        let ap = self.arena.mk_app(c_and, p);
        let and_pq = self.arena.mk_app(ap, q);
        let p_eq_and = self.sym(and_eq_p, and_pq, b);
        let th_and = self.eq_mp(p_eq_and, th_p);
        self.conj_elim_r(th_and, p, q, truth, c_true, and_def, and_rhs)
    }
}

fn build_pure_hol_bootstrap_holb() -> Vec<u8> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let id_b = {
        let bv0 = arena.mk_bvar(0, b);
        arena.mk_abs(b, bv0)
    };
    let true_rhs = arena.mk_true();
    let c_true = arena.mk_const(C_TRUE, Vec::new());
    let c_and = arena.mk_const(C_AND, Vec::new());
    let c_imp = arena.mk_const(C_IMP, Vec::new());
    let p = arena.mk_fvar(0, b);

    let mut pb = ProofBuilder::new(&mut arena);

    let true_def = pb.emit(ProofOp::DefConst { id: C_TRUE, ty_arity: 0, rhs: true_rhs });
    let true_def_sym = pb.sym(true_def, c_true, b);
    let r_id = pb.refl(id_b);
    let truth = pb.eq_mp(true_def_sym, r_id);

    let and_rhs = pb.mk_and_rhs(c_true);
    let and_def = pb.emit(ProofOp::DefConst { id: C_AND, ty_arity: 0, rhs: and_rhs });

    let imp_rhs = pb.mk_imp_rhs(c_and);
    let imp_def = pb.emit(ProofOp::DefConst { id: C_IMP, ty_arity: 0, rhs: imp_rhs });

    let imp_t = pb.arena.mk_app(c_imp, c_true);
    let imp_t_p = pb.arena.mk_app(imp_t, p);

    let a_imp = pb.assume(imp_t_p);
    let dir1 = pb.mp(a_imp, truth, c_true, p, truth, c_true, c_and, and_def, and_rhs, imp_def, imp_rhs);

    let a_p = pb.assume(p);
    let th_and = pb.conj(truth, c_true, a_p, p, truth, c_true, c_and, and_def, and_rhs);
    let and_eq_t = pb.deduct(th_and, truth);
    let unfold = pb.unfold_imp(imp_def, imp_rhs, c_and, c_true, p);
    let fold = pb.sym(unfold, imp_t_p, b);
    let dir2 = pb.eq_mp(fold, and_eq_t);

    let _imp_true_thm = pb.deduct(dir2, dir1);

    let ops = pb.ops;
    encode_holb(&arena, &ops).expect("encode bootstrap .holb")
}

fn checker_257b_wasm() -> Vec<u8> {
    wat_to_wasm(
        r#"
        (module
          (global $salt i32 (i32.const 0x27d4eb2d))
          (func $mix (param $v i32) (param $k i32) (result i32)
            (local $t i32)
            (local.set $t (i32.xor (local.get $v) (i32.mul (local.get $k) (i32.const 0x9e3779b9))))
            (local.set $t (i32.rotl (i32.add (local.get $t) (i32.const 0x7f4a7c15)) (i32.const 7)))
            (local.set $t (i32.xor (local.get $t) (i32.shr_u (local.get $t) (i32.const 13))))
            (i32.mul (i32.xor (local.get $t) (global.get $salt)) (i32.const 0x85ebca6b))
          )
          (func $verify_bits (param $a i32) (param $b i64) (result i32)
            (local $c i32)
            (local $lo i32)
            (local.set $lo (i32.wrap_i64 (local.get $b)))
            (local.set $c (i32.add (i32.popcnt (local.get $a)) (i32.wrap_i64 (i64.popcnt (local.get $b)))))
            (if (result i32) (i32.lt_u (local.get $c) (i32.const 6))
              (then (i32.const 0))
              (else
                (if (result i32) (i32.gt_u (i32.clz (local.get $a)) (i32.const 24))
                  (then (i32.const 0))
                  (else
                    (if (result i32) (i32.gt_u (i32.ctz (local.get $lo)) (i32.const 24))
                      (then (i32.const 0))
                      (else (i32.ne (i32.and (local.get $a) (local.get $lo)) (i32.const -1)))
                    )
                  )
                )
              )
            )
          )
          (func (export "check") (param $x i32) (result i32)
            (local $acc i32)
            (local $i i32)
            (local $h i64)
            (local.set $acc (call $mix (local.get $x) (i32.const 1)))
            (local.set $h (i64.extend_i32_u (local.get $acc)))
            (block $done
              (loop $lp
                (br_if $done (i32.ge_u (local.get $i) (i32.const 5)))
                (local.set $acc (call $mix (local.get $acc) (i32.add (local.get $i) (i32.const 2))))
                (local.set $h
                  (i64.xor
                    (i64.rotl (local.get $h) (i64.const 9))
                    (i64.mul (i64.extend_i32_u (local.get $acc)) (i64.const 0x100000001b3))
                  )
                )
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $lp)
              )
            )
            (call $verify_bits (local.get $acc) (local.get $h))
          )
        )
        "#,
    )
}

fn build_reflected_11op_holb(
    arena: &mut HolArena,
    imp_true_hash: Hash,
    wasm_hash: Hash,
    input_bytes: &[u8],
    fuel: u64,
    expected_outcome: VmOutcome,
) -> Vec<u8> {
    let b = arena.ty_bool();
    let to = arena.ty_outcome();

    let eval_c = arena.mk_const(CONST_EVAL_WASM, Vec::new());
    let h_lit = arena.intern_term(TermKind::HashLit(wasm_hash));
    let b_lit = arena.intern_term(TermKind::BytesLit(input_bytes.to_vec()));
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
    let a1 = arena.mk_app(eval_c, h_lit);
    let a2 = arena.mk_app(a1, b_lit);
    let eval_term = arena.mk_app(a2, f_lit);

    let ok_lit = arena.intern_term(TermKind::OutcomeLit(expected_outcome));
    let bv0 = arena.mk_bvar(0, to);
    let check_ok_body = arena.mk_eq_typed(to, bv0, ok_lit);
    let check_ok = arena.mk_abs(to, check_ok_body);
    let goal = arena.mk_app(check_ok, eval_term);

    let c_true = arena.mk_const(C_TRUE, Vec::new());
    let c_imp = arena.mk_const(C_IMP, Vec::new());
    let imp_t = arena.mk_app(c_imp, c_true);
    let imp_t_goal = arena.mk_app(imp_t, goal);
    let eq_bool = arena.mk_const(CONST_EQ, vec![b]);

    let ops = vec![
        ProofOp::WasmEval { wasm_hash, input_bytes: input_bytes.to_vec(), fuel },
        ProofOp::RefThm(imp_true_hash),
        ProofOp::InstTerm { subst: vec![(0, b, goal)], thm: 1 },
        ProofOp::Beta { abs: check_ok, arg: eval_term },
        ProofOp::Trans(2, 3),
        ProofOp::Refl(eq_bool),
        ProofOp::MkComb(5, 4),
        ProofOp::Refl(imp_t_goal),
        ProofOp::MkComb(6, 7),
        ProofOp::EqMp { eq_thm: 8, p_thm: 7 },
        ProofOp::EqMp { eq_thm: 9, p_thm: 0 },
    ];
    assert_eq!(ops.len(), 11);
    encode_holb(arena, &ops).expect("encode 11-op reflected .holb")
}

fn verify_in(k: &mut Kernel, arena: &HolArena, ops: &[ProofOp]) -> Result<(holw_core::sha256::Hash, holw_core::hol::Thm), HolError> {
    let holb = encode_holb(arena, ops)?;
    k.verify_holb(&holb)
}

#[test]
fn ten_hol_rules_and_capture_avoidance() {
    let mut k = Kernel::new();
    let mut arena = HolArena::new();
    let a = arena.ty_var(0);
    let b = arena.ty_bool();
    let u32_ty = arena.ty_u32();
    let x = arena.mk_fvar(0, a);
    let y = arena.mk_fvar(1, a);
    let fab = arena.ty_fun(a, b);
    let f = arena.mk_fvar(2, fab);

    // Refl, Trans, MkComb, Abs, InstType, InstTerm, DeductAntisym, EqMp
    let eq_xy = arena.mk_eq(x, y).unwrap();
    let lit7 = arena.intern_term(TermKind::U32Lit(7));
    let ops = vec![
        ProofOp::Assume(eq_xy),                                 // 0: x = y |- x = y
        ProofOp::Refl(f),                                       // 1: |- f = f
        ProofOp::MkComb(1, 0),                                  // 2: x = y |- f x = f y
        ProofOp::Refl(x),                                       // 3: |- x = x
        ProofOp::Trans(3, 0),                                   // 4: x = y |- x = y
        ProofOp::Abs { fvar_id: 2, ty: fab, thm: 2 },           // 5: x=y |- (\f. f x) = (\f. f y)
        ProofOp::InstType { subst: vec![(0, u32_ty)], thm: 5 }, // 6: x:u32=y:u32 |- (\f. f x) = (\f. f y)
        ProofOp::InstTerm {
            subst: vec![(0, u32_ty, lit7), (1, u32_ty, lit7)],
            thm: 6,
        },                                                      // 7: 7=7 |- (\f. f 7) = (\f. f 7)
        ProofOp::Refl(lit7),                                    // 8: |- 7 = 7
        ProofOp::DeductAntisym(8, 7),                           // 9: |- (7 = 7) = ((\f. f 7) = (\f. f 7))
        ProofOp::EqMp { eq_thm: 9, p_thm: 8 },                  // 10: |- (\f. f 7) = (\f. f 7)
    ];
    let (_, closed) = verify_in(&mut k, &arena, &ops).expect("verify all rules");
    assert!(closed.hyps.is_empty());

    // Capture-avoiding Beta: (\x:u32. \y:u32. x) (FVar(0, u32)) = (\y:u32. FVar(0, u32))
    let bv1 = arena.mk_bvar(1, u32_ty);
    let inner_abs = arena.mk_abs(u32_ty, bv1);
    let outer_abs = arena.mk_abs(u32_ty, inner_abs);
    let free_y = arena.mk_fvar(0, u32_ty);
    let (_, beta_thm) = verify_in(&mut k, &arena, &[ProofOp::Beta { abs: outer_abs, arg: free_y }]).unwrap();
    let (_, _, rhs) = k.arena().dest_eq(beta_thm.concl).unwrap();
    let expected_rhs = arena.mk_abs(u32_ty, free_y);
    assert_eq!(
        encode_term_canonical(k.arena(), rhs).unwrap(),
        encode_term_canonical(&arena, expected_rhs).unwrap(),
        "FVar must not be captured by inner Abs"
    );

    // Capture-avoiding InstTerm under Abs
    let bv0 = arena.mk_bvar(0, u32_ty);
    let body_eq = arena.mk_eq_typed(u32_ty, bv0, free_y);
    let lam = arena.mk_abs(u32_ty, body_eq);
    let free_z = arena.mk_fvar(99, u32_ty);
    let (_, inst_thm) = verify_in(
        &mut k,
        &arena,
        &[
            ProofOp::Refl(lam),
            ProofOp::InstTerm { subst: vec![(0, u32_ty, free_z)], thm: 0 },
        ],
    )
    .unwrap();
    let expected_body = arena.mk_eq_typed(u32_ty, bv0, free_z);
    let expected_lam = arena.mk_abs(u32_ty, expected_body);
    let (_, lhs, rhs) = k.arena().dest_eq(inst_thm.concl).unwrap();
    let exp_bytes = encode_term_canonical(&arena, expected_lam).unwrap();
    assert_eq!(encode_term_canonical(k.arena(), lhs).unwrap(), exp_bytes);
    assert_eq!(encode_term_canonical(k.arena(), rhs).unwrap(), exp_bytes);

    // DeductAntisym + EqMp
    let p = arena.mk_fvar(5, b);
    let (_, eq_pp) = verify_in(
        &mut k,
        &arena,
        &[
            ProofOp::Assume(p),
            ProofOp::Assume(p),
            ProofOp::DeductAntisym(0, 1),
        ],
    )
    .unwrap();
    assert!(eq_pp.hyps.is_empty());
    assert_eq!(eq_pp.used_axioms, AxiomSet::EMPTY);
}

#[test]
fn def_const_and_def_type_soundness_and_propagation() {
    let mut k = Kernel::new();
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let a = arena.ty_var(0);

    // Polymorphic DefConst: ID : a -> a = \x:a. x
    let bv0 = arena.mk_bvar(0, a);
    let poly_id = arena.mk_abs(a, bv0);
    let (id_hash, id_thm) = verify_in(&mut k, &arena, &[ProofOp::DefConst { id: 200, ty_arity: 1, rhs: poly_id }])
        .expect("poly DefConst");
    assert_eq!(id_thm.used_axioms, AxiomSet::EMPTY);
    assert!(k.get_thm(&id_hash).is_some());

    // DefType with predicate P = \x:Bool. x = x, witness = (\x. x = x) TRUE (using Beta + Refl)
    let bv_b = arena.mk_bvar(0, b);
    let pred_body = arena.mk_eq_typed(b, bv_b, bv_b);
    let pred = arena.mk_abs(b, pred_body);
    let tr = arena.mk_true();
    let p_tr = arena.mk_app(pred, tr);
    let eq_b = arena.mk_const(CONST_EQ, vec![b]);

    let ops = vec![
        ProofOp::Beta { abs: pred, arg: tr },       // 0: pred tr = (tr = tr)
        ProofOp::Refl(eq_b),                        // 1: (=) = (=)
        ProofOp::MkComb(1, 0),                      // 2: ((=) (pred tr)) = ((=) (tr = tr))
        ProofOp::Refl(p_tr),                        // 3: pred tr = pred tr
        ProofOp::MkComb(2, 3),                      // 4: (pred tr = pred tr) = ((tr = tr) = pred tr)
        ProofOp::EqMp { eq_thm: 4, p_thm: 3 },      // 5: (tr = tr) = pred tr
        ProofOp::Refl(tr),                          // 6: tr = tr
        ProofOp::EqMp { eq_thm: 5, p_thm: 6 },      // 7: pred tr
        ProofOp::DefType { ty_id: 50, ty_arity: 0, abs_id: 201, rep_id: 202, witness_thm: 7 },
    ];
    let (_, abs_rep) = verify_in(&mut k, &arena, &ops).expect("DefType");
    assert_eq!(abs_rep.used_axioms, AxiomSet::EMPTY);
    assert_eq!(k.arena().type_of(abs_rep.concl), Ok(k.arena().ty_bool()));

    let rep_abs = k.rep_abs_thm(50).expect("rep_abs registered").clone();
    assert_eq!(k.arena().type_of(rep_abs.concl), Ok(k.arena().ty_bool()));
    let ra_hash = hash_thm_concl(k.arena(), rep_abs.concl).unwrap();
    let (_, reffed) = k.verify_ops(&[ProofOp::RefThm(ra_hash)]).expect("RefThm(rep_abs)");
    assert_eq!(reffed.concl, rep_abs.concl);
    assert_eq!(reffed.used_thms, vec![ra_hash]);
}

#[test]
fn foundational_axioms_and_wasm_axioms_manifest() {
    let mut k = Kernel::new();
    let b = k.arena().ty_bool();

    let (_, eta) = k.verify_ops(&[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolEta)]).unwrap();
    assert_eq!(eta.used_axioms, AxiomSet::HOL_ETA);
    assert_eq!(k.arena().type_of(eta.concl), Ok(b));

    let (_, choice) = k.verify_ops(&[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolChoice)]).unwrap();
    assert_eq!(choice.used_axioms, AxiomSet::HOL_CHOICE);
    assert_eq!(k.arena().type_of(choice.concl), Ok(b));

    let (_, inf) = k.verify_ops(&[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolInfinity)]).unwrap();
    assert_eq!(inf.used_axioms, AxiomSet::HOL_INFINITY);
    assert_eq!(k.arena().type_of(inf.concl), Ok(b));
    assert!(!k.arena().terms.has_fvar(inf.concl), "HolInfinity must be closed");

    // Wasm foundational axioms + all 14 symbolic ALU ops aligned with isa.rs
    for wk in [
        WasmAxiomKind::DecodeDeterminism,
        WasmAxiomKind::FuelMonotonicity,
        WasmAxiomKind::OutOfFuelZero,
    ] {
        let (_, thm) = k.verify_ops(&[ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(wk))]).unwrap();
        assert_eq!(thm.used_axioms, AxiomSet::WASM_SMALL_STEP);
        assert_eq!(k.arena().type_of(thm.concl), Ok(b));
    }

    for bk in [WasmBridgeAxiomKind::OkIsOk, WasmBridgeAxiomKind::OkNeqOof] {
        let (_, thm) = k
            .verify_ops(&[ProofOp::FoundationalAxiom(FoundationalAxiomKind::WasmBridge(bk))])
            .unwrap();
        assert_eq!(thm.used_axioms, AxiomSet::WASM_BYTECODE_BRIDGE);
        assert_eq!(k.arena().type_of(thm.concl), Ok(b));
    }

    for op in SymbolicAluOp::ALL {
        let byte = op.opcode_byte();
        assert_eq!(decode_alu(byte), Some(op.to_alu_op()));
        assert!(ALU_TABLE.iter().any(|s| s.byte == byte && s.op == op.to_alu_op()));

        let (_, id_thm) = k
            .verify_ops(&[ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluIdentity(op),
            ))])
            .unwrap();
        assert_eq!(id_thm.used_axioms, AxiomSet::WASM_SMALL_STEP);
        assert_eq!(k.arena().type_of(id_thm.concl), Ok(b));

        let (a_val, b_val) = (0x1234_5678u32, 0x9abc_def0u32);
        let (_, eval_thm) = k
            .verify_ops(&[ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluStepEval { op, a: a_val, b: b_val },
            ))])
            .unwrap();
        assert_eq!(eval_thm.used_axioms, AxiomSet::WASM_SMALL_STEP);
        let (_, lhs, rhs) = k.arena().dest_eq(eval_thm.concl).unwrap();
        assert_eq!(
            k.arena().terms.get(rhs).unwrap(),
            &TermKind::U32Lit(op.eval(a_val, b_val))
        );
        // Check LHS invokes CONST_WASM_STEP
        if let TermKind::App(t2, _) = *k.arena().terms.get(lhs).unwrap() {
            if let TermKind::App(t1, _) = *k.arena().terms.get(t2).unwrap() {
                if let TermKind::App(c, _) = *k.arena().terms.get(t1).unwrap() {
                    assert_eq!(k.arena().terms.get(c).unwrap(), &TermKind::Const(CONST_WASM_STEP, vec![]));
                } else { panic!("expected App"); }
            } else { panic!("expected App"); }
        } else { panic!("expected App"); }
    }

    // Axiom propagation union across RefThm + DeductAntisym
    let eta_h = hash_thm_concl(k.arena(), eta.concl).unwrap();
    let choice_h = hash_thm_concl(k.arena(), choice.concl).unwrap();
    let (_, merged) = k
        .verify_ops(&[
            ProofOp::RefThm(eta_h),
            ProofOp::RefThm(choice_h),
            ProofOp::DeductAntisym(0, 1),
        ])
        .unwrap();
    assert_eq!(merged.used_axioms, AxiomSet::HOL_ETA.union(AxiomSet::HOL_CHOICE));
    let mut expected_thms = vec![eta_h, choice_h];
    expected_thms.sort_unstable();
    assert_eq!(merged.used_thms, expected_thms);

    // Pure cached theorem must not be overwritten by a later axiom-tainted proof of the same conclusion
    let mut arena = HolArena::new();
    let tr = arena.mk_true();
    let (pure_h, pure_thm) = verify_in(&mut k, &arena, &[ProofOp::Refl(tr)]).unwrap();
    assert_eq!(pure_thm.used_axioms, AxiomSet::EMPTY);
    let (_, tainted_thm) = verify_in(
        &mut k,
        &arena,
        &[
            ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolEta),
            ProofOp::Refl(tr),
            ProofOp::DeductAntisym(0, 1),
            ProofOp::EqMp { eq_thm: 2, p_thm: 0 },
        ],
    )
    .unwrap();
    assert_eq!(tainted_thm.concl, pure_thm.concl);
    assert_eq!(tainted_thm.used_axioms, AxiomSet::HOL_ETA);
    assert_eq!(k.get_thm(&pure_h).unwrap().used_axioms, AxiomSet::EMPTY);
}

#[test]
fn negative_soundness_rejections() {
    let mut k = Kernel::new();
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let u32_ty = arena.ty_u32();
    let p = arena.mk_fvar(0, b);
    let x = arena.mk_fvar(1, u32_ty);

    // 1. Unclosed hypothesis rejected + DefConst rollback verified
    let tr = arena.mk_true();
    let err = verify_in(
        &mut k,
        &arena,
        &[
            ProofOp::DefConst { id: 300, ty_arity: 0, rhs: tr },
            ProofOp::Assume(p),
        ],
    )
    .unwrap_err();
    assert_eq!(err, HolError::UnclosedHypotheses);
    assert!(!k.arena().has_const(300), "DefConst must roll back on failed proof");

    // 2. Abs over free variable in hypotheses rejected
    let err = verify_in(
        &mut k,
        &arena,
        &[
            ProofOp::Assume(p),
            ProofOp::Refl(p),
            ProofOp::DeductAntisym(0, 1),
            ProofOp::Abs { fvar_id: 0, ty: b, thm: 2 },
        ],
    )
    .unwrap_err();
    assert_eq!(err, HolError::VarFreeInHyps);

    // 3. Assume non-Bool rejected
    assert_eq!(verify_in(&mut k, &arena, &[ProofOp::Assume(x)]).unwrap_err(), HolError::NotBool);

    // 4. Assume dangling BVar rejected
    let dangling = arena.mk_bvar(0, b);
    assert_eq!(verify_in(&mut k, &arena, &[ProofOp::Assume(dangling)]).unwrap_err(), HolError::DanglingBVar(0));

    // 5. Type mismatch in MkComb
    let fbb = arena.ty_fun(b, b);
    let f = arena.mk_fvar(2, fbb);
    let err = verify_in(&mut k, &arena, &[ProofOp::Refl(f), ProofOp::Refl(x), ProofOp::MkComb(0, 1)]).unwrap_err();
    assert_eq!(err, HolError::TypeMismatch);

    // 6. Type mismatch in Beta
    let id_b = {
        let bv0 = arena.mk_bvar(0, b);
        arena.mk_abs(b, bv0)
    };
    assert_eq!(
        verify_in(&mut k, &arena, &[ProofOp::Beta { abs: id_b, arg: x }]).unwrap_err(),
        HolError::TypeMismatch
    );
    let bad_bvar = arena.mk_bvar(0, u32_ty);
    let bad_abs = arena.mk_abs(b, bad_bvar);
    assert_eq!(
        verify_in(&mut k, &arena, &[ProofOp::Beta { abs: bad_abs, arg: tr }]).unwrap_err(),
        HolError::TypeMismatch
    );

    // 7. Type mismatch in EqMp (non-Bool equality)
    let u0 = arena.intern_term(TermKind::U32Lit(0));
    let err = verify_in(&mut k, &arena, &[ProofOp::Refl(u0), ProofOp::Assume(p), ProofOp::EqMp { eq_thm: 0, p_thm: 1 }]).unwrap_err();
    assert_eq!(err, HolError::NotBool);

    // 8. Type mismatch in InstTerm
    let err = verify_in(&mut k, &arena, &[ProofOp::Refl(p), ProofOp::InstTerm { subst: vec![(0, b, x)], thm: 0 }]).unwrap_err();
    assert_eq!(err, HolError::TypeMismatch);

    // 9. DefConst with free var or free tyvar rejected
    assert_eq!(
        verify_in(&mut k, &arena, &[ProofOp::DefConst { id: 301, ty_arity: 0, rhs: p }]).unwrap_err(),
        HolError::NonClosedDef
    );
    let tv0 = arena.ty_var(0);
    let bv_t0 = arena.mk_bvar(0, tv0);
    let poly_lam = arena.mk_abs(tv0, bv_t0);
    assert_eq!(
        verify_in(&mut k, &arena, &[ProofOp::DefConst { id: 302, ty_arity: 0, rhs: poly_lam }]).unwrap_err(),
        HolError::FreeTypeVarInDef
    );

    // 10. Float .wasm rejected by WasmEval
    let float_wasm = wat_to_wasm(
        r#"(module (func (export "check") (param f32) (result f32) (f32.add (local.get 0) (local.get 0))))"#,
    );
    let float_hash = k.register_wasm_module(float_wasm);
    let err = k
        .verify_ops(&[ProofOp::WasmEval { wasm_hash: float_hash, input_bytes: vec![], fuel: 100 }])
        .unwrap_err();
    assert_eq!(err, HolError::WasmParse(ParseError::ForbiddenFloat));

    // 11. Import .wasm rejected by WasmEval
    let import_wasm = wat_to_wasm(
        r#"(module (import "env" "f" (func $f)) (func (export "check") (call $f)))"#,
    );
    let import_hash = k.register_wasm_module(import_wasm);
    let err = k
        .verify_ops(&[ProofOp::WasmEval { wasm_hash: import_hash, input_bytes: vec![], fuel: 100 }])
        .unwrap_err();
    assert_eq!(err, HolError::WasmParse(ParseError::ForbiddenImport));

    // 12. Infinite loop .wasm returns OutcomeLit(Trap(OutOfFuel)) cleanly and fails EqMp expecting Ok(1)
    let loop_wasm = wat_to_wasm(
        r#"(module (func (export "check") (result i32) (loop $l (br $l)) (i32.const 1)))"#,
    );
    let loop_hash = k.register_wasm_module(loop_wasm);
    let (_, loop_thm) = k
        .verify_ops(&[ProofOp::WasmEval { wasm_hash: loop_hash, input_bytes: vec![], fuel: 50 }])
        .expect("OutOfFuel is a clean reflected outcome");
    let (_, _, outcome_term) = k.arena().dest_eq(loop_thm.concl).unwrap();
    assert_eq!(
        k.arena().terms.get(outcome_term).unwrap(),
        &TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel))
    );
    assert_eq!(loop_thm.used_axioms, AxiomSet::WASM_EVAL_REFL);
    assert_eq!(loop_thm.used_modules, vec![loop_hash]);

    // Attempting EqMp expecting Ok(Some(I32(1))) must fail cleanly with TermMismatch
    let eval_c = arena.mk_const(CONST_EVAL_WASM, vec![]);
    let h_lit = arena.intern_term(TermKind::HashLit(loop_hash));
    let b_lit = arena.intern_term(TermKind::BytesLit(vec![]));
    let f_lit = arena.intern_term(TermKind::U64Lit(50));
    let a1 = arena.mk_app(eval_c, h_lit);
    let a2 = arena.mk_app(a1, b_lit);
    let eval_t = arena.mk_app(a2, f_lit);
    let ok1 = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
    let ty_out = arena.ty_outcome();
    let expected_eq = arena.mk_eq_typed(ty_out, eval_t, ok1);
    let err = verify_in(
        &mut k,
        &arena,
        &[
            ProofOp::WasmEval { wasm_hash: loop_hash, input_bytes: vec![], fuel: 50 },
            ProofOp::Refl(expected_eq),
            ProofOp::EqMp { eq_thm: 1, p_thm: 0 },
        ],
    )
    .unwrap_err();
    assert_eq!(err, HolError::TermMismatch);
}

#[test]
fn corrupted_holb_and_unknown_axiom_tags_rejected() {
    let mut arena = HolArena::new();

    // Bad magic
    assert_eq!(
        decode_holb(&mut arena, b"BAD!\x01\x00\x00\x00"),
        Err(HolError::InvalidHolb("bad magic"))
    );
    // Bad version
    assert_eq!(
        decode_holb(&mut arena, b"HOLW\x02\x00\x00\x00"),
        Err(HolError::InvalidHolb("unsupported version"))
    );
    // Truncated
    assert_eq!(decode_holb(&mut arena, b"HOLW\x01\x01"), Err(HolError::UnexpectedEof));
    // Trailing bytes
    assert_eq!(
        decode_holb(&mut arena, b"HOLW\x01\x00\x00\x00\xff"),
        Err(HolError::TrailingBytes)
    );
    // Unknown axiom tag 99
    let mut bad_ax = Vec::new();
    bad_ax.extend_from_slice(HOLB_MAGIC);
    bad_ax.extend_from_slice(&[1, 0, 0, 1, 12, 99]);
    assert_eq!(decode_holb(&mut arena, &bad_ax), Err(HolError::UnknownAxiom(99)));
    // Unknown ALU op tag 99 inside AluIdentity
    let mut bad_alu = Vec::new();
    bad_alu.extend_from_slice(HOLB_MAGIC);
    bad_alu.extend_from_slice(&[1, 0, 0, 1, 12, 6, 99]);
    assert_eq!(decode_holb(&mut arena, &bad_alu), Err(HolError::UnknownAxiom(99)));
    // Unknown op tag 99
    let mut bad_op = Vec::new();
    bad_op.extend_from_slice(HOLB_MAGIC);
    bad_op.extend_from_slice(&[1, 0, 0, 1, 99]);
    assert_eq!(decode_holb(&mut arena, &bad_op), Err(HolError::UnknownTag(99)));
    // Out-of-range type pool index (self-reference at type index 0)
    let mut bad_pool = Vec::new();
    bad_pool.extend_from_slice(HOLB_MAGIC);
    bad_pool.extend_from_slice(&[1, 1, 1, TY_FUN as u8, 2, 0, 0, 0, 0]);
    assert_eq!(decode_holb(&mut arena, &bad_pool), Err(HolError::PoolIndexOutOfRange));
    // Out-of-range term pool index in op
    let mut bad_tm_ref = Vec::new();
    bad_tm_ref.extend_from_slice(HOLB_MAGIC);
    bad_tm_ref.extend_from_slice(&[1, 0, 0, 1, 0, 5]);
    assert_eq!(decode_holb(&mut arena, &bad_tm_ref), Err(HolError::PoolIndexOutOfRange));

    // Canonical hashing is arena-independent
    let mut a1 = HolArena::new();
    let mut a2 = HolArena::new();
    let _noise = a2.intern_type(TypeKind::App(TY_BOOL, vec![]));
    let _noise2 = a2.intern_term(TermKind::U32Lit(999));
    let t1 = a1.mk_true();
    let t2 = a2.mk_true();
    assert_eq!(encode_term_canonical(&a1, t1).unwrap(), encode_term_canonical(&a2, t2).unwrap());
    assert_eq!(hash_thm_concl(&a1, t1).unwrap(), hash_thm_concl(&a2, t2).unwrap());
}

#[test]
fn live_pure_hol_bootstrap_derives_true_and_imp_sym_mp_imp_true_thm() {
    let holb = build_pure_hol_bootstrap_holb();
    let mut kernel = Kernel::new();
    let (imp_true_hash, thm) = kernel.verify_holb(&holb).expect("verify pure HOL bootstrap");

    assert!(thm.hyps.is_empty());
    assert_eq!(thm.used_axioms, AxiomSet::EMPTY, "pure HOL derivation must use zero axioms");
    assert!(thm.used_modules.is_empty());
    assert!(thm.used_thms.is_empty());

    // Verify conclusion is literally (IMP TRUE p) = p
    let mut ref_arena = HolArena::new();
    let b = ref_arena.ty_bool();
    let c_true = ref_arena.mk_const(C_TRUE, Vec::new());
    let c_imp = ref_arena.mk_const(C_IMP, Vec::new());
    let p = ref_arena.mk_fvar(0, b);
    let imp_t = ref_arena.mk_app(c_imp, c_true);
    let imp_t_p = ref_arena.mk_app(imp_t, p);
    let expected = ref_arena.mk_eq_typed(b, imp_t_p, p);
    assert_eq!(
        encode_term_canonical(kernel.arena(), thm.concl).unwrap(),
        encode_term_canonical(&ref_arena, expected).unwrap()
    );
    assert_eq!(kernel.get_thm(&imp_true_hash), Some(&thm));
}

#[test]
fn live_reflective_11op_holb_perf_under_6us() {
    let bootstrap_holb = build_pure_hol_bootstrap_holb();
    let mut kernel = Kernel::new();
    let (imp_true_hash, boot_thm) = kernel.verify_holb(&bootstrap_holb).expect("bootstrap");
    assert_eq!(boot_thm.used_axioms, AxiomSet::EMPTY);

    let checker_wasm = checker_257b_wasm();
    assert_eq!(checker_wasm.len(), 257, "expected 257-byte checker .wasm");
    let checker_hash = kernel.register_wasm_module(checker_wasm.clone());
    let input = 0x1234_5678u32.to_le_bytes();
    let fuel = 10_000u64;
    let ok1 = VmOutcome::Ok(Some(Val::I32(1)));

    let mut scratch_arena = HolArena::new();
    let reflected_holb = build_reflected_11op_holb(
        &mut scratch_arena,
        imp_true_hash,
        checker_hash,
        &input,
        fuel,
        ok1,
    );

    // Correctness check on one live verification
    let (refl_hash, refl_thm) = kernel.verify_holb(&reflected_holb).expect("verify 11-op reflected proof");
    assert!(refl_thm.hyps.is_empty());
    assert_eq!(refl_thm.used_axioms, AxiomSet::WASM_EVAL_REFL);
    assert_eq!(refl_thm.used_modules, vec![checker_hash]);
    assert_eq!(refl_thm.used_thms, vec![imp_true_hash]);

    // Warmup
    for _ in 0..200 {
        let (h, thm) = kernel.verify_holb(black_box(&reflected_holb)).unwrap();
        assert_eq!(h, refl_hash);
        black_box(thm.concl);
    }

    // 7 rounds of 1,000 runs (batched timer per round to avoid HPET clock_gettime overhead)
    const ROUNDS: usize = 7;
    const ITERS_PER_ROUND: usize = 1_000;
    let mut round_ns = [0u64; ROUNDS];
    let mut decode_round_ns = [0u64; ROUNDS];
    let mut parse_round_ns = [0u64; ROUNDS];
    let mut eval_round_ns = [0u64; ROUNDS];
    let mut hash_round_ns = [0u64; ROUNDS];

    let pre_parsed = parse_det_wasm(&checker_wasm).unwrap();
    let mut decode_arena = HolArena::new();
    let _ = decode_holb(&mut decode_arena, &reflected_holb).unwrap();

    for r in 0..ROUNDS {
        let t0 = Instant::now();
        let mut checksum = 0u64;
        for _ in 0..ITERS_PER_ROUND {
            let (h, thm) = kernel.verify_holb(black_box(&reflected_holb)).unwrap();
            assert_eq!(h, refl_hash);
            checksum = checksum.wrapping_add(u64::from(thm.concl.0));
        }
        round_ns[r] = t0.elapsed().as_nanos() as u64 / ITERS_PER_ROUND as u64;
        assert_eq!(checksum, u64::from(refl_thm.concl.0) * ITERS_PER_ROUND as u64);

        let td0 = Instant::now();
        for _ in 0..ITERS_PER_ROUND {
            let ops = decode_holb(&mut decode_arena, black_box(&reflected_holb)).unwrap();
            black_box(ops.len());
        }
        decode_round_ns[r] = td0.elapsed().as_nanos() as u64 / ITERS_PER_ROUND as u64;

        let tp0 = Instant::now();
        for _ in 0..ITERS_PER_ROUND {
            let m = parse_det_wasm(black_box(&checker_wasm)).unwrap();
            black_box(m);
        }
        parse_round_ns[r] = tp0.elapsed().as_nanos() as u64 / ITERS_PER_ROUND as u64;

        let te0 = Instant::now();
        for _ in 0..ITERS_PER_ROUND {
            let res = eval_module_bytes(black_box(&pre_parsed), black_box(&input), fuel);
            assert_eq!(res.outcome, ok1);
            black_box(res.fuel_used);
        }
        eval_round_ns[r] = te0.elapsed().as_nanos() as u64 / ITERS_PER_ROUND as u64;

        let th0 = Instant::now();
        for _ in 0..ITERS_PER_ROUND {
            let h = hash_thm_concl(kernel.arena(), black_box(refl_thm.concl)).unwrap();
            black_box(h);
        }
        hash_round_ns[r] = th0.elapsed().as_nanos() as u64 / ITERS_PER_ROUND as u64;
    }

    let mut sorted = round_ns;
    sorted.sort_unstable();
    let mut dec_s = decode_round_ns;
    dec_s.sort_unstable();
    let mut parse_s = parse_round_ns;
    parse_s.sort_unstable();
    let mut eval_s = eval_round_ns;
    eval_s.sort_unstable();
    let mut hash_s = hash_round_ns;
    hash_s.sort_unstable();

    let median_ns = sorted[ROUNDS / 2];
    let min_ns = sorted[0];
    let max_ns = sorted[ROUNDS - 1];
    let dec_med = dec_s[ROUNDS / 2];
    let parse_med = parse_s[ROUNDS / 2];
    let eval_med = eval_s[ROUNDS / 2];
    let hash_med = hash_s[ROUNDS / 2];
    let hol_ops_ns = median_ns.saturating_sub(dec_med + parse_med + eval_med + hash_med);

    eprintln!(
        "holb_bytes={} checker_bytes={} rounds={}x{} median={}ns ({:.3}us) range={}..{}ns | breakdown: decode={}ns wasm_parse={}ns wasm_eval={}ns concl_hash={}ns hol_ops={}ns",
        reflected_holb.len(),
        checker_wasm.len(),
        ROUNDS,
        ITERS_PER_ROUND,
        median_ns,
        median_ns as f64 / 1000.0,
        min_ns,
        max_ns,
        dec_med,
        parse_med,
        eval_med,
        hash_med,
        hol_ops_ns,
    );

    #[cfg(not(debug_assertions))]
    assert!(
        median_ns < 6_000,
        "expected median 11-op reflected .holb check < 6000ns, got {}ns",
        median_ns
    );
}
