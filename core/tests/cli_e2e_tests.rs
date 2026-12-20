use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    AxiomSet, HolArena, Kernel, ProofOp, TermId, TermKind, TypeId, CONST_EQ, CONST_EVAL_WASM,
};
use holw_core::holb::encode_holb;
use holw_core::relation::{
    AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS,
};
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};

const C_TRUE: u32 = 100;
const C_AND: u32 = 101;
const C_IMP: u32 = 102;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "holw_cli_test_{}_{}_{}",
        tag,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).expect("mkdir dst");
    for entry in fs::read_dir(src).expect("read_dir src") {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        let out = dst.join(entry.file_name());
        if path.is_dir() {
            copy_dir_recursive(&path, &out);
        } else {
            fs::copy(&path, &out).expect("copy file");
        }
    }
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
    fn new(arena: &'a mut HolArena) -> Self { Self { arena, ops: Vec::new() } }
    fn emit(&mut self, op: ProofOp) -> u32 { let i = self.ops.len() as u32; self.ops.push(op); i }
    fn refl(&mut self, t: TermId) -> u32 { self.emit(ProofOp::Refl(t)) }
    fn trans(&mut self, a: u32, b: u32) -> u32 { self.emit(ProofOp::Trans(a, b)) }
    fn mk_comb(&mut self, f: u32, a: u32) -> u32 { self.emit(ProofOp::MkComb(f, a)) }
    fn abs(&mut self, fvar_id: u32, ty: TypeId, thm: u32) -> u32 { self.emit(ProofOp::Abs { fvar_id, ty, thm }) }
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
        let (p, q, f) = (self.arena.mk_bvar(2, b), self.arena.mk_bvar(1, b), self.arena.mk_bvar(0, bbb));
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

    fn mk_and_body_p(&mut self, c_true: TermId, p: TermId) -> TermId {
        let b = self.arena.ty_bool();
        let bb = self.arena.ty_fun(b, b);
        let bbb = self.arena.ty_fun(b, bb);
        let (q, f) = (self.arena.mk_bvar(1, b), self.arena.mk_bvar(0, bbb));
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

    fn mk_and_expanded(&mut self, c_true: TermId, p: TermId, q: TermId) -> (TermId, TermId) {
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
        (lhs, rhs)
    }

    fn unfold_and(&mut self, and_def: u32, and_rhs: TermId, c_true: TermId, p: TermId, q: TermId) -> u32 {
        let r_p = self.refl(p);
        let c1 = self.mk_comb(and_def, r_p);
        let b1 = self.beta(and_rhs, p);
        let t1 = self.trans(c1, b1);
        let r_q = self.refl(q);
        let c2 = self.mk_comb(t1, r_q);
        let mid_abs = self.mk_and_body_p(c_true, p);
        let b2 = self.beta(mid_abs, q);
        self.trans(c2, b2)
    }

    fn mk_imp_rhs(&mut self, c_and: TermId) -> TermId {
        let b = self.arena.ty_bool();
        let (p, q) = (self.arena.mk_bvar(1, b), self.arena.mk_bvar(0, b));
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
    fn conj(&mut self, th_p: u32, p: TermId, th_q: u32, q: TermId, truth: u32, c_true: TermId, c_and: TermId, and_def: u32, and_rhs: TermId) -> u32 {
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
    fn conj_elim_r(&mut self, th_and: u32, p: TermId, q: TermId, truth: u32, c_true: TermId, and_def: u32, and_rhs: TermId) -> u32 {
        let b = self.arena.ty_bool();
        let unfold = self.unfold_and(and_def, and_rhs, c_true, p, q);
        let lam_eq = self.eq_mp(unfold, th_and);
        let bv0 = self.arena.mk_bvar(0, b);
        let id_b = self.arena.mk_abs(b, bv0);
        let snd_fn = self.arena.mk_abs(b, id_b);
        let r_snd = self.refl(snd_fn);
        let app_eq = self.mk_comb(lam_eq, r_snd);
        let (lhs_lam, rhs_lam) = self.mk_and_expanded(c_true, p, q);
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
    fn mp(&mut self, th_imp: u32, th_p: u32, p: TermId, q: TermId, truth: u32, c_true: TermId, c_and: TermId, and_def: u32, and_rhs: TermId, imp_def: u32, imp_rhs: TermId) -> u32 {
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

#[derive(Clone, Copy)]
struct PreludeHashes {
    true_def: Hash,
    truth: Hash,
    and_def: Hash,
    imp_true: Hash,
}

fn build_true_def_holb() -> Vec<u8> {
    let mut arena = HolArena::new();
    let true_rhs = arena.mk_true();
    encode_holb(&arena, &[ProofOp::DefConst { id: C_TRUE, ty_arity: 0, rhs: true_rhs }]).unwrap()
}

fn build_truth_holb(true_def: Hash) -> Vec<u8> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let bv0 = arena.mk_bvar(0, b);
    let id_b = arena.mk_abs(b, bv0);
    let c_true = arena.mk_const(C_TRUE, Vec::new());
    let mut pb = ProofBuilder::new(&mut arena);
    let td = pb.emit(ProofOp::RefThm(true_def));
    let td_sym = pb.sym(td, c_true, b);
    let r_id = pb.refl(id_b);
    pb.eq_mp(td_sym, r_id);
    let ops = pb.ops;
    encode_holb(&arena, &ops).unwrap()
}

fn build_and_def_holb() -> Vec<u8> {
    let mut arena = HolArena::new();
    let c_true = arena.mk_const(C_TRUE, Vec::new());
    let mut pb = ProofBuilder::new(&mut arena);
    let and_rhs = pb.mk_and_rhs(c_true);
    pb.emit(ProofOp::DefConst { id: C_AND, ty_arity: 0, rhs: and_rhs });
    let ops = pb.ops;
    encode_holb(&arena, &ops).unwrap()
}

fn build_imp_def_holb() -> Vec<u8> {
    let mut arena = HolArena::new();
    let c_and = arena.mk_const(C_AND, Vec::new());
    let mut pb = ProofBuilder::new(&mut arena);
    let imp_rhs = pb.mk_imp_rhs(c_and);
    pb.emit(ProofOp::DefConst { id: C_IMP, ty_arity: 0, rhs: imp_rhs });
    let ops = pb.ops;
    encode_holb(&arena, &ops).unwrap()
}

fn build_imp_true_holb(truth_h: Hash, and_def_h: Hash, imp_def_h: Hash) -> Vec<u8> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let c_true = arena.mk_const(C_TRUE, Vec::new());
    let c_and = arena.mk_const(C_AND, Vec::new());
    let c_imp = arena.mk_const(C_IMP, Vec::new());
    let p = arena.mk_fvar(0, b);
    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.emit(ProofOp::RefThm(truth_h));
    let and_def = pb.emit(ProofOp::RefThm(and_def_h));
    let imp_def = pb.emit(ProofOp::RefThm(imp_def_h));
    let and_rhs = pb.mk_and_rhs(c_true);
    let imp_rhs = pb.mk_imp_rhs(c_and);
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
    let _ = pb.deduct(dir2, dir1);
    let ops = pb.ops;
    encode_holb(&arena, &ops).unwrap()
}

fn admit_prelude(core: &mut Core) -> PreludeHashes {
    let true_def = core.admit(&build_true_def_holb(), Relationship::Theorem).unwrap().thm_hash;
    let truth = core.admit(&build_truth_holb(true_def), Relationship::Theorem).unwrap().thm_hash;
    let and_def = core.admit(&build_and_def_holb(), Relationship::Theorem).unwrap().thm_hash;
    let imp_def = core.admit(&build_imp_def_holb(), Relationship::Theorem).unwrap().thm_hash;
    let imp_true = core.admit(&build_imp_true_holb(truth, and_def, imp_def), Relationship::Theorem).unwrap().thm_hash;
    PreludeHashes { true_def, truth, and_def, imp_true }
}

fn admit_prelude_cli(work: &Path, cas: &Path) -> PreludeHashes {
    let run = |name: &str, bytes: &[u8]| -> Hash {
        let p = work.join(name);
        fs::write(&p, bytes).unwrap();
        let out = Command::new(bin_path())
            .args(["admit", "--cas", cas.to_str().unwrap(), "--proof", p.to_str().unwrap()])
            .output()
            .expect("admit prelude");
        assert!(out.status.success(), "{name} stderr: {}", String::from_utf8_lossy(&out.stderr));
        let s = String::from_utf8(out.stdout).unwrap();
        let entry = AdmitEntry::from_json_line(s.lines().nth(1).unwrap()).unwrap();
        assert_eq!(to_hex(&entry.thm_hash), s.lines().next().unwrap());
        entry.thm_hash
    };
    let true_def = run("true_def.holb", &build_true_def_holb());
    let truth = run("truth.holb", &build_truth_holb(true_def));
    let and_def = run("and_def.holb", &build_and_def_holb());
    let imp_def = run("imp_def.holb", &build_imp_def_holb());
    let imp_true = run("imp_true.holb", &build_imp_true_holb(truth, and_def, imp_def));
    PreludeHashes { true_def, truth, and_def, imp_true }
}

fn mk_eval_eq(arena: &mut HolArena, m: TermId, inp: TermId, fuel: TermId, out: TermId) -> TermId {
    let eval_c = arena.mk_const(CONST_EVAL_WASM, Vec::new());
    let a1 = arena.mk_app(eval_c, m);
    let a2 = arena.mk_app(a1, inp);
    let ev = arena.mk_app(a2, fuel);
    arena.mk_eq_typed(arena.ty_outcome(), ev, out)
}

fn build_spec_holb(imp_true_hash: Hash) -> Vec<u8> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let m = arena.mk_fvar(0, arena.ty_hash());
    let inp = arena.mk_fvar(1, arena.ty_bytes());
    let f = arena.mk_fvar(2, arena.ty_u64());
    let out = arena.mk_fvar(3, arena.ty_outcome());
    let tmpl = mk_eval_eq(&mut arena, m, inp, f, out);
    let ops = vec![
        ProofOp::RefThm(imp_true_hash),
        ProofOp::InstTerm { subst: vec![(0, b, tmpl)], thm: 0 },
    ];
    encode_holb(&arena, &ops).expect("encode spec")
}

fn build_reflected_10op_holb(
    spec_hash: Hash,
    wasm_hash: Hash,
    input_bytes: &[u8],
    fuel: u64,
    expected_outcome: VmOutcome,
) -> Vec<u8> {
    let mut arena = HolArena::new();
    let (b, th, tb, tu, to) = (arena.ty_bool(), arena.ty_hash(), arena.ty_bytes(), arena.ty_u64(), arena.ty_outcome());
    let h_lit = arena.intern_term(TermKind::HashLit(wasm_hash));
    let b_lit = arena.intern_term(TermKind::BytesLit(input_bytes.to_vec()));
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
    let o_lit = arena.intern_term(TermKind::OutcomeLit(expected_outcome));
    let goal = mk_eval_eq(&mut arena, h_lit, b_lit, f_lit, o_lit);
    let c_true = arena.mk_const(C_TRUE, Vec::new());
    let c_imp = arena.mk_const(C_IMP, Vec::new());
    let imp_t = arena.mk_app(c_imp, c_true);
    let imp_t_goal = arena.mk_app(imp_t, goal);
    let eq_bool = arena.mk_const(CONST_EQ, vec![b]);

    let ops = vec![
        ProofOp::WasmEval { wasm_hash, input_bytes: input_bytes.to_vec(), fuel },
        ProofOp::RefThm(spec_hash),
        ProofOp::InstTerm { subst: vec![(0, th, h_lit), (1, tb, b_lit), (2, tu, f_lit), (3, to, o_lit)], thm: 1 },
        ProofOp::Refl(eq_bool),
        ProofOp::MkComb(3, 2),
        ProofOp::Refl(imp_t_goal),
        ProofOp::MkComb(4, 5),
        ProofOp::EqMp { eq_thm: 6, p_thm: 5 },
        ProofOp::EqMp { eq_thm: 7, p_thm: 0 },
        ProofOp::EqMp { eq_thm: 2, p_thm: 8 },
    ];
    assert_eq!(ops.len(), 10);
    encode_holb(&arena, &ops).expect("encode 10-op reflected holb")
}

#[allow(clippy::too_many_arguments)]
fn build_refines_conj_holb(
    prelude: &PreludeHashes,
    old_thm: Hash,
    old_mod: Hash,
    new_thm: Hash,
    new_mod: Hash,
    input_bytes: &[u8],
    fuel: u64,
    expected_outcome: VmOutcome,
) -> Vec<u8> {
    let mut arena = HolArena::new();
    let c_true = arena.mk_const(C_TRUE, Vec::new());
    let c_and = arena.mk_const(C_AND, Vec::new());
    let b_lit = arena.intern_term(TermKind::BytesLit(input_bytes.to_vec()));
    let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
    let o_lit = arena.intern_term(TermKind::OutcomeLit(expected_outcome));
    let ho = arena.intern_term(TermKind::HashLit(old_mod));
    let hn = arena.intern_term(TermKind::HashLit(new_mod));
    let p_old = mk_eval_eq(&mut arena, ho, b_lit, f_lit, o_lit);
    let p_new = mk_eval_eq(&mut arena, hn, b_lit, f_lit, o_lit);
    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.emit(ProofOp::RefThm(prelude.truth));
    let and_def = pb.emit(ProofOp::RefThm(prelude.and_def));
    let and_rhs = pb.mk_and_rhs(c_true);
    let th_old = pb.emit(ProofOp::RefThm(old_thm));
    let th_new = pb.emit(ProofOp::RefThm(new_thm));
    let _ = pb.conj(th_old, p_old, th_new, p_new, truth, c_true, c_and, and_def, and_rhs);
    let ops = pb.ops;
    encode_holb(&arena, &ops).expect("encode refines conj holb")
}

fn build_pair_eval_eq_holb(
    mod_a: Hash,
    mod_b: Hash,
    input_bytes: &[u8],
    fuel: u64,
) -> Vec<u8> {
    let mut arena = HolArena::new();
    let to = arena.ty_outcome();
    let eq_o = arena.mk_const(CONST_EQ, vec![to]);
    let eval_c = arena.mk_const(CONST_EVAL_WASM, Vec::new());
    let hb = arena.intern_term(TermKind::HashLit(mod_b));
    let ib = arena.intern_term(TermKind::BytesLit(input_bytes.to_vec()));
    let fb = arena.intern_term(TermKind::U64Lit(fuel));
    let e1 = arena.mk_app(eval_c, hb);
    let e2 = arena.mk_app(e1, ib);
    let eval_b = arena.mk_app(e2, fb);

    let ops = vec![
        ProofOp::WasmEval { wasm_hash: mod_a, input_bytes: input_bytes.to_vec(), fuel },
        ProofOp::WasmEval { wasm_hash: mod_b, input_bytes: input_bytes.to_vec(), fuel },
        ProofOp::Refl(eq_o),
        ProofOp::MkComb(2, 1),
        ProofOp::Refl(eval_b),
        ProofOp::MkComb(3, 4),
        ProofOp::EqMp { eq_thm: 5, p_thm: 4 },
        ProofOp::Trans(0, 6),
    ];
    encode_holb(&arena, &ops).expect("encode pair eval holb")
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

fn simple_const1_wasm(extra_nop: bool) -> Vec<u8> {
    if extra_nop {
        wat_to_wasm(r#"(module (func (export "check") (param i32) (result i32) nop (i32.const 1)))"#)
    } else {
        wat_to_wasm(r#"(module (func (export "check") (param i32) (result i32) (i32.const 1)))"#)
    }
}

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_holw-core")
}

#[test]
fn relation_cli_and_jsonl_roundtrip_and_strict_rejections() {
    assert_eq!(ALLOWED_FOUNDATIONAL_AXIOMS, 0x3f);
    let h1 = sha256(b"one");
    let h2 = sha256(b"two");
    let h3 = sha256(b"three");

    let rels = [
        Relationship::Theorem,
        Relationship::Implements { spec_hash: h1, module_hash: h2 },
        Relationship::Refines { old_module_hash: h1, new_module_hash: h2, spec_hash: h3 },
        Relationship::Equivalent { lhs_hash: h1, rhs_hash: h2 },
        Relationship::SoundChecker { checker_hash: h2, spec_hash: h1 },
        Relationship::ResourceBound { module_hash: h2, max_fuel: 42_000 },
    ];

    for (i, rel) in rels.iter().enumerate() {
        let cli = rel.format_cli();
        assert_eq!(Relationship::parse_cli(&cli).unwrap(), *rel);
        let entry = AdmitEntry {
            entry_id: i as u64,
            proof_hash: h1,
            thm_hash: h2,
            relationship: rel.clone(),
            used_axioms: ALLOWED_FOUNDATIONAL_AXIOMS,
            used_modules: vec![h2],
            used_thms: vec![h1, h3],
            checker_id: 0,
        };
        let line = entry.to_json_line();
        assert!(!line.contains('\n'));
        assert_eq!(AdmitEntry::from_json_line(&line).unwrap(), entry);
    }

    let score = ScoreRecord {
        module_hash: h2,
        split: "held_out".into(),
        solved: 9,
        total: 10,
        search_fuel: 1000,
        cert_prod_fuel: 200,
        check_fuel: 50,
        archive_fuel: 10,
        install_fuel: 5,
        wall_ns: 987_654,
        note: "quote:\" slash:\\ nl:\n tab:\t ctrl:\u{0007} utf8:λ".into(),
    };
    let sline = score.to_json_line();
    assert!(!sline.contains('\n'));
    assert_eq!(ScoreRecord::from_json_line(&sline).unwrap(), score);

    // Strict JSONL rejection cases
    let valid_line = AdmitEntry {
        entry_id: 0,
        proof_hash: h1,
        thm_hash: h2,
        relationship: Relationship::Theorem,
        used_axioms: 0,
        used_modules: vec![],
        used_thms: vec![],
        checker_id: 0,
    }
    .to_json_line();

    let with_hint = valid_line.replacen(r#""entry_id":0"#, r#""entry_id":0,"hint":"evil""#, 1);
    assert_ne!(with_hint, valid_line);
    assert!(AdmitEntry::from_json_line(&with_hint).is_err());
    assert!(AdmitEntry::from_json_line(&format!("{valid_line} trailing")).is_err());
    assert!(AdmitEntry::from_json_line(&valid_line.replace(r#""used_axioms":0"#, r#""used_axioms":0,"used_axioms":0"#)).is_err());
    assert!(AdmitEntry::from_json_line(&valid_line.replace(r#""used_axioms":0"#, r#""used_axioms":-1"#)).is_err());
    assert!(AdmitEntry::from_json_line(&valid_line.replace(r#""used_axioms":0"#, r#""used_axioms":01"#)).is_err());
    assert!(AdmitEntry::from_json_line(&valid_line.replace(r#""used_axioms":0"#, r#""used_axioms":4294967296"#)).is_err());
    assert!(AdmitEntry::from_json_line(&valid_line.replace(&to_hex(&h1), "deadbeef")).is_err());
    assert!(AdmitEntry::from_json_line(&valid_line.replace(r#""kind":"theorem""#, r#""kind":"theorem","max_fuel":10"#)).is_err());
    assert!(AdmitEntry::from_json_line(&valid_line.replace(r#""kind":"theorem""#, r#""kind":"implements""#)).is_err());
    assert!(Relationship::parse_cli("implements:short:short").is_err());
    assert!(Relationship::parse_cli("theorem:extra").is_err());
}

#[test]
fn typed_relationships_admission_and_dependency_indexing() {
    let dir = temp_dir("typed_rel");
    let mut core = Core::open(&dir).expect("open fresh core");

    let mod_a = core.put_wasm(&simple_const1_wasm(false)).expect("put mod_a");
    let mod_b = core.put_wasm(&simple_const1_wasm(true)).expect("put mod_b");
    assert_ne!(mod_a, mod_b);

    let prelude = admit_prelude(&mut core);
    let spec_holb = build_spec_holb(prelude.imp_true);
    let spec = core.admit(&spec_holb, Relationship::Theorem).expect("admit spec");
    assert_eq!(spec.entry_id, 5);
    assert_eq!(spec.used_axioms, 0);

    let inp = 1u32.to_le_bytes();
    let fuel = 500u64;
    let out_a = eval_module_bytes(&parse_det_wasm(&core.get_wasm(&mod_a).unwrap()).unwrap(), &inp, fuel).outcome;

    let impl_holb_a = build_reflected_10op_holb(spec.thm_hash, mod_a, &inp, fuel, out_a);
    let e_impl = core
        .admit(&impl_holb_a, Relationship::Implements { spec_hash: spec.thm_hash, module_hash: mod_a })
        .expect("admit Implements");
    let e_chk = core
        .admit(&impl_holb_a, Relationship::SoundChecker { checker_hash: mod_a, spec_hash: spec.thm_hash })
        .expect("admit SoundChecker");
    let e_rb = core
        .admit(&impl_holb_a, Relationship::ResourceBound { module_hash: mod_a, max_fuel: fuel })
        .expect("admit ResourceBound");

    // Idempotent re-admission of identical (proof, thm, rel) returns exact existing entry
    let e_impl_again = core
        .admit(&impl_holb_a, Relationship::Implements { spec_hash: spec.thm_hash, module_hash: mod_a })
        .expect("idempotent re-admit");
    assert_eq!(e_impl_again, e_impl);

    // Refines & Equivalent using two modules
    let impl_holb_b = build_reflected_10op_holb(spec.thm_hash, mod_b, &inp, fuel, out_a);
    let e_impl_b = core
        .admit(&impl_holb_b, Relationship::Implements { spec_hash: spec.thm_hash, module_hash: mod_b })
        .expect("admit Implements mod_b");
    let ref_holb = build_refines_conj_holb(&prelude, e_impl.thm_hash, mod_a, e_impl_b.thm_hash, mod_b, &inp, fuel, out_a);
    let e_ref = core
        .admit(&ref_holb, Relationship::Refines { old_module_hash: mod_a, new_module_hash: mod_b, spec_hash: spec.thm_hash })
        .expect("admit Refines");
    let pair_holb = build_pair_eval_eq_holb(mod_a, mod_b, &inp, fuel);
    let e_eq = core
        .admit(&pair_holb, Relationship::Equivalent { lhs_hash: mod_a, rhs_hash: mod_b })
        .expect("admit Equivalent");

    // Theorem-to-theorem Equivalent using two distinct admitted theorems
    let mut teq_arena = HolArena::new();
    let teq_holb = encode_holb(&teq_arena, &[
        ProofOp::RefThm(prelude.true_def),
        ProofOp::RefThm(prelude.truth),
        ProofOp::DeductAntisym(0, 1),
    ]).unwrap();
    let e_thm_eq = core
        .admit(&teq_holb, Relationship::Equivalent { lhs_hash: prelude.true_def, rhs_hash: prelude.truth })
        .expect("admit theorem-to-theorem Equivalent");
    let _ = &mut teq_arena;

    // Conflicting proof for the same (thm_hash, relationship) is rejected as DuplicateEntry
    let mut alt_arena = HolArena::new();
    let alt_refl_ops = vec![ProofOp::RefThm(e_impl.thm_hash)];
    let alt_holb = encode_holb(&alt_arena, &alt_refl_ops).unwrap();
    let dup_err = core
        .admit(&alt_holb, Relationship::Implements { spec_hash: spec.thm_hash, module_hash: mod_a })
        .unwrap_err();
    assert!(matches!(dup_err, CoreError::DuplicateEntry(h) if h == e_impl.thm_hash));
    let _ = &mut alt_arena;

    // Query indices
    assert_eq!(core.entries().len(), 13);
    assert_eq!(core.by_thm(&spec.thm_hash), Some(&spec));
    assert_eq!(core.by_spec(&spec.thm_hash).len(), 4); // Implements(a), SoundChecker(a), Implements(b), Refines(a,b)
    assert_eq!(core.by_module(&mod_a).len(), 5);
    assert_eq!(core.by_module(&mod_b).len(), 3);
    assert_eq!(core.dependents_of(&spec.thm_hash).len(), 5);
    assert_eq!(core.dependents_of(&prelude.imp_true).len(), 6);
    assert_eq!(e_chk.used_axioms, AxiomSet::WASM_EVAL_REFL.0);
    assert_eq!(e_rb.entry_id, 8);
    assert_eq!(e_ref.entry_id, 10);
    assert_eq!(e_eq.entry_id, 11);
    assert_eq!(e_thm_eq.entry_id, 12);

    // Clean-slate replay from disk reproduces exact state and indices
    let replayed = Core::replay(&dir).expect("clean-slate replay");
    assert_eq!(replayed.entries(), core.entries());
    assert_eq!(replayed.by_spec(&spec.thm_hash).len(), 4);
    assert_eq!(replayed.by_module(&mod_a).len(), 5);
    assert_eq!(replayed.by_module(&mod_b).len(), 3);
    assert_eq!(replayed.dependents_of(&spec.thm_hash).len(), 5);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn unbound_relationship_and_transactional_rollback() {
    let dir = temp_dir("rollback");
    let mut core = Core::open(&dir).expect("open");

    // Reject float/import wasm before storing
    let float_wasm = wat_to_wasm(r#"(module (func (export "check") (param f32) (result f32) (local.get 0)))"#);
    assert!(matches!(core.put_wasm(&float_wasm), Err(CoreError::Wasm(_))));
    assert_eq!(fs::read_dir(dir.join("blobs")).unwrap().count(), 0);

    let mod_a = core.put_wasm(&simple_const1_wasm(false)).expect("put mod_a");
    let mod_b = core.put_wasm(&simple_const1_wasm(true)).expect("put mod_b");
    let prelude = admit_prelude(&mut core);
    let spec = core.admit(&build_spec_holb(prelude.imp_true), Relationship::Theorem).unwrap();

    let blobs_before = fs::read_dir(dir.join("blobs")).unwrap().count();
    let ledger_before = fs::read_to_string(dir.join("ledger.jsonl")).unwrap();

    // 1. Unbound Refl(TRUE) rejected for SoundChecker, Implements, ResourceBound
    let mut arena = HolArena::new();
    let tr = arena.mk_true();
    let refl_true_holb = encode_holb(&arena, &[ProofOp::Refl(tr)]).unwrap();
    assert!(matches!(
        core.admit(&refl_true_holb, Relationship::SoundChecker { checker_hash: mod_a, spec_hash: spec.thm_hash }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&refl_true_holb, Relationship::Implements { spec_hash: spec.thm_hash, module_hash: mod_a }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&refl_true_holb, Relationship::ResourceBound { module_hash: mod_a, max_fuel: 500 }),
        Err(CoreError::UnboundRelationship(_))
    ));

    // 2. Wrong module hash / wrong fuel rejected
    let inp = 7u32.to_le_bytes();
    let out_a = eval_module_bytes(&parse_det_wasm(&core.get_wasm(&mod_a).unwrap()).unwrap(), &inp, 500).outcome;
    let holb_a = build_reflected_10op_holb(spec.thm_hash, mod_a, &inp, 500, out_a);
    assert!(matches!(
        core.admit(&holb_a, Relationship::SoundChecker { checker_hash: mod_b, spec_hash: spec.thm_hash }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&holb_a, Relationship::ResourceBound { module_hash: mod_a, max_fuel: 999 }),
        Err(CoreError::UnboundRelationship(_))
    ));

    // 3. Proof with DefConst that fails binding rolls back BOTH CAS AND Kernel/def_rhs state
    let def_const_holb = encode_holb(&arena, &[ProofOp::DefConst { id: 555, ty_arity: 0, rhs: tr }]).unwrap();
    assert!(matches!(
        core.admit(&def_const_holb, Relationship::SoundChecker { checker_hash: mod_a, spec_hash: spec.thm_hash }),
        Err(CoreError::UnboundRelationship(_))
    ));
    // Verify nothing was written to CAS on any failed admission
    assert_eq!(fs::read_dir(dir.join("blobs")).unwrap().count(), blobs_before);
    assert_eq!(fs::read_to_string(dir.join("ledger.jsonl")).unwrap(), ledger_before);
    // Verify DefConst was genuinely rolled back in kernel: admitting it as Theorem now succeeds!
    let def_entry = core.admit(&def_const_holb, Relationship::Theorem).expect("DefConst rolled back cleanly");
    assert_eq!(def_entry.entry_id, 6);
    // Verify def_rhs was cleanly rebuilt across rollback: legitimate Implements still succeeds!
    let impl_entry = core
        .admit(&holb_a, Relationship::Implements { spec_hash: spec.thm_hash, module_hash: mod_a })
        .expect("Implements succeeds after rebuild_kernel");
    assert_eq!(impl_entry.entry_id, 7);

    // 4. Corrupt .holb rejected without mutating CAS
    let blobs_mid = fs::read_dir(dir.join("blobs")).unwrap().count();
    let ledger_mid = fs::read_to_string(dir.join("ledger.jsonl")).unwrap();
    assert!(matches!(core.admit(b"NOT_A_HOLB", Relationship::Theorem), Err(CoreError::Hol(_))));
    assert_eq!(fs::read_dir(dir.join("blobs")).unwrap().count(), blobs_mid);
    assert_eq!(fs::read_to_string(dir.join("ledger.jsonl")).unwrap(), ledger_mid);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rejects_refl_and_fake_and_relationship_forgeries() {
    let mut core = Core::in_memory();
    let mod_a = core.put_wasm(&simple_const1_wasm(false)).expect("put mod_a");
    let mod_b = core.put_wasm(&simple_const1_wasm(true)).expect("put mod_b");
    let mod_zero = core
        .put_wasm(&wat_to_wasm(r#"(module (func (export "check") (param i32) (result i32) (i32.const 0)))"#))
        .expect("put mod_zero");
    let prelude = admit_prelude(&mut core);
    let inp = 1u32.to_le_bytes();
    let fuel = 500u64;

    // Case B spec (IMP TRUE template = template)
    let tmpl_spec = core.admit(&build_spec_holb(prelude.imp_true), Relationship::Theorem).unwrap().thm_hash;

    // Case A spec (DefConst SPEC_C = \m:hash. eval_wasm(m, inp, fuel) = Ok(I32(1)))
    const SPEC_C: u32 = 200;
    let def_spec_hash = {
        let mut arena = HolArena::new();
        let th = arena.ty_hash();
        let m_bv = arena.mk_bvar(0, th);
        let b_lit = arena.intern_term(TermKind::BytesLit(inp.to_vec()));
        let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
        let ok1 = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let body = mk_eval_eq(&mut arena, m_bv, b_lit, f_lit, ok1);
        let rhs = arena.mk_abs(th, body);
        let holb = encode_holb(&arena, &[ProofOp::DefConst { id: SPEC_C, ty_arity: 0, rhs }]).unwrap();
        core.admit(&holb, Relationship::Theorem).unwrap().thm_hash
    };

    // Helper: Refl((\x:hash. HashLit m) (HashLit s)), optionally smuggling RefThm(spec_hash) into used_thms
    let mk_refl_hash_forgery = |m: Hash, s: Hash, smuggle_spec: Option<Hash>| -> Vec<u8> {
        let mut arena = HolArena::new();
        let th = arena.ty_hash();
        let hm = arena.intern_term(TermKind::HashLit(m));
        let hs = arena.intern_term(TermKind::HashLit(s));
        let lam = arena.mk_abs(th, hm);
        let redex = arena.mk_app(lam, hs);
        let ops = match smuggle_spec {
            None => vec![ProofOp::Refl(redex)],
            Some(sh) => vec![
                ProofOp::RefThm(sh),
                ProofOp::Refl(redex),
                ProofOp::DeductAntisym(0, 1),
                ProofOp::EqMp { eq_thm: 2, p_thm: 0 },
            ],
        };
        encode_holb(&arena, &ops).unwrap()
    };

    // Attack 1: Refl((\x:hash. HashLit m) (HashLit s)) as Implements, SoundChecker, Refines (both Case A & Case B, with and without smuggled RefThm)
    for spec_h in [tmpl_spec, def_spec_hash] {
        for smuggle in [None, Some(spec_h)] {
            let forgery = mk_refl_hash_forgery(mod_a, spec_h, smuggle);
            assert!(matches!(
                core.admit(&forgery, Relationship::Implements { spec_hash: spec_h, module_hash: mod_a }),
                Err(CoreError::UnboundRelationship(_))
            ));
            assert!(matches!(
                core.admit(&forgery, Relationship::SoundChecker { checker_hash: mod_a, spec_hash: spec_h }),
                Err(CoreError::UnboundRelationship(_))
            ));
            assert!(matches!(
                core.admit(&forgery, Relationship::Refines { old_module_hash: mod_a, new_module_hash: mod_b, spec_hash: spec_h }),
                Err(CoreError::UnboundRelationship(_))
            ));
        }
    }

    // Attack 2: Refl((\x:u64. HashLit m) (U64Lit 1)) as ResourceBound { m, max_fuel: 1 }
    let refl_u64_forgery = {
        let mut arena = HolArena::new();
        let hm = arena.intern_term(TermKind::HashLit(mod_a));
        let u1 = arena.intern_term(TermKind::U64Lit(1));
        let lam = arena.mk_abs(arena.ty_u64(), hm);
        let redex = arena.mk_app(lam, u1);
        encode_holb(&arena, &[ProofOp::Refl(redex)]).unwrap()
    };
    assert!(matches!(
        core.admit(&refl_u64_forgery, Relationship::ResourceBound { module_hash: mod_a, max_fuel: 1 }),
        Err(CoreError::UnboundRelationship(_))
    ));

    // Attack 3: Refl(eval_wasm(m, b"", 1)) as Equivalent { m, m } and ResourceBound { m, 1 }
    let refl_eval_forgery = {
        let mut arena = HolArena::new();
        let ev = arena.mk_const(CONST_EVAL_WASM, Vec::new());
        let hm = arena.intern_term(TermKind::HashLit(mod_a));
        let b0 = arena.intern_term(TermKind::BytesLit(Vec::new()));
        let u1 = arena.intern_term(TermKind::U64Lit(1));
        let a1 = arena.mk_app(ev, hm);
        let a2 = arena.mk_app(a1, b0);
        let eval_t = arena.mk_app(a2, u1);
        encode_holb(&arena, &[ProofOp::Refl(eval_t)]).unwrap()
    };
    assert!(matches!(
        core.admit(&refl_eval_forgery, Relationship::Equivalent { lhs_hash: mod_a, rhs_hash: mod_a }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&refl_eval_forgery, Relationship::ResourceBound { module_hash: mod_a, max_fuel: 1 }),
        Err(CoreError::UnboundRelationship(_))
    ));
    // Also reject Refl(thm) as Equivalent { thm, thm }
    let refl_thm_eq = {
        let arena = HolArena::new();
        let ops = vec![ProofOp::RefThm(prelude.truth), ProofOp::DeductAntisym(0, 0)];
        encode_holb(&arena, &ops).unwrap()
    };
    assert!(matches!(
        core.admit(&refl_thm_eq, Relationship::Equivalent { lhs_hash: prelude.truth, rhs_hash: prelude.truth }),
        Err(CoreError::UnboundRelationship(_))
    ));

    // Attack 4: DefConst FAKE_AND = \p q. TRUE used to wrap spec m (even for mod_zero which FAILS SPEC_C!)
    const FAKE_AND: u32 = 777;
    let fake_and_def = {
        let mut arena = HolArena::new();
        let b = arena.ty_bool();
        let c_true = arena.mk_const(C_TRUE, Vec::new());
        let inner = arena.mk_abs(b, c_true);
        let rhs = arena.mk_abs(b, inner);
        let holb = encode_holb(&arena, &[ProofOp::DefConst { id: FAKE_AND, ty_arity: 0, rhs }]).unwrap();
        core.admit(&holb, Relationship::Theorem).unwrap().thm_hash
    };
    let fake_and_wrapped = {
        let mut arena = HolArena::new();
        let b = arena.ty_bool();
        let c_true = arena.mk_const(C_TRUE, Vec::new());
        let c_fake = arena.mk_const(FAKE_AND, Vec::new());
        let c_spec = arena.mk_const(SPEC_C, Vec::new());
        let hz = arena.intern_term(TermKind::HashLit(mod_zero));
        let false_claim = arena.mk_app(c_spec, hz);
        let fa_p = arena.mk_app(c_fake, false_claim);
        let fa_pq = arena.mk_app(fa_p, c_true);
        let inner_abs = arena.mk_abs(b, c_true);
        let outer_abs = arena.mk_abs(b, inner_abs);
        let mut pb = ProofBuilder::new(&mut arena);
        let th_def = pb.emit(ProofOp::RefThm(fake_and_def));
        let th_truth = pb.emit(ProofOp::RefThm(prelude.truth));
        let th_spec_ref = pb.emit(ProofOp::RefThm(def_spec_hash));
        let r_p = pb.refl(false_claim);
        let c1 = pb.mk_comb(th_def, r_p);
        let b1 = pb.beta(outer_abs, false_claim);
        let t1 = pb.trans(c1, b1);
        let r_q = pb.refl(c_true);
        let c2 = pb.mk_comb(t1, r_q);
        let b2 = pb.beta(inner_abs, c_true);
        let t2 = pb.trans(c2, b2); // FAKE_AND (SPEC_C mod_zero) C_TRUE = C_TRUE
        let sym = pb.sym(t2, fa_pq, b);
        let forged = pb.eq_mp(sym, th_truth); // FAKE_AND (SPEC_C mod_zero) C_TRUE
        let smuggle = pb.deduct(th_spec_ref, forged);
        let _ = pb.eq_mp(smuggle, th_spec_ref); // same concl, with def_spec_hash in used_thms!
        let ops = pb.ops;
        encode_holb(&arena, &ops).unwrap()
    };
    assert!(matches!(
        core.admit(&fake_and_wrapped, Relationship::Implements { spec_hash: def_spec_hash, module_hash: mod_zero }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&fake_and_wrapped, Relationship::SoundChecker { checker_hash: mod_zero, spec_hash: def_spec_hash }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&fake_and_wrapped, Relationship::Refines { old_module_hash: mod_zero, new_module_hash: mod_a, spec_hash: def_spec_hash }),
        Err(CoreError::UnboundRelationship(_))
    ));
    // Also reject FAKE_IMP = \p q. q masquerading as a Case B IMP TRUE template = template spec!
    const FAKE_IMP: u32 = 778;
    let fake_imp_spec_hash = {
        let mut arena = HolArena::new();
        let b = arena.ty_bool();
        let bv0 = arena.mk_bvar(0, b);
        let inner = arena.mk_abs(b, bv0);
        let rhs = arena.mk_abs(b, inner);
        let def_holb = encode_holb(&arena, &[ProofOp::DefConst { id: FAKE_IMP, ty_arity: 0, rhs }]).unwrap();
        let fake_imp_def = core.admit(&def_holb, Relationship::Theorem).unwrap().thm_hash;
        let m = arena.mk_fvar(0, arena.ty_hash());
        let inp_v = arena.mk_fvar(1, arena.ty_bytes());
        let f_v = arena.mk_fvar(2, arena.ty_u64());
        let o_v = arena.mk_fvar(3, arena.ty_outcome());
        let tmpl = mk_eval_eq(&mut arena, m, inp_v, f_v, o_v);
        let c_true = arena.mk_const(C_TRUE, Vec::new());
        let mut pb = ProofBuilder::new(&mut arena);
        let th_def = pb.emit(ProofOp::RefThm(fake_imp_def));
        let r_t = pb.refl(c_true);
        let c1 = pb.mk_comb(th_def, r_t);
        let b1 = pb.beta(rhs, c_true);
        let t1 = pb.trans(c1, b1);
        let r_tmpl = pb.refl(tmpl);
        let c2 = pb.mk_comb(t1, r_tmpl);
        let b2 = pb.beta(inner, tmpl);
        let _ = pb.trans(c2, b2); // FAKE_IMP C_TRUE tmpl = tmpl
        let ops = pb.ops;
        let holb = encode_holb(&arena, &ops).unwrap();
        core.admit(&holb, Relationship::Theorem).unwrap().thm_hash
    };
    let fake_imp_claim = {
        let mut arena = HolArena::new();
        let (th, tb, tu, to) = (arena.ty_hash(), arena.ty_bytes(), arena.ty_u64(), arena.ty_outcome());
        let hm = arena.intern_term(TermKind::HashLit(mod_a));
        let bi = arena.intern_term(TermKind::BytesLit(inp.to_vec()));
        let fu = arena.intern_term(TermKind::U64Lit(fuel));
        let ok1 = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let ops = vec![
            ProofOp::WasmEval { wasm_hash: mod_a, input_bytes: inp.to_vec(), fuel },
            ProofOp::RefThm(fake_imp_spec_hash),
            ProofOp::InstTerm { subst: vec![(0, th, hm), (1, tb, bi), (2, tu, fu), (3, to, ok1)], thm: 1 },
            ProofOp::DeductAntisym(2, 0),
            ProofOp::EqMp { eq_thm: 3, p_thm: 2 },
        ];
        encode_holb(&arena, &ops).unwrap()
    };
    assert!(matches!(
        core.admit(&fake_imp_claim, Relationship::Implements { spec_hash: fake_imp_spec_hash, module_hash: mod_a }),
        Err(CoreError::UnboundRelationship(_))
    ));

    // Attack 5: WasmEval returning Trap(OutOfFuel) at max_fuel -> rejected for ResourceBound
    let oof_0_holb = {
        let arena = HolArena::new();
        encode_holb(&arena, &[ProofOp::WasmEval { wasm_hash: mod_a, input_bytes: inp.to_vec(), fuel: 0 }]).unwrap()
    };
    assert!(matches!(
        core.admit(&oof_0_holb, Relationship::ResourceBound { module_hash: mod_a, max_fuel: 0 }),
        Err(CoreError::UnboundRelationship(_))
    ));
    let oof_1_holb = {
        let arena = HolArena::new();
        // mod_b has `nop; i32.const 1` so fuel=1 traps OutOfFuel!
        let run = eval_module_bytes(&parse_det_wasm(&core.get_wasm(&mod_b).unwrap()).unwrap(), &inp, 1);
        assert_eq!(run.outcome, VmOutcome::Trap(Trap::OutOfFuel));
        encode_holb(&arena, &[ProofOp::WasmEval { wasm_hash: mod_b, input_bytes: inp.to_vec(), fuel: 1 }]).unwrap()
    };
    assert!(matches!(
        core.admit(&oof_1_holb, Relationship::ResourceBound { module_hash: mod_b, max_fuel: 1 }),
        Err(CoreError::UnboundRelationship(_))
    ));
    // Also reject conjunction of Ok at max_fuel AND Trap(OutOfFuel) at max_fuel!
    let mixed_oof_holb = {
        let mod_branch = core
            .put_wasm(&wat_to_wasm(
                r#"(module (func (export "check") (param i32) (result i32)
                    (if (result i32) (local.get 0) (then nop nop nop (i32.const 1)) (else (i32.const 1)))))"#,
            ))
            .unwrap();
        let inp_ok = 0u32.to_le_bytes();
        let inp_oof = 1u32.to_le_bytes();
        let m_parsed = parse_det_wasm(&core.get_wasm(&mod_branch).unwrap()).unwrap();
        let ok_run = eval_module_bytes(&m_parsed, &inp_ok, 100);
        let max_f = ok_run.fuel_used;
        assert_eq!(eval_module_bytes(&m_parsed, &inp_ok, max_f).outcome, VmOutcome::Ok(Some(Val::I32(1))));
        assert_eq!(eval_module_bytes(&m_parsed, &inp_oof, max_f).outcome, VmOutcome::Trap(Trap::OutOfFuel));
        let mut arena = HolArena::new();
        let c_true = arena.mk_const(C_TRUE, Vec::new());
        let c_and = arena.mk_const(C_AND, Vec::new());
        let hm = arena.intern_term(TermKind::HashLit(mod_branch));
        let f_lit = arena.intern_term(TermKind::U64Lit(max_f));
        let b_ok = arena.intern_term(TermKind::BytesLit(inp_ok.to_vec()));
        let b_oof = arena.intern_term(TermKind::BytesLit(inp_oof.to_vec()));
        let o_ok = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let o_oof = arena.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)));
        let p1 = mk_eval_eq(&mut arena, hm, b_ok, f_lit, o_ok);
        let p2 = mk_eval_eq(&mut arena, hm, b_oof, f_lit, o_oof);
        let mut pb = ProofBuilder::new(&mut arena);
        let truth = pb.emit(ProofOp::RefThm(prelude.truth));
        let and_def = pb.emit(ProofOp::RefThm(prelude.and_def));
        let and_rhs = pb.mk_and_rhs(c_true);
        let th1 = pb.emit(ProofOp::WasmEval { wasm_hash: mod_branch, input_bytes: inp_ok.to_vec(), fuel: max_f });
        let th2 = pb.emit(ProofOp::WasmEval { wasm_hash: mod_branch, input_bytes: inp_oof.to_vec(), fuel: max_f });
        let _ = pb.conj(th1, p1, th2, p2, truth, c_true, c_and, and_def, and_rhs);
        let ops = pb.ops;
        (mod_branch, max_f, encode_holb(&arena, &ops).unwrap())
    };
    assert!(matches!(
        core.admit(&mixed_oof_holb.2, Relationship::ResourceBound { module_hash: mixed_oof_holb.0, max_fuel: mixed_oof_holb.1 }),
        Err(CoreError::UnboundRelationship(_))
    ));

    // Attack 7: Two distinct non-equivalent modules (mod_a returns 1, mod_zero returns 0) both trap OutOfFuel at fuel=0 -> Equivalent at fuel=0 must be rejected!
    let eq_fuel0_holb = {
        let mut arena = HolArena::new();
        let to = arena.ty_outcome();
        let ev = arena.mk_const(CONST_EVAL_WASM, Vec::new());
        let hz = arena.intern_term(TermKind::HashLit(mod_zero));
        let bi = arena.intern_term(TermKind::BytesLit(inp.to_vec()));
        let f0 = arena.intern_term(TermKind::U64Lit(0));
        let a1 = arena.mk_app(ev, hz);
        let a2 = arena.mk_app(a1, bi);
        let eval_z = arena.mk_app(a2, f0);
        let mut pb = ProofBuilder::new(&mut arena);
        let t_a = pb.emit(ProofOp::WasmEval { wasm_hash: mod_a, input_bytes: inp.to_vec(), fuel: 0 });
        let t_z = pb.emit(ProofOp::WasmEval { wasm_hash: mod_zero, input_bytes: inp.to_vec(), fuel: 0 });
        let t_z_sym = pb.sym(t_z, eval_z, to);
        let _ = pb.trans(t_a, t_z_sym);
        let ops = pb.ops;
        encode_holb(&arena, &ops).unwrap()
    };
    assert!(matches!(
        core.admit(&eq_fuel0_holb, Relationship::Equivalent { lhs_hash: mod_a, rhs_hash: mod_zero }),
        Err(CoreError::UnboundRelationship(_))
    ));

    // Attack 6: Valid Implements for mod_a admitted as Implements for mod_b -> rejected!
    let out_a = VmOutcome::Ok(Some(Val::I32(1)));
    let valid_impl_a = build_reflected_10op_holb(tmpl_spec, mod_a, &inp, fuel, out_a);
    core.admit(&valid_impl_a, Relationship::Implements { spec_hash: tmpl_spec, module_hash: mod_a })
        .expect("legitimate mod_a Implements succeeds");
    assert!(matches!(
        core.admit(&valid_impl_a, Relationship::Implements { spec_hash: tmpl_spec, module_hash: mod_b }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&valid_impl_a, Relationship::SoundChecker { checker_hash: mod_b, spec_hash: tmpl_spec }),
        Err(CoreError::UnboundRelationship(_))
    ));
    assert!(matches!(
        core.admit(&valid_impl_a, Relationship::ResourceBound { module_hash: mod_b, max_fuel: fuel }),
        Err(CoreError::UnboundRelationship(_))
    ));
}

#[test]
fn empirical_score_separation_from_ledger_and_replay() {
    let dir = temp_dir("scores");
    let mut core = Core::open(&dir).expect("open");
    let mod_h = core.put_wasm(&simple_const1_wasm(false)).unwrap();
    let boot = core.admit(&build_true_def_holb(), Relationship::Theorem).unwrap();

    let rec = ScoreRecord {
        module_hash: mod_h,
        split: "bench".into(),
        solved: 50,
        total: 50,
        search_fuel: 1000,
        cert_prod_fuel: 300,
        check_fuel: 80,
        archive_fuel: 12,
        install_fuel: 4,
        wall_ns: 123_456,
        note: "baseline".into(),
    };
    let ledger_before = fs::read_to_string(dir.join("ledger.jsonl")).unwrap();
    core.record_score(rec.clone()).expect("record_score");
    assert_eq!(fs::read_to_string(dir.join("ledger.jsonl")).unwrap(), ledger_before);
    assert_eq!(core.scores().unwrap(), vec![rec]);

    // Tampering scores.jsonl MUST NOT affect Core::replay
    fs::write(dir.join("scores.jsonl"), "{{CORRUPT SCORE GARBAGE\n").unwrap();
    let replayed = Core::replay(&dir).expect("replay must ignore scores.jsonl");
    assert_eq!(replayed.entries().len(), 1);
    assert_eq!(replayed.entries()[0].thm_hash, boot.thm_hash);

    // Deleting scores.jsonl MUST NOT affect Core::replay
    fs::remove_file(dir.join("scores.jsonl")).unwrap();
    let replayed2 = Core::replay(&dir).expect("replay succeeds without scores.jsonl");
    assert_eq!(replayed2.entries().len(), 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn live_cli_e2e_and_four_tampering_negative_controls() {
    let work = temp_dir("cli_e2e");
    let cas = work.join("cas");
    let wasm_bytes = checker_257b_wasm();
    let wasm_file = work.join("checker.wasm");
    fs::write(&wasm_file, &wasm_bytes).unwrap();

    // 1. put-wasm
    let out = Command::new(bin_path())
        .args(["put-wasm", "--cas", cas.to_str().unwrap(), wasm_file.to_str().unwrap()])
        .output()
        .expect("run put-wasm");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let wasm_hex = String::from_utf8(out.stdout).unwrap().trim().to_string();
    let wasm_hash = sha256(&wasm_bytes);
    assert_eq!(wasm_hex, to_hex(&wasm_hash));

    // 2. admit prelude & spec
    let prelude = admit_prelude_cli(&work, &cas);

    let spec_file = work.join("spec.holb");
    fs::write(&spec_file, build_spec_holb(prelude.imp_true)).unwrap();
    let out = Command::new(bin_path())
        .args(["admit", "--cas", cas.to_str().unwrap(), "--proof", spec_file.to_str().unwrap()])
        .output()
        .expect("admit spec");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let spec_stdout = String::from_utf8(out.stdout).unwrap();
    let spec_entry = AdmitEntry::from_json_line(spec_stdout.lines().nth(1).unwrap()).unwrap();
    let spec_hex = to_hex(&spec_entry.thm_hash);

    // 3. admit reflected Implements, SoundChecker, ResourceBound
    let inp = 0x1234_5678u32.to_le_bytes();
    let fuel = 10_000u64;
    let outcome = eval_module_bytes(&parse_det_wasm(&wasm_bytes).unwrap(), &inp, fuel).outcome;
    let refl_bytes = build_reflected_10op_holb(spec_entry.thm_hash, wasm_hash, &inp, fuel, outcome);
    let refl_file = work.join("refl.holb");
    fs::write(&refl_file, &refl_bytes).unwrap();

    for rel in [
        format!("implements:{spec_hex}:{wasm_hex}"),
        format!("sound-checker:{wasm_hex}:{spec_hex}"),
        format!("resource-bound:{wasm_hex}:{fuel}"),
    ] {
        let out = Command::new(bin_path())
            .args(["admit", "--cas", cas.to_str().unwrap(), "--proof", refl_file.to_str().unwrap(), "--rel", &rel])
            .output()
            .expect("admit rel");
        assert!(out.status.success(), "rel={rel} stderr: {}", String::from_utf8_lossy(&out.stderr));
    }

    // 4. record-score
    let out = Command::new(bin_path())
        .args([
            "record-score", "--cas", cas.to_str().unwrap(), "--module", &wasm_hex,
            "--split", "held_out", "--solved", "48", "--total", "50",
            "--search-fuel", "5000", "--cert-prod-fuel", "800", "--check-fuel", "120",
            "--archive-fuel", "30", "--install-fuel", "10", "--wall-ns", "42000", "--note", "v1",
        ])
        .output()
        .expect("record-score");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));

    // 5. inspect (all, --module, --spec, --scores)
    let out = Command::new(bin_path())
        .args(["inspect", "--cas", cas.to_str().unwrap(), "--module", &wasm_hex])
        .output()
        .expect("inspect module");
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap().lines().count(), 3);

    let out = Command::new(bin_path())
        .args(["inspect", "--cas", cas.to_str().unwrap(), "--spec", &spec_hex])
        .output()
        .expect("inspect spec");
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap().lines().count(), 2);

    let out = Command::new(bin_path())
        .args(["inspect", "--cas", cas.to_str().unwrap(), "--scores"])
        .output()
        .expect("inspect scores");
    assert!(out.status.success());
    let score_lines: Vec<_> = String::from_utf8(out.stdout).unwrap().lines().map(String::from).collect();
    assert_eq!(score_lines.len(), 1);
    assert_eq!(ScoreRecord::from_json_line(&score_lines[0]).unwrap().solved, 48);

    // 6. Clean replay exits 0 (and invalid --allow-checker-bridge hash fails cleanly)
    let out = Command::new(bin_path())
        .args(["replay", "--cas", cas.to_str().unwrap()])
        .output()
        .expect("replay clean");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let replay_msg = String::from_utf8(out.stdout).unwrap();
    assert!(replay_msg.contains("OK: replayed 9 entries (1 wasm modules)"), "got: {replay_msg}");
    assert!(!replay_msg.contains("conditional_bridges="), "unconditional CAS must not report conditional_bridges: {replay_msg}");

    let out_bad_bridge = Command::new(bin_path())
        .args(["replay", "--cas", cas.to_str().unwrap(), "--allow-checker-bridge", "not_a_valid_hash"])
        .output()
        .expect("replay bad bridge flag");
    assert!(!out_bad_bridge.status.success(), "malformed --allow-checker-bridge hash MUST fail");

    // Negative control (a): Flip 1 byte in .wasm blob -> replay exits nonzero
    let cas_a = work.join("tamper_wasm");
    copy_dir_recursive(&cas, &cas_a);
    let wasm_blob = cas_a.join("blobs").join(format!("{wasm_hex}.wasm"));
    let mut b = fs::read(&wasm_blob).unwrap();
    b[0] ^= 0xff;
    fs::write(&wasm_blob, b).unwrap();
    let out = Command::new(bin_path()).args(["replay", "--cas", cas_a.to_str().unwrap()]).output().unwrap();
    assert!(!out.status.success(), "tampered .wasm MUST fail replay");

    // Negative control (b): Flip 1 byte in .holb blob -> replay exits nonzero
    let cas_b = work.join("tamper_holb");
    copy_dir_recursive(&cas, &cas_b);
    let refl_hex = to_hex(&sha256(&refl_bytes));
    let holb_blob = cas_b.join("blobs").join(format!("{refl_hex}.holb"));
    let mut b = fs::read(&holb_blob).unwrap();
    let last = b.len() - 1;
    b[last] ^= 0x01;
    fs::write(&holb_blob, b).unwrap();
    let out = Command::new(bin_path()).args(["replay", "--cas", cas_b.to_str().unwrap()]).output().unwrap();
    assert!(!out.status.success(), "tampered .holb MUST fail replay");

    // Negative control (c): Inject non-foundational fixture axiom bit (64 and 1<<10) into ledger.jsonl -> replay exits nonzero
    for bad_bit in [64u32, 1u32 << 10] {
        let cas_c = work.join(format!("tamper_axiom_{bad_bit}"));
        copy_dir_recursive(&cas, &cas_c);
        let lp = cas_c.join("ledger.jsonl");
        let txt = fs::read_to_string(&lp).unwrap();
        let mutated = txt.replacen(r#""used_axioms":8"#, &format!(r#""used_axioms":{}"#, 8 | bad_bit), 1);
        assert_ne!(txt, mutated);
        fs::write(&lp, mutated).unwrap();
        let out = Command::new(bin_path()).args(["replay", "--cas", cas_c.to_str().unwrap()]).output().unwrap();
        assert!(!out.status.success(), "injected axiom bit {bad_bit} MUST fail replay");
    }

    // Negative control (d): Forge relationship / module hash / extra hint field in ledger.jsonl -> replay exits nonzero
    // (d1) Forge max_fuel in ResourceBound relationship
    let cas_d1 = work.join("tamper_rel_fuel");
    copy_dir_recursive(&cas, &cas_d1);
    let lp = cas_d1.join("ledger.jsonl");
    let txt = fs::read_to_string(&lp).unwrap();
    let mutated = txt.replacen(r#""max_fuel":10000"#, r#""max_fuel":99999"#, 1);
    assert_ne!(txt, mutated);
    fs::write(&lp, mutated).unwrap();
    let out = Command::new(bin_path()).args(["replay", "--cas", cas_d1.to_str().unwrap()]).output().unwrap();
    assert!(!out.status.success(), "forged ResourceBound max_fuel MUST fail replay");

    // (d2) Forge module hash in ledger entry
    let cas_d2 = work.join("tamper_rel_mod");
    copy_dir_recursive(&cas, &cas_d2);
    let lp = cas_d2.join("ledger.jsonl");
    let fake_hex = to_hex(&sha256(b"fake_module"));
    let txt = fs::read_to_string(&lp).unwrap();
    let mutated = txt.replacen(&format!(r#""module_hash":"{wasm_hex}""#), &format!(r#""module_hash":"{fake_hex}""#), 1);
    assert_ne!(txt, mutated);
    fs::write(&lp, mutated).unwrap();
    let out = Command::new(bin_path()).args(["replay", "--cas", cas_d2.to_str().unwrap()]).output().unwrap();
    assert!(!out.status.success(), "forged module_hash MUST fail replay");

    // (d3) Inject extra hint metadata field in ledger.jsonl
    let cas_d3 = work.join("tamper_hint");
    copy_dir_recursive(&cas, &cas_d3);
    let lp = cas_d3.join("ledger.jsonl");
    let txt = fs::read_to_string(&lp).unwrap();
    let mutated = txt.replacen(r#""entry_id":0"#, r#""entry_id":0,"hint":"forged""#, 1);
    assert_ne!(txt, mutated);
    fs::write(&lp, mutated).unwrap();
    let out = Command::new(bin_path()).args(["replay", "--cas", cas_d3.to_str().unwrap()]).output().unwrap();
    assert!(!out.status.success(), "injected hint metadata field MUST fail replay");

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn perf_warm_admit_cold_cli_and_50_entry_replay() {
    let checker_wasm = checker_257b_wasm();
    assert_eq!(checker_wasm.len(), 257);
    let parsed_checker = parse_det_wasm(&checker_wasm).unwrap();

    let mut seed = Core::in_memory();
    let checker_hash = seed.put_wasm(&checker_wasm).unwrap();
    let prelude = admit_prelude(&mut seed);
    let spec_holb = build_spec_holb(prelude.imp_true);
    let spec = seed.admit(&spec_holb, Relationship::Theorem).unwrap();
    let fuel = 10_000u64;

    // Pre-build 500 distinct 10-op reflected .holb proofs (all real distinct inputs)
    const ROUNDS: usize = 7;
    const WARM_ITERS: usize = 500;
    let proofs: Vec<Vec<u8>> = (0..WARM_ITERS as u32)
        .map(|i| {
            let inp = (0x1234_5678u32.wrapping_add(i)).to_le_bytes();
            let outcome = eval_module_bytes(&parsed_checker, &inp, fuel).outcome;
            build_reflected_10op_holb(spec.thm_hash, checker_hash, &inp, fuel, outcome)
        })
        .collect();
    let rel = Relationship::SoundChecker { checker_hash, spec_hash: spec.thm_hash };

    // Warmup
    let seed_standalone_kernel = || {
        let mut k = Kernel::new();
        k.register_wasm_module(checker_wasm.clone());
        let (true_def, _) = k.verify_holb(&build_true_def_holb()).unwrap();
        let (truth, _) = k.verify_holb(&build_truth_holb(true_def)).unwrap();
        let (and_def, _) = k.verify_holb(&build_and_def_holb()).unwrap();
        let (imp_def, _) = k.verify_holb(&build_imp_def_holb()).unwrap();
        let (imp_true, _) = k.verify_holb(&build_imp_true_holb(truth, and_def, imp_def)).unwrap();
        let _ = k.verify_holb(&build_spec_holb(imp_true)).unwrap();
        k
    };
    let mut warm_core = Core::in_memory();
    warm_core.put_wasm(&checker_wasm).unwrap();
    admit_prelude(&mut warm_core);
    warm_core.admit(&spec_holb, Relationship::Theorem).unwrap();
    let expected_entry = warm_core.admit(&proofs[0], rel.clone()).unwrap();
    let mut warm_kernel = seed_standalone_kernel();
    let _ = warm_kernel.verify_holb(&proofs[0]).unwrap();
    for _ in 0..200 {
        let e = warm_core.admit(black_box(&proofs[0]), rel.clone()).unwrap();
        assert_eq!(e.thm_hash, expected_entry.thm_hash);
    }

    // 1a. Warm in-process Core::admit (7 rounds x 500 checks of the 10-op reflected .holb + SoundChecker)
    // Runs full check_rel_targets + verify_holb + check_axioms + check_rel_binding + sha256 + index lookup.
    let mut warm_ns = [0u64; ROUNDS];
    let mut warm_verify_ns = [0u64; ROUNDS];
    let mut warm_hash_ns = [0u64; ROUNDS];
    for r in 0..ROUNDS {
        let t0 = Instant::now();
        let mut checksum = 0u64;
        for _ in 0..WARM_ITERS {
            let e = warm_core.admit(black_box(&proofs[0]), rel.clone()).unwrap();
            checksum = checksum.wrapping_add(u64::from(e.thm_hash[0]));
        }
        warm_ns[r] = t0.elapsed().as_nanos() as u64 / WARM_ITERS as u64;
        assert_eq!(checksum, u64::from(expected_entry.thm_hash[0]) * WARM_ITERS as u64);

        let tv0 = Instant::now();
        for _ in 0..WARM_ITERS {
            let (h, _) = warm_kernel.verify_holb(black_box(&proofs[0])).unwrap();
            black_box(h);
        }
        warm_verify_ns[r] = tv0.elapsed().as_nanos() as u64 / WARM_ITERS as u64;

        let th0 = Instant::now();
        for _ in 0..WARM_ITERS {
            black_box(sha256(black_box(&proofs[0])));
        }
        warm_hash_ns[r] = th0.elapsed().as_nanos() as u64 / WARM_ITERS as u64;
    }

    // 1b. Fresh-entry in-process Core::admit (7 rounds x 500 distinct new proofs inserted into CAS + all 4 indices)
    // Also measures cold-arena verify_holb on an identical fresh Kernel for an apples-to-apples breakdown.
    let mut fresh_ns = [0u64; ROUNDS];
    let mut cold_verify_ns = [0u64; ROUNDS];
    for r in 0..ROUNDS {
        let mut core = Core::in_memory();
        core.put_wasm(&checker_wasm).unwrap();
        admit_prelude(&mut core);
        core.admit(&spec_holb, Relationship::Theorem).unwrap();

        let t0 = Instant::now();
        let mut id_sum = 0u64;
        for p in &proofs {
            let e = core.admit(black_box(p), rel.clone()).unwrap();
            id_sum = id_sum.wrapping_add(e.entry_id);
        }
        fresh_ns[r] = t0.elapsed().as_nanos() as u64 / WARM_ITERS as u64;
        assert_eq!(core.entries().len(), 6 + WARM_ITERS);
        assert_eq!(id_sum, ((6 + (6 + WARM_ITERS - 1)) * WARM_ITERS / 2) as u64);

        let mut cold_kernel = seed_standalone_kernel();
        let tv0 = Instant::now();
        for p in &proofs {
            let (h, _) = cold_kernel.verify_holb(black_box(p)).unwrap();
            black_box(h);
        }
        cold_verify_ns[r] = tv0.elapsed().as_nanos() as u64 / WARM_ITERS as u64;
    }
    warm_ns.sort_unstable();
    warm_verify_ns.sort_unstable();
    warm_hash_ns.sort_unstable();
    fresh_ns.sort_unstable();
    cold_verify_ns.sort_unstable();
    let warm_med = warm_ns[ROUNDS / 2];
    let ver_med = warm_verify_ns[ROUNDS / 2];
    let hash_med = warm_hash_ns[ROUNDS / 2];
    let bind_lookup_ns = warm_med.saturating_sub(ver_med + hash_med);
    let fresh_med = fresh_ns[ROUNDS / 2];
    let cold_ver_med = cold_verify_ns[ROUNDS / 2];
    let fresh_cas_idx_ns = fresh_med.saturating_sub(cold_ver_med + hash_med);
    eprintln!(
        "warm_admit: rounds={}x{} median={}ns ({:.3}us) range={}..{}ns | breakdown: verify_holb={}ns proof_sha256={}ns bind_lookup={}ns",
        ROUNDS, WARM_ITERS, warm_med, warm_med as f64 / 1000.0, warm_ns[0], warm_ns[ROUNDS - 1],
        ver_med, hash_med, bind_lookup_ns,
    );
    eprintln!(
        "fresh_500_admit: rounds={}x{} median={}ns ({:.3}us) range={}..{}ns | breakdown: cold_arena_verify_holb={}ns proof_sha256={}ns bind_cas_index={}ns",
        ROUNDS, WARM_ITERS, fresh_med, fresh_med as f64 / 1000.0, fresh_ns[0], fresh_ns[ROUNDS - 1],
        cold_ver_med, hash_med, fresh_cas_idx_ns,
    );

    // 2. Cold CLI holw-core admit (7 runs)
    let work = temp_dir("perf_cli");
    let base_cas = work.join("base_cas");
    {
        let mut c = Core::open(&base_cas).unwrap();
        c.put_wasm(&checker_wasm).unwrap();
        admit_prelude(&mut c);
        c.admit(&spec_holb, Relationship::Theorem).unwrap();
    }
    let proof_file = work.join("one.holb");
    fs::write(&proof_file, &proofs[0]).unwrap();
    let rel_cli = rel.format_cli();

    // Warmup binary page cache once
    {
        let run_cas = work.join("cold_warm");
        copy_dir_recursive(&base_cas, &run_cas);
        let out = Command::new(bin_path())
            .args(["admit", "--cas", run_cas.to_str().unwrap(), "--proof", proof_file.to_str().unwrap(), "--rel", &rel_cli])
            .output()
            .unwrap();
        assert!(out.status.success());
    }

    let mut cold_ns = [0u64; ROUNDS];
    for (r, slot) in cold_ns.iter_mut().enumerate() {
        let run_cas = work.join(format!("cold_{r}"));
        copy_dir_recursive(&base_cas, &run_cas);
        let t0 = Instant::now();
        let out = Command::new(bin_path())
            .args(["admit", "--cas", run_cas.to_str().unwrap(), "--proof", proof_file.to_str().unwrap(), "--rel", &rel_cli])
            .output()
            .unwrap();
        *slot = t0.elapsed().as_nanos() as u64;
        assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(fs::read_to_string(run_cas.join("ledger.jsonl")).unwrap().lines().count(), 7);
    }
    cold_ns.sort_unstable();
    let cold_med = cold_ns[ROUNDS / 2];
    eprintln!(
        "cold_cli_admit: rounds={} median={:.3}ms range={:.3}..{:.3}ms",
        ROUNDS, cold_med as f64 / 1e6, cold_ns[0] as f64 / 1e6, cold_ns[ROUNDS - 1] as f64 / 1e6,
    );

    // 3. Clean-slate Core::replay and CLI holw-core replay of 50 entries (5 prelude + 1 spec + 44 reflected)
    let cas50 = work.join("cas50");
    {
        let mut c = Core::open(&cas50).unwrap();
        c.put_wasm(&checker_wasm).unwrap();
        admit_prelude(&mut c);
        c.admit(&spec_holb, Relationship::Theorem).unwrap();
        for p in proofs.iter().take(44) {
            c.admit(p, rel.clone()).unwrap();
        }
        assert_eq!(c.entries().len(), 50);
    }

    let mut replay_lib_ns = [0u64; ROUNDS];
    let mut replay_cli_ns = [0u64; ROUNDS];
    for r in 0..ROUNDS {
        let t0 = Instant::now();
        let replayed = Core::replay(&cas50).unwrap();
        replay_lib_ns[r] = t0.elapsed().as_nanos() as u64;
        assert_eq!(replayed.entries().len(), 50);

        let tc0 = Instant::now();
        let out = Command::new(bin_path())
            .args(["replay", "--cas", cas50.to_str().unwrap()])
            .output()
            .unwrap();
        replay_cli_ns[r] = tc0.elapsed().as_nanos() as u64;
        assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8(out.stdout).unwrap().contains("OK: replayed 50 entries (1 wasm modules)"));
    }
    replay_lib_ns.sort_unstable();
    replay_cli_ns.sort_unstable();
    eprintln!(
        "replay_50_in_process: rounds={} median={:.3}ms ({}us) range={:.3}..{:.3}ms",
        ROUNDS,
        replay_lib_ns[ROUNDS / 2] as f64 / 1e6,
        replay_lib_ns[ROUNDS / 2] / 1000,
        replay_lib_ns[0] as f64 / 1e6,
        replay_lib_ns[ROUNDS - 1] as f64 / 1e6,
    );
    eprintln!(
        "replay_50_cli: rounds={} median={:.3}ms range={:.3}..{:.3}ms",
        ROUNDS,
        replay_cli_ns[ROUNDS / 2] as f64 / 1e6,
        replay_cli_ns[0] as f64 / 1e6,
        replay_cli_ns[ROUNDS - 1] as f64 / 1e6,
    );

    let _ = fs::remove_dir_all(&work);

    #[cfg(not(debug_assertions))]
    {
        assert!(
            warm_med < 10_000,
            "expected median warm Core::admit < 10000ns, got {}ns",
            warm_med
        );
        assert!(
            cold_med < 15_000_000,
            "expected median cold CLI admit < 15ms, got {}ns",
            cold_med
        );
    }
}
