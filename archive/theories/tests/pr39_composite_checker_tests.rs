#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

// Real pinned definitions are built in the archive. Cargo must not make
// the core depend on those builders, even as dev-dependencies.
use archive_theories::prov_holw::{admit_checker_eval_rollout_switch_dominance, admit_prov_holw, C_PROV_HOLW, HOLW_REFL_WITNESS_BYTES};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, ProofOp, TermId, TermKind, TypeId, CONST_CHOICE,
    CONST_EVAL_WASM, CONST_WASM_STEP,
};
use holw_core::holb::{encode_holb, encode_wchk, hash_thm_concl};
use holw_core::relation::{AdmitEntry, Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{to_hex, Hash};
use holw_sdk::detwasm::{Trap, Val, VmOutcome};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("holw_pr39_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

// ============================================================================
// Minimal DetWasm Test Checkers (Zero External Deps)
// ============================================================================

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

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_mem_checker_wasm(extra_i32_locals: u32, body: &[u8]) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    push_section(&mut out, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_section(&mut out, 3, &[1, 0]);
    push_section(&mut out, 5, &[1, 0x01, 1, 1]);
    push_section(
        &mut out,
        7,
        &[
            2, 6, b'm', b'e', b'm', b'o', b'r', b'y', 2, 0, 5, b'c', b'h', b'e', b'c', b'k', 0, 0,
        ],
    );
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

/// Tag-dispatched test checker inspecting the first byte of `cert_bytes`:
/// `0x01` -> Accept (`1`), `0x02` -> Fallback (`2`), `0x07` -> invalid (`7`), else Reject (`0`).
fn wasm_tag_dispatch_checker(salt: u8) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(&[0x20, 0x00, 0x41, 41, 0x49, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b]);
    b.extend_from_slice(&[0x41, 32, 0x28, 0x02, 0x00, 0x21, 0x01]);
    b.extend_from_slice(&[0x41, 36, 0x28, 0x02, 0x00, 0x21, 0x02]);
    b.extend_from_slice(&[0x20, 0x02, 0x45, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b]);
    b.extend_from_slice(&[
        0x41, 40, 0x20, 0x01, 0x6a, 0x2d, 0x00, 0x00, 0x41, salt & 0x3f, 0x73, 0x41, salt & 0x3f,
        0x73, 0x21, 0x03,
    ]);
    b.extend_from_slice(&[0x20, 0x03, 0x41, 0x01, 0x46, 0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b]);
    b.extend_from_slice(&[0x20, 0x03, 0x41, 0x02, 0x46, 0x04, 0x40, 0x41, 0x02, 0x0f, 0x0b]);
    b.extend_from_slice(&[0x20, 0x03, 0x41, 0x07, 0x46, 0x04, 0x40, 0x41, 0x07, 0x0f, 0x0b]);
    b.extend_from_slice(&[0x41, 0x00]);
    build_mem_checker_wasm(3, &b)
}

/// Hostile-cost checker that rejects cert tag `0`, and on nonzero tags loops ~7,000 instructions
/// before returning `1`, trapping `OutOfFuel` at `fuel = 5_000` while accepting at `fuel = 50_000`.
fn wasm_fuel_burning_checker() -> Vec<u8> {
    let mut b = Vec::new();
    // If cert byte at offset 40 is 0, return 0 (Reject) immediately.
    b.extend_from_slice(&[
        0x20, 0x00, 0x41, 41, 0x49, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, // len < 41 => 0
        0x41, 40, 0x2d, 0x00, 0x00, 0x45, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, // mem[40] == 0 => 0
    ]);
    b.push(0x41);
    push_u32_leb(&mut b, 1_500);
    b.extend_from_slice(&[
        0x21, 0x01, // counter = 1500
        0x03, 0x40, // loop
        0x20, 0x01, 0x41, 0x01, 0x6b, 0x22, 0x01, // counter -= 1
        0x0d, 0x00, // br_if 0
        0x0b, // end loop
        0x41, 0x01, // return 1
    ]);
    build_mem_checker_wasm(1, &b)
}

/// Adversarial `K_evil.wasm` that returns `1` (`Accept`) on EVERY input whenever `fuel > 0`
/// (and traps `OutOfFuel` on `fuel == 0`). Must NEVER be allowed to register as a checker!
fn wasm_k_evil_always_accept() -> Vec<u8> {
    build_mem_checker_wasm(0, &[0x41, 0x01])
}

fn valid_tag_vm_input(tag: u8) -> Vec<u8> {
    let mut out = vec![0u8; 41];
    out[36] = 1;
    out[40] = tag;
    out
}

// ============================================================================
// Minimal Self-Contained HOL-W Proof Builder (Zero External Dependencies)
// ============================================================================

const C_TRUE: u32 = 0x9000_0001;
const C_AND: u32 = 0x9000_0002;
const C_IMP: u32 = 0x9000_0003;
const C_FORALL: u32 = 0x9000_0004;
const C_EXISTS: u32 = 0x9000_0005;
const C_PACK: u32 = 0x9000_0006;
const C_DETVM_ACCEPTS: u32 = 0x9000_0007;
const C_PROV_CLOSED: u32 = 0x9000_0008;

const C_CHECKER_SOUND: u32 = 0x9000_000A;
const C_CHECKER_SIMULATES: u32 = 0x9000_000B;
const C_BYTE_REFINES: u32 = 0x9000_000C;
const C_SIM_REFINES: u32 = 0x9000_000D;
const C_SPEC_TRUE: u32 = 0x9000_000E;
const C_ZERO: u32 = 0x9000_0010;
const C_ADD: u32 = 0x9000_0011;
const C_SUC: u32 = 0x9000_0012;
const C_LE: u32 = 0x9000_0013;
const C_LT: u32 = 0x9000_0014;
const C_SWITCH_GATE: u32 = 0x9000_0015;
const C_RULE_BASE: u32 = 0x9000_0100;

#[derive(Clone, Copy)]
struct Step {
    idx: u32,
    concl: TermId,
}

fn mk_lam(a: &mut HolArena, fv: u32, ty: TypeId, body: TermId) -> TermId {
    let abs_body = a.abstract_fvar(body, fv, ty, 0);
    a.mk_abs(ty, abs_body)
}

fn inst_bvar(a: &mut HolArena, t: TermId, target: u32, arg: TermId) -> TermId {
    match a.terms.get(t).expect("term").clone() {
        TermKind::BVar(i, ty) => {
            if i == target {
                arg
            } else if i > target {
                a.mk_bvar(i - 1, ty)
            } else {
                t
            }
        }
        TermKind::App(f, x) => {
            let nf = inst_bvar(a, f, target, arg);
            let nx = inst_bvar(a, x, target, arg);
            a.mk_app(nf, nx)
        }
        TermKind::Abs(ty, b) => {
            let nb = inst_bvar(a, b, target + 1, arg);
            a.mk_abs(ty, nb)
        }
        _ => t,
    }
}

fn subst_ty_in_term(a: &mut HolArena, t: TermId, subst: &[(u16, TypeId)]) -> TermId {
    match a.terms.get(t).expect("term").clone() {
        TermKind::BVar(i, ty) => {
            let nt = a.subst_type_map(ty, subst).expect("subst ty");
            a.mk_bvar(i, nt)
        }
        TermKind::FVar(id, ty) => {
            let nt = a.subst_type_map(ty, subst).expect("subst ty");
            a.mk_fvar(id, nt)
        }
        TermKind::Const(id, args) => {
            let nargs = args
                .into_iter()
                .map(|ty| a.subst_type_map(ty, subst).expect("subst ty"))
                .collect();
            a.mk_const(id, nargs)
        }
        TermKind::App(f, x) => {
            let nf = subst_ty_in_term(a, f, subst);
            let nx = subst_ty_in_term(a, x, subst);
            a.mk_app(nf, nx)
        }
        TermKind::Abs(ty, b) => {
            let nt = a.subst_type_map(ty, subst).expect("subst ty");
            let nb = subst_ty_in_term(a, b, subst);
            a.mk_abs(nt, nb)
        }
        _ => t,
    }
}

fn mk_and(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_AND);
    let t1 = a.mk_app(c, p);
    a.mk_app(t1, q)
}

fn mk_imp(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_IMP);
    let t1 = a.mk_app(c, p);
    a.mk_app(t1, q)
}

fn mk_forall(a: &mut HolArena, fv: u32, ty: TypeId, body: TermId) -> TermId {
    let c = a.mk_const(C_FORALL, vec![ty]);
    let lam = mk_lam(a, fv, ty, body);
    a.mk_app(c, lam)
}

fn mk_exists(a: &mut HolArena, fv: u32, ty: TypeId, body: TermId) -> TermId {
    let c = a.mk_const(C_EXISTS, vec![ty]);
    let lam = mk_lam(a, fv, ty, body);
    a.mk_app(c, lam)
}

fn mk_detvm_accepts(a: &mut HolArena, k: TermId, pi: TermId, phi: TermId, f: TermId) -> TermId {
    let c = a.mk_const0(C_DETVM_ACCEPTS);
    let t1 = a.mk_app(c, k);
    let t2 = a.mk_app(t1, pi);
    let t3 = a.mk_app(t2, phi);
    a.mk_app(t3, f)
}

fn mk_peano(a: &mut HolArena, n: u32) -> TermId {
    let mut cur = a.mk_const0(C_ZERO);
    let suc = a.mk_const0(C_SUC);
    for _ in 0..n {
        cur = a.mk_app(suc, cur);
    }
    cur
}

fn decl(a: &mut HolArena, id: u32, ty_arity: u16, ty: TypeId) {
    a.declare_scratch_const(id, ConstSig { ty_arity, ty })
        .expect("declare_scratch_const");
}

fn register_sigs(a: &mut HolArena) {
    let (b, tb, th, tu32, tu64) = (
        a.ty_bool(),
        a.ty_bytes(),
        a.ty_hash(),
        a.ty_u32(),
        a.ty_u64(),
    );
    let tv0 = a.ty_var(0);
    let pred_a = a.ty_fun(tv0, b);
    let bb = a.ty_fun(b, b);
    let bbb = a.ty_fun(b, bb);
    let tb_b = a.ty_fun(tb, b);
    let tb_tb_b = a.ty_fun(tb, tb_b);

    decl(a, C_TRUE, 0, b);
    decl(a, C_AND, 0, bbb);
    decl(a, C_IMP, 0, bbb);
    let fa_ty = a.ty_fun(pred_a, b);
    decl(a, C_FORALL, 1, fa_ty);
    decl(a, C_EXISTS, 1, fa_ty);
    let tb_tb = a.ty_fun(tb, tb);
    let pack_ty = a.ty_fun(tb, tb_tb);
    decl(a, C_PACK, 0, pack_ty);
    let acc_ty = {
        let t1 = a.ty_fun(tu64, b);
        let t2 = a.ty_fun(tb, t1);
        let t3 = a.ty_fun(tb, t2);
        a.ty_fun(th, t3)
    };
    decl(a, C_DETVM_ACCEPTS, 0, acc_ty);
    for i in 0..10u32 {
        decl(a, C_RULE_BASE + i, 0, tb_b);
    }
    let pc_ty = a.ty_fun(tb_b, b);
    decl(a, C_PROV_CLOSED, 0, pc_ty);
    decl(a, C_PROV_HOLW, 0, tb_b);
    let cs_ty = a.ty_fun(th, b);
    decl(a, C_CHECKER_SOUND, 0, cs_ty);
    let csim_ty = a.ty_fun(th, cs_ty);
    decl(a, C_CHECKER_SIMULATES, 0, csim_ty);
    let br_inner = a.ty_fun(tb_tb_b, b);
    let br_ty = a.ty_fun(th, br_inner);
    decl(a, C_BYTE_REFINES, 0, br_ty);
    let sr_ty = a.ty_fun(th, br_ty);
    decl(a, C_SIM_REFINES, 0, sr_ty);
    decl(a, C_SPEC_TRUE, 0, tb_tb_b);

    let u32_u32 = a.ty_fun(tu32, tu32);
    let u32_u32_u32 = a.ty_fun(tu32, u32_u32);
    let u32_b = a.ty_fun(tu32, b);
    let u32_u32_b = a.ty_fun(tu32, u32_b);
    decl(a, C_ZERO, 0, tu32);
    decl(a, C_ADD, 0, u32_u32_u32);
    decl(a, C_SUC, 0, u32_u32);
    decl(a, C_LE, 0, u32_u32_b);
    decl(a, C_LT, 0, u32_u32_b);

    let mut sw_ty = b;
    for _ in 0..2 {
        sw_ty = a.ty_fun(b, sw_ty);
    }
    for _ in 0..9 {
        sw_ty = a.ty_fun(tu32, sw_ty);
    }
    for _ in 0..6 {
        sw_ty = a.ty_fun(th, sw_ty);
    }
    decl(a, C_SWITCH_GATE, 0, sw_ty);
}

struct MiniProof {
    a: HolArena,
    ops: Vec<ProofOp>,
}

impl MiniProof {
    fn new() -> Self {
        let mut a = HolArena::new();
        register_sigs(&mut a);
        Self { a, ops: Vec::new() }
    }

    fn push(&mut self, op: ProofOp, concl: TermId) -> Step {
        let idx = self.ops.len() as u32;
        self.ops.push(op);
        Step { idx, concl }
    }

    fn refl(&mut self, t: TermId) -> Step {
        let ty = self.a.type_of(t).expect("type_of");
        let eq = self.a.mk_eq_typed(ty, t, t);
        self.push(ProofOp::Refl(t), eq)
    }

    fn trans(&mut self, s1: Step, s2: Step) -> Step {
        let (ty, l, _) = self.a.dest_eq(s1.concl).expect("eq1");
        let (_, _, r) = self.a.dest_eq(s2.concl).expect("eq2");
        let eq = self.a.mk_eq_typed(ty, l, r);
        self.push(ProofOp::Trans(s1.idx, s2.idx), eq)
    }

    fn mk_comb(&mut self, sf: Step, sx: Step) -> Step {
        let (fty, f1, f2) = self.a.dest_eq(sf.concl).expect("eq f");
        let (_, x1, x2) = self.a.dest_eq(sx.concl).expect("eq x");
        let (_, res_ty) = self.a.dest_fun(fty).expect("not fun");
        let l = self.a.mk_app(f1, x1);
        let r = self.a.mk_app(f2, x2);
        let eq = self.a.mk_eq_typed(res_ty, l, r);
        self.push(ProofOp::MkComb(sf.idx, sx.idx), eq)
    }

    fn abs(&mut self, fv: u32, ty: TypeId, s: Step) -> Step {
        let (ety, l, r) = self.a.dest_eq(s.concl).expect("eq abs");
        let fl = mk_lam(&mut self.a, fv, ty, l);
        let fr = mk_lam(&mut self.a, fv, ty, r);
        let fty = self.a.ty_fun(ty, ety);
        let eq = self.a.mk_eq_typed(fty, fl, fr);
        self.push(ProofOp::Abs { fvar_id: fv, ty, thm: s.idx }, eq)
    }

    fn beta(&mut self, lam: TermId, arg: TermId) -> Step {
        let body = match *self.a.terms.get(lam).expect("lam") {
            TermKind::Abs(_, b) => b,
            _ => panic!("not abs"),
        };
        let lhs = self.a.mk_app(lam, arg);
        let rhs = inst_bvar(&mut self.a, body, 0, arg);
        let body_ty = self.a.type_of(rhs).expect("bty");
        let eq = self.a.mk_eq_typed(body_ty, lhs, rhs);
        self.push(ProofOp::Beta { abs: lam, arg }, eq)
    }

    fn assume(&mut self, p: TermId) -> Step {
        self.push(ProofOp::Assume(p), p)
    }

    fn eq_mp(&mut self, eq: Step, p: Step) -> Step {
        let (_, _, r) = self.a.dest_eq(eq.concl).expect("eq_mp");
        self.push(ProofOp::EqMp { eq_thm: eq.idx, p_thm: p.idx }, r)
    }

    fn sym(&mut self, eq: Step) -> Step {
        let (ty, l, _) = self.a.dest_eq(eq.concl).expect("sym");
        let eq_c = self.a.mk_const(0, vec![ty]);
        let r_eq = self.refl(eq_c);
        let r_l = self.refl(l);
        let m1 = self.mk_comb(r_eq, eq);
        let m2 = self.mk_comb(m1, r_l);
        self.eq_mp(m2, r_l)
    }

    fn eq_mp_rev(&mut self, eq: Step, q: Step) -> Step {
        let s = self.sym(eq);
        self.eq_mp(s, q)
    }

    fn deduct_antisym(&mut self, s1: Step, s2: Step) -> Step {
        let b = self.a.ty_bool();
        let eq = self.a.mk_eq_typed(b, s1.concl, s2.concl);
        self.push(ProofOp::DeductAntisym(s1.idx, s2.idx), eq)
    }

    fn inst_type(&mut self, s: Step, subst: Vec<(u16, TypeId)>) -> Step {
        let nc = subst_ty_in_term(&mut self.a, s.concl, &subst);
        self.push(ProofOp::InstType { subst, thm: s.idx }, nc)
    }

    fn ref_thm(&mut self, h: Hash, concl: TermId) -> Step {
        self.push(ProofOp::RefThm(h), concl)
    }

    fn truth(&mut self) -> Step {
        let b = self.a.ty_bool();
        let bv0 = self.a.mk_bvar(0, b);
        let id = self.a.mk_abs(b, bv0);
        self.refl(id)
    }

    fn eq_true_intro(&mut self, s: Step) -> Step {
        let tr = self.truth();
        self.deduct_antisym(s, tr)
    }

    fn eq_true_elim(&mut self, s_eq_tr: Step) -> Step {
        let tr = self.truth();
        self.eq_mp_rev(s_eq_tr, tr)
    }

    fn unfold_n(&mut self, def_h: Hash, def_concl: TermId, args: &[TermId]) -> Step {
        let mut cur = self.ref_thm(def_h, def_concl);
        for &arg in args {
            let r_arg = self.refl(arg);
            let mc = self.mk_comb(cur, r_arg);
            let (_, _, rhs) = self.a.dest_eq(mc.concl).expect("unfold rhs");
            let lam = match *self.a.terms.get(rhs).expect("rhs app") {
                TermKind::App(f, _) => f,
                _ => panic!("expected app"),
            };
            let b = self.beta(lam, arg);
            cur = self.trans(mc, b);
        }
        cur
    }

    fn conj(&mut self, th: &TestTheory, sp: Step, sq: Step) -> Step {
        let b = self.a.ty_bool();
        let bb = self.a.ty_fun(b, b);
        let bbb = self.a.ty_fun(b, bb);
        let vf = self.a.mk_fvar(90, bbb);
        let ep = self.eq_true_intro(sp);
        let eq = self.eq_true_intro(sq);
        let rf = self.refl(vf);
        let m1 = self.mk_comb(rf, ep);
        let m2 = self.mk_comb(m1, eq);
        let abs = self.abs(90, bbb, m2);
        let def_c = th.and_def_concl(&mut self.a);
        let unf = self.unfold_n(th.and_def, def_c, &[sp.concl, sq.concl]);
        self.eq_mp_rev(unf, abs)
    }

    fn conj_proj(&mut self, th: &TestTheory, spq: Step, left: bool) -> Step {
        let b = self.a.ty_bool();
        let (p, q) = match *self.a.terms.get(spq.concl).expect("and") {
            TermKind::App(t1, q) => match *self.a.terms.get(t1).expect("and1") {
                TermKind::App(_, p) => (p, q),
                _ => panic!("not and"),
            },
            _ => panic!("not and"),
        };
        let def_c = th.and_def_concl(&mut self.a);
        let unf = self.unfold_n(th.and_def, def_c, &[p, q]);
        let eq_lam = self.eq_mp(unf, spq);
        let vx = self.a.mk_fvar(91, b);
        let vy = self.a.mk_fvar(92, b);
        let inner = mk_lam(&mut self.a, 92, b, if left { vx } else { vy });
        let proj = mk_lam(&mut self.a, 91, b, inner);
        let rproj = self.refl(proj);
        let app = self.mk_comb(eq_lam, rproj);
        let (_, lhs, rhs) = self.a.dest_eq(app.concl).expect("app");
        let (ll, rl) = match (self.a.terms.get(lhs).unwrap(), self.a.terms.get(rhs).unwrap()) {
            (&TermKind::App(lf, _), &TermKind::App(rf, _)) => (lf, rf),
            _ => panic!("expected app"),
        };
        let bl = self.beta(ll, proj);
        let br = self.beta(rl, proj);

        let b_p1 = self.beta(proj, p);
        let rq = self.refl(q);
        let b_p1q = self.mk_comb(b_p1, rq);
        let (_, _, mid_l) = self.a.dest_eq(b_p1q.concl).unwrap();
        let mid_lf = match *self.a.terms.get(mid_l).unwrap() {
            TermKind::App(f, _) => f,
            _ => panic!(),
        };
        let b_p2 = self.beta(mid_lf, q);
        let step_l = self.trans(b_p1q, b_p2);
        let lhs_red = self.trans(bl, step_l);

        let tr = self.a.mk_true();
        let b_t1 = self.beta(proj, tr);
        let rt = self.refl(tr);
        let b_t1t = self.mk_comb(b_t1, rt);
        let (_, _, mid_r) = self.a.dest_eq(b_t1t.concl).unwrap();
        let mid_rf = match *self.a.terms.get(mid_r).unwrap() {
            TermKind::App(f, _) => f,
            _ => panic!(),
        };
        let b_t2 = self.beta(mid_rf, tr);
        let step_r = self.trans(b_t1t, b_t2);
        let rhs_red = self.trans(br, step_r);

        let sym_l = self.sym(lhs_red);
        let step1 = self.trans(sym_l, app);
        let eq_tr = self.trans(step1, rhs_red);
        self.eq_true_elim(eq_tr)
    }

    fn imp_intro(&mut self, th: &TestTheory, p: TermId, q_under_p: Step) -> Step {
        let p_ass = self.assume(p);
        let pq_step = self.conj(th, p_ass, q_under_p);
        let pq = pq_step.concl;
        let ass_pq = self.assume(pq);
        let p_from_pq = self.conj_proj(th, ass_pq, true);
        let eq = self.deduct_antisym(pq_step, p_from_pq);
        let def_c = th.imp_def_concl(&mut self.a);
        let unf = self.unfold_n(th.imp_def, def_c, &[p, q_under_p.concl]);
        self.eq_mp_rev(unf, eq)
    }

    fn mp(&mut self, th: &TestTheory, imp_s: Step, p_s: Step) -> Step {
        let (p, q) = match *self.a.terms.get(imp_s.concl).expect("imp") {
            TermKind::App(t1, q) => match *self.a.terms.get(t1).expect("imp1") {
                TermKind::App(_, p) => (p, q),
                _ => panic!("not imp"),
            },
            _ => panic!("not imp"),
        };
        let def_c = th.imp_def_concl(&mut self.a);
        let unf = self.unfold_n(th.imp_def, def_c, &[p, q]);
        let eq = self.eq_mp(unf, imp_s);
        let pq = self.eq_mp_rev(eq, p_s);
        self.conj_proj(th, pq, false)
    }

    fn forall_intro(&mut self, th: &TestTheory, fv: u32, ty: TypeId, body_s: Step) -> Step {
        let eq_tr = self.eq_true_intro(body_s);
        let abs = self.abs(fv, ty, eq_tr);
        let (_, pred_lam, _) = self.a.dest_eq(abs.concl).unwrap();
        let def_c = th.forall_def_concl(&mut self.a);
        let r_def = self.ref_thm(th.forall_def, def_c);
        let inst = self.inst_type(r_def, vec![(0, ty)]);
        let r_pred = self.refl(pred_lam);
        let mc = self.mk_comb(inst, r_pred);
        let (_, _, rhs) = self.a.dest_eq(mc.concl).unwrap();
        let fl = match *self.a.terms.get(rhs).unwrap() {
            TermKind::App(f, _) => f,
            _ => panic!(),
        };
        let b = self.beta(fl, pred_lam);
        let unf = self.trans(mc, b);
        self.eq_mp_rev(unf, abs)
    }

    fn forall_elim(&mut self, th: &TestTheory, fa_s: Step, arg: TermId) -> Step {
        let pred_lam = match *self.a.terms.get(fa_s.concl).expect("fa") {
            TermKind::App(_, p) => p,
            _ => panic!("not forall"),
        };
        let ty = self.a.type_of(arg).expect("arg ty");
        let def_c = th.forall_def_concl(&mut self.a);
        let r_def = self.ref_thm(th.forall_def, def_c);
        let inst = self.inst_type(r_def, vec![(0, ty)]);
        let r_pred = self.refl(pred_lam);
        let mc = self.mk_comb(inst, r_pred);
        let (_, _, rhs) = self.a.dest_eq(mc.concl).unwrap();
        let fl = match *self.a.terms.get(rhs).unwrap() {
            TermKind::App(f, _) => f,
            _ => panic!(),
        };
        let b = self.beta(fl, pred_lam);
        let unf = self.trans(mc, b);
        let eq_lam = self.eq_mp(unf, fa_s);
        let r_arg = self.refl(arg);
        let app = self.mk_comb(eq_lam, r_arg);
        let (_, lhs, rhs) = self.a.dest_eq(app.concl).unwrap();
        let (ll, rl) = match (self.a.terms.get(lhs).unwrap(), self.a.terms.get(rhs).unwrap()) {
            (&TermKind::App(lf, _), &TermKind::App(rf, _)) => (lf, rf),
            _ => panic!(),
        };
        let bl = self.beta(ll, arg);
        let br = self.beta(rl, arg);
        let sl = self.sym(bl);
        let mid = self.trans(sl, app);
        let eq_tr = self.trans(mid, br);
        self.eq_true_elim(eq_tr)
    }

    fn exists_intro(
        &mut self,
        th: &TestTheory,
        fv: u32,
        ty: TypeId,
        witness: TermId,
        body_at_w: Step,
        body_var: TermId,
    ) -> Step {
        let b = self.a.ty_bool();
        let pred_lam = mk_lam(&mut self.a, fv, ty, body_var);
        let vq = self.a.mk_fvar(95, b);
        let vx = self.a.mk_fvar(96, ty);
        let p_vx = self.a.mk_app(pred_lam, vx);
        let imp_pvx_q = mk_imp(&mut self.a, p_vx, vq);
        let prem = mk_forall(&mut self.a, 96, ty, imp_pvx_q);
        let ass_prem = self.assume(prem);
        let inst_w = self.forall_elim(th, ass_prem, witness);
        let beta_w = self.beta(pred_lam, witness);
        let p_w = self.eq_mp_rev(beta_w, body_at_w);
        let q_step = self.mp(th, inst_w, p_w);
        let imp_step = self.imp_intro(th, prem, q_step);
        let fa_q = self.forall_intro(th, 95, b, imp_step);

        let def_c = th.exists_def_concl(&mut self.a);
        let r_def = self.ref_thm(th.exists_def, def_c);
        let inst = self.inst_type(r_def, vec![(0, ty)]);
        let r_pred = self.refl(pred_lam);
        let mc = self.mk_comb(inst, r_pred);
        let (_, _, rhs) = self.a.dest_eq(mc.concl).unwrap();
        let el = match *self.a.terms.get(rhs).unwrap() {
            TermKind::App(f, _) => f,
            _ => panic!(),
        };
        let b_step = self.beta(el, pred_lam);
        let unf = self.trans(mc, b_step);
        self.eq_mp_rev(unf, fa_q)
    }

    fn alu_add(&mut self, x: u32, y: u32) -> Step {
        let tu32 = self.a.ty_u32();
        let sc = self.a.mk_const0(CONST_WASM_STEP);
        let op = self
            .a
            .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Add.opcode_byte())));
        let lx = self.a.intern_term(TermKind::U32Lit(x));
        let ly = self.a.intern_term(TermKind::U32Lit(y));
        let lo = self.a.intern_term(TermKind::U32Lit(x.wrapping_add(y)));
        let t1 = self.a.mk_app(sc, op);
        let t2 = self.a.mk_app(t1, lx);
        let lhs = self.a.mk_app(t2, ly);
        let concl = self.a.mk_eq_typed(tu32, lhs, lo);
        self.push(
            ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval {
                op: SymbolicAluOp::I32Add,
                a: x,
                b: y,
            })),
            concl,
        )
    }

    fn peano_to_u32_lit(&mut self, th: &TestTheory, n: u32) -> Step {
        let zc = th.zero_def_concl(&mut self.a);
        let mut cur = self.ref_thm(th.zero_def, zc);
        for k in 0..n {
            let suc_c = self.a.mk_const0(C_SUC);
            let rs = self.refl(suc_c);
            let s1 = self.mk_comb(rs, cur);
            let lk = self.a.intern_term(TermKind::U32Lit(k));
            let l1 = self.a.intern_term(TermKind::U32Lit(1));
            let sc = th.suc_def_concl(&mut self.a);
            let s_unf = self.unfold_n(th.suc_def, sc, &[lk]);
            let ac = th.add_def_concl(&mut self.a);
            let a_unf = self.unfold_n(th.add_def, ac, &[lk, l1]);
            let ax = self.alu_add(k, 1);
            let t2 = self.trans(a_unf, ax);
            let t1 = self.trans(s_unf, t2);
            cur = self.trans(s1, t1);
        }
        cur
    }

    fn prove_le_peano(&mut self, th: &TestTheory, a_val: u32, b_val: u32) -> Step {
        assert!(a_val <= b_val);
        let d_val = b_val - a_val;
        let tu32 = self.a.ty_u32();
        let pa = mk_peano(&mut self.a, a_val);
        let pb = mk_peano(&mut self.a, b_val);
        let ea = self.peano_to_u32_lit(th, a_val);
        let eb = self.peano_to_u32_lit(th, b_val);
        let la = self.a.intern_term(TermKind::U32Lit(a_val));
        let ld = self.a.intern_term(TermKind::U32Lit(d_val));

        let add_c = self.a.mk_const0(C_ADD);
        let r_add = self.refl(add_c);
        let r_ld = self.refl(ld);
        let m1 = self.mk_comb(r_add, ea);
        let m2 = self.mk_comb(m1, r_ld);
        let ac = th.add_def_concl(&mut self.a);
        let a_unf = self.unfold_n(th.add_def, ac, &[la, ld]);
        let ax = self.alu_add(a_val, d_val);
        let mid = self.trans(a_unf, ax);
        let sum_eq_lb = self.trans(m2, mid);
        let lb_eq_pb = self.sym(eb);
        let sum_eq_pb = self.trans(sum_eq_lb, lb_eq_pb);

        let vd = self.a.mk_fvar(70, tu32);
        let body_var = {
            let t1 = self.a.mk_app(add_c, pa);
            let s = self.a.mk_app(t1, vd);
            self.a.mk_eq_typed(tu32, s, pb)
        };
        let ex = self.exists_intro(th, 70, tu32, ld, sum_eq_pb, body_var);
        let lc = th.le_def_concl(&mut self.a);
        let le_unf = self.unfold_n(th.le_def, lc, &[pa, pb]);
        self.eq_mp_rev(le_unf, ex)
    }

    fn prove_lt_peano(&mut self, th: &TestTheory, a_val: u32, b_val: u32) -> Step {
        assert!(a_val < b_val);
        let pa = mk_peano(&mut self.a, a_val);
        let pb = mk_peano(&mut self.a, b_val);
        let le_s = self.prove_le_peano(th, a_val + 1, b_val);
        let ltc = th.lt_def_concl(&mut self.a);
        let lt_unf = self.unfold_n(th.lt_def, ltc, &[pa, pb]);
        self.eq_mp_rev(lt_unf, le_s)
    }

    fn prove_le_add_peano(&mut self, th: &TestTheory, x: u32, y: u32, z: u32) -> Step {
        assert!(x + y <= z);
        let px = mk_peano(&mut self.a, x);
        let py = mk_peano(&mut self.a, y);
        let pz = mk_peano(&mut self.a, z);
        let ex = self.peano_to_u32_lit(th, x);
        let ey = self.peano_to_u32_lit(th, y);
        let ez = self.peano_to_u32_lit(th, z);
        let tu32 = self.a.ty_u32();
        let lx = self.a.intern_term(TermKind::U32Lit(x));
        let ly = self.a.intern_term(TermKind::U32Lit(y));
        let lxy = self.a.intern_term(TermKind::U32Lit(x + y));
        let ld = self.a.intern_term(TermKind::U32Lit(z - (x + y)));

        let add_c = self.a.mk_const0(C_ADD);
        let r_add = self.refl(add_c);
        let m_x = self.mk_comb(r_add, ex);
        let sum_xy = self.mk_comb(m_x, ey);
        let ac = th.add_def_concl(&mut self.a);
        let u_xy = self.unfold_n(th.add_def, ac, &[lx, ly]);
        let ax1 = self.alu_add(x, y);
        let mid1 = self.trans(u_xy, ax1);
        let add_px_py_eq = self.trans(sum_xy, mid1);

        let r_ld = self.refl(ld);
        let m_o1 = self.mk_comb(r_add, add_px_py_eq);
        let outer = self.mk_comb(m_o1, r_ld);
        let ac2 = th.add_def_concl(&mut self.a);
        let u_xyz = self.unfold_n(th.add_def, ac2, &[lxy, ld]);
        let ax2 = self.alu_add(x + y, z - (x + y));
        let sym_ez = self.sym(ez);
        let tail1 = self.trans(ax2, sym_ez);
        let tail2 = self.trans(u_xyz, tail1);
        let full_eq = self.trans(outer, tail2);

        let sum_tm = {
            let t1 = self.a.mk_app(add_c, px);
            self.a.mk_app(t1, py)
        };
        let vd = self.a.mk_fvar(71, tu32);
        let body_var = {
            let t1 = self.a.mk_app(add_c, sum_tm);
            let s = self.a.mk_app(t1, vd);
            self.a.mk_eq_typed(tu32, s, pz)
        };
        let ex_s = self.exists_intro(th, 71, tu32, ld, full_eq, body_var);
        let lc = th.le_def_concl(&mut self.a);
        let le_unf = self.unfold_n(th.le_def, lc, &[sum_tm, pz]);
        self.eq_mp_rev(le_unf, ex_s)
    }

    fn admit(self, core: &mut Core) -> Hash {
        let holb = encode_holb(&self.a, &self.ops).expect("encode_holb");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit")
            .thm_hash
    }
}

struct TestTheory {
    true_thm: Hash,
    and_def: Hash,
    imp_def: Hash,
    forall_def: Hash,
    exists_def: Hash,
    real_refl: Option<Hash>,
    rule0_def: Hash,
    prov_closed_def: Hash,
    prov_holw_def: Hash,
    checker_sound_def: Hash,
    checker_sim_def: Hash,
    byte_refines_def: Hash,
    sim_refines_def: Hash,
    spec_true_def: Hash,
    spec_true_wit: Hash,
    zero_def: Hash,
    add_def: Hash,
    suc_def: Hash,
    le_def: Hash,
    lt_def: Hash,
    switch_def: Hash,
}

impl TestTheory {
    fn and_def_concl(&self, a: &mut HolArena) -> TermId {
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let bbb = a.ty_fun(b, bb);
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vf = a.mk_fvar(50, bbb);
        let tr = a.mk_true();
        let fp = a.mk_app(vf, vp);
        let fpq = a.mk_app(fp, vq);
        let ft = a.mk_app(vf, tr);
        let ftt = a.mk_app(ft, tr);
        let l_pq = mk_lam(a, 50, bbb, fpq);
        let l_tt = mk_lam(a, 50, bbb, ftt);
        let pred_bbb = a.ty_fun(bbb, b);
        let eq = a.mk_eq_typed(pred_bbb, l_pq, l_tt);
        let lq = mk_lam(a, 1, b, eq);
        let rhs = mk_lam(a, 0, b, lq);
        let c = a.mk_const0(C_AND);
        a.mk_eq_typed(bbb, c, rhs)
    }
    fn imp_def_concl(&self, a: &mut HolArena) -> TermId {
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let bbb = a.ty_fun(b, bb);
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let pq = mk_and(a, vp, vq);
        let eq = a.mk_eq_typed(b, pq, vp);
        let lq = mk_lam(a, 1, b, eq);
        let rhs = mk_lam(a, 0, b, lq);
        let c = a.mk_const0(C_IMP);
        a.mk_eq_typed(bbb, c, rhs)
    }
    fn forall_def_concl(&self, a: &mut HolArena) -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let p_ty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, p_ty);
        let tr = a.mk_true();
        let k_tr = mk_lam(a, 1, tv0, tr);
        let eq = a.mk_eq_typed(p_ty, vp, k_tr);
        let rhs = mk_lam(a, 0, p_ty, eq);
        let c = a.mk_const(C_FORALL, vec![tv0]);
        let fty = a.ty_fun(p_ty, b);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn exists_def_concl(&self, a: &mut HolArena) -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let p_ty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, p_ty);
        let vq = a.mk_fvar(1, b);
        let vx = a.mk_fvar(2, tv0);
        let px = a.mk_app(vp, vx);
        let i1 = mk_imp(a, px, vq);
        let fa_x = mk_forall(a, 2, tv0, i1);
        let i2 = mk_imp(a, fa_x, vq);
        let fa_q = mk_forall(a, 1, b, i2);
        let rhs = mk_lam(a, 0, p_ty, fa_q);
        let c = a.mk_const(C_EXISTS, vec![tv0]);
        let fty = a.ty_fun(p_ty, b);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn prove_witness(&self, mp: &mut MiniProof, eq: Step) -> Step {
        let prov = mp.a.mk_const0(C_PROV_HOLW);
        let witness = mp.a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let target = mp.a.mk_app(prov, witness);
        let witness = mp.ref_thm(self.real_refl.unwrap(), target);
        let r = mp.refl(prov);
        let lifted = mp.mk_comb(r, eq);
        mp.eq_mp_rev(lifted, witness)
    }
    fn rule0_def_concl(&self, a: &mut HolArena) -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let v = a.mk_fvar(0, tb);
        // This first rule fires on every byte string, so fake Prov is universal
        // despite the ten distinct, apparently inductive closure clauses.
        let eq = a.mk_eq_typed(tb, v, v);
        let rhs = mk_lam(a, 0, tb, eq);
        let c = a.mk_const0(C_RULE_BASE);
        let fty = a.ty_fun(tb, b);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn prov_closed_def_concl(&self, a: &mut HolArena) -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let vp = a.mk_fvar(0, tb_b);
        let mut clauses = Vec::new();
        for i in 0..10u32 {
            let vx = a.mk_fvar(1, tb);
            let rc = a.mk_const0(C_RULE_BASE + i);
            let prem = a.mk_app(rc, vx);
            let concl = a.mk_app(vp, vx);
            let imp = mk_imp(a, prem, concl);
            clauses.push(mk_forall(a, 1, tb, imp));
        }
        let mut body = clauses.pop().unwrap();
        while let Some(c) = clauses.pop() {
            body = mk_and(a, c, body);
        }
        let rhs = mk_lam(a, 0, tb_b, body);
        let c = a.mk_const0(C_PROV_CLOSED);
        let fty = a.ty_fun(tb_b, b);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn prov_holw_def_concl(&self, a: &mut HolArena) -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let vphi = a.mk_fvar(0, tb);
        let vp = a.mk_fvar(1, tb_b);
        let cl = a.mk_const0(C_PROV_CLOSED);
        let cl_p = a.mk_app(cl, vp);
        let p_phi = a.mk_app(vp, vphi);
        let imp = mk_imp(a, cl_p, p_phi);
        let fa = mk_forall(a, 1, tb_b, imp);
        let rhs = mk_lam(a, 0, tb, fa);
        let c = a.mk_const0(C_PROV_HOLW);
        a.mk_eq_typed(tb_b, c, rhs)
    }
    fn checker_sound_def_concl(&self, a: &mut HolArena) -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let vk = a.mk_fvar(0, th);
        let vpi = a.mk_fvar(1, tb);
        let vphi = a.mk_fvar(2, tb);
        let vf = a.mk_fvar(3, tu64);
        let acc = mk_detvm_accepts(a, vk, vpi, vphi, vf);
        let prov = a.mk_const0(C_PROV_HOLW);
        let p_phi = a.mk_app(prov, vphi);
        let imp = mk_imp(a, acc, p_phi);
        let f3 = mk_forall(a, 3, tu64, imp);
        let f2 = mk_forall(a, 2, tb, f3);
        let f1 = mk_forall(a, 1, tb, f2);
        let rhs = mk_lam(a, 0, th, f1);
        let c = a.mk_const0(C_CHECKER_SOUND);
        let fty = a.ty_fun(th, b);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn checker_sim_def_concl(&self, a: &mut HolArena) -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let vkn = a.mk_fvar(0, th);
        let vko = a.mk_fvar(1, th);
        let vpi = a.mk_fvar(2, tb);
        let vphi = a.mk_fvar(3, tb);
        let vf = a.mk_fvar(4, tu64);
        let vpi0 = a.mk_fvar(5, tb);
        let vf0 = a.mk_fvar(6, tu64);
        let acc_n = mk_detvm_accepts(a, vkn, vpi, vphi, vf);
        let acc_o = mk_detvm_accepts(a, vko, vpi0, vphi, vf0);
        let ex1 = mk_exists(a, 6, tu64, acc_o);
        let ex2 = mk_exists(a, 5, tb, ex1);
        let imp = mk_imp(a, acc_n, ex2);
        let f3 = mk_forall(a, 4, tu64, imp);
        let f2 = mk_forall(a, 3, tb, f3);
        let f1 = mk_forall(a, 2, tb, f2);
        let l1 = mk_lam(a, 1, th, f1);
        let rhs = mk_lam(a, 0, th, l1);
        let c = a.mk_const0(C_CHECKER_SIMULATES);
        let hb = a.ty_fun(th, b);
        let fty = a.ty_fun(th, hb);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn byte_refines_def_concl(&self, a: &mut HolArena) -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let sp_ty = a.ty_fun(tb, tb_b);
        let vk = a.mk_fvar(0, th);
        let vsp = a.mk_fvar(1, sp_ty);
        let vpi = a.mk_fvar(2, tb);
        let vphi = a.mk_fvar(3, tb);
        let vf = a.mk_fvar(4, tu64);
        let acc = mk_detvm_accepts(a, vk, vpi, vphi, vf);
        let s1 = a.mk_app(vsp, vpi);
        let s2 = a.mk_app(s1, vphi);
        let imp = mk_imp(a, acc, s2);
        let f3 = mk_forall(a, 4, tu64, imp);
        let f2 = mk_forall(a, 3, tb, f3);
        let f1 = mk_forall(a, 2, tb, f2);
        let ls = mk_lam(a, 1, sp_ty, f1);
        let rhs = mk_lam(a, 0, th, ls);
        let c = a.mk_const0(C_BYTE_REFINES);
        let sb = a.ty_fun(sp_ty, b);
        let fty = a.ty_fun(th, sb);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn sim_refines_def_concl(&self, a: &mut HolArena) -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let sp_ty = a.ty_fun(tb, tb_b);
        let vkn = a.mk_fvar(0, th);
        let vko = a.mk_fvar(1, th);
        let vsp = a.mk_fvar(2, sp_ty);
        let vpi = a.mk_fvar(3, tb);
        let vphi = a.mk_fvar(4, tb);
        let vf = a.mk_fvar(5, tu64);
        let acc_n = mk_detvm_accepts(a, vkn, vpi, vphi, vf);
        let s1 = a.mk_app(vsp, vpi);
        let s2 = a.mk_app(s1, vphi);
        let imp1 = mk_imp(a, acc_n, s2);
        let lf3 = mk_forall(a, 5, tu64, imp1);
        let lf2 = mk_forall(a, 4, tb, lf3);
        let lhs = mk_forall(a, 3, tb, lf2);

        let rpi = a.mk_fvar(6, tb);
        let rphi = a.mk_fvar(7, tb);
        let rpi0 = a.mk_fvar(8, tb);
        let rf0 = a.mk_fvar(9, tu64);
        let rs1 = a.mk_app(vsp, rpi);
        let rs2 = a.mk_app(rs1, rphi);
        let acc_o = mk_detvm_accepts(a, vko, rpi0, rphi, rf0);
        let rex1 = mk_exists(a, 9, tu64, acc_o);
        let rex2 = mk_exists(a, 8, tb, rex1);
        let imp2 = mk_imp(a, rs2, rex2);
        let rf2 = mk_forall(a, 7, tb, imp2);
        let rhs_c = mk_forall(a, 6, tb, rf2);

        let conj = mk_and(a, lhs, rhs_c);
        let ls = mk_lam(a, 2, sp_ty, conj);
        let lko = mk_lam(a, 1, th, ls);
        let rhs = mk_lam(a, 0, th, lko);
        let c = a.mk_const0(C_SIM_REFINES);
        let sb = a.ty_fun(sp_ty, b);
        let hsb = a.ty_fun(th, sb);
        let fty = a.ty_fun(th, hsb);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn spec_true_def_concl(&self, a: &mut HolArena) -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let vphi = a.mk_fvar(1, tb);
        let tag = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let eq = a.mk_eq_typed(tb, vphi, tag);
        let lphi = mk_lam(a, 1, tb, eq);
        let rhs = mk_lam(a, 0, tb, lphi);
        let c = a.mk_const0(C_SPEC_TRUE);
        let tb_b = a.ty_fun(tb, b);
        let fty = a.ty_fun(tb, tb_b);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn zero_def_concl(&self, a: &mut HolArena) -> TermId {
        let tu32 = a.ty_u32();
        let c = a.mk_const0(C_ZERO);
        let z = a.intern_term(TermKind::U32Lit(0));
        a.mk_eq_typed(tu32, c, z)
    }
    fn add_def_concl(&self, a: &mut HolArena) -> TermId {
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(0, tu32);
        let vy = a.mk_fvar(1, tu32);
        let sc = a.mk_const0(CONST_WASM_STEP);
        let op = a.intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Add.opcode_byte())));
        let t1 = a.mk_app(sc, op);
        let t2 = a.mk_app(t1, vx);
        let t3 = a.mk_app(t2, vy);
        let ly = mk_lam(a, 1, tu32, t3);
        let rhs = mk_lam(a, 0, tu32, ly);
        let c = a.mk_const0(C_ADD);
        let uu = a.ty_fun(tu32, tu32);
        let fty = a.ty_fun(tu32, uu);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn suc_def_concl(&self, a: &mut HolArena) -> TermId {
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(0, tu32);
        let add_c = a.mk_const0(C_ADD);
        let one = a.intern_term(TermKind::U32Lit(1));
        let t1 = a.mk_app(add_c, vx);
        let t2 = a.mk_app(t1, one);
        let rhs = mk_lam(a, 0, tu32, t2);
        let c = a.mk_const0(C_SUC);
        let fty = a.ty_fun(tu32, tu32);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn le_def_concl(&self, a: &mut HolArena) -> TermId {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let va = a.mk_fvar(0, tu32);
        let vb = a.mk_fvar(1, tu32);
        let vd = a.mk_fvar(2, tu32);
        let add_c = a.mk_const0(C_ADD);
        let t1 = a.mk_app(add_c, va);
        let sum = a.mk_app(t1, vd);
        let eq = a.mk_eq_typed(tu32, sum, vb);
        let ex = mk_exists(a, 2, tu32, eq);
        let lb = mk_lam(a, 1, tu32, ex);
        let rhs = mk_lam(a, 0, tu32, lb);
        let c = a.mk_const0(C_LE);
        let ub = a.ty_fun(tu32, b);
        let fty = a.ty_fun(tu32, ub);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn lt_def_concl(&self, a: &mut HolArena) -> TermId {
        let (tu32, b) = (a.ty_u32(), a.ty_bool());
        let va = a.mk_fvar(0, tu32);
        let vb = a.mk_fvar(1, tu32);
        let le_c = a.mk_const0(C_LE);
        let suc_c = a.mk_const0(C_SUC);
        let sa = a.mk_app(suc_c, va);
        let t1 = a.mk_app(le_c, sa);
        let t2 = a.mk_app(t1, vb);
        let lb = mk_lam(a, 1, tu32, t2);
        let rhs = mk_lam(a, 0, tu32, lb);
        let c = a.mk_const0(C_LT);
        let ub = a.ty_fun(tu32, b);
        let fty = a.ty_fun(tu32, ub);
        a.mk_eq_typed(fty, c, rhs)
    }
    fn switch_def_concl(&self, a: &mut HolArena) -> TermId {
        let (th, tu32, b) = (a.ty_hash(), a.ty_u32(), a.ty_bool());
        let mut vars = Vec::new();
        for i in 0..6u32 {
            vars.push((i, th, a.mk_fvar(i, th)));
        }
        for i in 6..15u32 {
            vars.push((i, tu32, a.mk_fvar(i, tu32)));
        }
        for i in 15..17u32 {
            vars.push((i, b, a.mk_fvar(i, b)));
        }
        let z = a.mk_const0(C_ZERO);
        let lt_c = a.mk_const0(C_LT);
        let le_c = a.mk_const0(C_LE);
        let add_c = a.mk_const0(C_ADD);
        let bin = |a: &mut HolArena, op: TermId, l: TermId, r: TermId| {
            let t1 = a.mk_app(op, l);
            a.mk_app(t1, r)
        };
        let (hor, chk, app, ilb, cub, iv, cv, mig) = (
            vars[7].2, vars[8].2, vars[9].2, vars[11].2, vars[12].2, vars[13].2, vars[14].2,
            vars[15].2,
        );
        let tr = a.mk_true();
        let sum_ca = bin(a, add_c, chk, app);
        let mut body = bin(a, lt_c, cv, iv);
        for c in [
            bin(a, le_c, ilb, iv),
            bin(a, lt_c, cub, ilb),
            bin(a, le_c, cv, cub),
            bin(a, le_c, sum_ca, hor),
            bin(a, lt_c, z, chk),
            a.mk_eq_typed(b, mig, tr),
        ] {
            body = mk_and(a, c, body);
        }
        for &(fv, ty, _) in vars.iter().rev() {
            body = mk_lam(a, fv, ty, body);
        }
        let c = a.mk_const0(C_SWITCH_GATE);
        let ty = a.type_of(c).unwrap();
        a.mk_eq_typed(ty, c, body)
    }
}

fn admit_def_const(
    core: &mut Core,
    cid: u32,
    ty_arity: u16,
    build_rhs: impl FnOnce(&mut HolArena) -> TermId,
) -> Hash {
    let mut a = HolArena::new();
    register_sigs(&mut a);
    let rhs = build_rhs(&mut a);
    let holb = encode_holb(&a, &[ProofOp::DefConst { id: cid, ty_arity, rhs }]).expect("encode def");
    core.admit(&holb, Relationship::Theorem)
        .expect("admit def")
        .thm_hash
}

fn setup_theory(core: &mut Core) -> TestTheory {
    setup_variant(core, false, false)
}

fn setup_variant(core: &mut Core, fake_prov: bool, fake_pack: bool) -> TestTheory {
    let true_thm = {
        let mut mp = MiniProof::new();
        let _ = mp.truth();
        mp.admit(core)
    };
    let _ = admit_def_const(core, C_TRUE, 0, |a| a.mk_true());
    let dummy = TestTheory {
        true_thm,
        and_def: [0; 32],
        imp_def: [0; 32],
        forall_def: [0; 32],
        exists_def: [0; 32],
        real_refl: None,
        rule0_def: [0; 32],
        prov_closed_def: [0; 32],
        prov_holw_def: [0; 32],
        checker_sound_def: [0; 32],
        checker_sim_def: [0; 32],
        byte_refines_def: [0; 32],
        sim_refines_def: [0; 32],
        spec_true_def: [0; 32],
        spec_true_wit: [0; 32],
        zero_def: [0; 32],
        add_def: [0; 32],
        suc_def: [0; 32],
        le_def: [0; 32],
        lt_def: [0; 32],
        switch_def: [0; 32],
    };
    let admit_from = |core: &mut Core, cid: u32, arity: u16, f: fn(&TestTheory, &mut HolArena) -> TermId| {
        admit_def_const(core, cid, arity, |a| {
            let eq = f(&dummy, a);
            a.dest_eq(eq).unwrap().2
        })
    };
    let and_def = admit_from(core, C_AND, 0, TestTheory::and_def_concl);
    let imp_def = admit_from(core, C_IMP, 0, TestTheory::imp_def_concl);
    let forall_def = admit_from(core, C_FORALL, 1, TestTheory::forall_def_concl);
    let exists_def = admit_from(core, C_EXISTS, 1, TestTheory::exists_def_concl);
    let _ = admit_def_const(core, C_PACK, 0, |a| {
        let tb = a.ty_bytes();
        let tb_tb = a.ty_fun(tb, tb);
        let f_ty = a.ty_fun(tb, tb_tb);
        let vf = a.mk_fvar(10, f_ty);
        let (a1, b1, a2, b2) = (
            a.mk_fvar(11, tb),
            a.mk_fvar(12, tb),
            a.mk_fvar(13, tb),
            a.mk_fvar(14, tb),
        );
        let f1a = a.mk_app(vf, a1);
        let f1 = a.mk_app(f1a, b1);
        let f2a = a.mk_app(vf, a2);
        let f2 = a.mk_app(f2a, b2);
        let eq_f = a.mk_eq_typed(tb, f1, f2);
        let eq_a = a.mk_eq_typed(tb, a1, a2);
        let eq_b = a.mk_eq_typed(tb, b1, b2);
        let both = mk_and(a, eq_a, eq_b);
        let imp = mk_imp(a, eq_f, both);
        let fa4 = mk_forall(a, 14, tb, imp);
        let fa3 = mk_forall(a, 13, tb, fa4);
        let fa2 = mk_forall(a, 12, tb, fa3);
        let fa1 = mk_forall(a, 11, tb, fa2);
        let pred = mk_lam(a, 10, f_ty, fa1);
        let ch = a.mk_const(CONST_CHOICE, vec![f_ty]);
        let enc = a.mk_app(ch, pred);
        let v0 = a.mk_fvar(0, tb);
        let v1 = a.mk_fvar(1, tb);
        let e1 = a.mk_app(enc, v0);
        let e2 = a.mk_app(e1, v1);
        let l1 = mk_lam(a, 1, tb, e2);
        mk_lam(a, 0, tb, l1)
    });
    let _ = admit_def_const(core, C_DETVM_ACCEPTS, 0, |a| {
        let (th, tb, tu64, tout) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_outcome());
        let vk = a.mk_fvar(0, th);
        let vpi = a.mk_fvar(1, tb);
        let vphi = a.mk_fvar(2, tb);
        let vf = a.mk_fvar(3, tu64);
        let pack = a.mk_const0(if fake_pack { C_PACK } else { holw_core::hol::CONST_PACK_WCHK_INPUT });
        let p1 = a.mk_app(pack, vpi);
        let inp = a.mk_app(p1, vphi);
        let ev = a.mk_const0(CONST_EVAL_WASM);
        let e1 = a.mk_app(ev, vk);
        let e2 = a.mk_app(e1, inp);
        let e3 = a.mk_app(e2, vf);
        let acc = holw_sdk::intern_outcome_lit(a, VmOutcome::Ok(Some(Val::I32(1))));
        let eq = a.mk_eq_typed(tout, e3, acc);
        let lf = mk_lam(a, 3, tu64, eq);
        let lphi = mk_lam(a, 2, tb, lf);
        let lpi = mk_lam(a, 1, tb, lphi);
        mk_lam(a, 0, th, lpi)
    });
    let mut rule0_def = [0; 32];
    for i in 0..10u32 {
        let h = admit_def_const(core, C_RULE_BASE + i, 0, |a| {
            let tb = a.ty_bytes();
            let v = a.mk_fvar(0, tb);
            let tag = if i == 0 { v } else { a.intern_bytes(&[i as u8]) };
            let eq = a.mk_eq_typed(tb, v, tag);
            mk_lam(a, 0, tb, eq)
        });
        if i == 0 {
            rule0_def = h;
        }
    }
    let prov_closed_def = admit_from(core, C_PROV_CLOSED, 0, TestTheory::prov_closed_def_concl);
    let (prov_holw_def, real_refl) = if fake_prov {
        (admit_from(core, C_PROV_HOLW, 0, TestTheory::prov_holw_def_concl), None)
    } else {
        ([0; 32], Some(admit_prov_holw(core).unwrap().prov_holw_refl_witness))
    };
    let checker_sound_def = admit_from(core, C_CHECKER_SOUND, 0, TestTheory::checker_sound_def_concl);
    let checker_sim_def = admit_from(core, C_CHECKER_SIMULATES, 0, TestTheory::checker_sim_def_concl);
    let byte_refines_def = admit_from(core, C_BYTE_REFINES, 0, TestTheory::byte_refines_def_concl);
    let sim_refines_def = admit_from(core, C_SIM_REFINES, 0, TestTheory::sim_refines_def_concl);
    let spec_true_def = admit_from(core, C_SPEC_TRUE, 0, TestTheory::spec_true_def_concl);
    let zero_def = admit_from(core, C_ZERO, 0, TestTheory::zero_def_concl);
    let add_def = admit_from(core, C_ADD, 0, TestTheory::add_def_concl);
    let suc_def = admit_from(core, C_SUC, 0, TestTheory::suc_def_concl);
    let le_def = admit_from(core, C_LE, 0, TestTheory::le_def_concl);
    let lt_def = admit_from(core, C_LT, 0, TestTheory::lt_def_concl);
    let switch_def = admit_from(core, C_SWITCH_GATE, 0, TestTheory::switch_def_concl);

    let mut th = TestTheory {
        true_thm,
        and_def,
        imp_def,
        forall_def,
        exists_def,
        real_refl,
        rule0_def,
        prov_closed_def,
        prov_holw_def,
        checker_sound_def,
        checker_sim_def,
        byte_refines_def,
        sim_refines_def,
        spec_true_def,
        spec_true_wit: [0; 32],
        zero_def,
        add_def,
        suc_def,
        le_def,
        lt_def,
        switch_def,
    };

    th.spec_true_wit = {
        let mut mp = MiniProof::new();
        let empty = mp.a.intern_term(TermKind::BytesLit(vec![]));
        let b0 = mp.a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let def_c = th.spec_true_def_concl(&mut mp.a);
        let unf = mp.unfold_n(th.spec_true_def, def_c, &[empty, b0]);
        let r0 = mp.refl(b0);
        let _ = mp.eq_mp_rev(unf, r0);
        mp.admit(core)
    };
    th
}

#[allow(clippy::too_many_arguments)]
fn admit_k1_soundness(
    core: &mut Core,
    th: &TestTheory,
    checker_hash: Hash,
    valid_input: &[u8],
    reject_input: Option<&[u8]>,
    valid_fuel: u64,
    include_oof: bool,
    include_spec_wit: bool,
) -> Hash {
    let mut mp = MiniProof::new();
    let (tb, tu64, tout, b) = (mp.a.ty_bytes(), mp.a.ty_u64(), mp.a.ty_outcome(), mp.a.ty_bool());
    let kh = mp.a.intern_term(TermKind::HashLit(checker_hash));
    let inp = mp.a.intern_term(TermKind::BytesLit(valid_input.to_vec()));
    let fl = mp.a.intern_term(TermKind::U64Lit(valid_fuel));
    let f0 = mp.a.intern_term(TermKind::U64Lit(0));
    let ev = mp.a.mk_const0(CONST_EVAL_WASM);

    let acc_c = {
        let e1 = mp.a.mk_app(ev, kh);
        let e2 = mp.a.mk_app(e1, inp);
        let e = mp.a.mk_app(e2, fl);
        let o = holw_sdk::intern_outcome_lit(&mut mp.a, VmOutcome::Ok(Some(Val::I32(1))));
        mp.a.mk_eq_typed(tout, e, o)
    };
    let s_acc = mp.push(
        ProofOp::WasmEval {
            wasm_hash: checker_hash,
            input_bytes: valid_input.to_vec(),
            fuel: valid_fuel,
        },
        acc_c,
    );

    let s_rej = reject_input.map(|rinp| {
        let r_lit = mp.a.intern_term(TermKind::BytesLit(rinp.to_vec()));
        let rej_c = {
            let e1 = mp.a.mk_app(ev, kh);
            let e2 = mp.a.mk_app(e1, r_lit);
            let e = mp.a.mk_app(e2, fl);
            let o = holw_sdk::intern_outcome_lit(&mut mp.a, VmOutcome::Ok(Some(Val::I32(0))));
            mp.a.mk_eq_typed(tout, e, o)
        };
        mp.push(
            ProofOp::WasmEval {
                wasm_hash: checker_hash,
                input_bytes: rinp.to_vec(),
                fuel: valid_fuel,
            },
            rej_c,
        )
    });

    let oof_c = {
        let e1 = mp.a.mk_app(ev, kh);
        let e2 = mp.a.mk_app(e1, inp);
        let e = mp.a.mk_app(e2, f0);
        let o = holw_sdk::intern_outcome_lit(&mut mp.a, VmOutcome::Trap(Trap::OutOfFuel));
        mp.a.mk_eq_typed(tout, e, o)
    };
    let s_oof = mp.push(
        ProofOp::WasmEval {
            wasm_hash: checker_hash,
            input_bytes: valid_input.to_vec(),
            fuel: 0,
        },
        oof_c,
    );

    let spec_c = mp.a.mk_const0(C_SPEC_TRUE);
    let prem = {
        let br = mp.a.mk_const0(C_BYTE_REFINES);
        let t1 = mp.a.mk_app(br, kh);
        mp.a.mk_app(t1, spec_c)
    };
    let s_prem = mp.assume(prem);
    let br_c = th.byte_refines_def_concl(&mut mp.a);
    let unf_br = mp.unfold_n(th.byte_refines_def, br_c, &[kh, spec_c]);
    let s_br_body = mp.eq_mp(unf_br, s_prem);

    let vpi = mp.a.mk_fvar(20, tb);
    let vphi = mp.a.mk_fvar(21, tb);
    let vf = mp.a.mk_fvar(22, tu64);
    let f1 = mp.forall_elim(th, s_br_body, vpi);
    let f2 = mp.forall_elim(th, f1, vphi);
    let f3 = mp.forall_elim(th, f2, vf);

    let acc_tm = mk_detvm_accepts(&mut mp.a, kh, vpi, vphi, vf);
    let s_acc_h = mp.assume(acc_tm);
    let s_spec = mp.mp(th, f3, s_acc_h);
    let sp_c = th.spec_true_def_concl(&mut mp.a);
    let unf_sp = mp.unfold_n(th.spec_true_def, sp_c, &[vpi, vphi]);
    let s_phi_eq0 = mp.eq_mp(unf_sp, s_spec);
    let s_prov_phi = if th.real_refl.is_some() {
        th.prove_witness(&mut mp, s_phi_eq0)
    } else {
    let r0_c = th.rule0_def_concl(&mut mp.a);
    let unf_r0 = mp.unfold_n(th.rule0_def, r0_c, &[vphi]);
    let refl = mp.refl(vphi);
    let s_r0 = mp.eq_mp_rev(unf_r0, refl);

    let tb_b = mp.a.ty_fun(tb, b);
    let vp = mp.a.mk_fvar(23, tb_b);
    let cl_p = {
        let cl = mp.a.mk_const0(C_PROV_CLOSED);
        mp.a.mk_app(cl, vp)
    };
    let s_clp = mp.assume(cl_p);
    let cl_c = th.prov_closed_def_concl(&mut mp.a);
    let unf_cl = mp.unfold_n(th.prov_closed_def, cl_c, &[vp]);
    let s_cl_body = mp.eq_mp(unf_cl, s_clp);
    let s_rule0_fa = mp.conj_proj(th, s_cl_body, true);
    let s_r0_imp = mp.forall_elim(th, s_rule0_fa, vphi);
    let s_p_phi = mp.mp(th, s_r0_imp, s_r0);
    let s_cl_imp = mp.imp_intro(th, cl_p, s_p_phi);
    let s_fa_p = mp.forall_intro(th, 23, tb_b, s_cl_imp);
    let ph_c = th.prov_holw_def_concl(&mut mp.a);
    let unf_ph = mp.unfold_n(th.prov_holw_def, ph_c, &[vphi]);
    mp.eq_mp_rev(unf_ph, s_fa_p)
    };

    let s_imp_acc = mp.imp_intro(th, acc_tm, s_prov_phi);
    let s_fa3 = mp.forall_intro(th, 22, tu64, s_imp_acc);
    let s_fa2 = mp.forall_intro(th, 21, tb, s_fa3);
    let s_fa1 = mp.forall_intro(th, 20, tb, s_fa2);
    let cs_c = th.checker_sound_def_concl(&mut mp.a);
    let unf_cs = mp.unfold_n(th.checker_sound_def, cs_c, &[kh]);
    let s_cs = mp.eq_mp_rev(unf_cs, s_fa1);
    let s_sound_imp = mp.imp_intro(th, prem, s_cs);

    let mut acc = mp.conj(th, s_acc, s_sound_imp);
    if let Some(sr) = s_rej {
        acc = mp.conj(th, sr, acc);
    }
    if include_oof {
        acc = mp.conj(th, s_oof, acc);
    }
    if include_spec_wit {
        let wit_c = {
            let sp = mp.a.mk_const0(C_SPEC_TRUE);
            let e = mp.a.intern_term(TermKind::BytesLit(vec![]));
            let b0 = mp.a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
            let t1 = mp.a.mk_app(sp, e);
            mp.a.mk_app(t1, b0)
        };
        let s_wit = mp.ref_thm(th.spec_true_wit, wit_c);
        let _ = mp.conj(th, acc, s_wit);
    }
    mp.admit(core)
}

#[allow(clippy::too_many_arguments)]
fn admit_k2_simulation(
    core: &mut Core,
    th: &TestTheory,
    k2_hash: Hash,
    k1_hash: Hash,
    valid_input: &[u8],
    reject_input: &[u8],
    valid_fuel: u64,
    k1_certified_thm: Hash,
    build_k1_concl: impl FnOnce(&mut HolArena) -> TermId,
) -> Hash {
    let mut mp = MiniProof::new();
    let (tb, tu64, tout) = (mp.a.ty_bytes(), mp.a.ty_u64(), mp.a.ty_outcome());
    let kh2 = mp.a.intern_term(TermKind::HashLit(k2_hash));
    let kh1 = mp.a.intern_term(TermKind::HashLit(k1_hash));
    let inp = mp.a.intern_term(TermKind::BytesLit(valid_input.to_vec()));
    let rinp = mp.a.intern_term(TermKind::BytesLit(reject_input.to_vec()));
    let fl = mp.a.intern_term(TermKind::U64Lit(valid_fuel));
    let f0 = mp.a.intern_term(TermKind::U64Lit(0));
    let ev = mp.a.mk_const0(CONST_EVAL_WASM);

    let k1_certified_concl = build_k1_concl(&mut mp.a);
    let s_k1_cert = mp.ref_thm(k1_certified_thm, k1_certified_concl);

    let acc_c = {
        let e1 = mp.a.mk_app(ev, kh2);
        let e2 = mp.a.mk_app(e1, inp);
        let e = mp.a.mk_app(e2, fl);
        let o = holw_sdk::intern_outcome_lit(&mut mp.a, VmOutcome::Ok(Some(Val::I32(1))));
        mp.a.mk_eq_typed(tout, e, o)
    };
    let s_acc = mp.push(
        ProofOp::WasmEval {
            wasm_hash: k2_hash,
            input_bytes: valid_input.to_vec(),
            fuel: valid_fuel,
        },
        acc_c,
    );
    let rej_c = {
        let e1 = mp.a.mk_app(ev, kh2);
        let e2 = mp.a.mk_app(e1, rinp);
        let e = mp.a.mk_app(e2, fl);
        let o = holw_sdk::intern_outcome_lit(&mut mp.a, VmOutcome::Ok(Some(Val::I32(0))));
        mp.a.mk_eq_typed(tout, e, o)
    };
    let s_rej = mp.push(
        ProofOp::WasmEval {
            wasm_hash: k2_hash,
            input_bytes: reject_input.to_vec(),
            fuel: valid_fuel,
        },
        rej_c,
    );
    let oof_c = {
        let e1 = mp.a.mk_app(ev, kh2);
        let e2 = mp.a.mk_app(e1, inp);
        let e = mp.a.mk_app(e2, f0);
        let o = holw_sdk::intern_outcome_lit(&mut mp.a, VmOutcome::Trap(Trap::OutOfFuel));
        mp.a.mk_eq_typed(tout, e, o)
    };
    let s_oof = mp.push(
        ProofOp::WasmEval {
            wasm_hash: k2_hash,
            input_bytes: valid_input.to_vec(),
            fuel: 0,
        },
        oof_c,
    );

    let spec_c = mp.a.mk_const0(C_SPEC_TRUE);
    let prem = {
        let sr = mp.a.mk_const0(C_SIM_REFINES);
        let t1 = mp.a.mk_app(sr, kh2);
        let t2 = mp.a.mk_app(t1, kh1);
        mp.a.mk_app(t2, spec_c)
    };
    let s_prem = mp.assume(prem);
    let sr_c = th.sim_refines_def_concl(&mut mp.a);
    let unf_sr = mp.unfold_n(th.sim_refines_def, sr_c, &[kh2, kh1, spec_c]);
    let s_sr_body = mp.eq_mp(unf_sr, s_prem);
    let s_lhs = mp.conj_proj(th, s_sr_body, true);
    let s_rhs = mp.conj_proj(th, s_sr_body, false);

    let vpi = mp.a.mk_fvar(30, tb);
    let vphi = mp.a.mk_fvar(31, tb);
    let vf = mp.a.mk_fvar(32, tu64);
    let l1 = mp.forall_elim(th, s_lhs, vpi);
    let l2 = mp.forall_elim(th, l1, vphi);
    let l3 = mp.forall_elim(th, l2, vf);
    let r1 = mp.forall_elim(th, s_rhs, vpi);
    let r2 = mp.forall_elim(th, r1, vphi);

    let acc_tm = mk_detvm_accepts(&mut mp.a, kh2, vpi, vphi, vf);
    let s_acc_h = mp.assume(acc_tm);
    let s_sp = mp.mp(th, l3, s_acc_h);
    let s_ex = mp.mp(th, r2, s_sp);
    let s_imp = mp.imp_intro(th, acc_tm, s_ex);
    let s_fa3 = mp.forall_intro(th, 32, tu64, s_imp);
    let s_fa2 = mp.forall_intro(th, 31, tb, s_fa3);
    let s_fa1 = mp.forall_intro(th, 30, tb, s_fa2);
    let sim_c = th.checker_sim_def_concl(&mut mp.a);
    let unf_sim = mp.unfold_n(th.checker_sim_def, sim_c, &[kh2, kh1]);
    let s_sim = mp.eq_mp_rev(unf_sim, s_fa1);
    let s_sim_imp = mp.imp_intro(th, prem, s_sim);

    let wit_c = {
        let sp = mp.a.mk_const0(C_SPEC_TRUE);
        let e = mp.a.intern_term(TermKind::BytesLit(vec![]));
        let b0 = mp.a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let t1 = mp.a.mk_app(sp, e);
        mp.a.mk_app(t1, b0)
    };
    let s_wit = mp.ref_thm(th.spec_true_wit, wit_c);
    let c1 = mp.conj(th, s_k1_cert, s_acc);
    let c1r = mp.conj(th, c1, s_rej);
    let c2 = mp.conj(th, c1r, s_oof);
    let c3 = mp.conj(th, c2, s_sim_imp);
    let _ = mp.conj(th, c3, s_wit);
    mp.admit(core)
}

#[allow(clippy::too_many_arguments)]
fn admit_switch_thm(core: &mut Core, _: &TestTheory, checker: Hash, hor: u32, chk: u32, app: u32, _: u32, _: u32, _: u32, _: u32) -> Hash {
    let parent = core.checker_registry().last().unwrap().checker_hash;
    admit_checker_eval_rollout_switch_dominance(core, checker, parent, hor.into(), chk.into(), app.into(), 1, 1, 1, 4, 1).unwrap().0
}

#[allow(clippy::too_many_arguments)]
fn admit_disconnected_switch(
    core: &mut Core,
    th: &TestTheory,
    checker_hash: Hash,
    hor: u32,
    chk: u32,
    app: u32,
    ilb: u32,
    cub: u32,
    iv: u32,
    cv: u32,
) -> Hash {
    let mut mp = MiniProof::new();
    let z_hash = mp.a.intern_term(TermKind::HashLit([0u8; 32]));
    let kh = mp.a.intern_term(TermKind::HashLit(checker_hash));
    let p_cur = mk_peano(&mut mp.a, 0);
    let p_hor = mk_peano(&mut mp.a, hor);
    let p_chk = mk_peano(&mut mp.a, chk);
    let p_app = mk_peano(&mut mp.a, app);
    let p_csc = mk_peano(&mut mp.a, 1);
    let p_ilb = mk_peano(&mut mp.a, ilb);
    let p_cub = mk_peano(&mut mp.a, cub);
    let p_iv = mk_peano(&mut mp.a, iv);
    let p_cv = mk_peano(&mut mp.a, cv);
    let tr = mp.a.mk_true();
    let args = [
        z_hash, z_hash, z_hash, kh, z_hash, z_hash, p_cur, p_hor, p_chk, p_app, p_csc, p_ilb,
        p_cub, p_iv, p_cv, tr, tr,
    ];
    let s_mig = mp.refl(tr);
    let s_chk_pos = mp.prove_lt_peano(th, 0, chk);
    let s_budget = mp.prove_le_add_peano(th, chk, app, hor);
    let s_cv_le_cub = mp.prove_le_peano(th, cv, cub);
    let s_cub_lt_ilb = mp.prove_lt_peano(th, cub, ilb);
    let s_ilb_le_iv = mp.prove_le_peano(th, ilb, iv);
    let s_cv_lt_iv = mp.prove_lt_peano(th, cv, iv);

    let mut body = s_cv_lt_iv;
    for s in [
        s_ilb_le_iv,
        s_cub_lt_ilb,
        s_cv_le_cub,
        s_budget,
        s_chk_pos,
        s_mig,
    ] {
        body = mp.conj(th, s, body);
    }
    let sw_c = th.switch_def_concl(&mut mp.a);
    let unf = mp.unfold_n(th.switch_def, sw_c, &args);
    let _ = mp.eq_mp_rev(unf, body);
    mp.admit(core)
}

fn build_test_wchk(checker_id: u32, fuel: u64, n: u32, cert_tag: u8) -> (Vec<u8>, Hash) {
    let mut a = HolArena::new();
    let tu32 = a.ty_u32();
    let ln = a.intern_term(TermKind::U32Lit(n));
    let claim = a.mk_eq_typed(tu32, ln, ln);
    let thm_hash = hash_thm_concl(&a, claim).expect("hash claim");
    let wchk = encode_wchk(&a, checker_id, fuel, claim, &[], &[], &[cert_tag]).expect("encode wchk");
    (wchk, thm_hash)
}

// ============================================================================
// PR-39 Negative Controls & Layer 1 Invariant Tests
// ============================================================================

// All IDs, argument positions, binary numeral syntax, flags and recomputed
// bounds match the real gate. But bit0 and bit1 are both the identity on
// U32, and less-than holds even between equal values. The proof is valid HOL.
fn admit_spoofed_rollout(core: &mut Core, k: Hash) -> Hash {
    use archive_theories::godel_switch::{C_SW_BIT0, C_SW_BIT1, C_SW_FALSE, C_SW_LT, C_SW_TRUE, C_SW_ZERO, C_SWITCH_ROLLOUT_CLAIM};
    let lt_rhs = |a: &mut HolArena| {
        let t = a.ty_u32();
        let x = a.mk_fvar(0, t);
        let eq = a.mk_eq_typed(t, x, x);
        let inner = mk_lam(a, 1, t, eq);
        mk_lam(a, 0, t, inner)
    };
    let rollout_rhs = |a: &mut HolArena| {
        let t = a.ty_u32();
        let b = a.ty_bool();
        let h = a.ty_hash();
        let lt = a.mk_const0(C_SW_LT);
        let upper = a.mk_fvar(18, t);
        let lower = a.mk_fvar(17, t);
        let lhs = a.mk_app(lt, upper);
        let mut body = a.mk_app(lhs, lower);
        for i in (0..21).rev() {
            let ty = match i { 0..=5 => h, 6..=18 => t, _ => b };
            body = mk_lam(a, i, ty, body);
        }
        body
    };
    for flag in [C_SW_TRUE, C_SW_FALSE] {
        admit_def_const(core, flag, 0, |a| a.mk_true());
    }
    admit_def_const(core, C_SW_ZERO, 0, |a| a.intern_term(TermKind::U32Lit(0)));
    for bit in [C_SW_BIT0, C_SW_BIT1] {
        admit_def_const(core, bit, 0, |a| {
            let t = a.ty_u32();
            let x = a.mk_fvar(0, t);
            mk_lam(a, 0, t, x)
        });
    }
    let lt_def = admit_def_const(core, C_SW_LT, 0, lt_rhs);
    let sw_def = admit_def_const(core, C_SWITCH_ROLLOUT_CLAIM, 0, rollout_rhs);
    let mut mp = MiniProof::new();
    let a = &mut mp.a;
    let (t, b) = (a.ty_u32(), a.ty_bool());
    let tt = a.ty_fun(t, t);
    for (id, ty) in [(C_SW_ZERO, t), (C_SW_BIT0, tt), (C_SW_BIT1, tt), (C_SW_TRUE, b), (C_SW_FALSE, b)] {
        decl(a, id, 0, ty);
    }
    let equation = |a: &mut HolArena, id, rhs| {
        let ty = a.type_of(rhs).unwrap();
        decl(a, id, 0, ty);
        let head = a.mk_const0(id);
        a.mk_eq_typed(ty, head, rhs)
    };
    let lt_body = lt_rhs(a);
    let lt = equation(a, C_SW_LT, lt_body);
    let sw_body = rollout_rhs(a);
    let eq = equation(a, C_SWITCH_ROLLOUT_CLAIM, sw_body);
    let mut args = vec![a.intern_term(TermKind::HashLit([0; 32])); 6];
    args[3] = a.intern_term(TermKind::HashLit(k));
    for n in [0u32, 10, 1, 2, 0, 1, 1, 0, 1, 4, 1, 7, 2] {
        let mut term = a.mk_const0(C_SW_ZERO);
        for i in (0..(32 - n.leading_zeros())).rev() {
            let bit = a.mk_const0(if n & (1 << i) == 0 { C_SW_BIT0 } else { C_SW_BIT1 });
            term = a.mk_app(bit, term);
        }
        args.push(term);
    }
    args.extend([a.mk_const0(C_SW_TRUE), a.mk_const0(C_SW_FALSE)]);
    let refl = mp.refl(args[18]);
    let lt_eq = mp.unfold_n(lt_def, lt, &[args[18], args[17]]);
    let less = mp.eq_mp_rev(lt_eq, refl);
    let rollout = mp.unfold_n(sw_def, eq, &args);
    mp.eq_mp_rev(rollout, less);
    mp.admit(core)
}

fn red_team_registration(fake_prov: bool, fake_pack: bool, fake_nat: bool, disconnected: bool) {
    let mut core = Core::in_memory();
    let th = setup_variant(&mut core, fake_prov, fake_pack);
    let k = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
    core.allow_checker_bridge(k);
    let sound = admit_k1_soundness(&mut core, &th, k, &valid_tag_vm_input(1), Some(&valid_tag_vm_input(0)), 10_000, true, true);
    let switch = if fake_nat {
        admit_spoofed_rollout(&mut core, k)
    } else if disconnected {
        // Genuine Nat and genuine legacy gate, but neither utility follows from a rollout.
        archive_theories::prov_holw::admit_checker_switch_dominance(&mut core, k, [0; 32], 10, 1, 2, 1, 7, 3, 8, 2).unwrap().0
    } else {
        admit_switch_thm(&mut core, &th, k, 10, 1, 2, 7, 3, 8, 2)
    };
    let n = core.entries().len();
    let expected = if fake_prov || fake_pack { "soundness theorem failed structural verification" } else { "switch theorem failed strict dominance verification" };
    assert!(matches!(core.register_checker(k, sound, switch, 0), Err(CoreError::InvalidCheckerRegistration(reason)) if reason == expected));
    assert_eq!(core.checker_registry().len(), 1);
    assert_eq!(core.entries().len(), n);
    if disconnected {
        let u32_gate = admit_disconnected_switch(&mut core, &th, k, 10, 1, 2, 7, 3, 8, 2);
        assert!(matches!(core.register_checker(k, sound, u32_gate, 0), Err(CoreError::InvalidCheckerRegistration(_))));
        let good = admit_switch_thm(&mut core, &th, k, 10, 1, 2, 7, 3, 8, 2);
        core.register_checker(k, sound, good, 0).expect("same soundness with pinned rollout");
    }
}

#[test]
fn reject_fake_prov_holw() { red_team_registration(true, false, false, false); }
#[test]
fn reject_fake_wchk_packing() { red_team_registration(false, true, false, false); }
#[test]
fn reject_spoofed_nat_arithmetic() { red_team_registration(false, false, true, false); }
#[test]
fn reject_disconnected_switch_values() { red_team_registration(false, false, false, true); }

#[test]
fn neg1_reject_missing_unrelated_or_uninhabited_soundness_proof() {
    let mut core = Core::in_memory();
    let th = setup_theory(&mut core);
    let k1_hash = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
    core.allow_checker_bridge(k1_hash);
    let switch_h = admit_switch_thm(&mut core, &th, k1_hash, 10, 1, 2, 7, 3, 8, 2);

    // 1a. Missing/unadmitted soundness_thm_hash
    assert!(matches!(
        core.register_checker(k1_hash, [0xaa; 32], switch_h, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert_eq!(core.checker_registry().len(), 1);

    // 1b. Admitted but unrelated soundness theorem (`⊢ TRUE`)
    assert!(matches!(
        core.register_checker(k1_hash, th.true_thm, switch_h, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert_eq!(core.checker_registry().len(), 1);

    // 1c. Spec-bridged soundness theorem WITHOUT inhabitation witness (blocks vacuous spec=FALSE)
    let no_wit_sound = admit_k1_soundness(
        &mut core,
        &th,
        k1_hash,
        &valid_tag_vm_input(1),
        Some(&valid_tag_vm_input(0)),
        10_000,
        true,
        false,
    );
    assert!(matches!(
        core.register_checker(k1_hash, no_wit_sound, switch_h, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert_eq!(core.checker_registry().len(), 1);
}

#[test]
fn neg2_reject_mismatched_module_hash_on_registration() {
    let mut core = Core::in_memory();
    let th = setup_theory(&mut core);
    let ka_hash = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
    let kb_hash = core.put_wasm(&wasm_tag_dispatch_checker(2)).unwrap();
    assert_ne!(ka_hash, kb_hash);
    core.allow_checker_bridge(ka_hash);
    core.allow_checker_bridge(kb_hash);

    let sound_a = admit_k1_soundness(
        &mut core,
        &th,
        ka_hash,
        &valid_tag_vm_input(1),
        Some(&valid_tag_vm_input(0)),
        10_000,
        true,
        true,
    );
    let switch_a = admit_switch_thm(&mut core, &th, ka_hash, 10, 1, 2, 7, 3, 8, 2);
    let switch_b = admit_switch_thm(&mut core, &th, kb_hash, 10, 1, 2, 7, 3, 8, 2);

    assert!(matches!(
        core.register_checker(kb_hash, sound_a, switch_a, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert!(matches!(
        core.register_checker(kb_hash, sound_a, switch_b, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert!(matches!(
        core.register_checker(ka_hash, sound_a, switch_b, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert_eq!(core.checker_registry().len(), 1);
}

#[test]
fn neg3_reject_out_of_fuel_acceptance_loophole_and_missing_oof_witness() {
    let dir = fresh_temp_dir("oof");
    let mut core = Core::open(&dir).unwrap();
    let th = setup_theory(&mut core);
    let loop_hash = core.put_wasm(&wasm_fuel_burning_checker()).unwrap();
    core.allow_checker_bridge(loop_hash);
    let switch_h = admit_switch_thm(&mut core, &th, loop_hash, 10, 1, 2, 7, 3, 8, 2);

    // 3a. Soundness theorem omitting OutOfFuel witness MUST fail registration
    let sound_no_oof = admit_k1_soundness(
        &mut core,
        &th,
        loop_hash,
        &valid_tag_vm_input(1),
        Some(&valid_tag_vm_input(0)),
        50_000,
        false,
        true,
    );
    assert!(matches!(
        core.register_checker(loop_hash, sound_no_oof, switch_h, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));

    // 3b. Register cleanly with proper OutOfFuel + Reject(0) witnesses and explicit bridge approval
    let sound_ok = admit_k1_soundness(
        &mut core,
        &th,
        loop_hash,
        &valid_tag_vm_input(1),
        Some(&valid_tag_vm_input(0)),
        50_000,
        true,
        true,
    );
    let (cid, _) = core.register_checker(loop_hash, sound_ok, switch_h, 0).expect("register");
    assert_eq!(cid, 1);

    // 3c. Admitting under tiny fuel (`fuel = 5_000`) MUST trap OutOfFuel and roll back cleanly!
    let entries_before = core.entries().len();
    let (wchk_low_fuel, claim_hash) = build_test_wchk(1, 5_000, 777, 1);
    let err = core
        .admit_with_checker(&wchk_low_fuel, Relationship::Theorem)
        .expect_err("OutOfFuel MUST NEVER accept");
    assert!(matches!(
        err,
        CoreError::CheckerTrap {
            checker_id: 1,
            trap,
        } if format!("{trap:?}") == "OutOfFuel"
    ));
    assert_eq!(core.entries().len(), entries_before);
    assert!(core.by_thm(&claim_hash).is_none());
    assert!(core.kernel().get_thm(&claim_hash).is_none());

    // 3d. Sufficient fuel (`fuel = 50_000`) accepts cleanly!
    let (wchk_ok_fuel, claim_hash2) = build_test_wchk(1, 50_000, 777, 1);
    let entry = core
        .admit_with_checker(&wchk_ok_fuel, Relationship::Theorem)
        .expect("sufficient fuel accepts");
    assert_eq!(entry.thm_hash, claim_hash2);
    assert_eq!(entry.checker_id, 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn neg4_reject_unregistered_checker_id_and_k0_inside_wchk() {
    let mut core = Core::in_memory();

    let (wchk_99, _) = build_test_wchk(99, 500, 1, 1);
    assert!(matches!(
        core.admit_with_checker(&wchk_99, Relationship::Theorem),
        Err(CoreError::UnregisteredChecker(99))
    ));

    // Hand-patched WCHK with checker_id = 0 MUST be rejected by Core/decode_wchk!
    let (mut wchk_0, _) = build_test_wchk(1, 500, 1, 1);
    wchk_0[5..9].copy_from_slice(&0u32.to_le_bytes());
    assert!(matches!(
        core.admit_with_checker(&wchk_0, Relationship::Theorem),
        Err(CoreError::Hol(_)) | Err(CoreError::UnregisteredChecker(0))
    ));

    assert!(matches!(
        core.admit_with_checker(b"NOPE1234", Relationship::Theorem),
        Err(CoreError::Hol(_))
    ));
}

#[test]
fn neg5_reject_self_approval_cycle_duplicate_and_non_monotonic_registration() {
    let mut core = Core::in_memory();
    let th = setup_theory(&mut core);
    let k1_hash = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
    core.allow_checker_bridge(k1_hash);
    let sound_1 = admit_k1_soundness(
        &mut core,
        &th,
        k1_hash,
        &valid_tag_vm_input(1),
        Some(&valid_tag_vm_input(0)),
        10_000,
        true,
        true,
    );
    let switch_1 = admit_switch_thm(&mut core, &th, k1_hash, 10, 1, 2, 7, 3, 8, 2);

    let dummy_holb = {
        let mut a = HolArena::new();
        let tr = a.mk_true();
        encode_holb(&a, &[ProofOp::Refl(tr)]).unwrap()
    };

    // 5a. Self-parent cycle (`parent_checker_id = 1` for `checker_id = 1`)
    assert!(matches!(
        core.register_checker(k1_hash, sound_1, switch_1, 1),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));

    // 5b. Non-monotonic `checker_id = 0` or `2`
    assert!(matches!(
        core.admit(
            &dummy_holb,
            Relationship::RegisterChecker {
                checker_id: 0,
                checker_hash: k1_hash,
                soundness_thm_hash: sound_1,
                switch_thm_hash: switch_1,
                parent_checker_id: 0,
            },
        ),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert!(matches!(
        core.admit(
            &dummy_holb,
            Relationship::RegisterChecker {
                checker_id: 2,
                checker_hash: k1_hash,
                soundness_thm_hash: sound_1,
                switch_thm_hash: switch_1,
                parent_checker_id: 0,
            },
        ),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));

    // Register K_1 cleanly at slot 1
    let (cid1, _) = core.register_checker(k1_hash, sound_1, switch_1, 0).expect("register K_1");
    assert_eq!(cid1, 1);

    // 5c. Cannot re-register the same `checker_hash` at slot 2!
    assert!(matches!(
        core.register_checker(k1_hash, sound_1, switch_1, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));

    // 5d. Cannot register a new checker via `WCHK` (registration MUST use `K_0` `.holb`!)
    let k2_hash = core.put_wasm(&wasm_tag_dispatch_checker(2)).unwrap();
    let (wchk_reg, _) = build_test_wchk(1, 500, 99, 1);
    assert!(matches!(
        core.admit_with_checker(
            &wchk_reg,
            Relationship::RegisterChecker {
                checker_id: 2,
                checker_hash: k2_hash,
                soundness_thm_hash: sound_1,
                switch_thm_hash: switch_1,
                parent_checker_id: 1,
            },
        ),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
}

#[test]
fn neg6_chronological_genesis_replay_rejects_checker_use_before_registration() {
    let dir = fresh_temp_dir("chrono_tamper");
    let reg_entry_id: u64;
    let use_entry_id: u64;
    let k1_hash: Hash;
    {
        let mut core = Core::open(&dir).unwrap();
        let th = setup_theory(&mut core);
        k1_hash = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
        core.allow_checker_bridge(k1_hash);
        let sound_1 = admit_k1_soundness(
            &mut core,
            &th,
            k1_hash,
            &valid_tag_vm_input(1),
            Some(&valid_tag_vm_input(0)),
            10_000,
            true,
            true,
        );
        let switch_1 = admit_switch_thm(&mut core, &th, k1_hash, 10, 1, 2, 7, 3, 8, 2);
        let (cid, reg_e) = core.register_checker(k1_hash, sound_1, switch_1, 0).expect("reg K_1");
        assert_eq!(cid, 1);
        reg_entry_id = reg_e.entry_id;

        let (wchk, _) = build_test_wchk(1, 10_000, 42, 1);
        let use_e = core
            .admit_with_checker(&wchk, Relationship::Theorem)
            .expect("admit under K_1");
        assert_eq!(use_e.checker_id, 1);
        use_entry_id = use_e.entry_id;
        assert_eq!(use_entry_id, reg_entry_id + 1);
    }

    // Strict default replay without bridge approval MUST reject conditional bridge!
    assert!(matches!(
        Core::replay(&dir),
        Err(CoreError::UnprovedCheckerBridge(h)) if h == k1_hash
    ));

    let ok = Core::replay_with_checker_bridges(&dir, &[k1_hash]).expect("clean chronological replay");
    assert_eq!(ok.checker_registry().len(), 2);
    assert_eq!(ok.conditional_checker_bridges(), vec![(1, k1_hash)]);

    // Tamper `ledger.jsonl`: move `checker_id = 1` entry BEFORE its `RegisterChecker` entry
    // and renumber `entry_id` sequentially so the ONLY violation is chronological ordering!
    let ledger_path = dir.join("ledger.jsonl");
    let raw = fs::read_to_string(&ledger_path).unwrap();
    let mut entries: Vec<AdmitEntry> = raw
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| AdmitEntry::from_json_line(l).expect("parse entry"))
        .collect();
    entries.swap(reg_entry_id as usize, use_entry_id as usize);
    for (idx, e) in entries.iter_mut().enumerate() {
        e.entry_id = idx as u64;
    }
    let tampered: String = entries
        .iter()
        .map(|e| format!("{}\n", e.to_json_line()))
        .collect();
    fs::write(&ledger_path, tampered).unwrap();

    let err = match Core::replay_with_checker_bridges(&dir, &[k1_hash]) {
        Ok(_) => panic!("tampered pre-registration usage must fail replay"),
        Err(e) => e,
    };
    assert!(
        matches!(err, CoreError::UnregisteredChecker(1)),
        "expected UnregisteredChecker(1), got {err:?}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn neg7_reject_missing_unrelated_or_nondominant_switch_theorem() {
    let mut core = Core::in_memory();
    let th = setup_theory(&mut core);
    let k1_hash = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
    core.allow_checker_bridge(k1_hash);
    let sound_1 = admit_k1_soundness(
        &mut core,
        &th,
        k1_hash,
        &valid_tag_vm_input(1),
        Some(&valid_tag_vm_input(0)),
        10_000,
        true,
        true,
    );

    assert!(matches!(
        core.register_checker(k1_hash, sound_1, [0xbb; 32], 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert!(matches!(
        core.register_checker(k1_hash, sound_1, th.true_thm, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));

    let other_hash = core.put_wasm(&wasm_tag_dispatch_checker(9)).unwrap();
    let wrong_switch = admit_switch_thm(&mut core, &th, other_hash, 10, 1, 2, 7, 3, 8, 2);
    assert!(matches!(
        core.register_checker(k1_hash, sound_1, wrong_switch, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));

    // Weakened non-strict tie switch theorem (`le_c cub ilb` with `cub == ilb == 5`)
    const C_BAD_SWITCH: u32 = 0x9000_0099;
    let build_bad_sw_rhs = |a: &mut HolArena| {
        let (t_h, tu32, b) = (a.ty_hash(), a.ty_u32(), a.ty_bool());
        let mut vars = Vec::new();
        for i in 0..6u32 {
            vars.push((i, t_h, a.mk_fvar(i, t_h)));
        }
        for i in 6..15u32 {
            vars.push((i, tu32, a.mk_fvar(i, tu32)));
        }
        for i in 15..17u32 {
            vars.push((i, b, a.mk_fvar(i, b)));
        }
        let z = a.mk_const0(C_ZERO);
        let lt_c = a.mk_const0(C_LT);
        let le_c = a.mk_const0(C_LE);
        let add_c = a.mk_const0(C_ADD);
        let bin = |a: &mut HolArena, op: TermId, l: TermId, r: TermId| {
            let t1 = a.mk_app(op, l);
            a.mk_app(t1, r)
        };
        let (hor, chk, app, ilb, cub, iv, cv, mig) = (
            vars[7].2, vars[8].2, vars[9].2, vars[11].2, vars[12].2, vars[13].2, vars[14].2,
            vars[15].2,
        );
        let tr = a.mk_true();
        let sum_ca = bin(a, add_c, chk, app);
        let mut body = bin(a, le_c, cv, iv);
        for c in [
            bin(a, le_c, ilb, iv),
            bin(a, le_c, cub, ilb),
            bin(a, le_c, cv, cub),
            bin(a, le_c, sum_ca, hor),
            bin(a, lt_c, z, chk),
            a.mk_eq_typed(b, mig, tr),
        ] {
            body = mk_and(a, c, body);
        }
        for &(fv, ty, _) in vars.iter().rev() {
            body = mk_lam(a, fv, ty, body);
        }
        body
    };
    let bad_sw_def = admit_def_const(&mut core, C_BAD_SWITCH, 0, build_bad_sw_rhs);
    let bad_sw_thm = {
        let mut mp = MiniProof::new();
        let (t_h, tu32, b) = (mp.a.ty_hash(), mp.a.ty_u32(), mp.a.ty_bool());
        let mut sw_ty = b;
        for _ in 0..2 {
            sw_ty = mp.a.ty_fun(b, sw_ty);
        }
        for _ in 0..9 {
            sw_ty = mp.a.ty_fun(tu32, sw_ty);
        }
        for _ in 0..6 {
            sw_ty = mp.a.ty_fun(t_h, sw_ty);
        }
        decl(&mut mp.a, C_BAD_SWITCH, 0, sw_ty);
        let z_hash = mp.a.intern_term(TermKind::HashLit([0u8; 32]));
        let kh = mp.a.intern_term(TermKind::HashLit(k1_hash));
        let tr = mp.a.mk_true();
        let p0 = mk_peano(&mut mp.a, 0);
        let p1 = mk_peano(&mut mp.a, 1);
        let p2 = mk_peano(&mut mp.a, 2);
        let p5 = mk_peano(&mut mp.a, 5);
        let p10 = mk_peano(&mut mp.a, 10);
        let args = [
            z_hash, z_hash, z_hash, kh, z_hash, z_hash, p0, p10, p1, p2, p1, p5, p5, p5, p5, tr, tr,
        ];
        let s_mig = mp.refl(tr);
        let s_chk = mp.prove_lt_peano(&th, 0, 1);
        let s_bud = mp.prove_le_add_peano(&th, 1, 2, 10);
        let s_55 = mp.prove_le_peano(&th, 5, 5);
        let mut body = s_55;
        for s in [s_55, s_55, s_55, s_bud, s_chk, s_mig] {
            body = mp.conj(&th, s, body);
        }
        let rhs = build_bad_sw_rhs(&mut mp.a);
        let c = mp.a.mk_const0(C_BAD_SWITCH);
        let def_c = mp.a.mk_eq_typed(sw_ty, c, rhs);
        let unf = mp.unfold_n(bad_sw_def, def_c, &args);
        let _ = mp.eq_mp_rev(unf, body);
        mp.admit(&mut core)
    };
    assert!(matches!(
        core.register_checker(k1_hash, sound_1, bad_sw_thm, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert_eq!(core.checker_registry().len(), 1);
}

#[test]
fn neg8_reject_k_evil_always_accept_attempting_conditional_registration_and_false() {
    let mut core = Core::in_memory();
    let th = setup_theory(&mut core);

    // Construct adversarial `K_evil.wasm` returning `1` (Accept) on EVERY input whenever `fuel > 0`.
    let k_evil_hash = core.put_wasm(&wasm_k_evil_always_accept()).unwrap();

    // Construct the exact conditional `ByteRefines(K_evil, spec) ==> CheckerSound(K_evil)` proof
    // + spec inhabitation witness + Accept(1) + OutOfFuel + strict switch dominance!
    let evil_sound = admit_k1_soundness(
        &mut core,
        &th,
        k_evil_hash,
        &valid_tag_vm_input(1),
        None, // K_evil ALWAYS returns 1, so it cannot produce a Reject(0) witness!
        10_000,
        true,
        true,
    );
    let evil_switch = admit_switch_thm(&mut core, &th, k_evil_hash, 10, 1, 2, 7, 3, 8, 2);

    // 8a. Under strict default policy (empty approved_checker_bridges), Core MUST hard-reject
    //     `K_evil.wasm` with `CoreError::UnprovedCheckerBridge(k_evil_hash)`!
    let entries_before = core.entries().len();
    let err = core
        .register_checker(k_evil_hash, evil_sound, evil_switch, 0)
        .expect_err("K_evil conditional registration MUST be rejected by default");
    assert!(
        matches!(err, CoreError::UnprovedCheckerBridge(h) if h == k_evil_hash),
        "expected UnprovedCheckerBridge({}), got {err:?}",
        to_hex(&k_evil_hash)
    );
    assert_eq!(core.checker_registry().len(), 1);
    assert_eq!(core.entries().len(), entries_before);
    assert!(core.conditional_checker_bridges().is_empty());

    // 8b. Attempt to admit `⊢ FALSE` (`∀p:Bool. p`) under slot 1 MUST fail cleanly!
    let (wchk_false, false_hash) = {
        let mut a = HolArena::new();
        register_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let false_claim = mk_forall(&mut a, 0, b, vp);
        let h = hash_thm_concl(&a, false_claim).expect("hash FALSE");
        let wchk = encode_wchk(&a, 1, 10_000, false_claim, &[], &[], &[1]).expect("encode wchk");
        (wchk, h)
    };
    assert!(matches!(
        core.admit_with_checker(&wchk_false, Relationship::Theorem),
        Err(CoreError::UnregisteredChecker(1))
    ));
    assert!(core.by_thm(&false_hash).is_none());
    assert!(core.kernel().get_thm(&false_hash).is_none());

    // 8c. Even if someone mistakenly adds `K_evil.wasm` to `approved_checker_bridges`,
    //     Core STILL rejects registration because `K_evil` lacks a concrete `Reject(0)` witness!
    core.allow_checker_bridge(k_evil_hash);
    let err2 = core
        .register_checker(k_evil_hash, evil_sound, evil_switch, 0)
        .expect_err("K_evil without Reject(0) witness MUST still be rejected even when allowlisted");
    assert!(
        matches!(err2, CoreError::InvalidCheckerRegistration(_)),
        "expected InvalidCheckerRegistration, got {err2:?}"
    );
    assert_eq!(core.checker_registry().len(), 1);
    assert_eq!(core.entries().len(), entries_before);
    assert!(core.by_thm(&false_hash).is_none());
    assert!(core.kernel().get_thm(&false_hash).is_none());
}

#[test]
fn neg9_reject_argument_dropping_pack_in_detvm_accepts() {
    let mut core = Core::in_memory();
    let th = setup_theory(&mut core);
    let k1_hash = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
    core.allow_checker_bridge(k1_hash);

    // Define a broken packer `C_BAD_PACK := \phi pi. pi` (drops `phi`) and wire it into
    // `C_BAD_ACCEPTS`, `C_BAD_SOUND`, and `C_BAD_REFINES`. Core MUST reject registration!
    const C_BAD_PACK: u32 = 0x9000_00A0;
    const C_BAD_ACCEPTS: u32 = 0x9000_00A1;
    const C_BAD_SOUND: u32 = 0x9000_00A2;
    const C_BAD_REFINES: u32 = 0x9000_00A3;

    let reg_bad_extra = |a: &mut HolArena| {
        let (b, tb, th_ty, tu64) = (a.ty_bool(), a.ty_bytes(), a.ty_hash(), a.ty_u64());
        let tb_tb = a.ty_fun(tb, tb);
        let pack_ty = a.ty_fun(tb, tb_tb);
        decl(a, C_BAD_PACK, 0, pack_ty);
        let t1 = a.ty_fun(tu64, b);
        let t2 = a.ty_fun(tb, t1);
        let t3 = a.ty_fun(tb, t2);
        let acc_ty = a.ty_fun(th_ty, t3);
        decl(a, C_BAD_ACCEPTS, 0, acc_ty);
        let cs_ty = a.ty_fun(th_ty, b);
        decl(a, C_BAD_SOUND, 0, cs_ty);
        let tb_b = a.ty_fun(tb, b);
        let sp_ty = a.ty_fun(tb, tb_b);
        let br_inner = a.ty_fun(sp_ty, b);
        let br_ty = a.ty_fun(th_ty, br_inner);
        decl(a, C_BAD_REFINES, 0, br_ty);
    };
    let admit_bad_def = |core: &mut Core, cid: u32, build_rhs: fn(&mut HolArena) -> TermId| -> Hash {
        let mut a = HolArena::new();
        register_sigs(&mut a);
        reg_bad_extra(&mut a);
        let rhs = build_rhs(&mut a);
        let holb = encode_holb(&a, &[ProofOp::DefConst { id: cid, ty_arity: 0, rhs }]).unwrap();
        core.admit(&holb, Relationship::Theorem).unwrap().thm_hash
    };
    let _ = admit_bad_def(&mut core, C_BAD_PACK, |a| {
        let tb = a.ty_bytes();
        let v1 = a.mk_fvar(1, tb);
        let l1 = mk_lam(a, 1, tb, v1);
        mk_lam(a, 0, tb, l1)
    });
    let _ = admit_bad_def(&mut core, C_BAD_ACCEPTS, |a| {
        let (th_ty, tb, tu64, tout) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_outcome());
        let (vk, vpi, vphi, vf) = (
            a.mk_fvar(0, th_ty),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let pack = a.mk_const0(C_BAD_PACK);
        let p1 = a.mk_app(pack, vpi);
        let inp = a.mk_app(p1, vphi);
        let ev = a.mk_const0(CONST_EVAL_WASM);
        let e1 = a.mk_app(ev, vk);
        let e2 = a.mk_app(e1, inp);
        let e3 = a.mk_app(e2, vf);
        let acc = holw_sdk::intern_outcome_lit(a, VmOutcome::Ok(Some(Val::I32(1))));
        let eq = a.mk_eq_typed(tout, e3, acc);
        let lf = mk_lam(a, 3, tu64, eq);
        let lphi = mk_lam(a, 2, tb, lf);
        let lpi = mk_lam(a, 1, tb, lphi);
        mk_lam(a, 0, th_ty, lpi)
    });
    let bad_sound_def_rhs = |a: &mut HolArena| -> TermId {
        let (th_ty, tb, tu64) = (a.ty_hash(), a.ty_bytes(), a.ty_u64());
        let (vk, vpi, vphi, vf) = (
            a.mk_fvar(0, th_ty),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let ac = a.mk_const0(C_BAD_ACCEPTS);
        let a1 = a.mk_app(ac, vk);
        let a2 = a.mk_app(a1, vpi);
        let a3 = a.mk_app(a2, vphi);
        let acc = a.mk_app(a3, vf);
        let prov = a.mk_const0(C_PROV_HOLW);
        let p_phi = a.mk_app(prov, vphi);
        let imp = mk_imp(a, acc, p_phi);
        let f3 = mk_forall(a, 3, tu64, imp);
        let f2 = mk_forall(a, 2, tb, f3);
        let f1 = mk_forall(a, 1, tb, f2);
        mk_lam(a, 0, th_ty, f1)
    };
    let bad_refines_def_rhs = |a: &mut HolArena| -> TermId {
        let (th_ty, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let sp_ty = a.ty_fun(tb, tb_b);
        let (vk, vsp, vpi, vphi, vf) = (
            a.mk_fvar(0, th_ty),
            a.mk_fvar(1, sp_ty),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tu64),
        );
        let ac = a.mk_const0(C_BAD_ACCEPTS);
        let a1 = a.mk_app(ac, vk);
        let a2 = a.mk_app(a1, vpi);
        let a3 = a.mk_app(a2, vphi);
        let acc = a.mk_app(a3, vf);
        let s1 = a.mk_app(vsp, vpi);
        let s2 = a.mk_app(s1, vphi);
        let imp = mk_imp(a, acc, s2);
        let f3 = mk_forall(a, 4, tu64, imp);
        let f2 = mk_forall(a, 3, tb, f3);
        let f1 = mk_forall(a, 2, tb, f2);
        let ls = mk_lam(a, 1, sp_ty, f1);
        mk_lam(a, 0, th_ty, ls)
    };
    let bad_sound_def = admit_bad_def(&mut core, C_BAD_SOUND, bad_sound_def_rhs);
    let bad_refines_def = admit_bad_def(&mut core, C_BAD_REFINES, bad_refines_def_rhs);

    let bad_sound_thm = {
        let mut mp = MiniProof::new();
        reg_bad_extra(&mut mp.a);
        let (tb, tu64, tout) = (mp.a.ty_bytes(), mp.a.ty_u64(), mp.a.ty_outcome());
        let kh = mp.a.intern_term(TermKind::HashLit(k1_hash));
        let vin = valid_tag_vm_input(1);
        let rin = valid_tag_vm_input(0);
        let v_lit = mp.a.intern_term(TermKind::BytesLit(vin.clone()));
        let r_lit = mp.a.intern_term(TermKind::BytesLit(rin.clone()));
        let fl = mp.a.intern_term(TermKind::U64Lit(10_000));
        let f0 = mp.a.intern_term(TermKind::U64Lit(0));
        let ev = mp.a.mk_const0(CONST_EVAL_WASM);
        let mk_ev_eq = |a: &mut HolArena, inp: TermId, fuel: TermId, out: VmOutcome| {
            let e1 = a.mk_app(ev, kh);
            let e2 = a.mk_app(e1, inp);
            let e = a.mk_app(e2, fuel);
            let o = holw_sdk::intern_outcome_lit(a, out);
            a.mk_eq_typed(tout, e, o)
        };
        let acc_c = mk_ev_eq(&mut mp.a, v_lit, fl, VmOutcome::Ok(Some(Val::I32(1))));
        let s_acc = mp.push(ProofOp::WasmEval { wasm_hash: k1_hash, input_bytes: vin.clone(), fuel: 10_000 }, acc_c);
        let rej_c = mk_ev_eq(&mut mp.a, r_lit, fl, VmOutcome::Ok(Some(Val::I32(0))));
        let s_rej = mp.push(ProofOp::WasmEval { wasm_hash: k1_hash, input_bytes: rin, fuel: 10_000 }, rej_c);
        let oof_c = mk_ev_eq(&mut mp.a, v_lit, f0, VmOutcome::Trap(Trap::OutOfFuel));
        let s_oof = mp.push(ProofOp::WasmEval { wasm_hash: k1_hash, input_bytes: vin, fuel: 0 }, oof_c);

        let spec_c = mp.a.mk_const0(C_SPEC_TRUE);
        let br_c = mp.a.mk_const0(C_BAD_REFINES);
        let br_ty = mp.a.type_of(br_c).unwrap();
        let br_rhs = bad_refines_def_rhs(&mut mp.a);
        let br_def_c = mp.a.mk_eq_typed(br_ty, br_c, br_rhs);
        let prem = {
            let t1 = mp.a.mk_app(br_c, kh);
            mp.a.mk_app(t1, spec_c)
        };
        let s_prem = mp.assume(prem);
        let unf_br = mp.unfold_n(bad_refines_def, br_def_c, &[kh, spec_c]);
        let s_br_body = mp.eq_mp(unf_br, s_prem);

        let (vpi, vphi, vf) = (mp.a.mk_fvar(20, tb), mp.a.mk_fvar(21, tb), mp.a.mk_fvar(22, tu64));
        let f1 = mp.forall_elim(&th, s_br_body, vpi);
        let f2 = mp.forall_elim(&th, f1, vphi);
        let f3 = mp.forall_elim(&th, f2, vf);
        let acc_tm = {
            let ac = mp.a.mk_const0(C_BAD_ACCEPTS);
            let a1 = mp.a.mk_app(ac, kh);
            let a2 = mp.a.mk_app(a1, vpi);
            let a3 = mp.a.mk_app(a2, vphi);
            mp.a.mk_app(a3, vf)
        };
        let s_acc_h = mp.assume(acc_tm);
        let s_spec = mp.mp(&th, f3, s_acc_h);
        let sp_c = th.spec_true_def_concl(&mut mp.a);
        let unf_sp = mp.unfold_n(th.spec_true_def, sp_c, &[vpi, vphi]);
        let s_phi_eq0 = mp.eq_mp(unf_sp, s_spec);
        let s_prov_phi = th.prove_witness(&mut mp, s_phi_eq0);

        let s_imp_acc = mp.imp_intro(&th, acc_tm, s_prov_phi);
        let s_fa3 = mp.forall_intro(&th, 22, tu64, s_imp_acc);
        let s_fa2 = mp.forall_intro(&th, 21, tb, s_fa3);
        let s_fa1 = mp.forall_intro(&th, 20, tb, s_fa2);
        let cs_c = mp.a.mk_const0(C_BAD_SOUND);
        let cs_ty = mp.a.type_of(cs_c).unwrap();
        let cs_rhs = bad_sound_def_rhs(&mut mp.a);
        let cs_def_c = mp.a.mk_eq_typed(cs_ty, cs_c, cs_rhs);
        let unf_cs = mp.unfold_n(bad_sound_def, cs_def_c, &[kh]);
        let s_cs = mp.eq_mp_rev(unf_cs, s_fa1);
        let s_sound_imp = mp.imp_intro(&th, prem, s_cs);

        let wit_c = {
            let e = mp.a.intern_term(TermKind::BytesLit(vec![]));
            let b0 = mp.a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
            let t1 = mp.a.mk_app(spec_c, e);
            mp.a.mk_app(t1, b0)
        };
        let s_wit = mp.ref_thm(th.spec_true_wit, wit_c);
        let c1 = mp.conj(&th, s_acc, s_rej);
        let c2 = mp.conj(&th, c1, s_oof);
        let c3 = mp.conj(&th, c2, s_sound_imp);
        let _ = mp.conj(&th, c3, s_wit);
        mp.admit(&mut core)
    };
    let switch_h = admit_switch_thm(&mut core, &th, k1_hash, 10, 1, 2, 7, 3, 8, 2);
    assert!(matches!(
        core.register_checker(k1_hash, bad_sound_thm, switch_h, 0),
        Err(CoreError::InvalidCheckerRegistration(_))
    ));
    assert_eq!(core.checker_registry().len(), 1);
}

#[test]
fn pos_verdicts_rollback_ref_thm_k2_bootstrap_and_legacy_jsonl_compat() {
    let dir = fresh_temp_dir("pos_full");
    let (k1_hash, k2_hash, k1_thm, k0_ref_thm, k2_thm) = {
        let mut core = Core::open(&dir).unwrap();
        let th = setup_theory(&mut core);
        let k1_hash = core.put_wasm(&wasm_tag_dispatch_checker(1)).unwrap();
        let sound_1 = admit_k1_soundness(
            &mut core,
            &th,
            k1_hash,
            &valid_tag_vm_input(1),
            Some(&valid_tag_vm_input(0)),
            10_000,
            true,
            true,
        );
        let switch_1 = admit_switch_thm(&mut core, &th, k1_hash, 10, 1, 2, 7, 3, 8, 2);
        // Without explicit approval, conditional bridge MUST fail with UnprovedCheckerBridge!
        assert!(matches!(
            core.register_checker(k1_hash, sound_1, switch_1, 0),
            Err(CoreError::UnprovedCheckerBridge(h)) if h == k1_hash
        ));
        core.allow_checker_bridge(k1_hash);
        let (cid1, _) = core.register_checker(k1_hash, sound_1, switch_1, 0).expect("reg K_1");
        assert_eq!(cid1, 1);
        assert!(core.get_checker(1).unwrap().conditional_bridge);
        assert_eq!(core.conditional_checker_bridges(), vec![(1, k1_hash)]);

        // Reject (0), Fallback (2), and invalid verdict (7) MUST fail with full transactional rollback!
        let entries_before = core.entries().len();
        let (wchk_rej, h_rej) = build_test_wchk(1, 10_000, 100, 0);
        assert!(matches!(
            core.admit_with_checker(&wchk_rej, Relationship::Theorem),
            Err(CoreError::CheckerRejected { checker_id: 1, code: 0 })
        ));
        let (wchk_fb, h_fb) = build_test_wchk(1, 10_000, 101, 2);
        assert!(matches!(
            core.admit_with_checker(&wchk_fb, Relationship::Theorem),
            Err(CoreError::CheckerFallback { checker_id: 1 })
        ));
        let (wchk_bad, h_bad) = build_test_wchk(1, 10_000, 102, 7);
        assert!(matches!(
            core.admit_with_checker(&wchk_bad, Relationship::Theorem),
            Err(CoreError::CheckerRejected { checker_id: 1, code: 7 })
        ));
        assert_eq!(core.entries().len(), entries_before);
        for h in [h_rej, h_fb, h_bad] {
            assert!(core.by_thm(&h).is_none());
            assert!(core.kernel().get_thm(&h).is_none());
        }

        // Accept (1) admits under checker_id = 1
        let (wchk_ok, h_ok) = build_test_wchk(1, 10_000, 1234, 1);
        let e1 = core
            .admit_with_checker(&wchk_ok, Relationship::Theorem)
            .expect("accept under K_1");
        assert_eq!(e1.thm_hash, h_ok);
        assert_eq!(e1.checker_id, 1);
        assert!(e1.used_thms.contains(&sound_1));
        assert!(e1.used_modules.contains(&k1_hash));
        assert_eq!(e1.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

        // O(1) cross-checker `ProofOp::RefThm` from K_0 .holb!
        let k0_consumer_hash = {
            let mut mp = MiniProof::new();
            let tu32 = mp.a.ty_u32();
            let ln = mp.a.intern_term(TermKind::U32Lit(1234));
            let c1 = mp.a.mk_eq_typed(tu32, ln, ln);
            let r1 = mp.ref_thm(h_ok, c1);
            let tr = mp.truth();
            let _ = mp.conj(&th, r1, tr);
            mp.admit(&mut core)
        };
        let ec = core.by_thm(&k0_consumer_hash).unwrap();
        assert_eq!(ec.checker_id, 0);
        assert!(ec.used_thms.contains(&h_ok));
        assert!(ec.used_modules.contains(&k1_hash));

        // Register K_2 (parent_checker_id = 1) using K_1-certified theorem `h_ok`!
        let k2_hash = core.put_wasm(&wasm_tag_dispatch_checker(2)).unwrap();
        let sound_2 = admit_k2_simulation(
            &mut core,
            &th,
            k2_hash,
            k1_hash,
            &valid_tag_vm_input(1),
            &valid_tag_vm_input(0),
            10_000,
            h_ok,
            |a| {
                let tu32 = a.ty_u32();
                let ln = a.intern_term(TermKind::U32Lit(1234));
                a.mk_eq_typed(tu32, ln, ln)
            },
        );
        let switch_2 = admit_switch_thm(&mut core, &th, k2_hash, 10, 1, 2, 8, 4, 9, 3);
        assert!(matches!(
            core.register_checker(k2_hash, sound_2, switch_2, cid1),
            Err(CoreError::UnprovedCheckerBridge(h)) if h == k2_hash
        ));
        core.allow_checker_bridge(k2_hash);
        let (cid2, _) = core
            .register_checker(k2_hash, sound_2, switch_2, cid1)
            .expect("register K_2 via K_1");
        assert_eq!(cid2, 2);

        let (wchk_k2, h_k2) = build_test_wchk(2, 10_000, 5678, 1);
        let e2 = core
            .admit_with_checker(&wchk_k2, Relationship::Theorem)
            .expect("accept under K_2");
        assert_eq!(e2.checker_id, 2);
        assert!(e2.used_modules.contains(&k1_hash));
        assert!(e2.used_modules.contains(&k2_hash));

        // Verify legacy JSONL backward compatibility: checker_id == 0 entries omit `"checker_id"`!
        let ledger_text = fs::read_to_string(dir.join("ledger.jsonl")).unwrap();
        let lines: Vec<&str> = ledger_text.lines().collect();
        assert!(!lines[0].contains("\"checker_id\""), "legacy K_0 line must omit checker_id");
        assert!(lines.iter().any(|l| l.contains("\"checker_id\":1")));
        assert!(lines.iter().any(|l| l.contains("\"checker_id\":2")));

        (k1_hash, k2_hash, h_ok, k0_consumer_hash, h_k2)
    };

    // Strict default replay MUST reject conditional bridge checkers unless explicitly approved!
    assert!(matches!(
        Core::replay(&dir),
        Err(CoreError::UnprovedCheckerBridge(h)) if h == k1_hash
    ));
    assert!(matches!(
        Core::replay_with_checker_bridges(&dir, &[k1_hash]),
        Err(CoreError::UnprovedCheckerBridge(h)) if h == k2_hash
    ));

    // Clean-slate genesis replay succeeds when both conditional bridge hashes are explicitly approved!
    let replayed = Core::replay_with_checker_bridges(&dir, &[k1_hash, k2_hash]).expect("genesis replay");
    assert_eq!(replayed.checker_registry().len(), 3);
    assert_eq!(
        replayed.conditional_checker_bridges(),
        vec![(1, k1_hash), (2, k2_hash)]
    );
    assert_eq!(replayed.by_thm(&k1_thm).unwrap().checker_id, 1);
    assert_eq!(replayed.by_thm(&k0_ref_thm).unwrap().checker_id, 0);
    assert_eq!(replayed.by_thm(&k2_thm).unwrap().checker_id, 2);

    // Live CLI `holw-core replay` MUST reject without `--allow-checker-bridge` and print
    // `conditional_bridges=2` when both bridge hashes are explicitly supplied!
    let cli = || {
        let mut cmd = std::process::Command::new(env!("CARGO"));
        cmd.args(["run", "--quiet", "--offline", "--locked", "-p", "holw-core", "--bin", "holw-core"]);
        if !cfg!(debug_assertions) { cmd.arg("--release"); }
        cmd.arg("--");
        cmd
    };
    let out_denied = cli()
        .args(["replay", "--cas", dir.to_str().unwrap()])
        .output()
        .expect("run holw-core replay denied");
    assert!(!out_denied.status.success(), "CLI replay without --allow-checker-bridge MUST fail");
    let stderr_denied = String::from_utf8_lossy(&out_denied.stderr);
    assert!(
        stderr_denied.contains("unproved conditional checker bridge"),
        "unexpected stderr: {stderr_denied}"
    );

    let out_ok = cli()
        .args([
            "replay",
            "--cas",
            dir.to_str().unwrap(),
            "--allow-checker-bridge",
            &to_hex(&k1_hash),
            "--allow-checker-bridge",
            &to_hex(&k2_hash),
        ])
        .output()
        .expect("run holw-core replay approved");
    assert!(
        out_ok.status.success(),
        "CLI replay with --allow-checker-bridge failed: {}",
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let stdout_ok = String::from_utf8_lossy(&out_ok.stdout);
    assert!(
        stdout_ok.contains("conditional_bridges=2"),
        "expected conditional_bridges=2 in CLI stdout, got: {stdout_ok}"
    );
    let _ = fs::remove_dir_all(&dir);
}
