use std::{fmt, io::{Error as IoError, ErrorKind}, path::Path};
use crate::{cas::CasStore, hol::{CheckedCheckerSpec, FxMap, FxSet, HolArena, HolError, Kernel, ProofOp, TermId, TermKind, Thm, TypeId, TypeKind, WchkVerifyErr, CONST_ENCODE_I32_LE, CONST_EQ, CONST_EVAL_WASM, CONST_OUTCOME_OK_I32, CONST_WASM_IS_OK, MAX_AST_DEPTH}, holb::{encode_holb, HOLB_MAGIC, WCHK_MAGIC}, relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS}, sha256::{sha256, to_hex, Hash}, wasm::{parse_det_wasm, ParseError, Trap, Val, VmMemoryConfig, VmOutcome, DEFAULT_MAX_MEM_PAGES}};

#[derive(Debug)]
pub enum CoreError {
    Io(IoError), Json(String), Hol(HolError), Wasm(ParseError), HashMismatch { expected: Hash, actual: Hash },
    UnboundRelationship(&'static str), UnknownSpec(Hash), UnknownModule(Hash), UnknownProof(Hash),
    ForbiddenAxiomMask(u32), ReplayMismatch(&'static str), DuplicateEntry(Hash),
    UnregisteredChecker(u32), InvalidCheckerRegistration(&'static str),
    UnprovedCheckerBridge(Hash),
    CheckerRejected { checker_id: u32, code: i32 },
    CheckerFallback { checker_id: u32 },
    CheckerTrap { checker_id: u32, trap: Trap },
    CheckerInvalidOutcome { checker_id: u32 },
}
impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "io: {e}"), Self::Json(s) => write!(f, "json: {s}"), Self::Hol(e) => write!(f, "hol: {e:?}"), Self::Wasm(e) => write!(f, "wasm: {e:?}"),
            Self::HashMismatch { expected, actual } => write!(f, "hash mismatch: {} != {}", to_hex(expected), to_hex(actual)),
            Self::UnboundRelationship(m) | Self::ReplayMismatch(m) | Self::InvalidCheckerRegistration(m) => write!(f, "{m}"),
            Self::ForbiddenAxiomMask(m) => write!(f, "forbidden axiom bits: 0x{m:x}"),
            Self::UnregisteredChecker(id) => write!(f, "unregistered checker_id: {id}"),
            Self::UnprovedCheckerBridge(h) => write!(f, "unproved conditional checker bridge requires explicit approval: {}", to_hex(h)),
            Self::CheckerRejected { checker_id, code } => write!(f, "checker {checker_id} rejected claim (code {code})"),
            Self::CheckerFallback { checker_id } => write!(f, "checker {checker_id} requested fallback"),
            Self::CheckerTrap { checker_id, trap } => write!(f, "checker {checker_id} trapped: {trap:?}"),
            Self::CheckerInvalidOutcome { checker_id } => write!(f, "checker {checker_id} returned invalid outcome"),
            Self::UnknownSpec(h) | Self::UnknownModule(h) | Self::UnknownProof(h) | Self::DuplicateEntry(h) => write!(f, "{self:?} ({})", to_hex(h)),
        }
    }
}
impl std::error::Error for CoreError {}
impl From<IoError> for CoreError { fn from(e: IoError) -> Self { Self::Io(e) } }
impl From<HolError> for CoreError { fn from(e: HolError) -> Self { Self::Hol(e) } }
impl From<ParseError> for CoreError { fn from(e: ParseError) -> Self { Self::Wasm(e) } }
impl From<WchkVerifyErr> for CoreError {
    fn from(e: WchkVerifyErr) -> Self {
        match e {
            WchkVerifyErr::Hol(h) => Self::Hol(h),
            WchkVerifyErr::UnregisteredChecker(id) => Self::UnregisteredChecker(id),
            WchkVerifyErr::CheckerRejected { checker_id, code } => Self::CheckerRejected { checker_id, code },
            WchkVerifyErr::CheckerFallback { checker_id } => Self::CheckerFallback { checker_id },
            WchkVerifyErr::CheckerTrap { checker_id, trap } => Self::CheckerTrap { checker_id, trap },
            WchkVerifyErr::CheckerInvalidOutcome { checker_id } => Self::CheckerInvalidOutcome { checker_id },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisteredChecker {
    pub checker_id: u32,
    pub checker_hash: Hash,
    pub soundness_thm_hash: Hash,
    pub switch_thm_hash: Hash,
    pub parent_checker_id: u32,
    pub registered_entry_id: u64,
    pub used_axioms: u32,
    pub transitive_modules: Vec<Hash>,
    pub conditional_bridge: bool,
}

pub fn build_register_checker_holb(soundness_thm_hash: Hash, switch_thm_hash: Hash) -> Result<Vec<u8>, HolError> {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let bb = a.ty_fun(b, b);
    let bbb = a.ty_fun(b, bb);
    let bv0 = a.mk_bvar(0, b);
    let id_b = a.mk_abs(b, bv0);
    let f_var = a.mk_fvar(0, bbb);
    let ops = [
        ProofOp::RefThm(soundness_thm_hash),
        ProofOp::RefThm(switch_thm_hash),
        ProofOp::Refl(id_b),
        ProofOp::DeductAntisym(0, 2),
        ProofOp::DeductAntisym(1, 2),
        ProofOp::Refl(f_var),
        ProofOp::MkComb(5, 3),
        ProofOp::MkComb(6, 4),
        ProofOp::Abs { fvar_id: 0, ty: bbb, thm: 7 },
    ];
    encode_holb(&a, &ops)
}

fn check_axioms(mask: u32) -> Result<(), CoreError> { let bad = mask & !ALLOWED_FOUNDATIONAL_AXIOMS; if bad == 0 { Ok(()) } else { Err(CoreError::ForbiddenAxiomMask(bad)) } }
fn is_bvar(a: &HolArena, t: TermId, idx: u32, ty: TypeId) -> bool { matches!(a.terms.get(t), Ok(TermKind::BVar(i, bt)) if *i == idx && *bt == ty) }
fn is_prim_true(a: &HolArena, t: TermId) -> bool { let b = a.ty_bool(); matches!(a.dest_eq(t), Ok((ty, l, r)) if l == r && a.dest_fun(ty) == Ok((b, b)) && matches!(a.terms.get(l), Ok(TermKind::Abs(at, bd)) if *at == b && is_bvar(a, *bd, 0, b))) }
fn is_true_term(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> bool { is_prim_true(a, t) || matches!(a.terms.get(t), Ok(TermKind::Const(c, args)) if args.is_empty() && a.const_arity(*c) == Some(0) && defs.get(c).is_some_and(|&r| is_prim_true(a, r))) }
fn dest_app2_const(a: &HolArena, t: TermId) -> Option<(u32, TermId, TermId)> {
    let &TermKind::App(ap, q) = a.terms.get(t).ok()? else { return None };
    let &TermKind::App(ac, p) = a.terms.get(ap).ok()? else { return None };
    match a.terms.get(ac).ok()? { TermKind::Const(c, args) if args.is_empty() => Some((*c, p, q)), _ => None }
}
fn dest_app1_const0(a: &HolArena, t: TermId, expected_const: u32) -> Option<TermId> {
    let &TermKind::App(f, x) = a.terms.get(t).ok()? else { return None };
    matches!(a.terms.get(f).ok()?, TermKind::Const(c, args) if *c == expected_const && args.is_empty()).then_some(x)
}
fn is_encode_u32_bvar(a: &HolArena, t: TermId, idx: u32) -> bool {
    dest_app1_const0(a, t, CONST_ENCODE_I32_LE).is_some_and(|arg| is_bvar(a, arg, idx, a.ty_u32()))
}
fn is_forall_const(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32) -> bool {
    if a.const_arity(c) != Some(1) { return false; }
    let Some(&rhs) = defs.get(&c) else { return false };
    let Ok(&TermKind::Abs(pty, eq)) = a.terms.get(rhs) else { return false };
    let Ok((dom, cod)) = a.dest_fun(pty) else { return false };
    if cod != a.ty_bool() || !matches!(a.types.get(dom), Ok(TypeKind::Var(0))) { return false; }
    let Ok((eq_ty, l, r)) = a.dest_eq(eq) else { return false };
    eq_ty == pty && is_bvar(a, l, 0, pty) && matches!(a.terms.get(r), Ok(&TermKind::Abs(at, tr)) if at == dom && is_true_term(a, defs, tr))
}
fn dest_forall_u32(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<TermId> {
    let u32_ty = a.ty_u32();
    if let Ok((eq_ty, l, r)) = a.dest_eq(t) {
        if a.dest_fun(eq_ty) == Ok((u32_ty, a.ty_bool())) {
            if let (Ok(&TermKind::Abs(lt, body)), Ok(&TermKind::Abs(rt, tr))) = (a.terms.get(l), a.terms.get(r)) {
                if lt == u32_ty && rt == u32_ty && is_true_term(a, defs, tr) { return Some(body); }
            }
        }
    }
    let &TermKind::App(f, pred) = a.terms.get(t).ok()? else { return None };
    let TermKind::Const(c, args) = a.terms.get(f).ok()? else { return None };
    if args.as_slice() != [u32_ty] || !is_forall_const(a, defs, *c) { return None; }
    match a.terms.get(pred).ok()? { &TermKind::Abs(at, body) if at == u32_ty => Some(body), _ => None }
}
fn dest_conj_under_binder(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<(TermId, TermId, u32)> {
    dest_app2_const(a, t)
        .and_then(|(c, p, q)| is_conj_const(a, defs, c).then_some((p, q, 0)))
        .or_else(|| dest_prim_and(a, defs, t).map(|(p, q)| (p, q, 1)))
}
fn dest_bridge_eval_ok(a: &HolArena, t: TermId, bvar_idx: u32) -> Option<(Hash, u64)> {
    let (ty, l, r) = a.dest_eq(t).ok()?;
    if ty != a.ty_outcome() { return None; }
    let (h, inp, f) = dest_eval_wasm(a, l)?;
    (f > 0 && is_encode_u32_bvar(a, inp, bvar_idx) && dest_app1_const0(a, r, CONST_OUTCOME_OK_I32).is_some()).then_some((h, f))
}
fn dest_univ_resource_bound(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<(Hash, u64)> {
    let u32_ty = a.ty_u32();
    if let Ok((eq_ty, l, r)) = a.dest_eq(t) {
        if a.dest_fun(eq_ty) == Ok((u32_ty, a.ty_outcome())) {
            if let (Ok(&TermKind::Abs(lt, lb)), Ok(&TermKind::Abs(rt, rb))) = (a.terms.get(l), a.terms.get(r)) {
                if lt == u32_ty && rt == u32_ty {
                    let (h, inp, f) = dest_eval_wasm(a, lb)?;
                    if f > 0 && is_encode_u32_bvar(a, inp, 0) && dest_app1_const0(a, rb, CONST_OUTCOME_OK_I32).is_some() {
                        return Some((h, f));
                    }
                }
            }
        }
    }
    let body = dest_forall_u32(a, defs, t)?;
    let (eq_tm, shift) = match dest_conj_under_binder(a, defs, body) {
        Some((p, q, shift)) => {
            let (ty, l, _) = a.dest_eq(p).ok()?;
            if ty != a.ty_outcome() || dest_app1_const0(a, q, CONST_WASM_IS_OK) != Some(l) { return None; }
            (p, shift)
        }
        None => (body, 0),
    };
    dest_bridge_eval_ok(a, eq_tm, shift)
}
fn dest_univ_productive_equiv(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<(Hash, u64, Hash, u64)> {
    let body = dest_forall_u32(a, defs, t)?;
    let (eq_tm, ok_tm, shift) = dest_conj_under_binder(a, defs, body)?;
    let (ty, l, r) = a.dest_eq(eq_tm).ok()?;
    if ty != a.ty_outcome() || l == r { return None; }
    let ((hl, il, fl), (hr, ir, fr)) = (dest_eval_wasm(a, l)?, dest_eval_wasm(a, r)?);
    if il != ir || !is_encode_u32_bvar(a, il, shift) || fl == 0 || fr == 0 { return None; }
    let ok_arg = dest_app1_const0(a, ok_tm, CONST_WASM_IS_OK)
        .or_else(|| dest_conj_under_binder(a, defs, ok_tm).and_then(|(p, _, s2)| (s2 == 0).then(|| dest_app1_const0(a, p, CONST_WASM_IS_OK)).flatten()))?;
    (ok_arg == l || ok_arg == r).then_some((hl, fl, hr, fr))
}
fn dest_prim_and(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<(TermId, TermId)> {
    let ((ty, l, r), b) = (a.dest_eq(t).ok()?, a.ty_bool());
    let (bbb, cod) = a.dest_fun(ty).ok()?;
    if cod != b || a.dest_fun(bbb).ok().and_then(|(d, c)| (d == b).then(|| a.dest_fun(c).ok()).flatten()) != Some((b, b)) { return None; }
    let (&TermKind::Abs(lt, lb), &TermKind::Abs(rt, rb)) = (a.terms.get(l).ok()?, a.terms.get(r).ok()?) else { return None };
    let (&TermKind::App(l1, q), &TermKind::App(r1, t2)) = (a.terms.get(lb).ok()?, a.terms.get(rb).ok()?) else { return None };
    let (&TermKind::App(lf, p), &TermKind::App(rf, t1)) = (a.terms.get(l1).ok()?, a.terms.get(r1).ok()?) else { return None };
    (lt == bbb && rt == bbb && is_bvar(a, lf, 0, bbb) && is_bvar(a, rf, 0, bbb) && t1 == t2 && is_true_term(a, defs, t1)).then_some((p, q))
}
fn dest_bool_binop(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32) -> Option<TermId> {
    let (b, &TermKind::Abs(t1, b1)) = (a.ty_bool(), a.terms.get(*defs.get(&c)?).ok()?) else { return None };
    match a.terms.get(b1).ok()? { &TermKind::Abs(t2, b2) if t1 == b && t2 == b => Some(b2), _ => None }
}
fn is_conj_const(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32) -> bool { let b = a.ty_bool(); a.const_arity(c) == Some(0) && dest_bool_binop(a, defs, c).and_then(|bd| dest_prim_and(a, defs, bd)).is_some_and(|(p, q)| is_bvar(a, p, 2, b) && is_bvar(a, q, 1, b)) }
fn is_imp_const(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32) -> bool {
    let b = a.ty_bool();
    a.const_arity(c) == Some(0) && dest_bool_binop(a, defs, c).is_some_and(|bd| matches!(a.dest_eq(bd), Ok((et, l, r)) if et == b && is_bvar(a, r, 1, b) && matches!(dest_app2_const(a, l), Some((ac, p, q)) if is_conj_const(a, defs, ac) && is_bvar(a, p, 1, b) && is_bvar(a, q, 0, b))))
}
fn dest_conj(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<(TermId, TermId)> {
    dest_app2_const(a, t).and_then(|(c, p, q)| is_conj_const(a, defs, c).then_some((p, q))).or_else(|| dest_prim_and(a, defs, t).filter(|&(p, q)| a.terms.bvar_depth(p) == 0 && a.terms.bvar_depth(q) == 0))
}
fn visit_conjuncts(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, mut f: impl FnMut(TermId) -> bool) -> bool {
    let Some((p, q)) = dest_conj(a, defs, t) else { return f(t); };
    let mut st = vec![q, p];
    while let Some(cur) = st.pop() { if let Some((x, y)) = dest_conj(a, defs, cur) { st.push(y); st.push(x); } else if !f(cur) { return false; } }
    true
}
fn dest_eval_wasm(a: &HolArena, t: TermId) -> Option<(Hash, TermId, u64)> {
    let &TermKind::App(a2, ft) = a.terms.get(t).ok()? else { return None };
    let (CONST_EVAL_WASM, ht, inp) = dest_app2_const(a, a2)? else { return None };
    match (a.terms.get(ht).ok()?, a.terms.get(ft).ok()?) { (&TermKind::HashLit(h), &TermKind::U64Lit(f)) => Some((h, inp, f)), _ => None }
}
fn dest_eval_eq(a: &HolArena, t: TermId) -> Option<(Hash, TermId, u64, VmOutcome)> {
    let (ty, l, r) = a.dest_eq(t).ok()?;
    match ((ty == a.ty_outcome()).then(|| dest_eval_wasm(a, l)).flatten()?, a.terms.get(r).ok()?) { ((h, inp, f), &TermKind::OutcomeLit(o)) => Some((h, inp, f, o)), _ => None }
}
fn app_head_arg0(a: &HolArena, mut t: TermId) -> Option<(u32, TermId)> {
    let mut a0 = None; while let Ok(&TermKind::App(f, x)) = a.terms.get(t) { a0 = Some(x); t = f; }
    match (a.terms.get(t), a0) { (Ok(TermKind::Const(c, args)), Some(x)) if args.is_empty() => Some((*c, x)), _ => None }
}
fn match_template(a: &HolArena, tmpl: TermId, conc: TermId, depth: u16, budget: &mut usize, env: &mut Vec<(u32, TypeId, TermId)>) -> bool {
    if depth > MAX_AST_DEPTH || *budget == 0 { return false; }
    *budget -= 1;
    if !a.terms.has_fvar(tmpl) { return tmpl == conc; }
    match a.terms.get(tmpl) {
        Ok(&TermKind::FVar(id, ty)) => a.terms.bvar_depth(conc) == 0 && !a.terms.has_fvar(conc) && a.type_of(conc) == Ok(ty)
            && if let Some(&(_, _, prev)) = env.iter().find(|&&(k, t, _)| k == id && t == ty) { prev == conc } else { env.push((id, ty, conc)); true },
        Ok(&TermKind::App(tf, ta)) => matches!(a.terms.get(conc), Ok(&TermKind::App(cf, ca)) if match_template(a, tf, cf, depth + 1, budget, env) && match_template(a, ta, ca, depth + 1, budget, env)),
        Ok(&TermKind::Abs(tty, tb)) => matches!(a.terms.get(conc), Ok(&TermKind::Abs(cty, cb)) if tty == cty && match_template(a, tb, cb, depth + 1, budget, env)),
        _ => false,
    }
}
fn spec_matches_module(a: &HolArena, defs: &FxMap<u32, TermId>, spec_concl: TermId, conc: TermId, m: Hash, allow_zero_reject: bool) -> bool {
    if matches!(a.dest_eq(conc), Ok((_, l, r)) if l == r) { return false; }
    let Ok((_, sl, sr)) = a.dest_eq(spec_concl) else { return false };
    if let Ok(TermKind::Const(sc, args)) = a.terms.get(sl) {
        if args.is_empty() && *sc != CONST_EQ && sl != sr {
            let mut saw = false;
            return visit_conjuncts(a, defs, conc, |c| {
                if app_head_arg0(a, c).is_some_and(|(hc, a0)| hc == *sc && matches!(a.terms.get(a0), Ok(TermKind::HashLit(h)) if *h == m)) { saw = true; true }
                else { allow_zero_reject && matches!(dest_eval_eq(a, c), Some((h, _, _, VmOutcome::Ok(Some(Val::I32(0))))) if h == m) }
            }) && saw;
        }
    }
    if let Some((ic, tt, tmpl)) = dest_app2_const(a, sl) {
        if tmpl == sr && is_imp_const(a, defs, ic) && is_true_term(a, defs, tt) && a.contains_fvar(tmpl, 0, a.ty_hash()) && !matches!(a.dest_eq(tmpl), Ok((_, l, r)) if l == r) {
            let (mut env, mut budget) = (Vec::new(), 100_000usize);
            return match_template(a, tmpl, conc, 0, &mut budget, &mut env) && env.iter().any(|&(id, ty, t)| id == 0 && ty == a.ty_hash() && matches!(a.terms.get(t), Ok(TermKind::HashLit(h)) if *h == m));
        }
    }
    false
}

fn unwind_apps(a: &HolArena, mut t: TermId, max_args: usize) -> Option<(TermId, Vec<TermId>)> {
    let mut rev = Vec::new();
    while let Ok(&TermKind::App(f, x)) = a.terms.get(t) {
        if rev.len() >= max_args { return None; }
        rev.push(x);
        t = f;
    }
    rev.reverse();
    Some((t, rev))
}
fn strip_abs_n(a: &HolArena, mut t: TermId, n: usize) -> Option<(Vec<TypeId>, TermId)> {
    let mut tys = Vec::with_capacity(n);
    for _ in 0..n {
        let &TermKind::Abs(ty, body) = a.terms.get(t).ok()? else { return None };
        tys.push(ty);
        t = body;
    }
    Some((tys, t))
}
fn dest_forall_ty(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, expected_ty: TypeId) -> Option<TermId> {
    if let Ok((eq_ty, l, r)) = a.dest_eq(t) {
        if a.dest_fun(eq_ty) == Ok((expected_ty, a.ty_bool())) {
            if let (Ok(&TermKind::Abs(lt, body)), Ok(&TermKind::Abs(rt, tr))) = (a.terms.get(l), a.terms.get(r)) {
                if lt == expected_ty && rt == expected_ty && is_true_term(a, defs, tr) { return Some(body); }
            }
        }
    }
    let &TermKind::App(f, pred) = a.terms.get(t).ok()? else { return None };
    let TermKind::Const(c, args) = a.terms.get(f).ok()? else { return None };
    if args.as_slice() != [expected_ty] || !is_forall_const(a, defs, *c) { return None; }
    match a.terms.get(pred).ok()? { &TermKind::Abs(at, body) if at == expected_ty => Some(body), _ => None }
}
fn dest_imp_const_only(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<(TermId, TermId)> {
    dest_app2_const(a, t).and_then(|(c, p, q)| is_imp_const(a, defs, c).then_some((p, q)))
}
fn is_exists_const(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32) -> bool {
    if a.const_arity(c) != Some(1) { return false; }
    let Some(&rhs) = defs.get(&c) else { return false };
    let b = a.ty_bool();
    let Ok(&TermKind::Abs(pty, all_q)) = a.terms.get(rhs) else { return false };
    let Ok((dom, cod)) = a.dest_fun(pty) else { return false };
    if cod != b || !matches!(a.types.get(dom), Ok(TypeKind::Var(0))) { return false; }
    let Some(outer) = dest_forall_ty(a, defs, all_q, b) else { return false };
    let Some((all_x, q0)) = dest_imp_const_only(a, defs, outer) else { return false };
    if !is_bvar(a, q0, 0, b) { return false; }
    let Some(inner) = dest_forall_ty(a, defs, all_x, dom) else { return false };
    let Some((px, q1)) = dest_imp_const_only(a, defs, inner) else { return false };
    if !is_bvar(a, q1, 1, b) { return false; }
    matches!(a.terms.get(px), Ok(&TermKind::App(pf, x0)) if is_bvar(a, pf, 2, pty) && is_bvar(a, x0, 0, dom))
}
fn dest_exists_any(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId) -> Option<(TypeId, TermId)> {
    let &TermKind::App(f, pred) = a.terms.get(t).ok()? else { return None };
    let TermKind::Const(c, args) = a.terms.get(f).ok()? else { return None };
    let [dom_ty] = args.as_slice() else { return None };
    if !is_exists_const(a, defs, *c) { return None; }
    match a.terms.get(pred).ok()? { &TermKind::Abs(at, body) if at == *dom_ty => Some((*dom_ty, body)), _ => None }
}
fn dest_exists_ty(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, expected_ty: TypeId) -> Option<TermId> {
    dest_exists_any(a, defs, t).and_then(|(ty, body)| (ty == expected_ty).then_some(body))
}
fn term_mentions_bvar(a: &HolArena, t: TermId, target_idx: u32, depth: u16) -> bool {
    if depth > MAX_AST_DEPTH || a.terms.bvar_depth(t) <= target_idx { return false; }
    match a.terms.get(t) {
        Ok(&TermKind::BVar(i, _)) => i == target_idx,
        Ok(&TermKind::App(f, x)) => term_mentions_bvar(a, f, target_idx, depth + 1) || term_mentions_bvar(a, x, target_idx, depth + 1),
        Ok(&TermKind::Abs(_, b)) => term_mentions_bvar(a, b, target_idx.saturating_add(1), depth + 1),
        _ => false,
    }
}
fn dest_eval_wasm_terms(a: &HolArena, t: TermId) -> Option<(TermId, TermId, TermId)> {
    let &TermKind::App(a2, ft) = a.terms.get(t).ok()? else { return None };
    let (CONST_EVAL_WASM, ht, inp) = dest_app2_const(a, a2)? else { return None };
    Some((ht, inp, ft))
}
fn is_valid_pack_input(a: &HolArena, defs: &FxMap<u32, TermId>, inp: TermId) -> bool {
    let Some((c_pack, _, _)) = dest_app2_const(a, inp) else { return true };
    let Some(&rhs) = defs.get(&c_pack) else { return true };
    let Some((tys, body)) = strip_abs_n(a, rhs, 2) else { return true };
    if tys.as_slice() != [a.ty_bytes(), a.ty_bytes()] { return true; }
    term_mentions_bvar(a, body, 1, 0) && term_mentions_bvar(a, body, 0, 0)
}
fn is_accept_eq_expr(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, k_tm: TermId, pi_idx: u32, phi_idx: u32, f_tm: TermId) -> bool {
    let (eq_tm, ok_opt) = match dest_conj_under_binder(a, defs, t) {
        Some((p, q, 0)) => (p, Some(q)),
        _ => (t, None),
    };
    let Ok((ty, l, r)) = a.dest_eq(eq_tm) else { return false };
    if ty != a.ty_outcome() || !matches!(a.terms.get(r), Ok(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))))) { return false; }
    let Some((ht, inp, ft)) = dest_eval_wasm_terms(a, l) else { return false };
    if ht != k_tm || ft != f_tm { return false; }
    if !term_mentions_bvar(a, inp, pi_idx, 0) || !term_mentions_bvar(a, inp, phi_idx, 0) || !is_valid_pack_input(a, defs, inp) { return false; }
    ok_opt.is_none_or(|q| dest_app1_const0(a, q, CONST_WASM_IS_OK) == Some(l))
}
fn is_detvm_accepts_const(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32) -> bool {
    if a.const_arity(c) != Some(0) { return false; }
    let Some(&rhs) = defs.get(&c) else { return false };
    let Some((tys, body)) = strip_abs_n(a, rhs, 4) else { return false };
    if tys.as_slice() != [a.ty_hash(), a.ty_bytes(), a.ty_bytes(), a.ty_u64()] { return false; }
    let (eq_tm, ok_opt) = match dest_conj_under_binder(a, defs, body) {
        Some((p, q, 0)) => (p, Some(q)),
        _ => (body, None),
    };
    let Ok((ty, l, r)) = a.dest_eq(eq_tm) else { return false };
    if ty != a.ty_outcome() || !matches!(a.terms.get(r), Ok(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))))) { return false; }
    let Some((ht, inp, ft)) = dest_eval_wasm_terms(a, l) else { return false };
    is_bvar(a, ht, 3, a.ty_hash())
        && is_bvar(a, ft, 0, a.ty_u64())
        && term_mentions_bvar(a, inp, 2, 0)
        && term_mentions_bvar(a, inp, 1, 0)
        && is_valid_pack_input(a, defs, inp)
        && ok_opt.is_none_or(|q| dest_app1_const0(a, q, CONST_WASM_IS_OK) == Some(l))
}
fn is_detvm_accepts_app(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, k_tm: TermId, pi_tm: TermId, phi_tm: TermId, f_tm: TermId) -> bool {
    if let Some((head, args)) = unwind_apps(a, t, 5) {
        if let Ok(TermKind::Const(c, ty_args)) = a.terms.get(head) {
            if ty_args.is_empty() && args.as_slice() == [k_tm, pi_tm, phi_tm, f_tm] && is_detvm_accepts_const(a, defs, *c) {
                return true;
            }
        }
    }
    if let (Ok(&TermKind::BVar(pi_idx, pt)), Ok(&TermKind::BVar(phi_idx, pht))) = (a.terms.get(pi_tm), a.terms.get(phi_tm)) {
        if pt == a.ty_bytes() && pht == a.ty_bytes() {
            return is_accept_eq_expr(a, defs, t, k_tm, pi_idx, phi_idx, f_tm);
        }
    }
    false
}
fn count_non_trivial_conjuncts_under(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, dom_ty: TypeId, pred_ty: TypeId) -> Option<usize> {
    let mut st = vec![t];
    let mut count = 0usize;
    while let Some(cur) = st.pop() {
        if count > 256 { return Some(count); }
        if let Some((p, q, 0)) = dest_conj_under_binder(a, defs, cur) {
            st.push(q);
            st.push(p);
        } else {
            if is_true_term(a, defs, cur) { return None; }
            if dest_forall_ty(a, defs, cur, dom_ty).is_some_and(|body| matches!(a.terms.get(body), Ok(&TermKind::App(pf, x)) if is_bvar(a, pf, 1, pred_ty) && is_bvar(a, x, 0, dom_ty))) {
                return None;
            }
            count += 1;
        }
    }
    Some(count)
}
fn is_inductive_pred_over_ty(a: &HolArena, defs: &FxMap<u32, TermId>, c_pred: u32, dom_ty: TypeId) -> bool {
    if a.const_arity(c_pred) != Some(0) { return false; }
    let Some(&rhs) = defs.get(&c_pred) else { return false };
    let b = a.ty_bool();
    let Ok(&TermKind::Abs(at, all_p)) = a.terms.get(rhs) else { return false };
    if at != dom_ty { return false; }
    let Some(pred_ty) = a.types.lookup(&TypeKind::App(crate::hol::TY_FUN, vec![dom_ty, b])) else { return false };
    let Some(imp_tm) = dest_forall_ty(a, defs, all_p, pred_ty) else { return false };
    let Some((closed_tm, p_x)) = dest_imp_const_only(a, defs, imp_tm) else { return false };
    if !matches!(a.terms.get(p_x), Ok(&TermKind::App(pf, x)) if is_bvar(a, pf, 0, pred_ty) && is_bvar(a, x, 1, dom_ty)) { return false; }
    let rules_body = match a.terms.get(closed_tm) {
        Ok(&TermKind::App(cf, arg)) if is_bvar(a, arg, 0, pred_ty) => match a.terms.get(cf) {
            Ok(TermKind::Const(cc, args)) if args.is_empty() && a.const_arity(*cc) == Some(0) => {
                let Some(&crhs) = defs.get(cc) else { return false };
                match a.terms.get(crhs) {
                    Ok(&TermKind::Abs(cty, body)) if cty == pred_ty => body,
                    _ => return false,
                }
            }
            _ => return false,
        },
        _ => closed_tm,
    };
    count_non_trivial_conjuncts_under(a, defs, rules_body, dom_ty, pred_ty).is_some_and(|n| n >= 10)
}
fn is_inductive_prov_const(a: &HolArena, defs: &FxMap<u32, TermId>, c_prov: u32) -> bool {
    let tb = a.ty_bytes();
    if is_inductive_pred_over_ty(a, defs, c_prov, tb) { return true; }
    if a.const_arity(c_prov) != Some(0) { return false; }
    let Some(&rhs) = defs.get(&c_prov) else { return false };
    let Ok(&TermKind::Abs(at, ex_tm)) = a.terms.get(rhs) else { return false };
    if at != tb { return false; }
    let Some((deriv_ty, body)) = dest_exists_any(a, defs, ex_tm) else { return false };
    let Some((p_d, eq_phi, 0)) = dest_conj_under_binder(a, defs, body) else { return false };
    let Ok(&TermKind::App(pf, d_arg)) = a.terms.get(p_d) else { return false };
    if !is_bvar(a, d_arg, 0, deriv_ty) { return false; }
    let Ok(TermKind::Const(c_deriv, dargs)) = a.terms.get(pf) else { return false };
    if !dargs.is_empty() || !is_inductive_pred_over_ty(a, defs, *c_deriv, deriv_ty) { return false; }
    let Ok((eq_ty, l, r)) = a.dest_eq(eq_phi) else { return false };
    eq_ty == tb && ((is_bvar(a, r, 1, tb) && term_mentions_bvar(a, l, 0, 0)) || (is_bvar(a, l, 1, tb) && term_mentions_bvar(a, r, 0, 0)))
}
fn is_checker_sound_clause(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, checker_hash: Hash) -> bool {
    let (tb, tu64) = (a.ty_bytes(), a.ty_u64());
    let (body, expect_k_bvar) = if let Ok(&TermKind::App(f, arg)) = a.terms.get(t) {
        if let (Ok(TermKind::Const(c, args)), Ok(&TermKind::HashLit(h))) = (a.terms.get(f), a.terms.get(arg)) {
            if args.is_empty() && h == checker_hash && a.const_arity(*c) == Some(0) {
                let Some(&rhs) = defs.get(c) else { return false };
                match a.terms.get(rhs) {
                    Ok(&TermKind::Abs(kt, b)) if kt == a.ty_hash() => (b, true),
                    _ => return false,
                }
            } else {
                (t, false)
            }
        } else {
            (t, false)
        }
    } else {
        (t, false)
    };
    let Some(b1) = dest_forall_ty(a, defs, body, tb) else { return false };
    let Some(b2) = dest_forall_ty(a, defs, b1, tb) else { return false };
    let Some(imp_tm) = dest_forall_ty(a, defs, b2, tu64) else { return false };
    let Some((acc, prov_app)) = dest_imp_const_only(a, defs, imp_tm) else { return false };
    let Ok(&TermKind::App(pf, phi_arg)) = a.terms.get(prov_app) else { return false };
    if !is_bvar(a, phi_arg, 1, tb) { return false; }
    let Ok(TermKind::Const(c_prov, pargs)) = a.terms.get(pf) else { return false };
    if !pargs.is_empty() || !is_inductive_prov_const(a, defs, *c_prov) { return false; }
    let Some(k_tm) = (if expect_k_bvar {
        a.terms.get(acc).ok().and_then(|_| {
            unwind_apps(a, acc, 5).and_then(|(_, xs)| xs.first().copied()).filter(|&x| is_bvar(a, x, 3, a.ty_hash()))
        })
    } else {
        unwind_apps(a, acc, 5).and_then(|(_, xs)| xs.first().copied()).filter(|&x| matches!(a.terms.get(x), Ok(TermKind::HashLit(h)) if *h == checker_hash))
    }) else { return false };
    let Some((_, acc_args)) = unwind_apps(a, acc, 5) else { return false };
    let [_, pi_tm, phi_tm, f_tm] = acc_args.as_slice() else { return false };
    is_bvar(a, *pi_tm, 2, tb) && is_bvar(a, *phi_tm, 1, tb) && is_bvar(a, *f_tm, 0, tu64)
        && is_detvm_accepts_app(a, defs, acc, k_tm, *pi_tm, *phi_tm, *f_tm)
}
fn is_checker_simulates_clause(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, checker_hash: Hash, parent_hash: Hash) -> bool {
    let (tb, tu64) = (a.ty_bytes(), a.ty_u64());
    let (body, expect_k_bvar) = if let Some((c, a0, a1)) = dest_app2_const(a, t) {
        if matches!((a.terms.get(a0), a.terms.get(a1)), (Ok(TermKind::HashLit(h0)), Ok(TermKind::HashLit(h1))) if *h0 == checker_hash && *h1 == parent_hash) && a.const_arity(c) == Some(0) {
            let Some(&rhs) = defs.get(&c) else { return false };
            let Some((tys, b)) = strip_abs_n(a, rhs, 2) else { return false };
            if tys.as_slice() != [a.ty_hash(), a.ty_hash()] { return false; }
            (b, true)
        } else {
            (t, false)
        }
    } else {
        (t, false)
    };
    let Some(b1) = dest_forall_ty(a, defs, body, tb) else { return false };
    let Some(b2) = dest_forall_ty(a, defs, b1, tb) else { return false };
    let Some(imp_tm) = dest_forall_ty(a, defs, b2, tu64) else { return false };
    let Some((acc_new, ex1)) = dest_imp_const_only(a, defs, imp_tm) else { return false };
    let Some(ex2) = dest_exists_ty(a, defs, ex1, tb) else { return false };
    let Some(acc_old) = dest_exists_ty(a, defs, ex2, tu64) else { return false };

    let Some((_, na)) = unwind_apps(a, acc_new, 5) else { return false };
    let [kn, pi_tm, phi_tm, f_tm] = na.as_slice() else { return false };
    let kn_ok = if expect_k_bvar { is_bvar(a, *kn, 4, a.ty_hash()) } else { matches!(a.terms.get(*kn), Ok(TermKind::HashLit(h)) if *h == checker_hash) };
    if !kn_ok || !is_bvar(a, *pi_tm, 2, tb) || !is_bvar(a, *phi_tm, 1, tb) || !is_bvar(a, *f_tm, 0, tu64)
        || !is_detvm_accepts_app(a, defs, acc_new, *kn, *pi_tm, *phi_tm, *f_tm) { return false; }

    let Some((_, oa)) = unwind_apps(a, acc_old, 5) else { return false };
    let [ko, pi0_tm, phi0_tm, f0_tm] = oa.as_slice() else { return false };
    let ko_ok = if expect_k_bvar { is_bvar(a, *ko, 5, a.ty_hash()) } else { matches!(a.terms.get(*ko), Ok(TermKind::HashLit(h)) if *h == parent_hash) };
    ko_ok && is_bvar(a, *pi0_tm, 1, tb) && is_bvar(a, *phi0_tm, 3, tb) && is_bvar(a, *f0_tm, 0, tu64)
        && is_detvm_accepts_app(a, defs, acc_old, *ko, *pi0_tm, *phi0_tm, *f0_tm)
}
fn dest_byte_refines_spec(a: &HolArena, defs: &FxMap<u32, TermId>, t: TermId, checker_hash: Hash, parent_hash: Option<Hash>) -> Option<TermId> {
    let (tb, tu64, th) = (a.ty_bytes(), a.ty_u64(), a.ty_hash());
    let (head, args) = unwind_apps(a, t, 4)?;
    let TermKind::Const(c, ty_args) = a.terms.get(head).ok()? else { return None };
    if !ty_args.is_empty() || a.const_arity(*c) != Some(0) { return None; }
    let &rhs = defs.get(c)?;
    match parent_hash {
        None => {
            let [k_arg, spec_tm] = args.as_slice() else { return None };
            if !matches!(a.terms.get(*k_arg), Ok(TermKind::HashLit(h)) if *h == checker_hash) { return None; }
            let (tys, body) = strip_abs_n(a, rhs, 2)?;
            if tys.first().copied() != Some(th) { return None; }
            let spec_ty = *tys.get(1)?;
            let b1 = dest_forall_ty(a, defs, body, tb)?;
            let b2 = dest_forall_ty(a, defs, b1, tb)?;
            let imp_tm = dest_forall_ty(a, defs, b2, tu64)?;
            let (acc, sp_app) = dest_imp_const_only(a, defs, imp_tm)?;
            let (_, acc_args) = unwind_apps(a, acc, 5)?;
            let [kt, pit, phit, ft] = acc_args.as_slice() else { return None };
            if !is_bvar(a, *kt, 4, th) || !is_bvar(a, *pit, 2, tb) || !is_bvar(a, *phit, 1, tb) || !is_bvar(a, *ft, 0, tu64)
                || !is_detvm_accepts_app(a, defs, acc, *kt, *pit, *phit, *ft) { return None; }
            let &TermKind::App(s1, phi_s) = a.terms.get(sp_app).ok()? else { return None };
            let &TermKind::App(sf, pi_s) = a.terms.get(s1).ok()? else { return None };
            (is_bvar(a, sf, 3, spec_ty) && is_bvar(a, pi_s, 2, tb) && is_bvar(a, phi_s, 1, tb)).then_some(*spec_tm)
        }
        Some(ph) => {
            let [kn_arg, ko_arg, spec_tm] = args.as_slice() else { return None };
            if !matches!((a.terms.get(*kn_arg), a.terms.get(*ko_arg)), (Ok(TermKind::HashLit(h1)), Ok(TermKind::HashLit(h2))) if *h1 == checker_hash && *h2 == ph) { return None; }
            let (tys, body) = strip_abs_n(a, rhs, 3)?;
            if tys.first().copied() != Some(th) || tys.get(1).copied() != Some(th) { return None; }
            let spec_ty = *tys.get(2)?;
            let (lhs_c, rhs_c, 0) = dest_conj_under_binder(a, defs, body)? else { return None };
            // Left: forall pi phi f. accepts(kn=5, pi=2, phi=1, f=0) ==> spec(3) pi(2) phi(1)
            let lb1 = dest_forall_ty(a, defs, lhs_c, tb)?;
            let lb2 = dest_forall_ty(a, defs, lb1, tb)?;
            let limp = dest_forall_ty(a, defs, lb2, tu64)?;
            let (lacc, lsp) = dest_imp_const_only(a, defs, limp)?;
            let (_, la) = unwind_apps(a, lacc, 5)?;
            let [lkn, lpi, lphi, lf] = la.as_slice() else { return None };
            if !is_bvar(a, *lkn, 5, th) || !is_bvar(a, *lpi, 2, tb) || !is_bvar(a, *lphi, 1, tb) || !is_bvar(a, *lf, 0, tu64)
                || !is_detvm_accepts_app(a, defs, lacc, *lkn, *lpi, *lphi, *lf) { return None; }
            let &TermKind::App(ls1, lphi_s) = a.terms.get(lsp).ok()? else { return None };
            let &TermKind::App(lsf, lpi_s) = a.terms.get(ls1).ok()? else { return None };
            if !is_bvar(a, lsf, 3, spec_ty) || !is_bvar(a, lpi_s, 2, tb) || !is_bvar(a, lphi_s, 1, tb) { return None; }
            // Right: forall pi phi. spec(2) pi(1) phi(0) ==> exists pi0 f0. accepts(ko=5, pi0=1, phi=2, f0=0)
            let rb1 = dest_forall_ty(a, defs, rhs_c, tb)?;
            let rimp = dest_forall_ty(a, defs, rb1, tb)?;
            let (rsp, rex1) = dest_imp_const_only(a, defs, rimp)?;
            let &TermKind::App(rs1, rphi_s) = a.terms.get(rsp).ok()? else { return None };
            let &TermKind::App(rsf, rpi_s) = a.terms.get(rs1).ok()? else { return None };
            if !is_bvar(a, rsf, 2, spec_ty) || !is_bvar(a, rpi_s, 1, tb) || !is_bvar(a, rphi_s, 0, tb) { return None; }
            let rex2 = dest_exists_ty(a, defs, rex1, tb)?;
            let racc = dest_exists_ty(a, defs, rex2, tu64)?;
            let (_, ra) = unwind_apps(a, racc, 5)?;
            let [rko, rpi0, rphi0, rf0] = ra.as_slice() else { return None };
            (is_bvar(a, *rko, 5, th) && is_bvar(a, *rpi0, 1, tb) && is_bvar(a, *rphi0, 2, tb) && is_bvar(a, *rf0, 0, tu64)
                && is_detvm_accepts_app(a, defs, racc, *rko, *rpi0, *rphi0, *rf0)).then_some(*spec_tm)
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SoundnessVerdict {
    Invalid,
    Unconditional,
    ConditionalBridge { has_reject: bool },
}
fn verify_soundness_thm(a: &HolArena, defs: &FxMap<u32, TermId>, thm: &Thm, checker_hash: Hash, parent_hash: Option<Hash>) -> SoundnessVerdict {
    if !thm.hyps.is_empty() || !thm.used_modules.contains(&checker_hash) { return SoundnessVerdict::Invalid; }
    if let Some(ph) = parent_hash { if !thm.used_modules.contains(&ph) { return SoundnessVerdict::Invalid; } }
    let (mut saw_direct, mut saw_accept, mut saw_reject, mut saw_oof) = (false, false, false, false);
    let mut conditional_spec: Option<TermId> = None;
    let mut witnesses: Vec<TermId> = Vec::new();
    visit_conjuncts(a, defs, thm.concl, |c| {
        if let Some((h, _, f, out)) = dest_eval_eq(a, c) {
            if h == checker_hash {
                if f > 0 && out == VmOutcome::Ok(Some(Val::I32(1))) { saw_accept = true; }
                if f > 0 && out == VmOutcome::Ok(Some(Val::I32(0))) { saw_reject = true; }
                if out == VmOutcome::Trap(Trap::OutOfFuel) { saw_oof = true; }
            }
        }
        let direct = match parent_hash {
            None => is_checker_sound_clause(a, defs, c, checker_hash),
            Some(ph) => is_checker_simulates_clause(a, defs, c, checker_hash, ph),
        };
        if direct {
            saw_direct = true;
        } else if let Some((prem, tgt)) = dest_imp_const_only(a, defs, c) {
            let tgt_ok = match parent_hash {
                None => is_checker_sound_clause(a, defs, tgt, checker_hash),
                Some(ph) => is_checker_simulates_clause(a, defs, tgt, checker_hash, ph),
            };
            if tgt_ok {
                if let Some(spec_tm) = dest_byte_refines_spec(a, defs, prem, checker_hash, parent_hash) {
                    conditional_spec = Some(spec_tm);
                }
            }
        }
        witnesses.push(c);
        true
    });
    if !saw_accept || !saw_oof { return SoundnessVerdict::Invalid; }
    if saw_direct { return SoundnessVerdict::Unconditional; }
    if let Some(spec_tm) = conditional_spec {
        let has_wit = witnesses.iter().any(|&w| {
            matches!(a.terms.get(w), Ok(&TermKind::App(s1, phi_w)) if matches!(a.terms.get(phi_w), Ok(TermKind::BytesLit(_)))
                && matches!(a.terms.get(s1), Ok(&TermKind::App(sf, pi_w)) if sf == spec_tm && matches!(a.terms.get(pi_w), Ok(TermKind::BytesLit(_)))))
        });
        if has_wit { return SoundnessVerdict::ConditionalBridge { has_reject: saw_reject }; }
    }
    SoundnessVerdict::Invalid
}
fn is_bit0_const(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32, nat_ty: TypeId, add_c: u32) -> bool {
    if a.const_arity(c) != Some(0) { return false; }
    let Some(&rhs) = defs.get(&c) else { return false };
    let Ok(&TermKind::Abs(ty, body)) = a.terms.get(rhs) else { return false };
    ty == nat_ty && matches!(dest_app2_const(a, body), Some((ac, l, r)) if ac == add_c && is_bvar(a, l, 0, nat_ty) && is_bvar(a, r, 0, nat_ty))
}
fn is_bit1_const(a: &HolArena, defs: &FxMap<u32, TermId>, c: u32, nat_ty: TypeId, add_c: u32, suc_c: u32) -> bool {
    if a.const_arity(c) != Some(0) { return false; }
    let Some(&rhs) = defs.get(&c) else { return false };
    let Ok(&TermKind::Abs(ty, body)) = a.terms.get(rhs) else { return false };
    ty == nat_ty && dest_app1_const0(a, body, suc_c)
        .and_then(|inner| dest_app2_const(a, inner))
        .is_some_and(|(ac, l, r)| ac == add_c && is_bvar(a, l, 0, nat_ty) && is_bvar(a, r, 0, nat_ty))
}
#[derive(Clone, Copy)]
struct NatOps { nat_ty: TypeId, zero_c: u32, add_c: u32, suc_c: u32 }
fn decode_nat_numeral(a: &HolArena, defs: &FxMap<u32, TermId>, ops: NatOps, t: TermId, depth: u8) -> Option<u64> {
    if depth > 64 { return None; }
    match a.terms.get(t).ok()? {
        TermKind::U64Lit(n) => Some(*n),
        TermKind::Const(c, args) if args.is_empty() && *c == ops.zero_c => Some(0),
        &TermKind::App(f, x) => {
            let TermKind::Const(fc, args) = a.terms.get(f).ok()? else { return None };
            if !args.is_empty() { return None; }
            if *fc == ops.suc_c {
                decode_nat_numeral(a, defs, ops, x, depth + 1)?.checked_add(1)
            } else if is_bit0_const(a, defs, *fc, ops.nat_ty, ops.add_c) {
                decode_nat_numeral(a, defs, ops, x, depth + 1)?.checked_mul(2)
            } else if is_bit1_const(a, defs, *fc, ops.nat_ty, ops.add_c, ops.suc_c) {
                decode_nat_numeral(a, defs, ops, x, depth + 1)?.checked_mul(2)?.checked_add(1)
            } else {
                None
            }
        }
        _ => None,
    }
}
fn verify_switch_thm(a: &HolArena, defs: &FxMap<u32, TermId>, thm: &Thm, checker_hash: Hash) -> bool {
    if !thm.hyps.is_empty() { return false; }
    let Some((head, args)) = unwind_apps(a, thm.concl, 18) else { return false };
    if args.len() != 17 { return false; }
    let Ok(TermKind::Const(c_sw, ty_args)) = a.terms.get(head) else { return false };
    if !ty_args.is_empty() || a.const_arity(*c_sw) != Some(0) { return false; }
    if !matches!(args.get(3).and_then(|&t| a.terms.get(t).ok()), Some(TermKind::HashLit(h)) if *h == checker_hash) { return false; }
    let Some(&rhs) = defs.get(c_sw) else { return false };
    let Some((tys, body)) = strip_abs_n(a, rhs, 17) else { return false };
    let (th, b) = (a.ty_hash(), a.ty_bool());
    let Some(&nat_ty) = tys.get(6) else { return false };
    if tys.get(0..6) != Some(&[th, th, th, th, th, th]) || tys.get(15..17) != Some(&[b, b]) || !tys.get(6..15).is_some_and(|s| s.iter().all(|&t| t == nat_ty)) {
        return false;
    }
    let mut conjs = Vec::new();
    let mut st = vec![body];
    while let Some(cur) = st.pop() {
        if conjs.len() > 64 { return false; }
        if let Some((p, q, 0)) = dest_conj_under_binder(a, defs, cur) { st.push(q); st.push(p); } else { conjs.push(cur); }
    }
    let saw_mig = conjs.iter().any(|&c| matches!(a.dest_eq(c), Ok((ty, l, r)) if ty == b && is_bvar(a, l, 1, b) && is_true_term(a, defs, r)));
    let Some((lt_c, zero_c)) = conjs.iter().find_map(|&c| {
        let (lc, zt, chk) = dest_app2_const(a, c)?;
        if !is_bvar(a, chk, 8, nat_ty) { return None; }
        match a.terms.get(zt).ok()? { TermKind::Const(zc, zs) if zs.is_empty() => Some((lc, *zc)), _ => None }
    }) else { return false };
    let Some((le_c, add_c)) = conjs.iter().find_map(|&c| {
        let (lec, sum, hor) = dest_app2_const(a, c)?;
        if !is_bvar(a, hor, 9, nat_ty) { return None; }
        let (ac, x8, x7) = dest_app2_const(a, sum)?;
        (is_bvar(a, x8, 8, nat_ty) && is_bvar(a, x7, 7, nat_ty)).then_some((lec, ac))
    }) else { return false };
    let has_bin = |op: u32, i: u32, j: u32| conjs.iter().any(|&c| matches!(dest_app2_const(a, c), Some((oc, l, r)) if oc == op && is_bvar(a, l, i, nat_ty) && is_bvar(a, r, j, nat_ty)));
    if !saw_mig || !has_bin(le_c, 2, 4) || !has_bin(lt_c, 4, 5) || !has_bin(le_c, 5, 3) || !has_bin(lt_c, 2, 3) {
        return false;
    }
    // Verify lt_c := \a b. le_c (suc_c a) b and le_c := \a b. exists d. add_c a d = b (blocks spoofed DefConst)
    let Some(&lt_rhs) = defs.get(&lt_c) else { return false };
    let Some((lt_tys, lt_body)) = strip_abs_n(a, lt_rhs, 2) else { return false };
    if lt_tys.as_slice() != [nat_ty, nat_ty] { return false; }
    let Some((lec2, sa, b0)) = dest_app2_const(a, lt_body) else { return false };
    if lec2 != le_c || !is_bvar(a, b0, 0, nat_ty) { return false; }
    let Ok(&TermKind::App(sc_tm, a1)) = a.terms.get(sa) else { return false };
    let Ok(TermKind::Const(suc_c, s_args)) = a.terms.get(sc_tm) else { return false };
    if !s_args.is_empty() || !is_bvar(a, a1, 1, nat_ty) { return false; }
    let Some(&le_rhs) = defs.get(&le_c) else { return false };
    let Some((le_tys, le_body)) = strip_abs_n(a, le_rhs, 2) else { return false };
    if le_tys.as_slice() != [nat_ty, nat_ty] { return false; }
    let Some(ex_body) = dest_exists_ty(a, defs, le_body, nat_ty) else { return false };
    let Ok((eq_ty, eq_l, eq_r)) = a.dest_eq(ex_body) else { return false };
    if eq_ty != nat_ty || !is_bvar(a, eq_r, 1, nat_ty)
        || !matches!(dest_app2_const(a, eq_l), Some((ac, a2, d0)) if ac == add_c && is_bvar(a, a2, 2, nat_ty) && is_bvar(a, d0, 0, nat_ty)) {
        return false;
    }
    // Decode and verify concrete strict dominance arguments
    let Some(&mig_arg) = args.get(15) else { return false };
    if !is_true_term(a, defs, mig_arg) { return false; }
    let ops = NatOps { nat_ty, zero_c, add_c, suc_c: *suc_c };
    let dec = |idx: usize| args.get(idx).and_then(|&t| decode_nat_numeral(a, defs, ops, t, 0));
    let (Some(hor), Some(chk), Some(app), Some(ilb), Some(cub), Some(iv), Some(cv)) =
        (dec(7), dec(8), dec(9), dec(11), dec(12), dec(13), dec(14)) else { return false };
    hor > 0 && chk > 0 && chk.checked_add(app).is_some_and(|s| s <= hor) && cv <= cub && cub < ilb && ilb <= iv
}

pub struct Core {
    cas: CasStore, kernel: Kernel, known_modules: FxSet<Hash>, entries: Vec<AdmitEntry>,
    checker_registry: Vec<RegisteredChecker>,
    approved_checker_bridges: FxSet<Hash>,
    by_thm: FxMap<Hash, Vec<usize>>, by_module: FxMap<Hash, Vec<usize>>, by_spec: FxMap<Hash, Vec<usize>>, by_dep_thm: FxMap<Hash, Vec<usize>>,
}

impl Core {
    fn from_empty(cas: CasStore, vm_mem_cfg: VmMemoryConfig, approved_checker_bridges: FxSet<Hash>) -> Self {
        let k0 = RegisteredChecker {
            checker_id: 0, checker_hash: [0u8; 32], soundness_thm_hash: [0u8; 32],
            switch_thm_hash: [0u8; 32], parent_checker_id: 0, registered_entry_id: 0,
            used_axioms: 0, transitive_modules: Vec::new(), conditional_bridge: false,
        };
        Self {
            cas, kernel: Kernel::with_mem_config(vm_mem_cfg), known_modules: FxSet::default(),
            entries: Vec::new(), checker_registry: vec![k0], approved_checker_bridges,
            by_thm: FxMap::default(), by_module: FxMap::default(), by_spec: FxMap::default(), by_dep_thm: FxMap::default(),
        }
    }
    fn bridge_set(hashes: &[Hash]) -> FxSet<Hash> {
        let mut s = FxSet::default();
        for &h in hashes { s.insert(h); }
        s
    }
    pub fn in_memory() -> Self { Self::from_empty(CasStore::in_memory(), VmMemoryConfig::default_4mib(), FxSet::default()) }
    pub fn with_max_mem_pages(max_mem_pages: u32) -> Self { Self::from_empty(CasStore::in_memory(), VmMemoryConfig::with_max_pages(max_mem_pages), FxSet::default()) }
    pub fn open(dir: &Path) -> Result<Self, CoreError> { Self::open_with_options(dir, DEFAULT_MAX_MEM_PAGES, &[]) }
    pub fn open_with_max_mem_pages(dir: &Path, max_mem_pages: u32) -> Result<Self, CoreError> { Self::open_with_options(dir, max_mem_pages, &[]) }
    pub fn open_with_checker_bridges(dir: &Path, approved_checker_bridges: &[Hash]) -> Result<Self, CoreError> { Self::open_with_options(dir, DEFAULT_MAX_MEM_PAGES, approved_checker_bridges) }
    pub fn open_with_options(dir: &Path, max_mem_pages: u32, approved_checker_bridges: &[Hash]) -> Result<Self, CoreError> { Self::replay_cas(CasStore::open(dir)?, VmMemoryConfig::with_max_pages(max_mem_pages), Self::bridge_set(approved_checker_bridges)) }
    pub fn replay(dir: &Path) -> Result<Self, CoreError> { Self::replay_with_options(dir, DEFAULT_MAX_MEM_PAGES, &[]) }
    pub fn replay_with_max_mem_pages(dir: &Path, max_mem_pages: u32) -> Result<Self, CoreError> { Self::replay_with_options(dir, max_mem_pages, &[]) }
    pub fn replay_with_checker_bridges(dir: &Path, approved_checker_bridges: &[Hash]) -> Result<Self, CoreError> { Self::replay_with_options(dir, DEFAULT_MAX_MEM_PAGES, approved_checker_bridges) }
    pub fn replay_with_options(dir: &Path, max_mem_pages: u32, approved_checker_bridges: &[Hash]) -> Result<Self, CoreError> { if !dir.is_dir() { return Err(CoreError::Io(IoError::new(ErrorKind::NotFound, "cas directory not found"))); } Self::replay_cas(CasStore::open(dir)?, VmMemoryConfig::with_max_pages(max_mem_pages), Self::bridge_set(approved_checker_bridges)) }
    pub fn allow_checker_bridge(&mut self, checker_hash: Hash) { self.approved_checker_bridges.insert(checker_hash); }
    pub fn max_mem_pages(&self) -> u32 { self.kernel.vm_mem_config().max_mem_pages }
    pub fn checker_registry(&self) -> &[RegisteredChecker] { &self.checker_registry }
    pub fn conditional_checker_bridges(&self) -> Vec<(u32, Hash)> { self.checker_registry.iter().filter(|r| r.conditional_bridge).map(|r| (r.checker_id, r.checker_hash)).collect() }
    pub fn get_checker(&self, checker_id: u32) -> Option<&RegisteredChecker> { self.checker_registry.get(checker_id as usize) }
    fn replay_cas(cas: CasStore, vm_mem_cfg: VmMemoryConfig, approved_checker_bridges: FxSet<Hash>) -> Result<Self, CoreError> {
        let mut core = Self::from_empty(cas, vm_mem_cfg, approved_checker_bridges);
        for h in core.cas.list_wasm_hashes()? { let b = core.cas.get_wasm(&h)?; let m = parse_det_wasm(&b)?; core.kernel.register_parsed_wasm(h, m); core.known_modules.insert(h); }
        for (idx, entry) in core.cas.read_ledger()?.into_iter().enumerate() {
            if entry.entry_id != idx as u64 { return Err(CoreError::ReplayMismatch("entry_id sequence")); }
            check_axioms(entry.used_axioms)?;
            if core.find_entry(&entry.thm_hash, &entry.relationship).is_some() { return Err(CoreError::DuplicateEntry(entry.thm_hash)); }
            core.check_rel_targets(&entry.relationship)?;
            let (thm_hash, thm) = if entry.checker_id == 0 {
                core.kernel.verify_holb(&core.cas.get_holb(&entry.proof_hash)?)?
            } else {
                if matches!(entry.relationship, Relationship::RegisterChecker { .. }) {
                    return Err(CoreError::ReplayMismatch("register_checker must use K_0"));
                }
                let blob = core.cas.get_wchk(&entry.proof_hash)?;
                let (cid, th, t, _tx) = core.verify_wchk_in_kernel(&blob)?;
                if cid != entry.checker_id { return Err(CoreError::ReplayMismatch("checker_id mismatch")); }
                (th, t)
            };
            check_axioms(thm.used_axioms.0)?;
            let conditional_bridge = core.check_rel_binding(&thm, &entry.relationship)?;
            if (thm_hash, thm.used_axioms.0, &thm.used_modules, &thm.used_thms) != (entry.thm_hash, entry.used_axioms, &entry.used_modules, &entry.used_thms) { return Err(CoreError::ReplayMismatch("derived theorem metadata mismatch")); }
            if let Relationship::RegisterChecker { .. } = &entry.relationship {
                core.commit_registered_checker(&entry, conditional_bridge)?;
            }
            core.index_entry(entry);
        }
        Ok(core)
    }
    fn verify_wchk_in_kernel(&mut self, blob: &[u8]) -> Result<(u32, Hash, Thm, crate::hol::KernelTx), CoreError> {
        let reg = &self.checker_registry;
        let res = self.kernel.verify_wchk_tx(blob, |cid| {
            let r = reg.get(cid as usize)?;
            if r.checker_id == 0 { return None; }
            Some(CheckedCheckerSpec {
                checker_id: r.checker_id,
                checker_hash: r.checker_hash,
                soundness_thm_hash: r.soundness_thm_hash,
                used_axioms: r.used_axioms,
                transitive_modules: &r.transitive_modules,
            })
        });
        Ok(res?)
    }
    fn build_registered_checker(&self, entry_id: u64, rel: &Relationship, conditional_bridge: bool) -> Result<RegisteredChecker, CoreError> {
        let &Relationship::RegisterChecker { checker_id, checker_hash, soundness_thm_hash, switch_thm_hash, parent_checker_id } = rel else {
            return Err(CoreError::InvalidCheckerRegistration("expected RegisterChecker relationship"));
        };
        if checker_id == 0 || (checker_id as usize) != self.checker_registry.len() {
            return Err(CoreError::InvalidCheckerRegistration("checker_id must be monotonic next registry slot"));
        }
        if parent_checker_id >= checker_id {
            return Err(CoreError::InvalidCheckerRegistration("parent_checker_id must be < checker_id"));
        }
        let parent = self.checker_registry.get(parent_checker_id as usize)
            .ok_or(CoreError::UnregisteredChecker(parent_checker_id))?;
        let s_thm = self.kernel.get_thm(&soundness_thm_hash)
            .ok_or(CoreError::InvalidCheckerRegistration("soundness theorem not admitted"))?;
        let used_axioms = s_thm.used_axioms.0 | parent.used_axioms;
        check_axioms(used_axioms)?;
        let mut transitive_modules = Vec::with_capacity(1 + s_thm.used_modules.len() + parent.transitive_modules.len());
        transitive_modules.push(checker_hash);
        transitive_modules.extend_from_slice(&s_thm.used_modules);
        transitive_modules.extend_from_slice(&parent.transitive_modules);
        transitive_modules.sort_unstable();
        transitive_modules.dedup();
        Ok(RegisteredChecker {
            checker_id, checker_hash, soundness_thm_hash, switch_thm_hash, parent_checker_id,
            registered_entry_id: entry_id, used_axioms, transitive_modules, conditional_bridge,
        })
    }
    fn commit_registered_checker(&mut self, entry: &AdmitEntry, conditional_bridge: bool) -> Result<(), CoreError> {
        let reg = self.build_registered_checker(entry.entry_id, &entry.relationship, conditional_bridge)?;
        self.checker_registry.push(reg);
        Ok(())
    }
    fn find_entry(&self, thm_hash: &Hash, rel: &Relationship) -> Option<&AdmitEntry> {
        self.by_thm.get(thm_hash)?.iter().map(|&i| &self.entries[i]).find(|e| &e.relationship == rel)
    }
    fn check_rel_targets(&self, rel: &Relationship) -> Result<(), CoreError> {
        if let Some(s) = rel.spec_hash() { if self.kernel.get_thm(&s).is_none() { return Err(CoreError::UnknownSpec(s)); } }
        let (arr, n) = rel.module_arr();
        match rel {
            Relationship::Equivalent { .. } => for h in &arr[..n] { if !self.known_modules.contains(h) && self.kernel.get_thm(h).is_none() { return Err(CoreError::UnknownModule(*h)); } },
            Relationship::RegisterChecker { checker_id, checker_hash, soundness_thm_hash, switch_thm_hash, parent_checker_id } => {
                if *checker_id == 0 || (*checker_id as usize) != self.checker_registry.len() {
                    return Err(CoreError::InvalidCheckerRegistration("checker_id must equal next monotonic slot"));
                }
                if *parent_checker_id >= *checker_id {
                    return Err(CoreError::InvalidCheckerRegistration("parent_checker_id must be < checker_id"));
                }
                if !self.known_modules.contains(checker_hash) || !self.kernel.has_valid_wasm(checker_hash) {
                    return Err(CoreError::UnknownModule(*checker_hash));
                }
                if self.checker_registry.iter().any(|r| r.checker_id != 0 && r.checker_hash == *checker_hash) {
                    return Err(CoreError::InvalidCheckerRegistration("checker_hash already registered"));
                }
                if !self.by_thm.contains_key(soundness_thm_hash) || self.kernel.get_thm(soundness_thm_hash).is_none() {
                    return Err(CoreError::InvalidCheckerRegistration("soundness_thm_hash must be admitted at an earlier height"));
                }
                if !self.by_thm.contains_key(switch_thm_hash) || self.kernel.get_thm(switch_thm_hash).is_none() {
                    return Err(CoreError::InvalidCheckerRegistration("switch_thm_hash must be admitted at an earlier height"));
                }
            }
            _ => for m in &arr[..n] { if !self.known_modules.contains(m) { return Err(CoreError::UnknownModule(*m)); } },
        }
        Ok(())
    }
    fn check_rel_binding(&mut self, thm: &Thm, rel: &Relationship) -> Result<bool, CoreError> {
        let mut eval_checks = Vec::new();
        let mut u32_ok_checks = Vec::new();
        let mut conditional_bridge = false;
        let ok = {
            let (a, defs) = (self.kernel.arena(), self.kernel.const_defs());
            match rel {
                Relationship::Theorem => true,
                Relationship::Implements { spec_hash: s, module_hash: m } => thm.used_thms.contains(s) && self.kernel.get_thm(s).is_some_and(|st| spec_matches_module(a, defs, st.concl, thm.concl, *m, false)),
                Relationship::SoundChecker { checker_hash: c, spec_hash: s } => thm.used_thms.contains(s) && self.kernel.get_thm(s).is_some_and(|st| spec_matches_module(a, defs, st.concl, thm.concl, *c, true)),
                Relationship::Refines { old_module_hash: o, new_module_hash: n, spec_hash: s } => thm.used_thms.contains(s)
                    && self.kernel.get_thm(s).zip(dest_conj(a, defs, thm.concl)).is_some_and(|(st, (po, pn))| spec_matches_module(a, defs, st.concl, po, *o, true) && spec_matches_module(a, defs, st.concl, pn, *n, true)),
                Relationship::ResourceBound { module_hash: m, max_fuel } => {
                    if let Some((h, f)) = dest_univ_resource_bound(a, defs, thm.concl) {
                        if h == *m && f <= *max_fuel {
                            u32_ok_checks.push((h, f));
                            true
                        } else {
                            false
                        }
                    } else {
                        let mut saw_ok = false;
                        visit_conjuncts(a, defs, thm.concl, |c| {
                            let Some((h, _, f, out)) = dest_eval_eq(a, c) else { return false };
                            if h != *m || f > *max_fuel || (f == *max_fuel && out == VmOutcome::Trap(Trap::OutOfFuel)) { return false; }
                            if f == *max_fuel && matches!(out, VmOutcome::Ok(_)) { saw_ok = true; }
                            true
                        }) && saw_ok
                    }
                }
                Relationship::Equivalent { lhs_hash: lh, rhs_hash: rh } => {
                    if let Some((hl, fl, hr, fr)) = dest_univ_productive_equiv(a, defs, thm.concl) {
                        if hl == *lh && hr == *rh {
                            u32_ok_checks.push((hl, fl));
                            u32_ok_checks.push((hr, fr));
                            true
                        } else {
                            false
                        }
                    } else {
                        visit_conjuncts(a, defs, thm.concl, |c| {
                            let Ok((_, l, r)) = a.dest_eq(c) else { return false };
                            l != r && match (dest_eval_wasm(a, l), dest_eval_wasm(a, r)) {
                                (Some((hl, il, fl)), Some((hr, ir, fr))) if hl == *lh && hr == *rh && il == ir && fl == fr && fl > 0 => {
                                    if matches!(a.terms.get(il), Ok(TermKind::BytesLit(_))) { eval_checks.push((hl, il, fl)); }
                                    true
                                }
                                _ => self.kernel.get_thm(lh).zip(self.kernel.get_thm(rh)).is_some_and(|(t1, t2)| l == t1.concl && r == t2.concl),
                            }
                        })
                    }
                }
                Relationship::RegisterChecker { checker_id: _, checker_hash, soundness_thm_hash, switch_thm_hash, parent_checker_id } => {
                    let parent_hash = if *parent_checker_id == 0 {
                        None
                    } else {
                        match self.checker_registry.get(*parent_checker_id as usize) {
                            Some(p) => Some(p.checker_hash),
                            None => return Err(CoreError::UnregisteredChecker(*parent_checker_id)),
                        }
                    };
                    let s_earlier = self.by_thm.get(soundness_thm_hash).is_some_and(|v| v.iter().any(|&i| self.entries.get(i).is_some_and(|e| e.checker_id <= *parent_checker_id)));
                    let w_earlier = self.by_thm.get(switch_thm_hash).is_some_and(|v| v.iter().any(|&i| self.entries.get(i).is_some_and(|e| e.checker_id <= *parent_checker_id)));
                    if !s_earlier || !w_earlier {
                        return Err(CoreError::InvalidCheckerRegistration("registration theorems must be admitted prior to registration"));
                    }
                    let (Some(s_thm), Some(w_thm)) = (self.kernel.get_thm(soundness_thm_hash), self.kernel.get_thm(switch_thm_hash)) else {
                        return Err(CoreError::InvalidCheckerRegistration("missing soundness or switch theorem"));
                    };
                    check_axioms(s_thm.used_axioms.0)?;
                    check_axioms(w_thm.used_axioms.0)?;
                    if !thm.used_thms.contains(soundness_thm_hash) || !thm.used_thms.contains(switch_thm_hash) {
                        return Err(CoreError::InvalidCheckerRegistration("registration proof must cite both soundness and switch theorems"));
                    }
                    if dest_conj(a, defs, thm.concl) != Some((s_thm.concl, w_thm.concl)) {
                        return Err(CoreError::InvalidCheckerRegistration("registration conclusion must conjoin soundness and switch theorems"));
                    }
                    match verify_soundness_thm(a, defs, s_thm, *checker_hash, parent_hash) {
                        SoundnessVerdict::Invalid => {
                            return Err(CoreError::InvalidCheckerRegistration("soundness theorem failed structural verification"));
                        }
                        SoundnessVerdict::Unconditional => {}
                        SoundnessVerdict::ConditionalBridge { has_reject } => {
                            if !self.approved_checker_bridges.contains(checker_hash) {
                                return Err(CoreError::UnprovedCheckerBridge(*checker_hash));
                            }
                            if !has_reject {
                                return Err(CoreError::InvalidCheckerRegistration("conditional checker bridge requires concrete Reject(0) witness"));
                            }
                            conditional_bridge = true;
                        }
                    }
                    if !verify_switch_thm(a, defs, w_thm, *checker_hash) {
                        return Err(CoreError::InvalidCheckerRegistration("switch theorem failed strict dominance verification"));
                    }
                    true
                }
            }
        } && eval_checks.into_iter().all(|(hl, il, fl)| self.kernel.eval_registered_bytes_term(&hl, il, fl).is_some_and(|out| out != VmOutcome::Trap(Trap::OutOfFuel)))
          && u32_ok_checks.into_iter().all(|(h, f)| self.kernel.eval_registered_probe_u32(&h, 0, f).is_some_and(|out| matches!(out, VmOutcome::Ok(_))));
        if ok { Ok(conditional_bridge) } else { Err(CoreError::UnboundRelationship("theorem conclusion does not structurally satisfy relationship")) }
    }
    fn index_entry(&mut self, entry: AdmitEntry) {
        let (idx, (arr, n)) = (self.entries.len(), entry.relationship.module_arr());
        self.by_thm.entry(entry.thm_hash).or_default().push(idx);
        for &m in &entry.used_modules { self.by_module.entry(m).or_default().push(idx); }
        for &m in &arr[..n] { if self.known_modules.contains(&m) && !entry.used_modules.contains(&m) { self.by_module.entry(m).or_default().push(idx); } }
        if let Some(s) = entry.relationship.spec_hash() { self.by_spec.entry(s).or_default().push(idx); }
        for &dep in &entry.used_thms { self.by_dep_thm.entry(dep).or_default().push(idx); }
        self.entries.push(entry);
    }
    pub fn put_wasm(&mut self, bytes: &[u8]) -> Result<Hash, CoreError> { let h = self.cas.put_wasm(bytes)?; self.kernel.register_wasm_module(bytes.to_vec()); self.known_modules.insert(h); Ok(h) }
    pub fn register_checker(
        &mut self,
        checker_hash: Hash,
        soundness_thm_hash: Hash,
        switch_thm_hash: Hash,
        parent_checker_id: u32,
    ) -> Result<(u32, AdmitEntry), CoreError> {
        let checker_id = u32::try_from(self.checker_registry.len())
            .map_err(|_| CoreError::InvalidCheckerRegistration("checker registry overflow"))?;
        let rel = Relationship::RegisterChecker {
            checker_id,
            checker_hash,
            soundness_thm_hash,
            switch_thm_hash,
            parent_checker_id,
        };
        let holb = build_register_checker_holb(soundness_thm_hash, switch_thm_hash)?;
        let entry = self.admit_k0(&holb, rel)?;
        Ok((checker_id, entry))
    }
    pub fn admit(&mut self, proof_bytes: &[u8], rel: Relationship) -> Result<AdmitEntry, CoreError> {
        if proof_bytes.get(..4) == Some(WCHK_MAGIC.as_slice()) {
            self.admit_wchk(proof_bytes, rel)
        } else {
            self.admit_k0(proof_bytes, rel)
        }
    }
    pub fn admit_with_checker(&mut self, proof_bytes: &[u8], rel: Relationship) -> Result<AdmitEntry, CoreError> {
        if proof_bytes.get(..4) == Some(HOLB_MAGIC.as_slice()) {
            self.admit_k0(proof_bytes, rel)
        } else if proof_bytes.get(..4) == Some(WCHK_MAGIC.as_slice()) {
            self.admit_wchk(proof_bytes, rel)
        } else {
            Err(CoreError::Hol(HolError::InvalidHolb("bad magic")))
        }
    }
    fn admit_k0(&mut self, holb_bytes: &[u8], rel: Relationship) -> Result<AdmitEntry, CoreError> {
        self.check_rel_targets(&rel)?;
        let (thm_hash, thm, tx) = self.kernel.verify_holb_tx(holb_bytes)?;
        match self.finish_admit(holb_bytes, rel, thm_hash, thm, 0) {
            Ok((entry, reused)) => { if reused { self.kernel.rollback_tx(tx); } Ok(entry) }
            Err(e) => { self.kernel.rollback_tx(tx); Err(e) }
        }
    }
    fn admit_wchk(&mut self, wchk_bytes: &[u8], rel: Relationship) -> Result<AdmitEntry, CoreError> {
        if matches!(rel, Relationship::RegisterChecker { .. }) {
            return Err(CoreError::InvalidCheckerRegistration("register_checker must use K_0"));
        }
        self.check_rel_targets(&rel)?;
        let (checker_id, thm_hash, thm, tx) = self.verify_wchk_in_kernel(wchk_bytes)?;
        match self.finish_admit(wchk_bytes, rel, thm_hash, thm, checker_id) {
            Ok((entry, reused)) => { if reused { self.kernel.rollback_tx(tx); } Ok(entry) }
            Err(e) => { self.kernel.rollback_tx(tx); Err(e) }
        }
    }
    fn finish_admit(&mut self, proof_bytes: &[u8], rel: Relationship, thm_hash: Hash, thm: Thm, checker_id: u32) -> Result<(AdmitEntry, bool), CoreError> {
        check_axioms(thm.used_axioms.0)?;
        let conditional_bridge = self.check_rel_binding(&thm, &rel)?;
        let proof_hash = sha256(proof_bytes);
        if let Some(e) = self.find_entry(&thm_hash, &rel) { return if e.proof_hash == proof_hash && e.checker_id == checker_id { Ok((e.clone(), true)) } else { Err(CoreError::DuplicateEntry(thm_hash)) }; }
        let reg_preview = if matches!(rel, Relationship::RegisterChecker { .. }) {
            Some(self.build_registered_checker(self.entries.len() as u64, &rel, conditional_bridge)?)
        } else {
            None
        };
        let was_new = if checker_id == 0 {
            self.cas.put_holb_hashed(proof_hash, proof_bytes)?
        } else {
            self.cas.put_wchk_hashed(proof_hash, proof_bytes)?
        };
        let entry = AdmitEntry { entry_id: self.entries.len() as u64, proof_hash, thm_hash, relationship: rel, used_axioms: thm.used_axioms.0, used_modules: thm.used_modules, used_thms: thm.used_thms, checker_id };
        if let Err(e) = self.cas.append_ledger_entry(&entry) {
            let _ = if checker_id == 0 { self.cas.remove_holb_if_new(&proof_hash, was_new) } else { self.cas.remove_wchk_if_new(&proof_hash, was_new) };
            return Err(e);
        }
        if let Some(reg) = reg_preview { self.checker_registry.push(reg); }
        self.index_entry(entry.clone()); Ok((entry, false))
    }
    pub fn record_score(&mut self, score: ScoreRecord) -> Result<(), CoreError> { self.cas.append_score(&score) }
    pub fn kernel(&self) -> &Kernel { &self.kernel }
    pub fn entries(&self) -> &[AdmitEntry] { &self.entries }
    pub fn wasm_count(&self) -> usize { self.known_modules.len() }
    pub fn scores(&self) -> Result<Vec<ScoreRecord>, CoreError> { self.cas.read_scores() }
    pub fn get_wasm(&self, h: &Hash) -> Result<Vec<u8>, CoreError> { self.cas.get_wasm(h) }
    pub fn by_thm(&self, h: &Hash) -> Option<&AdmitEntry> { self.by_thm.get(h).and_then(|v| v.first()).map(|&i| &self.entries[i]) }
    pub fn entries_by_thm(&self, h: &Hash) -> Vec<&AdmitEntry> { self.lookup(&self.by_thm, h) }
    pub fn by_module(&self, h: &Hash) -> Vec<&AdmitEntry> { self.lookup(&self.by_module, h) }
    pub fn by_spec(&self, h: &Hash) -> Vec<&AdmitEntry> { self.lookup(&self.by_spec, h) }
    pub fn dependents_of(&self, h: &Hash) -> Vec<&AdmitEntry> { self.lookup(&self.by_dep_thm, h) }
    fn lookup(&self, idx: &FxMap<Hash, Vec<usize>>, h: &Hash) -> Vec<&AdmitEntry> { idx.get(h).map_or_else(Vec::new, |v| v.iter().map(|&i| &self.entries[i]).collect()) }
}
