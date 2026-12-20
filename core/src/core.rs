use std::{fmt, io::{Error as IoError, ErrorKind}, path::Path};
use crate::{cas::CasStore, hol::{FxMap, FxSet, HolArena, HolError, Kernel, TermId, TermKind, Thm, TypeId, TypeKind, CONST_ENCODE_I32_LE, CONST_EQ, CONST_EVAL_WASM, CONST_OUTCOME_OK_I32, CONST_WASM_IS_OK, MAX_AST_DEPTH}, relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS}, sha256::{sha256, to_hex, Hash}, wasm::{parse_det_wasm, ParseError, Trap, Val, VmMemoryConfig, VmOutcome, DEFAULT_MAX_MEM_PAGES}};

#[derive(Debug)]
pub enum CoreError {
    Io(IoError), Json(String), Hol(HolError), Wasm(ParseError), HashMismatch { expected: Hash, actual: Hash },
    UnboundRelationship(&'static str), UnknownSpec(Hash), UnknownModule(Hash), UnknownProof(Hash),
    ForbiddenAxiomMask(u32), ReplayMismatch(&'static str), DuplicateEntry(Hash),
}
impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "io: {e}"), Self::Json(s) => write!(f, "json: {s}"), Self::Hol(e) => write!(f, "hol: {e:?}"), Self::Wasm(e) => write!(f, "wasm: {e:?}"),
            Self::HashMismatch { expected, actual } => write!(f, "hash mismatch: {} != {}", to_hex(expected), to_hex(actual)),
            Self::UnboundRelationship(m) | Self::ReplayMismatch(m) => write!(f, "{m}"), Self::ForbiddenAxiomMask(m) => write!(f, "forbidden axiom bits: 0x{m:x}"),
            Self::UnknownSpec(h) | Self::UnknownModule(h) | Self::UnknownProof(h) | Self::DuplicateEntry(h) => write!(f, "{self:?} ({})", to_hex(h)),
        }
    }
}
impl std::error::Error for CoreError {}
impl From<IoError> for CoreError { fn from(e: IoError) -> Self { Self::Io(e) } }
impl From<HolError> for CoreError { fn from(e: HolError) -> Self { Self::Hol(e) } }
impl From<ParseError> for CoreError { fn from(e: ParseError) -> Self { Self::Wasm(e) } }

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

pub struct Core {
    cas: CasStore, kernel: Kernel, known_modules: FxSet<Hash>, entries: Vec<AdmitEntry>,
    by_thm: FxMap<Hash, Vec<usize>>, by_module: FxMap<Hash, Vec<usize>>, by_spec: FxMap<Hash, Vec<usize>>, by_dep_thm: FxMap<Hash, Vec<usize>>,
}

impl Core {
    fn from_empty(cas: CasStore, vm_mem_cfg: VmMemoryConfig) -> Self { Self { cas, kernel: Kernel::with_mem_config(vm_mem_cfg), known_modules: FxSet::default(), entries: Vec::new(), by_thm: FxMap::default(), by_module: FxMap::default(), by_spec: FxMap::default(), by_dep_thm: FxMap::default() } }
    pub fn in_memory() -> Self { Self::from_empty(CasStore::in_memory(), VmMemoryConfig::default_4mib()) }
    pub fn with_max_mem_pages(max_mem_pages: u32) -> Self { Self::from_empty(CasStore::in_memory(), VmMemoryConfig::with_max_pages(max_mem_pages)) }
    pub fn open(dir: &Path) -> Result<Self, CoreError> { Self::open_with_max_mem_pages(dir, DEFAULT_MAX_MEM_PAGES) }
    pub fn open_with_max_mem_pages(dir: &Path, max_mem_pages: u32) -> Result<Self, CoreError> { Self::replay_cas(CasStore::open(dir)?, VmMemoryConfig::with_max_pages(max_mem_pages)) }
    pub fn replay(dir: &Path) -> Result<Self, CoreError> { Self::replay_with_max_mem_pages(dir, DEFAULT_MAX_MEM_PAGES) }
    pub fn replay_with_max_mem_pages(dir: &Path, max_mem_pages: u32) -> Result<Self, CoreError> { if !dir.is_dir() { return Err(CoreError::Io(IoError::new(ErrorKind::NotFound, "cas directory not found"))); } Self::replay_cas(CasStore::open(dir)?, VmMemoryConfig::with_max_pages(max_mem_pages)) }
    pub fn max_mem_pages(&self) -> u32 { self.kernel.vm_mem_config().max_mem_pages }
    fn replay_cas(cas: CasStore, vm_mem_cfg: VmMemoryConfig) -> Result<Self, CoreError> {
        let mut core = Self::from_empty(cas, vm_mem_cfg);
        for h in core.cas.list_wasm_hashes()? { let b = core.cas.get_wasm(&h)?; let m = parse_det_wasm(&b)?; core.kernel.register_parsed_wasm(h, m); core.known_modules.insert(h); }
        for (idx, entry) in core.cas.read_ledger()?.into_iter().enumerate() {
            if entry.entry_id != idx as u64 { return Err(CoreError::ReplayMismatch("entry_id sequence")); }
            check_axioms(entry.used_axioms)?;
            if core.find_entry(&entry.thm_hash, &entry.relationship).is_some() { return Err(CoreError::DuplicateEntry(entry.thm_hash)); }
            core.check_rel_targets(&entry.relationship)?;
            let (thm_hash, thm) = core.kernel.verify_holb(&core.cas.get_holb(&entry.proof_hash)?)?;
            check_axioms(thm.used_axioms.0)?; core.check_rel_binding(&thm, &entry.relationship)?;
            if (thm_hash, thm.used_axioms.0, &thm.used_modules, &thm.used_thms) != (entry.thm_hash, entry.used_axioms, &entry.used_modules, &entry.used_thms) { return Err(CoreError::ReplayMismatch("derived theorem metadata mismatch")); }
            core.index_entry(entry);
        }
        Ok(core)
    }
    fn find_entry(&self, thm_hash: &Hash, rel: &Relationship) -> Option<&AdmitEntry> {
        self.by_thm.get(thm_hash)?.iter().map(|&i| &self.entries[i]).find(|e| &e.relationship == rel)
    }
    fn check_rel_targets(&self, rel: &Relationship) -> Result<(), CoreError> {
        if let Some(s) = rel.spec_hash() { if self.kernel.get_thm(&s).is_none() { return Err(CoreError::UnknownSpec(s)); } }
        let (arr, n) = rel.module_arr();
        match rel {
            Relationship::Equivalent { .. } => for h in &arr[..n] { if !self.known_modules.contains(h) && self.kernel.get_thm(h).is_none() { return Err(CoreError::UnknownModule(*h)); } },
            _ => for m in &arr[..n] { if !self.known_modules.contains(m) { return Err(CoreError::UnknownModule(*m)); } },
        }
        Ok(())
    }
    fn check_rel_binding(&mut self, thm: &Thm, rel: &Relationship) -> Result<(), CoreError> {
        let mut eval_checks = Vec::new();
        let mut u32_ok_checks = Vec::new();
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
            }
        } && eval_checks.into_iter().all(|(hl, il, fl)| self.kernel.eval_registered_bytes_term(&hl, il, fl).is_some_and(|out| out != VmOutcome::Trap(Trap::OutOfFuel)))
          && u32_ok_checks.into_iter().all(|(h, f)| self.kernel.eval_registered_probe_u32(&h, 0, f).is_some_and(|out| matches!(out, VmOutcome::Ok(_))));
        if ok { Ok(()) } else { Err(CoreError::UnboundRelationship("theorem conclusion does not structurally satisfy relationship")) }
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
    pub fn admit(&mut self, holb_bytes: &[u8], rel: Relationship) -> Result<AdmitEntry, CoreError> {
        self.check_rel_targets(&rel)?;
        let (thm_hash, thm, tx) = self.kernel.verify_holb_tx(holb_bytes)?;
        match self.finish_admit(holb_bytes, rel, thm_hash, thm) {
            Ok((entry, reused)) => { if reused { self.kernel.rollback_tx(tx); } Ok(entry) }
            Err(e) => { self.kernel.rollback_tx(tx); Err(e) }
        }
    }
    fn finish_admit(&mut self, holb_bytes: &[u8], rel: Relationship, thm_hash: Hash, thm: Thm) -> Result<(AdmitEntry, bool), CoreError> {
        check_axioms(thm.used_axioms.0)?; self.check_rel_binding(&thm, &rel)?;
        let proof_hash = sha256(holb_bytes);
        if let Some(e) = self.find_entry(&thm_hash, &rel) { return if e.proof_hash == proof_hash { Ok((e.clone(), true)) } else { Err(CoreError::DuplicateEntry(thm_hash)) }; }
        let was_new = self.cas.put_holb_hashed(proof_hash, holb_bytes)?;
        let entry = AdmitEntry { entry_id: self.entries.len() as u64, proof_hash, thm_hash, relationship: rel, used_axioms: thm.used_axioms.0, used_modules: thm.used_modules, used_thms: thm.used_thms };
        if let Err(e) = self.cas.append_ledger_entry(&entry) { let _ = self.cas.remove_holb_if_new(&proof_hash, was_new); return Err(e); }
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
