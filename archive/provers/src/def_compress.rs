//! Conservative `DefConst` folding, simplification theorem emission,
//! canonical RHS deduplication, kernel `WASM_STEP` corpus scanning, and
//! proof-corpus compression helpers (PR-28).
//!
//! All emitted `.holb` artifacts use strictly the existing 15 `ProofOp`
//! variants and `ALLOWED_FOUNDATIONAL_AXIOMS`.

use std::collections::{BTreeMap, BTreeSet};

use archive_theories::inventions::{
    canonical_def_rhs_hash, validate_def_const_rhs, InventionRejection, INVENTED_DEF_CONST_BASE_ID,
};
use archive_theories::logic::instantiate_bvar;
use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, CONST_WASM_STEP,
};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::ProofBuilder;

use crate::wasm_rewrite::{
    expected_symbolic_rewrite_thm_hash, mk_wasm_step_term, WrappingI32Expr,
};

// ============================================================================
// Admitted `WASM_STEP` Corpus Scanner (Reads Directly From `Core::kernel`)
// ============================================================================

/// A closed-lambda `WASM_STEP` equality theorem decoded directly from an
/// admitted entry inside `Core`'s kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedWasmStepTheorem {
    pub entry_id: u64,
    pub thm_hash: Hash,
    pub proof_hash: Hash,
    pub binders: Vec<u32>,
    pub lhs: WrappingI32Expr,
    pub rhs: WrappingI32Expr,
}

fn symbolic_op_from_opcode(opcode: u32) -> Option<SymbolicAluOp> {
    let byte = u8::try_from(opcode).ok()?;
    SymbolicAluOp::ALL
        .iter()
        .copied()
        .find(|op| op.opcode_byte() == byte)
}

fn decode_wasm_step_term(
    arena: &HolArena,
    term: TermId,
    arity: u32,
) -> Option<WrappingI32Expr> {
    match arena.terms.get(term).ok()? {
        TermKind::BVar(idx, ty) if *ty == arena.ty_u32() && *idx < arity => {
            Some(WrappingI32Expr::Var(arity - 1 - *idx))
        }
        TermKind::U32Lit(v) => Some(WrappingI32Expr::Const(*v)),
        TermKind::App(f1, arg_b) => {
            let TermKind::App(f0, arg_a) = arena.terms.get(*f1).ok()? else {
                return None;
            };
            let TermKind::App(head, op_tm) = arena.terms.get(*f0).ok()? else {
                return None;
            };
            match arena.terms.get(*head).ok()? {
                TermKind::Const(id, args) if *id == CONST_WASM_STEP && args.is_empty() => {}
                _ => return None,
            }
            let TermKind::U32Lit(op_u32) = arena.terms.get(*op_tm).ok()? else {
                return None;
            };
            let op = symbolic_op_from_opcode(*op_u32)?;
            let lhs = decode_wasm_step_term(arena, *arg_a, arity)?;
            if op == SymbolicAluOp::I32Eqz {
                if matches!(arena.terms.get(*arg_b).ok()?, TermKind::U32Lit(0)) {
                    Some(WrappingI32Expr::UnaryEqz(Box::new(lhs)))
                } else {
                    None
                }
            } else {
                let rhs = decode_wasm_step_term(arena, *arg_b, arity)?;
                Some(WrappingI32Expr::BinOp {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                })
            }
        }
        _ => None,
    }
}

fn strip_u32_lambdas(arena: &HolArena, mut t: TermId, max_arity: u32) -> Option<(u32, TermId)> {
    let mut arity = 0u32;
    let tu32 = arena.ty_u32();
    while let Ok(TermKind::Abs(dom, body)) = arena.terms.get(t) {
        if *dom != tu32 || arity >= max_arity {
            return None;
        }
        arity += 1;
        t = *body;
    }
    Some((arity, t))
}

/// Decodes a closed-lambda `WASM_STEP` equality theorem directly from `core`'s kernel.
///
/// Returns `None` if `thm_hash` is not a closed-lambda `WASM_STEP` equality theorem
/// over `U32 -> ... -> U32`.
pub fn extract_wasm_step_theorem_from_kernel(
    core: &Core,
    thm_hash: &Hash,
) -> Option<AdmittedWasmStepTheorem> {
    let entry = core
        .entries_by_thm(thm_hash)
        .into_iter()
        .find(|e| e.relationship == Relationship::Theorem)?;
    let thm = core.kernel().get_thm(thm_hash)?;
    if !thm.hyps.is_empty() {
        return None;
    }
    let arena = core.kernel().arena();
    let (_, lhs_lam, rhs_lam) = arena.dest_eq(thm.concl).ok()?;
    let (ar_l, body_l) = strip_u32_lambdas(arena, lhs_lam, 4)?;
    let (ar_r, body_r) = strip_u32_lambdas(arena, rhs_lam, 4)?;
    if ar_l != ar_r {
        return None;
    }
    let lhs = decode_wasm_step_term(arena, body_l, ar_l)?;
    let rhs = decode_wasm_step_term(arena, body_r, ar_r)?;
    let binders: Vec<u32> = (0..ar_l).collect();
    if expected_symbolic_rewrite_thm_hash(&lhs, &rhs, &binders).ok()? != *thm_hash {
        return None;
    }
    Some(AdmittedWasmStepTheorem {
        entry_id: entry.entry_id,
        thm_hash: *thm_hash,
        proof_hash: entry.proof_hash,
        binders,
        lhs,
        rhs,
    })
}

/// Scans all admitted `Relationship::Theorem` entries in `core` and returns every
/// closed-lambda `WASM_STEP` equality theorem in ledger order.
pub fn scan_admitted_wasm_step_corpus(core: &Core) -> Vec<AdmittedWasmStepTheorem> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for entry in core.entries() {
        if entry.relationship != Relationship::Theorem {
            continue;
        }
        if !seen.insert(entry.thm_hash) {
            continue;
        }
        if let Some(rec) = extract_wasm_step_theorem_from_kernel(core, &entry.thm_hash) {
            out.push(rec);
        }
    }
    out
}

// ============================================================================
// Conservative `DefConst` Abstraction Registry & Folding/Simplification Proofs
// ============================================================================

/// An invented conservative `ProofOp::DefConst` abstraction together with its
/// derived folding/simplification theorem (`⊢ P(x0..) = S(x0..)`, proved through
/// `C` via `RefThm(def_thm)` so every downstream citation transitively depends on
/// `def_thm_hash` in `Core`'s ledger).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefConstAbstraction {
    pub name: String,
    pub const_id: u32,
    pub binders: Vec<u32>,
    pub pattern: WrappingI32Expr,
    pub simplified: WrappingI32Expr,
    pub canonical_rhs_hash: Hash,
    pub def_thm_hash: Hash,
    pub fold_thm_hash: Hash,
    pub def_holb: Vec<u8>,
    pub fold_holb: Vec<u8>,
    pub def_proof_ops: usize,
    pub fold_proof_ops: usize,
    pub reused_existing: bool,
}

impl DefConstAbstraction {
    /// Total `.holb` bytes spent admitting `DefConst` + its derived folding/simplification theorem.
    #[inline]
    pub fn overhead_holb_bytes(&self) -> usize {
        self.def_holb.len() + self.fold_holb.len()
    }

    /// Total `ProofOp`s spent admitting `DefConst` + its derived folding/simplification theorem.
    #[inline]
    pub fn overhead_proof_ops(&self) -> usize {
        self.def_proof_ops + self.fold_proof_ops
    }
}

/// Canonical RHS-deduplicated registry of invented `DefConst` abstractions.
#[derive(Debug, Clone)]
pub struct DefConstRegistry {
    next_id: u32,
    by_rhs_hash: BTreeMap<Hash, DefConstAbstraction>,
    by_const_id: BTreeMap<u32, Hash>,
}

impl Default for DefConstRegistry {
    fn default() -> Self {
        Self::new(INVENTED_DEF_CONST_BASE_ID)
    }
}

impl DefConstRegistry {
    pub fn new(base_id: u32) -> Self {
        Self {
            next_id: base_id,
            by_rhs_hash: BTreeMap::new(),
            by_const_id: BTreeMap::new(),
        }
    }

    pub fn lookup_by_rhs_hash(&self, rhs_hash: &Hash) -> Option<&DefConstAbstraction> {
        self.by_rhs_hash.get(rhs_hash)
    }

    pub fn abstractions(&self) -> Vec<DefConstAbstraction> {
        let mut out: Vec<DefConstAbstraction> = self.by_rhs_hash.values().cloned().collect();
        out.sort_by_key(|a| a.const_id);
        out
    }

    fn allocate_fresh_id(&mut self, core: &Core) -> u32 {
        while core.kernel().arena().has_const(self.next_id)
            || self.by_const_id.contains_key(&self.next_id)
        {
            self.next_id = self.next_id.saturating_add(1);
        }
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        id
    }

    fn insert(&mut self, abs: DefConstAbstraction) {
        self.by_const_id.insert(abs.const_id, abs.canonical_rhs_hash);
        self.by_rhs_hash.insert(abs.canonical_rhs_hash, abs);
    }
}

/// Checks if a closed RHS with `canonical_rhs_hash` is already defined in `core`
/// inside the `INVENTED_DEF_CONST_BASE_ID..` block and returns `(const_id, def_thm_hash)`.
fn find_existing_core_def_const_by_rhs(
    core: &Core,
    base_id: u32,
    canonical_rhs_hash: Hash,
) -> Option<(u32, Hash)> {
    let arena = core.kernel().arena();
    for offset in 0..4096u32 {
        let cid = base_id.saturating_add(offset);
        let Some(rhs_tid) = core.kernel().const_def(cid) else {
            if !arena.has_const(cid) {
                // Keep scanning a small window in case of gaps, stop after 64 empty slots.
                if offset > 64 {
                    break;
                }
            }
            continue;
        };
        if let Ok(h) = canonical_def_rhs_hash(arena, rhs_tid) {
            if h == canonical_rhs_hash {
                // Look up the admitted ledger entry whose theorem concludes `Const(cid) = rhs`.
                for entry in core.entries() {
                    if let Some(thm) = core.kernel().get_thm(&entry.thm_hash) {
                        if let Ok((_, lhs, rhs)) = arena.dest_eq(thm.concl) {
                            if rhs == rhs_tid
                                && matches!(
                                    arena.terms.get(lhs),
                                    Ok(TermKind::Const(id, args)) if *id == cid && args.is_empty()
                                )
                            {
                                return Some((cid, entry.thm_hash));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// Core Proof-Producing Normalizer & `DefConst`-Folding Compressor
// ============================================================================

/// Proof artifact emitted by the PR-28 compressor (or uncompressed baseline).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompressedProofArtifact {
    pub binders: Vec<u32>,
    pub lhs: WrappingI32Expr,
    pub rhs: WrappingI32Expr,
    pub expected_thm_hash: Hash,
    pub holb: Vec<u8>,
    pub proof_op_count: usize,
    pub used_def_consts: Vec<u32>,
    pub def_const_fold_count: usize,
}

struct CompressPb<'a> {
    pb: ProofBuilder<'a>,
    refl_cache: BTreeMap<TermId, u32>,
    ref_cache: BTreeMap<Hash, u32>,
    alu_id_cache: BTreeMap<u8, u32>,
    alu_eval_cache: BTreeMap<(u8, u32, u32), u32>,
    used_def_consts: BTreeSet<u32>,
    def_const_fold_count: usize,
}

impl<'a> CompressPb<'a> {
    fn new(arena: &'a mut HolArena) -> Self {
        Self {
            pb: ProofBuilder::new(arena),
            refl_cache: BTreeMap::new(),
            ref_cache: BTreeMap::new(),
            alu_id_cache: BTreeMap::new(),
            alu_eval_cache: BTreeMap::new(),
            used_def_consts: BTreeSet::new(),
            def_const_fold_count: 0,
        }
    }

    fn arena_mut(&mut self) -> &mut HolArena {
        self.pb.arena_mut()
    }

    fn refl(&mut self, t: TermId) -> u32 {
        if let Some(&id) = self.refl_cache.get(&t) {
            return id;
        }
        let id = self.pb.refl(t);
        self.refl_cache.insert(t, id);
        id
    }

    fn ref_thm(&mut self, h: Hash) -> u32 {
        if let Some(&id) = self.ref_cache.get(&h) {
            return id;
        }
        let id = self.pb.ref_thm(h);
        self.ref_cache.insert(h, id);
        id
    }

    fn alu_id(&mut self, op: SymbolicAluOp, arg: TermId) -> u32 {
        let tag = op.to_tag();
        let ax = if let Some(&id) = self.alu_id_cache.get(&tag) {
            id
        } else {
            let id = self
                .pb
                .foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(op)));
            self.alu_id_cache.insert(tag, id);
            id
        };
        let u = self.pb.arena().ty_u32();
        let f0 = self.pb.arena_mut().mk_fvar(0, u);
        if arg == f0 {
            ax
        } else {
            self.pb.inst_term(ax, vec![(0, u, arg)])
        }
    }

    fn alu_eval(&mut self, op: SymbolicAluOp, a: u32, b: u32) -> u32 {
        let key = (op.to_tag(), a, b);
        if let Some(&id) = self.alu_eval_cache.get(&key) {
            return id;
        }
        let id = self.pb.foundational_axiom(FoundationalAxiomKind::Wasm(
            WasmAxiomKind::AluStepEval { op, a, b },
        ));
        self.alu_eval_cache.insert(key, id);
        id
    }

    fn wasm_step_head(&mut self, op: SymbolicAluOp) -> TermId {
        let c = self.pb.arena_mut().mk_const0(CONST_WASM_STEP);
        let op_lit = self
            .pb
            .arena_mut()
            .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
        self.pb.arena_mut().mk_app(c, op_lit)
    }

    fn wasm_step_cong(&mut self, op: SymbolicAluOp, eq_l: u32, eq_r: u32) -> u32 {
        let h = self.wasm_step_head(op);
        let rh = self.refl(h);
        let c1 = self.pb.mk_comb(rh, eq_l);
        self.pb.mk_comb(c1, eq_r)
    }
}

/// Structural pattern matching of `pattern` against `target`, binding pattern `Var(v)`
/// consistently in `env`.
pub fn match_expr_pattern(
    pattern: &WrappingI32Expr,
    target: &WrappingI32Expr,
    env: &mut BTreeMap<u32, WrappingI32Expr>,
) -> bool {
    match pattern {
        WrappingI32Expr::Var(v) => match env.get(v) {
            Some(prev) => prev == target,
            None => {
                env.insert(*v, target.clone());
                true
            }
        },
        WrappingI32Expr::Const(c) => matches!(target, WrappingI32Expr::Const(tc) if tc == c),
        WrappingI32Expr::BinOp { op, lhs, rhs } => match target {
            WrappingI32Expr::BinOp {
                op: top,
                lhs: tl,
                rhs: tr,
            } if top == op => {
                match_expr_pattern(lhs, tl, env) && match_expr_pattern(rhs, tr, env)
            }
            _ => false,
        },
        WrappingI32Expr::UnaryEqz(a) => match target {
            WrappingI32Expr::UnaryEqz(ta) => match_expr_pattern(a, ta, env),
            _ => false,
        },
    }
}

fn try_apply_def_const(
    cpb: &mut CompressPb<'_>,
    expr: &WrappingI32Expr,
    defs: &[DefConstAbstraction],
) -> Result<Option<(WrappingI32Expr, u32)>, String> {
    let u = cpb.pb.arena().ty_u32();
    for def in defs {
        let mut env = BTreeMap::new();
        if !match_expr_pattern(&def.pattern, expr, &mut env) {
            continue;
        }
        if !def.binders.iter().all(|b| env.contains_key(b)) {
            continue;
        }
        let mut subst = Vec::with_capacity(def.binders.len());
        for &b in &def.binders {
            let arg_tm = env[&b]
                .to_hol_term(cpb.arena_mut())
                .map_err(|e| format!("to_hol_term arg: {e:?}"))?;
            subst.push((b, u, arg_tm));
        }
        let f_ref = cpb.ref_thm(def.fold_thm_hash);
        let eq = if subst.is_empty() {
            f_ref
        } else {
            cpb.pb.inst_term(f_ref, subst)
        };
        cpb.used_def_consts.insert(def.const_id);
        cpb.def_const_fold_count += 1;
        let next = def.simplified.substitute(&env);
        return Ok(Some((next, eq)));
    }
    Ok(None)
}

fn try_root_foundational_step(
    cpb: &mut CompressPb<'_>,
    expr: &WrappingI32Expr,
) -> Result<Option<(WrappingI32Expr, u32)>, String> {
    match expr {
        WrappingI32Expr::UnaryEqz(arg) => {
            if let WrappingI32Expr::Const(v) = arg.as_ref() {
                let step = cpb.alu_eval(SymbolicAluOp::I32Eqz, *v, 0);
                let next = WrappingI32Expr::Const(SymbolicAluOp::I32Eqz.eval(*v, 0));
                return Ok(Some((next, step)));
            }
            Ok(None)
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            if let (WrappingI32Expr::Const(a), WrappingI32Expr::Const(b)) =
                (lhs.as_ref(), rhs.as_ref())
            {
                let step = cpb.alu_eval(*op, *a, *b);
                let next = WrappingI32Expr::Const(op.eval(*a, *b));
                return Ok(Some((next, step)));
            }
            match op {
                SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU
                    if matches!(rhs.as_ref(), WrappingI32Expr::Const(0)) =>
                {
                    let a_tm = lhs
                        .to_hol_term(cpb.arena_mut())
                        .map_err(|e| format!("to_hol_term: {e:?}"))?;
                    let step = cpb.alu_id(*op, a_tm);
                    Ok(Some(((**lhs).clone(), step)))
                }
                SymbolicAluOp::I32Mul if matches!(rhs.as_ref(), WrappingI32Expr::Const(1)) => {
                    let a_tm = lhs
                        .to_hol_term(cpb.arena_mut())
                        .map_err(|e| format!("to_hol_term: {e:?}"))?;
                    let step = cpb.alu_id(*op, a_tm);
                    Ok(Some(((**lhs).clone(), step)))
                }
                SymbolicAluOp::I32Sub
                | SymbolicAluOp::I32Xor
                | SymbolicAluOp::I32Ne
                | SymbolicAluOp::I32LtU
                    if lhs == rhs =>
                {
                    let a_tm = lhs
                        .to_hol_term(cpb.arena_mut())
                        .map_err(|e| format!("to_hol_term: {e:?}"))?;
                    let step = cpb.alu_id(*op, a_tm);
                    Ok(Some((WrappingI32Expr::Const(0), step)))
                }
                SymbolicAluOp::I32And | SymbolicAluOp::I32Or if lhs == rhs => {
                    let a_tm = lhs
                        .to_hol_term(cpb.arena_mut())
                        .map_err(|e| format!("to_hol_term: {e:?}"))?;
                    let step = cpb.alu_id(*op, a_tm);
                    Ok(Some(((**lhs).clone(), step)))
                }
                SymbolicAluOp::I32Eq | SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU
                    if lhs == rhs =>
                {
                    let a_tm = lhs
                        .to_hol_term(cpb.arena_mut())
                        .map_err(|e| format!("to_hol_term: {e:?}"))?;
                    let step = cpb.alu_id(*op, a_tm);
                    Ok(Some((WrappingI32Expr::Const(1), step)))
                }
                _ => Ok(None),
            }
        }
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => Ok(None),
    }
}

fn chain_opt(cpb: &mut CompressPb<'_>, a: Option<u32>, b: Option<u32>) -> Option<u32> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(sa), Some(sb)) => Some(cpb.pb.trans(sa, sb)),
    }
}

fn normalize_expr_with_defs(
    cpb: &mut CompressPb<'_>,
    expr: &WrappingI32Expr,
    defs: &[DefConstAbstraction],
    fuel: &mut usize,
) -> Result<(WrappingI32Expr, Option<u32>), String> {
    if *fuel == 0 {
        return Err("normalization fuel exhausted".to_owned());
    }
    *fuel -= 1;

    // 1. Top-down match invented `DefConst` abstractions FIRST so internal motif
    //    AST nodes never need to be traversed or serialized into the `.holb` pool!
    if let Some((next, step)) = try_apply_def_const(cpb, expr, defs)? {
        let (nf, rest) = normalize_expr_with_defs(cpb, &next, defs, fuel)?;
        return Ok((nf, chain_opt(cpb, Some(step), rest)));
    }

    // 2. Recursively normalize children.
    let (cur, child_eq) = match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => (expr.clone(), None),
        WrappingI32Expr::UnaryEqz(arg) => {
            let (na, eq_a) = normalize_expr_with_defs(cpb, arg, defs, fuel)?;
            if let Some(ea) = eq_a {
                let z = cpb.arena_mut().intern_term(TermKind::U32Lit(0));
                let rz = cpb.refl(z);
                let cong = cpb.wasm_step_cong(SymbolicAluOp::I32Eqz, ea, rz);
                (WrappingI32Expr::UnaryEqz(Box::new(na)), Some(cong))
            } else {
                (expr.clone(), None)
            }
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            let (nl, eq_l) = normalize_expr_with_defs(cpb, lhs, defs, fuel)?;
            let (nr, eq_r) = normalize_expr_with_defs(cpb, rhs, defs, fuel)?;
            if eq_l.is_some() || eq_r.is_some() {
                let sl = match eq_l {
                    Some(s) => s,
                    None => {
                        let tm = lhs
                            .to_hol_term(cpb.arena_mut())
                            .map_err(|e| format!("to_hol_term: {e:?}"))?;
                        cpb.refl(tm)
                    }
                };
                let sr = match eq_r {
                    Some(s) => s,
                    None => {
                        let tm = rhs
                            .to_hol_term(cpb.arena_mut())
                            .map_err(|e| format!("to_hol_term: {e:?}"))?;
                        cpb.refl(tm)
                    }
                };
                let cong = cpb.wasm_step_cong(*op, sl, sr);
                (
                    WrappingI32Expr::BinOp {
                        op: *op,
                        lhs: Box::new(nl),
                        rhs: Box::new(nr),
                    },
                    Some(cong),
                )
            } else {
                (expr.clone(), None)
            }
        }
    };

    // 3. Try invented `DefConst` again on post-child-normalized root.
    if let Some((next, step)) = try_apply_def_const(cpb, &cur, defs)? {
        let eq1 = chain_opt(cpb, child_eq, Some(step));
        let (nf, rest) = normalize_expr_with_defs(cpb, &next, defs, fuel)?;
        return Ok((nf, chain_opt(cpb, eq1, rest)));
    }

    // 4. Try foundational `AluIdentity` / `AluStepEval` at the root.
    if let Some((next, step)) = try_root_foundational_step(cpb, &cur)? {
        let eq1 = chain_opt(cpb, child_eq, Some(step));
        let (nf, rest) = normalize_expr_with_defs(cpb, &next, defs, fuel)?;
        return Ok((nf, chain_opt(cpb, eq1, rest)));
    }

    Ok((cur, child_eq))
}

/// Computes the foundational normal form of `expr` (pure Rust, no proof emission)
/// using the exact same `AluIdentity` + `AluStepEval` rules as the proof emitter.
pub fn simplify_wrapping_i32_foundational(expr: &WrappingI32Expr) -> WrappingI32Expr {
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => expr.clone(),
        WrappingI32Expr::UnaryEqz(a) => {
            let na = simplify_wrapping_i32_foundational(a);
            if let WrappingI32Expr::Const(v) = na {
                return WrappingI32Expr::Const(SymbolicAluOp::I32Eqz.eval(v, 0));
            }
            WrappingI32Expr::UnaryEqz(Box::new(na))
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            let nl = simplify_wrapping_i32_foundational(lhs);
            let nr = simplify_wrapping_i32_foundational(rhs);
            if let (WrappingI32Expr::Const(a), WrappingI32Expr::Const(b)) = (&nl, &nr) {
                return WrappingI32Expr::Const(op.eval(*a, *b));
            }
            match op {
                SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU
                    if matches!(nr, WrappingI32Expr::Const(0)) =>
                {
                    nl
                }
                SymbolicAluOp::I32Mul if matches!(nr, WrappingI32Expr::Const(1)) => nl,
                SymbolicAluOp::I32Sub
                | SymbolicAluOp::I32Xor
                | SymbolicAluOp::I32Ne
                | SymbolicAluOp::I32LtU
                    if nl == nr =>
                {
                    WrappingI32Expr::Const(0)
                }
                SymbolicAluOp::I32And | SymbolicAluOp::I32Or if nl == nr => nl,
                SymbolicAluOp::I32Eq | SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU
                    if nl == nr =>
                {
                    WrappingI32Expr::Const(1)
                }
                _ => WrappingI32Expr::BinOp {
                    op: *op,
                    lhs: Box::new(nl),
                    rhs: Box::new(nr),
                },
            }
        }
    }
}

/// Proves `(\binders. lhs) = (\binders. rhs)` using foundational axioms only
/// (uncompressed baseline, zero invented `DefConst` citations).
pub fn prove_expr_uncompressed(
    binders: &[u32],
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
) -> Result<CompressedProofArtifact, String> {
    prove_expr_with_def_consts(binders, lhs, rhs, &[])
}

/// Proves `(\binders. lhs) = (\binders. rhs)` compressing recurring subterms via
/// admitted invented `DefConstAbstraction`s (`fold_thm` + `simp_thm`).
///
/// Always produces the **bit-identical canonical `thm_hash`** as `prove_expr_uncompressed`.
pub fn prove_expr_with_def_consts(
    binders: &[u32],
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
    defs: &[DefConstAbstraction],
) -> Result<CompressedProofArtifact, String> {
    lhs.check_well_formed(binders)?;
    rhs.check_well_formed(binders)?;
    let expected_thm_hash = expected_symbolic_rewrite_thm_hash(lhs, rhs, binders)
        .map_err(|e| format!("expected_symbolic_rewrite_thm_hash: {e:?}"))?;

    // Order definitions largest-pattern-first so the most compressive abstraction wins.
    let mut ordered_defs: Vec<DefConstAbstraction> = defs.to_vec();
    ordered_defs.sort_by(|a, b| {
        b.pattern
            .node_count()
            .cmp(&a.pattern.node_count())
            .then_with(|| a.const_id.cmp(&b.const_id))
    });

    let mut arena = HolArena::new();
    let tu32 = arena.ty_u32();
    let mut cpb = CompressPb::new(&mut arena);
    let mut fuel = 16_384usize;

    let (nf_l, eq_l) = normalize_expr_with_defs(&mut cpb, lhs, &ordered_defs, &mut fuel)?;
    let (nf_r, eq_r) = normalize_expr_with_defs(&mut cpb, rhs, &ordered_defs, &mut fuel)?;
    if nf_l != nf_r {
        return Err(format!(
            "cannot prove `{lhs} = {rhs}`: normal forms differ (`{nf_l}` vs `{nf_r}`)"
        ));
    }

    let eq_body = match (eq_l, eq_r) {
        (None, None) => {
            let tm = lhs
                .to_hol_term(cpb.arena_mut())
                .map_err(|e| format!("to_hol_term: {e:?}"))?;
            cpb.refl(tm)
        }
        (Some(sl), None) => sl,
        (None, Some(sr)) => {
            let rhs_tm = rhs
                .to_hol_term(cpb.arena_mut())
                .map_err(|e| format!("to_hol_term: {e:?}"))?;
            cpb.pb.sym(sr, rhs_tm, tu32)
        }
        (Some(sl), Some(sr)) => {
            let rhs_tm = rhs
                .to_hol_term(cpb.arena_mut())
                .map_err(|e| format!("to_hol_term: {e:?}"))?;
            let sr_sym = cpb.pb.sym(sr, rhs_tm, tu32);
            cpb.pb.trans(sl, sr_sym)
        }
    };

    let mut cur = eq_body;
    for &b in binders.iter().rev() {
        cur = cpb.pb.abs(b, tu32, cur);
    }

    let proof_op_count = cpb.pb.ops().len();
    let used_def_consts: Vec<u32> = cpb.used_def_consts.iter().copied().collect();
    let def_const_fold_count = cpb.def_const_fold_count;
    let holb = cpb
        .pb
        .encode_holb()
        .map_err(|e| format!("encode_holb failed: {e:?}"))?;

    Ok(CompressedProofArtifact {
        binders: binders.to_vec(),
        lhs: lhs.clone(),
        rhs: rhs.clone(),
        expected_thm_hash,
        holb,
        proof_op_count,
        used_def_consts,
        def_const_fold_count,
    })
}

/// Admits a conservative `ProofOp::DefConst` abstraction (`C = \v0..v_{k-1}. P`)
/// together with its derived folding theorem (`⊢ P(x0..) = C x0..`) and
/// simplification theorem (`⊢ C x0.. = S(x0..)`), enforcing:
/// - closed RHS (zero free term variables)
/// - zero out-of-range free type variables (`ty_arity = 0`)
/// - acyclic constant dependencies
/// - canonical RHS deduplication (reusing existing `const_id` & `thm_hash` when an
///   alpha-equivalent abstraction already exists in `registry` or `core`).
pub fn admit_invented_def_const(
    core: &mut Core,
    registry: &mut DefConstRegistry,
    name: impl Into<String>,
    binders: &[u32],
    pattern: &WrappingI32Expr,
    simplified: &WrappingI32Expr,
) -> Result<DefConstAbstraction, InventionRejection> {
    let name = name.into();
    pattern
        .check_well_formed(binders)
        .map_err(InventionRejection::CoreError)?;
    simplified
        .check_well_formed(binders)
        .map_err(InventionRejection::CoreError)?;

    // Alpha-canonicalize binder IDs to `[0, 1, ..., k-1]` so `fold_thm` and `simp_thm`
    // are canonical even if callers pass renamed binders like `[7, 3]`.
    let canon_binders: Vec<u32> = (0..binders.len() as u32).collect();
    let mut rename_env = BTreeMap::new();
    for (idx, &old_b) in binders.iter().enumerate() {
        rename_env.insert(old_b, WrappingI32Expr::Var(idx as u32));
    }
    let pattern_canon = pattern.substitute(&rename_env);
    let simplified_canon = simplified.substitute(&rename_env);
    let binders = &canon_binders[..];
    let pattern = &pattern_canon;
    let simplified = &simplified_canon;

    // Build closed lambda RHS `\b0 ... b_{k-1}. pattern` and compute its canonical hash.
    let mut def_arena = HolArena::new();
    let rhs_lam = pattern
        .to_closed_hol_lambda(&mut def_arena, binders)
        .map_err(|e| InventionRejection::CoreError(format!("to_closed_hol_lambda: {e:?}")))?;
    let canon_hash = canonical_def_rhs_hash(&def_arena, rhs_lam)
        .map_err(|e| InventionRejection::CoreError(format!("canonical_def_rhs_hash: {e:?}")))?;

    // 1. Canonical deduplication against registry!
    if let Some(existing) = registry.lookup_by_rhs_hash(&canon_hash) {
        let mut reused = existing.clone();
        reused.reused_existing = true;
        return Ok(reused);
    }

    // 2. Canonical deduplication against already-admitted constants in `Core`!
    let (const_id, def_thm_hash, def_holb, def_proof_ops, reused_core_def) =
        if let Some((existing_id, existing_def_thm)) =
            find_existing_core_def_const_by_rhs(core, INVENTED_DEF_CONST_BASE_ID, canon_hash)
        {
            (existing_id, existing_def_thm, Vec::new(), 0usize, true)
        } else {
            let cid = registry.allocate_fresh_id(core);
            let _ = validate_def_const_rhs(&mut def_arena, cid, 0, rhs_lam)?;
            let mut pb = ProofBuilder::new(&mut def_arena);
            pb.def_const(cid, 0, rhs_lam);
            let ops_len = pb.ops().len();
            let holb = pb
                .encode_holb()
                .map_err(|e| InventionRejection::CoreError(format!("encode def_const: {e:?}")))?;
            let entry = core
                .admit(&holb, Relationship::Theorem)
                .map_err(|e| InventionRejection::CoreError(format!("admit def_const: {e}")))?;
            let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
            if bad != 0 {
                return Err(InventionRejection::ForbiddenAxioms {
                    label: format!("DefConst({name})"),
                    forbidden_bits: bad,
                });
            }
            (cid, entry.thm_hash, holb, ops_len, false)
        };

    // 3. Derive & admit folding/simplification theorem through `C`:
    //    `⊢ pattern(x0..x_{k-1}) = simplified(x0..x_{k-1})`
    //    proved by unfolding `RefThm(def_thm)` (`C x0.. = pattern`), folding via `Sym`
    //    (`pattern = C x0..`), simplifying `C x0.. = simplified`, and composing via `Trans`!
    //    Every downstream proof citing `fold_thm_hash` pays only 1 `RefThm` + 1 `InstTerm`
    //    and transitively depends on `def_thm_hash` in `Core`'s ledger `used_thms`!
    let (fold_thm_hash, fold_holb, fold_proof_ops) = {
        let mut a = HolArena::new();
        let tu32 = a.ty_u32();
        let rhs_tm = pattern
            .to_closed_hol_lambda(&mut a, binders)
            .map_err(|e| InventionRejection::CoreError(format!("fold rhs_tm: {e:?}")))?;
        let c_tm = a.mk_const0(const_id);
        let arg_fvars: Vec<TermId> = binders.iter().map(|&b| a.mk_fvar(b, tu32)).collect();
        let mut c_app = c_tm;
        for &v in &arg_fvars {
            c_app = a.mk_app(c_app, v);
        }
        let pat_tm = pattern
            .to_hol_term(&mut a)
            .map_err(|e| InventionRejection::CoreError(format!("fold pat_tm: {e:?}")))?;
        let simp_tm = simplified
            .to_hol_term(&mut a)
            .map_err(|e| InventionRejection::CoreError(format!("fold simp_tm: {e:?}")))?;

        let mut cpb = CompressPb::new(&mut a);
        let mut unfold = cpb.ref_thm(def_thm_hash);
        let mut cur_abs = rhs_tm;
        for &v in &arg_fvars {
            let rv = cpb.refl(v);
            let comb = cpb.pb.mk_comb(unfold, rv);
            let beta = cpb.pb.beta(cur_abs, v);
            unfold = cpb.pb.trans(comb, beta);
            let TermKind::Abs(_, body) = *cpb
                .pb
                .arena()
                .terms
                .get(cur_abs)
                .map_err(|e| InventionRejection::CoreError(format!("fold abs: {e:?}")))?
            else {
                return Err(InventionRejection::CoreError(
                    "expected abstraction while building fold/simp theorem".to_owned(),
                ));
            };
            cur_abs = instantiate_bvar(cpb.arena_mut(), body, 0, v);
        }

        let mut fuel = 16_384usize;
        let (nf_p, eq_p) = normalize_expr_with_defs(&mut cpb, pattern, &[], &mut fuel)
            .map_err(InventionRejection::CoreError)?;
        let (nf_s, eq_s) = normalize_expr_with_defs(&mut cpb, simplified, &[], &mut fuel)
            .map_err(InventionRejection::CoreError)?;
        if nf_p != nf_s {
            return Err(InventionRejection::CoreError(format!(
                "invented DefConst `{name}` simplification unprovable: `{nf_p}` != `{nf_s}`"
            )));
        }

        let body_eq = match (eq_p, eq_s) {
            (None, None) => cpb.refl(pat_tm),
            (Some(sp), None) => sp,
            (None, Some(ss)) => cpb.pb.sym(ss, simp_tm, tu32),
            (Some(sp), Some(ss)) => {
                let ss_sym = cpb.pb.sym(ss, simp_tm, tu32);
                cpb.pb.trans(sp, ss_sym)
            }
        };
        // Route strictly through `C x0..`: `pattern = C x0.. = simplified`!
        let fold_to_c = cpb.pb.sym(unfold, c_app, tu32);
        let c_to_simp = cpb.pb.trans(unfold, body_eq);
        let _fold_simp = cpb.pb.trans(fold_to_c, c_to_simp);

        let ops_len = cpb.pb.ops().len();
        let holb = cpb
            .pb
            .encode_holb()
            .map_err(|e| InventionRejection::CoreError(format!("encode fold_thm: {e:?}")))?;

        let fold_concl = cpb.arena_mut().mk_eq_typed(tu32, pat_tm, simp_tm);
        let expected_fold_hash = hash_thm_concl(cpb.pb.arena(), fold_concl)
            .map_err(|e| InventionRejection::CoreError(format!("fold hash: {e:?}")))?;

        if core
            .by_thm(&expected_fold_hash)
            .is_some_and(|e| e.relationship == Relationship::Theorem)
        {
            (expected_fold_hash, holb, ops_len)
        } else {
            let entry = core
                .admit(&holb, Relationship::Theorem)
                .map_err(|e| InventionRejection::CoreError(format!("admit fold_thm: {e}")))?;
            let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
            if bad != 0 {
                return Err(InventionRejection::ForbiddenAxioms {
                    label: format!("DefConstFoldSimp({name})"),
                    forbidden_bits: bad,
                });
            }
            debug_assert_eq!(entry.thm_hash, expected_fold_hash);
            (entry.thm_hash, holb, ops_len)
        }
    };

    let abstraction = DefConstAbstraction {
        name,
        const_id,
        binders: binders.to_vec(),
        pattern: pattern.clone(),
        simplified: simplified.clone(),
        canonical_rhs_hash: canon_hash,
        def_thm_hash,
        fold_thm_hash,
        def_holb,
        fold_holb,
        def_proof_ops,
        fold_proof_ops,
        reused_existing: reused_core_def,
    };
    registry.insert(abstraction.clone());
    Ok(abstraction)
}

// ============================================================================
// Negative-Control Raw `.holb` Proof Builders (For Guard + `Core::admit` Tests)
// ============================================================================

/// Builds a raw `.holb` `DefConst` whose RHS contains a free term variable `FVar(0, U32)`.
/// Must be rejected by `Core::admit` with `CoreError::Hol(HolError::NonClosedDef)`.
pub fn build_open_fvar_def_const_holb(const_id: u32) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let u = arena.ty_u32();
    let fx = arena.mk_fvar(0, u);
    let z = arena.intern_term(TermKind::U32Lit(0));
    let rhs = mk_wasm_step_term(&mut arena, SymbolicAluOp::I32Add.opcode_byte(), fx, z);
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(const_id, 0, rhs);
    pb.encode_holb()
}

/// Builds a raw `.holb` `DefConst` with `ty_arity = 0` whose RHS references `TypeKind::Var(0)`.
/// Must be rejected by `Core::admit` with `CoreError::Hol(HolError::FreeTypeVarInDef)`.
pub fn build_free_tyvar_def_const_holb(const_id: u32) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let tv0 = arena.ty_var(0);
    let b0 = arena.mk_bvar(0, tv0);
    let rhs = arena.mk_abs(tv0, b0);
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(const_id, 0, rhs);
    pb.encode_holb()
}

/// Builds a raw `.holb` self-cyclic `DefConst` whose RHS references `Const(const_id, [])`.
/// Must be rejected by `Core::admit` with `CoreError::Hol(HolError::UnknownConst(const_id))`.
pub fn build_self_cyclic_def_const_holb(const_id: u32) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let self_ref = arena.mk_const0(const_id);
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(const_id, 0, self_ref);
    pb.encode_holb()
}

/// Builds a raw `.holb` `DefType` pointing at a non-existent witness step (`InvalidThmRef`).
pub fn build_def_type_missing_witness_holb(
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_type(ty_id, 0, abs_id, rep_id, 0);
    pb.encode_holb()
}

/// Builds a raw `.holb` `DefType` whose witness carries an unclosed `Assume` hypothesis
/// (`UnclosedHypotheses`).
pub fn build_def_type_open_hyp_witness_holb(
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let u = arena.ty_u32();
    let b0 = arena.mk_bvar(0, u);
    let eq0 = arena.mk_eq_typed(u, b0, b0);
    let pred = arena.mk_abs(u, eq0);
    let z = arena.intern_term(TermKind::U32Lit(0));
    let p_z = arena.mk_app(pred, z);
    let mut pb = ProofBuilder::new(&mut arena);
    let hyp = pb.assume(p_z);
    pb.def_type(ty_id, 0, abs_id, rep_id, hyp);
    pb.encode_holb()
}

/// Builds a raw `.holb` `DefType` whose witness conclusion is NOT an application (`C_TRUE`)
/// (`NotApplication`).
pub fn build_def_type_non_app_witness_holb(
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
    truth_thm_hash: Hash,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    let w = pb.ref_thm(truth_thm_hash);
    pb.def_type(ty_id, 0, abs_id, rep_id, w);
    pb.encode_holb()
}

/// Builds a raw `.holb` `DefType` whose witness predicate contains a free term variable `FVar`
/// (`NonClosedDef`).
pub fn build_def_type_open_pred_witness_holb(
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
) -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    let w = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
        SymbolicAluOp::I32Add,
    )));
    pb.def_type(ty_id, 0, abs_id, rep_id, w);
    pb.encode_holb()
}

/// Verifies `holb` fails `Core::admit` (utility for negative-control assertions).
pub fn admit_expect_core_err(core: &mut Core, holb: &[u8]) -> Result<CoreError, String> {
    match core.admit(holb, Relationship::Theorem) {
        Ok(e) => Err(format!(
            "expected Core::admit rejection, but theorem {:?} was admitted",
            e.thm_hash
        )),
        Err(err) => Ok(err),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use holw_core::core::Core;

    #[test]
    fn pr28_def_const_fold_and_compress_preserves_thm_hash() {
        let mut core = Core::in_memory();
        let mut reg = DefConstRegistry::default();
        let x = WrappingI32Expr::var(0);
        let motif = WrappingI32Expr::i32_shr_u(
            WrappingI32Expr::i32_shl(
                WrappingI32Expr::i32_mul(
                    WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_sub(x.clone(), x.clone())),
                    WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_ne(x.clone(), x.clone())),
                ),
                WrappingI32Expr::i32_xor(x.clone(), x.clone()),
            ),
            WrappingI32Expr::i32_lt_u(x.clone(), x.clone()),
        );
        let abs = admit_invented_def_const(&mut core, &mut reg, "motif_id", &[0], &motif, &x)
            .expect("admit DefConst");
        assert!(!abs.reused_existing);

        // Alpha-equivalent re-proposal (using var 7 instead of var 0!) must deduplicate!
        let mut env = BTreeMap::new();
        env.insert(0, WrappingI32Expr::var(7));
        let motif_alpha = motif.substitute(&env);
        let abs2 = admit_invented_def_const(
            &mut core,
            &mut reg,
            "motif_id_dup",
            &[7],
            &motif_alpha,
            &WrappingI32Expr::var(7),
        )
        .expect("dedup DefConst");
        assert!(abs2.reused_existing);
        assert_eq!(abs2.const_id, abs.const_id);
        assert_eq!(abs2.def_thm_hash, abs.def_thm_hash);

        // Compress a target theorem using the invented DefConst!
        let arg = WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(1));
        let mut env2 = BTreeMap::new();
        env2.insert(0, arg.clone());
        let target_lhs = motif.substitute(&env2);
        let before = prove_expr_uncompressed(&[0], &target_lhs, &arg).expect("before");
        let after = prove_expr_with_def_consts(&[0], &target_lhs, &arg, std::slice::from_ref(&abs))
            .expect("after");

        assert_eq!(before.expected_thm_hash, after.expected_thm_hash);
        assert!(after.holb.len() < before.holb.len());
        assert!(after.proof_op_count < before.proof_op_count);
        assert_eq!(after.used_def_consts, vec![abs.const_id]);
        assert_eq!(after.def_const_fold_count, 1);

        let entry = core
            .admit(&after.holb, Relationship::Theorem)
            .expect("admit compressed proof");
        assert_eq!(entry.thm_hash, before.expected_thm_hash);

        // Verify kernel scanner decodes it back!
        let decoded = extract_wasm_step_theorem_from_kernel(&core, &entry.thm_hash)
            .expect("decode from kernel");
        assert_eq!(decoded.lhs, target_lhs);
        assert_eq!(decoded.rhs, arg);
    }
}
