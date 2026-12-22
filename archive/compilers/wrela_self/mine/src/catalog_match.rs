//! Op `0x03 CATALOG_MATCH` (Lock 2 §3.3 & §6.4): one-way discrimination-tree match over
//! coordinator-supplied `UIX2` index bytes (`<= 10 ms` warm on 1,000+ entries).

use std::cmp::Reverse;
use std::collections::BTreeMap;

use holw_sdk::v2::{
    sha512, Digest128, V2Term, V2Type, DIGEST_ALG_NAME_V2, V2_CONST_EQ, V2_TY_BOOL, V2_TY_FUN,
    V2_TY_IND,
};

use crate::falsify::decode_canon_term;
use crate::json::{escape_json_str, hex_encode, push_u64_json};
use crate::wire::{BinReader, BinWriter, MineAuthorityGate, WireError};

pub const MAGIC_UIX2: &[u8; 4] = b"UIX2";

// Lock 2 §3.3 primitive recognizers (both Stage 4 and Stage 5 logic IDs)
const C_FORALL_S4: u32 = 0x3000_0001;
const C_FORALL_S5: u32 = 0x3020_0065;
const C_IMP_S4: u32 = 0x0000_0066;
const C_IMP_S5: u32 = 0x3020_0063;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Uix2Entry {
    pub thm: Digest128,
    pub used_axioms: u32,
    pub reuse_count: u32,
    pub entry_id: u64,
    pub canon: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Uix2Index {
    pub ledger_tip: Digest128,
    pub mech_sha512: [u8; 64],
    pub entries: Vec<Uix2Entry>,
}

impl Uix2Index {
    pub fn encode(&self) -> Vec<u8> {
        let mut sorted = self.entries.clone();
        sorted.sort_by_key(|a| a.thm.0);
        let mut w = BinWriter::with_capacity(256 + sorted.len() * 180);
        w.push_raw(MAGIC_UIX2);
        w.push_u8(2);
        w.push_u8(2);
        w.push_le16(0);
        w.push_digest(&self.ledger_tip);
        w.push_raw(&self.mech_sha512);
        w.push_le32(sorted.len() as u32);
        for e in &sorted {
            w.push_digest(&e.thm);
            w.push_le32(e.used_axioms);
            w.push_le32(e.reuse_count);
            w.push_le64(e.entry_id);
            w.push_bytes(&e.canon);
        }
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_raw(4)? != MAGIC_UIX2 {
            return Err(WireError::BadMagic);
        }
        let ver = r.read_u8()?;
        let alg = r.read_u8()?;
        let rsv = r.read_le16()?;
        if ver != 2 || alg != 2 || rsv != 0 {
            return Err(WireError::ReservedNonZero);
        }
        let ledger_tip = r.read_digest()?;
        let ms = r.read_raw(64)?;
        let mut mech_sha512 = [0u8; 64];
        mech_sha512.copy_from_slice(ms);
        let n = r.read_le32()? as usize;
        let mut entries = Vec::with_capacity(n.min(65_536));
        for _ in 0..n {
            let thm = r.read_digest()?;
            let used_axioms = r.read_le32()?;
            let reuse_count = r.read_le32()?;
            let entry_id = r.read_le64()?;
            let canon = r.read_bytes()?.to_vec();
            entries.push(Uix2Entry {
                thm,
                used_axioms,
                reuse_count,
                entry_id,
                canon,
            });
        }
        r.expect_eof()?;
        Ok(Self {
            ledger_tip,
            mech_sha512,
            entries,
        })
    }

    pub fn index_key_hex(&self) -> String {
        let h = sha512(&self.ledger_tip.0);
        hex_encode(&h[..32])
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CatalogMatchMode {
    All = 0,
    Exact = 1,
    Instance = 2,
    Rewrite = 3,
    Backchain = 4,
}

impl CatalogMatchMode {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::All),
            1 => Some(Self::Exact),
            2 => Some(Self::Instance),
            3 => Some(Self::Rewrite),
            4 => Some(Self::Backchain),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogMatchRequest {
    pub goal_canon: Vec<u8>,
    pub uix2_bytes: Vec<u8>,
    pub mode: CatalogMatchMode,
    pub max_axioms: u32,
    pub limit: u32,
}

impl CatalogMatchRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(self.goal_canon.len() + self.uix2_bytes.len() + 24);
        w.push_bytes(&self.goal_canon);
        w.push_bytes(&self.uix2_bytes);
        w.push_u8(self.mode as u8);
        w.push_le32(self.max_axioms);
        w.push_le32(self.limit);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let goal_canon = r.read_bytes()?.to_vec();
        let uix2_bytes = r.read_bytes()?.to_vec();
        let m = r.read_u8()?;
        let mode = CatalogMatchMode::from_u8(m).ok_or(WireError::UnknownTag(m))?;
        let max_axioms = r.read_le32()?;
        let limit = r.read_le32()?;
        r.expect_eof()?;
        Ok(Self {
            goal_canon,
            uix2_bytes,
            mode,
            max_axioms,
            limit,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum MatchTier {
    Exact = 0,
    Instance = 1,
    Rewrite = 2,
    Backchain = 3,
}

impl MatchTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Exact => "exact",
            Self::Instance => "instance",
            Self::Rewrite => "rewrite",
            Self::Backchain => "backchain",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogHit {
    pub tier: MatchTier,
    pub rtl: bool,
    pub thm_hash: Digest128,
    pub entry_id: u64,
    pub used_axioms: u32,
    pub reuse_count: u32,
    pub term_nodes: usize,
    pub inst_type: Vec<(u16, String)>,
    pub inst_term: Vec<(u32, String, String)>,
    pub subgoals: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogMatchReport {
    pub goal: String,
    pub corpus_size: usize,
    pub index_key: String,
    pub hits: Vec<CatalogHit>,
    pub fuel_used: u64,
}

impl CatalogMatchReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"goal\":");
        escape_json_str(&self.goal, &mut out);
        out.push_str(&format!(",\"corpus_size\":{},\"index_key\":", self.corpus_size));
        escape_json_str(&self.index_key, &mut out);
        out.push_str(",\"hits\":[");
        for (i, h) in self.hits.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"kind\":");
            escape_json_str(h.tier.as_str(), &mut out);
            out.push_str(&format!(",\"rtl\":{},\"thm_hash\":", h.rtl));
            escape_json_str(&h.thm_hash.to_hex(), &mut out);
            out.push_str(&format!(
                ",\"entry_id\":{},\"curated_advisory\":true,\"used_axioms\":{},\"reuse_count\":{},\"inst_type\":[",
                h.entry_id, h.used_axioms, h.reuse_count
            ));
            for (j, (tv, ty_s)) in h.inst_type.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str(&format!("[{tv},"));
                escape_json_str(ty_s, &mut out);
                out.push(']');
            }
            out.push_str("],\"inst_term\":[");
            for (j, (fv, ty_s, tm_s)) in h.inst_term.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str(&format!("[{fv},"));
                escape_json_str(ty_s, &mut out);
                out.push(',');
                escape_json_str(tm_s, &mut out);
                out.push(']');
            }
            out.push_str("],\"subgoals\":[");
            for (j, sg) in h.subgoals.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                escape_json_str(sg, &mut out);
            }
            out.push_str("]}");
        }
        out.push_str("],\"error\":null,\"fuel_used\":");
        push_u64_json(self.fuel_used, &mut out);
        out.push_str("}\n");
        out
    }
}

// ============================================================================
// Discrimination Tree (Pre-Order Keys: C(ext,n), A, L, B(i), F(id), Wildcard)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum DiscSym {
    Const(u32, u16),
    App,
    Lam,
    BVar(u32),
    FVar(u32),
    Wild,
}

#[derive(Debug, Clone)]
struct IndexedPattern {
    entry_idx: usize,
    kind: PatternKind,
    pattern: V2Term,
    subgoals: Vec<V2Term>,
    nodes: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PatternKind {
    Body,
    Rewrite { rtl: bool },
    Backchain,
}

#[derive(Default)]
struct DiscNode {
    children: BTreeMap<DiscSym, DiscNode>,
    leaves: Vec<usize>,
}

impl DiscNode {
    fn insert(&mut self, keys: &[DiscSym], pat_idx: usize) {
        let mut cur = self;
        for &k in keys {
            cur = cur.children.entry(k).or_default();
        }
        cur.leaves.push(pat_idx);
    }

    /// Retrieve candidate pattern indices whose pre-order key matches the rigid `goal` term.
    fn query_rigid(&self, goal: &V2Term, out: &mut Vec<usize>, fuel: &mut u64) {
        let mut syms = Vec::with_capacity(32);
        term_to_rigid_syms(goal, &mut syms);
        let mut skip_spans = vec![0usize; syms.len()];
        compute_skip_spans(goal, 0, &mut skip_spans);
        self.walk_rigid(&syms, &skip_spans, 0, out, fuel);
    }

    fn walk_rigid(
        &self,
        syms: &[DiscSym],
        skips: &[usize],
        pos: usize,
        out: &mut Vec<usize>,
        fuel: &mut u64,
    ) {
        if *fuel == 0 {
            return;
        }
        *fuel -= 1;
        if pos == syms.len() {
            out.extend_from_slice(&self.leaves);
            return;
        }
        // 1. Exact symbol match
        if let Some(child) = self.children.get(&syms[pos]) {
            child.walk_rigid(syms, skips, pos + 1, out, fuel);
        }
        // 2. Pattern wildcard skips the entire subterm rooted at `pos`
        if let Some(wild) = self.children.get(&DiscSym::Wild) {
            let next_pos = skips[pos];
            wild.walk_rigid(syms, skips, next_pos, out, fuel);
        }
    }
}

/// Pre-compiled discrimination tree over a `Uix2Index` for fast `< 10 ms` warm queries.
pub struct DiscriminationIndex {
    pub uix2: Uix2Index,
    patterns: Vec<IndexedPattern>,
    root: DiscNode,
}

impl DiscriminationIndex {
    pub fn build(uix2: Uix2Index) -> Self {
        let mut patterns = Vec::with_capacity(uix2.entries.len() * 2);
        let mut root = DiscNode::default();

        for (entry_idx, ent) in uix2.entries.iter().enumerate() {
            let Ok(term) = decode_canon_term(&ent.canon) else {
                continue;
            };
            let nodes = count_term_nodes(&term);
            let mut next_fv = 1_000_000u32;
            let body = strip_foralls_to_fvars(&term, &mut next_fv);

            // 1. Body pattern (exact / instance)
            let mut keys = Vec::with_capacity(32);
            term_to_pattern_syms(&body, &mut keys);
            let pid = patterns.len();
            patterns.push(IndexedPattern {
                entry_idx,
                kind: PatternKind::Body,
                pattern: body.clone(),
                subgoals: Vec::new(),
                nodes,
            });
            root.insert(&keys, pid);

            // 2. Rewrite patterns (both sides of Eq)
            if let Some((lhs, rhs)) = view_eq(&body) {
                for (rtl, side) in [(false, lhs), (true, rhs)] {
                    keys.clear();
                    term_to_pattern_syms(side, &mut keys);
                    let pid_rw = patterns.len();
                    patterns.push(IndexedPattern {
                        entry_idx,
                        kind: PatternKind::Rewrite { rtl },
                        pattern: side.clone(),
                        subgoals: Vec::new(),
                        nodes,
                    });
                    root.insert(&keys, pid_rw);
                }
            }

            // 3. Backchain pattern (Q of imp(P1, ... imp(Pk, Q)))
            let (hyps, head) = view_imp_chain(&body);
            if !hyps.is_empty() {
                keys.clear();
                term_to_pattern_syms(head, &mut keys);
                let pid_bc = patterns.len();
                patterns.push(IndexedPattern {
                    entry_idx,
                    kind: PatternKind::Backchain,
                    pattern: head.clone(),
                    subgoals: hyps,
                    nodes,
                });
                root.insert(&keys, pid_bc);
            }
        }

        Self {
            uix2,
            patterns,
            root,
        }
    }

    pub fn query(
        &self,
        goal: &V2Term,
        mode: CatalogMatchMode,
        max_axioms: u32,
        limit: usize,
        fuel_budget: u64,
    ) -> CatalogMatchReport {
        let mut fuel = fuel_budget.max(10_000);
        let init_fuel = fuel;
        let mut cand_ids = Vec::new();
        self.root.query_rigid(goal, &mut cand_ids, &mut fuel);

        let mut hits = Vec::new();
        for pid in cand_ids {
            if fuel == 0 {
                break;
            }
            let pat = &self.patterns[pid];
            let ent = &self.uix2.entries[pat.entry_idx];
            if ent.used_axioms > max_axioms {
                continue;
            }
            match (mode, pat.kind) {
                (CatalogMatchMode::Exact | CatalogMatchMode::Instance, PatternKind::Body)
                | (CatalogMatchMode::Rewrite, PatternKind::Rewrite { .. })
                | (CatalogMatchMode::Backchain, PatternKind::Backchain)
                | (CatalogMatchMode::All, _) => {}
                _ => continue,
            }

            let mut ty_subst = BTreeMap::new();
            let mut tm_subst = BTreeMap::new();
            if match_one_way(&pat.pattern, goal, 0, &mut ty_subst, &mut tm_subst, &mut fuel) {
                let (tier, rtl) = match pat.kind {
                    PatternKind::Body => {
                        if ty_subst.is_empty() && tm_subst.is_empty() {
                            (MatchTier::Exact, false)
                        } else {
                            (MatchTier::Instance, false)
                        }
                    }
                    PatternKind::Rewrite { rtl } => (MatchTier::Rewrite, rtl),
                    PatternKind::Backchain => (MatchTier::Backchain, false),
                };
                if mode == CatalogMatchMode::Exact && tier != MatchTier::Exact {
                    continue;
                }
                if mode == CatalogMatchMode::Instance && tier != MatchTier::Instance {
                    continue;
                }
                let inst_type: Vec<(u16, String)> = ty_subst
                    .iter()
                    .map(|(&k, t)| (k, fmt_v2_type(t)))
                    .collect();
                let inst_term: Vec<(u32, String, String)> = tm_subst
                    .iter()
                    .map(|(&k, (ty, tm))| (k, fmt_v2_type(ty), fmt_v2_term(tm)))
                    .collect();
                let subgoals: Vec<String> = pat
                    .subgoals
                    .iter()
                    .map(|sg| fmt_v2_term(&apply_subst(sg, &ty_subst, &tm_subst)))
                    .collect();

                hits.push(CatalogHit {
                    tier,
                    rtl,
                    thm_hash: ent.thm,
                    entry_id: ent.entry_id,
                    used_axioms: ent.used_axioms,
                    reuse_count: ent.reuse_count,
                    term_nodes: pat.nodes,
                    inst_type,
                    inst_term,
                    subgoals,
                });
            }
        }

        // Lock 2 §3.3 total ranking order:
        // (tier, len(subgoals), used_axioms, -reuse_count, term_nodes, thm_hash bytes)
        hits.sort_by(|a, b| {
            (
                a.tier,
                a.subgoals.len(),
                a.used_axioms,
                Reverse(a.reuse_count),
                a.term_nodes,
                a.thm_hash.0,
            )
                .cmp(&(
                    b.tier,
                    b.subgoals.len(),
                    b.used_axioms,
                    Reverse(b.reuse_count),
                    b.term_nodes,
                    b.thm_hash.0,
                ))
        });
        hits.truncate(limit);

        CatalogMatchReport {
            goal: fmt_v2_term(goal),
            corpus_size: self.uix2.entries.len(),
            index_key: self.uix2.index_key_hex(),
            hits,
            fuel_used: init_fuel.saturating_sub(fuel),
        }
    }
}

/// Execute `0x03 CATALOG_MATCH` over coordinator-supplied `UIX2` index bytes.
pub fn run_catalog_match(
    req: &CatalogMatchRequest,
    fuel_budget: u64,
    gate: &mut MineAuthorityGate,
) -> Result<(CatalogMatchReport, u64), WireError> {
    let goal = decode_canon_term(&req.goal_canon)?;
    let uix2 = Uix2Index::decode(&req.uix2_bytes)?;
    let index = DiscriminationIndex::build(uix2);
    let report = index.query(&goal, req.mode, req.max_axioms, req.limit as usize, fuel_budget);
    let fuel_used = report.fuel_used;
    gate.emit_json(1, &report.to_json())?;
    Ok((report, fuel_used))
}

// ============================================================================
// One-Way First-Order Matcher & Term Helpers
// ============================================================================

fn term_to_pattern_syms(t: &V2Term, out: &mut Vec<DiscSym>) {
    match t {
        V2Term::FVar(_, _) => out.push(DiscSym::Wild),
        V2Term::BVar(i, _) => out.push(DiscSym::BVar(*i)),
        V2Term::Const(ext, tys) => out.push(DiscSym::Const(*ext, tys.len() as u16)),
        V2Term::App(f, a) => {
            out.push(DiscSym::App);
            term_to_pattern_syms(f, out);
            term_to_pattern_syms(a, out);
        }
        V2Term::Abs(_, body) => {
            out.push(DiscSym::Lam);
            term_to_pattern_syms(body, out);
        }
    }
}

fn term_to_rigid_syms(t: &V2Term, out: &mut Vec<DiscSym>) {
    match t {
        V2Term::FVar(id, _) => out.push(DiscSym::FVar(*id)),
        V2Term::BVar(i, _) => out.push(DiscSym::BVar(*i)),
        V2Term::Const(ext, tys) => out.push(DiscSym::Const(*ext, tys.len() as u16)),
        V2Term::App(f, a) => {
            out.push(DiscSym::App);
            term_to_rigid_syms(f, out);
            term_to_rigid_syms(a, out);
        }
        V2Term::Abs(_, body) => {
            out.push(DiscSym::Lam);
            term_to_rigid_syms(body, out);
        }
    }
}

fn compute_skip_spans(t: &V2Term, start: usize, spans: &mut [usize]) -> usize {
    let end = match t {
        V2Term::FVar(_, _) | V2Term::BVar(_, _) | V2Term::Const(_, _) => start + 1,
        V2Term::App(f, a) => {
            let mid = compute_skip_spans(f, start + 1, spans);
            compute_skip_spans(a, mid, spans)
        }
        V2Term::Abs(_, body) => compute_skip_spans(body, start + 1, spans),
    };
    spans[start] = end;
    end
}

fn match_type(pat: &V2Type, goal: &V2Type, ty_subst: &mut BTreeMap<u16, V2Type>) -> bool {
    match (pat, goal) {
        (V2Type::Var(v), g) => {
            if let Some(prev) = ty_subst.get(v) {
                prev == g
            } else {
                ty_subst.insert(*v, g.clone());
                true
            }
        }
        (V2Type::App(c1, a1), V2Type::App(c2, a2)) if c1 == c2 && a1.len() == a2.len() => {
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !match_type(x, y, ty_subst) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn has_bound_var_below(t: &V2Term, bound_depth: u32) -> bool {
    match t {
        V2Term::BVar(i, _) => *i < bound_depth,
        V2Term::FVar(_, _) | V2Term::Const(_, _) => false,
        V2Term::App(f, a) => has_bound_var_below(f, bound_depth) || has_bound_var_below(a, bound_depth),
        V2Term::Abs(_, body) => has_bound_var_below(body, bound_depth + 1),
    }
}

fn match_one_way(
    pat: &V2Term,
    goal: &V2Term,
    binder_depth: u32,
    ty_subst: &mut BTreeMap<u16, V2Type>,
    tm_subst: &mut BTreeMap<u32, (V2Type, V2Term)>,
    fuel: &mut u64,
) -> bool {
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    match (pat, goal) {
        (V2Term::FVar(pid, pty), g) => {
            if has_bound_var_below(g, binder_depth) {
                return false;
            }
            let inst_ty = apply_type_subst(pty, ty_subst);
            if let Some((_, prev)) = tm_subst.get(pid) {
                prev == g
            } else {
                tm_subst.insert(*pid, (inst_ty, g.clone()));
                true
            }
        }
        (V2Term::BVar(i1, t1), V2Term::BVar(i2, t2)) => i1 == i2 && match_type(t1, t2, ty_subst),
        (V2Term::Const(e1, a1), V2Term::Const(e2, a2)) if e1 == e2 && a1.len() == a2.len() => {
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !match_type(x, y, ty_subst) {
                    return false;
                }
            }
            true
        }
        (V2Term::App(f1, a1), V2Term::App(f2, a2)) => {
            match_one_way(f1, f2, binder_depth, ty_subst, tm_subst, fuel)
                && match_one_way(a1, a2, binder_depth, ty_subst, tm_subst, fuel)
        }
        (V2Term::Abs(d1, b1), V2Term::Abs(d2, b2)) => {
            match_type(d1, d2, ty_subst)
                && match_one_way(b1, b2, binder_depth + 1, ty_subst, tm_subst, fuel)
        }
        _ => false,
    }
}

fn apply_type_subst(ty: &V2Type, subst: &BTreeMap<u16, V2Type>) -> V2Type {
    match ty {
        V2Type::Var(v) => subst.get(v).cloned().unwrap_or(V2Type::Var(*v)),
        V2Type::App(c, args) => V2Type::App(
            *c,
            args.iter().map(|a| apply_type_subst(a, subst)).collect(),
        ),
    }
}

fn apply_subst(
    tm: &V2Term,
    ty_subst: &BTreeMap<u16, V2Type>,
    tm_subst: &BTreeMap<u32, (V2Type, V2Term)>,
) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => V2Term::BVar(*i, apply_type_subst(ty, ty_subst)),
        V2Term::FVar(id, ty) => {
            if let Some((_, repl)) = tm_subst.get(id) {
                repl.clone()
            } else {
                V2Term::FVar(*id, apply_type_subst(ty, ty_subst))
            }
        }
        V2Term::Const(ext, tys) => V2Term::Const(
            *ext,
            tys.iter().map(|t| apply_type_subst(t, ty_subst)).collect(),
        ),
        V2Term::App(f, a) => V2Term::app(
            apply_subst(f, ty_subst, tm_subst),
            apply_subst(a, ty_subst, tm_subst),
        ),
        V2Term::Abs(dom, body) => V2Term::abs(
            apply_type_subst(dom, ty_subst),
            apply_subst(body, ty_subst, tm_subst),
        ),
    }
}

fn strip_foralls_to_fvars(term: &V2Term, next_fv: &mut u32) -> V2Term {
    if let V2Term::App(f, arg) = term {
        if matches!(f.as_ref(), V2Term::Const(C_FORALL_S4 | C_FORALL_S5, _)) {
            if let V2Term::Abs(dom, body) = arg.as_ref() {
                let id = *next_fv;
                *next_fv = next_fv.saturating_add(1);
                let replaced = subst_bvar(body, 0, &V2Term::FVar(id, dom.clone()));
                return strip_foralls_to_fvars(&replaced, next_fv);
            }
        }
    }
    term.clone()
}

fn subst_bvar(t: &V2Term, d: u32, repl: &V2Term) -> V2Term {
    match t {
        V2Term::BVar(i, ty) => {
            if *i == d {
                repl.clone()
            } else if *i > d {
                V2Term::BVar(*i - 1, ty.clone())
            } else {
                V2Term::BVar(*i, ty.clone())
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => t.clone(),
        V2Term::App(f, a) => V2Term::app(subst_bvar(f, d, repl), subst_bvar(a, d, repl)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), subst_bvar(body, d + 1, repl)),
    }
}

fn view_eq(t: &V2Term) -> Option<(&V2Term, &V2Term)> {
    if let V2Term::App(f, rhs) = t {
        if let V2Term::App(eq_c, lhs) = f.as_ref() {
            if matches!(eq_c.as_ref(), V2Term::Const(V2_CONST_EQ, _)) {
                return Some((lhs, rhs));
            }
        }
    }
    None
}

fn view_imp_chain(mut t: &V2Term) -> (Vec<V2Term>, &V2Term) {
    let mut hyps = Vec::new();
    while let V2Term::App(f, q) = t {
        if let V2Term::App(imp_c, p) = f.as_ref() {
            if matches!(imp_c.as_ref(), V2Term::Const(C_IMP_S4 | C_IMP_S5, _)) {
                hyps.push(p.as_ref().clone());
                t = q;
                continue;
            }
        }
        break;
    }
    (hyps, t)
}

fn count_term_nodes(t: &V2Term) -> usize {
    match t {
        V2Term::BVar(_, _) | V2Term::FVar(_, _) | V2Term::Const(_, _) => 1,
        V2Term::App(f, a) => 1 + count_term_nodes(f) + count_term_nodes(a),
        V2Term::Abs(_, b) => 1 + count_term_nodes(b),
    }
}

pub fn fmt_v2_type(ty: &V2Type) -> String {
    match ty {
        V2Type::Var(v) => format!("'{v}"),
        V2Type::App(V2_TY_BOOL, a) if a.is_empty() => "bool".to_owned(),
        V2Type::App(V2_TY_IND, a) if a.is_empty() => "ind".to_owned(),
        V2Type::App(V2_TY_FUN, a) if a.len() == 2 => {
            format!("(fun {} {})", fmt_v2_type(&a[0]), fmt_v2_type(&a[1]))
        }
        V2Type::App(c, args) => {
            if args.is_empty() {
                format!("(T 0x{c:08x})")
            } else {
                let s: Vec<String> = args.iter().map(fmt_v2_type).collect();
                format!("(T 0x{c:08x} {})", s.join(" "))
            }
        }
    }
}

pub fn fmt_v2_term(tm: &V2Term) -> String {
    match tm {
        V2Term::BVar(i, ty) => format!("(bvar {i} {})", fmt_v2_type(ty)),
        V2Term::FVar(id, ty) => format!("(fvar {id} {})", fmt_v2_type(ty)),
        V2Term::Const(ext, tys) => {
            if tys.is_empty() {
                format!("(const 0x{ext:08x})")
            } else {
                let s: Vec<String> = tys.iter().map(fmt_v2_type).collect();
                format!("(const 0x{ext:08x} {})", s.join(" "))
            }
        }
        V2Term::App(f, a) => format!("(app {} {})", fmt_v2_term(f), fmt_v2_term(a)),
        V2Term::Abs(dom, body) => format!("(lam {} {})", fmt_v2_type(dom), fmt_v2_term(body)),
    }
}
