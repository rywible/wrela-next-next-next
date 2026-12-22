#![forbid(unsafe_code)]

//! Stage 5 M1 (`PR-53b`) Discrimination-Tree One-Way Theorem Matcher
//! (`wrela catalog match --goal --json`) with Warm `UIX2` Cache (Lock 2 §3.3).
//!
//! Implements `archive_provers::proof_sketch::LemmaOracle` cleanly along the
//! one-way Cargo DAG (`archive-discovery -> archive-provers`).

use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::fmt::{self, Write as _};
use std::fs;
use std::path::{Path, PathBuf};

use archive_provers::holes::{
    decode_canon_term, inst_bvar, is_closed, is_true_term, max_fvar_id, subst_fvars_in_term,
    subst_type_in_term, view_and, view_eq, view_forall, view_imp, FVarKey, HType, HTerm,
};
use archive_provers::proof_sketch::{LemmaOracle, MatchKind, OracleHit};
use holw_sdk::v2::{
    bytes_to_hex, canon_term, print_hol_v2_term, print_hol_v2_type, sha512, Digest128,
    ALLOWED_AXIOMS_V2, DIGEST_ALG_NAME_V2, DIGEST_ALG_V2, TAG_TM_ABS, TAG_TM_APP, TAG_TM_BVAR,
    TAG_TM_CONST, TAG_TM_FVAR, TAG_TY_APP, TAG_TY_VAR, V2_CONST_EQ, V2_TY_FUN, WIRE_VERSION_V2,
};

pub const MAGIC_UIX2: &[u8; 4] = b"UIX2";
pub const UNIFY_SCHEMA_VERSION: u32 = 1;

// ============================================================================
// Errors & Modes
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnifyError {
    pub code: &'static str,
    pub message: String,
}

impl UnifyError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for UnifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for UnifyError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatchMode {
    All,
    Exact,
    Instance,
    Rewrite,
    Backchain,
}

impl MatchMode {
    pub fn parse(s: &str) -> Result<Self, UnifyError> {
        match s {
            "all" => Ok(Self::All),
            "exact" => Ok(Self::Exact),
            "instance" => Ok(Self::Instance),
            "rewrite" => Ok(Self::Rewrite),
            "backchain" => Ok(Self::Backchain),
            other => Err(UnifyError::new(
                "E_BAD_MODE",
                format!(
                    "unknown match mode `{other}` (expected all|exact|instance|rewrite|backchain)"
                ),
            )),
        }
    }
}

// ============================================================================
// Indexed Entry & Warm Cache `UIX2` (Lock 2 §3.3)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnifyEntry {
    pub thm: [u8; 128],
    pub used_axioms: u32,
    pub reuse_count: u32,
    pub entry_id: u64,
    pub canon: Vec<u8>,
    pub canonical_name: Option<String>,
}

/// Canonical cache file path: `<cas>/v2/unify/<sha512hex(ledger_tip)[0:32]>.uix`.
pub fn uix2_cache_path(cas_dir: &Path, ledger_tip: &Digest128) -> PathBuf {
    let tip_s512_hex = bytes_to_hex(&sha512(&ledger_tip.0));
    let prefix = &tip_s512_hex[..32];
    cas_dir
        .join("v2")
        .join("unify")
        .join(format!("{prefix}.uix"))
}

pub fn compute_index_key(ledger_tip: &Digest128, mech_sha512: &[u8; 64]) -> String {
    let mut buf = [0u8; 192];
    buf[..128].copy_from_slice(&ledger_tip.0);
    buf[128..].copy_from_slice(mech_sha512);
    let h = sha512(&buf);
    bytes_to_hex(&h[..32])
}

pub fn encode_uix2(
    ledger_tip: &Digest128,
    mech_sha512: &[u8; 64],
    entries: &[UnifyEntry],
) -> Vec<u8> {
    let mut sorted: Vec<&UnifyEntry> = entries.iter().collect();
    sorted.sort_by_key(|a| a.thm);
    sorted.dedup_by(|a, b| a.thm == b.thm);

    let est_size = 204 + sorted.iter().map(|e| 148 + e.canon.len()).sum::<usize>();
    let mut out = Vec::with_capacity(est_size);
    out.extend_from_slice(MAGIC_UIX2);
    out.push(WIRE_VERSION_V2);
    out.push(DIGEST_ALG_V2);
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&ledger_tip.0);
    out.extend_from_slice(mech_sha512);
    out.extend_from_slice(&(sorted.len() as u32).to_le_bytes());
    for e in sorted {
        out.extend_from_slice(&e.thm);
        out.extend_from_slice(&e.used_axioms.to_le_bytes());
        out.extend_from_slice(&e.reuse_count.to_le_bytes());
        out.extend_from_slice(&e.entry_id.to_le_bytes());
        out.extend_from_slice(&(e.canon.len() as u32).to_le_bytes());
        out.extend_from_slice(&e.canon);
    }
    out
}

pub struct DecodedUix2 {
    pub ledger_tip: Digest128,
    pub mech_sha512: [u8; 64],
    pub entries: Vec<UnifyEntry>,
}

pub fn decode_uix2(bytes: &[u8]) -> Result<DecodedUix2, UnifyError> {
    if bytes.len() < 204 {
        return Err(UnifyError::new("E_UIX_DECODE", "truncated UIX2 header"));
    }
    if &bytes[0..4] != MAGIC_UIX2
        || bytes[4] != WIRE_VERSION_V2
        || bytes[5] != DIGEST_ALG_V2
        || bytes[6..8] != [0, 0]
    {
        return Err(UnifyError::new("E_UIX_DECODE", "invalid UIX2 header"));
    }
    let mut tip = [0u8; 128];
    tip.copy_from_slice(&bytes[8..136]);
    let mut mech_sha = [0u8; 64];
    mech_sha.copy_from_slice(&bytes[136..200]);
    let count = u32::from_le_bytes([bytes[200], bytes[201], bytes[202], bytes[203]]) as usize;
    let mut pos = 204usize;
    let mut entries = Vec::with_capacity(count.min(16384));
    for _ in 0..count {
        if pos + 148 > bytes.len() {
            return Err(UnifyError::new("E_UIX_DECODE", "truncated UIX2 entry"));
        }
        let mut thm = [0u8; 128];
        thm.copy_from_slice(&bytes[pos..pos + 128]);
        pos += 128;
        let used_axioms =
            u32::from_le_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]]);
        pos += 4;
        let reuse_count =
            u32::from_le_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]]);
        pos += 4;
        let entry_id = u64::from_le_bytes([
            bytes[pos],
            bytes[pos + 1],
            bytes[pos + 2],
            bytes[pos + 3],
            bytes[pos + 4],
            bytes[pos + 5],
            bytes[pos + 6],
            bytes[pos + 7],
        ]);
        pos += 8;
        let canon_len =
            u32::from_le_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]])
                as usize;
        pos += 4;
        if pos + canon_len > bytes.len() {
            return Err(UnifyError::new("E_UIX_DECODE", "truncated UIX2 canon bytes"));
        }
        let canon = bytes[pos..pos + canon_len].to_vec();
        pos += canon_len;
        entries.push(UnifyEntry {
            thm,
            used_axioms,
            reuse_count,
            entry_id,
            canon,
            canonical_name: None,
        });
    }
    if pos != bytes.len() {
        return Err(UnifyError::new("E_UIX_DECODE", "trailing bytes in UIX2"));
    }
    Ok(DecodedUix2 {
        ledger_tip: Digest128(tip),
        mech_sha512: mech_sha,
        entries,
    })
}

pub fn save_uix2_atomic(
    path: &Path,
    ledger_tip: &Digest128,
    mech_sha512: &[u8; 64],
    entries: &[UnifyEntry],
) -> Result<(), UnifyError> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| UnifyError::new("E_IO", format!("mkdir {}: {e}", parent.display())))?;
    }
    let encoded = encode_uix2(ledger_tip, mech_sha512, entries);
    let tmp = path.with_extension("uix.tmp");
    fs::write(&tmp, &encoded)
        .map_err(|e| UnifyError::new("E_IO", format!("write {}: {e}", tmp.display())))?;
    fs::rename(&tmp, path)
        .map_err(|e| UnifyError::new("E_IO", format!("rename {}: {e}", path.display())))?;
    Ok(())
}

// ============================================================================
// Zero-Allocation Canon Byte Scanner (Pre-Order Key Extraction)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum KeySym {
    Const(u32, u16),
    App,
    Abs,
    BVar(u32),
    FVar(u32),
    Wild,
}

fn skip_canon_type(b: &[u8], pos: usize) -> Option<usize> {
    let tag = *b.get(pos)?;
    match tag {
        TAG_TY_VAR => {
            if pos + 3 <= b.len() {
                Some(pos + 3)
            } else {
                None
            }
        }
        TAG_TY_APP => {
            if pos + 7 > b.len() {
                return None;
            }
            let n = u16::from_le_bytes([b[pos + 5], b[pos + 6]]) as usize;
            let mut cur = pos + 7;
            for _ in 0..n {
                cur = skip_canon_type(b, cur)?;
            }
            Some(cur)
        }
        _ => None,
    }
}

fn skip_canon_term(b: &[u8], pos: usize) -> Option<usize> {
    let tag = *b.get(pos)?;
    match tag {
        TAG_TM_BVAR | TAG_TM_FVAR => {
            if pos + 5 > b.len() {
                return None;
            }
            skip_canon_type(b, pos + 5)
        }
        TAG_TM_CONST => {
            if pos + 7 > b.len() {
                return None;
            }
            let n = u16::from_le_bytes([b[pos + 5], b[pos + 6]]) as usize;
            let mut cur = pos + 7;
            for _ in 0..n {
                cur = skip_canon_type(b, cur)?;
            }
            Some(cur)
        }
        TAG_TM_APP => {
            let p1 = skip_canon_term(b, pos + 1)?;
            skip_canon_term(b, p1)
        }
        TAG_TM_ABS => {
            let p1 = skip_canon_type(b, pos + 1)?;
            skip_canon_term(b, p1)
        }
        _ => None,
    }
}

/// Canonical bytes of `bool`: `TAG_TY_APP(0) || le32(0) || le16(0)`.
const CANON_TY_BOOL: [u8; 7] = [TAG_TY_APP, 0, 0, 0, 0, 0, 0];

/// Canonical bytes of `T := Eq_{bool->bool}(λb. b, λb. b)`.
fn is_canon_true(s: &[u8]) -> bool {
    let Some((ty_s, l_s, r_s)) = view_eq_canon(s) else {
        return false;
    };
    // ty_s == fun(bool, bool)
    if ty_s.len() != 21
        || ty_s[0] != TAG_TY_APP
        || u32::from_le_bytes([ty_s[1], ty_s[2], ty_s[3], ty_s[4]]) != V2_TY_FUN
        || u16::from_le_bytes([ty_s[5], ty_s[6]]) != 2
        || ty_s[7..14] != CANON_TY_BOOL
        || ty_s[14..21] != CANON_TY_BOOL
    {
        return false;
    }
    if l_s != r_s || l_s.len() != 20 {
        return false;
    }
    // Abs(bool, BVar(0, bool))
    l_s[0] == TAG_TM_ABS
        && l_s[1..8] == CANON_TY_BOOL
        && l_s[8] == TAG_TM_BVAR
        && l_s[9..13] == [0, 0, 0, 0]
        && l_s[13..20] == CANON_TY_BOOL
}

/// View `App(App(Const(EQ, [ty]), lhs), rhs)` directly on `canon` bytes.
fn view_eq_canon(s: &[u8]) -> Option<(&[u8], &[u8], &[u8])> {
    if s.len() < 9
        || s[0] != TAG_TM_APP
        || s[1] != TAG_TM_APP
        || s[2] != TAG_TM_CONST
        || u32::from_le_bytes([s[3], s[4], s[5], s[6]]) != V2_CONST_EQ
        || u16::from_le_bytes([s[7], s[8]]) != 1
    {
        return None;
    }
    let ty_end = skip_canon_type(s, 9)?;
    let lhs_end = skip_canon_term(s, ty_end)?;
    let rhs_end = skip_canon_term(s, lhs_end)?;
    if rhs_end != s.len() {
        return None;
    }
    Some((&s[9..ty_end], &s[ty_end..lhs_end], &s[lhs_end..rhs_end]))
}

/// View `forall(dom, body)` directly on `canon` bytes.
fn view_forall_canon(s: &[u8]) -> Option<&[u8]> {
    let (ty_s, lhs_s, rhs_s) = view_eq_canon(s)?;
    if ty_s.len() < 14
        || ty_s[0] != TAG_TY_APP
        || u32::from_le_bytes([ty_s[1], ty_s[2], ty_s[3], ty_s[4]]) != V2_TY_FUN
        || u16::from_le_bytes([ty_s[5], ty_s[6]]) != 2
    {
        return None;
    }
    let dom_end = skip_canon_type(ty_s, 7)?;
    let dom = &ty_s[7..dom_end];
    if ty_s[dom_end..] != CANON_TY_BOOL {
        return None;
    }
    if lhs_s.first().copied() != Some(TAG_TM_ABS) || rhs_s.first().copied() != Some(TAG_TM_ABS) {
        return None;
    }
    let l_dom_end = skip_canon_type(lhs_s, 1)?;
    let r_dom_end = skip_canon_type(rhs_s, 1)?;
    if &lhs_s[1..l_dom_end] != dom || &rhs_s[1..r_dom_end] != dom {
        return None;
    }
    if !is_canon_true(&rhs_s[r_dom_end..]) {
        return None;
    }
    Some(&lhs_s[l_dom_end..])
}

/// View `and(p, q)` directly on `canon` bytes.
fn view_and_canon(s: &[u8]) -> Option<(&[u8], &[u8])> {
    let (ty_s, lhs_s, rhs_s) = view_eq_canon(s)?;
    // ty_s must be fun(bbb, bool) where bbb = fun(bool, fun(bool, bool)) (len = 7+7+21 = 35, fun(bbb,bool) = 7+35+7 = 49)
    if ty_s.len() != 49
        || ty_s[0] != TAG_TY_APP
        || u32::from_le_bytes([ty_s[1], ty_s[2], ty_s[3], ty_s[4]]) != V2_TY_FUN
        || u16::from_le_bytes([ty_s[5], ty_s[6]]) != 2
        || ty_s[42..49] != CANON_TY_BOOL
    {
        return None;
    }
    let bbb = &ty_s[7..42];
    if lhs_s.len() < 1 + 35 + 2 + 5 + 35
        || lhs_s[0] != TAG_TM_ABS
        || &lhs_s[1..36] != bbb
        || lhs_s[36] != TAG_TM_APP
        || lhs_s[37] != TAG_TM_APP
        || lhs_s[38] != TAG_TM_BVAR
        || lhs_s[39..43] != [0, 0, 0, 0]
        || &lhs_s[43..78] != bbb
    {
        return None;
    }
    let p_end = skip_canon_term(lhs_s, 78)?;
    let q_end = skip_canon_term(lhs_s, p_end)?;
    if q_end != lhs_s.len() {
        return None;
    }
    // Verify rhs_s has same prefix with (T, T)
    if rhs_s.len() < 78 || rhs_s[..78] != lhs_s[..78] {
        return None;
    }
    let rt1_end = skip_canon_term(rhs_s, 78)?;
    let rt2_end = skip_canon_term(rhs_s, rt1_end)?;
    if rt2_end != rhs_s.len()
        || !is_canon_true(&rhs_s[78..rt1_end])
        || !is_canon_true(&rhs_s[rt1_end..rt2_end])
    {
        return None;
    }
    Some((&lhs_s[78..p_end], &lhs_s[p_end..q_end]))
}

/// View `imp(p, q)` directly on `canon` bytes.
fn view_imp_canon(s: &[u8]) -> Option<(&[u8], &[u8])> {
    let (ty_s, lhs_s, rhs_s) = view_eq_canon(s)?;
    if ty_s != CANON_TY_BOOL {
        return None;
    }
    let (p, q) = view_and_canon(lhs_s)?;
    if p == rhs_s {
        Some((p, q))
    } else {
        None
    }
}

/// Flatten a `canon_term` slice into pre-order `KeySym`s with zero AST allocation.
/// `stripped_foralls` is the number of outer `∀` binders stripped above this slice;
/// any `BVar(i)` with `i >= abs_depth && i < abs_depth + stripped_foralls` is a pattern var (`Wild`).
fn flatten_canon_pattern(
    b: &[u8],
    pos: usize,
    abs_depth: u32,
    stripped_foralls: u32,
    out: &mut Vec<KeySym>,
    nodes: &mut usize,
) -> Option<usize> {
    let tag = *b.get(pos)?;
    *nodes += 1;
    match tag {
        TAG_TM_FVAR => {
            if pos + 5 > b.len() {
                return None;
            }
            let next = skip_canon_type(b, pos + 5)?;
            out.push(KeySym::Wild);
            Some(next)
        }
        TAG_TM_BVAR => {
            if pos + 5 > b.len() {
                return None;
            }
            let idx = u32::from_le_bytes([b[pos + 1], b[pos + 2], b[pos + 3], b[pos + 4]]);
            let next = skip_canon_type(b, pos + 5)?;
            if idx >= abs_depth && idx < abs_depth.saturating_add(stripped_foralls) {
                out.push(KeySym::Wild);
            } else {
                out.push(KeySym::BVar(idx));
            }
            Some(next)
        }
        TAG_TM_CONST => {
            if pos + 7 > b.len() {
                return None;
            }
            let ext = u32::from_le_bytes([b[pos + 1], b[pos + 2], b[pos + 3], b[pos + 4]]);
            let n = u16::from_le_bytes([b[pos + 5], b[pos + 6]]);
            let mut cur = pos + 7;
            for _ in 0..n {
                cur = skip_canon_type(b, cur)?;
            }
            out.push(KeySym::Const(ext, n));
            Some(cur)
        }
        TAG_TM_APP => {
            out.push(KeySym::App);
            let p1 = flatten_canon_pattern(b, pos + 1, abs_depth, stripped_foralls, out, nodes)?;
            flatten_canon_pattern(b, p1, abs_depth, stripped_foralls, out, nodes)
        }
        TAG_TM_ABS => {
            out.push(KeySym::Abs);
            let p1 = skip_canon_type(b, pos + 1)?;
            flatten_canon_pattern(b, p1, abs_depth + 1, stripped_foralls, out, nodes)
        }
        _ => None,
    }
}

fn flatten_goal_with_skips(tm: &HTerm, syms: &mut Vec<KeySym>, skip_end: &mut Vec<usize>) {
    let start = syms.len();
    match tm {
        HTerm::FVar(id, _) => {
            syms.push(KeySym::FVar(*id));
            skip_end.push(start + 1);
        }
        HTerm::BVar(i, _) => {
            syms.push(KeySym::BVar(*i));
            skip_end.push(start + 1);
        }
        HTerm::Const(ext, args) => {
            syms.push(KeySym::Const(*ext, args.len() as u16));
            skip_end.push(start + 1);
        }
        HTerm::App(f, x) => {
            syms.push(KeySym::App);
            skip_end.push(0);
            flatten_goal_with_skips(f, syms, skip_end);
            flatten_goal_with_skips(x, syms, skip_end);
            skip_end[start] = syms.len();
        }
        HTerm::Abs(_, body) => {
            syms.push(KeySym::Abs);
            skip_end.push(0);
            flatten_goal_with_skips(body, syms, skip_end);
            skip_end[start] = syms.len();
        }
    }
}

// ============================================================================
// Pre-Order Discrimination Tree (Lock 2 §3.3)
// ============================================================================

#[derive(Debug, Default)]
struct DtNode {
    children: Vec<(KeySym, usize)>,
    leaves: Vec<usize>,
}

#[derive(Debug)]
struct DiscTree {
    nodes: Vec<DtNode>,
}

impl DiscTree {
    fn with_capacity(cap: usize) -> Self {
        let mut nodes = Vec::with_capacity(cap);
        nodes.push(DtNode::default());
        Self { nodes }
    }

    fn insert(&mut self, key: &[KeySym], payload_idx: usize) {
        let mut cur = 0usize;
        for &sym in key {
            let next = match self.nodes[cur]
                .children
                .binary_search_by_key(&sym, |&(k, _)| k)
            {
                Ok(i) => self.nodes[cur].children[i].1,
                Err(ins) => {
                    let idx = self.nodes.len();
                    self.nodes.push(DtNode::default());
                    self.nodes[cur].children.insert(ins, (sym, idx));
                    idx
                }
            };
            cur = next;
        }
        self.nodes[cur].leaves.push(payload_idx);
    }

    fn query_candidates(&self, syms: &[KeySym], skip_end: &[usize], out: &mut Vec<usize>) {
        let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
        while let Some((node_idx, pos)) = stack.pop() {
            let node = &self.nodes[node_idx];
            if pos == syms.len() {
                out.extend_from_slice(&node.leaves);
                continue;
            }
            if let Ok(i) = node
                .children
                .binary_search_by_key(&KeySym::Wild, |&(k, _)| k)
            {
                stack.push((node.children[i].1, skip_end[pos]));
            }
            if let Ok(i) = node
                .children
                .binary_search_by_key(&syms[pos], |&(k, _)| k)
            {
                stack.push((node.children[i].1, pos + 1));
            }
        }
    }
}

// ============================================================================
// One-Way First-Order Matcher (Theorem Pattern -> Rigid Goal)
// ============================================================================

fn match_types_one_way(pat: &HType, goal: &HType, ty_env: &mut BTreeMap<u16, HType>) -> bool {
    match (pat, goal) {
        (HType::Var(v), g) => {
            if let Some(prev) = ty_env.get(v) {
                prev == g
            } else {
                ty_env.insert(*v, g.clone());
                true
            }
        }
        (HType::App(c1, a1), HType::App(c2, a2)) => {
            c1 == c2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| match_types_one_way(x, y, ty_env))
        }
        _ => false,
    }
}

fn match_types_in_terms(pat: &HTerm, goal: &HTerm, ty_env: &mut BTreeMap<u16, HType>) -> bool {
    match (pat, goal) {
        (HTerm::FVar(_, pty), g) => match g {
            HTerm::FVar(_, gty) | HTerm::BVar(_, gty) => match_types_one_way(pty, gty, ty_env),
            _ => true,
        },
        (HTerm::BVar(i1, ty1), HTerm::BVar(i2, ty2)) => {
            i1 == i2 && match_types_one_way(ty1, ty2, ty_env)
        }
        (HTerm::Const(c1, a1), HTerm::Const(c2, a2)) => {
            c1 == c2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| match_types_one_way(x, y, ty_env))
        }
        (HTerm::App(f1, x1), HTerm::App(f2, x2)) => {
            match_types_in_terms(f1, f2, ty_env) && match_types_in_terms(x1, x2, ty_env)
        }
        (HTerm::Abs(d1, b1), HTerm::Abs(d2, b2)) => {
            match_types_one_way(d1, d2, ty_env) && match_types_in_terms(b1, b2, ty_env)
        }
        _ => false,
    }
}

fn match_terms_one_way(
    pat: &HTerm,
    goal: &HTerm,
    tm_env: &mut BTreeMap<FVarKey, (HType, HTerm)>,
) -> bool {
    match (pat, goal) {
        (HTerm::FVar(id, ty), g) => {
            // Pattern variable may only bind a goal subterm containing no BVar
            // bound above the match position (i.e., locally closed).
            if !is_closed(g) {
                return false;
            }
            let key = FVarKey::new(*id, ty);
            if let Some((_, prev)) = tm_env.get(&key) {
                prev == g
            } else {
                tm_env.insert(key, (ty.clone(), g.clone()));
                true
            }
        }
        (HTerm::BVar(i1, ty1), HTerm::BVar(i2, ty2)) => i1 == i2 && ty1 == ty2,
        (HTerm::Const(c1, a1), HTerm::Const(c2, a2)) => c1 == c2 && a1 == a2,
        (HTerm::App(f1, x1), HTerm::App(f2, x2)) => {
            match_terms_one_way(f1, f2, tm_env) && match_terms_one_way(x1, x2, tm_env)
        }
        (HTerm::Abs(d1, b1), HTerm::Abs(d2, b2)) => {
            d1 == d2 && match_terms_one_way(b1, b2, tm_env)
        }
        _ => false,
    }
}

type OneWayBindings = (BTreeMap<u16, HType>, BTreeMap<FVarKey, (HType, HTerm)>);

fn one_way_match(pat: &HTerm, goal: &HTerm) -> Option<OneWayBindings> {
    let mut ty_env = BTreeMap::new();
    if !match_types_in_terms(pat, goal, &mut ty_env) {
        return None;
    }
    let pat_ty = subst_type_in_term(pat, &ty_env);
    let mut tm_env = BTreeMap::new();
    if !match_terms_one_way(&pat_ty, goal, &mut tm_env) {
        return None;
    }
    let subst_only: BTreeMap<FVarKey, HTerm> = tm_env
        .iter()
        .map(|(k, (_, tm))| (k.clone(), tm.clone()))
        .collect();
    let instantiated = subst_fvars_in_term(&pat_ty, &subst_only);
    if instantiated != *goal {
        return None;
    }
    Some((ty_env, tm_env))
}

fn strip_outer_foralls(tm: HTerm) -> (HTerm, usize) {
    if view_forall(&tm).is_none() {
        return (tm, 0);
    }
    let mut cur = tm;
    let mut count = 0usize;
    let mut next_id = max_fvar_id(&cur).saturating_add(1);
    while let Some((dom, body)) = view_forall(&cur) {
        let fv = HTerm::FVar(next_id, dom.clone());
        next_id = next_id.saturating_add(1);
        cur = inst_bvar(body, 0, &fv);
        count += 1;
    }
    (cur, count)
}

fn decompose_imps(tm: &HTerm) -> (Vec<HTerm>, HTerm) {
    let mut premises = Vec::new();
    let mut cur = tm;
    while let Some((p, q)) = view_imp(cur) {
        premises.push(p.clone());
        cur = q;
    }
    (premises, cur.clone())
}

// ============================================================================
// `UnifyIndex` + `LemmaOracle` Implementation (Lock 2 §3.3)
// ============================================================================

#[derive(Debug, Clone)]
struct StoredThm {
    thm: [u8; 128],
    entry_id: u64,
    used_axioms: u32,
    reuse_count: u32,
    term_nodes: usize,
    canonical_name: Option<String>,
    canon_off: usize,
    canon_len: usize,
}

#[derive(Debug, Clone, Copy)]
enum PatternTag {
    Body,
    Rewrite { rtl: bool },
    Backchain,
}

#[derive(Debug, Clone, Copy)]
struct IndexedRef {
    thm_idx: usize,
    tag: PatternTag,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchHit {
    pub kind: MatchKind,
    pub thm_hash: [u8; 128],
    pub entry_id: u64,
    pub canonical_name: Option<String>,
    pub curated_advisory: bool,
    pub used_axioms: u32,
    pub reuse_count: u32,
    pub term_nodes: usize,
    pub inst_type: Vec<(u16, HType)>,
    pub inst_term: Vec<(u32, HType, HTerm)>,
    pub subgoals: Vec<HTerm>,
}

pub struct UnifyIndex {
    corpus_size: usize,
    index_key: String,
    canon_slab: Vec<u8>,
    thms: Vec<StoredThm>,
    refs: Vec<IndexedRef>,
    body_tree: DiscTree,
    rewrite_tree: DiscTree,
    backchain_tree: DiscTree,
}

impl UnifyIndex {
    fn index_one_canon(
        canon: &[u8],
        thm_idx: usize,
        refs: &mut Vec<IndexedRef>,
        body_tree: &mut DiscTree,
        rewrite_tree: &mut DiscTree,
        backchain_tree: &mut DiscTree,
        key_buf: &mut Vec<KeySym>,
    ) -> Result<usize, UnifyError> {
        let mut body_s = canon;
        let mut stripped_foralls = 0u32;
        while let Some(inner) = view_forall_canon(body_s) {
            body_s = inner;
            stripped_foralls = stripped_foralls.saturating_add(1);
        }

        // 1. Body key (`exact` / `instance`)
        key_buf.clear();
        let mut term_nodes = 0usize;
        let end = flatten_canon_pattern(body_s, 0, 0, stripped_foralls, key_buf, &mut term_nodes)
            .ok_or_else(|| UnifyError::new("E_CANON", "malformed canon term bytes"))?;
        if end != body_s.len() {
            return Err(UnifyError::new("E_CANON", "trailing canon term bytes"));
        }
        let body_ridx = refs.len();
        refs.push(IndexedRef {
            thm_idx,
            tag: PatternTag::Body,
        });
        body_tree.insert(key_buf, body_ridx);

        // 2. Rewrite keys (both sides of a non-connective, non-trivial Eq body)
        let is_imp = view_imp_canon(body_s).is_some();
        if !is_imp && view_and_canon(body_s).is_none() && !is_canon_true(body_s) {
            if let Some((_, lhs_s, rhs_s)) = view_eq_canon(body_s) {
                if lhs_s != rhs_s {
                    if lhs_s.first().copied() != Some(TAG_TM_FVAR) {
                        key_buf.clear();
                        let mut dummy = 0usize;
                        if flatten_canon_pattern(
                            lhs_s,
                            0,
                            0,
                            stripped_foralls,
                            key_buf,
                            &mut dummy,
                        ) == Some(lhs_s.len())
                        {
                            let ridx = refs.len();
                            refs.push(IndexedRef {
                                thm_idx,
                                tag: PatternTag::Rewrite { rtl: false },
                            });
                            rewrite_tree.insert(key_buf, ridx);
                        }
                    }
                    if rhs_s.first().copied() != Some(TAG_TM_FVAR) {
                        key_buf.clear();
                        let mut dummy = 0usize;
                        if flatten_canon_pattern(
                            rhs_s,
                            0,
                            0,
                            stripped_foralls,
                            key_buf,
                            &mut dummy,
                        ) == Some(rhs_s.len())
                        {
                            let ridx = refs.len();
                            refs.push(IndexedRef {
                                thm_idx,
                                tag: PatternTag::Rewrite { rtl: true },
                            });
                            rewrite_tree.insert(key_buf, ridx);
                        }
                    }
                }
            }
        }

        // 3. Backchain key (`Q` of `imp(P1, ... imp(Pk, Q))`)
        if is_imp {
            let mut cur_s = body_s;
            while let Some((_, q_s)) = view_imp_canon(cur_s) {
                cur_s = q_s;
            }
            key_buf.clear();
            let mut dummy = 0usize;
            if flatten_canon_pattern(cur_s, 0, 0, stripped_foralls, key_buf, &mut dummy)
                == Some(cur_s.len())
            {
                let bidx = refs.len();
                refs.push(IndexedRef {
                    thm_idx,
                    tag: PatternTag::Backchain,
                });
                backchain_tree.insert(key_buf, bidx);
            }
        }

        Ok(term_nodes + (stripped_foralls as usize) * 4)
    }

    pub fn build(entries: &[UnifyEntry], index_key: String) -> Result<Self, UnifyError> {
        let mut sorted: Vec<&UnifyEntry> = entries.iter().collect();
        sorted.sort_by_key(|a| a.thm);
        sorted.dedup_by(|a, b| a.thm == b.thm);

        let total_canon: usize = sorted.iter().map(|e| e.canon.len()).sum();
        let mut canon_slab = Vec::with_capacity(total_canon);
        let mut thms = Vec::with_capacity(sorted.len());
        let mut refs = Vec::with_capacity(sorted.len() * 3);
        let mut body_tree = DiscTree::with_capacity(sorted.len() * 2 + 1);
        let mut rewrite_tree = DiscTree::with_capacity(sorted.len() * 2 + 1);
        let mut backchain_tree = DiscTree::with_capacity(sorted.len() / 2 + 1);
        let mut key_buf = Vec::with_capacity(64);

        for entry in sorted {
            let thm_idx = thms.len();
            let canon_off = canon_slab.len();
            let canon_len = entry.canon.len();
            canon_slab.extend_from_slice(&entry.canon);
            let term_nodes = Self::index_one_canon(
                &entry.canon,
                thm_idx,
                &mut refs,
                &mut body_tree,
                &mut rewrite_tree,
                &mut backchain_tree,
                &mut key_buf,
            )?;
            thms.push(StoredThm {
                thm: entry.thm,
                entry_id: entry.entry_id,
                used_axioms: entry.used_axioms,
                reuse_count: entry.reuse_count,
                term_nodes,
                canonical_name: entry.canonical_name.clone(),
                canon_off,
                canon_len,
            });
        }

        let corpus_size = thms.len();
        Ok(Self {
            corpus_size,
            index_key,
            canon_slab,
            thms,
            refs,
            body_tree,
            rewrite_tree,
            backchain_tree,
        })
    }

    /// Zero-copy warm loader directly over `UIX2` bytes (Lock 2 §3.3).
    pub fn from_uix2_bytes(
        bytes: &[u8],
        curated_names: &BTreeMap<String, String>,
    ) -> Result<Self, UnifyError> {
        if bytes.len() < 204 {
            return Err(UnifyError::new("E_UIX_DECODE", "truncated UIX2 header"));
        }
        if &bytes[0..4] != MAGIC_UIX2
            || bytes[4] != WIRE_VERSION_V2
            || bytes[5] != DIGEST_ALG_V2
            || bytes[6..8] != [0, 0]
        {
            return Err(UnifyError::new("E_UIX_DECODE", "invalid UIX2 header"));
        }
        let mut tip = [0u8; 128];
        tip.copy_from_slice(&bytes[8..136]);
        let mut mech_sha = [0u8; 64];
        mech_sha.copy_from_slice(&bytes[136..200]);
        let count = u32::from_le_bytes([bytes[200], bytes[201], bytes[202], bytes[203]]) as usize;
        let index_key = compute_index_key(&Digest128(tip), &mech_sha);

        let mut curated_by_bytes: BTreeMap<[u8; 128], &str> = BTreeMap::new();
        for (hex, name) in curated_names {
            if let Ok(d) = Digest128::from_hex(hex) {
                curated_by_bytes.insert(d.0, name.as_str());
            }
        }

        let canon_slab = bytes.to_vec();
        let mut thms = Vec::with_capacity(count.min(16384));
        let mut refs = Vec::with_capacity(count.min(16384) * 3);
        let mut body_tree = DiscTree::with_capacity(count.min(16384) * 2 + 1);
        let mut rewrite_tree = DiscTree::with_capacity(count.min(16384) * 2 + 1);
        let mut backchain_tree = DiscTree::with_capacity(count.min(16384) / 2 + 1);
        let mut key_buf = Vec::with_capacity(64);

        let mut pos = 204usize;
        for _ in 0..count {
            if pos + 148 > canon_slab.len() {
                return Err(UnifyError::new("E_UIX_DECODE", "truncated UIX2 entry"));
            }
            let mut thm = [0u8; 128];
            thm.copy_from_slice(&canon_slab[pos..pos + 128]);
            pos += 128;
            let used_axioms = u32::from_le_bytes([
                canon_slab[pos],
                canon_slab[pos + 1],
                canon_slab[pos + 2],
                canon_slab[pos + 3],
            ]);
            pos += 4;
            let reuse_count = u32::from_le_bytes([
                canon_slab[pos],
                canon_slab[pos + 1],
                canon_slab[pos + 2],
                canon_slab[pos + 3],
            ]);
            pos += 4;
            let entry_id = u64::from_le_bytes([
                canon_slab[pos],
                canon_slab[pos + 1],
                canon_slab[pos + 2],
                canon_slab[pos + 3],
                canon_slab[pos + 4],
                canon_slab[pos + 5],
                canon_slab[pos + 6],
                canon_slab[pos + 7],
            ]);
            pos += 8;
            let canon_len = u32::from_le_bytes([
                canon_slab[pos],
                canon_slab[pos + 1],
                canon_slab[pos + 2],
                canon_slab[pos + 3],
            ]) as usize;
            pos += 4;
            if pos + canon_len > canon_slab.len() {
                return Err(UnifyError::new("E_UIX_DECODE", "truncated UIX2 canon bytes"));
            }
            let canon_off = pos;
            pos += canon_len;

            let thm_idx = thms.len();
            let term_nodes = Self::index_one_canon(
                &canon_slab[canon_off..canon_off + canon_len],
                thm_idx,
                &mut refs,
                &mut body_tree,
                &mut rewrite_tree,
                &mut backchain_tree,
                &mut key_buf,
            )?;
            let canonical_name = curated_by_bytes.get(&thm).map(|&s| s.to_string());
            thms.push(StoredThm {
                thm,
                entry_id,
                used_axioms,
                reuse_count,
                term_nodes,
                canonical_name,
                canon_off,
                canon_len,
            });
        }
        if pos != canon_slab.len() {
            return Err(UnifyError::new("E_UIX_DECODE", "trailing bytes in UIX2"));
        }

        let corpus_size = thms.len();
        Ok(Self {
            corpus_size,
            index_key,
            canon_slab,
            thms,
            refs,
            body_tree,
            rewrite_tree,
            backchain_tree,
        })
    }

    pub fn corpus_size(&self) -> usize {
        self.corpus_size
    }

    pub fn index_key(&self) -> &str {
        &self.index_key
    }

    pub fn query(
        &self,
        goal: &HTerm,
        mode: MatchMode,
        max_axioms: u32,
        limit: usize,
    ) -> Vec<MatchHit> {
        let mut syms = Vec::with_capacity(64);
        let mut skip_end = Vec::with_capacity(64);
        flatten_goal_with_skips(goal, &mut syms, &mut skip_end);

        let mut cand_indices = Vec::new();
        if matches!(mode, MatchMode::All | MatchMode::Exact | MatchMode::Instance) {
            self.body_tree
                .query_candidates(&syms, &skip_end, &mut cand_indices);
        }
        if matches!(mode, MatchMode::All | MatchMode::Rewrite) {
            self.rewrite_tree
                .query_candidates(&syms, &skip_end, &mut cand_indices);
        }
        if matches!(mode, MatchMode::All | MatchMode::Backchain) {
            self.backchain_tree
                .query_candidates(&syms, &skip_end, &mut cand_indices);
        }

        let mut best_by_key: BTreeMap<([u8; 128], MatchKind), MatchHit> = BTreeMap::new();

        for ridx in cand_indices {
            let iref = self.refs[ridx];
            let thm = &self.thms[iref.thm_idx];
            if thm.used_axioms > max_axioms {
                continue;
            }
            let canon_slice = &self.canon_slab[thm.canon_off..thm.canon_off + thm.canon_len];
            let Ok(term) = decode_canon_term(canon_slice) else {
                continue;
            };
            let (body, forall_count) = strip_outer_foralls(term);

            match iref.tag {
                PatternTag::Body => {
                    let Some((ty_env, tm_env)) = one_way_match(&body, goal) else {
                        continue;
                    };
                    let is_exact = ty_env.is_empty() && tm_env.is_empty() && forall_count == 0;
                    let kind = if is_exact {
                        MatchKind::Exact
                    } else {
                        MatchKind::Instance
                    };
                    if (mode == MatchMode::Exact && kind != MatchKind::Exact)
                        || (mode == MatchMode::Instance && kind != MatchKind::Instance)
                    {
                        continue;
                    }
                    let hit = make_hit(thm, kind, ty_env, tm_env, Vec::new());
                    best_by_key.entry((thm.thm, kind)).or_insert(hit);
                }
                PatternTag::Rewrite { rtl } => {
                    if view_imp(&body).is_some()
                        || view_and(&body).is_some()
                        || is_true_term(&body)
                    {
                        continue;
                    }
                    let Some((_, lhs, rhs)) = view_eq(&body) else {
                        continue;
                    };
                    let pat = if rtl { rhs } else { lhs };
                    let Some((ty_env, tm_env)) = one_way_match(pat, goal) else {
                        continue;
                    };
                    let kind = MatchKind::Rewrite { rtl };
                    let hit = make_hit(thm, kind, ty_env, tm_env, Vec::new());
                    best_by_key.entry((thm.thm, kind)).or_insert(hit);
                }
                PatternTag::Backchain => {
                    let (premises, head_q) = decompose_imps(&body);
                    if premises.is_empty() {
                        continue;
                    }
                    let Some((ty_env, tm_env)) = one_way_match(&head_q, goal) else {
                        continue;
                    };
                    let subst_only: BTreeMap<FVarKey, HTerm> = tm_env
                        .iter()
                        .map(|(k, (_, tm))| (k.clone(), tm.clone()))
                        .collect();
                    let subgoals = premises
                        .iter()
                        .map(|p| {
                            let pt = subst_type_in_term(p, &ty_env);
                            subst_fvars_in_term(&pt, &subst_only)
                        })
                        .collect();
                    let kind = MatchKind::Backchain;
                    let hit = make_hit(thm, kind, ty_env, tm_env, subgoals);
                    best_by_key.entry((thm.thm, kind)).or_insert(hit);
                }
            }
        }

        let mut hits: Vec<MatchHit> = best_by_key.into_values().collect();
        hits.sort_by_key(rank_key);
        if hits.len() > limit {
            hits.truncate(limit);
        }
        hits
    }
}

fn make_hit(
    thm: &StoredThm,
    kind: MatchKind,
    ty_env: BTreeMap<u16, HType>,
    tm_env: BTreeMap<FVarKey, (HType, HTerm)>,
    subgoals: Vec<HTerm>,
) -> MatchHit {
    let inst_type: Vec<(u16, HType)> = ty_env.into_iter().collect();
    let inst_term: Vec<(u32, HType, HTerm)> = tm_env
        .into_iter()
        .map(|(k, (ty, tm))| (k.id, ty, tm))
        .collect();
    MatchHit {
        kind,
        thm_hash: thm.thm,
        entry_id: thm.entry_id,
        canonical_name: thm.canonical_name.clone(),
        curated_advisory: true,
        used_axioms: thm.used_axioms,
        reuse_count: thm.reuse_count,
        term_nodes: thm.term_nodes,
        inst_type,
        inst_term,
        subgoals,
    }
}

fn tier_of(kind: MatchKind) -> u8 {
    match kind {
        MatchKind::Exact => 0,
        MatchKind::Instance => 1,
        MatchKind::Rewrite { .. } => 2,
        MatchKind::Backchain => 3,
    }
}

fn rank_key(h: &MatchHit) -> (u8, usize, u32, Reverse<u32>, usize, [u8; 128], bool) {
    (
        tier_of(h.kind),
        h.subgoals.len(),
        h.used_axioms,
        Reverse(h.reuse_count),
        h.term_nodes,
        h.thm_hash,
        h.kind.is_rtl(),
    )
}

impl LemmaOracle for UnifyIndex {
    fn lookup(&self, goal: &HTerm, limit: usize) -> Vec<OracleHit> {
        self.query(goal, MatchMode::All, ALLOWED_AXIOMS_V2, limit)
            .into_iter()
            .map(|h| OracleHit {
                thm: h.thm_hash,
                kind: h.kind,
                inst_type: h.inst_type,
                inst_term: h.inst_term,
                subgoals: h.subgoals,
            })
            .collect()
    }
}

// ============================================================================
// Private Deterministic JSON Report Writer (Lock 2 §3.3 & §7.3)
// ============================================================================

fn push_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchJsonReport {
    pub goal: HTerm,
    pub corpus_size: usize,
    pub index_key: String,
    pub hits: Vec<MatchHit>,
    pub error: Option<String>,
    pub elapsed_ms: u64,
}

impl MatchJsonReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512 + self.hits.len() * 256);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"digest_alg":"#,
            UNIFY_SCHEMA_VERSION
        );
        push_json_escaped(&mut out, DIGEST_ALG_NAME_V2);
        out.push_str(r#","goal":"#);
        let mut gs = String::new();
        print_hol_v2_term(&self.goal, &mut gs);
        push_json_escaped(&mut out, &gs);
        let _ = write!(out, r#","corpus_size":{},"index_key":"#, self.corpus_size);
        push_json_escaped(&mut out, &self.index_key);
        out.push_str(r#","hits":["#);
        for (i, h) in self.hits.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(r#"{"kind":"#);
            push_json_escaped(&mut out, h.kind.as_str());
            let _ = write!(
                out,
                r#","rtl":{},"thm_hash":"#,
                if h.kind.is_rtl() { "true" } else { "false" }
            );
            push_json_escaped(&mut out, &bytes_to_hex(&h.thm_hash));
            let _ = write!(out, r#","entry_id":{},"canonical_name":"#, h.entry_id);
            match &h.canonical_name {
                Some(n) => push_json_escaped(&mut out, n),
                None => out.push_str("null"),
            }
            let _ = write!(
                out,
                r#","curated_advisory":{},"used_axioms":{},"reuse_count":{},"inst_type":["#,
                if h.curated_advisory { "true" } else { "false" },
                h.used_axioms,
                h.reuse_count
            );
            for (j, (v, ty)) in h.inst_type.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                let _ = write!(out, "[{v},");
                let mut ts = String::new();
                print_hol_v2_type(ty, &mut ts);
                push_json_escaped(&mut out, &ts);
                out.push(']');
            }
            out.push_str(r#"],"inst_term":["#);
            for (j, (id, ty, tm)) in h.inst_term.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                let _ = write!(out, "[{id},");
                let mut ts = String::new();
                print_hol_v2_type(ty, &mut ts);
                push_json_escaped(&mut out, &ts);
                out.push(',');
                let mut tms = String::new();
                print_hol_v2_term(tm, &mut tms);
                push_json_escaped(&mut out, &tms);
                out.push(']');
            }
            out.push_str(r#"],"subgoals":["#);
            for (j, sg) in h.subgoals.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                let mut sgs = String::new();
                print_hol_v2_term(sg, &mut sgs);
                push_json_escaped(&mut out, &sgs);
            }
            out.push_str("]}");
        }
        out.push_str(r#"],"error":"#);
        match &self.error {
            Some(e) => push_json_escaped(&mut out, e),
            None => out.push_str("null"),
        }
        let _ = write!(out, r#","elapsed_ms":{}}}"#, self.elapsed_ms);
        out
    }
}

/// Helper to build a `UnifyEntry` directly from a `V2Term` (for testing and in-memory indexing).
pub fn unify_entry_from_term(
    tm: &HTerm,
    entry_id: u64,
    used_axioms: u32,
    reuse_count: u32,
    canonical_name: Option<String>,
) -> Result<UnifyEntry, UnifyError> {
    let canon = canon_term(tm).map_err(|e| UnifyError::new("E_CANON", e.to_string()))?;
    let thm = holw_sdk::v2::hv2_thm(&canon).0;
    Ok(UnifyEntry {
        thm,
        used_axioms,
        reuse_count,
        entry_id,
        canon,
        canonical_name,
    })
}
