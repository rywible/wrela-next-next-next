use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use archive_policy::obligation::collect_probabilistic_thm_hashes_from_core;
use archive_policy::verify_deductive_thm_isolation;
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId, TermKind, CONST_WASM_STEP};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{from_hex, to_hex, Hash};
use holw_core::wasm_axioms::SymbolicAluOp;

use crate::proof_search::{estimate_inline_proof_ops, AdmittedLemma, LemmaLibrary};
use crate::wasm_rewrite::{expected_symbolic_rewrite_thm_hash, WrappingI32Expr};

const MAX_DECODE_DEPTH: usize = 128;
const MAX_DECODE_NODES: usize = 4_096;
const MAX_LAMBDA_ARITY: u32 = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CatalogPreloadProofScope {
    Deductive,
    Probabilistic,
}

impl CatalogPreloadProofScope {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "deductive" => Ok(Self::Deductive),
            "probabilistic" => Ok(Self::Probabilistic),
            other => Err(format!("unknown proof_scope `{other}`")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CatalogPreloadStatusFilter {
    Active,
    Deprecated,
    Superseded,
    Uncurated,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogPreloadFilter {
    pub text: Option<String>,
    pub tags: Vec<String>,
    pub head_symbol: Option<String>,
    pub max_axioms: Option<u32>,
    pub proof_scope: Option<CatalogPreloadProofScope>,
    pub status: Option<CatalogPreloadStatusFilter>,
    pub min_reuse: Option<usize>,
    pub limit: Option<usize>,
    pub exclude_superseded: bool,
}

impl Default for CatalogPreloadFilter {
    fn default() -> Self {
        Self {
            text: None,
            tags: Vec::new(),
            head_symbol: None,
            max_axioms: None,
            proof_scope: Some(CatalogPreloadProofScope::Deductive),
            status: None,
            min_reuse: None,
            limit: None,
            exclude_superseded: true,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CatalogPreloadReport {
    pub catalog_present: bool,
    pub candidates_considered: usize,
    pub loaded_hashes: Vec<Hash>,
    pub skipped_already_loaded: usize,
    pub skipped_missing_in_core: usize,
    pub skipped_probabilistic: usize,
    pub skipped_unsupported_shape: usize,
    pub skipped_rejected: usize,
}

impl CatalogPreloadReport {
    pub fn missing_optional() -> Self {
        Self {
            catalog_present: false,
            ..Self::default()
        }
    }

    #[inline]
    pub fn loaded_count(&self) -> usize {
        self.loaded_hashes.len()
    }
}

impl LemmaLibrary {
    pub fn preload_from_thm_hashes(
        &mut self,
        core: &Core,
        hashes: &[Hash],
    ) -> CatalogPreloadReport {
        let items: Vec<(Hash, Option<String>)> = hashes.iter().copied().map(|h| (h, None)).collect();
        self.preload_from_thm_hashes_with_labels(core, &items)
    }

    pub fn preload_from_thm_hashes_with_labels(
        &mut self,
        core: &Core,
        items: &[(Hash, Option<String>)],
    ) -> CatalogPreloadReport {
        let prob_hashes = collect_probabilistic_thm_hashes_from_core(core);
        let mut seen = HashSet::with_capacity(items.len());
        let mut report = CatalogPreloadReport {
            catalog_present: true,
            ..CatalogPreloadReport::default()
        };

        for (hash, label) in items {
            if !seen.insert(*hash) {
                continue;
            }
            report.candidates_considered += 1;

            if self.contains_hash(hash) {
                report.skipped_already_loaded += 1;
                continue;
            }
            if core.kernel().get_thm(hash).is_none() {
                report.skipped_missing_in_core += 1;
                continue;
            }
            if verify_deductive_thm_isolation(core, *hash, &prob_hashes).is_err() {
                report.skipped_probabilistic += 1;
                continue;
            }

            let Some((binders, lhs, rhs)) = extract_kernel_rewrite_rule(core, hash) else {
                report.skipped_unsupported_shape += 1;
                continue;
            };
            if lhs == rhs {
                report.skipped_unsupported_shape += 1;
                continue;
            }

            let inline_ops = if rhs.node_count() < lhs.node_count() {
                estimate_inline_proof_ops(&lhs, &rhs, &binders)
            } else {
                0
            };
            let name = match label {
                Some(s) if !s.trim().is_empty() => s.clone(),
                _ => format!("catalog_{}", &to_hex(hash)[..12]),
            };
            let lemma = AdmittedLemma {
                name,
                thm_hash: *hash,
                lhs_pattern: lhs,
                rhs_pattern: rhs,
                binders,
                proof_op_count: inline_ops,
                inline_proof_ops: inline_ops,
                is_seed: false,
            };

            match self.register_admitted(core, lemma) {
                Ok(()) => report.loaded_hashes.push(*hash),
                Err(_) => report.skipped_rejected += 1,
            }
        }

        report
    }

    pub fn preload_from_catalog_dir(
        &mut self,
        core: &Core,
        catalog_dir: &Path,
        filter: &CatalogPreloadFilter,
    ) -> Result<CatalogPreloadReport, String> {
        if !catalog_dir.exists() {
            return Ok(CatalogPreloadReport::missing_optional());
        }
        let mech_path = catalog_dir.join("mechanical.jsonl");
        if !mech_path.exists() {
            return Ok(CatalogPreloadReport::missing_optional());
        }

        let mech_raw = fs::read_to_string(&mech_path)
            .map_err(|e| format!("failed reading {}: {e}", mech_path.display()))?;
        let mech_rows = parse_mechanical_hints(&mech_raw)?;
        let curated_map = load_curated_hints(&catalog_dir.join("curated"))?;

        let query_tokens = prepare_query_tokens(filter.text.as_deref());
        let mut matched: Vec<(u32, usize, u64, Hash, Option<String>)> = Vec::new();

        for row in &mech_rows {
            if let Some(scope) = filter.proof_scope {
                if row.proof_scope != scope {
                    continue;
                }
            }
            if let Some(max_ax) = filter.max_axioms {
                if row.used_axioms.count_ones() > max_ax {
                    continue;
                }
            }
            if let Some(min_reuse) = filter.min_reuse {
                if row.reuse_count < min_reuse {
                    continue;
                }
            }
            if let Some(ref sym) = filter.head_symbol {
                if !row.head_symbols.iter().any(|s| s.eq_ignore_ascii_case(sym)) {
                    continue;
                }
            }

            let card = curated_map.get(&row.thm_hash);
            if let Some(status_filter) = filter.status {
                if !matches_status_filter(status_filter, card) {
                    continue;
                }
            } else if filter.exclude_superseded
                && card.is_some_and(|c| c.status == HintCardStatus::Superseded || c.superseded_by)
            {
                continue;
            }

            if !filter.tags.is_empty() {
                let Some(c) = card else {
                    continue;
                };
                let all_tags = filter
                    .tags
                    .iter()
                    .all(|wanted| c.tags.iter().any(|t| t.eq_ignore_ascii_case(wanted)));
                if !all_tags {
                    continue;
                }
            }

            let score = if let Some(ref qt) = query_tokens {
                let s = score_hint_text(qt, row, card);
                if s == 0 {
                    continue;
                }
                s
            } else {
                0
            };

            let label = card.map(|c| c.canonical_name.clone());
            matched.push((score, row.reuse_count, row.entry_id, row.thm_hash, label));
        }

        matched.sort_by(|a, b| {
            b.0.cmp(&a.0)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| a.2.cmp(&b.2))
                .then_with(|| a.3.cmp(&b.3))
        });

        if let Some(limit) = filter.limit {
            matched.truncate(limit);
        }

        let candidates: Vec<(Hash, Option<String>)> = matched
            .into_iter()
            .map(|(_, _, _, h, label)| (h, label))
            .collect();
        let mut report = self.preload_from_thm_hashes_with_labels(core, &candidates);
        report.catalog_present = true;
        Ok(report)
    }
}

fn symbolic_op_from_opcode(opcode: u32) -> Option<SymbolicAluOp> {
    let byte = u8::try_from(opcode).ok()?;
    SymbolicAluOp::ALL
        .iter()
        .copied()
        .find(|op| op.opcode_byte() == byte)
}

fn strip_u32_lambdas(arena: &HolArena, mut term: TermId) -> Option<(u32, TermId)> {
    let mut arity = 0u32;
    let tu32 = arena.ty_u32();
    while let Ok(TermKind::Abs(dom, body)) = arena.terms.get(term) {
        if *dom != tu32 || arity >= MAX_LAMBDA_ARITY {
            return None;
        }
        arity += 1;
        term = *body;
    }
    Some((arity, term))
}

fn decode_wasm_step_term_bounded(
    arena: &HolArena,
    term: TermId,
    arity: u32,
    depth: usize,
    nodes: &mut usize,
) -> Option<WrappingI32Expr> {
    if depth > MAX_DECODE_DEPTH || *nodes >= MAX_DECODE_NODES {
        return None;
    }
    *nodes += 1;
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
            let lhs = decode_wasm_step_term_bounded(arena, *arg_a, arity, depth + 1, nodes)?;
            if op == SymbolicAluOp::I32Eqz {
                if matches!(arena.terms.get(*arg_b).ok()?, TermKind::U32Lit(0)) {
                    Some(WrappingI32Expr::UnaryEqz(Box::new(lhs)))
                } else {
                    None
                }
            } else {
                let rhs = decode_wasm_step_term_bounded(arena, *arg_b, arity, depth + 1, nodes)?;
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

fn extract_kernel_rewrite_rule(
    core: &Core,
    thm_hash: &Hash,
) -> Option<(Vec<u32>, WrappingI32Expr, WrappingI32Expr)> {
    let entry = core
        .entries_by_thm(thm_hash)
        .into_iter()
        .find(|e| e.relationship == Relationship::Theorem)?;
    if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return None;
    }
    let thm = core.kernel().get_thm(thm_hash)?;
    if !thm.hyps.is_empty() || (thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return None;
    }
    let arena = core.kernel().arena();
    let (_, lhs_lam, rhs_lam) = arena.dest_eq(thm.concl).ok()?;
    let (ar_l, body_l) = strip_u32_lambdas(arena, lhs_lam)?;
    let (ar_r, body_r) = strip_u32_lambdas(arena, rhs_lam)?;
    if ar_l != ar_r {
        return None;
    }
    let mut nodes = 0usize;
    let lhs = decode_wasm_step_term_bounded(arena, body_l, ar_l, 0, &mut nodes)?;
    let rhs = decode_wasm_step_term_bounded(arena, body_r, ar_r, 0, &mut nodes)?;
    let binders: Vec<u32> = (0..ar_l).collect();
    if expected_symbolic_rewrite_thm_hash(&lhs, &rhs, &binders).ok()? != *thm_hash {
        return None;
    }
    Some((binders, lhs, rhs))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HintCardStatus {
    Curated,
    Deprecated,
    Superseded,
}

impl HintCardStatus {
    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "curated" => Ok(Self::Curated),
            "deprecated" => Ok(Self::Deprecated),
            "superseded" => Ok(Self::Superseded),
            other => Err(format!("unknown curated card status `{other}`")),
        }
    }
}

struct MechanicalHintRow {
    entry_id: u64,
    thm_hash: Hash,
    used_axioms: u32,
    proof_scope: CatalogPreloadProofScope,
    canonical_statement: String,
    head_symbols: Vec<String>,
    reuse_count: usize,
}

struct CuratedHintCard {
    thm_hash: Hash,
    canonical_name: String,
    aliases: Vec<String>,
    meaning: String,
    tags: Vec<String>,
    status: HintCardStatus,
    superseded_by: bool,
}

impl CuratedHintCard {
    fn is_active(&self) -> bool {
        self.status == HintCardStatus::Curated && !self.superseded_by
    }
}

fn matches_status_filter(
    filter: CatalogPreloadStatusFilter,
    card: Option<&CuratedHintCard>,
) -> bool {
    match filter {
        CatalogPreloadStatusFilter::Active => card.is_some_and(CuratedHintCard::is_active),
        CatalogPreloadStatusFilter::Deprecated => {
            card.is_some_and(|c| c.status == HintCardStatus::Deprecated && !c.superseded_by)
        }
        CatalogPreloadStatusFilter::Superseded => {
            card.is_some_and(|c| c.status == HintCardStatus::Superseded || c.superseded_by)
        }
        CatalogPreloadStatusFilter::Uncurated => card.is_none(),
    }
}

struct PreparedQuery {
    full_lower: String,
    tokens: Vec<String>,
}

fn prepare_query_tokens(raw: Option<&str>) -> Option<PreparedQuery> {
    let trimmed = raw?.trim();
    if trimmed.is_empty() {
        return None;
    }
    let full_lower = trimmed.to_lowercase();
    let tokens: Vec<String> = full_lower
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    if tokens.is_empty() {
        None
    } else {
        Some(PreparedQuery { full_lower, tokens })
    }
}

fn eq_ci(haystack: &str, needle_lower: &str) -> bool {
    if haystack.is_ascii() && needle_lower.is_ascii() {
        haystack.eq_ignore_ascii_case(needle_lower)
    } else {
        haystack.to_lowercase() == needle_lower
    }
}

fn contains_ci(haystack: &str, needle_lower: &str) -> bool {
    if needle_lower.is_empty() {
        return true;
    }
    if haystack.is_ascii() && needle_lower.is_ascii() {
        let hb = haystack.as_bytes();
        let nb = needle_lower.as_bytes();
        if nb.len() > hb.len() {
            return false;
        }
        hb.windows(nb.len())
            .any(|w| w.iter().zip(nb.iter()).all(|(a, b)| a.to_ascii_lowercase() == *b))
    } else {
        haystack.to_lowercase().contains(needle_lower)
    }
}

fn score_token(token_lower: &str, row: &MechanicalHintRow, card: Option<&CuratedHintCard>) -> u32 {
    let mut curated_best = 0u32;
    if let Some(c) = card {
        if eq_ci(&c.canonical_name, token_lower) {
            curated_best = curated_best.max(1000);
        } else if contains_ci(&c.canonical_name, token_lower) {
            curated_best = curated_best.max(500);
        }
        for alias in &c.aliases {
            if eq_ci(alias, token_lower) {
                curated_best = curated_best.max(400);
            } else if contains_ci(alias, token_lower) {
                curated_best = curated_best.max(250);
            }
        }
        for tag in &c.tags {
            if eq_ci(tag, token_lower) {
                curated_best = curated_best.max(300);
            } else if contains_ci(tag, token_lower) {
                curated_best = curated_best.max(180);
            }
        }
        if contains_ci(&c.meaning, token_lower) {
            curated_best = curated_best.max(120);
        }
    }

    let mut mech_best = 0u32;
    for sym in &row.head_symbols {
        if eq_ci(sym, token_lower) {
            mech_best = mech_best.max(60);
        } else if contains_ci(sym, token_lower) {
            mech_best = mech_best.max(30);
        }
    }
    if contains_ci(&row.canonical_statement, token_lower) {
        mech_best = mech_best.max(20);
    }

    if curated_best > 0 {
        curated_best + u32::from(mech_best > 0) * 10
    } else {
        mech_best
    }
}

fn score_hint_text(
    q: &PreparedQuery,
    row: &MechanicalHintRow,
    card: Option<&CuratedHintCard>,
) -> u32 {
    if q.tokens.len() == 1 {
        return score_token(&q.tokens[0], row, card);
    }
    let mut total = 0u32;
    for tok in &q.tokens {
        let s = score_token(tok, row, card);
        if s == 0 {
            return 0;
        }
        total = total.saturating_add(s);
    }
    if let Some(c) = card {
        if contains_ci(&c.canonical_name, &q.full_lower)
            || c.aliases.iter().any(|a| contains_ci(a, &q.full_lower))
            || contains_ci(&c.meaning, &q.full_lower)
        {
            total = total.saturating_add(200);
        }
    } else if contains_ci(&row.canonical_statement, &q.full_lower) {
        total = total.saturating_add(20);
    }
    total
}

fn parse_mechanical_hints(raw: &str) -> Result<Vec<MechanicalHintRow>, String> {
    let mut rows = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row = parse_mechanical_hint_line(trimmed)
            .map_err(|e| format!("mechanical.jsonl line {}: {e}", idx + 1))?;
        rows.push(row);
    }
    Ok(rows)
}

fn parse_mechanical_hint_line(line: &str) -> Result<MechanicalHintRow, String> {
    let mut c = JsonCursor::new(line);
    let mut entry_id: Option<u64> = None;
    let mut thm_hash: Option<Hash> = None;
    let mut used_axioms: Option<u32> = None;
    let mut proof_scope: Option<CatalogPreloadProofScope> = None;
    let mut canonical_statement: Option<String> = None;
    let mut head_symbols: Option<Vec<String>> = None;
    let mut reuse_count: Option<usize> = None;

    c.parse_object(|key, c| match key {
        "entry_id" => {
            entry_id = Some(c.u64()?);
            Ok(())
        }
        "thm_hash" => {
            thm_hash = Some(c.hash()?);
            Ok(())
        }
        "used_axioms" => {
            used_axioms = Some(
                u32::try_from(c.u64()?).map_err(|_| "used_axioms overflow".to_owned())?,
            );
            Ok(())
        }
        "proof_scope" => {
            proof_scope = Some(CatalogPreloadProofScope::parse(&c.str()?)?);
            Ok(())
        }
        "canonical_statement" => {
            canonical_statement = Some(c.str()?);
            Ok(())
        }
        "head_symbols" => {
            head_symbols = Some(c.string_array()?);
            Ok(())
        }
        "reuse_count" => {
            reuse_count = Some(
                usize::try_from(c.u64()?).map_err(|_| "reuse_count overflow".to_owned())?,
            );
            Ok(())
        }
        _ => c.skip_value(0),
    })?;
    c.finish()?;

    Ok(MechanicalHintRow {
        entry_id: entry_id.ok_or_else(|| "missing entry_id".to_owned())?,
        thm_hash: thm_hash.ok_or_else(|| "missing thm_hash".to_owned())?,
        used_axioms: used_axioms.ok_or_else(|| "missing used_axioms".to_owned())?,
        proof_scope: proof_scope.ok_or_else(|| "missing proof_scope".to_owned())?,
        canonical_statement: canonical_statement
            .ok_or_else(|| "missing canonical_statement".to_owned())?,
        head_symbols: head_symbols.ok_or_else(|| "missing head_symbols".to_owned())?,
        reuse_count: reuse_count.ok_or_else(|| "missing reuse_count".to_owned())?,
    })
}

fn load_curated_hints(curated_dir: &Path) -> Result<HashMap<Hash, CuratedHintCard>, String> {
    if !curated_dir.exists() {
        return Ok(HashMap::new());
    }
    let root_meta = fs::symlink_metadata(curated_dir)
        .map_err(|e| format!("stat {}: {e}", curated_dir.display()))?;
    if root_meta.file_type().is_symlink() || !root_meta.is_dir() {
        return Ok(HashMap::new());
    }

    let mut json_files: Vec<PathBuf> = Vec::new();
    let mut stack = vec![curated_dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir).map_err(|e| format!("read_dir({}): {e}", dir.display()))?;
        let mut children: Vec<PathBuf> = Vec::new();
        for entry in rd {
            let entry = entry.map_err(|e| format!("read_dir entry({}): {e}", dir.display()))?;
            children.push(entry.path());
        }
        children.sort();
        for child in children.into_iter().rev() {
            let meta = fs::symlink_metadata(&child)
                .map_err(|e| format!("symlink_metadata({}): {e}", child.display()))?;
            let ft = meta.file_type();
            if ft.is_symlink() {
                continue;
            }
            if ft.is_dir() {
                stack.push(child);
            } else if child.extension().and_then(|e| e.to_str()) == Some("json") {
                json_files.push(child);
            }
        }
    }
    json_files.sort();

    let mut map: HashMap<Hash, CuratedHintCard> = HashMap::with_capacity(json_files.len());
    for path in json_files {
        let raw = fs::read_to_string(&path)
            .map_err(|e| format!("read curated card {}: {e}", path.display()))?;
        let card = parse_curated_hint_card(&raw)
            .map_err(|e| format!("parse curated card {}: {e}", path.display()))?;
        match map.get(&card.thm_hash) {
            Some(prev) if prev.is_active() => {}
            _ => {
                map.insert(card.thm_hash, card);
            }
        }
    }
    Ok(map)
}

fn parse_curated_hint_card(raw: &str) -> Result<CuratedHintCard, String> {
    let mut c = JsonCursor::new(raw);
    let mut thm_hash: Option<Hash> = None;
    let mut canonical_name: Option<String> = None;
    let mut aliases: Vec<String> = Vec::new();
    let mut meaning: String = String::new();
    let mut tags: Vec<String> = Vec::new();
    let mut status = HintCardStatus::Curated;
    let mut superseded_by = false;

    c.parse_object(|key, c| match key {
        "thm_hash" => {
            thm_hash = Some(c.hash()?);
            Ok(())
        }
        "canonical_name" => {
            canonical_name = Some(c.str()?);
            Ok(())
        }
        "aliases" => {
            aliases = c.string_array()?;
            Ok(())
        }
        "meaning" => {
            meaning = c.str()?;
            Ok(())
        }
        "tags" => {
            tags = c.string_array()?;
            Ok(())
        }
        "status" => {
            status = HintCardStatus::parse(&c.str()?)?;
            Ok(())
        }
        "superseded_by" => {
            superseded_by = c.opt_str()?.is_some();
            Ok(())
        }
        _ => c.skip_value(0),
    })?;
    c.finish()?;

    Ok(CuratedHintCard {
        thm_hash: thm_hash.ok_or_else(|| "missing thm_hash".to_owned())?,
        canonical_name: canonical_name.ok_or_else(|| "missing canonical_name".to_owned())?,
        aliases,
        meaning,
        tags,
        status,
        superseded_by,
    })
}

struct JsonCursor<'a> {
    raw: &'a str,
    s: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(raw: &'a str) -> Self {
        Self {
            raw,
            s: raw.as_bytes(),
            pos: 0,
        }
    }

    fn ws(&mut self) {
        while self.pos < self.s.len() && matches!(self.s[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
            self.pos += 1;
        }
    }

    fn eat(&mut self, b: u8) -> bool {
        self.ws();
        if self.s.get(self.pos) == Some(&b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, b: u8) -> Result<(), String> {
        if self.eat(b) {
            Ok(())
        } else {
            Err(format!("expected '{}'", b as char))
        }
    }

    fn finish(&mut self) -> Result<(), String> {
        self.ws();
        if self.pos == self.s.len() {
            Ok(())
        } else {
            Err("trailing characters after JSON value".to_owned())
        }
    }

    fn parse_object(
        &mut self,
        mut f: impl FnMut(&str, &mut Self) -> Result<(), String>,
    ) -> Result<(), String> {
        self.expect_byte(b'{')?;
        if self.eat(b'}') {
            return Ok(());
        }
        loop {
            let key = self.str()?;
            self.expect_byte(b':')?;
            f(&key, self)?;
            if !self.eat(b',') {
                self.expect_byte(b'}')?;
                return Ok(());
            }
        }
    }

    fn u64(&mut self) -> Result<u64, String> {
        self.ws();
        let start = self.pos;
        while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let slice = &self.s[start..self.pos];
        if slice.is_empty() || (slice.len() > 1 && slice[0] == b'0') {
            return Err("invalid u64".to_owned());
        }
        std::str::from_utf8(slice)
            .map_err(|_| "invalid utf8 in u64".to_owned())?
            .parse()
            .map_err(|_| "u64 overflow".to_owned())
    }

    fn hash(&mut self) -> Result<Hash, String> {
        let s = self.str()?;
        from_hex(&s).ok_or_else(|| format!("invalid hex hash `{s}`"))
    }

    fn str(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(&b) = self.s.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .s
                        .get(self.pos)
                        .ok_or_else(|| "unterminated escape".to_owned())?;
                    self.pos += 1;
                    out.push(match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{08}',
                        b'f' => '\u{0c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hex = self
                                .s
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "truncated \\u escape".to_owned())?;
                            if !hex.iter().all(u8::is_ascii_hexdigit) {
                                return Err("invalid \\u hex digits".to_owned());
                            }
                            self.pos += 4;
                            let code = u32::from_str_radix(
                                std::str::from_utf8(hex)
                                    .map_err(|_| "invalid \\u utf8".to_owned())?,
                                16,
                            )
                            .map_err(|_| "invalid \\u codepoint".to_owned())?;
                            char::from_u32(code)
                                .ok_or_else(|| "invalid unicode scalar in \\u escape".to_owned())?
                        }
                        _ => return Err("unknown JSON escape".to_owned()),
                    });
                }
                c if c < 0x20 => {
                    return Err("unescaped control character in JSON string".to_owned())
                }
                c if c < 0x80 => out.push(c as char),
                _ => {
                    let ch = self
                        .raw
                        .get(self.pos - 1..)
                        .and_then(|tail| tail.chars().next())
                        .ok_or_else(|| "invalid utf8 in JSON string".to_owned())?;
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn opt_str(&mut self) -> Result<Option<String>, String> {
        self.ws();
        if self.s.get(self.pos..self.pos + 4) == Some(b"null") {
            self.pos += 4;
            Ok(None)
        } else {
            Ok(Some(self.str()?))
        }
    }

    fn string_array(&mut self) -> Result<Vec<String>, String> {
        self.expect_byte(b'[')?;
        let mut out = Vec::new();
        if self.eat(b']') {
            return Ok(out);
        }
        loop {
            out.push(self.str()?);
            if !self.eat(b',') {
                self.expect_byte(b']')?;
                return Ok(out);
            }
        }
    }

    fn skip_value(&mut self, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err("JSON nesting depth limit exceeded".to_owned());
        }
        self.ws();
        let &b = self
            .s
            .get(self.pos)
            .ok_or_else(|| "unexpected end of JSON".to_owned())?;
        match b {
            b'"' => {
                let _ = self.str()?;
                Ok(())
            }
            b'{' => {
                self.pos += 1;
                if self.eat(b'}') {
                    return Ok(());
                }
                loop {
                    let _ = self.str()?;
                    self.expect_byte(b':')?;
                    self.skip_value(depth + 1)?;
                    if !self.eat(b',') {
                        self.expect_byte(b'}')?;
                        return Ok(());
                    }
                }
            }
            b'[' => {
                self.pos += 1;
                if self.eat(b']') {
                    return Ok(());
                }
                loop {
                    self.skip_value(depth + 1)?;
                    if !self.eat(b',') {
                        self.expect_byte(b']')?;
                        return Ok(());
                    }
                }
            }
            b't' if self.s.get(self.pos..self.pos + 4) == Some(b"true") => {
                self.pos += 4;
                Ok(())
            }
            b'f' if self.s.get(self.pos..self.pos + 5) == Some(b"false") => {
                self.pos += 5;
                Ok(())
            }
            b'n' if self.s.get(self.pos..self.pos + 4) == Some(b"null") => {
                self.pos += 4;
                Ok(())
            }
            b'-' | b'0'..=b'9' => {
                if b == b'-' {
                    self.pos += 1;
                }
                let start = self.pos;
                while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos == start {
                    return Err("invalid JSON number".to_owned());
                }
                if self.s.get(self.pos) == Some(&b'.') {
                    self.pos += 1;
                    let fstart = self.pos;
                    while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
                        self.pos += 1;
                    }
                    if self.pos == fstart {
                        return Err("invalid JSON fraction".to_owned());
                    }
                }
                if matches!(self.s.get(self.pos), Some(b'e' | b'E')) {
                    self.pos += 1;
                    if matches!(self.s.get(self.pos), Some(b'+' | b'-')) {
                        self.pos += 1;
                    }
                    let estart = self.pos;
                    while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
                        self.pos += 1;
                    }
                    if self.pos == estart {
                        return Err("invalid JSON exponent".to_owned());
                    }
                }
                Ok(())
            }
            _ => Err(format!("unexpected JSON token '{}'", b as char)),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;

    use super::*;
    use crate::theory_reuse::admit_wrapping_i32_theory_library;

    static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(tag: &str) -> PathBuf {
        let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_pr46_loader_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[test]
    fn preload_missing_catalog_dir_returns_missing_optional() {
        let mut core = Core::in_memory();
        let _ = admit_prelude(&mut core).expect("admit prelude");
        let missing = std::env::temp_dir().join("wrela_pr46_nonexistent_catalog_dir_xyz");
        let _ = fs::remove_dir_all(&missing);

        let mut lib = LemmaLibrary::new();
        let rep = lib
            .preload_from_catalog_dir(&core, &missing, &CatalogPreloadFilter::default())
            .expect("missing catalog dir must return Ok");
        assert!(!rep.catalog_present);
        assert_eq!(rep.loaded_count(), 0);
        assert!(lib.is_empty());
    }

    #[test]
    fn preload_from_thm_hashes_loads_only_kernel_verified_wasm_step_rewrites() {
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let theory = admit_wrapping_i32_theory_library(&mut core).expect("admit rewrites");
        let add0 = theory.find_rule("add0_mul1").expect("add0_mul1").thm_hash;
        let fake = [0x99; 32];

        let mut lib = LemmaLibrary::new();
        let rep = lib.preload_from_thm_hashes(&core, &[fake, prelude.refs.truth, add0, add0]);
        assert!(rep.catalog_present);
        assert_eq!(rep.candidates_considered, 3);
        assert_eq!(rep.skipped_missing_in_core, 1);
        assert_eq!(rep.skipped_unsupported_shape, 1);
        assert_eq!(rep.loaded_hashes, vec![add0]);
        assert!(lib.contains_hash(&add0));

        let rep2 = lib.preload_from_thm_hashes(&core, &[add0]);
        assert_eq!(rep2.skipped_already_loaded, 1);
        assert_eq!(rep2.loaded_count(), 0);

        let dir = temp_dir("empty_no_mech");
        let rep3 = lib
            .preload_from_catalog_dir(&core, &dir, &CatalogPreloadFilter::default())
            .expect("missing mechanical.jsonl must return Ok");
        assert!(!rep3.catalog_present);
        let _ = fs::remove_dir_all(&dir);
    }
}
