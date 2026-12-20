use std::collections::HashSet;
use std::fmt;
use std::hash::BuildHasherDefault;
use std::io::{Error as IoError, ErrorKind};
use std::path::Path;

use crate::cas::CasStore;
use crate::hol::{FxHasher, FxMap, HolArena, HolError, Kernel, TermId, TermKind, Thm};
use crate::relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS};
use crate::sha256::{sha256, to_hex, Hash};
use crate::wasm::{parse_det_wasm, ParseError};

type FxSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;

#[derive(Debug)]
pub enum CoreError {
    Io(IoError), Json(String), Hol(HolError), Wasm(ParseError),
    HashMismatch { expected: Hash, actual: Hash },
    UnboundRelationship(&'static str), UnknownSpec(Hash), UnknownModule(Hash), UnknownProof(Hash),
    ForbiddenAxiomMask(u32), ReplayMismatch(&'static str), DuplicateEntry(Hash),
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "io: {e}"), Self::Json(s) => write!(f, "json: {s}"),
            Self::Hol(e) => write!(f, "hol: {e:?}"), Self::Wasm(e) => write!(f, "wasm: {e:?}"),
            Self::HashMismatch { expected, actual } => write!(f, "hash mismatch: {} != {}", to_hex(expected), to_hex(actual)),
            Self::UnboundRelationship(m) | Self::ReplayMismatch(m) => write!(f, "{m}"),
            Self::UnknownSpec(h) | Self::UnknownModule(h) | Self::UnknownProof(h) | Self::DuplicateEntry(h) => write!(f, "{self:?} ({})", to_hex(h)),
            Self::ForbiddenAxiomMask(m) => write!(f, "forbidden axiom bits: 0x{m:x}"),
        }
    }
}

impl std::error::Error for CoreError {}
impl From<IoError> for CoreError { fn from(e: IoError) -> Self { Self::Io(e) } }
impl From<HolError> for CoreError { fn from(e: HolError) -> Self { Self::Hol(e) } }
impl From<ParseError> for CoreError { fn from(e: ParseError) -> Self { Self::Wasm(e) } }

fn check_axioms(mask: u32) -> Result<(), CoreError> { let bad = mask & !ALLOWED_FOUNDATIONAL_AXIOMS; if bad == 0 { Ok(()) } else { Err(CoreError::ForbiddenAxiomMask(bad)) } }

fn term_any(arena: &HolArena, root: TermId, pred: impl Fn(&TermKind) -> bool) -> bool {
    let (mut buf, mut sp, mut spill, mut seen, mut steps) = ([TermId(0); 64], 1usize, Vec::new(), None::<FxSet<TermId>>, 0usize);
    buf[0] = root;
    while let Some(t) = spill.pop().or_else(|| (sp > 0).then(|| { sp -= 1; buf[sp] })) {
        steps += 1; if steps > 64 && !seen.get_or_insert_with(FxSet::default).insert(t) { continue; }
        let Ok(kind) = arena.terms.get(t) else { continue };
        if pred(kind) { return true; }
        let push = |x: TermId, buf: &mut [TermId; 64], sp: &mut usize, spill: &mut Vec<TermId>| if *sp < 64 { buf[*sp] = x; *sp += 1; } else { spill.push(x); };
        match kind { TermKind::App(f, a) => { push(*f, &mut buf, &mut sp, &mut spill); push(*a, &mut buf, &mut sp, &mut spill); } TermKind::Abs(_, b) => push(*b, &mut buf, &mut sp, &mut spill), _ => {} }
    }
    false
}

pub fn term_contains_hash_lit(arena: &HolArena, term: TermId, target: &Hash) -> bool { term_any(arena, term, |k| matches!(k, TermKind::HashLit(h) if h == target)) }
pub fn term_contains_u64_lit(arena: &HolArena, term: TermId, target: u64) -> bool { term_any(arena, term, |k| matches!(k, TermKind::U64Lit(v) if *v == target)) }

pub struct Core {
    cas: CasStore, kernel: Kernel, known_modules: FxSet<Hash>, entries: Vec<AdmitEntry>,
    by_thm: FxMap<Hash, usize>, by_module: FxMap<Hash, Vec<usize>>, by_spec: FxMap<Hash, Vec<usize>>, by_dep_thm: FxMap<Hash, Vec<usize>>,
}

impl Core {
    fn from_empty(cas: CasStore) -> Self { Self { cas, kernel: Kernel::new(), known_modules: FxSet::default(), entries: Vec::new(), by_thm: FxMap::default(), by_module: FxMap::default(), by_spec: FxMap::default(), by_dep_thm: FxMap::default() } }
    pub fn in_memory() -> Self { Self::from_empty(CasStore::in_memory()) }
    pub fn open(dir: &Path) -> Result<Self, CoreError> { Self::replay_cas(CasStore::open(dir)?) }
    pub fn replay(dir: &Path) -> Result<Self, CoreError> {
        if !dir.is_dir() { return Err(CoreError::Io(IoError::new(ErrorKind::NotFound, "cas directory not found"))); }
        Self::replay_cas(CasStore::open(dir)?)
    }

    fn replay_cas(cas: CasStore) -> Result<Self, CoreError> {
        let mut core = Self::from_empty(cas);
        for h in core.cas.list_wasm_hashes()? { let b = core.cas.get_wasm(&h)?; parse_det_wasm(&b)?; core.kernel.register_wasm_module(b); core.known_modules.insert(h); }
        for (idx, entry) in core.cas.read_ledger()?.into_iter().enumerate() {
            if entry.entry_id != idx as u64 { return Err(CoreError::ReplayMismatch("entry_id sequence")); }
            check_axioms(entry.used_axioms)?;
            if core.find_entry(&entry.thm_hash, &entry.relationship).is_some() { return Err(CoreError::DuplicateEntry(entry.thm_hash)); }
            core.check_rel_targets(&entry.relationship)?;
            let (thm_hash, thm) = core.kernel.verify_holb(&core.cas.get_holb(&entry.proof_hash)?)?;
            check_axioms(thm.used_axioms.0)?; Self::check_rel_binding(core.kernel.arena(), &thm, &entry.relationship)?;
            if (thm_hash, thm.used_axioms.0, &thm.used_modules, &thm.used_thms) != (entry.thm_hash, entry.used_axioms, &entry.used_modules, &entry.used_thms) { return Err(CoreError::ReplayMismatch("derived theorem metadata mismatch")); }
            core.index_entry(entry);
        }
        Ok(core)
    }

    fn rebuild_kernel(&mut self) -> Result<(), CoreError> {
        let mut k = Kernel::new();
        for h in self.cas.list_wasm_hashes()? { k.register_wasm_module(self.cas.get_wasm(&h)?); }
        for e in &self.entries { k.verify_holb(&self.cas.get_holb(&e.proof_hash)?)?; }
        self.kernel = k; Ok(())
    }

    fn find_entry(&self, thm_hash: &Hash, rel: &Relationship) -> Option<&AdmitEntry> { self.by_thm.contains_key(thm_hash).then(|| self.entries.iter().find(|e| &e.thm_hash == thm_hash && &e.relationship == rel)).flatten() }

    fn check_rel_targets(&self, rel: &Relationship) -> Result<(), CoreError> {
        if let Some(s) = rel.spec_hash() { if self.kernel.get_thm(&s).is_none() { return Err(CoreError::UnknownSpec(s)); } }
        let (arr, n) = rel.module_arr();
        match rel {
            Relationship::Equivalent { .. } => for h in &arr[..n] { if !self.known_modules.contains(h) && self.kernel.get_thm(h).is_none() { return Err(CoreError::UnknownModule(*h)); } },
            _ => for m in &arr[..n] { if !self.known_modules.contains(m) { return Err(CoreError::UnknownModule(*m)); } },
        }
        Ok(())
    }

    fn check_rel_binding(arena: &HolArena, thm: &Thm, rel: &Relationship) -> Result<(), CoreError> {
        let has_h = |h: &Hash| term_contains_hash_lit(arena, thm.concl, h);
        let bound = |h: &Hash| thm.used_thms.contains(h) || has_h(h);
        if let Some(s) = rel.spec_hash() { if !bound(&s) { return Err(CoreError::UnboundRelationship("spec_hash not bound")); } }
        let (arr, n) = rel.module_arr();
        match rel {
            Relationship::Theorem => Ok(()),
            Relationship::Equivalent { .. } => if arr[..n].iter().all(bound) { Ok(()) } else { Err(CoreError::UnboundRelationship("equivalent hash not bound")) },
            Relationship::ResourceBound { module_hash: m, max_fuel } => if !has_h(m) { Err(CoreError::UnboundRelationship("module_hash not in concl")) } else if !term_contains_u64_lit(arena, thm.concl, *max_fuel) { Err(CoreError::UnboundRelationship("max_fuel not in concl")) } else { Ok(()) },
            _ => if arr[..n].iter().all(has_h) { Ok(()) } else { Err(CoreError::UnboundRelationship("module_hash not in concl")) },
        }
    }

    fn index_entry(&mut self, entry: AdmitEntry) {
        let idx = self.entries.len(); self.by_thm.entry(entry.thm_hash).or_insert(idx);
        let (arr, n) = entry.relationship.module_arr();
        for &m in &entry.used_modules { self.by_module.entry(m).or_default().push(idx); }
        for &m in &arr[..n] { if self.known_modules.contains(&m) && !entry.used_modules.contains(&m) { self.by_module.entry(m).or_default().push(idx); } }
        if let Some(s) = entry.relationship.spec_hash() { self.by_spec.entry(s).or_default().push(idx); }
        for &dep in &entry.used_thms { self.by_dep_thm.entry(dep).or_default().push(idx); }
        self.entries.push(entry);
    }

    pub fn put_wasm(&mut self, bytes: &[u8]) -> Result<Hash, CoreError> {
        let hash = self.cas.put_wasm(bytes)?; self.kernel.register_wasm_module(bytes.to_vec()); self.known_modules.insert(hash); Ok(hash)
    }

    pub fn admit(&mut self, holb_bytes: &[u8], rel: Relationship) -> Result<AdmitEntry, CoreError> {
        self.check_rel_targets(&rel)?;
        let (thm_hash, thm) = self.kernel.verify_holb(holb_bytes)?;
        let res = self.finish_admit(holb_bytes, rel, thm_hash, thm);
        if res.is_err() { self.rebuild_kernel()?; }
        res
    }

    fn finish_admit(&mut self, holb_bytes: &[u8], rel: Relationship, thm_hash: Hash, thm: Thm) -> Result<AdmitEntry, CoreError> {
        check_axioms(thm.used_axioms.0)?; Self::check_rel_binding(self.kernel.arena(), &thm, &rel)?;
        let proof_hash = sha256(holb_bytes);
        if let Some(e) = self.find_entry(&thm_hash, &rel) { return if e.proof_hash == proof_hash { Ok(e.clone()) } else { Err(CoreError::DuplicateEntry(thm_hash)) }; }
        let was_new = self.cas.put_holb_hashed(proof_hash, holb_bytes)?;
        let entry = AdmitEntry { entry_id: self.entries.len() as u64, proof_hash, thm_hash, relationship: rel, used_axioms: thm.used_axioms.0, used_modules: thm.used_modules, used_thms: thm.used_thms };
        if let Err(e) = self.cas.append_ledger_entry(&entry) { let _ = self.cas.remove_holb_if_new(&proof_hash, was_new); return Err(e); }
        self.index_entry(entry.clone()); Ok(entry)
    }

    pub fn record_score(&mut self, score: ScoreRecord) -> Result<(), CoreError> { self.cas.append_score(&score) }
    pub fn kernel(&self) -> &Kernel { &self.kernel }
    pub fn kernel_mut(&mut self) -> &mut Kernel { &mut self.kernel }
    pub fn entries(&self) -> &[AdmitEntry] { &self.entries }
    pub fn wasm_count(&self) -> usize { self.known_modules.len() }
    pub fn scores(&self) -> Result<Vec<ScoreRecord>, CoreError> { self.cas.read_scores() }
    pub fn get_wasm(&self, h: &Hash) -> Result<Vec<u8>, CoreError> { self.cas.get_wasm(h) }
    pub fn by_thm(&self, h: &Hash) -> Option<&AdmitEntry> { self.by_thm.get(h).map(|&i| &self.entries[i]) }
    pub fn by_module(&self, h: &Hash) -> Vec<&AdmitEntry> { self.lookup(&self.by_module, h) }
    pub fn by_spec(&self, h: &Hash) -> Vec<&AdmitEntry> { self.lookup(&self.by_spec, h) }
    pub fn dependents_of(&self, h: &Hash) -> Vec<&AdmitEntry> { self.lookup(&self.by_dep_thm, h) }
    fn lookup(&self, idx: &FxMap<Hash, Vec<usize>>, h: &Hash) -> Vec<&AdmitEntry> { idx.get(h).map_or_else(Vec::new, |v| v.iter().map(|&i| &self.entries[i]).collect()) }
}
