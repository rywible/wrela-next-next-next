//! Strictly untrusted Category 3a SDK module: Content-addressed storage (CAS) reader/writer.
//!
//! Zero TCB and zero logical authority — migrated from legacy Rust Layer-1
//! (`core/src/cas.rs`) for PR-50 preparation. All Layer-0 logical admission
//! goes strictly through `holw_core::seed::SeedCore` (`kernel/c99/holw-seed`).

use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::core::CoreError;
use crate::hol::FxMap;
use crate::relation::{AdmitEntry, ScoreRecord};
use crate::sha256::{from_hex, sha256, to_hex, Hash};
use crate::detwasm::parse_det_wasm;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum BlobKind { Wasm, Holb, Wchk }

impl BlobKind {
    const fn ext(self) -> &'static str {
        match self { Self::Wasm => "wasm", Self::Holb => "holb", Self::Wchk => "wchk" }
    }
}

enum Backend {
    Memory { blobs: FxMap<(BlobKind, Hash), Vec<u8>>, ledger: Vec<AdmitEntry>, scores: Vec<ScoreRecord> },
    Disk { root: PathBuf },
}

pub struct CasStore { backend: Backend }

impl CasStore {
    pub fn in_memory() -> Self { Self { backend: Backend::Memory { blobs: FxMap::default(), ledger: Vec::new(), scores: Vec::new() } } }
    pub fn open(dir: &Path) -> Result<Self, CoreError> { fs::create_dir_all(dir.join("blobs"))?; Ok(Self { backend: Backend::Disk { root: dir.to_path_buf() } }) }
    fn blob_path(root: &Path, hash: &Hash, kind: BlobKind) -> PathBuf { root.join("blobs").join(format!("{}.{}", to_hex(hash), kind.ext())) }

    fn verify(expected: &Hash, bytes: &[u8]) -> Result<(), CoreError> {
        let actual = sha256(bytes); if actual == *expected { Ok(()) } else { Err(CoreError::HashMismatch { expected: *expected, actual }) }
    }

    fn write_atomic(root: &Path, target: &Path, bytes: &[u8]) -> Result<(), CoreError> {
        let blobs_dir = root.join("blobs");
        let (mut file, tmp) = loop {
            let p = blobs_dir.join(format!(".tmp-{}-{}", std::process::id(), TMP_SEQ.fetch_add(1, Ordering::Relaxed)));
            match OpenOptions::new().write(true).create_new(true).open(&p) {
                Ok(f) => break (f, p),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(CoreError::Io(e)),
            }
        };
        let res = (|| -> std::io::Result<()> {
            file.write_all(bytes)?;
            file.sync_all()?;
            drop(file);
            fs::rename(&tmp, target)?;
            File::open(&blobs_dir)?.sync_all()?;
            Ok(())
        })();
        if res.is_err() { let _ = fs::remove_file(&tmp); }
        Ok(res?)
    }

    fn put_blob_hashed(&mut self, kind: BlobKind, hash: Hash, bytes: &[u8]) -> Result<bool, CoreError> {
        match &mut self.backend {
            Backend::Memory { blobs, .. } => Ok(match blobs.entry((kind, hash)) { std::collections::hash_map::Entry::Vacant(e) => { e.insert(bytes.to_vec()); true } _ => false }),
            Backend::Disk { root } => {
                let path = Self::blob_path(root, &hash, kind);
                match fs::read(&path) { Ok(ex) => { Self::verify(&hash, &ex)?; Ok(false) } Err(e) if e.kind() == ErrorKind::NotFound => { Self::write_atomic(root, &path, bytes)?; Ok(true) } Err(e) => Err(CoreError::Io(e)) }
            }
        }
    }

    fn get_blob(&self, kind: BlobKind, hash: &Hash, missing: CoreError) -> Result<Vec<u8>, CoreError> {
        let bytes = match &self.backend {
            Backend::Memory { blobs, .. } => blobs.get(&(kind, *hash)).cloned().ok_or(missing)?,
            Backend::Disk { root } => match fs::read(Self::blob_path(root, hash, kind)) { Ok(b) => b, Err(e) if e.kind() == ErrorKind::NotFound => return Err(missing), Err(e) => return Err(CoreError::Io(e)) },
        };
        Self::verify(hash, &bytes)?; Ok(bytes)
    }

    fn remove_blob_if_new(&mut self, kind: BlobKind, hash: &Hash, was_new: bool) -> Result<(), CoreError> {
        if !was_new { return Ok(()); }
        match &mut self.backend {
            Backend::Memory { blobs, .. } => { blobs.remove(&(kind, *hash)); Ok(()) }
            Backend::Disk { root } => match fs::remove_file(Self::blob_path(root, hash, kind)) { Ok(()) => Ok(()), Err(e) if e.kind() == ErrorKind::NotFound => Ok(()), Err(e) => Err(CoreError::Io(e)) },
        }
    }

    pub fn put_wasm(&mut self, bytes: &[u8]) -> Result<Hash, CoreError> { parse_det_wasm(bytes)?; let h = sha256(bytes); self.put_blob_hashed(BlobKind::Wasm, h, bytes)?; Ok(h) }
    pub fn get_wasm(&self, hash: &Hash) -> Result<Vec<u8>, CoreError> { self.get_blob(BlobKind::Wasm, hash, CoreError::UnknownModule(*hash)) }
    #[allow(dead_code)] pub(crate) fn put_holb(&mut self, bytes: &[u8]) -> Result<Hash, CoreError> { let h = sha256(bytes); self.put_blob_hashed(BlobKind::Holb, h, bytes)?; Ok(h) }
    pub(crate) fn put_holb_hashed(&mut self, hash: Hash, bytes: &[u8]) -> Result<bool, CoreError> { self.put_blob_hashed(BlobKind::Holb, hash, bytes) }
    pub fn get_holb(&self, hash: &Hash) -> Result<Vec<u8>, CoreError> { self.get_blob(BlobKind::Holb, hash, CoreError::UnknownProof(*hash)) }
    #[allow(dead_code)] pub(crate) fn has_holb(&self, hash: &Hash) -> bool { self.get_holb(hash).is_ok() }
    pub(crate) fn remove_holb_if_new(&mut self, hash: &Hash, was_new: bool) -> Result<(), CoreError> { self.remove_blob_if_new(BlobKind::Holb, hash, was_new) }
    pub(crate) fn put_wchk_hashed(&mut self, hash: Hash, bytes: &[u8]) -> Result<bool, CoreError> { self.put_blob_hashed(BlobKind::Wchk, hash, bytes) }
    pub fn get_wchk(&self, hash: &Hash) -> Result<Vec<u8>, CoreError> { self.get_blob(BlobKind::Wchk, hash, CoreError::UnknownProof(*hash)) }
    pub(crate) fn remove_wchk_if_new(&mut self, hash: &Hash, was_new: bool) -> Result<(), CoreError> { self.remove_blob_if_new(BlobKind::Wchk, hash, was_new) }

    fn append_line(path: &Path, line: &str) -> Result<(), CoreError> {
        if line.contains(['\n', '\r']) { return Err(CoreError::Json("line contains newline".into())); }
        let mut buf = Vec::with_capacity(line.len() + 1);
        buf.extend_from_slice(line.as_bytes());
        buf.push(b'\n');
        let mut f = OpenOptions::new().create(true).append(true).open(path)?;
        f.write_all(&buf)?;
        f.sync_all()?;
        Ok(())
    }
    fn read_lines<T>(path: &Path, parse: fn(&str) -> Result<T, String>) -> Result<Vec<T>, CoreError> {
        let s = match fs::read_to_string(path) { Ok(s) => s, Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Vec::new()), Err(e) => return Err(CoreError::Io(e)) };
        if s.is_empty() { return Ok(Vec::new()); }
        let Some(body) = s.strip_suffix('\n') else { return Err(CoreError::Json("truncated trailing line (missing newline)".into())); };
        body.split('\n').map(|l| parse(l).map_err(CoreError::Json)).collect()
    }

    pub(crate) fn append_ledger_entry(&mut self, e: &AdmitEntry) -> Result<(), CoreError> { match &mut self.backend { Backend::Memory { ledger, .. } => { ledger.push(e.clone()); Ok(()) } Backend::Disk { root } => Self::append_line(&root.join("ledger.jsonl"), &e.to_json_line()) } }
    pub fn read_ledger(&self) -> Result<Vec<AdmitEntry>, CoreError> { match &self.backend { Backend::Memory { ledger, .. } => Ok(ledger.clone()), Backend::Disk { root } => Self::read_lines(&root.join("ledger.jsonl"), AdmitEntry::from_json_line) } }
    pub fn append_score(&mut self, s: &ScoreRecord) -> Result<(), CoreError> { match &mut self.backend { Backend::Memory { scores, .. } => { scores.push(s.clone()); Ok(()) } Backend::Disk { root } => Self::append_line(&root.join("scores.jsonl"), &s.to_json_line()) } }
    pub fn read_scores(&self) -> Result<Vec<ScoreRecord>, CoreError> { match &self.backend { Backend::Memory { scores, .. } => Ok(scores.clone()), Backend::Disk { root } => Self::read_lines(&root.join("scores.jsonl"), ScoreRecord::from_json_line) } }

    pub fn list_wasm_hashes(&self) -> Result<Vec<Hash>, CoreError> {
        let mut hashes = match &self.backend {
            Backend::Memory { blobs, .. } => blobs.keys().filter(|(k, _)| *k == BlobKind::Wasm).map(|(_, h)| *h).collect(),
            Backend::Disk { root } => {
                let mut out = Vec::new();
                for ent in fs::read_dir(root.join("blobs"))? {
                    if let Some(stem) = ent?.file_name().to_str().filter(|s| !s.starts_with(".tmp-")).and_then(|s| s.strip_suffix(".wasm")) {
                        if stem.len() != 64 || !stem.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                            return Err(CoreError::Json(format!("non-canonical wasm filename: {stem}")));
                        }
                        out.push(from_hex(stem).ok_or_else(|| CoreError::Json(format!("bad wasm filename: {stem}")))?);
                    }
                }
                out
            }
        };
        hashes.sort_unstable();
        if hashes.windows(2).any(|w| w[0] == w[1]) { return Err(CoreError::Json("duplicate wasm hash".into())); }
        Ok(hashes)
    }
}
