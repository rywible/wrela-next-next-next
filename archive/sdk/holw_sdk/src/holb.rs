//! Strictly untrusted Category 3a SDK module: HOLB/WCHK wire format encoder and decoder.
//!
//! Zero TCB and zero logical authority — migrated from legacy Rust Layer-1
//! (`core/src/holb.rs`) for PR-50 preparation. All Layer-0 logical admission
//! goes strictly through `holw_core::seed::SeedCore` (`kernel/c99/holw-seed`).

use crate::hol::{
    trap_from_u8, trap_to_u8, FoundationalAxiomKind, FxMap, HolArena, HolError, ProofOp, TermId,
    term_kind, type_kind, TermEntry, TermKind, TypeEntry, TypeId, TypeKind, MAX_AST_DEPTH,
};
use crate::sha256::{Hash, Sha256};
use crate::detwasm::{Val, VmOutcome};
use crate::wasm_axioms::{SymbolicAluOp, WasmAxiomKind, WasmBridgeAxiomKind};

pub const HOLB_MAGIC: &[u8; 4] = b"HOLW";
pub const HOLB_VERSION: u8 = 1;
pub const WCHK_MAGIC: &[u8; 4] = b"WCHK";
pub const WCHK_VERSION: u8 = 1;
pub const MAX_HOLB_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_CANON_BYTES: usize = 4 * 1024 * 1024;
pub const MAX_WCHK_REFS: usize = 4096;
pub const MAX_WCHK_CERT_BYTES: usize = 4 * 1024 * 1024;
const MAX_HOLB_TYPES: usize = 65_536;
const MAX_HOLB_TERMS: usize = 262_144;
const MAX_HOLB_OPS: usize = 262_144;
const MAX_TY_ARGS: usize = 256;
const MAX_SUBST_LEN: usize = 4096;
const MAX_BYTES_LIT: usize = 4 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWchk<'a> {
    pub checker_id: u32,
    pub fuel: u64,
    pub claim: TermId,
    pub used_thms: Vec<Hash>,
    pub used_modules: Vec<Hash>,
    pub cert_bytes: &'a [u8],
}

struct Reader<'a> { bytes: &'a [u8], pos: usize }

impl<'a> Reader<'a> {
    #[inline] fn new(bytes: &'a [u8]) -> Self { Self { bytes, pos: 0 } }
    #[inline] fn remaining(&self) -> usize { self.bytes.len() - self.pos }
    #[inline]
    fn read_u8(&mut self) -> Result<u8, HolError> {
        let b = *self.bytes.get(self.pos).ok_or(HolError::UnexpectedEof)?;
        self.pos += 1;
        Ok(b)
    }
    #[inline]
    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], HolError> {
        let end = self.pos.checked_add(len).ok_or(HolError::UnexpectedEof)?;
        if end > self.bytes.len() { return Err(HolError::UnexpectedEof); }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    #[inline]
    fn read_hash(&mut self) -> Result<Hash, HolError> {
        let mut h = [0u8; 32];
        h.copy_from_slice(self.read_slice(32)?);
        Ok(h)
    }
    #[inline]
    fn read_u64(&mut self) -> Result<u64, HolError> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 { return Ok(u64::from(b0)); }
        let (mut res, mut shift) = (u64::from(b0 & 0x7f), 7u32);
        let mut result = Err(HolError::UnexpectedEof);
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if shift == 63 && b > 1 {
                result = Err(HolError::InvalidHolb("u64 varint overflow"));
                break;
            }
            res |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                result = Ok(res);
                break;
            }
            shift += 7;
        }
        result
    }
    #[inline]
    fn read_u32(&mut self) -> Result<u32, HolError> {
        let n = self.read_u64()?;
        if n > u32::MAX as u64 { Err(HolError::InvalidHolb("u32 varint overflow")) } else { Ok(n as u32) }
    }
    #[inline]
    fn read_u16(&mut self) -> Result<u16, HolError> {
        u16::try_from(self.read_u32()?).map_err(|_| HolError::InvalidHolb("u16 overflow"))
    }
    #[inline]
    fn read_count(&mut self, max: usize) -> Result<usize, HolError> {
        let n = self.read_u32()? as usize;
        if n > max { return Err(HolError::InvalidHolb("count exceeds limit")); }
        if n > self.remaining() { return Err(HolError::UnexpectedEof); }
        Ok(n)
    }
}

#[inline]
fn write_var64(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 { out.push(byte); break; }
        out.push(byte | 0x80);
    }
}
#[inline] fn write_var32(out: &mut Vec<u8>, v: u32) { write_var64(out, u64::from(v)); }

trait CanonSink {
    fn write(&mut self, b: &[u8]) -> Result<(), HolError>;
    #[inline] fn push(&mut self, b: u8) -> Result<(), HolError> { self.write(&[b]) }
}

struct VecSink { buf: Vec<u8>, rem: usize }
impl CanonSink for VecSink {
    #[inline] fn write(&mut self, b: &[u8]) -> Result<(), HolError> {
        if b.len() > self.rem { return Err(HolError::InvalidHolb("canonical size limit exceeded")); }
        self.rem -= b.len();
        self.buf.extend_from_slice(b);
        Ok(())
    }
}

struct HashSink { hasher: Sha256, buf: [u8; 512], len: usize, rem: usize }
impl HashSink {
    #[inline] fn new() -> Self {
        let mut s = Self { hasher: Sha256::new(), buf: [0u8; 512], len: 12, rem: MAX_CANON_BYTES };
        s.buf[..12].copy_from_slice(b"HOLW-THM-V1\0");
        s
    }
    #[inline] fn finish(mut self) -> Hash {
        if self.len > 0 { self.hasher.update(&self.buf[..self.len]); }
        self.hasher.finalize()
    }
}
impl CanonSink for HashSink {
    #[inline(always)] fn push(&mut self, b: u8) -> Result<(), HolError> {
        if self.rem == 0 { return Err(HolError::InvalidHolb("canonical size limit exceeded")); }
        self.rem -= 1;
        if self.len == self.buf.len() { self.hasher.update(&self.buf); self.len = 0; }
        self.buf[self.len] = b;
        self.len += 1;
        Ok(())
    }
    #[inline(always)] fn write(&mut self, b: &[u8]) -> Result<(), HolError> {
        if b.len() > self.rem { return Err(HolError::InvalidHolb("canonical size limit exceeded")); }
        self.rem -= b.len();
        if self.len + b.len() <= self.buf.len() {
            self.buf[self.len..self.len + b.len()].copy_from_slice(b);
            self.len += b.len();
        } else {
            if self.len > 0 { self.hasher.update(&self.buf[..self.len]); self.len = 0; }
            if b.len() >= self.buf.len() { self.hasher.update(b); }
            else { self.buf[..b.len()].copy_from_slice(b); self.len = b.len(); }
        }
        Ok(())
    }
}

fn len_u32(len: usize) -> Result<u32, HolError> {
    if len > u32::MAX as usize { Err(HolError::InvalidHolb("length overflow")) } else { Ok(len as u32) }
}

fn encode_args<S: CanonSink>(types: &[TypeEntry], args: &[TypeId], depth: u16, out: &mut S) -> Result<(), HolError> {
    out.write(&len_u32(args.len())?.to_le_bytes())?;
    let mut i = 0;
    let mut result = Ok(());
    while i < args.len() {
        if let Err(e) = encode_type_canon(types, args[i], depth, out) {
            result = Err(e);
            break;
        }
        i += 1;
    }
    result
}

fn encode_type_canon<S: CanonSink>(types: &[TypeEntry], ty: TypeId, depth: u16, out: &mut S) -> Result<(), HolError> {
    if depth > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("canonical depth limit exceeded")); }
    match type_kind(types, ty)? {
        TypeKind::Var(v) => { out.push(0)?; out.write(&v.to_le_bytes())?; }
        TypeKind::App(ctor, args) => {
            out.push(1)?;
            out.write(&ctor.to_le_bytes())?;
            encode_args(types, args, depth + 1, out)?;
        }
    }
    Ok(())
}

fn encode_term_canon<S: CanonSink>(types: &[TypeEntry], terms: &[TermEntry], t: TermId, depth: u16, out: &mut S) -> Result<(), HolError> {
    if depth > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("canonical depth limit exceeded")); }
    match term_kind(terms, t)? {
        TermKind::BVar(i, ty) => { out.push(0)?; out.write(&i.to_le_bytes())?; encode_type_canon(types, *ty, depth + 1, out)?; }
        TermKind::FVar(id, ty) => { out.push(1)?; out.write(&id.to_le_bytes())?; encode_type_canon(types, *ty, depth + 1, out)?; }
        TermKind::Const(id, args) => {
            out.push(2)?;
            out.write(&id.to_le_bytes())?;
            encode_args(types, args, depth + 1, out)?;
        }
        TermKind::App(f, a) => { out.push(3)?; encode_term_canon(types, terms, *f, depth + 1, out)?; encode_term_canon(types, terms, *a, depth + 1, out)?; }
        TermKind::Abs(ty, b) => { out.push(4)?; encode_type_canon(types, *ty, depth + 1, out)?; encode_term_canon(types, terms, *b, depth + 1, out)?; }
        TermKind::HashLit(h) => { out.push(5)?; out.write(h)?; }
        TermKind::BytesLit(b) => { out.push(6)?; out.write(&len_u32(b.len())?.to_le_bytes())?; out.write(b)?; }
        TermKind::U32Lit(v) => { out.push(7)?; out.write(&v.to_le_bytes())?; }
        TermKind::U64Lit(v) => { out.push(8)?; out.write(&v.to_le_bytes())?; }
        TermKind::OutcomeLit(o) => {
            out.push(9)?;
            match o {
                VmOutcome::Ok(None) => out.push(0)?,
                VmOutcome::Ok(Some(Val::I32(v))) => { out.push(1)?; out.write(&v.to_le_bytes())?; }
                VmOutcome::Ok(Some(Val::I64(v))) => { out.push(2)?; out.write(&v.to_le_bytes())?; }
                VmOutcome::Ok(Some(Val::V128(v))) => { out.push(4)?; out.write(v)?; }
                VmOutcome::Trap(tr) => { out.push(3)?; out.push(trap_to_u8(*tr))?; }
            }
        }
    }
    Ok(())
}

pub fn encode_term_canonical(arena: &HolArena, term: TermId) -> Result<Vec<u8>, HolError> {
    encode_from_nodes(arena.types.entries(), arena.terms.entries(), term)
}

fn encode_from_nodes(types: &[TypeEntry], terms: &[TermEntry], term: TermId) -> Result<Vec<u8>, HolError> {
    let mut sink = VecSink { buf: Vec::with_capacity(64), rem: MAX_CANON_BYTES };
    encode_term_canon(types, terms, term, 0, &mut sink)?;
    Ok(sink.buf)
}

pub fn hash_thm_concl(arena: &HolArena, concl: TermId) -> Result<Hash, HolError> {
    let mut sink = HashSink::new();
    encode_term_canon(arena.types.entries(), arena.terms.entries(), concl, 0, &mut sink)?;
    Ok(sink.finish())
}

pub(crate) fn hash_canonical_term_bytes(claim_bytes: &[u8]) -> Hash {
    let mut hasher = Sha256::new();
    hasher.update(b"HOLW-THM-V1\0");
    hasher.update(claim_bytes);
    hasher.finalize()
}

#[derive(Default)]
struct Pool {
    type_map: FxMap<TypeId, u32>,
    types: Vec<TypeId>,
    term_map: FxMap<TermId, u32>,
    terms: Vec<TermId>,
}

impl Pool {
    fn collect_ty(&mut self, arena: &HolArena, ty: TypeId, depth: u16) -> Result<u32, HolError> {
        if let Some(&idx) = self.type_map.get(&ty) { return Ok(idx); }
        if depth > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let TypeKind::App(_, args) = arena.types.get(ty)? {
            for &a in args { self.collect_ty(arena, a, depth + 1)?; }
        }
        let idx = len_u32(self.types.len())?;
        self.types.push(ty);
        self.type_map.insert(ty, idx);
        Ok(idx)
    }

    fn collect_tm(&mut self, arena: &HolArena, t: TermId, depth: u16) -> Result<u32, HolError> {
        if let Some(&idx) = self.term_map.get(&t) { return Ok(idx); }
        if depth > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        match arena.terms.get(t)? {
            TermKind::BVar(_, ty) | TermKind::FVar(_, ty) => { self.collect_ty(arena, *ty, depth + 1)?; }
            TermKind::Const(_, args) => { for &a in args { self.collect_ty(arena, a, depth + 1)?; } }
            TermKind::App(f, a) => { self.collect_tm(arena, *f, depth + 1)?; self.collect_tm(arena, *a, depth + 1)?; }
            TermKind::Abs(ty, b) => { self.collect_ty(arena, *ty, depth + 1)?; self.collect_tm(arena, *b, depth + 1)?; }
            TermKind::HashLit(_) | TermKind::BytesLit(_) | TermKind::U32Lit(_)
            | TermKind::U64Lit(_) | TermKind::OutcomeLit(_) => {}
        }
        let idx = len_u32(self.terms.len())?;
        self.terms.push(t);
        self.term_map.insert(t, idx);
        Ok(idx)
    }
}

fn write_pool(arena: &HolArena, pool: &Pool, out: &mut Vec<u8>) -> Result<(), HolError> {
    write_var32(out, pool.types.len() as u32);
    for &ty in &pool.types {
        match arena.types.get(ty)? {
            TypeKind::Var(v) => { out.push(0); write_var32(out, u32::from(*v)); }
            TypeKind::App(ctor, args) => {
                out.push(1);
                write_var32(out, *ctor);
                write_var32(out, args.len() as u32);
                for &a in args { write_var32(out, pool.type_map[&a]); }
            }
        }
    }

    write_var32(out, pool.terms.len() as u32);
    for &t in &pool.terms {
        match arena.terms.get(t)? {
            TermKind::BVar(i, ty) => { out.push(0); write_var32(out, *i); write_var32(out, pool.type_map[ty]); }
            TermKind::FVar(id, ty) => { out.push(1); write_var32(out, *id); write_var32(out, pool.type_map[ty]); }
            TermKind::Const(id, args) => {
                out.push(2);
                write_var32(out, *id);
                write_var32(out, args.len() as u32);
                for &a in args { write_var32(out, pool.type_map[&a]); }
            }
            TermKind::App(f, a) => { out.push(3); write_var32(out, pool.term_map[f]); write_var32(out, pool.term_map[a]); }
            TermKind::Abs(ty, b) => { out.push(4); write_var32(out, pool.type_map[ty]); write_var32(out, pool.term_map[b]); }
            TermKind::HashLit(h) => { out.push(5); out.extend_from_slice(h); }
            TermKind::BytesLit(b) => { out.push(6); write_var32(out, b.len() as u32); out.extend_from_slice(b); }
            TermKind::U32Lit(v) => { out.push(7); write_var32(out, *v); }
            TermKind::U64Lit(v) => { out.push(8); write_var64(out, *v); }
            TermKind::OutcomeLit(o) => {
                out.push(9);
                match o {
                    VmOutcome::Ok(None) => out.push(0),
                    VmOutcome::Ok(Some(Val::I32(v))) => { out.push(1); write_var32(out, *v); }
                    VmOutcome::Ok(Some(Val::I64(v))) => { out.push(2); write_var64(out, *v); }
                    VmOutcome::Ok(Some(Val::V128(v))) => { out.push(4); out.extend_from_slice(v); }
                    VmOutcome::Trap(tr) => { out.push(3); out.push(trap_to_u8(*tr)); }
                }
            }
        }
    }
    Ok(())
}

#[inline]
fn read_pool(arena: &mut HolArena, r: &mut Reader<'_>) -> Result<(Vec<TypeId>, Vec<TermId>), HolError> {
    let ty_n = r.read_count(MAX_HOLB_TYPES)?;
    let mut tys = Vec::with_capacity(ty_n.min(4096));
    for _ in 0..ty_n {
        let ty = match r.read_u8()? {
            0 => arena.ty_var(r.read_u16()?),
            1 => {
                let (ctor, n) = (r.read_u32()?, r.read_count(MAX_TY_ARGS)?);
                if ctor == crate::hol::TY_FUN && n == 2 {
                    let a = *tys.get(r.read_u32()? as usize).ok_or(HolError::PoolIndexOutOfRange)?;
                    let b = *tys.get(r.read_u32()? as usize).ok_or(HolError::PoolIndexOutOfRange)?;
                    arena.ty_fun(a, b)
                } else {
                    let mut args = Vec::with_capacity(n.min(256));
                    for _ in 0..n { args.push(*tys.get(r.read_u32()? as usize).ok_or(HolError::PoolIndexOutOfRange)?); }
                    arena.ty_app(ctor, args)
                }
            }
            tag => return Err(HolError::UnknownTag(tag)),
        };
        if arena.types.depth(ty) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("type depth limit exceeded")); }
        tys.push(ty);
    }

    let get_ty = |idx: u32| tys.get(idx as usize).copied().ok_or(HolError::PoolIndexOutOfRange);
    let tm_n = r.read_count(MAX_HOLB_TERMS)?;
    let mut tms = Vec::with_capacity(tm_n.min(4096));
    for _ in 0..tm_n {
        let tid = match r.read_u8()? {
            0 => arena.mk_bvar(r.read_u32()?, get_ty(r.read_u32()?)?),
            1 => arena.mk_fvar(r.read_u32()?, get_ty(r.read_u32()?)?),
            2 => {
                let (id, n) = (r.read_u32()?, r.read_count(MAX_TY_ARGS)?);
                if n == 0 {
                    arena.mk_const0(id)
                } else if id == crate::hol::CONST_EQ && n == 1 {
                    arena.mk_eq_const(get_ty(r.read_u32()?)?)
                } else {
                    let mut args = Vec::with_capacity(n.min(256));
                    for _ in 0..n { args.push(get_ty(r.read_u32()?)?); }
                    arena.mk_const(id, args)
                }
            }
            3 => {
                let f = *tms.get(r.read_u32()? as usize).ok_or(HolError::PoolIndexOutOfRange)?;
                let a = *tms.get(r.read_u32()? as usize).ok_or(HolError::PoolIndexOutOfRange)?;
                arena.mk_app(f, a)
            }
            4 => {
                let ty = get_ty(r.read_u32()?)?;
                let b = *tms.get(r.read_u32()? as usize).ok_or(HolError::PoolIndexOutOfRange)?;
                arena.mk_abs(ty, b)
            }
            5 => arena.intern_term(TermKind::HashLit(r.read_hash()?)),
            6 => { let n = r.read_count(MAX_BYTES_LIT)?; arena.intern_bytes(r.read_slice(n)?) }
            7 => arena.intern_term(TermKind::U32Lit(r.read_u32()?)),
            8 => arena.intern_term(TermKind::U64Lit(r.read_u64()?)),
            9 => arena.intern_term(TermKind::OutcomeLit(match r.read_u8()? {
                0 => VmOutcome::Ok(None),
                1 => VmOutcome::Ok(Some(Val::I32(r.read_u32()?))),
                2 => VmOutcome::Ok(Some(Val::I64(r.read_u64()?))),
                3 => { let t = r.read_u8()?; VmOutcome::Trap(trap_from_u8(t).ok_or(HolError::UnknownTag(t))?) }
                4 => {
                    let mut b = [0u8; 16];
                    b.copy_from_slice(r.read_slice(16)?);
                    VmOutcome::Ok(Some(Val::V128(b)))
                }
                tag => return Err(HolError::UnknownTag(tag)),
            })),
            tag => return Err(HolError::UnknownTag(tag)),
        };
        if arena.terms.depth(tid) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("term depth limit exceeded")); }
        tms.push(tid);
    }
    Ok((tys, tms))
}

pub fn encode_wchk(
    arena: &HolArena,
    checker_id: u32,
    fuel: u64,
    claim: TermId,
    used_thms: &[Hash],
    used_modules: &[Hash],
    cert_bytes: &[u8],
) -> Result<Vec<u8>, HolError> {
    if checker_id == 0 { return Err(HolError::InvalidHolb("wchk checker_id must be >= 1")); }
    if fuel == 0 { return Err(HolError::InvalidHolb("wchk fuel must be > 0")); }
    if used_thms.len() > MAX_WCHK_REFS || used_modules.len() > MAX_WCHK_REFS {
        return Err(HolError::InvalidHolb("wchk ref list too large"));
    }
    if cert_bytes.len() > MAX_WCHK_CERT_BYTES {
        return Err(HolError::InvalidHolb("wchk cert too large"));
    }
    let mut pool = Pool::default();
    let claim_idx = pool.collect_tm(arena, claim, 0)?;
    let mut out = Vec::with_capacity(128 + cert_bytes.len());
    out.extend_from_slice(WCHK_MAGIC);
    out.push(WCHK_VERSION);
    write_var32(&mut out, checker_id);
    write_var64(&mut out, fuel);
    write_pool(arena, &pool, &mut out)?;
    write_var32(&mut out, claim_idx);
    write_var32(&mut out, len_u32(used_thms.len())?);
    for h in used_thms { out.extend_from_slice(h); }
    write_var32(&mut out, len_u32(used_modules.len())?);
    for h in used_modules { out.extend_from_slice(h); }
    write_var32(&mut out, len_u32(cert_bytes.len())?);
    out.extend_from_slice(cert_bytes);
    if out.len() > MAX_HOLB_BYTES { return Err(HolError::InvalidHolb("wchk too large")); }
    Ok(out)
}

pub fn decode_wchk<'a>(arena: &mut HolArena, bytes: &'a [u8]) -> Result<DecodedWchk<'a>, HolError> {
    if bytes.len() > MAX_HOLB_BYTES { return Err(HolError::InvalidHolb("wchk too large")); }
    let mut r = Reader::new(bytes);
    if r.read_slice(4)? != WCHK_MAGIC { return Err(HolError::InvalidHolb("bad wchk magic")); }
    if r.read_u8()? != WCHK_VERSION { return Err(HolError::InvalidHolb("unsupported wchk version")); }
    let checker_id = r.read_u32()?;
    if checker_id == 0 { return Err(HolError::InvalidHolb("wchk checker_id must be >= 1")); }
    let fuel = r.read_u64()?;
    if fuel == 0 { return Err(HolError::InvalidHolb("wchk fuel must be > 0")); }
    let (_, tms) = read_pool(arena, &mut r)?;
    let claim = *tms.get(r.read_u32()? as usize).ok_or(HolError::PoolIndexOutOfRange)?;
    let thm_n = r.read_count(MAX_WCHK_REFS)?;
    if thm_n.saturating_mul(32) > r.remaining() { return Err(HolError::UnexpectedEof); }
    let mut used_thms = Vec::with_capacity(thm_n.min(256));
    for _ in 0..thm_n { used_thms.push(r.read_hash()?); }
    let mod_n = r.read_count(MAX_WCHK_REFS)?;
    if mod_n.saturating_mul(32) > r.remaining() { return Err(HolError::UnexpectedEof); }
    let mut used_modules = Vec::with_capacity(mod_n.min(256));
    for _ in 0..mod_n { used_modules.push(r.read_hash()?); }
    let cert_n = r.read_count(MAX_WCHK_CERT_BYTES)?;
    let cert_bytes = r.read_slice(cert_n)?;
    if r.remaining() != 0 { return Err(HolError::TrailingBytes); }
    Ok(DecodedWchk { checker_id, fuel, claim, used_thms, used_modules, cert_bytes })
}

pub fn encode_holb(arena: &HolArena, ops: &[ProofOp]) -> Result<Vec<u8>, HolError> {
    let mut pool = Pool::default();
    for op in ops {
        match op {
            ProofOp::Refl(t) | ProofOp::Assume(t) | ProofOp::DefConst { rhs: t, .. } => { pool.collect_tm(arena, *t, 0)?; }
            ProofOp::Abs { ty, .. } => { pool.collect_ty(arena, *ty, 0)?; }
            ProofOp::Beta { abs, arg } => { pool.collect_tm(arena, *abs, 0)?; pool.collect_tm(arena, *arg, 0)?; }
            ProofOp::InstType { subst, .. } => { for &(_, ty) in subst { pool.collect_ty(arena, ty, 0)?; } }
            ProofOp::InstTerm { subst, .. } => { for &(_, ty, r) in subst { pool.collect_ty(arena, ty, 0)?; pool.collect_tm(arena, r, 0)?; } }
            _ => {}
        }
    }

    let mut out = Vec::with_capacity(128);
    out.extend_from_slice(HOLB_MAGIC);
    out.push(HOLB_VERSION);
    write_pool(arena, &pool, &mut out)?;

    write_var32(&mut out, ops.len() as u32);
    for op in ops {
        match op {
            ProofOp::Refl(t) => { out.push(0); write_var32(&mut out, pool.term_map[t]); }
            ProofOp::Trans(a, b) => { out.push(1); write_var32(&mut out, *a); write_var32(&mut out, *b); }
            ProofOp::MkComb(f, a) => { out.push(2); write_var32(&mut out, *f); write_var32(&mut out, *a); }
            ProofOp::Abs { fvar_id, ty, thm } => {
                out.push(3); write_var32(&mut out, *fvar_id); write_var32(&mut out, pool.type_map[ty]); write_var32(&mut out, *thm);
            }
            ProofOp::Beta { abs, arg } => { out.push(4); write_var32(&mut out, pool.term_map[abs]); write_var32(&mut out, pool.term_map[arg]); }
            ProofOp::Assume(t) => { out.push(5); write_var32(&mut out, pool.term_map[t]); }
            ProofOp::EqMp { eq_thm, p_thm } => { out.push(6); write_var32(&mut out, *eq_thm); write_var32(&mut out, *p_thm); }
            ProofOp::DeductAntisym(a, b) => { out.push(7); write_var32(&mut out, *a); write_var32(&mut out, *b); }
            ProofOp::InstType { subst, thm } => {
                out.push(8);
                write_var32(&mut out, subst.len() as u32);
                for &(k, ty) in subst { write_var32(&mut out, u32::from(k)); write_var32(&mut out, pool.type_map[&ty]); }
                write_var32(&mut out, *thm);
            }
            ProofOp::InstTerm { subst, thm } => {
                out.push(9);
                write_var32(&mut out, subst.len() as u32);
                for &(id, ty, r) in subst { write_var32(&mut out, id); write_var32(&mut out, pool.type_map[&ty]); write_var32(&mut out, pool.term_map[&r]); }
                write_var32(&mut out, *thm);
            }
            ProofOp::DefConst { id, ty_arity, rhs } => {
                out.push(10); write_var32(&mut out, *id); write_var32(&mut out, u32::from(*ty_arity)); write_var32(&mut out, pool.term_map[rhs]);
            }
            ProofOp::DefType { ty_id, ty_arity, abs_id, rep_id, witness_thm } => {
                out.push(11);
                for v in [*ty_id, u32::from(*ty_arity), *abs_id, *rep_id, *witness_thm] { write_var32(&mut out, v); }
            }
            ProofOp::FoundationalAxiom(kind) => {
                out.push(12);
                match kind {
                    FoundationalAxiomKind::HolEta => out.push(0),
                    FoundationalAxiomKind::HolChoice => out.push(1),
                    FoundationalAxiomKind::HolInfinity => out.push(2),
                    FoundationalAxiomKind::Wasm(WasmAxiomKind::DecodeDeterminism) => out.push(3),
                    FoundationalAxiomKind::Wasm(WasmAxiomKind::FuelMonotonicity) => out.push(4),
                    FoundationalAxiomKind::Wasm(WasmAxiomKind::OutOfFuelZero) => out.push(5),
                    FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(op)) => { out.push(6); out.push(op.to_tag()); }
                    FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval { op, a, b }) => {
                        out.push(7); out.push(op.to_tag()); write_var32(&mut out, *a); write_var32(&mut out, *b);
                    }
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkIsOk) => out.push(8),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkNeqOof) => out.push(9),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkI32LitEq { v }) => {
                        out.push(10); write_var32(&mut out, *v);
                    }
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmOkInj) => out.push(11),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::PackWchkInputInj) => out.push(12),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::PackWchkInputLayout) => out.push(13),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::BytesExt) => out.push(14),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::BytesGet32Le) => out.push(15),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmMem32Le) => out.push(16),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::EvalViaVmRun) => out.push(17),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmRunBasics) => out.push(18),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmFuelInd) => out.push(19),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmFuelTrans) => out.push(20),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32LogicCmp) => out.push(21),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32RingArith) => out.push(22),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U64FuelLaws) => out.push(23),
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32LitNeq { a, b }) => {
                        out.push(24); write_var32(&mut out, *a); write_var32(&mut out, *b);
                    }
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32AluEval { op_byte, a, b }) => {
                        out.push(25); out.push(*op_byte); write_var32(&mut out, *a); write_var32(&mut out, *b);
                    }
                    FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U64FuelEval { a, b }) => {
                        out.push(26); write_var64(&mut out, *a); write_var64(&mut out, *b);
                    }
                }
            }
            ProofOp::RefThm(h) => { out.push(13); out.extend_from_slice(h); }
            ProofOp::WasmEval { wasm_hash, input_bytes, fuel } => {
                out.push(14);
                out.extend_from_slice(wasm_hash);
                write_var32(&mut out, input_bytes.len() as u32);
                out.extend_from_slice(input_bytes);
                write_var64(&mut out, *fuel);
            }
            ProofOp::WasmBridge { module_hash, fuel } => {
                out.push(15);
                out.extend_from_slice(module_hash);
                write_var64(&mut out, *fuel);
            }
            ProofOp::WasmBytes { module_hash } => {
                out.push(16);
                out.extend_from_slice(module_hash);
            }
            ProofOp::WasmStepRefl { module_hash, func_idx, start_pc, end_pc } => {
                out.push(17);
                out.extend_from_slice(module_hash);
                write_var32(&mut out, *func_idx);
                write_var32(&mut out, *start_pc);
                write_var32(&mut out, *end_pc);
            }
        }
    }
    Ok(out)
}

pub fn decode_holb(arena: &mut HolArena, bytes: &[u8]) -> Result<Vec<ProofOp>, HolError> {
    if bytes.len() > MAX_HOLB_BYTES { return Err(HolError::InvalidHolb("holb too large")); }
    let mut r = Reader::new(bytes);
    if r.read_slice(4)? != HOLB_MAGIC { return Err(HolError::InvalidHolb("bad magic")); }
    if r.read_u8()? != HOLB_VERSION { return Err(HolError::InvalidHolb("unsupported version")); }
    let (tys, tms) = read_pool(arena, &mut r)?;
    let get_ty = |idx: u32| tys.get(idx as usize).copied().ok_or(HolError::PoolIndexOutOfRange);
    let get_tm = |idx: u32| tms.get(idx as usize).copied().ok_or(HolError::PoolIndexOutOfRange);
    let op_n = r.read_count(MAX_HOLB_OPS)?;
    let mut ops = Vec::with_capacity(op_n.min(4096));
    for _ in 0..op_n {
        let op = match r.read_u8()? {
            0 => ProofOp::Refl(get_tm(r.read_u32()?)?),
            1 => ProofOp::Trans(r.read_u32()?, r.read_u32()?),
            2 => ProofOp::MkComb(r.read_u32()?, r.read_u32()?),
            3 => ProofOp::Abs { fvar_id: r.read_u32()?, ty: get_ty(r.read_u32()?)?, thm: r.read_u32()? },
            4 => ProofOp::Beta { abs: get_tm(r.read_u32()?)?, arg: get_tm(r.read_u32()?)? },
            5 => ProofOp::Assume(get_tm(r.read_u32()?)?),
            6 => ProofOp::EqMp { eq_thm: r.read_u32()?, p_thm: r.read_u32()? },
            7 => ProofOp::DeductAntisym(r.read_u32()?, r.read_u32()?),
            8 => {
                let n = r.read_count(MAX_SUBST_LEN)?;
                let mut subst = Vec::with_capacity(n.min(256));
                for _ in 0..n { subst.push((r.read_u16()?, get_ty(r.read_u32()?)?)); }
                ProofOp::InstType { subst, thm: r.read_u32()? }
            }
            9 => {
                let n = r.read_count(MAX_SUBST_LEN)?;
                let mut subst = Vec::with_capacity(n.min(256));
                for _ in 0..n { subst.push((r.read_u32()?, get_ty(r.read_u32()?)?, get_tm(r.read_u32()?)?)); }
                ProofOp::InstTerm { subst, thm: r.read_u32()? }
            }
            10 => ProofOp::DefConst { id: r.read_u32()?, ty_arity: r.read_u16()?, rhs: get_tm(r.read_u32()?)? },
            11 => ProofOp::DefType {
                ty_id: r.read_u32()?, ty_arity: r.read_u16()?,
                abs_id: r.read_u32()?, rep_id: r.read_u32()?, witness_thm: r.read_u32()?,
            },
            12 => {
                let ax = match r.read_u8()? {
                    0 => FoundationalAxiomKind::HolEta,
                    1 => FoundationalAxiomKind::HolChoice,
                    2 => FoundationalAxiomKind::HolInfinity,
                    3 => FoundationalAxiomKind::Wasm(WasmAxiomKind::DecodeDeterminism),
                    4 => FoundationalAxiomKind::Wasm(WasmAxiomKind::FuelMonotonicity),
                    5 => FoundationalAxiomKind::Wasm(WasmAxiomKind::OutOfFuelZero),
                    6 => {
                        let t = r.read_u8()?;
                        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(SymbolicAluOp::from_tag(t).ok_or(HolError::UnknownAxiom(t))?))
                    }
                    7 => {
                        let t = r.read_u8()?;
                        let op = SymbolicAluOp::from_tag(t).ok_or(HolError::UnknownAxiom(t))?;
                        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval { op, a: r.read_u32()?, b: r.read_u32()? })
                    }
                    8 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkIsOk),
                    9 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkNeqOof),
                    10 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkI32LitEq { v: r.read_u32()? }),
                    11 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmOkInj),
                    12 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::PackWchkInputInj),
                    13 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::PackWchkInputLayout),
                    14 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::BytesExt),
                    15 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::BytesGet32Le),
                    16 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmMem32Le),
                    17 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::EvalViaVmRun),
                    18 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmRunBasics),
                    19 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmFuelInd),
                    20 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::VmFuelTrans),
                    21 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32LogicCmp),
                    22 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32RingArith),
                    23 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U64FuelLaws),
                    24 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32LitNeq { a: r.read_u32()?, b: r.read_u32()? }),
                    25 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U32AluEval { op_byte: r.read_u8()?, a: r.read_u32()?, b: r.read_u32()? }),
                    26 => FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::U64FuelEval { a: r.read_u64()?, b: r.read_u64()? }),
                    tag => return Err(HolError::UnknownAxiom(tag)),
                };
                ProofOp::FoundationalAxiom(ax)
            }
            13 => ProofOp::RefThm(r.read_hash()?),
            14 => {
                let wasm_hash = r.read_hash()?;
                let n = r.read_count(MAX_BYTES_LIT)?;
                let input_bytes = r.read_slice(n)?.to_vec();
                ProofOp::WasmEval { wasm_hash, input_bytes, fuel: r.read_u64()? }
            }
            15 => ProofOp::WasmBridge { module_hash: r.read_hash()?, fuel: r.read_u64()? },
            16 => ProofOp::WasmBytes { module_hash: r.read_hash()? },
            17 => ProofOp::WasmStepRefl {
                module_hash: r.read_hash()?,
                func_idx: r.read_u32()?,
                start_pc: r.read_u32()?,
                end_pc: r.read_u32()?,
            },
            tag => return Err(HolError::UnknownTag(tag)),
        };
        ops.push(op);
    }
    if r.remaining() != 0 { return Err(HolError::TrailingBytes); }
    Ok(ops)
}
