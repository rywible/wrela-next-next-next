//! Strictly untrusted Category 3a SDK module: HOL-W term/type arena and proof-construction kernel mirror.
//!
//! Zero TCB and zero logical authority — migrated from legacy Rust Layer-1
//! (`core/src/hol.rs`) for PR-50 preparation. All Layer-0 logical admission
//! goes strictly through `holw_core::seed::SeedCore` (`core/seed/holw-seed`).

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash as StdHash, Hasher};

use crate::holb::{
    decode_holb, decode_wchk, encode_term_canonical, hash_canonical_term_bytes, hash_thm_concl,
    MAX_HOLB_BYTES,
};
use crate::sha256::{sha256, Hash};
use crate::detwasm::{
    eval_into_scratch, lift_detvm_block, lift_detvm_init, lift_straight_line_i32, parse_det_wasm,
    BridgeNode, CallPost, DetModule, DetVmBlockLift, DetVmInitLift, ParseError, Trap, Val,
    VmBlockTerm, VmExprNode, VmMemoryConfig, VmOutcome, VmScratch,
};
use crate::wasm_axioms::{
    instantiate_wasm_axiom, instantiate_wasm_bridge_axiom, BlockAluOp, WasmAxiomKind,
    WasmBridgeAxiomKind,
};

pub const MAX_AST_DEPTH: u16 = 1024;
const MAX_TC_STEPS: usize = 262_144;

pub const TY_BOOL: u32 = 0;
pub const TY_FUN: u32 = 1;
pub const TY_BYTES: u32 = 2;
pub const TY_HASH: u32 = 3;
pub const TY_U64: u32 = 4;
pub const TY_OUTCOME: u32 = 5;
pub const TY_U32: u32 = 6;
pub const CONST_IND_TYPE_ID: u32 = 7;
pub const TY_VM_STATE: u32 = 8;

pub const CONST_EQ: u32 = 0;
pub const CONST_EVAL_WASM: u32 = 1;
pub const CONST_CHOICE: u32 = 2;
pub const CONST_WASM_DECODE_OK: u32 = 3;
pub const CONST_WASM_STEP: u32 = 4;
pub const CONST_WASM_IS_OK: u32 = 5;
pub const CONST_ENCODE_I32_LE: u32 = 6;
pub const CONST_OUTCOME_OK_I32: u32 = 7;
pub const CONST_PACK_WCHK_INPUT: u32 = 8;
pub const CONST_WASM_BYTES: u32 = 9;
pub const CONST_BYTES_LEN: u32 = 10;
pub const CONST_BYTES_GET8: u32 = 11;
pub const CONST_BYTES_GET32: u32 = 12;
pub const CONST_VM_INIT: u32 = 13;
pub const CONST_VM_RUN: u32 = 14;
pub const CONST_VM_RESULT: u32 = 15;
pub const CONST_VM_DONE: u32 = 16;
pub const CONST_VM_RET_OK: u32 = 17;
pub const CONST_VM_RET_VAL: u32 = 18;
pub const CONST_VM_FUNC: u32 = 19;
pub const CONST_VM_PC: u32 = 20;
pub const CONST_VM_LOCAL: u32 = 21;
pub const CONST_VM_GLOBAL: u32 = 22;
pub const CONST_VM_MEM8: u32 = 23;
pub const CONST_VM_MEM32: u32 = 24;
pub const CONST_VM_MEM_LEN: u32 = 25;
pub const CONST_VM_CALL_DEPTH: u32 = 26;
pub const CONST_VM_FUEL: u32 = 27;
pub const CONST_VM_FUEL_LT: u32 = 28;
pub const CONST_U64_LE: u32 = 29;
pub const CONST_U64_SUB: u32 = 30;
pub const CONST_U64_ADD: u32 = 31;

const TRAPS: [Trap; 12] = [
    Trap::Unreachable, Trap::OutOfFuel, Trap::StackUnderflow, Trap::TypeMismatch,
    Trap::BadLocal, Trap::BadGlobal, Trap::BadFunc, Trap::BadIndirectCall,
    Trap::OutOfBounds, Trap::DivByZero, Trap::IntOverflow, Trap::CallDepthExceeded,
];

pub(crate) fn trap_to_u8(t: Trap) -> u8 {
    match t {
        Trap::Unreachable => 0, Trap::OutOfFuel => 1, Trap::StackUnderflow => 2, Trap::TypeMismatch => 3,
        Trap::BadLocal => 4, Trap::BadGlobal => 5, Trap::BadFunc => 6, Trap::BadIndirectCall => 7,
        Trap::OutOfBounds => 8, Trap::DivByZero => 9, Trap::IntOverflow => 10, Trap::CallDepthExceeded => 11,
    }
}
pub(crate) fn trap_from_u8(b: u8) -> Option<Trap> { TRAPS.get(b as usize).copied() }

#[derive(Default)]
pub(crate) struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline] fn finish(&self) -> u64 { self.0 }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        let mut h = self.0;
        let (chunks, rem) = bytes.as_chunks::<8>();
        for c in chunks { h = (h.rotate_left(5) ^ u64::from_ne_bytes(*c)).wrapping_mul(K); }
        for &b in rem { h = (h.rotate_left(5) ^ u64::from(b)).wrapping_mul(K); }
        self.0 = h;
    }
    #[inline] fn write_u32(&mut self, i: u32) { self.0 = (self.0.rotate_left(5) ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95); }
    #[inline] fn write_u64(&mut self, i: u64) { self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517c_c1b7_2722_0a95); }
}

pub(crate) type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
pub(crate) type FxSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TypeKind { Var(u16), App(u32, Vec<TypeId>) }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermKind {
    BVar(u32, TypeId), FVar(u32, TypeId), Const(u32, Vec<TypeId>),
    App(TermId, TermId), Abs(TypeId, TermId),
    HashLit(Hash), BytesLit(Vec<u8>), U32Lit(u32), U64Lit(u64), OutcomeLit(VmOutcome),
}

impl StdHash for TermKind {
    fn hash<H: Hasher>(&self, s: &mut H) {
        match self {
            TermKind::BVar(i, t) => { 0u8.hash(s); i.hash(s); t.hash(s); }
            TermKind::FVar(id, t) => { 1u8.hash(s); id.hash(s); t.hash(s); }
            TermKind::Const(id, a) => { 2u8.hash(s); id.hash(s); a.hash(s); }
            TermKind::App(f, a) => { 3u8.hash(s); f.hash(s); a.hash(s); }
            TermKind::Abs(t, b) => { 4u8.hash(s); t.hash(s); b.hash(s); }
            TermKind::HashLit(h) => { 5u8.hash(s); h.hash(s); }
            TermKind::BytesLit(b) => { 6u8.hash(s); b.hash(s); }
            TermKind::U32Lit(v) => { 7u8.hash(s); v.hash(s); }
            TermKind::U64Lit(v) => { 8u8.hash(s); v.hash(s); }
            TermKind::OutcomeLit(o) => {
                9u8.hash(s);
                match o {
                    VmOutcome::Ok(None) => 0u8.hash(s),
                    VmOutcome::Ok(Some(Val::I32(v))) => { 1u8.hash(s); v.hash(s); }
                    VmOutcome::Ok(Some(Val::I64(v))) => { 2u8.hash(s); v.hash(s); }
                    VmOutcome::Ok(Some(Val::V128(v))) => { 4u8.hash(s); v.hash(s); }
                    VmOutcome::Trap(t) => { 3u8.hash(s); trap_to_u8(*t).hash(s); }
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstSig { pub ty_arity: u16, pub ty: TypeId }

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct AxiomSet(pub u32);

impl AxiomSet {
    pub const EMPTY: Self = Self(0);
    pub const HOL_ETA: Self = Self(1 << 0);
    pub const HOL_CHOICE: Self = Self(1 << 1);
    pub const HOL_INFINITY: Self = Self(1 << 2);
    pub const WASM_EVAL_REFL: Self = Self(1 << 3);
    pub const WASM_SMALL_STEP: Self = Self(1 << 4);
    pub const WASM_BYTECODE_BRIDGE: Self = Self(1 << 5);
    #[inline] pub const fn union(self, other: Self) -> Self { Self(crate::decisions::merge_axioms(self.0, other.0)) }
    #[inline] pub const fn contains(self, other: Self) -> bool { (self.0 & other.0) == other.0 }
    #[inline] pub const fn is_empty(self) -> bool { self.0 == 0 }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FoundationalAxiomKind {
    HolEta,
    HolChoice,
    HolInfinity,
    Wasm(WasmAxiomKind),
    WasmBridge(WasmBridgeAxiomKind),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Thm {
    pub hyps: Vec<TermId>,
    pub concl: TermId,
    pub used_axioms: AxiomSet,
    pub used_modules: Vec<Hash>,
    pub used_thms: Vec<Hash>,
}

impl Thm {
    pub(crate) fn pure(concl: TermId, used_axioms: AxiomSet) -> Self {
        Self { hyps: Vec::new(), concl, used_axioms, used_modules: Vec::new(), used_thms: Vec::new() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofOp {
    Refl(TermId), Trans(u32, u32), MkComb(u32, u32),
    Abs { fvar_id: u32, ty: TypeId, thm: u32 },
    Beta { abs: TermId, arg: TermId },
    Assume(TermId),
    EqMp { eq_thm: u32, p_thm: u32 },
    DeductAntisym(u32, u32),
    InstType { subst: Vec<(u16, TypeId)>, thm: u32 },
    InstTerm { subst: Vec<(u32, TypeId, TermId)>, thm: u32 },
    DefConst { id: u32, ty_arity: u16, rhs: TermId },
    DefType { ty_id: u32, ty_arity: u16, abs_id: u32, rep_id: u32, witness_thm: u32 },
    FoundationalAxiom(FoundationalAxiomKind),
    RefThm(Hash),
    WasmEval { wasm_hash: Hash, input_bytes: Vec<u8>, fuel: u64 },
    WasmBridge { module_hash: Hash, fuel: u64 },
    WasmBytes { module_hash: Hash },
    WasmStepRefl { module_hash: Hash, func_idx: u32, start_pc: u32, end_pc: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HolError {
    InvalidTypeId(TypeId), InvalidTermId(TermId), UnknownType(u32),
    TypeArityMismatch { id: u32, expected: u16, got: usize },
    UnknownConst(u32), ConstTypeArityMismatch { id: u32, expected: u16, got: usize },
    DuplicateConst(u32), DuplicateType(u32), DanglingBVar(u32),
    TypeMismatch, NotFunctionType, NotEquality, NotAbstraction, NotApplication, NotBool,
    TermMismatch, VarFreeInHyps, NonClosedDef, FreeTypeVarInDef, UnclosedHypotheses,
    EmptyProof, InvalidThmRef(u32), DuplicateSubst, UninternedType,
    UnknownAxiom(u8), UnknownThm(Hash), UnknownWasmModule(Hash), WasmParse(ParseError),
    InvalidHolb(&'static str), UnknownTag(u8), UnexpectedEof, TrailingBytes, PoolIndexOutOfRange,
}

#[derive(Debug, Clone)]
pub(crate) struct TypeEntry { kind: TypeKind, max_tyvar: i32, depth: u16 }

#[inline]
pub(crate) fn type_kind(nodes: &[TypeEntry], id: TypeId) -> Result<&TypeKind, HolError> {
    match nodes.get(id.0 as usize) {
        Some(e) => Ok(&e.kind),
        None => Err(HolError::InvalidTypeId(id)),
    }
}

#[inline]
fn dest_fun(nodes: &[TypeEntry], ty: TypeId) -> Result<(TypeId, TypeId), HolError> {
    match type_kind(nodes, ty)? {
        TypeKind::App(TY_FUN, args) if args.len() == 2 => Ok((args[0], args[1])),
        _ => Err(HolError::NotFunctionType),
    }
}

#[derive(Debug, Default)]
pub struct TypeArena { nodes: Vec<TypeEntry>, map: FxMap<TypeKind, TypeId>, fun_cache: FxMap<(TypeId, TypeId), TypeId> }

impl TypeArena {
    pub fn intern(&mut self, kind: TypeKind) -> TypeId {
        if let Some(&id) = self.map.get(&kind) { return id; }
        let (max_tyvar, depth) = match &kind {
            TypeKind::Var(v) => (i32::from(*v), 1u16),
            TypeKind::App(_, args) => (
                args.iter().map(|a| self.max_tyvar(*a)).max().unwrap_or(-1),
                // A scratch caller can supply the next ID itself. Never let a
                // forward edge acquire a small depth and enter recursion.
                args.iter().map(|a| self.nodes.get(a.0 as usize).map_or(u16::MAX, |e| e.depth))
                    .max().unwrap_or(0).saturating_add(1),
            ),
        };
        let id = TypeId(self.nodes.len() as u32);
        if let TypeKind::App(TY_FUN, ref args) = kind { if args.len() == 2 { self.fun_cache.insert((args[0], args[1]), id); } }
        self.nodes.push(TypeEntry { kind: kind.clone(), max_tyvar, depth });
        self.map.insert(kind, id);
        id
    }
    #[inline] pub fn intern_fun(&mut self, dom: TypeId, cod: TypeId) -> TypeId {
        self.fun_cache.get(&(dom, cod)).copied().unwrap_or_else(|| self.intern(TypeKind::App(TY_FUN, vec![dom, cod])))
    }
    #[inline] pub fn get(&self, id: TypeId) -> Result<&TypeKind, HolError> { type_kind(&self.nodes, id) }
    #[inline] pub(crate) fn entries(&self) -> &[TypeEntry] { &self.nodes }
    #[inline] pub fn lookup(&self, kind: &TypeKind) -> Option<TypeId> { self.map.get(kind).copied() }
    #[inline] pub fn max_tyvar(&self, id: TypeId) -> i32 { self.nodes.get(id.0 as usize).map_or(-1, |e| e.max_tyvar) }
    #[inline] pub(crate) fn depth(&self, id: TypeId) -> u16 { self.nodes.get(id.0 as usize).map_or(0, |e| e.depth) }
    #[inline] pub fn len(&self) -> usize { self.nodes.len() }
    #[inline] pub fn is_empty(&self) -> bool { self.nodes.is_empty() }
    pub(crate) fn truncate(&mut self, len: usize) {
        while self.nodes.len() > len {
            if let Some(e) = self.nodes.pop() {
                if let TypeKind::App(TY_FUN, ref args) = e.kind { if args.len() == 2 { self.fun_cache.remove(&(args[0], args[1])); } }
                self.map.remove(&e.kind);
            }
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct TermEntry { kind: TermKind, cached_ty: Option<TypeId>, has_fvar: bool, max_tyvar: i32, bvar_depth: u32, depth: u16 }

#[inline]
pub(crate) fn term_kind(nodes: &[TermEntry], id: TermId) -> Result<&TermKind, HolError> {
    match nodes.get(id.0 as usize) {
        Some(e) => Ok(&e.kind),
        None => Err(HolError::InvalidTermId(id)),
    }
}

#[inline]
fn dest_eq(nodes: &[TermEntry], t: TermId) -> Result<(TypeId, TermId, TermId), HolError> {
    let TermKind::App(eq_l, rhs) = *term_kind(nodes, t)? else { return Err(HolError::NotEquality); };
    let TermKind::App(eq_c, lhs) = *term_kind(nodes, eq_l)? else { return Err(HolError::NotEquality); };
    let TermKind::Const(CONST_EQ, args) = term_kind(nodes, eq_c)? else { return Err(HolError::NotEquality); };
    if args.len() != 1 { return Err(HolError::NotEquality); }
    Ok((args[0], lhs, rhs))
}

#[inline]
fn check_definition(has_fvar: bool, term_max: i32, type_max: i32, arity: u16) -> Result<(), HolError> {
    if has_fvar { return Err(HolError::NonClosedDef); }
    if term_max >= arity as i32 || type_max >= arity as i32 { return Err(HolError::FreeTypeVarInDef); }
    Ok(())
}

#[derive(Debug, Default)]
pub struct TermArena {
    nodes: Vec<TermEntry>,
    map: FxMap<TermKind, TermId>,
    app_cache: FxMap<(TermId, TermId), TermId>,
    bytes_cache: FxMap<Box<[u8]>, TermId>,
    eq_cache: FxMap<TypeId, TermId>,
    const0_cache: FxMap<u32, TermId>,
}

impl TermArena {
    fn intern_meta(&mut self, kind: TermKind, has_fvar: bool, max_tyvar: i32, bvar_depth: u32, depth: u16) -> (TermId, bool) {
        if let Some(&id) = self.map.get(&kind) { return (id, false); }
        let id = TermId(self.nodes.len() as u32);
        match &kind {
            TermKind::App(f, a) => { self.app_cache.insert((*f, *a), id); }
            TermKind::BytesLit(b) => { self.bytes_cache.insert(b.as_slice().into(), id); }
            TermKind::Const(CONST_EQ, a) if a.len() == 1 => { self.eq_cache.insert(a[0], id); }
            TermKind::Const(c, a) if a.is_empty() => { self.const0_cache.insert(*c, id); }
            _ => {}
        }
        self.nodes.push(TermEntry { kind: kind.clone(), cached_ty: None, has_fvar, max_tyvar, bvar_depth, depth });
        self.map.insert(kind, id);
        (id, true)
    }
    #[inline] pub fn get(&self, id: TermId) -> Result<&TermKind, HolError> { term_kind(&self.nodes, id) }
    #[inline] pub(crate) fn entries(&self) -> &[TermEntry] { &self.nodes }
    #[inline] fn child_depth(&self, id: TermId) -> u16 {
        self.nodes.get(id.0 as usize).map_or(u16::MAX, |e| e.depth)
    }
    #[inline] pub fn cached_ty(&self, id: TermId) -> Option<TypeId> { self.nodes.get(id.0 as usize).and_then(|e| e.cached_ty) }
    #[inline] pub fn has_fvar(&self, id: TermId) -> bool { self.nodes.get(id.0 as usize).is_some_and(|e| e.has_fvar) }
    #[inline] pub fn max_tyvar(&self, id: TermId) -> i32 { self.nodes.get(id.0 as usize).map_or(-1, |e| e.max_tyvar) }
    #[inline] pub fn bvar_depth(&self, id: TermId) -> u32 { self.nodes.get(id.0 as usize).map_or(0, |e| e.bvar_depth) }
    #[inline] pub(crate) fn depth(&self, id: TermId) -> u16 { self.nodes.get(id.0 as usize).map_or(0, |e| e.depth) }
    #[inline] pub fn len(&self) -> usize { self.nodes.len() }
    #[inline] pub fn is_empty(&self) -> bool { self.nodes.is_empty() }
    fn set_cached_ty(&mut self, id: TermId, ty: TypeId) { if let Some(e) = self.nodes.get_mut(id.0 as usize) { e.cached_ty = Some(ty); } }
    fn clear_cached_ty(&mut self) { for e in &mut self.nodes { e.cached_ty = None; } }
    pub(crate) fn truncate(&mut self, len: usize) {
        while self.nodes.len() > len {
            if let Some(e) = self.nodes.pop() {
                match &e.kind {
                    TermKind::App(f, a) => { self.app_cache.remove(&(*f, *a)); }
                    TermKind::BytesLit(b) => { self.bytes_cache.remove(b.as_slice()); }
                    TermKind::Const(CONST_EQ, a) if a.len() == 1 => { self.eq_cache.remove(&a[0]); }
                    TermKind::Const(c, a) if a.is_empty() => { self.const0_cache.remove(c); }
                    _ => {}
                }
                self.map.remove(&e.kind);
            }
        }
    }
}

pub struct HolArena {
    pub types: TypeArena,
    pub terms: TermArena,
    pub(crate) consts: HashMap<u32, ConstSig>,
    pub(crate) type_arities: HashMap<u32, u16>,
    ty_bool: TypeId, ty_bytes: TypeId, ty_hash: TypeId, ty_u64: TypeId,
    ty_outcome: TypeId, ty_u32: TypeId, ty_ind: TypeId, ty_vm_state: TypeId,
    eval_wasm_const: TermId,
}

impl Default for HolArena { fn default() -> Self { Self::new() } }

impl HolArena {
    pub fn new() -> Self {
        let mut t = TypeArena::default();
        let type_arities = [
            (TY_BOOL, 0), (TY_FUN, 2), (TY_BYTES, 0), (TY_HASH, 0),
            (TY_U64, 0), (TY_OUTCOME, 0), (TY_U32, 0), (CONST_IND_TYPE_ID, 0),
            (TY_VM_STATE, 0),
        ].into_iter().collect();
        let mut t0 = |c| t.intern(TypeKind::App(c, Vec::new()));
        let (ty_bool, ty_bytes, ty_hash, ty_u64, ty_outcome, ty_u32, ty_ind, ty_vm_state) = (
            t0(TY_BOOL), t0(TY_BYTES), t0(TY_HASH), t0(TY_U64),
            t0(TY_OUTCOME), t0(TY_U32), t0(CONST_IND_TYPE_ID), t0(TY_VM_STATE),
        );
        let tv0 = t.intern(TypeKind::Var(0));
        let a_b = t.intern_fun(tv0, ty_bool);
        let (eq_ty, choice_ty) = (t.intern_fun(tv0, a_b), t.intern_fun(a_b, tv0));
        let u64_o = t.intern_fun(ty_u64, ty_outcome);
        let b_u64_o = t.intern_fun(ty_bytes, u64_o);
        let (eval_ty, dec_ty) = (t.intern_fun(ty_hash, b_u64_o), t.intern_fun(ty_hash, ty_bool));
        let u1 = t.intern_fun(ty_u32, ty_u32);
        let u2 = t.intern_fun(ty_u32, u1);
        let step_ty = t.intern_fun(ty_u32, u2);
        let is_ok_ty = t.intern_fun(ty_outcome, ty_bool);
        let enc_ty = t.intern_fun(ty_u32, ty_bytes);
        let ok_i32_ty = t.intern_fun(ty_u32, ty_outcome);
        let b_b = t.intern_fun(ty_bytes, ty_bytes);
        let pack_ty = t.intern_fun(ty_bytes, b_b);
        let h_b = t.intern_fun(ty_hash, ty_bytes);
        let b_u32 = t.intern_fun(ty_bytes, ty_u32);
        let b_u32_u32 = t.intern_fun(ty_bytes, u1);
        let u64_s = t.intern_fun(ty_u64, ty_vm_state);
        let b_u64_s = t.intern_fun(ty_bytes, u64_s);
        let vm_init_ty = t.intern_fun(ty_hash, b_u64_s);
        let s_s = t.intern_fun(ty_vm_state, ty_vm_state);
        let vm_run_ty = t.intern_fun(ty_hash, s_s);
        let s_o = t.intern_fun(ty_vm_state, ty_outcome);
        let s_bool = t.intern_fun(ty_vm_state, ty_bool);
        let s_u32 = t.intern_fun(ty_vm_state, ty_u32);
        let s_u32_u32 = t.intern_fun(ty_vm_state, u1);
        let s_u64 = t.intern_fun(ty_vm_state, ty_u64);
        let s_s_bool = t.intern_fun(ty_vm_state, s_bool);
        let u64_bool = t.intern_fun(ty_u64, ty_bool);
        let u64_u64_bool = t.intern_fun(ty_u64, u64_bool);
        let u64_u64 = t.intern_fun(ty_u64, ty_u64);
        let u64_u64_u64 = t.intern_fun(ty_u64, u64_u64);
        let consts = [
            (CONST_EQ, ConstSig { ty_arity: 1, ty: eq_ty }),
            (CONST_EVAL_WASM, ConstSig { ty_arity: 0, ty: eval_ty }),
            (CONST_CHOICE, ConstSig { ty_arity: 1, ty: choice_ty }),
            (CONST_WASM_DECODE_OK, ConstSig { ty_arity: 0, ty: dec_ty }),
            (CONST_WASM_STEP, ConstSig { ty_arity: 0, ty: step_ty }),
            (CONST_WASM_IS_OK, ConstSig { ty_arity: 0, ty: is_ok_ty }),
            (CONST_ENCODE_I32_LE, ConstSig { ty_arity: 0, ty: enc_ty }),
            (CONST_OUTCOME_OK_I32, ConstSig { ty_arity: 0, ty: ok_i32_ty }),
            (CONST_PACK_WCHK_INPUT, ConstSig { ty_arity: 0, ty: pack_ty }),
            (CONST_WASM_BYTES, ConstSig { ty_arity: 0, ty: h_b }),
            (CONST_BYTES_LEN, ConstSig { ty_arity: 0, ty: b_u32 }),
            (CONST_BYTES_GET8, ConstSig { ty_arity: 0, ty: b_u32_u32 }),
            (CONST_BYTES_GET32, ConstSig { ty_arity: 0, ty: b_u32_u32 }),
            (CONST_VM_INIT, ConstSig { ty_arity: 0, ty: vm_init_ty }),
            (CONST_VM_RUN, ConstSig { ty_arity: 0, ty: vm_run_ty }),
            (CONST_VM_RESULT, ConstSig { ty_arity: 0, ty: s_o }),
            (CONST_VM_DONE, ConstSig { ty_arity: 0, ty: s_bool }),
            (CONST_VM_RET_OK, ConstSig { ty_arity: 0, ty: s_bool }),
            (CONST_VM_RET_VAL, ConstSig { ty_arity: 0, ty: s_u32 }),
            (CONST_VM_FUNC, ConstSig { ty_arity: 0, ty: s_u32 }),
            (CONST_VM_PC, ConstSig { ty_arity: 0, ty: s_u32 }),
            (CONST_VM_LOCAL, ConstSig { ty_arity: 0, ty: s_u32_u32 }),
            (CONST_VM_GLOBAL, ConstSig { ty_arity: 0, ty: s_u32_u32 }),
            (CONST_VM_MEM8, ConstSig { ty_arity: 0, ty: s_u32_u32 }),
            (CONST_VM_MEM32, ConstSig { ty_arity: 0, ty: s_u32_u32 }),
            (CONST_VM_MEM_LEN, ConstSig { ty_arity: 0, ty: s_u32 }),
            (CONST_VM_CALL_DEPTH, ConstSig { ty_arity: 0, ty: s_u32 }),
            (CONST_VM_FUEL, ConstSig { ty_arity: 0, ty: s_u64 }),
            (CONST_VM_FUEL_LT, ConstSig { ty_arity: 0, ty: s_s_bool }),
            (CONST_U64_LE, ConstSig { ty_arity: 0, ty: u64_u64_bool }),
            (CONST_U64_SUB, ConstSig { ty_arity: 0, ty: u64_u64_u64 }),
            (CONST_U64_ADD, ConstSig { ty_arity: 0, ty: u64_u64_u64 }),
        ].into_iter().collect();
        let mut a = Self {
            types: t, terms: TermArena::default(), consts, type_arities,
            ty_bool, ty_bytes, ty_hash, ty_u64, ty_outcome, ty_u32, ty_ind, ty_vm_state,
            eval_wasm_const: TermId(0),
        };
        a.eval_wasm_const = a.intern_term(TermKind::Const(CONST_EVAL_WASM, Vec::new()));
        a
    }

    #[inline] pub fn ty_bool(&self) -> TypeId { self.ty_bool }
    #[inline] pub fn ty_bytes(&self) -> TypeId { self.ty_bytes }
    #[inline] pub fn ty_hash(&self) -> TypeId { self.ty_hash }
    #[inline] pub fn ty_u64(&self) -> TypeId { self.ty_u64 }
    #[inline] pub fn ty_outcome(&self) -> TypeId { self.ty_outcome }
    #[inline] pub fn ty_u32(&self) -> TypeId { self.ty_u32 }
    #[inline] pub fn ty_ind(&self) -> TypeId { self.ty_ind }
    #[inline] pub fn ty_vm_state(&self) -> TypeId { self.ty_vm_state }
    pub fn type_arities(&self) -> impl Iterator<Item = (&u32, &u16)> { self.type_arities.iter() }
    pub fn const_sigs(&self) -> impl Iterator<Item = (&u32, &ConstSig)> { self.consts.iter() }
    #[inline] pub fn has_const(&self, id: u32) -> bool { self.consts.contains_key(&id) }
    #[inline] pub fn const_sig(&self, id: u32) -> Option<ConstSig> { self.consts.get(&id).copied() }
    #[inline] pub fn const_arity(&self, id: u32) -> Option<u16> { self.consts.get(&id).map(|s| s.ty_arity) }
    #[inline] pub fn has_type(&self, id: u32) -> bool { self.type_arities.contains_key(&id) }
    #[inline] pub fn type_arity(&self, id: u32) -> Option<u16> { self.type_arities.get(&id).copied() }
    pub fn declare_scratch_const(&mut self, id: u32, sig: ConstSig) -> Result<(), HolError> {
        if self.consts.contains_key(&id) { return Err(HolError::DuplicateConst(id)); }
        self.validate_type(sig.ty)?;
        self.consts.insert(id, sig);
        self.terms.clear_cached_ty();
        Ok(())
    }
    #[inline] pub fn intern_type(&mut self, kind: TypeKind) -> TypeId { self.types.intern(kind) }
    #[inline] pub fn ty_var(&mut self, v: u16) -> TypeId { self.types.intern(TypeKind::Var(v)) }
    #[inline] pub fn ty_app(&mut self, ctor: u32, args: Vec<TypeId>) -> TypeId { self.types.intern(TypeKind::App(ctor, args)) }
    #[inline] pub fn ty_fun(&mut self, dom: TypeId, cod: TypeId) -> TypeId { self.types.intern_fun(dom, cod) }
    #[inline] pub fn mk_bvar(&mut self, idx: u32, ty: TypeId) -> TermId { self.intern_term(TermKind::BVar(idx, ty)) }
    #[inline] pub fn mk_fvar(&mut self, id: u32, ty: TypeId) -> TermId { self.intern_term(TermKind::FVar(id, ty)) }
    #[inline] pub fn mk_const(&mut self, id: u32, args: Vec<TypeId>) -> TermId { self.intern_term(TermKind::Const(id, args)) }
    #[inline] pub fn mk_abs(&mut self, ty: TypeId, body: TermId) -> TermId { self.intern_term(TermKind::Abs(ty, body)) }

    #[inline] pub fn mk_app(&mut self, f: TermId, a: TermId) -> TermId {
        if let Some(&id) = self.terms.app_cache.get(&(f, a)) { return id; }
        self.intern_term(TermKind::App(f, a))
    }
    #[inline] pub fn intern_bytes(&mut self, b: &[u8]) -> TermId {
        if let Some(&id) = self.terms.bytes_cache.get(b) { return id; }
        self.intern_term(TermKind::BytesLit(b.to_vec()))
    }
    #[inline] pub fn mk_const0(&mut self, id: u32) -> TermId {
        if let Some(&tid) = self.terms.const0_cache.get(&id) { return tid; }
        self.intern_term(TermKind::Const(id, Vec::new()))
    }
    #[inline] pub fn mk_eq_const(&mut self, ty: TypeId) -> TermId {
        if let Some(&tid) = self.terms.eq_cache.get(&ty) { return tid; }
        self.intern_term(TermKind::Const(CONST_EQ, vec![ty]))
    }

    pub fn validate_type(&self, ty: TypeId) -> Result<(), HolError> {
        if self.types.depth(ty) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if self.types.depth(ty) <= 4 {
            return match self.types.get(ty)? {
                TypeKind::Var(_) => Ok(()),
                TypeKind::App(ctor, args) => {
                    let &arity = self.type_arities.get(ctor).ok_or(HolError::UnknownType(*ctor))?;
                    if args.len() != arity as usize { return Err(HolError::TypeArityMismatch { id: *ctor, expected: arity, got: args.len() }); }
                    for &a in args { self.validate_type(a)?; }
                    Ok(())
                }
            };
        }
        let (mut st, mut seen) = (vec![ty], FxSet::default());
        while let Some(cur) = st.pop() {
            if !seen.insert(cur) { continue; }
            if self.types.depth(cur) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
            if let TypeKind::App(ctor, args) = self.types.get(cur)? {
                let &arity = self.type_arities.get(ctor).ok_or(HolError::UnknownType(*ctor))?;
                if args.len() != arity as usize { return Err(HolError::TypeArityMismatch { id: *ctor, expected: arity, got: args.len() }); }
                st.extend_from_slice(args);
            }
        }
        Ok(())
    }

    pub fn dest_fun(&self, ty: TypeId) -> Result<(TypeId, TypeId), HolError> {
        dest_fun(&self.types.nodes, ty)
    }

    fn subst_type_lookup(&self, ty: TypeId, args: &[TypeId]) -> Result<TypeId, HolError> {
        if self.types.max_tyvar(ty) < 0 { return Ok(ty); }
        let mut memo = (self.types.depth(ty) > 4).then(FxMap::default);
        self.subst_type_lookup_rec(ty, args, &mut memo)
    }
    fn subst_type_lookup_rec(&self, ty: TypeId, args: &[TypeId], memo: &mut Option<FxMap<TypeId, TypeId>>) -> Result<TypeId, HolError> {
        if self.types.max_tyvar(ty) < 0 { return Ok(ty); }
        if self.types.depth(ty) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let Some(&r) = memo.as_ref().and_then(|m| m.get(&ty)) { return Ok(r); }
        let res = match self.types.get(ty)? {
            TypeKind::Var(v) => args.get(*v as usize).copied().ok_or(HolError::TypeMismatch)?,
            TypeKind::App(ctor, ps) => {
                let np: Result<Vec<_>, _> = ps.iter().map(|&p| self.subst_type_lookup_rec(p, args, memo)).collect();
                self.types.lookup(&TypeKind::App(*ctor, np?)).ok_or(HolError::UninternedType)?
            }
        };
        if let Some(m) = memo.as_mut() { m.insert(ty, res); }
        Ok(res)
    }
    fn subst_type_intern(&mut self, ty: TypeId, args: &[TypeId]) -> Result<TypeId, HolError> {
        if self.types.max_tyvar(ty) < 0 { return Ok(ty); }
        let mut memo = (self.types.depth(ty) > 4).then(FxMap::default);
        self.subst_type_intern_rec(ty, args, &mut memo)
    }
    fn subst_type_intern_rec(&mut self, ty: TypeId, args: &[TypeId], memo: &mut Option<FxMap<TypeId, TypeId>>) -> Result<TypeId, HolError> {
        if self.types.max_tyvar(ty) < 0 { return Ok(ty); }
        if self.types.depth(ty) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let Some(&r) = memo.as_ref().and_then(|m| m.get(&ty)) { return Ok(r); }
        let res = match self.types.get(ty)?.clone() {
            TypeKind::Var(v) => args.get(v as usize).copied().ok_or(HolError::TypeMismatch)?,
            TypeKind::App(ctor, ps) => {
                let mut np = Vec::with_capacity(ps.len());
                for p in ps { np.push(self.subst_type_intern_rec(p, args, memo)?); }
                self.types.intern(TypeKind::App(ctor, np))
            }
        };
        if self.types.depth(res) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let Some(m) = memo.as_mut() { m.insert(ty, res); }
        Ok(res)
    }
    pub fn subst_type_map(&mut self, ty: TypeId, subst: &[(u16, TypeId)]) -> Result<TypeId, HolError> {
        if subst.is_empty() || self.types.max_tyvar(ty) < 0 { return Ok(ty); }
        let mut memo = (self.types.depth(ty) > 4).then(FxMap::default);
        self.subst_type_map_rec(ty, subst, &mut memo)
    }
    fn subst_type_map_rec(&mut self, ty: TypeId, subst: &[(u16, TypeId)], memo: &mut Option<FxMap<TypeId, TypeId>>) -> Result<TypeId, HolError> {
        if subst.is_empty() || self.types.max_tyvar(ty) < 0 { return Ok(ty); }
        if self.types.depth(ty) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let Some(&r) = memo.as_ref().and_then(|m| m.get(&ty)) { return Ok(r); }
        let res = match self.types.get(ty)?.clone() {
            TypeKind::Var(v) => subst.iter().find(|&&(k, _)| k == v).map_or(ty, |&(_, r)| r),
            TypeKind::App(ctor, ps) => {
                let (mut ch, mut np) = (false, Vec::with_capacity(ps.len()));
                for p in ps { let q = self.subst_type_map_rec(p, subst, memo)?; ch |= q != p; np.push(q); }
                if ch { self.types.intern(TypeKind::App(ctor, np)) } else { ty }
            }
        };
        if self.types.depth(res) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let Some(m) = memo.as_mut() { m.insert(ty, res); }
        Ok(res)
    }

    pub fn intern_term(&mut self, kind: TermKind) -> TermId {
        if let Some(&id) = self.terms.map.get(&kind) { return id; }
        let (has_fvar, max_tyvar, bvar_depth, depth) = match &kind {
            TermKind::BVar(i, ty) => (false, self.types.max_tyvar(*ty), i.saturating_add(1), 1u16),
            TermKind::FVar(_, ty) => (true, self.types.max_tyvar(*ty), 0, 1),
            TermKind::Const(_, a) => (false, a.iter().map(|&t| self.types.max_tyvar(t)).max().unwrap_or(-1), 0, 1),
            TermKind::App(f, a) => (
                self.terms.has_fvar(*f) || self.terms.has_fvar(*a),
                self.terms.max_tyvar(*f).max(self.terms.max_tyvar(*a)),
                self.terms.bvar_depth(*f).max(self.terms.bvar_depth(*a)),
                self.terms.child_depth(*f).max(self.terms.child_depth(*a)).saturating_add(1),
            ),
            TermKind::Abs(ty, b) => (
                self.terms.has_fvar(*b),
                self.types.max_tyvar(*ty).max(self.terms.max_tyvar(*b)),
                self.terms.bvar_depth(*b).saturating_sub(1),
                self.terms.child_depth(*b).saturating_add(1),
            ),
            TermKind::HashLit(_) | TermKind::BytesLit(_) | TermKind::U32Lit(_)
            | TermKind::U64Lit(_) | TermKind::OutcomeLit(_) => (false, -1, 0, 1),
        };
        let (id, inserted) = self.terms.intern_meta(kind, has_fvar, max_tyvar, bvar_depth, depth);
        if inserted && bvar_depth == 0 && depth <= MAX_AST_DEPTH { let _ = self.compute_type_mut(id, &mut TcState::new()); }
        id
    }

    fn check_const(&self, id: u32, args: &[TypeId]) -> Result<ConstSig, HolError> {
        let sig = *self.consts.get(&id).ok_or(HolError::UnknownConst(id))?;
        if args.len() != sig.ty_arity as usize {
            return Err(HolError::ConstTypeArityMismatch { id, expected: sig.ty_arity, got: args.len() });
        }
        for &a in args { self.validate_type(a)?; }
        Ok(sig)
    }

    fn check_bvar(idx: u32, ty: TypeId, bvars: &[TypeId]) -> Result<TypeId, HolError> {
        let i = idx as usize;
        if i >= bvars.len() { return Err(HolError::DanglingBVar(idx)); }
        if bvars[bvars.len() - 1 - i] != ty { return Err(HolError::TypeMismatch); }
        Ok(ty)
    }

    fn compute_type_ref(&self, t: TermId, st: &mut TcState) -> Result<TypeId, HolError> {
        let closed = st.bvars.is_empty() || self.terms.bvar_depth(t) == 0;
        if closed { if let Some(ty) = self.terms.cached_ty(t) { return Ok(ty); } }
        else if let Some(ty) = st.memo.as_ref().and_then(|m| m.get(&(t, st.cur_scope)).copied()) { return Ok(ty); }
        if st.steps == 0 || self.terms.depth(t) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("typecheck limit exceeded")); }
        st.steps -= 1;
        let ty = match self.terms.get(t)? {
            TermKind::BVar(idx, ty) => Self::check_bvar(*idx, *ty, &st.bvars)?,
            TermKind::FVar(_, ty) => { self.validate_type(*ty)?; *ty }
            TermKind::Const(id, args) => self.subst_type_lookup(self.check_const(*id, args)?.ty, args)?,
            TermKind::App(f, a) => {
                let (dom, cod) = self.dest_fun(self.compute_type_ref(*f, st)?)?;
                if dom != self.compute_type_ref(*a, st)? { return Err(HolError::TypeMismatch); }
                cod
            }
            TermKind::Abs(ty, body) => {
                self.validate_type(*ty)?;
                let prev = st.enter_scope(*ty);
                let cod = self.compute_type_ref(*body, st);
                st.leave_scope(prev);
                self.types.fun_cache.get(&(*ty, cod?)).copied().ok_or(HolError::UninternedType)?
            }
            TermKind::HashLit(_) => self.ty_hash,
            TermKind::BytesLit(_) => self.ty_bytes,
            TermKind::U32Lit(_) => self.ty_u32,
            TermKind::U64Lit(_) => self.ty_u64,
            TermKind::OutcomeLit(_) => self.ty_outcome,
        };
        if !closed && self.terms.depth(t) > 4 { st.memo.get_or_insert_with(|| Box::new(FxMap::default())).insert((t, st.cur_scope), ty); }
        Ok(ty)
    }

    fn compute_type_mut(&mut self, t: TermId, st: &mut TcState) -> Result<TypeId, HolError> {
        let closed = st.bvars.is_empty() || self.terms.bvar_depth(t) == 0;
        if closed { if let Some(ty) = self.terms.cached_ty(t) { return Ok(ty); } }
        else if let Some(ty) = st.memo.as_ref().and_then(|m| m.get(&(t, st.cur_scope)).copied()) { return Ok(ty); }
        if st.steps == 0 || self.terms.depth(t) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("typecheck limit exceeded")); }
        st.steps -= 1;
        let ty = match self.terms.get(t)?.clone() {
            TermKind::BVar(idx, ty) => Self::check_bvar(idx, ty, &st.bvars)?,
            TermKind::FVar(_, ty) => { self.validate_type(ty)?; ty }
            TermKind::Const(id, args) => { let sig = self.check_const(id, &args)?; self.subst_type_intern(sig.ty, &args)? }
            TermKind::App(f, a) => {
                let fty = self.compute_type_mut(f, st)?;
                let (dom, cod) = self.dest_fun(fty)?;
                if dom != self.compute_type_mut(a, st)? { return Err(HolError::TypeMismatch); }
                cod
            }
            TermKind::Abs(ty, body) => {
                self.validate_type(ty)?;
                let prev = st.enter_scope(ty);
                let cod = self.compute_type_mut(body, st);
                st.leave_scope(prev);
                self.ty_fun(ty, cod?)
            }
            TermKind::HashLit(_) => self.ty_hash,
            TermKind::BytesLit(_) => self.ty_bytes,
            TermKind::U32Lit(_) => self.ty_u32,
            TermKind::U64Lit(_) => self.ty_u64,
            TermKind::OutcomeLit(_) => self.ty_outcome,
        };
        if closed { self.terms.set_cached_ty(t, ty); }
        else if self.terms.depth(t) > 4 { st.memo.get_or_insert_with(|| Box::new(FxMap::default())).insert((t, st.cur_scope), ty); }
        Ok(ty)
    }

    pub fn type_of(&self, t: TermId) -> Result<TypeId, HolError> {
        self.terms.cached_ty(t).map_or_else(|| self.compute_type_ref(t, &mut TcState::new()), Ok)
    }
    pub fn type_of_mut(&mut self, t: TermId) -> Result<TypeId, HolError> {
        self.terms.cached_ty(t).map_or_else(|| self.compute_type_mut(t, &mut TcState::new()), Ok)
    }

    #[inline] pub fn mk_eq_typed(&mut self, ty: TypeId, lhs: TermId, rhs: TermId) -> TermId {
        let eq = self.mk_eq_const(ty);
        let eq_l = self.mk_app(eq, lhs);
        self.mk_app(eq_l, rhs)
    }

    pub fn mk_eq(&mut self, lhs: TermId, rhs: TermId) -> Result<TermId, HolError> {
        let (lty, rty) = (self.type_of_mut(lhs)?, self.type_of_mut(rhs)?);
        if lty != rty { return Err(HolError::TypeMismatch); }
        Ok(self.mk_eq_typed(lty, lhs, rhs))
    }

    pub fn dest_eq(&self, t: TermId) -> Result<(TypeId, TermId, TermId), HolError> {
        dest_eq(&self.terms.nodes, t)
    }

    pub fn contains_fvar(&self, t: TermId, fvar_id: u32, ty: TypeId) -> bool {
        if !self.terms.has_fvar(t) { return false; }
        if self.terms.depth(t) <= 8 {
            return match self.terms.get(t) {
                Ok(TermKind::FVar(id, vty)) => *id == fvar_id && *vty == ty,
                Ok(TermKind::App(f, a)) => self.contains_fvar(*f, fvar_id, ty) || self.contains_fvar(*a, fvar_id, ty),
                Ok(TermKind::Abs(_, b)) => self.contains_fvar(*b, fvar_id, ty),
                _ => false,
            };
        }
        let (mut st, mut seen) = (vec![t], FxSet::default());
        while let Some(cur) = st.pop() {
            if !self.terms.has_fvar(cur) || !seen.insert(cur) { continue; }
            match self.terms.get(cur) {
                Ok(TermKind::FVar(id, vty)) if *id == fvar_id && *vty == ty => return true,
                Ok(TermKind::App(f, a)) => { st.push(*f); st.push(*a); }
                Ok(TermKind::Abs(_, b)) => st.push(*b),
                _ => {}
            }
        }
        false
    }

    pub fn abstract_fvar(&mut self, t: TermId, fvar_id: u32, ty: TypeId, depth: u32) -> TermId {
        self.abstract_fvar_checked(t, fvar_id, ty, depth).unwrap_or(t)
    }
    fn abstract_fvar_checked(&mut self, t: TermId, fvar_id: u32, ty: TypeId, depth: u32) -> Result<TermId, HolError> {
        let (mut memo, mut steps) = ((self.terms.depth(t) > 8).then(FxMap::default), MAX_TC_STEPS);
        self.abstract_fvar_rec(t, fvar_id, ty, depth, &mut memo, &mut steps)
    }
    fn abstract_fvar_rec(&mut self, t: TermId, fvar_id: u32, ty: TypeId, depth: u32, memo: &mut Option<FxMap<(TermId, u32), TermId>>, steps: &mut usize) -> Result<TermId, HolError> {
        if !self.terms.has_fvar(t) { return Ok(t); }
        if *steps == 0 || self.terms.depth(t) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast limit exceeded")); }
        *steps -= 1;
        if let Some(&r) = memo.as_ref().and_then(|m| m.get(&(t, depth))) { return Ok(r); }
        let res = match self.terms.get(t)?.clone() {
            TermKind::FVar(id, vty) if id == fvar_id && vty == ty => self.mk_bvar(depth, ty),
            TermKind::App(f, a) => { let (nf, na) = (self.abstract_fvar_rec(f, fvar_id, ty, depth, memo, steps)?, self.abstract_fvar_rec(a, fvar_id, ty, depth, memo, steps)?); if nf == f && na == a { t } else { self.mk_app(nf, na) } }
            TermKind::Abs(bty, b) => { let nb = self.abstract_fvar_rec(b, fvar_id, ty, depth.saturating_add(1), memo, steps)?; if nb == b { t } else { self.mk_abs(bty, nb) } }
            _ => t,
        };
        if let Some(m) = memo.as_mut() { m.insert((t, depth), res); }
        Ok(res)
    }
    fn instantiate_bvar(&mut self, t: TermId, target: u32, arg: TermId) -> Result<TermId, HolError> {
        let (mut memo, mut steps) = ((self.terms.depth(t) > 8).then(FxMap::default), MAX_TC_STEPS);
        self.instantiate_bvar_rec(t, target, arg, &mut memo, &mut steps)
    }
    fn instantiate_bvar_rec(&mut self, t: TermId, target: u32, arg: TermId, memo: &mut Option<FxMap<(TermId, u32), TermId>>, steps: &mut usize) -> Result<TermId, HolError> {
        if self.terms.bvar_depth(t) <= target { return Ok(t); }
        if *steps == 0 || self.terms.depth(t) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast limit exceeded")); }
        *steps -= 1;
        if let Some(&r) = memo.as_ref().and_then(|m| m.get(&(t, target))) { return Ok(r); }
        let res = match self.terms.get(t)?.clone() {
            TermKind::BVar(i, ty) => if i == target { arg } else { self.mk_bvar(i - 1, ty) },
            TermKind::App(f, a) => { let (nf, na) = (self.instantiate_bvar_rec(f, target, arg, memo, steps)?, self.instantiate_bvar_rec(a, target, arg, memo, steps)?); if nf == f && na == a { t } else { self.mk_app(nf, na) } }
            TermKind::Abs(bty, b) => { let nb = self.instantiate_bvar_rec(b, target.saturating_add(1), arg, memo, steps)?; if nb == b { t } else { self.mk_abs(bty, nb) } }
            _ => t,
        };
        if self.terms.depth(res) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let Some(m) = memo.as_mut() { m.insert((t, target), res); }
        Ok(res)
    }
    fn subst_type_in_term(&mut self, t: TermId, subst: &[(u16, TypeId)]) -> Result<TermId, HolError> {
        if subst.is_empty() || self.terms.max_tyvar(t) < 0 { return Ok(t); }
        let (mut memo, mut steps) = ((self.terms.depth(t) > 8).then(FxMap::default), MAX_TC_STEPS);
        self.subst_type_in_term_rec(t, subst, &mut memo, &mut steps)
    }
    fn subst_type_in_term_rec(&mut self, t: TermId, subst: &[(u16, TypeId)], memo: &mut Option<FxMap<TermId, TermId>>, steps: &mut usize) -> Result<TermId, HolError> {
        if subst.is_empty() || self.terms.max_tyvar(t) < 0 { return Ok(t); }
        if *steps == 0 || self.terms.depth(t) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast limit exceeded")); }
        *steps -= 1;
        if let Some(&r) = memo.as_ref().and_then(|m| m.get(&t)) { return Ok(r); }
        let res = match self.terms.get(t)?.clone() {
            TermKind::BVar(i, ty) => { let n = self.subst_type_map(ty, subst)?; if n == ty { t } else { self.mk_bvar(i, n) } }
            TermKind::FVar(id, ty) => { let n = self.subst_type_map(ty, subst)?; if n == ty { t } else { self.mk_fvar(id, n) } }
            TermKind::Const(id, args) => { let (mut ch, mut na) = (false, Vec::with_capacity(args.len())); for a in args { let q = self.subst_type_map(a, subst)?; ch |= q != a; na.push(q); } if ch { self.mk_const(id, na) } else { t } }
            TermKind::App(f, a) => { let (nf, na) = (self.subst_type_in_term_rec(f, subst, memo, steps)?, self.subst_type_in_term_rec(a, subst, memo, steps)?); if nf == f && na == a { t } else { self.mk_app(nf, na) } }
            TermKind::Abs(ty, b) => { let (nty, nb) = (self.subst_type_map(ty, subst)?, self.subst_type_in_term_rec(b, subst, memo, steps)?); if nty == ty && nb == b { t } else { self.mk_abs(nty, nb) } }
            _ => t,
        };
        if let Some(m) = memo.as_mut() { m.insert(t, res); }
        Ok(res)
    }
    fn subst_fvars_in_term(&mut self, t: TermId, subst: &[(u32, TypeId, TermId)]) -> Result<TermId, HolError> {
        if subst.is_empty() || !self.terms.has_fvar(t) { return Ok(t); }
        let (mut memo, mut steps) = ((self.terms.depth(t) > 8).then(FxMap::default), MAX_TC_STEPS);
        self.subst_fvars_in_term_rec(t, subst, &mut memo, &mut steps)
    }
    fn subst_fvars_in_term_rec(&mut self, t: TermId, subst: &[(u32, TypeId, TermId)], memo: &mut Option<FxMap<TermId, TermId>>, steps: &mut usize) -> Result<TermId, HolError> {
        if subst.is_empty() || !self.terms.has_fvar(t) { return Ok(t); }
        if *steps == 0 || self.terms.depth(t) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast limit exceeded")); }
        *steps -= 1;
        if let Some(&r) = memo.as_ref().and_then(|m| m.get(&t)) { return Ok(r); }
        let res = match self.terms.get(t)?.clone() {
            TermKind::FVar(id, ty) => subst.iter().find(|&&(k, kt, _)| k == id && kt == ty).map_or(t, |&(_, _, r)| r),
            TermKind::App(f, a) => { let (nf, na) = (self.subst_fvars_in_term_rec(f, subst, memo, steps)?, self.subst_fvars_in_term_rec(a, subst, memo, steps)?); if nf == f && na == a { t } else { self.mk_app(nf, na) } }
            TermKind::Abs(ty, b) => { let nb = self.subst_fvars_in_term_rec(b, subst, memo, steps)?; if nb == b { t } else { self.mk_abs(ty, nb) } }
            _ => t,
        };
        if self.terms.depth(res) > MAX_AST_DEPTH { return Err(HolError::InvalidHolb("ast depth limit exceeded")); }
        if let Some(m) = memo.as_mut() { m.insert(t, res); }
        Ok(res)
    }

    pub fn mk_true(&mut self) -> TermId {
        let (b, bv) = (self.ty_bool, self.mk_bvar(0, self.ty_bool));
        let (id, bb) = (self.mk_abs(b, bv), self.ty_fun(b, b));
        self.mk_eq_typed(bb, id, id)
    }
    pub fn mk_false(&mut self) -> TermId {
        let (b, tr, bv) = (self.ty_bool, self.mk_true(), self.mk_bvar(0, self.ty_bool));
        let (lhs, rhs, bb) = (self.mk_abs(b, bv), self.mk_abs(b, tr), self.ty_fun(b, b));
        self.mk_eq_typed(bb, lhs, rhs)
    }
    pub fn mk_and(&mut self, p: TermId, q: TermId) -> TermId {
        let b = self.ty_bool;
        let bb = self.ty_fun(b, b);
        let bbb = self.ty_fun(b, bb);
        let (f, tr) = (self.mk_bvar(0, bbb), self.mk_true());
        let (fp, ft) = (self.mk_app(f, p), self.mk_app(f, tr));
        let (fpq, ftt) = (self.mk_app(fp, q), self.mk_app(ft, tr));
        let (lhs, rhs, pty) = (self.mk_abs(bbb, fpq), self.mk_abs(bbb, ftt), self.ty_fun(bbb, b));
        self.mk_eq_typed(pty, lhs, rhs)
    }
    pub fn mk_imp(&mut self, p: TermId, q: TermId) -> TermId { let pq = self.mk_and(p, q); self.mk_eq_typed(self.ty_bool, pq, p) }
    pub fn mk_not(&mut self, p: TermId) -> TermId { let f = self.mk_false(); self.mk_imp(p, f) }
    pub fn mk_or(&mut self, p: TermId, q: TermId) -> TermId { let np = self.mk_not(p); self.mk_imp(np, q) }
    pub fn mk_forall(&mut self, var_id: u32, var_ty: TypeId, body: TermId) -> TermId {
        let ab = self.abstract_fvar(body, var_id, var_ty, 0);
        let (abs_body, tr) = (self.mk_abs(var_ty, ab), self.mk_true());
        let (abs_true, pty) = (self.mk_abs(var_ty, tr), self.ty_fun(var_ty, self.ty_bool));
        self.mk_eq_typed(pty, abs_body, abs_true)
    }
    pub fn mk_exists(&mut self, var_id: u32, var_ty: TypeId, body: TermId, fresh_q: u32) -> TermId {
        let b = self.ty_bool;
        let q = self.mk_fvar(fresh_q, b);
        let inner = self.mk_imp(body, q);
        let all_x = self.mk_forall(var_id, var_ty, inner);
        let outer = self.mk_imp(all_x, q);
        self.mk_forall(fresh_q, b, outer)
    }
}

struct TcState { bvars: Vec<TypeId>, cur_scope: u32, next_scope: u32, steps: usize, memo: Option<Box<FxMap<(TermId, u32), TypeId>>> }
impl TcState {
    #[inline] fn new() -> Self { Self { bvars: Vec::new(), cur_scope: 0, next_scope: 0, steps: MAX_TC_STEPS, memo: None } }
    #[inline] fn enter_scope(&mut self, ty: TypeId) -> u32 { let p = self.cur_scope; self.next_scope = self.next_scope.wrapping_add(1); self.cur_scope = self.next_scope; self.bvars.push(ty); p }
    #[inline] fn leave_scope(&mut self, prev: u32) { self.bvars.pop(); self.cur_scope = prev; }
}

#[derive(Clone, Copy, Default)]
struct Span { start: u32, len: u32 }

impl Span {
    #[inline] fn slice<T>(self, buf: &[T]) -> &[T] { &buf[self.start as usize..(self.start as usize + self.len as usize)] }
    #[inline] fn is_empty(self) -> bool { self.len == 0 }
}

const MAX_SCRATCH_ELEMS: usize = 4_194_304;

fn push_span<T: Copy>(buf: &mut Vec<T>, slice: &[T]) -> Result<Span, HolError> {
    if slice.is_empty() { return Ok(Span::default()); }
    let end = buf.len().checked_add(slice.len()).ok_or(HolError::InvalidHolb("scratch overflow"))?;
    if end > MAX_SCRATCH_ELEMS { return Err(HolError::InvalidHolb("scratch limit exceeded")); }
    let start = u32::try_from(buf.len()).map_err(|_| HolError::InvalidHolb("scratch overflow"))?;
    let len = u32::try_from(slice.len()).map_err(|_| HolError::InvalidHolb("scratch overflow"))?;
    buf.extend_from_slice(slice);
    Ok(Span { start, len })
}

fn merge_spans<T: Copy + Ord>(buf: &mut Vec<T>, a: Span, b: Span) -> Result<Span, HolError> {
    if a.is_empty() { return Ok(b); }
    if b.is_empty() { return Ok(a); }
    if a.start == b.start && a.len == b.len { return Ok(a); }
    let start_usize = buf.len();
    let max_out = start_usize.checked_add(a.len as usize).and_then(|v| v.checked_add(b.len as usize)).ok_or(HolError::InvalidHolb("scratch overflow"))?;
    if max_out > MAX_SCRATCH_ELEMS { return Err(HolError::InvalidHolb("scratch limit exceeded")); }
    let start = u32::try_from(start_usize).map_err(|_| HolError::InvalidHolb("scratch overflow"))?;
    let (mut i, a_end) = (a.start as usize, a.start as usize + a.len as usize);
    let (mut j, b_end) = (b.start as usize, b.start as usize + b.len as usize);
    while i < a_end && j < b_end {
        match buf[i].cmp(&buf[j]) {
            std::cmp::Ordering::Less => { let v = buf[i]; buf.push(v); i += 1; }
            std::cmp::Ordering::Greater => { let v = buf[j]; buf.push(v); j += 1; }
            std::cmp::Ordering::Equal => { let v = buf[i]; buf.push(v); i += 1; j += 1; }
        }
    }
    while i < a_end { let v = buf[i]; buf.push(v); i += 1; }
    while j < b_end { let v = buf[j]; buf.push(v); j += 1; }
    let len = u32::try_from(buf.len() - start_usize).map_err(|_| HolError::InvalidHolb("scratch overflow"))?;
    Ok(Span { start, len })
}

#[derive(Clone, Copy)]
struct StepThm { hyps: Span, concl: TermId, axioms: AxiomSet, mods: Span, thms: Span }

#[derive(Default)]
struct ProofScratch {
    steps: Vec<StepThm>, hyps: Vec<TermId>, mods: Vec<Hash>, thms: Vec<Hash>,
    consts: Vec<u32>, types: Vec<u32>, added_thms: Vec<Hash>,
    saved_types: usize, saved_terms: usize,
}

impl ProofScratch {
    fn clear(&mut self, saved_types: usize, saved_terms: usize) {
        self.steps.clear(); self.hyps.clear(); self.mods.clear(); self.thms.clear();
        self.consts.clear(); self.types.clear(); self.added_thms.clear();
        self.saved_types = saved_types; self.saved_terms = saved_terms;
    }
    #[inline] fn pure(&self, concl: TermId, axioms: AxiomSet) -> StepThm {
        StepThm { hyps: Span::default(), concl, axioms, mods: Span::default(), thms: Span::default() }
    }
    #[inline] fn combine(&mut self, concl: TermId, hyps: Span, a: StepThm, b: StepThm) -> Result<StepThm, HolError> {
        Ok(StepThm {
            hyps, concl, axioms: a.axioms.union(b.axioms),
            mods: merge_spans(&mut self.mods, a.mods, b.mods)?,
            thms: merge_spans(&mut self.thms, a.thms, b.thms)?,
        })
    }
    fn materialize(&self, st: StepThm) -> Thm {
        Thm {
            hyps: st.hyps.slice(&self.hyps).to_vec(), concl: st.concl, used_axioms: st.axioms,
            used_modules: st.mods.slice(&self.mods).to_vec(), used_thms: st.thms.slice(&self.thms).to_vec(),
        }
    }
}

fn instantiate_foundational_axiom(arena: &mut HolArena, kind: FoundationalAxiomKind) -> Result<Thm, HolError> {
    match kind {
        FoundationalAxiomKind::HolEta => {
            let (a, b) = (arena.ty_var(0), arena.ty_var(1));
            let ab = arena.ty_fun(a, b);
            let (f, x) = (arena.mk_fvar(0, ab), arena.mk_bvar(0, a));
            let fx = arena.mk_app(f, x);
            let lhs = arena.mk_abs(a, fx);
            Ok(Thm::pure(arena.mk_eq_typed(ab, lhs, f), AxiomSet::HOL_ETA))
        }
        FoundationalAxiomKind::HolChoice => {
            let a = arena.ty_var(0);
            let ab = arena.ty_fun(a, arena.ty_bool());
            let (p, x) = (arena.mk_fvar(0, ab), arena.mk_fvar(1, a));
            let (px, choice) = (arena.mk_app(p, x), arena.mk_const(CONST_CHOICE, vec![a]));
            let cp = arena.mk_app(choice, p);
            let pcp = arena.mk_app(p, cp);
            Ok(Thm::pure(arena.mk_imp(px, pcp), AxiomSet::HOL_CHOICE))
        }
        FoundationalAxiomKind::HolInfinity => {
            let ind = arena.ty_ind();
            let ind_fn = arena.ty_fun(ind, ind);
            let (f, x, y) = (arena.mk_fvar(0, ind_fn), arena.mk_fvar(1, ind), arena.mk_fvar(2, ind));
            let (fx, fy) = (arena.mk_app(f, x), arena.mk_app(f, y));
            let (fx_fy, x_y) = (arena.mk_eq_typed(ind, fx, fy), arena.mk_eq_typed(ind, x, y));
            let inj = arena.mk_imp(fx_fy, x_y);
            let inj = arena.mk_forall(2, ind, inj);
            let inj = arena.mk_forall(1, ind, inj);
            let fx_y = arena.mk_eq_typed(ind, fx, y);
            let ex_x = arena.mk_exists(1, ind, fx_y, 10);
            let surj = arena.mk_forall(2, ind, ex_x);
            let not_surj = arena.mk_not(surj);
            let both = arena.mk_and(inj, not_surj);
            Ok(Thm::pure(arena.mk_exists(0, ind_fn, both, 11), AxiomSet::HOL_INFINITY))
        }
        FoundationalAxiomKind::Wasm(wk) => Ok(instantiate_wasm_axiom(arena, wk)),
        FoundationalAxiomKind::WasmBridge(bk) => instantiate_wasm_bridge_axiom(arena, bk),
    }
}

pub(crate) fn pack_wchk_input_into(
    claim_bytes: &[u8],
    cert_bytes: &[u8],
    out: &mut Vec<u8>,
) -> Result<Hash, HolError> {
    // Both lengths fit u32 under the 16 MiB envelope cap. Subtract only
    // after checking the first length, so no host-size sum can overflow.
    if claim_bytes.len() > MAX_HOLB_BYTES - 40 || cert_bytes.len() > MAX_HOLB_BYTES - 40 - claim_bytes.len() {
        return Err(HolError::InvalidHolb("wchk vm input too large"));
    }
    let claim_hash = hash_canonical_term_bytes(claim_bytes);
    #[expect(clippy::vec_resize_to_zero, reason = "use the same modeled resize operation as stack pops")]
    out.resize(0, 0);
    crate::decisions::append_envelope(out, &claim_hash, claim_bytes, cert_bytes);
    Ok(claim_hash)
}

pub(crate) struct KernelTx {
    saved_types: usize,
    saved_terms: usize,
    consts: Vec<u32>,
    types: Vec<u32>,
    added_thms: Vec<Hash>,
}

pub(crate) struct CheckedCheckerSpec<'a> {
    pub checker_id: u32,
    pub checker_hash: Hash,
    pub soundness_thm_hash: Hash,
    pub used_axioms: u32,
    pub transitive_modules: &'a [Hash],
}

pub(crate) enum WchkVerifyErr {
    Hol(HolError),
    UnregisteredChecker(u32),
    CheckerRejected { checker_id: u32, code: i32 },
    CheckerFallback { checker_id: u32 },
    CheckerTrap { checker_id: u32, trap: Trap },
    CheckerInvalidOutcome { checker_id: u32 },
}

fn check_wchk_outcome(checker_id: u32, outcome: VmOutcome) -> Result<(), WchkVerifyErr> {
    match outcome {
        VmOutcome::Ok(Some(Val::I32(1))) => Ok(()),
        VmOutcome::Ok(Some(Val::I32(2))) => Err(WchkVerifyErr::CheckerFallback { checker_id }),
        VmOutcome::Ok(Some(Val::I32(code))) => Err(WchkVerifyErr::CheckerRejected { checker_id, code: code as i32 }),
        VmOutcome::Trap(trap) => Err(WchkVerifyErr::CheckerTrap { checker_id, trap }),
        _ => Err(WchkVerifyErr::CheckerInvalidOutcome { checker_id }),
    }
}

pub struct Kernel {
    arena: HolArena,
    modules: FxMap<Hash, (Vec<u8>, Result<DetModule, ParseError>)>,
    thms: FxMap<Hash, Thm>,
    type_rep_abs: HashMap<u32, Thm>,
    const_defs: FxMap<u32, TermId>,
    scratch: ProofScratch,
    vm_scratch: VmScratch,
    vm_mem_cfg: VmMemoryConfig,
    wchk_input_buf: Vec<u8>,
}

impl Default for Kernel { fn default() -> Self { Self::new() } }

impl Kernel {
    pub fn new() -> Self { Self::with_mem_config(VmMemoryConfig::default_4mib()) }
    pub fn with_mem_config(vm_mem_cfg: VmMemoryConfig) -> Self {
        Self {
            arena: HolArena::new(), modules: FxMap::default(), thms: FxMap::default(),
            type_rep_abs: HashMap::new(), const_defs: FxMap::default(), scratch: ProofScratch::default(),
            vm_scratch: VmScratch::new(), vm_mem_cfg, wchk_input_buf: Vec::new(),
        }
    }
    #[inline] pub fn arena(&self) -> &HolArena { &self.arena }
    #[inline] pub fn get_thm(&self, hash: &Hash) -> Option<&Thm> { self.thms.get(hash) }
    #[inline] pub fn rep_abs_thm(&self, ty_id: u32) -> Option<&Thm> { self.type_rep_abs.get(&ty_id) }
    #[inline] pub fn const_def(&self, id: u32) -> Option<TermId> { self.const_defs.get(&id).copied() }
    #[inline] pub fn vm_mem_config(&self) -> VmMemoryConfig { self.vm_mem_cfg }
    #[inline] pub fn vm_scratch_capacity_bytes(&self) -> usize { self.vm_scratch.capacity_bytes() }
    #[inline] pub(crate) fn const_defs(&self) -> &FxMap<u32, TermId> { &self.const_defs }

    // Look up exactly the equation minted by DefConst, including all type parameters.
    // Never accept a caller-supplied theorem as evidence of a definition.
    pub(crate) fn defining_equation(&self, id: u32) -> Option<TermId> {
        let a = &self.arena;
        let sig = a.const_sig(id)?;
        let args = (0..sig.ty_arity).map(|v| a.types.lookup(&TypeKind::Var(v))).collect::<Option<Vec<_>>>()?;
        let lhs = a.terms.map.get(&TermKind::Const(id, args))?;
        let eq = a.terms.eq_cache.get(&sig.ty)?;
        let partial = a.terms.app_cache.get(&(*eq, *lhs))?;
        a.terms.app_cache.get(&(*partial, self.const_def(id)?)).copied()
    }

    pub fn register_wasm_module(&mut self, bytes: Vec<u8>) -> Hash {
        let hash = sha256(&bytes);
        self.modules.entry(hash).or_insert_with(|| {
            let parsed = parse_det_wasm(&bytes);
            (bytes, parsed)
        });
        hash
    }

    pub(crate) fn register_parsed_wasm(&mut self, hash: Hash, bytes: Vec<u8>, module: DetModule) {
        self.modules.insert(hash, (bytes, Ok(module)));
    }

    pub(crate) fn has_valid_wasm(&self, hash: &Hash) -> bool {
        matches!(self.modules.get(hash), Some((_, Ok(_))))
    }

    pub(crate) fn eval_registered_bytes_term(&mut self, wasm_hash: &Hash, input_term: TermId, fuel: u64) -> Option<VmOutcome> {
        let Ok(TermKind::BytesLit(inp)) = self.arena.terms.get(input_term) else { return None };
        let module = self.modules.get(wasm_hash)?.1.as_ref().ok()?;
        Some(eval_into_scratch(&mut self.vm_scratch, module, inp, fuel, self.vm_mem_cfg).outcome)
    }

    pub(crate) fn eval_registered_probe_u32(&mut self, wasm_hash: &Hash, x: u32, fuel: u64) -> Option<VmOutcome> {
        let module = self.modules.get(wasm_hash)?.1.as_ref().ok()?;
        Some(eval_into_scratch(&mut self.vm_scratch, module, &x.to_le_bytes(), fuel, self.vm_mem_cfg).outcome)
    }

    fn rollback_parts(&mut self, saved_types: usize, saved_terms: usize, consts: &[u32], types: &[u32], added_thms: &[Hash]) {
        for id in consts { self.arena.consts.remove(id); self.const_defs.remove(id); }
        for id in types { self.arena.type_arities.remove(id); self.type_rep_abs.remove(id); }
        for h in added_thms { self.thms.remove(h); }
        self.arena.terms.truncate(saved_terms);
        // An older term may have been typechecked for the first time in this
        // transaction. Its inferred function type may be about to disappear.
        if self.arena.types.len() > saved_types || !consts.is_empty() || !types.is_empty() {
            self.arena.terms.clear_cached_ty();
        }
        self.arena.types.truncate(saved_types);
    }

    fn rollback(&mut self, sc: &ProofScratch) {
        self.rollback_parts(sc.saved_types, sc.saved_terms, &sc.consts, &sc.types, &sc.added_thms);
    }

    pub(crate) fn rollback_tx(&mut self, tx: KernelTx) {
        self.rollback_parts(tx.saved_types, tx.saved_terms, &tx.consts, &tx.types, &tx.added_thms);
    }

    fn run_ops(&mut self, ops: &[ProofOp], sc: &mut ProofScratch, saved_types: usize, saved_terms: usize) -> Result<(), HolError> {
        sc.clear(saved_types, saved_terms);
        for op in ops {
            let st = self.step_op(op, sc)?;
            sc.steps.push(st);
        }
        Ok(())
    }

    fn verify_ops_inner(&mut self, ops: &[ProofOp], saved_types: usize, saved_terms: usize) -> Result<(Hash, Thm, KernelTx), HolError> {
        if ops.is_empty() {
            self.rollback_parts(saved_types, saved_terms, &[], &[], &[]);
            return Err(HolError::EmptyProof);
        }
        let mut sc = std::mem::take(&mut self.scratch);
        if let Err(e) = self.run_ops(ops, &mut sc, saved_types, saved_terms) { self.rollback(&sc); self.scratch = sc; return Err(e); }
        let last = match sc.steps.last().copied() {
            Some(l) => l,
            None => { self.rollback(&sc); self.scratch = sc; return Err(HolError::EmptyProof); }
        };
        if !last.hyps.is_empty() { self.rollback(&sc); self.scratch = sc; return Err(HolError::UnclosedHypotheses); }
        let thm = sc.materialize(last);
        let hash = match hash_thm_concl(&self.arena, thm.concl) {
            Ok(h) => h,
            Err(e) => { self.rollback(&sc); self.scratch = sc; return Err(e); }
        };
        if let std::collections::hash_map::Entry::Vacant(e) = self.thms.entry(hash) {
            e.insert(thm.clone());
            sc.added_thms.push(hash);
        }
        let tx = KernelTx {
            saved_types, saved_terms,
            consts: if sc.consts.is_empty() { Vec::new() } else { std::mem::take(&mut sc.consts) },
            types: if sc.types.is_empty() { Vec::new() } else { std::mem::take(&mut sc.types) },
            added_thms: if sc.added_thms.is_empty() { Vec::new() } else { std::mem::take(&mut sc.added_thms) },
        };
        self.scratch = sc;
        Ok((hash, thm, tx))
    }

    pub fn verify_ops(&mut self, ops: &[ProofOp]) -> Result<(Hash, Thm), HolError> {
        let (st, stm) = (self.arena.types.len(), self.arena.terms.len());
        self.verify_ops_inner(ops, st, stm).map(|(h, t, _)| (h, t))
    }

    pub(crate) fn verify_holb_tx(&mut self, bytes: &[u8]) -> Result<(Hash, Thm, KernelTx), HolError> {
        let (saved_types, saved_terms) = (self.arena.types.len(), self.arena.terms.len());
        let ops = match decode_holb(&mut self.arena, bytes) {
            Ok(ops) => ops,
            Err(e) => { self.rollback_parts(saved_types, saved_terms, &[], &[], &[]); return Err(e); }
        };
        self.verify_ops_inner(&ops, saved_types, saved_terms)
    }

    pub fn verify_holb(&mut self, bytes: &[u8]) -> Result<(Hash, Thm), HolError> {
        self.verify_holb_tx(bytes).map(|(h, t, _)| (h, t))
    }

    pub(crate) fn verify_wchk_tx<'a>(
        &mut self,
        bytes: &[u8],
        lookup: impl FnOnce(u32) -> Option<CheckedCheckerSpec<'a>>,
    ) -> Result<(u32, Hash, Thm, KernelTx), WchkVerifyErr> {
        let (saved_types, saved_terms) = (self.arena.types.len(), self.arena.terms.len());
        let rb = |k: &mut Self, err: WchkVerifyErr| -> WchkVerifyErr {
            k.rollback_parts(saved_types, saved_terms, &[], &[], &[]);
            err
        };
        let decoded = match decode_wchk(&mut self.arena, bytes) {
            Ok(d) => d,
            Err(e) => return Err(rb(self, WchkVerifyErr::Hol(e))),
        };
        let checker_id = decoded.checker_id;
        let Some(spec) = lookup(checker_id) else {
            return Err(rb(self, WchkVerifyErr::UnregisteredChecker(checker_id)));
        };
        if spec.checker_id != checker_id || checker_id == 0 {
            return Err(rb(self, WchkVerifyErr::UnregisteredChecker(checker_id)));
        }
        if self.arena.terms.bvar_depth(decoded.claim) != 0 {
            return Err(rb(self, WchkVerifyErr::Hol(HolError::DanglingBVar(0))));
        }
        if self.arena.terms.has_fvar(decoded.claim) {
            return Err(rb(self, WchkVerifyErr::Hol(HolError::UnclosedHypotheses)));
        }
        match self.arena.type_of_mut(decoded.claim) {
            Ok(ty) if ty == self.arena.ty_bool() => {}
            Ok(_) => return Err(rb(self, WchkVerifyErr::Hol(HolError::NotBool))),
            Err(e) => return Err(rb(self, WchkVerifyErr::Hol(e))),
        }

        let mut used_axioms = spec.used_axioms;
        let mut used_modules = Vec::with_capacity(spec.transitive_modules.len() + decoded.used_modules.len());
        used_modules.extend_from_slice(spec.transitive_modules);
        let mut used_thms = Vec::with_capacity(1 + decoded.used_thms.len());
        used_thms.push(spec.soundness_thm_hash);

        for &th_hash in &decoded.used_thms {
            let Some(stored) = self.thms.get(&th_hash) else {
                return Err(rb(self, WchkVerifyErr::Hol(HolError::UnknownThm(th_hash))));
            };
            if !stored.hyps.is_empty() {
                return Err(rb(self, WchkVerifyErr::Hol(HolError::UnclosedHypotheses)));
            }
            used_axioms = crate::decisions::merge_axioms(used_axioms, stored.used_axioms.0);
            used_modules.extend_from_slice(&stored.used_modules);
            used_thms.push(th_hash);
            used_thms.extend_from_slice(&stored.used_thms);
        }
        for &m_hash in &decoded.used_modules {
            match self.modules.get(&m_hash) {
                Some((_, Ok(_))) => used_modules.push(m_hash),
                Some((_, Err(e))) => { let e = *e; return Err(rb(self, WchkVerifyErr::Hol(HolError::WasmParse(e)))); }
                None => return Err(rb(self, WchkVerifyErr::Hol(HolError::UnknownWasmModule(m_hash)))),
            }
        }
        used_modules.sort_unstable();
        used_modules.dedup();
        used_thms.sort_unstable();
        used_thms.dedup();

        let claim_bytes = match encode_term_canonical(&self.arena, decoded.claim) {
            Ok(b) => b,
            Err(e) => return Err(rb(self, WchkVerifyErr::Hol(e))),
        };
        let claim_hash = match pack_wchk_input_into(&claim_bytes, decoded.cert_bytes, &mut self.wchk_input_buf) {
            Ok(h) => h,
            Err(e) => return Err(rb(self, WchkVerifyErr::Hol(e))),
        };

        let module = match self.modules.get(&spec.checker_hash) {
            Some((_, Ok(m))) => m,
            Some((_, Err(e))) => { let e = *e; return Err(rb(self, WchkVerifyErr::Hol(HolError::WasmParse(e)))); }
            None => return Err(rb(self, WchkVerifyErr::Hol(HolError::UnknownWasmModule(spec.checker_hash)))),
        };

        let run = eval_into_scratch(
            &mut self.vm_scratch,
            module,
            &self.wchk_input_buf,
            decoded.fuel,
            self.vm_mem_cfg,
        );
        if let Err(e) = check_wchk_outcome(checker_id, run.outcome) {
            return Err(rb(self, e));
        }

        let thm = Thm {
            hyps: Vec::new(),
            concl: decoded.claim,
            used_axioms: AxiomSet(used_axioms),
            used_modules,
            used_thms,
        };
        let mut added_thms = Vec::new();
        if let std::collections::hash_map::Entry::Vacant(e) = self.thms.entry(claim_hash) {
            e.insert(thm.clone());
            added_thms.push(claim_hash);
        }
        let tx = KernelTx {
            saved_types,
            saved_terms,
            consts: Vec::new(),
            types: Vec::new(),
            added_thms,
        };
        Ok((checker_id, claim_hash, thm, tx))
    }

    fn step_op(&mut self, op: &ProofOp, sc: &mut ProofScratch) -> Result<StepThm, HolError> {
        let get = |sc: &ProofScratch, i: u32| sc.steps.get(i as usize).copied().ok_or(HolError::InvalidThmRef(i));
        match op {
            ProofOp::Refl(t) => { let ty = self.arena.type_of_mut(*t)?; Ok(sc.pure(self.arena.mk_eq_typed(ty, *t, *t), AxiomSet::EMPTY)) }
            ProofOp::Trans(i1, i2) => {
                let (t1, t2) = (get(sc, *i1)?, get(sc, *i2)?);
                let ((ty1, l1, r1), (ty2, l2, r2)) = (self.arena.dest_eq(t1.concl)?, self.arena.dest_eq(t2.concl)?);
                if !crate::decisions::trans_matches(r1.0, l2.0, ty1.0, ty2.0) { return Err(HolError::TermMismatch); }
                let hyps = merge_spans(&mut sc.hyps, t1.hyps, t2.hyps)?;
                sc.combine(self.arena.mk_eq_typed(ty1, l1, r2), hyps, t1, t2)
            }
            ProofOp::MkComb(i_f, i_a) => {
                let (tf, ta) = (get(sc, *i_f)?, get(sc, *i_a)?);
                let ((fty, f, g), (aty, x, y)) = (self.arena.dest_eq(tf.concl)?, self.arena.dest_eq(ta.concl)?);
                let (dom, cod) = self.arena.dest_fun(fty)?;
                if dom != aty { return Err(HolError::TypeMismatch); }
                let (fx, gy) = (self.arena.mk_app(f, x), self.arena.mk_app(g, y));
                if self.arena.terms.depth(fx) > MAX_AST_DEPTH || self.arena.terms.depth(gy) > MAX_AST_DEPTH {
                    return Err(HolError::InvalidHolb("ast depth limit exceeded"));
                }
                let hyps = merge_spans(&mut sc.hyps, tf.hyps, ta.hyps)?;
                sc.combine(self.arena.mk_eq_typed(cod, fx, gy), hyps, tf, ta)
            }
            ProofOp::Abs { fvar_id, ty, thm } => {
                self.arena.validate_type(*ty)?;
                let t = get(sc, *thm)?;
                let (eq_ty, l, r) = self.arena.dest_eq(t.concl)?;
                if t.hyps.slice(&sc.hyps).iter().any(|&h| self.arena.contains_fvar(h, *fvar_id, *ty)) { return Err(HolError::VarFreeInHyps); }
                let (lb, rb) = (self.arena.abstract_fvar_checked(l, *fvar_id, *ty, 0)?, self.arena.abstract_fvar_checked(r, *fvar_id, *ty, 0)?);
                let (al, ar, fty) = (self.arena.mk_abs(*ty, lb), self.arena.mk_abs(*ty, rb), self.arena.ty_fun(*ty, eq_ty));
                if self.arena.terms.depth(al) > MAX_AST_DEPTH || self.arena.terms.depth(ar) > MAX_AST_DEPTH || self.arena.types.depth(fty) > MAX_AST_DEPTH {
                    return Err(HolError::InvalidHolb("ast depth limit exceeded"));
                }
                Ok(StepThm { concl: self.arena.mk_eq_typed(fty, al, ar), ..t })
            }
            ProofOp::Beta { abs, arg } => {
                let TermKind::Abs(dom_ty, body) = *self.arena.terms.get(*abs)? else { return Err(HolError::NotAbstraction); };
                let (abs_ty, arg_ty) = (self.arena.type_of_mut(*abs)?, self.arena.type_of_mut(*arg)?);
                if dom_ty != arg_ty { return Err(HolError::TypeMismatch); }
                let (_, cod_ty) = self.arena.dest_fun(abs_ty)?;
                let (lhs, rhs) = (self.arena.mk_app(*abs, *arg), self.arena.instantiate_bvar(body, 0, *arg)?);
                if self.arena.terms.depth(lhs) > MAX_AST_DEPTH || self.arena.terms.depth(rhs) > MAX_AST_DEPTH {
                    return Err(HolError::InvalidHolb("ast depth limit exceeded"));
                }
                Ok(sc.pure(self.arena.mk_eq_typed(cod_ty, lhs, rhs), AxiomSet::EMPTY))
            }
            ProofOp::Assume(p) => {
                if self.arena.type_of_mut(*p)? != self.arena.ty_bool() { return Err(HolError::NotBool); }
                Ok(StepThm { hyps: push_span(&mut sc.hyps, &[*p])?, ..sc.pure(*p, AxiomSet::EMPTY) })
            }
            ProofOp::EqMp { eq_thm, p_thm } => {
                let (teq, tp) = (get(sc, *eq_thm)?, get(sc, *p_thm)?);
                let (ty, p, q) = self.arena.dest_eq(teq.concl)?;
                if ty != self.arena.ty_bool() { return Err(HolError::NotBool); }
                if p != tp.concl { return Err(HolError::TermMismatch); }
                let hyps = merge_spans(&mut sc.hyps, teq.hyps, tp.hyps)?;
                sc.combine(q, hyps, teq, tp)
            }
            ProofOp::DeductAntisym(i1, i2) => {
                let (t1, t2) = (get(sc, *i1)?, get(sc, *i2)?);
                let h1: Vec<_> = t1.hyps.slice(&sc.hyps).iter().copied().filter(|&h| crate::decisions::keep_hypothesis(h.0, t2.concl.0)).collect();
                let h2: Vec<_> = t2.hyps.slice(&sc.hyps).iter().copied().filter(|&h| crate::decisions::keep_hypothesis(h.0, t1.concl.0)).collect();
                let (s1, s2) = (push_span(&mut sc.hyps, &h1)?, push_span(&mut sc.hyps, &h2)?);
                let hyps = merge_spans(&mut sc.hyps, s1, s2)?;
                sc.combine(self.arena.mk_eq_typed(self.arena.ty_bool(), t1.concl, t2.concl), hyps, t1, t2)
            }
            ProofOp::InstType { subst, thm } => {
                if subst.len() > 16 {
                    let mut seen = FxSet::default();
                    for &(k, ty) in subst {
                        self.arena.validate_type(ty)?;
                        if !seen.insert(k) { return Err(HolError::DuplicateSubst); }
                    }
                } else {
                    for (i, &(k, ty)) in subst.iter().enumerate() {
                        self.arena.validate_type(ty)?;
                        if subst[..i].iter().any(|&(pk, _)| pk == k) { return Err(HolError::DuplicateSubst); }
                    }
                }
                let t = get(sc, *thm)?;
                let hyps = if t.hyps.is_empty() { Span::default() } else {
                    let mut hs = Vec::with_capacity(t.hyps.len as usize);
                    for &h in t.hyps.slice(&sc.hyps) { hs.push(self.arena.subst_type_in_term(h, subst)?); }
                    hs.sort_unstable(); hs.dedup();
                    push_span(&mut sc.hyps, &hs)?
                };
                Ok(StepThm { hyps, concl: self.arena.subst_type_in_term(t.concl, subst)?, ..t })
            }
            ProofOp::InstTerm { subst, thm } => {
                if subst.len() > 16 {
                    let mut seen = FxSet::default();
                    for &(id, ty, repl) in subst {
                        self.arena.validate_type(ty)?;
                        if self.arena.type_of_mut(repl)? != ty { return Err(HolError::TypeMismatch); }
                        if !seen.insert((id, ty)) { return Err(HolError::DuplicateSubst); }
                    }
                } else {
                    for (i, &(id, ty, repl)) in subst.iter().enumerate() {
                        self.arena.validate_type(ty)?;
                        if self.arena.type_of_mut(repl)? != ty { return Err(HolError::TypeMismatch); }
                        if subst[..i].iter().any(|&(pid, pty, _)| pid == id && pty == ty) { return Err(HolError::DuplicateSubst); }
                    }
                }
                let t = get(sc, *thm)?;
                let hyps = if t.hyps.is_empty() { Span::default() } else {
                    let mut hs = Vec::with_capacity(t.hyps.len as usize);
                    for &h in t.hyps.slice(&sc.hyps) { hs.push(self.arena.subst_fvars_in_term(h, subst)?); }
                    hs.sort_unstable(); hs.dedup();
                    push_span(&mut sc.hyps, &hs)?
                };
                Ok(StepThm { hyps, concl: self.arena.subst_fvars_in_term(t.concl, subst)?, ..t })
            }
            ProofOp::DefConst { id, ty_arity, rhs } => {
                if self.arena.consts.contains_key(id) { return Err(HolError::DuplicateConst(*id)); }
                let rhs_ty = self.arena.type_of_mut(*rhs)?;
                check_definition(self.arena.terms.has_fvar(*rhs), self.arena.terms.max_tyvar(*rhs),
                    self.arena.types.max_tyvar(rhs_ty), *ty_arity)?;
                self.arena.consts.insert(*id, ConstSig { ty_arity: *ty_arity, ty: rhs_ty });
                self.const_defs.insert(*id, *rhs);
                sc.consts.push(*id);
                let ty_args = (0..*ty_arity).map(|v| self.arena.ty_var(v)).collect();
                let lhs = self.arena.mk_const(*id, ty_args);
                Ok(sc.pure(self.arena.mk_eq_typed(rhs_ty, lhs, *rhs), AxiomSet::EMPTY))
            }
            ProofOp::DefType { ty_id, ty_arity, abs_id, rep_id, witness_thm } => {
                if self.arena.type_arities.contains_key(ty_id) { return Err(HolError::DuplicateType(*ty_id)); }
                if abs_id == rep_id || self.arena.consts.contains_key(abs_id) || self.arena.consts.contains_key(rep_id) {
                    return Err(HolError::DuplicateConst(if self.arena.consts.contains_key(abs_id) { *abs_id } else { *rep_id }));
                }
                let wthm = get(sc, *witness_thm)?;
                if !wthm.hyps.is_empty() { return Err(HolError::UnclosedHypotheses); }
                let TermKind::App(pred, _) = *self.arena.terms.get(wthm.concl)? else { return Err(HolError::NotApplication); };
                let pred_ty = self.arena.type_of_mut(pred)?;
                let (rep_ty, cod) = self.arena.dest_fun(pred_ty)?;
                if cod != self.arena.ty_bool() { return Err(HolError::NotBool); }
                check_definition(self.arena.terms.has_fvar(pred), self.arena.terms.max_tyvar(pred),
                    self.arena.types.max_tyvar(rep_ty), *ty_arity)?;
                self.arena.type_arities.insert(*ty_id, *ty_arity);
                sc.types.push(*ty_id);
                let ty_args: Vec<_> = (0..*ty_arity).map(|v| self.arena.ty_var(v)).collect();
                let new_ty = self.arena.ty_app(*ty_id, ty_args.clone());
                let (abs_ty, rep_fn_ty) = (self.arena.ty_fun(rep_ty, new_ty), self.arena.ty_fun(new_ty, rep_ty));
                self.arena.consts.insert(*abs_id, ConstSig { ty_arity: *ty_arity, ty: abs_ty });
                self.arena.consts.insert(*rep_id, ConstSig { ty_arity: *ty_arity, ty: rep_fn_ty });
                sc.consts.extend_from_slice(&[*abs_id, *rep_id]);
                let (abs_c, rep_c) = (self.arena.mk_const(*abs_id, ty_args.clone()), self.arena.mk_const(*rep_id, ty_args));
                let a0 = self.arena.mk_bvar(0, new_ty);
                let rep_a = self.arena.mk_app(rep_c, a0);
                let abs_rep_a = self.arena.mk_app(abs_c, rep_a);
                let (lhs, rhs, id_ty) = (self.arena.mk_abs(new_ty, abs_rep_a), self.arena.mk_abs(new_ty, a0), self.arena.ty_fun(new_ty, new_ty));
                let abs_rep_concl = self.arena.mk_eq_typed(id_ty, lhs, rhs);

                let r0 = self.arena.mk_bvar(0, rep_ty);
                let (p_r, abs_r) = (self.arena.mk_app(pred, r0), self.arena.mk_app(abs_c, r0));
                let rep_abs_r = self.arena.mk_app(rep_c, abs_r);
                let eq_r = self.arena.mk_eq_typed(rep_ty, rep_abs_r, r0);
                let (ra_lhs, ra_rhs) = (self.arena.mk_abs(rep_ty, p_r), self.arena.mk_abs(rep_ty, eq_r));
                let ra_concl = self.arena.mk_eq_typed(pred_ty, ra_lhs, ra_rhs);
                let rep_abs_thm = sc.materialize(StepThm { concl: ra_concl, ..wthm });
                let ra_hash = hash_thm_concl(&self.arena, ra_concl)?;
                self.type_rep_abs.insert(*ty_id, rep_abs_thm.clone());
                if let std::collections::hash_map::Entry::Vacant(e) = self.thms.entry(ra_hash) {
                    e.insert(rep_abs_thm);
                    sc.added_thms.push(ra_hash);
                }
                Ok(StepThm { concl: abs_rep_concl, ..wthm })
            }
            ProofOp::FoundationalAxiom(kind) => {
                let ax = instantiate_foundational_axiom(&mut self.arena, *kind)?;
                Ok(sc.pure(ax.concl, ax.used_axioms))
            }
            ProofOp::RefThm(hash) => {
                let stored = self.thms.get(hash).ok_or(HolError::UnknownThm(*hash))?;
                if !stored.hyps.is_empty() { return Err(HolError::UnclosedHypotheses); }
                let mods = push_span(&mut sc.mods, &stored.used_modules)?;
                let thms = if stored.used_thms.is_empty() {
                    push_span(&mut sc.thms, &[*hash])?
                } else {
                    let s1 = push_span(&mut sc.thms, &stored.used_thms)?;
                    let s2 = push_span(&mut sc.thms, &[*hash])?;
                    merge_spans(&mut sc.thms, s1, s2)?
                };
                Ok(StepThm { hyps: Span::default(), concl: stored.concl, axioms: stored.used_axioms, mods, thms })
            }
            ProofOp::WasmEval { wasm_hash, input_bytes, fuel } => {
                let module = self.modules.get(wasm_hash).ok_or(HolError::UnknownWasmModule(*wasm_hash))?
                    .1.as_ref().map_err(|&e| HolError::WasmParse(e))?;
                let run = eval_into_scratch(&mut self.vm_scratch, module, input_bytes, *fuel, self.vm_mem_cfg);
                let h_lit = self.arena.intern_term(TermKind::HashLit(*wasm_hash));
                let b_lit = self.arena.intern_bytes(input_bytes);
                let f_lit = self.arena.intern_term(TermKind::U64Lit(*fuel));
                let o_lit = self.arena.intern_term(TermKind::OutcomeLit(run.outcome));
                let a1 = self.arena.mk_app(self.arena.eval_wasm_const, h_lit);
                let a2 = self.arena.mk_app(a1, b_lit);
                let lhs = self.arena.mk_app(a2, f_lit);
                let concl = self.arena.mk_eq_typed(self.arena.ty_outcome(), lhs, o_lit);
                let mods = push_span(&mut sc.mods, &[*wasm_hash])?;
                Ok(StepThm { mods, ..sc.pure(concl, AxiomSet::WASM_EVAL_REFL) })
            }
            ProofOp::WasmBridge { module_hash, fuel } => {
                let module = self.modules.get(module_hash).ok_or(HolError::UnknownWasmModule(*module_hash))?
                    .1.as_ref().map_err(|&e| HolError::WasmParse(e))?;
                let lifted = lift_straight_line_i32(module, self.vm_mem_cfg).map_err(HolError::InvalidHolb)?;
                if *fuel < lifted.required_fuel {
                    return Err(HolError::InvalidHolb("wasm bridge: insufficient fuel"));
                }
                for probe in [0u32, 0x5a5a_a5a5u32] {
                    let expected = lifted.eval(probe).ok_or(HolError::InvalidHolb("wasm bridge: eval failed"))?;
                    let run = eval_into_scratch(&mut self.vm_scratch, module, &probe.to_le_bytes(), *fuel, self.vm_mem_cfg);
                    if run.outcome != VmOutcome::Ok(Some(Val::I32(expected))) || run.fuel_used != lifted.required_fuel {
                        return Err(HolError::InvalidHolb("wasm bridge: cross-check mismatch"));
                    }
                }
                let tu32 = self.arena.ty_u32();
                let x0 = self.arena.mk_bvar(0, tu32);
                let step_c = self.arena.mk_const0(CONST_WASM_STEP);
                let mut term_ids = Vec::with_capacity(lifted.nodes.len());
                for &node in &lifted.nodes {
                    let tm = match node {
                        BridgeNode::Param => x0,
                        BridgeNode::Const(v) => self.arena.intern_term(TermKind::U32Lit(v)),
                        BridgeNode::Alu { op, lhs, rhs } => {
                            let &lt = term_ids.get(lhs).ok_or(HolError::InvalidHolb("wasm bridge: invalid node"))?;
                            let &rt = term_ids.get(rhs).ok_or(HolError::InvalidHolb("wasm bridge: invalid node"))?;
                            let op_lit = self.arena.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
                            let s1 = self.arena.mk_app(step_c, op_lit);
                            let s2 = self.arena.mk_app(s1, lt);
                            self.arena.mk_app(s2, rt)
                        }
                    };
                    if self.arena.terms.depth(tm) > MAX_AST_DEPTH - 8 {
                        return Err(HolError::InvalidHolb("wasm bridge: ast depth limit exceeded"));
                    }
                    term_ids.push(tm);
                }
                let &dx = term_ids.get(lifted.root).ok_or(HolError::InvalidHolb("wasm bridge: invalid root"))?;
                let enc_c = self.arena.mk_const0(CONST_ENCODE_I32_LE);
                let enc_x = self.arena.mk_app(enc_c, x0);
                let h_lit = self.arena.intern_term(TermKind::HashLit(*module_hash));
                let f_lit = self.arena.intern_term(TermKind::U64Lit(*fuel));
                let a1 = self.arena.mk_app(self.arena.eval_wasm_const, h_lit);
                let a2 = self.arena.mk_app(a1, enc_x);
                let eval_x = self.arena.mk_app(a2, f_lit);
                let lhs = self.arena.mk_abs(tu32, eval_x);
                let ok_c = self.arena.mk_const0(CONST_OUTCOME_OK_I32);
                let ok_dx = self.arena.mk_app(ok_c, dx);
                let rhs = self.arena.mk_abs(tu32, ok_dx);
                let fn_ty = self.arena.ty_fun(tu32, self.arena.ty_outcome());
                let concl = self.arena.mk_eq_typed(fn_ty, lhs, rhs);
                let mods = push_span(&mut sc.mods, &[*module_hash])?;
                Ok(StepThm { mods, ..sc.pure(concl, AxiomSet::WASM_BYTECODE_BRIDGE) })
            }
            ProofOp::WasmBytes { module_hash } => {
                let (raw_bytes, parsed) = self.modules.get(module_hash).ok_or(HolError::UnknownWasmModule(*module_hash))?;
                if let Err(e) = parsed {
                    return Err(HolError::WasmParse(*e));
                }
                let wb_c = self.arena.mk_const0(CONST_WASM_BYTES);
                let h_lit = self.arena.intern_term(TermKind::HashLit(*module_hash));
                let lhs = self.arena.mk_app(wb_c, h_lit);
                let rhs = self.arena.intern_bytes(raw_bytes);
                let concl = self.arena.mk_eq_typed(self.arena.ty_bytes(), lhs, rhs);
                let mods = push_span(&mut sc.mods, &[*module_hash])?;
                Ok(StepThm { mods, ..sc.pure(concl, AxiomSet::WASM_BYTECODE_BRIDGE) })
            }
            ProofOp::WasmStepRefl { module_hash, func_idx, start_pc, end_pc } => {
                let module = self.modules.get(module_hash).ok_or(HolError::UnknownWasmModule(*module_hash))?
                    .1.as_ref().map_err(|&e| HolError::WasmParse(e))?;
                let concl = if *start_pc == u32::MAX && *end_pc == u32::MAX {
                    let lift = lift_detvm_init(module, self.vm_mem_cfg).map_err(HolError::InvalidHolb)?;
                    if *func_idx != lift.entry_func {
                        return Err(HolError::InvalidHolb("wasm step refl: init func_idx mismatch"));
                    }
                    build_detvm_init_concl(&mut self.arena, *module_hash, &lift)?
                } else {
                    let lift = lift_detvm_block(module, *func_idx, *start_pc, *end_pc, self.vm_mem_cfg)
                        .map_err(HolError::InvalidHolb)?;
                    build_detvm_block_concl(&mut self.arena, *module_hash, &lift)?
                };
                let mods = push_span(&mut sc.mods, &[*module_hash])?;
                Ok(StepThm { mods, ..sc.pure(concl, AxiomSet::WASM_BYTECODE_BRIDGE) })
            }
        }
    }
}

fn refl_app1(a: &mut HolArena, c: u32, x: TermId) -> TermId {
    let f = a.mk_const0(c);
    a.mk_app(f, x)
}

fn refl_app2(a: &mut HolArena, c: u32, x: TermId, y: TermId) -> TermId {
    let f = a.mk_const0(c);
    let fx = a.mk_app(f, x);
    a.mk_app(fx, y)
}

fn refl_app3(a: &mut HolArena, c: u32, x: TermId, y: TermId, z: TermId) -> TermId {
    let f = a.mk_const0(c);
    let fx = a.mk_app(f, x);
    let fxy = a.mk_app(fx, y);
    a.mk_app(fxy, z)
}

fn refl_step(a: &mut HolArena, op: BlockAluOp, x: TermId, y: TermId) -> TermId {
    let op_lit = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    refl_app3(a, CONST_WASM_STEP, op_lit, x, y)
}

fn refl_step_is1(a: &mut HolArena, op: BlockAluOp, x: TermId, y: TermId) -> TermId {
    let lhs = refl_step(a, op, x, y);
    let one = a.intern_term(TermKind::U32Lit(1));
    a.mk_eq_typed(a.ty_u32(), lhs, one)
}

fn refl_ea(a: &mut HolArena, base: TermId, offset: u32) -> TermId {
    if offset == 0 {
        base
    } else {
        let off_t = a.intern_term(TermKind::U32Lit(offset));
        refl_step(a, BlockAluOp::I32Add, base, off_t)
    }
}

fn refl_and_all(a: &mut HolArena, items: &[TermId]) -> Result<TermId, HolError> {
    match items {
        [] => Ok(a.mk_true()),
        [single] => Ok(*single),
        _ => {
            let mid = items.len() / 2;
            let l = refl_and_all(a, &items[..mid])?;
            let r = refl_and_all(a, &items[mid..])?;
            let cur = a.mk_and(l, r);
            if a.terms.depth(cur) > MAX_AST_DEPTH - 16 {
                return Err(HolError::InvalidHolb("wasm step refl: ast depth limit exceeded"));
            }
            Ok(cur)
        }
    }
}

pub fn build_detvm_init_concl(
    a: &mut HolArena,
    module_hash: Hash,
    lift: &DetVmInitLift,
) -> Result<TermId, HolError> {
    let (tb, tu32, tu64) = (a.ty_bytes(), a.ty_u32(), a.ty_u64());
    let (vinp, vfuel) = (a.mk_fvar(0, tb), a.mk_fvar(1, tu64));
    let h_lit = a.intern_term(TermKind::HashLit(module_hash));
    let s0 = refl_app3(a, CONST_VM_INIT, h_lit, vinp, vfuel);
    let len_inp = refl_app1(a, CONST_BYTES_LEN, vinp);
    let mem_len_t = a.intern_term(TermKind::U32Lit(lift.mem_len));
    let alloc_t = a.intern_term(TermKind::U64Lit(lift.alloc_fuel));
    let zero_u32 = a.intern_term(TermKind::U32Lit(0));

    let fuel_ok = refl_app2(a, CONST_U64_LE, alloc_t, vfuel);
    let len_ok = refl_step_is1(a, BlockAluOp::I32LeU, len_inp, mem_len_t);
    let init_ok = a.mk_and(fuel_ok, len_ok);

    let mut ok_items = Vec::with_capacity(10 + lift.total_locals as usize + lift.global_inits.len());
    let done_s0 = refl_app1(a, CONST_VM_DONE, s0);
    ok_items.push(a.mk_not(done_s0));
    let f_s0 = refl_app1(a, CONST_VM_FUNC, s0);
    let ef_t = a.intern_term(TermKind::U32Lit(lift.entry_func));
    ok_items.push(a.mk_eq_typed(tu32, f_s0, ef_t));
    let pc_s0 = refl_app1(a, CONST_VM_PC, s0);
    ok_items.push(a.mk_eq_typed(tu32, pc_s0, zero_u32));
    let ml_s0 = refl_app1(a, CONST_VM_MEM_LEN, s0);
    ok_items.push(a.mk_eq_typed(tu32, ml_s0, mem_len_t));
    let cd_s0 = refl_app1(a, CONST_VM_CALL_DEPTH, s0);
    ok_items.push(a.mk_eq_typed(tu32, cd_s0, zero_u32));
    let fuel_s0 = refl_app1(a, CONST_VM_FUEL, s0);
    let rem_fuel = refl_app2(a, CONST_U64_SUB, vfuel, alloc_t);
    ok_items.push(a.mk_eq_typed(tu64, fuel_s0, rem_fuel));

    // Locals: local 0 = BYTES_LEN inp, locals 1..total = 0
    let loc0 = refl_app2(a, CONST_VM_LOCAL, s0, zero_u32);
    ok_items.push(a.mk_eq_typed(tu32, loc0, len_inp));
    for i in 1..lift.total_locals {
        let idx_t = a.intern_term(TermKind::U32Lit(i));
        let li = refl_app2(a, CONST_VM_LOCAL, s0, idx_t);
        ok_items.push(a.mk_eq_typed(tu32, li, zero_u32));
    }
    // Globals
    for (g, &init_v) in lift.global_inits.iter().enumerate() {
        let g_t = a.intern_term(TermKind::U32Lit(g as u32));
        let gg = refl_app2(a, CONST_VM_GLOBAL, s0, g_t);
        let iv = a.intern_term(TermKind::U32Lit(init_v));
        ok_items.push(a.mk_eq_typed(tu32, gg, iv));
    }
    // Input memory bytes [0..len_inp) and zeroed tail [len_inp..mem_len)
    let va = a.mk_fvar(10, tu32);
    let mem8_a = refl_app2(a, CONST_VM_MEM8, s0, va);
    let inp8_a = refl_app2(a, CONST_BYTES_GET8, vinp, va);
    let in_bounds = refl_step_is1(a, BlockAluOp::I32LtU, va, len_inp);
    let eq_inp = a.mk_eq_typed(tu32, mem8_a, inp8_a);
    let imp_inp = a.mk_imp(in_bounds, eq_inp);
    ok_items.push(a.mk_forall(10, tu32, imp_inp));

    let tail_lo = refl_step_is1(a, BlockAluOp::I32LeU, len_inp, va);
    let tail_hi = refl_step_is1(a, BlockAluOp::I32LtU, va, mem_len_t);
    let tail_guard = a.mk_and(tail_lo, tail_hi);
    let eq_zero = a.mk_eq_typed(tu32, mem8_a, zero_u32);
    let imp_tail = a.mk_imp(tail_guard, eq_zero);
    ok_items.push(a.mk_forall(10, tu32, imp_tail));

    let ok_conj = refl_and_all(a, &ok_items)?;
    let ok_branch = a.mk_imp(init_ok, ok_conj);

    let ret_ok_s0 = refl_app1(a, CONST_VM_RET_OK, s0);
    let not_ret_ok = a.mk_not(ret_ok_s0);
    let fail_conj = a.mk_and(done_s0, not_ret_ok);
    let not_init_ok = a.mk_not(init_ok);
    let fail_branch = a.mk_imp(not_init_ok, fail_conj);

    let body = a.mk_and(ok_branch, fail_branch);
    let fa_f = a.mk_forall(1, tu64, body);
    let concl = a.mk_forall(0, tb, fa_f);
    if a.terms.depth(concl) > MAX_AST_DEPTH {
        return Err(HolError::InvalidHolb("wasm step refl: init ast depth exceeded"));
    }
    Ok(concl)
}

fn push_mem_clauses(
    a: &mut HolArena,
    items: &mut Vec<TermId>,
    dst_s: TermId,
    src_s: TermId,
    mem_write: Option<crate::detwasm::VmMemWrite>,
    node_terms: &[TermId],
) -> Result<(), HolError> {
    let tu32 = a.ty_u32();
    let va = a.mk_fvar(10, tu32);
    let dst_m8 = refl_app2(a, CONST_VM_MEM8, dst_s, va);
    let src_m8 = refl_app2(a, CONST_VM_MEM8, src_s, va);
    let dst_m32 = refl_app2(a, CONST_VM_MEM32, dst_s, va);
    let src_m32 = refl_app2(a, CONST_VM_MEM32, src_s, va);
    let eq_m8 = a.mk_eq_typed(tu32, dst_m8, src_m8);
    let eq_m32 = a.mk_eq_typed(tu32, dst_m32, src_m32);

    match mem_write {
        None => {
            items.push(a.mk_forall(10, tu32, eq_m8));
            items.push(a.mk_forall(10, tu32, eq_m32));
        }
        Some(w) => {
            let &base_t = node_terms.get(w.base).ok_or(HolError::InvalidHolb("wasm step refl: bad store base"))?;
            let &val_t = node_terms.get(w.val).ok_or(HolError::InvalidHolb("wasm step refl: bad store val"))?;
            let ea = refl_ea(a, base_t, w.offset);
            let four = a.intern_term(TermKind::U32Lit(4));
            let ea_p4 = refl_step(a, BlockAluOp::I32Add, ea, four);
            // 1. Written 32-bit word
            let wr = refl_app2(a, CONST_VM_MEM32, dst_s, ea);
            items.push(a.mk_eq_typed(tu32, wr, val_t));
            // 2. Byte-level frame: (a <u ea \/ ea + 4 <=u a) ==> MEM8 dst a = MEM8 src a
            let lt_ea = refl_step_is1(a, BlockAluOp::I32LtU, va, ea);
            let ge_ea4 = refl_step_is1(a, BlockAluOp::I32LeU, ea_p4, va);
            let g8 = a.mk_or(lt_ea, ge_ea4);
            let imp8 = a.mk_imp(g8, eq_m8);
            items.push(a.mk_forall(10, tu32, imp8));
            // 3. Word-level frame: ((a <u ea /\ 4 <=u (ea - a)) \/ ea + 4 <=u a) ==> MEM32 dst a = MEM32 src a
            let diff = refl_step(a, BlockAluOp::I32Sub, ea, va);
            let gap4 = refl_step_is1(a, BlockAluOp::I32LeU, four, diff);
            let below4 = a.mk_and(lt_ea, gap4);
            let g32 = a.mk_or(below4, ge_ea4);
            let imp32 = a.mk_imp(g32, eq_m32);
            items.push(a.mk_forall(10, tu32, imp32));
        }
    }
    Ok(())
}

pub fn build_detvm_block_concl(
    a: &mut HolArena,
    module_hash: Hash,
    lift: &DetVmBlockLift,
) -> Result<TermId, HolError> {
    let (ts, tu32, tu64) = (a.ty_vm_state(), a.ty_u32(), a.ty_u64());
    let vs = a.mk_fvar(0, ts);
    let h_lit = a.intern_term(TermKind::HashLit(module_hash));
    let run_s = refl_app2(a, CONST_VM_RUN, h_lit, vs);

    // Lower expression DAG in terms of pre-state `vs`
    let mut node_terms = Vec::with_capacity(lift.nodes.len());
    for &node in &lift.nodes {
        let tm = match node {
            VmExprNode::Const(v) => a.intern_term(TermKind::U32Lit(v)),
            VmExprNode::Local(i) => {
                let it = a.intern_term(TermKind::U32Lit(i));
                refl_app2(a, CONST_VM_LOCAL, vs, it)
            }
            VmExprNode::Global(g) => {
                let gt = a.intern_term(TermKind::U32Lit(g));
                refl_app2(a, CONST_VM_GLOBAL, vs, gt)
            }
            VmExprNode::Mem8 { base, offset } => {
                let &bt = node_terms.get(base).ok_or(HolError::InvalidHolb("wasm step refl: bad node"))?;
                let ea = refl_ea(a, bt, offset);
                refl_app2(a, CONST_VM_MEM8, vs, ea)
            }
            VmExprNode::Mem32 { base, offset } => {
                let &bt = node_terms.get(base).ok_or(HolError::InvalidHolb("wasm step refl: bad node"))?;
                let ea = refl_ea(a, bt, offset);
                refl_app2(a, CONST_VM_MEM32, vs, ea)
            }
            VmExprNode::Alu { op, lhs, rhs } => {
                let &lt = node_terms.get(lhs).ok_or(HolError::InvalidHolb("wasm step refl: bad node"))?;
                let &rt = node_terms.get(rhs).ok_or(HolError::InvalidHolb("wasm step refl: bad node"))?;
                refl_step(a, op, lt, rt)
            }
        };
        if a.terms.depth(tm) > MAX_AST_DEPTH - 24 {
            return Err(HolError::InvalidHolb("wasm step refl: node ast depth limit exceeded"));
        }
        node_terms.push(tm);
    }

    let func_t = a.intern_term(TermKind::U32Lit(lift.func_idx));
    let spc_t = a.intern_term(TermKind::U32Lit(lift.start_pc));
    let mem_len_t = a.intern_term(TermKind::U32Lit(lift.mem_len));
    let cost_t = a.intern_term(TermKind::U64Lit(lift.cost));
    let fuel_s = refl_app1(a, CONST_VM_FUEL, vs);
    let rem_fuel = refl_app2(a, CONST_U64_SUB, fuel_s, cost_t);
    let cd_s = refl_app1(a, CONST_VM_CALL_DEPTH, vs);

    // Precondition: ~VM_DONE s /\ VM_FUNC s = f /\ VM_PC s = start_pc /\ VM_MEM_LEN s = mem_len
    let pre = {
        let d_s = refl_app1(a, CONST_VM_DONE, vs);
        let nd_s = a.mk_not(d_s);
        let f_s = refl_app1(a, CONST_VM_FUNC, vs);
        let eq_f = a.mk_eq_typed(tu32, f_s, func_t);
        let p_s = refl_app1(a, CONST_VM_PC, vs);
        let eq_p = a.mk_eq_typed(tu32, p_s, spc_t);
        let m_s = refl_app1(a, CONST_VM_MEM_LEN, vs);
        let eq_m = a.mk_eq_typed(tu32, m_s, mem_len_t);
        refl_and_all(a, &[nd_s, eq_f, eq_p, eq_m])?
    };

    // Guards: U64_LE cost (VM_FUEL s) /\ all mem bounds guards /\ (if Call: call_depth <u 255)
    let mut guard_items = Vec::with_capacity(2 + lift.guards.len());
    guard_items.push(refl_app2(a, CONST_U64_LE, cost_t, fuel_s));
    for g in &lift.guards {
        let &bt = node_terms.get(g.base).ok_or(HolError::InvalidHolb("wasm step refl: bad guard node"))?;
        let lim_t = a.intern_term(TermKind::U32Lit(g.limit));
        guard_items.push(refl_step_is1(a, BlockAluOp::I32LeU, bt, lim_t));
    }
    if matches!(lift.term, VmBlockTerm::Call { .. }) {
        let max_cd = a.intern_term(TermKind::U32Lit(255));
        guard_items.push(refl_step_is1(a, BlockAluOp::I32LtU, cd_s, max_cd));
    }
    let guards_ok = refl_and_all(a, &guard_items)?;

    let trap_concl = {
        let d_r = refl_app1(a, CONST_VM_DONE, run_s);
        let ok_r = refl_app1(a, CONST_VM_RET_OK, run_s);
        let nok_r = a.mk_not(ok_r);
        a.mk_and(d_r, nok_r)
    };

    let post_ok = match &lift.term {
        VmBlockTerm::Jump { target_pc } => {
            let s1 = a.mk_fvar(1, ts);
            let run_s1 = refl_app2(a, CONST_VM_RUN, h_lit, s1);
            let mut items = Vec::with_capacity(12 + lift.locals.len() + lift.globals.len());
            items.push(a.mk_eq_typed(ts, run_s, run_s1));
            items.push(refl_app2(a, CONST_VM_FUEL_LT, s1, vs));
            let d1 = refl_app1(a, CONST_VM_DONE, s1);
            items.push(a.mk_not(d1));
            let f1 = refl_app1(a, CONST_VM_FUNC, s1);
            items.push(a.mk_eq_typed(tu32, f1, func_t));
            let pc1 = refl_app1(a, CONST_VM_PC, s1);
            let tpc_t = a.intern_term(TermKind::U32Lit(*target_pc));
            items.push(a.mk_eq_typed(tu32, pc1, tpc_t));
            let ml1 = refl_app1(a, CONST_VM_MEM_LEN, s1);
            items.push(a.mk_eq_typed(tu32, ml1, mem_len_t));
            let cd1 = refl_app1(a, CONST_VM_CALL_DEPTH, s1);
            items.push(a.mk_eq_typed(tu32, cd1, cd_s));
            let fl1 = refl_app1(a, CONST_VM_FUEL, s1);
            items.push(a.mk_eq_typed(tu64, fl1, rem_fuel));
            for (i, &nid) in lift.locals.iter().enumerate() {
                let it = a.intern_term(TermKind::U32Lit(i as u32));
                let li = refl_app2(a, CONST_VM_LOCAL, s1, it);
                let &nt = node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad local node"))?;
                items.push(a.mk_eq_typed(tu32, li, nt));
            }
            for (g, &nid) in lift.globals.iter().enumerate() {
                let gt = a.intern_term(TermKind::U32Lit(g as u32));
                let gg = refl_app2(a, CONST_VM_GLOBAL, s1, gt);
                let &nt = node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad global node"))?;
                items.push(a.mk_eq_typed(tu32, gg, nt));
            }
            push_mem_clauses(a, &mut items, s1, vs, lift.mem_write, &node_terms)?;
            let conj = refl_and_all(a, &items)?;
            a.mk_exists(1, ts, conj, 20)
        }
        VmBlockTerm::Branch { cond, taken_pc, fallthrough_pc } => {
            let s1 = a.mk_fvar(1, ts);
            let run_s1 = refl_app2(a, CONST_VM_RUN, h_lit, s1);
            let &cond_t = node_terms.get(*cond).ok_or(HolError::InvalidHolb("wasm step refl: bad cond node"))?;
            let zero_u32 = a.intern_term(TermKind::U32Lit(0));
            let cond_eq0 = a.mk_eq_typed(tu32, cond_t, zero_u32);
            let cond_ne0 = a.mk_not(cond_eq0);
            let pc1 = refl_app1(a, CONST_VM_PC, s1);
            let taken_t = a.intern_term(TermKind::U32Lit(*taken_pc));
            let fall_t = a.intern_term(TermKind::U32Lit(*fallthrough_pc));
            let eq_taken = a.mk_eq_typed(tu32, pc1, taken_t);
            let eq_fall = a.mk_eq_typed(tu32, pc1, fall_t);
            let imp_taken = a.mk_imp(cond_ne0, eq_taken);
            let imp_fall = a.mk_imp(cond_eq0, eq_fall);

            let mut items = Vec::with_capacity(14 + lift.locals.len() + lift.globals.len());
            items.push(a.mk_eq_typed(ts, run_s, run_s1));
            items.push(refl_app2(a, CONST_VM_FUEL_LT, s1, vs));
            let d1 = refl_app1(a, CONST_VM_DONE, s1);
            items.push(a.mk_not(d1));
            let f1 = refl_app1(a, CONST_VM_FUNC, s1);
            items.push(a.mk_eq_typed(tu32, f1, func_t));
            items.push(imp_taken);
            items.push(imp_fall);
            let ml1 = refl_app1(a, CONST_VM_MEM_LEN, s1);
            items.push(a.mk_eq_typed(tu32, ml1, mem_len_t));
            let cd1 = refl_app1(a, CONST_VM_CALL_DEPTH, s1);
            items.push(a.mk_eq_typed(tu32, cd1, cd_s));
            let fl1 = refl_app1(a, CONST_VM_FUEL, s1);
            items.push(a.mk_eq_typed(tu64, fl1, rem_fuel));
            for (i, &nid) in lift.locals.iter().enumerate() {
                let it = a.intern_term(TermKind::U32Lit(i as u32));
                let li = refl_app2(a, CONST_VM_LOCAL, s1, it);
                let &nt = node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad local node"))?;
                items.push(a.mk_eq_typed(tu32, li, nt));
            }
            for (g, &nid) in lift.globals.iter().enumerate() {
                let gt = a.intern_term(TermKind::U32Lit(g as u32));
                let gg = refl_app2(a, CONST_VM_GLOBAL, s1, gt);
                let &nt = node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad global node"))?;
                items.push(a.mk_eq_typed(tu32, gg, nt));
            }
            push_mem_clauses(a, &mut items, s1, vs, lift.mem_write, &node_terms)?;
            let conj = refl_and_all(a, &items)?;
            a.mk_exists(1, ts, conj, 20)
        }
        VmBlockTerm::Return { val } => {
            let &val_t = node_terms.get(*val).ok_or(HolError::InvalidHolb("wasm step refl: bad return node"))?;
            let mut items = Vec::with_capacity(10 + lift.globals.len());
            items.push(refl_app1(a, CONST_VM_DONE, run_s));
            items.push(refl_app1(a, CONST_VM_RET_OK, run_s));
            let rv = refl_app1(a, CONST_VM_RET_VAL, run_s);
            items.push(a.mk_eq_typed(tu32, rv, val_t));
            items.push(refl_app2(a, CONST_VM_FUEL_LT, run_s, vs));
            let mlr = refl_app1(a, CONST_VM_MEM_LEN, run_s);
            items.push(a.mk_eq_typed(tu32, mlr, mem_len_t));
            let flr = refl_app1(a, CONST_VM_FUEL, run_s);
            items.push(a.mk_eq_typed(tu64, flr, rem_fuel));
            for (g, &nid) in lift.globals.iter().enumerate() {
                let gt = a.intern_term(TermKind::U32Lit(g as u32));
                let gg = refl_app2(a, CONST_VM_GLOBAL, run_s, gt);
                let &nt = node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad global node"))?;
                items.push(a.mk_eq_typed(tu32, gg, nt));
            }
            push_mem_clauses(a, &mut items, run_s, vs, lift.mem_write, &node_terms)?;
            refl_and_all(a, &items)?
        }
        VmBlockTerm::Call { callee_idx, callee_extra_locals, args, post } => {
            let s_cal = a.mk_fvar(2, ts);
            let r_cal = refl_app2(a, CONST_VM_RUN, h_lit, s_cal);
            let zero_u32 = a.intern_term(TermKind::U32Lit(0));
            let one_u32 = a.intern_term(TermKind::U32Lit(1));
            let one_u64 = a.intern_term(TermKind::U64Lit(1));

            let mut items = Vec::with_capacity(
                16 + args.len() + (*callee_extra_locals as usize) + lift.globals.len(),
            );
            items.push(refl_app2(a, CONST_VM_FUEL_LT, s_cal, vs));
            let d_cal = refl_app1(a, CONST_VM_DONE, s_cal);
            items.push(a.mk_not(d_cal));
            let f_cal = refl_app1(a, CONST_VM_FUNC, s_cal);
            let cf_t = a.intern_term(TermKind::U32Lit(*callee_idx));
            items.push(a.mk_eq_typed(tu32, f_cal, cf_t));
            let pc_cal = refl_app1(a, CONST_VM_PC, s_cal);
            items.push(a.mk_eq_typed(tu32, pc_cal, zero_u32));
            let ml_cal = refl_app1(a, CONST_VM_MEM_LEN, s_cal);
            items.push(a.mk_eq_typed(tu32, ml_cal, mem_len_t));
            let cd_cal = refl_app1(a, CONST_VM_CALL_DEPTH, s_cal);
            let cd_p1 = refl_step(a, BlockAluOp::I32Add, cd_s, one_u32);
            items.push(a.mk_eq_typed(tu32, cd_cal, cd_p1));
            let fl_cal = refl_app1(a, CONST_VM_FUEL, s_cal);
            items.push(a.mk_eq_typed(tu64, fl_cal, rem_fuel));

            for (i, &nid) in args.iter().enumerate() {
                let it = a.intern_term(TermKind::U32Lit(i as u32));
                let li = refl_app2(a, CONST_VM_LOCAL, s_cal, it);
                let &nt = node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad call arg"))?;
                items.push(a.mk_eq_typed(tu32, li, nt));
            }
            for j in 0..*callee_extra_locals {
                let it = a.intern_term(TermKind::U32Lit((args.len() as u32).saturating_add(j)));
                let li = refl_app2(a, CONST_VM_LOCAL, s_cal, it);
                items.push(a.mk_eq_typed(tu32, li, zero_u32));
            }
            for (g, &nid) in lift.globals.iter().enumerate() {
                let gt = a.intern_term(TermKind::U32Lit(g as u32));
                let gg = refl_app2(a, CONST_VM_GLOBAL, s_cal, gt);
                let &nt = node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad global node"))?;
                items.push(a.mk_eq_typed(tu32, gg, nt));
            }
            push_mem_clauses(a, &mut items, s_cal, vs, None, &node_terms)?;

            // Callee outcomes
            let cal_ok = refl_app1(a, CONST_VM_RET_OK, r_cal);
            let n_cal_ok = a.mk_not(cal_ok);
            items.push(a.mk_imp(n_cal_ok, trap_concl));

            let cal_fuel = refl_app1(a, CONST_VM_FUEL, r_cal);
            let post_fuel_ok = refl_app2(a, CONST_U64_LE, one_u64, cal_fuel);
            let n_post_fuel_ok = a.mk_not(post_fuel_ok);
            let cal_ok_no_fuel = a.mk_and(cal_ok, n_post_fuel_ok);
            items.push(a.mk_imp(cal_ok_no_fuel, trap_concl));

            let cal_ok_with_fuel = a.mk_and(cal_ok, post_fuel_ok);
            let cal_val = refl_app1(a, CONST_VM_RET_VAL, r_cal);
            let rem_after = refl_app2(a, CONST_U64_SUB, cal_fuel, one_u64);
            let vg = a.mk_fvar(11, tu32);
            let va = a.mk_fvar(10, tu32);

            let after_call = match post {
                CallPost::LocalSet { dst, next_pc } => {
                    let s1 = a.mk_fvar(1, ts);
                    let run_s1 = refl_app2(a, CONST_VM_RUN, h_lit, s1);
                    let mut pitems = Vec::with_capacity(14 + lift.locals.len());
                    pitems.push(a.mk_eq_typed(ts, run_s, run_s1));
                    pitems.push(refl_app2(a, CONST_VM_FUEL_LT, s1, vs));
                    let d1 = refl_app1(a, CONST_VM_DONE, s1);
                    pitems.push(a.mk_not(d1));
                    let f1 = refl_app1(a, CONST_VM_FUNC, s1);
                    pitems.push(a.mk_eq_typed(tu32, f1, func_t));
                    let pc1 = refl_app1(a, CONST_VM_PC, s1);
                    let npc_t = a.intern_term(TermKind::U32Lit(*next_pc));
                    pitems.push(a.mk_eq_typed(tu32, pc1, npc_t));
                    let ml1 = refl_app1(a, CONST_VM_MEM_LEN, s1);
                    pitems.push(a.mk_eq_typed(tu32, ml1, mem_len_t));
                    let cd1 = refl_app1(a, CONST_VM_CALL_DEPTH, s1);
                    pitems.push(a.mk_eq_typed(tu32, cd1, cd_s));
                    let fl1 = refl_app1(a, CONST_VM_FUEL, s1);
                    pitems.push(a.mk_eq_typed(tu64, fl1, rem_after));
                    for (i, &nid) in lift.locals.iter().enumerate() {
                        let it = a.intern_term(TermKind::U32Lit(i as u32));
                        let li = refl_app2(a, CONST_VM_LOCAL, s1, it);
                        let val_i = if i as u32 == *dst {
                            cal_val
                        } else {
                            *node_terms.get(nid).ok_or(HolError::InvalidHolb("wasm step refl: bad local node"))?
                        };
                        pitems.push(a.mk_eq_typed(tu32, li, val_i));
                    }
                    let g_s1 = refl_app2(a, CONST_VM_GLOBAL, s1, vg);
                    let g_rc = refl_app2(a, CONST_VM_GLOBAL, r_cal, vg);
                    let eq_g = a.mk_eq_typed(tu32, g_s1, g_rc);
                    pitems.push(a.mk_forall(11, tu32, eq_g));
                    let m8_s1 = refl_app2(a, CONST_VM_MEM8, s1, va);
                    let m8_rc = refl_app2(a, CONST_VM_MEM8, r_cal, va);
                    let eq_m8 = a.mk_eq_typed(tu32, m8_s1, m8_rc);
                    pitems.push(a.mk_forall(10, tu32, eq_m8));
                    let m32_s1 = refl_app2(a, CONST_VM_MEM32, s1, va);
                    let m32_rc = refl_app2(a, CONST_VM_MEM32, r_cal, va);
                    let eq_m32 = a.mk_eq_typed(tu32, m32_s1, m32_rc);
                    pitems.push(a.mk_forall(10, tu32, eq_m32));
                    let pconj = refl_and_all(a, &pitems)?;
                    a.mk_exists(1, ts, pconj, 20)
                }
                CallPost::Return => {
                    let mut pitems = Vec::with_capacity(10);
                    pitems.push(refl_app1(a, CONST_VM_DONE, run_s));
                    pitems.push(refl_app1(a, CONST_VM_RET_OK, run_s));
                    let rv = refl_app1(a, CONST_VM_RET_VAL, run_s);
                    pitems.push(a.mk_eq_typed(tu32, rv, cal_val));
                    pitems.push(refl_app2(a, CONST_VM_FUEL_LT, run_s, vs));
                    let mlr = refl_app1(a, CONST_VM_MEM_LEN, run_s);
                    pitems.push(a.mk_eq_typed(tu32, mlr, mem_len_t));
                    let flr = refl_app1(a, CONST_VM_FUEL, run_s);
                    pitems.push(a.mk_eq_typed(tu64, flr, rem_after));
                    let g_r = refl_app2(a, CONST_VM_GLOBAL, run_s, vg);
                    let g_rc = refl_app2(a, CONST_VM_GLOBAL, r_cal, vg);
                    let eq_g = a.mk_eq_typed(tu32, g_r, g_rc);
                    pitems.push(a.mk_forall(11, tu32, eq_g));
                    let m8_r = refl_app2(a, CONST_VM_MEM8, run_s, va);
                    let m8_rc = refl_app2(a, CONST_VM_MEM8, r_cal, va);
                    let eq_m8 = a.mk_eq_typed(tu32, m8_r, m8_rc);
                    pitems.push(a.mk_forall(10, tu32, eq_m8));
                    let m32_r = refl_app2(a, CONST_VM_MEM32, run_s, va);
                    let m32_rc = refl_app2(a, CONST_VM_MEM32, r_cal, va);
                    let eq_m32 = a.mk_eq_typed(tu32, m32_r, m32_rc);
                    pitems.push(a.mk_forall(10, tu32, eq_m32));
                    refl_and_all(a, &pitems)?
                }
            };
            items.push(a.mk_imp(cal_ok_with_fuel, after_call));
            let conj = refl_and_all(a, &items)?;
            a.mk_exists(2, ts, conj, 21)
        }
    };

    let ok_branch = a.mk_imp(guards_ok, post_ok);
    let n_guards = a.mk_not(guards_ok);
    let fail_branch = a.mk_imp(n_guards, trap_concl);
    let both = a.mk_and(ok_branch, fail_branch);
    let imp = a.mk_imp(pre, both);
    let concl = a.mk_forall(0, ts, imp);
    if a.terms.depth(concl) > MAX_AST_DEPTH {
        return Err(HolError::InvalidHolb("wasm step refl: block ast depth exceeded"));
    }
    Ok(concl)
}
