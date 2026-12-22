//! Pure `0x07` `EvictableOriginStorage` browser storage theory
//! (`archive/theories/src/origin_storage.rs`, ID block `0x3032_xxxx`).
//!
//! Models browser origin storage (OPFS `FileSystemSyncAccessHandle.flush()` /
//! IndexedDB `durability: "strict"`) with non-deterministic `OriginEvict`
//! transitions (browser LRU, Safari ITP, quota pressure, user site-data clear)
//! that wipe local origin storage cleanly between sessions even when
//! `navigator.storage.persist()` (`persisted_hint = true`) was granted, while
//! preserving remote-acknowledged state (`RemoteCommitAck`).
//!
//! Every type is constructed via witnessed `DefType`, every operation via
//! conservative `DefConst`, and every theorem replays cleanly in `Core` and
//! `SeedCore` (`holw-seed`) under `used_axioms <= 0x07` with empty hypotheses
//! and zero panicking constructs in non-test code.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_imp, mk_c_true};

use crate::bv::{admit_bv_theory, register_bv_sigs, ty_bv8, BvTheoryHashes};
use crate::godel_switch::{mk_none, mk_opt_case, mk_some, ty_option, C_OPT_CASE};
use crate::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_false, mk_c_forall, mk_c_not, mk_c_or, mk_lam,
    mk_lam_many, TheoryArena, C_COND,
};
use crate::nat_list::ty_list;
use crate::proof_combinators::{
    admit_def_const_safe, admit_enum_def_type, admit_factored_thm, admit_record_def_type,
    admit_unfold_safe, ty_fun_many, CombError, CombProof, EnumDefTypeHashes,
    ProofCombinatorHashes, RecordDefTypeHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3032_0000..=0x3032_FFFF`)
// ============================================================================

pub const _ORIGIN_STORAGE_ID_RANGE: (u32, u32) = (0x3032_0000, 0x3032_FFFF);

// OriginState record: (origin_kv, persisted_hint, evicted, remote_acked_kv)
pub const TY_ORIGIN_STATE: u32 = 0x3032_0001;
pub const C_ABS_ORIGIN_STATE: u32 = 0x3032_0002;
pub const C_REP_ORIGIN_STATE: u32 = 0x3032_0003;
pub const C_MK_ORIGIN_STATE: u32 = 0x3032_0004;
pub const C_ORIGIN_KV: u32 = 0x3032_0005;
pub const C_ORIGIN_PERSISTED_HINT: u32 = 0x3032_0006;
pub const C_ORIGIN_EVICTED: u32 = 0x3032_0007;
pub const C_ORIGIN_REMOTE_ACKED_KV: u32 = 0x3032_0008;

// OriginCrashKind enum: OriginReload | OriginEvict
pub const TY_ORIGIN_CRASH_KIND: u32 = 0x3032_0010;
pub const C_IS_ORIGIN_CRASH_REP: u32 = 0x3032_0011;
pub const C_ABS_ORIGIN_CRASH: u32 = 0x3032_0012;
pub const C_REP_ORIGIN_CRASH: u32 = 0x3032_0013;
pub const C_ORIGIN_RELOAD: u32 = 0x3032_0014;
pub const C_ORIGIN_EVICT: u32 = 0x3032_0015;

// Origin storage transitions & remote acknowledgment
pub const C_ORIGIN_EMPTY_KV: u32 = 0x3032_0020;
pub const C_ORIGIN_KV_SET: u32 = 0x3032_0021;
pub const C_ORIGIN_PUT_FLUSH: u32 = 0x3032_0022;
pub const C_ORIGIN_SET_PERSISTED: u32 = 0x3032_0023;
pub const C_ORIGIN_GET: u32 = 0x3032_0024;
pub const C_REMOTE_COMMIT_ACK: u32 = 0x3032_0025;
pub const C_ORIGIN_READ_WITH_REMOTE: u32 = 0x3032_0026;
pub const C_ORIGIN_CRASH_STEP: u32 = 0x3032_0027;
pub const C_ORIGIN_CRASH: u32 = 0x3032_0028;

// Durability contracts
pub const C_ORIGIN_DURABLE_ON_ACK: u32 = 0x3032_0030;
pub const C_BROWSER_LOCAL_ONLY: u32 = 0x3032_0031;
pub const C_SURVIVES_TAB_RELOAD: u32 = 0x3032_0032;

/// All `0x3032_xxxx` constant & type IDs defined by `origin_storage.rs`.
pub const ALL_ORIGIN_STORAGE_IDS: &[u32] = &[
    TY_ORIGIN_STATE,
    C_ABS_ORIGIN_STATE,
    C_REP_ORIGIN_STATE,
    C_MK_ORIGIN_STATE,
    C_ORIGIN_KV,
    C_ORIGIN_PERSISTED_HINT,
    C_ORIGIN_EVICTED,
    C_ORIGIN_REMOTE_ACKED_KV,
    TY_ORIGIN_CRASH_KIND,
    C_IS_ORIGIN_CRASH_REP,
    C_ABS_ORIGIN_CRASH,
    C_REP_ORIGIN_CRASH,
    C_ORIGIN_RELOAD,
    C_ORIGIN_EVICT,
    C_ORIGIN_EMPTY_KV,
    C_ORIGIN_KV_SET,
    C_ORIGIN_PUT_FLUSH,
    C_ORIGIN_SET_PERSISTED,
    C_ORIGIN_GET,
    C_REMOTE_COMMIT_ACK,
    C_ORIGIN_READ_WITH_REMOTE,
    C_ORIGIN_CRASH_STEP,
    C_ORIGIN_CRASH,
    C_ORIGIN_DURABLE_ON_ACK,
    C_BROWSER_LOCAL_ONLY,
    C_SURVIVES_TAB_RELOAD,
];

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OriginStorageHashes {
    pub bv: BvTheoryHashes,
    pub origin_state_rec: RecordDefTypeHashes,
    pub crash_kind_enum: EnumDefTypeHashes,

    // Conservative definitions & unfold equations
    pub empty_kv_def: Hash,
    pub empty_kv_unfold: Hash,
    pub kv_set_def: Hash,
    pub kv_set_unfold: Hash,
    pub put_flush_def: Hash,
    pub put_flush_unfold: Hash,
    pub set_persisted_def: Hash,
    pub set_persisted_unfold: Hash,
    pub origin_get_def: Hash,
    pub origin_get_unfold: Hash,
    pub remote_commit_ack_def: Hash,
    pub remote_commit_ack_unfold: Hash,
    pub read_with_remote_def: Hash,
    pub read_with_remote_unfold: Hash,
    pub crash_step_def: Hash,
    pub crash_step_unfold: Hash,
    pub crash_rel_def: Hash,
    pub crash_rel_unfold: Hash,
    pub durable_on_ack_def: Hash,
    pub durable_on_ack_unfold: Hash,
    pub browser_local_only_def: Hash,
    pub browser_local_only_unfold: Hash,
    pub survives_tab_reload_def: Hash,
    pub survives_tab_reload_unfold: Hash,

    // Operational transition lemmas
    pub kv_set_same: Hash,
    pub kv_set_other: Hash,
    pub crash_reload_eq: Hash,
    pub crash_evict_eq: Hash,
    pub evict_wipes_kv: Hash,
    pub evict_sets_evicted: Hash,
    pub evict_preserves_remote_ack: Hash,
    pub put_flush_get_same: Hash,
    pub put_flush_evicted_false: Hash,

    // Main PR-60 §2.3 theorems
    pub evictable_origin_cannot_satisfy_durable_on_ack: Hash,
    pub evictable_origin_persisted_hint_cannot_satisfy_durable_on_ack: Hash,
    pub evictable_origin_with_remote_ack_durable: Hash,
    pub browser_local_only_contract_allows_eviction: Hash,
    pub origin_put_flush_survives_tab_reload: Hash,
    pub durable_on_ack_implies_browser_local_only: Hash,
}

impl OriginStorageHashes {
    /// Returns every distinct `0x07` theorem hash admitted by `origin_storage.rs`.
    pub fn origin_storage_theorem_hashes(&self) -> Vec<Hash> {
        let mut out = Vec::new();
        let mut push = |h: Hash| {
            if !out.contains(&h) {
                out.push(h);
            }
        };
        let push_bij = |push: &mut dyn FnMut(Hash), b: &crate::logic::TypeBijectionHashes| {
            for h in [
                b.abs_rep_fn,
                b.rep_abs_fn,
                b.abs_rep,
                b.rep_abs,
                b.rep_prop,
                b.rep_inj,
            ] {
                push(h);
            }
        };

        push_bij(&mut push, &self.origin_state_rec.bij);
        push(self.origin_state_rec.mk_def);
        push(self.origin_state_rec.mk_unfold);
        for &h in &self.origin_state_rec.proj_defs {
            push(h);
        }
        for &h in &self.origin_state_rec.proj_unfolds {
            push(h);
        }
        for &h in &self.origin_state_rec.proj_mk {
            push(h);
        }
        push(self.origin_state_rec.surj);
        push(self.origin_state_rec.inj);

        push(self.crash_kind_enum.is_rep_def);
        push(self.crash_kind_enum.is_rep_unfold);
        push_bij(&mut push, &self.crash_kind_enum.bij);
        for &h in &self.crash_kind_enum.ctor_defs {
            push(h);
        }
        for &h in &self.crash_kind_enum.rep_ctors {
            push(h);
        }
        for &(_, _, h) in &self.crash_kind_enum.pairwise_neq {
            push(h);
        }
        push(self.crash_kind_enum.exhaustiveness);

        for h in [
            self.empty_kv_def,
            self.empty_kv_unfold,
            self.kv_set_def,
            self.kv_set_unfold,
            self.put_flush_def,
            self.put_flush_unfold,
            self.set_persisted_def,
            self.set_persisted_unfold,
            self.origin_get_def,
            self.origin_get_unfold,
            self.remote_commit_ack_def,
            self.remote_commit_ack_unfold,
            self.read_with_remote_def,
            self.read_with_remote_unfold,
            self.crash_step_def,
            self.crash_step_unfold,
            self.crash_rel_def,
            self.crash_rel_unfold,
            self.durable_on_ack_def,
            self.durable_on_ack_unfold,
            self.browser_local_only_def,
            self.browser_local_only_unfold,
            self.survives_tab_reload_def,
            self.survives_tab_reload_unfold,
            self.kv_set_same,
            self.kv_set_other,
            self.crash_reload_eq,
            self.crash_evict_eq,
            self.evict_wipes_kv,
            self.evict_sets_evicted,
            self.evict_preserves_remote_ack,
            self.put_flush_get_same,
            self.put_flush_evicted_false,
            self.evictable_origin_cannot_satisfy_durable_on_ack,
            self.evictable_origin_persisted_hint_cannot_satisfy_durable_on_ack,
            self.evictable_origin_with_remote_ack_durable,
            self.browser_local_only_contract_allows_eviction,
            self.origin_put_flush_survives_tab_reload,
            self.durable_on_ack_implies_browser_local_only,
        ] {
            push(h);
        }
        out
    }
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_bytes(a: &mut HolArena) -> TypeId {
    let b8 = ty_bv8(a);
    ty_list(a, b8)
}

pub fn ty_kv_map(a: &mut HolArena) -> TypeId {
    let bytes = ty_bytes(a);
    let opt_bytes = ty_option(a, bytes);
    a.ty_fun(bytes, opt_bytes)
}

pub fn ty_origin_state(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_ORIGIN_STATE, Vec::new())
}

pub fn ty_origin_crash_kind(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_ORIGIN_CRASH_KIND, Vec::new())
}

pub fn mk_origin_state(
    a: &mut HolArena,
    kv: TermId,
    persisted: TermId,
    evicted: TermId,
    remote: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_ORIGIN_STATE);
    mk_app_many(a, c, &[kv, persisted, evicted, remote])
}

pub fn mk_origin_kv(a: &mut HolArena, st: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_KV);
    a.mk_app(c, st)
}

pub fn mk_origin_persisted_hint(a: &mut HolArena, st: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_PERSISTED_HINT);
    a.mk_app(c, st)
}

pub fn mk_origin_evicted(a: &mut HolArena, st: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_EVICTED);
    a.mk_app(c, st)
}

pub fn mk_origin_remote_acked_kv(a: &mut HolArena, st: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_REMOTE_ACKED_KV);
    a.mk_app(c, st)
}

pub fn mk_origin_reload(a: &mut HolArena) -> TermId {
    a.mk_const0(C_ORIGIN_RELOAD)
}

pub fn mk_origin_evict(a: &mut HolArena) -> TermId {
    a.mk_const0(C_ORIGIN_EVICT)
}

pub fn mk_origin_empty_kv(a: &mut HolArena) -> TermId {
    a.mk_const0(C_ORIGIN_EMPTY_KV)
}

pub fn mk_origin_kv_set(a: &mut HolArena, m: TermId, k: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_KV_SET);
    mk_app3(a, c, m, k, v)
}

pub fn mk_origin_put_flush(a: &mut HolArena, st: TermId, k: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_PUT_FLUSH);
    mk_app3(a, c, st, k, v)
}

pub fn mk_origin_set_persisted(a: &mut HolArena, st: TermId, flag: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_SET_PERSISTED);
    mk_app2(a, c, st, flag)
}

pub fn mk_origin_get(a: &mut HolArena, st: TermId, k: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_GET);
    mk_app2(a, c, st, k)
}

pub fn mk_remote_commit_ack(a: &mut HolArena, st: TermId, k: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_REMOTE_COMMIT_ACK);
    mk_app3(a, c, st, k, v)
}

pub fn mk_origin_read_with_remote(a: &mut HolArena, st: TermId, k: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_READ_WITH_REMOTE);
    mk_app2(a, c, st, k)
}

pub fn mk_origin_crash_step(a: &mut HolArena, st: TermId, kind: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_CRASH_STEP);
    mk_app2(a, c, st, kind)
}

pub fn mk_origin_crash(a: &mut HolArena, st: TermId, st_next: TermId) -> TermId {
    let c = a.mk_const0(C_ORIGIN_CRASH);
    mk_app2(a, c, st, st_next)
}

pub fn mk_origin_durable_on_ack(
    a: &mut HolArena,
    st: TermId,
    read_fn: TermId,
    k: TermId,
    v: TermId,
) -> TermId {
    let c = a.mk_const0(C_ORIGIN_DURABLE_ON_ACK);
    mk_app_many(a, c, &[st, read_fn, k, v])
}

pub fn mk_browser_local_only(
    a: &mut HolArena,
    st: TermId,
    read_fn: TermId,
    k: TermId,
    v: TermId,
) -> TermId {
    let c = a.mk_const0(C_BROWSER_LOCAL_ONLY);
    mk_app_many(a, c, &[st, read_fn, k, v])
}

pub fn mk_survives_tab_reload(
    a: &mut HolArena,
    st: TermId,
    read_fn: TermId,
    k: TermId,
    v: TermId,
) -> TermId {
    let c = a.mk_const0(C_SURVIVES_TAB_RELOAD);
    mk_app_many(a, c, &[st, read_fn, k, v])
}

pub fn register_origin_storage_sigs(a: &mut TheoryArena) {
    register_bv_sigs(a);
    let b = a.ty_bool();
    let nat = crate::nat_list::ty_nat(a);
    let bytes = ty_bytes(a);
    let opt_bytes = ty_option(a, bytes);
    let kv = ty_kv_map(a);

    let rep_ty = {
        let p3 = crate::logic::ty_pair(a, b, kv);
        let p2 = crate::logic::ty_pair(a, b, p3);
        crate::logic::ty_pair(a, kv, p2)
    };
    a.type_arities.entry(TY_ORIGIN_STATE).or_insert(0);
    let sty = ty_origin_state(a);
    let abs_ty = a.ty_fun(rep_ty, sty);
    let rep_fn_ty = a.ty_fun(sty, rep_ty);
    let mk_ty = ty_fun_many(a, &[kv, b, b, kv], sty);
    let kv_proj_ty = a.ty_fun(sty, kv);
    let b_proj_ty = a.ty_fun(sty, b);

    a.consts
        .entry(C_ABS_ORIGIN_STATE)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
    a.consts
        .entry(C_REP_ORIGIN_STATE)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_fn_ty });
    a.consts
        .entry(C_MK_ORIGIN_STATE)
        .or_insert(ConstSig { ty_arity: 0, ty: mk_ty });
    a.consts
        .entry(C_ORIGIN_KV)
        .or_insert(ConstSig { ty_arity: 0, ty: kv_proj_ty });
    a.consts
        .entry(C_ORIGIN_PERSISTED_HINT)
        .or_insert(ConstSig { ty_arity: 0, ty: b_proj_ty });
    a.consts
        .entry(C_ORIGIN_EVICTED)
        .or_insert(ConstSig { ty_arity: 0, ty: b_proj_ty });
    a.consts
        .entry(C_ORIGIN_REMOTE_ACKED_KV)
        .or_insert(ConstSig { ty_arity: 0, ty: kv_proj_ty });

    a.type_arities.entry(TY_ORIGIN_CRASH_KIND).or_insert(0);
    let cty = ty_origin_crash_kind(a);
    let is_c_ty = a.ty_fun(nat, b);
    let abs_c_ty = a.ty_fun(nat, cty);
    let rep_c_ty = a.ty_fun(cty, nat);
    a.consts
        .entry(C_IS_ORIGIN_CRASH_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: is_c_ty });
    a.consts
        .entry(C_ABS_ORIGIN_CRASH)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_c_ty });
    a.consts
        .entry(C_REP_ORIGIN_CRASH)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_c_ty });
    a.consts
        .entry(C_ORIGIN_RELOAD)
        .or_insert(ConstSig { ty_arity: 0, ty: cty });
    a.consts
        .entry(C_ORIGIN_EVICT)
        .or_insert(ConstSig { ty_arity: 0, ty: cty });

    let kv_set_ty = ty_fun_many(a, &[kv, bytes, bytes], kv);
    let put_flush_ty = ty_fun_many(a, &[sty, bytes, bytes], sty);
    let set_pers_ty = ty_fun_many(a, &[sty, b], sty);
    let read_fn_ty = ty_fun_many(a, &[sty, bytes], opt_bytes);
    let crash_step_ty = ty_fun_many(a, &[sty, cty], sty);
    let crash_rel_ty = ty_fun_many(a, &[sty, sty], b);
    let contract_ty = ty_fun_many(a, &[sty, read_fn_ty, bytes, bytes], b);

    a.consts
        .entry(C_ORIGIN_EMPTY_KV)
        .or_insert(ConstSig { ty_arity: 0, ty: kv });
    a.consts
        .entry(C_ORIGIN_KV_SET)
        .or_insert(ConstSig { ty_arity: 0, ty: kv_set_ty });
    a.consts
        .entry(C_ORIGIN_PUT_FLUSH)
        .or_insert(ConstSig { ty_arity: 0, ty: put_flush_ty });
    a.consts
        .entry(C_ORIGIN_SET_PERSISTED)
        .or_insert(ConstSig { ty_arity: 0, ty: set_pers_ty });
    a.consts
        .entry(C_ORIGIN_GET)
        .or_insert(ConstSig { ty_arity: 0, ty: read_fn_ty });
    a.consts
        .entry(C_REMOTE_COMMIT_ACK)
        .or_insert(ConstSig { ty_arity: 0, ty: put_flush_ty });
    a.consts
        .entry(C_ORIGIN_READ_WITH_REMOTE)
        .or_insert(ConstSig { ty_arity: 0, ty: read_fn_ty });
    a.consts
        .entry(C_ORIGIN_CRASH_STEP)
        .or_insert(ConstSig { ty_arity: 0, ty: crash_step_ty });
    a.consts
        .entry(C_ORIGIN_CRASH)
        .or_insert(ConstSig { ty_arity: 0, ty: crash_rel_ty });
    a.consts
        .entry(C_ORIGIN_DURABLE_ON_ACK)
        .or_insert(ConstSig { ty_arity: 0, ty: contract_ty });
    a.consts
        .entry(C_BROWSER_LOCAL_ONLY)
        .or_insert(ConstSig { ty_arity: 0, ty: contract_ty });
    a.consts
        .entry(C_SURVIVES_TAB_RELOAD)
        .or_insert(ConstSig { ty_arity: 0, ty: contract_ty });
}

// ============================================================================
// Internal Proof Helpers
// ============================================================================

fn use_origin_proj_mk(
    cp: &mut CombProof<'_>,
    rec: &RecordDefTypeHashes,
    idx: usize,
    kv_arg: TermId,
    pers_arg: TermId,
    evict_arg: TermId,
    rem_arg: TermId,
) -> Result<crate::logic::Step, CombError> {
    let b = cp.arena().ty_bool();
    let kv = ty_kv_map(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, kv);
    let v1 = cp.arena_mut().mk_fvar(1, b);
    let v2 = cp.arena_mut().mk_fvar(2, b);
    let v3 = cp.arena_mut().mk_fvar(3, kv);
    let mk_v = mk_origin_state(cp.arena_mut(), v0, v1, v2, v3);
    let (proj_tm, field_ty, rhs_v) = match idx {
        0 => (mk_origin_kv(cp.arena_mut(), mk_v), kv, v0),
        1 => (mk_origin_persisted_hint(cp.arena_mut(), mk_v), b, v1),
        2 => (mk_origin_evicted(cp.arena_mut(), mk_v), b, v2),
        3 => (mk_origin_remote_acked_kv(cp.arena_mut(), mk_v), kv, v3),
        _ => return Err(CombError::Rule("origin_state projection index out of range")),
    };
    let schema = cp.arena_mut().mk_eq_typed(field_ty, proj_tm, rhs_v);
    let hash = *rec
        .proj_mk
        .get(idx)
        .ok_or(CombError::Rule("missing origin_state proj_mk hash"))?;
    cp.use_lemma(
        hash,
        schema,
        vec![],
        vec![(0, kv, kv_arg), (1, b, pers_arg), (2, b, evict_arg), (3, kv, rem_arg)],
    )
}

fn use_opt_case_none(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    on_none: TermId,
    on_some: TermId,
) -> Result<crate::logic::Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f01 = cp.arena_mut().ty_fun(tv0, tv1);
    let vn = cp.arena_mut().mk_fvar(0, tv1);
    let vs = cp.arena_mut().mk_fvar(1, f01);
    let none0 = mk_none(cp.arena_mut(), tv0);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, none0, vn, vs);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, vn);
    let f_ty = cp.arena_mut().ty_fun(elem_ty, res_ty);
    cp.use_lemma(
        pc.na.opt_case_none,
        schema,
        vec![(0, elem_ty), (1, res_ty)],
        vec![(0, res_ty, on_none), (1, f_ty, on_some)],
    )
}

fn use_opt_case_some(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    x: TermId,
    on_none: TermId,
    on_some: TermId,
) -> Result<crate::logic::Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f01 = cp.arena_mut().ty_fun(tv0, tv1);
    let vx = cp.arena_mut().mk_fvar(0, tv0);
    let vn = cp.arena_mut().mk_fvar(1, tv1);
    let vs = cp.arena_mut().mk_fvar(2, f01);
    let sx = mk_some(cp.arena_mut(), tv0, vx);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, sx, vn, vs);
    let rhs = cp.arena_mut().mk_app(vs, vx);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    let f_ty = cp.arena_mut().ty_fun(elem_ty, res_ty);
    cp.use_lemma(
        pc.na.opt_case_some,
        schema,
        vec![(0, elem_ty), (1, res_ty)],
        vec![(0, elem_ty, x), (1, res_ty, on_none), (2, f_ty, on_some)],
    )
}

fn use_opt_some_neq_none(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem_ty: TypeId,
    x: TermId,
) -> Result<crate::logic::Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let vx = cp.arena_mut().mk_fvar(0, tv0);
    let sx = mk_some(cp.arena_mut(), tv0, vx);
    let none0 = mk_none(cp.arena_mut(), tv0);
    let eq = cp.arena_mut().mk_eq_typed(o0, sx, none0);
    let schema = mk_c_not(cp.arena_mut(), eq);
    cp.use_lemma(
        pc.opt_some_neq_none,
        schema,
        vec![(0, elem_ty)],
        vec![(0, elem_ty, x)],
    )
}

// ============================================================================
// Main Admission Entry Point
// ============================================================================

/// Admits the complete pure `0x07` `EvictableOriginStorage` browser storage
/// theory (`0x3032_xxxx`) and all eviction / remote-ack / browser-local-only
/// theorems.
pub fn admit_origin_storage_theory(core: &mut Core) -> Result<OriginStorageHashes, CombError> {
    let bv = admit_bv_theory(core)?;
    admit_origin_storage_theory_with_bv(core, bv)
}

pub fn admit_origin_storage_theory_with_bv(
    core: &mut Core,
    bv: BvTheoryHashes,
) -> Result<OriginStorageHashes, CombError> {
    let pc = bv.pc;
    let l = pc.na.nl.logic;

    // 1. Witnessed 4-field record DefType: OriginState
    let origin_state_rec = admit_record_def_type(
        core,
        &l,
        TY_ORIGIN_STATE,
        C_ABS_ORIGIN_STATE,
        C_REP_ORIGIN_STATE,
        C_MK_ORIGIN_STATE,
        &[
            C_ORIGIN_KV,
            C_ORIGIN_PERSISTED_HINT,
            C_ORIGIN_EVICTED,
            C_ORIGIN_REMOTE_ACKED_KV,
        ],
        register_bv_sigs,
        |a| {
            let b = a.ty_bool();
            let kv = ty_kv_map(a);
            vec![kv, b, b, kv]
        },
    )?;

    // 2. Witnessed 2-variant enum DefType: OriginCrashKind = OriginReload | OriginEvict
    let crash_kind_enum = admit_enum_def_type(
        core,
        &pc,
        TY_ORIGIN_CRASH_KIND,
        C_IS_ORIGIN_CRASH_REP,
        C_ABS_ORIGIN_CRASH,
        C_REP_ORIGIN_CRASH,
        &[C_ORIGIN_RELOAD, C_ORIGIN_EVICT],
        register_bv_sigs,
    )?;

    // Extract `~(OriginReload = OriginEvict)` hash from `crash_kind_enum.pairwise_neq`
    let reload_neq_evict_hash = crash_kind_enum
        .pairwise_neq
        .iter()
        .find(|&&(i, j, _)| i == 0 && j == 1)
        .map(|&(_, _, h)| h)
        .ok_or(CombError::Rule("missing OriginReload != OriginEvict theorem"))?;

    // 3. Conservative Definitions
    let mk_empty_kv_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let bytes = ty_bytes(a);
        let n = mk_none(a, bytes);
        Ok(mk_lam(a, 0, bytes, n))
    };
    let empty_kv_def = admit_def_const_safe(
        core,
        C_ORIGIN_EMPTY_KV,
        0,
        register_origin_storage_sigs,
        mk_empty_kv_rhs,
    )?;
    let empty_kv_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_EMPTY_KV,
        0,
        empty_kv_def,
        register_origin_storage_sigs,
        mk_empty_kv_rhs,
        |a| {
            let bytes = ty_bytes(a);
            vec![(0, bytes)]
        },
    )?;

    let mk_kv_set_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let bytes = ty_bytes(a);
        let opt_bytes = ty_option(a, bytes);
        let kv = ty_kv_map(a);
        let vm = a.mk_fvar(0, kv);
        let vk = a.mk_fvar(1, bytes);
        let vv = a.mk_fvar(2, bytes);
        let vq = a.mk_fvar(3, bytes);
        let eq_qk = a.mk_eq_typed(bytes, vq, vk);
        let sv = mk_some(a, bytes, vv);
        let mq = a.mk_app(vm, vq);
        let body = mk_c_cond(a, opt_bytes, eq_qk, sv, mq);
        Ok(mk_lam_many(
            a,
            &[(0, kv), (1, bytes), (2, bytes), (3, bytes)],
            body,
        ))
    };
    let kv_set_def = admit_def_const_safe(
        core,
        C_ORIGIN_KV_SET,
        0,
        register_origin_storage_sigs,
        mk_kv_set_rhs,
    )?;
    let kv_set_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_KV_SET,
        0,
        kv_set_def,
        register_origin_storage_sigs,
        mk_kv_set_rhs,
        |a| {
            let bytes = ty_bytes(a);
            let kv = ty_kv_map(a);
            vec![(0, kv), (1, bytes), (2, bytes), (3, bytes)]
        },
    )?;

    let mk_put_flush_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let bytes = ty_bytes(a);
        let vst = a.mk_fvar(0, sty);
        let vk = a.mk_fvar(1, bytes);
        let vv = a.mk_fvar(2, bytes);
        let cur_kv = mk_origin_kv(a, vst);
        let new_kv = mk_origin_kv_set(a, cur_kv, vk, vv);
        let pers = mk_origin_persisted_hint(a, vst);
        let cf = mk_c_false(a);
        let rem = mk_origin_remote_acked_kv(a, vst);
        let body = mk_origin_state(a, new_kv, pers, cf, rem);
        Ok(mk_lam_many(a, &[(0, sty), (1, bytes), (2, bytes)], body))
    };
    let put_flush_def = admit_def_const_safe(
        core,
        C_ORIGIN_PUT_FLUSH,
        0,
        register_origin_storage_sigs,
        mk_put_flush_rhs,
    )?;
    let put_flush_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_PUT_FLUSH,
        0,
        put_flush_def,
        register_origin_storage_sigs,
        mk_put_flush_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let bytes = ty_bytes(a);
            vec![(0, sty), (1, bytes), (2, bytes)]
        },
    )?;

    let mk_set_persisted_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let sty = ty_origin_state(a);
        let vst = a.mk_fvar(0, sty);
        let vflag = a.mk_fvar(1, b);
        let cur_kv = mk_origin_kv(a, vst);
        let ev = mk_origin_evicted(a, vst);
        let rem = mk_origin_remote_acked_kv(a, vst);
        let body = mk_origin_state(a, cur_kv, vflag, ev, rem);
        Ok(mk_lam_many(a, &[(0, sty), (1, b)], body))
    };
    let set_persisted_def = admit_def_const_safe(
        core,
        C_ORIGIN_SET_PERSISTED,
        0,
        register_origin_storage_sigs,
        mk_set_persisted_rhs,
    )?;
    let set_persisted_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_SET_PERSISTED,
        0,
        set_persisted_def,
        register_origin_storage_sigs,
        mk_set_persisted_rhs,
        |a| {
            let b = a.ty_bool();
            let sty = ty_origin_state(a);
            vec![(0, sty), (1, b)]
        },
    )?;

    let mk_origin_get_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let bytes = ty_bytes(a);
        let vst = a.mk_fvar(0, sty);
        let vk = a.mk_fvar(1, bytes);
        let cur_kv = mk_origin_kv(a, vst);
        let body = a.mk_app(cur_kv, vk);
        Ok(mk_lam_many(a, &[(0, sty), (1, bytes)], body))
    };
    let origin_get_def = admit_def_const_safe(
        core,
        C_ORIGIN_GET,
        0,
        register_origin_storage_sigs,
        mk_origin_get_rhs,
    )?;
    let origin_get_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_GET,
        0,
        origin_get_def,
        register_origin_storage_sigs,
        mk_origin_get_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let bytes = ty_bytes(a);
            vec![(0, sty), (1, bytes)]
        },
    )?;

    let mk_remote_commit_ack_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let bytes = ty_bytes(a);
        let vst = a.mk_fvar(0, sty);
        let vk = a.mk_fvar(1, bytes);
        let vv = a.mk_fvar(2, bytes);
        let cur_kv = mk_origin_kv(a, vst);
        let new_kv = mk_origin_kv_set(a, cur_kv, vk, vv);
        let pers = mk_origin_persisted_hint(a, vst);
        let cf = mk_c_false(a);
        let cur_rem = mk_origin_remote_acked_kv(a, vst);
        let new_rem = mk_origin_kv_set(a, cur_rem, vk, vv);
        let body = mk_origin_state(a, new_kv, pers, cf, new_rem);
        Ok(mk_lam_many(a, &[(0, sty), (1, bytes), (2, bytes)], body))
    };
    let remote_commit_ack_def = admit_def_const_safe(
        core,
        C_REMOTE_COMMIT_ACK,
        0,
        register_origin_storage_sigs,
        mk_remote_commit_ack_rhs,
    )?;
    let remote_commit_ack_unfold = admit_unfold_safe(
        core,
        C_REMOTE_COMMIT_ACK,
        0,
        remote_commit_ack_def,
        register_origin_storage_sigs,
        mk_remote_commit_ack_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let bytes = ty_bytes(a);
            vec![(0, sty), (1, bytes), (2, bytes)]
        },
    )?;

    let mk_read_with_remote_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let bytes = ty_bytes(a);
        let opt_bytes = ty_option(a, bytes);
        let vst = a.mk_fvar(0, sty);
        let vk = a.mk_fvar(1, bytes);
        let local_val = mk_origin_get(a, vst, vk);
        let rem_map = mk_origin_remote_acked_kv(a, vst);
        let rem_val = a.mk_app(rem_map, vk);
        let vx = a.mk_fvar(2, bytes);
        let some_x = mk_some(a, bytes, vx);
        let on_some = mk_lam(a, 2, bytes, some_x);
        let body = mk_opt_case(a, bytes, opt_bytes, local_val, rem_val, on_some);
        Ok(mk_lam_many(a, &[(0, sty), (1, bytes)], body))
    };
    let read_with_remote_def = admit_def_const_safe(
        core,
        C_ORIGIN_READ_WITH_REMOTE,
        0,
        register_origin_storage_sigs,
        mk_read_with_remote_rhs,
    )?;
    let read_with_remote_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_READ_WITH_REMOTE,
        0,
        read_with_remote_def,
        register_origin_storage_sigs,
        mk_read_with_remote_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let bytes = ty_bytes(a);
            vec![(0, sty), (1, bytes)]
        },
    )?;

    let mk_crash_step_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let cty = ty_origin_crash_kind(a);
        let vst = a.mk_fvar(0, sty);
        let vkind = a.mk_fvar(1, cty);
        let reload = mk_origin_reload(a);
        let is_reload = a.mk_eq_typed(cty, vkind, reload);
        let empty = mk_origin_empty_kv(a);
        let pers = mk_origin_persisted_hint(a, vst);
        let ct = mk_c_true(a);
        let rem = mk_origin_remote_acked_kv(a, vst);
        let evicted_st = mk_origin_state(a, empty, pers, ct, rem);
        let body = mk_c_cond(a, sty, is_reload, vst, evicted_st);
        Ok(mk_lam_many(a, &[(0, sty), (1, cty)], body))
    };
    let crash_step_def = admit_def_const_safe(
        core,
        C_ORIGIN_CRASH_STEP,
        0,
        register_origin_storage_sigs,
        mk_crash_step_rhs,
    )?;
    let crash_step_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_CRASH_STEP,
        0,
        crash_step_def,
        register_origin_storage_sigs,
        mk_crash_step_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let cty = ty_origin_crash_kind(a);
            vec![(0, sty), (1, cty)]
        },
    )?;

    let mk_crash_rel_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let vst = a.mk_fvar(0, sty);
        let vst2 = a.mk_fvar(1, sty);
        let reload = mk_origin_reload(a);
        let evict = mk_origin_evict(a);
        let s_rel = mk_origin_crash_step(a, vst, reload);
        let s_ev = mk_origin_crash_step(a, vst, evict);
        let eq_rel = a.mk_eq_typed(sty, vst2, s_rel);
        let eq_ev = a.mk_eq_typed(sty, vst2, s_ev);
        let body = mk_c_or(a, eq_rel, eq_ev);
        Ok(mk_lam_many(a, &[(0, sty), (1, sty)], body))
    };
    let crash_rel_def = admit_def_const_safe(
        core,
        C_ORIGIN_CRASH,
        0,
        register_origin_storage_sigs,
        mk_crash_rel_rhs,
    )?;
    let crash_rel_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_CRASH,
        0,
        crash_rel_def,
        register_origin_storage_sigs,
        mk_crash_rel_rhs,
        |a| {
            let sty = ty_origin_state(a);
            vec![(0, sty), (1, sty)]
        },
    )?;

    let mk_durable_on_ack_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let bytes = ty_bytes(a);
        let opt_bytes = ty_option(a, bytes);
        let rf_ty = ty_fun_many(a, &[sty, bytes], opt_bytes);
        let vst = a.mk_fvar(0, sty);
        let vrf = a.mk_fvar(1, rf_ty);
        let vk = a.mk_fvar(2, bytes);
        let vv = a.mk_fvar(3, bytes);
        let vst2 = a.mk_fvar(4, sty);
        let cr = mk_origin_crash(a, vst, vst2);
        let rd = mk_app2(a, vrf, vst2, vk);
        let sv = mk_some(a, bytes, vv);
        let eq_rd = a.mk_eq_typed(opt_bytes, rd, sv);
        let imp = mk_c_imp(a, cr, eq_rd);
        let body = mk_c_forall(a, 4, sty, imp);
        Ok(mk_lam_many(
            a,
            &[(0, sty), (1, rf_ty), (2, bytes), (3, bytes)],
            body,
        ))
    };
    let durable_on_ack_def = admit_def_const_safe(
        core,
        C_ORIGIN_DURABLE_ON_ACK,
        0,
        register_origin_storage_sigs,
        mk_durable_on_ack_rhs,
    )?;
    let durable_on_ack_unfold = admit_unfold_safe(
        core,
        C_ORIGIN_DURABLE_ON_ACK,
        0,
        durable_on_ack_def,
        register_origin_storage_sigs,
        mk_durable_on_ack_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let bytes = ty_bytes(a);
            let opt_bytes = ty_option(a, bytes);
            let rf_ty = ty_fun_many(a, &[sty, bytes], opt_bytes);
            vec![(0, sty), (1, rf_ty), (2, bytes), (3, bytes)]
        },
    )?;

    let mk_browser_local_only_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let sty = ty_origin_state(a);
        let bytes = ty_bytes(a);
        let opt_bytes = ty_option(a, bytes);
        let rf_ty = ty_fun_many(a, &[sty, bytes], opt_bytes);
        let vst = a.mk_fvar(0, sty);
        let vrf = a.mk_fvar(1, rf_ty);
        let vk = a.mk_fvar(2, bytes);
        let vv = a.mk_fvar(3, bytes);
        let vst2 = a.mk_fvar(4, sty);
        let cr = mk_origin_crash(a, vst, vst2);
        let ev2 = mk_origin_evicted(a, vst2);
        let cf = mk_c_false(a);
        let not_ev = a.mk_eq_typed(b, ev2, cf);
        let rd = mk_app2(a, vrf, vst2, vk);
        let sv = mk_some(a, bytes, vv);
        let eq_rd = a.mk_eq_typed(opt_bytes, rd, sv);
        let inner = mk_c_imp(a, not_ev, eq_rd);
        let imp = mk_c_imp(a, cr, inner);
        let body = mk_c_forall(a, 4, sty, imp);
        Ok(mk_lam_many(
            a,
            &[(0, sty), (1, rf_ty), (2, bytes), (3, bytes)],
            body,
        ))
    };
    let browser_local_only_def = admit_def_const_safe(
        core,
        C_BROWSER_LOCAL_ONLY,
        0,
        register_origin_storage_sigs,
        mk_browser_local_only_rhs,
    )?;
    let browser_local_only_unfold = admit_unfold_safe(
        core,
        C_BROWSER_LOCAL_ONLY,
        0,
        browser_local_only_def,
        register_origin_storage_sigs,
        mk_browser_local_only_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let bytes = ty_bytes(a);
            let opt_bytes = ty_option(a, bytes);
            let rf_ty = ty_fun_many(a, &[sty, bytes], opt_bytes);
            vec![(0, sty), (1, rf_ty), (2, bytes), (3, bytes)]
        },
    )?;

    let mk_survives_tab_reload_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sty = ty_origin_state(a);
        let bytes = ty_bytes(a);
        let opt_bytes = ty_option(a, bytes);
        let rf_ty = ty_fun_many(a, &[sty, bytes], opt_bytes);
        let vst = a.mk_fvar(0, sty);
        let vrf = a.mk_fvar(1, rf_ty);
        let vk = a.mk_fvar(2, bytes);
        let vv = a.mk_fvar(3, bytes);
        let reload = mk_origin_reload(a);
        let s_rel = mk_origin_crash_step(a, vst, reload);
        let rd = mk_app2(a, vrf, s_rel, vk);
        let sv = mk_some(a, bytes, vv);
        let body = a.mk_eq_typed(opt_bytes, rd, sv);
        Ok(mk_lam_many(
            a,
            &[(0, sty), (1, rf_ty), (2, bytes), (3, bytes)],
            body,
        ))
    };
    let survives_tab_reload_def = admit_def_const_safe(
        core,
        C_SURVIVES_TAB_RELOAD,
        0,
        register_origin_storage_sigs,
        mk_survives_tab_reload_rhs,
    )?;
    let survives_tab_reload_unfold = admit_unfold_safe(
        core,
        C_SURVIVES_TAB_RELOAD,
        0,
        survives_tab_reload_def,
        register_origin_storage_sigs,
        mk_survives_tab_reload_rhs,
        |a| {
            let sty = ty_origin_state(a);
            let bytes = ty_bytes(a);
            let opt_bytes = ty_option(a, bytes);
            let rf_ty = ty_fun_many(a, &[sty, bytes], opt_bytes);
            vec![(0, sty), (1, rf_ty), (2, bytes), (3, bytes)]
        },
    )?;

    // 4. Operational Transition Lemmas

    // kv_set_same: origin_kv_set m k v k = Some v
    let kv_set_same = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let bytes = ty_bytes(cp.arena_mut());
        let opt_bytes = ty_option(cp.arena_mut(), bytes);
        let kv = ty_kv_map(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, kv);
        let vk = cp.arena_mut().mk_fvar(1, bytes);
        let vv = cp.arena_mut().mk_fvar(2, bytes);
        let vq = cp.arena_mut().mk_fvar(3, bytes);

        let schema = {
            let lhs = mk_origin_kv_set(cp.arena_mut(), vm, vk, vv);
            let lhs_q = cp.arena_mut().mk_app(lhs, vq);
            let eq_qk = cp.arena_mut().mk_eq_typed(bytes, vq, vk);
            let sv = mk_some(cp.arena_mut(), bytes, vv);
            let mq = cp.arena_mut().mk_app(vm, vq);
            let rhs = mk_c_cond(cp.arena_mut(), opt_bytes, eq_qk, sv, mq);
            cp.arena_mut().mk_eq_typed(opt_bytes, lhs_q, rhs)
        };
        let unf = cp.use_lemma(
            kv_set_unfold,
            schema,
            vec![],
            vec![(0, kv, vm), (1, bytes, vk), (2, bytes, vv), (3, bytes, vk)],
        )?;
        let rk = cp.refl(vk)?;
        let rk_t = cp.eq_to_true(&l, rk);
        let sv = mk_some(cp.arena_mut(), bytes, vv);
        let mk = cp.arena_mut().mk_app(vm, vk);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![opt_bytes]);
        let r_sv = cp.refl(sv)?;
        let r_mk = cp.refl(mk)?;
        let c_eq = cp.app_many_eq(cond_c, &[rk_t, r_sv, r_mk])?;
        let ct_step = cp.cond_true(&l, opt_bytes, sv, mk)?;
        let step = cp.trans(unf, c_eq)?;
        cp.trans(step, ct_step)
    })?;

    // kv_set_other: ~(q = k) ==> origin_kv_set m k v q = m q
    let kv_set_other = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let bytes = ty_bytes(cp.arena_mut());
        let opt_bytes = ty_option(cp.arena_mut(), bytes);
        let kv = ty_kv_map(cp.arena_mut());
        let vm = cp.arena_mut().mk_fvar(0, kv);
        let vk = cp.arena_mut().mk_fvar(1, bytes);
        let vv = cp.arena_mut().mk_fvar(2, bytes);
        let vq = cp.arena_mut().mk_fvar(3, bytes);
        let eq_qk = cp.arena_mut().mk_eq_typed(bytes, vq, vk);
        let neq_qk = mk_c_not(cp.arena_mut(), eq_qk);
        let a_neq = cp.assume(neq_qk);
        let eq_f = cp.not_to_eq_false(&l, a_neq)?;

        let sv = mk_some(cp.arena_mut(), bytes, vv);
        let mq = cp.arena_mut().mk_app(vm, vq);
        let lhs = mk_origin_kv_set(cp.arena_mut(), vm, vk, vv);
        let lhs_q = cp.arena_mut().mk_app(lhs, vq);
        let rhs = mk_c_cond(cp.arena_mut(), opt_bytes, eq_qk, sv, mq);
        let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs_q, rhs);
        let unf = cp.ref_thm(kv_set_unfold, schema);

        let cond_c = cp.arena_mut().mk_const(C_COND, vec![opt_bytes]);
        let r_sv = cp.refl(sv)?;
        let r_mq = cp.refl(mq)?;
        let c_eq = cp.app_many_eq(cond_c, &[eq_f, r_sv, r_mq])?;
        let cf_step = cp.cond_false(&l, opt_bytes, sv, mq)?;
        let s1 = cp.trans(unf, c_eq)?;
        let s2 = cp.trans(s1, cf_step)?;
        cp.disch(&l, neq_qk, s2)
    })?;

    // crash_reload_eq: origin_crash_step st OriginReload = st
    let crash_reload_eq = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let sty = ty_origin_state(cp.arena_mut());
        let cty = ty_origin_crash_kind(cp.arena_mut());
        let vst = cp.arena_mut().mk_fvar(0, sty);
        let vkind = cp.arena_mut().mk_fvar(1, cty);
        let reload = mk_origin_reload(cp.arena_mut());
        let empty = mk_origin_empty_kv(cp.arena_mut());
        let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
        let ct = mk_c_true(cp.arena_mut());
        let rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
        let ev_st = mk_origin_state(cp.arena_mut(), empty, pers, ct, rem);

        let schema = {
            let lhs = mk_origin_crash_step(cp.arena_mut(), vst, vkind);
            let eq_kr = cp.arena_mut().mk_eq_typed(cty, vkind, reload);
            let rhs = mk_c_cond(cp.arena_mut(), sty, eq_kr, vst, ev_st);
            cp.arena_mut().mk_eq_typed(sty, lhs, rhs)
        };
        let unf = cp.use_lemma(
            crash_step_unfold,
            schema,
            vec![],
            vec![(0, sty, vst), (1, cty, reload)],
        )?;
        let rr = cp.refl(reload)?;
        let rr_t = cp.eq_to_true(&l, rr);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![sty]);
        let r_st = cp.refl(vst)?;
        let r_ev = cp.refl(ev_st)?;
        let c_eq = cp.app_many_eq(cond_c, &[rr_t, r_st, r_ev])?;
        let ct_step = cp.cond_true(&l, sty, vst, ev_st)?;
        let s1 = cp.trans(unf, c_eq)?;
        cp.trans(s1, ct_step)
    })?;

    // crash_evict_eq: origin_crash_step st OriginEvict = mk_origin_state empty_kv (persisted st) True (remote st)
    let crash_evict_eq = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let sty = ty_origin_state(cp.arena_mut());
        let cty = ty_origin_crash_kind(cp.arena_mut());
        let vst = cp.arena_mut().mk_fvar(0, sty);
        let vkind = cp.arena_mut().mk_fvar(1, cty);
        let reload = mk_origin_reload(cp.arena_mut());
        let evict = mk_origin_evict(cp.arena_mut());
        let empty = mk_origin_empty_kv(cp.arena_mut());
        let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
        let ct = mk_c_true(cp.arena_mut());
        let rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
        let ev_st = mk_origin_state(cp.arena_mut(), empty, pers, ct, rem);

        let schema = {
            let lhs = mk_origin_crash_step(cp.arena_mut(), vst, vkind);
            let eq_kr = cp.arena_mut().mk_eq_typed(cty, vkind, reload);
            let rhs = mk_c_cond(cp.arena_mut(), sty, eq_kr, vst, ev_st);
            cp.arena_mut().mk_eq_typed(sty, lhs, rhs)
        };
        let unf = cp.use_lemma(
            crash_step_unfold,
            schema,
            vec![],
            vec![(0, sty, vst), (1, cty, evict)],
        )?;

        // Derive ~(OriginEvict = OriginReload) from ~(OriginReload = OriginEvict)
        let eq_re = cp.arena_mut().mk_eq_typed(cty, reload, evict);
        let neq_re_tm = mk_c_not(cp.arena_mut(), eq_re);
        let neq_re = cp.ref_thm(reload_neq_evict_hash, neq_re_tm);
        let eq_er = cp.arena_mut().mk_eq_typed(cty, evict, reload);
        let a_er = cp.assume(eq_er);
        let s_re = cp.sym(a_er)?;
        let f_step = cp.not_elim(&l, neq_re, s_re)?;
        let neq_er = cp.not_intro(&l, eq_er, f_step)?;
        let er_f = cp.not_to_eq_false(&l, neq_er)?;

        let cond_c = cp.arena_mut().mk_const(C_COND, vec![sty]);
        let r_st = cp.refl(vst)?;
        let r_ev = cp.refl(ev_st)?;
        let c_eq = cp.app_many_eq(cond_c, &[er_f, r_st, r_ev])?;
        let cf_step = cp.cond_false(&l, sty, vst, ev_st)?;
        let s1 = cp.trans(unf, c_eq)?;
        cp.trans(s1, cf_step)
    })?;

    // evict_wipes_kv: origin_get (origin_crash_step st OriginEvict) k = None
    let evict_wipes_kv = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let sty = ty_origin_state(cp.arena_mut());
        let bytes = ty_bytes(cp.arena_mut());
        let opt_bytes = ty_option(cp.arena_mut(), bytes);
        let vst = cp.arena_mut().mk_fvar(0, sty);
        let vk = cp.arena_mut().mk_fvar(1, bytes);
        let evict = mk_origin_evict(cp.arena_mut());
        let ev_step = mk_origin_crash_step(cp.arena_mut(), vst, evict);

        let empty = mk_origin_empty_kv(cp.arena_mut());
        let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
        let ct = mk_c_true(cp.arena_mut());
        let rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
        let ev_mk = mk_origin_state(cp.arena_mut(), empty, pers, ct, rem);

        let get_unf = {
            let lhs = mk_origin_get(cp.arena_mut(), vst, vk);
            let rhs = {
                let m = mk_origin_kv(cp.arena_mut(), vst);
                cp.arena_mut().mk_app(m, vk)
            };
            let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
            cp.use_lemma(
                origin_get_unfold,
                schema,
                vec![],
                vec![(0, sty, ev_step), (1, bytes, vk)],
            )?
        };

        let cr_eq = {
            let schema = cp.arena_mut().mk_eq_typed(sty, ev_step, ev_mk);
            cp.ref_thm(crash_evict_eq, schema)
        };
        let kv_c = cp.arena_mut().mk_const0(C_ORIGIN_KV);
        let kv_eq1 = cp.app_eq(kv_c, cr_eq)?;
        let kv_eq2 = use_origin_proj_mk(cp, &origin_state_rec, 0, empty, pers, ct, rem)?;
        let kv_eq = cp.trans(kv_eq1, kv_eq2)?;
        let rk = cp.refl(vk)?;
        let app_eq = cp.mk_comb(kv_eq, rk)?;

        let emp_unf = {
            let v0 = cp.arena_mut().mk_fvar(0, bytes);
            let lhs = cp.arena_mut().mk_app(empty, v0);
            let rhs = mk_none(cp.arena_mut(), bytes);
            let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
            cp.use_lemma(empty_kv_unfold, schema, vec![], vec![(0, bytes, vk)])?
        };
        let s1 = cp.trans(get_unf, app_eq)?;
        cp.trans(s1, emp_unf)
    })?;

    // evict_sets_evicted: origin_evicted (origin_crash_step st OriginEvict) = True
    let evict_sets_evicted = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let sty = ty_origin_state(cp.arena_mut());
        let vst = cp.arena_mut().mk_fvar(0, sty);
        let evict = mk_origin_evict(cp.arena_mut());
        let ev_step = mk_origin_crash_step(cp.arena_mut(), vst, evict);
        let empty = mk_origin_empty_kv(cp.arena_mut());
        let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
        let ct = mk_c_true(cp.arena_mut());
        let rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
        let ev_mk = mk_origin_state(cp.arena_mut(), empty, pers, ct, rem);

        let cr_eq = {
            let schema = cp.arena_mut().mk_eq_typed(sty, ev_step, ev_mk);
            cp.ref_thm(crash_evict_eq, schema)
        };
        let ev_c = cp.arena_mut().mk_const0(C_ORIGIN_EVICTED);
        let s1 = cp.app_eq(ev_c, cr_eq)?;
        let s2 = use_origin_proj_mk(cp, &origin_state_rec, 2, empty, pers, ct, rem)?;
        cp.trans(s1, s2)
    })?;

    // evict_preserves_remote_ack:
    //   origin_remote_acked_kv (origin_crash_step st OriginEvict) = origin_remote_acked_kv st
    let evict_preserves_remote_ack =
        admit_factored_thm(core, register_origin_storage_sigs, |cp| {
            let sty = ty_origin_state(cp.arena_mut());
            let vst = cp.arena_mut().mk_fvar(0, sty);
            let evict = mk_origin_evict(cp.arena_mut());
            let ev_step = mk_origin_crash_step(cp.arena_mut(), vst, evict);
            let empty = mk_origin_empty_kv(cp.arena_mut());
            let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
            let ct = mk_c_true(cp.arena_mut());
            let rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
            let ev_mk = mk_origin_state(cp.arena_mut(), empty, pers, ct, rem);

            let cr_eq = {
                let schema = cp.arena_mut().mk_eq_typed(sty, ev_step, ev_mk);
                cp.ref_thm(crash_evict_eq, schema)
            };
            let rem_c = cp.arena_mut().mk_const0(C_ORIGIN_REMOTE_ACKED_KV);
            let s1 = cp.app_eq(rem_c, cr_eq)?;
            let s2 = use_origin_proj_mk(cp, &origin_state_rec, 3, empty, pers, ct, rem)?;
            cp.trans(s1, s2)
        })?;

    // put_flush_get_same: origin_get (origin_put_flush st k v) k = Some v
    let put_flush_get_same = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let sty = ty_origin_state(cp.arena_mut());
        let bytes = ty_bytes(cp.arena_mut());
        let opt_bytes = ty_option(cp.arena_mut(), bytes);
        let kv = ty_kv_map(cp.arena_mut());
        let vst = cp.arena_mut().mk_fvar(0, sty);
        let vk = cp.arena_mut().mk_fvar(1, bytes);
        let vv = cp.arena_mut().mk_fvar(2, bytes);

        let pf = mk_origin_put_flush(cp.arena_mut(), vst, vk, vv);
        let cur_kv = mk_origin_kv(cp.arena_mut(), vst);
        let new_kv = mk_origin_kv_set(cp.arena_mut(), cur_kv, vk, vv);
        let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
        let cf = mk_c_false(cp.arena_mut());
        let rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
        let pf_mk = mk_origin_state(cp.arena_mut(), new_kv, pers, cf, rem);

        let get_unf = {
            let lhs = mk_origin_get(cp.arena_mut(), vst, vk);
            let rhs = {
                let m = mk_origin_kv(cp.arena_mut(), vst);
                cp.arena_mut().mk_app(m, vk)
            };
            let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
            cp.use_lemma(
                origin_get_unfold,
                schema,
                vec![],
                vec![(0, sty, pf), (1, bytes, vk)],
            )?
        };
        let pf_eq = {
            let schema = cp.arena_mut().mk_eq_typed(sty, pf, pf_mk);
            cp.ref_thm(put_flush_unfold, schema)
        };
        let kv_c = cp.arena_mut().mk_const0(C_ORIGIN_KV);
        let kv_eq1 = cp.app_eq(kv_c, pf_eq)?;
        let kv_eq2 = use_origin_proj_mk(cp, &origin_state_rec, 0, new_kv, pers, cf, rem)?;
        let kv_eq = cp.trans(kv_eq1, kv_eq2)?;
        let rk = cp.refl(vk)?;
        let app_eq = cp.mk_comb(kv_eq, rk)?;

        let set_same = {
            let vm = cp.arena_mut().mk_fvar(0, kv);
            let vk1 = cp.arena_mut().mk_fvar(1, bytes);
            let vv2 = cp.arena_mut().mk_fvar(2, bytes);
            let lhs = {
                let s = mk_origin_kv_set(cp.arena_mut(), vm, vk1, vv2);
                cp.arena_mut().mk_app(s, vk1)
            };
            let rhs = mk_some(cp.arena_mut(), bytes, vv2);
            let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
            cp.use_lemma(
                kv_set_same,
                schema,
                vec![],
                vec![(0, kv, cur_kv), (1, bytes, vk), (2, bytes, vv)],
            )?
        };
        let s1 = cp.trans(get_unf, app_eq)?;
        cp.trans(s1, set_same)
    })?;

    // put_flush_evicted_false: origin_evicted (origin_put_flush st k v) = False
    let put_flush_evicted_false = admit_factored_thm(core, register_origin_storage_sigs, |cp| {
        let sty = ty_origin_state(cp.arena_mut());
        let bytes = ty_bytes(cp.arena_mut());
        let vst = cp.arena_mut().mk_fvar(0, sty);
        let vk = cp.arena_mut().mk_fvar(1, bytes);
        let vv = cp.arena_mut().mk_fvar(2, bytes);

        let pf = mk_origin_put_flush(cp.arena_mut(), vst, vk, vv);
        let cur_kv = mk_origin_kv(cp.arena_mut(), vst);
        let new_kv = mk_origin_kv_set(cp.arena_mut(), cur_kv, vk, vv);
        let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
        let cf = mk_c_false(cp.arena_mut());
        let rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
        let pf_mk = mk_origin_state(cp.arena_mut(), new_kv, pers, cf, rem);

        let pf_eq = {
            let schema = cp.arena_mut().mk_eq_typed(sty, pf, pf_mk);
            cp.ref_thm(put_flush_unfold, schema)
        };
        let ev_c = cp.arena_mut().mk_const0(C_ORIGIN_EVICTED);
        let s1 = cp.app_eq(ev_c, pf_eq)?;
        let s2 = use_origin_proj_mk(cp, &origin_state_rec, 2, new_kv, pers, cf, rem)?;
        cp.trans(s1, s2)
    })?;

    // 5. Main PR-60 §2.3 Theorems

    // Helper: prove `~(OriginDurableOnAck target_st origin_get k v)` for ANY `target_st`
    // (works for both `origin_put_flush` AND `origin_set_persisted (origin_put_flush ...) True`!).
    let prove_origin_get_not_durable = |cp: &mut CombProof<'_>,
                                        target_st: TermId,
                                        vk: TermId,
                                        vv: TermId|
     -> Result<crate::logic::Step, CombError> {
        let b = cp.arena().ty_bool();
        let sty = ty_origin_state(cp.arena_mut());
        let bytes = ty_bytes(cp.arena_mut());
        let opt_bytes = ty_option(cp.arena_mut(), bytes);
        let rf_ty = ty_fun_many(cp.arena_mut(), &[sty, bytes], opt_bytes);
        let get_c = cp.arena_mut().mk_const0(C_ORIGIN_GET);
        let evict = mk_origin_evict(cp.arena_mut());
        let reload = mk_origin_reload(cp.arena_mut());

        let hyp_tm = mk_origin_durable_on_ack(cp.arena_mut(), target_st, get_c, vk, vv);
        let a_dur = cp.assume(hyp_tm);

        // Unfold `OriginDurableOnAck target_st origin_get k v`
        let dur_unf = {
            let v0 = cp.arena_mut().mk_fvar(0, sty);
            let v1 = cp.arena_mut().mk_fvar(1, rf_ty);
            let v2 = cp.arena_mut().mk_fvar(2, bytes);
            let v3 = cp.arena_mut().mk_fvar(3, bytes);
            let v4 = cp.arena_mut().mk_fvar(4, sty);
            let lhs = mk_origin_durable_on_ack(cp.arena_mut(), v0, v1, v2, v3);
            let cr = mk_origin_crash(cp.arena_mut(), v0, v4);
            let rd = mk_app2(cp.arena_mut(), v1, v4, v2);
            let sv = mk_some(cp.arena_mut(), bytes, v3);
            let eq_rd = cp.arena_mut().mk_eq_typed(opt_bytes, rd, sv);
            let imp = mk_c_imp(cp.arena_mut(), cr, eq_rd);
            let rhs = mk_c_forall(cp.arena_mut(), 4, sty, imp);
            let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
            cp.use_lemma(
                durable_on_ack_unfold,
                schema,
                vec![],
                vec![
                    (0, sty, target_st),
                    (1, rf_ty, get_c),
                    (2, bytes, vk),
                    (3, bytes, vv),
                ],
            )?
        };
        let all_st = cp.eq_mp(dur_unf, a_dur)?;

        // Instantiate `st' = origin_crash_step target_st OriginEvict`
        let st_ev = mk_origin_crash_step(cp.arena_mut(), target_st, evict);
        let imp_ev = cp.forall_elim(&l, sty, all_st, st_ev)?;

        // Prove `origin_crash target_st st_ev` via right disjunct
        let st_rel = mk_origin_crash_step(cp.arena_mut(), target_st, reload);
        let eq_rel = cp.arena_mut().mk_eq_typed(sty, st_ev, st_rel);
        let r_ev = cp.refl(st_ev)?;
        let disj = cp.or_intro_r(&l, eq_rel, r_ev)?;
        let cr_unf = {
            let v0 = cp.arena_mut().mk_fvar(0, sty);
            let v1 = cp.arena_mut().mk_fvar(1, sty);
            let lhs = mk_origin_crash(cp.arena_mut(), v0, v1);
            let sr = mk_origin_crash_step(cp.arena_mut(), v0, reload);
            let se = mk_origin_crash_step(cp.arena_mut(), v0, evict);
            let er = cp.arena_mut().mk_eq_typed(sty, v1, sr);
            let ee = cp.arena_mut().mk_eq_typed(sty, v1, se);
            let rhs = mk_c_or(cp.arena_mut(), er, ee);
            let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
            cp.use_lemma(
                crash_rel_unfold,
                schema,
                vec![],
                vec![(0, sty, target_st), (1, sty, st_ev)],
            )?
        };
        let cr_ev = cp.eq_mp_rev(cr_unf, disj)?;

        // Deduce `origin_get st_ev k = Some v`
        let get_eq_some = cp.mp(&l, imp_ev, cr_ev)?;

        // By `evict_wipes_kv`, `origin_get st_ev k = None`
        let wipes = {
            let v0 = cp.arena_mut().mk_fvar(0, sty);
            let v1 = cp.arena_mut().mk_fvar(1, bytes);
            let se = mk_origin_crash_step(cp.arena_mut(), v0, evict);
            let lhs = mk_origin_get(cp.arena_mut(), se, v1);
            let rhs = mk_none(cp.arena_mut(), bytes);
            let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
            cp.use_lemma(
                evict_wipes_kv,
                schema,
                vec![],
                vec![(0, sty, target_st), (1, bytes, vk)],
            )?
        };
        // Combine: `Some v = origin_get st_ev k = None`
        let some_eq_get = cp.sym(get_eq_some)?;
        let some_eq_none = cp.trans(some_eq_get, wipes)?;
        let neq = use_opt_some_neq_none(cp, &pc, bytes, vv)?;
        let f_step = cp.not_elim(&l, neq, some_eq_none)?;
        cp.not_intro(&l, hyp_tm, f_step)
    };

    // Theorem 1 (negative control):
    //   ∀ st k v. ¬ OriginDurableOnAck (origin_put_flush st k v) origin_get k v
    let evictable_origin_cannot_satisfy_durable_on_ack =
        admit_factored_thm(core, register_origin_storage_sigs, |cp| {
            let sty = ty_origin_state(cp.arena_mut());
            let bytes = ty_bytes(cp.arena_mut());
            let vst = cp.arena_mut().mk_fvar(0, sty);
            let vk = cp.arena_mut().mk_fvar(1, bytes);
            let vv = cp.arena_mut().mk_fvar(2, bytes);
            let pf = mk_origin_put_flush(cp.arena_mut(), vst, vk, vv);
            let core_not = prove_origin_get_not_durable(cp, pf, vk, vv)?;
            cp.forall_intro_many(&l, &[(0, sty), (1, bytes), (2, bytes)], core_not)
        })?;

    // Theorem 2 (negative control with navigator.storage.persist() = true):
    //   ∀ st k v. ¬ OriginDurableOnAck (origin_set_persisted (origin_put_flush st k v) True) origin_get k v
    let evictable_origin_persisted_hint_cannot_satisfy_durable_on_ack =
        admit_factored_thm(core, register_origin_storage_sigs, |cp| {
            let sty = ty_origin_state(cp.arena_mut());
            let bytes = ty_bytes(cp.arena_mut());
            let vst = cp.arena_mut().mk_fvar(0, sty);
            let vk = cp.arena_mut().mk_fvar(1, bytes);
            let vv = cp.arena_mut().mk_fvar(2, bytes);
            let pf = mk_origin_put_flush(cp.arena_mut(), vst, vk, vv);
            let ct = mk_c_true(cp.arena_mut());
            let pers_pf = mk_origin_set_persisted(cp.arena_mut(), pf, ct);
            let core_not = prove_origin_get_not_durable(cp, pers_pf, vk, vv)?;
            cp.forall_intro_many(&l, &[(0, sty), (1, bytes), (2, bytes)], core_not)
        })?;

    // Theorem 3 (positive remote-ack durability):
    //   ∀ st k v. OriginDurableOnAck (remote_commit_ack st k v) origin_read_with_remote k v
    let evictable_origin_with_remote_ack_durable =
        admit_factored_thm(core, register_origin_storage_sigs, |cp| {
            let b = cp.arena().ty_bool();
            let sty = ty_origin_state(cp.arena_mut());
            let bytes = ty_bytes(cp.arena_mut());
            let opt_bytes = ty_option(cp.arena_mut(), bytes);
            let kv = ty_kv_map(cp.arena_mut());
            let rf_ty = ty_fun_many(cp.arena_mut(), &[sty, bytes], opt_bytes);

            let vst = cp.arena_mut().mk_fvar(0, sty);
            let vk = cp.arena_mut().mk_fvar(1, bytes);
            let vv = cp.arena_mut().mk_fvar(2, bytes);
            let vst2 = cp.arena_mut().mk_fvar(4, sty);

            let rca = mk_remote_commit_ack(cp.arena_mut(), vst, vk, vv);
            let cur_kv = mk_origin_kv(cp.arena_mut(), vst);
            let new_kv = mk_origin_kv_set(cp.arena_mut(), cur_kv, vk, vv);
            let pers = mk_origin_persisted_hint(cp.arena_mut(), vst);
            let cf = mk_c_false(cp.arena_mut());
            let cur_rem = mk_origin_remote_acked_kv(cp.arena_mut(), vst);
            let new_rem = mk_origin_kv_set(cp.arena_mut(), cur_rem, vk, vv);
            let rca_mk = mk_origin_state(cp.arena_mut(), new_kv, pers, cf, new_rem);

            let rca_eq = {
                let schema = cp.arena_mut().mk_eq_typed(sty, rca, rca_mk);
                cp.ref_thm(remote_commit_ack_unfold, schema)
            };

            let read_rem_c = cp.arena_mut().mk_const0(C_ORIGIN_READ_WITH_REMOTE);
            let reload = mk_origin_reload(cp.arena_mut());
            let evict = mk_origin_evict(cp.arena_mut());
            let s_rel = mk_origin_crash_step(cp.arena_mut(), rca, reload);
            let s_ev = mk_origin_crash_step(cp.arena_mut(), rca, evict);

            let cr_hyp = mk_origin_crash(cp.arena_mut(), rca, vst2);
            let a_cr = cp.assume(cr_hyp);
            let cr_unf = {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let v1 = cp.arena_mut().mk_fvar(1, sty);
                let lhs = mk_origin_crash(cp.arena_mut(), v0, v1);
                let sr = mk_origin_crash_step(cp.arena_mut(), v0, reload);
                let se = mk_origin_crash_step(cp.arena_mut(), v0, evict);
                let er = cp.arena_mut().mk_eq_typed(sty, v1, sr);
                let ee = cp.arena_mut().mk_eq_typed(sty, v1, se);
                let rhs = mk_c_or(cp.arena_mut(), er, ee);
                let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
                cp.use_lemma(
                    crash_rel_unfold,
                    schema,
                    vec![],
                    vec![(0, sty, rca), (1, sty, vst2)],
                )?
            };
            let cr_disj = cp.eq_mp(cr_unf, a_cr)?;

            let vx = cp.arena_mut().mk_fvar(10, bytes);
            let sx_tm = mk_some(cp.arena_mut(), bytes, vx);
            let on_some_lam = mk_lam(cp.arena_mut(), 10, bytes, sx_tm);
            let sv = mk_some(cp.arena_mut(), bytes, vv);

            // Helper: unfold `origin_read_with_remote target k`
            let unfold_read_rem = |cp: &mut CombProof<'_>, target: TermId| {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let v1 = cp.arena_mut().mk_fvar(1, bytes);
                let lhs = mk_origin_read_with_remote(cp.arena_mut(), v0, v1);
                let loc = mk_origin_get(cp.arena_mut(), v0, v1);
                let rem_v = {
                    let rm = mk_origin_remote_acked_kv(cp.arena_mut(), v0);
                    cp.arena_mut().mk_app(rm, v1)
                };
                let rhs = mk_opt_case(cp.arena_mut(), bytes, opt_bytes, loc, rem_v, on_some_lam);
                let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
                cp.use_lemma(
                    read_with_remote_unfold,
                    schema,
                    vec![],
                    vec![(0, sty, target), (1, bytes, vk)],
                )
            };

            // Case 1: `st' = origin_crash_step rca OriginReload`
            let case_reload = {
                let h_eq = cp.arena_mut().mk_eq_typed(sty, vst2, s_rel);
                let a_eq = cp.assume(h_eq);
                let rel_eq = {
                    let v0 = cp.arena_mut().mk_fvar(0, sty);
                    let lhs = mk_origin_crash_step(cp.arena_mut(), v0, reload);
                    let schema = cp.arena_mut().mk_eq_typed(sty, lhs, v0);
                    cp.use_lemma(crash_reload_eq, schema, vec![], vec![(0, sty, rca)])?
                };
                let st2_eq_rca = cp.trans(a_eq, rel_eq)?;
                let r_k = cp.refl(vk)?;
                let rd_eq1 = cp.app2_eq(read_rem_c, st2_eq_rca, r_k)?;
                let rd_unf = unfold_read_rem(cp, rca)?;
                let rd_step1 = cp.trans(rd_eq1, rd_unf)?;

                // `origin_get rca k = Some v`
                let get_unf = {
                    let v0 = cp.arena_mut().mk_fvar(0, sty);
                    let v1 = cp.arena_mut().mk_fvar(1, bytes);
                    let lhs = mk_origin_get(cp.arena_mut(), v0, v1);
                    let rhs = {
                        let m = mk_origin_kv(cp.arena_mut(), v0);
                        cp.arena_mut().mk_app(m, v1)
                    };
                    let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
                    cp.use_lemma(
                        origin_get_unfold,
                        schema,
                        vec![],
                        vec![(0, sty, rca), (1, bytes, vk)],
                    )?
                };
                let kv_c = cp.arena_mut().mk_const0(C_ORIGIN_KV);
                let kv_eq1 = cp.app_eq(kv_c, rca_eq)?;
                let kv_eq2 =
                    use_origin_proj_mk(cp, &origin_state_rec, 0, new_kv, pers, cf, new_rem)?;
                let kv_eq = cp.trans(kv_eq1, kv_eq2)?;
                let rk2 = cp.refl(vk)?;
                let app_eq = cp.mk_comb(kv_eq, rk2)?;
                let set_same = {
                    let vm = cp.arena_mut().mk_fvar(0, kv);
                    let vk1 = cp.arena_mut().mk_fvar(1, bytes);
                    let vv2 = cp.arena_mut().mk_fvar(2, bytes);
                    let lhs = {
                        let s = mk_origin_kv_set(cp.arena_mut(), vm, vk1, vv2);
                        cp.arena_mut().mk_app(s, vk1)
                    };
                    let rhs = mk_some(cp.arena_mut(), bytes, vv2);
                    let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
                    cp.use_lemma(
                        kv_set_same,
                        schema,
                        vec![],
                        vec![(0, kv, cur_kv), (1, bytes, vk), (2, bytes, vv)],
                    )?
                };
                let loc_eq_sv = {
                    let t1 = cp.trans(get_unf, app_eq)?;
                    cp.trans(t1, set_same)?
                };

                let rem_rca_k = {
                    let rm = mk_origin_remote_acked_kv(cp.arena_mut(), rca);
                    cp.arena_mut().mk_app(rm, vk)
                };
                let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![bytes, opt_bytes]);
                let r_rem = cp.refl(rem_rca_k)?;
                let r_os = cp.refl(on_some_lam)?;
                let oc_eq1 = cp.app_many_eq(oc_c, &[loc_eq_sv, r_rem, r_os])?;
                let oc_some = use_opt_case_some(cp, &pc, bytes, opt_bytes, vv, rem_rca_k, on_some_lam)?;
                let beta_sv = cp.beta(on_some_lam, vv)?;
                let t2 = cp.trans(rd_step1, oc_eq1)?;
                let t3 = cp.trans(t2, oc_some)?;
                let fin = cp.trans(t3, beta_sv)?;
                cp.disch(&l, h_eq, fin)?
            };

            // Case 2: `st' = origin_crash_step rca OriginEvict`
            let case_evict = {
                let h_eq = cp.arena_mut().mk_eq_typed(sty, vst2, s_ev);
                let a_eq = cp.assume(h_eq);
                let r_k = cp.refl(vk)?;
                let rd_eq1 = cp.app2_eq(read_rem_c, a_eq, r_k)?;
                let rd_unf = unfold_read_rem(cp, s_ev)?;
                let rd_step1 = cp.trans(rd_eq1, rd_unf)?;

                // `origin_get s_ev k = None`
                let loc_eq_none = {
                    let v0 = cp.arena_mut().mk_fvar(0, sty);
                    let v1 = cp.arena_mut().mk_fvar(1, bytes);
                    let se = mk_origin_crash_step(cp.arena_mut(), v0, evict);
                    let lhs = mk_origin_get(cp.arena_mut(), se, v1);
                    let rhs = mk_none(cp.arena_mut(), bytes);
                    let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
                    cp.use_lemma(
                        evict_wipes_kv,
                        schema,
                        vec![],
                        vec![(0, sty, rca), (1, bytes, vk)],
                    )?
                };
                let rem_ev_k = {
                    let rm = mk_origin_remote_acked_kv(cp.arena_mut(), s_ev);
                    cp.arena_mut().mk_app(rm, vk)
                };
                let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![bytes, opt_bytes]);
                let r_rem = cp.refl(rem_ev_k)?;
                let r_os = cp.refl(on_some_lam)?;
                let oc_eq1 = cp.app_many_eq(oc_c, &[loc_eq_none, r_rem, r_os])?;
                let oc_none = use_opt_case_none(cp, &pc, bytes, opt_bytes, rem_ev_k, on_some_lam)?;

                // `origin_remote_acked_kv s_ev k = origin_remote_acked_kv rca k = Some v`
                let pres = {
                    let v0 = cp.arena_mut().mk_fvar(0, sty);
                    let se = mk_origin_crash_step(cp.arena_mut(), v0, evict);
                    let lhs = mk_origin_remote_acked_kv(cp.arena_mut(), se);
                    let rhs = mk_origin_remote_acked_kv(cp.arena_mut(), v0);
                    let schema = cp.arena_mut().mk_eq_typed(kv, lhs, rhs);
                    cp.use_lemma(
                        evict_preserves_remote_ack,
                        schema,
                        vec![],
                        vec![(0, sty, rca)],
                    )?
                };
                let rem_c = cp.arena_mut().mk_const0(C_ORIGIN_REMOTE_ACKED_KV);
                let rem_eq1 = cp.app_eq(rem_c, rca_eq)?;
                let rem_eq2 =
                    use_origin_proj_mk(cp, &origin_state_rec, 3, new_kv, pers, cf, new_rem)?;
                let rem_map_eq = {
                    let t1 = cp.trans(pres, rem_eq1)?;
                    cp.trans(t1, rem_eq2)?
                };
                let rk2 = cp.refl(vk)?;
                let rem_app_eq = cp.mk_comb(rem_map_eq, rk2)?;
                let set_same = {
                    let vm = cp.arena_mut().mk_fvar(0, kv);
                    let vk1 = cp.arena_mut().mk_fvar(1, bytes);
                    let vv2 = cp.arena_mut().mk_fvar(2, bytes);
                    let lhs = {
                        let s = mk_origin_kv_set(cp.arena_mut(), vm, vk1, vv2);
                        cp.arena_mut().mk_app(s, vk1)
                    };
                    let rhs = mk_some(cp.arena_mut(), bytes, vv2);
                    let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
                    cp.use_lemma(
                        kv_set_same,
                        schema,
                        vec![],
                        vec![(0, kv, cur_rem), (1, bytes, vk), (2, bytes, vv)],
                    )?
                };
                let t2 = cp.trans(rd_step1, oc_eq1)?;
                let t3 = cp.trans(t2, oc_none)?;
                let t4 = cp.trans(t3, rem_app_eq)?;
                let fin = cp.trans(t4, set_same)?;
                cp.disch(&l, h_eq, fin)?
            };

            let rd_ok = cp.or_elim(&l, cr_disj, case_reload, case_evict)?;
            let imp_st2 = cp.disch(&l, cr_hyp, rd_ok)?;
            let all_st2 = cp.forall_intro(&l, 4, sty, imp_st2)?;

            let dur_unf = {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let v1 = cp.arena_mut().mk_fvar(1, rf_ty);
                let v2 = cp.arena_mut().mk_fvar(2, bytes);
                let v3 = cp.arena_mut().mk_fvar(3, bytes);
                let v4 = cp.arena_mut().mk_fvar(4, sty);
                let lhs = mk_origin_durable_on_ack(cp.arena_mut(), v0, v1, v2, v3);
                let cr = mk_origin_crash(cp.arena_mut(), v0, v4);
                let rd = mk_app2(cp.arena_mut(), v1, v4, v2);
                let sv_v = mk_some(cp.arena_mut(), bytes, v3);
                let eq_rd = cp.arena_mut().mk_eq_typed(opt_bytes, rd, sv_v);
                let imp = mk_c_imp(cp.arena_mut(), cr, eq_rd);
                let rhs = mk_c_forall(cp.arena_mut(), 4, sty, imp);
                let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
                cp.use_lemma(
                    durable_on_ack_unfold,
                    schema,
                    vec![],
                    vec![
                        (0, sty, rca),
                        (1, rf_ty, read_rem_c),
                        (2, bytes, vk),
                        (3, bytes, vv),
                    ],
                )?
            };
            let _ = sv;
            let body = cp.eq_mp_rev(dur_unf, all_st2)?;
            cp.forall_intro_many(&l, &[(0, sty), (1, bytes), (2, bytes)], body)
        })?;

    // Theorem 4 (BrowserLocalOnly / DurableUnlessEvicted):
    //   ∀ st k v. BrowserLocalOnly (origin_put_flush st k v) origin_get k v
    let browser_local_only_contract_allows_eviction =
        admit_factored_thm(core, register_origin_storage_sigs, |cp| {
            let b = cp.arena().ty_bool();
            let sty = ty_origin_state(cp.arena_mut());
            let bytes = ty_bytes(cp.arena_mut());
            let opt_bytes = ty_option(cp.arena_mut(), bytes);
            let rf_ty = ty_fun_many(cp.arena_mut(), &[sty, bytes], opt_bytes);

            let vst = cp.arena_mut().mk_fvar(0, sty);
            let vk = cp.arena_mut().mk_fvar(1, bytes);
            let vv = cp.arena_mut().mk_fvar(2, bytes);
            let vst2 = cp.arena_mut().mk_fvar(4, sty);

            let pf = mk_origin_put_flush(cp.arena_mut(), vst, vk, vv);
            let get_c = cp.arena_mut().mk_const0(C_ORIGIN_GET);
            let reload = mk_origin_reload(cp.arena_mut());
            let evict = mk_origin_evict(cp.arena_mut());
            let s_rel = mk_origin_crash_step(cp.arena_mut(), pf, reload);
            let s_ev = mk_origin_crash_step(cp.arena_mut(), pf, evict);

            let cr_hyp = mk_origin_crash(cp.arena_mut(), pf, vst2);
            let a_cr = cp.assume(cr_hyp);
            let cf = mk_c_false(cp.arena_mut());
            let ev2 = mk_origin_evicted(cp.arena_mut(), vst2);
            let not_ev_hyp = cp.arena_mut().mk_eq_typed(b, ev2, cf);
            let a_not_ev = cp.assume(not_ev_hyp);

            let cr_unf = {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let v1 = cp.arena_mut().mk_fvar(1, sty);
                let lhs = mk_origin_crash(cp.arena_mut(), v0, v1);
                let sr = mk_origin_crash_step(cp.arena_mut(), v0, reload);
                let se = mk_origin_crash_step(cp.arena_mut(), v0, evict);
                let er = cp.arena_mut().mk_eq_typed(sty, v1, sr);
                let ee = cp.arena_mut().mk_eq_typed(sty, v1, se);
                let rhs = mk_c_or(cp.arena_mut(), er, ee);
                let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
                cp.use_lemma(
                    crash_rel_unfold,
                    schema,
                    vec![],
                    vec![(0, sty, pf), (1, sty, vst2)],
                )?
            };
            let cr_disj = cp.eq_mp(cr_unf, a_cr)?;

            let rd_goal = {
                let rd = mk_origin_get(cp.arena_mut(), vst2, vk);
                let sv = mk_some(cp.arena_mut(), bytes, vv);
                cp.arena_mut().mk_eq_typed(opt_bytes, rd, sv)
            };

            // Case 1: Reload -> `st' = pf` -> `origin_get pf k = Some v`
            let case_reload = {
                let h_eq = cp.arena_mut().mk_eq_typed(sty, vst2, s_rel);
                let a_eq = cp.assume(h_eq);
                let rel_eq = {
                    let v0 = cp.arena_mut().mk_fvar(0, sty);
                    let lhs = mk_origin_crash_step(cp.arena_mut(), v0, reload);
                    let schema = cp.arena_mut().mk_eq_typed(sty, lhs, v0);
                    cp.use_lemma(crash_reload_eq, schema, vec![], vec![(0, sty, pf)])?
                };
                let st2_eq_pf = cp.trans(a_eq, rel_eq)?;
                let rk = cp.refl(vk)?;
                let g_eq1 = cp.app2_eq(get_c, st2_eq_pf, rk)?;
                let g_same = {
                    let v0 = cp.arena_mut().mk_fvar(0, sty);
                    let v1 = cp.arena_mut().mk_fvar(1, bytes);
                    let v2 = cp.arena_mut().mk_fvar(2, bytes);
                    let lhs = mk_origin_get(
                        cp.arena_mut(),
                        mk_origin_put_flush(cp.arena_mut(), v0, v1, v2),
                        v1,
                    );
                    let rhs = mk_some(cp.arena_mut(), bytes, v2);
                    let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
                    cp.use_lemma(
                        put_flush_get_same,
                        schema,
                        vec![],
                        vec![(0, sty, vst), (1, bytes, vk), (2, bytes, vv)],
                    )?
                };
                let fin = cp.trans(g_eq1, g_same)?;
                cp.disch(&l, h_eq, fin)?
            };

            // Case 2: Evict -> `origin_evicted st' = True`, contradicts `origin_evicted st' = False`!
            let case_evict = {
                let h_eq = cp.arena_mut().mk_eq_typed(sty, vst2, s_ev);
                let a_eq = cp.assume(h_eq);
                let ev_c = cp.arena_mut().mk_const0(C_ORIGIN_EVICTED);
                let ev_eq1 = cp.app_eq(ev_c, a_eq)?;
                let ev_true = {
                    let v0 = cp.arena_mut().mk_fvar(0, sty);
                    let se = mk_origin_crash_step(cp.arena_mut(), v0, evict);
                    let lhs = mk_origin_evicted(cp.arena_mut(), se);
                    let ct = mk_c_true(cp.arena_mut());
                    let schema = cp.arena_mut().mk_eq_typed(b, lhs, ct);
                    cp.use_lemma(evict_sets_evicted, schema, vec![], vec![(0, sty, pf)])?
                };
                let ev2_eq_true = cp.trans(ev_eq1, ev_true)?;
                let true_eq_ev2 = cp.sym(ev2_eq_true)?;
                let true_eq_false = cp.trans(true_eq_ev2, a_not_ev)?;
                let t_step = cp.truth(&l);
                let f_step = cp.eq_mp(true_eq_false, t_step)?;
                let goal = cp.false_elim(&l, f_step, rd_goal)?;
                cp.disch(&l, h_eq, goal)?
            };

            let rd_ok = cp.or_elim(&l, cr_disj, case_reload, case_evict)?;
            let imp_inner = cp.disch(&l, not_ev_hyp, rd_ok)?;
            let imp_outer = cp.disch(&l, cr_hyp, imp_inner)?;
            let all_st2 = cp.forall_intro(&l, 4, sty, imp_outer)?;

            let blo_unf = {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let v1 = cp.arena_mut().mk_fvar(1, rf_ty);
                let v2 = cp.arena_mut().mk_fvar(2, bytes);
                let v3 = cp.arena_mut().mk_fvar(3, bytes);
                let v4 = cp.arena_mut().mk_fvar(4, sty);
                let lhs = mk_browser_local_only(cp.arena_mut(), v0, v1, v2, v3);
                let cr = mk_origin_crash(cp.arena_mut(), v0, v4);
                let e4 = mk_origin_evicted(cp.arena_mut(), v4);
                let ne4 = cp.arena_mut().mk_eq_typed(b, e4, cf);
                let rd = mk_app2(cp.arena_mut(), v1, v4, v2);
                let sv_v = mk_some(cp.arena_mut(), bytes, v3);
                let eq_rd = cp.arena_mut().mk_eq_typed(opt_bytes, rd, sv_v);
                let inner = mk_c_imp(cp.arena_mut(), ne4, eq_rd);
                let imp = mk_c_imp(cp.arena_mut(), cr, inner);
                let rhs = mk_c_forall(cp.arena_mut(), 4, sty, imp);
                let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
                cp.use_lemma(
                    browser_local_only_unfold,
                    schema,
                    vec![],
                    vec![
                        (0, sty, pf),
                        (1, rf_ty, get_c),
                        (2, bytes, vk),
                        (3, bytes, vv),
                    ],
                )?
            };
            let body = cp.eq_mp_rev(blo_unf, all_st2)?;
            cp.forall_intro_many(&l, &[(0, sty), (1, bytes), (2, bytes)], body)
        })?;

    // Theorem 5 (SurvivesTabReload):
    //   ∀ st k v. SurvivesTabReload (origin_put_flush st k v) origin_get k v
    let origin_put_flush_survives_tab_reload =
        admit_factored_thm(core, register_origin_storage_sigs, |cp| {
            let b = cp.arena().ty_bool();
            let sty = ty_origin_state(cp.arena_mut());
            let bytes = ty_bytes(cp.arena_mut());
            let opt_bytes = ty_option(cp.arena_mut(), bytes);
            let rf_ty = ty_fun_many(cp.arena_mut(), &[sty, bytes], opt_bytes);

            let vst = cp.arena_mut().mk_fvar(0, sty);
            let vk = cp.arena_mut().mk_fvar(1, bytes);
            let vv = cp.arena_mut().mk_fvar(2, bytes);
            let pf = mk_origin_put_flush(cp.arena_mut(), vst, vk, vv);
            let get_c = cp.arena_mut().mk_const0(C_ORIGIN_GET);
            let reload = mk_origin_reload(cp.arena_mut());

            let rel_eq = {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let lhs = mk_origin_crash_step(cp.arena_mut(), v0, reload);
                let schema = cp.arena_mut().mk_eq_typed(sty, lhs, v0);
                cp.use_lemma(crash_reload_eq, schema, vec![], vec![(0, sty, pf)])?
            };
            let rk = cp.refl(vk)?;
            let g_eq1 = cp.app2_eq(get_c, rel_eq, rk)?;
            let g_same = {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let v1 = cp.arena_mut().mk_fvar(1, bytes);
                let v2 = cp.arena_mut().mk_fvar(2, bytes);
                let lhs = mk_origin_get(
                    cp.arena_mut(),
                    mk_origin_put_flush(cp.arena_mut(), v0, v1, v2),
                    v1,
                );
                let rhs = mk_some(cp.arena_mut(), bytes, v2);
                let schema = cp.arena_mut().mk_eq_typed(opt_bytes, lhs, rhs);
                cp.use_lemma(
                    put_flush_get_same,
                    schema,
                    vec![],
                    vec![(0, sty, vst), (1, bytes, vk), (2, bytes, vv)],
                )?
            };
            let eq_ok = cp.trans(g_eq1, g_same)?;

            let str_unf = {
                let v0 = cp.arena_mut().mk_fvar(0, sty);
                let v1 = cp.arena_mut().mk_fvar(1, rf_ty);
                let v2 = cp.arena_mut().mk_fvar(2, bytes);
                let v3 = cp.arena_mut().mk_fvar(3, bytes);
                let lhs = mk_survives_tab_reload(cp.arena_mut(), v0, v1, v2, v3);
                let sr = mk_origin_crash_step(cp.arena_mut(), v0, reload);
                let rd = mk_app2(cp.arena_mut(), v1, sr, v2);
                let sv = mk_some(cp.arena_mut(), bytes, v3);
                let rhs = cp.arena_mut().mk_eq_typed(opt_bytes, rd, sv);
                let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
                cp.use_lemma(
                    survives_tab_reload_unfold,
                    schema,
                    vec![],
                    vec![
                        (0, sty, pf),
                        (1, rf_ty, get_c),
                        (2, bytes, vk),
                        (3, bytes, vv),
                    ],
                )?
            };
            let body = cp.eq_mp_rev(str_unf, eq_ok)?;
            cp.forall_intro_many(&l, &[(0, sty), (1, bytes), (2, bytes)], body)
        })?;

    // Theorem 6 (Monotonic relaxation):
    //   ∀ st rf k v. OriginDurableOnAck st rf k v ==> BrowserLocalOnly st rf k v
    let durable_on_ack_implies_browser_local_only =
        admit_factored_thm(core, register_origin_storage_sigs, |cp| {
            let b = cp.arena().ty_bool();
            let sty = ty_origin_state(cp.arena_mut());
            let bytes = ty_bytes(cp.arena_mut());
            let opt_bytes = ty_option(cp.arena_mut(), bytes);
            let rf_ty = ty_fun_many(cp.arena_mut(), &[sty, bytes], opt_bytes);

            let vst = cp.arena_mut().mk_fvar(0, sty);
            let vrf = cp.arena_mut().mk_fvar(1, rf_ty);
            let vk = cp.arena_mut().mk_fvar(2, bytes);
            let vv = cp.arena_mut().mk_fvar(3, bytes);
            let vst2 = cp.arena_mut().mk_fvar(4, sty);

            let dur_tm = mk_origin_durable_on_ack(cp.arena_mut(), vst, vrf, vk, vv);
            let a_dur = cp.assume(dur_tm);
            let cr = mk_origin_crash(cp.arena_mut(), vst, vst2);
            let rd = mk_app2(cp.arena_mut(), vrf, vst2, vk);
            let sv = mk_some(cp.arena_mut(), bytes, vv);
            let eq_rd = cp.arena_mut().mk_eq_typed(opt_bytes, rd, sv);
            let cf = mk_c_false(cp.arena_mut());
            let ev2 = mk_origin_evicted(cp.arena_mut(), vst2);
            let not_ev = cp.arena_mut().mk_eq_typed(b, ev2, cf);

            let dur_unf = {
                let imp = mk_c_imp(cp.arena_mut(), cr, eq_rd);
                let rhs = mk_c_forall(cp.arena_mut(), 4, sty, imp);
                let schema = cp.arena_mut().mk_eq_typed(b, dur_tm, rhs);
                cp.ref_thm(durable_on_ack_unfold, schema)
            };
            let all_st = cp.eq_mp(dur_unf, a_dur)?;
            let imp_st2 = cp.forall_elim(&l, sty, all_st, vst2)?;
            let a_cr = cp.assume(cr);
            let rd_ok = cp.mp(&l, imp_st2, a_cr)?;
            let inner = cp.disch(&l, not_ev, rd_ok)?;
            let outer = cp.disch(&l, cr, inner)?;
            let all_blo = cp.forall_intro(&l, 4, sty, outer)?;

            let blo_tm = mk_browser_local_only(cp.arena_mut(), vst, vrf, vk, vv);
            let blo_unf = {
                let inner_tm = mk_c_imp(cp.arena_mut(), not_ev, eq_rd);
                let imp_tm = mk_c_imp(cp.arena_mut(), cr, inner_tm);
                let rhs = mk_c_forall(cp.arena_mut(), 4, sty, imp_tm);
                let schema = cp.arena_mut().mk_eq_typed(b, blo_tm, rhs);
                cp.ref_thm(browser_local_only_unfold, schema)
            };
            let blo_ok = cp.eq_mp_rev(blo_unf, all_blo)?;
            let imp = cp.disch(&l, dur_tm, blo_ok)?;
            cp.forall_intro_many(&l, &[(0, sty), (1, rf_ty), (2, bytes), (3, bytes)], imp)
        })?;

    Ok(OriginStorageHashes {
        bv,
        origin_state_rec,
        crash_kind_enum,
        empty_kv_def,
        empty_kv_unfold,
        kv_set_def,
        kv_set_unfold,
        put_flush_def,
        put_flush_unfold,
        set_persisted_def,
        set_persisted_unfold,
        origin_get_def,
        origin_get_unfold,
        remote_commit_ack_def,
        remote_commit_ack_unfold,
        read_with_remote_def,
        read_with_remote_unfold,
        crash_step_def,
        crash_step_unfold,
        crash_rel_def,
        crash_rel_unfold,
        durable_on_ack_def,
        durable_on_ack_unfold,
        browser_local_only_def,
        browser_local_only_unfold,
        survives_tab_reload_def,
        survives_tab_reload_unfold,
        kv_set_same,
        kv_set_other,
        crash_reload_eq,
        crash_evict_eq,
        evict_wipes_kv,
        evict_sets_evicted,
        evict_preserves_remote_ack,
        put_flush_get_same,
        put_flush_evicted_false,
        evictable_origin_cannot_satisfy_durable_on_ack,
        evictable_origin_persisted_hint_cannot_satisfy_durable_on_ack,
        evictable_origin_with_remote_ack_durable,
        browser_local_only_contract_allows_eviction,
        origin_put_flush_survives_tab_reload,
        durable_on_ack_implies_browser_local_only,
    })
}
