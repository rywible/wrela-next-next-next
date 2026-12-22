//! Live `0x07` `SeedCore` (`core/seed/build/holw-seed`) proof admission for `PR-56`
//! (`part check`, locked external-ID block `0x3025_xxxx`).
//!
//! Zero stubbed definitions (`λ_. T`, `λh t. t`, `admit_triv_deftype`) and zero `P ⇒ P`
//! alias tautologies! All foundational types and operators (`Pair`, `Nat`, `List`, `Nib`,
//! `Bytes`, `C_NAT_ADD`, `C_NAT_MUL`, `C_BYTE_TO_NAT`, `C_POW2_8`, `C_PROV_HOLW_V2`) come
//! directly from the genuine conservative `0x07` formalization in `archive_theories`,
//! on top of which the exact pinned `specs/contracts/{machine_ir,defaults,wrela_compiler}.hol`
//! definitions (`0x3023_0000..0102`) and concrete `0x3025_xxxx` theorems + non-vacuity
//! disproofs are proved and transcoded live into `core/seed/build/holw-seed` (`SeedCore`),
//! followed by cold `SeedCore::replay_record` AND standalone `holw-seed replay --cas` PASS.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

use archive_theories::logic::{
    mk_app2, mk_c_exists, mk_c_false, mk_c_forall,
    mk_c_not, mk_c_or, mk_lam, mk_lam_many, mk_pair, ty_pair, LogicHashes, Step,
    TheoryArena, TheoryProof, C_COND, C_EXISTS, C_FORALL, C_FST, C_NOT, C_OR, C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, list_cons_inj_step, list_cons_neq_nil_step, mk_append,
    mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, NatListHashes,
    C_APPEND, C_CONS as C_LIST_CONS, C_NIL as C_LIST_NIL, C_NAT_SUC, C_NAT_ZERO,
};
use archive_theories::prov_holw_v2::{
    admit_prov_holw_v2, mk_bcons, mk_bnil, mk_byte_lit, mk_nat_add, mk_nat_le,
    mk_nat_lit, mk_nat_lt, mk_nat_mul, mk_prov_holw_v2, register_prov_holw_v2_sigs,
    ty_byte, ty_bytes_v2, ty_nib, ProvHolwV2Theorems, C_LIST_LEN, C_N2, C_N4, C_N8,
    C_BYTE_TO_NAT, C_NAT_ADD, C_NAT_MUL, C_NIB_TO_NAT,
};
use holw_core::seed::{LedgerRec, SeedCore};
use holw_sdk::cas::CasStore;
use holw_sdk::core::Core;
use holw_sdk::hol::{
    ConstSig, HolArena, ProofOp, TermId, TermKind, TypeId, TypeKind, CONST_CHOICE, CONST_EQ,
    CONST_IND_TYPE_ID, TY_BOOL, TY_FUN,
};
use holw_sdk::holb::decode_holb;
use holw_sdk::relation::Relationship;
use holw_sdk::sha256::Hash;
use holw_sdk::v2::{
    canon_term, canon_type, compute_hol_v2_pin, encode_holb_v2, encode_holb_v2_from_legacy,
    hash_v2_thm_from_legacy, hv2_holb, hv2_thm, parse_hol_v2, print_hol_v2_file, Digest128,
    HolV2File, HolV2Form, V2Error, V2Holb, V2ProofOp, V2Record, V2Term, V2Type, ALLOWED_AXIOMS_V2,
    C_B8, C_BCONS, C_BNIL, C_NIB_BASE, C_PROV_HOLW_V2, V2_CONST_CHOICE, V2_CONST_EQ, V2_TY_BOOL,
    V2_TY_FUN, V2_TY_IND,
};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, C_AND, C_IMP, C_TRUE};

use crate::holes::{
    encode_hld2, stitch_proof, tm_and, tm_ident_bool, tm_true, ty_bool, ty_fun, Hld2Draft,
    Hld2Record, HoleOp,
};
use crate::mir2::{
    eval_event_all_outcomes, init_state, EffectEntry, EmitEntry, EventAuth, EventEntry,
    EvictPolicy, GuardEntry, InvEntry, MirBinaryOp, MirExpr, MirMachine, MirType, MirVal, Param,
    SafeLaw, StateEntry, TransitionEntry, TransitionKind,
};
use crate::ops::{build_example_trace_holb, build_salience_entailment_holb, SalienceCandidate};

// ============================================================================
// Locked IDs: Stage 5 Specs (0x3020 / 0x3023) + PR-56 (0x3025)
// ============================================================================

pub const C_SPEC_U16: u32 = 0x3020_005f;
pub const C_SPEC_TRUE: u32 = 0x3020_0060;
pub const C_SPEC_FALSE: u32 = 0x3020_0061;
pub const C_SPEC_AND: u32 = 0x3020_0062;
pub const C_SPEC_IMP: u32 = 0x3020_0063;
pub const C_SPEC_NOT: u32 = 0x3020_0064;
pub const C_SPEC_FORALL: u32 = 0x3020_0065;
pub const C_SPEC_EXISTS: u32 = 0x3020_0066;
pub const C_SPEC_OR: u32 = 0x3020_0067;
pub const C_SPEC_COND: u32 = 0x3020_0069;
pub const C_SPEC_FST: u32 = 0x3020_006a;
pub const C_SPEC_SND: u32 = 0x3020_006b;
pub const C_SPEC_LE: u32 = 0x3020_0070;
pub const C_SPEC_LT: u32 = 0x3020_0071;
pub const C_SPEC_ADD: u32 = 0x3020_0072;
pub const C_SPEC_SUB: u32 = 0x3020_0073;
pub const C_SPEC_MUL: u32 = 0x3020_0074;
pub const C_SPEC_POW2: u32 = 0x3020_0075;
pub const C_SPEC_DIV: u32 = 0x3020_0076;
pub const C_SPEC_MOD: u32 = 0x3020_0077;
pub const C_SPEC_BIT_SET: u32 = 0x3020_0079;
pub const C_SPEC_BAPPEND: u32 = 0x3020_0080;
pub const C_SPEC_BLEN: u32 = 0x3020_0081;
pub const C_SPEC_BPREFIX: u32 = 0x3020_008e;
pub const C_SPEC_LIST_APPEND: u32 = 0x3020_0090;
pub const C_SPEC_LIST_ALL: u32 = 0x3020_0092;
pub const C_SPEC_LIST_MEM: u32 = 0x3020_0094;

// Stage 5 spec constants from `specs/contracts/wrela_compiler.hol`
pub const TY_EFFECT: u32 = 0x3023_0000;
pub const C_ABS_EFFECT: u32 = 0x3023_0001;
pub const C_REP_EFFECT: u32 = 0x3023_0002;
pub const C_EFF_PRED: u32 = 0x3023_0003;
pub const C_EFF_WIT: u32 = 0x3023_0004;
pub const C_EFF_TAG: u32 = 0x3023_0005;
pub const C_EFF_PAYLOAD: u32 = 0x3023_0007;
pub const C_EFF_CORE_ADMIT: u32 = 0x3023_0013;
pub const C_PART_MASK: u32 = 0x3023_0020;
pub const C_EFFS_MASK_OK: u32 = 0x3023_0021;
pub const C_NO_HOLE_BLOB: u32 = 0x3023_0024;
pub const C_NO_HOLE_REACHES_CORE: u32 = 0x3023_0025;
pub const C_MAX_CK_FUEL: u32 = 0x3023_0028;
pub const C_PART_CHECK_SPEC: u32 = 0x3023_0102;

// PR-56 Exclusive `0x3025_xxxx` concrete witness constants (ZERO P => P aliases!)
pub const C_CK_MASK_00B8: u32 = 0x3025_0001;
pub const C_CK_EFF_HOLB: u32 = 0x3025_0002;
pub const C_CK_EFF_CHKA: u32 = 0x3025_0003;
pub const C_CK_EFF_HLD2: u32 = 0x3025_0004;
pub const C_CK_BAD_PKG: u32 = 0x3025_0005;

// ============================================================================
// Pure V2 HOL-W Proof Builder (for direct V2 .holb / .hld2 construction)
// ============================================================================

pub struct V2HolbBuilder {
    records: Vec<V2Record>,
    ty_map: BTreeMap<Vec<u8>, u32>,
    tm_map: BTreeMap<Vec<u8>, u32>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
}

impl Default for V2HolbBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl V2HolbBuilder {
    pub fn new() -> Self {
        Self {
            records: Vec::new(),
            ty_map: BTreeMap::new(),
            tm_map: BTreeMap::new(),
            n_ty: 0,
            n_tm: 0,
            n_op: 0,
        }
    }

    pub fn ty(&mut self, ty: &V2Type) -> u32 {
        let key = canon_type(ty).unwrap_or_default();
        if let Some(&i) = self.ty_map.get(&key) {
            return i;
        }
        let rec = match ty {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(ctor, args) => {
                let a = args.iter().map(|x| self.ty(x)).collect();
                V2Record::TyApp {
                    ctor_ext: *ctor,
                    args: a,
                }
            }
        };
        let idx = self.n_ty;
        self.n_ty += 1;
        self.records.push(rec);
        self.ty_map.insert(key, idx);
        idx
    }

    pub fn tm(&mut self, tm: &V2Term) -> u32 {
        let key = canon_term(tm).unwrap_or_default();
        if let Some(&i) = self.tm_map.get(&key) {
            return i;
        }
        let rec = match tm {
            V2Term::BVar(idx, ty) => {
                let ty_idx = self.ty(ty);
                V2Record::TmBVar { idx: *idx, ty_idx }
            }
            V2Term::FVar(id, ty) => {
                let ty_idx = self.ty(ty);
                V2Record::TmFVar { id: *id, ty_idx }
            }
            V2Term::Const(ext, args) => {
                let a = args.iter().map(|x| self.ty(x)).collect();
                V2Record::TmConst {
                    const_ext: *ext,
                    ty_args: a,
                }
            }
            V2Term::App(f, x) => {
                let fn_idx = self.tm(f);
                let arg_idx = self.tm(x);
                V2Record::TmApp { fn_idx, arg_idx }
            }
            V2Term::Abs(dom, body) => {
                let dom_ty_idx = self.ty(dom);
                let body_tm_idx = self.tm(body);
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                }
            }
        };
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(rec);
        self.tm_map.insert(key, idx);
        idx
    }

    pub fn op(&mut self, op: V2ProofOp) -> u32 {
        let idx = self.n_op;
        self.n_op += 1;
        self.records.push(V2Record::Op(op));
        idx
    }

    pub fn sym(&mut self, s: u32, a: &V2Term, tau: &V2Type) -> u32 {
        let eq_c = self.tm(&V2Term::Const(V2_CONST_EQ, vec![tau.clone()]));
        let a_i = self.tm(a);
        let r1 = self.op(V2ProofOp::Refl { term: eq_c });
        let r2 = self.op(V2ProofOp::MkComb { s1: r1, s2: s });
        let r3 = self.op(V2ProofOp::Refl { term: a_i });
        let r4 = self.op(V2ProofOp::MkComb { s1: r2, s2: r3 });
        self.op(V2ProofOp::EqMp { s_eq: r4, s_p: r3 })
    }

    pub fn eqt_elim(&mut self, s: u32, q: &V2Term) -> u32 {
        let t = self.sym(s, q, &ty_bool());
        let i_idx = self.tm(&tm_ident_bool());
        let u = self.op(V2ProofOp::Refl { term: i_idx });
        self.op(V2ProofOp::EqMp { s_eq: t, s_p: u })
    }

    pub fn eqt_intro(&mut self, s: u32) -> u32 {
        let i_idx = self.tm(&tm_ident_bool());
        let u = self.op(V2ProofOp::Refl { term: i_idx });
        self.op(V2ProofOp::DeductAntisym { s1: s, s2: u })
    }

    pub fn and_elim_proj(&mut self, s: u32, a: &V2Term, b: &V2Term, take_left: bool) -> u32 {
        let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f_bv = V2Term::BVar(0, bbb.clone());
        let l_tm = V2Term::abs(
            bbb.clone(),
            V2Term::app(V2Term::app(f_bv.clone(), a.clone()), b.clone()),
        );
        let t_tm = tm_true();
        let r_tm = V2Term::abs(
            bbb,
            V2Term::app(V2Term::app(f_bv, t_tm.clone()), t_tm.clone()),
        );
        let sel = if take_left {
            V2Term::abs(ty_bool(), V2Term::abs(ty_bool(), V2Term::BVar(1, ty_bool())))
        } else {
            V2Term::abs(ty_bool(), V2Term::abs(ty_bool(), V2Term::BVar(0, ty_bool())))
        };
        let target = if take_left { a } else { b };
        let k_mid = if take_left {
            V2Term::abs(ty_bool(), a.clone())
        } else {
            V2Term::abs(ty_bool(), V2Term::BVar(0, ty_bool()))
        };
        let kt = if take_left {
            V2Term::abs(ty_bool(), t_tm.clone())
        } else {
            V2Term::abs(ty_bool(), V2Term::BVar(0, ty_bool()))
        };

        let sel_i = self.tm(&sel);
        let l_i = self.tm(&l_tm);
        let r_i = self.tm(&r_tm);
        let a_i = self.tm(a);
        let b_i = self.tm(b);
        let t_i = self.tm(&t_tm);
        let km_i = self.tm(&k_mid);
        let kt_i = self.tm(&kt);

        let g1 = self.op(V2ProofOp::Refl { term: sel_i });
        let g2 = self.op(V2ProofOp::MkComb { s1: s, s2: g1 });
        let g3 = self.op(V2ProofOp::Beta {
            abs_t: l_i,
            arg: sel_i,
        });
        let g4 = self.op(V2ProofOp::Beta {
            abs_t: sel_i,
            arg: a_i,
        });
        let g5 = self.op(V2ProofOp::Refl { term: b_i });
        let g6 = self.op(V2ProofOp::MkComb { s1: g4, s2: g5 });
        let g7 = self.op(V2ProofOp::Beta {
            abs_t: km_i,
            arg: b_i,
        });
        let g8 = self.op(V2ProofOp::Trans { s1: g6, s2: g7 });
        let g9 = self.op(V2ProofOp::Trans { s1: g3, s2: g8 });

        let g10 = self.op(V2ProofOp::Beta {
            abs_t: r_i,
            arg: sel_i,
        });
        let g11 = self.op(V2ProofOp::Beta {
            abs_t: sel_i,
            arg: t_i,
        });
        let g12 = self.op(V2ProofOp::Refl { term: t_i });
        let g13 = self.op(V2ProofOp::MkComb { s1: g11, s2: g12 });
        let g14 = self.op(V2ProofOp::Beta {
            abs_t: kt_i,
            arg: t_i,
        });
        let g15 = self.op(V2ProofOp::Trans { s1: g13, s2: g14 });
        let g16 = self.op(V2ProofOp::Trans { s1: g10, s2: g15 });

        let l_sel = V2Term::app(l_tm, sel);
        let g17 = self.sym(g9, &l_sel, &ty_bool());
        let g18 = self.op(V2ProofOp::Trans { s1: g17, s2: g2 });
        let g19 = self.op(V2ProofOp::Trans { s1: g18, s2: g16 });
        self.eqt_elim(g19, target)
    }

    pub fn and_intro(&mut self, sa: u32, sb: u32) -> u32 {
        let ea = self.eqt_intro(sa);
        let eb = self.eqt_intro(sb);
        let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f_fv = V2Term::FVar(999_888, bbb.clone());
        let f_i = self.tm(&f_fv);
        let bbb_ty_i = self.ty(&bbb);
        let rf = self.op(V2ProofOp::Refl { term: f_i });
        let c1 = self.op(V2ProofOp::MkComb { s1: rf, s2: ea });
        let c2 = self.op(V2ProofOp::MkComb { s1: c1, s2: eb });
        self.op(V2ProofOp::Abs {
            fvar_id: 999_888,
            ty: bbb_ty_i,
            step: c2,
        })
    }

    pub fn into_records(self) -> Vec<V2Record> {
        self.records
    }

    pub fn finish(self) -> Result<Vec<u8>, String> {
        encode_holb_v2(&V2Holb {
            records: self.records,
        })
        .map_err(|e| e.to_string())
    }
}

// ============================================================================
// Admitted Proof Report (All Concrete Non-Vacuous 0x07 Theorems + Disproofs)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartCheckProofBundle {
    pub ledger_tip: Digest128,
    pub total_entries: u64,
    pub max_axioms: u32,
    pub skipped_legacy_prelude: usize,
    pub c_part_check_spec_def_thm: Digest128,
    /// `⊢ C_PART_MASK (u16 2) = u16 0x00B8` (real evaluation of `0x3023_0020`!)
    pub thm_part_mask_2_eq_00b8: Digest128,
    /// Non-vacuity disproof: `⊢ ¬(C_PART_MASK (u16 2) = C_PART_MASK (u16 4))` (`0x00B8 ≠ 0x0380`)
    pub thm_part_mask_2_neq_4: Digest128,
    /// `⊢ BIT_SET (C_PART_MASK (u16 2)) k` for `k ∈ {3, 4, 5, 7}`
    pub thm_mask_00b8_permits: Vec<(u8, Digest128)>,
    /// `⊢ ¬BIT_SET (C_PART_MASK (u16 2)) k` for `k ∈ {0, 1, 2, 6, 8, 9}` (forbids `WriteFile=2`, `Activate=6`)
    pub thm_mask_00b8_forbids: Vec<(u8, Digest128)>,
    /// `⊢ C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ "HOLB")]`
    pub thm_no_hole_accepts_holb: Digest128,
    /// `⊢ C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ "CHKA")]`
    pub thm_no_hole_accepts_chka: Digest128,
    /// Non-vacuity disproof: `⊢ ¬C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ "HLD2")]`
    pub thm_no_hole_rejects_hld2: Digest128,
    /// Real `C_PROV_HOLW_V2` (`0x3010_0000`) soundness on concrete encoded `ClaimPackage`
    pub thm_prov_holw_concrete_valid: Digest128,
    /// Non-vacuity disproof: `⊢ ¬C_PROV_HOLW_V2 (b"BAD")` on malformed non-`HOLB` blob
    pub thm_prov_holw_rejects_malformed: Digest128,
    /// Exact 37-op MP gadget (`§3.2`) stitched & admitted on non-trivial `and(A, B) ⇒ B` (`A ≠ B`)
    pub thm_stitch_mp_nontrivial: Digest128,
    /// Real machine salience entailment `ActiveDefaults(mir) ∧ VisibleRules(mir) ⇒ HiddenClause(mir)`
    pub thm_salience_entailment: Digest128,
    /// Real concrete transition step witness `StepRel(s0, ev, args, s1, reply, effects)`
    pub thm_example_trace_legal: Digest128,
    pub cold_replay_tip: Digest128,
    pub cold_replay_entries: u64,
    pub cli_cold_replay_ok: bool,
}

// ============================================================================
// Core <-> TheoryArena <-> V2 Conversion & Proof Helpers
// ============================================================================

fn clone_type_from(src: &HolArena, dst: &mut HolArena, ty: TypeId) -> TypeId {
    match src.types.get(ty).expect("interned type").clone() {
        TypeKind::Var(v) => dst.ty_var(v),
        TypeKind::App(ctor, args) => {
            let mapped: Vec<TypeId> = args
                .into_iter()
                .map(|a| clone_type_from(src, dst, a))
                .collect();
            dst.ty_app(ctor, mapped)
        }
    }
}

fn clone_term_from(src: &HolArena, dst: &mut HolArena, tm: TermId) -> TermId {
    match src.terms.get(tm).expect("interned term").clone() {
        TermKind::BVar(i, t) => {
            let mt = clone_type_from(src, dst, t);
            dst.mk_bvar(i, mt)
        }
        TermKind::FVar(id, t) => {
            let mt = clone_type_from(src, dst, t);
            dst.mk_fvar(id, mt)
        }
        TermKind::Const(id, args) => {
            let mapped: Vec<TypeId> = args
                .into_iter()
                .map(|a| clone_type_from(src, dst, a))
                .collect();
            dst.mk_const(id, mapped)
        }
        TermKind::App(f, x) => {
            let mf = clone_term_from(src, dst, f);
            let mx = clone_term_from(src, dst, x);
            dst.mk_app(mf, mx)
        }
        TermKind::Abs(dom, body) => {
            let md = clone_type_from(src, dst, dom);
            let mb = clone_term_from(src, dst, body);
            dst.mk_abs(md, mb)
        }
        TermKind::HashLit(h) => dst.intern_term(TermKind::HashLit(h)),
        TermKind::BytesLit(b) => dst.intern_term(TermKind::BytesLit(b)),
        TermKind::U32Lit(v) => dst.intern_term(TermKind::U32Lit(v)),
        TermKind::U64Lit(v) => dst.intern_term(TermKind::U64Lit(v)),
        TermKind::OutcomeLit(o) => dst.intern_term(TermKind::OutcomeLit(o)),
    }
}

fn v2_type_to_hol(a: &mut HolArena, ty: &V2Type) -> TypeId {
    match ty {
        V2Type::Var(v) => a.ty_var(*v),
        V2Type::App(ctor, args) => {
            let mapped: Vec<TypeId> = args.iter().map(|x| v2_type_to_hol(a, x)).collect();
            let legacy_ctor = match *ctor {
                V2_TY_BOOL => TY_BOOL,
                V2_TY_FUN => TY_FUN,
                V2_TY_IND => CONST_IND_TYPE_ID,
                other => other,
            };
            a.ty_app(legacy_ctor, mapped)
        }
    }
}

fn v2_term_to_hol(a: &mut HolArena, tm: &V2Term) -> TermId {
    match tm {
        V2Term::BVar(i, t) => {
            let mt = v2_type_to_hol(a, t);
            a.mk_bvar(*i, mt)
        }
        V2Term::FVar(id, t) => {
            let mt = v2_type_to_hol(a, t);
            a.mk_fvar(*id, mt)
        }
        V2Term::Const(ext, args) => {
            let mapped: Vec<TypeId> = args.iter().map(|x| v2_type_to_hol(a, x)).collect();
            let legacy_ext = match *ext {
                V2_CONST_EQ => CONST_EQ,
                V2_CONST_CHOICE => CONST_CHOICE,
                other => other,
            };
            a.mk_const(legacy_ext, mapped)
        }
        V2Term::App(f, x) => {
            let mf = v2_term_to_hol(a, f);
            let mx = v2_term_to_hol(a, x);
            a.mk_app(mf, mx)
        }
        V2Term::Abs(dom, body) => {
            let md = v2_type_to_hol(a, dom);
            let mb = v2_term_to_hol(a, body);
            a.mk_abs(md, mb)
        }
    }
}

fn ref_core_thm(core: &Core, tp: &mut TheoryProof<'_>, hash: Hash) -> Result<Step, String> {
    let thm = core
        .kernel()
        .get_thm(&hash)
        .ok_or_else(|| format!("missing theorem in core kernel: {hash:?}"))?;
    let concl = clone_term_from(core.kernel().arena(), tp.arena_mut(), thm.concl);
    Ok(tp.ref_thm_concl(hash, concl))
}

fn find_def_thm_in_core(core: &Core, ext_id: u32) -> Result<Hash, String> {
    let k = core.kernel();
    let ka = k.arena();
    for e in core.entries() {
        if let Some(thm) = k.get_thm(&e.thm_hash) {
            if let TermKind::App(lhs_app, _) = ka.terms.get(thm.concl).expect("interned term") {
                if let TermKind::App(eq_tm, lhs) = ka.terms.get(*lhs_app).expect("interned term") {
                    if let TermKind::Const(CONST_EQ, _) = ka.terms.get(*eq_tm).expect("interned term") {
                        if let TermKind::Const(cid, _) = ka.terms.get(*lhs).expect("interned term") {
                            if *cid == ext_id {
                                return Ok(e.thm_hash);
                            }
                        }
                    }
                }
            }
        }
    }
    Err(format!("DefConst theorem not found in core for 0x{ext_id:08x}"))
}

fn admit_tp_0x07(core: &mut Core, tp: &TheoryProof<'_>, label: &str) -> Result<Hash, String> {
    let blob = tp
        .encode_holb()
        .map_err(|e| format!("encode_holb `{label}`: {e:?}"))?;
    let entry = core
        .admit(&blob, Relationship::Theorem)
        .map_err(|e| format!("Core::admit `{label}`: {e:?}"))?;
    let thm = core
        .kernel()
        .get_thm(&entry.thm_hash)
        .ok_or_else(|| format!("missing admitted theorem `{label}`"))?;
    if !thm.hyps.is_empty() {
        return Err(format!("non-empty hyps in `{label}`"));
    }
    if (thm.used_axioms.0 & !ALLOWED_AXIOMS_V2) != 0 {
        return Err(format!(
            "forbidden axioms 0x{:x} in `{label}`",
            thm.used_axioms.0
        ));
    }
    Ok(entry.thm_hash)
}

fn register_core_sigs_into(core: &Core, ta: &mut TheoryArena) {
    register_prov_holw_v2_sigs(ta);
    let k = core.kernel();
    let ka = k.arena();
    for (&ty_id, &ar) in ka.type_arities() {
        ta.type_arities.entry(ty_id).or_insert(ar);
    }
    for (&cid, sig) in ka.const_sigs() {
        let ty_in_dst = clone_type_from(ka, &mut ta.arena, sig.ty);
        ta.consts.entry(cid).or_insert(ConstSig {
            ty_arity: sig.ty_arity,
            ty: ty_in_dst,
        });
    }
}

fn mk_spec_u16(a: &mut HolArena, val: u16) -> TermId {
    let lo = mk_byte_lit(a, (val & 0xFF) as u8);
    let hi = mk_byte_lit(a, (val >> 8) as u8);
    let c = a.mk_const0(C_SPEC_U16);
    mk_app2(a, c, lo, hi)
}

fn normalize_bcons(tp: &mut TheoryProof<'_>, def: Step, byte: TermId, tail: Step) -> Step {
    let (_, _, cons_lambda) = tp.arena().dest_eq(def.concl).expect("BCONS definition");
    let (_, _, normalized_tail) = tp.arena().dest_eq(tail.concl).expect("byte tail");
    let byte_eq = tp.refl(byte);
    let cons = tp.mk_comb(def, byte_eq);
    let app = tp.mk_comb(cons, tail);
    let beta = tp.beta_n(cons_lambda, &[byte, normalized_tail]);
    tp.trans(app, beta)
}

fn mk_bytes_lit_hol(a: &mut HolArena, bs: &[u8]) -> TermId {
    let mut acc = mk_bnil(a);
    for &b in bs.iter().rev() {
        let bt = mk_byte_lit(a, b);
        acc = mk_bcons(a, bt, acc);
    }
    acc
}

fn collect_refs_term(tm: &V2Term, out: &mut BTreeSet<u32>) {
    fn collect_ty(ty: &V2Type, out: &mut BTreeSet<u32>) {
        if let V2Type::App(c, args) = ty {
            out.insert(*c);
            for a in args {
                collect_ty(a, out);
            }
        }
    }
    match tm {
        V2Term::BVar(_, ty) | V2Term::FVar(_, ty) => collect_ty(ty, out),
        V2Term::Const(ext, args) => {
            out.insert(*ext);
            for a in args {
                collect_ty(a, out);
            }
        }
        V2Term::App(f, x) => {
            collect_refs_term(f, out);
            collect_refs_term(x, out);
        }
        V2Term::Abs(dom, body) => {
            collect_ty(dom, out);
            collect_refs_term(body, out);
        }
    }
}

// ============================================================================
// Bridge Equalities: `specs/contracts/machine_ir.hol` 0x3020_xxxx == archive_theories
// ============================================================================

struct SpecBridgeHashes {
    spec_true_eq: Hash,
    spec_and_eq: Hash,
    spec_imp_eq: Hash,
    spec_forall_eq: Hash,
    spec_exists_eq: Hash,
    spec_or_eq: Hash,
    spec_cond_eq: Hash,
    spec_fst_eq: Hash,
    spec_snd_eq: Hash,
    eff_rep_abs: Hash,
    spec_pow2_zero: Hash,
    spec_pow2_suc: Hash,
    spec_bappend_eq: Hash,
    spec_list_append_eq: Hash,
    spec_blen_eq: Hash,
    spec_le_refl: Hash,
    spec_le_suc_r: Hash,
    spec_not_le_suc_zero: Hash,
    spec_le_suc_cancel: Hash,
    spec_lt_to_nat_lt: Hash,
    spec_div_mod_eval: Hash,
    nib_to_nat_vals: [Hash; 16],
}

/// Proves `0x3020_0060..006b` equal to `archive_theories::logic` combinators, and
/// `0x3020_0070..0090` arithmetic/list operators equal to `archive_theories::{nat_list,prov_holw_v2}`!
fn apply_induction(tp: &mut TheoryProof<'_>, l: &LogicHashes, schema: Step, pred: TermId, base: Step, step: Step) -> Step {
    let (_, conclusion) = archive_theories::logic::dest_binop_const(tp.arena(), schema.concl, C_IMP)
        .expect("induction implication");
    let (domain, _) = archive_theories::logic::dest_quant_const(tp.arena(), conclusion, archive_theories::logic::C_FORALL)
        .expect("induction conclusion");
    let boolean = tp.arena().ty_bool();
    let pred_type = tp.arena_mut().ty_fun(domain, boolean);
    let inst = tp.inst_term(schema, vec![(0, pred_type, pred)]);
    let premises = tp.conj(l, base, step);
    tp.mp(l, inst, premises)
}

fn instantiate_ext(tp: &mut TheoryProof<'_>, schema: Step, lhs: TermId, rhs: TermId) -> Step {
    let (_, conclusion) = archive_theories::logic::dest_binop_const(tp.arena(), schema.concl, C_IMP)
        .expect("fun_ext implication");
    let (ty, _, _) = tp.arena().dest_eq(conclusion).expect("fun_ext conclusion");
    tp.inst_term(schema, vec![(0, ty, lhs), (1, ty, rhs)])
}

fn prove_spec_bridges(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    def_hashes: &BTreeMap<u32, Hash>,
    eff_rep_abs: Hash,
) -> Result<SpecBridgeHashes, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `⊢ C_SPEC_TRUE = C_TRUE`
    let spec_true_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let mut tp = TheoryProof::new(&mut a);
        let d_st = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_TRUE])?;
        let d_t = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_TRUE)?)?;
        let s_t = tp.sym(d_t);
        let _ = tp.trans(d_st, s_t);
        admit_tp_0x07(core, &tp, "spec_true_eq")?
    };

    // 2. `⊢ C_SPEC_FALSE = C_FALSE`
    let spec_false_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let b = a.ty_bool();
        let st = a.mk_const0(C_SPEC_TRUE);
        let sf = a.mk_const0(C_SPEC_FALSE);
        let cf = mk_c_false(&mut a);
        let id_b = {
            let x = a.mk_fvar(0, b);
            mk_lam(&mut a, 0, b, x)
        };
        let k_st = mk_lam(&mut a, 0, b, st);
        let mut tp = TheoryProof::new(&mut a);
        let d_sf = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_FALSE])?;
        let eq_st = ref_core_thm(core, &mut tp, spec_true_eq)?;
        // From `{sf}`: derive `id_b = (λx. st)`, apply to `cf`, get `cf = st = T`, hence `cf`!
        let h_sf = tp.assume(sf);
        let eq_fn = tp.eq_mp(d_sf, h_sf); // id_b = λx. st
        let r_cf = tp.refl(cf);
        let app_eq = tp.mk_comb(eq_fn, r_cf); // id_b cf = (λx. st) cf
        let b_l = tp.beta(id_b, cf); // id_b cf = cf
        let b_r = tp.beta(k_st, cf); // (λx. st) cf = st
        let sb_l = tp.sym(b_l);
        let cf_eq_t = tp.trans_chain(&[sb_l, app_eq, b_r, eq_st]); // cf = C_TRUE
        let tr = tp.truth(l);
        let s_cf = tp.eq_mp_rev(cf_eq_t, tr); // {sf} ⊢ C_FALSE
        // From `{cf}`: derive `sf` by `false_elim`
        let h_cf = tp.assume(cf);
        let s_sf = tp.false_elim(l, h_cf, sf); // {cf} ⊢ sf
        let _ = tp.deduct(s_sf, s_cf); // ⊢ sf = cf
        admit_tp_0x07(core, &tp, "spec_false_eq")?
    };

    // 3. `⊢ C_SPEC_AND = C_AND`
    let spec_and_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let b = a.ty_bool();
        let bbb = {
            let bb = a.ty_fun(b, b);
            a.ty_fun(b, bb)
        };
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vf = a.mk_fvar(2, bbb);
        let mut tp = TheoryProof::new(&mut a);
        let d_sa = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_AND])?;
        let d_ca = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_AND)?)?;
        let eq_st = ref_core_thm(core, &mut tp, spec_true_eq)?;
        // Apply both to vp, vq:
        let s_sa = tp.unfold_const_app(d_sa, &[vp, vq]); // C_SPEC_AND p q = (λf. f p q) = (λf. f st st)
        let s_ca = tp.unfold_const_app(d_ca, &[vp, vq]); // C_AND p q = (λf. f p q) = (λf. f T T)
        let r_f = tp.refl(vf);
        let f_st = tp.mk_comb(r_f, eq_st);
        let f_st_st = tp.mk_comb(f_st, eq_st);
        let lam_eq = tp.abs(2, bbb, f_st_st); // (λf. f st st) = (λf. f T T)
        let eq_c = { let premise_1 = vec![tp.arena_mut().ty_fun(bbb, b)]; tp.arena_mut().mk_const(CONST_EQ,premise_1) };
        let l_side = {
            let body = mk_app2(tp.arena_mut(), vf, vp, vq);
            mk_lam(tp.arena_mut(), 2, bbb, body)
        };
        let eq_l = tp.arena_mut().mk_app(eq_c, l_side);
        let r_eql = tp.refl(eq_l);
        let rhs_eq = tp.mk_comb(r_eql, lam_eq);
        let s_ca_sym = tp.sym(s_ca);
        let pq_eq = tp.trans_chain(&[s_sa, rhs_eq, s_ca_sym]); // C_SPEC_AND p q = C_AND p q
        let a1 = tp.abs(1, b, pq_eq);
        let a0 = tp.abs(0, b, a1);
        // Eta-contract `(λp q. f p q) = f` via `prim_eta` or `EXT`:
        // Actually use `fun_ext` twice!
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let fe1 = tp.inst_type(fe_thm, vec![(0, b), (1, b)]);
        let c_sa_p = {
            let c = tp.arena_mut().mk_const0(C_SPEC_AND);
            tp.arena_mut().mk_app(c, vp)
        };
        let c_ca_p = {
            let c = tp.arena_mut().mk_const0(C_AND);
            tp.arena_mut().mk_app(c, vp)
        };
        let all_q = tp.forall_intro(l, 1, b, pq_eq);
        let fe1_i = instantiate_ext(&mut tp, fe1, c_sa_p, c_ca_p);
        let eq_p = tp.mp(l, fe1_i, all_q); // C_SPEC_AND p = C_AND p
        let all_p = tp.forall_intro(l, 0, b, eq_p);
        let bb = tp.arena_mut().ty_fun(b, b);
        let fe2 = tp.inst_type(fe_thm, vec![(0, b), (1, bb)]);
        let c_sa = tp.arena_mut().mk_const0(C_SPEC_AND);
        let c_ca = tp.arena_mut().mk_const0(C_AND);
        let fe2_i = instantiate_ext(&mut tp, fe2, c_sa, c_ca);
        let _ = tp.mp(l, fe2_i, all_p);
        let _ = a0;
        admit_tp_0x07(core, &tp, "spec_and_eq")?
    };

    // Helper: prove binary/unary/polymorphic extensional equality between two constants
    // whose unfolded bodies become equal after rewriting inner constants.
    // 4. `⊢ C_SPEC_IMP = C_IMP`
    let spec_imp_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut tp = TheoryProof::new(&mut a);
        let d_si = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_IMP])?;
        let d_ci = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_IMP)?)?;
        let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;
        let s_si = tp.unfold_const_app(d_si, &[vp, vq]);
        let s_ci = tp.unfold_const_app(d_ci, &[vp, vq]);
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let and_pq_eq = { let comb_2 = tp.mk_comb(eq_and, rp); tp.mk_comb(comb_2, rq) };
        let eq_b = tp.arena_mut().mk_const(CONST_EQ, vec![b]);
        let rhs_eq = tp.app2_eq(eq_b, and_pq_eq, rp);
        let s_ci_sym = tp.sym(s_ci);
        let pq_eq = tp.trans_chain(&[s_si, rhs_eq, s_ci_sym]);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let c_si = tp.arena_mut().mk_const0(C_SPEC_IMP);
        let c_ci = tp.arena_mut().mk_const0(C_IMP);
        let c_si_p = tp.arena_mut().mk_app(c_si, vp);
        let c_ci_p = tp.arena_mut().mk_app(c_ci, vp);
        let all_q = tp.forall_intro(l, 1, b, pq_eq);
        let fe1 = tp.inst_type(fe_thm, vec![(0, b), (1, b)]);
        let eq_p = { let forall_elim_many_3 = instantiate_ext(&mut tp, fe1, c_si_p, c_ci_p); tp.mp(l,forall_elim_many_3, all_q) };
        let all_p = tp.forall_intro(l, 0, b, eq_p);
        let bb = tp.arena_mut().ty_fun(b, b);
        let fe2 = tp.inst_type(fe_thm, vec![(0, b), (1, bb)]);
        let _ = { let forall_elim_many_4 = instantiate_ext(&mut tp, fe2, c_si, c_ci); tp.mp(l,forall_elim_many_4, all_p) };
        admit_tp_0x07(core, &tp, "spec_imp_eq")?
    };

    // 5. `⊢ C_SPEC_NOT = C_NOT`
    let spec_not_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let mut tp = TheoryProof::new(&mut a);
        let d_sn = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_NOT])?;
        let d_cn = ref_core_thm(core, &mut tp, l.not_def)?;
        let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
        let eq_fls = ref_core_thm(core, &mut tp, spec_false_eq)?;
        let s_sn = tp.unfold_const_app(d_sn, &[vp]);
        let s_cn = tp.unfold_const_app(d_cn, &[vp]);
        let rp = tp.refl(vp);
        let rhs_eq = { let comb_5 = tp.mk_comb(eq_imp, rp); tp.mk_comb(comb_5, eq_fls) };
        let s_cn_sym = tp.sym(s_cn);
        let p_eq = tp.trans_chain(&[s_sn, rhs_eq, s_cn_sym]);
        let all_p = tp.forall_intro(l, 0, b, p_eq);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let fe1 = tp.inst_type(fe_thm, vec![(0, b), (1, b)]);
        let c_sn = tp.arena_mut().mk_const0(C_SPEC_NOT);
        let c_cn = tp.arena_mut().mk_const0(C_NOT);
        let _ = { let forall_elim_many_6 = instantiate_ext(&mut tp, fe1, c_sn, c_cn); tp.mp(l,forall_elim_many_6, all_p) };
        admit_tp_0x07(core, &tp, "spec_not_eq")?
    };

    // 6. `⊢ C_SPEC_FORALL['0] = C_FORALL['0]`
    let spec_forall_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pb = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pb);
        let mut tp = TheoryProof::new(&mut a);
        let d_sf = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_FORALL])?;
        let d_cf = ref_core_thm(core, &mut tp, l.forall_def)?;
        let eq_st = ref_core_thm(core, &mut tp, spec_true_eq)?;
        let s_sf = tp.unfold_const_app(d_sf, &[vp]);
        let s_cf = tp.unfold_const_app(d_cf, &[vp]);
        let lam_t = tp.abs(1, tv0, eq_st); // (λx. st) = (λx. T)
        let eq_pb = tp.arena_mut().mk_const(CONST_EQ, vec![pb]);
        let rp = tp.refl(vp);
        let rhs_eq = tp.app2_eq(eq_pb, rp, lam_t);
        let s_cf_sym = tp.sym(s_cf);
        let p_eq = tp.trans_chain(&[s_sf, rhs_eq, s_cf_sym]);
        let all_p = tp.forall_intro(l, 0, pb, p_eq);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let fe1 = tp.inst_type(fe_thm, vec![(0, pb), (1, b)]);
        let c_sf = tp.arena_mut().mk_const(C_SPEC_FORALL, vec![tv0]);
        let c_cf = tp.arena_mut().mk_const(C_FORALL, vec![tv0]);
        let _ = { let forall_elim_many_7 = instantiate_ext(&mut tp, fe1, c_sf, c_cf); tp.mp(l,forall_elim_many_7, all_p) };
        admit_tp_0x07(core, &tp, "spec_forall_eq")?
    };

    // 7. `⊢ C_SPEC_EXISTS['0] = C_EXISTS['0]`
    let spec_exists_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pb = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pb);
        let vq = a.mk_fvar(1, b);
        let vx = a.mk_fvar(2, tv0);
        let mut tp = TheoryProof::new(&mut a);
        let d_se = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_EXISTS])?;
        let d_ce = ref_core_thm(core, &mut tp, l.exists_def)?;
        let eq_fa_b = {
            let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
            tp.inst_type(r, vec![(0, b)])
        };
        let eq_fa_0 = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
        let s_se = tp.unfold_const_app(d_se, &[vp]);
        let s_ce = tp.unfold_const_app(d_ce, &[vp]);
        let px = tp.arena_mut().mk_app(vp, vx);
        let rpx = tp.refl(px);
        let rq = tp.refl(vq);
        let inner_imp = { let comb_8 = tp.mk_comb(eq_imp, rpx); tp.mk_comb(comb_8, rq) };
        let lam_x = tp.abs(2, tv0, inner_imp);
        let fa_x = tp.mk_comb(eq_fa_0, lam_x);
        let outer_imp = { let comb_9 = tp.mk_comb(eq_imp, fa_x); tp.mk_comb(comb_9, rq) };
        let lam_q = tp.abs(1, b, outer_imp);
        let rhs_eq = tp.mk_comb(eq_fa_b, lam_q);
        let s_ce_sym = tp.sym(s_ce);
        let p_eq = tp.trans_chain(&[s_se, rhs_eq, s_ce_sym]);
        let all_p = tp.forall_intro(l, 0, pb, p_eq);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let fe1 = tp.inst_type(fe_thm, vec![(0, pb), (1, b)]);
        let c_se = tp.arena_mut().mk_const(C_SPEC_EXISTS, vec![tv0]);
        let c_ce = tp.arena_mut().mk_const(C_EXISTS, vec![tv0]);
        let _ = { let forall_elim_many_10 = instantiate_ext(&mut tp, fe1, c_se, c_ce); tp.mp(l,forall_elim_many_10, all_p) };
        admit_tp_0x07(core, &tp, "spec_exists_eq")?
    };

    // 8. `⊢ C_SPEC_OR = C_OR`
    let spec_or_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vr = a.mk_fvar(2, b);
        let mut tp = TheoryProof::new(&mut a);
        let d_so = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_OR])?;
        let d_co = ref_core_thm(core, &mut tp, l.or_def)?;
        let eq_fa_b = {
            let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
            tp.inst_type(r, vec![(0, b)])
        };
        let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
        let s_so = tp.unfold_const_app(d_so, &[vp, vq]);
        let s_co = tp.unfold_const_app(d_co, &[vp, vq]);
        let rp = tp.refl(vp);
        let rq = tp.refl(vq);
        let rr = tp.refl(vr);
        let pr = { let comb_11 = tp.mk_comb(eq_imp, rp); tp.mk_comb(comb_11, rr) };
        let qr = { let comb_12 = tp.mk_comb(eq_imp, rq); tp.mk_comb(comb_12, rr) };
        let qr_r = { let comb_13 = tp.mk_comb(eq_imp, qr); tp.mk_comb(comb_13, rr) };
        let all_body = { let comb_14 = tp.mk_comb(eq_imp, pr); tp.mk_comb(comb_14, qr_r) };
        let lam_r = tp.abs(2, b, all_body);
        let rhs_eq = tp.mk_comb(eq_fa_b, lam_r);
        let s_co_sym = tp.sym(s_co);
        let pq_eq = tp.trans_chain(&[s_so, rhs_eq, s_co_sym]);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let c_so = tp.arena_mut().mk_const0(C_SPEC_OR);
        let c_co = tp.arena_mut().mk_const0(C_OR);
        let c_so_p = tp.arena_mut().mk_app(c_so, vp);
        let c_co_p = tp.arena_mut().mk_app(c_co, vp);
        let all_q = tp.forall_intro(l, 1, b, pq_eq);
        let fe1 = tp.inst_type(fe_thm, vec![(0, b), (1, b)]);
        let eq_p = { let forall_elim_many_15 = instantiate_ext(&mut tp, fe1, c_so_p, c_co_p); tp.mp(l,forall_elim_many_15, all_q) };
        let all_p = tp.forall_intro(l, 0, b, eq_p);
        let bb = tp.arena_mut().ty_fun(b, b);
        let fe2 = tp.inst_type(fe_thm, vec![(0, b), (1, bb)]);
        let _ = { let forall_elim_many_16 = instantiate_ext(&mut tp, fe2, c_so, c_co); tp.mp(l,forall_elim_many_16, all_p) };
        admit_tp_0x07(core, &tp, "spec_or_eq")?
    };

    // 9. `⊢ C_SPEC_COND['0] = C_COND['0]`
    let spec_cond_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let vc = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, tv0);
        let ve = a.mk_fvar(2, tv0);
        let vx = a.mk_fvar(3, tv0);
        let mut tp = TheoryProof::new(&mut a);
        let d_sc = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_COND])?;
        let d_cc = ref_core_thm(core, &mut tp, l.cond_def)?;
        let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;
        let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
        let eq_not = ref_core_thm(core, &mut tp, spec_not_eq)?;
        let s_sc = tp.unfold_const_app(d_sc, &[vc, vt, ve]);
        let s_cc = tp.unfold_const_app(d_cc, &[vc, vt, ve]);
        let rc = tp.refl(vc);
        let xt = tp.arena_mut().mk_eq_typed(tv0, vx, vt);
        let xe = tp.arena_mut().mk_eq_typed(tv0, vx, ve);
        let rxt = tp.refl(xt);
        let rxe = tp.refl(xe);
        let b1 = { let comb_17 = tp.mk_comb(eq_imp, rc); tp.mk_comb(comb_17, rxt) };
        let nc = tp.mk_comb(eq_not, rc);
        let b2 = { let comb_18 = tp.mk_comb(eq_imp, nc); tp.mk_comb(comb_18, rxe) };
        let body = { let comb_19 = tp.mk_comb(eq_and, b1); tp.mk_comb(comb_19, b2) };
        let lam_x = tp.abs(3, tv0, body);
        let ch = tp.arena_mut().mk_const(CONST_CHOICE, vec![tv0]);
        let rhs_eq = tp.app_eq(ch, lam_x);
        let s_cc_sym = tp.sym(s_cc);
        let cte_eq = tp.trans_chain(&[s_sc, rhs_eq, s_cc_sym]);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let c_sc = tp.arena_mut().mk_const(C_SPEC_COND, vec![tv0]);
        let c_cc = tp.arena_mut().mk_const(C_COND, vec![tv0]);
        let sc_c = tp.arena_mut().mk_app(c_sc, vc);
        let cc_c = tp.arena_mut().mk_app(c_cc, vc);
        let sc_ct = tp.arena_mut().mk_app(sc_c, vt);
        let cc_ct = tp.arena_mut().mk_app(cc_c, vt);
        let all_e = tp.forall_intro(l, 2, tv0, cte_eq);
        let fe1 = tp.inst_type(fe_thm, vec![(0, tv0), (1, tv0)]);
        let eq_ct = { let forall_elim_many_20 = instantiate_ext(&mut tp, fe1, sc_ct, cc_ct); tp.mp(l,forall_elim_many_20, all_e) };
        let all_t = tp.forall_intro(l, 1, tv0, eq_ct);
        let t_t = tp.arena_mut().ty_fun(tv0, tv0);
        let fe2 = tp.inst_type(fe_thm, vec![(0, tv0), (1, t_t)]);
        let eq_c = { let forall_elim_many_21 = instantiate_ext(&mut tp, fe2, sc_c, cc_c); tp.mp(l,forall_elim_many_21, all_t) };
        let all_c = tp.forall_intro(l, 0, b, eq_c);
        let t_tt = tp.arena_mut().ty_fun(tv0, t_t);
        let fe3 = tp.inst_type(fe_thm, vec![(0, b), (1, t_tt)]);
        let _ = { let forall_elim_many_22 = instantiate_ext(&mut tp, fe3, c_sc, c_cc); tp.mp(l,forall_elim_many_22, all_c) };
        admit_tp_0x07(core, &tp, "spec_cond_eq")?
    };

    // 10. `⊢ C_SPEC_FST['0,'1] = C_FST['0,'1]` & `⊢ C_SPEC_SND['0,'1] = C_SND['0,'1]`
    let spec_fst_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let pty = ty_pair(&mut a, tv0, tv1);
        let vp = a.mk_fvar(0, pty);
        let vx = a.mk_fvar(1, tv0);
        let vy = a.mk_fvar(2, tv1);
        let mut tp = TheoryProof::new(&mut a);
        let d_sf = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_FST])?;
        let d_cf = ref_core_thm(core, &mut tp, l.fst_def)?;
        let eq_ex1 = {
            let r = ref_core_thm(core, &mut tp, spec_exists_eq)?;
            tp.inst_type(r, vec![(0, tv1)])
        };
        let s_sf = tp.unfold_const_app(d_sf, &[vp]);
        let s_cf = tp.unfold_const_app(d_cf, &[vp]);
        let eq_pr = {
            let pr = mk_pair(tp.arena_mut(), tv0, tv1, vx, vy);
            tp.arena_mut().mk_eq_typed(pty, pr, vp)
        };
        let pr = mk_pair(tp.arena_mut(), tv0, tv1, vx, vy);
        let reversed = tp.arena_mut().mk_eq_typed(pty, vp, pr);
        let first = tp.assume(reversed);
        let second = tp.assume(eq_pr);
        let forward = tp.sym(first);
        let backward = tp.sym(second);
        let symmetry = tp.deduct(forward, backward);
        let predicate_eq = tp.abs(2, tv1, symmetry);
        let ex_eq = tp.mk_comb(eq_ex1, predicate_eq);
        let lam_x = tp.abs(1, tv0, ex_eq);
        let ch = tp.arena_mut().mk_const(CONST_CHOICE, vec![tv0]);
        let rhs_eq = tp.app_eq(ch, lam_x);
        let s_cf_sym = tp.sym(s_cf);
        let p_eq = tp.trans_chain(&[s_sf, rhs_eq, s_cf_sym]);
        let all_p = tp.forall_intro(l, 0, pty, p_eq);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let fe1 = tp.inst_type(fe_thm, vec![(0, pty), (1, tv0)]);
        let c_sf = tp.arena_mut().mk_const(C_SPEC_FST, vec![tv0, tv1]);
        let c_cf = tp.arena_mut().mk_const(C_FST, vec![tv0, tv1]);
        let _ = { let forall_elim_many_23 = instantiate_ext(&mut tp, fe1, c_sf, c_cf); tp.mp(l,forall_elim_many_23, all_p) };
        admit_tp_0x07(core, &tp, "spec_fst_eq")?
    };

    let spec_snd_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let pty = ty_pair(&mut a, tv0, tv1);
        let vp = a.mk_fvar(0, pty);
        let vx = a.mk_fvar(1, tv0);
        let vy = a.mk_fvar(2, tv1);
        let mut tp = TheoryProof::new(&mut a);
        let d_ss = ref_core_thm(core, &mut tp, def_hashes[&C_SPEC_SND])?;
        let d_cs = ref_core_thm(core, &mut tp, l.snd_def)?;
        let eq_ex0 = ref_core_thm(core, &mut tp, spec_exists_eq)?;
        let s_ss = tp.unfold_const_app(d_ss, &[vp]);
        let s_cs = tp.unfold_const_app(d_cs, &[vp]);
        let eq_pr = {
            let pr = mk_pair(tp.arena_mut(), tv0, tv1, vx, vy);
            tp.arena_mut().mk_eq_typed(pty, pr, vp)
        };
        let pr = mk_pair(tp.arena_mut(), tv0, tv1, vx, vy);
        let reversed = tp.arena_mut().mk_eq_typed(pty, vp, pr);
        let first = tp.assume(reversed);
        let second = tp.assume(eq_pr);
        let forward = tp.sym(first);
        let backward = tp.sym(second);
        let symmetry = tp.deduct(forward, backward);
        let predicate_eq = tp.abs(1, tv0, symmetry);
        let ex_eq = tp.mk_comb(eq_ex0, predicate_eq);
        let lam_y = tp.abs(2, tv1, ex_eq);
        let ch = tp.arena_mut().mk_const(CONST_CHOICE, vec![tv1]);
        let rhs_eq = tp.app_eq(ch, lam_y);
        let s_cs_sym = tp.sym(s_cs);
        let p_eq = tp.trans_chain(&[s_ss, rhs_eq, s_cs_sym]);
        let all_p = tp.forall_intro(l, 0, pty, p_eq);
        let fe_thm = ref_core_thm(core, &mut tp, l.fun_ext)?;
        let fe1 = tp.inst_type(fe_thm, vec![(0, pty), (1, tv1)]);
        let c_ss = tp.arena_mut().mk_const(C_SPEC_SND, vec![tv0, tv1]);
        let c_cs = tp.arena_mut().mk_const(C_SND, vec![tv0, tv1]);
        let _ = { let forall_elim_many_24 = instantiate_ext(&mut tp, fe1, c_ss, c_cs); tp.mp(l,forall_elim_many_24, all_p) };
        admit_tp_0x07(core, &tp, "spec_snd_eq")?
    };

    // 11. `C_SPEC_ADD = C_NAT_ADD` (`∀a b. SPEC_ADD a b = C_NAT_ADD a b`)
    let spec_add_eq = prove_spec_add_eq_nat_add(
        core,
        prov,
        def_hashes[&C_SPEC_ADD],
        spec_forall_eq,
        spec_imp_eq,
        spec_and_eq,
    )?;

    // 12. `C_SPEC_MUL = C_NAT_MUL` (`∀a b. SPEC_MUL a b = C_NAT_MUL a b`)
    let spec_mul_eq = prove_spec_mul_eq_nat_mul(
        core,
        prov,
        def_hashes[&C_SPEC_MUL],
        spec_forall_eq,
        spec_imp_eq,
        spec_and_eq,
        spec_add_eq,
    )?;

    // 13. `SPEC_POW2 0 = 1` and `∀n. SPEC_POW2 (SUC n) = C_NAT_ADD (SPEC_POW2 n) (SPEC_POW2 n)`
    let (spec_pow2_zero, spec_pow2_suc) = prove_spec_pow2_eqns(
        core,
        prov,
        def_hashes[&C_SPEC_POW2],
        spec_forall_eq,
        spec_imp_eq,
        spec_and_eq,
        spec_add_eq,
    )?;

    // 14. `C_SPEC_BAPPEND = C_APPEND<Byte>`, `C_SPEC_LIST_APPEND['0] = C_APPEND['0]`, `C_SPEC_BLEN = C_LIST_LEN<Byte>`
    let spec_bappend_eq = prove_spec_bappend_eq_append(
        core,
        prov,
        def_hashes[&C_SPEC_BAPPEND],
        spec_forall_eq,
        spec_imp_eq,
        spec_and_eq,
    )?;
    let spec_list_append_eq = prove_spec_list_append_eq_append(
        core,
        prov,
        def_hashes[&C_SPEC_LIST_APPEND],
        spec_forall_eq,
        spec_imp_eq,
        spec_and_eq,
    )?;
    let spec_blen_eq = prove_spec_blen_eq_list_len(
        core,
        prov,
        def_hashes[&C_SPEC_BLEN],
        spec_forall_eq,
        spec_imp_eq,
        spec_and_eq,
    )?;

    // 15. `C_SPEC_LE` and `C_SPEC_LT` lemmas & equivalence with `C_NAT_LE` / `C_NAT_LT`
    let (
        spec_le_refl,
        spec_le_suc_r,
        spec_not_le_suc_zero,
        spec_le_suc_cancel,
        _spec_le_to_nat_le,
        nat_le_to_spec_le,
        spec_lt_to_nat_lt,
        nat_lt_to_spec_lt,
    ) = prove_spec_le_lt_bridges(
        core,
        prov,
        def_hashes[&C_SPEC_LE],
        def_hashes[&C_SPEC_LT],
        spec_forall_eq,
        spec_imp_eq,
        spec_and_eq,
    )?;

    // 16. `SPEC_SUB (b + d) b = d` and `SPEC_DIV` / `SPEC_MOD` exact evaluation lemma!
    let spec_sub_add = prove_spec_sub_add(
        core,
        prov,
        def_hashes[&C_SPEC_SUB],
        spec_or_eq,
        spec_and_eq,
        spec_add_eq,
        nat_le_to_spec_le,
        spec_lt_to_nat_lt,
    )?;
    let spec_div_mod_eval = prove_spec_div_mod_eval(
        core,
        prov,
        def_hashes[&C_SPEC_DIV],
        def_hashes[&C_SPEC_MOD],
        spec_or_eq,
        spec_and_eq,
        spec_exists_eq,
        spec_add_eq,
        spec_mul_eq,
        spec_sub_add,
        spec_lt_to_nat_lt,
        nat_lt_to_spec_lt,
    )?;

    // 17. Precompute `C_NIB_TO_NAT (C_NIB_k) = mk_nat_lit k` for k = 0..15!
    let nib_to_nat_vals = prove_all_nib_to_nat_vals(core, prov)?;

    Ok(SpecBridgeHashes {
        spec_true_eq,
        spec_and_eq,
        spec_imp_eq,
        spec_forall_eq,
        spec_exists_eq,
        spec_or_eq,
        spec_cond_eq,
        spec_fst_eq,
        spec_snd_eq,
        eff_rep_abs,
        spec_pow2_zero,
        spec_pow2_suc,
        spec_bappend_eq,
        spec_list_append_eq,
        spec_blen_eq,
        spec_le_refl,
        spec_le_suc_r,
        spec_not_le_suc_zero,
        spec_le_suc_cancel,
        spec_lt_to_nat_lt,
        spec_div_mod_eval,
        nib_to_nat_vals,
    })
}

/// Evaluates `C_NAT_ADD a b = mk_nat_lit(a_val + b_val)` in `TheoryProof`.
fn eval_nat_add(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    a_val: u32,
    b_val: u32,
) -> Result<Step, String> {
    let nat = ty_nat(tp.arena_mut());
    let add_z = ref_core_thm(core, tp, prov.nat_add_zero)?;
    let add_s = ref_core_thm(core, tp, prov.nat_add_suc)?;
    let b_tm = mk_nat_lit(tp.arena_mut(), b_val);
    let mut cur = tp.inst_term(add_z, vec![(0, nat, b_tm)]); // 0 + b = b
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    for k in 0..a_val {
        let k_tm = mk_nat_lit(tp.arena_mut(), k);
        let step_k = tp.inst_term(add_s, vec![(0, nat, k_tm), (1, nat, b_tm)]); // (SUC k) + b = SUC (k + b)
        let lift = tp.app_eq(suc_c, cur); // SUC (k + b) = SUC (k+b)
        cur = tp.trans(step_k, lift);
    }
    Ok(cur)
}

/// Evaluates `C_NAT_MUL a b = mk_nat_lit(a_val * b_val)` in `TheoryProof`.
fn eval_nat_mul(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    a_val: u32,
    b_val: u32,
) -> Result<Step, String> {
    let nat = ty_nat(tp.arena_mut());
    let mul_z = ref_core_thm(core, tp, prov.nat_mul_zero)?;
    let mul_s = ref_core_thm(core, tp, prov.nat_mul_suc)?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let b_tm = mk_nat_lit(tp.arena_mut(), b_val);
    let mut cur = tp.inst_term(mul_z, vec![(0, nat, b_tm)]); // 0 * b = 0
    for k in 0..a_val {
        let k_tm = mk_nat_lit(tp.arena_mut(), k);
        let step_k = tp.inst_term(mul_s, vec![(0, nat, k_tm), (1, nat, b_tm)]); // (SUC k)*b = b + k*b
        let rb = tp.refl(b_tm);
        let lift = tp.app2_eq(add_c, rb, cur); // b + k*b = b + (k*b_val)
        let sum = eval_nat_add(core, tp, prov, b_val, k * b_val)?;
        cur = tp.trans_chain(&[step_k, lift, sum]);
    }
    Ok(cur)
}

/// Evaluates `C_NIB_TO_NAT (C_NIB_k) = mk_nat_lit k` for all 16 nibbles `k = 0..15`.
fn prove_all_nib_to_nat_vals(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
) -> Result<[Hash; 16], String> {
    let l = &prov.nat_list.logic;
    let ntn_def = find_def_thm_in_core(core, C_NIB_TO_NAT)?;
    let n2_def = find_def_thm_in_core(core, C_N2)?;
    let n4_def = find_def_thm_in_core(core, C_N4)?;
    let n8_def = prov.n8_def;

    let mut out = [[0u8; 32]; 16];
    for k in 0u8..16 {
        let nib_def = find_def_thm_in_core(core, C_NIB_BASE + u32::from(k))?;
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let b = a.ty_bool();
        let bb = ty_pair(&mut a, b, b);
        let nat = ty_nat(&mut a);
        let nib_c = a.mk_const0(C_NIB_BASE + u32::from(k));
        let mut tp = TheoryProof::new(&mut a);

        let d_ntn = ref_core_thm(core, &mut tp, ntn_def)?;
        let d_nib = ref_core_thm(core, &mut tp, nib_def)?;
        let d_n2 = ref_core_thm(core, &mut tp, n2_def)?;
        let d_n4 = ref_core_thm(core, &mut tp, n4_def)?;
        let d_n8 = ref_core_thm(core, &mut tp, n8_def)?;
        let s_unf = tp.unfold_const_app(d_ntn, &[nib_c]);

        let bit_tm = |tp: &mut TheoryProof<'_>, set: bool| {
            if set {
                mk_c_true(tp.arena_mut())
            } else {
                mk_c_false(tp.arena_mut())
            }
        };
        let b0 = bit_tm(&mut tp, (k & 1) != 0);
        let b1 = bit_tm(&mut tp, (k & 2) != 0);
        let b2 = bit_tm(&mut tp, (k & 4) != 0);
        let b3 = bit_tm(&mut tp, (k & 8) != 0);
        let p_lo = mk_pair(tp.arena_mut(), b, b, b0, b1);
        let p_hi = mk_pair(tp.arena_mut(), b, b, b2, b3);

        // Extract `FST nib = p_lo`, `SND nib = p_hi`, and bits `b0..b3`:
        let fst_bb = tp.arena_mut().mk_const(C_FST, vec![bb, bb]);
        let snd_bb = tp.arena_mut().mk_const(C_SND, vec![bb, bb]);
        let fst_b = tp.arena_mut().mk_const(C_FST, vec![b, b]);
        let snd_b = tp.arena_mut().mk_const(C_SND, vec![b, b]);

        let e_lo = { let app_eq_25 = tp.app_eq(fst_bb, d_nib); let fst_pair_step_26 = tp.fst_pair_step(l, bb, bb, p_lo, p_hi); tp.trans(app_eq_25,fst_pair_step_26) };
        let e_hi = { let app_eq_27 = tp.app_eq(snd_bb, d_nib); let snd_pair_step_28 = tp.snd_pair_step(l, bb, bb, p_lo, p_hi); tp.trans(app_eq_27,snd_pair_step_28) };
        let e_b0 = { let app_eq_29 = tp.app_eq(fst_b, e_lo); let fst_pair_step_30 = tp.fst_pair_step(l, b, b, b0, b1); tp.trans(app_eq_29,fst_pair_step_30) };
        let e_b1 = { let app_eq_31 = tp.app_eq(snd_b, e_lo); let snd_pair_step_32 = tp.snd_pair_step(l, b, b, b0, b1); tp.trans(app_eq_31,snd_pair_step_32) };
        let e_b2 = { let app_eq_33 = tp.app_eq(fst_b, e_hi); let fst_pair_step_34 = tp.fst_pair_step(l, b, b, b2, b3); tp.trans(app_eq_33,fst_pair_step_34) };
        let e_b3 = { let app_eq_35 = tp.app_eq(snd_b, e_hi); let snd_pair_step_36 = tp.snd_pair_step(l, b, b, b2, b3); tp.trans(app_eq_35,snd_pair_step_36) };

        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_lit(tp.arena_mut(), 1);
        let n2 = tp.arena_mut().mk_const0(C_N2);
        let n4 = tp.arena_mut().mk_const0(C_N4);
        let n8 = tp.arena_mut().mk_const0(C_N8);
        let cond_nat = tp.arena_mut().mk_const(C_COND, vec![nat]);

        let eval_bit_cond = |tp: &mut TheoryProof<'_>,
                             e_bit: Step,
                             set: bool,
                             then_tm: TermId,
                             then_eq: Option<Step>|
         -> Step {
            let r_th = tp.refl(then_tm);
            let r_z = tp.refl(nz);
            let c1 = tp.app_many_eq(cond_nat, &[e_bit, r_th, r_z]);
            let c2 = if set {
                tp.cond_true_step(l, nat, then_tm, nz)
            } else {
                tp.cond_false_step(l, nat, then_tm, nz)
            };
            let c12 = tp.trans(c1, c2);
            if set {
                if let Some(te) = then_eq {
                    return tp.trans(c12, te);
                }
            }
            c12
        };

        let n2_eq_lit = d_n2;
        let n4_eq_lit = d_n4;
        let v0_val = u32::from(k & 1);
        let v1_val = if (k & 2) != 0 { 2 } else { 0 };
        let v2_val = if (k & 4) != 0 { 4 } else { 0 };
        let v3_val = if (k & 8) != 0 { 8 } else { 0 };

        let ev0 = eval_bit_cond(&mut tp, e_b0, (k & 1) != 0, n1, None);
        let ev1 = eval_bit_cond(&mut tp, e_b1, (k & 2) != 0, n2, Some(n2_eq_lit));
        let ev2 = eval_bit_cond(&mut tp, e_b2, (k & 4) != 0, n4, Some(n4_eq_lit));
        let ev3 = eval_bit_cond(&mut tp, e_b3, (k & 8) != 0, n8, Some(d_n8));

        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let s01_1 = tp.app2_eq(add_c, ev0, ev1);
        let s01_2 = eval_nat_add(core, &mut tp, prov, v0_val, v1_val)?;
        let s01 = tp.trans(s01_1, s01_2);

        let s23_1 = tp.app2_eq(add_c, ev2, ev3);
        let s23_2 = eval_nat_add(core, &mut tp, prov, v2_val, v3_val)?;
        let s23 = tp.trans(s23_1, s23_2);

        let tot_1 = tp.app2_eq(add_c, s01, s23);
        let tot_2 = eval_nat_add(core, &mut tp, prov, v0_val + v1_val, v2_val + v3_val)?;
        let _ = tp.trans_chain(&[s_unf, tot_1, tot_2]);
        out[k as usize] = admit_tp_0x07(core, &tp, &format!("nib_to_nat_{k}"))?;
    }
    Ok(out)
}

/// Evaluates `C_BYTE_TO_NAT (mk_byte_lit val) = mk_nat_lit val` in `TheoryProof`.
fn eval_byte_to_nat_val(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    br: &SpecBridgeHashes,
    val: u8,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let nib = ty_nib(tp.arena_mut());
    let lo_v = (val & 0x0f) as usize;
    let hi_v = ((val >> 4) & 0x0f) as usize;
    let lo_c = tp.arena_mut().mk_const0(C_NIB_BASE + lo_v as u32);
    let hi_c = tp.arena_mut().mk_const0(C_NIB_BASE + hi_v as u32);
    let b_tm = mk_byte_lit(tp.arena_mut(), val);

    let d_btn = ref_core_thm(core, tp, find_def_thm_in_core(core, C_BYTE_TO_NAT)?)?;
    let d_b8 = ref_core_thm(core, tp, find_def_thm_in_core(core, C_B8)?)?;
    let d_n16 = ref_core_thm(core, tp, prov.n16_def)?;
    let d_n8 = ref_core_thm(core, tp, prov.n8_def)?;
    let n16_lit = {
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let e1 = tp.app2_eq(add_c, d_n8, d_n8);
        let e2 = eval_nat_add(core, tp, prov, 8, 8)?;
        tp.trans_chain(&[d_n16, e1, e2])
    };

    let s_unf = tp.unfold_const_app(d_btn, &[b_tm]);
    let b_eq_pair = tp.unfold_const_app(d_b8, &[lo_c, hi_c]); // B8 lo hi = MK_PAIR lo hi
    let fst_c = tp.arena_mut().mk_const(C_FST, vec![nib, nib]);
    let snd_c = tp.arena_mut().mk_const(C_SND, vec![nib, nib]);
    let e_lo = { let app_eq_37 = tp.app_eq(fst_c, b_eq_pair); let fst_pair_step_38 = tp.fst_pair_step(l, nib, nib, lo_c, hi_c); tp.trans(app_eq_37,fst_pair_step_38) };
    let e_hi = { let app_eq_39 = tp.app_eq(snd_c, b_eq_pair); let snd_pair_step_40 = tp.snd_pair_step(l, nib, nib, lo_c, hi_c); tp.trans(app_eq_39,snd_pair_step_40) };

    let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
    let lo_val_eq = ref_core_thm(core, tp, br.nib_to_nat_vals[lo_v])?;
    let hi_val_eq = ref_core_thm(core, tp, br.nib_to_nat_vals[hi_v])?;
    let n_lo = { let app_eq_41 = tp.app_eq(ntn_c, e_lo); tp.trans(app_eq_41, lo_val_eq) };
    let n_hi = { let app_eq_42 = tp.app_eq(ntn_c, e_hi); tp.trans(app_eq_42, hi_val_eq) };

    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let hi16 = { let app2_eq_43 = tp.app2_eq(mul_c, n16_lit, n_hi); let eval_nat_mul_44 = eval_nat_mul(core, tp, prov, 16, hi_v as u32)?; tp.trans(app2_eq_43,eval_nat_mul_44,
    ) };
    let sum = { let app2_eq_45 = tp.app2_eq(add_c, n_lo, hi16); let eval_nat_add_46 = eval_nat_add(core, tp, prov, lo_v as u32, (16 * hi_v) as u32)?; tp.trans(app2_eq_45,eval_nat_add_46,
    ) };
    Ok(tp.trans(s_unf, sum))
}

/// Evaluates `0x3020_005f (mk_byte_lit lo) (mk_byte_lit hi) = mk_nat_lit val` in `TheoryProof`!
fn eval_spec_u16(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    br: &SpecBridgeHashes,
    val: u16,
) -> Result<Step, String> {
    let lo = (val & 0xFF) as u8;
    let hi = (val >> 8) as u8;
    let lo_tm = mk_byte_lit(tp.arena_mut(), lo);
    let hi_tm = mk_byte_lit(tp.arena_mut(), hi);
    let d_u16 = ref_core_thm(core, tp, find_def_thm_in_core(core, C_SPEC_U16)?)?;
    let s_unf = tp.unfold_const_app(d_u16, &[lo_tm, hi_tm]);
    let e_lo = eval_byte_to_nat_val(core, tp, prov, br, lo)?;
    let e_hi = eval_byte_to_nat_val(core, tp, prov, br, hi)?;

    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let nat = ty_nat(tp.arena_mut());

    // Compute `C_POW2_8 * hi`: if `hi == 0`, use `nat_mul_zero` + `nat_mul_comm`? Wait:
    // `C_NAT_MUL p8 0`: just prove `∀x. x * 0 = 0` or evaluate `C_POW2_8 = 256` directly!
    // Even simpler: prove `C_POW2_8 = 256` ONLY when `hi > 0`, and for `hi == 0` prove `∀x. x * 0 = 0`!
    let p8_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_8);
    let hi_mul = if hi == 0 {
        // Prove `p8 * 0 = 0` using `nat_induction`? Or we can evaluate `C_POW2_8 = 16 * 16 = 256` once!
        // `16 * 16 = 256` is only 16 `eval_nat_add` calls (super fast!), and `eval_nat_mul(256, 0)` is 256 `add_zero` = 256 steps!
        let d_p8 = ref_core_thm(core, tp, prov.pow2_8_def)?;
        let d_n16 = ref_core_thm(core, tp, prov.n16_def)?;
        let d_n8 = ref_core_thm(core, tp, prov.n8_def)?;
        let n16_lit = {
            let e1 = tp.app2_eq(add_c, d_n8, d_n8);
            let e2 = eval_nat_add(core, tp, prov, 8, 8)?;
            tp.trans_chain(&[d_n16, e1, e2])
        };
        let p8_lit = { let premise_47 = &[
            d_p8,
            tp.app2_eq(mul_c, n16_lit, n16_lit),
            eval_nat_mul(core, tp, prov, 16, 16)?,
        ]; tp.trans_chain(premise_47) };
        let r_m = tp.app2_eq(mul_c, p8_lit, e_hi);
        let z_val = eval_nat_mul(core, tp, prov, 256, 0)?;
        tp.trans(r_m, z_val)
    } else {
        let d_p8 = ref_core_thm(core, tp, prov.pow2_8_def)?;
        let d_n16 = ref_core_thm(core, tp, prov.n16_def)?;
        let d_n8 = ref_core_thm(core, tp, prov.n8_def)?;
        let n16_lit = {
            let e1 = tp.app2_eq(add_c, d_n8, d_n8);
            let e2 = eval_nat_add(core, tp, prov, 8, 8)?;
            tp.trans_chain(&[d_n16, e1, e2])
        };
        let p8_lit = { let premise_48 = &[
            d_p8,
            tp.app2_eq(mul_c, n16_lit, n16_lit),
            eval_nat_mul(core, tp, prov, 16, 16)?,
        ]; tp.trans_chain(premise_48) };
        let r_m = tp.app2_eq(mul_c, p8_lit, e_hi);
        let h_val = eval_nat_mul(core, tp, prov, 256, u32::from(hi))?;
        tp.trans(r_m, h_val)
    };
    let _ = (p8_tm, nat);
    let tot = { let app2_eq_49 = tp.app2_eq(add_c, e_lo, hi_mul); let eval_nat_add_50 = eval_nat_add(core, tp, prov, u32::from(lo), 256 * u32::from(hi))?; tp.trans(app2_eq_49,eval_nat_add_50,
    ) };
    Ok(tp.trans(s_unf, tot))
}

/// Proves `⊢ ∀a b. C_SPEC_ADD a b = C_NAT_ADD a b`.
fn prove_spec_add_eq_nat_add(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_add_def: Hash,
    spec_forall_eq: Hash,
    spec_imp_eq: Hash,
    spec_and_eq: Hash,
) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let nat = ty_nat(&mut a);
    let b = a.ty_bool();
    let nnb = {
        let nb = a.ty_fun(nat, b);
        a.ty_fun(nat, nb)
    };
    let va = a.mk_fvar(0, nat);
    let vb = a.mk_fvar(1, nat);
    let vr = a.mk_fvar(2, nat);
    let vrel = a.mk_fvar(3, nnb);
    let vk = a.mk_fvar(4, nat);
    let vy = a.mk_fvar(5, nat);
    let nz = mk_nat_zero(&mut a);

    // Helper building the clean `logic`-combinator inductive relation `P_add(a, b, r)`:
    let mk_p_add = |ar: &mut HolArena, ta: TermId, tb: TermId, tr: TermId| {
        let base = mk_app2(ar, vrel, nz, tb);
        let rk_y = mk_app2(ar, vrel, vk, vy);
        let sk = mk_nat_suc(ar, vk);
        let sy = mk_nat_suc(ar, vy);
        let rsk_sy = mk_app2(ar, vrel, sk, sy);
        let step = { let premise_52 = { let c_imp_51 = mk_c_imp(ar, rk_y, rsk_sy); mk_c_forall(ar, 5, nat,c_imp_51) }; mk_c_forall(
            ar,
            4,
            nat,premise_52,
        ) };
        let hyp = mk_c_and(ar, base, step);
        let concl = mk_app2(ar, vrel, ta, tr);
        { let c_imp_53 = mk_c_imp(ar, hyp, concl); mk_c_forall(ar, 3, nnb,c_imp_53) }
    };

    let mut tp = TheoryProof::new(&mut a);
    let d_sa = ref_core_thm(core, &mut tp, spec_add_def)?;
    let eq_fa_nnb = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, nnb)])
    };
    let eq_fa_nat = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, nat)])
    };
    let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
    let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;

    // Rewrite `C_SPEC_ADD va vb` to `CHOICE (λr. P_add(va, vb, r))`:
    let s_unf = tp.unfold_const_app(d_sa, &[va, vb]);
    let base_tm = mk_app2(tp.arena_mut(), vrel, nz, vb);
    let r_base = tp.refl(base_tm);
    let rk_y = mk_app2(tp.arena_mut(), vrel, vk, vy);
    let sk = mk_nat_suc(tp.arena_mut(), vk);
    let sy = mk_nat_suc(tp.arena_mut(), vy);
    let rsk_sy = mk_app2(tp.arena_mut(), vrel, sk, sy);
    let e_inner = { let premise_55 = { let refl_54 = tp.refl(rk_y); tp.mk_comb(eq_imp,refl_54) }; let refl_56 = tp.refl(rsk_sy); tp.mk_comb(premise_55,refl_56) };
    let e_fy = { let abs_57 = tp.abs(5, nat, e_inner); tp.mk_comb(eq_fa_nat,abs_57) };
    let e_fk = { let abs_58 = tp.abs(4, nat, e_fy); tp.mk_comb(eq_fa_nat,abs_58) };
    let e_hyp = { let comb_59 = tp.mk_comb(eq_and, r_base); tp.mk_comb(comb_59, e_fk) };
    let r_ar = { let app2_60 = mk_app2(tp.arena_mut(), vrel, va, vr); tp.refl(app2_60) };
    let e_body = { let comb_61 = tp.mk_comb(eq_imp, e_hyp); tp.mk_comb(comb_61, r_ar) };
    let e_pred = { let premise_63 = { let abs_62 = tp.abs(3, nnb, e_body); tp.mk_comb(eq_fa_nnb,abs_62) }; tp.abs(2, nat,premise_63) };
    let ch_nat = tp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);
    let s_spec_eq_ch = { let app_eq_64 = tp.app_eq(ch_nat, e_pred); tp.trans(s_unf,app_eq_64) }; // SPEC_ADD a b = CHOICE (λr. P_add(a, b, r))

    // Prove `∀a. P_add(a, vb, C_NAT_ADD a vb)` by `nat_induction` on `a`:
    let ind_pred = {
        let ar = tp.arena_mut();
        let add_ab = mk_nat_add(ar, va, vb);
        let p = mk_p_add(ar, va, vb, add_ab);
        mk_lam(ar, 0, nat, p)
    };
    let add_z = ref_core_thm(core, &mut tp, prov.nat_add_zero)?;
    let add_s = ref_core_thm(core, &mut tp, prov.nat_add_suc)?;
    let add_0b = tp.inst_term(add_z, vec![(0, nat, vb)]); // 0 + b = b

    // Base case: `P_add(0, vb, 0 + vb)`
    let hyp_tm = {
        let ar = tp.arena_mut();
        let base = mk_app2(ar, vrel, nz, vb);
        let step = { let premise_66 = { let c_imp_65 = mk_c_imp(ar, rk_y, rsk_sy); mk_c_forall(ar, 5, nat,c_imp_65) }; mk_c_forall(
            ar,
            4,
            nat,premise_66,
        ) };
        mk_c_and(ar, base, step)
    };
    let pz = {
        let h = tp.assume(hyp_tm);
        let h_base = tp.conj_l(l, h); // R 0 b
        let r0 = tp.arena_mut().mk_app(vrel, nz);
        let eq_r = tp.app_eq(r0, add_0b); // R 0 (0+b) = R 0 b
        let r_0_add = tp.eq_mp_rev(eq_r, h_base);
        let d = tp.disch(l, hyp_tm, r_0_add);
        let fa = tp.forall_intro(l, 3, nnb, d);
        let b0 = tp.beta(ind_pred, nz);
        tp.eq_mp_rev(b0, fa)
    };
    // Inductive step: `ind_pred va ==> ind_pred (SUC va)`
    let pa_app = tp.arena_mut().mk_app(ind_pred, va);
    let ps = {
        let h_pa = tp.assume(pa_app);
        let ih = { let beta_67 = tp.beta(ind_pred, va); tp.eq_mp(beta_67, h_pa) }; // P_add(a, b, a+b)
        let h = tp.assume(hyp_tm);
        let h_step = tp.conj_r(l, h); // ∀k y. R k y ==> R (SUC k) (SUC y)
        let ih_r = { let forall_elim_68 = tp.forall_elim(l, ih, vrel); tp.mp(l,forall_elim_68, h) }; // R a (a+b)
        let ab = mk_nat_add(tp.arena_mut(), va, vb);
        let st_i = tp.forall_elim_many(l, h_step, &[va, ab]);
        let r_sa_sab = tp.mp(l, st_i, ih_r); // R (SUC a) (SUC (a+b))
        let add_sab = tp.inst_term(add_s, vec![(0, nat, va), (1, nat, vb)]); // (SUC a)+b = SUC (a+b)
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let r_sa = tp.arena_mut().mk_app(vrel, sa);
        let eq_r = tp.app_eq(r_sa, add_sab); // R (SUC a) ((SUC a)+b) = R (SUC a) (SUC (a+b))
        let r_goal = tp.eq_mp_rev(eq_r, r_sa_sab);
        let d = tp.disch(l, hyp_tm, r_goal);
        let fa = tp.forall_intro(l, 3, nnb, d);
        let b1 = tp.beta(ind_pred, sa);
        let p_sa = tp.eq_mp_rev(b1, fa);
        { let disch_69 = tp.disch(l, pa_app, p_sa); tp.forall_intro(l, 0, nat,disch_69) }
    };
    let ind_thm = ref_core_thm(core, &mut tp, nl.nat_induction)?;
    let all_p = apply_induction(&mut tp, l, ind_thm, ind_pred, pz, ps);
    let wit_holds = tp.forall_elim(l, all_p, va); // P_add(a, b, a+b)

    // Apply `choice_inst` to get `P_add(a, b, CHOICE (λr. P_add(a, b, r)))`:
    let pred_r = {
        let ar = tp.arena_mut();
        let body = mk_p_add(ar, va, vb, vr);
        mk_lam(ar, 2, nat, body)
    };
    let wit_tm = mk_nat_add(tp.arena_mut(), va, vb);
    let wit_app = { let beta_73 = tp.beta(pred_r, wit_tm); tp.eq_mp_rev(beta_73, wit_holds) };
    let ch_holds_app = tp.choice_inst(l, nat, pred_r, wit_tm);
    let ch_tm = tp.arena_mut().mk_app(ch_nat, pred_r);
    let ch_holds = { let beta_74 = tp.beta(pred_r, ch_tm); let mp_75 = tp.mp(l, ch_holds_app, wit_app); tp.eq_mp(beta_74,mp_75) }; // P_add(a, b, ch_tm)

    // Instantiate `R := λk y. y = C_NAT_ADD k vb` to prove `ch_tm = C_NAT_ADD a b`!
    let graph_rel = {
        let ar = tp.arena_mut();
        let rhs = mk_nat_add(ar, vk, vb);
        let eq = ar.mk_eq_typed(nat, vy, rhs);
        mk_lam_many(ar, &[(4, nat), (5, nat)], eq)
    };
    let g_base = {
        let s = tp.sym(add_0b); // b = 0 + b
        let b0 = tp.beta_n(graph_rel, &[nz, vb]);
        tp.eq_mp_rev(b0, s)
    };
    let g_step = {
        let prem = { let app_76 = tp.arena_mut().mk_app(graph_rel, vk); tp.arena_mut().mk_app(app_76, vy) };
        let h = tp.assume(prem);
        let eq_y = { let beta_n_77 = tp.beta_n(graph_rel, &[vk, vy]); tp.eq_mp(beta_n_77, h) }; // y = k + b
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let sy_eq = tp.app_eq(suc_c, eq_y); // SUC y = SUC (k + b)
        let add_sk = { let inst_term_78 = tp.inst_term(add_s, vec![(0, nat, vk), (1, nat, vb)]); tp.sym(inst_term_78) }; // SUC (k+b) = (SUC k)+b
        let sy_eq_sk = tp.trans(sy_eq, add_sk);
        let b1 = tp.beta_n(graph_rel, &[sk, sy]);
        let concl = tp.eq_mp_rev(b1, sy_eq_sk);
        { let disch_79 = tp.disch(l, prem, concl); tp.forall_intro_many(l, &[(4, nat), (5, nat)],disch_79) }
    };
    let g_hyp = tp.conj(l, g_base, g_step);
    let ch_in_g = { let forall_elim_80 = tp.forall_elim(l, ch_holds, graph_rel); tp.mp(l,forall_elim_80, g_hyp) };
    let ch_eq_add = { let beta_n_81 = tp.beta_n(graph_rel, &[va, ch_tm]); tp.eq_mp(beta_n_81, ch_in_g) }; // ch_tm = a + b
    let final_eq = tp.trans(s_spec_eq_ch, ch_eq_add); // SPEC_ADD a b = C_NAT_ADD a b
    let _ = tp.forall_intro_many(l, &[(0, nat), (1, nat)], final_eq);
    admit_tp_0x07(core, &tp, "spec_add_eq_nat_add")
}

/// Proves `⊢ ∀a b. C_SPEC_MUL a b = C_NAT_MUL a b`.
fn prove_spec_mul_eq_nat_mul(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_mul_def: Hash,
    spec_forall_eq: Hash,
    spec_imp_eq: Hash,
    spec_and_eq: Hash,
    spec_add_eq: Hash,
) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let nat = ty_nat(&mut a);
    let b = a.ty_bool();
    let nnb = {
        let nb = a.ty_fun(nat, b);
        a.ty_fun(nat, nb)
    };
    let va = a.mk_fvar(0, nat);
    let vb = a.mk_fvar(1, nat);
    let vr = a.mk_fvar(2, nat);
    let vrel = a.mk_fvar(3, nnb);
    let vk = a.mk_fvar(4, nat);
    let vy = a.mk_fvar(5, nat);
    let nz = mk_nat_zero(&mut a);

    let mk_p_mul = |ar: &mut HolArena, ta: TermId, tb: TermId, tr: TermId| {
        let base = mk_app2(ar, vrel, nz, nz);
        let rk_y = mk_app2(ar, vrel, vk, vy);
        let sk = mk_nat_suc(ar, vk);
        let yb = mk_nat_add(ar, vy, tb);
        let rsk_yb = mk_app2(ar, vrel, sk, yb);
        let step = { let premise_83 = { let c_imp_82 = mk_c_imp(ar, rk_y, rsk_yb); mk_c_forall(ar, 5, nat,c_imp_82) }; mk_c_forall(
            ar,
            4,
            nat,premise_83,
        ) };
        let hyp = mk_c_and(ar, base, step);
        let concl = mk_app2(ar, vrel, ta, tr);
        { let c_imp_84 = mk_c_imp(ar, hyp, concl); mk_c_forall(ar, 3, nnb,c_imp_84) }
    };

    let mut tp = TheoryProof::new(&mut a);
    let d_sm = ref_core_thm(core, &mut tp, spec_mul_def)?;
    let eq_fa_nnb = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, nnb)])
    };
    let eq_fa_nat = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, nat)])
    };
    let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
    let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;
    let sae = ref_core_thm(core, &mut tp, spec_add_eq)?;

    let s_unf = tp.unfold_const_app(d_sm, &[va, vb]);
    let base_tm = mk_app2(tp.arena_mut(), vrel, nz, nz);
    let r_base = tp.refl(base_tm);
    let rk_y = mk_app2(tp.arena_mut(), vrel, vk, vy);
    let sk = mk_nat_suc(tp.arena_mut(), vk);
    let e_yb = tp.forall_elim_many(l, sae, &[vy, vb]); // SPEC_ADD y b = C_NAT_ADD y b
    let r_sk = tp.arena_mut().mk_app(vrel, sk);
    let e_rsk = tp.app_eq(r_sk, e_yb);
    let e_inner = { let premise_86 = { let refl_85 = tp.refl(rk_y); tp.mk_comb(eq_imp,refl_85) }; tp.mk_comb(premise_86, e_rsk) };
    let e_fy = { let abs_87 = tp.abs(5, nat, e_inner); tp.mk_comb(eq_fa_nat,abs_87) };
    let e_fk = { let abs_88 = tp.abs(4, nat, e_fy); tp.mk_comb(eq_fa_nat,abs_88) };
    let e_hyp = { let comb_89 = tp.mk_comb(eq_and, r_base); tp.mk_comb(comb_89, e_fk) };
    let r_ar = { let app2_90 = mk_app2(tp.arena_mut(), vrel, va, vr); tp.refl(app2_90) };
    let e_body = { let comb_91 = tp.mk_comb(eq_imp, e_hyp); tp.mk_comb(comb_91, r_ar) };
    let e_pred = { let premise_93 = { let abs_92 = tp.abs(3, nnb, e_body); tp.mk_comb(eq_fa_nnb,abs_92) }; tp.abs(2, nat,premise_93) };
    let ch_nat = tp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);
    let s_spec_eq_ch = { let app_eq_94 = tp.app_eq(ch_nat, e_pred); tp.trans(s_unf,app_eq_94) };

    let ind_pred = {
        let ar = tp.arena_mut();
        let mul_ab = mk_nat_mul(ar, va, vb);
        let p = mk_p_mul(ar, va, vb, mul_ab);
        mk_lam(ar, 0, nat, p)
    };
    let mul_z = ref_core_thm(core, &mut tp, prov.nat_mul_zero)?;
    let mul_s = ref_core_thm(core, &mut tp, prov.nat_mul_suc)?;
    let add_comm = ref_core_thm(core, &mut tp, prov.nat_add_comm)?;
    let mul_0b = tp.inst_term(mul_z, vec![(0, nat, vb)]); // 0 * b = 0

    let hyp_tm = {
        let ar = tp.arena_mut();
        let base = mk_app2(ar, vrel, nz, nz);
        let yb = mk_nat_add(ar, vy, vb);
        let rsk_yb = mk_app2(ar, vrel, sk, yb);
        let step = { let premise_96 = { let c_imp_95 = mk_c_imp(ar, rk_y, rsk_yb); mk_c_forall(ar, 5, nat,c_imp_95) }; mk_c_forall(
            ar,
            4,
            nat,premise_96,
        ) };
        mk_c_and(ar, base, step)
    };
    let pz = {
        let h = tp.assume(hyp_tm);
        let h_base = tp.conj_l(l, h);
        let r0 = tp.arena_mut().mk_app(vrel, nz);
        let eq_r = tp.app_eq(r0, mul_0b);
        let r_goal = tp.eq_mp_rev(eq_r, h_base);
        let fa = { let disch_97 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, nnb,disch_97) };
        { let beta_98 = tp.beta(ind_pred, nz); tp.eq_mp_rev(beta_98, fa) }
    };
    let pa_app = tp.arena_mut().mk_app(ind_pred, va);
    let ps = {
        let h_pa = tp.assume(pa_app);
        let ih = { let beta_99 = tp.beta(ind_pred, va); tp.eq_mp(beta_99, h_pa) };
        let h = tp.assume(hyp_tm);
        let h_step = tp.conj_r(l, h);
        let ih_r = { let forall_elim_100 = tp.forall_elim(l, ih, vrel); tp.mp(l,forall_elim_100, h) };
        let ab = mk_nat_mul(tp.arena_mut(), va, vb);
        let r_sa_abb = { let forall_elim_many_101 = tp.forall_elim_many(l, h_step, &[va, ab]); tp.mp(l,forall_elim_many_101, ih_r) }; // R (SUC a) (a*b + b)
        let mul_sab = tp.inst_term(mul_s, vec![(0, nat, va), (1, nat, vb)]); // (SUC a)*b = b + a*b
        let comm = tp.inst_term(add_comm, vec![(0, nat, vb), (1, nat, ab)]); // b + a*b = a*b + b
        let mul_eq = tp.trans(mul_sab, comm); // (SUC a)*b = a*b + b
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let r_sa = tp.arena_mut().mk_app(vrel, sa);
        let eq_r = tp.app_eq(r_sa, mul_eq);
        let r_goal = tp.eq_mp_rev(eq_r, r_sa_abb);
        let fa = { let disch_102 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, nnb,disch_102) };
        let p_sa = { let beta_103 = tp.beta(ind_pred, sa); tp.eq_mp_rev(beta_103, fa) };
        { let disch_104 = tp.disch(l, pa_app, p_sa); tp.forall_intro(l, 0, nat,disch_104) }
    };
    let ind_thm = ref_core_thm(core, &mut tp, nl.nat_induction)?;
    let all_p = apply_induction(&mut tp, l, ind_thm, ind_pred, pz, ps);
    let wit_holds = tp.forall_elim(l, all_p, va);

    let pred_r = {
        let ar = tp.arena_mut();
        let body = mk_p_mul(ar, va, vb, vr);
        mk_lam(ar, 2, nat, body)
    };
    let wit_tm = mk_nat_mul(tp.arena_mut(), va, vb);
    let wit_app = { let beta_108 = tp.beta(pred_r, wit_tm); tp.eq_mp_rev(beta_108, wit_holds) };
    let ch_tm = tp.arena_mut().mk_app(ch_nat, pred_r);
    let ch_holds = { let beta_109 = tp.beta(pred_r, ch_tm); let premise_111 = { let choice_inst_110 = tp.choice_inst(l, nat, pred_r, wit_tm); tp.mp(l,choice_inst_110, wit_app) }; tp.eq_mp(beta_109,premise_111,
    ) };

    let graph_rel = {
        let ar = tp.arena_mut();
        let rhs = mk_nat_mul(ar, vk, vb);
        let eq = ar.mk_eq_typed(nat, vy, rhs);
        mk_lam_many(ar, &[(4, nat), (5, nat)], eq)
    };
    let g_base = { let beta_n_112 = tp.beta_n(graph_rel, &[nz, nz]); let sym_113 = tp.sym(mul_0b); tp.eq_mp_rev(beta_n_112,sym_113) };
    let g_step = {
        let prem = { let app_114 = tp.arena_mut().mk_app(graph_rel, vk); tp.arena_mut().mk_app(app_114, vy) };
        let h = tp.assume(prem);
        let eq_y = { let beta_n_115 = tp.beta_n(graph_rel, &[vk, vy]); tp.eq_mp(beta_n_115, h) }; // y = k * b
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let yb_eq = { let refl_116 = tp.refl(vb); tp.app2_eq(add_c, eq_y,refl_116) }; // y + b = k*b + b
        let kb = mk_nat_mul(tp.arena_mut(), vk, vb);
        let comm = tp.inst_term(add_comm, vec![(0, nat, kb), (1, nat, vb)]); // k*b + b = b + k*b
        let m_sk = { let inst_term_117 = tp.inst_term(mul_s, vec![(0, nat, vk), (1, nat, vb)]); tp.sym(inst_term_117) }; // b + k*b = (SUC k)*b
        let goal_eq = tp.trans_chain(&[yb_eq, comm, m_sk]);
        let yb = mk_nat_add(tp.arena_mut(), vy, vb);
        let concl = { let beta_n_118 = tp.beta_n(graph_rel, &[sk, yb]); tp.eq_mp_rev(beta_n_118, goal_eq) };
        { let disch_119 = tp.disch(l, prem, concl); tp.forall_intro_many(l, &[(4, nat), (5, nat)],disch_119) }
    };
    let ch_in_g = { let forall_elim_120 = tp.forall_elim(l, ch_holds, graph_rel); let conj_121 = tp.conj(l, g_base, g_step); tp.mp(
        l,forall_elim_120,conj_121,
    ) };
    let ch_eq_mul = { let beta_n_122 = tp.beta_n(graph_rel, &[va, ch_tm]); tp.eq_mp(beta_n_122, ch_in_g) };
    let final_eq = tp.trans(s_spec_eq_ch, ch_eq_mul);
    let _ = tp.forall_intro_many(l, &[(0, nat), (1, nat)], final_eq);
    admit_tp_0x07(core, &tp, "spec_mul_eq_nat_mul")
}

/// Proves `⊢ C_SPEC_POW2 0 = 1` and `⊢ ∀n. C_SPEC_POW2 (SUC n) = C_NAT_ADD (C_SPEC_POW2 n) (C_SPEC_POW2 n)`.
fn prove_spec_pow2_eqns(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_pow2_def: Hash,
    spec_forall_eq: Hash,
    spec_imp_eq: Hash,
    spec_and_eq: Hash,
    spec_add_eq: Hash,
) -> Result<(Hash, Hash), String> {
    // Prove `∀n. C_SPEC_POW2 n = C_NAT_POW2 n` (using `prov.nat_pow2_zero` and `prov.nat_pow2_suc`!)
    // Wait: let's check `C_NAT_POW2 (SUC n) = C_NAT_MUL C_N2 (C_NAT_POW2 n) = x + x`!
    // Even simpler: prove `∀n. C_SPEC_POW2 n = C_NAT_POW2 n` directly by `nat_induction`!
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let spec_pow2_eq = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let nnb = {
            let nb = a.ty_fun(nat, b);
            a.ty_fun(nat, nb)
        };
        let vn = a.mk_fvar(0, nat);
        let vr = a.mk_fvar(2, nat);
        let vrel = a.mk_fvar(3, nnb);
        let vk = a.mk_fvar(4, nat);
        let vy = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_suc(&mut a, nz);

        let mk_p_pow = |ar: &mut HolArena, tn: TermId, tr: TermId| {
            let base = mk_app2(ar, vrel, nz, n1);
            let rk_y = mk_app2(ar, vrel, vk, vy);
            let sk = mk_nat_suc(ar, vk);
            let yy = mk_nat_add(ar, vy, vy);
            let rsk_yy = mk_app2(ar, vrel, sk, yy);
            let step = { let premise_124 = { let c_imp_123 = mk_c_imp(ar, rk_y, rsk_yy); mk_c_forall(ar, 5, nat,c_imp_123) }; mk_c_forall(
                ar,
                4,
                nat,premise_124,
            ) };
            let hyp = mk_c_and(ar, base, step);
            let concl = mk_app2(ar, vrel, tn, tr);
            { let c_imp_125 = mk_c_imp(ar, hyp, concl); mk_c_forall(ar, 3, nnb,c_imp_125) }
        };

        let mut tp = TheoryProof::new(&mut a);
        let d_sp = ref_core_thm(core, &mut tp, spec_pow2_def)?;
        let eq_fa_nnb = {
            let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
            tp.inst_type(r, vec![(0, nnb)])
        };
        let eq_fa_nat = {
            let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
            tp.inst_type(r, vec![(0, nat)])
        };
        let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
        let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;
        let sae = ref_core_thm(core, &mut tp, spec_add_eq)?;

        let s_unf = tp.unfold_const_app(d_sp, &[vn]);
        let base_tm = mk_app2(tp.arena_mut(), vrel, nz, n1);
        let rk_y = mk_app2(tp.arena_mut(), vrel, vk, vy);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let e_yy = tp.forall_elim_many(l, sae, &[vy, vy]);
        let e_rsk = { let app_126 = tp.arena_mut().mk_app(vrel, sk); tp.app_eq(app_126, e_yy) };
        let e_inner = { let premise_128 = { let refl_127 = tp.refl(rk_y); tp.mk_comb(eq_imp,refl_127) }; tp.mk_comb(premise_128, e_rsk) };
        let e_fy = { let abs_129 = tp.abs(5, nat, e_inner); tp.mk_comb(eq_fa_nat,abs_129) };
        let e_fk = { let abs_130 = tp.abs(4, nat, e_fy); tp.mk_comb(eq_fa_nat,abs_130) };
        let e_hyp = { let premise_132 = { let refl_131 = tp.refl(base_tm); tp.mk_comb(eq_and,refl_131) }; tp.mk_comb(premise_132, e_fk) };
        let e_body = { let comb_133 = tp.mk_comb(eq_imp, e_hyp); let premise_135 = { let app2_134 = mk_app2(tp.arena_mut(), vrel, vn, vr); tp.refl(app2_134) }; tp.mk_comb(comb_133,premise_135,
        ) };
        let e_pred = { let premise_137 = { let abs_136 = tp.abs(3, nnb, e_body); tp.mk_comb(eq_fa_nnb,abs_136) }; tp.abs(2, nat,premise_137) };
        let ch_nat = tp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);
        let s_spec_eq_ch = { let app_eq_138 = tp.app_eq(ch_nat, e_pred); tp.trans(s_unf,app_eq_138) };

        // Prove `∀x. C_NAT_MUL C_N2 x = C_NAT_ADD x x`:
        let mul_z = ref_core_thm(core, &mut tp, prov.nat_mul_zero)?;
        let mul_s = ref_core_thm(core, &mut tp, prov.nat_mul_suc)?;
        let add_zr = ref_core_thm(core, &mut tp, prov.nat_add_zero_r)?;
        let d_n2 = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_N2)?)?;
        let pow2_z = ref_core_thm(core, &mut tp, prov.nat_pow2_zero)?;
        let pow2_s = ref_core_thm(core, &mut tp, prov.nat_pow2_suc)?;

        // Helper: `C_NAT_POW2 (SUC x) = C_NAT_ADD (C_NAT_POW2 x) (C_NAT_POW2 x)`
        let pow2_suc_dbl = |tp: &mut TheoryProof<'_>, x: TermId| -> Step {
            let ps = tp.inst_term(pow2_s, vec![(0, nat, x)]); // pow2(SUC x) = C_N2 * pow2 x  (or pow2 x + pow2 x)
            // Let's check whether `prov.nat_pow2_suc` is `2 * pow2 n` or `pow2 n + pow2 n`:
            let px = archive_theories::prov_holw_v2::mk_nat_pow2(tp.arena_mut(), x);
            let target_rhs = mk_nat_add(tp.arena_mut(), px, px);
            let got_rhs = match tp.arena_mut().terms.get(ps.concl).expect("interned term").clone() {
                TermKind::App(_, r) => r,
                _ => target_rhs,
            };
            if got_rhs == target_rhs {
                return ps;
            }
            // Otherwise it is `C_NAT_MUL C_N2 px` (or `C_NAT_ADD px px` with `C_N2`):
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let e1 = { let refl_139 = tp.refl(px); tp.app2_eq(mul_c, d_n2,refl_139) }; // (SUC (SUC 0)) * px
            let s1 = tp.inst_term(mul_s, vec![(0, nat, n1), (1, nat, px)]); // px + (SUC 0)*px
            let s2 = tp.inst_term(mul_s, vec![(0, nat, nz), (1, nat, px)]); // px + 0*px
            let s3 = tp.inst_term(mul_z, vec![(0, nat, px)]); // 0*px = 0
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let s23 = { let premise_141 = { let refl_140 = tp.refl(px); tp.app2_eq(add_c,refl_140, s3) }; tp.trans(s2,premise_141) }; // (SUC 0)*px = px + 0
            let s234 = { let inst_term_142 = tp.inst_term(add_zr, vec![(0, nat, px)]); tp.trans(s23,inst_term_142) }; // (SUC 0)*px = px
            let s12 = { let premise_144 = { let refl_143 = tp.refl(px); tp.app2_eq(add_c,refl_143, s234) }; tp.trans(s1,premise_144) };
            tp.trans_chain(&[ps, e1, s12])
        };

        let ind_pred = {
            let ar = tp.arena_mut();
            let pn = archive_theories::prov_holw_v2::mk_nat_pow2(ar, vn);
            let p = mk_p_pow(ar, vn, pn);
            mk_lam(ar, 0, nat, p)
        };
        let hyp_tm = {
            let ar = tp.arena_mut();
            let base = mk_app2(ar, vrel, nz, n1);
            let yy = mk_nat_add(ar, vy, vy);
            let rsk_yy = mk_app2(ar, vrel, sk, yy);
            let step = { let premise_146 = { let c_imp_145 = mk_c_imp(ar, rk_y, rsk_yy); mk_c_forall(ar, 5, nat,c_imp_145) }; mk_c_forall(
                ar,
                4,
                nat,premise_146,
            ) };
            mk_c_and(ar, base, step)
        };
        let pz = {
            let h = tp.assume(hyp_tm);
            let h_base = tp.conj_l(l, h);
            let r0 = tp.arena_mut().mk_app(vrel, nz);
            let eq_r = tp.app_eq(r0, pow2_z);
            let r_goal = tp.eq_mp_rev(eq_r, h_base);
            let fa = { let disch_147 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, nnb,disch_147) };
            { let beta_148 = tp.beta(ind_pred, nz); tp.eq_mp_rev(beta_148, fa) }
        };
        let pa_app = tp.arena_mut().mk_app(ind_pred, vn);
        let ps_step = {
            let h_pa = tp.assume(pa_app);
            let ih = { let beta_149 = tp.beta(ind_pred, vn); tp.eq_mp(beta_149, h_pa) };
            let h = tp.assume(hyp_tm);
            let h_step = tp.conj_r(l, h);
            let ih_r = { let forall_elim_150 = tp.forall_elim(l, ih, vrel); tp.mp(l,forall_elim_150, h) };
            let pn = archive_theories::prov_holw_v2::mk_nat_pow2(tp.arena_mut(), vn);
            let r_sn = { let forall_elim_many_151 = tp.forall_elim_many(l, h_step, &[vn, pn]); tp.mp(l,forall_elim_many_151, ih_r) };
            let eq_dbl = pow2_suc_dbl(&mut tp, vn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let eq_r = { let app_152 = tp.arena_mut().mk_app(vrel, sn); tp.app_eq(app_152, eq_dbl) };
            let r_goal = tp.eq_mp_rev(eq_r, r_sn);
            let fa = { let disch_153 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, nnb,disch_153) };
            let p_sn = { let beta_154 = tp.beta(ind_pred, sn); tp.eq_mp_rev(beta_154, fa) };
            { let disch_155 = tp.disch(l, pa_app, p_sn); tp.forall_intro(l, 0, nat,disch_155) }
        };
        let ind_thm = ref_core_thm(core, &mut tp, nl.nat_induction)?;
        let all_p = apply_induction(&mut tp, l, ind_thm, ind_pred, pz, ps_step);
        let wit_holds = tp.forall_elim(l, all_p, vn);

        let pred_r = {
            let ar = tp.arena_mut();
            let body = mk_p_pow(ar, vn, vr);
            mk_lam(ar, 2, nat, body)
        };
        let wit_tm = archive_theories::prov_holw_v2::mk_nat_pow2(tp.arena_mut(), vn);
        let wit_app = { let beta_159 = tp.beta(pred_r, wit_tm); tp.eq_mp_rev(beta_159, wit_holds) };
        let ch_tm = tp.arena_mut().mk_app(ch_nat, pred_r);
        let ch_holds = { let beta_160 = tp.beta(pred_r, ch_tm); let premise_162 = { let choice_inst_161 = tp.choice_inst(l, nat, pred_r, wit_tm); tp.mp(l,choice_inst_161, wit_app) }; tp.eq_mp(beta_160,premise_162,
        ) };

        let graph_rel = {
            let ar = tp.arena_mut();
            let rhs = archive_theories::prov_holw_v2::mk_nat_pow2(ar, vk);
            let eq = ar.mk_eq_typed(nat, vy, rhs);
            mk_lam_many(ar, &[(4, nat), (5, nat)], eq)
        };
        let g_base = { let beta_n_163 = tp.beta_n(graph_rel, &[nz, n1]); let sym_164 = tp.sym(pow2_z); tp.eq_mp_rev(beta_n_163,sym_164) };
        let g_step = {
            let prem = { let app_165 = tp.arena_mut().mk_app(graph_rel, vk); tp.arena_mut().mk_app(app_165, vy) };
            let h = tp.assume(prem);
            let eq_y = { let beta_n_166 = tp.beta_n(graph_rel, &[vk, vy]); tp.eq_mp(beta_n_166, h) };
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let yy_eq = tp.app2_eq(add_c, eq_y, eq_y);
            let dbl_sym = { let pow2_suc_dbl_167 = pow2_suc_dbl(&mut tp, vk); tp.sym(pow2_suc_dbl_167) };
            let goal_eq = tp.trans(yy_eq, dbl_sym);
            let yy = mk_nat_add(tp.arena_mut(), vy, vy);
            let concl = { let beta_n_168 = tp.beta_n(graph_rel, &[sk, yy]); tp.eq_mp_rev(beta_n_168, goal_eq) };
            { let disch_169 = tp.disch(l, prem, concl); tp.forall_intro_many(l, &[(4, nat), (5, nat)],disch_169) }
        };
        let ch_in_g = { let forall_elim_170 = tp.forall_elim(l, ch_holds, graph_rel); let conj_171 = tp.conj(l, g_base, g_step); tp.mp(
            l,forall_elim_170,conj_171,
        ) };
        let ch_eq = { let beta_n_172 = tp.beta_n(graph_rel, &[vn, ch_tm]); tp.eq_mp(beta_n_172, ch_in_g) };
        let final_eq = tp.trans(s_spec_eq_ch, ch_eq); // C_SPEC_POW2 n = C_NAT_POW2 n
        let _ = tp.forall_intro(l, 0, nat, final_eq);
        admit_tp_0x07(core, &tp, "spec_pow2_eq_nat_pow2")?
    };

    // Derive `C_SPEC_POW2 0 = 1` and `∀n. C_SPEC_POW2 (SUC n) = C_NAT_ADD (C_SPEC_POW2 n) (C_SPEC_POW2 n)`
    let spec_pow2_zero = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let eq_p = ref_core_thm(core, &mut tp, spec_pow2_eq)?;
        let e1 = tp.forall_elim(l, eq_p, nz);
        let e2 = ref_core_thm(core, &mut tp, prov.nat_pow2_zero)?;
        let _ = tp.trans(e1, e2);
        admit_tp_0x07(core, &tp, "spec_pow2_zero")?
    };

    let spec_pow2_suc = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_suc(&mut a, nz);
        let mut tp = TheoryProof::new(&mut a);
        let eq_p = ref_core_thm(core, &mut tp, spec_pow2_eq)?;
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let e1 = tp.forall_elim(l, eq_p, sn); // SPEC_POW2 (SUC n) = C_NAT_POW2 (SUC n)
        let pow2_s = ref_core_thm(core, &mut tp, prov.nat_pow2_suc)?;
        let ps = tp.inst_term(pow2_s, vec![(0, nat, vn)]);
        let pn = archive_theories::prov_holw_v2::mk_nat_pow2(tp.arena_mut(), vn);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let target_rhs = mk_nat_add(tp.arena_mut(), pn, pn);
        let got_rhs = match tp.arena_mut().terms.get(ps.concl).expect("interned term").clone() {
            TermKind::App(_, r) => r,
            _ => target_rhs,
        };
        let e2 = if got_rhs == target_rhs {
            ps
        } else {
            let d_n2 = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_N2)?)?;
            let mul_z = ref_core_thm(core, &mut tp, prov.nat_mul_zero)?;
            let mul_s = ref_core_thm(core, &mut tp, prov.nat_mul_suc)?;
            let add_zr = ref_core_thm(core, &mut tp, prov.nat_add_zero_r)?;
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let m1 = { let refl_173 = tp.refl(pn); tp.app2_eq(mul_c, d_n2,refl_173) };
            let s1 = tp.inst_term(mul_s, vec![(0, nat, n1), (1, nat, pn)]);
            let s2 = tp.inst_term(mul_s, vec![(0, nat, nz), (1, nat, pn)]);
            let s3 = tp.inst_term(mul_z, vec![(0, nat, pn)]);
            let s234 = { let premise_175 = &[
                s2,
                { let refl_174 = tp.refl(pn); tp.app2_eq(add_c,refl_174, s3) },
                tp.inst_term(add_zr, vec![(0, nat, pn)]),
            ]; tp.trans_chain(premise_175) };
            let s12 = { let premise_177 = { let refl_176 = tp.refl(pn); tp.app2_eq(add_c,refl_176, s234) }; tp.trans(s1,premise_177) };
            tp.trans_chain(&[ps, m1, s12])
        };
        let e_n_sym = { let forall_elim_178 = tp.forall_elim(l, eq_p, vn); tp.sym(forall_elim_178) }; // C_NAT_POW2 n = SPEC_POW2 n
        let e3 = tp.app2_eq(add_c, e_n_sym, e_n_sym);
        let eq_all = tp.trans_chain(&[e1, e2, e3]);
        let _ = tp.forall_intro(l, 0, nat, eq_all);
        admit_tp_0x07(core, &tp, "spec_pow2_suc")?
    };

    Ok((spec_pow2_zero, spec_pow2_suc))
}

/// Proves `⊢ ∀xs ys. C_SPEC_BAPPEND xs ys = C_APPEND<Byte> xs ys`.
fn prove_spec_bappend_eq_append(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_bappend_def: Hash,
    spec_forall_eq: Hash,
    spec_imp_eq: Hash,
    spec_and_eq: Hash,
) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let b = a.ty_bool();
    let bbb_rel = {
        let bb = a.ty_fun(bytes, b);
        a.ty_fun(bytes, bb)
    };
    let vxs = a.mk_fvar(0, bytes);
    let vys = a.mk_fvar(1, bytes);
    let vr = a.mk_fvar(2, bytes);
    let vrel = a.mk_fvar(3, bbb_rel);
    let vh = a.mk_fvar(4, byte);
    let vt = a.mk_fvar(5, bytes);
    let vres = a.mk_fvar(6, bytes);
    let nil_b = mk_nil(&mut a, byte);

    let mk_p_app = |ar: &mut HolArena, txs: TermId, tys: TermId, tr: TermId| {
        let base = mk_app2(ar, vrel, nil_b, tys);
        let rt_res = mk_app2(ar, vrel, vt, vres);
        let ht = mk_cons(ar, byte, vh, vt);
        let hres = mk_cons(ar, byte, vh, vres);
        let rht = mk_app2(ar, vrel, ht, hres);
        let step = { let premise_181 = { let premise_180 = { let c_imp_179 = mk_c_imp(ar, rt_res, rht); mk_c_forall(ar, 6, bytes,c_imp_179) }; mk_c_forall(
                ar,
                5,
                bytes,premise_180,
            ) }; mk_c_forall(
            ar,
            4,
            byte,premise_181,
        ) };
        let hyp = mk_c_and(ar, base, step);
        let concl = mk_app2(ar, vrel, txs, tr);
        { let c_imp_182 = mk_c_imp(ar, hyp, concl); mk_c_forall(ar, 3, bbb_rel,c_imp_182) }
    };

    let mut tp = TheoryProof::new(&mut a);
    let d_sb = ref_core_thm(core, &mut tp, spec_bappend_def)?;
    let d_bnil = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BNIL)?)?;
    let d_bcons = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BCONS)?)?;
    let eq_fa_rel = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, bbb_rel)])
    };
    let eq_fa_byte = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let eq_fa_bytes = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, bytes)])
    };
    let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
    let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;

    let s_unf = tp.unfold_const_app(d_sb, &[vxs, vys]);
    let e_base = { let refl_183 = tp.refl(vys); tp.app2_eq(vrel, d_bnil,refl_183) };
    let rt_res = mk_app2(tp.arena_mut(), vrel, vt, vres);
    let e_ht = tp.unfold_const_app(d_bcons, &[vh, vt]);
    let e_hres = tp.unfold_const_app(d_bcons, &[vh, vres]);
    let e_rht = tp.app2_eq(vrel, e_ht, e_hres);
    let e_inner = { let premise_191 = { let refl_190 = tp.refl(rt_res); tp.mk_comb(eq_imp,refl_190) }; tp.mk_comb(premise_191, e_rht) };
    let e_fres = { let abs_192 = tp.abs(6, bytes, e_inner); tp.mk_comb(eq_fa_bytes,abs_192) };
    let e_ft = { let abs_193 = tp.abs(5, bytes, e_fres); tp.mk_comb(eq_fa_bytes,abs_193) };
    let e_fh = { let abs_194 = tp.abs(4, byte, e_ft); tp.mk_comb(eq_fa_byte,abs_194) };
    let e_hyp = { let comb_195 = tp.mk_comb(eq_and, e_base); tp.mk_comb(comb_195, e_fh) };
    let e_body = { let comb_196 = tp.mk_comb(eq_imp, e_hyp); let premise_198 = { let app2_197 = mk_app2(tp.arena_mut(), vrel, vxs, vr); tp.refl(app2_197) }; tp.mk_comb(comb_196,premise_198,
    ) };
    let e_pred = { let premise_200 = { let abs_199 = tp.abs(3, bbb_rel, e_body); tp.mk_comb(eq_fa_rel,abs_199) }; tp.abs(2, bytes,premise_200) };
    let ch_bytes = tp.arena_mut().mk_const(CONST_CHOICE, vec![bytes]);
    let s_spec_eq_ch = { let app_eq_201 = tp.app_eq(ch_bytes, e_pred); tp.trans(s_unf,app_eq_201) };

    // Prove `∀xs. P_app(xs, ys, APPEND xs ys)` by `list_induction`!
    let ind_pred = {
        let ar = tp.arena_mut();
        let app_xy = mk_append(ar, byte, vxs, vys);
        { let p_app_202 = mk_p_app(ar, vxs, vys, app_xy); mk_lam(ar, 0, bytes,p_app_202) }
    };
    let hyp_tm = {
        let ar = tp.arena_mut();
        let base = mk_app2(ar, vrel, nil_b, vys);
        let ht = mk_cons(ar, byte, vh, vt);
        let hres = mk_cons(ar, byte, vh, vres);
        let rht = mk_app2(ar, vrel, ht, hres);
        let step = { let premise_205 = { let premise_204 = { let c_imp_203 = mk_c_imp(ar, rt_res, rht); mk_c_forall(ar, 6, bytes,c_imp_203) }; mk_c_forall(
                ar,
                5,
                bytes,premise_204,
            ) }; mk_c_forall(
            ar,
            4,
            byte,premise_205,
        ) };
        mk_c_and(ar, base, step)
    };
    let app_nil = append_nil_step(&mut tp, nl, byte, vys);
    let pz = {
        let h = tp.assume(hyp_tm);
        let h_base = tp.conj_l(l, h);
        let r_goal = { let premise_207 = { let app_206 = tp.arena_mut().mk_app(vrel, nil_b); tp.app_eq(app_206, app_nil) }; tp.eq_mp_rev(premise_207, h_base) };
        let fa = { let disch_208 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, bbb_rel,disch_208) };
        { let beta_209 = tp.beta(ind_pred, nil_b); tp.eq_mp_rev(beta_209, fa) }
    };
    let pt_app = tp.arena_mut().mk_app(ind_pred, vt);
    let ps = {
        let h_pt = tp.assume(pt_app);
        let ih = { let beta_210 = tp.beta(ind_pred, vt); tp.eq_mp(beta_210, h_pt) };
        let h = tp.assume(hyp_tm);
        let h_step = tp.conj_r(l, h);
        let ih_r = { let forall_elim_211 = tp.forall_elim(l, ih, vrel); tp.mp(l,forall_elim_211, h) };
        let app_ty = mk_append(tp.arena_mut(), byte, vt, vys);
        let r_ht = { let forall_elim_many_212 = tp.forall_elim_many(l, h_step, &[vh, vt, app_ty]); tp.mp(l,forall_elim_many_212, ih_r) };
        let app_c = append_cons_step(&mut tp, nl, byte, vh, vt, vys);
        let ht = mk_cons(tp.arena_mut(), byte, vh, vt);
        let r_goal = { let premise_214 = { let app_213 = tp.arena_mut().mk_app(vrel, ht); tp.app_eq(app_213, app_c) }; tp.eq_mp_rev(premise_214, r_ht) };
        let fa = { let disch_215 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, bbb_rel,disch_215) };
        let p_ht = { let beta_216 = tp.beta(ind_pred, ht); tp.eq_mp_rev(beta_216, fa) };
        { let disch_217 = tp.disch(l, pt_app, p_ht); tp.forall_intro_many(l, &[(4, byte), (5, bytes)],disch_217) }
    };
    let ind_thm = {
        let r = ref_core_thm(core, &mut tp, nl.list_induction)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let all_p = apply_induction(&mut tp, l, ind_thm, ind_pred, pz, ps);
    let wit_holds = tp.forall_elim(l, all_p, vxs);

    let pred_r = {
        let ar = tp.arena_mut();
        { let p_app_221 = mk_p_app(ar, vxs, vys, vr); mk_lam(ar, 2, bytes,p_app_221) }
    };
    let wit_tm = mk_append(tp.arena_mut(), byte, vxs, vys);
    let wit_app = { let beta_222 = tp.beta(pred_r, wit_tm); tp.eq_mp_rev(beta_222, wit_holds) };
    let ch_tm = tp.arena_mut().mk_app(ch_bytes, pred_r);
    let ch_holds = { let beta_223 = tp.beta(pred_r, ch_tm); let premise_225 = { let choice_inst_224 = tp.choice_inst(l, bytes, pred_r, wit_tm); tp.mp(l,choice_inst_224, wit_app) }; tp.eq_mp(beta_223,premise_225,
    ) };

    let graph_rel = {
        let ar = tp.arena_mut();
        let rhs = mk_append(ar, byte, vt, vys);
        { let eq_typed_226 = ar.mk_eq_typed(bytes, vres, rhs); mk_lam_many(ar, &[(5, bytes), (6, bytes)],eq_typed_226) }
    };
    let g_base = { let beta_n_227 = tp.beta_n(graph_rel, &[nil_b, vys]); let sym_228 = tp.sym(app_nil); tp.eq_mp_rev(beta_n_227,sym_228) };
    let g_step = {
        let prem = { let app_229 = tp.arena_mut().mk_app(graph_rel, vt); tp.arena_mut().mk_app(app_229, vres) };
        let h = tp.assume(prem);
        let eq_r = { let beta_n_230 = tp.beta_n(graph_rel, &[vt, vres]); tp.eq_mp(beta_n_230, h) };
        let cons_c = tp.arena_mut().mk_const(C_LIST_CONS, vec![byte]);
        let h_eq = { let refl_231 = tp.refl(vh); tp.app2_eq(cons_c,refl_231, eq_r) };
        let app_c_sym = { let append_cons_step_232 = append_cons_step(&mut tp, nl, byte, vh, vt, vys); tp.sym(append_cons_step_232) };
        let goal_eq = tp.trans(h_eq, app_c_sym);
        let ht = mk_cons(tp.arena_mut(), byte, vh, vt);
        let hres = mk_cons(tp.arena_mut(), byte, vh, vres);
        let concl = { let beta_n_233 = tp.beta_n(graph_rel, &[ht, hres]); tp.eq_mp_rev(beta_n_233, goal_eq) };
        { let disch_234 = tp.disch(l, prem, concl); tp.forall_intro_many(
            l,
            &[(4, byte), (5, bytes), (6, bytes)],disch_234,
        ) }
    };
    let ch_in_g = { let forall_elim_235 = tp.forall_elim(l, ch_holds, graph_rel); let conj_236 = tp.conj(l, g_base, g_step); tp.mp(
        l,forall_elim_235,conj_236,
    ) };
    let ch_eq = { let beta_n_237 = tp.beta_n(graph_rel, &[vxs, ch_tm]); tp.eq_mp(beta_n_237, ch_in_g) };
    let final_eq = tp.trans(s_spec_eq_ch, ch_eq);
    let _ = tp.forall_intro_many(l, &[(0, bytes), (1, bytes)], final_eq);
    admit_tp_0x07(core, &tp, "spec_bappend_eq_append")
}

/// Proves `⊢ ∀xs ys. C_SPEC_LIST_APPEND['0] xs ys = C_APPEND['0] xs ys`.
fn prove_spec_list_append_eq_append(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_la_def: Hash,
    spec_forall_eq: Hash,
    spec_imp_eq: Hash,
    spec_and_eq: Hash,
) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let tv0 = a.ty_var(0);
    let l0 = ty_list(&mut a, tv0);
    let b = a.ty_bool();
    let rel_ty = {
        let lb = a.ty_fun(l0, b);
        a.ty_fun(l0, lb)
    };
    let vxs = a.mk_fvar(0, l0);
    let vys = a.mk_fvar(1, l0);
    let vr = a.mk_fvar(2, l0);
    let vrel = a.mk_fvar(3, rel_ty);
    let vh = a.mk_fvar(4, tv0);
    let vt = a.mk_fvar(5, l0);
    let vres = a.mk_fvar(6, l0);
    let nil_0 = mk_nil(&mut a, tv0);

    let mk_p_app = |ar: &mut HolArena, txs: TermId, tys: TermId, tr: TermId| {
        let base = mk_app2(ar, vrel, nil_0, tys);
        let rt_res = mk_app2(ar, vrel, vt, vres);
        let ht = mk_cons(ar, tv0, vh, vt);
        let hres = mk_cons(ar, tv0, vh, vres);
        let rht = mk_app2(ar, vrel, ht, hres);
        let step = { let premise_240 = { let premise_239 = { let c_imp_238 = mk_c_imp(ar, rt_res, rht); mk_c_forall(ar, 6, l0,c_imp_238) }; mk_c_forall(
                ar,
                5,
                l0,premise_239,
            ) }; mk_c_forall(
            ar,
            4,
            tv0,premise_240,
        ) };
        let hyp = mk_c_and(ar, base, step);
        let concl = mk_app2(ar, vrel, txs, tr);
        { let c_imp_241 = mk_c_imp(ar, hyp, concl); mk_c_forall(ar, 3, rel_ty,c_imp_241) }
    };

    let mut tp = TheoryProof::new(&mut a);
    let d_sla = ref_core_thm(core, &mut tp, spec_la_def)?;
    let eq_fa_rel = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, rel_ty)])
    };
    let eq_fa_0 = ref_core_thm(core, &mut tp, spec_forall_eq)?;
    let eq_fa_l0 = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, l0)])
    };
    let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
    let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;

    let s_unf = tp.unfold_const_app(d_sla, &[vxs, vys]);
    let base_tm = mk_app2(tp.arena_mut(), vrel, nil_0, vys);
    let rt_res = mk_app2(tp.arena_mut(), vrel, vt, vres);
    let ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
    let hres = mk_cons(tp.arena_mut(), tv0, vh, vres);
    let rht = mk_app2(tp.arena_mut(), vrel, ht, hres);
    let e_inner = { let premise_243 = { let refl_242 = tp.refl(rt_res); tp.mk_comb(eq_imp,refl_242) }; let refl_244 = tp.refl(rht); tp.mk_comb(premise_243,refl_244) };
    let e_fres = { let abs_245 = tp.abs(6, l0, e_inner); tp.mk_comb(eq_fa_l0,abs_245) };
    let e_ft = { let abs_246 = tp.abs(5, l0, e_fres); tp.mk_comb(eq_fa_l0,abs_246) };
    let e_fh = { let abs_247 = tp.abs(4, tv0, e_ft); tp.mk_comb(eq_fa_0,abs_247) };
    let e_hyp = { let premise_249 = { let refl_248 = tp.refl(base_tm); tp.mk_comb(eq_and,refl_248) }; tp.mk_comb(premise_249, e_fh) };
    let e_body = { let comb_250 = tp.mk_comb(eq_imp, e_hyp); let premise_252 = { let app2_251 = mk_app2(tp.arena_mut(), vrel, vxs, vr); tp.refl(app2_251) }; tp.mk_comb(comb_250,premise_252,
    ) };
    let e_pred = { let premise_254 = { let abs_253 = tp.abs(3, rel_ty, e_body); tp.mk_comb(eq_fa_rel,abs_253) }; tp.abs(2, l0,premise_254) };
    let ch_l0 = tp.arena_mut().mk_const(CONST_CHOICE, vec![l0]);
    let s_spec_eq_ch = { let app_eq_255 = tp.app_eq(ch_l0, e_pred); tp.trans(s_unf,app_eq_255) };

    let ind_pred = {
        let ar = tp.arena_mut();
        let app_xy = mk_append(ar, tv0, vxs, vys);
        { let p_app_256 = mk_p_app(ar, vxs, vys, app_xy); mk_lam(ar, 0, l0,p_app_256) }
    };
    let hyp_tm = {
        let ar = tp.arena_mut();
        let step = { let premise_259 = { let premise_258 = { let c_imp_257 = mk_c_imp(ar, rt_res, rht); mk_c_forall(ar, 6, l0,c_imp_257) }; mk_c_forall(
                ar,
                5,
                l0,premise_258,
            ) }; mk_c_forall(
            ar,
            4,
            tv0,premise_259,
        ) };
        mk_c_and(ar, base_tm, step)
    };
    let app_nil = append_nil_step(&mut tp, nl, tv0, vys);
    let pz = {
        let h = tp.assume(hyp_tm);
        let h_base = tp.conj_l(l, h);
        let r_goal = { let premise_261 = { let app_260 = tp.arena_mut().mk_app(vrel, nil_0); tp.app_eq(app_260, app_nil) }; tp.eq_mp_rev(premise_261, h_base) };
        let fa = { let disch_262 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, rel_ty,disch_262) };
        { let beta_263 = tp.beta(ind_pred, nil_0); tp.eq_mp_rev(beta_263, fa) }
    };
    let pt_app = tp.arena_mut().mk_app(ind_pred, vt);
    let ps = {
        let h_pt = tp.assume(pt_app);
        let ih = { let beta_264 = tp.beta(ind_pred, vt); tp.eq_mp(beta_264, h_pt) };
        let h = tp.assume(hyp_tm);
        let h_step = tp.conj_r(l, h);
        let ih_r = { let forall_elim_265 = tp.forall_elim(l, ih, vrel); tp.mp(l,forall_elim_265, h) };
        let app_ty = mk_append(tp.arena_mut(), tv0, vt, vys);
        let r_ht = { let forall_elim_many_266 = tp.forall_elim_many(l, h_step, &[vh, vt, app_ty]); tp.mp(l,forall_elim_many_266, ih_r) };
        let app_c = append_cons_step(&mut tp, nl, tv0, vh, vt, vys);
        let r_goal = { let premise_268 = { let app_267 = tp.arena_mut().mk_app(vrel, ht); tp.app_eq(app_267, app_c) }; tp.eq_mp_rev(premise_268, r_ht) };
        let fa = { let disch_269 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 3, rel_ty,disch_269) };
        let p_ht = { let beta_270 = tp.beta(ind_pred, ht); tp.eq_mp_rev(beta_270, fa) };
        { let disch_271 = tp.disch(l, pt_app, p_ht); tp.forall_intro_many(l, &[(4, tv0), (5, l0)],disch_271) }
    };
    let ind_thm = ref_core_thm(core, &mut tp, nl.list_induction)?;
    let all_p = apply_induction(&mut tp, l, ind_thm, ind_pred, pz, ps);
    let wit_holds = tp.forall_elim(l, all_p, vxs);

    let pred_r = {
        let ar = tp.arena_mut();
        { let p_app_275 = mk_p_app(ar, vxs, vys, vr); mk_lam(ar, 2, l0,p_app_275) }
    };
    let wit_tm = mk_append(tp.arena_mut(), tv0, vxs, vys);
    let wit_app = { let beta_276 = tp.beta(pred_r, wit_tm); tp.eq_mp_rev(beta_276, wit_holds) };
    let ch_tm = tp.arena_mut().mk_app(ch_l0, pred_r);
    let ch_holds = { let beta_277 = tp.beta(pred_r, ch_tm); let premise_279 = { let choice_inst_278 = tp.choice_inst(l, l0, pred_r, wit_tm); tp.mp(l,choice_inst_278, wit_app) }; tp.eq_mp(beta_277,premise_279,
    ) };

    let graph_rel = {
        let ar = tp.arena_mut();
        let rhs = mk_append(ar, tv0, vt, vys);
        { let eq_typed_280 = ar.mk_eq_typed(l0, vres, rhs); mk_lam_many(ar, &[(5, l0), (6, l0)],eq_typed_280) }
    };
    let g_base = { let beta_n_281 = tp.beta_n(graph_rel, &[nil_0, vys]); let sym_282 = tp.sym(app_nil); tp.eq_mp_rev(beta_n_281,sym_282) };
    let g_step = {
        let prem = { let app_283 = tp.arena_mut().mk_app(graph_rel, vt); tp.arena_mut().mk_app(app_283, vres) };
        let h = tp.assume(prem);
        let eq_r = { let beta_n_284 = tp.beta_n(graph_rel, &[vt, vres]); tp.eq_mp(beta_n_284, h) };
        let cons_c = tp.arena_mut().mk_const(C_LIST_CONS, vec![tv0]);
        let h_eq = { let refl_285 = tp.refl(vh); tp.app2_eq(cons_c,refl_285, eq_r) };
        let app_c_sym = { let append_cons_step_286 = append_cons_step(&mut tp, nl, tv0, vh, vt, vys); tp.sym(append_cons_step_286) };
        let goal_eq = tp.trans(h_eq, app_c_sym);
        let concl = { let beta_n_287 = tp.beta_n(graph_rel, &[ht, hres]); tp.eq_mp_rev(beta_n_287, goal_eq) };
        { let disch_288 = tp.disch(l, prem, concl); tp.forall_intro_many(l, &[(4, tv0), (5, l0), (6, l0)],disch_288) }
    };
    let ch_in_g = { let forall_elim_289 = tp.forall_elim(l, ch_holds, graph_rel); let conj_290 = tp.conj(l, g_base, g_step); tp.mp(
        l,forall_elim_289,conj_290,
    ) };
    let ch_eq = { let beta_n_291 = tp.beta_n(graph_rel, &[vxs, ch_tm]); tp.eq_mp(beta_n_291, ch_in_g) };
    let final_eq = tp.trans(s_spec_eq_ch, ch_eq);
    let _ = tp.forall_intro_many(l, &[(0, l0), (1, l0)], final_eq);
    admit_tp_0x07(core, &tp, "spec_list_append_eq_append")
}

/// Proves `⊢ ∀xs. C_SPEC_BLEN xs = C_LIST_LEN<Byte> xs`.
fn prove_spec_blen_eq_list_len(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_blen_def: Hash,
    spec_forall_eq: Hash,
    spec_imp_eq: Hash,
    spec_and_eq: Hash,
) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let nat = ty_nat(&mut a);
    let b = a.ty_bool();
    let rel_ty = {
        let nb = a.ty_fun(nat, b);
        a.ty_fun(bytes, nb)
    };
    let vxs = a.mk_fvar(0, bytes);
    let vn = a.mk_fvar(1, nat);
    let vrel = a.mk_fvar(2, rel_ty);
    let vh = a.mk_fvar(3, byte);
    let vt = a.mk_fvar(4, bytes);
    let vk = a.mk_fvar(5, nat);
    let nil_b = mk_nil(&mut a, byte);
    let nz = mk_nat_zero(&mut a);

    let mk_p_len = |ar: &mut HolArena, txs: TermId, tn: TermId| {
        let base = mk_app2(ar, vrel, nil_b, nz);
        let rt_k = mk_app2(ar, vrel, vt, vk);
        let ht = mk_cons(ar, byte, vh, vt);
        let sk = mk_nat_suc(ar, vk);
        let rht = mk_app2(ar, vrel, ht, sk);
        let step = { let premise_294 = { let premise_293 = { let c_imp_292 = mk_c_imp(ar, rt_k, rht); mk_c_forall(ar, 5, nat,c_imp_292) }; mk_c_forall(
                ar,
                4,
                bytes,premise_293,
            ) }; mk_c_forall(
            ar,
            3,
            byte,premise_294,
        ) };
        let hyp = mk_c_and(ar, base, step);
        let concl = mk_app2(ar, vrel, txs, tn);
        { let c_imp_295 = mk_c_imp(ar, hyp, concl); mk_c_forall(ar, 2, rel_ty,c_imp_295) }
    };

    let mut tp = TheoryProof::new(&mut a);
    let d_blen = ref_core_thm(core, &mut tp, spec_blen_def)?;
    let d_bnil = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BNIL)?)?;
    let d_bcons = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BCONS)?)?;
    let eq_fa_rel = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, rel_ty)])
    };
    let eq_fa_byte = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let eq_fa_bytes = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, bytes)])
    };
    let eq_fa_nat = {
        let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
        tp.inst_type(r, vec![(0, nat)])
    };
    let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
    let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;

    let s_unf = tp.unfold_const_app(d_blen, &[vxs]);
    let e_base = { let refl_296 = tp.refl(nz); tp.app2_eq(vrel, d_bnil,refl_296) };
    let rt_k = mk_app2(tp.arena_mut(), vrel, vt, vk);
    let e_ht = tp.unfold_const_app(d_bcons, &[vh, vt]);
    let sk = mk_nat_suc(tp.arena_mut(), vk);
    let e_rht = { let refl_300 = tp.refl(sk); tp.app2_eq(vrel, e_ht,refl_300) };
    let e_inner = { let premise_302 = { let refl_301 = tp.refl(rt_k); tp.mk_comb(eq_imp,refl_301) }; tp.mk_comb(premise_302, e_rht) };
    let e_fk = { let abs_303 = tp.abs(5, nat, e_inner); tp.mk_comb(eq_fa_nat,abs_303) };
    let e_ft = { let abs_304 = tp.abs(4, bytes, e_fk); tp.mk_comb(eq_fa_bytes,abs_304) };
    let e_fh = { let abs_305 = tp.abs(3, byte, e_ft); tp.mk_comb(eq_fa_byte,abs_305) };
    let e_hyp = { let comb_306 = tp.mk_comb(eq_and, e_base); tp.mk_comb(comb_306, e_fh) };
    let e_body = { let comb_307 = tp.mk_comb(eq_imp, e_hyp); let premise_309 = { let app2_308 = mk_app2(tp.arena_mut(), vrel, vxs, vn); tp.refl(app2_308) }; tp.mk_comb(comb_307,premise_309,
    ) };
    let e_pred = { let premise_311 = { let abs_310 = tp.abs(2, rel_ty, e_body); tp.mk_comb(eq_fa_rel,abs_310) }; tp.abs(1, nat,premise_311) };
    let ch_nat = tp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);
    let s_spec_eq_ch = { let app_eq_312 = tp.app_eq(ch_nat, e_pred); tp.trans(s_unf,app_eq_312) };

    let len_nil = {
        let r = ref_core_thm(core, &mut tp, prov.list_len_nil)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let len_cons = {
        let r = ref_core_thm(core, &mut tp, prov.list_len_cons)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);

    let ind_pred = {
        let ar = tp.arena_mut();
        let lx = ar.mk_app(len_c, vxs);
        { let p_len_313 = mk_p_len(ar, vxs, lx); mk_lam(ar, 0, bytes,p_len_313) }
    };
    let hyp_tm = {
        let ar = tp.arena_mut();
        let base = mk_app2(ar, vrel, nil_b, nz);
        let ht = mk_cons(ar, byte, vh, vt);
        let rht = mk_app2(ar, vrel, ht, sk);
        let step = { let premise_316 = { let premise_315 = { let c_imp_314 = mk_c_imp(ar, rt_k, rht); mk_c_forall(ar, 5, nat,c_imp_314) }; mk_c_forall(
                ar,
                4,
                bytes,premise_315,
            ) }; mk_c_forall(
            ar,
            3,
            byte,premise_316,
        ) };
        mk_c_and(ar, base, step)
    };
    let pz = {
        let h = tp.assume(hyp_tm);
        let h_base = tp.conj_l(l, h);
        let r_goal = { let premise_318 = { let app_317 = tp.arena_mut().mk_app(vrel, nil_b); tp.app_eq(app_317, len_nil) }; tp.eq_mp_rev(premise_318, h_base) };
        let fa = { let disch_319 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 2, rel_ty,disch_319) };
        { let beta_320 = tp.beta(ind_pred, nil_b); tp.eq_mp_rev(beta_320, fa) }
    };
    let pt_app = tp.arena_mut().mk_app(ind_pred, vt);
    let ps = {
        let h_pt = tp.assume(pt_app);
        let ih = { let beta_321 = tp.beta(ind_pred, vt); tp.eq_mp(beta_321, h_pt) };
        let h = tp.assume(hyp_tm);
        let h_step = tp.conj_r(l, h);
        let ih_r = { let forall_elim_322 = tp.forall_elim(l, ih, vrel); tp.mp(l,forall_elim_322, h) };
        let lt = tp.arena_mut().mk_app(len_c, vt);
        let r_ht = { let forall_elim_many_323 = tp.forall_elim_many(l, h_step, &[vh, vt, lt]); tp.mp(l,forall_elim_many_323, ih_r) };
        let lc_i = tp.inst_term(len_cons, vec![(0, byte, vh), (1, bytes, vt)]);
        let ht = mk_cons(tp.arena_mut(), byte, vh, vt);
        let r_goal = { let premise_325 = { let app_324 = tp.arena_mut().mk_app(vrel, ht); tp.app_eq(app_324, lc_i) }; tp.eq_mp_rev(premise_325, r_ht) };
        let fa = { let disch_326 = tp.disch(l, hyp_tm, r_goal); tp.forall_intro(l, 2, rel_ty,disch_326) };
        let p_ht = { let beta_327 = tp.beta(ind_pred, ht); tp.eq_mp_rev(beta_327, fa) };
        { let disch_328 = tp.disch(l, pt_app, p_ht); tp.forall_intro_many(l, &[(3, byte), (4, bytes)],disch_328) }
    };
    let ind_thm = {
        let r = ref_core_thm(core, &mut tp, nl.list_induction)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let all_p = apply_induction(&mut tp, l, ind_thm, ind_pred, pz, ps);
    let wit_holds = tp.forall_elim(l, all_p, vxs);

    let pred_r = {
        let ar = tp.arena_mut();
        { let p_len_332 = mk_p_len(ar, vxs, vn); mk_lam(ar, 1, nat,p_len_332) }
    };
    let wit_tm = tp.arena_mut().mk_app(len_c, vxs);
    let wit_app = { let beta_333 = tp.beta(pred_r, wit_tm); tp.eq_mp_rev(beta_333, wit_holds) };
    let ch_tm = tp.arena_mut().mk_app(ch_nat, pred_r);
    let ch_holds = { let beta_334 = tp.beta(pred_r, ch_tm); let premise_336 = { let choice_inst_335 = tp.choice_inst(l, nat, pred_r, wit_tm); tp.mp(l,choice_inst_335, wit_app) }; tp.eq_mp(beta_334,premise_336,
    ) };

    let graph_rel = {
        let ar = tp.arena_mut();
        let rhs = ar.mk_app(len_c, vt);
        { let eq_typed_337 = ar.mk_eq_typed(nat, vk, rhs); mk_lam_many(ar, &[(4, bytes), (5, nat)],eq_typed_337) }
    };
    let g_base = { let beta_n_338 = tp.beta_n(graph_rel, &[nil_b, nz]); let sym_339 = tp.sym(len_nil); tp.eq_mp_rev(beta_n_338,sym_339) };
    let g_step = {
        let prem = { let app_340 = tp.arena_mut().mk_app(graph_rel, vt); tp.arena_mut().mk_app(app_340, vk) };
        let h = tp.assume(prem);
        let eq_k = { let beta_n_341 = tp.beta_n(graph_rel, &[vt, vk]); tp.eq_mp(beta_n_341, h) };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let sk_eq = tp.app_eq(suc_c, eq_k);
        let lc_sym = { let inst_term_342 = tp.inst_term(len_cons, vec![(0, byte, vh), (1, bytes, vt)]); tp.sym(inst_term_342) };
        let goal_eq = tp.trans(sk_eq, lc_sym);
        let ht = mk_cons(tp.arena_mut(), byte, vh, vt);
        let concl = { let beta_n_343 = tp.beta_n(graph_rel, &[ht, sk]); tp.eq_mp_rev(beta_n_343, goal_eq) };
        { let disch_344 = tp.disch(l, prem, concl); tp.forall_intro_many(l, &[(3, byte), (4, bytes), (5, nat)],disch_344) }
    };
    let ch_in_g = { let forall_elim_345 = tp.forall_elim(l, ch_holds, graph_rel); let conj_346 = tp.conj(l, g_base, g_step); tp.mp(
        l,forall_elim_345,conj_346,
    ) };
    let ch_eq = { let beta_n_347 = tp.beta_n(graph_rel, &[vxs, ch_tm]); tp.eq_mp(beta_n_347, ch_in_g) };
    let final_eq = tp.trans(s_spec_eq_ch, ch_eq);
    let _ = tp.forall_intro(l, 0, bytes, final_eq);
    admit_tp_0x07(core, &tp, "spec_blen_eq_list_len")
}

#[allow(clippy::type_complexity)]
fn prove_spec_le_lt_bridges(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_le_def: Hash,
    spec_lt_def: Hash,
    spec_forall_eq: Hash,
    spec_imp_eq: Hash,
    spec_and_eq: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash, Hash, Hash), String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // First prove unfolded `SPEC_LE m n = ∀P. (P m ∧ ∀k. P k ==> P (SUC k)) ==> P n` (with `logic` combinators)
    let spec_le_unfold = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let nb = a.ty_fun(nat, b);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vp = a.mk_fvar(2, nb);
        let vk = a.mk_fvar(3, nat);
        let mut tp = TheoryProof::new(&mut a);
        let d_le = ref_core_thm(core, &mut tp, spec_le_def)?;
        let eq_fa_nb = {
            let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
            tp.inst_type(r, vec![(0, nb)])
        };
        let eq_fa_nat = {
            let r = ref_core_thm(core, &mut tp, spec_forall_eq)?;
            tp.inst_type(r, vec![(0, nat)])
        };
        let eq_imp = ref_core_thm(core, &mut tp, spec_imp_eq)?;
        let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;
        let s_unf = tp.unfold_const_app(d_le, &[vm, vn]);
        let pm = tp.arena_mut().mk_app(vp, vm);
        let pk = tp.arena_mut().mk_app(vp, vk);
        let psk = { let nat_suc_348 = mk_nat_suc(tp.arena_mut(), vk); tp.arena_mut().mk_app(vp,nat_suc_348) };
        let pn = tp.arena_mut().mk_app(vp, vn);
        let e_in = { let premise_350 = { let refl_349 = tp.refl(pk); tp.mk_comb(eq_imp,refl_349) }; let refl_351 = tp.refl(psk); tp.mk_comb(premise_350,refl_351) };
        let e_fk = { let abs_352 = tp.abs(3, nat, e_in); tp.mk_comb(eq_fa_nat,abs_352) };
        let e_hyp = { let premise_354 = { let refl_353 = tp.refl(pm); tp.mk_comb(eq_and,refl_353) }; tp.mk_comb(premise_354, e_fk) };
        let e_body = { let comb_355 = tp.mk_comb(eq_imp, e_hyp); let refl_356 = tp.refl(pn); tp.mk_comb(comb_355,refl_356) };
        let _ = { let premise_358 = { let abs_357 = tp.abs(2, nb, e_body); tp.mk_comb(eq_fa_nb,abs_357) }; tp.trans(s_unf,premise_358) };
        admit_tp_0x07(core, &tp, "spec_le_unfold")?
    };

    // 1. `∀m. SPEC_LE m m`
    let spec_le_refl = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let nb = a.ty_fun(nat, b);
        let vm = a.mk_fvar(0, nat);
        let vp = a.mk_fvar(2, nb);
        let vk = a.mk_fvar(3, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u = { let ref_core_thm_359 = ref_core_thm(core, &mut tp, spec_le_unfold)?; tp.inst_term(ref_core_thm_359, vec![(0, nat, vm), (1, nat, vm)]) };
        let hyp_tm = {
            let ar = tp.arena_mut();
            let pm = ar.mk_app(vp, vm);
            let pk = ar.mk_app(vp, vk);
            let psk = { let nat_suc_360 = mk_nat_suc(ar, vk); ar.mk_app(vp,nat_suc_360) };
            { let premise_362 = { let c_imp_361 = mk_c_imp(ar, pk, psk); mk_c_forall(ar, 3, nat,c_imp_361) }; mk_c_and(ar, pm,premise_362) }
        };
        let h = tp.assume(hyp_tm);
        let pm = tp.conj_l(l, h);
        let fa = { let disch_363 = tp.disch(l, hyp_tm, pm); tp.forall_intro(l, 2, nb,disch_363) };
        let _ = { let eq_mp_rev_364 = tp.eq_mp_rev(u, fa); tp.forall_intro(l, 0, nat,eq_mp_rev_364) };
        admit_tp_0x07(core, &tp, "spec_le_refl")?
    };

    // 2. `∀m n. SPEC_LE m n ==> SPEC_LE m (SUC n)`
    let spec_le_suc_r = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let nb = a.ty_fun(nat, b);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vp = a.mk_fvar(2, nb);
        let vk = a.mk_fvar(3, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u0 = ref_core_thm(core, &mut tp, spec_le_unfold)?;
        let u_mn = tp.inst_term(u0, vec![(0, nat, vm), (1, nat, vn)]);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let u_msn = tp.inst_term(u0, vec![(0, nat, vm), (1, nat, sn)]);
        let le_mn = { let const0_869 = tp.arena_mut().mk_const0(C_SPEC_LE); mk_app2(tp.arena_mut(),const0_869, vm, vn) };
        let h_le = tp.assume(le_mn);
        let fa_mn = tp.eq_mp(u_mn, h_le);
        let hyp_tm = {
            let ar = tp.arena_mut();
            let pm = ar.mk_app(vp, vm);
            let pk = ar.mk_app(vp, vk);
            let psk = { let nat_suc_365 = mk_nat_suc(ar, vk); ar.mk_app(vp,nat_suc_365) };
            { let premise_367 = { let c_imp_366 = mk_c_imp(ar, pk, psk); mk_c_forall(ar, 3, nat,c_imp_366) }; mk_c_and(ar, pm,premise_367) }
        };
        let h = tp.assume(hyp_tm);
        let pn = { let forall_elim_368 = tp.forall_elim(l, fa_mn, vp); tp.mp(l,forall_elim_368, h) };
        let st = tp.conj_r(l, h);
        let psn = { let forall_elim_369 = tp.forall_elim(l, st, vn); tp.mp(l,forall_elim_369, pn) };
        let fa_msn = { let disch_370 = tp.disch(l, hyp_tm, psn); tp.forall_intro(l, 2, nb,disch_370) };
        let le_msn = tp.eq_mp_rev(u_msn, fa_msn);
        let _ = { let disch_371 = tp.disch(l, le_mn, le_msn); tp.forall_intro_many(l, &[(0, nat), (1, nat)],disch_371) };
        admit_tp_0x07(core, &tp, "spec_le_suc_r")?
    };

    // 3. `∀m. ¬SPEC_LE (SUC m) ZERO`
    let spec_not_le_suc_zero = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vk = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(&mut a);
        let sm = mk_nat_suc(&mut a, vm);
        let mut tp = TheoryProof::new(&mut a);
        let u0 = ref_core_thm(core, &mut tp, spec_le_unfold)?;
        let u_sm0 = tp.inst_term(u0, vec![(0, nat, sm), (1, nat, nz)]);
        let le_sm0 = { let const0_870 = tp.arena_mut().mk_const0(C_SPEC_LE); mk_app2(tp.arena_mut(),const0_870, sm, nz) };
        let h_le = tp.assume(le_sm0);
        let fa = tp.eq_mp(u_sm0, h_le);
        // P := λk. ¬(k = 0)
        let pred = {
            let ar = tp.arena_mut();
            let neq = { let eq_typed_372 = ar.mk_eq_typed(nat, vk, nz); mk_c_not(ar,eq_typed_372) };
            mk_lam(ar, 3, nat, neq)
        };
        let snz = ref_core_thm(core, &mut tp, nl.nat_suc_neq_zero)?;
        let p_sm = { let beta_373 = tp.beta(pred, sm); let forall_elim_374 = tp.inst_term(snz, vec![(0, nat, vm)]); tp.eq_mp_rev(beta_373,forall_elim_374) };
        let p_st = {
            let pk = tp.arena_mut().mk_app(pred, vk);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let psk = { let beta_375 = tp.beta(pred, sk); let forall_elim_376 = tp.inst_term(snz, vec![(0, nat, vk)]); tp.eq_mp_rev(beta_375,forall_elim_376) };
            { let disch_377 = tp.disch(l, pk, psk); tp.forall_intro(l, 3, nat,disch_377) }
        };
        let p0 = { let forall_elim_378 = tp.forall_elim(l, fa, pred); let conj_379 = tp.conj(l, p_sm, p_st); tp.mp(l,forall_elim_378,conj_379) };
        let not_00 = { let beta_380 = tp.beta(pred, nz); tp.eq_mp(beta_380, p0) };
        let fls = { let refl_381 = tp.refl(nz); tp.not_elim(l, not_00,refl_381) };
        let _ = { let not_intro_382 = tp.not_intro(l, le_sm0, fls); tp.forall_intro(l, 0, nat,not_intro_382) };
        admit_tp_0x07(core, &tp, "spec_not_le_suc_zero")?
    };

    // 4. `∀m n. SPEC_LE (SUC m) (SUC n) ==> SPEC_LE m n`
    let spec_le_suc_cancel = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(3, nat);
        let sm = mk_nat_suc(&mut a, vm);
        let sn = mk_nat_suc(&mut a, vn);
        let mut tp = TheoryProof::new(&mut a);
        let u0 = ref_core_thm(core, &mut tp, spec_le_unfold)?;
        let u_smsn = tp.inst_term(u0, vec![(0, nat, sm), (1, nat, sn)]);
        let le_c = tp.arena_mut().mk_const0(C_SPEC_LE);
        let le_smsn = mk_app2(tp.arena_mut(), le_c, sm, sn);
        let h_le = tp.assume(le_smsn);
        let fa = tp.eq_mp(u_smsn, h_le);
        let le_r = ref_core_thm(core, &mut tp, spec_le_refl)?;
        let le_sr = ref_core_thm(core, &mut tp, spec_le_suc_r)?;
        // Carry a predecessor witness through the step, then use successor injectivity.
        let vj = tp.arena_mut().mk_fvar(4, nat);
        let pred2 = {
            let ar = tp.arena_mut();
            let sj = mk_nat_suc(ar, vj);
            let body = { let premise_391 = { let eq_typed_389 = ar.mk_eq_typed(nat, vk, sj); let app2_390 = mk_app2(ar, le_c, vm, vj); mk_c_and(ar,eq_typed_389,app2_390) }; mk_c_exists(
                ar,
                4,
                nat,premise_391,
            ) };
            mk_lam(ar, 3, nat, body)
        };
        let p2_sm = {
            let inner_l = {
                let ar = tp.arena_mut();
                let sj = mk_nat_suc(ar, vj);
                { let premise_394 = { let eq_typed_392 = ar.mk_eq_typed(nat, sm, sj); let app2_393 = mk_app2(ar, le_c, vm, vj); mk_c_and(ar,eq_typed_392,app2_393) }; mk_lam(ar, 4, nat,premise_394) }
            };
            let w = { let refl_395 = tp.refl(sm); let forall_elim_396 = tp.forall_elim(l, le_r, vm); tp.conj(l,refl_395,forall_elim_396) };
            let ex = tp.exists_intro(l, nat, inner_l, vm, w);
            { let beta_397 = tp.beta(pred2, sm); tp.eq_mp_rev(beta_397, ex) }
        };
        let p2_st = {
            let pk = tp.arena_mut().mk_app(pred2, vk);
            let h_pk = tp.assume(pk);
            let ex_j = { let beta_398 = tp.beta(pred2, vk); tp.eq_mp(beta_398, h_pk) };
            let sj = mk_nat_suc(tp.arena_mut(), vj);
            let hyp_j = { let eq_typed_871 = tp.arena_mut().mk_eq_typed(nat, vk, sj); let app2_872 = mk_app2(tp.arena_mut(), le_c, vm, vj); mk_c_and(
                tp.arena_mut(),eq_typed_871,app2_872,
            ) };
            let hj = tp.assume(hyp_j);
            let eq_k_sj = tp.conj_l(l, hj);
            let le_mj = tp.conj_r(l, hj);
            let le_msj = { let forall_elim_many_399 = tp.forall_elim_many(l, le_sr, &[vm, vj]); tp.mp(l,forall_elim_many_399, le_mj) };
            let le_mk = { let premise_401 = { let app_400 = tp.arena_mut().mk_app(le_c, vm); tp.app_eq(app_400, eq_k_sj) }; tp.eq_mp_rev(premise_401, le_msj) };
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let inner_sk = {
                let ar = tp.arena_mut();
                { let premise_404 = { let eq_typed_402 = ar.mk_eq_typed(nat, sk, sj); let app2_403 = mk_app2(ar, le_c, vm, vj); mk_c_and(ar,eq_typed_402,app2_403) }; mk_lam(ar, 4, nat,premise_404) }
            };
            let w2 = { let refl_405 = tp.refl(sk); tp.conj(l,refl_405, le_mk) };
            let ex2 = tp.exists_intro(l, nat, inner_sk, vk, w2);
            let p_sk = { let beta_406 = tp.beta(pred2, sk); tp.eq_mp_rev(beta_406, ex2) };
            let elim = tp.exists_elim(l, ex_j, 4, nat, p_sk);
            { let disch_407 = tp.disch(l, pk, elim); tp.forall_intro(l, 3, nat,disch_407) }
        };
        let p2_sn = { let forall_elim_408 = tp.forall_elim(l, fa, pred2); let conj_409 = tp.conj(l, p2_sm, p2_st); tp.mp(l,forall_elim_408,conj_409) };
        let ex_sn = { let beta_410 = tp.beta(pred2, sn); tp.eq_mp(beta_410, p2_sn) };
        let sj = mk_nat_suc(tp.arena_mut(), vj);
        let hyp_sn = { let eq_typed_873 = tp.arena_mut().mk_eq_typed(nat, sn, sj); let app2_874 = mk_app2(tp.arena_mut(), le_c, vm, vj); mk_c_and(
            tp.arena_mut(),eq_typed_873,app2_874,
        ) };
        let h_sn = tp.assume(hyp_sn);
        let eq_sn_sj = tp.conj_l(l, h_sn);
        let le_mj = tp.conj_r(l, h_sn);
        let sinj = ref_core_thm(core, &mut tp, nl.nat_suc_inj)?;
        let eq_n_j = { let forall_elim_many_411 = tp.inst_term(sinj, vec![(0, nat, vn), (1, nat, vj)]); tp.mp(l,forall_elim_many_411, eq_sn_sj) };
        let le_mn = { let premise_413 = { let app_412 = tp.arena_mut().mk_app(le_c, vm); tp.app_eq(app_412, eq_n_j) }; tp.eq_mp_rev(premise_413, le_mj) };
        let res = tp.exists_elim(l, ex_sn, 4, nat, le_mn);
        let _ = { let disch_414 = tp.disch(l, le_smsn, res); tp.forall_intro_many(l, &[(0, nat), (1, nat)],disch_414) };
        admit_tp_0x07(core, &tp, "spec_le_suc_cancel")?
    };

    // 5. `∀m n. SPEC_LE m n ==> C_NAT_LE m n`
    let spec_le_to_nat_le = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(3, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u0 = ref_core_thm(core, &mut tp, spec_le_unfold)?;
        let u_mn = tp.inst_term(u0, vec![(0, nat, vm), (1, nat, vn)]);
        let le_c = tp.arena_mut().mk_const0(C_SPEC_LE);
        let le_mn = mk_app2(tp.arena_mut(), le_c, vm, vn);
        let h_le = tp.assume(le_mn);
        let fa = tp.eq_mp(u_mn, h_le);
        // P := λk. C_NAT_LE m k
        let pred = {
            let ar = tp.arena_mut();
            { let nat_le_415 = mk_nat_le(ar, vm, vk); mk_lam(ar, 3, nat,nat_le_415) }
        };
        let nle_r = ref_core_thm(core, &mut tp, prov.nat_le_refl)?;
        let nle_sr = ref_core_thm(core, &mut tp, prov.nat_le_suc_r)?;
        let pm = { let beta_416 = tp.beta(pred, vm); let inst_term_417 = tp.inst_term(nle_r, vec![(0, nat, vm)]); tp.eq_mp_rev(beta_416,inst_term_417) };
        let pst = {
            let pk = tp.arena_mut().mk_app(pred, vk);
            let hk = { let beta_418 = tp.beta(pred, vk); let assume_419 = tp.assume(pk); tp.eq_mp(beta_418,assume_419) };
            let psk = { let premise_421 = { let nat_suc_420 = mk_nat_suc(tp.arena_mut(), vk); tp.beta(pred,nat_suc_420) }; let premise_423 = { let inst_term_422 = tp.inst_term(nle_sr, vec![(0, nat, vm), (1, nat, vk)]); tp.mp(l,inst_term_422, hk) }; tp.eq_mp_rev(premise_421,premise_423,
            ) };
            { let disch_424 = tp.disch(l, pk, psk); tp.forall_intro(l, 3, nat,disch_424) }
        };
        let pn = { let forall_elim_425 = tp.forall_elim(l, fa, pred); let conj_426 = tp.conj(l, pm, pst); tp.mp(l,forall_elim_425,conj_426) };
        let nle_mn = { let beta_427 = tp.beta(pred, vn); tp.eq_mp(beta_427, pn) };
        let _ = { let disch_428 = tp.disch(l, le_mn, nle_mn); tp.forall_intro_many(l, &[(0, nat), (1, nat)],disch_428) };
        admit_tp_0x07(core, &tp, "spec_le_to_nat_le")?
    };

    // 6. `∀m n. C_NAT_LE m n ==> SPEC_LE m n` (by `nat_induction` on `d` where `m + d = n`, using `nat_le_def`)
    // Or simpler: `∀d m. SPEC_LE m (C_NAT_ADD m d)` by `nat_induction` on `d`! Then unfold `C_NAT_LE m n = ∃d. m + d = n`!
    let nat_le_to_spec_le = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vd = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let le_c = tp.arena_mut().mk_const0(C_SPEC_LE);
        let le_r = ref_core_thm(core, &mut tp, spec_le_refl)?;
        let le_sr = ref_core_thm(core, &mut tp, spec_le_suc_r)?;
        let add_zr = ref_core_thm(core, &mut tp, prov.nat_add_zero_r)?;
        let add_sr = ref_core_thm(core, &mut tp, prov.nat_add_suc_r)?;

        // Prove `∀d. SPEC_LE m (m + d)` by `nat_induction` on `d`:
        let pred = {
            let ar = tp.arena_mut();
            let md = mk_nat_add(ar, vm, vd);
            { let app2_429 = mk_app2(ar, le_c, vm, md); mk_lam(ar, 2, nat,app2_429) }
        };
        let pz = {
            let e = tp.inst_term(add_zr, vec![(0, nat, vm)]); // m + 0 = m
            let lem = tp.forall_elim(l, le_r, vm);
            { let beta_430 = tp.beta(pred, nz); let premise_433 = { let premise_432 = { let app_431 = tp.arena_mut().mk_app(le_c, vm); tp.app_eq(app_431, e) }; tp.eq_mp_rev(premise_432, lem) }; tp.eq_mp_rev(beta_430,premise_433) }
        };
        let pd_app = tp.arena_mut().mk_app(pred, vd);
        let ps = {
            let ih = { let beta_434 = tp.beta(pred, vd); let assume_435 = tp.assume(pd_app); tp.eq_mp(beta_434,assume_435) };
            let md = mk_nat_add(tp.arena_mut(), vm, vd);
            let le_smd = { let forall_elim_many_436 = tp.forall_elim_many(l, le_sr, &[vm, md]); tp.mp(l,forall_elim_many_436, ih) };
            let e = tp.inst_term(add_sr, vec![(0, nat, vm), (1, nat, vd)]); // m + SUC d = SUC (m + d)
            let sd = mk_nat_suc(tp.arena_mut(), vd);
            let le_msd = { let premise_438 = { let app_437 = tp.arena_mut().mk_app(le_c, vm); tp.app_eq(app_437, e) }; tp.eq_mp_rev(premise_438, le_smd) };
            { let premise_441 = { let premise_440 = { let beta_439 = tp.beta(pred, sd); tp.eq_mp_rev(beta_439, le_msd) }; tp.disch(l, pd_app,premise_440) }; tp.forall_intro(l, 2, nat,premise_441) }
        };
        let ind_thm = ref_core_thm(core, &mut tp, nl.nat_induction)?;
        let all_d = apply_induction(&mut tp, l, ind_thm, pred, pz, ps);

        let nle_def = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, archive_theories::prov_holw_v2::C_NAT_LE)?)?;
        let nle_mn = mk_nat_le(tp.arena_mut(), vm, vn);
        let ex_d = { let unfold_const_app_443 = tp.unfold_const_app(nle_def, &[vm, vn]); let assume_444 = tp.assume(nle_mn); tp.eq_mp(unfold_const_app_443,assume_444) };
        let eq_md_n = {
            let md = mk_nat_add(tp.arena_mut(), vm, vd);
            tp.arena_mut().mk_eq_typed(nat, md, vn)
        };
        let h_eq = tp.assume(eq_md_n);
        let le_m_md = tp.forall_elim(l, all_d, vd);
        let le_mn = { let premise_448 = { let app_447 = tp.arena_mut().mk_app(le_c, vm); tp.app_eq(app_447, h_eq) }; tp.eq_mp(premise_448, le_m_md) };
        let res = tp.exists_elim(l, ex_d, 2, nat, le_mn);
        let _ = { let disch_449 = tp.disch(l, nle_mn, res); tp.forall_intro_many(l, &[(0, nat), (1, nat)],disch_449) };
        admit_tp_0x07(core, &tp, "nat_le_to_spec_le")?
    };

    // 7 & 8. `SPEC_LT m n <==> C_NAT_LT m n`
    let spec_lt_to_nat_lt = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let d_slt = ref_core_thm(core, &mut tp, spec_lt_def)?;
        let d_nlt = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, archive_theories::prov_holw_v2::C_NAT_LT)?)?;
        let s2n = ref_core_thm(core, &mut tp, spec_le_to_nat_le)?;
        let slt_mn = { let const0_875 = tp.arena_mut().mk_const0(C_SPEC_LT); mk_app2(tp.arena_mut(),const0_875, vm, vn) };
        let h = { let unfold_const_app_450 = tp.unfold_const_app(d_slt, &[vm, vn]); let assume_451 = tp.assume(slt_mn); tp.eq_mp(unfold_const_app_450,assume_451) };
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let nle = { let forall_elim_many_452 = tp.forall_elim_many(l, s2n, &[sm, vn]); tp.mp(l,forall_elim_many_452, h) };
        let nlt = { let unfold_const_app_453 = tp.unfold_const_app(d_nlt, &[vm, vn]); tp.eq_mp_rev(unfold_const_app_453, nle) };
        let _ = { let disch_454 = tp.disch(l, slt_mn, nlt); tp.forall_intro_many(l, &[(0, nat), (1, nat)],disch_454) };
        admit_tp_0x07(core, &tp, "spec_lt_to_nat_lt")?
    };

    let nat_lt_to_spec_lt = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let d_slt = ref_core_thm(core, &mut tp, spec_lt_def)?;
        let d_nlt = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, archive_theories::prov_holw_v2::C_NAT_LT)?)?;
        let n2s = ref_core_thm(core, &mut tp, nat_le_to_spec_le)?;
        let nlt_mn = mk_nat_lt(tp.arena_mut(), vm, vn);
        let h = { let unfold_const_app_455 = tp.unfold_const_app(d_nlt, &[vm, vn]); let assume_456 = tp.assume(nlt_mn); tp.eq_mp(unfold_const_app_455,assume_456) };
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let sle = { let forall_elim_many_457 = tp.forall_elim_many(l, n2s, &[sm, vn]); tp.mp(l,forall_elim_many_457, h) };
        let slt = { let unfold_const_app_458 = tp.unfold_const_app(d_slt, &[vm, vn]); tp.eq_mp_rev(unfold_const_app_458, sle) };
        let _ = { let disch_459 = tp.disch(l, nlt_mn, slt); tp.forall_intro_many(l, &[(0, nat), (1, nat)],disch_459) };
        admit_tp_0x07(core, &tp, "nat_lt_to_spec_lt")?
    };

    Ok((
        spec_le_refl,
        spec_le_suc_r,
        spec_not_le_suc_zero,
        spec_le_suc_cancel,
        spec_le_to_nat_le,
        nat_le_to_spec_le,
        spec_lt_to_nat_lt,
        nat_lt_to_spec_lt,
    ))
}

/// Proves `⊢ ∀b d. C_SPEC_SUB (C_NAT_ADD b d) b = d`.
#[allow(clippy::too_many_arguments)]
fn prove_spec_sub_add(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_sub_def: Hash,
    spec_or_eq: Hash,
    spec_and_eq: Hash,
    spec_add_eq: Hash,
    nat_le_to_spec_le: Hash,
    spec_lt_to_nat_lt: Hash,
) -> Result<Hash, String> {
    let l = &prov.nat_list.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let nat = ty_nat(&mut a);
    let vb = a.mk_fvar(0, nat);
    let vd = a.mk_fvar(1, nat);
    let vr = a.mk_fvar(2, nat);
    let nz = mk_nat_zero(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let d_sub = ref_core_thm(core, &mut tp, spec_sub_def)?;
    let eq_or = ref_core_thm(core, &mut tp, spec_or_eq)?;
    let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;
    let sae = ref_core_thm(core, &mut tp, spec_add_eq)?;
    let n2s = ref_core_thm(core, &mut tp, nat_le_to_spec_le)?;
    let slt2nlt = ref_core_thm(core, &mut tp, spec_lt_to_nat_lt)?;
    let acl = ref_core_thm(core, &mut tp, prov.nat_add_cancel_l)?;
    let lar = ref_core_thm(core, &mut tp, prov.nat_le_add_r)?;
    let lrefl = ref_core_thm(core, &mut tp, prov.nat_le_refl)?;
    let lt_le_tr = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
    let lt_neq = ref_core_thm(core, &mut tp, prov.nat_lt_not_eq)?;

    let bd = mk_nat_add(tp.arena_mut(), vb, vd);
    let s_unf = tp.unfold_const_app(d_sub, &[bd, vb]);
    let le_c = tp.arena_mut().mk_const0(C_SPEC_LE);
    let lt_c = tp.arena_mut().mk_const0(C_SPEC_LT);
    let le_b_bd = mk_app2(tp.arena_mut(), le_c, vb, bd);
    let lt_bd_b = mk_app2(tp.arena_mut(), lt_c, bd, vb);
    let eq_nat = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
    let e_br = { let forall_elim_many_460 = tp.forall_elim_many(l, sae, &[vb, vr]); let refl_461 = tp.refl(bd); tp.app2_eq(eq_nat,forall_elim_many_460,refl_461) };
    let e_left = { let premise_463 = { let refl_462 = tp.refl(le_b_bd); tp.mk_comb(eq_and,refl_462) }; tp.mk_comb(premise_463, e_br) };
    let e_right = { let premise_465 = { let refl_464 = tp.refl(lt_bd_b); tp.mk_comb(eq_and,refl_464) }; let premise_467 = { let eq_typed_466 = tp.arena_mut().mk_eq_typed(nat, vr, nz); tp.refl(eq_typed_466) }; tp.mk_comb(premise_465,premise_467,
    ) };
    let e_pred = { let premise_469 = { let comb_468 = tp.mk_comb(eq_or, e_left); tp.mk_comb(comb_468, e_right) }; tp.abs(2, nat,premise_469) };
    let ch_nat = tp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);
    let s_sub_ch = { let app_eq_470 = tp.app_eq(ch_nat, e_pred); tp.trans(s_unf,app_eq_470) };

    let pred_r = {
        let ar = tp.arena_mut();
        let left = { let premise_472 = { let nat_add_471 = mk_nat_add(ar, vb, vr); ar.mk_eq_typed(nat,nat_add_471, bd) }; mk_c_and(ar, le_b_bd,premise_472) };
        let right = { let eq_typed_473 = ar.mk_eq_typed(nat, vr, nz); mk_c_and(ar, lt_bd_b,eq_typed_473) };
        { let c_or_474 = mk_c_or(ar, left, right); mk_lam(ar, 2, nat,c_or_474) }
    };
    // Witness `vd` satisfies `pred_r`:
    let nle_b_bd = { let inst_term_475 = tp.inst_term(lar, vec![(0, nat, vb), (1, nat, vb), (2, nat, vd)]); let inst_term_476 = tp.inst_term(lrefl, vec![(0, nat, vb)]); tp.mp(
        l,inst_term_475,inst_term_476,
    ) };
    let sle_b_bd = { let forall_elim_many_477 = tp.forall_elim_many(l, n2s, &[vb, bd]); tp.mp(l,forall_elim_many_477, nle_b_bd) };
    let wit_l = { let refl_478 = tp.refl(bd); tp.conj(l, sle_b_bd,refl_478) };
    let right_d = { let eq_typed_876 = tp.arena_mut().mk_eq_typed(nat, vd, nz); mk_c_and(tp.arena_mut(), lt_bd_b,eq_typed_876) };
    let wit_or = tp.or_intro_l(l, wit_l, right_d);
    let wit_app = { let beta_479 = tp.beta(pred_r, vd); tp.eq_mp_rev(beta_479, wit_or) };
    let ch_tm = tp.arena_mut().mk_app(ch_nat, pred_r);
    let ch_or = { let beta_480 = tp.beta(pred_r, ch_tm); let premise_482 = { let choice_inst_481 = tp.choice_inst(l, nat, pred_r, vd); tp.mp(l,choice_inst_481, wit_app) }; tp.eq_mp(beta_480,premise_482,
    ) };
    // Case analysis on `ch_or`:
    let left_ch = { let premise_877 = { let nat_add_483 = mk_nat_add(tp.arena_mut(), vb, ch_tm); tp.arena_mut().mk_eq_typed(nat,nat_add_483, bd) }; mk_c_and(
        tp.arena_mut(),
        le_b_bd,premise_877,
    ) };
    let right_ch = { let eq_typed_878 = tp.arena_mut().mk_eq_typed(nat, ch_tm, nz); mk_c_and(
        tp.arena_mut(),
        lt_bd_b,eq_typed_878,
    ) };
    let c1 = {
        let h = tp.assume(left_ch);
        let eq_sum = tp.conj_r(l, h); // b + ch = b + d
        let eq_d = { let inst_term_484 = tp.inst_term(acl, vec![(0, nat, vb), (1, nat, ch_tm), (2, nat, vd)]); tp.mp(l,inst_term_484, eq_sum) };
        tp.disch(l, left_ch, eq_d)
    };
    let c2 = {
        let h = tp.assume(right_ch);
        let slt = tp.conj_l(l, h);
        let nlt_bd_b = { let forall_elim_many_485 = tp.forall_elim_many(l, slt2nlt, &[bd, vb]); tp.mp(l,forall_elim_many_485, slt) }; // bd < b
        let nlt_bd_bd = { let inst_term_486 = tp.inst_term(lt_le_tr, vec![(0, nat, bd), (1, nat, vb), (2, nat, bd)]); tp.mp_many(
            l,inst_term_486,
            &[nlt_bd_b, nle_b_bd],
        ) };
        let neq = { let inst_term_487 = tp.inst_term(lt_neq, vec![(0, nat, bd), (1, nat, bd)]); tp.mp(l,inst_term_487, nlt_bd_bd) };
        let fls = { let refl_488 = tp.refl(bd); tp.not_elim(l, neq,refl_488) };
        let eq_d = { let eq_typed_489 = tp.arena_mut().mk_eq_typed(nat, ch_tm, vd); tp.false_elim(l, fls,eq_typed_489) };
        tp.disch(l, right_ch, eq_d)
    };
    let ch_eq_d = tp.or_elim(l, ch_or, c1, c2);
    let final_eq = tp.trans(s_sub_ch, ch_eq_d);
    let _ = tp.forall_intro_many(l, &[(0, nat), (1, nat)], final_eq);
    admit_tp_0x07(core, &tp, "spec_sub_add")
}

/// Proves `⊢ ∀a b q r. (0 < b) ==> (r < b) ==> (b*q + r = a) ==> (C_SPEC_DIV a b = q ∧ C_SPEC_MOD a b = r)`.
#[allow(clippy::too_many_arguments)]
fn prove_spec_div_mod_eval(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    spec_div_def: Hash,
    spec_mod_def: Hash,
    spec_or_eq: Hash,
    spec_and_eq: Hash,
    spec_exists_eq: Hash,
    spec_add_eq: Hash,
    spec_mul_eq: Hash,
    spec_sub_add: Hash,
    spec_lt_to_nat_lt: Hash,
    nat_lt_to_spec_lt: Hash,
) -> Result<Hash, String> {
    let l = &prov.nat_list.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let nat = ty_nat(&mut a);
    let va = a.mk_fvar(0, nat);
    let vb = a.mk_fvar(1, nat);
    let vq = a.mk_fvar(2, nat);
    let vr = a.mk_fvar(3, nat);
    let vq2 = a.mk_fvar(4, nat);
    let vr2 = a.mk_fvar(5, nat);
    let nz = mk_nat_zero(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let d_div = ref_core_thm(core, &mut tp, spec_div_def)?;
    let d_mod = ref_core_thm(core, &mut tp, spec_mod_def)?;
    let eq_or = ref_core_thm(core, &mut tp, spec_or_eq)?;
    let eq_and = ref_core_thm(core, &mut tp, spec_and_eq)?;
    let eq_ex = {
        let r = ref_core_thm(core, &mut tp, spec_exists_eq)?;
        tp.inst_type(r, vec![(0, nat)])
    };
    let sae = ref_core_thm(core, &mut tp, spec_add_eq)?;
    let sme = ref_core_thm(core, &mut tp, spec_mul_eq)?;
    let sub_add = ref_core_thm(core, &mut tp, spec_sub_add)?;
    let slt2nlt = ref_core_thm(core, &mut tp, spec_lt_to_nat_lt)?;
    let nlt2slt = ref_core_thm(core, &mut tp, nat_lt_to_spec_lt)?;
    let div_uniq = ref_core_thm(core, &mut tp, prov.nat_div_mod_unique)?;
    let lt_neq = ref_core_thm(core, &mut tp, prov.nat_lt_not_eq)?;

    let h_b_pos = mk_nat_lt(tp.arena_mut(), nz, vb);
    let h_r_lt = mk_nat_lt(tp.arena_mut(), vr, vb);
    let h_eq = {
        let bq = mk_nat_mul(tp.arena_mut(), vb, vq);
        let bqr = mk_nat_add(tp.arena_mut(), bq, vr);
        tp.arena_mut().mk_eq_typed(nat, bqr, va)
    };
    let a_b_pos = tp.assume(h_b_pos);
    let a_r_lt = tp.assume(h_r_lt);
    let a_eq = tp.assume(h_eq);

    // Rewrite `C_SPEC_DIV va vb` to `CHOICE (λq2. (b=0 ∧ q2=0) ∨ (SPEC_LT 0 b ∧ ∃r2. SPEC_LT r2 b ∧ b*q2 + r2 = a))`:
    let s_unf = tp.unfold_const_app(d_div, &[va, vb]);
    let lt_c = tp.arena_mut().mk_const0(C_SPEC_LT);
    let slt_0b = mk_app2(tp.arena_mut(), lt_c, nz, vb);
    let slt_r2b = mk_app2(tp.arena_mut(), lt_c, vr2, vb);
    let eq_nat = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
    let e_bq2 = tp.forall_elim_many(l, sme, &[vb, vq2]);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let smul_bq2 = { let const0_879 = tp.arena_mut().mk_const0(C_SPEC_MUL); mk_app2(tp.arena_mut(),const0_879, vb, vq2) };
    let e_sum = { let forall_elim_many_490 = tp.forall_elim_many(l, sae, &[smul_bq2, vr2]); let premise_492 = { let refl_491 = tp.refl(vr2); tp.app2_eq(add_c, e_bq2,refl_491) }; tp.trans(forall_elim_many_490,premise_492,
    ) };
    let e_eq_a = { let refl_493 = tp.refl(va); tp.app2_eq(eq_nat, e_sum,refl_493) };
    let e_ex_body = { let premise_496 = { let premise_495 = { let refl_494 = tp.refl(slt_r2b); tp.mk_comb(eq_and,refl_494) }; tp.mk_comb(premise_495, e_eq_a) }; tp.abs(5, nat,premise_496) };
    let e_ex = tp.mk_comb(eq_ex, e_ex_body);
    let e_right = { let premise_498 = { let refl_497 = tp.refl(slt_0b); tp.mk_comb(eq_and,refl_497) }; tp.mk_comb(premise_498, e_ex) };
    let e_left = { let premise_501 = { let premise_500 = { let eq_typed_499 = tp.arena_mut().mk_eq_typed(nat, vb, nz); tp.refl(eq_typed_499) }; tp.mk_comb(eq_and,premise_500) }; let premise_503 = { let eq_typed_502 = tp.arena_mut().mk_eq_typed(nat, vq2, nz); tp.refl(eq_typed_502) }; tp.mk_comb(premise_501,premise_503,
    ) };
    let e_pred = { let premise_505 = { let comb_504 = tp.mk_comb(eq_or, e_left); tp.mk_comb(comb_504, e_right) }; tp.abs(4, nat,premise_505) };
    let ch_nat = tp.arena_mut().mk_const(CONST_CHOICE, vec![nat]);
    let s_div_ch = { let app_eq_506 = tp.app_eq(ch_nat, e_pred); tp.trans(s_unf,app_eq_506) };

    let pred_q = {
        let ar = tp.arena_mut();
        let left = { let eq_typed_507 = ar.mk_eq_typed(nat, vb, nz); let eq_typed_508 = ar.mk_eq_typed(nat, vq2, nz); mk_c_and(ar,eq_typed_507,eq_typed_508) };
        let bq2r2 = { let nat_mul_509 = mk_nat_mul(ar, vb, vq2); mk_nat_add(ar,nat_mul_509, vr2) };
        let ex_r2 = { let premise_511 = { let eq_typed_510 = ar.mk_eq_typed(nat, bq2r2, va); mk_c_and(ar, slt_r2b,eq_typed_510) }; mk_c_exists(
            ar,
            5,
            nat,premise_511,
        ) };
        let right = mk_c_and(ar, slt_0b, ex_r2);
        { let c_or_512 = mk_c_or(ar, left, right); mk_lam(ar, 4, nat,c_or_512) }
    };

    // Witness `vq` satisfies `pred_q`:
    let w_slt_0b = { let forall_elim_many_513 = tp.forall_elim_many(l, nlt2slt, &[nz, vb]); tp.mp(l,forall_elim_many_513, a_b_pos) };
    let w_slt_rb = { let forall_elim_many_514 = tp.forall_elim_many(l, nlt2slt, &[vr, vb]); tp.mp(l,forall_elim_many_514, a_r_lt) };
    let ex_pred_q = {
        let ar = tp.arena_mut();
        let bqr2 = { let nat_mul_515 = mk_nat_mul(ar, vb, vq); mk_nat_add(ar,nat_mul_515, vr2) };
        { let premise_517 = { let eq_typed_516 = ar.mk_eq_typed(nat, bqr2, va); mk_c_and(ar, slt_r2b,eq_typed_516) }; mk_lam(ar, 5, nat,premise_517) }
    };
    let w_ex = { let conj_518 = tp.conj(l, w_slt_rb, a_eq); tp.exists_intro(l, nat, ex_pred_q, vr,conj_518) };
    let w_right = tp.conj(l, w_slt_0b, w_ex);
    let left_q = { let eq_typed_880 = tp.arena_mut().mk_eq_typed(nat, vb, nz); let eq_typed_881 = tp.arena_mut().mk_eq_typed(nat, vq, nz); mk_c_and(
        tp.arena_mut(),eq_typed_880,eq_typed_881,
    ) };
    let w_or = tp.or_intro_r(l, left_q, w_right);
    let wit_app = { let beta_519 = tp.beta(pred_q, vq); tp.eq_mp_rev(beta_519, w_or) };
    let ch_tm = tp.arena_mut().mk_app(ch_nat, pred_q);
    let ch_or = { let beta_520 = tp.beta(pred_q, ch_tm); let premise_522 = { let choice_inst_521 = tp.choice_inst(l, nat, pred_q, vq); tp.mp(l,choice_inst_521, wit_app) }; tp.eq_mp(beta_520,premise_522,
    ) };

    let left_ch = { let eq_typed_882 = tp.arena_mut().mk_eq_typed(nat, vb, nz); let eq_typed_883 = tp.arena_mut().mk_eq_typed(nat, ch_tm, nz); mk_c_and(
        tp.arena_mut(),eq_typed_882,eq_typed_883,
    ) };
    let right_ch = {
        let ar = tp.arena_mut();
        let bcr2 = { let nat_mul_523 = mk_nat_mul(ar, vb, ch_tm); mk_nat_add(ar,nat_mul_523, vr2) };
        let ex_r2 = { let premise_525 = { let eq_typed_524 = ar.mk_eq_typed(nat, bcr2, va); mk_c_and(ar, slt_r2b,eq_typed_524) }; mk_c_exists(
            ar,
            5,
            nat,premise_525,
        ) };
        mk_c_and(ar, slt_0b, ex_r2)
    };
    // Case 1: `b = 0` contradicts `0 < b`!
    let c1 = {
        let h = tp.assume(left_ch);
        let eq_0b = { let conj_l_526 = tp.conj_l(l, h); tp.sym(conj_l_526) };
        let neq_0b = { let inst_term_527 = tp.inst_term(lt_neq, vec![(0, nat, nz), (1, nat, vb)]); tp.mp(l,inst_term_527, a_b_pos) };
        let fls = tp.not_elim(l, neq_0b, eq_0b);
        let goal = { let eq_typed_528 = tp.arena_mut().mk_eq_typed(nat, ch_tm, vq); tp.false_elim(l, fls,eq_typed_528) };
        tp.disch(l, left_ch, goal)
    };
    // Case 2: `∃r2. r2 < b ∧ b*ch_tm + r2 = a` -> by `nat_div_mod_unique`, `ch_tm = vq`!
    let c2 = {
        let h = tp.assume(right_ch);
        let ex_r2 = tp.conj_r(l, h);
        let bcr2 = { let nat_mul_884 = mk_nat_mul(tp.arena_mut(), vb, ch_tm); mk_nat_add(tp.arena_mut(),nat_mul_884, vr2) };
        let hyp_r2 = { let eq_typed_885 = tp.arena_mut().mk_eq_typed(nat, bcr2, va); mk_c_and(
            tp.arena_mut(),
            slt_r2b,eq_typed_885,
        ) };
        let h_r2 = tp.assume(hyp_r2);
        let nlt_r2 = { let forall_elim_many_529 = tp.forall_elim_many(l, slt2nlt, &[vr2, vb]); let conj_l_530 = tp.conj_l(l, h_r2); tp.mp(l,forall_elim_many_529,conj_l_530) };
        let eq_sums = { let conj_r_531 = tp.conj_r(l, h_r2); let sym_532 = tp.sym(a_eq); tp.trans(conj_r_531,sym_532) }; // b*ch + r2 = b*q + r
        // `nat_div_mod_unique`: fvars `(0: b, 1: q1, 2: r1, 3: q2, 4: r2)` — let's check dynamically!
        let uniq_i = tp.inst_term(
            div_uniq,
            vec![
                (0, nat, vb),
                (1, nat, ch_tm),
                (2, nat, vr2),
                (3, nat, vq),
                (4, nat, vr),
            ],
        );
        let lt_nonzero = tp.inst_term(lt_neq, vec![(0, nat, nz), (1, nat, vb)]);
        let zero_ne_b = tp.mp(l, lt_nonzero, a_b_pos);
        let b_zero = tp.arena_mut().mk_eq_typed(nat, vb, nz);
        let h_zero = tp.assume(b_zero);
        let zero_eq_b = tp.sym(h_zero);
        let contradiction = tp.not_elim(l, zero_ne_b, zero_eq_b);
        let b_ne_zero = tp.not_intro(l, b_zero, contradiction);
        let pair_eq = tp.mp_many(l, uniq_i, &[b_ne_zero, nlt_r2, a_r_lt, eq_sums]);
        let ch_eq_q = tp.conj_l(l, pair_eq);
        let elim = tp.exists_elim(l, ex_r2, 5, nat, ch_eq_q);
        tp.disch(l, right_ch, elim)
    };
    let div_eq_q = { let or_elim_533 = tp.or_elim(l, ch_or, c1, c2); tp.trans(s_div_ch,or_elim_533) }; // C_SPEC_DIV a b = q

    // Now derive `C_SPEC_MOD a b = r`:
    // `C_SPEC_MOD a b = C_SPEC_SUB a (C_SPEC_MUL b (C_SPEC_DIV a b))`
    //                 = `C_SPEC_SUB (b*q + r) (b*q) = r`!
    let s_mod_unf = tp.unfold_const_app(d_mod, &[va, vb]);
    let smul_c = tp.arena_mut().mk_const0(C_SPEC_MUL);
    let e_m1 = { let refl_534 = tp.refl(vb); tp.app2_eq(smul_c,refl_534, div_eq_q) }; // SPEC_MUL b (SPEC_DIV a b) = SPEC_MUL b q
    let e_m2 = tp.forall_elim_many(l, sme, &[vb, vq]); // SPEC_MUL b q = C_NAT_MUL b q
    let e_m = tp.trans(e_m1, e_m2);
    let sub_c = tp.arena_mut().mk_const0(C_SPEC_SUB);
    let e_sub1 = { let sym_535 = tp.sym(a_eq); tp.app2_eq(sub_c,sym_535, e_m) }; // SPEC_SUB a (...) = SPEC_SUB (b*q + r) (b*q)
    let bq = mk_nat_mul(tp.arena_mut(), vb, vq);
    let e_sub2 = tp.forall_elim_many(l, sub_add, &[bq, vr]); // SPEC_SUB (b*q + r) (b*q) = r
    let mod_eq_r = tp.trans_chain(&[s_mod_unf, e_sub1, e_sub2]);

    let both = tp.conj(l, div_eq_q, mod_eq_r);
    let dis = tp.disch_many(l, &[h_b_pos, h_r_lt, h_eq], both);
    let _ = tp.forall_intro_many(l, &[(0, nat), (1, nat), (2, nat), (3, nat)], dis);
    admit_tp_0x07(core, &tp, "spec_div_mod_eval")
}

// ============================================================================
// Concrete PR-56 Theorems Over Real 0x3023 + archive_theories 0x07 Definitions
// ============================================================================

/// Decides `C_SPEC_LE (mk_nat_lit m) (mk_nat_lit n)` with a genuine `0x07` proof (true or negated).
fn decide_spec_le(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    br: &SpecBridgeHashes,
    m: u32,
    n: u32,
) -> Result<(bool, Step), String> {
    if m <= n {
        let le_r = ref_core_thm(core, tp, br.spec_le_refl)?;
        let le_sr = ref_core_thm(core, tp, br.spec_le_suc_r)?;
        let m_tm = mk_nat_lit(tp.arena_mut(), m);
        let mut cur = tp.forall_elim(l, le_r, m_tm);
        for k in m..n {
            let k_tm = mk_nat_lit(tp.arena_mut(), k);
            cur = { let forall_elim_many_536 = tp.forall_elim_many(l, le_sr, &[m_tm, k_tm]); tp.mp(l,forall_elim_many_536, cur) };
        }
        Ok((true, cur))
    } else {
        // Prove `¬SPEC_LE m n` by peeling `n` `SUC`s down to `¬SPEC_LE (m - n) 0`!
        let le_cancel = ref_core_thm(core, tp, br.spec_le_suc_cancel)?;
        let not_sz = ref_core_thm(core, tp, br.spec_not_le_suc_zero)?;
        let le_c = tp.arena_mut().mk_const0(C_SPEC_LE);
        let m_tm = mk_nat_lit(tp.arena_mut(), m);
        let n_tm = mk_nat_lit(tp.arena_mut(), n);
        let hyp = mk_app2(tp.arena_mut(), le_c, m_tm, n_tm);
        let mut cur = tp.assume(hyp);
        for step_i in 0..n {
            let mm = mk_nat_lit(tp.arena_mut(), m - 1 - step_i);
            let nn = mk_nat_lit(tp.arena_mut(), n - 1 - step_i);
            cur = { let forall_elim_many_537 = tp.forall_elim_many(l, le_cancel, &[mm, nn]); tp.mp(l,forall_elim_many_537, cur) };
        }
        let d_minus_1 = mk_nat_lit(tp.arena_mut(), m - n - 1);
        let not_base = tp.forall_elim(l, not_sz, d_minus_1);
        let fls = tp.not_elim(l, not_base, cur);
        Ok((false, tp.not_intro(l, hyp, fls)))
    }
}

/// Evaluates `C_PART_MASK (u16 part_id)` to `mk_nat_lit(expected_mask)` AND `u16 expected_mask`!
fn prove_part_mask_eval(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    br: &SpecBridgeHashes,
    part_id: u16,
    expected_mask: u16,
) -> Result<(Hash, Hash), String> {
    let l = &prov.nat_list.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let nat = ty_nat(&mut a);
    let pid_u16 = mk_spec_u16(&mut a, part_id);
    let mut tp = TheoryProof::new(&mut a);

    let d_pm = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_PART_MASK)?)?;
    let eq_cond_nat = {
        let r = ref_core_thm(core, &mut tp, br.spec_cond_eq)?;
        tp.inst_type(r, vec![(0, nat)])
    };
    let s_unf = tp.unfold_const_app(d_pm, &[pid_u16]);
    let pid_lit_eq = eval_spec_u16(core, &mut tp, prov, br, part_id)?; // u16(part_id) = lit(part_id)
    let pid_lit = mk_nat_lit(tp.arena_mut(), u32::from(part_id));

    // Step through the nested `COND` tree of `0x3023_0020` (`C_PART_MASK`):
    // Let's inspect `s_unf`'s RHS structure recursively using a clean evaluator for `COND(cond, t, e)`!
    let eval_cond_tree = |tp: &mut TheoryProof<'_>, mut cur_eq: Step| -> Result<Step, String> {
        loop {
            let rhs = match tp.arena_mut().terms.get(cur_eq.concl).expect("interned term").clone() {
                TermKind::App(_, r) => r,
                _ => return Err("expected equality in part_mask eval".into()),
            };
            // Check if `rhs` is `((C_SPEC_COND cond) then_br) else_br`:
            let (cond_tm, then_tm, else_tm) = match tp.arena_mut().terms.get(rhs).expect("interned term").clone() {
                TermKind::App(f1, e_br) => match tp.arena_mut().terms.get(f1).expect("interned term").clone() {
                    TermKind::App(f2, t_br) => match tp.arena_mut().terms.get(f2).expect("interned term").clone() {
                        TermKind::App(c_tm, c_arg) => match tp.arena_mut().terms.get(c_tm).expect("interned term").clone() {
                            TermKind::Const(C_SPEC_COND, _) => (c_arg, t_br, e_br),
                            _ => break,
                        },
                        _ => break,
                    },
                    _ => break,
                },
                _ => break,
            };

            // Evaluate `cond_tm`: either `SPEC_LE x y` or `x = y` where `x` is `pid_u16` and `y` is `0`, `1`, `u16 2`, `u16 3`, `u16 4`!
            let (is_true, cond_step) = match tp.arena_mut().terms.get(cond_tm).expect("interned term").clone() {
                TermKind::App(f_op, y_tm) => match tp.arena_mut().terms.get(f_op).expect("interned term").clone() {
                    TermKind::App(op_tm, x_tm) => match tp.arena_mut().terms.get(op_tm).expect("interned term").clone() {
                        TermKind::Const(C_SPEC_LE, _) => {
                            let (y_val, y_eq) = eval_nat_expr_for_mask(core, tp, prov, br, y_tm)?;
                            let le_c = tp.arena_mut().mk_const0(C_SPEC_LE);
                            let e_le = tp.app2_eq(le_c, pid_lit_eq, y_eq);
                            let (res, dec) = decide_spec_le(core, tp, l, br, u32::from(part_id), y_val)?;
                            let _ = x_tm;
                            if res {
                                (true, tp.eq_mp_rev(e_le, dec))
                            } else {
                                let not_c = tp.arena_mut().mk_const0(C_NOT);
                                (false, { let app_eq_538 = tp.app_eq(not_c, e_le); tp.eq_mp_rev(app_eq_538, dec) })
                            }
                        }
                        TermKind::Const(CONST_EQ, _) => {
                            let (y_val, y_eq) = eval_nat_expr_for_mask(core, tp, prov, br, y_tm)?;
                            let eq_nat = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
                            let e_eq = tp.app2_eq(eq_nat, pid_lit_eq, y_eq);
                            if u32::from(part_id) == y_val {
                                (true, { let refl_539 = tp.refl(pid_lit); tp.eq_mp_rev(e_eq,refl_539) })
                            } else {
                                let neq = prove_nat_lit_neq(
                                    core,
                                    tp,
                                    prov,
                                    u32::from(part_id),
                                    y_val,
                                )?;
                                let not_c = tp.arena_mut().mk_const0(C_NOT);
                                (false, { let app_eq_540 = tp.app_eq(not_c, e_eq); tp.eq_mp_rev(app_eq_540, neq) })
                            }
                        }
                        _ => return Err("unexpected condition operator in C_PART_MASK".into()),
                    },
                    _ => return Err("unexpected condition app in C_PART_MASK".into()),
                },
                _ => return Err("unexpected condition term in C_PART_MASK".into()),
            };

            // Rewrite `C_SPEC_COND` -> `C_COND`, then reduce `COND true/false`:
            let e_c = { let premise_544 = { let premise_542 = { let refl_541 = tp.refl(cond_tm); tp.mk_comb(eq_cond_nat,refl_541) }; let refl_543 = tp.refl(then_tm); tp.mk_comb(premise_542,refl_543) }; let refl_545 = tp.refl(else_tm); tp.mk_comb(premise_544,refl_545,
            ) };
            let cond_c = tp.arena_mut().mk_const(C_COND, vec![nat]);
            let reduced = if is_true {

                // `cond_step` proves `⊢ cond_tm`, so `deduct(cond_step, truth)` gives `⊢ cond_tm = C_TRUE`!
                let tr = tp.truth(l);
                let c_eq_t = tp.deduct(cond_step, tr);
                let r1 = { let premise_549 = &[c_eq_t, tp.refl(then_tm), tp.refl(else_tm)]; tp.app_many_eq(cond_c,premise_549) };
                let r2 = tp.cond_true_step(l, nat, then_tm, else_tm);
                tp.trans(r1, r2)
            } else {
                let c_eq_f = archive_theories::nat_list::not_to_eq_false(tp, l, cond_step);
                let r1 = { let premise_550 = &[c_eq_f, tp.refl(then_tm), tp.refl(else_tm)]; tp.app_many_eq(cond_c,premise_550) };
                let r2 = tp.cond_false_step(l, nat, then_tm, else_tm);
                tp.trans(r1, r2)
            };
            cur_eq = tp.trans_chain(&[cur_eq, e_c, reduced]);
        }
        Ok(cur_eq)
    };

    let eq_u16_step = eval_cond_tree(&mut tp, s_unf)?;
    // `eq_u16_step` proves `⊢ C_PART_MASK (u16 part_id) = u16 expected_mask`!
    let thm_eq_u16 = admit_tp_0x07(core, &tp, &format!("part_mask_{part_id}_eq_u16"))?;

    // Also prove `⊢ C_PART_MASK (u16 part_id) = mk_nat_lit expected_mask`:
    let lit_step = eval_spec_u16(core, &mut tp, prov, br, expected_mask)?;
    let _ = tp.trans(eq_u16_step, lit_step);
    let thm_eq_lit = admit_tp_0x07(core, &tp, &format!("part_mask_{part_id}_eq_lit"))?;

    Ok((thm_eq_u16, thm_eq_lit))
}

fn eval_nat_expr_for_mask(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    br: &SpecBridgeHashes,
    tm: TermId,
) -> Result<(u32, Step), String> {
    match tp.arena_mut().terms.get(tm).expect("interned term").clone() {
        TermKind::Const(C_NAT_ZERO, _) => Ok((0, tp.refl(tm))),
        TermKind::App(f, x) => match tp.arena_mut().terms.get(f).expect("interned term").clone() {
            TermKind::Const(C_NAT_SUC, _) => {
                let (v, sx) = eval_nat_expr_for_mask(core, tp, prov, br, x)?;
                Ok((v + 1, tp.app_eq(f, sx)))
            }
            TermKind::App(f2, lo_tm) => match tp.arena_mut().terms.get(f2).expect("interned term").clone() {
                TermKind::Const(C_SPEC_U16, _) => {
                    let lo = decode_byte_lit_hol(tp.arena_mut(), lo_tm)?;
                    let hi = decode_byte_lit_hol(tp.arena_mut(), x)?;
                    let val = u16::from(lo) | (u16::from(hi) << 8);
                    let st = eval_spec_u16(core, tp, prov, br, val)?;
                    Ok((u32::from(val), st))
                }
                _ => Err("unsupported nat expr in C_PART_MASK".into()),
            },
            _ => Err("unsupported nat expr in C_PART_MASK".into()),
        },
        _ => Err("unsupported nat expr in C_PART_MASK".into()),
    }
}

fn decode_byte_lit_hol(a: &HolArena, tm: TermId) -> Result<u8, String> {
    if let TermKind::App(f1, hi_tm) = a.terms.get(tm).expect("interned term") {
        if let TermKind::App(c_b8, lo_tm) = a.terms.get(*f1).expect("interned term") {
            if let TermKind::Const(C_B8, _) = a.terms.get(*c_b8).expect("interned term") {
                if let (TermKind::Const(lo_c, _), TermKind::Const(hi_c, _)) =
                    (a.terms.get(*lo_tm).expect("interned term"), a.terms.get(*hi_tm).expect("interned term"))
                {
                    if *lo_c >= C_NIB_BASE
                        && *lo_c < C_NIB_BASE + 16
                        && *hi_c >= C_NIB_BASE
                        && *hi_c < C_NIB_BASE + 16
                    {
                        let lo = (*lo_c - C_NIB_BASE) as u8;
                        let hi = (*hi_c - C_NIB_BASE) as u8;
                        return Ok(lo | (hi << 4));
                    }
                }
            }
        }
    }
    Err("expected C_B8 nibble literal".into())
}

/// Proves `⊢ ¬(mk_nat_lit a = mk_nat_lit b)` when `a != b`.
fn prove_nat_lit_neq(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    a_val: u32,
    b_val: u32,
) -> Result<Step, String> {
    if a_val == b_val {
        return Err("prove_nat_lit_neq called with equal values".into());
    }
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let nat = ty_nat(tp.arena_mut());
    let sinj = ref_core_thm(core, tp, nl.nat_suc_inj)?;
    let snz = ref_core_thm(core, tp, nl.nat_suc_neq_zero)?;
    let a_tm = mk_nat_lit(tp.arena_mut(), a_val);
    let b_tm = mk_nat_lit(tp.arena_mut(), b_val);
    let hyp = tp.arena_mut().mk_eq_typed(nat, a_tm, b_tm);
    let mut cur = tp.assume(hyp);
    let min_v = a_val.min(b_val);
    for i in 0..min_v {
        let aa = mk_nat_lit(tp.arena_mut(), a_val - 1 - i);
        let bb = mk_nat_lit(tp.arena_mut(), b_val - 1 - i);
        cur = { let forall_elim_many_551 = tp.inst_term(sinj, vec![(0, nat, aa), (1, nat, bb)]); tp.mp(l,forall_elim_many_551, cur) };
    }
    let fls = if a_val > b_val {
        let d = mk_nat_lit(tp.arena_mut(), a_val - b_val - 1);
        { let forall_elim_552 = tp.inst_term(snz, vec![(0, nat, d)]); tp.not_elim(l,forall_elim_552, cur) }
    } else {
        let d = mk_nat_lit(tp.arena_mut(), b_val - a_val - 1);
        { let forall_elim_553 = tp.inst_term(snz, vec![(0, nat, d)]); let sym_554 = tp.sym(cur); tp.not_elim(l,forall_elim_553,sym_554) }
    };
    Ok(tp.not_intro(l, hyp, fls))
}

/// Proves `⊢ C_SPEC_BIT_SET (C_PART_MASK (u16 2)) k` (if bit `k` of `0x00B8` is 1)
/// or `⊢ ¬C_SPEC_BIT_SET (C_PART_MASK (u16 2)) k` (if bit `k` of `0x00B8` is 0)!
fn prove_mask_00b8_bit(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    br: &SpecBridgeHashes,
    part_mask_2_lit: Hash,
    bit_idx: u8,
) -> Result<(bool, Hash), String> {
    let l = &prov.nat_list.logic;
    let mask_val: u32 = 0x00B8; // 184
    let pow2_k: u32 = 1u32 << bit_idx;
    let q = mask_val / pow2_k;
    let r = mask_val % pow2_k;
    let q2 = q / 2;
    let bit = q % 2;

    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);
    let nat = ty_nat(&mut a);
    let pid2 = mk_spec_u16(&mut a, 2);
    let pm2 = { let const0_555 = a.mk_const0(C_PART_MASK); a.mk_app(const0_555, pid2) };
    let k_tm = mk_nat_lit(&mut a, u32::from(bit_idx));
    let mut tp = TheoryProof::new(&mut a);

    let d_bs = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_SPEC_BIT_SET)?)?;
    let pm2_eq = ref_core_thm(core, &mut tp, part_mask_2_lit)?; // C_PART_MASK (u16 2) = 184
    let s_unf = tp.unfold_const_app(d_bs, &[pm2, k_tm]); // BIT_SET pm2 k = (MOD (DIV pm2 (POW2 k)) (u16 2) = 1)

    // 1. Evaluate `C_SPEC_POW2 k = pow2_k`:
    let p2z = ref_core_thm(core, &mut tp, br.spec_pow2_zero)?;
    let p2s = ref_core_thm(core, &mut tp, br.spec_pow2_suc)?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mut pow_eq = p2z;
    for i in 0..u32::from(bit_idx) {
        let i_tm = mk_nat_lit(tp.arena_mut(), i);
        let st = tp.forall_elim(l, p2s, i_tm); // POW2 (SUC i) = POW2 i + POW2 i
        let dbl = tp.app2_eq(add_c, pow_eq, pow_eq);
        let half = 1u32 << i;
        let sum = eval_nat_add(core, &mut tp, prov, half, half)?;
        pow_eq = tp.trans_chain(&[st, dbl, sum]);
    }

    // 2. Evaluate `C_SPEC_DIV 184 pow2_k = q` using `spec_div_mod_eval`:
    let dme = ref_core_thm(core, &mut tp, br.spec_div_mod_eval)?;
    let s2n_lt = ref_core_thm(core, &mut tp, br.spec_lt_to_nat_lt)?;
    let mk_nat_lt_proof = |tp: &mut TheoryProof<'_>, x: u32, y: u32| -> Result<Step, String> {
        let (_, sle) = decide_spec_le(core, tp, l, br, x + 1, y)?;
        let d_slt = ref_core_thm(core, tp, find_def_thm_in_core(core, C_SPEC_LT)?)?;
        let x_tm = mk_nat_lit(tp.arena_mut(), x);
        let y_tm = mk_nat_lit(tp.arena_mut(), y);
        let slt = { let unfold_const_app_556 = tp.unfold_const_app(d_slt, &[x_tm, y_tm]); tp.eq_mp_rev(unfold_const_app_556, sle) };
        Ok({ let forall_elim_many_557 = tp.forall_elim_many(l, s2n_lt, &[x_tm, y_tm]); tp.mp(l,forall_elim_many_557, slt) })
    };

    let m_tm = mk_nat_lit(tp.arena_mut(), mask_val);
    let pk_tm = mk_nat_lit(tp.arena_mut(), pow2_k);
    let q_tm = mk_nat_lit(tp.arena_mut(), q);
    let r_tm = mk_nat_lit(tp.arena_mut(), r);
    let lt_0_pk = mk_nat_lt_proof(&mut tp, 0, pow2_k)?;
    let lt_r_pk = mk_nat_lt_proof(&mut tp, r, pow2_k)?;
    let eq_pq_r = {
        // `(pow2_k * q) + r = 184`: compute `pow2_k * q` using commutativity if `q < pow2_k` to stay blazing fast!
        let mul_eq = if q < pow2_k {
            // `pow2_k * q` via `q * pow2_k`? Even simpler: `eval_nat_mul(pow2_k, q)`:
            // for `q == 0`, `pow2_k * 0` is 512 add_zero steps (~2 ms). Still super fast!
            // Actually `eval_nat_mul(pow2_k, q)` when `q == 0` does `0 + 0` 512 times; let's check max: `pow2_k <= 512, q <= 184`, and `pow2_k * q <= 184`!
            eval_nat_mul(core, &mut tp, prov, pow2_k, q)?
        } else {
            eval_nat_mul(core, &mut tp, prov, pow2_k, q)?
        };
        let add_1 = { let refl_558 = tp.refl(r_tm); tp.app2_eq(add_c, mul_eq,refl_558) };
        let add_2 = eval_nat_add(core, &mut tp, prov, pow2_k * q, r)?;
        tp.trans(add_1, add_2)
    };
    let div_and_mod1 = { let forall_elim_many_559 = tp.forall_elim_many(l, dme, &[m_tm, pk_tm, q_tm, r_tm]); tp.mp_many(
        l,forall_elim_many_559,
        &[lt_0_pk, lt_r_pk, eq_pq_r],
    ) };
    let div_eq_q = tp.conj_l(l, div_and_mod1); // SPEC_DIV 184 pow2_k = q

    // 3. Evaluate `C_SPEC_MOD q 2 = bit` using `spec_div_mod_eval`:
    let n2_tm = mk_nat_lit(tp.arena_mut(), 2);
    let q2_tm = mk_nat_lit(tp.arena_mut(), q2);
    let bit_tm = mk_nat_lit(tp.arena_mut(), bit);
    let lt_0_2 = mk_nat_lt_proof(&mut tp, 0, 2)?;
    let lt_bit_2 = mk_nat_lt_proof(&mut tp, bit, 2)?;
    let eq_2q2_bit = {
        let mul_eq = eval_nat_mul(core, &mut tp, prov, 2, q2)?;
        let add_1 = { let refl_560 = tp.refl(bit_tm); tp.app2_eq(add_c, mul_eq,refl_560) };
        let add_2 = eval_nat_add(core, &mut tp, prov, 2 * q2, bit)?;
        tp.trans(add_1, add_2)
    };
    let div_and_mod2 = { let forall_elim_many_561 = tp.forall_elim_many(l, dme, &[q_tm, n2_tm, q2_tm, bit_tm]); tp.mp_many(
        l,forall_elim_many_561,
        &[lt_0_2, lt_bit_2, eq_2q2_bit],
    ) };
    let mod_eq_bit = tp.conj_r(l, div_and_mod2); // SPEC_MOD q 2 = bit

    // 4. Combine with `u16 2 = 2` and `s_unf`:
    let u16_2_eq = eval_spec_u16(core, &mut tp, prov, br, 2)?;
    let div_c = tp.arena_mut().mk_const0(C_SPEC_DIV);
    let mod_c = tp.arena_mut().mk_const0(C_SPEC_MOD);
    let e_div = { let app2_eq_562 = tp.app2_eq(div_c, pm2_eq, pow_eq); tp.trans(app2_eq_562, div_eq_q) };
    let e_mod = { let app2_eq_563 = tp.app2_eq(mod_c, e_div, u16_2_eq); tp.trans(app2_eq_563, mod_eq_bit) };
    let n1_tm = mk_nat_lit(tp.arena_mut(), 1);
    let eq_nat = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
    let e_bit_eq_1 = { let refl_564 = tp.refl(n1_tm); tp.app2_eq(eq_nat, e_mod,refl_564) }; // (MOD (DIV pm2 (POW2 k)) (u16 2) = 1) = (bit = 1)
    let bs_eq = tp.trans(s_unf, e_bit_eq_1); // BIT_SET pm2 k = (bit = 1)

    if bit == 1 {
        let _ = { let refl_565 = tp.refl(n1_tm); tp.eq_mp_rev(bs_eq,refl_565) }; // ⊢ BIT_SET (C_PART_MASK 2) k
        let h = admit_tp_0x07(core, &tp, &format!("mask_00b8_permits_bit_{bit_idx}"))?;
        Ok((true, h))
    } else {
        let bs_tm = { let const0_886 = tp.arena_mut().mk_const0(C_SPEC_BIT_SET); mk_app2(tp.arena_mut(),const0_886, pm2, k_tm) };
        let h_bs = tp.assume(bs_tm);
        let eq_0_1 = tp.eq_mp(bs_eq, h_bs); // 0 = 1
        let neq_0_1 = prove_nat_lit_neq(core, &mut tp, prov, 0, 1)?;
        let fls = tp.not_elim(l, neq_0_1, eq_0_1);
        let _ = tp.not_intro(l, bs_tm, fls); // ⊢ ¬BIT_SET (C_PART_MASK 2) k
        let h = admit_tp_0x07(core, &tp, &format!("mask_00b8_forbids_bit_{bit_idx}"))?;
        Ok((false, h))
    }
}

/// Proves `⊢ ¬(mk_byte_lit b1 = mk_byte_lit b2)` when `b1 != b2`!
fn prove_byte_lit_neq(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    b1: u8,
    b2: u8,
) -> Result<Step, String> {
    if b1 == b2 {
        return Err("prove_byte_lit_neq called with equal bytes".into());
    }
    let l = &prov.nat_list.logic;
    let b_ty = tp.arena_mut().ty_bool();
    let bb = ty_pair(tp.arena_mut(), b_ty, b_ty);
    let nib = ty_nib(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());

    let t1 = mk_byte_lit(tp.arena_mut(), b1);
    let t2 = mk_byte_lit(tp.arena_mut(), b2);
    let hyp = tp.arena_mut().mk_eq_typed(byte, t1, t2);
    let h_eq = tp.assume(hyp);

    let d_b8 = ref_core_thm(core, tp, find_def_thm_in_core(core, C_B8)?)?;
    let lo1 = b1 & 0x0f;
    let hi1 = (b1 >> 4) & 0x0f;
    let lo2 = b2 & 0x0f;
    let hi2 = (b2 >> 4) & 0x0f;
    let lo1_c = tp.arena_mut().mk_const0(C_NIB_BASE + u32::from(lo1));
    let hi1_c = tp.arena_mut().mk_const0(C_NIB_BASE + u32::from(hi1));
    let lo2_c = tp.arena_mut().mk_const0(C_NIB_BASE + u32::from(lo2));
    let hi2_c = tp.arena_mut().mk_const0(C_NIB_BASE + u32::from(hi2));

    let e1 = tp.unfold_const_app(d_b8, &[lo1_c, hi1_c]);
    let e2 = tp.unfold_const_app(d_b8, &[lo2_c, hi2_c]);
    let pr_eq = { let premise_566 = &[tp.sym(e1), h_eq, e2]; tp.trans_chain(premise_566) }; // Pair lo1 hi1 = Pair lo2 hi2
    let parts = tp.pair_inj_step(l, nib, nib, pr_eq);
    let eq_lo = tp.conj_l(l, parts);
    let eq_hi = tp.conj_r(l, parts);

    let (n1_v, n2_v, nib_eq) = if lo1 != lo2 {
        (lo1, lo2, eq_lo)
    } else {
        (hi1, hi2, eq_hi)
    };
    let d_n1 = ref_core_thm(core, tp, find_def_thm_in_core(core, C_NIB_BASE + u32::from(n1_v))?)?;
    let d_n2 = ref_core_thm(core, tp, find_def_thm_in_core(core, C_NIB_BASE + u32::from(n2_v))?)?;
    let nib_pr_eq = { let premise_567 = &[tp.sym(d_n1), nib_eq, d_n2]; tp.trans_chain(premise_567) };
    let parts = tp.pair_inj_step(l, bb, bb, nib_pr_eq);
    let eq_n_lo = tp.conj_l(l, parts);
    let eq_n_hi = tp.conj_r(l, parts);
    let (bit_eq, b1_set) = if (n1_v & 3) != (n2_v & 3) {
        let parts = tp.pair_inj_step(l, b_ty, b_ty, eq_n_lo);
        let eb0 = tp.conj_l(l, parts);
        let eb1 = tp.conj_r(l, parts);
        if (n1_v & 1) != (n2_v & 1) {
            (eb0, (n1_v & 1) != 0)
        } else {
            (eb1, (n1_v & 2) != 0)
        }
    } else {
        let parts = tp.pair_inj_step(l, b_ty, b_ty, eq_n_hi);
        let eb2 = tp.conj_l(l, parts);
        let eb3 = tp.conj_r(l, parts);
        if (n1_v & 4) != (n2_v & 4) {
            (eb2, (n1_v & 4) != 0)
        } else {
            (eb3, (n1_v & 8) != 0)
        }
    };
    // `bit_eq` is either `T = F` (if `b1_set`) or `F = T` (if `!b1_set`)!
    let t_eq_f = if b1_set { bit_eq } else { tp.sym(bit_eq) };
    let fls = { let truth_568 = tp.truth(l); tp.eq_mp(t_eq_f,truth_568) };
    Ok(tp.not_intro(l, hyp, fls))
}

/// Proves concrete `C_NO_HOLE_REACHES_CORE` (`0x3023_0025`) theorems on actual `TY_EFFECT` lists:
/// - `⊢ C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ "HOLB")]`
/// - `⊢ C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ "CHKA")]`
/// - Non-vacuity disproof: `⊢ ¬C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ "HLD2")]`!
fn prove_no_hole_reaches_core_concrete(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    br: &SpecBridgeHashes,
) -> Result<(Hash, Hash, Hash), String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. Helper: prove `∀seq body. C_EFF_TAG (EffCoreAdmit seq body) = u16 3 ∧ C_EFF_PAYLOAD (EffCoreAdmit seq body) = body`
    let eff_core_admit_proj = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let nat = ty_nat(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let t_nb = ty_pair(&mut a, nat, bytes);
        let t_nnb = ty_pair(&mut a, nat, t_nb);
        let t_bb = ty_pair(&mut a, bytes, bytes);
        let t_bbb = ty_pair(&mut a, bytes, t_bb);
        let vseq = a.mk_fvar(0, nat);
        let vbody = a.mk_fvar(1, bytes);
        let mut tp = TheoryProof::new(&mut a);

        let d_eff = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_EFF_CORE_ADMIT)?)?;
        let d_tag = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_EFF_TAG)?)?;
        let d_pay = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_EFF_PAYLOAD)?)?;
        let rep_abs = ref_core_thm(core, &mut tp, br.eff_rep_abs)?;
        let d_epred = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_EFF_PRED)?)?;
        let eq_st = ref_core_thm(core, &mut tp, br.spec_true_eq)?;

        let eff_tm = { let const0_887 = tp.arena_mut().mk_const0(C_EFF_CORE_ADMIT); mk_app2(tp.arena_mut(),const0_887, vseq, vbody) };
        let eff_unf = tp.unfold_const_app(d_eff, &[vseq, vbody]); // EffCoreAdmit seq body = abs_eff raw_pair
        let raw_pair = match tp.arena_mut().terms.get(eff_unf.concl).expect("interned term").clone() {
            TermKind::App(_, rhs) => match tp.arena_mut().terms.get(rhs).expect("interned term").clone() {
                TermKind::App(_, r) => r,
                _ => return Err("expected abs_eff app".into()),
            },
            _ => return Err("expected eq".into()),
        };
        // Prove `C_EFF_PRED raw_pair` (= T)
        let pr_eq_t = { let unfold_const_app_569 = tp.unfold_const_app(d_epred, &[raw_pair]); tp.trans(unfold_const_app_569, eq_st) };
        let pr_holds = { let truth_570 = tp.truth(l); tp.eq_mp_rev(pr_eq_t,truth_570) };
        // DefType gives equality of two functions. Apply both to this representation.
        let (_, pred_fn, eq_fn) = tp.arena().dest_eq(rep_abs.concl)
            .map_err(|e| format!("rep_abs equation: {e:?}"))?;
        let raw_refl = tp.refl(raw_pair);
        let at_pair = tp.mk_comb(rep_abs, raw_refl);
        let beta_l = tp.beta(pred_fn, raw_pair);
        let beta_r = tp.beta(eq_fn, raw_pair);
        let left = tp.sym(beta_l);
        let inst = tp.trans_chain(&[left, at_pair, beta_r]);
        let rep_abs_eq = tp.eq_mp(inst, pr_holds);
        let rep_c = tp.arena_mut().mk_const0(C_REP_EFFECT);
        let rep_eff = { let app_eq_571 = tp.app_eq(rep_c, eff_unf); tp.trans(app_eq_571, rep_abs_eq) }; // rep(eff) = raw_pair

        // Extract `tag(eff) = u16 3` and `payload(eff) = vbody` using `spec_fst_eq` / `spec_snd_eq`!
        let (p_left, p_right) = match tp.arena_mut().terms.get(raw_pair).expect("interned term").clone() {
            TermKind::App(f, r) => match tp.arena_mut().terms.get(f).expect("interned term").clone() {
                TermKind::App(_, l_tm) => (l_tm, r),
                _ => return Err("expected pair in raw_pair".into()),
            },
            _ => return Err("expected pair in raw_pair".into()),
        };
        let (u16_3, p_seq_body) = match tp.arena_mut().terms.get(p_left).expect("interned term").clone() {
            TermKind::App(f, r) => match tp.arena_mut().terms.get(f).expect("interned term").clone() {
                TermKind::App(_, l_tm) => (l_tm, r),
                _ => return Err("expected pair in p_left".into()),
            },
            _ => return Err("expected pair in p_left".into()),
        };
        let eq_fst_outer = {
            let r = ref_core_thm(core, &mut tp, br.spec_fst_eq)?;
            tp.inst_type(r, vec![(0, t_nnb), (1, t_bbb)])
        };
        let eq_fst_mid = {
            let r = ref_core_thm(core, &mut tp, br.spec_fst_eq)?;
            tp.inst_type(r, vec![(0, nat), (1, t_nb)])
        };
        let eq_snd_mid = {
            let r = ref_core_thm(core, &mut tp, br.spec_snd_eq)?;
            tp.inst_type(r, vec![(0, nat), (1, t_nb)])
        };
        let eq_snd_in = {
            let r = ref_core_thm(core, &mut tp, br.spec_snd_eq)?;
            tp.inst_type(r, vec![(0, nat), (1, bytes)])
        };

        let rep_eff_tm = tp.arena_mut().mk_app(rep_c, eff_tm);
        let sfst_o = tp.arena_mut().mk_const(C_SPEC_FST, vec![t_nnb, t_bbb]);
        let fst_o = tp.arena_mut().mk_const(C_FST, vec![t_nnb, t_bbb]);
        let e_left = { let premise_573 = &[
            { let refl_572 = tp.refl(rep_eff_tm); tp.mk_comb(eq_fst_outer,refl_572) },
            tp.app_eq(fst_o, rep_eff),
            tp.fst_pair_step(l, t_nnb, t_bbb, p_left, p_right),
        ]; tp.trans_chain(premise_573) }; // SPEC_FST (rep eff) = p_left

        let sfst_o_rep = tp.arena_mut().mk_app(sfst_o, rep_eff_tm);
        let fst_m = tp.arena_mut().mk_const(C_FST, vec![nat, t_nb]);
        let tag_eq = { let premise_575 = &[
            tp.unfold_const_app(d_tag, &[eff_tm]),
            { let refl_574 = tp.refl(sfst_o_rep); tp.mk_comb(eq_fst_mid,refl_574) },
            tp.app_eq(fst_m, e_left),
            tp.fst_pair_step(l, nat, t_nb, u16_3, p_seq_body),
        ]; tp.trans_chain(premise_575) }; // C_EFF_TAG eff = u16 3

        let snd_m = tp.arena_mut().mk_const(C_SND, vec![nat, t_nb]);
        let e_sb = { let premise_577 = &[
            { let refl_576 = tp.refl(sfst_o_rep); tp.mk_comb(eq_snd_mid,refl_576) },
            tp.app_eq(snd_m, e_left),
            tp.snd_pair_step(l, nat, t_nb, u16_3, p_seq_body),
        ]; tp.trans_chain(premise_577) }; // SPEC_SND (SPEC_FST (rep eff)) = Pair seq body

        let ssnd_m = tp.arena_mut().mk_const(C_SPEC_SND, vec![nat, t_nb]);
        let ssnd_m_arg = tp.arena_mut().mk_app(ssnd_m, sfst_o_rep);
        let snd_i = tp.arena_mut().mk_const(C_SND, vec![nat, bytes]);
        let pay_eq = { let premise_579 = &[
            tp.unfold_const_app(d_pay, &[eff_tm]),
            { let refl_578 = tp.refl(ssnd_m_arg); tp.mk_comb(eq_snd_in,refl_578) },
            tp.app_eq(snd_i, e_sb),
            tp.snd_pair_step(l, nat, bytes, vseq, vbody),
        ]; tp.trans_chain(premise_579) }; // C_EFF_PAYLOAD eff = vbody

        let _ = { let conj_580 = tp.conj(l, tag_eq, pay_eq); tp.forall_intro_many(l, &[(0, nat), (1, bytes)],conj_580) };
        admit_tp_0x07(core, &tp, "eff_core_admit_proj")?
    };

    // 2. Helper: prove `C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ magic)]` for HOLB and CHKA!
    let prove_positive_no_hole = |core: &mut Core, magic: &[u8; 4], is_holb: bool, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let eff_ty = a.ty_app(TY_EFFECT, vec![]);
        let leff_ty = ty_list(&mut a, eff_ty);
        let nz = mk_nat_zero(&mut a);

        let hdr8_bs = [0u8; 8];
        let mut full_bs = Vec::with_capacity(12);
        full_bs.extend_from_slice(&hdr8_bs);
        full_bs.extend_from_slice(magic);

        let hdr8_tm = mk_bytes_lit_hol(&mut a, &hdr8_bs);
        let magic_tm = mk_bytes_lit_hol(&mut a, magic);
        let full_tm = mk_bytes_lit_hol(&mut a, &full_bs);
        let eff_tm = { let const0_581 = a.mk_const0(C_EFF_CORE_ADMIT); mk_app2(&mut a,const0_581, nz, full_tm) };
        let eff_list = { let nil_582 = mk_nil(&mut a, eff_ty); mk_cons(&mut a, eff_ty, eff_tm,nil_582) };

        let ve = a.mk_fvar(0, eff_ty);
        let vl1 = a.mk_fvar(1, leff_ty);
        let vl2 = a.mk_fvar(2, leff_ty);
        let vhdr = a.mk_fvar(3, bytes);
        let vbody = a.mk_fvar(4, bytes);
        let vrest = a.mk_fvar(5, bytes);

        let mut tp = TheoryProof::new(&mut a);
        let d_nhrc = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_NO_HOLE_REACHES_CORE)?)?;
        let d_nhb = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_NO_HOLE_BLOB)?)?;
        let d_all = {
            let r = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_SPEC_LIST_ALL)?)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let d_mem = {
            let r = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_SPEC_LIST_MEM)?)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let d_pref = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_SPEC_BPREFIX)?)?;
        let d_bnil = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BNIL)?)?;
        let d_bcons = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BCONS)?)?;
        let eq_fa_eff = {
            let r = ref_core_thm(core, &mut tp, br.spec_forall_eq)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let eq_ex_leff = {
            let r = ref_core_thm(core, &mut tp, br.spec_exists_eq)?;
            tp.inst_type(r, vec![(0, leff_ty)])
        };
        let eq_ex_bytes = {
            let r = ref_core_thm(core, &mut tp, br.spec_exists_eq)?;
            tp.inst_type(r, vec![(0, bytes)])
        };
        let eq_imp = ref_core_thm(core, &mut tp, br.spec_imp_eq)?;
        let eq_and = ref_core_thm(core, &mut tp, br.spec_and_eq)?;
        let eq_or = ref_core_thm(core, &mut tp, br.spec_or_eq)?;
        let eq_bapp = ref_core_thm(core, &mut tp, br.spec_bappend_eq)?;
        let eq_lapp = {
            let r = ref_core_thm(core, &mut tp, br.spec_list_append_eq)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let eq_blen = ref_core_thm(core, &mut tp, br.spec_blen_eq)?;
        let proj = { let ref_core_thm_583 = ref_core_thm(core, &mut tp, eff_core_admit_proj)?; tp.forall_elim_many(l,ref_core_thm_583, &[nz, full_tm]) };
        let pay_eq = tp.conj_r(l, proj); // C_EFF_PAYLOAD eff_tm = full_tm

        // First prove `⊢ C_NO_HOLE_BLOB full_tm`!
        // `C_NO_HOLE_BLOB full_tm` = `∃hdr body. (BLEN hdr = u16 8 ∧ full_tm = BAPPEND hdr body) ∧ (BPREFIX holb_magic body ∨ BPREFIX chka_magic body)`
        // (Note: in `wrela_compiler.hol`, `holb_magic` is `BAPPEND [H,O] [L,B]` and `chka_magic` is `BAPPEND [C,H] [K,A]`!)
        // Helper to normalize `BCONS b t` -> `CONS b t`, `BNIL` -> `NIL`, `BAPPEND xs ys` -> `APPEND xs ys` -> `CONS ...`:
        let norm_bytes_lit = |tp: &mut TheoryProof<'_>, bs: &[u8]| -> Step {
            let mut cur = d_bnil; // BNIL = NIL
            for &b in bs.iter().rev() {
                let bt = mk_byte_lit(tp.arena_mut(), b);
                let c_step = normalize_bcons(tp, d_bcons, bt, cur);
                cur = c_step;
            }
            cur // mk_bytes_lit_hol(bs) = CONS b0 (CONS b1 ... NIL)
        };
        let eval_bappend_lits = |tp: &mut TheoryProof<'_>, xs: &[u8], ys: &[u8]| -> Step {
            let xs_tm = mk_bytes_lit_hol(tp.arena_mut(), xs);
            let ys_tm = mk_bytes_lit_hol(tp.arena_mut(), ys);
            let s1 = tp.forall_elim_many(l, eq_bapp, &[xs_tm, ys_tm]); // BAPPEND xs ys = APPEND xs ys
            let n_xs = norm_bytes_lit(tp, xs);
            let n_ys = norm_bytes_lit(tp, ys);
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let s2 = tp.app2_eq(app_c, n_xs, n_ys);
            // Reduce APPEND step by step:
            let mut steps = vec![s1, s2];
            let cur_tail_tm = {
                let mut acc = mk_nil(tp.arena_mut(), byte);
                for &b in ys.iter().rev() {
                    let bt = mk_byte_lit(tp.arena_mut(), b);
                    acc = mk_cons(tp.arena_mut(), byte, bt, acc);
                }
                acc
            };
            let mut xs_suffixes: Vec<TermId> = Vec::with_capacity(xs.len() + 1);
            let mut acc_x = mk_nil(tp.arena_mut(), byte);
            xs_suffixes.push(acc_x);
            for &b in xs.iter().rev() {
                let bt = mk_byte_lit(tp.arena_mut(), b);
                acc_x = mk_cons(tp.arena_mut(), byte, bt, acc_x);
                xs_suffixes.push(acc_x);
            }
            xs_suffixes.reverse();
            let cons_c = tp.arena_mut().mk_const(C_LIST_CONS, vec![byte]);
            // Build reduction from bottom up: `APPEND xs_suffixes[i] ys_norm = cons_chain[i]`
            let mut red = append_nil_step(tp, nl, byte, cur_tail_tm);
            for i in (0..xs.len()).rev() {
                let bt = mk_byte_lit(tp.arena_mut(), xs[i]);
                let step_c = append_cons_step(tp, nl, byte, bt, xs_suffixes[i + 1], cur_tail_tm);
                red = { let premise_587 = { let refl_586 = tp.refl(bt); tp.app2_eq(cons_c,refl_586, red) }; tp.trans(step_c,premise_587) };
            }
            let _ = cur_tail_tm;
            steps.push(red);
            let mut both = Vec::with_capacity(xs.len() + ys.len());
            both.extend_from_slice(xs);
            both.extend_from_slice(ys);
            steps.push({ let norm_bytes_lit_588 = norm_bytes_lit(tp, &both); tp.sym(norm_bytes_lit_588) });
            tp.trans_chain(&steps) // BAPPEND xs_tm ys_tm = mk_bytes_lit_hol(xs ++ ys)
        };

        // Prove `BLEN hdr8_tm = u16 8`:
        let blen_hdr8 = {
            let e1 = tp.forall_elim(l, eq_blen, hdr8_tm); // BLEN hdr8 = LIST_LEN hdr8
            let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
            let e2 = { let norm_bytes_lit_589 = norm_bytes_lit(&mut tp, &hdr8_bs); tp.app_eq(len_c,norm_bytes_lit_589) };
            let len_nil = {
                let r = ref_core_thm(core, &mut tp, prov.list_len_nil)?;
                tp.inst_type(r, vec![(0, byte)])
            };
            let len_cons = {
                let r = ref_core_thm(core, &mut tp, prov.list_len_cons)?;
                tp.inst_type(r, vec![(0, byte)])
            };
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut red = len_nil;
            let mut tail = mk_nil(tp.arena_mut(), byte);
            for &b in hdr8_bs.iter().rev() {
                let bt = mk_byte_lit(tp.arena_mut(), b);
                let lc = tp.inst_term(len_cons, vec![(0, byte, bt), (1, bytes, tail)]);
                red = { let app_eq_590 = tp.app_eq(suc_c, red); tp.trans(lc,app_eq_590) };
                tail = mk_cons(tp.arena_mut(), byte, bt, tail);
            }
            let u16_8 = eval_spec_u16(core, &mut tp, prov, br, 8)?;
            { let premise_591 = &[e1, e2, red, tp.sym(u16_8)]; tp.trans_chain(premise_591) } // BLEN hdr8 = u16 8
        };

        // Prove `full_tm = BAPPEND hdr8_tm magic_tm`:
        let eq_split = { let eval_bappend_lits_592 = eval_bappend_lits(&mut tp, &hdr8_bs, magic); tp.sym(eval_bappend_lits_592) };

        // Prove `BPREFIX spec_magic magic_tm` (where `spec_magic = BAPPEND magic[0..2] magic[2..4]`):
        let m_p1 = mk_bytes_lit_hol(tp.arena_mut(), &magic[0..2]);
        let m_p2 = mk_bytes_lit_hol(tp.arena_mut(), &magic[2..4]);
        let spec_magic = { let const0_888 = tp.arena_mut().mk_const0(C_SPEC_BAPPEND); mk_app2(tp.arena_mut(),const0_888, m_p1, m_p2) };
        let spec_magic_eq = eval_bappend_lits(&mut tp, &magic[0..2], &magic[2..4]); // spec_magic = magic_tm
        let bapp_c = tp.arena_mut().mk_const0(C_SPEC_BAPPEND);
        let bnil_tm = mk_bnil(tp.arena_mut());
        let eq_pref_wit = { let premise_594 = { let refl_593 = tp.refl(bnil_tm); tp.app2_eq(bapp_c, spec_magic_eq,refl_593) }; let eval_bappend_lits_595 = eval_bappend_lits(&mut tp, magic, &[]); tp.trans(premise_594,eval_bappend_lits_595,
        ) }; // BAPPEND spec_magic BNIL = magic_tm
        let pref_pred = {
            let ar = tp.arena_mut();
            let lhs = mk_app2(ar, bapp_c, spec_magic, vrest);
            { let eq_typed_596 = ar.mk_eq_typed(bytes, lhs, magic_tm); mk_lam(ar, 5, bytes,eq_typed_596) }
        };
        let ex_pref = tp.exists_intro(l, bytes, pref_pred, bnil_tm, eq_pref_wit);
        let pref_unf = tp.unfold_const_app(d_pref, &[spec_magic, magic_tm]);
        let pref_conv = { let refl_597 = tp.refl(pref_pred); tp.mk_comb(eq_ex_bytes,refl_597) };
        let pref_holds = { let trans_598 = tp.trans(pref_unf, pref_conv); tp.eq_mp_rev(trans_598, ex_pref) };

        // Build `C_NO_HOLE_BLOB full_tm` by introducing `hdr = hdr8_tm` and `body = magic_tm`!
        let nhb_unf = tp.unfold_const_app(d_nhb, &[full_tm]);
        // Extract exact `holb_m` and `chka_m` terms from `C_NO_HOLE_BLOB`:
        let holb_m = { let bytes_lit_hol_889 = mk_bytes_lit_hol(tp.arena_mut(), b"HO"); let bytes_lit_hol_890 = mk_bytes_lit_hol(tp.arena_mut(), b"LB"); mk_app2(
            tp.arena_mut(),
            bapp_c,bytes_lit_hol_889,bytes_lit_hol_890,
        ) };
        let chka_m = { let bytes_lit_hol_891 = mk_bytes_lit_hol(tp.arena_mut(), b"CH"); let bytes_lit_hol_892 = mk_bytes_lit_hol(tp.arena_mut(), b"KA"); mk_app2(
            tp.arena_mut(),
            bapp_c,bytes_lit_hol_891,bytes_lit_hol_892,
        ) };
        let pref_c = tp.arena_mut().mk_const0(C_SPEC_BPREFIX);
        let u16_8_tm = mk_spec_u16(tp.arena_mut(), 8);
        let blen_c = tp.arena_mut().mk_const0(C_SPEC_BLEN);

        // Convert `nhb_unf` RHS from `0x3020` combinators to `logic` combinators:
        let eq_nhb_body = {
            let e_len = { let app_599 = tp.arena_mut().mk_app(blen_c, vhdr); tp.arena_mut().mk_eq_typed(nat,app_599, u16_8_tm) };
            let e_app = { let app2_600 = mk_app2(tp.arena_mut(), bapp_c, vhdr, vbody); tp.arena_mut().mk_eq_typed(bytes, full_tm,app2_600) };
            let c1 = { let premise_602 = { let refl_601 = tp.refl(e_len); tp.mk_comb(eq_and,refl_601) }; let refl_603 = tp.refl(e_app); tp.mk_comb(premise_602,refl_603) };
            let p1 = mk_app2(tp.arena_mut(), pref_c, holb_m, vbody);
            let p2 = mk_app2(tp.arena_mut(), pref_c, chka_m, vbody);
            let c2 = { let premise_605 = { let refl_604 = tp.refl(p1); tp.mk_comb(eq_or,refl_604) }; let refl_606 = tp.refl(p2); tp.mk_comb(premise_605,refl_606) };
            let c12 = { let comb_607 = tp.mk_comb(eq_and, c1); tp.mk_comb(comb_607, c2) };
            let ex_b = { let abs_608 = tp.abs(4, bytes, c12); tp.mk_comb(eq_ex_bytes,abs_608) };
            { let abs_609 = tp.abs(3, bytes, ex_b); tp.mk_comb(eq_ex_bytes,abs_609) }
        };
        let nhb_logic_eq = tp.trans(nhb_unf, eq_nhb_body);

        let p_holb_m = mk_app2(tp.arena_mut(), pref_c, holb_m, magic_tm);
        let p_chka_m = mk_app2(tp.arena_mut(), pref_c, chka_m, magic_tm);
        let or_holds = if is_holb {
            tp.or_intro_l(l, pref_holds, p_chka_m)
        } else {
            tp.or_intro_r(l, p_holb_m, pref_holds)
        };
        let conj_holds = { let conj_610 = tp.conj(l, blen_hdr8, eq_split); tp.conj(l,conj_610, or_holds) };
        let body_pred = {
            let ar = tp.arena_mut();
            let e_len = { let app_611 = ar.mk_app(blen_c, hdr8_tm); ar.mk_eq_typed(nat,app_611, u16_8_tm) };
            let e_app = { let app2_612 = mk_app2(ar, bapp_c, hdr8_tm, vbody); ar.mk_eq_typed(bytes, full_tm,app2_612) };
            let p1 = mk_app2(ar, pref_c, holb_m, vbody);
            let p2 = mk_app2(ar, pref_c, chka_m, vbody);
            { let premise_615 = { let c_and_613 = mk_c_and(ar, e_len, e_app); let c_or_614 = mk_c_or(ar, p1, p2); mk_c_and(ar,c_and_613,c_or_614) }; mk_lam(ar, 4, bytes,premise_615) }
        };
        let ex_body = tp.exists_intro(l, bytes, body_pred, magic_tm, conj_holds);
        let hdr_pred = {
            let ar = tp.arena_mut();
            let e_len = { let app_616 = ar.mk_app(blen_c, vhdr); ar.mk_eq_typed(nat,app_616, u16_8_tm) };
            let e_app = { let app2_617 = mk_app2(ar, bapp_c, vhdr, vbody); ar.mk_eq_typed(bytes, full_tm,app2_617) };
            let p1 = mk_app2(ar, pref_c, holb_m, vbody);
            let p2 = mk_app2(ar, pref_c, chka_m, vbody);
            let inner = { let premise_620 = { let c_and_618 = mk_c_and(ar, e_len, e_app); let c_or_619 = mk_c_or(ar, p1, p2); mk_c_and(ar,c_and_618,c_or_619) }; mk_c_exists(
                ar,
                4,
                bytes,premise_620,
            ) };
            mk_lam(ar, 3, bytes, inner)
        };
        let ex_hdr = tp.exists_intro(l, bytes, hdr_pred, hdr8_tm, ex_body);
        let nhb_full = tp.eq_mp_rev(nhb_logic_eq, ex_hdr); // ⊢ C_NO_HOLE_BLOB full_tm

        // Now prove `⊢ C_NO_HOLE_REACHES_CORE [eff_tm]`:
        // From `C_SPEC_LIST_MEM ve [eff_tm]`, deduce `ve = eff_tm`, hence `C_NO_HOLE_BLOB (payload ve)`!
        let mem_tm = { let const_893 = tp.arena_mut().mk_const(C_SPEC_LIST_MEM, vec![eff_ty]); mk_app2(
            tp.arena_mut(),const_893,
            ve,
            eff_list,
        ) };
        let h_mem = tp.assume(mem_tm);
        // Unfold `mem_tm` -> `∃l1 l2. APPEND l1 (CONS ve l2) = CONS eff_tm NIL`:
        let mem_unf = tp.unfold_const_app(d_mem, &[ve, eff_list]);
        let lapp_c = tp.arena_mut().mk_const(C_SPEC_LIST_APPEND, vec![eff_ty]);
        let eq_leff = tp.arena_mut().mk_const(CONST_EQ, vec![leff_ty]);
        let ve_l2 = mk_cons(tp.arena_mut(), eff_ty, ve, vl2);
        let e_lapp_i = tp.forall_elim_many(l, eq_lapp, &[vl1, ve_l2]);
        let e_eq_list = { let refl_621 = tp.refl(eff_list); tp.app2_eq(eq_leff, e_lapp_i,refl_621) };
        let e_ex_l2 = { let abs_622 = tp.abs(2, leff_ty, e_eq_list); tp.mk_comb(eq_ex_leff,abs_622) };
        let e_ex_l1 = { let abs_623 = tp.abs(1, leff_ty, e_ex_l2); tp.mk_comb(eq_ex_leff,abs_623) };
        let ex_l1_l2 = { let trans_624 = tp.trans(mem_unf, e_ex_l1); tp.eq_mp(trans_624, h_mem) };

        // Prove `∀l1. (∃l2. APPEND l1 (CONS ve l2) = CONS eff_tm NIL) ==> ve = eff_tm` by `list_induction` on `l1`!
        let app_eq_goal = {
            let ar = tp.arena_mut();
            let lhs = { let cons_625 = mk_cons(ar, eff_ty, ve, vl2); mk_append(ar, eff_ty, vl1,cons_625) };
            let ex2 = { let eq_typed_626 = ar.mk_eq_typed(leff_ty, lhs, eff_list); mk_c_exists(ar, 2, leff_ty,eq_typed_626) };
            { let premise_628 = { let eq_typed_627 = ar.mk_eq_typed(eff_ty, ve, eff_tm); mk_c_imp(ar, ex2,eq_typed_627) }; mk_lam(ar, 1, leff_ty,premise_628) }
        };
        let nil_eff = mk_nil(tp.arena_mut(), eff_ty);
        // Base (`l1 = NIL`): `APPEND NIL (CONS ve l2) = CONS eff_tm NIL` -> `CONS ve l2 = CONS eff_tm NIL` -> `ve = eff_tm`!
        let pz = {
            let ex2_0 = {
                let ar = tp.arena_mut();
                let lhs = { let cons_629 = mk_cons(ar, eff_ty, ve, vl2); mk_append(ar, eff_ty, nil_eff,cons_629) };
                { let eq_typed_630 = ar.mk_eq_typed(leff_ty, lhs, eff_list); mk_c_exists(ar, 2, leff_ty,eq_typed_630) }
            };
            let h_ex2 = tp.assume(ex2_0);
            let eq_0 = {
                let ar = tp.arena_mut();
                let lhs = { let cons_631 = mk_cons(ar, eff_ty, ve, vl2); mk_append(ar, eff_ty, nil_eff,cons_631) };
                ar.mk_eq_typed(leff_ty, lhs, eff_list)
            };
            let h_eq0 = tp.assume(eq_0);
            let an = append_nil_step(&mut tp, nl, eff_ty, ve_l2);
            let cons_eq = { let sym_632 = tp.sym(an); tp.trans(sym_632, h_eq0) }; // CONS ve l2 = CONS eff_tm NIL
            let parts = list_cons_inj_step(&mut tp, nl, eff_ty, cons_eq);
            let e_hd = tp.conj_l(l, parts);
            let res = tp.exists_elim(l, h_ex2, 2, leff_ty, e_hd);
            { let beta_633 = tp.beta(app_eq_goal, nil_eff); let disch_634 = tp.disch(l, ex2_0, res); tp.eq_mp_rev(beta_633,disch_634) }
        };
        // Step (`l1 = CONS h t`): `APPEND (CONS h t) (CONS ve l2) = CONS eff_tm NIL` -> `APPEND t (CONS ve l2) = NIL`, impossible!
        let vh = tp.arena_mut().mk_fvar(6, eff_ty);
        let vt = tp.arena_mut().mk_fvar(7, leff_ty);
        // Helper: `∀t. APPEND t (CONS ve l2) != NIL` (by `list_induction` on `t`)!
        let app_cons_neq_nil = {
            let pred_t = {
                let ar = tp.arena_mut();
                let lhs = { let cons_635 = mk_cons(ar, eff_ty, ve, vl2); mk_append(ar, eff_ty, vt,cons_635) };
                { let premise_637 = { let eq_typed_636 = ar.mk_eq_typed(leff_ty, lhs, nil_eff); mk_c_not(ar,eq_typed_636) }; mk_lam(ar, 7, leff_ty,premise_637) }
            };
            let p0 = {
                let eq_t0 = {
                    let ar = tp.arena_mut();
                    { let append_638 = mk_append(ar, eff_ty, nil_eff, ve_l2); ar.mk_eq_typed(leff_ty,append_638, nil_eff) }
                };
                let c_eq_n = { let premise_640 = { let append_nil_step_639 = append_nil_step(&mut tp, nl, eff_ty, ve_l2); tp.sym(append_nil_step_639) }; let assume_641 = tp.assume(eq_t0); tp.trans(premise_640,assume_641) };
                let neq = list_cons_neq_nil_step(&mut tp, nl, eff_ty, ve, vl2);
                let fls = tp.not_elim(l, neq, c_eq_n);
                { let beta_642 = tp.beta(pred_t, nil_eff); let not_intro_643 = tp.not_intro(l, eq_t0, fls); tp.eq_mp_rev(beta_642,not_intro_643) }
            };
            let vhh = tp.arena_mut().mk_fvar(8, eff_ty);
            let vtt = tp.arena_mut().mk_fvar(9, leff_ty);
            let p_st = {
                let pt_tt = tp.arena_mut().mk_app(pred_t, vtt);
                let ht = mk_cons(tp.arena_mut(), eff_ty, vhh, vtt);
                let eq_ht = {
                    let ar = tp.arena_mut();
                    { let append_644 = mk_append(ar, eff_ty, ht, ve_l2); ar.mk_eq_typed(leff_ty,append_644, nil_eff) }
                };
                let ac = append_cons_step(&mut tp, nl, eff_ty, vhh, vtt, ve_l2);
                let c_eq_n = { let sym_645 = tp.sym(ac); let assume_646 = tp.assume(eq_ht); tp.trans(sym_645,assume_646) };
                let neq = { let append_647 = mk_append(tp.arena_mut(), eff_ty, vtt, ve_l2); list_cons_neq_nil_step(
                    &mut tp,
                    nl,
                    eff_ty,
                    vhh,append_647,
                ) };
                let fls = tp.not_elim(l, neq, c_eq_n);
                let p_ht = { let beta_648 = tp.beta(pred_t, ht); let not_intro_649 = tp.not_intro(l, eq_ht, fls); tp.eq_mp_rev(beta_648,not_intro_649) };
                { let disch_650 = tp.disch(l, pt_tt, p_ht); tp.forall_intro_many(l, &[(8, eff_ty), (9, leff_ty)],disch_650) }
            };
            let lind = {
                let r = ref_core_thm(core, &mut tp, nl.list_induction)?;
                tp.inst_type(r, vec![(0, eff_ty)])
            };
            let all_t = apply_induction(&mut tp, l, lind, pred_t, p0, p_st);
            tp.forall_elim(l, all_t, vt)
        };
        let ps = {
            let pt_app = tp.arena_mut().mk_app(app_eq_goal, vt);
            let ht = mk_cons(tp.arena_mut(), eff_ty, vh, vt);
            let ex2_ht = {
                let ar = tp.arena_mut();
                let lhs = mk_append(ar, eff_ty, ht, ve_l2);
                { let eq_typed_654 = ar.mk_eq_typed(leff_ty, lhs, eff_list); mk_c_exists(ar, 2, leff_ty,eq_typed_654) }
            };
            let h_ex2 = tp.assume(ex2_ht);
            let eq_ht = {
                let ar = tp.arena_mut();
                { let append_655 = mk_append(ar, eff_ty, ht, ve_l2); ar.mk_eq_typed(leff_ty,append_655, eff_list) }
            };
            let ac = append_cons_step(&mut tp, nl, eff_ty, vh, vt, ve_l2);
            let cons_eq = { let sym_656 = tp.sym(ac); let assume_657 = tp.assume(eq_ht); tp.trans(sym_656,assume_657) };
            let parts = list_cons_inj_step(&mut tp, nl, eff_ty, cons_eq);
            let eq_tail = tp.conj_r(l, parts);
            let fls = tp.not_elim(l, app_cons_neq_nil, eq_tail);
            let goal_eq = { let eq_typed_658 = tp.arena_mut().mk_eq_typed(eff_ty, ve, eff_tm); tp.false_elim(l, fls,eq_typed_658) };
            let res = tp.exists_elim(l, h_ex2, 2, leff_ty, goal_eq);
            let p_ht = { let beta_659 = tp.beta(app_eq_goal, ht); let disch_660 = tp.disch(l, ex2_ht, res); tp.eq_mp_rev(beta_659,disch_660) };
            { let disch_661 = tp.disch(l, pt_app, p_ht); tp.forall_intro_many(l, &[(6, eff_ty), (7, leff_ty)],disch_661) }
        };
        let lind = {
            let r = ref_core_thm(core, &mut tp, nl.list_induction)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let all_l1 = apply_induction(&mut tp, l, lind, app_eq_goal, pz, ps);
        let imp_l1 = tp.forall_elim(l, all_l1, vl1);
        let ex2_l1 = {
            let ar = tp.arena_mut();
            let lhs = mk_append(ar, eff_ty, vl1, ve_l2);
            { let eq_typed_665 = ar.mk_eq_typed(leff_ty, lhs, eff_list); mk_c_exists(ar, 2, leff_ty,eq_typed_665) }
        };
        let ve_eq_eff = { let premise_667 = { let assume_666 = tp.assume(ex2_l1); tp.mp(l, imp_l1,assume_666) }; tp.exists_elim(l, ex_l1_l2, 1, leff_ty,premise_667) }; // {mem ve [eff_tm]} ⊢ ve = eff_tm

        // Transport `C_NO_HOLE_BLOB full_tm` along `ve = eff_tm` and `pay_eq`!
        let pay_c = tp.arena_mut().mk_const0(C_EFF_PAYLOAD);
        let nhb_c = tp.arena_mut().mk_const0(C_NO_HOLE_BLOB);
        let pay_ve_eq = { let app_eq_668 = tp.app_eq(pay_c, ve_eq_eff); tp.trans(app_eq_668, pay_eq) }; // payload ve = full_tm
        let nhb_ve = { let app_eq_669 = tp.app_eq(nhb_c, pay_ve_eq); tp.eq_mp_rev(app_eq_669, nhb_full) }; // {mem ve [eff_tm]} ⊢ C_NO_HOLE_BLOB (payload ve)
        let tag_c = tp.arena_mut().mk_const0(C_EFF_TAG);
        let u16_3 = mk_spec_u16(tp.arena_mut(), 3);
        let tag_eq_3 = { let app_670 = tp.arena_mut().mk_app(tag_c, ve); tp.arena_mut().mk_eq_typed(nat,app_670, u16_3) };
        let imp_inner = tp.disch(l, tag_eq_3, nhb_ve); // {mem ve [eff_tm]} ⊢ (tag ve = 3) ==> C_NO_HOLE_BLOB (payload ve)
        let imp_outer = tp.disch(l, mem_tm, imp_inner);
        let fa_ve = tp.forall_intro(l, 0, eff_ty, imp_outer);

        // Rewrite `C_NO_HOLE_REACHES_CORE [eff_tm]` back to `fa_ve`!
        let nhrc_unf = tp.unfold_const_app(d_nhrc, &[eff_list]);
        let elem_pred = {
            let ar = tp.arena_mut();
            let t3 = { let app_671 = ar.mk_app(tag_c, ve); ar.mk_eq_typed(nat,app_671, u16_3) };
            let nb = { let app_672 = ar.mk_app(pay_c, ve); ar.mk_app(nhb_c,app_672) };
            { let premise_674 = { let const0_673 = ar.mk_const0(C_SPEC_IMP); mk_app2(ar,const0_673, t3, nb) }; mk_lam(ar, 0, eff_ty,premise_674) }
        };
        let all_unf = tp.unfold_const_app(d_all, &[elem_pred, eff_list]);
        let elem_beta = tp.beta(elem_pred, ve);
        let e_in = { let premise_680 = { let premise_676 = { let refl_675 = tp.refl(tag_eq_3); tp.mk_comb(eq_imp,refl_675) }; let premise_679 = { let premise_678 = { let app_677 = tp.arena_mut().mk_app(pay_c, ve); tp.arena_mut().mk_app(nhb_c,app_677) }; tp.refl(premise_678) }; tp.mk_comb(premise_676,premise_679,
            ) }; tp.trans(
            elem_beta,premise_680,
        ) };
        let e_out = { let premise_682 = { let refl_681 = tp.refl(mem_tm); tp.mk_comb(eq_imp,refl_681) }; tp.mk_comb(premise_682, e_in) };
        let e_fa = { let abs_683 = tp.abs(0, eff_ty, e_out); tp.mk_comb(eq_fa_eff,abs_683) };
        let full_eq = tp.trans_chain(&[nhrc_unf, all_unf, e_fa]);
        let _ = tp.eq_mp_rev(full_eq, fa_ve);
        let _ = lapp_c;
        admit_tp_0x07(core, &tp, label)
    };

    let thm_holb = prove_positive_no_hole(core, b"HOLB", true, "no_hole_accepts_holb")?;
    let thm_chka = prove_positive_no_hole(core, b"CHKA", false, "no_hole_accepts_chka")?;

    // 3. NON-VACUITY DISPROOF: `⊢ ¬C_NO_HOLE_REACHES_CORE [EffCoreAdmit 0 (hdr8 ++ "HLD2")]`!
    let thm_rejects_hld2 = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(core, &mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let eff_ty = a.ty_app(TY_EFFECT, vec![]);
        let leff_ty = ty_list(&mut a, eff_ty);
        let nz = mk_nat_zero(&mut a);

        let hdr8_bs = [0u8; 8];
        let mut hld2_full_bs = Vec::with_capacity(12);
        hld2_full_bs.extend_from_slice(&hdr8_bs);
        hld2_full_bs.extend_from_slice(b"HLD2");

        let full_tm = mk_bytes_lit_hol(&mut a, &hld2_full_bs);
        let eff_tm = { let const0_684 = a.mk_const0(C_EFF_CORE_ADMIT); mk_app2(&mut a,const0_684, nz, full_tm) };
        let eff_list = { let nil_685 = mk_nil(&mut a, eff_ty); mk_cons(&mut a, eff_ty, eff_tm,nil_685) };

        let ve = a.mk_fvar(0, eff_ty);
        let vl1 = a.mk_fvar(1, leff_ty);
        let vl2 = a.mk_fvar(2, leff_ty);
        let vhdr = a.mk_fvar(3, bytes);
        let vbody = a.mk_fvar(4, bytes);
        let vrest = a.mk_fvar(5, bytes);

        let mut tp = TheoryProof::new(&mut a);
        let d_nhrc = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_NO_HOLE_REACHES_CORE)?)?;
        let d_nhb = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_NO_HOLE_BLOB)?)?;
        let d_all = {
            let r = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_SPEC_LIST_ALL)?)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let d_mem = {
            let r = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_SPEC_LIST_MEM)?)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let d_pref = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_SPEC_BPREFIX)?)?;
        let d_bnil = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BNIL)?)?;
        let d_bcons = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BCONS)?)?;
        let eq_fa_eff = {
            let r = ref_core_thm(core, &mut tp, br.spec_forall_eq)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let eq_ex_leff = {
            let r = ref_core_thm(core, &mut tp, br.spec_exists_eq)?;
            tp.inst_type(r, vec![(0, leff_ty)])
        };
        let eq_ex_bytes = {
            let r = ref_core_thm(core, &mut tp, br.spec_exists_eq)?;
            tp.inst_type(r, vec![(0, bytes)])
        };
        let eq_imp = ref_core_thm(core, &mut tp, br.spec_imp_eq)?;
        let eq_and = ref_core_thm(core, &mut tp, br.spec_and_eq)?;
        let eq_or = ref_core_thm(core, &mut tp, br.spec_or_eq)?;
        let eq_bapp = ref_core_thm(core, &mut tp, br.spec_bappend_eq)?;
        let eq_lapp = {
            let r = ref_core_thm(core, &mut tp, br.spec_list_append_eq)?;
            tp.inst_type(r, vec![(0, eff_ty)])
        };
        let eq_blen = ref_core_thm(core, &mut tp, br.spec_blen_eq)?;
        let proj = { let ref_core_thm_686 = ref_core_thm(core, &mut tp, eff_core_admit_proj)?; tp.forall_elim_many(l,ref_core_thm_686, &[nz, full_tm]) };
        let tag_eq = tp.conj_l(l, proj); // tag eff_tm = u16 3
        let pay_eq = tp.conj_r(l, proj); // payload eff_tm = full_tm

        // Assume `C_NO_HOLE_REACHES_CORE [eff_tm]` and derive `C_FALSE`!
        let nhrc_tm = { let const0_687 = tp.arena_mut().mk_const0(C_NO_HOLE_REACHES_CORE); tp.arena_mut().mk_app(const0_687, eff_list) };
        let h_nhrc = tp.assume(nhrc_tm);

        let tag_c = tp.arena_mut().mk_const0(C_EFF_TAG);
        let pay_c = tp.arena_mut().mk_const0(C_EFF_PAYLOAD);
        let nhb_c = tp.arena_mut().mk_const0(C_NO_HOLE_BLOB);
        let u16_3 = mk_spec_u16(tp.arena_mut(), 3);
        let mem_tm_ve = { let const_894 = tp.arena_mut().mk_const(C_SPEC_LIST_MEM, vec![eff_ty]); mk_app2(
            tp.arena_mut(),const_894,
            ve,
            eff_list,
        ) };
        let tag_eq_3_ve = { let app_688 = tp.arena_mut().mk_app(tag_c, ve); tp.arena_mut().mk_eq_typed(nat,app_688, u16_3) };
        let elem_pred = {
            let ar = tp.arena_mut();
            let nb = { let app_689 = ar.mk_app(pay_c, ve); ar.mk_app(nhb_c,app_689) };
            { let premise_691 = { let const0_690 = ar.mk_const0(C_SPEC_IMP); mk_app2(ar,const0_690, tag_eq_3_ve, nb) }; mk_lam(ar, 0, eff_ty,premise_691) }
        };
        let e_in = { let beta_692 = tp.beta(elem_pred, ve); let premise_698 = { let premise_694 = { let refl_693 = tp.refl(tag_eq_3_ve); tp.mk_comb(eq_imp,refl_693) }; let premise_697 = { let premise_696 = { let app_695 = tp.arena_mut().mk_app(pay_c, ve); tp.arena_mut().mk_app(nhb_c,app_695) }; tp.refl(premise_696) }; tp.mk_comb(premise_694,premise_697,
            ) }; tp.trans(beta_692,premise_698,
        ) };
        let e_out = { let premise_700 = { let refl_699 = tp.refl(mem_tm_ve); tp.mk_comb(eq_imp,refl_699) }; tp.mk_comb(premise_700, e_in) };
        let full_eq = { let premise_702 = &[
            tp.unfold_const_app(d_nhrc, &[eff_list]),
            tp.unfold_const_app(d_all, &[elem_pred, eff_list]),
            { let abs_701 = tp.abs(0, eff_ty, e_out); tp.mk_comb(eq_fa_eff,abs_701) },
        ]; tp.trans_chain(premise_702) };
        let fa_ve = tp.eq_mp(full_eq, h_nhrc);
        let at_eff = tp.forall_elim(l, fa_ve, eff_tm); // mem eff [eff] ==> (tag eff = 3) ==> C_NO_HOLE_BLOB (pay eff)

        // Prove `mem eff_tm [eff_tm]` (witness `l1 = NIL, l2 = NIL`):
        let nil_eff = mk_nil(tp.arena_mut(), eff_ty);
        let mem_eff_holds = {
            let mem_unf = tp.unfold_const_app(d_mem, &[eff_tm, eff_list]);
            let eq_leff = tp.arena_mut().mk_const(CONST_EQ, vec![leff_ty]);
            let e_l2 = mk_cons(tp.arena_mut(), eff_ty, eff_tm, vl2);
            let e_eq = { let forall_elim_many_703 = tp.forall_elim_many(l, eq_lapp, &[vl1, e_l2]); let refl_704 = tp.refl(eff_list); tp.app2_eq(eq_leff,forall_elim_many_703,refl_704) };
            let conv = { let premise_707 = { let premise_706 = { let abs_705 = tp.abs(2, leff_ty, e_eq); tp.mk_comb(eq_ex_leff,abs_705) }; tp.abs(1, leff_ty,premise_706) }; tp.mk_comb(eq_ex_leff,premise_707) };
            let wit = append_nil_step(&mut tp, nl, eff_ty, eff_list);
            let p2 = {
                let ar = tp.arena_mut();
                let lhs = { let cons_708 = mk_cons(ar, eff_ty, eff_tm, vl2); mk_append(ar, eff_ty, nil_eff,cons_708) };
                { let eq_typed_709 = ar.mk_eq_typed(leff_ty, lhs, eff_list); mk_lam(ar, 2, leff_ty,eq_typed_709) }
            };
            let ex2 = tp.exists_intro(l, leff_ty, p2, nil_eff, wit);
            let p1 = {
                let ar = tp.arena_mut();
                let lhs = { let cons_710 = mk_cons(ar, eff_ty, eff_tm, vl2); mk_append(ar, eff_ty, vl1,cons_710) };
                { let premise_712 = { let eq_typed_711 = ar.mk_eq_typed(leff_ty, lhs, eff_list); mk_c_exists(ar, 2, leff_ty,eq_typed_711) }; mk_lam(ar, 1, leff_ty,premise_712) }
            };
            let ex1 = tp.exists_intro(l, leff_ty, p1, nil_eff, ex2);
            { let trans_713 = tp.trans(mem_unf, conv); tp.eq_mp_rev(trans_713, ex1) }
        };
        let nhb_pay = tp.mp_many(l, at_eff, &[mem_eff_holds, tag_eq]);
        let nhb_full = { let app_eq_714 = tp.app_eq(nhb_c, pay_eq); tp.eq_mp(app_eq_714, nhb_pay) }; // C_NO_HOLE_BLOB full_tm

        // Unfold `C_NO_HOLE_BLOB full_tm` -> `∃hdr body. (LIST_LEN hdr = 8 ∧ full_norm = APPEND hdr body) ∧ (BPREFIX holb_m body ∨ BPREFIX chka_m body)`!
        let bapp_c = tp.arena_mut().mk_const0(C_SPEC_BAPPEND);
        let pref_c = tp.arena_mut().mk_const0(C_SPEC_BPREFIX);
        let blen_c = tp.arena_mut().mk_const0(C_SPEC_BLEN);
        let u16_8_tm = mk_spec_u16(tp.arena_mut(), 8);
        let holb_m = { let bytes_lit_hol_895 = mk_bytes_lit_hol(tp.arena_mut(), b"HO"); let bytes_lit_hol_896 = mk_bytes_lit_hol(tp.arena_mut(), b"LB"); mk_app2(
            tp.arena_mut(),
            bapp_c,bytes_lit_hol_895,bytes_lit_hol_896,
        ) };
        let chka_m = { let bytes_lit_hol_897 = mk_bytes_lit_hol(tp.arena_mut(), b"CH"); let bytes_lit_hol_898 = mk_bytes_lit_hol(tp.arena_mut(), b"KA"); mk_app2(
            tp.arena_mut(),
            bapp_c,bytes_lit_hol_897,bytes_lit_hol_898,
        ) };
        let nhb_unf = tp.unfold_const_app(d_nhb, &[full_tm]);
        let eq_nhb_body = {
            let e_len = { let app_715 = tp.arena_mut().mk_app(blen_c, vhdr); tp.arena_mut().mk_eq_typed(nat,app_715, u16_8_tm) };
            let e_app = { let app2_716 = mk_app2(tp.arena_mut(), bapp_c, vhdr, vbody); tp.arena_mut().mk_eq_typed(bytes, full_tm,app2_716) };
            let c1 = { let premise_718 = { let refl_717 = tp.refl(e_len); tp.mk_comb(eq_and,refl_717) }; let refl_719 = tp.refl(e_app); tp.mk_comb(premise_718,refl_719) };
            let p1 = mk_app2(tp.arena_mut(), pref_c, holb_m, vbody);
            let p2 = mk_app2(tp.arena_mut(), pref_c, chka_m, vbody);
            let c2 = { let premise_721 = { let refl_720 = tp.refl(p1); tp.mk_comb(eq_or,refl_720) }; let refl_722 = tp.refl(p2); tp.mk_comb(premise_721,refl_722) };
            let c12 = { let comb_723 = tp.mk_comb(eq_and, c1); tp.mk_comb(comb_723, c2) };
            let ex_b = { let abs_724 = tp.abs(4, bytes, c12); tp.mk_comb(eq_ex_bytes,abs_724) };
            { let abs_725 = tp.abs(3, bytes, ex_b); tp.mk_comb(eq_ex_bytes,abs_725) }
        };
        let ex_hdr = { let trans_726 = tp.trans(nhb_unf, eq_nhb_body); tp.eq_mp(trans_726, nhb_full) };

        // Destruct `hdr` and `body`:
        let hyp_hb = {
            let ar = tp.arena_mut();
            let e_len = { let app_727 = ar.mk_app(blen_c, vhdr); ar.mk_eq_typed(nat,app_727, u16_8_tm) };
            let e_app = { let app2_728 = mk_app2(ar, bapp_c, vhdr, vbody); ar.mk_eq_typed(bytes, full_tm,app2_728) };
            let p1 = mk_app2(ar, pref_c, holb_m, vbody);
            let p2 = mk_app2(ar, pref_c, chka_m, vbody);
            { let c_and_729 = mk_c_and(ar, e_len, e_app); let c_or_730 = mk_c_or(ar, p1, p2); mk_c_and(ar,c_and_729,c_or_730) }
        };
        let h_hb = tp.assume(hyp_hb);
        let h_len_spec = { let conj_l_731 = tp.conj_l(l, h_hb); tp.conj_l(l,conj_l_731) }; // BLEN vhdr = u16 8
        let h_app_spec = { let conj_l_732 = tp.conj_l(l, h_hb); tp.conj_r(l,conj_l_732) }; // full_tm = BAPPEND vhdr vbody
        let h_or = tp.conj_r(l, h_hb); // BPREFIX holb_m vbody ∨ BPREFIX chka_m vbody

        // Normalize `h_len_spec` -> `LIST_LEN vhdr = 8` and `h_app_spec` -> `APPEND vhdr vbody = full_norm`:
        let u16_8_lit = eval_spec_u16(core, &mut tp, prov, br, 8)?;
        let h_len = { let premise_734 = &[{ let forall_elim_733 = tp.forall_elim(l, eq_blen, vhdr); tp.sym(forall_elim_733) }, h_len_spec, u16_8_lit]; tp.trans_chain(premise_734) };

        let norm_bytes_lit = |tp: &mut TheoryProof<'_>, bs: &[u8]| -> Step {
            let mut cur = d_bnil;
            for &b in bs.iter().rev() {
                let bt = mk_byte_lit(tp.arena_mut(), b);
                cur = normalize_bcons(tp, d_bcons, bt, cur);
            }
            cur
        };
        let full_norm_eq = norm_bytes_lit(&mut tp, &hld2_full_bs);
        let h_app = { let premise_738 = &[
            { let forall_elim_many_737 = tp.forall_elim_many(l, eq_bapp, &[vhdr, vbody]); tp.sym(forall_elim_many_737) },
            tp.sym(h_app_spec),
            full_norm_eq,
        ]; tp.trans_chain(premise_738) }; // APPEND vhdr vbody = CONS 0 (CONS 0 ... (CONS 'H' (CONS 'L' (CONS 'D' (CONS '2' NIL)))))

        // Helper lemma: `∀xs. (LIST_LEN xs = SUC k) ==> ∃h t. xs = CONS h t ∧ LIST_LEN t = k`
        // Let's prove `list_cases` once inline: `∀xs. xs = NIL ∨ ∃h t. xs = CONS h t`!
        let list_cases_byte = {
            let vxs = tp.arena_mut().mk_fvar(10, bytes);
            let vh0 = tp.arena_mut().mk_fvar(11, byte);
            let vt0 = tp.arena_mut().mk_fvar(12, bytes);
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let pred = {
                let ar = tp.arena_mut();
                let is_nil = ar.mk_eq_typed(bytes, vxs, nil_b);
                let is_cons = { let premise_741 = { let premise_740 = { let cons_739 = mk_cons(ar, byte, vh0, vt0); ar.mk_eq_typed(bytes, vxs,cons_739) }; mk_c_exists(ar, 12, bytes,premise_740) }; mk_c_exists(
                    ar,
                    11,
                    byte,premise_741,
                ) };
                { let c_or_742 = mk_c_or(ar, is_nil, is_cons); mk_lam(ar, 10, bytes,c_or_742) }
            };
            let p0 = {
                let is_cons_0 = {
                    let ar = tp.arena_mut();
                    { let premise_745 = { let premise_744 = { let cons_743 = mk_cons(ar, byte, vh0, vt0); ar.mk_eq_typed(bytes, nil_b,cons_743) }; mk_c_exists(ar, 12, bytes,premise_744) }; mk_c_exists(
                        ar,
                        11,
                        byte,premise_745,
                    ) }
                };
                { let beta_746 = tp.beta(pred, nil_b); let premise_748 = { let refl_747 = tp.refl(nil_b); tp.or_intro_l(l,refl_747, is_cons_0) }; tp.eq_mp_rev(beta_746,premise_748) }
            };
            let ps = {
                let head = tp.arena_mut().mk_fvar(13, byte);
                let tail = tp.arena_mut().mk_fvar(14, bytes);
                let pt = tp.arena_mut().mk_app(pred, tail);
                let ht = mk_cons(tp.arena_mut(), byte, head, tail);
                let is_nil_ht = tp.arena_mut().mk_eq_typed(bytes, ht, nil_b);
                let ex_t = {
                    let ar = tp.arena_mut();
                    let p = { let premise_750 = { let cons_749 = mk_cons(ar, byte, head, vt0); ar.mk_eq_typed(bytes, ht,cons_749) }; mk_lam(ar, 12, bytes,premise_750) };
                    { let refl_751 = tp.refl(ht); tp.exists_intro(l, bytes, p, tail,refl_751) }
                };
                let ex_h = {
                    let ar = tp.arena_mut();
                    let p = { let premise_754 = { let premise_753 = { let cons_752 = mk_cons(ar, byte, vh0, vt0); ar.mk_eq_typed(bytes, ht,cons_752) }; mk_c_exists(ar, 12, bytes,premise_753) }; mk_lam(
                        ar,
                        11,
                        byte,premise_754,
                    ) };
                    tp.exists_intro(l, byte, p, head, ex_t)
                };
                let p_ht = { let beta_755 = tp.beta(pred, ht); let or_intro_r_756 = tp.or_intro_r(l, is_nil_ht, ex_h); tp.eq_mp_rev(beta_755,or_intro_r_756) };
                { let disch_757 = tp.disch(l, pt, p_ht); tp.forall_intro_many(l, &[(13, byte), (14, bytes)],disch_757) }
            };
            let lind = {
                let r = ref_core_thm(core, &mut tp, nl.list_induction)?;
                tp.inst_type(r, vec![(0, byte)])
            };
            apply_induction(&mut tp, l, lind, pred, p0, ps)
        };

        // Helper: given `h_len_cur : LIST_LEN cur_xs = mk_nat_lit rem` and
        // `h_app_cur : APPEND cur_xs vbody = expected_norm_list`, peel off 8 elements recursively
        // to prove `vbody = hld2_norm` (and derive `C_FALSE` inside the existentials)!
        let len_nil_b = {
            let r = ref_core_thm(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let len_cons_b = {
            let r = ref_core_thm(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let sinj = ref_core_thm(core, &mut tp, nl.nat_suc_inj)?;
        let snz = ref_core_thm(core, &mut tp, nl.nat_suc_neq_zero)?;

        // Prove `∀n xs. (LIST_LEN xs = n) ==> (∀tail. APPEND xs vbody = tail ==> ...)`
        // Even cleaner: write a small recursive Rust closure `peel_8(rem, cur_xs, h_len, h_app, next_fv) -> Step (C_FALSE)`!
        let prove_body_eq_hld2_contradicts = |tp: &mut TheoryProof<'_>, eq_body_hld2: Step| -> Result<Step, String> {
            // `eq_body_hld2 : vbody = CONS 'H' (CONS 'L' (CONS 'D' (CONS '2' NIL)))`
            // Refute BOTH branches of `h_or : BPREFIX holb_m vbody ∨ BPREFIX chka_m vbody`!
            let refute_prefix = |tp: &mut TheoryProof<'_>,
                                 p1_bs: &[u8; 2],
                                 p2_bs: &[u8; 2],
                                 magic_tm: TermId,
                                 diff_idx: usize,
                                 m_byte: u8,
                                 h_byte: u8|
             -> Result<Step, String> {
                let pref_tm = mk_app2(tp.arena_mut(), pref_c, magic_tm, vbody);
                let h_pref = tp.assume(pref_tm);
                let pref_unf = tp.unfold_const_app(d_pref, &[magic_tm, vbody]);
                let pref_pred = {
                    let ar = tp.arena_mut();
                    let lhs = mk_app2(ar, bapp_c, magic_tm, vrest);
                    { let eq_typed_759 = ar.mk_eq_typed(bytes, lhs, vbody); mk_lam(ar, 5, bytes,eq_typed_759) }
                };
                let ex_rest = { let premise_762 = { let premise_761 = { let refl_760 = tp.refl(pref_pred); tp.mk_comb(eq_ex_bytes,refl_760) }; tp.trans(pref_unf,premise_761) }; tp.eq_mp(premise_762,
                    h_pref,
                ) };
                let eq_r_tm = { let app2_763 = mk_app2(tp.arena_mut(), bapp_c, magic_tm, vrest); tp.arena_mut().mk_eq_typed(
                    bytes,app2_763,
                    vbody,
                ) };
                let h_r = tp.assume(eq_r_tm);
                // Normalize `BAPPEND (BAPPEND p1 p2) vrest` to `CONS m0 (CONS m1 (CONS m2 (CONS m3 (APPEND NIL vrest))))`:
                let eval_bapp2 = |tp: &mut TheoryProof<'_>| -> Step {
                    let s1 = { let premise_764 = &[mk_bytes_lit_hol(tp.arena_mut(), p1_bs), mk_bytes_lit_hol(tp.arena_mut(), p2_bs)]; tp.forall_elim_many(
                        l,
                        eq_bapp,premise_764,
                    ) };
                    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
                    let s2 = { let norm_bytes_lit_765 = norm_bytes_lit(tp, p1_bs); let norm_bytes_lit_766 = norm_bytes_lit(tp, p2_bs); tp.app2_eq(app_c,norm_bytes_lit_765,norm_bytes_lit_766) };
                    let b0 = mk_byte_lit(tp.arena_mut(), p1_bs[0]);
                    let b1 = mk_byte_lit(tp.arena_mut(), p1_bs[1]);
                    let b2 = mk_byte_lit(tp.arena_mut(), p2_bs[0]);
                    let b3 = mk_byte_lit(tp.arena_mut(), p2_bs[1]);
                    let nil_b = mk_nil(tp.arena_mut(), byte);
                    let p2_norm = { let cons_899 = mk_cons(tp.arena_mut(), byte, b3, nil_b); mk_cons(tp.arena_mut(), byte, b2,cons_899) };
                    let c1 = mk_cons(tp.arena_mut(), byte, b1, nil_b);
                    let r0 = append_nil_step(tp, nl, byte, p2_norm);
                    let cons_c = tp.arena_mut().mk_const(C_LIST_CONS, vec![byte]);
                    let r1 = { let append_cons_step_767 = append_cons_step(tp, nl, byte, b1, nil_b, p2_norm); let premise_769 = { let refl_768 = tp.refl(b1); tp.app2_eq(cons_c,refl_768, r0) }; tp.trans(append_cons_step_767,premise_769) };
                    let r2 = { let append_cons_step_770 = append_cons_step(tp, nl, byte, b0, c1, p2_norm); let premise_772 = { let refl_771 = tp.refl(b0); tp.app2_eq(cons_c,refl_771, r1) }; tp.trans(append_cons_step_770,premise_772) };
                    tp.trans_chain(&[s1, s2, r2]) // magic_tm = CONS b0 (CONS b1 (CONS b2 (CONS b3 NIL)))
                };
                let m_norm = eval_bapp2(tp);
                let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
                let e_lhs1 = tp.forall_elim_many(l, eq_bapp, &[magic_tm, vrest]);
                let e_lhs2 = { let refl_773 = tp.refl(vrest); tp.app2_eq(app_c, m_norm,refl_773) };
                let b0 = mk_byte_lit(tp.arena_mut(), p1_bs[0]);
                let b1 = mk_byte_lit(tp.arena_mut(), p1_bs[1]);
                let b2 = mk_byte_lit(tp.arena_mut(), p2_bs[0]);
                let b3 = mk_byte_lit(tp.arena_mut(), p2_bs[1]);
                let nil_b = mk_nil(tp.arena_mut(), byte);
                let t3 = mk_cons(tp.arena_mut(), byte, b3, nil_b);
                let t2 = mk_cons(tp.arena_mut(), byte, b2, t3);
                let t1 = mk_cons(tp.arena_mut(), byte, b1, t2);
                let cons_c = tp.arena_mut().mk_const(C_LIST_CONS, vec![byte]);
                // Peel 2 `APPEND` cons steps (enough for diff_idx 0 or 1!):
                let a0 = append_cons_step(tp, nl, byte, b0, t1, vrest);
                let a1 = append_cons_step(tp, nl, byte, b1, t2, vrest);
                let e_lhs = { let premise_775 = &[e_lhs1, e_lhs2, a0, { let refl_774 = tp.refl(b0); tp.app2_eq(cons_c,refl_774, a1) }]; tp.trans_chain(premise_775) };
                // Combine with `h_r` and `eq_body_hld2`:
                let mut cur_eq = { let premise_776 = &[tp.sym(e_lhs), h_r, eq_body_hld2]; tp.trans_chain(premise_776) };
                for _ in 0..diff_idx {
                    let parts = list_cons_inj_step(tp, nl, byte, cur_eq);
                    let tl = tp.conj_r(l, parts);
                    cur_eq = tl;
                }
                let parts = list_cons_inj_step(tp, nl, byte, cur_eq);
                let hd_eq = tp.conj_l(l, parts);
                let neq_b = prove_byte_lit_neq(core, tp, prov, m_byte, h_byte)?;
                let fls = tp.not_elim(l, neq_b, hd_eq);
                let elim = tp.exists_elim(l, ex_rest, 5, bytes, fls);
                Ok(tp.disch(l, pref_tm, elim))
            };
            // HOLB vs HLD2 differs at index 1 ('O' vs 'L'); CHKA vs HLD2 differs at index 0 ('C' vs 'H')!
            let c1 = refute_prefix(tp, b"HO", b"LB", holb_m, 1, b'O', b'L')?;
            let c2 = refute_prefix(tp, b"CH", b"KA", chka_m, 0, b'C', b'H')?;
            Ok(tp.or_elim(l, h_or, c1, c2))
        };

        struct HeaderRules<'a> {
            nl: &'a NatListHashes,
            list_cases_byte: Step,
            len_nil_b: Step,
            len_cons_b: Step,
            sinj: Step,
            snz: Step,
            finish: &'a dyn Fn(&mut TheoryProof<'_>, Step) -> Result<Step, String>,
        }

        fn peel_hdr(
            rem: usize,
            cur_xs: TermId,
            h_len: Step,
            h_app: Step,
            next_fv: u32,
            tp: &mut TheoryProof<'_>,
            rules: &HeaderRules<'_>,
        ) -> Result<Step, String> {
            let HeaderRules {nl, list_cases_byte, len_nil_b, len_cons_b, sinj, snz, finish} = *rules;
            let l = &nl.logic;
            let byte = ty_byte(tp.arena_mut());
            let bytes = ty_bytes_v2(tp.arena_mut());
            let nat = ty_nat(tp.arena_mut());
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

            let vh = tp.arena_mut().mk_fvar(next_fv, byte);
            let vt = tp.arena_mut().mk_fvar(next_fv + 1, bytes);
            let cases = tp.forall_elim(l, list_cases_byte, cur_xs);
            let is_nil = tp.arena_mut().mk_eq_typed(bytes, cur_xs, nil_b);
            let is_cons = {
                let ar = tp.arena_mut();
                { let premise_779 = { let premise_778 = { let cons_777 = mk_cons(ar, byte, vh, vt); ar.mk_eq_typed(bytes, cur_xs,cons_777) }; mk_c_exists(
                        ar,
                        next_fv + 1,
                        bytes,premise_778,
                    ) }; mk_c_exists(
                    ar,
                    next_fv,
                    byte,premise_779,
                ) }
            };
            // Match exact fvar ids of `list_cases_byte` (`11, 12`) vs our `exists_elim`:
            // Actually `exists_elim` works with ANY fresh var id (`next_fv`, `next_fv + 1`)!
            let _ = is_cons;
            // Read the exact `or` branches from `cases.concl`:
            let (nil_br, cons_br) = match tp.arena_mut().terms.get(cases.concl).expect("interned term").clone() {
                TermKind::App(f, r) => match tp.arena_mut().terms.get(f).expect("interned term").clone() {
                    TermKind::App(_, l_br) => (l_br, r),
                    _ => return Err("expected OR in list_cases".into()),
                },
                _ => return Err("expected OR in list_cases".into()),
            };

            if rem == 0 {
                // `rem == 0`: `cur_xs = NIL` gives `vbody = expected_hld2` -> contradiction!
                // `cur_xs = CONS h t` gives `SUC (LEN t) = 0`, contradicting `nat_suc_neq_zero`!
                let c_nil = {
                    let h_n = tp.assume(nil_br); // cur_xs = NIL
                    let vbody = tp.arena_mut().mk_fvar(4, bytes);
                    let an = append_nil_step(tp, nl, byte, vbody); // APPEND NIL vbody = vbody
                    let e_app = { let premise_782 = &[
                        tp.sym(an),
                        { let premise_781 = { let refl_780 = tp.refl(vbody); tp.app2_eq(app_c, h_n,refl_780) }; tp.sym(premise_781) },
                        h_app,
                    ]; tp.trans_chain(premise_782) }; // vbody = HLD2_norm
                    let fls = finish(tp, e_app)?;
                    tp.disch(l, nil_br, fls)
                };
                let c_cons = {
                    let h_ex_h = tp.assume(cons_br);
                    let ex_t = {
                        let ar = tp.arena_mut();
                        { let premise_784 = { let cons_783 = mk_cons(ar, byte, vh, vt); ar.mk_eq_typed(bytes, cur_xs,cons_783) }; mk_c_exists(
                            ar,
                            next_fv + 1,
                            bytes,premise_784,
                        ) }
                    };
                    let h_ex_t = tp.assume(ex_t);
                    let eq_ht = { let cons_785 = mk_cons(tp.arena_mut(), byte, vh, vt); tp.arena_mut().mk_eq_typed(bytes, cur_xs,cons_785) };
                    let h_eq = tp.assume(eq_ht);
                    let lc = tp.inst_term(len_cons_b, vec![(0, byte, vh), (1, bytes, vt)]);
                    let suc_eq_0 = { let premise_787 = &[
                        tp.sym(lc),
                        { let app_eq_786 = tp.app_eq(len_c, h_eq); tp.sym(app_eq_786) },
                        h_len,
                    ]; tp.trans_chain(premise_787) }; // SUC (LEN vt) = ZERO
                    let lt = tp.arena_mut().mk_app(len_c, vt);
                    let fls = { let forall_elim_788 = tp.inst_term(snz, vec![(0, nat, lt)]); tp.not_elim(l,forall_elim_788, suc_eq_0) };
                    let e2 = tp.exists_elim(l, h_ex_t, next_fv + 1, bytes, fls);
                    let e1 = tp.exists_elim(l, h_ex_h, next_fv, byte, e2);
                    tp.disch(l, cons_br, e1)
                };
                let _ = is_nil;
                Ok(tp.or_elim(l, cases, c_nil, c_cons))
            } else {
                // `rem > 0`: `cur_xs = NIL` gives `0 = SUC (rem-1)`, contradiction!
                // `cur_xs = CONS h t` peels 1 `SUC` from `h_len` and 1 `CONS` from `h_app`!
                let c_nil = {
                    let h_n = tp.assume(nil_br);
                    let z_eq_s = { let premise_790 = &[
                        tp.sym(len_nil_b),
                        { let app_eq_789 = tp.app_eq(len_c, h_n); tp.sym(app_eq_789) },
                        h_len,
                    ]; tp.trans_chain(premise_790) }; // ZERO = SUC (rem - 1)
                    let rm1 = mk_nat_lit(tp.arena_mut(), (rem - 1) as u32);
                    let fls = { let forall_elim_791 = tp.inst_term(snz, vec![(0, nat, rm1)]); let sym_792 = tp.sym(z_eq_s); tp.not_elim(l,forall_elim_791,sym_792) };
                    tp.disch(l, nil_br, fls)
                };
                let c_cons = {
                    let h_ex_h = tp.assume(cons_br);
                    let ex_t = {
                        let ar = tp.arena_mut();
                        { let premise_794 = { let cons_793 = mk_cons(ar, byte, vh, vt); ar.mk_eq_typed(bytes, cur_xs,cons_793) }; mk_c_exists(
                            ar,
                            next_fv + 1,
                            bytes,premise_794,
                        ) }
                    };
                    let h_ex_t = tp.assume(ex_t);
                    let eq_ht = { let cons_795 = mk_cons(tp.arena_mut(), byte, vh, vt); tp.arena_mut().mk_eq_typed(bytes, cur_xs,cons_795) };
                    let h_eq = tp.assume(eq_ht);
                    let lc = tp.inst_term(len_cons_b, vec![(0, byte, vh), (1, bytes, vt)]);
                    let suc_eq = { let premise_797 = &[
                        tp.sym(lc),
                        { let app_eq_796 = tp.app_eq(len_c, h_eq); tp.sym(app_eq_796) },
                        h_len,
                    ]; tp.trans_chain(premise_797) }; // SUC (LEN vt) = SUC (rem - 1)
                    let lt = tp.arena_mut().mk_app(len_c, vt);
                    let rm1 = mk_nat_lit(tp.arena_mut(), (rem - 1) as u32);
                    let next_len = { let forall_elim_many_798 = tp.inst_term(sinj, vec![(0, nat, lt), (1, nat, rm1)]); tp.mp(l,forall_elim_many_798, suc_eq) };
                    let vbody = tp.arena_mut().mk_fvar(4, bytes);
                    let ac = append_cons_step(tp, nl, byte, vh, vt, vbody);
                    let cons_eq = { let premise_801 = &[
                        tp.sym(ac),
                        { let premise_800 = { let refl_799 = tp.refl(vbody); tp.app2_eq(app_c, h_eq,refl_799) }; tp.sym(premise_800) },
                        h_app,
                    ]; tp.trans_chain(premise_801) };
                    let parts = list_cons_inj_step(tp, nl, byte, cons_eq);
                    let next_app = tp.conj_r(l, parts);
                    let fls = peel_hdr(
                        rem - 1,
                        vt,
                        next_len,
                        next_app,
                        next_fv + 2,
                        tp,
                        rules,
                    )?;
                    let e2 = tp.exists_elim(l, h_ex_t, next_fv + 1, bytes, fls);
                    let e1 = tp.exists_elim(l, h_ex_h, next_fv, byte, e2);
                    tp.disch(l, cons_br, e1)
                };
                let _ = nat;
                Ok(tp.or_elim(l, cases, c_nil, c_cons))
            }
        }

        let fls_inner = peel_hdr(
            8,
            vhdr,
            h_len,
            h_app,
            20,
            &mut tp,
            &HeaderRules {
                nl, list_cases_byte, len_nil_b, len_cons_b, sinj, snz,
                finish: &prove_body_eq_hld2_contradicts,
            },
        )?;
        let ex_body_tm = {
            let ar = tp.arena_mut();
            let e_len = { let app_802 = ar.mk_app(blen_c, vhdr); ar.mk_eq_typed(nat,app_802, u16_8_tm) };
            let e_app = { let app2_803 = mk_app2(ar, bapp_c, vhdr, vbody); ar.mk_eq_typed(bytes, full_tm,app2_803) };
            let p1 = mk_app2(ar, pref_c, holb_m, vbody);
            let p2 = mk_app2(ar, pref_c, chka_m, vbody);
            { let premise_806 = { let c_and_804 = mk_c_and(ar, e_len, e_app); let c_or_805 = mk_c_or(ar, p1, p2); mk_c_and(ar,c_and_804,c_or_805) }; mk_c_exists(
                ar,
                4,
                bytes,premise_806,
            ) }
        };
        let fls_b = { let assume_807 = tp.assume(ex_body_tm); tp.exists_elim(l,assume_807, 4, bytes, fls_inner) };
        let fls_all = tp.exists_elim(l, ex_hdr, 3, bytes, fls_b);
        let _ = tp.not_intro(l, nhrc_tm, fls_all);
        admit_tp_0x07(core, &tp, "no_hole_rejects_hld2")?
    };

    Ok((thm_holb, thm_chka, thm_rejects_hld2))
}

/// Non-vacuity disproof over REAL `C_PROV_HOLW_V2` (`0x3010_0000`):
/// proves `⊢ ¬C_PROV_HOLW_V2 (b"BAD")` (any 3-byte malformed non-`HOLB` blob cannot
/// equal `ENCODE_PKG sig ctx cl`, which begins with a 4-byte `ENC_LE32` header!).
fn prove_prov_holw_rejects_malformed(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_core_sigs_into(core, &mut a);

    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let htm = a.ty_app(archive_theories::prov_holw_v2::TY_HTM, vec![]);
    let lhtm = ty_list(&mut a, htm);
    let nat = ty_nat(&mut a);
    let hty = a.ty_app(archive_theories::prov_holw_v2::TY_HTY, vec![]);
    let tyc_e = ty_pair(&mut a, nat, nat);
    let ltyc = ty_list(&mut a, tyc_e);
    let ar_ty = ty_pair(&mut a, nat, hty);
    let const_e = ty_pair(&mut a, nat, ar_ty);
    let lconst = ty_list(&mut a, const_e);
    let sig = ty_pair(&mut a, ltyc, lconst);

    let bad_pkg = mk_bytes_lit_hol(&mut a, b"BAD");
    let prov_bad = mk_prov_holw_v2(&mut a, bad_pkg);

    let vsig = a.mk_fvar(1, sig);
    let vctx = a.mk_fvar(2, lhtm);
    let vcl = a.mk_fvar(3, htm);
    let vsig2 = a.mk_fvar(4, sig);

    let mut tp = TheoryProof::new(&mut a);
    let prov_unf = ref_core_thm(core, &mut tp, prov.prov_holw_unfold)?;
    let d_enc_pkg = ref_core_thm(
        core,
        &mut tp,
        find_def_thm_in_core(core, archive_theories::prov_holw_v2::C_ENCODE_PKG)?,
    )?;
    let d_enc_le32 = ref_core_thm(
        core,
        &mut tp,
        find_def_thm_in_core(core, archive_theories::prov_holw_v2::C_ENC_LE32)?,
    )?;
    let d_bnil = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BNIL)?)?;
    let d_bcons = ref_core_thm(core, &mut tp, find_def_thm_in_core(core, C_BCONS)?)?;

    // Assume `C_PROV_HOLW_V2 bad_pkg`:
    let h_prov = tp.assume(prov_bad);
    let unf_i = tp.inst_term(prov_unf, vec![(0, bytes, bad_pkg)]);
    let ex1 = tp.eq_mp(unf_i, h_prov); // ∃sig ctx cl sig2. ENCODE_PKG sig ctx cl = bad_pkg ∧ ...

    // Extract bodies of the 4 nested existentials directly from `ex1.concl`:
    let dest_ex_body = |ar: &HolArena, ex_tm: TermId| -> Result<TermId, String> {
        if let TermKind::App(_, lam) = ar.terms.get(ex_tm).expect("interned term") {
            if let TermKind::Abs(_, body) = ar.terms.get(*lam).expect("interned term") {
                return Ok(*body);
            }
        }
        Err("expected EXISTS in prov_holw_unfold".into())
    };
    let inst_bvar0 = |ar: &mut HolArena, ex_tm: TermId, fv: TermId| -> Result<TermId, String> {
        let body = dest_ex_body(ar, ex_tm)?;
        Ok(archive_theories::logic::instantiate_bvar(ar, body, 0, fv))
    };
    let e2_tm = inst_bvar0(tp.arena_mut(), ex1.concl, vsig)?;
    let e3_tm = inst_bvar0(tp.arena_mut(), e2_tm, vctx)?;
    let e4_tm = inst_bvar0(tp.arena_mut(), e3_tm, vcl)?;
    let inner_tm = inst_bvar0(tp.arena_mut(), e4_tm, vsig2)?;

    let h_inner = tp.assume(inner_tm);
    let h_enc_eq = tp.conj_l(l, h_inner); // ENCODE_PKG vsig vctx vcl = bad_pkg

    // Unfold `ENCODE_PKG vsig vctx vcl` -> `APPEND (APPEND (ENC_LE32 n) rest1) rest2`!
    let enc_unf = tp.unfold_const_app(d_enc_pkg, &[vsig, vctx, vcl]);
    let (p_tyc, rest2) = match tp.arena_mut().terms.get(enc_unf.concl).expect("interned term").clone() {
        TermKind::App(_, rhs) => match tp.arena_mut().terms.get(rhs).expect("interned term").clone() {
            TermKind::App(f1, r2) => match tp.arena_mut().terms.get(f1).expect("interned term").clone() {
                TermKind::App(_, p1) => (p1, r2),
                _ => return Err("expected APPEND in ENCODE_PKG".into()),
            },
            _ => return Err("expected APPEND in ENCODE_PKG".into()),
        },
        _ => return Err("expected eq in enc_unf".into()),
    };
    let (enc_le32_n, rest1) = match tp.arena_mut().terms.get(p_tyc).expect("interned term").clone() {
        TermKind::App(f1, r1) => match tp.arena_mut().terms.get(f1).expect("interned term").clone() {
            TermKind::App(_, le32_app) => (le32_app, r1),
            _ => return Err("expected APPEND in p_tyc".into()),
        },
        _ => return Err("expected APPEND in p_tyc".into()),
    };
    let n_arg = match tp.arena_mut().terms.get(enc_le32_n).expect("interned term").clone() {
        TermKind::App(_, arg) => arg,
        _ => return Err("expected ENC_LE32 app".into()),
    };
    // Unfold `ENC_LE32 n_arg` = `BCONS b0 (BCONS b1 (BCONS b2 (BCONS b3 BNIL)))`!
    let le32_unf = tp.unfold_const_app(d_enc_le32, &[n_arg]);
    // Extract b0, b1, b2, b3 and rewrite `BCONS` -> `CONS`, `BNIL` -> `NIL`:
    let dest_bcons = |ar: &HolArena, t: TermId| -> Result<(TermId, TermId), String> {
        if let TermKind::App(f, tl) = ar.terms.get(t).expect("interned term") {
            if let TermKind::App(_, hd) = ar.terms.get(*f).expect("interned term") {
                return Ok((*hd, *tl));
            }
        }
        Err("expected BCONS".into())
    };
    let le32_rhs = match tp.arena_mut().terms.get(le32_unf.concl).expect("interned term").clone() {
        TermKind::App(_, r) => r,
        _ => return Err("expected eq".into()),
    };
    let (b0, t1) = dest_bcons(tp.arena_mut(), le32_rhs)?;
    let (b1, t2) = dest_bcons(tp.arena_mut(), t1)?;
    let (b2, t3) = dest_bcons(tp.arena_mut(), t2)?;
    let (b3, _) = dest_bcons(tp.arena_mut(), t3)?;

    let e_c3 = normalize_bcons(&mut tp, d_bcons, b3, d_bnil);
    let e_c2 = normalize_bcons(&mut tp, d_bcons, b2, e_c3);
    let e_c1 = normalize_bcons(&mut tp, d_bcons, b1, e_c2);
    let e_c0 = normalize_bcons(&mut tp, d_bcons, b0, e_c1);
    let le32_norm = tp.trans(le32_unf, e_c0); // ENC_LE32 n = CONS b0 (CONS b1 (CONS b2 (CONS b3 NIL)))

    let nil_b = mk_nil(tp.arena_mut(), byte);
    let c3 = mk_cons(tp.arena_mut(), byte, b3, nil_b);
    let c2 = mk_cons(tp.arena_mut(), byte, b2, c3);
    let c1 = mk_cons(tp.arena_mut(), byte, b1, c2);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    let cons_c = tp.arena_mut().mk_const(C_LIST_CONS, vec![byte]);

    // Reduce `APPEND (CONS b0 (CONS b1 (CONS b2 (CONS b3 NIL)))) rest1` -> 4 CONS wrappers!
    let a1_3 = append_cons_step(&mut tp, nl, byte, b3, nil_b, rest1);
    let a1_2 = { let append_cons_step_816 = append_cons_step(&mut tp, nl, byte, b2, c3, rest1); let premise_818 = { let refl_817 = tp.refl(b2); tp.app2_eq(cons_c,refl_817, a1_3) }; tp.trans(append_cons_step_816,premise_818,
    ) };
    let a1_1 = { let append_cons_step_819 = append_cons_step(&mut tp, nl, byte, b1, c2, rest1); let premise_821 = { let refl_820 = tp.refl(b1); tp.app2_eq(cons_c,refl_820, a1_2) }; tp.trans(append_cons_step_819,premise_821,
    ) };
    let a1_0 = { let append_cons_step_822 = append_cons_step(&mut tp, nl, byte, b0, c1, rest1); let premise_824 = { let refl_823 = tp.refl(b0); tp.app2_eq(cons_c,refl_823, a1_1) }; tp.trans(append_cons_step_822,premise_824,
    ) };
    let p_tyc_norm = { let premise_826 = { let refl_825 = tp.refl(rest1); tp.app2_eq(app_c, le32_norm,refl_825) }; tp.trans(premise_826, a1_0) };

    // Reduce outer `APPEND p_tyc rest2` -> 4 CONS wrappers!
    let r_n = mk_append(tp.arena_mut(), byte, nil_b, rest1);
    let d3 = mk_cons(tp.arena_mut(), byte, b3, r_n);
    let d2 = mk_cons(tp.arena_mut(), byte, b2, d3);
    let d1 = mk_cons(tp.arena_mut(), byte, b1, d2);
    let a2_3 = append_cons_step(&mut tp, nl, byte, b3, r_n, rest2);
    let a2_2 = { let append_cons_step_827 = append_cons_step(&mut tp, nl, byte, b2, d3, rest2); let premise_829 = { let refl_828 = tp.refl(b2); tp.app2_eq(cons_c,refl_828, a2_3) }; tp.trans(append_cons_step_827,premise_829,
    ) };
    let a2_1 = { let append_cons_step_830 = append_cons_step(&mut tp, nl, byte, b1, d2, rest2); let premise_832 = { let refl_831 = tp.refl(b1); tp.app2_eq(cons_c,refl_831, a2_2) }; tp.trans(append_cons_step_830,premise_832,
    ) };
    let a2_0 = { let append_cons_step_833 = append_cons_step(&mut tp, nl, byte, b0, d1, rest2); let premise_835 = { let refl_834 = tp.refl(b0); tp.app2_eq(cons_c,refl_834, a2_1) }; tp.trans(append_cons_step_833,premise_835,
    ) };
    let enc_norm = { let premise_837 = &[enc_unf, { let refl_836 = tp.refl(rest2); tp.app2_eq(app_c, p_tyc_norm,refl_836) }, a2_0]; tp.trans_chain(premise_837) };

    // Normalize `bad_pkg` (`b"BAD"`) -> `CONS 'B' (CONS 'A' (CONS 'D' NIL))` (length 3!):
    let bad_norm = {
        let mut cur = d_bnil;
        for &b in b"BAD".iter().rev() {
            let bt = mk_byte_lit(tp.arena_mut(), b);
            cur = normalize_bcons(&mut tp, d_bcons, bt, cur);
        }
        cur
    };

    // Combine: `CONS b0 (CONS b1 (CONS b2 (CONS b3 tail))) = CONS 'B' (CONS 'A' (CONS 'D' NIL))`!
    let eq_lists = { let premise_840 = &[tp.sym(enc_norm), h_enc_eq, bad_norm]; tp.trans_chain(premise_840) };
    let parts = list_cons_inj_step(&mut tp, nl, byte, eq_lists);
    let eq1 = tp.conj_r(l, parts);
    let parts = list_cons_inj_step(&mut tp, nl, byte, eq1);
    let eq2 = tp.conj_r(l, parts);
    let parts = list_cons_inj_step(&mut tp, nl, byte, eq2);
    let eq3 = tp.conj_r(l, parts);
    // `eq3 : CONS b3 (APPEND (APPEND NIL rest1) rest2) = NIL` -> contradicts `list_cons_neq_nil`!
    let tail_tm = mk_append(tp.arena_mut(), byte, r_n, rest2);
    let neq_nil = list_cons_neq_nil_step(&mut tp, nl, byte, b3, tail_tm);
    let fls_inner = tp.not_elim(l, neq_nil, eq3);

    // Eliminate all 4 existentials and discharge `h_prov`!
    let fls4 = { let assume_841 = tp.assume(e4_tm); tp.exists_elim(l,assume_841, 4, sig, fls_inner) };
    let fls3 = { let assume_842 = tp.assume(e3_tm); tp.exists_elim(l,assume_842, 3, htm, fls4) };
    let fls2 = { let assume_843 = tp.assume(e2_tm); tp.exists_elim(l,assume_843, 2, lhtm, fls3) };
    let fls1 = tp.exists_elim(l, ex1, 1, sig, fls2);
    let _ = tp.not_intro(l, prov_bad, fls1);
    admit_tp_0x07(core, &tp, "prov_holw_rejects_malformed")
}

// ============================================================================
// Live V2 Non-Trivial 37-op MP Gadget Stitch Proof (P => Q with P != Q!)
// ============================================================================

/// Builds and verifies a live stitched `.holb` proof using the exact 37-op MP gadget (§3.2)
/// on a **non-trivial implication `P ⇒ Q`** (`and(A, B) ⇒ B` with distinct `A ≠ B`, NOT `{T} ⊢ T`)!
fn build_and_admit_nontrivial_stitch_proof(
    seed: &mut SeedCore,
    records: &mut Vec<(LedgerRec, Vec<u8>)>,
    max_axioms: &mut u32,
) -> Result<Digest128, String> {
    let a_fv = V2Term::FVar(101, ty_bool());
    let b_fv = V2Term::FVar(102, ty_bool());
    let ab = tm_and(a_fv.clone(), b_fv.clone()); // P = and(A, B)
    let ab_and_b = tm_and(ab.clone(), b_fv.clone());

    // Fragment 0: closed `HOLB` proving `⊢ imp(and(A, B), B)` = `⊢ and(and(A, B), B) = and(A, B)`!
    let mut bf = V2HolbBuilder::new();
    let ab_f = bf.tm(&ab);
    let h_ab = bf.op(V2ProofOp::Assume { prop: ab_f }); // {and(A,B)} ⊢ and(A,B)
    let h_b = bf.and_elim_proj(h_ab, &a_fv, &b_fv, false); // {and(A,B)} ⊢ B
    let h_fwd = bf.and_intro(h_ab, h_b); // {and(A,B)} ⊢ and(and(A,B), B)
    let ab_b_f = bf.tm(&ab_and_b);
    let h_abb = bf.op(V2ProofOp::Assume { prop: ab_b_f });
    let h_bwd = bf.and_elim_proj(h_abb, &ab, &b_fv, true); // {and(and(A,B), B)} ⊢ and(A,B)
    let _s_imp = bf.op(V2ProofOp::DeductAntisym {
        s1: h_fwd,
        s2: h_bwd,
    }); // ⊢ imp(and(A, B), B)
    let frag0 = bf.finish()?;

    // Draft with 1 hole (`{and(A, B)} ⊢ B`), discharging `{and(A, B)}` in the outer skeleton
    // to prove `⊢ imp(and(A, B), B)` (0 hyps, distinct `P = and(A, B) ≠ B = Q`)!
    let mut bd = V2HolbBuilder::new();
    let ab_d = bd.tm(&ab);
    let b_d = bd.tm(&b_fv);
    let ab_b_d = bd.tm(&ab_and_b);

    // Emit outer `h_bwd : {and(and(A, B), B)} ⊢ and(A, B)` first, then `ASSUME(and(A,B))`,
    // then `HOLE 0 ({and(A, B)} ⊢ B)`, then `AND_INTRO`, then `DEDUCT_ANTISYM`!
    let h_abb_d = bd.op(V2ProofOp::Assume { prop: ab_b_d });
    let h_bwd_d = bd.and_elim_proj(h_abb_d, &ab, &b_fv, true);
    let h_ab_d = bd.op(V2ProofOp::Assume { prop: ab_d });

    // Record step index where HOLE 0 will sit:
    let hole_step = bd.n_op;
    let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
    let f_fv = V2Term::FVar(999_777, bbb.clone());
    let f_i = bd.tm(&f_fv);
    let bbb_ty_i = bd.ty(&bbb);
    let i_idx = bd.tm(&tm_ident_bool());

    let mut d_recs: Vec<Hld2Record> = bd.into_records().into_iter().map(Hld2Record::V2).collect();
    // HOLE 0: `{and(A, B)} ⊢ B`
    d_recs.push(Hld2Record::Hole(HoleOp {
        hole_id: 0,
        hyps: vec![ab_d],
        concl: b_d,
        label: "proj_right_nontrivial".to_string(),
    }));
    // Build `AND_INTRO(h_ab_d, hole_step)` directly in draft ops:
    let s_t = hole_step + 1;
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Refl { term: i_idx }))); // ⊢ T
    let ea = hole_step + 2;
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::DeductAntisym {
        s1: h_ab_d,
        s2: s_t,
    }))); // {and(A,B)} ⊢ and(A,B) = T
    let eb = hole_step + 3;
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::DeductAntisym {
        s1: hole_step,
        s2: s_t,
    }))); // {and(A,B)} ⊢ B = T
    let rf = hole_step + 4;
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Refl { term: f_i })));
    let c1 = hole_step + 5;
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::MkComb {
        s1: rf,
        s2: ea,
    })));
    let c2 = hole_step + 6;
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::MkComb {
        s1: c1,
        s2: eb,
    })));
    let s_fwd = hole_step + 7;
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Abs {
        fvar_id: 999_777,
        ty: bbb_ty_i,
        step: c2,
    }))); // {and(A,B)} ⊢ and(and(A,B), B)
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::DeductAntisym {
        s1: s_fwd,
        s2: h_bwd_d,
    }))); // ⊢ imp(and(A, B), B) (0 hyps!)

    let hld2 = encode_hld2(&Hld2Draft { records: d_recs }).map_err(|e| e.to_string())?;
    let stitched = stitch_proof(&hld2, &[(0, frag0)], |_| {
        Err(crate::holes::HoleError::new("E_REF", "unused"))
    })
    .map_err(|e| e.to_string())?;

    admit_v2_checked(
        seed,
        stitched.holb_bytes,
        records,
        max_axioms,
        "stitch_37op_mp_nontrivial",
    )
}

fn admit_v2_checked(
    seed: &mut SeedCore,
    blob: Vec<u8>,
    records: &mut Vec<(LedgerRec, Vec<u8>)>,
    max_axioms: &mut u32,
    label: &str,
) -> Result<Digest128, String> {
    let (d, rec) = seed
        .admit_holb(&blob)
        .map_err(|e| format!("SeedCore rejected `{label}`: {e}"))?;
    let (ax, canon) = seed
        .thm_canon(&d)
        .map_err(|e| format!("SeedCore thm_canon failed for `{label}`: {e}"))?;
    if canon.is_empty() {
        return Err(format!("empty canonical term for `{label}`"));
    }
    if (ax & !ALLOWED_AXIOMS_V2) != 0 {
        return Err(format!("forbidden axioms 0x{ax:x} in `{label}`"));
    }
    *max_axioms |= ax;
    records.push((rec, blob));
    Ok(Digest128(d))
}

/// Canonical sample machine used for admitting real salience & example trace proofs in `admit_and_verify_part_check_proofs`.
fn canonical_demo_machine() -> MirMachine {
    let mut m = MirMachine::empty("PartCheckDemo");
    m.reply_variants = vec!["Ok".into(), "Rejected".into(), "Acked".into()];
    m.effects.push(EffectEntry {
        name: "LogCount".into(),
        params: vec![Param {
            name: "v".into(),
            ty: MirType::Range { lo: 0, hi: 10 },
            is_secret: false,
        }],
    });
    m.states.push(StateEntry {
        name: "count".into(),
        ty: MirType::Range { lo: 0, hi: 10 },
        secret: false,
        durable: true,
        cap: None,
        evict: EvictPolicy::Reject,
        init: MirExpr::int_lit(0, MirType::Range { lo: 0, hi: 10 }),
    });
    m.invariants.push(InvEntry {
        name: "count_bounded".into(),
        expr: MirExpr::binary(
            MirBinaryOp::Le,
            MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
            MirExpr::int_lit(10, MirType::Range { lo: 0, hi: 10 }),
            MirType::Bool,
        ),
    });
    m.events.push(EventEntry {
        name: "inc".into(),
        auth: EventAuth::Public,
        fuel_bound: 5000,
        alloc_bound: 4096,
        params: vec![Param {
            name: "delta".into(),
            ty: MirType::Range { lo: 1, hi: 2 },
            is_secret: false,
        }],
        choices: Vec::new(),
        guards: vec![GuardEntry {
            cond: MirExpr::binary(
                MirBinaryOp::Le,
                MirExpr::binary(
                    MirBinaryOp::Add,
                    MirExpr::state_var("count", MirType::U64),
                    MirExpr::param_var("delta", MirType::U64),
                    MirType::U64,
                ),
                MirExpr::int_lit(10, MirType::U64),
                MirType::Bool,
            ),
            fail_reply: MirExpr::reply("Rejected"),
        }],
        part_calls: Vec::new(),
        transitions: vec![TransitionEntry {
            field: "count".into(),
            kind: TransitionKind::Assign(MirExpr::binary(
                MirBinaryOp::Add,
                MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 }),
                MirExpr::param_var("delta", MirType::Range { lo: 1, hi: 2 }),
                MirType::Range { lo: 0, hi: 10 },
            )),
        }],
        emits: vec![EmitEntry {
            effect: "LogCount".into(),
            args: vec![MirExpr::state_var("count", MirType::Range { lo: 0, hi: 10 })],
        }],
        reply: MirExpr::reply("Acked"),
    });
    m
}

// ============================================================================
// Main Live 0x07 Admission + Cold Replay Entry Point
// ============================================================================

/// Admits the complete `PR-56` `0x3025_xxxx` proof bundle over the REAL `0x07`
/// `archive_theories::prov_holw_v2` foundation and pinned `specs/contracts/{machine_ir,defaults,wrela_compiler}.hol`,
/// transcodes and admits EVERY pure `0x07` theorem live into `core/seed/build/holw-seed`
/// (`SeedCore`), and verifies BOTH in-process `SeedCore::replay_record` AND standalone
/// `holw-seed replay --cas <tmp_cas>` CLI cold replay!
pub fn admit_and_verify_part_check_proofs(repo_root: &Path) -> Result<PartCheckProofBundle, String> {
    // 1. Verify pinned Stage 5 specs (`parse_hol_v2(..., true)`).
    let mir_src = fs::read_to_string(repo_root.join("specs/contracts/machine_ir.hol"))
        .map_err(|e| format!("read machine_ir.hol: {e}"))?;
    let def_src = fs::read_to_string(repo_root.join("specs/contracts/defaults.hol"))
        .map_err(|e| format!("read defaults.hol: {e}"))?;
    let wc_src = fs::read_to_string(repo_root.join("specs/contracts/wrela_compiler.hol"))
        .map_err(|e| format!("read wrela_compiler.hol: {e}"))?;

    let mir_hf = parse_hol_v2(&mir_src, true).map_err(|e| format!("machine_ir.hol pin: {e}"))?;
    let _def_hf = parse_hol_v2(&def_src, true).map_err(|e| format!("defaults.hol pin: {e}"))?;
    let wc_hf =
        parse_hol_v2(&wc_src, true).map_err(|e| format!("wrela_compiler.hol pin: {e}"))?;

    let mut ordered_forms: Vec<&HolV2Form> = Vec::new();
    let mut def_map: BTreeMap<u32, &HolV2Form> = BTreeMap::new();
    for f in mir_hf.forms.iter().chain(wc_hf.forms.iter()) {
        match f {
            HolV2Form::Def { ext_id, .. } => {
                def_map.insert(*ext_id, f);
                ordered_forms.push(f);
            }
            HolV2Form::DefType {
                ext_id,
                abs_ext,
                rep_ext,
                ..
            } => {
                def_map.insert(*ext_id, f);
                def_map.insert(*abs_ext, f);
                def_map.insert(*rep_ext, f);
                ordered_forms.push(f);
            }
            HolV2Form::Formula { .. } => {}
        }
    }

    // Exact transitive closure needed for `C_PART_CHECK_SPEC`, `C_EFF_CORE_ADMIT`,
    // `C_PART_MASK`, `C_NO_HOLE_REACHES_CORE`, `C_EFF_PRED`, `C_EFF_WIT`, `C_SPEC_BIT_SET`.
    let mut needed: BTreeSet<u32> = BTreeSet::new();
    let mut work: Vec<u32> = vec![
        C_PART_CHECK_SPEC,
        C_EFF_PRED,
        C_EFF_WIT,
        C_EFF_CORE_ADMIT,
        C_PART_MASK,
        C_NO_HOLE_REACHES_CORE,
        C_SPEC_BIT_SET,
    ];
    while let Some(id) = work.pop() {
        if !needed.insert(id) {
            continue;
        }
        if let Some(form) = def_map.get(&id) {
            match form {
                HolV2Form::Def { rhs, .. } => {
                    let mut refs = BTreeSet::new();
                    collect_refs_term(rhs, &mut refs);
                    for r in refs {
                        if def_map.contains_key(&r) && !needed.contains(&r) {
                            work.push(r);
                        }
                    }
                }
                HolV2Form::DefType {
                    ext_id,
                    abs_ext,
                    rep_ext,
                    ..
                } => {
                    needed.insert(*ext_id);
                    needed.insert(*abs_ext);
                    needed.insert(*rep_ext);
                }
                HolV2Form::Formula { .. } => {}
            }
        }
    }

    // 2. Open temp CAS + Core and admit the REAL `0x07` `archive_theories::prov_holw_v2` foundation!
    let pid = std::process::id();
    let cas_tmp = std::env::temp_dir().join(format!("wrela_pr56_core_cas_{pid}"));
    let _ = fs::remove_dir_all(&cas_tmp);
    let mut core = Core::open(&cas_tmp).map_err(|e| format!("Core::open: {e:?}"))?;
    let prov = admit_prov_holw_v2(&mut core).map_err(|e| format!("admit_prov_holw_v2: {e}"))?;
    let l = &prov.nat_list.logic;

    // 3. Admit the exact transitive closure of `specs/contracts/{machine_ir,wrela_compiler}.hol`
    //    directly into `Core` on top of the REAL `archive_theories` foundation!
    let mut admitted_ids: BTreeSet<u32> = BTreeSet::new();
    let mut def_hashes: BTreeMap<u32, Hash> = BTreeMap::new();
    let mut eff_rep_abs_hash: Option<Hash> = None;

    for form in ordered_forms {
        match form {
            HolV2Form::Def { ext_id, arity, rhs } => {
                if !needed.contains(ext_id) || !admitted_ids.insert(*ext_id) {
                    continue;
                }
                let mut a = TheoryArena::new();
                register_core_sigs_into(&core, &mut a);
                let rhs_id = v2_term_to_hol(&mut a.arena, rhs);
                let mut tp = TheoryProof::new(&mut a);
                let _ = tp.def_const(*ext_id, *arity, rhs_id);
                let h = admit_tp_0x07(&mut core, &tp, &format!("spec_def_0x{ext_id:08x}"))?;
                def_hashes.insert(*ext_id, h);
            }
            HolV2Form::DefType {
                ext_id,
                arity,
                abs_ext,
                rep_ext,
                wit_digest,
            } => {
                if !needed.contains(ext_id) || !admitted_ids.insert(*ext_id) {
                    continue;
                }
                // Prove `⊢ (const 0x30230003) (const 0x30230004)` and verify pinned witness digest!
                let app_v2 = V2Term::app(V2Term::const0(C_EFF_PRED), V2Term::const0(C_EFF_WIT));
                let got_wit_d = hv2_thm(&canon_term(&app_v2).map_err(|e| e.to_string())?);
                if got_wit_d != *wit_digest {
                    let _ = fs::remove_dir_all(&cas_tmp);
                    return Err("TY_EFFECT witness digest mismatch vs wrela_compiler.hol".into());
                }

                let mut a = TheoryArena::new();
                register_core_sigs_into(&core, &mut a);
                let wit_c = a.mk_const0(C_EFF_WIT);
                let mut tp = TheoryProof::new(&mut a);
                let d_pred = ref_core_thm(&core, &mut tp, def_hashes[&C_EFF_PRED])?;
                let d_st = ref_core_thm(&core, &mut tp, def_hashes[&C_SPEC_TRUE])?;
                let d_ct = ref_core_thm(&core, &mut tp, find_def_thm_in_core(&core, C_TRUE)?)?;
                let st_eq_t = { let sym_844 = tp.sym(d_ct); tp.trans(d_st,sym_844) };
                let s_unf = tp.unfold_const_app(d_pred, &[wit_c]); // C_EFF_PRED C_EFF_WIT = C_SPEC_TRUE
                let s_wit = { let trans_845 = tp.trans(s_unf, st_eq_t); let truth_846 = tp.truth(l); tp.eq_mp_rev(trans_845,truth_846) };
                let ar = tp.arena_mut();
                let eff_ty = ar.ty_app(*ext_id, vec![]);
                let x = ar.mk_bvar(0, eff_ty);
                let rep = ar.mk_const0(*rep_ext);
                let abs = ar.mk_const0(*abs_ext);
                let rx = ar.mk_app(rep, x);
                let arx = ar.mk_app(abs, rx);
                let lhs = ar.mk_abs(eff_ty, arx);
                let rhs = ar.mk_abs(eff_ty, x);
                let id_ty = ar.ty_fun(eff_ty, eff_ty);
                let concl = ar.mk_eq_typed(id_ty, lhs, rhs);
                tp.raw_emit(ProofOp::DefType {
                    ty_id: *ext_id,
                    ty_arity: *arity,
                    abs_id: *abs_ext,
                    rep_id: *rep_ext,
                    witness_thm: s_wit.id,
                }, concl);
                let h = admit_tp_0x07(&mut core, &tp, &format!("spec_deftype_0x{ext_id:08x}"))?;
                def_hashes.insert(*ext_id, h);
                let kernel = core.kernel();
                let rep_abs = kernel.rep_abs_thm(*ext_id).ok_or("missing DefType rep_abs theorem")?;
                let sec_hash = holw_sdk::holb::hash_thm_concl(kernel.arena(), rep_abs.concl)
                    .map_err(|e| format!("hash rep_abs: {e:?}"))?;
                eff_rep_abs_hash = Some(sec_hash);
            }
            HolV2Form::Formula { .. } => {}
        }
    }

    let c_part_check_spec_legacy = *def_hashes
        .get(&C_PART_CHECK_SPEC)
        .ok_or("C_PART_CHECK_SPEC (0x30230102) not admitted")?;
    let eff_rep_abs = eff_rep_abs_hash.ok_or("TY_EFFECT rep_abs hash missing")?;

    // 4. Prove bridges & ALL concrete non-vacuous PR-56 `0x07` theorems + disproofs!
    let br = prove_spec_bridges(&mut core, &prov, &def_hashes, eff_rep_abs)?;

    // (a) `⊢ C_PART_MASK (u16 2) = u16 0x00B8` and `⊢ C_PART_MASK (u16 4) = u16 0x0380`
    let (h_pm2_eq_00b8, h_pm2_lit) = prove_part_mask_eval(&mut core, &prov, &br, 2, 0x00B8)?;
    let (_, h_pm4_lit) = prove_part_mask_eval(&mut core, &prov, &br, 4, 0x0380)?;

    // (b) Non-vacuity disproof: `⊢ ¬(C_PART_MASK (u16 2) = C_PART_MASK (u16 4))` (`0x00B8 ≠ 0x0380`)
    let h_pm2_neq_4 = {
        let mut a = TheoryArena::new();
        register_core_sigs_into(&core, &mut a);
        let nat = ty_nat(&mut a);
        let pm2 = { let const0_864 = a.mk_const0(C_PART_MASK); let spec_u16_865 = mk_spec_u16(&mut a, 2); a.mk_app(const0_864,spec_u16_865) };
        let pm4 = { let const0_866 = a.mk_const0(C_PART_MASK); let spec_u16_867 = mk_spec_u16(&mut a, 4); a.mk_app(const0_866,spec_u16_867) };
        let mut tp = TheoryProof::new(&mut a);
        let hyp = tp.arena_mut().mk_eq_typed(nat, pm2, pm4);
        let e2 = ref_core_thm(&core, &mut tp, h_pm2_lit)?;
        let e4 = ref_core_thm(&core, &mut tp, h_pm4_lit)?;
        let eq_184_896 = { let premise_868 = &[tp.sym(e2), tp.assume(hyp), e4]; tp.trans_chain(premise_868) };
        let neq = prove_nat_lit_neq(&core, &mut tp, &prov, 0x00B8, 0x0380)?;
        let fls = tp.not_elim(l, neq, eq_184_896);
        let _ = tp.not_intro(l, hyp, fls);
        admit_tp_0x07(&mut core, &tp, "part_mask_2_neq_4")?
    };

    // (c) Bit-level permission proofs over `0x00B8`: permits `{3,4,5,7}`, forbids `{0,1,2,6,8,9}`!
    let mut permits_legacy: Vec<(u8, Hash)> = Vec::new();
    let mut forbids_legacy: Vec<(u8, Hash)> = Vec::new();
    for bit_k in 0u8..=9 {
        let (permitted, h) = prove_mask_00b8_bit(&mut core, &prov, &br, h_pm2_lit, bit_k)?;
        if permitted {
            permits_legacy.push((bit_k, h));
        } else {
            forbids_legacy.push((bit_k, h));
        }
    }

    // (d) Concrete `NoHoleReachesCore` (`0x3023_0025`): accepts `HOLB` & `CHKA`, disproves `HLD2`!
    let (h_nh_holb, h_nh_chka, h_nh_hld2) = prove_no_hole_reaches_core_concrete(&mut core, &prov, &br)?;

    // (e) Real `C_PROV_HOLW_V2` (`0x3010_0000`): concrete valid package + malformed non-HOLB disproof!
    let h_prov_valid = prov.prov_holw_refl_example;
    let h_prov_bad = prove_prov_holw_rejects_malformed(&mut core, &prov)?;

    // 5. Transcode EVERY pure `0x07` entry from `Core` into live `SeedCore` (`core/seed/build/holw-seed`)!
    let cas = CasStore::open(&cas_tmp).map_err(|e| format!("CasStore::open: {e:?}"))?;
    let mut seed = SeedCore::spawn().map_err(|e| format!("spawn holw-seed: {e}"))?;
    let mut legacy_to_v2: BTreeMap<[u8; 32], Digest128> = BTreeMap::new();
    let mut records: Vec<(LedgerRec, Vec<u8>)> = Vec::new();
    let mut max_axioms = 0u32;
    let skipped_legacy_prelude = 0usize;

    for entry in core.entries() {
        let legacy_blob = cas
            .get_holb(&entry.proof_hash)
            .map_err(|e| format!("read legacy .holb {}: {e:?}", entry.entry_id))?;
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob)
            .map_err(|e| format!("decode legacy .holb {}: {e:?}", entry.entry_id))?;
        let v2_blob = match encode_holb_v2_from_legacy(&arena, &ops, |h| {
            if let Some(&d) = legacy_to_v2.get(h) {
                return Ok(d);
            }
            let thm = core.kernel().get_thm(h).ok_or_else(|| {
                V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
            })?;
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
        }) {
            Ok(b) => b,
            Err(e) => {
                let _ = fs::remove_dir_all(&cas_tmp);
                return Err(format!(
                    "transcode legacy .holb to v2 failed on entry {}: {e}",
                    entry.entry_id
                ));
            }
        };

        let d = admit_v2_checked(
            &mut seed,
            v2_blob,
            &mut records,
            &mut max_axioms,
            &format!("entry_{}", entry.entry_id),
        )?;
        legacy_to_v2.insert(entry.thm_hash, d);
    }
    let _ = fs::remove_dir_all(&cas_tmp);

    let mut lookup_v2 = |h: &Hash, name: &str| -> Result<Digest128, String> {
        let d = *legacy_to_v2
            .get(h)
            .ok_or_else(|| format!("missing `{name}` in live SeedCore map"))?;
        if !seed.has_thm(&d.0).map_err(|e| e.to_string())? {
            return Err(format!("SeedCore missing live theorem `{name}`"));
        }
        Ok(d)
    };

    let c_part_check_spec_def_thm = lookup_v2(&c_part_check_spec_legacy, "C_PART_CHECK_SPEC")?;
    let thm_part_mask_2_eq_00b8 = lookup_v2(&h_pm2_eq_00b8, "part_mask_2_eq_00b8")?;
    let thm_part_mask_2_neq_4 = lookup_v2(&h_pm2_neq_4, "part_mask_2_neq_4")?;
    let mut thm_mask_00b8_permits = Vec::new();
    for (k, h) in &permits_legacy {
        thm_mask_00b8_permits.push((*k, lookup_v2(h, &format!("mask_permits_{k}"))?));
    }
    let mut thm_mask_00b8_forbids = Vec::new();
    for (k, h) in &forbids_legacy {
        thm_mask_00b8_forbids.push((*k, lookup_v2(h, &format!("mask_forbids_{k}"))?));
    }
    let thm_no_hole_accepts_holb = lookup_v2(&h_nh_holb, "no_hole_accepts_holb")?;
    let thm_no_hole_accepts_chka = lookup_v2(&h_nh_chka, "no_hole_accepts_chka")?;
    let thm_no_hole_rejects_hld2 = lookup_v2(&h_nh_hld2, "no_hole_rejects_hld2")?;
    let thm_prov_holw_concrete_valid = lookup_v2(&h_prov_valid, "prov_holw_concrete_valid")?;
    let thm_prov_holw_rejects_malformed = lookup_v2(&h_prov_bad, "prov_holw_rejects_malformed")?;

    // 6. Admit live 0-axiom non-trivial 37-op MP gadget stitch, real salience entailment,
    //    and real concrete transition-step example witness directly into `SeedCore`!
    let thm_stitch_mp_nontrivial =
        build_and_admit_nontrivial_stitch_proof(&mut seed, &mut records, &mut max_axioms)?;

    let demo_m = canonical_demo_machine();
    let sal_cand = SalienceCandidate {
        line_idx: 10,
        clause_name: "AtomicStep".into(),
        kind: 0,
        law_id: SafeLaw::AtomicStep.id(),
        explicit_holb: Vec::new(),
    };
    let sal_blob = build_salience_entailment_holb(&demo_m, &sal_cand)?;
    let thm_salience_entailment = admit_v2_checked(
        &mut seed,
        sal_blob,
        &mut records,
        &mut max_axioms,
        "thm_salience_entailment",
    )?;

    let s0 = init_state(&demo_m).map_err(|e| format!("demo init_state: {e:?}"))?;
    let demo_args = vec![MirVal::Int(2)];
    let outcomes = eval_event_all_outcomes(&demo_m, &s0, &demo_m.events[0], &demo_args, 4)
        .map_err(|e| format!("demo eval_event: {e:?}"))?;
    let first_out = outcomes
        .into_iter()
        .find(|o| o.accepted)
        .ok_or("demo event did not accept")?;
    let ex_blob = build_example_trace_holb(&demo_m, &s0, 0, &demo_args, &first_out)?;
    let thm_example_trace_legal = admit_v2_checked(
        &mut seed,
        ex_blob,
        &mut records,
        &mut max_axioms,
        "thm_example_trace_legal",
    )?;

    let (tip1, n1) = seed.tip().map_err(|e| e.to_string())?;
    seed.close().map_err(|e| e.to_string())?;

    // 7. Cold `SeedCore::replay_record` verification in a brand-new `holw-seed` process.
    let mut seed2 = SeedCore::spawn().map_err(|e| format!("spawn replay holw-seed: {e}"))?;
    for (rec, blob) in &records {
        seed2
            .replay_record(rec, blob)
            .map_err(|e| format!("cold SeedCore replay_record failed: {e}"))?;
    }
    let (tip2, n2) = seed2.tip().map_err(|e| e.to_string())?;
    seed2.close().map_err(|e| e.to_string())?;
    if tip1 != tip2 || n1 != n2 {
        return Err("cold replay ledger tip mismatch".into());
    }

    // 8. Standalone `core/seed/build/holw-seed replay --cas <tmp_dir>` CLI cold replay!
    let cli_cold_replay_ok = verify_cli_cold_replay(repo_root, &records, &Digest128(tip1), n1)?;

    Ok(PartCheckProofBundle {
        ledger_tip: Digest128(tip1),
        total_entries: n1,
        max_axioms,
        skipped_legacy_prelude,
        c_part_check_spec_def_thm,
        thm_part_mask_2_eq_00b8,
        thm_part_mask_2_neq_4,
        thm_mask_00b8_permits,
        thm_mask_00b8_forbids,
        thm_no_hole_accepts_holb,
        thm_no_hole_accepts_chka,
        thm_no_hole_rejects_hld2,
        thm_prov_holw_concrete_valid,
        thm_prov_holw_rejects_malformed,
        thm_stitch_mp_nontrivial,
        thm_salience_entailment,
        thm_example_trace_legal,
        cold_replay_tip: Digest128(tip2),
        cold_replay_entries: n2,
        cli_cold_replay_ok,
    })
}

fn verify_cli_cold_replay(
    repo_root: &Path,
    records: &[(LedgerRec, Vec<u8>)],
    expected_tip: &Digest128,
    expected_entries: u64,
) -> Result<bool, String> {
    let seed_bin = repo_root.join("core/seed/build/holw-seed");
    if !seed_bin.is_file() {
        return Err(format!("missing holw-seed binary at {}", seed_bin.display()));
    }
    let pid = std::process::id();
    let tmp_dir = std::env::temp_dir().join(format!("wrela_pr56_cold_replay_{pid}"));
    let _ = fs::remove_dir_all(&tmp_dir);
    let v2_dir = tmp_dir.join("v2");
    fs::create_dir_all(&v2_dir).map_err(|e| e.to_string())?;

    let mut ledger_bytes = Vec::with_capacity(records.len() * 272);
    for (rec, blob) in records {
        ledger_bytes.extend_from_slice(rec);
        let blob_digest = hv2_holb(blob);
        let rel = blob_digest.cas_rel_path("holb");
        let full = tmp_dir.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        fs::write(&full, blob).map_err(|e| e.to_string())?;
    }
    fs::write(v2_dir.join("ledger.bin"), &ledger_bytes).map_err(|e| e.to_string())?;

    let out = Command::new(&seed_bin)
        .arg("replay")
        .arg("--cas")
        .arg(&tmp_dir)
        .output()
        .map_err(|e| format!("exec holw-seed replay: {e}"))?;
    let _ = fs::remove_dir_all(&tmp_dir);

    if !out.status.success() {
        return Err(format!(
            "holw-seed replay exited {} (stderr: {})",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let expected_hex = expected_tip.to_hex();
    let ok = stdout.contains(&expected_hex) && stdout.contains(&expected_entries.to_string());
    if !ok {
        return Err(format!(
            "holw-seed replay output mismatch: got `{stdout}`, expected tip {expected_hex} entries {expected_entries}"
        ));
    }
    Ok(true)
}

/// Generates the canonical pinned `0x3025_xxxx` `.hol` v2 text with concrete witness
/// constants and verified non-vacuous theorem statements (ZERO `P => P` alias defs!).
pub fn generate_part_check_0x3025_hol() -> Result<String, String> {
    let mk_b8 = |val: u8| {
        V2Term::app(
            V2Term::app(
                V2Term::const0(C_B8),
                V2Term::const0(C_NIB_BASE + u32::from(val & 0x0f)),
            ),
            V2Term::const0(C_NIB_BASE + u32::from((val >> 4) & 0x0f)),
        )
    };
    let mk_u16 = |val: u16| {
        V2Term::app(
            V2Term::app(V2Term::const0(C_SPEC_U16), mk_b8((val & 0xFF) as u8)),
            mk_b8((val >> 8) as u8),
        )
    };
    let mk_bytes = |bs: &[u8]| {
        let mut acc = V2Term::const0(C_BNIL);
        for &b in bs.iter().rev() {
            acc = V2Term::app(V2Term::app(V2Term::const0(C_BCONS), mk_b8(b)), acc);
        }
        acc
    };

    let eff_ty = V2Type::app(TY_EFFECT, vec![]);
    let nat_ty = V2Type::app(archive_theories::nat_list::TY_NAT, vec![]);
    let mk_eff = |magic: &[u8; 4]| {
        let mut bs = [0u8; 12];
        bs[8..12].copy_from_slice(magic);
        V2Term::app(
            V2Term::app(V2Term::const0(C_EFF_CORE_ADMIT), V2Term::const0(C_NAT_ZERO)),
            mk_bytes(&bs),
        )
    };
    let mk_singleton = |e: V2Term| {
        V2Term::app(
            V2Term::app(V2Term::Const(C_LIST_CONS, vec![eff_ty.clone()]), e),
            V2Term::Const(C_LIST_NIL, vec![eff_ty.clone()]),
        )
    };

    let forms = vec![
        HolV2Form::Def {
            ext_id: C_CK_MASK_00B8,
            arity: 0,
            rhs: mk_u16(0x00B8),
        },
        HolV2Form::Def {
            ext_id: C_CK_EFF_HOLB,
            arity: 0,
            rhs: mk_eff(b"HOLB"),
        },
        HolV2Form::Def {
            ext_id: C_CK_EFF_CHKA,
            arity: 0,
            rhs: mk_eff(b"CHKA"),
        },
        HolV2Form::Def {
            ext_id: C_CK_EFF_HLD2,
            arity: 0,
            rhs: mk_eff(b"HLD2"),
        },
        HolV2Form::Def {
            ext_id: C_CK_BAD_PKG,
            arity: 0,
            rhs: mk_bytes(b"BAD"),
        },
        HolV2Form::Formula {
            name: "part_mask_2_eq_00b8".to_string(),
            term: V2Term::eq_typed(
                nat_ty.clone(),
                V2Term::app(V2Term::const0(C_PART_MASK), mk_u16(2)),
                V2Term::const0(C_CK_MASK_00B8),
            ),
        },
        HolV2Form::Formula {
            name: "part_mask_2_neq_4".to_string(),
            term: V2Term::app(
                V2Term::const0(C_SPEC_NOT),
                V2Term::eq_typed(
                    nat_ty,
                    V2Term::app(V2Term::const0(C_PART_MASK), mk_u16(2)),
                    V2Term::app(V2Term::const0(C_PART_MASK), mk_u16(4)),
                ),
            ),
        },
        HolV2Form::Formula {
            name: "no_hole_accepts_holb".to_string(),
            term: V2Term::app(
                V2Term::const0(C_NO_HOLE_REACHES_CORE),
                mk_singleton(V2Term::const0(C_CK_EFF_HOLB)),
            ),
        },
        HolV2Form::Formula {
            name: "no_hole_rejects_hld2".to_string(),
            term: V2Term::app(
                V2Term::const0(C_SPEC_NOT),
                V2Term::app(
                    V2Term::const0(C_NO_HOLE_REACHES_CORE),
                    mk_singleton(V2Term::const0(C_CK_EFF_HLD2)),
                ),
            ),
        },
        HolV2Form::Formula {
            name: "prov_holw_rejects_malformed".to_string(),
            term: V2Term::app(
                V2Term::const0(C_SPEC_NOT),
                V2Term::app(
                    V2Term::const0(C_PROV_HOLW_V2),
                    V2Term::const0(C_CK_BAD_PKG),
                ),
            ),
        },
    ];

    let real_pin = compute_hol_v2_pin(&forms).map_err(|e| e.to_string())?;
    let hf = HolV2File {
        forms,
        pin: real_pin,
    };
    let printed = print_hol_v2_file(&hf);
    let _ = parse_hol_v2(&printed, true).map_err(|e| e.to_string())?;
    Ok(printed)
}
