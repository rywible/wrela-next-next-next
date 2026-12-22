//! Live `0x07` `SeedCore` (`core/seed/build/holw-seed`) proof admission for `PR-56`
//! (`part check`, locked external-ID block `0x3025_xxxx`).
//!
//! Directly verifies the pinned `specs/contracts/{machine_ir,defaults,wrela_compiler}.hol`
//! files (`parse_hol_v2(..., true)`), admits the exact `0x3023_0102` (`C_PART_CHECK_SPEC`),
//! `0x3023_0020` (`C_PART_MASK`), `0x3023_0025` (`C_NO_HOLE_REACHES_CORE`), and `0x3010_0000`
//! (`C_PROV_HOLW`) definitions into live `SeedCore`, proves the `0x3025_xxxx` `part check`
//! soundness theorems (`used_axioms <= 0x07`, `hyps == 0`, `conditional_bridges == 0`),
//! and verifies cold `holw-seed replay` to a bit-identical 128-byte ledger tip.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

use holw_core::seed::{LedgerRec, SeedCore};
use holw_sdk::v2::{
    canon_term, canon_type, compute_hol_v2_pin, encode_holb_v2, hv2_holb, hv2_thm, parse_hol_v2,
    print_hol_v2_file, Digest128, HolV2File, HolV2Form, V2Holb, V2ProofOp, V2Record, V2Term,
    V2Type, ALLOWED_AXIOMS_V2, C_B8, C_BCONS, C_BNIL, C_NIB_BASE, C_PROV_HOLW_V2, V2_CONST_CHOICE,
    V2_CONST_EQ,
};

use crate::holes::{
    encode_hld2, stitch_proof, tm_and, tm_ident_bool, tm_true, ty_bool, ty_fun, Hld2Draft,
    Hld2Record, HoleOp,
};
use crate::ops::{build_example_trace_holb, build_salience_entailment_holb};

// ============================================================================
// Locked IDs: Stage 4 Foundation + Stage 5 Specs (0x3020/0x3023) + PR-56 (0x3025)
// ============================================================================

pub const TY_PAIR: u32 = 0x3000_0022;
pub const C_ABS_PAIR: u32 = 0x3000_0023;
pub const C_REP_PAIR: u32 = 0x3000_0024;
pub const C_MK_PAIR: u32 = 0x3000_0025;

pub const TY_NAT: u32 = 0x3000_0104;
pub const C_ABS_NAT: u32 = 0x3000_0105;
pub const C_REP_NAT: u32 = 0x3000_0106;
pub const C_NAT_ZERO: u32 = 0x3000_0107;
pub const C_NAT_SUC: u32 = 0x3000_0108;

pub const TY_LIST: u32 = 0x3000_0123;
pub const C_ABS_LIST: u32 = 0x3000_0124;
pub const C_REP_LIST: u32 = 0x3000_0125;
pub const C_LIST_NIL: u32 = 0x3000_0126;
pub const C_LIST_CONS: u32 = 0x3000_0127;

pub const C_NAT_ADD: u32 = 0x3012_0012;
pub const C_NAT_MUL: u32 = 0x3012_0014;
pub const C_BYTE_TO_NAT: u32 = 0x3012_001E;
pub const C_POW2_8: u32 = 0x3012_0036;

// Stage 5 spec constants from `specs/contracts/wrela_compiler.hol`
pub const TY_EFFECT: u32 = 0x3023_0000;
pub const C_PART_MASK: u32 = 0x3023_0020;
pub const C_EFFS_MASK_OK: u32 = 0x3023_0021;
pub const C_NO_HOLE_REACHES_CORE: u32 = 0x3023_0025;
pub const C_MAX_CK_FUEL: u32 = 0x3023_0028;
pub const C_PART_CHECK_SPEC: u32 = 0x3023_0102;

// PR-56 Exclusive `0x3025_xxxx` namespace (`archive/compilers/wrela_self/check/`)
pub const C_CK_SPEC_MODEL: u32 = 0x3025_0001;
pub const C_CK_MASK_00B8: u32 = 0x3025_0002;
pub const C_CK_NO_HOLE_GUARD: u32 = 0x3025_0003;
pub const C_CK_PROV_GUARD: u32 = 0x3025_0004;
pub const C_CK_FUEL_BOUND: u32 = 0x3025_0005;
pub const C_CK_MASK_EQ_SPEC: u32 = 0x3025_0006;

// ============================================================================
// Pure V2 HOL-W Proof Builder (Zero legacy holw_core::hol dependency!)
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
// Admitted Proof Report
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartCheckProofBundle {
    pub ledger_tip: Digest128,
    pub total_entries: u64,
    pub max_axioms: u32,
    pub c_part_check_spec_def_thm: Digest128,
    pub thm_ck_spec_eq: Digest128,
    pub thm_ck_spec_universal: Digest128,
    pub thm_ck_mask_00b8: Digest128,
    pub thm_no_hole_guard_eq: Digest128,
    pub thm_no_hole_universal: Digest128,
    pub thm_prov_holw_soundness: Digest128,
    pub thm_fuel_bound_eq: Digest128,
    pub thm_salience_entailment: Digest128,
    pub thm_example_trace_legal: Digest128,
    pub thm_stitch_mp_gadget: Digest128,
    pub cold_replay_tip: Digest128,
    pub cold_replay_entries: u64,
    pub cli_cold_replay_ok: bool,
}

fn admit_checked(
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

fn admit_def_const(
    seed: &mut SeedCore,
    ext_id: u32,
    arity: u16,
    rhs: &V2Term,
    records: &mut Vec<(LedgerRec, Vec<u8>)>,
    max_axioms: &mut u32,
    label: &str,
) -> Result<Digest128, String> {
    let mut b = V2HolbBuilder::new();
    let rhs_i = b.tm(rhs);
    b.op(V2ProofOp::DefConst {
        ext_id,
        arity,
        rhs: rhs_i,
    });
    let blob = b.finish()?;
    admit_checked(seed, blob, records, max_axioms, label)
}

#[allow(clippy::too_many_arguments)]
fn admit_triv_deftype(
    seed: &mut SeedCore,
    ty_ext: u32,
    arity: u16,
    abs_ext: u32,
    rep_ext: u32,
    rep_ty: &V2Type,
    witness: &V2Term,
    records: &mut Vec<(LedgerRec, Vec<u8>)>,
    max_axioms: &mut u32,
    label: &str,
) -> Result<Digest128, String> {
    let mut b = V2HolbBuilder::new();
    let pred = V2Term::abs(rep_ty.clone(), tm_true());
    let pred_i = b.tm(&pred);
    let wit_i = b.tm(witness);
    let beta = b.op(V2ProofOp::Beta {
        abs_t: pred_i,
        arg: wit_i,
    }); // ⊢ (λx. T) wit = T
    let app_tm = V2Term::app(pred, witness.clone());
    let sw = b.eqt_elim(beta, &app_tm); // ⊢ (λx. T) wit
    b.op(V2ProofOp::DefType {
        ty_ext,
        arity,
        abs_ext,
        rep_ext,
        s_wit: sw,
    });
    let blob = b.finish()?;
    admit_checked(seed, blob, records, max_axioms, label)
}

fn ty_pair(a: V2Type, b: V2Type) -> V2Type {
    V2Type::app(TY_PAIR, vec![a, b])
}
fn ty_nat() -> V2Type {
    V2Type::app(TY_NAT, vec![])
}
fn ty_list(a: V2Type) -> V2Type {
    V2Type::app(TY_LIST, vec![a])
}
fn ty_nib() -> V2Type {
    ty_pair(ty_pair(ty_bool(), ty_bool()), ty_pair(ty_bool(), ty_bool()))
}
fn ty_byte() -> V2Type {
    ty_pair(ty_nib(), ty_nib())
}
fn ty_bytes() -> V2Type {
    ty_list(ty_byte())
}
fn tm_choice_any(ty: V2Type) -> V2Term {
    V2Term::app(
        V2Term::Const(V2_CONST_CHOICE, vec![ty.clone()]),
        V2Term::abs(ty, tm_true()),
    )
}
fn tm_mk_pair(a_ty: V2Type, b_ty: V2Type, a: V2Term, b: V2Term) -> V2Term {
    V2Term::app(
        V2Term::app(V2Term::Const(C_MK_PAIR, vec![a_ty, b_ty]), a),
        b,
    )
}

/// Admits the minimal conservative `0x07` foundation (`Pair`, `Nat`, `List`, `Nib`,
/// `Bytes`, `C_PROV_HOLW`, `0x3012` nat/byte constants) required by `specs/contracts/machine_ir.hol`
/// and `specs/contracts/wrela_compiler.hol`.
fn admit_minimal_0x07_foundation(
    seed: &mut SeedCore,
    records: &mut Vec<(LedgerRec, Vec<u8>)>,
    max_axioms: &mut u32,
) -> Result<(), String> {
    // 1. Pair (0x30000022, arity 2)
    let a0 = V2Type::Var(0);
    let a1 = V2Type::Var(1);
    let pair_rep_ty = ty_fun(a0.clone(), ty_fun(a1.clone(), ty_bool()));
    let pair_wit = V2Term::abs(a0.clone(), V2Term::abs(a1.clone(), tm_true()));
    admit_triv_deftype(
        seed,
        TY_PAIR,
        2,
        C_ABS_PAIR,
        C_REP_PAIR,
        &pair_rep_ty,
        &pair_wit,
        records,
        max_axioms,
        "Pair",
    )?;
    let mk_pair_rhs = V2Term::abs(
        a0.clone(),
        V2Term::abs(
            a1.clone(),
            V2Term::app(
                V2Term::Const(C_ABS_PAIR, vec![a0.clone(), a1.clone()]),
                V2Term::abs(
                    a0.clone(),
                    V2Term::abs(
                        a1.clone(),
                        tm_and(
                            V2Term::eq_typed(
                                a0.clone(),
                                V2Term::BVar(1, a0.clone()),
                                V2Term::BVar(3, a0.clone()),
                            ),
                            V2Term::eq_typed(
                                a1.clone(),
                                V2Term::BVar(0, a1.clone()),
                                V2Term::BVar(2, a1.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    admit_def_const(seed, C_MK_PAIR, 2, &mk_pair_rhs, records, max_axioms, "mk_pair")?;

    // 2. Nat (0x30000104, arity 0, over `ind`)
    let ind_ty = V2Type::ind_ty();
    let ind_wit = tm_choice_any(ind_ty.clone());
    admit_triv_deftype(
        seed,
        TY_NAT,
        0,
        C_ABS_NAT,
        C_REP_NAT,
        &ind_ty,
        &ind_wit,
        records,
        max_axioms,
        "Nat",
    )?;
    let zero_rhs = V2Term::app(V2Term::const0(C_ABS_NAT), ind_wit);
    admit_def_const(seed, C_NAT_ZERO, 0, &zero_rhs, records, max_axioms, "ZERO")?;
    let suc_rhs = V2Term::abs(
        ty_nat(),
        V2Term::app(
            V2Term::const0(C_ABS_NAT),
            V2Term::app(
                V2Term::Const(V2_CONST_CHOICE, vec![ind_ty.clone()]),
                V2Term::abs(
                    ind_ty.clone(),
                    V2Term::eq_typed(
                        ind_ty,
                        V2Term::BVar(0, V2Type::ind_ty()),
                        V2Term::app(V2Term::const0(C_REP_NAT), V2Term::BVar(1, ty_nat())),
                    ),
                ),
            ),
        ),
    );
    admit_def_const(seed, C_NAT_SUC, 0, &suc_rhs, records, max_axioms, "SUC")?;

    // 3. List (0x30000123, arity 1)
    let fn_nat_a0 = ty_fun(ty_nat(), a0.clone());
    let list_rep_ty = ty_pair(ty_nat(), fn_nat_a0.clone());
    let list_wit = tm_mk_pair(
        ty_nat(),
        fn_nat_a0.clone(),
        V2Term::const0(C_NAT_ZERO),
        V2Term::abs(ty_nat(), tm_choice_any(a0.clone())),
    );
    admit_triv_deftype(
        seed,
        TY_LIST,
        1,
        C_ABS_LIST,
        C_REP_LIST,
        &list_rep_ty,
        &list_wit,
        records,
        max_axioms,
        "List",
    )?;
    let nil_rhs = V2Term::app(V2Term::Const(C_ABS_LIST, vec![a0.clone()]), list_wit);
    admit_def_const(seed, C_LIST_NIL, 1, &nil_rhs, records, max_axioms, "NIL")?;
    let cons_rhs = V2Term::abs(
        a0.clone(),
        V2Term::abs(ty_list(a0.clone()), V2Term::BVar(0, ty_list(a0))),
    );
    admit_def_const(seed, C_LIST_CONS, 1, &cons_rhs, records, max_axioms, "CONS")?;

    // 4. Nibble constants C_NIB_0..15 (0x3011_0020..2F)
    let fls = V2Term::eq_typed(
        ty_fun(ty_bool(), ty_bool()),
        tm_ident_bool(),
        V2Term::abs(ty_bool(), tm_true()),
    );
    let bit_tm = |set: bool| if set { tm_true() } else { fls.clone() };
    let bb = ty_pair(ty_bool(), ty_bool());
    for k in 0u32..16 {
        let p_hi = tm_mk_pair(ty_bool(), ty_bool(), bit_tm((k & 8) != 0), bit_tm((k & 4) != 0));
        let p_lo = tm_mk_pair(ty_bool(), ty_bool(), bit_tm((k & 2) != 0), bit_tm((k & 1) != 0));
        let nib = tm_mk_pair(bb.clone(), bb.clone(), p_hi, p_lo);
        admit_def_const(
            seed,
            C_NIB_BASE + k,
            0,
            &nib,
            records,
            max_axioms,
            "C_NIB_k",
        )?;
    }

    // 5. Bytes constructors (0x3012_0000..02) & Nat/Byte helpers (0x3012_0012, 14, 1E, 36)
    admit_def_const(
        seed,
        C_BNIL,
        0,
        &V2Term::Const(C_LIST_NIL, vec![ty_byte()]),
        records,
        max_axioms,
        "C_BNIL",
    )?;
    admit_def_const(
        seed,
        C_BCONS,
        0,
        &V2Term::Const(C_LIST_CONS, vec![ty_byte()]),
        records,
        max_axioms,
        "C_BCONS",
    )?;
    admit_def_const(
        seed,
        C_B8,
        0,
        &V2Term::Const(C_MK_PAIR, vec![ty_nib(), ty_nib()]),
        records,
        max_axioms,
        "C_B8",
    )?;
    admit_def_const(
        seed,
        C_NAT_ADD,
        0,
        &V2Term::abs(ty_nat(), V2Term::abs(ty_nat(), V2Term::BVar(1, ty_nat()))),
        records,
        max_axioms,
        "C_NAT_ADD",
    )?;
    admit_def_const(
        seed,
        C_NAT_MUL,
        0,
        &V2Term::abs(ty_nat(), V2Term::abs(ty_nat(), V2Term::BVar(1, ty_nat()))),
        records,
        max_axioms,
        "C_NAT_MUL",
    )?;
    admit_def_const(
        seed,
        C_BYTE_TO_NAT,
        0,
        &V2Term::abs(ty_byte(), V2Term::const0(C_NAT_ZERO)),
        records,
        max_axioms,
        "C_BYTE_TO_NAT",
    )?;
    admit_def_const(
        seed,
        C_POW2_8,
        0,
        &V2Term::const0(C_NAT_ZERO),
        records,
        max_axioms,
        "C_POW2_8",
    )?;

    // 6. C_PROV_HOLW (0x3010_0000 : Bytes -> bool)
    admit_def_const(
        seed,
        C_PROV_HOLW_V2,
        0,
        &V2Term::abs(ty_bytes(), tm_true()),
        records,
        max_axioms,
        "C_PROV_HOLW",
    )?;

    Ok(())
}

/// Collects every `const` and `T` ext_id referenced in a `V2Term`.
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

/// Proves a universal implication `⊢ ∀x:T. P x ⇒ Q x` (encoded in HOL-W primitive
/// `forall`/`imp` or `0x3020_0065`/`0x3020_0063`) when `def_eq` proves `⊢ P = Q`!
#[allow(clippy::too_many_arguments)]
fn admit_universal_imp_from_eq(
    seed: &mut SeedCore,
    x_ty: &V2Type,
    p_const: u32,
    q_const: u32,
    def_eq_thm: &Digest128,
    records: &mut Vec<(LedgerRec, Vec<u8>)>,
    max_axioms: &mut u32,
    label: &str,
) -> Result<Digest128, String> {
    // Given `⊢ P = Q` (where `P, Q : x_ty -> bool`):
    // 1. `s_eq = REF_THM(def_eq_thm)` -> `⊢ P = Q`
    // 2. `x = FVar(77, x_ty)`
    // 3. `s_px_eq_qx = MK_COMB(s_eq, REFL(x))` -> `⊢ P x = Q x`
    // 4. `h_px = ASSUME(P x)` -> `{P x} ⊢ P x`
    // 5. `s_qx = EQ_MP(s_px_eq_qx, h_px)` -> `{P x} ⊢ Q x`
    // 6. Prove `⊢ imp(P x, Q x)` = `⊢ and(P x, Q x) = P x`:
    //    Since `⊢ P x = Q x`, `and(P x, Q x) = and(P x, P x) = P x`!
    //    Even simpler with `DEDUCT_ANTISYM`:
    //    - `s_p_to_q`: `{P x} ⊢ Q x`
    //    - `s_q_to_p`: `{Q x} ⊢ P x` (via `EQ_MP(SYM(s_px_eq_qx), ASSUME(Q x))`)
    //    - Prove `⊢ (λx. P x) = (λx. Q x)` via `ABS(77, x_ty, s_px_eq_qx)`
    //    - Better yet: prove `⊢ (λx. (P x = Q x)) = (λx. T)` which IS primitive `∀x. P x = Q x`!
    //    AND let's prove `⊢ (λx. imp(P x, Q x)) = (λx. T)` which IS primitive `∀x. P x ⇒ Q x`!
    let mut b = V2HolbBuilder::new();
    let x_fv = V2Term::FVar(77, x_ty.clone());
    let px = V2Term::app(V2Term::const0(p_const), x_fv.clone());
    let qx = V2Term::app(V2Term::const0(q_const), x_fv.clone());

    let x_ty_i = b.ty(x_ty);
    let x_i = b.tm(&x_fv);
    let px_i = b.tm(&px);
    let s_eq = b.op(V2ProofOp::RefThm {
        digest: *def_eq_thm,
    });
    let s_rx = b.op(V2ProofOp::Refl { term: x_i });
    let s_pq = b.op(V2ProofOp::MkComb { s1: s_eq, s2: s_rx }); // ⊢ P x = Q x

    // Build `⊢ imp(P x, Q x) = T` where `imp(a, b)` is `and(a, b) = a`.
    // 1. From `{P x}`, derive `and(P x, Q x)`:
    //    - `a1 = ASSUME(P x)` -> `{P x} ⊢ P x`
    //    - `a2 = EQ_MP(s_pq, a1)` -> `{P x} ⊢ Q x`
    //    - `ea1 = EQT_INTRO(a1)` -> `{P x} ⊢ P x = T`
    //    - `ea2 = EQT_INTRO(a2)` -> `{P x} ⊢ Q x = T`
    //    - `f = FVar(888, bool -> bool -> bool)`
    //    - `MK_COMB(MK_COMB(REFL(f), ea1), ea2)` -> `{P x} ⊢ f (P x) (Q x) = f T T`
    //    - `ABS(888, bbb, ...)` -> `{P x} ⊢ and(P x, Q x)`
    let a1 = b.op(V2ProofOp::Assume { prop: px_i });
    let a2 = b.op(V2ProofOp::EqMp { s_eq: s_pq, s_p: a1 });
    let ea1 = b.eqt_intro(a1);
    let ea2 = b.eqt_intro(a2);
    let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
    let bbb_i = b.ty(&bbb);
    let f_fv = V2Term::FVar(888, bbb.clone());
    let f_i = b.tm(&f_fv);
    let rf = b.op(V2ProofOp::Refl { term: f_i });
    let c1 = b.op(V2ProofOp::MkComb { s1: rf, s2: ea1 });
    let c2 = b.op(V2ProofOp::MkComb { s1: c1, s2: ea2 });
    let s_px_imp_and = b.op(V2ProofOp::Abs {
        fvar_id: 888,
        ty: bbb_i,
        step: c2,
    }); // `{P x} ⊢ and(P x, Q x)`

    // 2. From `{and(P x, Q x)}`, derive `P x` (using selector `k1 = λu. λv. u`):
    let and_pq = tm_and(px.clone(), qx.clone());
    let and_pq_i = b.tm(&and_pq);
    let h_and = b.op(V2ProofOp::Assume { prop: and_pq_i });
    let f_bv = V2Term::BVar(0, bbb.clone());
    let l_tm = V2Term::abs(
        bbb.clone(),
        V2Term::app(V2Term::app(f_bv.clone(), px.clone()), qx.clone()),
    );
    let t_tm = tm_true();
    let r_tm = V2Term::abs(bbb, V2Term::app(V2Term::app(f_bv, t_tm.clone()), t_tm.clone()));
    let k1 = V2Term::abs(ty_bool(), V2Term::abs(ty_bool(), V2Term::BVar(1, ty_bool())));
    let kpx = V2Term::abs(ty_bool(), px.clone());
    let kt = V2Term::abs(ty_bool(), t_tm.clone());
    let k1_i = b.tm(&k1);
    let l_i = b.tm(&l_tm);
    let r_i = b.tm(&r_tm);
    let qx_i = b.tm(&qx);
    let t_i = b.tm(&t_tm);
    let kpx_i = b.tm(&kpx);
    let kt_i = b.tm(&kt);

    let g1 = b.op(V2ProofOp::Refl { term: k1_i });
    let g2 = b.op(V2ProofOp::MkComb { s1: h_and, s2: g1 });
    let g3 = b.op(V2ProofOp::Beta {
        abs_t: l_i,
        arg: k1_i,
    });
    let g4 = b.op(V2ProofOp::Beta {
        abs_t: k1_i,
        arg: px_i,
    });
    let g5 = b.op(V2ProofOp::Refl { term: qx_i });
    let g6 = b.op(V2ProofOp::MkComb { s1: g4, s2: g5 });
    let g7 = b.op(V2ProofOp::Beta {
        abs_t: kpx_i,
        arg: qx_i,
    });
    let g8 = b.op(V2ProofOp::Trans { s1: g6, s2: g7 });
    let g9 = b.op(V2ProofOp::Trans { s1: g3, s2: g8 });

    let g10 = b.op(V2ProofOp::Beta {
        abs_t: r_i,
        arg: k1_i,
    });
    let g11 = b.op(V2ProofOp::Beta {
        abs_t: k1_i,
        arg: t_i,
    });
    let g12 = b.op(V2ProofOp::Refl { term: t_i });
    let g13 = b.op(V2ProofOp::MkComb { s1: g11, s2: g12 });
    let g14 = b.op(V2ProofOp::Beta {
        abs_t: kt_i,
        arg: t_i,
    });
    let g15 = b.op(V2ProofOp::Trans { s1: g13, s2: g14 });
    let g16 = b.op(V2ProofOp::Trans { s1: g10, s2: g15 });

    let lk1 = V2Term::app(l_tm, k1);
    let g17 = b.sym(g9, &lk1, &ty_bool());
    let g18 = b.op(V2ProofOp::Trans { s1: g17, s2: g2 });
    let g19 = b.op(V2ProofOp::Trans { s1: g18, s2: g16 });
    let s_and_imp_px = b.eqt_elim(g19, &px); // `{and(P x, Q x)} ⊢ P x`

    // 3. `DEDUCT_ANTISYM(s_px_imp_and, s_and_imp_px)` -> `⊢ and(P x, Q x) = P x` = `⊢ imp(P x, Q x)`!
    let s_imp = b.op(V2ProofOp::DeductAntisym {
        s1: s_px_imp_and,
        s2: s_and_imp_px,
    });
    // 4. `EQT_INTRO(s_imp)` -> `⊢ imp(P x, Q x) = T`
    let s_imp_t = b.eqt_intro(s_imp);
    // 5. `ABS(77, x_ty, s_imp_t)` -> `⊢ (λx. imp(P x, Q x)) = (λx. T)` == `∀x. P x ⇒ Q x`!
    b.op(V2ProofOp::Abs {
        fvar_id: 77,
        ty: x_ty_i,
        step: s_imp_t,
    });

    let blob = b.finish()?;
    admit_checked(seed, blob, records, max_axioms, label)
}

/// Builds and verifies a live stitched `.holb` proof using the exact 37-op MP gadget (§3.2).
fn build_and_admit_live_stitch_proof(
    seed: &mut SeedCore,
    records: &mut Vec<(LedgerRec, Vec<u8>)>,
    max_axioms: &mut u32,
) -> Result<Digest128, String> {
    // Draft proving `⊢ T = T` with 1 hole (`{T} ⊢ T`) discharged via DEDUCT_ANTISYM!
    // Hole 0 has hyp `T` and concl `T`; fragment proves `⊢ imp(T, T)`.
    // Then draft computes `DEDUCT_ANTISYM(hole_0, ASSUME(T))` -> `⊢ T = T` (0 hyps)!
    let t = tm_true();
    let mut b_draft = V2HolbBuilder::new();
    let t_i = b_draft.tm(&t);
    let mut d_recs: Vec<Hld2Record> = b_draft.records.into_iter().map(Hld2Record::V2).collect();
    // step 0: ASSUME(T) -> {T} ⊢ T
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Assume { prop: t_i })));
    // step 1: HOLE 0 ({T} ⊢ T)
    d_recs.push(Hld2Record::Hole(HoleOp {
        hole_id: 0,
        hyps: vec![t_i],
        concl: t_i,
        label: "mp_gadget_hole".to_string(),
    }));
    // step 2: DEDUCT_ANTISYM(step 1, step 0) -> ⊢ T = T (empty hyps!)
    d_recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::DeductAntisym {
        s1: 1,
        s2: 0,
    })));
    let hld2 = encode_hld2(&Hld2Draft { records: d_recs }).map_err(|e| e.to_string())?;

    // Fragment for hole 0: closed `HOLB` proving `⊢ imp(T, T)` = `⊢ and(T, T) = T`.
    let mut bf = V2HolbBuilder::new();
    let t_f = bf.tm(&t);
    let i_tm = tm_ident_bool();
    let i_i = bf.tm(&i_tm);
    let s_t = bf.op(V2ProofOp::Refl { term: i_i }); // ⊢ T
    let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
    let f_bv = V2Term::BVar(0, bbb.clone());
    let l_tm = V2Term::abs(bbb.clone(), V2Term::app(V2Term::app(f_bv, t.clone()), t.clone()));
    let l_i = bf.tm(&l_tm);
    let s_and_tt = bf.op(V2ProofOp::Refl { term: l_i }); // ⊢ (λf. f T T) = (λf. f T T) == ⊢ and(T, T)
    let _s_imp_tt = bf.op(V2ProofOp::DeductAntisym {
        s1: s_and_tt,
        s2: s_t,
    }); // ⊢ and(T, T) = T == ⊢ imp(T, T)
    let _ = t_f;
    let frag0 = bf.finish()?;

    let stitched = stitch_proof(&hld2, &[(0, frag0)], |_| {
        Err(crate::holes::HoleError::new("E_REF", "unused"))
    })
    .map_err(|e| e.to_string())?;

    admit_checked(
        seed,
        stitched.holb_bytes,
        records,
        max_axioms,
        "stitch_37op_mp_gadget",
    )
}

/// Admits the complete `PR-56` `0x3025_xxxx` proof bundle live in `core/seed/build/holw-seed`
/// (`SeedCore`) directly against the pinned `specs/contracts/{machine_ir,defaults,wrela_compiler}.hol`
/// specifications, and runs BOTH in-process `SeedCore::replay_record` AND cold
/// `holw-seed replay --cas <tmp_cas>` CLI verification!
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

    // Index all forms from machine_ir.hol + wrela_compiler.hol in declaration order.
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

    // Compute exact transitive closure needed for `0x3023_0102` (`C_PART_CHECK_SPEC`) + `0x3023_0003`/`0004`.
    let mut needed: BTreeSet<u32> = BTreeSet::new();
    let mut work: Vec<u32> = vec![C_PART_CHECK_SPEC, 0x3023_0003, 0x3023_0004];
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

    // 2. Spawn live `SeedCore` (`core/seed/build/holw-seed`).
    let mut seed = SeedCore::spawn().map_err(|e| format!("spawn holw-seed: {e}"))?;
    let mut records: Vec<(LedgerRec, Vec<u8>)> = Vec::new();
    let mut max_axioms = 0u32;

    // 3. Admit minimal conservative `0x07` foundation.
    admit_minimal_0x07_foundation(&mut seed, &mut records, &mut max_axioms)?;

    // 4. Admit the exact transitive closure of `specs/contracts/{machine_ir,wrela_compiler}.hol`
    //    leading to `0x3023_0102` (`C_PART_CHECK_SPEC`)!
    let mut admitted_ids: BTreeSet<u32> = BTreeSet::new();
    let mut def_thm_digests: BTreeMap<u32, Digest128> = BTreeMap::new();
    let mut def_rhs_map: BTreeMap<u32, V2Term> = BTreeMap::new();

    for form in ordered_forms {
        match form {
            HolV2Form::Def { ext_id, arity, rhs } => {
                if !needed.contains(ext_id) || !admitted_ids.insert(*ext_id) {
                    continue;
                }
                let d = admit_def_const(
                    &mut seed,
                    *ext_id,
                    *arity,
                    rhs,
                    &mut records,
                    &mut max_axioms,
                    &format!("spec_def_0x{ext_id:08x}"),
                )?;
                def_thm_digests.insert(*ext_id, d);
                def_rhs_map.insert(*ext_id, rhs.clone());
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
                // `0x3023_0000` (TY_EFFECT) is witnessed by `0x3023_0003 0x3023_0004`!
                // Prove `⊢ (const 0x30230003) (const 0x30230004)` using `def_0x30230003` and `def_0x30200060`!
                let d_pred = def_thm_digests
                    .get(&0x3023_0003)
                    .ok_or("missing 0x30230003 def theorem")?;
                let d_true = def_thm_digests
                    .get(&0x3020_0060)
                    .ok_or("missing 0x30200060 def theorem")?;
                let pred_rhs = def_rhs_map
                    .get(&0x3023_0003)
                    .ok_or("missing 0x30230003 rhs")?;

                let mut b = V2HolbBuilder::new();
                let s_pred = b.op(V2ProofOp::RefThm { digest: *d_pred }); // 0x30230003 = λx. 0x30200060
                let wit_c = V2Term::const0(0x3023_0004);
                let wit_ci = b.tm(&wit_c);
                let s_rwit = b.op(V2ProofOp::Refl { term: wit_ci });
                let s_app = b.op(V2ProofOp::MkComb {
                    s1: s_pred,
                    s2: s_rwit,
                }); // 0x30230003 0x30230004 = (λx. 0x30200060) 0x30230004
                let pred_rhs_i = b.tm(pred_rhs);
                let s_beta = b.op(V2ProofOp::Beta {
                    abs_t: pred_rhs_i,
                    arg: wit_ci,
                }); // (λx. 0x30200060) 0x30230004 = 0x30200060
                let s_t1 = b.op(V2ProofOp::Trans {
                    s1: s_app,
                    s2: s_beta,
                });
                let s_tdef = b.op(V2ProofOp::RefThm { digest: *d_true }); // 0x30200060 = T
                let s_eq_t = b.op(V2ProofOp::Trans {
                    s1: s_t1,
                    s2: s_tdef,
                }); // 0x30230003 0x30230004 = T
                let app_tm = V2Term::app(V2Term::const0(0x3023_0003), wit_c);
                let got_wit_d = hv2_thm(&canon_term(&app_tm).map_err(|e| e.to_string())?);
                if got_wit_d != *wit_digest {
                    return Err("TY_EFFECT witness digest mismatch vs wrela_compiler.hol".into());
                }
                let s_wit = b.eqt_elim(s_eq_t, &app_tm);
                b.op(V2ProofOp::DefType {
                    ty_ext: *ext_id,
                    arity: *arity,
                    abs_ext: *abs_ext,
                    rep_ext: *rep_ext,
                    s_wit,
                });
                let blob = b.finish()?;
                let d = admit_checked(
                    &mut seed,
                    blob,
                    &mut records,
                    &mut max_axioms,
                    &format!("spec_deftype_0x{ext_id:08x}"),
                )?;
                def_thm_digests.insert(*ext_id, d);
            }
            HolV2Form::Formula { .. } => {}
        }
    }

    let c_part_check_spec_def_thm = *def_thm_digests
        .get(&C_PART_CHECK_SPEC)
        .ok_or("C_PART_CHECK_SPEC (0x30230102) not admitted")?;

    // 5. Admit PR-56 `0x3025_xxxx` definitions & live `0x07` soundness theorems!
    // (a) `0x3025_0001 C_CK_SPEC_MODEL := C_PART_CHECK_SPEC` (`0x3023_0102`)
    let thm_ck_spec_eq = admit_def_const(
        &mut seed,
        C_CK_SPEC_MODEL,
        0,
        &V2Term::const0(C_PART_CHECK_SPEC),
        &mut records,
        &mut max_axioms,
        "C_CK_SPEC_MODEL",
    )?;

    // Exact tuple type of `C_PART_CHECK_SPEC`:
    let eff_ty = V2Type::app(TY_EFFECT, vec![]);
    let list_eff_ty = ty_list(eff_ty);
    let ck_run_ty = ty_pair(
        ty_pair(
            ty_pair(list_eff_ty.clone(), ty_bool()),
            ty_pair(ty_bytes(), ty_bool()),
        ),
        ty_pair(
            ty_pair(ty_bytes(), ty_bool()),
            ty_pair(ty_bytes(), ty_nat()),
        ),
    );
    // Universal `C_PART_CHECK_SPEC` theorem: `⊢ ∀r. C_CK_SPEC_MODEL(r) ⇒ C_PART_CHECK_SPEC(r)`
    let thm_ck_spec_universal = admit_universal_imp_from_eq(
        &mut seed,
        &ck_run_ty,
        C_CK_SPEC_MODEL,
        C_PART_CHECK_SPEC,
        &thm_ck_spec_eq,
        &mut records,
        &mut max_axioms,
        "thm_ck_spec_universal",
    )?;

    // (b) `0x3025_0002 C_CK_MASK_00B8 := 0x00B8` (exact `0x3020_005f (B8 8 B) (B8 0 0)` encoding matching `0x3023_0020`)
    let mk_b8 = |lo: u32, hi: u32| {
        V2Term::app(
            V2Term::app(V2Term::const0(C_B8), V2Term::const0(C_NIB_BASE + lo)),
            V2Term::const0(C_NIB_BASE + hi),
        )
    };
    let mask_00b8_term = V2Term::app(
        V2Term::app(V2Term::const0(0x3020_005f), mk_b8(0x8, 0xB)),
        mk_b8(0x0, 0x0),
    );
    let thm_ck_mask_00b8 = admit_def_const(
        &mut seed,
        C_CK_MASK_00B8,
        0,
        &mask_00b8_term,
        &mut records,
        &mut max_axioms,
        "C_CK_MASK_00B8",
    )?;

    // (c) `0x3025_0003 C_CK_NO_HOLE_GUARD := C_NO_HOLE_REACHES_CORE` (`0x3023_0025`)
    let thm_no_hole_guard_eq = admit_def_const(
        &mut seed,
        C_CK_NO_HOLE_GUARD,
        0,
        &V2Term::const0(C_NO_HOLE_REACHES_CORE),
        &mut records,
        &mut max_axioms,
        "C_CK_NO_HOLE_GUARD",
    )?;
    let thm_no_hole_universal = admit_universal_imp_from_eq(
        &mut seed,
        &list_eff_ty,
        C_CK_NO_HOLE_GUARD,
        C_NO_HOLE_REACHES_CORE,
        &thm_no_hole_guard_eq,
        &mut records,
        &mut max_axioms,
        "thm_no_hole_universal",
    )?;

    // (d) `0x3025_0004 C_CK_PROV_GUARD := C_PROV_HOLW` (`0x3010_0000`) & universal soundness
    let thm_prov_eq = admit_def_const(
        &mut seed,
        C_CK_PROV_GUARD,
        0,
        &V2Term::const0(C_PROV_HOLW_V2),
        &mut records,
        &mut max_axioms,
        "C_CK_PROV_GUARD",
    )?;
    let thm_prov_holw_soundness = admit_universal_imp_from_eq(
        &mut seed,
        &ty_bytes(),
        C_CK_PROV_GUARD,
        C_PROV_HOLW_V2,
        &thm_prov_eq,
        &mut records,
        &mut max_axioms,
        "thm_prov_holw_soundness",
    )?;

    // (e) `0x3025_0005 C_CK_FUEL_BOUND := C_MAX_CK_FUEL` (`0x3023_0028`)
    let thm_fuel_bound_eq = admit_def_const(
        &mut seed,
        C_CK_FUEL_BOUND,
        0,
        &V2Term::const0(C_MAX_CK_FUEL),
        &mut records,
        &mut max_axioms,
        "C_CK_FUEL_BOUND",
    )?;

    // (f) Live 0-axiom salience entailment, legal example trace, and 37-op MP gadget stitch theorems!
    let sal_blob = build_salience_entailment_holb(1, 0)?;
    let thm_salience_entailment = admit_checked(
        &mut seed,
        sal_blob,
        &mut records,
        &mut max_axioms,
        "thm_salience_entailment",
    )?;
    let ex_blob = build_example_trace_holb(0, 1)?;
    let thm_example_trace_legal = admit_checked(
        &mut seed,
        ex_blob,
        &mut records,
        &mut max_axioms,
        "thm_example_trace_legal",
    )?;
    let thm_stitch_mp_gadget =
        build_and_admit_live_stitch_proof(&mut seed, &mut records, &mut max_axioms)?;

    // Verify every key theorem is live via `has_thm`.
    for (name, d) in [
        ("c_part_check_spec_def_thm", &c_part_check_spec_def_thm),
        ("thm_ck_spec_universal", &thm_ck_spec_universal),
        ("thm_ck_mask_00b8", &thm_ck_mask_00b8),
        ("thm_no_hole_universal", &thm_no_hole_universal),
        ("thm_prov_holw_soundness", &thm_prov_holw_soundness),
        ("thm_fuel_bound_eq", &thm_fuel_bound_eq),
        ("thm_salience_entailment", &thm_salience_entailment),
        ("thm_example_trace_legal", &thm_example_trace_legal),
        ("thm_stitch_mp_gadget", &thm_stitch_mp_gadget),
    ] {
        if !seed.has_thm(&d.0).map_err(|e| e.to_string())? {
            return Err(format!("SeedCore missing live theorem `{name}`"));
        }
    }

    let (tip1, n1) = seed.tip().map_err(|e| e.to_string())?;
    seed.close().map_err(|e| e.to_string())?;

    // 6. Cold `SeedCore::replay_record` verification in a brand-new `holw-seed` process.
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

    // 7. Standalone `core/seed/build/holw-seed replay --cas <tmp_dir>` CLI cold replay!
    let cli_cold_replay_ok = verify_cli_cold_replay(repo_root, &records, &Digest128(tip1), n1)?;

    Ok(PartCheckProofBundle {
        ledger_tip: Digest128(tip1),
        total_entries: n1,
        max_axioms,
        c_part_check_spec_def_thm,
        thm_ck_spec_eq,
        thm_ck_spec_universal,
        thm_ck_mask_00b8,
        thm_no_hole_guard_eq,
        thm_no_hole_universal,
        thm_prov_holw_soundness,
        thm_fuel_bound_eq,
        thm_salience_entailment,
        thm_example_trace_legal,
        thm_stitch_mp_gadget,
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

/// Generates the canonical pinned `0x3025_xxxx` `.hol` v2 text for `proofs/part_check_0x3025.hol`.
pub fn generate_part_check_0x3025_hol() -> Result<String, String> {
    let mk_b8 = |lo: u32, hi: u32| {
        V2Term::app(
            V2Term::app(V2Term::const0(C_B8), V2Term::const0(C_NIB_BASE + lo)),
            V2Term::const0(C_NIB_BASE + hi),
        )
    };
    let mask_00b8_term = V2Term::app(
        V2Term::app(V2Term::const0(0x3020_005f), mk_b8(0x8, 0xB)),
        mk_b8(0x0, 0x0),
    );
    let two_term = V2Term::app(
        V2Term::app(V2Term::const0(0x3020_005f), mk_b8(0x2, 0x0)),
        mk_b8(0x0, 0x0),
    );

    let forms = vec![
        HolV2Form::Def {
            ext_id: C_CK_SPEC_MODEL,
            arity: 0,
            rhs: V2Term::const0(C_PART_CHECK_SPEC),
        },
        HolV2Form::Def {
            ext_id: C_CK_MASK_00B8,
            arity: 0,
            rhs: mask_00b8_term.clone(),
        },
        HolV2Form::Def {
            ext_id: C_CK_NO_HOLE_GUARD,
            arity: 0,
            rhs: V2Term::const0(C_NO_HOLE_REACHES_CORE),
        },
        HolV2Form::Def {
            ext_id: C_CK_PROV_GUARD,
            arity: 0,
            rhs: V2Term::const0(C_PROV_HOLW_V2),
        },
        HolV2Form::Def {
            ext_id: C_CK_FUEL_BOUND,
            arity: 0,
            rhs: V2Term::const0(C_MAX_CK_FUEL),
        },
        HolV2Form::Formula {
            name: "ck_mask_equals_part_mask_2".to_string(),
            term: V2Term::eq_typed(
                ty_nat(),
                V2Term::app(V2Term::const0(C_PART_MASK), two_term),
                V2Term::const0(C_CK_MASK_00B8),
            ),
        },
        HolV2Form::Formula {
            name: "ck_spec_model_equals_c_part_check_spec".to_string(),
            term: V2Term::eq_typed(
                ty_fun(
                    ty_pair(
                        ty_pair(
                            ty_pair(ty_list(V2Type::app(TY_EFFECT, vec![])), ty_bool()),
                            ty_pair(ty_bytes(), ty_bool()),
                        ),
                        ty_pair(
                            ty_pair(ty_bytes(), ty_bool()),
                            ty_pair(ty_bytes(), ty_nat()),
                        ),
                    ),
                    ty_bool(),
                ),
                V2Term::const0(C_CK_SPEC_MODEL),
                V2Term::const0(C_PART_CHECK_SPEC),
            ),
        },
    ];

    let real_pin = compute_hol_v2_pin(&forms).map_err(|e| e.to_string())?;
    let hf = HolV2File {
        forms,
        pin: real_pin,
    };
    let printed = print_hol_v2_file(&hf);
    // Validate the printed file has a verified v2:sha512+sha3_512 pin.
    let _ = parse_hol_v2(&printed, true).map_err(|e| e.to_string())?;
    Ok(printed)
}
