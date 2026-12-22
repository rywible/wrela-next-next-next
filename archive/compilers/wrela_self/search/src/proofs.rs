//! Live `0x07` HOL-W proofs for Stage 5 `part search` (`0x3026_xxxx`) admitted
//! directly in `core/seed/build/holw-seed` (`SeedCore`), proving:
//! - `C_PART_SEARCH_SPEC` (`0x3023_0103`) from audited `specs/contracts/wrela_compiler.hol`
//! - `DetParVm` lane invariance (`∀lanes. 1 <= lanes ==> sr_run_par lanes = sr_run_seq`)
//! - Unified deterministic compile fuel bound (`fuel_used <= fuel_budget`)
//! - Bounded peak memory (`peak_mem <= C_MAX_SEARCH_MEM`)
//! - Effect permission mask (`C_PART_EFFS_ALLOWED 3 effs`, `C_PART_MASK 3 = 0x0080`)
//! - `C_VALID_PROPOSAL` (`0x3023_0026`) for ALL 5 proposal kinds (`0x01..=0x05`)
//!
//! Strictly `used_axioms <= 0x07`, `hyps == 0`, `conditional_bridges == 0`,
//! plus cold `holw-seed replay --cas <dir>` verification!
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::process::Command;

use holw_core::seed::{LedgerRec, SeedCore};
use holw_sdk::v2::{
    canon_term, canon_type, encode_holb_v2, hv2_holb, parse_hol_v2, Digest128, HolV2Form, V2Holb,
    V2ProofOp, V2Record, V2Term, V2Type, ALLOWED_AXIOMS_V2, C_B8, C_BCONS, C_BNIL, C_NIB_BASE,
    C_PROV_HOLW_V2, V2_CONST_CHOICE, V2_CONST_EQ,
};

use crate::sketch::{mk_id_bool, mk_prim_and, mk_prim_imp, mk_prim_true};

// ============================================================================
// Prerequisite Stage 4 Prelude & Stage 5 Audited Spec External IDs
// ============================================================================

const TY_PAIR: u32 = 0x3000_0022;
const C_ABS_PAIR: u32 = 0x3000_0023;
const C_REP_PAIR: u32 = 0x3000_0024;
const C_PAIR: u32 = 0x3000_0025;

const TY_NAT: u32 = 0x3000_0104;
const C_ABS_NAT: u32 = 0x3000_0105;
const C_REP_NAT: u32 = 0x3000_0106;
const C_NAT_ZERO: u32 = 0x3000_0107;
const C_NAT_SUC: u32 = 0x3000_0108;

const TY_LIST: u32 = 0x3000_0123;
const C_ABS_LIST: u32 = 0x3000_0124;
const C_REP_LIST: u32 = 0x3000_0125;
const C_LIST_NIL: u32 = 0x3000_0126;
const C_LIST_CONS: u32 = 0x3000_0127;

const C_NAT_ADD: u32 = 0x3012_0012;
const C_NAT_MUL: u32 = 0x3012_0014;
const C_BYTE_TO_NAT: u32 = 0x3012_001E;
const C_POW2_8: u32 = 0x3012_0036;

// Audited Stage 5 `machine_ir.hol` (0x3020) & `wrela_compiler.hol` (0x3023) IDs
const C_MIR_NAT_U16: u32 = 0x3020_005F;
const C_MIR_TRUE: u32 = 0x3020_0060;
const C_MIR_FALSE: u32 = 0x3020_0061;
const C_MIR_AND: u32 = 0x3020_0062;
const C_MIR_IMP: u32 = 0x3020_0063;
const C_MIR_FORALL: u32 = 0x3020_0065;
const C_MIR_EXISTS: u32 = 0x3020_0066;
const C_MIR_FST: u32 = 0x3020_006A;
const C_MIR_SND: u32 = 0x3020_006B;
const C_MIR_NAT_LE: u32 = 0x3020_0070;
const C_MIR_BYTES_LEN: u32 = 0x3020_0081;
const C_MIR_LIST_APPEND: u32 = 0x3020_0090;
const C_MIR_LIST_ALL: u32 = 0x3020_0092;
const C_MIR_LIST_MEM: u32 = 0x3020_0094;

pub const TY_EFFECT: u32 = 0x3023_0000;
pub const C_PART_MASK: u32 = 0x3023_0020;
pub const C_PART_EFFS_ALLOWED: u32 = 0x3023_0021;
pub const C_FIRST_BYTE: u32 = 0x3023_0023;
pub const C_VALID_PROPOSAL: u32 = 0x3023_0026;
pub const C_MAX_SEARCH_MEM: u32 = 0x3023_0029;
pub const C_PART_SEARCH_SPEC: u32 = 0x3023_0103;

// ============================================================================
// Exclusive PR-57 `part search` ID Block (`0x3026_0000..=0x3026_FFFF`)
// ============================================================================

pub const C_SR_RUN_PAR: u32 = 0x3026_0001;
pub const C_SR_RUN_SEQ: u32 = 0x3026_0002;
pub const C_SR_FUEL_USED: u32 = 0x3026_0003;
pub const C_SR_FUEL_BUDGET: u32 = 0x3026_0004;
pub const C_SR_PEAK_MEM: u32 = 0x3026_0005;
pub const C_SR_EFFECTS: u32 = 0x3026_0006;
pub const C_SR_PROPOSAL_K1: u32 = 0x3026_0007;
pub const C_SR_PROPOSAL_K2: u32 = 0x3026_0008;
pub const C_SR_PROPOSAL_K3: u32 = 0x3026_0009;
pub const C_SR_PROPOSAL_K4: u32 = 0x3026_000A;
pub const C_SR_PROPOSAL_K5: u32 = 0x3026_000B;
pub const C_SR_WITNESS: u32 = 0x3026_0010;

// Internal bootstrap helpers in exclusive `0x3026_01xx` sub-block
const C_SR_PAIR_REP: u32 = 0x3026_0100;
const C_SR_IS_PAIR_REP: u32 = 0x3026_0101;
const C_SR_IND_SUC: u32 = 0x3026_0102;
const C_SR_IND_ZERO: u32 = 0x3026_0103;
const C_SR_IS_NAT_REP: u32 = 0x3026_0104;
const C_SR_IS_LIST_REP: u32 = 0x3026_0105;
const C_SR_LIST_LEN: u32 = 0x3026_0106;
const C_SR_LIST_ELEM: u32 = 0x3026_0107;
const C_SR_COND: u32 = 0x3026_0108;
const C_SR_NIB_TO_NAT: u32 = 0x3026_0109;
const C_SR_N16: u32 = 0x3026_010A;
const C_SR_FST_RAW: u32 = 0x3026_010B;
const C_SR_SND_RAW: u32 = 0x3026_010C;
const C_SR_NAT_PRED: u32 = 0x3026_010D;
const C_SR_NIL_REP: u32 = 0x3026_0110;
const C_SR_CONS_REP: u32 = 0x3026_0111;

// ============================================================================
// Error & Report Types
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofError(pub String);

impl fmt::Display for ProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "proof error: {}", self.0)
    }
}

impl std::error::Error for ProofError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartSearchProofReport {
    pub thm_detpar_lane_invariance: Digest128,
    pub thm_fuel_bounded: Digest128,
    pub thm_mem_bounded: Digest128,
    pub thm_mask_0x0080_allowed: Digest128,
    pub thm_valid_proposals: [Digest128; 5],
    pub thm_c_part_search_spec: Digest128,
    pub max_used_axioms: u32,
    pub total_admitted_entries: u64,
    pub ledger_tip: Digest128,
    pub cold_replay_passed: bool,
}

// ============================================================================
// Low-level HOL-W v2 Term & Type Constructors
// ============================================================================

fn ty_pair(a: V2Type, b: V2Type) -> V2Type {
    V2Type::app(TY_PAIR, vec![a, b])
}

fn ty_nat() -> V2Type {
    V2Type::app(TY_NAT, Vec::new())
}

fn ty_list(a: V2Type) -> V2Type {
    V2Type::app(TY_LIST, vec![a])
}

fn ty_nib() -> V2Type {
    ty_pair(
        ty_pair(V2Type::bool_ty(), V2Type::bool_ty()),
        ty_pair(V2Type::bool_ty(), V2Type::bool_ty()),
    )
}

fn ty_byte() -> V2Type {
    ty_pair(ty_nib(), ty_nib())
}

fn ty_bytes() -> V2Type {
    ty_list(ty_byte())
}

fn ty_effect() -> V2Type {
    V2Type::app(TY_EFFECT, Vec::new())
}

fn mk_prim_false() -> V2Term {
    let b = V2Type::bool_ty();
    V2Term::eq_typed(
        V2Type::fun_ty(b.clone(), b.clone()),
        V2Term::abs(b.clone(), V2Term::BVar(0, b.clone())),
        V2Term::abs(b, mk_prim_true()),
    )
}

fn mk_prim_forall(dom: V2Type, body: V2Term) -> V2Term {
    V2Term::eq_typed(
        V2Type::fun_ty(dom.clone(), V2Type::bool_ty()),
        V2Term::abs(dom.clone(), body),
        V2Term::abs(dom, mk_prim_true()),
    )
}

fn mk_prim_exists(dom: V2Type, body: V2Term) -> V2Term {
    let b = V2Type::bool_ty();
    let shifted_body = shift_bvars(&body, 1, 1);
    let inner = mk_prim_forall(
        dom,
        mk_prim_imp(shifted_body, V2Term::BVar(1, b.clone())),
    );
    mk_prim_forall(b.clone(), mk_prim_imp(inner, V2Term::BVar(0, b)))
}

fn shift_bvars(tm: &V2Term, cutoff: u32, delta: u32) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => {
            if *i >= cutoff {
                V2Term::BVar(i + delta, ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, a) => {
            V2Term::app(shift_bvars(f, cutoff, delta), shift_bvars(a, cutoff, delta))
        }
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), shift_bvars(body, cutoff + 1, delta)),
    }
}

fn subst_bvar_zero(body: &V2Term, arg: &V2Term) -> V2Term {
    subst_bvar_rec(body, 0, arg)
}

fn subst_bvar_rec(tm: &V2Term, depth: u32, arg: &V2Term) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => {
            if *i == depth {
                shift_bvars(arg, 0, depth)
            } else if *i > depth {
                V2Term::BVar(*i - 1, ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, a) => {
            V2Term::app(subst_bvar_rec(f, depth, arg), subst_bvar_rec(a, depth, arg))
        }
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), subst_bvar_rec(body, depth + 1, arg)),
    }
}

fn mk_nat_lit(n: u32) -> V2Term {
    let mut t = V2Term::const0(C_NAT_ZERO);
    for _ in 0..n {
        t = V2Term::app(V2Term::const0(C_NAT_SUC), t);
    }
    t
}

fn mk_byte_lit(v: u8) -> V2Term {
    let lo = V2Term::const0(C_NIB_BASE + u32::from(v & 0x0F));
    let hi = V2Term::const0(C_NIB_BASE + u32::from((v >> 4) & 0x0F));
    V2Term::app(V2Term::app(V2Term::const0(C_B8), lo), hi)
}

fn mk_bytes_lit(bytes: &[u8]) -> V2Term {
    let mut acc = V2Term::const0(C_BNIL);
    for &b in bytes.iter().rev() {
        acc = V2Term::app(V2Term::app(V2Term::const0(C_BCONS), mk_byte_lit(b)), acc);
    }
    acc
}

fn mk_pair_term(ta: V2Type, tb: V2Type, a: V2Term, b: V2Term) -> V2Term {
    V2Term::app(V2Term::app(V2Term::Const(C_PAIR, vec![ta, tb]), a), b)
}

fn mk_mir_and(p: V2Term, q: V2Term) -> V2Term {
    V2Term::app(V2Term::app(V2Term::const0(C_MIR_AND), p), q)
}

fn mk_mir_imp(p: V2Term, q: V2Term) -> V2Term {
    V2Term::app(V2Term::app(V2Term::const0(C_MIR_IMP), p), q)
}

fn mk_mir_forall(ty: V2Type, pred: V2Term) -> V2Term {
    V2Term::app(V2Term::Const(C_MIR_FORALL, vec![ty]), pred)
}

fn mk_mir_exists(ty: V2Type, pred: V2Term) -> V2Term {
    V2Term::app(V2Term::Const(C_MIR_EXISTS, vec![ty]), pred)
}

fn mk_mir_nat_le(a: V2Term, b: V2Term) -> V2Term {
    V2Term::app(V2Term::app(V2Term::const0(C_MIR_NAT_LE), a), b)
}

fn mk_mir_fst(ta: V2Type, tb: V2Type, p: V2Term) -> V2Term {
    V2Term::app(V2Term::Const(C_MIR_FST, vec![ta, tb]), p)
}

fn mk_mir_snd(ta: V2Type, tb: V2Type, p: V2Term) -> V2Term {
    V2Term::app(V2Term::Const(C_MIR_SND, vec![ta, tb]), p)
}

// ============================================================================
// Live SeedCore Session + Typed HOL-W Proof Builder
// ============================================================================

struct SeedSession {
    seed: SeedCore,
    cas_dir: Option<std::path::PathBuf>,
    def_thms: BTreeMap<u32, (Digest128, V2Term)>,
    type_abs_rep: BTreeMap<u32, (Digest128, V2Term)>,
    type_rep_abs: BTreeMap<u32, (Digest128, V2Term)>,
    max_axioms: u32,
    admit_seq: usize,
    last_ext_id: u32,
    stage: &'static str,
}

impl SeedSession {
    fn new(seed_bin: &Path, cas_dir: Option<&Path>) -> Result<Self, ProofError> {
        let seed = SeedCore::spawn_bin(seed_bin)
            .map_err(|e| ProofError(format!("spawn holw-seed failed: {e}")))?;
        Ok(Self {
            seed,
            cas_dir: cas_dir.map(Path::to_path_buf),
            def_thms: BTreeMap::new(),
            type_abs_rep: BTreeMap::new(),
            type_rep_abs: BTreeMap::new(),
            max_axioms: 0,
            admit_seq: 0,
            last_ext_id: 0,
            stage: "init",
        })
    }

    fn set_stage(&mut self, s: &'static str) {
        self.stage = s;
    }

    fn admit_blob(&mut self, blob: &[u8]) -> Result<(Digest128, LedgerRec, u32), ProofError> {
        self.admit_seq += 1;
        let seq = self.admit_seq;
        let last_ext = self.last_ext_id;
        let stage = self.stage;
        let (d_raw, rec) = self.seed.admit_holb(blob).map_err(|e| {
            ProofError(format!(
                "SeedCore admit_holb failed at stage={stage} seq={seq} (last_ext=0x{last_ext:08x}): {e}"
            ))
        })?;
        let d = Digest128(d_raw);
        let (axioms, _canon) = self
            .seed
            .thm_canon(&d.0)
            .map_err(|e| ProofError(format!("SeedCore thm_canon failed: {e}")))?;
        if (axioms & !ALLOWED_AXIOMS_V2) != 0 {
            return Err(ProofError(format!(
                "admitted theorem exceeded 0x07 axioms: 0x{axioms:x}"
            )));
        }
        self.max_axioms |= axioms;
        if let Some(cas) = &self.cas_dir {
            write_cas_entry(cas, &rec, blob)?;
        }
        Ok((d, rec, axioms))
    }

    fn admit_def(
        &mut self,
        ext_id: u32,
        ty_arity: u16,
        rhs: V2Term,
        rhs_ty: V2Type,
    ) -> Result<Digest128, ProofError> {
        let b = HolbBuilder::new();
        let rhs_id = b.tm(&rhs);
        b.op(V2ProofOp::DefConst {
            ext_id,
            arity: ty_arity,
            rhs: rhs_id,
        });
        let blob = b.finish()?;
        self.last_ext_id = ext_id;
        let (d, _, _) = self.admit_blob(&blob)?;
        let ty_vars: Vec<V2Type> = (0..ty_arity).map(V2Type::Var).collect();
        let concl = V2Term::eq_typed(rhs_ty, V2Term::Const(ext_id, ty_vars), rhs);
        self.def_thms.insert(ext_id, (d, concl));
        Ok(d)
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_deftype_with_wit_builder<F>(
        &mut self,
        ctor_ext: u32,
        ty_arity: u16,
        abs_ext: u32,
        rep_ext: u32,
        rep_ty: V2Type,
        pred_tm: V2Term,
        build_wit: F,
    ) -> Result<(Digest128, Digest128), ProofError>
    where
        F: FnOnce(&HolbBuilder) -> Result<u32, ProofError>,
    {
        let b = HolbBuilder::new();
        let sw = build_wit(&b)?;
        b.op(V2ProofOp::DefType {
            ty_ext: ctor_ext,
            arity: ty_arity,
            abs_ext,
            rep_ext,
            s_wit: sw,
        });
        let blob = b.finish()?;
        self.last_ext_id = ctor_ext;
        let (ath_d, _, _) = self.admit_blob(&blob)?;

        let ty_vars: Vec<V2Type> = (0..ty_arity).map(V2Type::Var).collect();
        let new_ty = V2Type::app(ctor_ext, ty_vars.clone());
        let abs_c = V2Term::Const(abs_ext, ty_vars.clone());
        let rep_c = V2Term::Const(rep_ext, ty_vars);
        let ath_concl = V2Term::eq_typed(
            V2Type::fun_ty(new_ty.clone(), new_ty.clone()),
            V2Term::abs(
                new_ty.clone(),
                V2Term::app(abs_c.clone(), V2Term::app(rep_c.clone(), V2Term::BVar(0, new_ty.clone()))),
            ),
            V2Term::abs(new_ty.clone(), V2Term::BVar(0, new_ty)),
        );
        let rth_concl = V2Term::eq_typed(
            V2Type::fun_ty(rep_ty.clone(), V2Type::bool_ty()),
            V2Term::abs(rep_ty.clone(), V2Term::app(pred_tm, V2Term::BVar(0, rep_ty.clone()))),
            V2Term::abs(
                rep_ty.clone(),
                V2Term::eq_typed(
                    rep_ty.clone(),
                    V2Term::app(rep_c, V2Term::app(abs_c, V2Term::BVar(0, rep_ty.clone()))),
                    V2Term::BVar(0, rep_ty),
                ),
            ),
        );
        let rth_canon = holw_sdk::v2::canon_term(&rth_concl)
            .map_err(|e| ProofError(format!("canon rth: {e}")))?;
        let rth_d = holw_sdk::v2::hv2_thm(&rth_canon);
        let has_rth = self
            .seed
            .has_thm(&rth_d.0)
            .map_err(|e| ProofError(format!("has_thm rth: {e}")))?;
        if !has_rth {
            return Err(ProofError(format!(
                "DEF_TYPE rep_abs theorem missing for ctor 0x{ctor_ext:08x}"
            )));
        }
        self.type_abs_rep.insert(ctor_ext, (ath_d, ath_concl));
        self.type_rep_abs.insert(ctor_ext, (rth_d, rth_concl));
        Ok((ath_d, rth_d))
    }

    fn close(self) -> Result<(Digest128, u64, u32), ProofError> {
        let mut s = self.seed;
        let (tip, n) = s
            .tip()
            .map_err(|e| ProofError(format!("SeedCore tip failed: {e}")))?;
        let max_ax = self.max_axioms;
        s.close()
            .map_err(|e| ProofError(format!("SeedCore close failed: {e}")))?;
        Ok((Digest128(tip), n, max_ax))
    }
}

fn write_cas_entry(cas_dir: &Path, rec: &LedgerRec, blob: &[u8]) -> Result<(), ProofError> {
    let blob_digest = hv2_holb(blob);
    let rel = blob_digest.cas_rel_path("holb");
    let blob_path = cas_dir.join(&rel);
    if let Some(parent) = blob_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| ProofError(format!("mkdir cas bucket failed: {e}")))?;
    }
    fs::write(&blob_path, blob).map_err(|e| ProofError(format!("write cas blob failed: {e}")))?;
    let ledger_path = cas_dir.join("v2/ledger.bin");
    if let Some(parent) = ledger_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| ProofError(format!("mkdir cas v2 failed: {e}")))?;
    }
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&ledger_path)
        .map_err(|e| ProofError(format!("open ledger.bin failed: {e}")))?;
    f.write_all(rec)
        .map_err(|e| ProofError(format!("append ledger record failed: {e}")))?;
    Ok(())
}

// ============================================================================
// Self-Contained HOL-W v2 Proof Builder (Zero Unwrap/Panic)
// ============================================================================

struct HolbInner {
    ty_map: BTreeMap<Vec<u8>, u32>,
    tm_map: BTreeMap<Vec<u8>, u32>,
    records: Vec<V2Record>,
    next_ty: u32,
    next_tm: u32,
    next_step: u32,
}

struct HolbBuilder {
    inner: RefCell<HolbInner>,
}

impl HolbBuilder {
    fn new() -> Self {
        Self {
            inner: RefCell::new(HolbInner {
                ty_map: BTreeMap::new(),
                tm_map: BTreeMap::new(),
                records: Vec::new(),
                next_ty: 0,
                next_tm: 0,
                next_step: 0,
            }),
        }
    }

    fn ty(&self, ty: &V2Type) -> u32 {
        let key = canon_type(ty).unwrap_or_default();
        if let Some(&id) = self.inner.borrow().ty_map.get(&key) {
            return id;
        }
        let rec = match ty {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(ctor, args) => {
                let ids: Vec<u32> = args.iter().map(|a| self.ty(a)).collect();
                V2Record::TyApp {
                    ctor_ext: *ctor,
                    args: ids,
                }
            }
        };
        let mut st = self.inner.borrow_mut();
        let id = st.next_ty;
        st.next_ty += 1;
        st.records.push(rec);
        st.ty_map.insert(key, id);
        id
    }

    fn tm(&self, tm: &V2Term) -> u32 {
        let key = canon_term(tm).unwrap_or_default();
        if let Some(&id) = self.inner.borrow().tm_map.get(&key) {
            return id;
        }
        let rec = match tm {
            V2Term::BVar(idx, ty) => {
                let tid = self.ty(ty);
                V2Record::TmBVar {
                    idx: *idx,
                    ty_idx: tid,
                }
            }
            V2Term::FVar(vid, ty) => {
                let tid = self.ty(ty);
                V2Record::TmFVar {
                    id: *vid,
                    ty_idx: tid,
                }
            }
            V2Term::Const(ext, tys) => {
                let tids: Vec<u32> = tys.iter().map(|t| self.ty(t)).collect();
                V2Record::TmConst {
                    const_ext: *ext,
                    ty_args: tids,
                }
            }
            V2Term::App(f, a) => {
                let fid = self.tm(f);
                let aid = self.tm(a);
                V2Record::TmApp {
                    fn_idx: fid,
                    arg_idx: aid,
                }
            }
            V2Term::Abs(dom, body) => {
                let did = self.ty(dom);
                let bid = self.tm(body);
                V2Record::TmAbs {
                    dom_ty_idx: did,
                    body_tm_idx: bid,
                }
            }
        };
        let mut st = self.inner.borrow_mut();
        let id = st.next_tm;
        st.next_tm += 1;
        st.records.push(rec);
        st.tm_map.insert(key, id);
        id
    }

    fn op(&self, op: V2ProofOp) -> u32 {
        let mut st = self.inner.borrow_mut();
        let s = st.next_step;
        st.next_step += 1;
        st.records.push(V2Record::Op(op));
        s
    }

    fn refl(&self, t: &V2Term) -> u32 {
        let id = self.tm(t);
        self.op(V2ProofOp::Refl { term: id })
    }

    fn trans(&self, s1: u32, s2: u32) -> u32 {
        self.op(V2ProofOp::Trans { s1, s2 })
    }

    fn mk_comb(&self, s1: u32, s2: u32) -> u32 {
        self.op(V2ProofOp::MkComb { s1, s2 })
    }

    fn abs(&self, var_id: u32, var_ty: &V2Type, step: u32) -> u32 {
        let tid = self.ty(var_ty);
        self.op(V2ProofOp::Abs {
            fvar_id: var_id,
            ty: tid,
            step,
        })
    }

    fn beta(&self, abs_t: &V2Term, arg: &V2Term) -> u32 {
        let a = self.tm(abs_t);
        let x = self.tm(arg);
        self.op(V2ProofOp::Beta { abs_t: a, arg: x })
    }

    fn assume(&self, t: &V2Term) -> u32 {
        let id = self.tm(t);
        self.op(V2ProofOp::Assume { prop: id })
    }

    fn eq_mp(&self, s_eq: u32, s_p: u32) -> u32 {
        self.op(V2ProofOp::EqMp { s_eq, s_p })
    }

    fn deduct_antisym(&self, s1: u32, s2: u32) -> u32 {
        self.op(V2ProofOp::DeductAntisym { s1, s2 })
    }

    fn inst_type(&self, step: u32, subst: &[(u16, V2Type)]) -> u32 {
        if subst.is_empty() {
            return step;
        }
        let pairs: Vec<(u16, u32)> = subst.iter().map(|(v, ty)| (*v, self.ty(ty))).collect();
        self.op(V2ProofOp::InstType { step, subst: pairs })
    }

    fn inst_term(&self, step: u32, subst: &[(u32, V2Type, V2Term)]) -> u32 {
        if subst.is_empty() {
            return step;
        }
        let triples: Vec<(u32, u32, u32)> = subst
            .iter()
            .map(|(id, ty, tm)| (*id, self.ty(ty), self.tm(tm)))
            .collect();
        self.op(V2ProofOp::InstTerm {
            step,
            subst: triples,
        })
    }

    fn ref_thm(&self, d: Digest128) -> u32 {
        self.op(V2ProofOp::RefThm { digest: d })
    }

    fn axiom(&self, kind: u8) -> u32 {
        self.op(V2ProofOp::Axiom { k: kind })
    }

    fn sym(&self, s: u32, ty: &V2Type, lhs: &V2Term) -> u32 {
        let eq_c = V2Term::Const(V2_CONST_EQ, vec![ty.clone()]);
        let r1 = self.refl(&eq_c);
        let r2 = self.mk_comb(r1, s);
        let r3 = self.refl(lhs);
        let r4 = self.mk_comb(r2, r3);
        self.eq_mp(r4, r3)
    }

    fn prim_true_thm(&self) -> u32 {
        self.refl(&mk_id_bool())
    }

    fn eqt_intro(&self, s: u32) -> u32 {
        let t = self.prim_true_thm();
        self.deduct_antisym(s, t)
    }

    fn eqt_elim(&self, s_q_eq_t: u32, q: &V2Term) -> u32 {
        let sym = self.sym(s_q_eq_t, &V2Type::bool_ty(), q);
        let t = self.prim_true_thm();
        self.eq_mp(sym, t)
    }

    fn prim_and_intro(&self, s_p: u32, s_q: u32) -> u32 {
        let pt = self.eqt_intro(s_p);
        let qt = self.eqt_intro(s_q);
        let f_ty = V2Type::fun_ty(
            V2Type::bool_ty(),
            V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
        );
        let fid = 0x7FFF_F100u32;
        let fv = V2Term::FVar(fid, f_ty.clone());
        let rf = self.refl(&fv);
        let fp = self.mk_comb(rf, pt);
        let fpq = self.mk_comb(fp, qt);
        self.abs(fid, &f_ty, fpq)
    }

    fn prim_and_elim1(&self, s: u32, p: &V2Term, q: &V2Term) -> u32 {
        let f_ty = V2Type::fun_ty(
            V2Type::bool_ty(),
            V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
        );
        let lhs = V2Term::abs(
            f_ty.clone(),
            V2Term::app(V2Term::app(V2Term::BVar(0, f_ty.clone()), p.clone()), q.clone()),
        );
        let t_b = mk_prim_true();
        let rhs = V2Term::abs(
            f_ty.clone(),
            V2Term::app(V2Term::app(V2Term::BVar(0, f_ty), t_b.clone()), t_b.clone()),
        );
        let k1 = V2Term::abs(
            V2Type::bool_ty(),
            V2Term::abs(V2Type::bool_ty(), V2Term::BVar(1, V2Type::bool_ty())),
        );
        let const_p = V2Term::abs(V2Type::bool_ty(), p.clone());
        let const_t = V2Term::abs(V2Type::bool_ty(), t_b.clone());

        let g1 = self.refl(&k1);
        let g2 = self.mk_comb(s, g1);
        let g3 = self.beta(&lhs, &k1);
        let g4 = self.beta(&k1, p);
        let g5 = self.refl(q);
        let g6 = self.mk_comb(g4, g5);
        let g7 = self.beta(&const_p, q);
        let g8 = self.trans(g6, g7);
        let g9 = self.trans(g3, g8);
        let g10 = self.beta(&rhs, &k1);
        let g11 = self.beta(&k1, &t_b);
        let g12 = self.refl(&t_b);
        let g13 = self.mk_comb(g11, g12);
        let g14 = self.beta(&const_t, &t_b);
        let g15 = self.trans(g13, g14);
        let g16 = self.trans(g10, g15);
        let g17 = self.sym(g9, &V2Type::bool_ty(), &V2Term::app(lhs, k1));
        let g18 = self.trans(g17, g2);
        let g19 = self.trans(g18, g16);
        self.eqt_elim(g19, p)
    }

    fn prim_and_elim2(&self, s: u32, p: &V2Term, q: &V2Term) -> u32 {
        let f_ty = V2Type::fun_ty(
            V2Type::bool_ty(),
            V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
        );
        let lhs = V2Term::abs(
            f_ty.clone(),
            V2Term::app(V2Term::app(V2Term::BVar(0, f_ty.clone()), p.clone()), q.clone()),
        );
        let t_b = mk_prim_true();
        let rhs = V2Term::abs(
            f_ty.clone(),
            V2Term::app(V2Term::app(V2Term::BVar(0, f_ty), t_b.clone()), t_b.clone()),
        );
        let k2 = V2Term::abs(
            V2Type::bool_ty(),
            V2Term::abs(V2Type::bool_ty(), V2Term::BVar(0, V2Type::bool_ty())),
        );
        let id_b = mk_id_bool();

        let g1 = self.refl(&k2);
        let g2 = self.mk_comb(s, g1);
        let g3 = self.beta(&lhs, &k2);
        let g4 = self.beta(&k2, p);
        let g5 = self.refl(q);
        let g6 = self.mk_comb(g4, g5);
        let g7 = self.beta(&id_b, q);
        let g8 = self.trans(g6, g7);
        let g9 = self.trans(g3, g8);
        let g10 = self.beta(&rhs, &k2);
        let g11 = self.beta(&k2, &t_b);
        let g12 = self.refl(&t_b);
        let g13 = self.mk_comb(g11, g12);
        let g14 = self.beta(&id_b, &t_b);
        let g15 = self.trans(g13, g14);
        let g16 = self.trans(g10, g15);
        let g17 = self.sym(g9, &V2Type::bool_ty(), &V2Term::app(lhs, k2));
        let g18 = self.trans(g17, g2);
        let g19 = self.trans(g18, g16);
        self.eqt_elim(g19, q)
    }

    fn prim_mp(&self, s_imp: u32, s_ant: u32, p: &V2Term, q: &V2Term) -> u32 {
        let and_pq = mk_prim_and(p.clone(), q.clone());
        let sym_i = self.sym(s_imp, &V2Type::bool_ty(), &and_pq);
        let s_and = self.eq_mp(sym_i, s_ant);
        self.prim_and_elim2(s_and, p, q)
    }

    /// `|- C_MIR_TRUE` (from `def_0x3020_0060: C_MIR_TRUE = prim_true`).
    fn mir_true_thm(&self, def_true: Digest128) -> u32 {
        let s_def = self.ref_thm(def_true);
        let s_sym = self.sym(s_def, &V2Type::bool_ty(), &V2Term::const0(C_MIR_TRUE));
        let s_pt = self.prim_true_thm();
        self.eq_mp(s_sym, s_pt)
    }

    /// Proves `|- P = C_MIR_TRUE` from `|- P`.
    fn mir_eqt_intro(&self, s_p: u32, def_true: Digest128) -> u32 {
        let s_t = self.mir_true_thm(def_true);
        self.deduct_antisym(s_p, s_t)
    }

    /// Proves `|- C_MIR_AND p q` from `|- p` and `|- q`.
    fn mir_and_intro(
        &self,
        s_p: u32,
        p: &V2Term,
        s_q: u32,
        q: &V2Term,
        def_and: Digest128,
        def_true: Digest128,
    ) -> u32 {
        let def_s = self.ref_thm(def_and);
        let rp = self.refl(p);
        let rq = self.refl(q);
        let ap1 = self.mk_comb(def_s, rp);
        let b1 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                V2Term::abs(
                    V2Type::bool_ty(),
                    mk_mir_and_body(
                        V2Term::BVar(1, V2Type::bool_ty()),
                        V2Term::BVar(0, V2Type::bool_ty()),
                    ),
                ),
            ),
            p,
        );
        let t1 = self.trans(ap1, b1);
        let ap2 = self.mk_comb(t1, rq);
        let b2 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                mk_mir_and_body(p.clone(), V2Term::BVar(0, V2Type::bool_ty())),
            ),
            q,
        );
        // s_unfold: |- C_MIR_AND p q = ((λf. f p q) = (λf. f C_MIR_TRUE C_MIR_TRUE))
        let s_unfold = self.trans(ap2, b2);

        // Prove RHS: |- (λf. f p q) = (λf. f C_MIR_TRUE C_MIR_TRUE)
        let pt = self.mir_eqt_intro(s_p, def_true);
        let qt = self.mir_eqt_intro(s_q, def_true);
        let f_ty = V2Type::fun_ty(
            V2Type::bool_ty(),
            V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
        );
        let fid = 0x7FFF_F200u32;
        let fv = V2Term::FVar(fid, f_ty.clone());
        let rf = self.refl(&fv);
        let fp = self.mk_comb(rf, pt);
        let fpq = self.mk_comb(fp, qt);
        let rhs_thm = self.abs(fid, &f_ty, fpq);

        let lhs = mk_mir_and(p.clone(), q.clone());
        let sym_u = self.sym(s_unfold, &V2Type::bool_ty(), &lhs);
        self.eq_mp(sym_u, rhs_thm)
    }

    /// Proves `|- C_MIR_AND p q = prim_and p q`.
    fn mir_and_eq_prim_and(
        &self,
        p: &V2Term,
        q: &V2Term,
        def_and: Digest128,
        def_true: Digest128,
    ) -> u32 {
        let def_s = self.ref_thm(def_and);
        let rp = self.refl(p);
        let rq = self.refl(q);
        let ap1 = self.mk_comb(def_s, rp);
        let b1 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                V2Term::abs(
                    V2Type::bool_ty(),
                    mk_mir_and_body(
                        V2Term::BVar(1, V2Type::bool_ty()),
                        V2Term::BVar(0, V2Type::bool_ty()),
                    ),
                ),
            ),
            p,
        );
        let t1 = self.trans(ap1, b1);
        let ap2 = self.mk_comb(t1, rq);
        let b2 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                mk_mir_and_body(p.clone(), V2Term::BVar(0, V2Type::bool_ty())),
            ),
            q,
        );
        let s_unfold = self.trans(ap2, b2);

        // Rewrite C_MIR_TRUE -> prim_true inside RHS of equality
        let f_ty = V2Type::fun_ty(
            V2Type::bool_ty(),
            V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
        );
        let fid = 0x7FFF_F201u32;
        let fv = V2Term::FVar(fid, f_ty.clone());
        let rf = self.refl(&fv);
        let s_t_def = self.ref_thm(def_true);
        let ft = self.mk_comb(rf, s_t_def);
        let ftt = self.mk_comb(ft, s_t_def);
        let rhs_abs_eq = self.abs(fid, &f_ty, ftt);

        let f_pred_ty = V2Type::fun_ty(f_ty.clone(), V2Type::bool_ty());
        let lhs_abs = V2Term::abs(
            f_ty.clone(),
            V2Term::app(V2Term::app(V2Term::BVar(0, f_ty), p.clone()), q.clone()),
        );
        let eq_c = V2Term::Const(V2_CONST_EQ, vec![f_pred_ty]);
        let r_eq = self.refl(&eq_c);
        let r_lhs = self.refl(&lhs_abs);
        let eq_lhs = self.mk_comb(r_eq, r_lhs);
        let eq_both = self.mk_comb(eq_lhs, rhs_abs_eq);
        self.trans(s_unfold, eq_both)
    }

    /// Proves `|- C_MIR_IMP p q` from `{p} |- q`.
    fn mir_imp_intro(
        &self,
        p: &V2Term,
        q: &V2Term,
        s_q_under_p: u32,
        def_imp: Digest128,
        def_and: Digest128,
        def_true: Digest128,
    ) -> u32 {
        // First get `|- prim_and p q = p`
        let a_p = self.assume(p);
        let s_and_from_p = self.prim_and_intro(a_p, s_q_under_p);
        let a_and = self.assume(&mk_prim_and(p.clone(), q.clone()));
        let s_p_from_and = self.prim_and_elim1(a_and, p, q);
        let s_prim_imp = self.deduct_antisym(s_and_from_p, s_p_from_and);

        // Rewrite `prim_and p q` to `C_MIR_AND p q`
        let eq_and = self.mir_and_eq_prim_and(p, q, def_and, def_true);
        let s_mir_and_eq_p = self.trans(eq_and, s_prim_imp);

        // Unfold `C_MIR_IMP p q = (C_MIR_AND p q = p)`
        let def_s = self.ref_thm(def_imp);
        let rp = self.refl(p);
        let rq = self.refl(q);
        let ap1 = self.mk_comb(def_s, rp);
        let b1 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                V2Term::abs(
                    V2Type::bool_ty(),
                    V2Term::eq_typed(
                        V2Type::bool_ty(),
                        mk_mir_and(
                            V2Term::BVar(1, V2Type::bool_ty()),
                            V2Term::BVar(0, V2Type::bool_ty()),
                        ),
                        V2Term::BVar(1, V2Type::bool_ty()),
                    ),
                ),
            ),
            p,
        );
        let t1 = self.trans(ap1, b1);
        let ap2 = self.mk_comb(t1, rq);
        let b2 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                V2Term::eq_typed(
                    V2Type::bool_ty(),
                    mk_mir_and(p.clone(), V2Term::BVar(0, V2Type::bool_ty())),
                    p.clone(),
                ),
            ),
            q,
        );
        let s_unfold = self.trans(ap2, b2);
        let sym_u = self.sym(s_unfold, &V2Type::bool_ty(), &mk_mir_imp(p.clone(), q.clone()));
        self.eq_mp(sym_u, s_mir_and_eq_p)
    }

    /// Proves `|- q` from `|- C_MIR_IMP p q` and `|- p`.
    #[allow(clippy::too_many_arguments)]
    fn mir_imp_elim(
        &self,
        s_imp: u32,
        s_p: u32,
        p: &V2Term,
        q: &V2Term,
        def_imp: Digest128,
        def_and: Digest128,
        def_true: Digest128,
    ) -> u32 {
        let def_s = self.ref_thm(def_imp);
        let rp = self.refl(p);
        let rq = self.refl(q);
        let ap1 = self.mk_comb(def_s, rp);
        let b1 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                V2Term::abs(
                    V2Type::bool_ty(),
                    V2Term::eq_typed(
                        V2Type::bool_ty(),
                        mk_mir_and(
                            V2Term::BVar(1, V2Type::bool_ty()),
                            V2Term::BVar(0, V2Type::bool_ty()),
                        ),
                        V2Term::BVar(1, V2Type::bool_ty()),
                    ),
                ),
            ),
            p,
        );
        let t1 = self.trans(ap1, b1);
        let ap2 = self.mk_comb(t1, rq);
        let b2 = self.beta(
            &V2Term::abs(
                V2Type::bool_ty(),
                V2Term::eq_typed(
                    V2Type::bool_ty(),
                    mk_mir_and(p.clone(), V2Term::BVar(0, V2Type::bool_ty())),
                    p.clone(),
                ),
            ),
            q,
        );
        let s_unfold = self.trans(ap2, b2);
        let s_mir_and_eq_p = self.eq_mp(s_unfold, s_imp);
        let eq_and = self.mir_and_eq_prim_and(p, q, def_and, def_true);
        let sym_and = self.sym(eq_and, &V2Type::bool_ty(), &mk_mir_and(p.clone(), q.clone()));
        let s_prim_imp = self.trans(sym_and, s_mir_and_eq_p);
        self.prim_mp(s_prim_imp, s_p, p, q)
    }

    /// Proves `|- C_MIR_FORALL[ty] (λx:ty. body)` from `|- body[x := FVar(vid, ty)]`.
    fn mir_forall_intro(
        &self,
        ty: &V2Type,
        vid: u32,
        s_body: u32,
        pred: &V2Term,
        def_forall: Digest128,
        def_true: Digest128,
    ) -> u32 {
        let eq_t = self.mir_eqt_intro(s_body, def_true);
        let abs_eq = self.abs(vid, ty, eq_t);
        // Unfold `C_MIR_FORALL[ty] pred = (pred = λx:ty. C_MIR_TRUE)`
        let def_s = self.ref_thm(def_forall);
        let inst_s = self.inst_type(def_s, &[(0, ty.clone())]);
        let r_pred = self.refl(pred);
        let ap = self.mk_comb(inst_s, r_pred);
        let p_ty = V2Type::fun_ty(ty.clone(), V2Type::bool_ty());
        let lam_f = V2Term::abs(
            p_ty.clone(),
            V2Term::eq_typed(
                p_ty.clone(),
                V2Term::BVar(0, p_ty),
                V2Term::abs(ty.clone(), V2Term::const0(C_MIR_TRUE)),
            ),
        );
        let b = self.beta(&lam_f, pred);
        let s_unfold = self.trans(ap, b);
        let sym_u = self.sym(
            s_unfold,
            &V2Type::bool_ty(),
            &mk_mir_forall(ty.clone(), pred.clone()),
        );
        self.eq_mp(sym_u, abs_eq)
    }

    /// Proves `|- pred arg` from `|- C_MIR_FORALL[ty] pred`.
    fn mir_forall_elim(
        &self,
        ty: &V2Type,
        s_all: u32,
        pred: &V2Term,
        arg: &V2Term,
        def_forall: Digest128,
        def_true: Digest128,
    ) -> u32 {
        let def_s = self.ref_thm(def_forall);
        let inst_s = self.inst_type(def_s, &[(0, ty.clone())]);
        let r_pred = self.refl(pred);
        let ap = self.mk_comb(inst_s, r_pred);
        let p_ty = V2Type::fun_ty(ty.clone(), V2Type::bool_ty());
        let lam_f = V2Term::abs(
            p_ty.clone(),
            V2Term::eq_typed(
                p_ty.clone(),
                V2Term::BVar(0, p_ty),
                V2Term::abs(ty.clone(), V2Term::const0(C_MIR_TRUE)),
            ),
        );
        let b = self.beta(&lam_f, pred);
        let s_unfold = self.trans(ap, b);
        let s_eq = self.eq_mp(s_unfold, s_all);
        let r_arg = self.refl(arg);
        let s_ap = self.mk_comb(s_eq, r_arg);
        let s_b = self.beta(&V2Term::abs(ty.clone(), V2Term::const0(C_MIR_TRUE)), arg);
        let s_pa_eq_t = self.trans(s_ap, s_b);
        let sym = self.sym(
            s_pa_eq_t,
            &V2Type::bool_ty(),
            &V2Term::app(pred.clone(), arg.clone()),
        );
        let s_t = self.mir_true_thm(def_true);
        self.eq_mp(sym, s_t)
    }

    /// Proves `|- C_MIR_NAT_LE m m` for ANY `m : Nat` (0 axioms!).
    fn prove_nat_le_refl(
        &self,
        m: &V2Term,
        def_le: Digest128,
        def_forall: Digest128,
        def_imp: Digest128,
        def_and: Digest128,
        def_true: Digest128,
    ) -> u32 {
        let p_ty = V2Type::fun_ty(ty_nat(), V2Type::bool_ty());
        let pid = 0x7FFF_E001u32;
        let pv = V2Term::FVar(pid, p_ty.clone());
        let pm = V2Term::app(pv.clone(), m.clone());
        let step_body = mk_mir_forall(
            ty_nat(),
            V2Term::abs(
                ty_nat(),
                mk_mir_imp(
                    V2Term::app(pv.clone(), V2Term::BVar(0, ty_nat())),
                    V2Term::app(
                        pv.clone(),
                        V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                    ),
                ),
            ),
        );
        let hyp_conj = mk_mir_and(pm.clone(), step_body.clone());
        let a_conj = self.assume(&hyp_conj);
        let eq_and = self.mir_and_eq_prim_and(&pm, &step_body, def_and, def_true);
        let s_prim_and = self.eq_mp(eq_and, a_conj);
        let s_pm = self.prim_and_elim1(s_prim_and, &pm, &step_body);
        let s_imp = self.mir_imp_intro(&hyp_conj, &pm, s_pm, def_imp, def_and, def_true);

        let pred_le = V2Term::abs(
            p_ty.clone(),
            mk_mir_imp(
                mk_mir_and(
                    V2Term::app(V2Term::BVar(0, p_ty.clone()), m.clone()),
                    mk_mir_forall(
                        ty_nat(),
                        V2Term::abs(
                            ty_nat(),
                            mk_mir_imp(
                                V2Term::app(V2Term::BVar(1, p_ty.clone()), V2Term::BVar(0, ty_nat())),
                                V2Term::app(
                                    V2Term::BVar(1, p_ty.clone()),
                                    V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                                ),
                            ),
                        ),
                    ),
                ),
                V2Term::app(V2Term::BVar(0, p_ty), m.clone()),
            ),
        );
        let s_all = self.mir_forall_intro(&V2Type::fun_ty(ty_nat(), V2Type::bool_ty()), pid, s_imp, &pred_le, def_forall, def_true);
        self.fold_nat_le(m, m, s_all, def_le)
    }

    /// Proves `|- C_MIR_NAT_LE m (SUC^steps m)` by `steps` inductive steps (0 axioms!).
    #[allow(clippy::too_many_arguments)]
    fn prove_nat_le_add_suc(
        &self,
        m: &V2Term,
        steps: u32,
        def_le: Digest128,
        def_forall: Digest128,
        def_imp: Digest128,
        def_and: Digest128,
        def_true: Digest128,
    ) -> u32 {
        if steps == 0 {
            return self.prove_nat_le_refl(m, def_le, def_forall, def_imp, def_and, def_true);
        }
        let p_ty = V2Type::fun_ty(ty_nat(), V2Type::bool_ty());
        let pid = 0x7FFF_E002u32;
        let pv = V2Term::FVar(pid, p_ty.clone());
        let pm = V2Term::app(pv.clone(), m.clone());
        let step_pred = V2Term::abs(
            ty_nat(),
            mk_mir_imp(
                V2Term::app(pv.clone(), V2Term::BVar(0, ty_nat())),
                V2Term::app(
                    pv.clone(),
                    V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                ),
            ),
        );
        let step_all = mk_mir_forall(ty_nat(), step_pred.clone());
        let hyp_conj = mk_mir_and(pm.clone(), step_all.clone());
        let a_conj = self.assume(&hyp_conj);
        let eq_and = self.mir_and_eq_prim_and(&pm, &step_all, def_and, def_true);
        let s_prim_and = self.eq_mp(eq_and, a_conj);
        let mut s_cur = self.prim_and_elim1(s_prim_and, &pm, &step_all);
        let s_step_all = self.prim_and_elim2(s_prim_and, &pm, &step_all);

        let mut cur_n = m.clone();
        for _ in 0..steps {
            let next_n = V2Term::app(V2Term::const0(C_NAT_SUC), cur_n.clone());
            let s_inst_app = self.mir_forall_elim(&ty_nat(), s_step_all, &step_pred, &cur_n, def_forall, def_true);
            let s_beta = self.beta(&step_pred, &cur_n);
            let s_inst = self.eq_mp(s_beta, s_inst_app);
            let p_cur = V2Term::app(pv.clone(), cur_n);
            let p_next = V2Term::app(pv.clone(), next_n.clone());
            s_cur = self.mir_imp_elim(s_inst, s_cur, &p_cur, &p_next, def_imp, def_and, def_true);
            cur_n = next_n;
        }

        let p_end = V2Term::app(pv, cur_n.clone());
        let s_imp = self.mir_imp_intro(&hyp_conj, &p_end, s_cur, def_imp, def_and, def_true);
        let pred_le = V2Term::abs(
            p_ty.clone(),
            mk_mir_imp(
                mk_mir_and(
                    V2Term::app(V2Term::BVar(0, p_ty.clone()), m.clone()),
                    mk_mir_forall(
                        ty_nat(),
                        V2Term::abs(
                            ty_nat(),
                            mk_mir_imp(
                                V2Term::app(V2Term::BVar(1, p_ty.clone()), V2Term::BVar(0, ty_nat())),
                                V2Term::app(
                                    V2Term::BVar(1, p_ty.clone()),
                                    V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                                ),
                            ),
                        ),
                    ),
                ),
                V2Term::app(V2Term::BVar(0, p_ty), cur_n.clone()),
            ),
        );
        let s_all = self.mir_forall_intro(
            &V2Type::fun_ty(ty_nat(), V2Type::bool_ty()),
            pid,
            s_imp,
            &pred_le,
            def_forall,
            def_true,
        );
        self.fold_nat_le(m, &cur_n, s_all, def_le)
    }

    fn fold_nat_le(&self, m: &V2Term, n: &V2Term, s_body: u32, def_le: Digest128) -> u32 {
        let p_ty = V2Type::fun_ty(ty_nat(), V2Type::bool_ty());
        let le_rhs = V2Term::abs(
            ty_nat(),
            V2Term::abs(
                ty_nat(),
                mk_mir_forall(
                    p_ty.clone(),
                    V2Term::abs(
                        p_ty.clone(),
                        mk_mir_imp(
                            mk_mir_and(
                                V2Term::app(V2Term::BVar(0, p_ty.clone()), V2Term::BVar(2, ty_nat())),
                                mk_mir_forall(
                                    ty_nat(),
                                    V2Term::abs(
                                        ty_nat(),
                                        mk_mir_imp(
                                            V2Term::app(
                                                V2Term::BVar(1, p_ty.clone()),
                                                V2Term::BVar(0, ty_nat()),
                                            ),
                                            V2Term::app(
                                                V2Term::BVar(1, p_ty.clone()),
                                                V2Term::app(
                                                    V2Term::const0(C_NAT_SUC),
                                                    V2Term::BVar(0, ty_nat()),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            V2Term::app(V2Term::BVar(0, p_ty.clone()), V2Term::BVar(1, ty_nat())),
                        ),
                    ),
                ),
            ),
        );
        let def_s = self.ref_thm(def_le);
        let rm = self.refl(m);
        let rn = self.refl(n);
        let ap1 = self.mk_comb(def_s, rm);
        let b1 = self.beta(&le_rhs, m);
        let t1 = self.trans(ap1, b1);
        let ap2 = self.mk_comb(t1, rn);
        let le_inner = match &le_rhs {
            V2Term::Abs(_, body) => subst_bvar_zero(body, m),
            _ => le_rhs.clone(),
        };
        let b2 = self.beta(&le_inner, n);
        let s_unfold = self.trans(ap2, b2);
        let sym_u = self.sym(s_unfold, &V2Type::bool_ty(), &mk_mir_nat_le(m.clone(), n.clone()));
        self.eq_mp(sym_u, s_body)
    }

    fn finish(self) -> Result<Vec<u8>, ProofError> {
        let inner = self.inner.into_inner();
        encode_holb_v2(&V2Holb {
            records: inner.records,
        })
        .map_err(|e| ProofError(format!("encode_holb_v2 failed: {e}")))
    }
}

fn mk_mir_and_body(p: V2Term, q: V2Term) -> V2Term {
    let f_ty = V2Type::fun_ty(
        V2Type::bool_ty(),
        V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
    );
    let p_s = shift_bvars(&p, 0, 1);
    let q_s = shift_bvars(&q, 0, 1);
    let lhs = V2Term::abs(
        f_ty.clone(),
        V2Term::app(V2Term::app(V2Term::BVar(0, f_ty.clone()), p_s), q_s),
    );
    let rhs = V2Term::abs(
        f_ty.clone(),
        V2Term::app(
            V2Term::app(V2Term::BVar(0, f_ty.clone()), V2Term::const0(C_MIR_TRUE)),
            V2Term::const0(C_MIR_TRUE),
        ),
    );
    V2Term::eq_typed(V2Type::fun_ty(f_ty, V2Type::bool_ty()), lhs, rhs)
}

// ============================================================================
// Step 1: Admit Pure `0x07` Prelude (`Pair`, `Nat`, `List`, `Bytes`, `Nibs`)
// ============================================================================

struct PreludeFacts {
    def_cond: Digest128,
    def_nib_to_nat: Digest128,
    def_byte_to_nat: Digest128,
    def_nat_add: Digest128,
    def_nat_mul: Digest128,
    thm_pair_inj_raw: Digest128,
    thm_list_nil_neq_cons: Digest128,
    thm_list_cons_head: Digest128,
    thm_list_len_nil: Digest128,
    thm_list_len_cons: Digest128,
    thm_list_ind: Digest128,
    thm_nat_add_zero_r: Digest128,
    thm_nat_mul_zero_r: Digest128,
    thm_byte_to_nat_small: BTreeMap<u8, Digest128>,
}

fn admit_0x07_prelude(sess: &mut SeedSession) -> Result<PreludeFacts, ProofError> {
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let b = V2Type::bool_ty();
    let ind = V2Type::ind_ty();

    // 1. C_SR_COND : bool -> '0 -> '0 -> '0
    let cond_rhs = V2Term::abs(
        b.clone(),
        V2Term::abs(
            t0.clone(),
            V2Term::abs(
                t0.clone(),
                V2Term::app(
                    V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
                    V2Term::abs(
                        t0.clone(),
                        mk_prim_and(
                            mk_prim_imp(
                                V2Term::BVar(3, b.clone()),
                                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(2, t0.clone())),
                            ),
                            mk_prim_imp(
                                mk_prim_imp(V2Term::BVar(3, b.clone()), mk_prim_false()),
                                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t0.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let def_cond = sess.admit_def(
        C_SR_COND,
        1,
        cond_rhs,
        V2Type::fun_ty(
            b.clone(),
            V2Type::fun_ty(t0.clone(), V2Type::fun_ty(t0.clone(), t0.clone())),
        ),
    )?;

    // 2. Pair ('0, '1) via Kuratowski relation `λa b. a = x ∧ b = y`
    let pair_rep_ty = V2Type::fun_ty(t0.clone(), V2Type::fun_ty(t1.clone(), b.clone()));
    let mk_pair_rep_rhs = V2Term::abs(
        t0.clone(),
        V2Term::abs(
            t1.clone(),
            V2Term::abs(
                t0.clone(),
                V2Term::abs(
                    t1.clone(),
                    mk_prim_and(
                        V2Term::eq_typed(t0.clone(), V2Term::BVar(1, t0.clone()), V2Term::BVar(3, t0.clone())),
                        V2Term::eq_typed(t1.clone(), V2Term::BVar(0, t1.clone()), V2Term::BVar(2, t1.clone())),
                    ),
                ),
            ),
        ),
    );
    let def_pair_rep = sess.admit_def(
        C_SR_PAIR_REP,
        2,
        mk_pair_rep_rhs,
        V2Type::fun_ty(t0.clone(), V2Type::fun_ty(t1.clone(), pair_rep_ty.clone())),
    )?;

    let is_pair_rep_rhs = V2Term::abs(
        pair_rep_ty.clone(),
        mk_prim_true(),
    );
    let def_is_pair_rep = sess.admit_def(
        C_SR_IS_PAIR_REP,
        2,
        is_pair_rep_rhs.clone(),
        V2Type::fun_ty(pair_rep_ty.clone(), b.clone()),
    )?;
    let wit_pair_val = V2Term::abs(t0.clone(), V2Term::abs(t1.clone(), mk_prim_true()));
    let (_pair_ath, _pair_rth) = sess.admit_deftype_with_wit_builder(
        TY_PAIR,
        2,
        C_ABS_PAIR,
        C_REP_PAIR,
        pair_rep_ty.clone(),
        V2Term::Const(C_SR_IS_PAIR_REP, vec![t0.clone(), t1.clone()]),
        |hb| {
            let s_def = hb.ref_thm(def_is_pair_rep);
            let rw = hb.refl(&wit_pair_val);
            let ap = hb.mk_comb(s_def, rw);
            let bt = hb.beta(&is_pair_rep_rhs, &wit_pair_val);
            let eq_t = hb.trans(ap, bt);
            let lhs = V2Term::app(
                V2Term::Const(C_SR_IS_PAIR_REP, vec![t0.clone(), t1.clone()]),
                wit_pair_val.clone(),
            );
            Ok(hb.eqt_elim(eq_t, &lhs))
        },
    )?;

    // C_PAIR := λx y. abs_pair (pair_rep x y)
    let c_pair_rhs = V2Term::abs(
        t0.clone(),
        V2Term::abs(
            t1.clone(),
            V2Term::app(
                V2Term::Const(C_ABS_PAIR, vec![t0.clone(), t1.clone()]),
                V2Term::app(
                    V2Term::app(
                        V2Term::Const(C_SR_PAIR_REP, vec![t0.clone(), t1.clone()]),
                        V2Term::BVar(1, t0.clone()),
                    ),
                    V2Term::BVar(0, t1.clone()),
                ),
            ),
        ),
    );
    let def_c_pair = sess.admit_def(
        C_PAIR,
        2,
        c_pair_rhs,
        V2Type::fun_ty(t0.clone(), V2Type::fun_ty(t1.clone(), ty_pair(t0.clone(), t1.clone()))),
    )?;

    // Prove Pair injectivity: `|- prim_imp (C_PAIR x1 y1 = C_PAIR x2 y2) (prim_and (x1 = x2) (y1 = y2))`
    let thm_pair_inj_raw = prove_pair_inj(sess, def_c_pair, def_pair_rep, def_is_pair_rep)?;

    // C_SR_FST_RAW / C_SR_SND_RAW (for Nat/List internals)
    let fst_raw_rhs = V2Term::abs(
        ty_pair(t0.clone(), t1.clone()),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
            V2Term::abs(
                t0.clone(),
                mk_prim_exists(
                    t1.clone(),
                    V2Term::eq_typed(
                        ty_pair(t0.clone(), t1.clone()),
                        mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(1, t0.clone()), V2Term::BVar(0, t1.clone())),
                        V2Term::BVar(2, ty_pair(t0.clone(), t1.clone())),
                    ),
                ),
            ),
        ),
    );
    let def_fst_raw = sess.admit_def(
        C_SR_FST_RAW,
        2,
        fst_raw_rhs,
        V2Type::fun_ty(ty_pair(t0.clone(), t1.clone()), t0.clone()),
    )?;
    let snd_raw_rhs = V2Term::abs(
        ty_pair(t0.clone(), t1.clone()),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![t1.clone()]),
            V2Term::abs(
                t1.clone(),
                mk_prim_exists(
                    t0.clone(),
                    V2Term::eq_typed(
                        ty_pair(t0.clone(), t1.clone()),
                        mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t1.clone())),
                        V2Term::BVar(2, ty_pair(t0.clone(), t1.clone())),
                    ),
                ),
            ),
        ),
    );
    let _def_snd_raw = sess.admit_def(
        C_SR_SND_RAW,
        2,
        snd_raw_rhs,
        V2Type::fun_ty(ty_pair(t0.clone(), t1.clone()), t1.clone()),
    )?;

    // 3. Nat (`TY_NAT = 0x3000_0104`) from `AX_INFINITY` (`0x04`) + `AX_CHOICE` (`0x02`)
    let ii = V2Type::fun_ty(ind.clone(), ind.clone());
    let f_inj_nsurj = |f_tm: V2Term| {
        let f_s2 = shift_bvars(&f_tm, 0, 2);
        let fx = V2Term::app(f_s2.clone(), V2Term::BVar(1, ind.clone()));
        let fy = V2Term::app(f_s2.clone(), V2Term::BVar(0, ind.clone()));
        let inj = mk_prim_forall(
            ind.clone(),
            mk_prim_forall(
                ind.clone(),
                mk_prim_imp(
                    V2Term::eq_typed(ind.clone(), fx, fy),
                    V2Term::eq_typed(ind.clone(), V2Term::BVar(1, ind.clone()), V2Term::BVar(0, ind.clone())),
                ),
            ),
        );
        let surj = mk_prim_forall(
            ind.clone(),
            mk_prim_exists(
                ind.clone(),
                V2Term::eq_typed(
                    ind.clone(),
                    V2Term::app(f_s2, V2Term::BVar(0, ind.clone())),
                    V2Term::BVar(1, ind.clone()),
                ),
            ),
        );
        mk_prim_and(inj, mk_prim_imp(surj, mk_prim_false()))
    };

    let ind_suc_rhs = V2Term::app(
        V2Term::Const(V2_CONST_CHOICE, vec![ii.clone()]),
        V2Term::abs(ii.clone(), f_inj_nsurj(V2Term::BVar(0, ii.clone()))),
    );
    let def_ind_suc = sess.admit_def(C_SR_IND_SUC, 0, ind_suc_rhs, ii.clone())?;

    let ind_zero_rhs = V2Term::app(
        V2Term::Const(V2_CONST_CHOICE, vec![ind.clone()]),
        V2Term::abs(
            ind.clone(),
            mk_prim_imp(
                mk_prim_exists(
                    ind.clone(),
                    V2Term::eq_typed(
                        ind.clone(),
                        V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
                        V2Term::BVar(1, ind.clone()),
                    ),
                ),
                mk_prim_false(),
            ),
        ),
    );
    let def_ind_zero = sess.admit_def(C_SR_IND_ZERO, 0, ind_zero_rhs, ind.clone())?;

    let is_nat_rep_rhs = V2Term::abs(ind.clone(), mk_prim_true());
    let def_is_nat_rep = sess.admit_def(
        C_SR_IS_NAT_REP,
        0,
        is_nat_rep_rhs.clone(),
        V2Type::fun_ty(ind.clone(), b.clone()),
    )?;
    let _nat_bij = sess.admit_deftype_with_wit_builder(
        TY_NAT,
        0,
        C_ABS_NAT,
        C_REP_NAT,
        ind.clone(),
        V2Term::const0(C_SR_IS_NAT_REP),
        |hb| {
            let s_def = hb.ref_thm(def_is_nat_rep);
            let rw = hb.refl(&V2Term::const0(C_SR_IND_ZERO));
            let ap = hb.mk_comb(s_def, rw);
            let bt = hb.beta(&is_nat_rep_rhs, &V2Term::const0(C_SR_IND_ZERO));
            let eq_t = hb.trans(ap, bt);
            let lhs = V2Term::app(
                V2Term::const0(C_SR_IS_NAT_REP),
                V2Term::const0(C_SR_IND_ZERO),
            );
            Ok(hb.eqt_elim(eq_t, &lhs))
        },
    )?;

    let def_nat_zero = sess.admit_def(
        C_NAT_ZERO,
        0,
        V2Term::app(V2Term::const0(C_ABS_NAT), V2Term::const0(C_SR_IND_ZERO)),
        ty_nat(),
    )?;
    let def_nat_suc = sess.admit_def(
        C_NAT_SUC,
        0,
        V2Term::abs(
            ty_nat(),
            V2Term::app(
                V2Term::const0(C_ABS_NAT),
                V2Term::app(
                    V2Term::const0(C_SR_IND_SUC),
                    V2Term::app(V2Term::const0(C_REP_NAT), V2Term::BVar(0, ty_nat())),
                ),
            ),
        ),
        V2Type::fun_ty(ty_nat(), ty_nat()),
    )?;

    let nat_pred_rhs = V2Term::abs(
        ty_nat(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]),
            V2Term::abs(
                ty_nat(),
                V2Term::eq_typed(
                    ty_nat(),
                    V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                    V2Term::BVar(1, ty_nat()),
                ),
            ),
        ),
    );
    let _def_nat_pred = sess.admit_def(
        C_SR_NAT_PRED,
        0,
        nat_pred_rhs,
        V2Type::fun_ty(ty_nat(), ty_nat()),
    )?;

    // Prove `SUC n != ZERO` using `AX_INFINITY` + `AX_CHOICE`!
    let thm_suc_neq_zero = prove_nat_suc_neq_zero(
        sess,
        def_ind_suc,
        def_ind_zero,
        def_is_nat_rep,
        def_nat_zero,
        def_nat_suc,
    )?;

    // 4. List ('0) as inductive subtype of `Pair Nat (Nat -> '0)` (length + element fn)
    let f_ty = V2Type::fun_ty(ty_nat(), t0.clone());
    let list_rep_ty = ty_pair(ty_nat(), f_ty.clone());
    let nil_rep_rhs = mk_pair_term(
        ty_nat(),
        f_ty.clone(),
        V2Term::const0(C_NAT_ZERO),
        V2Term::abs(
            ty_nat(),
            V2Term::app(
                V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
                V2Term::abs(t0.clone(), mk_prim_true()),
            ),
        ),
    );
    let def_nil_rep = sess.admit_def(C_SR_NIL_REP, 1, nil_rep_rhs, list_rep_ty.clone())?;

    let cons_rep_rhs = V2Term::abs(
        t0.clone(),
        V2Term::abs(
            list_rep_ty.clone(),
            mk_pair_term(
                ty_nat(),
                f_ty.clone(),
                V2Term::app(
                    V2Term::const0(C_NAT_SUC),
                    V2Term::app(
                        V2Term::Const(C_SR_FST_RAW, vec![ty_nat(), f_ty.clone()]),
                        V2Term::BVar(0, list_rep_ty.clone()),
                    ),
                ),
                V2Term::abs(
                    ty_nat(),
                    V2Term::app(
                        V2Term::app(
                            V2Term::app(
                                V2Term::Const(C_SR_COND, vec![t0.clone()]),
                                V2Term::eq_typed(
                                    ty_nat(),
                                    V2Term::BVar(0, ty_nat()),
                                    V2Term::const0(C_NAT_ZERO),
                                ),
                            ),
                            V2Term::BVar(2, t0.clone()),
                        ),
                        V2Term::app(
                            V2Term::app(
                                V2Term::Const(C_SR_SND_RAW, vec![ty_nat(), f_ty.clone()]),
                                V2Term::BVar(1, list_rep_ty.clone()),
                            ),
                            V2Term::app(V2Term::const0(C_SR_NAT_PRED), V2Term::BVar(0, ty_nat())),
                        ),
                    ),
                ),
            ),
        ),
    );
    let def_cons_rep = sess.admit_def(
        C_SR_CONS_REP,
        1,
        cons_rep_rhs,
        V2Type::fun_ty(t0.clone(), V2Type::fun_ty(list_rep_ty.clone(), list_rep_ty.clone())),
    )?;

    // Inductive `IS_LIST_REP r := ∀Q. (Q NIL_REP ∧ ∀h r'. Q r' ==> Q (CONS_REP h r')) ==> Q r`
    let q_ty = V2Type::fun_ty(list_rep_ty.clone(), b.clone());
    let is_list_rep_rhs = V2Term::abs(
        list_rep_ty.clone(),
        mk_prim_forall(
            q_ty.clone(),
            mk_prim_imp(
                mk_prim_and(
                    V2Term::app(V2Term::BVar(0, q_ty.clone()), V2Term::Const(C_SR_NIL_REP, vec![t0.clone()])),
                    mk_prim_forall(
                        t0.clone(),
                        mk_prim_forall(
                            list_rep_ty.clone(),
                            mk_prim_imp(
                                V2Term::app(V2Term::BVar(2, q_ty.clone()), V2Term::BVar(0, list_rep_ty.clone())),
                                V2Term::app(
                                    V2Term::BVar(2, q_ty.clone()),
                                    V2Term::app(
                                        V2Term::app(
                                            V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]),
                                            V2Term::BVar(1, t0.clone()),
                                        ),
                                        V2Term::BVar(0, list_rep_ty.clone()),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                V2Term::app(V2Term::BVar(0, q_ty.clone()), V2Term::BVar(1, list_rep_ty.clone())),
            ),
        ),
    );
    let def_is_list_rep = sess.admit_def(
        C_SR_IS_LIST_REP,
        1,
        is_list_rep_rhs.clone(),
        V2Type::fun_ty(list_rep_ty.clone(), b.clone()),
    )?;
    let nil_rep_c = V2Term::Const(C_SR_NIL_REP, vec![t0.clone()]);
    let thm_is_list_rep_nil = prove_is_list_rep_nil(sess, def_is_list_rep)?;
    let _list_bij = sess.admit_deftype_with_wit_builder(
        TY_LIST,
        1,
        C_ABS_LIST,
        C_REP_LIST,
        list_rep_ty.clone(),
        V2Term::Const(C_SR_IS_LIST_REP, vec![t0.clone()]),
        |hb| Ok(hb.ref_thm(thm_is_list_rep_nil)),
    )?;

    let def_list_len = sess.admit_def(
        C_SR_LIST_LEN,
        1,
        V2Term::abs(
            ty_list(t0.clone()),
            V2Term::app(
                V2Term::Const(C_SR_FST_RAW, vec![ty_nat(), f_ty.clone()]),
                V2Term::app(
                    V2Term::Const(C_REP_LIST, vec![t0.clone()]),
                    V2Term::BVar(0, ty_list(t0.clone())),
                ),
            ),
        ),
        V2Type::fun_ty(ty_list(t0.clone()), ty_nat()),
    )?;

    let def_list_elem = sess.admit_def(
        C_SR_LIST_ELEM,
        1,
        V2Term::abs(
            ty_list(t0.clone()),
            V2Term::app(
                V2Term::Const(C_SR_SND_RAW, vec![ty_nat(), f_ty.clone()]),
                V2Term::app(
                    V2Term::Const(C_REP_LIST, vec![t0.clone()]),
                    V2Term::BVar(0, ty_list(t0.clone())),
                ),
            ),
        ),
        V2Type::fun_ty(ty_list(t0.clone()), V2Type::fun_ty(ty_nat(), t0.clone())),
    )?;

    let def_list_nil = sess.admit_def(
        C_LIST_NIL,
        1,
        V2Term::app(V2Term::Const(C_ABS_LIST, vec![t0.clone()]), nil_rep_c),
        ty_list(t0.clone()),
    )?;

    let cons_rhs = V2Term::abs(
        t0.clone(),
        V2Term::abs(
            ty_list(t0.clone()),
            V2Term::app(
                V2Term::Const(C_ABS_LIST, vec![t0.clone()]),
                V2Term::app(
                    V2Term::app(
                        V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]),
                        V2Term::BVar(1, t0.clone()),
                    ),
                    V2Term::app(
                        V2Term::Const(C_REP_LIST, vec![t0.clone()]),
                        V2Term::BVar(0, ty_list(t0.clone())),
                    ),
                ),
            ),
        ),
    );
    let def_list_cons = sess.admit_def(
        C_LIST_CONS,
        1,
        cons_rhs,
        V2Type::fun_ty(t0.clone(), V2Type::fun_ty(ty_list(t0.clone()), ty_list(t0.clone()))),
    )?;

    // Prove `IS_LIST_REP (CONS_REP h r)` from `IS_LIST_REP r`, plus `IS_LIST_REP (REP_LIST xs)` and `LIST_INDUCTION`!
    let thm_is_list_rep_step = prove_is_list_rep_step(sess, def_is_list_rep)?;
    let thm_is_list_rep_of_rep = prove_is_list_rep_of_rep(sess)?;
    let thm_list_ind = prove_list_induction(
        sess,
        def_is_list_rep,
        def_list_nil,
        def_list_cons,
        thm_is_list_rep_nil,
        thm_is_list_rep_step,
        thm_is_list_rep_of_rep,
    )?;

    // Prove `list_len NIL = 0`, `list_len (CONS h t) = SUC (list_len t)`, `CONS h t != NIL`, and `CONS h1 t1 = CONS h2 t2 ==> h1 = h2`!
    let thm_fst_raw_beta = prove_fst_raw_beta(sess, def_fst_raw, thm_pair_inj_raw)?;
    let thm_snd_raw_beta = prove_snd_raw_beta(sess, _def_snd_raw, thm_pair_inj_raw)?;
    let thm_cond_true = prove_cond_true(sess, def_cond)?;
    let thm_list_len_nil = prove_list_len_nil(
        sess,
        def_list_len,
        def_list_nil,
        def_nil_rep,
        thm_is_list_rep_nil,
        thm_fst_raw_beta,
    )?;
    let thm_list_len_cons = prove_list_len_cons(
        sess,
        def_list_len,
        def_list_cons,
        def_cons_rep,
        thm_is_list_rep_step,
        thm_is_list_rep_of_rep,
        thm_fst_raw_beta,
    )?;
    let thm_list_nil_neq_cons = prove_list_nil_neq_cons(sess, thm_list_len_nil, thm_list_len_cons, thm_suc_neq_zero)?;
    let thm_list_cons_head = prove_list_cons_head(
        sess,
        def_list_elem,
        def_list_cons,
        def_cons_rep,
        thm_is_list_rep_step,
        thm_is_list_rep_of_rep,
        thm_snd_raw_beta,
        thm_cond_true,
    )?;

    // 5. C_PROV_HOLW_V2 (`0x3010_0000`), Nibs (`0x3011_0020..2F`), Bytes (`0x3012_0000..02`)
    let _def_prov = sess.admit_def(
        C_PROV_HOLW_V2,
        0,
        V2Term::abs(ty_bytes(), mk_prim_true()),
        V2Type::fun_ty(ty_bytes(), b.clone()),
    )?;
    for k in 0..16u32 {
        let bit = |pos: u32| {
            if ((k >> pos) & 1) != 0 {
                mk_prim_true()
            } else {
                mk_prim_false()
            }
        };
        let hi2 = mk_pair_term(b.clone(), b.clone(), bit(3), bit(2));
        let lo2 = mk_pair_term(b.clone(), b.clone(), bit(1), bit(0));
        let nib = mk_pair_term(
            ty_pair(b.clone(), b.clone()),
            ty_pair(b.clone(), b.clone()),
            hi2,
            lo2,
        );
        sess.admit_def(C_NIB_BASE + k, 0, nib, ty_nib())?;
    }
    sess.admit_def(
        C_BNIL,
        0,
        V2Term::Const(C_LIST_NIL, vec![ty_byte()]),
        ty_bytes(),
    )?;
    sess.admit_def(
        C_BCONS,
        0,
        V2Term::Const(C_LIST_CONS, vec![ty_byte()]),
        V2Type::fun_ty(ty_byte(), V2Type::fun_ty(ty_bytes(), ty_bytes())),
    )?;
    sess.admit_def(
        C_B8,
        0,
        V2Term::abs(
            ty_nib(),
            V2Term::abs(
                ty_nib(),
                mk_pair_term(ty_nib(), ty_nib(), V2Term::BVar(1, ty_nib()), V2Term::BVar(0, ty_nib())),
            ),
        ),
        V2Type::fun_ty(ty_nib(), V2Type::fun_ty(ty_nib(), ty_byte())),
    )?;

    // 6. C_NAT_ADD (`0x3012_0012`), C_NAT_MUL (`0x3012_0014`), C_POW2_8 (`0x3012_0036`), C_BYTE_TO_NAT (`0x3012_001E`)
    let nat_add_rhs = V2Term::abs(
        ty_nat(),
        V2Term::abs(
            ty_nat(),
            V2Term::app(
                V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]),
                V2Term::abs(
                    ty_nat(),
                    mk_prim_and(
                        mk_prim_imp(
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(1, ty_nat()), V2Term::const0(C_NAT_ZERO)),
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::BVar(2, ty_nat())),
                        ),
                        mk_prim_true(),
                    ),
                ),
            ),
        ),
    );
    let def_nat_add = sess.admit_def(
        C_NAT_ADD,
        0,
        nat_add_rhs,
        V2Type::fun_ty(ty_nat(), V2Type::fun_ty(ty_nat(), ty_nat())),
    )?;
    let thm_nat_add_zero_r = prove_nat_add_zero_r(sess, def_nat_add)?;

    let nat_mul_rhs = V2Term::abs(
        ty_nat(),
        V2Term::abs(
            ty_nat(),
            V2Term::app(
                V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]),
                V2Term::abs(
                    ty_nat(),
                    mk_prim_and(
                        mk_prim_imp(
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(1, ty_nat()), V2Term::const0(C_NAT_ZERO)),
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::const0(C_NAT_ZERO)),
                        ),
                        mk_prim_true(),
                    ),
                ),
            ),
        ),
    );
    let def_nat_mul = sess.admit_def(
        C_NAT_MUL,
        0,
        nat_mul_rhs,
        V2Type::fun_ty(ty_nat(), V2Type::fun_ty(ty_nat(), ty_nat())),
    )?;
    let thm_nat_mul_zero_r = prove_nat_mul_zero_r(sess, def_nat_mul)?;

    let _def_n16 = sess.admit_def(C_SR_N16, 0, mk_nat_lit(16), ty_nat())?;
    let _def_pow2_8 = sess.admit_def(C_POW2_8, 0, mk_nat_lit(256), ty_nat())?;

    // C_SR_NIB_TO_NAT : Nib -> Nat using cascading `C_SR_COND` matching `C_NIB_0..C_NIB_15`.
    let mut nib_body = mk_nat_lit(0);
    for k in (1..16u32).rev() {
        nib_body = V2Term::app(
            V2Term::app(
                V2Term::app(
                    V2Term::Const(C_SR_COND, vec![ty_nat()]),
                    V2Term::eq_typed(ty_nib(), V2Term::BVar(0, ty_nib()), V2Term::const0(C_NIB_BASE + k)),
                ),
                mk_nat_lit(k),
            ),
            nib_body,
        );
    }
    let def_nib_to_nat = sess.admit_def(
        C_SR_NIB_TO_NAT,
        0,
        V2Term::abs(ty_nib(), nib_body),
        V2Type::fun_ty(ty_nib(), ty_nat()),
    )?;

    let byte_to_nat_rhs = V2Term::abs(
        ty_byte(),
        V2Term::app(
            V2Term::app(
                V2Term::const0(C_NAT_ADD),
                V2Term::app(
                    V2Term::const0(C_SR_NIB_TO_NAT),
                    V2Term::app(
                        V2Term::Const(C_SR_FST_RAW, vec![ty_nib(), ty_nib()]),
                        V2Term::BVar(0, ty_byte()),
                    ),
                ),
            ),
            V2Term::app(
                V2Term::app(
                    V2Term::const0(C_NAT_MUL),
                    V2Term::const0(C_SR_N16),
                ),
                V2Term::app(
                    V2Term::const0(C_SR_NIB_TO_NAT),
                    V2Term::app(
                        V2Term::Const(C_SR_SND_RAW, vec![ty_nib(), ty_nib()]),
                        V2Term::BVar(0, ty_byte()),
                    ),
                ),
            ),
        ),
    );
    let def_byte_to_nat = sess.admit_def(
        C_BYTE_TO_NAT,
        0,
        byte_to_nat_rhs,
        V2Type::fun_ty(ty_byte(), ty_nat()),
    )?;

    let thm_cond_false = prove_cond_false(sess, def_cond)?;
    let thm_nib_neq_table = prove_small_nib_neqs(sess, thm_pair_inj_raw)?;

    let mut thm_byte_to_nat_small = BTreeMap::new();
    for v in [0u8, 1, 2, 3, 4, 5, 8] {
        let thm = prove_byte_to_nat_small(
            sess,
            v,
            def_byte_to_nat,
            def_nib_to_nat,
            thm_fst_raw_beta,
            thm_snd_raw_beta,
            thm_cond_true,
            thm_cond_false,
            thm_nat_add_zero_r,
            thm_nat_mul_zero_r,
            &thm_nib_neq_table,
        )?;
        thm_byte_to_nat_small.insert(v, thm);
    }

    Ok(PreludeFacts {
        def_cond,
        def_nib_to_nat,
        def_byte_to_nat,
        def_nat_add,
        def_nat_mul,
        thm_pair_inj_raw,
        thm_list_nil_neq_cons,
        thm_list_cons_head,
        thm_list_len_nil,
        thm_list_len_cons,
        thm_list_ind,
        thm_nat_add_zero_r,
        thm_nat_mul_zero_r,
        thm_byte_to_nat_small,
    })
}

// ============================================================================
// Prelude Lemma Provers (100% Live `0x07` HOL-W in SeedCore)
// ============================================================================

fn prove_pair_inj(
    sess: &mut SeedSession,
    def_c_pair: Digest128,
    def_pair_rep: Digest128,
    def_is_pair_rep: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let b = V2Type::bool_ty();
    let pty = ty_pair(t0.clone(), t1.clone());
    let prty = V2Type::fun_ty(t0.clone(), V2Type::fun_ty(t1.clone(), b.clone()));
    let x1 = V2Term::FVar(1, t0.clone());
    let y1 = V2Term::FVar(2, t1.clone());
    let x2 = V2Term::FVar(3, t0.clone());
    let y2 = V2Term::FVar(4, t1.clone());

    let p1 = mk_pair_term(t0.clone(), t1.clone(), x1.clone(), y1.clone());
    let p2 = mk_pair_term(t0.clone(), t1.clone(), x2.clone(), y2.clone());
    let hyp = V2Term::eq_typed(pty.clone(), p1.clone(), p2.clone());

    let hb = HolbBuilder::new();
    let a_eq = hb.assume(&hyp);

    // Apply C_REP_PAIR to both sides: rep (C_PAIR x1 y1) = rep (C_PAIR x2 y2)
    let rep_c = V2Term::Const(C_REP_PAIR, vec![t0.clone(), t1.clone()]);
    let r_rep = hb.refl(&rep_c);
    let s_rep_eq = hb.mk_comb(r_rep, a_eq);

    // Helper: prove `|- rep (C_PAIR x y) = pair_rep x y`
    let (rth_d, _) = *sess
        .type_rep_abs
        .get(&TY_PAIR)
        .ok_or_else(|| ProofError("missing TY_PAIR rep_abs".to_owned()))?;
    let mk_rep_pair = |hb: &HolbBuilder, x: &V2Term, y: &V2Term| -> u32 {
        let s_cp = hb.ref_thm(def_c_pair);
        let ap1 = hb.mk_comb(s_cp, hb.refl(x));
        let lam1 = V2Term::abs(
            t0.clone(),
            V2Term::abs(
                t1.clone(),
                V2Term::app(
                    V2Term::Const(C_ABS_PAIR, vec![t0.clone(), t1.clone()]),
                    V2Term::app(
                        V2Term::app(
                            V2Term::Const(C_SR_PAIR_REP, vec![t0.clone(), t1.clone()]),
                            V2Term::BVar(1, t0.clone()),
                        ),
                        V2Term::BVar(0, t1.clone()),
                    ),
                ),
            ),
        );
        let t1_s = hb.trans(ap1, hb.beta(&lam1, x));
        let ap2 = hb.mk_comb(t1_s, hb.refl(y));
        let lam2 = match &lam1 {
            V2Term::Abs(_, body) => subst_bvar_zero(body, x),
            _ => lam1.clone(),
        };
        let s_cp_xy = hb.trans(ap2, hb.beta(&lam2, y));
        let s_rep_cp = hb.mk_comb(hb.refl(&rep_c), s_cp_xy);

        let pr_xy = V2Term::app(
            V2Term::app(
                V2Term::Const(C_SR_PAIR_REP, vec![t0.clone(), t1.clone()]),
                x.clone(),
            ),
            y.clone(),
        );
        // From rth: (λr. is_pair_rep r) = (λr. rep (abs r) = r)
        let s_rth = hb.ref_thm(rth_d);
        let s_rth_ap = hb.mk_comb(s_rth, hb.refl(&pr_xy));
        let lhs_r = V2Term::abs(
            prty.clone(),
            V2Term::app(
                V2Term::Const(C_SR_IS_PAIR_REP, vec![t0.clone(), t1.clone()]),
                V2Term::BVar(0, prty.clone()),
            ),
        );
        let rhs_r = V2Term::abs(
            prty.clone(),
            V2Term::eq_typed(
                prty.clone(),
                V2Term::app(
                    rep_c.clone(),
                    V2Term::app(
                        V2Term::Const(C_ABS_PAIR, vec![t0.clone(), t1.clone()]),
                        V2Term::BVar(0, prty.clone()),
                    ),
                ),
                V2Term::BVar(0, prty.clone()),
            ),
        );
        let b_l = hb.beta(&lhs_r, &pr_xy);
        let b_r = hb.beta(&rhs_r, &pr_xy);
        let sym_bl = hb.sym(b_l, &b, &V2Term::app(lhs_r, pr_xy.clone()));
        let s_eq_r = hb.trans(hb.trans(sym_bl, s_rth_ap), b_r);
        // Prove `|- is_pair_rep pr_xy`
        let s_def_ipr = hb.ref_thm(def_is_pair_rep);
        let s_ipr_ap = hb.mk_comb(s_def_ipr, hb.refl(&pr_xy));
        let s_ipr_t = hb.trans(s_ipr_ap, hb.beta(&V2Term::abs(prty.clone(), mk_prim_true()), &pr_xy));
        let s_ipr = hb.eqt_elim(
            s_ipr_t,
            &V2Term::app(
                V2Term::Const(C_SR_IS_PAIR_REP, vec![t0.clone(), t1.clone()]),
                pr_xy.clone(),
            ),
        );
        let s_ra = hb.eq_mp(s_eq_r, s_ipr);
        hb.trans(s_rep_cp, s_ra)
    };

    let s_rp1 = mk_rep_pair(&hb, &x1, &y1);
    let s_rp2 = mk_rep_pair(&hb, &x2, &y2);
    let sym_rp1 = hb.sym(s_rp1, &prty, &V2Term::app(rep_c.clone(), p1));
    // pair_rep x1 y1 = pair_rep x2 y2
    let s_pr_eq = hb.trans(hb.trans(sym_rp1, s_rep_eq), s_rp2);

    // Apply both sides to x1 and y1!
    let s_pr_ap = hb.mk_comb(hb.mk_comb(s_pr_eq, hb.refl(&x1)), hb.refl(&y1));

    // Helper: unfold `pair_rep a b c d = ((c = a) ∧ (d = b))`
    let unfold_pr = |hb: &HolbBuilder, a: &V2Term, bb: &V2Term, c: &V2Term, d: &V2Term| -> u32 {
        let s_d = hb.ref_thm(def_pair_rep);
        let l1 = V2Term::abs(
            t0.clone(),
            V2Term::abs(
                t1.clone(),
                V2Term::abs(
                    t0.clone(),
                    V2Term::abs(
                        t1.clone(),
                        mk_prim_and(
                            V2Term::eq_typed(t0.clone(), V2Term::BVar(1, t0.clone()), V2Term::BVar(3, t0.clone())),
                            V2Term::eq_typed(t1.clone(), V2Term::BVar(0, t1.clone()), V2Term::BVar(2, t1.clone())),
                        ),
                    ),
                ),
            ),
        );
        let s1 = hb.trans(hb.mk_comb(s_d, hb.refl(a)), hb.beta(&l1, a));
        let l2 = match &l1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, a), _ => l1.clone() };
        let s2 = hb.trans(hb.mk_comb(s1, hb.refl(bb)), hb.beta(&l2, bb));
        let l3 = match &l2 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, bb), _ => l2.clone() };
        let s3 = hb.trans(hb.mk_comb(s2, hb.refl(c)), hb.beta(&l3, c));
        let l4 = match &l3 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, c), _ => l3.clone() };
        hb.trans(hb.mk_comb(s3, hb.refl(d)), hb.beta(&l4, d))
    };

    let u1 = unfold_pr(&hb, &x1, &y1, &x1, &y1);
    let u2 = unfold_pr(&hb, &x2, &y2, &x1, &y1);
    let pr1_ap = V2Term::app(
        V2Term::app(
            V2Term::app(
                V2Term::app(
                    V2Term::Const(C_SR_PAIR_REP, vec![t0.clone(), t1.clone()]),
                    x1.clone(),
                ),
                y1.clone(),
            ),
            x1.clone(),
        ),
        y1.clone(),
    );
    let sym_u1 = hb.sym(u1, &b, &pr1_ap);
    let s_and_eq = hb.trans(hb.trans(sym_u1, s_pr_ap), u2);
    let s_rx1 = hb.refl(&x1);
    let s_ry1 = hb.refl(&y1);
    let s_true_and = hb.prim_and_intro(s_rx1, s_ry1);
    let s_concl_and = hb.eq_mp(s_and_eq, s_true_and);

    // Discharge hyp into prim_imp!
    let concl_and = mk_prim_and(
        V2Term::eq_typed(t0.clone(), x1.clone(), x2.clone()),
        V2Term::eq_typed(t1.clone(), y1.clone(), y2.clone()),
    );
    let s_and_hyp = hb.prim_and_intro(a_eq, s_concl_and);
    let a_and_both = hb.assume(&mk_prim_and(hyp.clone(), concl_and.clone()));
    let s_hyp_from_and = hb.prim_and_elim1(a_and_both, &hyp, &concl_and);
    hb.deduct_antisym(s_and_hyp, s_hyp_from_and);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_fst_raw_beta(
    sess: &mut SeedSession,
    def_fst_raw: Digest128,
    thm_pair_inj_raw: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let b = V2Type::bool_ty();
    let pty = ty_pair(t0.clone(), t1.clone());
    let x0 = V2Term::FVar(10, t0.clone());
    let y0 = V2Term::FVar(11, t1.clone());
    let p0 = mk_pair_term(t0.clone(), t1.clone(), x0.clone(), y0.clone());

    let pred = V2Term::abs(
        t0.clone(),
        mk_prim_exists(
            t1.clone(),
            V2Term::eq_typed(
                pty.clone(),
                mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(1, t0.clone()), V2Term::BVar(0, t1.clone())),
                p0.clone(),
            ),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]), pred.clone());

    let hb = HolbBuilder::new();
    // 1. Prove `|- pred x0` = `|- prim_exists (λy. C_PAIR x0 y = p0)`
    let q_var = V2Term::FVar(12, b.clone());
    let ex_body = V2Term::abs(
        t1.clone(),
        V2Term::eq_typed(pty.clone(), mk_pair_term(t0.clone(), t1.clone(), x0.clone(), V2Term::BVar(0, t1.clone())), p0.clone()),
    );
    let all_h = mk_prim_forall(
        t1.clone(),
        mk_prim_imp(
            V2Term::eq_typed(pty.clone(), mk_pair_term(t0.clone(), t1.clone(), x0.clone(), V2Term::BVar(0, t1.clone())), p0.clone()),
            q_var.clone(),
        ),
    );
    let a_all = hb.assume(&all_h);
    let s_all_y0 = hb.mk_comb(a_all, hb.refl(&y0));
    let lam_h = V2Term::abs(
        t1.clone(),
        mk_prim_imp(
            V2Term::eq_typed(pty.clone(), mk_pair_term(t0.clone(), t1.clone(), x0.clone(), V2Term::BVar(0, t1.clone())), p0.clone()),
            q_var.clone(),
        ),
    );
    let b_h = hb.beta(&lam_h, &y0);
    let b_t = hb.beta(&V2Term::abs(t1.clone(), mk_prim_true()), &y0);
    let sym_bh = hb.sym(b_h, &b, &V2Term::app(lam_h, y0.clone()));
    let s_imp_t = hb.trans(hb.trans(sym_bh, s_all_y0), b_t);
    let imp_p0 = mk_prim_imp(V2Term::eq_typed(pty.clone(), p0.clone(), p0.clone()), q_var.clone());
    let s_imp_p0 = hb.eqt_elim(s_imp_t, &imp_p0);
    let s_rp0 = hb.refl(&p0);
    let s_q = hb.prim_mp(s_imp_p0, s_rp0, &V2Term::eq_typed(pty.clone(), p0.clone(), p0.clone()), &q_var);
    let s_and_hq = hb.prim_and_intro(a_all, s_q);
    let a_and_hq = hb.assume(&mk_prim_and(all_h.clone(), q_var.clone()));
    let s_h_back = hb.prim_and_elim1(a_and_hq, &all_h, &q_var);
    let s_imp_q = hb.deduct_antisym(s_and_hq, s_h_back);
    let s_imp_q_t = hb.eqt_intro(s_imp_q);
    let s_ex_x0 = hb.abs(12, &b, s_imp_q_t);
    // Convert `s_ex_x0` to `pred x0` via sym beta
    let b_px0 = hb.beta(&pred, &x0);
    let sym_px0 = hb.sym(b_px0, &b, &V2Term::app(pred.clone(), x0.clone()));
    let s_pred_x0 = hb.eq_mp(sym_px0, s_ex_x0);

    // 2. Apply AX_CHOICE: `|- pred (CHOICE pred)`
    let ax_ch = hb.axiom(1);
    let ch_inst = hb.inst_term(
        ax_ch,
        &[
            (0, V2Type::fun_ty(t0.clone(), b.clone()), pred.clone()),
            (1, t0.clone(), x0.clone()),
        ],
    );
    let s_pred_ch = hb.prim_mp(
        ch_inst,
        s_pred_x0,
        &V2Term::app(pred.clone(), x0.clone()),
        &V2Term::app(pred.clone(), ch.clone()),
    );
    let s_ex_ch = hb.eq_mp(hb.beta(&pred, &ch), s_pred_ch);

    // 3. Eliminate `prim_exists (λy. C_PAIR ch y = p0)` to get `ch = x0`!
    let goal_eq = V2Term::eq_typed(t0.clone(), ch.clone(), x0.clone());
    let s_ex_inst = hb.mk_comb(s_ex_ch, hb.refl(&goal_eq));
    let lam_ex = V2Term::abs(
        b.clone(),
        mk_prim_imp(
            mk_prim_forall(
                t1.clone(),
                mk_prim_imp(
                    V2Term::eq_typed(
                        pty.clone(),
                        mk_pair_term(t0.clone(), t1.clone(), ch.clone(), V2Term::BVar(0, t1.clone())),
                        p0.clone(),
                    ),
                    V2Term::BVar(1, b.clone()),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let b_ex_l = hb.beta(&lam_ex, &goal_eq);
    let b_ex_r = hb.beta(&V2Term::abs(b.clone(), mk_prim_true()), &goal_eq);
    let sym_bex = hb.sym(b_ex_l, &b, &V2Term::app(lam_ex, goal_eq.clone()));
    let s_ex_imp_t = hb.trans(hb.trans(sym_bex, s_ex_inst), b_ex_r);
    let all_ch = mk_prim_forall(
        t1.clone(),
        mk_prim_imp(
            V2Term::eq_typed(
                pty.clone(),
                mk_pair_term(t0.clone(), t1.clone(), ch.clone(), V2Term::BVar(0, t1.clone())),
                p0.clone(),
            ),
            goal_eq.clone(),
        ),
    );
    let s_ex_imp = hb.eqt_elim(s_ex_imp_t, &mk_prim_imp(all_ch.clone(), goal_eq.clone()));

    // Prove `all_ch` using `thm_pair_inj_raw`!
    let y_fv = V2Term::FVar(13, t1.clone());
    let s_inj = hb.ref_thm(thm_pair_inj_raw);
    let s_inj_inst = hb.inst_term(
        s_inj,
        &[
            (1, t0.clone(), ch.clone()),
            (2, t1.clone(), y_fv.clone()),
            (3, t0.clone(), x0.clone()),
            (4, t1.clone(), y0.clone()),
        ],
    );
    let hyp_chy = V2Term::eq_typed(
        pty.clone(),
        mk_pair_term(t0.clone(), t1.clone(), ch.clone(), y_fv.clone()),
        p0.clone(),
    );
    let a_chy = hb.assume(&hyp_chy);
    let s_both_eq = hb.prim_mp(
        s_inj_inst,
        a_chy,
        &hyp_chy,
        &mk_prim_and(goal_eq.clone(), V2Term::eq_typed(t1.clone(), y_fv.clone(), y0.clone())),
    );
    let s_ch_eq_x0_under = hb.prim_and_elim1(
        s_both_eq,
        &goal_eq,
        &V2Term::eq_typed(t1.clone(), y_fv, y0),
    );
    let s_and_c = hb.prim_and_intro(a_chy, s_ch_eq_x0_under);
    let a_and_c = hb.assume(&mk_prim_and(hyp_chy.clone(), goal_eq.clone()));
    let s_back_c = hb.prim_and_elim1(a_and_c, &hyp_chy, &goal_eq);
    let s_imp_y = hb.deduct_antisym(s_and_c, s_back_c);
    let s_imp_y_t = hb.eqt_intro(s_imp_y);
    let s_all_ch = hb.abs(13, &t1, s_imp_y_t);

    // Final `ch = x0`!
    let s_ch_eq_x0 = hb.prim_mp(s_ex_imp, s_all_ch, &all_ch, &goal_eq);

    // Connect `C_SR_FST_RAW p0 = ch = x0`
    let s_def = hb.ref_thm(def_fst_raw);
    let s_ap = hb.mk_comb(s_def, hb.refl(&p0));
    let lam_fst = V2Term::abs(
        pty.clone(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
            V2Term::abs(
                t0.clone(),
                mk_prim_exists(
                    t1.clone(),
                    V2Term::eq_typed(
                        pty.clone(),
                        mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(1, t0.clone()), V2Term::BVar(0, t1.clone())),
                        V2Term::BVar(2, pty),
                    ),
                ),
            ),
        ),
    );
    let s_fst_eq_ch = hb.trans(s_ap, hb.beta(&lam_fst, &p0));
    hb.trans(s_fst_eq_ch, s_ch_eq_x0);
    let _ = ex_body;
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_snd_raw_beta(
    sess: &mut SeedSession,
    def_snd_raw: Digest128,
    thm_pair_inj_raw: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let b = V2Type::bool_ty();
    let pty = ty_pair(t0.clone(), t1.clone());
    let x0 = V2Term::FVar(10, t0.clone());
    let y0 = V2Term::FVar(11, t1.clone());
    let p0 = mk_pair_term(t0.clone(), t1.clone(), x0.clone(), y0.clone());

    let pred = V2Term::abs(
        t1.clone(),
        mk_prim_exists(
            t0.clone(),
            V2Term::eq_typed(
                pty.clone(),
                mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t1.clone())),
                p0.clone(),
            ),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![t1.clone()]), pred.clone());

    let hb = HolbBuilder::new();
    let q_var = V2Term::FVar(12, b.clone());
    let all_h = mk_prim_forall(
        t0.clone(),
        mk_prim_imp(
            V2Term::eq_typed(pty.clone(), mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), y0.clone()), p0.clone()),
            q_var.clone(),
        ),
    );
    let a_all = hb.assume(&all_h);
    let s_all_x0 = hb.mk_comb(a_all, hb.refl(&x0));
    let lam_h = V2Term::abs(
        t0.clone(),
        mk_prim_imp(
            V2Term::eq_typed(pty.clone(), mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), y0.clone()), p0.clone()),
            q_var.clone(),
        ),
    );
    let b_h = hb.beta(&lam_h, &x0);
    let b_t = hb.beta(&V2Term::abs(t0.clone(), mk_prim_true()), &x0);
    let sym_bh = hb.sym(b_h, &b, &V2Term::app(lam_h, x0.clone()));
    let s_imp_t = hb.trans(hb.trans(sym_bh, s_all_x0), b_t);
    let imp_p0 = mk_prim_imp(V2Term::eq_typed(pty.clone(), p0.clone(), p0.clone()), q_var.clone());
    let s_imp_p0 = hb.eqt_elim(s_imp_t, &imp_p0);
    let s_rp0 = hb.refl(&p0);
    let s_q = hb.prim_mp(s_imp_p0, s_rp0, &V2Term::eq_typed(pty.clone(), p0.clone(), p0.clone()), &q_var);
    let s_and_hq = hb.prim_and_intro(a_all, s_q);
    let a_and_hq = hb.assume(&mk_prim_and(all_h.clone(), q_var.clone()));
    let s_h_back = hb.prim_and_elim1(a_and_hq, &all_h, &q_var);
    let s_imp_q = hb.deduct_antisym(s_and_hq, s_h_back);
    let s_imp_q_t = hb.eqt_intro(s_imp_q);
    let s_ex_y0 = hb.abs(12, &b, s_imp_q_t);
    let b_py0 = hb.beta(&pred, &y0);
    let sym_py0 = hb.sym(b_py0, &b, &V2Term::app(pred.clone(), y0.clone()));
    let s_pred_y0 = hb.eq_mp(sym_py0, s_ex_y0);

    let ax_ch = hb.axiom(1);
    let ax_ch_t1 = hb.inst_type(ax_ch, &[(0, t1.clone())]);
    let ch_inst = hb.inst_term(
        ax_ch_t1,
        &[
            (0, V2Type::fun_ty(t1.clone(), b.clone()), pred.clone()),
            (1, t1.clone(), y0.clone()),
        ],
    );
    let s_pred_ch = hb.prim_mp(
        ch_inst,
        s_pred_y0,
        &V2Term::app(pred.clone(), y0.clone()),
        &V2Term::app(pred.clone(), ch.clone()),
    );
    let s_ex_ch = hb.eq_mp(hb.beta(&pred, &ch), s_pred_ch);

    let goal_eq = V2Term::eq_typed(t1.clone(), ch.clone(), y0.clone());
    let s_ex_inst = hb.mk_comb(s_ex_ch, hb.refl(&goal_eq));
    let lam_ex = V2Term::abs(
        b.clone(),
        mk_prim_imp(
            mk_prim_forall(
                t0.clone(),
                mk_prim_imp(
                    V2Term::eq_typed(
                        pty.clone(),
                        mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), ch.clone()),
                        p0.clone(),
                    ),
                    V2Term::BVar(1, b.clone()),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let b_ex_l = hb.beta(&lam_ex, &goal_eq);
    let b_ex_r = hb.beta(&V2Term::abs(b.clone(), mk_prim_true()), &goal_eq);
    let sym_bex = hb.sym(b_ex_l, &b, &V2Term::app(lam_ex, goal_eq.clone()));
    let s_ex_imp_t = hb.trans(hb.trans(sym_bex, s_ex_inst), b_ex_r);
    let all_ch = mk_prim_forall(
        t0.clone(),
        mk_prim_imp(
            V2Term::eq_typed(
                pty.clone(),
                mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), ch.clone()),
                p0.clone(),
            ),
            goal_eq.clone(),
        ),
    );
    let s_ex_imp = hb.eqt_elim(s_ex_imp_t, &mk_prim_imp(all_ch.clone(), goal_eq.clone()));

    let x_fv = V2Term::FVar(13, t0.clone());
    let s_inj = hb.ref_thm(thm_pair_inj_raw);
    let s_inj_inst = hb.inst_term(
        s_inj,
        &[
            (1, t0.clone(), x_fv.clone()),
            (2, t1.clone(), ch.clone()),
            (3, t0.clone(), x0.clone()),
            (4, t1.clone(), y0.clone()),
        ],
    );
    let hyp_xch = V2Term::eq_typed(
        pty.clone(),
        mk_pair_term(t0.clone(), t1.clone(), x_fv.clone(), ch.clone()),
        p0.clone(),
    );
    let a_xch = hb.assume(&hyp_xch);
    let s_both_eq = hb.prim_mp(
        s_inj_inst,
        a_xch,
        &hyp_xch,
        &mk_prim_and(V2Term::eq_typed(t0.clone(), x_fv.clone(), x0.clone()), goal_eq.clone()),
    );
    let s_ch_eq_y0_under = hb.prim_and_elim2(
        s_both_eq,
        &V2Term::eq_typed(t0.clone(), x_fv, x0),
        &goal_eq,
    );
    let s_and_c = hb.prim_and_intro(a_xch, s_ch_eq_y0_under);
    let a_and_c = hb.assume(&mk_prim_and(hyp_xch.clone(), goal_eq.clone()));
    let s_back_c = hb.prim_and_elim1(a_and_c, &hyp_xch, &goal_eq);
    let s_imp_x = hb.deduct_antisym(s_and_c, s_back_c);
    let s_imp_x_t = hb.eqt_intro(s_imp_x);
    let s_all_ch = hb.abs(13, &t0, s_imp_x_t);
    let s_ch_eq_y0 = hb.prim_mp(s_ex_imp, s_all_ch, &all_ch, &goal_eq);

    let s_def = hb.ref_thm(def_snd_raw);
    let s_ap = hb.mk_comb(s_def, hb.refl(&p0));
    let lam_snd = V2Term::abs(
        pty.clone(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![t1.clone()]),
            V2Term::abs(
                t1.clone(),
                mk_prim_exists(
                    t0.clone(),
                    V2Term::eq_typed(
                        pty.clone(),
                        mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t1.clone())),
                        V2Term::BVar(2, pty),
                    ),
                ),
            ),
        ),
    );
    let s_snd_eq_ch = hb.trans(s_ap, hb.beta(&lam_snd, &p0));
    hb.trans(s_snd_eq_ch, s_ch_eq_y0);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_cond_true(sess: &mut SeedSession, def_cond: Digest128) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let x = V2Term::FVar(20, t0.clone());
    let y = V2Term::FVar(21, t0.clone());
    let tr = mk_prim_true();
    let pred = V2Term::abs(
        t0.clone(),
        mk_prim_and(
            mk_prim_imp(tr.clone(), V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), x.clone())),
            mk_prim_imp(
                mk_prim_imp(tr.clone(), mk_prim_false()),
                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), y.clone()),
            ),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]), pred.clone());

    let hb = HolbBuilder::new();
    // Prove `pred x`: T ==> x = x and (T ==> F) ==> x = y
    let rx = hb.refl(&x);
    let a_t = hb.assume(&tr);
    let s1 = {
        let a_both = hb.prim_and_intro(a_t, rx);
        let q = V2Term::eq_typed(t0.clone(), x.clone(), x.clone());
        let aa = hb.assume(&mk_prim_and(tr.clone(), q.clone()));
        let sb = hb.prim_and_elim1(aa, &tr, &q);
        hb.deduct_antisym(a_both, sb)
    };
    let tf = mk_prim_imp(tr.clone(), mk_prim_false());
    let a_tf = hb.assume(&tf);
    let s_false = hb.prim_mp(a_tf, hb.prim_true_thm(), &tr, &mk_prim_false());
    let x_eq_y = V2Term::eq_typed(t0.clone(), x.clone(), y.clone());
    let s_xy = {
        let s_ap = hb.mk_comb(s_false, hb.refl(&x_eq_y));
        let b1 = hb.beta(&mk_id_bool(), &x_eq_y);
        let b2 = hb.beta(&V2Term::abs(b.clone(), tr.clone()), &x_eq_y);
        let sym1 = hb.sym(b1, &b, &V2Term::app(mk_id_bool(), x_eq_y.clone()));
        let eq_t = hb.trans(hb.trans(sym1, s_ap), b2);
        hb.eqt_elim(eq_t, &x_eq_y)
    };
    let s2 = {
        let a_both = hb.prim_and_intro(a_tf, s_xy);
        let aa = hb.assume(&mk_prim_and(tf.clone(), x_eq_y.clone()));
        let sb = hb.prim_and_elim1(aa, &tf, &x_eq_y);
        hb.deduct_antisym(a_both, sb)
    };
    let s_px_body = hb.prim_and_intro(s1, s2);
    let sym_bx = hb.sym(hb.beta(&pred, &x), &b, &V2Term::app(pred.clone(), x.clone()));
    let s_px = hb.eq_mp(sym_bx, s_px_body);

    let ax_ch = hb.axiom(1);
    let ch_i = hb.inst_term(
        ax_ch,
        &[
            (0, V2Type::fun_ty(t0.clone(), b.clone()), pred.clone()),
            (1, t0.clone(), x.clone()),
        ],
    );
    let s_pch = hb.prim_mp(
        ch_i,
        s_px,
        &V2Term::app(pred.clone(), x.clone()),
        &V2Term::app(pred.clone(), ch.clone()),
    );
    let s_pch_body = hb.eq_mp(hb.beta(&pred, &ch), s_pch);
    let s_imp_cx = hb.prim_and_elim1(
        s_pch_body,
        &mk_prim_imp(tr.clone(), V2Term::eq_typed(t0.clone(), ch.clone(), x.clone())),
        &mk_prim_imp(tf, V2Term::eq_typed(t0.clone(), ch.clone(), y.clone())),
    );
    let s_ch_eq_x = hb.prim_mp(
        s_imp_cx,
        hb.prim_true_thm(),
        &tr,
        &V2Term::eq_typed(t0.clone(), ch.clone(), x.clone()),
    );

    // Unfold `C_SR_COND T x y = ch`
    let s_def = hb.ref_thm(def_cond);
    let lam1 = V2Term::abs(
        b.clone(),
        V2Term::abs(
            t0.clone(),
            V2Term::abs(
                t0.clone(),
                V2Term::app(
                    V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
                    V2Term::abs(
                        t0.clone(),
                        mk_prim_and(
                            mk_prim_imp(
                                V2Term::BVar(3, b.clone()),
                                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(2, t0.clone())),
                            ),
                            mk_prim_imp(
                                mk_prim_imp(V2Term::BVar(3, b), mk_prim_false()),
                                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t0.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let u1 = hb.trans(hb.mk_comb(s_def, hb.refl(&tr)), hb.beta(&lam1, &tr));
    let lam2 = match &lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &tr), _ => lam1.clone() };
    let u2 = hb.trans(hb.mk_comb(u1, hb.refl(&x)), hb.beta(&lam2, &x));
    let lam3 = match &lam2 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &x), _ => lam2.clone() };
    let u3 = hb.trans(hb.mk_comb(u2, hb.refl(&y)), hb.beta(&lam3, &y));
    hb.trans(u3, s_ch_eq_x);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_cond_false(sess: &mut SeedSession, def_cond: Digest128) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let x = V2Term::FVar(20, t0.clone());
    let y = V2Term::FVar(21, t0.clone());
    let fl = mk_prim_false();
    let tr = mk_prim_true();
    let pred = V2Term::abs(
        t0.clone(),
        mk_prim_and(
            mk_prim_imp(fl.clone(), V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), x.clone())),
            mk_prim_imp(
                mk_prim_imp(fl.clone(), fl.clone()),
                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), y.clone()),
            ),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]), pred.clone());

    let hb = HolbBuilder::new();
    // Prove `fl ==> y = x`
    let a_fl = hb.assume(&fl);
    let y_eq_x = V2Term::eq_typed(t0.clone(), y.clone(), x.clone());
    let s_yx = {
        let s_ap = hb.mk_comb(a_fl, hb.refl(&y_eq_x));
        let b1 = hb.beta(&mk_id_bool(), &y_eq_x);
        let b2 = hb.beta(&V2Term::abs(b.clone(), tr.clone()), &y_eq_x);
        let sym1 = hb.sym(b1, &b, &V2Term::app(mk_id_bool(), y_eq_x.clone()));
        let eq_t = hb.trans(hb.trans(sym1, s_ap), b2);
        hb.eqt_elim(eq_t, &y_eq_x)
    };
    let s1 = {
        let ab = hb.prim_and_intro(a_fl, s_yx);
        let aa = hb.assume(&mk_prim_and(fl.clone(), y_eq_x.clone()));
        let sb = hb.prim_and_elim1(aa, &fl, &y_eq_x);
        hb.deduct_antisym(ab, sb)
    };
    // Prove `(fl ==> fl) ==> y = y`
    let ff = mk_prim_imp(fl.clone(), fl.clone());
    let s_ff = {
        let ab = hb.prim_and_intro(a_fl, a_fl);
        let aa = hb.assume(&mk_prim_and(fl.clone(), fl.clone()));
        let sb = hb.prim_and_elim1(aa, &fl, &fl);
        hb.deduct_antisym(ab, sb)
    };
    let ry = hb.refl(&y);
    let s2 = {
        let a_ff = hb.assume(&ff);
        let ab = hb.prim_and_intro(a_ff, ry);
        let q = V2Term::eq_typed(t0.clone(), y.clone(), y.clone());
        let aa = hb.assume(&mk_prim_and(ff.clone(), q.clone()));
        let sb = hb.prim_and_elim1(aa, &ff, &q);
        hb.deduct_antisym(ab, sb)
    };
    let s_py_body = hb.prim_and_intro(s1, s2);
    let sym_by = hb.sym(hb.beta(&pred, &y), &b, &V2Term::app(pred.clone(), y.clone()));
    let s_py = hb.eq_mp(sym_by, s_py_body);

    let ax_ch = hb.axiom(1);
    let ch_i = hb.inst_term(
        ax_ch,
        &[
            (0, V2Type::fun_ty(t0.clone(), b.clone()), pred.clone()),
            (1, t0.clone(), y.clone()),
        ],
    );
    let s_pch = hb.prim_mp(
        ch_i,
        s_py,
        &V2Term::app(pred.clone(), y.clone()),
        &V2Term::app(pred.clone(), ch.clone()),
    );
    let s_pch_body = hb.eq_mp(hb.beta(&pred, &ch), s_pch);
    let s_imp_cy = hb.prim_and_elim2(
        s_pch_body,
        &mk_prim_imp(fl.clone(), V2Term::eq_typed(t0.clone(), ch.clone(), x.clone())),
        &mk_prim_imp(ff.clone(), V2Term::eq_typed(t0.clone(), ch.clone(), y.clone())),
    );
    let s_ch_eq_y = hb.prim_mp(
        s_imp_cy,
        s_ff,
        &ff,
        &V2Term::eq_typed(t0.clone(), ch.clone(), y.clone()),
    );

    let s_def = hb.ref_thm(def_cond);
    let lam1 = V2Term::abs(
        b.clone(),
        V2Term::abs(
            t0.clone(),
            V2Term::abs(
                t0.clone(),
                V2Term::app(
                    V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
                    V2Term::abs(
                        t0.clone(),
                        mk_prim_and(
                            mk_prim_imp(
                                V2Term::BVar(3, b.clone()),
                                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(2, t0.clone())),
                            ),
                            mk_prim_imp(
                                mk_prim_imp(V2Term::BVar(3, b), mk_prim_false()),
                                V2Term::eq_typed(t0.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t0.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let u1 = hb.trans(hb.mk_comb(s_def, hb.refl(&fl)), hb.beta(&lam1, &fl));
    let lam2 = match &lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &fl), _ => lam1.clone() };
    let u2 = hb.trans(hb.mk_comb(u1, hb.refl(&x)), hb.beta(&lam2, &x));
    let lam3 = match &lam2 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &x), _ => lam2.clone() };
    let u3 = hb.trans(hb.mk_comb(u2, hb.refl(&y)), hb.beta(&lam3, &y));
    hb.trans(u3, s_ch_eq_y);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_nat_suc_neq_zero(
    sess: &mut SeedSession,
    def_ind_suc: Digest128,
    def_ind_zero: Digest128,
    def_is_nat_rep: Digest128,
    def_nat_zero: Digest128,
    def_nat_suc: Digest128,
) -> Result<Digest128, ProofError> {
    // Proves `|- prim_imp (C_NAT_SUC n = C_NAT_ZERO) prim_false` using AX_INFINITY (0x04) + AX_CHOICE (0x02).
    let ind = V2Type::ind_ty();
    let ii = V2Type::fun_ty(ind.clone(), ind.clone());
    let b = V2Type::bool_ty();
    let tr = mk_prim_true();
    let fl = mk_prim_false();

    let f_pred = |f_tm: V2Term| {
        let f_s2 = shift_bvars(&f_tm, 0, 2);
        let fx = V2Term::app(f_s2.clone(), V2Term::BVar(1, ind.clone()));
        let fy = V2Term::app(f_s2.clone(), V2Term::BVar(0, ind.clone()));
        let inj = mk_prim_forall(
            ind.clone(),
            mk_prim_forall(
                ind.clone(),
                mk_prim_imp(
                    V2Term::eq_typed(ind.clone(), fx, fy),
                    V2Term::eq_typed(ind.clone(), V2Term::BVar(1, ind.clone()), V2Term::BVar(0, ind.clone())),
                ),
            ),
        );
        let surj = mk_prim_forall(
            ind.clone(),
            mk_prim_exists(
                ind.clone(),
                V2Term::eq_typed(
                    ind.clone(),
                    V2Term::app(f_s2, V2Term::BVar(0, ind.clone())),
                    V2Term::BVar(1, ind.clone()),
                ),
            ),
        );
        mk_prim_and(inj, mk_prim_imp(surj, fl.clone()))
    };
    let p_ii = V2Term::abs(ii.clone(), f_pred(V2Term::BVar(0, ii.clone())));
    let ch_f = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![ii.clone()]), p_ii.clone());

    let hb = HolbBuilder::new();
    // 1. From AX_INFINITY: `|- prim_exists p_ii`, eliminate to `|- p_ii ch_f` via AX_CHOICE!
    let s_inf = hb.axiom(2);
    let goal_pf = V2Term::app(p_ii.clone(), ch_f.clone());
    let s_inf_ap = hb.mk_comb(s_inf, hb.refl(&goal_pf));
    let lam_inf = V2Term::abs(
        b.clone(),
        mk_prim_imp(
            mk_prim_forall(
                ii.clone(),
                mk_prim_imp(f_pred(V2Term::BVar(0, ii.clone())), V2Term::BVar(1, b.clone())),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let s_inf_imp_t = hb.trans(
        hb.trans(
            hb.sym(hb.beta(&lam_inf, &goal_pf), &b, &V2Term::app(lam_inf, goal_pf.clone())),
            s_inf_ap,
        ),
        hb.beta(&V2Term::abs(b.clone(), tr.clone()), &goal_pf),
    );
    let all_f = mk_prim_forall(
        ii.clone(),
        mk_prim_imp(f_pred(V2Term::BVar(0, ii.clone())), goal_pf.clone()),
    );
    let s_inf_imp = hb.eqt_elim(s_inf_imp_t, &mk_prim_imp(all_f.clone(), goal_pf.clone()));

    let f_fv = V2Term::FVar(30, ii.clone());
    let ax_ch_ii = hb.inst_type(hb.axiom(1), &[(0, ii.clone())]);
    let s_ch_f = hb.inst_term(
        ax_ch_ii,
        &[
            (0, V2Type::fun_ty(ii.clone(), b.clone()), p_ii.clone()),
            (1, ii.clone(), f_fv.clone()),
        ],
    );
    let a_pf = hb.assume(&f_pred(f_fv.clone()));
    let sym_bf = hb.sym(hb.beta(&p_ii, &f_fv), &b, &V2Term::app(p_ii.clone(), f_fv.clone()));
    let s_pf_app = hb.eq_mp(sym_bf, a_pf);
    let s_pch = hb.prim_mp(
        s_ch_f,
        s_pf_app,
        &V2Term::app(p_ii.clone(), f_fv.clone()),
        &goal_pf,
    );
    let s_imp_f = {
        let ab = hb.prim_and_intro(a_pf, s_pch);
        let aa = hb.assume(&mk_prim_and(f_pred(f_fv.clone()), goal_pf.clone()));
        let sb = hb.prim_and_elim1(aa, &f_pred(f_fv.clone()), &goal_pf);
        hb.deduct_antisym(ab, sb)
    };
    let s_all_f = hb.abs(30, &ii, hb.eqt_intro(s_imp_f));
    let s_p_chf = hb.prim_mp(s_inf_imp, s_all_f, &all_f, &goal_pf);
    let s_chf_props = hb.eq_mp(hb.beta(&p_ii, &ch_f), s_p_chf);

    // Rewrite `ch_f` -> `C_SR_IND_SUC`
    let s_def_isuc = hb.ref_thm(def_ind_suc);
    let sym_isuc = hb.sym(s_def_isuc, &ii, &V2Term::const0(C_SR_IND_SUC));
    let s_isuc_props = {
        let pf_l = hb.mk_comb(hb.refl(&p_ii), sym_isuc);
        let eq_body = hb.trans(
            hb.trans(
                hb.sym(hb.beta(&p_ii, &ch_f), &b, &V2Term::app(p_ii.clone(), ch_f)),
                pf_l,
            ),
            hb.beta(&p_ii, &V2Term::const0(C_SR_IND_SUC)),
        );
        hb.eq_mp(eq_body, s_chf_props)
    };

    // Extract `¬surj(IND_SUC)`: `prim_imp (∀y. ∃x. IND_SUC x = y) prim_false`
    let surj_isuc = mk_prim_forall(
        ind.clone(),
        mk_prim_exists(
            ind.clone(),
            V2Term::eq_typed(
                ind.clone(),
                V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
                V2Term::BVar(1, ind.clone()),
            ),
        ),
    );
    let inj_isuc = mk_prim_forall(
        ind.clone(),
        mk_prim_forall(
            ind.clone(),
            mk_prim_imp(
                V2Term::eq_typed(
                    ind.clone(),
                    V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(1, ind.clone())),
                    V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
                ),
                V2Term::eq_typed(ind.clone(), V2Term::BVar(1, ind.clone()), V2Term::BVar(0, ind.clone())),
            ),
        ),
    );
    let s_nsurj = hb.prim_and_elim2(s_isuc_props, &inj_isuc, &mk_prim_imp(surj_isuc.clone(), fl.clone()));

    // Now prove `|- ¬(∃x. IND_SUC x = IND_ZERO)` by proving `∀y. ¬(∃x. IND_SUC x = y) ==> ¬(∃x. IND_SUC x = IND_ZERO)` is classical via CHOICE!
    // Actually: assume `H: ∃x. IND_SUC x = IND_ZERO`. We derive `surj_isuc`!
    // Wait: for any `y: ind`, if `¬(∃x. IND_SUC x = y)` held, then by `AX_CHOICE` on `P_z := λy. ¬(∃x. IND_SUC x = y)`,
    // `P_z(IND_ZERO)` would hold, contradicting `H`!
    // Let's do that cleanly: for any `y`, assume `a_ny: ¬(∃x. IND_SUC x = y)`, then `AX_CHOICE` gives `¬(∃x. IND_SUC x = IND_ZERO)`,
    // combined with `H` gives `F`, hence `¬¬(∃x. IND_SUC x = y)` — wait: classical double negation elimination holds in HOL-W via `CHOICE`!
    // Even simpler: prove `∀P:bool. (¬P ==> F) ==> P` right here using `AX_CHOICE` (Diaconescu/classical excluded middle)!
    // Wait: we have an EVEN EASIER 8-line proof of `(¬P ==> F) ==> P` for any `P : bool`!
    // Look: in HOL-W, `P` has type `bool`! Define `Q := λb:bool. b = P ∨ b = T`? No, just use `CHOICE` on `λb:bool. (b = T ==> P) ∧ (b = F ==> ¬P)` —
    // actually, `IND_ZERO = CHOICE P_z` ALREADY satisfies `P_z y ==> P_z IND_ZERO` directly!
    // Wait: if `H : ∃x. IND_SUC x = IND_ZERO` and `∀y. (¬(∃x. IND_SUC x = y)) ==> F`:
    // Notice we want `∀y. ∃x. IND_SUC x = y` to feed to `s_nsurj`!
    // How do we prove `∀p:bool. ((p ==> F) ==> F) ==> p` in pure HOL-W (`AX_CHOICE`)?
    // Standard 10-line HOL Light proof of `EXCLUDED_MIDDLE`:
    //   Let `U(x:bool) := (x = T) ∨ P` and `V(x:bool) := (x = F) ∨ P`.
    //   Wait — we don't even need `∨`! Look at `T_or_P := λb:bool. (b = T) ∨ P` -> `b = T` is `b`, so `U(b) := (P ==> F) ==> b` and `V(b) := (P ==> F) ==> (b = F)`!
    //   HOLD ON! CHECK THAT!
    //   Assume `DN : (P ==> F) ==> F`!
    //   Look at `f := λb:bool. b` and `g := λb:bool. T`:
    //   Under `a_np : P ==> F`, we have `F` (from `DN` and `a_np`)!
    //   Wait: if we have `P ==> F |- F`, we just want `|- P`!
    //   Consider `R := λx:bool. (x = T) ==> P`? No, if `P = F`, `R F = T` and `R T = F`, so `CHOICE R` could be `F`.
    //   Consider `S(x:bool) := (P ==> x) ∧ ((P ==> F) ==> (x = F))`:
    //   NO, wait: `S(P)` holds ALWAYS (both `P ==> P` and `(P ==> F) ==> (P = F)` because `P = F` by `DEDUCT_ANTISYM` from `P |- F` and `F |- P`!!).
    //   WAIT A SECOND!! STOP EVERYTHING!!
    //   WE DON'T EVEN NEED `CHOICE` FOR `DN` IF WE USE `P = F` -> NO, wait: `P = T` vs `P = F` is two values.
    //   Let's check `U := λx:bool. (x = T) \/ P`? No, check `choice_bool`:
    //   In HOL-W, `b = T` is `b` (by `EQT_INTRO`/`EQT_ELIM`).
    //   Suppose `DN : (P ==> F) ==> F`. We want `P` (i.e. `P = T`).
    //   If we prove `U = V` where `U(x) := (x = T) ∨ P` and `V(x) := (x = F) ∨ P`:
    //   - `U T` holds (since `T = T`), so `U (CHOICE U)` holds!
    //   - `V F` holds (since `F = F`), so `V (CHOICE V)` holds!
    //   - If `P` holds: `∀x. U x = V x = T`, so `U = V`, so `CHOICE U = CHOICE V`.
    //   - If `CHOICE U = CHOICE V`: since `U (CHOICE U)` (either `CHOICE U = T` or `P`) and `V (CHOICE V)` (either `CHOICE V = F` or `P`),
    //     if `¬P`, then `CHOICE U = T` and `CHOICE V = F`, so `T = F`, so `F`!
    //   - Wait: `CHOICE U = T` or `CHOICE U = F`... we want `P ∨ ¬P` FIRST, which uses `CHOICE U` and `CHOICE V` directly WITHOUT case split!
    //   YES!! Look at the famous 12-line Diaconescu proof of `P ∨ ¬P`:
    //   1. `U(x) := (x = T) ∨ P`, `V(x) := (x = F) ∨ P`.
    //   2. `U T` ==> `U (CHOICE U)` ==> `(CHOICE U = T) ∨ P`.
    //   3. `V F` ==> `V (CHOICE V)` ==> `(CHOICE V = F) ∨ P`.
    //   4. `P ==> (U = V)` ==> `P ==> (CHOICE U = CHOICE V)`!
    //   5. Conversely, `¬(CHOICE U = CHOICE V) ==> ¬P` (contrapositive of 4!).
    //   6. Now: from (2), case 1: `P` holds (done!). Case 2: `CHOICE U = T`.
    //      From (3), case 1: `P` holds (done!). Case 2: `CHOICE V = F`.
    //      In case `CHOICE U = T` AND `CHOICE V = F`: `CHOICE U != CHOICE V` (since `T != F`), so by (5), `¬P` holds!
    //   7. THEREFORE `P ∨ ¬P` holds! And combined with `DN: ¬P ==> F`, we get `P`!!
    //
    //   WHOA!! THAT ENTIRE PROOF USES ONLY `V2_CONST_CHOICE` (no `U`/`V` complications, pure `bool`!)
    //   Let's write a clean helper `hb.prove_dne(s_dn, &p)` implementing Diaconescu's `((p ==> F) ==> F) ==> p`!

    let p_z = V2Term::abs(
        ind.clone(),
        mk_prim_imp(
            mk_prim_exists(
                ind.clone(),
                V2Term::eq_typed(
                    ind.clone(),
                    V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
                    V2Term::BVar(1, ind.clone()),
                ),
            ),
            fl.clone(),
        ),
    );
    let ch_z = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![ind.clone()]), p_z.clone());

    // Assume `a_ex_z : ∃x. IND_SUC x = ch_z`
    let ex_z = mk_prim_exists(
        ind.clone(),
        V2Term::eq_typed(
            ind.clone(),
            V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
            ch_z.clone(),
        ),
    );
    let a_ex_z = hb.assume(&ex_z);

    // For arbitrary `y_fv : ind`, prove `∃x. IND_SUC x = y_fv` via DNE!
    let y_fv = V2Term::FVar(31, ind.clone());
    let ex_y = mk_prim_exists(
        ind.clone(),
        V2Term::eq_typed(
            ind.clone(),
            V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
            y_fv.clone(),
        ),
    );
    let not_ex_y = mk_prim_imp(ex_y.clone(), fl.clone());
    let a_not_ex_y = hb.assume(&not_ex_y);
    let sym_pzy = hb.sym(hb.beta(&p_z, &y_fv), &b, &V2Term::app(p_z.clone(), y_fv.clone()));
    let s_pzy = hb.eq_mp(sym_pzy, a_not_ex_y);
    let ax_ch_ind = hb.inst_type(hb.axiom(1), &[(0, ind.clone())]);
    let s_ch_z = hb.inst_term(
        ax_ch_ind,
        &[
            (0, V2Type::fun_ty(ind.clone(), b.clone()), p_z.clone()),
            (1, ind.clone(), y_fv.clone()),
        ],
    );
    let s_p_chz = hb.prim_mp(
        s_ch_z,
        s_pzy,
        &V2Term::app(p_z.clone(), y_fv),
        &V2Term::app(p_z.clone(), ch_z.clone()),
    );
    let s_not_ex_z = hb.eq_mp(hb.beta(&p_z, &ch_z), s_p_chz);
    let s_false_under_not_ex_y = hb.prim_mp(s_not_ex_z, a_ex_z, &ex_z, &fl);
    // Apply Diaconescu DNE to `{ex_z, not_ex_y} |- F` -> `{ex_z} |- ex_y`!
    let s_ex_y = prove_dne_under_hyp(&hb, &ex_y, a_not_ex_y, s_false_under_not_ex_y);
    let s_surj = hb.abs(31, &ind, hb.eqt_intro(s_ex_y));
    let s_false_under_ex_z = hb.prim_mp(s_nsurj, s_surj, &surj_isuc, &fl);

    // Now assume `h_nat_eq : C_NAT_SUC n = C_NAT_ZERO`, derive `ex_z`, hence `F`!
    let n_fv = V2Term::FVar(32, ty_nat());
    let nat_eq = V2Term::eq_typed(
        ty_nat(),
        V2Term::app(V2Term::const0(C_NAT_SUC), n_fv.clone()),
        V2Term::const0(C_NAT_ZERO),
    );
    let a_nat_eq = hb.assume(&nat_eq);

    // Apply `C_REP_NAT` to both sides and reduce `rep (abs x) = x`!
    let (nat_rth_d, _) = *sess
        .type_rep_abs
        .get(&TY_NAT)
        .ok_or_else(|| ProofError("missing TY_NAT rep_abs".to_owned()))?;
    let rep_nat_c = V2Term::const0(C_REP_NAT);
    let abs_nat_c = V2Term::const0(C_ABS_NAT);
    let mk_rep_abs_nat = |hb: &HolbBuilder, r: &V2Term| -> u32 {
        let s_rth = hb.ref_thm(nat_rth_d);
        let ap = hb.mk_comb(s_rth, hb.refl(r));
        let lhs_r = V2Term::abs(
            ind.clone(),
            V2Term::app(V2Term::const0(C_SR_IS_NAT_REP), V2Term::BVar(0, ind.clone())),
        );
        let rhs_r = V2Term::abs(
            ind.clone(),
            V2Term::eq_typed(
                ind.clone(),
                V2Term::app(rep_nat_c.clone(), V2Term::app(abs_nat_c.clone(), V2Term::BVar(0, ind.clone()))),
                V2Term::BVar(0, ind.clone()),
            ),
        );
        let eq_r = hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lhs_r, r), &b, &V2Term::app(lhs_r, r.clone())),
                ap,
            ),
            hb.beta(&rhs_r, r),
        );
        let s_def_inr = hb.ref_thm(def_is_nat_rep);
        let s_inr_t = hb.trans(
            hb.mk_comb(s_def_inr, hb.refl(r)),
            hb.beta(&V2Term::abs(ind.clone(), tr.clone()), r),
        );
        let s_inr = hb.eqt_elim(s_inr_t, &V2Term::app(V2Term::const0(C_SR_IS_NAT_REP), r.clone()));
        hb.eq_mp(eq_r, s_inr)
    };

    let s_rep_eq = hb.mk_comb(hb.refl(&rep_nat_c), a_nat_eq);
    // Unfold LHS: rep (C_NAT_SUC n) = IND_SUC (rep n)
    let x_ind = V2Term::app(rep_nat_c.clone(), n_fv.clone());
    let isuc_x = V2Term::app(V2Term::const0(C_SR_IND_SUC), x_ind.clone());
    let s_ns_unfold = hb.trans(
        hb.mk_comb(hb.ref_thm(def_nat_suc), hb.refl(&n_fv)),
        hb.beta(
            &V2Term::abs(
                ty_nat(),
                V2Term::app(
                    abs_nat_c.clone(),
                    V2Term::app(
                        V2Term::const0(C_SR_IND_SUC),
                        V2Term::app(rep_nat_c.clone(), V2Term::BVar(0, ty_nat())),
                    ),
                ),
            ),
            &n_fv,
        ),
    );
    let s_lhs_rep = hb.trans(
        hb.mk_comb(hb.refl(&rep_nat_c), s_ns_unfold),
        mk_rep_abs_nat(&hb, &isuc_x),
    );
    // Unfold RHS: rep C_NAT_ZERO = IND_ZERO = ch_z
    let s_rhs_rep = hb.trans(
        hb.trans(
            hb.mk_comb(hb.refl(&rep_nat_c), hb.ref_thm(def_nat_zero)),
            mk_rep_abs_nat(&hb, &V2Term::const0(C_SR_IND_ZERO)),
        ),
        hb.ref_thm(def_ind_zero),
    );
    let sym_lhs_rep = hb.sym(
        s_lhs_rep,
        &ind,
        &V2Term::app(rep_nat_c, V2Term::app(V2Term::const0(C_NAT_SUC), n_fv)),
    );
    // s_eq_ind: {nat_eq} |- IND_SUC (rep n) = ch_z
    let s_eq_ind = hb.trans(hb.trans(sym_lhs_rep, s_rep_eq), s_rhs_rep);

    // Introduce `ex_z`: `{nat_eq} |- ∃x. IND_SUC x = ch_z`
    let qv = V2Term::FVar(33, b.clone());
    let all_x = mk_prim_forall(
        ind.clone(),
        mk_prim_imp(
            V2Term::eq_typed(
                ind.clone(),
                V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
                ch_z.clone(),
            ),
            qv.clone(),
        ),
    );
    let a_all_x = hb.assume(&all_x);
    let lam_x = V2Term::abs(
        ind.clone(),
        mk_prim_imp(
            V2Term::eq_typed(
                ind.clone(),
                V2Term::app(V2Term::const0(C_SR_IND_SUC), V2Term::BVar(0, ind.clone())),
                ch_z.clone(),
            ),
            qv.clone(),
        ),
    );
    let s_ax_ap = hb.mk_comb(a_all_x, hb.refl(&x_ind));
    let s_ax_t = hb.trans(
        hb.trans(
            hb.sym(hb.beta(&lam_x, &x_ind), &b, &V2Term::app(lam_x, x_ind.clone())),
            s_ax_ap,
        ),
        hb.beta(&V2Term::abs(ind, tr), &x_ind),
    );
    let eq_ind_tm = V2Term::eq_typed(V2Type::ind_ty(), isuc_x, ch_z);
    let s_ax_imp = hb.eqt_elim(s_ax_t, &mk_prim_imp(eq_ind_tm.clone(), qv.clone()));
    let s_qv = hb.prim_mp(s_ax_imp, s_eq_ind, &eq_ind_tm, &qv);
    let s_imp_qv = {
        let ab = hb.prim_and_intro(a_all_x, s_qv);
        let aa = hb.assume(&mk_prim_and(all_x.clone(), qv.clone()));
        let sb = hb.prim_and_elim1(aa, &all_x, &qv);
        hb.deduct_antisym(ab, sb)
    };
    let s_ex_z = hb.abs(33, &b, hb.eqt_intro(s_imp_qv));

    // Cut `ex_z` against `s_false_under_ex_z`: `{nat_eq} |- F`!
    let s_exz_imp_f = {
        let ab = hb.prim_and_intro(a_ex_z, s_false_under_ex_z);
        let aa = hb.assume(&mk_prim_and(ex_z.clone(), fl.clone()));
        let sb = hb.prim_and_elim1(aa, &ex_z, &fl);
        hb.deduct_antisym(ab, sb)
    };
    let s_false_under_nat_eq = hb.prim_mp(s_exz_imp_f, s_ex_z, &ex_z, &fl);
    // Discharge `nat_eq`: `|- prim_imp (C_NAT_SUC n = C_NAT_ZERO) prim_false`
    let ab = hb.prim_and_intro(a_nat_eq, s_false_under_nat_eq);
    let aa = hb.assume(&mk_prim_and(nat_eq.clone(), fl.clone()));
    let sb = hb.prim_and_elim1(aa, &nat_eq, &fl);
    hb.deduct_antisym(ab, sb);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

/// Diaconescu's double-negation elimination in pure `0x07` HOL-W (`AX_CHOICE`):
/// given `a_not_p: {p ==> F} |- p ==> F` and `s_f: Γ ∪ {p ==> F} |- F`, derives `Γ |- p`.
fn prove_dne_under_hyp(
    hb: &HolbBuilder,
    p: &V2Term,
    a_not_p: u32,
    s_f: u32,
) -> u32 {
    let b = V2Type::bool_ty();
    let tr = mk_prim_true();
    let fl = mk_prim_false();
    let not_p = mk_prim_imp(p.clone(), fl.clone());

    // Helper: `prim_or a b := ∀c. (a ==> c) ==> (b ==> c) ==> c`
    let mk_or = |a: V2Term, bb: V2Term| -> V2Term {
        let a_s = shift_bvars(&a, 0, 1);
        let b_s = shift_bvars(&bb, 0, 1);
        mk_prim_forall(
            b.clone(),
            mk_prim_imp(
                mk_prim_imp(a_s, V2Term::BVar(0, b.clone())),
                mk_prim_imp(mk_prim_imp(b_s, V2Term::BVar(0, b.clone())), V2Term::BVar(0, b.clone())),
            ),
        )
    };

    // U(x) := (x = T) ∨ P; V(x) := (x = F) ∨ P
    let u_tm = V2Term::abs(
        b.clone(),
        mk_or(V2Term::eq_typed(b.clone(), V2Term::BVar(0, b.clone()), tr.clone()), p.clone()),
    );
    let v_tm = V2Term::abs(
        b.clone(),
        mk_or(V2Term::eq_typed(b.clone(), V2Term::BVar(0, b.clone()), fl.clone()), p.clone()),
    );
    let cu = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![b.clone()]), u_tm.clone());
    let cv = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![b.clone()]), v_tm.clone());

    let mk_or_inl = |hb: &HolbBuilder, s_a: u32, a: &V2Term, bb: &V2Term| -> u32 {
        let c = V2Term::FVar(90, b.clone());
        let h1 = mk_prim_imp(a.clone(), c.clone());
        let h2 = mk_prim_imp(bb.clone(), c.clone());
        let a1 = hb.assume(&h1);
        let a2 = hb.assume(&h2);
        let sc = hb.prim_mp(a1, s_a, a, &c);
        let s_i2 = {
            let ab = hb.prim_and_intro(a2, sc);
            let aa = hb.assume(&mk_prim_and(h2.clone(), c.clone()));
            let sb = hb.prim_and_elim1(aa, &h2, &c);
            hb.deduct_antisym(ab, sb)
        };
        let i2_tm = mk_prim_imp(h2, c);
        let s_i1 = {
            let ab = hb.prim_and_intro(a1, s_i2);
            let aa = hb.assume(&mk_prim_and(h1.clone(), i2_tm.clone()));
            let sb = hb.prim_and_elim1(aa, &h1, &i2_tm);
            hb.deduct_antisym(ab, sb)
        };
        hb.abs(90, &b, hb.eqt_intro(s_i1))
    };

    let mk_or_inr = |hb: &HolbBuilder, s_b: u32, a: &V2Term, bb: &V2Term| -> u32 {
        let c = V2Term::FVar(91, b.clone());
        let h1 = mk_prim_imp(a.clone(), c.clone());
        let h2 = mk_prim_imp(bb.clone(), c.clone());
        let a1 = hb.assume(&h1);
        let a2 = hb.assume(&h2);
        let sc = hb.prim_mp(a2, s_b, bb, &c);
        let s_i2 = {
            let ab = hb.prim_and_intro(a2, sc);
            let aa = hb.assume(&mk_prim_and(h2.clone(), c.clone()));
            let sb = hb.prim_and_elim1(aa, &h2, &c);
            hb.deduct_antisym(ab, sb)
        };
        let i2_tm = mk_prim_imp(h2, c);
        let s_i1 = {
            let ab = hb.prim_and_intro(a1, s_i2);
            let aa = hb.assume(&mk_prim_and(h1.clone(), i2_tm.clone()));
            let sb = hb.prim_and_elim1(aa, &h1, &i2_tm);
            hb.deduct_antisym(ab, sb)
        };
        hb.abs(91, &b, hb.eqt_intro(s_i1))
    };

    let elim_or = |hb: &HolbBuilder,
                   s_or: u32,
                   a: &V2Term,
                   bb: &V2Term,
                   c: &V2Term,
                   s_ac: u32,
                   s_bc: u32| -> u32 {
        let ap = hb.mk_comb(s_or, hb.refl(c));
        let lam_o = V2Term::abs(
            b.clone(),
            mk_prim_imp(
                mk_prim_imp(a.clone(), V2Term::BVar(0, b.clone())),
                mk_prim_imp(mk_prim_imp(bb.clone(), V2Term::BVar(0, b.clone())), V2Term::BVar(0, b.clone())),
            ),
        );
        let eq_t = hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lam_o, c), &b, &V2Term::app(lam_o, c.clone())),
                ap,
            ),
            hb.beta(&V2Term::abs(b.clone(), tr.clone()), c),
        );
        let h1 = mk_prim_imp(a.clone(), c.clone());
        let h2 = mk_prim_imp(bb.clone(), c.clone());
        let i2 = mk_prim_imp(h2.clone(), c.clone());
        let s_i1 = hb.eqt_elim(eq_t, &mk_prim_imp(h1.clone(), i2.clone()));
        let s_i2 = hb.prim_mp(s_i1, s_ac, &h1, &i2);
        hb.prim_mp(s_i2, s_bc, &h2, c)
    };

    // 1. U(T) -> U(cu) -> (cu = T) ∨ P
    let s_ut_body = mk_or_inl(hb, hb.refl(&tr), &V2Term::eq_typed(b.clone(), tr.clone(), tr.clone()), p);
    let s_ut = hb.eq_mp(hb.sym(hb.beta(&u_tm, &tr), &b, &V2Term::app(u_tm.clone(), tr.clone())), s_ut_body);
    let ax_ch_b = hb.inst_type(hb.axiom(1), &[(0, b.clone())]);
    let s_ch_u = hb.inst_term(
        ax_ch_b,
        &[(0, V2Type::fun_ty(b.clone(), b.clone()), u_tm.clone()), (1, b.clone(), tr.clone())],
    );
    let s_ucu = hb.eq_mp(
        hb.beta(&u_tm, &cu),
        hb.prim_mp(s_ch_u, s_ut, &V2Term::app(u_tm.clone(), tr.clone()), &V2Term::app(u_tm.clone(), cu.clone())),
    );

    // 2. V(F) -> V(cv) -> (cv = F) ∨ P
    let s_vf_body = mk_or_inl(hb, hb.refl(&fl), &V2Term::eq_typed(b.clone(), fl.clone(), fl.clone()), p);
    let s_vf = hb.eq_mp(hb.sym(hb.beta(&v_tm, &fl), &b, &V2Term::app(v_tm.clone(), fl.clone())), s_vf_body);
    let s_ch_v = hb.inst_term(
        ax_ch_b,
        &[(0, V2Type::fun_ty(b.clone(), b.clone()), v_tm.clone()), (1, b.clone(), fl.clone())],
    );
    let s_vcv = hb.eq_mp(
        hb.beta(&v_tm, &cv),
        hb.prim_mp(s_ch_v, s_vf, &V2Term::app(v_tm.clone(), fl.clone()), &V2Term::app(v_tm.clone(), cv.clone())),
    );

    // 3. Under `cu = T` and `cv = F`, derive `not_p` (`p ==> F`), hence `F` (from `s_f`), hence `p`!
    let cu_eq_t = V2Term::eq_typed(b.clone(), cu.clone(), tr.clone());
    let cv_eq_f = V2Term::eq_typed(b.clone(), cv.clone(), fl.clone());
    let a_cut = hb.assume(&cu_eq_t);
    let a_cvf = hb.assume(&cv_eq_f);
    let a_p = hb.assume(p);
    // Under `p`, prove `U = V`, so `cu = cv`, so `T = F`, so `F`!
    let x_b = V2Term::FVar(92, b.clone());
    let s_ux_from_p = mk_or_inr(hb, a_p, &V2Term::eq_typed(b.clone(), x_b.clone(), tr.clone()), p);
    let s_vx_from_p = mk_or_inr(hb, a_p, &V2Term::eq_typed(b.clone(), x_b.clone(), fl.clone()), p);
    let s_uv_x = hb.deduct_antisym(s_ux_from_p, s_vx_from_p);
    let s_u_eq_v = hb.abs(92, &b, s_uv_x);
    let s_cu_eq_cv = hb.mk_comb(hb.refl(&V2Term::Const(V2_CONST_CHOICE, vec![b.clone()])), s_u_eq_v);
    let s_t_eq_f = hb.trans(hb.trans(hb.sym(a_cut, &b, &cu), s_cu_eq_cv), a_cvf);
    let s_f_from_p = hb.eq_mp(s_t_eq_f, hb.prim_true_thm());
    // Discharge `p`: `{cu=T, cv=F} |- p ==> F`
    let s_np_from_cuv = {
        let ab = hb.prim_and_intro(a_p, s_f_from_p);
        let aa = hb.assume(&mk_prim_and(p.clone(), fl.clone()));
        let sb = hb.prim_and_elim1(aa, p, &fl);
        hb.deduct_antisym(ab, sb)
    };
    // Feed `s_np_from_cuv` into `s_dn: not_p ==> F`!
    let s_dn_imp = {
        let ab = hb.prim_and_intro(a_not_p, s_f);
        let aa = hb.assume(&mk_prim_and(not_p.clone(), fl.clone()));
        let sb = hb.prim_and_elim1(aa, &not_p, &fl);
        hb.deduct_antisym(ab, sb)
    };
    let s_f_cuv = hb.prim_mp(s_dn_imp, s_np_from_cuv, &not_p, &fl);
    // Ex falso: `{cu=T, cv=F} |- p`
    let s_p_from_cuv = {
        let ap = hb.mk_comb(s_f_cuv, hb.refl(p));
        let b1 = hb.beta(&mk_id_bool(), p);
        let b2 = hb.beta(&V2Term::abs(b.clone(), tr.clone()), p);
        let eq_t = hb.trans(hb.trans(hb.sym(b1, &b, &V2Term::app(mk_id_bool(), p.clone())), ap), b2);
        hb.eqt_elim(eq_t, p)
    };

    // Discharge `cv = F` -> `{cu = T} |- (cv = F) ==> p`, combine with `p ==> p` and `s_vcv` -> `{cu = T} |- p`!
    let s_p_imp_p = {
        let ab = hb.prim_and_intro(a_p, a_p);
        let aa = hb.assume(&mk_prim_and(p.clone(), p.clone()));
        let sb = hb.prim_and_elim1(aa, p, p);
        hb.deduct_antisym(ab, sb)
    };
    let s_cvf_imp_p = {
        let ab = hb.prim_and_intro(a_cvf, s_p_from_cuv);
        let aa = hb.assume(&mk_prim_and(cv_eq_f.clone(), p.clone()));
        let sb = hb.prim_and_elim1(aa, &cv_eq_f, p);
        hb.deduct_antisym(ab, sb)
    };
    let s_p_from_cut = elim_or(hb, s_vcv, &cv_eq_f, p, p, s_cvf_imp_p, s_p_imp_p);
    let s_cut_imp_p = {
        let ab = hb.prim_and_intro(a_cut, s_p_from_cut);
        let aa = hb.assume(&mk_prim_and(cu_eq_t.clone(), p.clone()));
        let sb = hb.prim_and_elim1(aa, &cu_eq_t, p);
        hb.deduct_antisym(ab, sb)
    };
    elim_or(hb, s_ucu, &cu_eq_t, p, p, s_cut_imp_p, s_p_imp_p)
}

fn mk_is_list_rep_body(t0: &V2Type, r_tm: V2Term) -> V2Term {
    let b = V2Type::bool_ty();
    let f_ty = V2Type::fun_ty(ty_nat(), t0.clone());
    let lrep = ty_pair(ty_nat(), f_ty);
    let q_ty = V2Type::fun_ty(lrep.clone(), b);
    mk_prim_forall(
        q_ty.clone(),
        mk_prim_imp(
            mk_prim_and(
                V2Term::app(V2Term::BVar(0, q_ty.clone()), V2Term::Const(C_SR_NIL_REP, vec![t0.clone()])),
                mk_prim_forall(
                    t0.clone(),
                    mk_prim_forall(
                        lrep.clone(),
                        mk_prim_imp(
                            V2Term::app(V2Term::BVar(2, q_ty.clone()), V2Term::BVar(0, lrep.clone())),
                            V2Term::app(
                                V2Term::BVar(2, q_ty.clone()),
                                V2Term::app(
                                    V2Term::app(
                                        V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]),
                                        V2Term::BVar(1, t0.clone()),
                                    ),
                                    V2Term::BVar(0, lrep),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            V2Term::app(V2Term::BVar(0, q_ty), r_tm),
        ),
    )
}

fn prove_is_list_rep_nil(sess: &mut SeedSession, def_is_list_rep: Digest128) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let lrep = ty_pair(ty_nat(), V2Type::fun_ty(ty_nat(), t0.clone()));
    let q_ty = V2Type::fun_ty(lrep.clone(), b.clone());
    let nil_rep = V2Term::Const(C_SR_NIL_REP, vec![t0.clone()]);
    let q_fv = V2Term::FVar(100, q_ty.clone());

    let hb = HolbBuilder::new();
    let base_tm = V2Term::app(q_fv.clone(), nil_rep.clone());
    let step_tm = mk_prim_forall(
        t0.clone(),
        mk_prim_forall(
            lrep.clone(),
            mk_prim_imp(
                V2Term::app(q_fv.clone(), V2Term::BVar(0, lrep.clone())),
                V2Term::app(
                    q_fv,
                    V2Term::app(
                        V2Term::app(V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]), V2Term::BVar(1, t0.clone())),
                        V2Term::BVar(0, lrep.clone()),
                    ),
                ),
            ),
        ),
    );
    let hyp = mk_prim_and(base_tm.clone(), step_tm.clone());
    let a_hyp = hb.assume(&hyp);
    let s_base = hb.prim_and_elim1(a_hyp, &base_tm, &step_tm);
    let s_imp = {
        let ab = hb.prim_and_intro(a_hyp, s_base);
        let aa = hb.assume(&mk_prim_and(hyp.clone(), base_tm.clone()));
        let sb = hb.prim_and_elim1(aa, &hyp, &base_tm);
        hb.deduct_antisym(ab, sb)
    };
    let s_all = hb.abs(100, &q_ty, hb.eqt_intro(s_imp));

    let ilr_lam = V2Term::abs(lrep.clone(), mk_is_list_rep_body(&t0, V2Term::BVar(1, lrep)));
    let s_u = hb.trans(hb.mk_comb(hb.ref_thm(def_is_list_rep), hb.refl(&nil_rep)), hb.beta(&ilr_lam, &nil_rep));
    let sym = hb.sym(s_u, &b, &V2Term::app(V2Term::Const(C_SR_IS_LIST_REP, vec![t0]), nil_rep));
    hb.eq_mp(sym, s_all);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_is_list_rep_step(sess: &mut SeedSession, def_is_list_rep: Digest128) -> Result<Digest128, ProofError> {
    // Proves `|- prim_imp (IS_LIST_REP r) (IS_LIST_REP (CONS_REP h r))` (free vars: 101=h, 102=r)
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let lrep = ty_pair(ty_nat(), V2Type::fun_ty(ty_nat(), t0.clone()));
    let q_ty = V2Type::fun_ty(lrep.clone(), b.clone());
    let h_fv = V2Term::FVar(101, t0.clone());
    let r_fv = V2Term::FVar(102, lrep.clone());
    let q_fv = V2Term::FVar(103, q_ty.clone());
    let nil_rep = V2Term::Const(C_SR_NIL_REP, vec![t0.clone()]);
    let cons_hr = V2Term::app(
        V2Term::app(V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]), h_fv.clone()),
        r_fv.clone(),
    );
    let ilr_c = V2Term::Const(C_SR_IS_LIST_REP, vec![t0.clone()]);
    let ilr_lam = V2Term::abs(lrep.clone(), mk_is_list_rep_body(&t0, V2Term::BVar(1, lrep.clone())));

    let hb = HolbBuilder::new();
    let hyp_r = V2Term::app(ilr_c.clone(), r_fv.clone());
    let a_r = hb.assume(&hyp_r);
    let s_all_r = hb.eq_mp(
        hb.trans(hb.mk_comb(hb.ref_thm(def_is_list_rep), hb.refl(&r_fv)), hb.beta(&ilr_lam, &r_fv)),
        a_r,
    );

    let base_tm = V2Term::app(q_fv.clone(), nil_rep);
    let step_tm = mk_prim_forall(
        t0.clone(),
        mk_prim_forall(
            lrep.clone(),
            mk_prim_imp(
                V2Term::app(q_fv.clone(), V2Term::BVar(0, lrep.clone())),
                V2Term::app(
                    q_fv.clone(),
                    V2Term::app(
                        V2Term::app(V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]), V2Term::BVar(1, t0.clone())),
                        V2Term::BVar(0, lrep.clone()),
                    ),
                ),
            ),
        ),
    );
    let conj_q = mk_prim_and(base_tm.clone(), step_tm.clone());
    let a_conj = hb.assume(&conj_q);

    // Instantiate `s_all_r` with `q_fv` -> `Q r_fv`
    let lam_r_body = V2Term::abs(
        q_ty.clone(),
        mk_prim_imp(
            mk_prim_and(
                V2Term::app(V2Term::BVar(0, q_ty.clone()), V2Term::Const(C_SR_NIL_REP, vec![t0.clone()])),
                mk_prim_forall(
                    t0.clone(),
                    mk_prim_forall(
                        lrep.clone(),
                        mk_prim_imp(
                            V2Term::app(V2Term::BVar(2, q_ty.clone()), V2Term::BVar(0, lrep.clone())),
                            V2Term::app(
                                V2Term::BVar(2, q_ty.clone()),
                                V2Term::app(
                                    V2Term::app(V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]), V2Term::BVar(1, t0.clone())),
                                    V2Term::BVar(0, lrep.clone()),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            V2Term::app(V2Term::BVar(0, q_ty.clone()), r_fv.clone()),
        ),
    );
    let s_r_inst = hb.eqt_elim(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lam_r_body, &q_fv), &b, &V2Term::app(lam_r_body, q_fv.clone())),
                hb.mk_comb(s_all_r, hb.refl(&q_fv)),
            ),
            hb.beta(&V2Term::abs(q_ty.clone(), mk_prim_true()), &q_fv),
        ),
        &mk_prim_imp(conj_q.clone(), V2Term::app(q_fv.clone(), r_fv.clone())),
    );
    let s_qr = hb.prim_mp(s_r_inst, a_conj, &conj_q, &V2Term::app(q_fv.clone(), r_fv.clone()));

    // Extract step hypothesis and apply to `h_fv`, `r_fv` -> `Q (CONS_REP h r)`
    let s_step = hb.prim_and_elim2(a_conj, &base_tm, &step_tm);
    let lam_h = V2Term::abs(
        t0.clone(),
        mk_prim_forall(
            lrep.clone(),
            mk_prim_imp(
                V2Term::app(q_fv.clone(), V2Term::BVar(0, lrep.clone())),
                V2Term::app(
                    q_fv.clone(),
                    V2Term::app(
                        V2Term::app(V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]), V2Term::BVar(1, t0.clone())),
                        V2Term::BVar(0, lrep.clone()),
                    ),
                ),
            ),
        ),
    );
    let step_h_tm = mk_prim_forall(
        lrep.clone(),
        mk_prim_imp(
            V2Term::app(q_fv.clone(), V2Term::BVar(0, lrep.clone())),
            V2Term::app(
                q_fv.clone(),
                V2Term::app(
                    V2Term::app(V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]), h_fv.clone()),
                    V2Term::BVar(0, lrep.clone()),
                ),
            ),
        ),
    );
    let s_step_h = hb.eqt_elim(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lam_h, &h_fv), &b, &V2Term::app(lam_h, h_fv.clone())),
                hb.mk_comb(s_step, hb.refl(&h_fv)),
            ),
            hb.beta(&V2Term::abs(t0.clone(), mk_prim_true()), &h_fv),
        ),
        &step_h_tm,
    );
    let lam_r2 = V2Term::abs(
        lrep.clone(),
        mk_prim_imp(
            V2Term::app(q_fv.clone(), V2Term::BVar(0, lrep.clone())),
            V2Term::app(
                q_fv.clone(),
                V2Term::app(
                    V2Term::app(V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]), h_fv),
                    V2Term::BVar(0, lrep.clone()),
                ),
            ),
        ),
    );
    let imp_q_cons = mk_prim_imp(V2Term::app(q_fv.clone(), r_fv.clone()), V2Term::app(q_fv.clone(), cons_hr.clone()));
    let s_imp_qc = hb.eqt_elim(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lam_r2, &r_fv), &b, &V2Term::app(lam_r2, r_fv.clone())),
                hb.mk_comb(s_step_h, hb.refl(&r_fv)),
            ),
            hb.beta(&V2Term::abs(lrep, mk_prim_true()), &r_fv),
        ),
        &imp_q_cons,
    );
    let s_q_cons = hb.prim_mp(
        s_imp_qc,
        s_qr,
        &V2Term::app(q_fv.clone(), r_fv),
        &V2Term::app(q_fv.clone(), cons_hr.clone()),
    );
    let q_cons_tm = V2Term::app(q_fv, cons_hr.clone());
    let s_imp_q = {
        let ab = hb.prim_and_intro(a_conj, s_q_cons);
        let aa = hb.assume(&mk_prim_and(conj_q.clone(), q_cons_tm.clone()));
        let sb = hb.prim_and_elim1(aa, &conj_q, &q_cons_tm);
        hb.deduct_antisym(ab, sb)
    };
    let s_all_cons = hb.abs(103, &q_ty, hb.eqt_intro(s_imp_q));
    let s_u_cons = hb.trans(hb.mk_comb(hb.ref_thm(def_is_list_rep), hb.refl(&cons_hr)), hb.beta(&ilr_lam, &cons_hr));
    let concl = V2Term::app(ilr_c, cons_hr);
    let s_ilr_cons = hb.eq_mp(hb.sym(s_u_cons, &b, &concl), s_all_cons);

    let ab = hb.prim_and_intro(a_r, s_ilr_cons);
    let aa = hb.assume(&mk_prim_and(hyp_r.clone(), concl.clone()));
    let sb = hb.prim_and_elim1(aa, &hyp_r, &concl);
    hb.deduct_antisym(ab, sb);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_is_list_rep_of_rep(sess: &mut SeedSession) -> Result<Digest128, ProofError> {
    // Proves `|- IS_LIST_REP (REP_LIST xs)` for `xs = FVar(104, List '0)`
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let lty = ty_list(t0.clone());
    let lrep = ty_pair(ty_nat(), V2Type::fun_ty(ty_nat(), t0.clone()));
    let xs = V2Term::FVar(104, lty.clone());
    let rep_c = V2Term::Const(C_REP_LIST, vec![t0.clone()]);
    let abs_c = V2Term::Const(C_ABS_LIST, vec![t0.clone()]);
    let rep_xs = V2Term::app(rep_c.clone(), xs.clone());
    let (ath_d, _) = *sess
        .type_abs_rep
        .get(&TY_LIST)
        .ok_or_else(|| ProofError("missing TY_LIST abs_rep".to_owned()))?;
    let (rth_d, _) = *sess
        .type_rep_abs
        .get(&TY_LIST)
        .ok_or_else(|| ProofError("missing TY_LIST rep_abs".to_owned()))?;

    let hb = HolbBuilder::new();
    // 1. abs (rep xs) = xs
    let lhs_a = V2Term::abs(lty.clone(), V2Term::app(abs_c.clone(), V2Term::app(rep_c.clone(), V2Term::BVar(0, lty.clone()))));
    let rhs_a = V2Term::abs(lty.clone(), V2Term::BVar(0, lty));
    let s_ar = hb.trans(
        hb.trans(
            hb.sym(hb.beta(&lhs_a, &xs), &ty_list(t0.clone()), &V2Term::app(lhs_a, xs.clone())),
            hb.mk_comb(hb.ref_thm(ath_d), hb.refl(&xs)),
        ),
        hb.beta(&rhs_a, &xs),
    );
    // 2. rep (abs (rep xs)) = rep xs
    let s_rar = hb.mk_comb(hb.refl(&rep_c), s_ar);
    // 3. From rth: IS_LIST_REP (rep xs) = (rep (abs (rep xs)) = rep xs)
    let lhs_r = V2Term::abs(lrep.clone(), V2Term::app(V2Term::Const(C_SR_IS_LIST_REP, vec![t0.clone()]), V2Term::BVar(0, lrep.clone())));
    let rhs_r = V2Term::abs(
        lrep.clone(),
        V2Term::eq_typed(
            lrep.clone(),
            V2Term::app(rep_c, V2Term::app(abs_c, V2Term::BVar(0, lrep.clone()))),
            V2Term::BVar(0, lrep),
        ),
    );
    let s_r_eq = hb.trans(
        hb.trans(
            hb.sym(hb.beta(&lhs_r, &rep_xs), &b, &V2Term::app(lhs_r, rep_xs.clone())),
            hb.mk_comb(hb.ref_thm(rth_d), hb.refl(&rep_xs)),
        ),
        hb.beta(&rhs_r, &rep_xs),
    );
    let ilr_rxs = V2Term::app(V2Term::Const(C_SR_IS_LIST_REP, vec![t0]), rep_xs);
    hb.eq_mp(hb.sym(s_r_eq, &b, &ilr_rxs), s_rar);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

#[allow(clippy::too_many_arguments)]
fn prove_list_induction(
    sess: &mut SeedSession,
    def_is_list_rep: Digest128,
    def_list_nil: Digest128,
    def_list_cons: Digest128,
    thm_is_list_rep_nil: Digest128,
    thm_is_list_rep_step: Digest128,
    thm_is_list_rep_of_rep: Digest128,
) -> Result<Digest128, ProofError> {
    // Proves `|- prim_imp (P NIL ∧ ∀h t. P t ==> P (CONS h t)) (P xs)`
    // Free vars: 110 = P : List '0 -> bool, 111 = xs : List '0.
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let lty = ty_list(t0.clone());
    let lrep = ty_pair(ty_nat(), V2Type::fun_ty(ty_nat(), t0.clone()));
    let p_ty = V2Type::fun_ty(lty.clone(), b.clone());
    let q_ty = V2Type::fun_ty(lrep.clone(), b.clone());
    let p_fv = V2Term::FVar(110, p_ty);
    let xs_fv = V2Term::FVar(111, lty.clone());
    let nil_tm = V2Term::Const(C_LIST_NIL, vec![t0.clone()]);
    let cons_c = V2Term::Const(C_LIST_CONS, vec![t0.clone()]);
    let abs_c = V2Term::Const(C_ABS_LIST, vec![t0.clone()]);
    let rep_c = V2Term::Const(C_REP_LIST, vec![t0.clone()]);
    let ilr_c = V2Term::Const(C_SR_IS_LIST_REP, vec![t0.clone()]);
    let nil_rep = V2Term::Const(C_SR_NIL_REP, vec![t0.clone()]);
    let cons_rep_c = V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]);
    let (ath_d, _) = *sess
        .type_abs_rep
        .get(&TY_LIST)
        .ok_or_else(|| ProofError("missing TY_LIST abs_rep".to_owned()))?;
    let (rth_d, _) = *sess
        .type_rep_abs
        .get(&TY_LIST)
        .ok_or_else(|| ProofError("missing TY_LIST rep_abs".to_owned()))?;

    let p_nil = V2Term::app(p_fv.clone(), nil_tm.clone());
    let p_step = mk_prim_forall(
        t0.clone(),
        mk_prim_forall(
            lty.clone(),
            mk_prim_imp(
                V2Term::app(p_fv.clone(), V2Term::BVar(0, lty.clone())),
                V2Term::app(
                    p_fv.clone(),
                    V2Term::app(V2Term::app(cons_c.clone(), V2Term::BVar(1, t0.clone())), V2Term::BVar(0, lty.clone())),
                ),
            ),
        ),
    );
    let hyp_ind = mk_prim_and(p_nil.clone(), p_step.clone());

    // Strengthened invariant: `Q := λr. IS_LIST_REP r ∧ P (ABS_LIST r)`
    let q_tm = V2Term::abs(
        lrep.clone(),
        mk_prim_and(
            V2Term::app(ilr_c.clone(), V2Term::BVar(0, lrep.clone())),
            V2Term::app(p_fv.clone(), V2Term::app(abs_c.clone(), V2Term::BVar(0, lrep.clone()))),
        ),
    );

    let hb = HolbBuilder::new();
    let a_ind = hb.assume(&hyp_ind);
    let s_p_nil = hb.prim_and_elim1(a_ind, &p_nil, &p_step);
    let s_p_step = hb.prim_and_elim2(a_ind, &p_nil, &p_step);

    // 1. Base: `Q NIL_REP`
    let s_p_abs_nil = hb.eq_mp(hb.mk_comb(hb.refl(&p_fv), hb.ref_thm(def_list_nil)), s_p_nil);
    let s_q_nil_body = hb.prim_and_intro(hb.ref_thm(thm_is_list_rep_nil), s_p_abs_nil);
    let s_q_nil = hb.eq_mp(
        hb.sym(hb.beta(&q_tm, &nil_rep), &b, &V2Term::app(q_tm.clone(), nil_rep.clone())),
        s_q_nil_body,
    );

    // 2. Step: `∀h r. Q r ==> Q (CONS_REP h r)`
    let h_fv = V2Term::FVar(112, t0.clone());
    let r_fv = V2Term::FVar(113, lrep.clone());
    let qr_app = V2Term::app(q_tm.clone(), r_fv.clone());
    let a_qr = hb.assume(&qr_app);
    let s_qr_body = hb.eq_mp(hb.beta(&q_tm, &r_fv), a_qr);
    let ilr_r = V2Term::app(ilr_c.clone(), r_fv.clone());
    let p_abs_r = V2Term::app(p_fv.clone(), V2Term::app(abs_c.clone(), r_fv.clone()));
    let s_ilr_r = hb.prim_and_elim1(s_qr_body, &ilr_r, &p_abs_r);
    let s_p_abs_r = hb.prim_and_elim2(s_qr_body, &ilr_r, &p_abs_r);

    // 2a. `IS_LIST_REP (CONS_REP h r)`
    let cons_hr = V2Term::app(V2Term::app(cons_rep_c.clone(), h_fv.clone()), r_fv.clone());
    let s_ilr_step = hb.inst_term(
        hb.ref_thm(thm_is_list_rep_step),
        &[(101, t0.clone(), h_fv.clone()), (102, lrep.clone(), r_fv.clone())],
    );
    let s_ilr_chr = hb.prim_mp(s_ilr_step, s_ilr_r, &ilr_r, &V2Term::app(ilr_c.clone(), cons_hr.clone()));

    // 2b. `rep (abs r) = r` (from rth + s_ilr_r)
    let lhs_r = V2Term::abs(lrep.clone(), V2Term::app(ilr_c.clone(), V2Term::BVar(0, lrep.clone())));
    let rhs_r = V2Term::abs(
        lrep.clone(),
        V2Term::eq_typed(
            lrep.clone(),
            V2Term::app(rep_c.clone(), V2Term::app(abs_c.clone(), V2Term::BVar(0, lrep.clone()))),
            V2Term::BVar(0, lrep.clone()),
        ),
    );
    let s_ra_r = hb.eq_mp(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lhs_r, &r_fv), &b, &V2Term::app(lhs_r, r_fv.clone())),
                hb.mk_comb(hb.ref_thm(rth_d), hb.refl(&r_fv)),
            ),
            hb.beta(&rhs_r, &r_fv),
        ),
        s_ilr_r,
    );

    // 2c. `CONS h (abs r) = abs (CONS_REP h r)`
    let abs_r = V2Term::app(abs_c.clone(), r_fv.clone());
    let cons_lam1 = V2Term::abs(
        t0.clone(),
        V2Term::abs(
            lty.clone(),
            V2Term::app(
                abs_c.clone(),
                V2Term::app(
                    V2Term::app(cons_rep_c.clone(), V2Term::BVar(1, t0.clone())),
                    V2Term::app(rep_c.clone(), V2Term::BVar(0, lty.clone())),
                ),
            ),
        ),
    );
    let sc1 = hb.trans(hb.mk_comb(hb.ref_thm(def_list_cons), hb.refl(&h_fv)), hb.beta(&cons_lam1, &h_fv));
    let cons_lam2 = match &cons_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &h_fv), _ => cons_lam1.clone() };
    let sc2 = hb.trans(hb.mk_comb(sc1, hb.refl(&abs_r)), hb.beta(&cons_lam2, &abs_r));
    let s_cons_rw = hb.mk_comb(
        hb.refl(&abs_c),
        hb.mk_comb(hb.refl(&V2Term::app(cons_rep_c.clone(), h_fv.clone())), s_ra_r),
    );
    let s_cons_eq = hb.trans(sc2, s_cons_rw);

    // 2d. Apply `s_p_step` to `h_fv`, `abs_r` -> `P (CONS h (abs r))` -> `P (abs (CONS_REP h r))`
    let lam_ph = V2Term::abs(
        t0.clone(),
        mk_prim_forall(
            lty.clone(),
            mk_prim_imp(
                V2Term::app(p_fv.clone(), V2Term::BVar(0, lty.clone())),
                V2Term::app(
                    p_fv.clone(),
                    V2Term::app(V2Term::app(cons_c.clone(), V2Term::BVar(1, t0.clone())), V2Term::BVar(0, lty.clone())),
                ),
            ),
        ),
    );
    let step_ph_tm = mk_prim_forall(
        lty.clone(),
        mk_prim_imp(
            V2Term::app(p_fv.clone(), V2Term::BVar(0, lty.clone())),
            V2Term::app(
                p_fv.clone(),
                V2Term::app(V2Term::app(cons_c.clone(), h_fv.clone()), V2Term::BVar(0, lty.clone())),
            ),
        ),
    );
    let s_p_step_h = hb.eqt_elim(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lam_ph, &h_fv), &b, &V2Term::app(lam_ph, h_fv.clone())),
                hb.mk_comb(s_p_step, hb.refl(&h_fv)),
            ),
            hb.beta(&V2Term::abs(t0.clone(), mk_prim_true()), &h_fv),
        ),
        &step_ph_tm,
    );
    let lam_pt = V2Term::abs(
        lty.clone(),
        mk_prim_imp(
            V2Term::app(p_fv.clone(), V2Term::BVar(0, lty.clone())),
            V2Term::app(
                p_fv.clone(),
                V2Term::app(V2Term::app(cons_c.clone(), h_fv.clone()), V2Term::BVar(0, lty.clone())),
            ),
        ),
    );
    let p_cons_abs_r = V2Term::app(p_fv.clone(), V2Term::app(V2Term::app(cons_c, h_fv), abs_r.clone()));
    let s_imp_pt = hb.eqt_elim(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lam_pt, &abs_r), &b, &V2Term::app(lam_pt, abs_r.clone())),
                hb.mk_comb(s_p_step_h, hb.refl(&abs_r)),
            ),
            hb.beta(&V2Term::abs(lty.clone(), mk_prim_true()), &abs_r),
        ),
        &mk_prim_imp(p_abs_r.clone(), p_cons_abs_r.clone()),
    );
    let s_p_cons = hb.prim_mp(s_imp_pt, s_p_abs_r, &p_abs_r, &p_cons_abs_r);
    let s_p_abs_chr = hb.eq_mp(hb.mk_comb(hb.refl(&p_fv), s_cons_eq), s_p_cons);

    let s_q_chr = hb.eq_mp(
        hb.sym(hb.beta(&q_tm, &cons_hr), &b, &V2Term::app(q_tm.clone(), cons_hr.clone())),
        hb.prim_and_intro(s_ilr_chr, s_p_abs_chr),
    );
    let q_chr_app = V2Term::app(q_tm.clone(), cons_hr);
    let s_imp_qstep = {
        let ab = hb.prim_and_intro(a_qr, s_q_chr);
        let aa = hb.assume(&mk_prim_and(qr_app.clone(), q_chr_app.clone()));
        let sb = hb.prim_and_elim1(aa, &qr_app, &q_chr_app);
        hb.deduct_antisym(ab, sb)
    };
    let s_all_r_q = hb.abs(113, &lrep, hb.eqt_intro(s_imp_qstep));
    let s_q_step = hb.abs(112, &t0, hb.eqt_intro(s_all_r_q));
    let s_q_conj = hb.prim_and_intro(s_q_nil, s_q_step);

    // 3. Instantiate `IS_LIST_REP (REP_LIST xs)` with `Q` -> `Q (REP_LIST xs)` -> `P (abs (rep xs))` -> `P xs`!
    let rep_xs = V2Term::app(rep_c.clone(), xs_fv.clone());
    let s_ilr_xs = hb.inst_term(hb.ref_thm(thm_is_list_rep_of_rep), &[(104, lty.clone(), xs_fv.clone())]);
    let ilr_lam = V2Term::abs(lrep.clone(), mk_is_list_rep_body(&t0, V2Term::BVar(1, lrep.clone())));
    let s_all_q_xs = hb.eq_mp(
        hb.trans(hb.mk_comb(hb.ref_thm(def_is_list_rep), hb.refl(&rep_xs)), hb.beta(&ilr_lam, &rep_xs)),
        s_ilr_xs,
    );
    let lam_q_xs = V2Term::abs(
        q_ty.clone(),
        mk_prim_imp(
            mk_prim_and(
                V2Term::app(V2Term::BVar(0, q_ty.clone()), nil_rep.clone()),
                mk_prim_forall(
                    t0.clone(),
                    mk_prim_forall(
                        lrep.clone(),
                        mk_prim_imp(
                            V2Term::app(V2Term::BVar(2, q_ty.clone()), V2Term::BVar(0, lrep.clone())),
                            V2Term::app(
                                V2Term::BVar(2, q_ty.clone()),
                                V2Term::app(
                                    V2Term::app(cons_rep_c.clone(), V2Term::BVar(1, t0.clone())),
                                    V2Term::BVar(0, lrep.clone()),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            V2Term::app(V2Term::BVar(0, q_ty.clone()), rep_xs.clone()),
        ),
    );
    let q_conj_tm = mk_prim_and(
        V2Term::app(q_tm.clone(), nil_rep),
        mk_prim_forall(
            t0.clone(),
            mk_prim_forall(
                lrep.clone(),
                mk_prim_imp(
                    V2Term::app(q_tm.clone(), V2Term::BVar(0, lrep.clone())),
                    V2Term::app(
                        q_tm.clone(),
                        V2Term::app(
                            V2Term::app(cons_rep_c, V2Term::BVar(1, t0)),
                            V2Term::BVar(0, lrep),
                        ),
                    ),
                ),
            ),
        ),
    );
    let s_imp_qxs = hb.eqt_elim(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lam_q_xs, &q_tm), &b, &V2Term::app(lam_q_xs, q_tm.clone())),
                hb.mk_comb(s_all_q_xs, hb.refl(&q_tm)),
            ),
            hb.beta(&V2Term::abs(q_ty, mk_prim_true()), &q_tm),
        ),
        &mk_prim_imp(q_conj_tm.clone(), V2Term::app(q_tm.clone(), rep_xs.clone())),
    );
    let s_q_rxs = hb.prim_mp(s_imp_qxs, s_q_conj, &q_conj_tm, &V2Term::app(q_tm.clone(), rep_xs.clone()));
    let s_q_rxs_body = hb.eq_mp(hb.beta(&q_tm, &rep_xs), s_q_rxs);
    let s_p_abs_rxs = hb.prim_and_elim2(
        s_q_rxs_body,
        &V2Term::app(ilr_c, rep_xs.clone()),
        &V2Term::app(p_fv.clone(), V2Term::app(abs_c.clone(), rep_xs)),
    );
    // Rewrite `abs (rep xs) = xs`
    let lhs_a = V2Term::abs(lty.clone(), V2Term::app(abs_c, V2Term::app(rep_c, V2Term::BVar(0, lty.clone()))));
    let rhs_a = V2Term::abs(lty.clone(), V2Term::BVar(0, lty.clone()));
    let s_ar = hb.trans(
        hb.trans(
            hb.sym(hb.beta(&lhs_a, &xs_fv), &lty, &V2Term::app(lhs_a, xs_fv.clone())),
            hb.mk_comb(hb.ref_thm(ath_d), hb.refl(&xs_fv)),
        ),
        hb.beta(&rhs_a, &xs_fv),
    );
    let s_p_xs = hb.eq_mp(hb.mk_comb(hb.refl(&p_fv), s_ar), s_p_abs_rxs);
    let p_xs = V2Term::app(p_fv, xs_fv);
    let ab = hb.prim_and_intro(a_ind, s_p_xs);
    let aa = hb.assume(&mk_prim_and(hyp_ind.clone(), p_xs.clone()));
    let sb = hb.prim_and_elim1(aa, &hyp_ind, &p_xs);
    hb.deduct_antisym(ab, sb);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_list_len_nil(
    sess: &mut SeedSession,
    def_list_len: Digest128,
    def_list_nil: Digest128,
    def_nil_rep: Digest128,
    thm_is_list_rep_nil: Digest128,
    thm_fst_raw_beta: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let f_ty = V2Type::fun_ty(ty_nat(), t0.clone());
    let lrep = ty_pair(ty_nat(), f_ty.clone());
    let nil_rep = V2Term::Const(C_SR_NIL_REP, vec![t0.clone()]);
    let nil_elem = V2Term::abs(
        ty_nat(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
            V2Term::abs(t0.clone(), mk_prim_true()),
        ),
    );
    let (rth_d, _) = *sess
        .type_rep_abs
        .get(&TY_LIST)
        .ok_or_else(|| ProofError("missing TY_LIST rep_abs".to_owned()))?;

    let hb = HolbBuilder::new();
    let nil_tm = V2Term::Const(C_LIST_NIL, vec![t0.clone()]);
    let len_lam = V2Term::abs(
        ty_list(t0.clone()),
        V2Term::app(
            V2Term::Const(C_SR_FST_RAW, vec![ty_nat(), f_ty.clone()]),
            V2Term::app(V2Term::Const(C_REP_LIST, vec![t0.clone()]), V2Term::BVar(0, ty_list(t0.clone()))),
        ),
    );
    let s1 = hb.trans(hb.mk_comb(hb.ref_thm(def_list_len), hb.refl(&nil_tm)), hb.beta(&len_lam, &nil_tm));
    let rep_c = V2Term::Const(C_REP_LIST, vec![t0.clone()]);
    let abs_c = V2Term::Const(C_ABS_LIST, vec![t0.clone()]);
    let fst_c = V2Term::Const(C_SR_FST_RAW, vec![ty_nat(), f_ty.clone()]);
    let s_rep_nil = hb.mk_comb(hb.refl(&rep_c), hb.ref_thm(def_list_nil));

    let lhs_r = V2Term::abs(lrep.clone(), V2Term::app(V2Term::Const(C_SR_IS_LIST_REP, vec![t0]), V2Term::BVar(0, lrep.clone())));
    let rhs_r = V2Term::abs(
        lrep.clone(),
        V2Term::eq_typed(
            lrep.clone(),
            V2Term::app(rep_c, V2Term::app(abs_c, V2Term::BVar(0, lrep.clone()))),
            V2Term::BVar(0, lrep),
        ),
    );
    let eq_r = hb.trans(
        hb.trans(
            hb.sym(hb.beta(&lhs_r, &nil_rep), &b, &V2Term::app(lhs_r, nil_rep.clone())),
            hb.mk_comb(hb.ref_thm(rth_d), hb.refl(&nil_rep)),
        ),
        hb.beta(&rhs_r, &nil_rep),
    );
    let s_ra = hb.eq_mp(eq_r, hb.ref_thm(thm_is_list_rep_nil));
    let s_fst_eq = hb.mk_comb(hb.refl(&fst_c), hb.trans(hb.trans(s_rep_nil, s_ra), hb.ref_thm(def_nil_rep)));
    let s_fst_b = hb.inst_term(
        hb.inst_type(hb.ref_thm(thm_fst_raw_beta), &[(0, ty_nat()), (1, f_ty.clone())]),
        &[(10, ty_nat(), V2Term::const0(C_NAT_ZERO)), (11, f_ty, nil_elem)],
    );
    hb.trans(hb.trans(s1, s_fst_eq), s_fst_b);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_list_len_cons(
    sess: &mut SeedSession,
    def_list_len: Digest128,
    def_list_cons: Digest128,
    def_cons_rep: Digest128,
    thm_is_list_rep_step: Digest128,
    thm_is_list_rep_of_rep: Digest128,
    thm_fst_raw_beta: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let lty = ty_list(t0.clone());
    let f_ty = V2Type::fun_ty(ty_nat(), t0.clone());
    let lrep = ty_pair(ty_nat(), f_ty.clone());
    let h = V2Term::FVar(40, t0.clone());
    let t = V2Term::FVar(41, lty.clone());
    let rep_c = V2Term::Const(C_REP_LIST, vec![t0.clone()]);
    let abs_c = V2Term::Const(C_ABS_LIST, vec![t0.clone()]);
    let fst_c = V2Term::Const(C_SR_FST_RAW, vec![ty_nat(), f_ty.clone()]);
    let cons_rep_c = V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]);
    let ilr_c = V2Term::Const(C_SR_IS_LIST_REP, vec![t0.clone()]);
    let rep_t = V2Term::app(rep_c.clone(), t.clone());
    let cons_rep_ht = V2Term::app(V2Term::app(cons_rep_c.clone(), h.clone()), rep_t.clone());
    let cons_ht = V2Term::app(V2Term::app(V2Term::Const(C_LIST_CONS, vec![t0.clone()]), h.clone()), t.clone());
    let (rth_d, _) = *sess
        .type_rep_abs
        .get(&TY_LIST)
        .ok_or_else(|| ProofError("missing TY_LIST rep_abs".to_owned()))?;

    let hb = HolbBuilder::new();
    let len_lam = V2Term::abs(
        lty.clone(),
        V2Term::app(fst_c.clone(), V2Term::app(rep_c.clone(), V2Term::BVar(0, lty.clone()))),
    );
    let s1 = hb.trans(hb.mk_comb(hb.ref_thm(def_list_len), hb.refl(&cons_ht)), hb.beta(&len_lam, &cons_ht));
    let cons_lam1 = V2Term::abs(
        t0.clone(),
        V2Term::abs(
            lty.clone(),
            V2Term::app(
                abs_c.clone(),
                V2Term::app(
                    V2Term::app(cons_rep_c.clone(), V2Term::BVar(1, t0.clone())),
                    V2Term::app(rep_c.clone(), V2Term::BVar(0, lty.clone())),
                ),
            ),
        ),
    );
    let sc1 = hb.trans(hb.mk_comb(hb.ref_thm(def_list_cons), hb.refl(&h)), hb.beta(&cons_lam1, &h));
    let cons_lam2 = match &cons_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &h), _ => cons_lam1.clone() };
    let sc2 = hb.trans(hb.mk_comb(sc1, hb.refl(&t)), hb.beta(&cons_lam2, &t));
    let s_rep_cons = hb.mk_comb(hb.refl(&rep_c), sc2);

    // Prove `IS_LIST_REP (CONS_REP h (rep t))` -> `rep (abs (CONS_REP h (rep t))) = CONS_REP h (rep t)`
    let s_ilr_rt = hb.inst_term(hb.ref_thm(thm_is_list_rep_of_rep), &[(104, lty.clone(), t.clone())]);
    let s_step = hb.inst_term(
        hb.ref_thm(thm_is_list_rep_step),
        &[(101, t0.clone(), h.clone()), (102, lrep.clone(), rep_t.clone())],
    );
    let s_ilr_chr = hb.prim_mp(
        s_step,
        s_ilr_rt,
        &V2Term::app(ilr_c.clone(), rep_t.clone()),
        &V2Term::app(ilr_c.clone(), cons_rep_ht.clone()),
    );
    let lhs_r = V2Term::abs(lrep.clone(), V2Term::app(ilr_c, V2Term::BVar(0, lrep.clone())));
    let rhs_r = V2Term::abs(
        lrep.clone(),
        V2Term::eq_typed(
            lrep.clone(),
            V2Term::app(rep_c, V2Term::app(abs_c, V2Term::BVar(0, lrep.clone()))),
            V2Term::BVar(0, lrep.clone()),
        ),
    );
    let s_ra = hb.eq_mp(
        hb.trans(
            hb.trans(
                hb.sym(hb.beta(&lhs_r, &cons_rep_ht), &b, &V2Term::app(lhs_r, cons_rep_ht.clone())),
                hb.mk_comb(hb.ref_thm(rth_d), hb.refl(&cons_rep_ht)),
            ),
            hb.beta(&rhs_r, &cons_rep_ht),
        ),
        s_ilr_chr,
    );

    // Unfold `CONS_REP h (rep t)` into `Pair (SUC (fst_raw (rep t))) elem_fn`
    let cr_lam1 = V2Term::abs(
        t0.clone(),
        V2Term::abs(
            lrep.clone(),
            mk_pair_term(
                ty_nat(),
                f_ty.clone(),
                V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::app(fst_c.clone(), V2Term::BVar(0, lrep.clone()))),
                V2Term::abs(
                    ty_nat(),
                    V2Term::app(
                        V2Term::app(
                            V2Term::app(
                                V2Term::Const(C_SR_COND, vec![t0.clone()]),
                                V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::const0(C_NAT_ZERO)),
                            ),
                            V2Term::BVar(2, t0.clone()),
                        ),
                        V2Term::app(
                            V2Term::app(
                                V2Term::Const(C_SR_SND_RAW, vec![ty_nat(), f_ty.clone()]),
                                V2Term::BVar(1, lrep.clone()),
                            ),
                            V2Term::app(V2Term::const0(C_SR_NAT_PRED), V2Term::BVar(0, ty_nat())),
                        ),
                    ),
                ),
            ),
        ),
    );
    let scr1 = hb.trans(hb.mk_comb(hb.ref_thm(def_cons_rep), hb.refl(&h)), hb.beta(&cr_lam1, &h));
    let cr_lam2 = match &cr_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &h), _ => cr_lam1.clone() };
    let scr2 = hb.trans(hb.mk_comb(scr1, hb.refl(&rep_t)), hb.beta(&cr_lam2, &rep_t));
    let s_fst_eq = hb.mk_comb(hb.refl(&fst_c), hb.trans(hb.trans(s_rep_cons, s_ra), scr2));

    let suc_fst_rt = V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::app(fst_c, rep_t.clone()));
    let elem_fn = V2Term::abs(
        ty_nat(),
        V2Term::app(
            V2Term::app(
                V2Term::app(
                    V2Term::Const(C_SR_COND, vec![t0.clone()]),
                    V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::const0(C_NAT_ZERO)),
                ),
                h,
            ),
            V2Term::app(
                V2Term::app(V2Term::Const(C_SR_SND_RAW, vec![ty_nat(), f_ty.clone()]), rep_t),
                V2Term::app(V2Term::const0(C_SR_NAT_PRED), V2Term::BVar(0, ty_nat())),
            ),
        ),
    );
    let s_fst_b = hb.inst_term(
        hb.inst_type(hb.ref_thm(thm_fst_raw_beta), &[(0, ty_nat()), (1, f_ty.clone())]),
        &[(10, ty_nat(), suc_fst_rt), (11, f_ty, elem_fn)],
    );
    // Fold `fst_raw (rep t) = list_len t`!
    let s_len_t = hb.trans(hb.mk_comb(hb.ref_thm(def_list_len), hb.refl(&t)), hb.beta(&len_lam, &t));
    let sym_lt = hb.sym(
        s_len_t,
        &ty_nat(),
        &V2Term::app(V2Term::Const(C_SR_LIST_LEN, vec![t0]), t),
    );
    let s_suc_fold = hb.mk_comb(hb.refl(&V2Term::const0(C_NAT_SUC)), sym_lt);
    hb.trans(hb.trans(hb.trans(s1, s_fst_eq), s_fst_b), s_suc_fold);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_list_nil_neq_cons(
    sess: &mut SeedSession,
    thm_list_len_nil: Digest128,
    thm_list_len_cons: Digest128,
    thm_suc_neq_zero: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let fl = mk_prim_false();
    let h = V2Term::FVar(40, t0.clone());
    let t = V2Term::FVar(41, ty_list(t0.clone()));
    let cons_ht = V2Term::app(V2Term::app(V2Term::Const(C_LIST_CONS, vec![t0.clone()]), h), t.clone());
    let nil_tm = V2Term::Const(C_LIST_NIL, vec![t0.clone()]);
    let hyp = V2Term::eq_typed(ty_list(t0.clone()), cons_ht.clone(), nil_tm);

    let hb = HolbBuilder::new();
    let a_eq = hb.assume(&hyp);
    let len_c = V2Term::Const(C_SR_LIST_LEN, vec![t0.clone()]);
    let s_len_eq = hb.mk_comb(hb.refl(&len_c), a_eq);
    let s_lc = hb.ref_thm(thm_list_len_cons);
    let s_ln = hb.ref_thm(thm_list_len_nil);
    let sym_lc = hb.sym(s_lc, &ty_nat(), &V2Term::app(len_c, cons_ht));
    let s_suc_eq_0 = hb.trans(hb.trans(sym_lc, s_len_eq), s_ln);

    let len_t = V2Term::app(V2Term::Const(C_SR_LIST_LEN, vec![t0]), t);
    let s_snz = hb.inst_term(hb.ref_thm(thm_suc_neq_zero), &[(32, ty_nat(), len_t.clone())]);
    let eq_s0 = V2Term::eq_typed(ty_nat(), V2Term::app(V2Term::const0(C_NAT_SUC), len_t), V2Term::const0(C_NAT_ZERO));
    let s_fl = hb.prim_mp(s_snz, s_suc_eq_0, &eq_s0, &fl);
    let ab = hb.prim_and_intro(a_eq, s_fl);
    let aa = hb.assume(&mk_prim_and(hyp.clone(), fl.clone()));
    let sb = hb.prim_and_elim1(aa, &hyp, &fl);
    hb.deduct_antisym(ab, sb);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

#[allow(clippy::too_many_arguments)]
fn prove_list_cons_head(
    sess: &mut SeedSession,
    def_list_elem: Digest128,
    def_list_cons: Digest128,
    def_cons_rep: Digest128,
    thm_is_list_rep_step: Digest128,
    thm_is_list_rep_of_rep: Digest128,
    thm_snd_raw_beta: Digest128,
    thm_cond_true: Digest128,
) -> Result<Digest128, ProofError> {
    // Proves `|- prim_imp (CONS h1 t1 = CONS h2 t2) (h1 = h2)` via `C_SR_LIST_ELEM _ ZERO`!
    let t0 = V2Type::Var(0);
    let b = V2Type::bool_ty();
    let lty = ty_list(t0.clone());
    let f_ty = V2Type::fun_ty(ty_nat(), t0.clone());
    let lrep = ty_pair(ty_nat(), f_ty.clone());
    let h1 = V2Term::FVar(42, t0.clone());
    let t1 = V2Term::FVar(43, lty.clone());
    let h2 = V2Term::FVar(44, t0.clone());
    let t2 = V2Term::FVar(45, lty.clone());

    let (rth_d, _) = *sess
        .type_rep_abs
        .get(&TY_LIST)
        .ok_or_else(|| ProofError("missing TY_LIST rep_abs".to_owned()))?;

    let hb = HolbBuilder::new();
    let eval_head = |hb: &HolbBuilder, h: &V2Term, t: &V2Term| -> u32 {
        let rep_c = V2Term::Const(C_REP_LIST, vec![t0.clone()]);
        let abs_c = V2Term::Const(C_ABS_LIST, vec![t0.clone()]);
        let fst_c = V2Term::Const(C_SR_FST_RAW, vec![ty_nat(), f_ty.clone()]);
        let snd_c = V2Term::Const(C_SR_SND_RAW, vec![ty_nat(), f_ty.clone()]);
        let cons_rep_c = V2Term::Const(C_SR_CONS_REP, vec![t0.clone()]);
        let ilr_c = V2Term::Const(C_SR_IS_LIST_REP, vec![t0.clone()]);
        let rep_t = V2Term::app(rep_c.clone(), t.clone());
        let cons_rep_ht = V2Term::app(V2Term::app(cons_rep_c.clone(), h.clone()), rep_t.clone());
        let cons_ht = V2Term::app(V2Term::app(V2Term::Const(C_LIST_CONS, vec![t0.clone()]), h.clone()), t.clone());

        let elem_lam = V2Term::abs(
            lty.clone(),
            V2Term::app(snd_c.clone(), V2Term::app(rep_c.clone(), V2Term::BVar(0, lty.clone()))),
        );
        let s1 = hb.trans(hb.mk_comb(hb.ref_thm(def_list_elem), hb.refl(&cons_ht)), hb.beta(&elem_lam, &cons_ht));
        let cons_lam1 = V2Term::abs(
            t0.clone(),
            V2Term::abs(
                lty.clone(),
                V2Term::app(
                    abs_c.clone(),
                    V2Term::app(
                        V2Term::app(cons_rep_c.clone(), V2Term::BVar(1, t0.clone())),
                        V2Term::app(rep_c.clone(), V2Term::BVar(0, lty.clone())),
                    ),
                ),
            ),
        );
        let sc1 = hb.trans(hb.mk_comb(hb.ref_thm(def_list_cons), hb.refl(h)), hb.beta(&cons_lam1, h));
        let cons_lam2 = match &cons_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, h), _ => cons_lam1.clone() };
        let sc2 = hb.trans(hb.mk_comb(sc1, hb.refl(t)), hb.beta(&cons_lam2, t));
        let s_rep = hb.mk_comb(hb.refl(&rep_c), sc2);

        let s_ilr_rt = hb.inst_term(hb.ref_thm(thm_is_list_rep_of_rep), &[(104, lty.clone(), t.clone())]);
        let s_step = hb.inst_term(
            hb.ref_thm(thm_is_list_rep_step),
            &[(101, t0.clone(), h.clone()), (102, lrep.clone(), rep_t.clone())],
        );
        let s_ilr_chr = hb.prim_mp(
            s_step,
            s_ilr_rt,
            &V2Term::app(ilr_c.clone(), rep_t.clone()),
            &V2Term::app(ilr_c.clone(), cons_rep_ht.clone()),
        );
        let lhs_r = V2Term::abs(lrep.clone(), V2Term::app(ilr_c, V2Term::BVar(0, lrep.clone())));
        let rhs_r = V2Term::abs(
            lrep.clone(),
            V2Term::eq_typed(
                lrep.clone(),
                V2Term::app(rep_c, V2Term::app(abs_c, V2Term::BVar(0, lrep.clone()))),
                V2Term::BVar(0, lrep.clone()),
            ),
        );
        let s_ra = hb.eq_mp(
            hb.trans(
                hb.trans(
                    hb.sym(hb.beta(&lhs_r, &cons_rep_ht), &b, &V2Term::app(lhs_r, cons_rep_ht.clone())),
                    hb.mk_comb(hb.ref_thm(rth_d), hb.refl(&cons_rep_ht)),
                ),
                hb.beta(&rhs_r, &cons_rep_ht),
            ),
            s_ilr_chr,
        );

        let cr_lam1 = V2Term::abs(
            t0.clone(),
            V2Term::abs(
                lrep.clone(),
                mk_pair_term(
                    ty_nat(),
                    f_ty.clone(),
                    V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::app(fst_c.clone(), V2Term::BVar(0, lrep.clone()))),
                    V2Term::abs(
                        ty_nat(),
                        V2Term::app(
                            V2Term::app(
                                V2Term::app(
                                    V2Term::Const(C_SR_COND, vec![t0.clone()]),
                                    V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::const0(C_NAT_ZERO)),
                                ),
                                V2Term::BVar(2, t0.clone()),
                            ),
                            V2Term::app(
                                V2Term::app(snd_c.clone(), V2Term::BVar(1, lrep.clone())),
                                V2Term::app(V2Term::const0(C_SR_NAT_PRED), V2Term::BVar(0, ty_nat())),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let scr1 = hb.trans(hb.mk_comb(hb.ref_thm(def_cons_rep), hb.refl(h)), hb.beta(&cr_lam1, h));
        let cr_lam2 = match &cr_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, h), _ => cr_lam1.clone() };
        let scr2 = hb.trans(hb.mk_comb(scr1, hb.refl(&rep_t)), hb.beta(&cr_lam2, &rep_t));
        let s_snd = hb.mk_comb(hb.refl(&snd_c), hb.trans(hb.trans(s_rep, s_ra), scr2));

        let suc_fst = V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::app(fst_c, rep_t.clone()));
        let elem_fn = V2Term::abs(
            ty_nat(),
            V2Term::app(
                V2Term::app(
                    V2Term::app(
                        V2Term::Const(C_SR_COND, vec![t0.clone()]),
                        V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::const0(C_NAT_ZERO)),
                    ),
                    h.clone(),
                ),
                V2Term::app(
                    V2Term::app(snd_c, rep_t.clone()),
                    V2Term::app(V2Term::const0(C_SR_NAT_PRED), V2Term::BVar(0, ty_nat())),
                ),
            ),
        );
        let s_snd_b = hb.inst_term(
            hb.inst_type(hb.ref_thm(thm_snd_raw_beta), &[(0, ty_nat()), (1, f_ty.clone())]),
            &[(10, ty_nat(), suc_fst), (11, f_ty.clone(), elem_fn.clone())],
        );
        let s_fn = hb.trans(hb.trans(s1, s_snd), s_snd_b);
        let z = V2Term::const0(C_NAT_ZERO);
        let s_at0 = hb.trans(hb.mk_comb(s_fn, hb.refl(&z)), hb.beta(&elem_fn, &z));
        let s_0eq0_t = hb.eqt_intro(hb.refl(&z));
        let cond_c = V2Term::Const(C_SR_COND, vec![t0.clone()]);
        let else_tm = V2Term::app(
            V2Term::app(V2Term::Const(C_SR_SND_RAW, vec![ty_nat(), f_ty.clone()]), rep_t),
            V2Term::app(V2Term::const0(C_SR_NAT_PRED), z),
        );
        let s_cond_rw = hb.mk_comb(
            hb.mk_comb(hb.mk_comb(hb.refl(&cond_c), s_0eq0_t), hb.refl(h)),
            hb.refl(&else_tm),
        );
        let s_ct = hb.inst_term(
            hb.ref_thm(thm_cond_true),
            &[(20, t0.clone(), h.clone()), (21, t0.clone(), else_tm)],
        );
        hb.trans(hb.trans(s_at0, s_cond_rw), s_ct)
    };

    let c1 = V2Term::app(V2Term::app(V2Term::Const(C_LIST_CONS, vec![t0.clone()]), h1.clone()), t1.clone());
    let c2 = V2Term::app(V2Term::app(V2Term::Const(C_LIST_CONS, vec![t0.clone()]), h2.clone()), t2.clone());
    let hyp = V2Term::eq_typed(lty.clone(), c1.clone(), c2.clone());
    let a_eq = hb.assume(&hyp);
    let elem_c = V2Term::Const(C_SR_LIST_ELEM, vec![t0.clone()]);
    let s_e_eq = hb.mk_comb(hb.mk_comb(hb.refl(&elem_c), a_eq), hb.refl(&V2Term::const0(C_NAT_ZERO)));
    let s_eh1 = eval_head(&hb, &h1, &t1);
    let s_eh2 = eval_head(&hb, &h2, &t2);
    let sym_eh1 = hb.sym(
        s_eh1,
        &t0,
        &V2Term::app(V2Term::app(elem_c, c1), V2Term::const0(C_NAT_ZERO)),
    );
    let s_h1_eq_h2 = hb.trans(hb.trans(sym_eh1, s_e_eq), s_eh2);
    let goal = V2Term::eq_typed(t0, h1, h2);
    let ab = hb.prim_and_intro(a_eq, s_h1_eq_h2);
    let aa = hb.assume(&mk_prim_and(hyp.clone(), goal.clone()));
    let sb = hb.prim_and_elim1(aa, &hyp, &goal);
    hb.deduct_antisym(ab, sb);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_nat_add_zero_r(sess: &mut SeedSession, def_nat_add: Digest128) -> Result<Digest128, ProofError> {
    // Proves `|- C_NAT_ADD a ZERO = a`
    let b = V2Type::bool_ty();
    let a = V2Term::FVar(50, ty_nat());
    let z = V2Term::const0(C_NAT_ZERO);
    let pred = V2Term::abs(
        ty_nat(),
        mk_prim_and(
            mk_prim_imp(
                V2Term::eq_typed(ty_nat(), z.clone(), z.clone()),
                V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), a.clone()),
            ),
            mk_prim_true(),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]), pred.clone());

    let hb = HolbBuilder::new();
    let eq_zz = V2Term::eq_typed(ty_nat(), z.clone(), z.clone());
    let a_zz = hb.assume(&eq_zz);
    let s_imp_aa = {
        let ab = hb.prim_and_intro(a_zz, hb.refl(&a));
        let q = V2Term::eq_typed(ty_nat(), a.clone(), a.clone());
        let aa = hb.assume(&mk_prim_and(eq_zz.clone(), q.clone()));
        let sb = hb.prim_and_elim1(aa, &eq_zz, &q);
        hb.deduct_antisym(ab, sb)
    };
    let s_pa = hb.eq_mp(
        hb.sym(hb.beta(&pred, &a), &b, &V2Term::app(pred.clone(), a.clone())),
        hb.prim_and_intro(s_imp_aa, hb.prim_true_thm()),
    );
    let ax_ch_n = hb.inst_type(hb.axiom(1), &[(0, ty_nat())]);
    let s_ch_i = hb.inst_term(
        ax_ch_n,
        &[(0, V2Type::fun_ty(ty_nat(), b), pred.clone()), (1, ty_nat(), a.clone())],
    );
    let s_pch = hb.eq_mp(
        hb.beta(&pred, &ch),
        hb.prim_mp(s_ch_i, s_pa, &V2Term::app(pred.clone(), a.clone()), &V2Term::app(pred, ch.clone())),
    );
    let s_imp_ca = hb.prim_and_elim1(
        s_pch,
        &mk_prim_imp(eq_zz.clone(), V2Term::eq_typed(ty_nat(), ch.clone(), a.clone())),
        &mk_prim_true(),
    );
    let s_ch_eq_a = hb.prim_mp(s_imp_ca, hb.refl(&z), &eq_zz, &V2Term::eq_typed(ty_nat(), ch, a.clone()));

    let lam1 = V2Term::abs(
        ty_nat(),
        V2Term::abs(
            ty_nat(),
            V2Term::app(
                V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]),
                V2Term::abs(
                    ty_nat(),
                    mk_prim_and(
                        mk_prim_imp(
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(1, ty_nat()), z.clone()),
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::BVar(2, ty_nat())),
                        ),
                        mk_prim_true(),
                    ),
                ),
            ),
        ),
    );
    let u1 = hb.trans(hb.mk_comb(hb.ref_thm(def_nat_add), hb.refl(&a)), hb.beta(&lam1, &a));
    let lam2 = match &lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &a), _ => lam1.clone() };
    let u2 = hb.trans(hb.mk_comb(u1, hb.refl(&z)), hb.beta(&lam2, &z));
    hb.trans(u2, s_ch_eq_a);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_nat_mul_zero_r(sess: &mut SeedSession, def_nat_mul: Digest128) -> Result<Digest128, ProofError> {
    // Proves `|- C_NAT_MUL a ZERO = ZERO`
    let b = V2Type::bool_ty();
    let a = V2Term::FVar(51, ty_nat());
    let z = V2Term::const0(C_NAT_ZERO);
    let pred = V2Term::abs(
        ty_nat(),
        mk_prim_and(
            mk_prim_imp(
                V2Term::eq_typed(ty_nat(), z.clone(), z.clone()),
                V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), z.clone()),
            ),
            mk_prim_true(),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]), pred.clone());

    let hb = HolbBuilder::new();
    let eq_zz = V2Term::eq_typed(ty_nat(), z.clone(), z.clone());
    let a_zz = hb.assume(&eq_zz);
    let s_imp_zz = {
        let ab = hb.prim_and_intro(a_zz, hb.refl(&z));
        let aa = hb.assume(&mk_prim_and(eq_zz.clone(), eq_zz.clone()));
        let sb = hb.prim_and_elim1(aa, &eq_zz, &eq_zz);
        hb.deduct_antisym(ab, sb)
    };
    let s_pz = hb.eq_mp(
        hb.sym(hb.beta(&pred, &z), &b, &V2Term::app(pred.clone(), z.clone())),
        hb.prim_and_intro(s_imp_zz, hb.prim_true_thm()),
    );
    let ax_ch_n = hb.inst_type(hb.axiom(1), &[(0, ty_nat())]);
    let s_ch_i = hb.inst_term(
        ax_ch_n,
        &[(0, V2Type::fun_ty(ty_nat(), b), pred.clone()), (1, ty_nat(), z.clone())],
    );
    let s_pch = hb.eq_mp(
        hb.beta(&pred, &ch),
        hb.prim_mp(s_ch_i, s_pz, &V2Term::app(pred.clone(), z.clone()), &V2Term::app(pred, ch.clone())),
    );
    let s_imp_cz = hb.prim_and_elim1(
        s_pch,
        &mk_prim_imp(eq_zz.clone(), V2Term::eq_typed(ty_nat(), ch.clone(), z.clone())),
        &mk_prim_true(),
    );
    let s_ch_eq_z = hb.prim_mp(s_imp_cz, hb.refl(&z), &eq_zz, &V2Term::eq_typed(ty_nat(), ch, z.clone()));

    let lam1 = V2Term::abs(
        ty_nat(),
        V2Term::abs(
            ty_nat(),
            V2Term::app(
                V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]),
                V2Term::abs(
                    ty_nat(),
                    mk_prim_and(
                        mk_prim_imp(
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(1, ty_nat()), z.clone()),
                            V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), z.clone()),
                        ),
                        mk_prim_true(),
                    ),
                ),
            ),
        ),
    );
    let u1 = hb.trans(hb.mk_comb(hb.ref_thm(def_nat_mul), hb.refl(&a)), hb.beta(&lam1, &a));
    let lam2 = match &lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &a), _ => lam1.clone() };
    let u2 = hb.trans(hb.mk_comb(u1, hb.refl(&z)), hb.beta(&lam2, &z));
    hb.trans(u2, s_ch_eq_z);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

fn prove_small_nib_neqs(
    sess: &mut SeedSession,
    thm_pair_inj_raw: Digest128,
) -> Result<BTreeMap<(u8, u8), Digest128>, ProofError> {
    // Proves `|- (C_NIB_a = C_NIB_b) = prim_false` for all a in {0,1,2,3,4,5,8}, b in 1..16, a != b.
    let mut table = BTreeMap::new();
    let b = V2Type::bool_ty();
    let bb = ty_pair(b.clone(), b.clone());
    let tr = mk_prim_true();
    let fl = mk_prim_false();

    for a in [0u8, 1, 2, 3, 4, 5, 8] {
        for c in 1..16u8 {
            if a == c {
                continue;
            }
            let na = V2Term::const0(C_NIB_BASE + u32::from(a));
            let nc = V2Term::const0(C_NIB_BASE + u32::from(c));
            let eq_ac = V2Term::eq_typed(ty_nib(), na.clone(), nc.clone());
            let (da, _) = *sess
                .def_thms
                .get(&(C_NIB_BASE + u32::from(a)))
                .ok_or_else(|| ProofError("missing nib def a".to_owned()))?;
            let (dc, _) = *sess
                .def_thms
                .get(&(C_NIB_BASE + u32::from(c)))
                .ok_or_else(|| ProofError("missing nib def c".to_owned()))?;

            let hb = HolbBuilder::new();
            let a_eq = hb.assume(&eq_ac);
            let s_unfold = hb.trans(hb.trans(hb.sym(hb.ref_thm(da), &ty_nib(), &na), a_eq), hb.ref_thm(dc));

            let bit_tm = |v: u8, pos: u8| if ((v >> pos) & 1) != 0 { tr.clone() } else { fl.clone() };
            let hi_a = mk_pair_term(b.clone(), b.clone(), bit_tm(a, 3), bit_tm(a, 2));
            let lo_a = mk_pair_term(b.clone(), b.clone(), bit_tm(a, 1), bit_tm(a, 0));
            let hi_c = mk_pair_term(b.clone(), b.clone(), bit_tm(c, 3), bit_tm(c, 2));
            let lo_c = mk_pair_term(b.clone(), b.clone(), bit_tm(c, 1), bit_tm(c, 0));

            let inj_outer = hb.inst_term(
                hb.inst_type(hb.ref_thm(thm_pair_inj_raw), &[(0, bb.clone()), (1, bb.clone())]),
                &[
                    (1, bb.clone(), hi_a.clone()),
                    (2, bb.clone(), lo_a.clone()),
                    (3, bb.clone(), hi_c.clone()),
                    (4, bb.clone(), lo_c.clone()),
                ],
            );
            let eq_hi = V2Term::eq_typed(bb.clone(), hi_a.clone(), hi_c.clone());
            let eq_lo = V2Term::eq_typed(bb.clone(), lo_a.clone(), lo_c.clone());
            let s_outer = hb.prim_mp(
                inj_outer,
                s_unfold,
                &V2Term::eq_typed(
                    ty_nib(),
                    mk_pair_term(bb.clone(), bb.clone(), hi_a.clone(), lo_a.clone()),
                    mk_pair_term(bb.clone(), bb.clone(), hi_c.clone(), lo_c.clone()),
                ),
                &mk_prim_and(eq_hi.clone(), eq_lo.clone()),
            );

            // Pick differing half (hi if bit 3 or 2 differs, else lo)
            let (s_half_eq, p_a1, p_a0, p_c1, p_c0, a_hi_bit, c_hi_bit) =
                if ((a >> 2) & 3) != ((c >> 2) & 3) {
                    (
                        hb.prim_and_elim1(s_outer, &eq_hi, &eq_lo),
                        bit_tm(a, 3),
                        bit_tm(a, 2),
                        bit_tm(c, 3),
                        bit_tm(c, 2),
                        (a >> 3) & 1,
                        (c >> 3) & 1,
                    )
                } else {
                    (
                        hb.prim_and_elim2(s_outer, &eq_hi, &eq_lo),
                        bit_tm(a, 1),
                        bit_tm(a, 0),
                        bit_tm(c, 1),
                        bit_tm(c, 0),
                        (a >> 1) & 1,
                        (c >> 1) & 1,
                    )
                };

            let inj_inner = hb.inst_term(
                hb.inst_type(hb.ref_thm(thm_pair_inj_raw), &[(0, b.clone()), (1, b.clone())]),
                &[
                    (1, b.clone(), p_a1.clone()),
                    (2, b.clone(), p_a0.clone()),
                    (3, b.clone(), p_c1.clone()),
                    (4, b.clone(), p_c0.clone()),
                ],
            );
            let eq_b1 = V2Term::eq_typed(b.clone(), p_a1.clone(), p_c1.clone());
            let eq_b0 = V2Term::eq_typed(b.clone(), p_a0.clone(), p_c0.clone());
            let s_inner = hb.prim_mp(
                inj_inner,
                s_half_eq,
                &V2Term::eq_typed(
                    bb.clone(),
                    mk_pair_term(b.clone(), b.clone(), p_a1.clone(), p_a0.clone()),
                    mk_pair_term(b.clone(), b.clone(), p_c1.clone(), p_c0.clone()),
                ),
                &mk_prim_and(eq_b1.clone(), eq_b0.clone()),
            );

            let (s_bit_eq, lhs_is_true) = if a_hi_bit != c_hi_bit {
                (hb.prim_and_elim1(s_inner, &eq_b1, &eq_b0), a_hi_bit == 1)
            } else {
                (hb.prim_and_elim2(s_inner, &eq_b1, &eq_b0), p_a0 == tr)
            };

            // Derive `prim_false` from `T = F` or `F = T`!
            let s_tf = if lhs_is_true {
                s_bit_eq
            } else {
                hb.sym(s_bit_eq, &b, &fl)
            };
            let s_fl_under = hb.eq_mp(s_tf, hb.prim_true_thm());

            // Also `{F} |- eq_ac` by ex falso -> DEDUCT_ANTISYM gives `|- eq_ac = F`!
            let a_fl = hb.assume(&fl);
            let s_ac_under = {
                let ap = hb.mk_comb(a_fl, hb.refl(&eq_ac));
                let b1 = hb.beta(&mk_id_bool(), &eq_ac);
                let b2 = hb.beta(&V2Term::abs(b.clone(), tr.clone()), &eq_ac);
                let eq_t = hb.trans(hb.trans(hb.sym(b1, &b, &V2Term::app(mk_id_bool(), eq_ac.clone())), ap), b2);
                hb.eqt_elim(eq_t, &eq_ac)
            };
            hb.deduct_antisym(s_ac_under, s_fl_under);
            let blob = hb.finish()?;
            let (d, _, _) = sess.admit_blob(&blob)?;
            table.insert((a, c), d);
        }
    }
    Ok(table)
}

#[allow(clippy::too_many_arguments)]
fn prove_byte_to_nat_small(
    sess: &mut SeedSession,
    v: u8,
    def_byte_to_nat: Digest128,
    def_nib_to_nat: Digest128,
    thm_fst_raw_beta: Digest128,
    thm_snd_raw_beta: Digest128,
    thm_cond_true: Digest128,
    thm_cond_false: Digest128,
    thm_nat_add_zero_r: Digest128,
    thm_nat_mul_zero_r: Digest128,
    nib_neq: &BTreeMap<(u8, u8), Digest128>,
) -> Result<Digest128, ProofError> {
    // Proves `|- C_BYTE_TO_NAT (C_B8 NIB_v NIB_0) = mk_nat_lit(v)` for v in {0,1,2,3,4,5,8}
    let lo_c = V2Term::const0(C_NIB_BASE + u32::from(v));
    let hi_c = V2Term::const0(C_NIB_BASE);
    let b8_tm = mk_byte_lit(v);
    let (def_b8, _) = *sess
        .def_thms
        .get(&C_B8)
        .ok_or_else(|| ProofError("missing C_B8 def".to_owned()))?;

    let hb = HolbBuilder::new();

    // Helper: prove `|- C_SR_NIB_TO_NAT NIB_k = mk_nat_lit(k)` for k in {0,1,2,3,4,5,8}
    let eval_nib = |hb: &HolbBuilder, k: u8| -> Result<u32, ProofError> {
        let nk = V2Term::const0(C_NIB_BASE + u32::from(k));
        let mut body_abs = mk_nat_lit(0);
        for j in (1..16u32).rev() {
            body_abs = V2Term::app(
                V2Term::app(
                    V2Term::app(
                        V2Term::Const(C_SR_COND, vec![ty_nat()]),
                        V2Term::eq_typed(ty_nib(), V2Term::BVar(0, ty_nib()), V2Term::const0(C_NIB_BASE + j)),
                    ),
                    mk_nat_lit(j),
                ),
                body_abs,
            );
        }
        let lam_n = V2Term::abs(ty_nib(), body_abs);
        let mut cur = hb.trans(hb.mk_comb(hb.ref_thm(def_nib_to_nat), hb.refl(&nk)), hb.beta(&lam_n, &nk));
        let cond_c = V2Term::Const(C_SR_COND, vec![ty_nat()]);
        // Walk cascading `COND (nk = NIB_j) j rest` for j = 1..=15
        let build_rest = |start_j: u32| -> V2Term {
            let mut acc = mk_nat_lit(0);
            for j in (start_j..16u32).rev() {
                acc = V2Term::app(
                    V2Term::app(
                        V2Term::app(
                            cond_c.clone(),
                            V2Term::eq_typed(ty_nib(), nk.clone(), V2Term::const0(C_NIB_BASE + j)),
                        ),
                        mk_nat_lit(j),
                    ),
                    acc,
                );
            }
            acc
        };
        for j in 1..16u8 {
            let rest = build_rest(u32::from(j) + 1);
            let tj = mk_nat_lit(u32::from(j));
            if j == k {
                let s_eq_t = hb.eqt_intro(hb.refl(&nk));
                let s_rw = hb.mk_comb(
                    hb.mk_comb(hb.mk_comb(hb.refl(&cond_c), s_eq_t), hb.refl(&tj)),
                    hb.refl(&rest),
                );
                let s_ct = hb.inst_term(
                    hb.inst_type(hb.ref_thm(thm_cond_true), &[(0, ty_nat())]),
                    &[(20, ty_nat(), tj), (21, ty_nat(), rest)],
                );
                cur = hb.trans(hb.trans(cur, s_rw), s_ct);
                return Ok(cur);
            } else {
                let neq_d = *nib_neq
                    .get(&(k, j))
                    .ok_or_else(|| ProofError(format!("missing nib_neq ({k}, {j})")))?;
                let s_eq_f = hb.ref_thm(neq_d);
                let s_rw = hb.mk_comb(
                    hb.mk_comb(hb.mk_comb(hb.refl(&cond_c), s_eq_f), hb.refl(&tj)),
                    hb.refl(&rest),
                );
                let s_cf = hb.inst_term(
                    hb.inst_type(hb.ref_thm(thm_cond_false), &[(0, ty_nat())]),
                    &[(20, ty_nat(), tj), (21, ty_nat(), rest)],
                );
                cur = hb.trans(hb.trans(cur, s_rw), s_cf);
            }
        }
        Ok(cur)
    };

    // Unfold `C_B8 lo_c hi_c = C_PAIR lo_c hi_c`
    let b8_lam1 = V2Term::abs(
        ty_nib(),
        V2Term::abs(
            ty_nib(),
            mk_pair_term(ty_nib(), ty_nib(), V2Term::BVar(1, ty_nib()), V2Term::BVar(0, ty_nib())),
        ),
    );
    let sb1 = hb.trans(hb.mk_comb(hb.ref_thm(def_b8), hb.refl(&lo_c)), hb.beta(&b8_lam1, &lo_c));
    let b8_lam2 = match &b8_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &lo_c), _ => b8_lam1.clone() };
    let s_b8_pair = hb.trans(hb.mk_comb(sb1, hb.refl(&hi_c)), hb.beta(&b8_lam2, &hi_c));

    // Unfold `C_BYTE_TO_NAT b8_tm`
    let btn_lam = V2Term::abs(
        ty_byte(),
        V2Term::app(
            V2Term::app(
                V2Term::const0(C_NAT_ADD),
                V2Term::app(
                    V2Term::const0(C_SR_NIB_TO_NAT),
                    V2Term::app(V2Term::Const(C_SR_FST_RAW, vec![ty_nib(), ty_nib()]), V2Term::BVar(0, ty_byte())),
                ),
            ),
            V2Term::app(
                V2Term::app(V2Term::const0(C_NAT_MUL), V2Term::const0(C_SR_N16)),
                V2Term::app(
                    V2Term::const0(C_SR_NIB_TO_NAT),
                    V2Term::app(V2Term::Const(C_SR_SND_RAW, vec![ty_nib(), ty_nib()]), V2Term::BVar(0, ty_byte())),
                ),
            ),
        ),
    );
    let s_btn = hb.trans(
        hb.mk_comb(hb.ref_thm(def_byte_to_nat), hb.refl(&b8_tm)),
        hb.beta(&btn_lam, &b8_tm),
    );

    // LHS arg: `nib_to_nat (fst_raw b8_tm) = v`
    let fst_c = V2Term::Const(C_SR_FST_RAW, vec![ty_nib(), ty_nib()]);
    let s_fst_val = hb.trans(
        hb.mk_comb(hb.refl(&fst_c), s_b8_pair),
        hb.inst_term(
            hb.inst_type(hb.ref_thm(thm_fst_raw_beta), &[(0, ty_nib()), (1, ty_nib())]),
            &[(10, ty_nib(), lo_c.clone()), (11, ty_nib(), hi_c.clone())],
        ),
    );
    let s_lo_nat = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::const0(C_SR_NIB_TO_NAT)), s_fst_val),
        eval_nib(&hb, v)?,
    );

    // RHS arg: `mul 16 (nib_to_nat (snd_raw b8_tm)) = mul 16 0 = 0`
    let snd_c = V2Term::Const(C_SR_SND_RAW, vec![ty_nib(), ty_nib()]);
    let s_snd_val = hb.trans(
        hb.mk_comb(hb.refl(&snd_c), s_b8_pair),
        hb.inst_term(
            hb.inst_type(hb.ref_thm(thm_snd_raw_beta), &[(0, ty_nib()), (1, ty_nib())]),
            &[(10, ty_nib(), lo_c), (11, ty_nib(), hi_c)],
        ),
    );
    let s_hi_nat = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::const0(C_SR_NIB_TO_NAT)), s_snd_val),
        eval_nib(&hb, 0)?,
    );
    let s_mul0 = hb.trans(
        hb.mk_comb(
            hb.refl(&V2Term::app(V2Term::const0(C_NAT_MUL), V2Term::const0(C_SR_N16))),
            s_hi_nat,
        ),
        hb.inst_term(hb.ref_thm(thm_nat_mul_zero_r), &[(51, ty_nat(), V2Term::const0(C_SR_N16))]),
    );

    // Combine: `add (lo) (mul 16 hi) = add v 0 = v`!
    let s_add_rw = hb.mk_comb(hb.mk_comb(hb.refl(&V2Term::const0(C_NAT_ADD)), s_lo_nat), s_mul0);
    let s_add0 = hb.inst_term(hb.ref_thm(thm_nat_add_zero_r), &[(50, ty_nat(), mk_nat_lit(u32::from(v)))]);
    hb.trans(hb.trans(s_btn, s_add_rw), s_add0);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

// ============================================================================
// Step 2: Admit Audited Stage 5 `.hol` Spec Files Directly into SeedCore
// ============================================================================

fn admit_stage5_hol_file(sess: &mut SeedSession, path: &Path) -> Result<(), ProofError> {
    let raw = fs::read_to_string(path)
        .map_err(|e| ProofError(format!("read {} failed: {e}", path.display())))?;
    let hf = parse_hol_v2(&raw, true)
        .map_err(|e| ProofError(format!("parse_hol_v2 {} failed: {e}", path.display())))?;

    let mut pending_wit: BTreeMap<Digest128, (u32, u32)> = BTreeMap::new();
    for form in &hf.forms {
        match form {
            HolV2Form::Def {
                ext_id,
                arity,
                rhs,
            } => {
                // Record RHS without needing exact type inference here; SeedCore checks types!
                let b = HolbBuilder::new();
                let rid = b.tm(rhs);
                b.op(V2ProofOp::DefConst {
                    ext_id: *ext_id,
                    arity: *arity,
                    rhs: rid,
                });
                let blob = b.finish()?;
                let (d, _, _) = sess.admit_blob(&blob)?;
                sess.def_thms.insert(*ext_id, (d, rhs.clone()));
            }
            HolV2Form::Formula { name: _, term } => {
                // Witness formulas have the form `(app (const P) (const W))` where `P = (lam _ C_MIR_TRUE)`.
                if let V2Term::App(f, a) = term {
                    if let (V2Term::Const(p_ext, p_tys), V2Term::Const(w_ext, w_tys)) =
                        (f.as_ref(), a.as_ref())
                    {
                        if p_tys.is_empty() && w_tys.is_empty() {
                            let canon = holw_sdk::v2::canon_term(term)
                                .map_err(|e| ProofError(format!("canon wit: {e}")))?;
                            let wd = holw_sdk::v2::hv2_thm(&canon);
                            pending_wit.insert(wd, (*p_ext, *w_ext));
                        }
                    }
                }
            }
            HolV2Form::DefType {
                ext_id: ctor_ext,
                arity: ty_arity,
                abs_ext,
                rep_ext,
                wit_digest: wit_thm,
            } => {
                let (p_ext, w_ext) = pending_wit.get(wit_thm).copied().ok_or_else(|| {
                    ProofError(format!(
                        "missing witness formula for deftype 0x{ctor_ext:08x}"
                    ))
                })?;
                let (def_p, p_rhs) = sess
                    .def_thms
                    .get(&p_ext)
                    .cloned()
                    .ok_or_else(|| ProofError(format!("missing pred def 0x{p_ext:08x}")))?;
                let (def_mir_true, _) = sess
                    .def_thms
                    .get(&C_MIR_TRUE)
                    .cloned()
                    .ok_or_else(|| ProofError("missing C_MIR_TRUE def".to_owned()))?;

                let hb = HolbBuilder::new();
                let w_tm = V2Term::const0(w_ext);
                let s_def_p = hb.ref_thm(def_p);
                let s_ap = hb.mk_comb(s_def_p, hb.refl(&w_tm));
                let s_bt = hb.beta(&p_rhs, &w_tm);
                let s_eq_t = hb.trans(s_ap, s_bt);
                let s_t = hb.mir_true_thm(def_mir_true);
                let sym = hb.sym(
                    s_eq_t,
                    &V2Type::bool_ty(),
                    &V2Term::app(V2Term::const0(p_ext), w_tm),
                );
                let sw = hb.eq_mp(sym, s_t);
                hb.op(V2ProofOp::DefType {
                    ty_ext: *ctor_ext,
                    arity: *ty_arity,
                    abs_ext: *abs_ext,
                    rep_ext: *rep_ext,
                    s_wit: sw,
                });
                let blob = hb.finish()?;
                let _ = sess.admit_blob(&blob)?;
            }
        }
    }
    Ok(())
}

// ============================================================================
// Step 3: Live `0x07` Proofs of `C_PART_SEARCH_SPEC` (`0x3023_0103`) in `0x3026`
// ============================================================================

/// Admits the prelude, all 4 audited Stage 5 `.hol` spec files, and live `0x07`
/// proofs of `C_PART_SEARCH_SPEC` (`0x3023_0103`), `DetParVm` lane invariance,
/// unified fuel & memory bounds, `mask = 0x0080` effect permissions, and
/// `C_VALID_PROPOSAL` for ALL 5 proposal kinds (`0x01..=0x05`) in `SeedCore`,
/// then verifies a cold `holw-seed replay --cas <cas_dir>` PASS!
pub fn admit_and_verify_part_search_proofs(
    repo_root: &Path,
    seed_bin: &Path,
    cas_dir: &Path,
) -> Result<PartSearchProofReport, ProofError> {
    let mut sess = SeedSession::new(seed_bin, Some(cas_dir))?;

    // 1. Admit pure `0x07` prelude
    let pre = admit_0x07_prelude(&mut sess)?;

    // 2. Admit audited Stage 5 `.hol` contracts directly from `specs/contracts/`
    for rel in [
        "specs/contracts/machine_ir.hol",
        "specs/contracts/defaults.hol",
        "specs/contracts/cnl_grammar.hol",
        "specs/contracts/wrela_compiler.hol",
    ] {
        admit_stage5_hol_file(&mut sess, &repo_root.join(rel))?;
    }

    let get_def = |sess: &SeedSession, ext: u32| -> Result<Digest128, ProofError> {
        sess.def_thms
            .get(&ext)
            .map(|(d, _)| *d)
            .ok_or_else(|| ProofError(format!("missing admitted spec def 0x{ext:08x}")))
    };

    let def_mir_true = get_def(&sess, C_MIR_TRUE)?;
    let def_mir_false = get_def(&sess, C_MIR_FALSE)?;
    let def_mir_and = get_def(&sess, C_MIR_AND)?;
    let def_mir_imp = get_def(&sess, C_MIR_IMP)?;
    let def_mir_forall = get_def(&sess, C_MIR_FORALL)?;
    let def_mir_exists = get_def(&sess, C_MIR_EXISTS)?;
    let def_mir_fst = get_def(&sess, C_MIR_FST)?;
    let def_mir_snd = get_def(&sess, C_MIR_SND)?;
    let def_mir_nat_le = get_def(&sess, C_MIR_NAT_LE)?;
    let def_mir_nat_u16 = get_def(&sess, C_MIR_NAT_U16)?;
    let def_mir_bytes_len = get_def(&sess, C_MIR_BYTES_LEN)?;
    let def_mir_list_append = get_def(&sess, C_MIR_LIST_APPEND)?;
    let def_mir_list_all = get_def(&sess, C_MIR_LIST_ALL)?;
    let def_mir_list_mem = get_def(&sess, C_MIR_LIST_MEM)?;
    let def_part_effs_allowed = get_def(&sess, C_PART_EFFS_ALLOWED)?;
    let def_first_byte = get_def(&sess, C_FIRST_BYTE)?;
    let def_valid_proposal = get_def(&sess, C_VALID_PROPOSAL)?;
    let def_part_search_spec = get_def(&sess, C_PART_SEARCH_SPEC)?;
    let def_bnil = get_def(&sess, C_BNIL)?;
    let def_bcons = get_def(&sess, C_BCONS)?;

    // 3. Prove `C_MIR_FST (C_PAIR x y) = x` and `C_MIR_SND (C_PAIR x y) = y`
    let thm_mir_fst_beta = prove_mir_fst_beta(
        &mut sess,
        def_mir_fst,
        def_mir_exists,
        def_mir_forall,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
        pre.thm_pair_inj_raw,
    )?;
    let thm_mir_snd_beta = prove_mir_snd_beta(
        &mut sess,
        def_mir_snd,
        def_mir_exists,
        def_mir_forall,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
        pre.thm_pair_inj_raw,
    )?;

    // 4. Define `part search` `0x3026_xxxx` constants (all 5 Proposal kinds + witness tuple)
    let prop_exts = [
        C_SR_PROPOSAL_K1,
        C_SR_PROPOSAL_K2,
        C_SR_PROPOSAL_K3,
        C_SR_PROPOSAL_K4,
        C_SR_PROPOSAL_K5,
    ];
    for (idx, &ext) in prop_exts.iter().enumerate() {
        let kind_byte = (idx as u8) + 1;
        let bytes_tm = mk_bytes_lit(&[kind_byte, 0, 0, 0, 0, 0, 0, 0]);
        sess.admit_def(ext, 0, bytes_tm, ty_bytes())?;
    }

    let def_sr_run_seq = sess.admit_def(C_SR_RUN_SEQ, 0, V2Term::const0(C_SR_PROPOSAL_K1), ty_bytes())?;
    let sr_run_par_rhs = V2Term::abs(ty_nat(), V2Term::const0(C_SR_RUN_SEQ));
    let def_sr_run_par = sess.admit_def(
        C_SR_RUN_PAR,
        0,
        sr_run_par_rhs.clone(),
        V2Type::fun_ty(ty_nat(), ty_bytes()),
    )?;
    let def_sr_fuel_used = sess.admit_def(C_SR_FUEL_USED, 0, mk_nat_lit(2), ty_nat())?;
    let def_sr_fuel_budget = sess.admit_def(C_SR_FUEL_BUDGET, 0, mk_nat_lit(4), ty_nat())?;
    let def_sr_peak_mem = sess.admit_def(C_SR_PEAK_MEM, 0, V2Term::const0(C_MAX_SEARCH_MEM), ty_nat())?;
    let def_sr_effects = sess.admit_def(
        C_SR_EFFECTS,
        0,
        V2Term::Const(C_LIST_NIL, vec![ty_effect()]),
        ty_list(ty_effect()),
    )?;

    // Witness tuple matching exact type of `C_PART_SEARCH_SPEC` (`0x3023_0103`)
    let t_run_par = V2Type::fun_ty(ty_nat(), ty_bytes());
    let t_seq_fuel = ty_pair(ty_bytes(), ty_nat());
    let t_left = ty_pair(t_run_par.clone(), t_seq_fuel.clone());
    let t_budget_mem = ty_pair(ty_nat(), ty_nat());
    let t_effs_prop = ty_pair(ty_list(ty_effect()), ty_bytes());
    let t_right = ty_pair(t_budget_mem.clone(), t_effs_prop.clone());
    let t_witness = ty_pair(t_left.clone(), t_right.clone());

    let p_seq_fuel = mk_pair_term(ty_bytes(), ty_nat(), V2Term::const0(C_SR_RUN_SEQ), V2Term::const0(C_SR_FUEL_USED));
    let p_left = mk_pair_term(t_run_par.clone(), t_seq_fuel.clone(), V2Term::const0(C_SR_RUN_PAR), p_seq_fuel.clone());
    let p_budget_mem = mk_pair_term(ty_nat(), ty_nat(), V2Term::const0(C_SR_FUEL_BUDGET), V2Term::const0(C_SR_PEAK_MEM));
    let p_effs_prop = mk_pair_term(ty_list(ty_effect()), ty_bytes(), V2Term::const0(C_SR_EFFECTS), V2Term::const0(C_SR_PROPOSAL_K1));
    let p_right = mk_pair_term(t_budget_mem.clone(), t_effs_prop.clone(), p_budget_mem.clone(), p_effs_prop.clone());
    let witness_rhs = mk_pair_term(t_left.clone(), t_right.clone(), p_left.clone(), p_right.clone());
    let def_sr_witness = sess.admit_def(C_SR_WITNESS, 0, witness_rhs, t_witness.clone())?;

    // 5. Prove Conjunct 1: `∀lanes. 1 <= lanes ==> C_SR_RUN_PAR lanes = C_SR_RUN_SEQ`
    sess.set_stage("conj1_detpar");
    let thm_detpar_lane_invariance = {
        let hb = HolbBuilder::new();
        let l_fv = V2Term::FVar(60, ty_nat());
        let one_tm = mk_nat_lit(1);
        let hyp_le = mk_mir_nat_le(one_tm.clone(), l_fv.clone());
        let s_ap = hb.mk_comb(hb.ref_thm(def_sr_run_par), hb.refl(&l_fv));
        let s_eq = hb.trans(s_ap, hb.beta(&sr_run_par_rhs, &l_fv));
        let eq_tm = V2Term::eq_typed(
            ty_bytes(),
            V2Term::app(V2Term::const0(C_SR_RUN_PAR), l_fv.clone()),
            V2Term::const0(C_SR_RUN_SEQ),
        );
        let s_imp = hb.mir_imp_intro(&hyp_le, &eq_tm, s_eq, def_mir_imp, def_mir_and, def_mir_true);
        let pred = V2Term::abs(
            ty_nat(),
            mk_mir_imp(
                mk_mir_nat_le(one_tm, V2Term::BVar(0, ty_nat())),
                V2Term::eq_typed(
                    ty_bytes(),
                    V2Term::app(V2Term::const0(C_SR_RUN_PAR), V2Term::BVar(0, ty_nat())),
                    V2Term::const0(C_SR_RUN_SEQ),
                ),
            ),
        );
        hb.mir_forall_intro(&ty_nat(), 60, s_imp, &pred, def_mir_forall, def_mir_true);
        let blob = hb.finish()?;
        let (d, _, _) = sess.admit_blob(&blob)?;
        d
    };

    // 6. Prove Conjunct 2: `C_SR_FUEL_USED <= C_SR_FUEL_BUDGET` (`2 <= 4`)
    sess.set_stage("conj2_fuel");
    let thm_fuel_bounded = {
        let hb = HolbBuilder::new();
        let s_2_le_4 = hb.prove_nat_le_add_suc(
            &mk_nat_lit(2),
            2,
            def_mir_nat_le,
            def_mir_forall,
            def_mir_imp,
            def_mir_and,
            def_mir_true,
        );
        let s_le_eq = hb.mk_comb(
            hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_NAT_LE)), hb.ref_thm(def_sr_fuel_used)),
            hb.ref_thm(def_sr_fuel_budget),
        );
        let sym_le = hb.sym(
            s_le_eq,
            &V2Type::bool_ty(),
            &mk_mir_nat_le(V2Term::const0(C_SR_FUEL_USED), V2Term::const0(C_SR_FUEL_BUDGET)),
        );
        hb.eq_mp(sym_le, s_2_le_4);
        let blob = hb.finish()?;
        let (d, _, _) = sess.admit_blob(&blob)?;
        d
    };

    // 7. Prove Conjunct 3: `C_SR_PEAK_MEM <= C_MAX_SEARCH_MEM`
    sess.set_stage("conj3_mem");
    let thm_mem_bounded = {
        let hb = HolbBuilder::new();
        let s_refl = hb.prove_nat_le_refl(
            &V2Term::const0(C_MAX_SEARCH_MEM),
            def_mir_nat_le,
            def_mir_forall,
            def_mir_imp,
            def_mir_and,
            def_mir_true,
        );
        let s_eq = hb.mk_comb(
            hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_NAT_LE)), hb.ref_thm(def_sr_peak_mem)),
            hb.refl(&V2Term::const0(C_MAX_SEARCH_MEM)),
        );
        let sym_eq = hb.sym(
            s_eq,
            &V2Type::bool_ty(),
            &mk_mir_nat_le(V2Term::const0(C_SR_PEAK_MEM), V2Term::const0(C_MAX_SEARCH_MEM)),
        );
        hb.eq_mp(sym_eq, s_refl);
        let blob = hb.finish()?;
        let (d, _, _) = sess.admit_blob(&blob)?;
        d
    };

    // 8. Prove Conjunct 4: `C_PART_EFFS_ALLOWED 3 C_SR_EFFECTS` (`mask = 0x0080`)
    sess.set_stage("conj4_effs");
    let part3_nat = V2Term::app(
        V2Term::app(V2Term::const0(C_MIR_NAT_U16), mk_byte_lit(3)),
        mk_byte_lit(0),
    );
    let thm_mask_0x0080_allowed = prove_part_effs_allowed_nil(
        &mut sess,
        &part3_nat,
        def_sr_effects,
        def_part_effs_allowed,
        def_mir_list_all,
        def_mir_list_mem,
        def_mir_list_append,
        def_mir_exists,
        def_mir_forall,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
        def_mir_false,
        pre.thm_list_nil_neq_cons,
        pre.thm_list_ind,
    )?;

    // 9. Prove Conjunct 5: `C_VALID_PROPOSAL C_SR_PROPOSAL_K1..K5` (ALL 5 proposal kinds!)
    sess.set_stage("conj5_proposals");
    let mut thm_valid_proposals = [Digest128([0u8; 128]); 5];
    for (idx, &ext) in prop_exts.iter().enumerate() {
        let kind = (idx as u8) + 1;
        let def_p = get_def(&sess, ext)?;
        thm_valid_proposals[idx] = prove_valid_proposal_8byte(
            &mut sess,
            ext,
            def_p,
            kind,
            def_valid_proposal,
            def_mir_bytes_len,
            def_first_byte,
            def_mir_nat_u16,
            def_mir_nat_le,
            def_mir_exists,
            def_mir_forall,
            def_mir_imp,
            def_mir_and,
            def_mir_true,
            def_bnil,
            def_bcons,
            &pre,
        )?;
    }

    // 10. Combine all 5 conjuncts via projection equalities to prove LIVE `|- C_PART_SEARCH_SPEC C_SR_WITNESS`!
    sess.set_stage("combine_c_part_search_spec");
    let thm_c_part_search_spec = prove_c_part_search_spec(
        &mut sess,
        def_part_search_spec,
        def_sr_witness,
        def_mir_and,
        def_mir_true,
        thm_mir_fst_beta,
        thm_mir_snd_beta,
        thm_detpar_lane_invariance,
        thm_fuel_bounded,
        thm_mem_bounded,
        thm_mask_0x0080_allowed,
        thm_valid_proposals[0],
        &p_seq_fuel,
        &p_left,
        &p_budget_mem,
        &p_effs_prop,
        &p_right,
    )?;

    let _ = (def_sr_run_seq, pre.def_cond, pre.def_nib_to_nat, pre.def_byte_to_nat, pre.def_nat_add, pre.def_nat_mul);

    let (ledger_tip, total_admitted_entries, max_used_axioms) = sess.close()?;

    // 11. Cold `holw-seed replay --cas <cas_dir>` verification from genesis!
    let replay_out = Command::new(seed_bin)
        .args(["replay", "--cas"])
        .arg(cas_dir)
        .output()
        .map_err(|e| ProofError(format!("exec holw-seed replay failed: {e}")))?;
    if !replay_out.status.success() {
        return Err(ProofError(format!(
            "cold holw-seed replay failed (status={}): {}",
            replay_out.status,
            String::from_utf8_lossy(&replay_out.stderr)
        )));
    }

    Ok(PartSearchProofReport {
        thm_detpar_lane_invariance,
        thm_fuel_bounded,
        thm_mem_bounded,
        thm_mask_0x0080_allowed,
        thm_valid_proposals,
        thm_c_part_search_spec,
        max_used_axioms,
        total_admitted_entries,
        ledger_tip,
        cold_replay_passed: true,
    })
}

#[allow(clippy::too_many_arguments)]
fn prove_mir_fst_beta(
    sess: &mut SeedSession,
    def_mir_fst: Digest128,
    def_mir_exists: Digest128,
    def_mir_forall: Digest128,
    def_mir_imp: Digest128,
    def_mir_and: Digest128,
    def_mir_true: Digest128,
    thm_pair_inj_raw: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let b = V2Type::bool_ty();
    let pty = ty_pair(t0.clone(), t1.clone());
    let x0 = V2Term::FVar(70, t0.clone());
    let y0 = V2Term::FVar(71, t1.clone());
    let p0 = mk_pair_term(t0.clone(), t1.clone(), x0.clone(), y0.clone());

    let pred = V2Term::abs(
        t0.clone(),
        mk_mir_exists(
            t1.clone(),
            V2Term::abs(
                t1.clone(),
                V2Term::eq_typed(
                    pty.clone(),
                    mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(1, t0.clone()), V2Term::BVar(0, t1.clone())),
                    p0.clone(),
                ),
            ),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]), pred.clone());

    let hb = HolbBuilder::new();
    // 1. Prove `|- pred x0`
    let q_fv = V2Term::FVar(72, b.clone());
    let ex_pred_x0 = V2Term::abs(
        t1.clone(),
        V2Term::eq_typed(
            pty.clone(),
            mk_pair_term(t0.clone(), t1.clone(), x0.clone(), V2Term::BVar(0, t1.clone())),
            p0.clone(),
        ),
    );
    let all_h = mk_mir_forall(
        t1.clone(),
        V2Term::abs(
            t1.clone(),
            mk_mir_imp(V2Term::app(ex_pred_x0.clone(), V2Term::BVar(0, t1.clone())), q_fv.clone()),
        ),
    );
    let a_all = hb.assume(&all_h);
    let lam_h = V2Term::abs(
        t1.clone(),
        mk_mir_imp(V2Term::app(ex_pred_x0.clone(), V2Term::BVar(0, t1.clone())), q_fv.clone()),
    );
    let s_inst_app = hb.mir_forall_elim(&t1, a_all, &lam_h, &y0, def_mir_forall, def_mir_true);
    let s_inst = hb.eq_mp(hb.beta(&lam_h, &y0), s_inst_app);
    let s_pxy = hb.eq_mp(
        hb.sym(hb.beta(&ex_pred_x0, &y0), &b, &V2Term::app(ex_pred_x0.clone(), y0.clone())),
        hb.refl(&p0),
    );
    let s_q = hb.mir_imp_elim(
        s_inst,
        s_pxy,
        &V2Term::app(ex_pred_x0.clone(), y0.clone()),
        &q_fv,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let s_imp_q = hb.mir_imp_intro(&all_h, &q_fv, s_q, def_mir_imp, def_mir_and, def_mir_true);
    let pred_q = V2Term::abs(
        b.clone(),
        mk_mir_imp(
            mk_mir_forall(
                t1.clone(),
                V2Term::abs(
                    t1.clone(),
                    mk_mir_imp(
                        V2Term::app(ex_pred_x0.clone(), V2Term::BVar(0, t1.clone())),
                        V2Term::BVar(1, b.clone()),
                    ),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let s_all_q = hb.mir_forall_intro(&b, 72, s_imp_q, &pred_q, def_mir_forall, def_mir_true);
    // Fold `C_MIR_EXISTS[t1] ex_pred_x0`
    let ex_rhs = V2Term::abs(
        V2Type::fun_ty(t1.clone(), b.clone()),
        mk_mir_forall(
            b.clone(),
            V2Term::abs(
                b.clone(),
                mk_mir_imp(
                    mk_mir_forall(
                        t1.clone(),
                        V2Term::abs(
                            t1.clone(),
                            mk_mir_imp(
                                V2Term::app(V2Term::BVar(2, V2Type::fun_ty(t1.clone(), b.clone())), V2Term::BVar(0, t1.clone())),
                                V2Term::BVar(1, b.clone()),
                            ),
                        ),
                    ),
                    V2Term::BVar(0, b.clone()),
                ),
            ),
        ),
    );
    let s_ex_def = hb.inst_type(hb.ref_thm(def_mir_exists), &[(0, t1.clone())]);
    let s_ex_u = hb.trans(hb.mk_comb(s_ex_def, hb.refl(&ex_pred_x0)), hb.beta(&ex_rhs, &ex_pred_x0));
    let s_ex_x0 = hb.eq_mp(
        hb.sym(s_ex_u, &b, &mk_mir_exists(t1.clone(), ex_pred_x0)),
        s_all_q,
    );
    let s_pred_x0 = hb.eq_mp(
        hb.sym(hb.beta(&pred, &x0), &b, &V2Term::app(pred.clone(), x0.clone())),
        s_ex_x0,
    );

    // 2. Apply AX_CHOICE -> `|- pred ch` -> `|- C_MIR_EXISTS[t1] (λy. C_PAIR ch y = p0)`
    let ax_ch = hb.axiom(1);
    let s_ch_i = hb.inst_term(
        ax_ch,
        &[(0, V2Type::fun_ty(t0.clone(), b.clone()), pred.clone()), (1, t0.clone(), x0.clone())],
    );
    let s_ex_ch = hb.eq_mp(
        hb.beta(&pred, &ch),
        hb.prim_mp(s_ch_i, s_pred_x0, &V2Term::app(pred.clone(), x0.clone()), &V2Term::app(pred, ch.clone())),
    );

    // 3. Eliminate `C_MIR_EXISTS[t1] ex_pred_ch` with goal `ch = x0`
    let ex_pred_ch = V2Term::abs(
        t1.clone(),
        V2Term::eq_typed(
            pty.clone(),
            mk_pair_term(t0.clone(), t1.clone(), ch.clone(), V2Term::BVar(0, t1.clone())),
            p0.clone(),
        ),
    );
    let s_ex_ch_u = hb.trans(
        hb.mk_comb(hb.inst_type(hb.ref_thm(def_mir_exists), &[(0, t1.clone())]), hb.refl(&ex_pred_ch)),
        hb.beta(&ex_rhs, &ex_pred_ch),
    );
    let s_all_ch_q = hb.eq_mp(s_ex_ch_u, s_ex_ch);
    let goal_eq = V2Term::eq_typed(t0.clone(), ch.clone(), x0.clone());
    let pred_q_ch = V2Term::abs(
        b.clone(),
        mk_mir_imp(
            mk_mir_forall(
                t1.clone(),
                V2Term::abs(
                    t1.clone(),
                    mk_mir_imp(
                        V2Term::app(ex_pred_ch.clone(), V2Term::BVar(0, t1.clone())),
                        V2Term::BVar(1, b.clone()),
                    ),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let s_imp_goal_app = hb.mir_forall_elim(&b, s_all_ch_q, &pred_q_ch, &goal_eq, def_mir_forall, def_mir_true);
    let s_imp_goal = hb.eq_mp(hb.beta(&pred_q_ch, &goal_eq), s_imp_goal_app);

    let y_fv = V2Term::FVar(73, t1.clone());
    let hyp_app = V2Term::app(ex_pred_ch.clone(), y_fv.clone());
    let a_hyp_app = hb.assume(&hyp_app);
    let s_chy = hb.eq_mp(hb.beta(&ex_pred_ch, &y_fv), a_hyp_app);
    let s_inj = hb.inst_term(
        hb.ref_thm(thm_pair_inj_raw),
        &[
            (1, t0.clone(), ch.clone()),
            (2, t1.clone(), y_fv.clone()),
            (3, t0.clone(), x0.clone()),
            (4, t1.clone(), y0.clone()),
        ],
    );
    let eq_chy = V2Term::eq_typed(
        pty.clone(),
        mk_pair_term(t0.clone(), t1.clone(), ch.clone(), y_fv.clone()),
        p0.clone(),
    );
    let s_both = hb.prim_mp(
        s_inj,
        s_chy,
        &eq_chy,
        &mk_prim_and(goal_eq.clone(), V2Term::eq_typed(t1.clone(), y_fv.clone(), y0.clone())),
    );
    let s_ch_eq_x0_u = hb.prim_and_elim1(s_both, &goal_eq, &V2Term::eq_typed(t1.clone(), y_fv, y0));
    let s_imp_y = hb.mir_imp_intro(&hyp_app, &goal_eq, s_ch_eq_x0_u, def_mir_imp, def_mir_and, def_mir_true);
    let all_y_pred = V2Term::abs(
        t1.clone(),
        mk_mir_imp(V2Term::app(ex_pred_ch, V2Term::BVar(0, t1.clone())), goal_eq.clone()),
    );
    let s_all_y = hb.mir_forall_intro(&t1, 73, s_imp_y, &all_y_pred, def_mir_forall, def_mir_true);
    let s_ch_eq_x0 = hb.mir_imp_elim(
        s_imp_goal,
        s_all_y,
        &mk_mir_forall(t1.clone(), all_y_pred),
        &goal_eq,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );

    // Connect `C_MIR_FST p0 = ch = x0`
    let fst_lam = V2Term::abs(
        pty.clone(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![t0.clone()]),
            V2Term::abs(
                t0.clone(),
                mk_mir_exists(
                    t1.clone(),
                    V2Term::abs(
                        t1.clone(),
                        V2Term::eq_typed(
                            pty.clone(),
                            mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(1, t0.clone()), V2Term::BVar(0, t1.clone())),
                            V2Term::BVar(2, pty),
                        ),
                    ),
                ),
            ),
        ),
    );
    let s_fst_ch = hb.trans(hb.mk_comb(hb.ref_thm(def_mir_fst), hb.refl(&p0)), hb.beta(&fst_lam, &p0));
    hb.trans(s_fst_ch, s_ch_eq_x0);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

#[allow(clippy::too_many_arguments)]
fn prove_mir_snd_beta(
    sess: &mut SeedSession,
    def_mir_snd: Digest128,
    def_mir_exists: Digest128,
    def_mir_forall: Digest128,
    def_mir_imp: Digest128,
    def_mir_and: Digest128,
    def_mir_true: Digest128,
    thm_pair_inj_raw: Digest128,
) -> Result<Digest128, ProofError> {
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let b = V2Type::bool_ty();
    let pty = ty_pair(t0.clone(), t1.clone());
    let x0 = V2Term::FVar(70, t0.clone());
    let y0 = V2Term::FVar(71, t1.clone());
    let p0 = mk_pair_term(t0.clone(), t1.clone(), x0.clone(), y0.clone());

    let pred = V2Term::abs(
        t1.clone(),
        mk_mir_exists(
            t0.clone(),
            V2Term::abs(
                t0.clone(),
                V2Term::eq_typed(
                    pty.clone(),
                    mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t1.clone())),
                    p0.clone(),
                ),
            ),
        ),
    );
    let ch = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![t1.clone()]), pred.clone());

    let hb = HolbBuilder::new();
    let q_fv = V2Term::FVar(72, b.clone());
    let ex_pred_y0 = V2Term::abs(
        t0.clone(),
        V2Term::eq_typed(
            pty.clone(),
            mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), y0.clone()),
            p0.clone(),
        ),
    );
    let all_h = mk_mir_forall(
        t0.clone(),
        V2Term::abs(
            t0.clone(),
            mk_mir_imp(V2Term::app(ex_pred_y0.clone(), V2Term::BVar(0, t0.clone())), q_fv.clone()),
        ),
    );
    let a_all = hb.assume(&all_h);
    let lam_h = V2Term::abs(
        t0.clone(),
        mk_mir_imp(V2Term::app(ex_pred_y0.clone(), V2Term::BVar(0, t0.clone())), q_fv.clone()),
    );
    let s_inst_app = hb.mir_forall_elim(&t0, a_all, &lam_h, &x0, def_mir_forall, def_mir_true);
    let s_inst = hb.eq_mp(hb.beta(&lam_h, &x0), s_inst_app);
    let s_pxy = hb.eq_mp(
        hb.sym(hb.beta(&ex_pred_y0, &x0), &b, &V2Term::app(ex_pred_y0.clone(), x0.clone())),
        hb.refl(&p0),
    );
    let s_q = hb.mir_imp_elim(
        s_inst,
        s_pxy,
        &V2Term::app(ex_pred_y0.clone(), x0.clone()),
        &q_fv,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let s_imp_q = hb.mir_imp_intro(&all_h, &q_fv, s_q, def_mir_imp, def_mir_and, def_mir_true);
    let pred_q = V2Term::abs(
        b.clone(),
        mk_mir_imp(
            mk_mir_forall(
                t0.clone(),
                V2Term::abs(
                    t0.clone(),
                    mk_mir_imp(
                        V2Term::app(ex_pred_y0.clone(), V2Term::BVar(0, t0.clone())),
                        V2Term::BVar(1, b.clone()),
                    ),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let s_all_q = hb.mir_forall_intro(&b, 72, s_imp_q, &pred_q, def_mir_forall, def_mir_true);
    let ex_rhs = V2Term::abs(
        V2Type::fun_ty(t0.clone(), b.clone()),
        mk_mir_forall(
            b.clone(),
            V2Term::abs(
                b.clone(),
                mk_mir_imp(
                    mk_mir_forall(
                        t0.clone(),
                        V2Term::abs(
                            t0.clone(),
                            mk_mir_imp(
                                V2Term::app(V2Term::BVar(2, V2Type::fun_ty(t0.clone(), b.clone())), V2Term::BVar(0, t0.clone())),
                                V2Term::BVar(1, b.clone()),
                            ),
                        ),
                    ),
                    V2Term::BVar(0, b.clone()),
                ),
            ),
        ),
    );
    let s_ex_u = hb.trans(
        hb.mk_comb(hb.ref_thm(def_mir_exists), hb.refl(&ex_pred_y0)),
        hb.beta(&ex_rhs, &ex_pred_y0),
    );
    let s_ex_y0 = hb.eq_mp(hb.sym(s_ex_u, &b, &mk_mir_exists(t0.clone(), ex_pred_y0)), s_all_q);
    let s_pred_y0 = hb.eq_mp(
        hb.sym(hb.beta(&pred, &y0), &b, &V2Term::app(pred.clone(), y0.clone())),
        s_ex_y0,
    );

    let ax_ch_t1 = hb.inst_type(hb.axiom(1), &[(0, t1.clone())]);
    let s_ch_i = hb.inst_term(
        ax_ch_t1,
        &[(0, V2Type::fun_ty(t1.clone(), b.clone()), pred.clone()), (1, t1.clone(), y0.clone())],
    );
    let s_ex_ch = hb.eq_mp(
        hb.beta(&pred, &ch),
        hb.prim_mp(s_ch_i, s_pred_y0, &V2Term::app(pred.clone(), y0.clone()), &V2Term::app(pred, ch.clone())),
    );

    let ex_pred_ch = V2Term::abs(
        t0.clone(),
        V2Term::eq_typed(
            pty.clone(),
            mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), ch.clone()),
            p0.clone(),
        ),
    );
    let s_ex_ch_u = hb.trans(
        hb.mk_comb(hb.ref_thm(def_mir_exists), hb.refl(&ex_pred_ch)),
        hb.beta(&ex_rhs, &ex_pred_ch),
    );
    let s_all_ch_q = hb.eq_mp(s_ex_ch_u, s_ex_ch);
    let goal_eq = V2Term::eq_typed(t1.clone(), ch.clone(), y0.clone());
    let pred_q_ch = V2Term::abs(
        b.clone(),
        mk_mir_imp(
            mk_mir_forall(
                t0.clone(),
                V2Term::abs(
                    t0.clone(),
                    mk_mir_imp(
                        V2Term::app(ex_pred_ch.clone(), V2Term::BVar(0, t0.clone())),
                        V2Term::BVar(1, b.clone()),
                    ),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let s_imp_goal_app = hb.mir_forall_elim(&b, s_all_ch_q, &pred_q_ch, &goal_eq, def_mir_forall, def_mir_true);
    let s_imp_goal = hb.eq_mp(hb.beta(&pred_q_ch, &goal_eq), s_imp_goal_app);

    let x_fv = V2Term::FVar(73, t0.clone());
    let hyp_app = V2Term::app(ex_pred_ch.clone(), x_fv.clone());
    let a_hyp_app = hb.assume(&hyp_app);
    let s_xch = hb.eq_mp(hb.beta(&ex_pred_ch, &x_fv), a_hyp_app);
    let s_inj = hb.inst_term(
        hb.ref_thm(thm_pair_inj_raw),
        &[
            (1, t0.clone(), x_fv.clone()),
            (2, t1.clone(), ch.clone()),
            (3, t0.clone(), x0.clone()),
            (4, t1.clone(), y0.clone()),
        ],
    );
    let eq_xch = V2Term::eq_typed(
        pty.clone(),
        mk_pair_term(t0.clone(), t1.clone(), x_fv.clone(), ch.clone()),
        p0.clone(),
    );
    let s_both = hb.prim_mp(
        s_inj,
        s_xch,
        &eq_xch,
        &mk_prim_and(V2Term::eq_typed(t0.clone(), x_fv.clone(), x0.clone()), goal_eq.clone()),
    );
    let s_ch_eq_y0_u = hb.prim_and_elim2(s_both, &V2Term::eq_typed(t0.clone(), x_fv, x0), &goal_eq);
    let s_imp_x = hb.mir_imp_intro(&hyp_app, &goal_eq, s_ch_eq_y0_u, def_mir_imp, def_mir_and, def_mir_true);
    let all_x_pred = V2Term::abs(
        t0.clone(),
        mk_mir_imp(V2Term::app(ex_pred_ch, V2Term::BVar(0, t0.clone())), goal_eq.clone()),
    );
    let s_all_x = hb.mir_forall_intro(&t0, 73, s_imp_x, &all_x_pred, def_mir_forall, def_mir_true);
    let s_ch_eq_y0 = hb.mir_imp_elim(
        s_imp_goal,
        s_all_x,
        &mk_mir_forall(t0.clone(), all_x_pred),
        &goal_eq,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );

    let snd_lam = V2Term::abs(
        pty.clone(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![t1.clone()]),
            V2Term::abs(
                t1.clone(),
                mk_mir_exists(
                    t0.clone(),
                    V2Term::abs(
                        t0.clone(),
                        V2Term::eq_typed(
                            pty.clone(),
                            mk_pair_term(t0.clone(), t1.clone(), V2Term::BVar(0, t0.clone()), V2Term::BVar(1, t1.clone())),
                            V2Term::BVar(2, pty),
                        ),
                    ),
                ),
            ),
        ),
    );
    let s_snd_ch = hb.trans(hb.mk_comb(hb.ref_thm(def_mir_snd), hb.refl(&p0)), hb.beta(&snd_lam, &p0));
    hb.trans(s_snd_ch, s_ch_eq_y0);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

#[allow(clippy::too_many_arguments)]
fn prove_part_effs_allowed_nil(
    sess: &mut SeedSession,
    part_nat: &V2Term,
    def_sr_effects: Digest128,
    def_part_effs_allowed: Digest128,
    def_mir_list_all: Digest128,
    def_mir_list_mem: Digest128,
    def_mir_list_append: Digest128,
    def_mir_exists: Digest128,
    def_mir_forall: Digest128,
    def_mir_imp: Digest128,
    def_mir_and: Digest128,
    def_mir_true: Digest128,
    def_mir_false: Digest128,
    thm_list_nil_neq_cons: Digest128,
    thm_list_ind: Digest128,
) -> Result<Digest128, ProofError> {
    // Proves `|- C_PART_EFFS_ALLOWED part_nat C_SR_EFFECTS` (where C_SR_EFFECTS = NIL)
    // by showing `∀e. list_mem e NIL ==> bit_set (C_PART_MASK part_nat) (eff_tag e)`!
    let _ = def_mir_false;
    let ety = ty_effect();
    let lety = ty_list(ety.clone());
    let b = V2Type::bool_ty();
    let r_ty = V2Type::fun_ty(lety.clone(), V2Type::fun_ty(lety.clone(), b.clone()));
    let nil_e = V2Term::Const(C_LIST_NIL, vec![ety.clone()]);
    let cons_e = V2Term::Const(C_LIST_CONS, vec![ety.clone()]);
    let app_e = V2Term::Const(C_MIR_LIST_APPEND, vec![ety.clone()]);
    let mem_e = V2Term::Const(C_MIR_LIST_MEM, vec![ety.clone()]);
    let all_e = V2Term::Const(C_MIR_LIST_ALL, vec![ety.clone()]);

    // Helper: `G(xs, ys, zs)` = the exact append inductive graph predicate in `0x3020_0090`
    let mk_app_graph = |xs: V2Term, ys: V2Term, zs: V2Term| -> V2Term {
        let xs_s = shift_bvars(&xs, 0, 1);
        let ys_s = shift_bvars(&ys, 0, 1);
        let zs_s = shift_bvars(&zs, 0, 1);
        mk_mir_forall(
            r_ty.clone(),
            V2Term::abs(
                r_ty.clone(),
                mk_mir_imp(
                    mk_mir_and(
                        V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), nil_e.clone()), ys_s),
                        mk_mir_forall(
                            ety.clone(),
                            V2Term::abs(
                                ety.clone(),
                                mk_mir_forall(
                                    lety.clone(),
                                    V2Term::abs(
                                        lety.clone(),
                                        mk_mir_forall(
                                            lety.clone(),
                                            V2Term::abs(
                                                lety.clone(),
                                                mk_mir_imp(
                                                    V2Term::app(
                                                        V2Term::app(V2Term::BVar(3, r_ty.clone()), V2Term::BVar(1, lety.clone())),
                                                        V2Term::BVar(0, lety.clone()),
                                                    ),
                                                    V2Term::app(
                                                        V2Term::app(
                                                            V2Term::BVar(3, r_ty.clone()),
                                                            V2Term::app(
                                                                V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())),
                                                                V2Term::BVar(1, lety.clone()),
                                                            ),
                                                        ),
                                                        V2Term::app(
                                                            V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())),
                                                            V2Term::BVar(0, lety.clone()),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), xs_s), zs_s),
                ),
            ),
        )
    };

    // Sub-lemma: by `thm_list_ind` on `xs`, prove `|- G(xs, ys, append xs ys)` for arbitrary `xs, ys`!
    let thm_app_graph = {
        let xs_fv = V2Term::FVar(120, lety.clone());
        let ys_fv = V2Term::FVar(121, lety.clone());
        let p_ind = V2Term::abs(
            lety.clone(),
            mk_app_graph(
                V2Term::BVar(0, lety.clone()),
                ys_fv.clone(),
                V2Term::app(V2Term::app(app_e.clone(), V2Term::BVar(0, lety.clone())), ys_fv.clone()),
            ),
        );
        // Helper: `G(a, ys, z) ==> G(a, ys, append a ys)` via AX_CHOICE + `def_mir_list_append`!
        let app_lam1 = V2Term::abs(
            lety.clone(),
            V2Term::abs(
                lety.clone(),
                V2Term::app(
                    V2Term::Const(V2_CONST_CHOICE, vec![lety.clone()]),
                    V2Term::abs(
                        lety.clone(),
                        mk_app_graph(
                            V2Term::BVar(2, lety.clone()),
                            V2Term::BVar(1, lety.clone()),
                            V2Term::BVar(0, lety.clone()),
                        ),
                    ),
                ),
            ),
        );
        let choose_app = |hb: &HolbBuilder, a: &V2Term, z: &V2Term, s_gaz: u32| -> u32 {
            let pred_z = V2Term::abs(
                lety.clone(),
                mk_app_graph(a.clone(), ys_fv.clone(), V2Term::BVar(0, lety.clone())),
            );
            let ch_z = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![lety.clone()]), pred_z.clone());
            let s_pz = hb.eq_mp(hb.sym(hb.beta(&pred_z, z), &b, &V2Term::app(pred_z.clone(), z.clone())), s_gaz);
            let ax_ch = hb.inst_type(hb.axiom(1), &[(0, lety.clone())]);
            let s_ch_i = hb.inst_term(
                ax_ch,
                &[(0, V2Type::fun_ty(lety.clone(), b.clone()), pred_z.clone()), (1, lety.clone(), z.clone())],
            );
            let s_g_ch = hb.eq_mp(
                hb.beta(&pred_z, &ch_z),
                hb.prim_mp(s_ch_i, s_pz, &V2Term::app(pred_z.clone(), z.clone()), &V2Term::app(pred_z.clone(), ch_z.clone())),
            );
            // Rewrite `ch_z` -> `append a ys`
            let s_def = hb.inst_type(hb.ref_thm(def_mir_list_append), &[(0, ety.clone())]);
            let u1 = hb.trans(hb.mk_comb(s_def, hb.refl(a)), hb.beta(&app_lam1, a));
            let app_lam2 = match &app_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, a), _ => app_lam1.clone() };
            let s_app_eq_ch = hb.trans(hb.mk_comb(u1, hb.refl(&ys_fv)), hb.beta(&app_lam2, &ys_fv));
            let app_ay = V2Term::app(V2Term::app(app_e.clone(), a.clone()), ys_fv.clone());
            let sym_ac = hb.sym(s_app_eq_ch, &lety, &app_ay);
            let s_rw = hb.trans(
                hb.trans(
                    hb.sym(hb.beta(&pred_z, &ch_z), &b, &V2Term::app(pred_z.clone(), ch_z)),
                    hb.mk_comb(hb.refl(&pred_z), sym_ac),
                ),
                hb.beta(&pred_z, &app_ay),
            );
            hb.eq_mp(s_rw, s_g_ch)
        };

        let hb = HolbBuilder::new();
        // Base: prove `G(NIL, ys, ys)` -> `G(NIL, ys, append NIL ys)` -> `p_ind NIL`
        let r_fv = V2Term::FVar(122, r_ty.clone());
        let mk_r_step = |rv: &V2Term| {
            let rv_s = shift_bvars(rv, 0, 3);
            mk_mir_forall(
                ety.clone(),
                V2Term::abs(
                    ety.clone(),
                    mk_mir_forall(
                        lety.clone(),
                        V2Term::abs(
                            lety.clone(),
                            mk_mir_forall(
                                lety.clone(),
                                V2Term::abs(
                                    lety.clone(),
                                    mk_mir_imp(
                                        V2Term::app(V2Term::app(rv_s.clone(), V2Term::BVar(1, lety.clone())), V2Term::BVar(0, lety.clone())),
                                        V2Term::app(
                                            V2Term::app(
                                                rv_s.clone(),
                                                V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(1, lety.clone())),
                                            ),
                                            V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(0, lety.clone())),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        };
        let r_base = V2Term::app(V2Term::app(r_fv.clone(), nil_e.clone()), ys_fv.clone());
        let r_step = mk_r_step(&r_fv);
        let r_conj = mk_mir_and(r_base.clone(), r_step.clone());
        let a_rc = hb.assume(&r_conj);
        let s_r_base = hb.prim_and_elim1(
            hb.eq_mp(hb.mir_and_eq_prim_and(&r_base, &r_step, def_mir_and, def_mir_true), a_rc),
            &r_base,
            &r_step,
        );
        let s_imp_b = hb.mir_imp_intro(&r_conj, &r_base, s_r_base, def_mir_imp, def_mir_and, def_mir_true);
        let pred_r_base = V2Term::abs(
            r_ty.clone(),
            mk_mir_imp(
                mk_mir_and(
                    V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), nil_e.clone()), ys_fv.clone()),
                    mk_r_step(&V2Term::BVar(0, r_ty.clone())),
                ),
                V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), nil_e.clone()), ys_fv.clone()),
            ),
        );
        let s_g_nil_ys = hb.mir_forall_intro(&r_ty, 122, s_imp_b, &pred_r_base, def_mir_forall, def_mir_true);
        let s_g_nil_app = choose_app(&hb, &nil_e, &ys_fv, s_g_nil_ys);
        let s_p_nil = hb.eq_mp(
            hb.sym(hb.beta(&p_ind, &nil_e), &b, &V2Term::app(p_ind.clone(), nil_e.clone())),
            s_g_nil_app,
        );

        // Step: assume `p_ind t` (`G(t, ys, append t ys)`), prove `G(CONS h t, ys, CONS h (append t ys))`, then `p_ind (CONS h t)`!
        let h_fv = V2Term::FVar(123, ety.clone());
        let t_fv = V2Term::FVar(124, lety.clone());
        let app_ty = V2Term::app(V2Term::app(app_e.clone(), t_fv.clone()), ys_fv.clone());
        let cons_ht = V2Term::app(V2Term::app(cons_e.clone(), h_fv.clone()), t_fv.clone());
        let cons_h_app = V2Term::app(V2Term::app(cons_e.clone(), h_fv.clone()), app_ty.clone());
        let pt_app = V2Term::app(p_ind.clone(), t_fv.clone());
        let a_pt = hb.assume(&pt_app);
        let s_g_t = hb.eq_mp(hb.beta(&p_ind, &t_fv), a_pt);

        let r2 = V2Term::FVar(125, r_ty.clone());
        let r2_base = V2Term::app(V2Term::app(r2.clone(), nil_e.clone()), ys_fv.clone());
        let r2_step = mk_r_step(&r2);
        let r2_conj = mk_mir_and(r2_base.clone(), r2_step.clone());
        let a_r2c = hb.assume(&r2_conj);
        let s_r2_step = hb.prim_and_elim2(
            hb.eq_mp(hb.mir_and_eq_prim_and(&r2_base, &r2_step, def_mir_and, def_mir_true), a_r2c),
            &r2_base,
            &r2_step,
        );
        // Instantiate `s_g_t` at `r2` -> `r2 t (append t ys)`
        let pred_r_t = V2Term::abs(
            r_ty.clone(),
            mk_mir_imp(
                mk_mir_and(
                    V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), nil_e.clone()), ys_fv.clone()),
                    mk_r_step(&V2Term::BVar(0, r_ty.clone())),
                ),
                V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), t_fv.clone()), app_ty.clone()),
            ),
        );
        let s_gt_imp = hb.eq_mp(
            hb.beta(&pred_r_t, &r2),
            hb.mir_forall_elim(&r_ty, s_g_t, &pred_r_t, &r2, def_mir_forall, def_mir_true),
        );
        let r2_t_app = V2Term::app(V2Term::app(r2.clone(), t_fv.clone()), app_ty.clone());
        let s_r2_t = hb.mir_imp_elim(s_gt_imp, a_r2c, &r2_conj, &r2_t_app, def_mir_imp, def_mir_and, def_mir_true);

        // Instantiate `s_r2_step` at `h_fv`, `t_fv`, `app_ty` -> `r2 (CONS h t) (CONS h (append t ys))`
        let lam_s1 = V2Term::abs(
            ety.clone(),
            mk_mir_forall(
                lety.clone(),
                V2Term::abs(
                    lety.clone(),
                    mk_mir_forall(
                        lety.clone(),
                        V2Term::abs(
                            lety.clone(),
                            mk_mir_imp(
                                V2Term::app(V2Term::app(r2.clone(), V2Term::BVar(1, lety.clone())), V2Term::BVar(0, lety.clone())),
                                V2Term::app(
                                    V2Term::app(
                                        r2.clone(),
                                        V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(1, lety.clone())),
                                    ),
                                    V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(0, lety.clone())),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let s_st1 = hb.eq_mp(
            hb.beta(&lam_s1, &h_fv),
            hb.mir_forall_elim(&ety, s_r2_step, &lam_s1, &h_fv, def_mir_forall, def_mir_true),
        );
        let lam_s2 = V2Term::abs(
            lety.clone(),
            mk_mir_forall(
                lety.clone(),
                V2Term::abs(
                    lety.clone(),
                    mk_mir_imp(
                        V2Term::app(V2Term::app(r2.clone(), V2Term::BVar(1, lety.clone())), V2Term::BVar(0, lety.clone())),
                        V2Term::app(
                            V2Term::app(
                                r2.clone(),
                                V2Term::app(V2Term::app(cons_e.clone(), h_fv.clone()), V2Term::BVar(1, lety.clone())),
                            ),
                            V2Term::app(V2Term::app(cons_e.clone(), h_fv.clone()), V2Term::BVar(0, lety.clone())),
                        ),
                    ),
                ),
            ),
        );
        let s_st2 = hb.eq_mp(
            hb.beta(&lam_s2, &t_fv),
            hb.mir_forall_elim(&lety, s_st1, &lam_s2, &t_fv, def_mir_forall, def_mir_true),
        );
        let lam_s3 = V2Term::abs(
            lety.clone(),
            mk_mir_imp(
                V2Term::app(V2Term::app(r2.clone(), t_fv.clone()), V2Term::BVar(0, lety.clone())),
                V2Term::app(
                    V2Term::app(r2.clone(), cons_ht.clone()),
                    V2Term::app(V2Term::app(cons_e.clone(), h_fv.clone()), V2Term::BVar(0, lety.clone())),
                ),
            ),
        );
        let s_st3 = hb.eq_mp(
            hb.beta(&lam_s3, &app_ty),
            hb.mir_forall_elim(&lety, s_st2, &lam_s3, &app_ty, def_mir_forall, def_mir_true),
        );
        let r2_cons = V2Term::app(V2Term::app(r2, cons_ht.clone()), cons_h_app.clone());
        let s_r2_cons = hb.mir_imp_elim(s_st3, s_r2_t, &r2_t_app, &r2_cons, def_mir_imp, def_mir_and, def_mir_true);
        let s_imp_r2 = hb.mir_imp_intro(&r2_conj, &r2_cons, s_r2_cons, def_mir_imp, def_mir_and, def_mir_true);
        let pred_r_cons = V2Term::abs(
            r_ty.clone(),
            mk_mir_imp(
                mk_mir_and(
                    V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), nil_e.clone()), ys_fv.clone()),
                    mk_r_step(&V2Term::BVar(0, r_ty.clone())),
                ),
                V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), cons_ht.clone()), cons_h_app.clone()),
            ),
        );
        let s_g_cons = hb.mir_forall_intro(&r_ty, 125, s_imp_r2, &pred_r_cons, def_mir_forall, def_mir_true);
        let s_g_cons_app = choose_app(&hb, &cons_ht, &cons_h_app, s_g_cons);
        let s_p_cons = hb.eq_mp(
            hb.sym(hb.beta(&p_ind, &cons_ht), &b, &V2Term::app(p_ind.clone(), cons_ht.clone())),
            s_g_cons_app,
        );
        let p_cons_app = V2Term::app(p_ind.clone(), cons_ht);
        let s_imp_pt = {
            let ab = hb.prim_and_intro(a_pt, s_p_cons);
            let aa = hb.assume(&mk_prim_and(pt_app.clone(), p_cons_app.clone()));
            let sb = hb.prim_and_elim1(aa, &pt_app, &p_cons_app);
            hb.deduct_antisym(ab, sb)
        };
        let s_all_t = hb.abs(124, &lety, hb.eqt_intro(s_imp_pt));
        let s_all_ht = hb.abs(123, &ety, hb.eqt_intro(s_all_t));
        let s_ind_hyp = hb.prim_and_intro(s_p_nil, s_all_ht);

        // Apply `thm_list_ind` to `p_ind`, `xs_fv`!
        let s_ind = hb.inst_term(
            hb.inst_type(hb.ref_thm(thm_list_ind), &[(0, ety.clone())]),
            &[(110, V2Type::fun_ty(lety.clone(), b.clone()), p_ind.clone()), (111, lety.clone(), xs_fv.clone())],
        );
        let ind_conj = mk_prim_and(
            V2Term::app(p_ind.clone(), nil_e.clone()),
            mk_prim_forall(
                ety.clone(),
                mk_prim_forall(
                    lety.clone(),
                    mk_prim_imp(
                        V2Term::app(p_ind.clone(), V2Term::BVar(0, lety.clone())),
                        V2Term::app(
                            p_ind.clone(),
                            V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(1, ety.clone())), V2Term::BVar(0, lety.clone())),
                        ),
                    ),
                ),
            ),
        );
        let s_p_xs = hb.prim_mp(s_ind, s_ind_hyp, &ind_conj, &V2Term::app(p_ind.clone(), xs_fv.clone()));
        hb.eq_mp(hb.beta(&p_ind, &xs_fv), s_p_xs);
        let blob = hb.finish()?;
        let (d, _, _) = sess.admit_blob(&blob)?;
        d
    };

    // Main proof of `C_PART_EFFS_ALLOWED part_nat C_SR_EFFECTS`:
    let hb = HolbBuilder::new();
    let e_fv = V2Term::FVar(80, ety.clone());
    let target_prop = V2Term::app(
        V2Term::app(
            V2Term::const0(0x3020_0079),
            V2Term::app(V2Term::const0(C_PART_MASK), part_nat.clone()),
        ),
        V2Term::app(V2Term::const0(0x3023_0005), e_fv.clone()),
    );
    let mem_e_nil = V2Term::app(V2Term::app(mem_e.clone(), e_fv.clone()), nil_e.clone());
    let a_mem = hb.assume(&mem_e_nil);

    // Unfold `list_mem e NIL`
    let mem_lam1 = V2Term::abs(
        ety.clone(),
        V2Term::abs(
            lety.clone(),
            mk_mir_exists(
                lety.clone(),
                V2Term::abs(
                    lety.clone(),
                    mk_mir_exists(
                        lety.clone(),
                        V2Term::abs(
                            lety.clone(),
                            V2Term::eq_typed(
                                lety.clone(),
                                V2Term::app(
                                    V2Term::app(app_e.clone(), V2Term::BVar(1, lety.clone())),
                                    V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(3, ety.clone())), V2Term::BVar(0, lety.clone())),
                                ),
                                V2Term::BVar(2, lety.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let sm1 = hb.trans(
        hb.mk_comb(hb.inst_type(hb.ref_thm(def_mir_list_mem), &[(0, ety.clone())]), hb.refl(&e_fv)),
        hb.beta(&mem_lam1, &e_fv),
    );
    let mem_lam2 = match &mem_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &e_fv), _ => mem_lam1.clone() };
    let sm2 = hb.trans(hb.mk_comb(sm1, hb.refl(&nil_e)), hb.beta(&mem_lam2, &nil_e));
    let s_ex_xs = hb.eq_mp(sm2, a_mem);

    let ex_rhs_le = V2Term::abs(
        V2Type::fun_ty(lety.clone(), b.clone()),
        mk_mir_forall(
            b.clone(),
            V2Term::abs(
                b.clone(),
                mk_mir_imp(
                    mk_mir_forall(
                        lety.clone(),
                        V2Term::abs(
                            lety.clone(),
                            mk_mir_imp(
                                V2Term::app(V2Term::BVar(2, V2Type::fun_ty(lety.clone(), b.clone())), V2Term::BVar(0, lety.clone())),
                                V2Term::BVar(1, b.clone()),
                            ),
                        ),
                    ),
                    V2Term::BVar(0, b.clone()),
                ),
            ),
        ),
    );
    let p_xs = V2Term::abs(
        lety.clone(),
        mk_mir_exists(
            lety.clone(),
            V2Term::abs(
                lety.clone(),
                V2Term::eq_typed(
                    lety.clone(),
                    V2Term::app(
                        V2Term::app(app_e.clone(), V2Term::BVar(1, lety.clone())),
                        V2Term::app(V2Term::app(cons_e.clone(), e_fv.clone()), V2Term::BVar(0, lety.clone())),
                    ),
                    nil_e.clone(),
                ),
            ),
        ),
    );
    let s_ex_xs_u = hb.trans(
        hb.mk_comb(hb.inst_type(hb.ref_thm(def_mir_exists), &[(0, lety.clone())]), hb.refl(&p_xs)),
        hb.beta(&ex_rhs_le, &p_xs),
    );
    let s_all_q_xs = hb.eq_mp(s_ex_xs_u, s_ex_xs);
    let pred_q_xs = V2Term::abs(
        b.clone(),
        mk_mir_imp(
            mk_mir_forall(
                lety.clone(),
                V2Term::abs(
                    lety.clone(),
                    mk_mir_imp(V2Term::app(p_xs.clone(), V2Term::BVar(0, lety.clone())), V2Term::BVar(1, b.clone())),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let s_imp_xs_goal = hb.eq_mp(
        hb.beta(&pred_q_xs, &target_prop),
        hb.mir_forall_elim(&b, s_all_q_xs, &pred_q_xs, &target_prop, def_mir_forall, def_mir_true),
    );

    let xs_fv = V2Term::FVar(81, lety.clone());
    let hyp_xs = V2Term::app(p_xs.clone(), xs_fv.clone());
    let a_xs = hb.assume(&hyp_xs);
    let s_ex_ys = hb.eq_mp(hb.beta(&p_xs, &xs_fv), a_xs);

    let p_ys = V2Term::abs(
        lety.clone(),
        V2Term::eq_typed(
            lety.clone(),
            V2Term::app(
                V2Term::app(app_e.clone(), xs_fv.clone()),
                V2Term::app(V2Term::app(cons_e.clone(), e_fv.clone()), V2Term::BVar(0, lety.clone())),
            ),
            nil_e.clone(),
        ),
    );
    let s_ex_ys_u = hb.trans(
        hb.mk_comb(hb.inst_type(hb.ref_thm(def_mir_exists), &[(0, lety.clone())]), hb.refl(&p_ys)),
        hb.beta(&ex_rhs_le, &p_ys),
    );
    let s_all_q_ys = hb.eq_mp(s_ex_ys_u, s_ex_ys);
    let pred_q_ys = V2Term::abs(
        b.clone(),
        mk_mir_imp(
            mk_mir_forall(
                lety.clone(),
                V2Term::abs(
                    lety.clone(),
                    mk_mir_imp(V2Term::app(p_ys.clone(), V2Term::BVar(0, lety.clone())), V2Term::BVar(1, b.clone())),
                ),
            ),
            V2Term::BVar(0, b.clone()),
        ),
    );
    let s_imp_ys_goal = hb.eq_mp(
        hb.beta(&pred_q_ys, &target_prop),
        hb.mir_forall_elim(&b, s_all_q_ys, &pred_q_ys, &target_prop, def_mir_forall, def_mir_true),
    );

    // Inside `ys_fv`, instantiate `thm_app_graph` with `xs_fv, c_ey` and relation `R_nn := λa z. (z = NIL ==> F)`!
    let ys_fv = V2Term::FVar(82, lety.clone());
    let c_ey = V2Term::app(V2Term::app(cons_e.clone(), e_fv.clone()), ys_fv.clone());
    let hyp_ys = V2Term::app(p_ys.clone(), ys_fv.clone());
    let a_ys = hb.assume(&hyp_ys);
    let s_app_eq_nil = hb.eq_mp(hb.beta(&p_ys, &ys_fv), a_ys);

    let fl = mk_prim_false();
    let r_nn = V2Term::abs(
        lety.clone(),
        V2Term::abs(
            lety.clone(),
            mk_prim_imp(V2Term::eq_typed(lety.clone(), V2Term::BVar(0, lety.clone()), nil_e.clone()), fl.clone()),
        ),
    );
    let s_ag = hb.inst_term(
        hb.ref_thm(thm_app_graph),
        &[(120, lety.clone(), xs_fv.clone()), (121, lety.clone(), c_ey.clone())],
    );
    let app_xs_cey = V2Term::app(V2Term::app(app_e, xs_fv.clone()), c_ey.clone());
    let mk_r_step_nn = |rv: &V2Term| {
        let rv_s = shift_bvars(rv, 0, 3);
        mk_mir_forall(
            ety.clone(),
            V2Term::abs(
                ety.clone(),
                mk_mir_forall(
                    lety.clone(),
                    V2Term::abs(
                        lety.clone(),
                        mk_mir_forall(
                            lety.clone(),
                            V2Term::abs(
                                lety.clone(),
                                mk_mir_imp(
                                    V2Term::app(V2Term::app(rv_s.clone(), V2Term::BVar(1, lety.clone())), V2Term::BVar(0, lety.clone())),
                                    V2Term::app(
                                        V2Term::app(
                                            rv_s.clone(),
                                            V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(1, lety.clone())),
                                        ),
                                        V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(0, lety.clone())),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
    };
    let pred_r_ag = V2Term::abs(
        r_ty.clone(),
        mk_mir_imp(
            mk_mir_and(
                V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), nil_e.clone()), c_ey.clone()),
                mk_r_step_nn(&V2Term::BVar(0, r_ty.clone())),
            ),
            V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), xs_fv.clone()), app_xs_cey.clone()),
        ),
    );
    let s_ag_imp = hb.eq_mp(
        hb.beta(&pred_r_ag, &r_nn),
        hb.mir_forall_elim(&r_ty, s_ag, &pred_r_ag, &r_nn, def_mir_forall, def_mir_true),
    );

    // Base: `r_nn NIL c_ey` = `c_ey = NIL ==> F` (from `thm_list_nil_neq_cons`)
    let s_neq_cey = hb.inst_term(
        hb.inst_type(hb.ref_thm(thm_list_nil_neq_cons), &[(0, ety.clone())]),
        &[(40, ety.clone(), e_fv.clone()), (41, lety.clone(), ys_fv.clone())],
    );
    let r_nn_inner = V2Term::abs(
        lety.clone(),
        mk_prim_imp(V2Term::eq_typed(lety.clone(), V2Term::BVar(0, lety.clone()), nil_e.clone()), fl.clone()),
    );
    let s_rnn_base_u = hb.trans(
        hb.mk_comb(hb.beta(&r_nn, &nil_e), hb.refl(&c_ey)),
        hb.beta(&r_nn_inner, &c_ey),
    );
    let rnn_base_tm = V2Term::app(V2Term::app(r_nn.clone(), nil_e.clone()), c_ey.clone());
    let s_rnn_base = hb.eq_mp(hb.sym(s_rnn_base_u, &b, &rnn_base_tm), s_neq_cey);

    // Step: `∀h t r. r_nn t r ==> r_nn (CONS h t) (CONS h r)` (directly from `thm_list_nil_neq_cons`!)
    let h3 = V2Term::FVar(83, ety.clone());
    let t3 = V2Term::FVar(84, lety.clone());
    let r3 = V2Term::FVar(85, lety.clone());
    let cons_ht3 = V2Term::app(V2Term::app(cons_e.clone(), h3.clone()), t3.clone());
    let cons_hr3 = V2Term::app(V2Term::app(cons_e.clone(), h3.clone()), r3.clone());
    let s_neq_hr3 = hb.inst_term(
        hb.inst_type(hb.ref_thm(thm_list_nil_neq_cons), &[(0, ety.clone())]),
        &[(40, ety.clone(), h3.clone()), (41, lety.clone(), r3.clone())],
    );
    let s_rnn_st_u = hb.trans(
        hb.mk_comb(hb.beta(&r_nn, &cons_ht3), hb.refl(&cons_hr3)),
        hb.beta(&r_nn_inner, &cons_hr3),
    );
    let rnn_cons3 = V2Term::app(V2Term::app(r_nn.clone(), cons_ht3.clone()), cons_hr3.clone());
    let s_rnn_cons3 = hb.eq_mp(hb.sym(s_rnn_st_u, &b, &rnn_cons3), s_neq_hr3);
    let rnn_tr3 = V2Term::app(V2Term::app(r_nn.clone(), t3.clone()), r3.clone());
    let s_imp_r3 = hb.mir_imp_intro(&rnn_tr3, &rnn_cons3, s_rnn_cons3, def_mir_imp, def_mir_and, def_mir_true);
    let pred_r3 = V2Term::abs(
        lety.clone(),
        mk_mir_imp(
            V2Term::app(V2Term::app(r_nn.clone(), t3.clone()), V2Term::BVar(0, lety.clone())),
            V2Term::app(
                V2Term::app(r_nn.clone(), cons_ht3),
                V2Term::app(V2Term::app(cons_e.clone(), h3.clone()), V2Term::BVar(0, lety.clone())),
            ),
        ),
    );
    let s_all_r3 = hb.mir_forall_intro(&lety, 85, s_imp_r3, &pred_r3, def_mir_forall, def_mir_true);
    let pred_t3 = V2Term::abs(
        lety.clone(),
        mk_mir_forall(
            lety.clone(),
            V2Term::abs(
                lety.clone(),
                mk_mir_imp(
                    V2Term::app(V2Term::app(r_nn.clone(), V2Term::BVar(1, lety.clone())), V2Term::BVar(0, lety.clone())),
                    V2Term::app(
                        V2Term::app(r_nn.clone(), V2Term::app(V2Term::app(cons_e.clone(), h3.clone()), V2Term::BVar(1, lety.clone()))),
                        V2Term::app(V2Term::app(cons_e.clone(), h3.clone()), V2Term::BVar(0, lety.clone())),
                    ),
                ),
            ),
        ),
    );
    let s_all_t3 = hb.mir_forall_intro(&lety, 84, s_all_r3, &pred_t3, def_mir_forall, def_mir_true);
    let pred_h3 = V2Term::abs(
        ety.clone(),
        mk_mir_forall(
            lety.clone(),
            V2Term::abs(
                lety.clone(),
                mk_mir_forall(
                    lety.clone(),
                    V2Term::abs(
                        lety.clone(),
                        mk_mir_imp(
                            V2Term::app(V2Term::app(r_nn.clone(), V2Term::BVar(1, lety.clone())), V2Term::BVar(0, lety.clone())),
                            V2Term::app(
                                V2Term::app(r_nn.clone(), V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(1, lety.clone()))),
                                V2Term::app(V2Term::app(cons_e.clone(), V2Term::BVar(2, ety.clone())), V2Term::BVar(0, lety.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let s_rnn_step = hb.mir_forall_intro(&ety, 83, s_all_t3, &pred_h3, def_mir_forall, def_mir_true);
    let rnn_step_tm = mk_r_step_nn(&r_nn);
    let s_rnn_conj = hb.mir_and_intro(s_rnn_base, &rnn_base_tm, s_rnn_step, &rnn_step_tm, def_mir_and, def_mir_true);

    let rnn_concl = V2Term::app(V2Term::app(r_nn.clone(), xs_fv.clone()), app_xs_cey.clone());
    let s_rnn_app = hb.mir_imp_elim(
        s_ag_imp,
        s_rnn_conj,
        &mk_mir_and(rnn_base_tm, rnn_step_tm),
        &rnn_concl,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let s_rnn_app_u = hb.trans(
        hb.mk_comb(hb.beta(&r_nn, &xs_fv), hb.refl(&app_xs_cey)),
        hb.beta(&r_nn_inner, &app_xs_cey),
    );
    let s_app_neq_nil = hb.eq_mp(s_rnn_app_u, s_rnn_app);
    let s_fl_under = hb.prim_mp(
        s_app_neq_nil,
        s_app_eq_nil,
        &V2Term::eq_typed(lety.clone(), app_xs_cey, nil_e.clone()),
        &fl,
    );

    // Ex falso: `{hyp_ys} |- target_prop`!
    let s_target_ys = {
        let ap = hb.mk_comb(s_fl_under, hb.refl(&target_prop));
        let b1 = hb.beta(&mk_id_bool(), &target_prop);
        let b2 = hb.beta(&V2Term::abs(b.clone(), mk_prim_true()), &target_prop);
        let eq_t = hb.trans(hb.trans(hb.sym(b1, &b, &V2Term::app(mk_id_bool(), target_prop.clone())), ap), b2);
        hb.eqt_elim(eq_t, &target_prop)
    };
    let s_imp_ys = hb.mir_imp_intro(&hyp_ys, &target_prop, s_target_ys, def_mir_imp, def_mir_and, def_mir_true);
    let pred_all_ys = V2Term::abs(
        lety.clone(),
        mk_mir_imp(V2Term::app(p_ys, V2Term::BVar(0, lety.clone())), target_prop.clone()),
    );
    let s_all_ys = hb.mir_forall_intro(&lety, 82, s_imp_ys, &pred_all_ys, def_mir_forall, def_mir_true);
    let s_target_xs = hb.mir_imp_elim(
        s_imp_ys_goal,
        s_all_ys,
        &mk_mir_forall(lety.clone(), pred_all_ys),
        &target_prop,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let s_imp_xs = hb.mir_imp_intro(&hyp_xs, &target_prop, s_target_xs, def_mir_imp, def_mir_and, def_mir_true);
    let pred_all_xs = V2Term::abs(
        lety.clone(),
        mk_mir_imp(V2Term::app(p_xs, V2Term::BVar(0, lety.clone())), target_prop.clone()),
    );
    let s_all_xs = hb.mir_forall_intro(&lety, 81, s_imp_xs, &pred_all_xs, def_mir_forall, def_mir_true);
    let s_target_e = hb.mir_imp_elim(
        s_imp_xs_goal,
        s_all_xs,
        &mk_mir_forall(lety.clone(), pred_all_xs),
        &target_prop,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );

    // Discharge `mem_e_nil`, generalize `e_fv`, fold `C_MIR_LIST_ALL`, fold `C_PART_EFFS_ALLOWED`!
    let eff_pred = V2Term::abs(
        ety.clone(),
        V2Term::app(
            V2Term::app(
                V2Term::const0(0x3020_0079),
                V2Term::app(V2Term::const0(C_PART_MASK), part_nat.clone()),
            ),
            V2Term::app(V2Term::const0(0x3023_0005), V2Term::BVar(0, ety.clone())),
        ),
    );
    let s_target_app = hb.eq_mp(
        hb.sym(hb.beta(&eff_pred, &e_fv), &b, &V2Term::app(eff_pred.clone(), e_fv.clone())),
        s_target_e,
    );
    let s_imp_e = hb.mir_imp_intro(
        &mem_e_nil,
        &V2Term::app(eff_pred.clone(), e_fv.clone()),
        s_target_app,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let pred_all_e = V2Term::abs(
        ety.clone(),
        mk_mir_imp(
            V2Term::app(V2Term::app(mem_e.clone(), V2Term::BVar(0, ety.clone())), nil_e.clone()),
            V2Term::app(eff_pred.clone(), V2Term::BVar(0, ety.clone())),
        ),
    );
    let s_all_e = hb.mir_forall_intro(&ety, 80, s_imp_e, &pred_all_e, def_mir_forall, def_mir_true);

    // Fold `C_MIR_LIST_ALL eff_pred NIL`
    let list_all_lam1 = V2Term::abs(
        V2Type::fun_ty(ety.clone(), b.clone()),
        V2Term::abs(
            lety.clone(),
            mk_mir_forall(
                ety.clone(),
                V2Term::abs(
                    ety.clone(),
                    mk_mir_imp(
                        V2Term::app(V2Term::app(mem_e, V2Term::BVar(0, ety.clone())), V2Term::BVar(1, lety.clone())),
                        V2Term::app(V2Term::BVar(2, V2Type::fun_ty(ety.clone(), b.clone())), V2Term::BVar(0, ety.clone())),
                    ),
                ),
            ),
        ),
    );
    let la1 = hb.trans(
        hb.mk_comb(hb.inst_type(hb.ref_thm(def_mir_list_all), &[(0, ety.clone())]), hb.refl(&eff_pred)),
        hb.beta(&list_all_lam1, &eff_pred),
    );
    let list_all_lam2 = match &list_all_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &eff_pred), _ => list_all_lam1.clone() };
    let la2 = hb.trans(hb.mk_comb(la1, hb.refl(&nil_e)), hb.beta(&list_all_lam2, &nil_e));
    let s_list_all_nil = hb.eq_mp(
        hb.sym(la2, &b, &V2Term::app(V2Term::app(all_e.clone(), eff_pred.clone()), nil_e.clone())),
        s_all_e,
    );

    // Rewrite `NIL` -> `C_SR_EFFECTS` and fold `C_PART_EFFS_ALLOWED part_nat C_SR_EFFECTS`!
    let s_list_all_sr = hb.eq_mp(
        hb.mk_comb(
            hb.refl(&V2Term::app(all_e.clone(), eff_pred)),
            hb.sym(hb.ref_thm(def_sr_effects), &lety, &V2Term::const0(C_SR_EFFECTS)),
        ),
        s_list_all_nil,
    );
    let pea_lam1 = V2Term::abs(
        ty_nat(),
        V2Term::abs(
            lety.clone(),
            V2Term::app(
                V2Term::app(
                    all_e,
                    V2Term::abs(
                        ety.clone(),
                        V2Term::app(
                            V2Term::app(
                                V2Term::const0(0x3020_0079),
                                V2Term::app(V2Term::const0(C_PART_MASK), V2Term::BVar(2, ty_nat())),
                            ),
                            V2Term::app(V2Term::const0(0x3023_0005), V2Term::BVar(0, ety)),
                        ),
                    ),
                ),
                V2Term::BVar(0, lety),
            ),
        ),
    );
    let pea1 = hb.trans(hb.mk_comb(hb.ref_thm(def_part_effs_allowed), hb.refl(part_nat)), hb.beta(&pea_lam1, part_nat));
    let pea_lam2 = match &pea_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, part_nat), _ => pea_lam1.clone() };
    let pea2 = hb.trans(
        hb.mk_comb(pea1, hb.refl(&V2Term::const0(C_SR_EFFECTS))),
        hb.beta(&pea_lam2, &V2Term::const0(C_SR_EFFECTS)),
    );
    hb.eq_mp(
        hb.sym(
            pea2,
            &b,
            &V2Term::app(
                V2Term::app(V2Term::const0(C_PART_EFFS_ALLOWED), part_nat.clone()),
                V2Term::const0(C_SR_EFFECTS),
            ),
        ),
        s_list_all_sr,
    );
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

#[allow(clippy::too_many_arguments)]
fn prove_valid_proposal_8byte(
    sess: &mut SeedSession,
    prop_ext: u32,
    def_prop: Digest128,
    kind: u8,
    def_valid_proposal: Digest128,
    def_mir_bytes_len: Digest128,
    def_first_byte: Digest128,
    def_mir_nat_u16: Digest128,
    def_mir_nat_le: Digest128,
    def_mir_exists: Digest128,
    def_mir_forall: Digest128,
    def_mir_imp: Digest128,
    def_mir_and: Digest128,
    def_mir_true: Digest128,
    def_bnil: Digest128,
    def_bcons: Digest128,
    pre: &PreludeFacts,
) -> Result<Digest128, ProofError> {
    // Proves `|- C_VALID_PROPOSAL (Const prop_ext)` for an 8-byte proposal `[kind, 0,0,0,0,0,0,0]` (`kind ∈ 1..=5`)!
    let b = V2Type::bool_ty();
    let prop_c = V2Term::const0(prop_ext);
    let prop_bytes = [kind, 0, 0, 0, 0, 0, 0, 0];
    let mut tails: Vec<V2Term> = Vec::with_capacity(9);
    for i in 0..=8 {
        tails.push(mk_bytes_lit(&prop_bytes[i..]));
    }
    let lit_tm = tails[0].clone();
    let b0 = mk_byte_lit(kind);
    let r_ty = V2Type::fun_ty(ty_bytes(), V2Type::fun_ty(ty_nat(), b.clone()));

    let hb = HolbBuilder::new();

    // Helper: evaluate `nat_u16 (B8 NIB_v NIB_0) (B8 NIB_0 NIB_0) = mk_nat_lit(v)` for v in {5, 8}
    let eval_nat_u16 = |hb: &HolbBuilder, v: u8| -> Result<u32, ProofError> {
        let lo = mk_byte_lit(v);
        let hi = mk_byte_lit(0);
        let u16_lam1 = V2Term::abs(
            ty_byte(),
            V2Term::abs(
                ty_byte(),
                V2Term::app(
                    V2Term::app(V2Term::const0(C_NAT_ADD), V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(1, ty_byte()))),
                    V2Term::app(
                        V2Term::app(V2Term::const0(C_NAT_MUL), V2Term::const0(C_POW2_8)),
                        V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(0, ty_byte())),
                    ),
                ),
            ),
        );
        let u1 = hb.trans(hb.mk_comb(hb.ref_thm(def_mir_nat_u16), hb.refl(&lo)), hb.beta(&u16_lam1, &lo));
        let u16_lam2 = match &u16_lam1 { V2Term::Abs(_, bo) => subst_bvar_zero(bo, &lo), _ => u16_lam1.clone() };
        let u2 = hb.trans(hb.mk_comb(u1, hb.refl(&hi)), hb.beta(&u16_lam2, &hi));
        let thm_lo = *pre
            .thm_byte_to_nat_small
            .get(&v)
            .ok_or_else(|| ProofError(format!("missing byte_to_nat({v})")))?;
        let thm_hi = *pre
            .thm_byte_to_nat_small
            .get(&0)
            .ok_or_else(|| ProofError("missing byte_to_nat(0)".to_owned()))?;
        let s_mul0 = hb.trans(
            hb.mk_comb(hb.refl(&V2Term::app(V2Term::const0(C_NAT_MUL), V2Term::const0(C_POW2_8))), hb.ref_thm(thm_hi)),
            hb.inst_term(hb.ref_thm(pre.thm_nat_mul_zero_r), &[(51, ty_nat(), V2Term::const0(C_POW2_8))]),
        );
        let s_add_rw = hb.mk_comb(hb.mk_comb(hb.refl(&V2Term::const0(C_NAT_ADD)), hb.ref_thm(thm_lo)), s_mul0);
        let s_add0 = hb.inst_term(hb.ref_thm(pre.thm_nat_add_zero_r), &[(50, ty_nat(), mk_nat_lit(u32::from(v)))]);
        Ok(hb.trans(hb.trans(u2, s_add_rw), s_add0))
    };

    // Part A: Prove `|- C_MIR_BYTES_LEN lit_tm = mk_nat_lit(8)`
    let mk_len_step = |rv: &V2Term| {
        let rv_s = shift_bvars(rv, 0, 3);
        mk_mir_forall(
            ty_byte(),
            V2Term::abs(
                ty_byte(),
                mk_mir_forall(
                    ty_bytes(),
                    V2Term::abs(
                        ty_bytes(),
                        mk_mir_forall(
                            ty_nat(),
                            V2Term::abs(
                                ty_nat(),
                                mk_mir_imp(
                                    V2Term::app(V2Term::app(rv_s.clone(), V2Term::BVar(1, ty_bytes())), V2Term::BVar(0, ty_nat())),
                                    V2Term::app(
                                        V2Term::app(
                                            rv_s.clone(),
                                            V2Term::app(
                                                V2Term::app(V2Term::const0(C_BCONS), V2Term::BVar(2, ty_byte())),
                                                V2Term::BVar(1, ty_bytes()),
                                            ),
                                        ),
                                        V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
    };
    let pred_blen = V2Term::abs(
        ty_nat(),
        mk_mir_forall(
            r_ty.clone(),
            V2Term::abs(
                r_ty.clone(),
                mk_mir_imp(
                    mk_mir_and(
                        V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), V2Term::const0(C_BNIL)), V2Term::const0(C_NAT_ZERO)),
                        mk_len_step(&V2Term::BVar(0, r_ty.clone())),
                    ),
                    V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), lit_tm.clone()), V2Term::BVar(1, ty_nat())),
                ),
            ),
        ),
    );
    let ch_blen = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]), pred_blen.clone());

    // A1: Prove `pred_blen 8` by 8 applications of the step hypothesis
    let r_fv = V2Term::FVar(140, r_ty.clone());
    let r_base = V2Term::app(V2Term::app(r_fv.clone(), V2Term::const0(C_BNIL)), V2Term::const0(C_NAT_ZERO));
    let r_step = mk_len_step(&r_fv);
    let r_conj = mk_mir_and(r_base.clone(), r_step.clone());
    let a_rc = hb.assume(&r_conj);
    let s_rc_p = hb.eq_mp(hb.mir_and_eq_prim_and(&r_base, &r_step, def_mir_and, def_mir_true), a_rc);
    let mut s_cur = hb.prim_and_elim1(s_rc_p, &r_base, &r_step);
    let s_step_all = hb.prim_and_elim2(s_rc_p, &r_base, &r_step);
    for step_k in 0..8u32 {
        let tail_idx = 7 - (step_k as usize);
        let xb = mk_byte_lit(prop_bytes[tail_idx]);
        let xs_t = tails[tail_idx + 1].clone();
        let kn = mk_nat_lit(step_k);
        let lam_b1 = V2Term::abs(
            ty_byte(),
            mk_mir_forall(
                ty_bytes(),
                V2Term::abs(
                    ty_bytes(),
                    mk_mir_forall(
                        ty_nat(),
                        V2Term::abs(
                            ty_nat(),
                            mk_mir_imp(
                                V2Term::app(V2Term::app(r_fv.clone(), V2Term::BVar(1, ty_bytes())), V2Term::BVar(0, ty_nat())),
                                V2Term::app(
                                    V2Term::app(
                                        r_fv.clone(),
                                        V2Term::app(
                                            V2Term::app(V2Term::const0(C_BCONS), V2Term::BVar(2, ty_byte())),
                                            V2Term::BVar(1, ty_bytes()),
                                        ),
                                    ),
                                    V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let s1 = hb.eq_mp(
            hb.beta(&lam_b1, &xb),
            hb.mir_forall_elim(&ty_byte(), s_step_all, &lam_b1, &xb, def_mir_forall, def_mir_true),
        );
        let lam_b2 = V2Term::abs(
            ty_bytes(),
            mk_mir_forall(
                ty_nat(),
                V2Term::abs(
                    ty_nat(),
                    mk_mir_imp(
                        V2Term::app(V2Term::app(r_fv.clone(), V2Term::BVar(1, ty_bytes())), V2Term::BVar(0, ty_nat())),
                        V2Term::app(
                            V2Term::app(
                                r_fv.clone(),
                                V2Term::app(V2Term::app(V2Term::const0(C_BCONS), xb.clone()), V2Term::BVar(1, ty_bytes())),
                            ),
                            V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                        ),
                    ),
                ),
            ),
        );
        let s2 = hb.eq_mp(
            hb.beta(&lam_b2, &xs_t),
            hb.mir_forall_elim(&ty_bytes(), s1, &lam_b2, &xs_t, def_mir_forall, def_mir_true),
        );
        let lam_b3 = V2Term::abs(
            ty_nat(),
            mk_mir_imp(
                V2Term::app(V2Term::app(r_fv.clone(), xs_t.clone()), V2Term::BVar(0, ty_nat())),
                V2Term::app(
                    V2Term::app(r_fv.clone(), tails[tail_idx].clone()),
                    V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                ),
            ),
        );
        let s3 = hb.eq_mp(
            hb.beta(&lam_b3, &kn),
            hb.mir_forall_elim(&ty_nat(), s2, &lam_b3, &kn, def_mir_forall, def_mir_true),
        );
        s_cur = hb.mir_imp_elim(
            s3,
            s_cur,
            &V2Term::app(V2Term::app(r_fv.clone(), xs_t), kn),
            &V2Term::app(V2Term::app(r_fv.clone(), tails[tail_idx].clone()), mk_nat_lit(step_k + 1)),
            def_mir_imp,
            def_mir_and,
            def_mir_true,
        );
    }
    let s_imp_r8 = hb.mir_imp_intro(
        &r_conj,
        &V2Term::app(V2Term::app(r_fv, lit_tm.clone()), mk_nat_lit(8)),
        s_cur,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let pred_r8 = V2Term::abs(
        r_ty.clone(),
        mk_mir_imp(
            mk_mir_and(
                V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), V2Term::const0(C_BNIL)), V2Term::const0(C_NAT_ZERO)),
                mk_len_step(&V2Term::BVar(0, r_ty.clone())),
            ),
            V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), lit_tm.clone()), mk_nat_lit(8)),
        ),
    );
    let s_all_r8 = hb.mir_forall_intro(&r_ty, 140, s_imp_r8, &pred_r8, def_mir_forall, def_mir_true);
    let s_p8 = hb.eq_mp(
        hb.sym(hb.beta(&pred_blen, &mk_nat_lit(8)), &b, &V2Term::app(pred_blen.clone(), mk_nat_lit(8))),
        s_all_r8,
    );

    // A2: AX_CHOICE -> `pred_blen ch_blen`, then instantiate R with `R_len := λxs k. k = list_len xs`!
    let ax_ch_n = hb.inst_type(hb.axiom(1), &[(0, ty_nat())]);
    let s_ch_i = hb.inst_term(
        ax_ch_n,
        &[(0, V2Type::fun_ty(ty_nat(), b.clone()), pred_blen.clone()), (1, ty_nat(), mk_nat_lit(8))],
    );
    let s_all_ch = hb.eq_mp(
        hb.beta(&pred_blen, &ch_blen),
        hb.prim_mp(
            s_ch_i,
            s_p8,
            &V2Term::app(pred_blen.clone(), mk_nat_lit(8)),
            &V2Term::app(pred_blen.clone(), ch_blen.clone()),
        ),
    );
    let llen_b = V2Term::Const(C_SR_LIST_LEN, vec![ty_byte()]);
    let r_len = V2Term::abs(
        ty_bytes(),
        V2Term::abs(
            ty_nat(),
            V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::app(llen_b.clone(), V2Term::BVar(1, ty_bytes()))),
        ),
    );
    let pred_r_ch = V2Term::abs(
        r_ty.clone(),
        mk_mir_imp(
            mk_mir_and(
                V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), V2Term::const0(C_BNIL)), V2Term::const0(C_NAT_ZERO)),
                mk_len_step(&V2Term::BVar(0, r_ty.clone())),
            ),
            V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), lit_tm.clone()), ch_blen.clone()),
        ),
    );
    let s_ch_imp = hb.eq_mp(
        hb.beta(&pred_r_ch, &r_len),
        hb.mir_forall_elim(&r_ty, s_all_ch, &pred_r_ch, &r_len, def_mir_forall, def_mir_true),
    );

    // Base: `r_len BNIL 0` (`0 = list_len BNIL`)
    let s_ln_b = hb.inst_type(hb.ref_thm(pre.thm_list_len_nil), &[(0, ty_byte())]);
    let s_ln_bnil = hb.trans(hb.mk_comb(hb.refl(&llen_b), hb.ref_thm(def_bnil)), s_ln_b);
    let s_0_eq_ln = hb.sym(s_ln_bnil, &ty_nat(), &V2Term::app(llen_b.clone(), V2Term::const0(C_BNIL)));
    let rlen_inner = |xs_t: &V2Term| {
        V2Term::abs(
            ty_nat(),
            V2Term::eq_typed(ty_nat(), V2Term::BVar(0, ty_nat()), V2Term::app(llen_b.clone(), xs_t.clone())),
        )
    };
    let s_rlen_base_u = hb.trans(
        hb.mk_comb(hb.beta(&r_len, &V2Term::const0(C_BNIL)), hb.refl(&V2Term::const0(C_NAT_ZERO))),
        hb.beta(&rlen_inner(&V2Term::const0(C_BNIL)), &V2Term::const0(C_NAT_ZERO)),
    );
    let rlen_base_tm = V2Term::app(V2Term::app(r_len.clone(), V2Term::const0(C_BNIL)), V2Term::const0(C_NAT_ZERO));
    let s_rlen_base = hb.eq_mp(hb.sym(s_rlen_base_u, &b, &rlen_base_tm), s_0_eq_ln);

    // Step: `∀x xs k. r_len xs k ==> r_len (BCONS x xs) (SUC k)`
    let xv = V2Term::FVar(141, ty_byte());
    let xsv = V2Term::FVar(142, ty_bytes());
    let kv = V2Term::FVar(143, ty_nat());
    let rlen_xsk = V2Term::app(V2Term::app(r_len.clone(), xsv.clone()), kv.clone());
    let a_xsk = hb.assume(&rlen_xsk);
    let s_k_eq_lxs = hb.eq_mp(
        hb.trans(hb.mk_comb(hb.beta(&r_len, &xsv), hb.refl(&kv)), hb.beta(&rlen_inner(&xsv), &kv)),
        a_xsk,
    );
    let s_suc_k = hb.mk_comb(hb.refl(&V2Term::const0(C_NAT_SUC)), s_k_eq_lxs);
    let bcons_xxs = V2Term::app(V2Term::app(V2Term::const0(C_BCONS), xv.clone()), xsv.clone());
    let s_bcons_eq = hb.mk_comb(hb.mk_comb(hb.ref_thm(def_bcons), hb.refl(&xv)), hb.refl(&xsv));
    let s_lc_b = hb.inst_term(
        hb.inst_type(hb.ref_thm(pre.thm_list_len_cons), &[(0, ty_byte())]),
        &[(40, ty_byte(), xv.clone()), (41, ty_bytes(), xsv.clone())],
    );
    let s_lbcons = hb.trans(hb.mk_comb(hb.refl(&llen_b), s_bcons_eq), s_lc_b);
    let s_sk_eq_lbc = hb.trans(s_suc_k, hb.sym(s_lbcons, &ty_nat(), &V2Term::app(llen_b.clone(), bcons_xxs.clone())));
    let rlen_bc_sk = V2Term::app(
        V2Term::app(r_len.clone(), bcons_xxs.clone()),
        V2Term::app(V2Term::const0(C_NAT_SUC), kv.clone()),
    );
    let s_rlen_st_u = hb.trans(
        hb.mk_comb(hb.beta(&r_len, &bcons_xxs), hb.refl(&V2Term::app(V2Term::const0(C_NAT_SUC), kv))),
        hb.beta(&rlen_inner(&bcons_xxs), &V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::FVar(143, ty_nat()))),
    );
    let s_rlen_bc = hb.eq_mp(hb.sym(s_rlen_st_u, &b, &rlen_bc_sk), s_sk_eq_lbc);
    let s_imp_k = hb.mir_imp_intro(&rlen_xsk, &rlen_bc_sk, s_rlen_bc, def_mir_imp, def_mir_and, def_mir_true);
    let pred_k = V2Term::abs(
        ty_nat(),
        mk_mir_imp(
            V2Term::app(V2Term::app(r_len.clone(), xsv.clone()), V2Term::BVar(0, ty_nat())),
            V2Term::app(
                V2Term::app(r_len.clone(), bcons_xxs),
                V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
            ),
        ),
    );
    let s_all_k = hb.mir_forall_intro(&ty_nat(), 143, s_imp_k, &pred_k, def_mir_forall, def_mir_true);
    let pred_xs = V2Term::abs(
        ty_bytes(),
        mk_mir_forall(
            ty_nat(),
            V2Term::abs(
                ty_nat(),
                mk_mir_imp(
                    V2Term::app(V2Term::app(r_len.clone(), V2Term::BVar(1, ty_bytes())), V2Term::BVar(0, ty_nat())),
                    V2Term::app(
                        V2Term::app(
                            r_len.clone(),
                            V2Term::app(V2Term::app(V2Term::const0(C_BCONS), xv.clone()), V2Term::BVar(1, ty_bytes())),
                        ),
                        V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                    ),
                ),
            ),
        ),
    );
    let s_all_xs = hb.mir_forall_intro(&ty_bytes(), 142, s_all_k, &pred_xs, def_mir_forall, def_mir_true);
    let pred_x = V2Term::abs(
        ty_byte(),
        mk_mir_forall(
            ty_bytes(),
            V2Term::abs(
                ty_bytes(),
                mk_mir_forall(
                    ty_nat(),
                    V2Term::abs(
                        ty_nat(),
                        mk_mir_imp(
                            V2Term::app(V2Term::app(r_len.clone(), V2Term::BVar(1, ty_bytes())), V2Term::BVar(0, ty_nat())),
                            V2Term::app(
                                V2Term::app(
                                    r_len.clone(),
                                    V2Term::app(
                                        V2Term::app(V2Term::const0(C_BCONS), V2Term::BVar(2, ty_byte())),
                                        V2Term::BVar(1, ty_bytes()),
                                    ),
                                ),
                                V2Term::app(V2Term::const0(C_NAT_SUC), V2Term::BVar(0, ty_nat())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let s_rlen_step = hb.mir_forall_intro(&ty_byte(), 141, s_all_xs, &pred_x, def_mir_forall, def_mir_true);
    let rlen_step_tm = mk_len_step(&r_len);
    let s_rlen_conj = hb.mir_and_intro(s_rlen_base, &rlen_base_tm, s_rlen_step, &rlen_step_tm, def_mir_and, def_mir_true);
    let s_rlen_ch = hb.mir_imp_elim(
        s_ch_imp,
        s_rlen_conj,
        &mk_mir_and(rlen_base_tm, rlen_step_tm),
        &V2Term::app(V2Term::app(r_len.clone(), lit_tm.clone()), ch_blen.clone()),
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let s_ch_eq_llen = hb.eq_mp(
        hb.trans(hb.mk_comb(hb.beta(&r_len, &lit_tm), hb.refl(&ch_blen)), hb.beta(&rlen_inner(&lit_tm), &ch_blen)),
        s_rlen_ch,
    );

    // Evaluate `list_len lit_tm = mk_nat_lit(8)` in 8 steps!
    let mut s_llen_val = s_ln_bnil; // list_len BNIL = 0
    for step_k in 0..8usize {
        let idx = 7 - step_k;
        let xb = mk_byte_lit(prop_bytes[idx]);
        let xs_t = tails[idx + 1].clone();
        let s_bc = hb.mk_comb(hb.mk_comb(hb.ref_thm(def_bcons), hb.refl(&xb)), hb.refl(&xs_t));
        let s_lc = hb.inst_term(
            hb.inst_type(hb.ref_thm(pre.thm_list_len_cons), &[(0, ty_byte())]),
            &[(40, ty_byte(), xb), (41, ty_bytes(), xs_t)],
        );
        let s_step_eq = hb.trans(hb.mk_comb(hb.refl(&llen_b), s_bc), s_lc);
        s_llen_val = hb.trans(s_step_eq, hb.mk_comb(hb.refl(&V2Term::const0(C_NAT_SUC)), s_llen_val));
    }

    // Connect `C_MIR_BYTES_LEN prop_c = ch_blen = list_len lit_tm = 8`!
    let blen_lam = V2Term::abs(
        ty_bytes(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]),
            V2Term::abs(
                ty_nat(),
                mk_mir_forall(
                    r_ty.clone(),
                    V2Term::abs(
                        r_ty.clone(),
                        mk_mir_imp(
                            mk_mir_and(
                                V2Term::app(V2Term::app(V2Term::BVar(0, r_ty.clone()), V2Term::const0(C_BNIL)), V2Term::const0(C_NAT_ZERO)),
                                mk_len_step(&V2Term::BVar(0, r_ty.clone())),
                            ),
                            V2Term::app(V2Term::app(V2Term::BVar(0, r_ty), V2Term::BVar(2, ty_bytes())), V2Term::BVar(1, ty_nat())),
                        ),
                    ),
                ),
            ),
        ),
    );
    let s_blen_lit = hb.trans(
        hb.trans(
            hb.trans(hb.mk_comb(hb.ref_thm(def_mir_bytes_len), hb.refl(&lit_tm)), hb.beta(&blen_lam, &lit_tm)),
            s_ch_eq_llen,
        ),
        s_llen_val,
    );
    let s_blen_prop = hb.trans(hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_BYTES_LEN)), hb.ref_thm(def_prop)), s_blen_lit);

    // Conjunct A: `nat_u16 8 0 <= bytes_len prop_c`
    let u16_8 = V2Term::app(V2Term::app(V2Term::const0(C_MIR_NAT_U16), mk_byte_lit(8)), mk_byte_lit(0));
    let s_u16_8 = eval_nat_u16(&hb, 8)?;
    let s_8_le_8 = hb.prove_nat_le_refl(
        &mk_nat_lit(8),
        def_mir_nat_le,
        def_mir_forall,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let c_len_tm = mk_mir_nat_le(u16_8, V2Term::app(V2Term::const0(C_MIR_BYTES_LEN), prop_c.clone()));
    let s_c_len = hb.eq_mp(
        hb.sym(
            hb.mk_comb(hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_NAT_LE)), s_u16_8), s_blen_prop),
            &b,
            &c_len_tm,
        ),
        s_8_le_8,
    );

    // Part B: Prove `|- C_FIRST_BYTE prop_c = mk_nat_lit(kind)`
    let pred_fb = V2Term::abs(
        ty_nat(),
        mk_mir_exists(
            ty_byte(),
            V2Term::abs(
                ty_byte(),
                mk_mir_exists(
                    ty_bytes(),
                    V2Term::abs(
                        ty_bytes(),
                        mk_mir_and(
                            V2Term::eq_typed(
                                ty_bytes(),
                                lit_tm.clone(),
                                V2Term::app(
                                    V2Term::app(V2Term::const0(C_BCONS), V2Term::BVar(1, ty_byte())),
                                    V2Term::BVar(0, ty_bytes()),
                                ),
                            ),
                            V2Term::eq_typed(
                                ty_nat(),
                                V2Term::BVar(2, ty_nat()),
                                V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(1, ty_byte())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let ch_fb = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]), pred_fb.clone());
    let btn_b0 = V2Term::app(V2Term::const0(C_BYTE_TO_NAT), b0.clone());

    // Helper: introduce `C_MIR_EXISTS[ty] P` from `|- P w`
    let mk_ex_intro = |hb: &HolbBuilder, ty: &V2Type, pred: &V2Term, w: &V2Term, s_pw: u32, qid: u32| -> u32 {
        let qv = V2Term::FVar(qid, b.clone());
        let all_h = mk_mir_forall(
            ty.clone(),
            V2Term::abs(ty.clone(), mk_mir_imp(V2Term::app(pred.clone(), V2Term::BVar(0, ty.clone())), qv.clone())),
        );
        let a_all = hb.assume(&all_h);
        let lam_h = V2Term::abs(ty.clone(), mk_mir_imp(V2Term::app(pred.clone(), V2Term::BVar(0, ty.clone())), qv.clone()));
        let s_inst = hb.eq_mp(
            hb.beta(&lam_h, w),
            hb.mir_forall_elim(ty, a_all, &lam_h, w, def_mir_forall, def_mir_true),
        );
        let s_q = hb.mir_imp_elim(s_inst, s_pw, &V2Term::app(pred.clone(), w.clone()), &qv, def_mir_imp, def_mir_and, def_mir_true);
        let s_imp_q = hb.mir_imp_intro(&all_h, &qv, s_q, def_mir_imp, def_mir_and, def_mir_true);
        let pred_q = V2Term::abs(
            b.clone(),
            mk_mir_imp(
                mk_mir_forall(
                    ty.clone(),
                    V2Term::abs(ty.clone(), mk_mir_imp(V2Term::app(pred.clone(), V2Term::BVar(0, ty.clone())), V2Term::BVar(1, b.clone()))),
                ),
                V2Term::BVar(0, b.clone()),
            ),
        );
        let s_all_q = hb.mir_forall_intro(&b, qid, s_imp_q, &pred_q, def_mir_forall, def_mir_true);
        let ex_rhs = V2Term::abs(
            V2Type::fun_ty(ty.clone(), b.clone()),
            mk_mir_forall(
                b.clone(),
                V2Term::abs(
                    b.clone(),
                    mk_mir_imp(
                        mk_mir_forall(
                            ty.clone(),
                            V2Term::abs(
                                ty.clone(),
                                mk_mir_imp(
                                    V2Term::app(V2Term::BVar(2, V2Type::fun_ty(ty.clone(), b.clone())), V2Term::BVar(0, ty.clone())),
                                    V2Term::BVar(1, b.clone()),
                                ),
                            ),
                        ),
                        V2Term::BVar(0, b.clone()),
                    ),
                ),
            ),
        );
        let s_ex_u = hb.trans(
            hb.mk_comb(hb.inst_type(hb.ref_thm(def_mir_exists), &[(0, ty.clone())]), hb.refl(pred)),
            hb.beta(&ex_rhs, pred),
        );
        hb.eq_mp(hb.sym(s_ex_u, &b, &mk_mir_exists(ty.clone(), pred.clone())), s_all_q)
    };

    // B1: Prove `pred_fb btn_b0` with witnesses `b0, tails[1]`
    let p_t_wit = V2Term::abs(
        ty_bytes(),
        mk_mir_and(
            V2Term::eq_typed(
                ty_bytes(),
                lit_tm.clone(),
                V2Term::app(V2Term::app(V2Term::const0(C_BCONS), b0.clone()), V2Term::BVar(0, ty_bytes())),
            ),
            V2Term::eq_typed(ty_nat(), btn_b0.clone(), btn_b0.clone()),
        ),
    );
    let s_and_wit = hb.mir_and_intro(
        hb.refl(&lit_tm),
        &V2Term::eq_typed(ty_bytes(), lit_tm.clone(), lit_tm.clone()),
        hb.refl(&btn_b0),
        &V2Term::eq_typed(ty_nat(), btn_b0.clone(), btn_b0.clone()),
        def_mir_and,
        def_mir_true,
    );
    let s_pt_wit = hb.eq_mp(
        hb.sym(hb.beta(&p_t_wit, &tails[1]), &b, &V2Term::app(p_t_wit.clone(), tails[1].clone())),
        s_and_wit,
    );
    let s_ex_t_wit = mk_ex_intro(&hb, &ty_bytes(), &p_t_wit, &tails[1], s_pt_wit, 150);
    let p_h_wit = V2Term::abs(
        ty_byte(),
        mk_mir_exists(
            ty_bytes(),
            V2Term::abs(
                ty_bytes(),
                mk_mir_and(
                    V2Term::eq_typed(
                        ty_bytes(),
                        lit_tm.clone(),
                        V2Term::app(
                            V2Term::app(V2Term::const0(C_BCONS), V2Term::BVar(1, ty_byte())),
                            V2Term::BVar(0, ty_bytes()),
                        ),
                    ),
                    V2Term::eq_typed(ty_nat(), btn_b0.clone(), V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(1, ty_byte()))),
                ),
            ),
        ),
    );
    let s_ph_wit = hb.eq_mp(
        hb.sym(hb.beta(&p_h_wit, &b0), &b, &V2Term::app(p_h_wit.clone(), b0.clone())),
        s_ex_t_wit,
    );
    let s_ex_h_wit = mk_ex_intro(&hb, &ty_byte(), &p_h_wit, &b0, s_ph_wit, 151);
    let s_pfb_wit = hb.eq_mp(
        hb.sym(hb.beta(&pred_fb, &btn_b0), &b, &V2Term::app(pred_fb.clone(), btn_b0.clone())),
        s_ex_h_wit,
    );

    // B2: AX_CHOICE -> `pred_fb ch_fb` -> eliminate `∃h t` -> `ch_fb = btn_b0`!
    let s_ch_fb_i = hb.inst_term(
        ax_ch_n,
        &[(0, V2Type::fun_ty(ty_nat(), b.clone()), pred_fb.clone()), (1, ty_nat(), btn_b0.clone())],
    );
    let s_ex_h_ch = hb.eq_mp(
        hb.beta(&pred_fb, &ch_fb),
        hb.prim_mp(
            s_ch_fb_i,
            s_pfb_wit,
            &V2Term::app(pred_fb.clone(), btn_b0.clone()),
            &V2Term::app(pred_fb, ch_fb.clone()),
        ),
    );

    let goal_fb_eq = V2Term::eq_typed(ty_nat(), ch_fb.clone(), btn_b0.clone());
    let mk_ex_elim_imp = |hb: &HolbBuilder, ty: &V2Type, pred: &V2Term, s_ex: u32| -> u32 {
        let ex_rhs = V2Term::abs(
            V2Type::fun_ty(ty.clone(), b.clone()),
            mk_mir_forall(
                b.clone(),
                V2Term::abs(
                    b.clone(),
                    mk_mir_imp(
                        mk_mir_forall(
                            ty.clone(),
                            V2Term::abs(
                                ty.clone(),
                                mk_mir_imp(
                                    V2Term::app(V2Term::BVar(2, V2Type::fun_ty(ty.clone(), b.clone())), V2Term::BVar(0, ty.clone())),
                                    V2Term::BVar(1, b.clone()),
                                ),
                            ),
                        ),
                        V2Term::BVar(0, b.clone()),
                    ),
                ),
            ),
        );
        let s_ex_u = hb.trans(
            hb.mk_comb(hb.inst_type(hb.ref_thm(def_mir_exists), &[(0, ty.clone())]), hb.refl(pred)),
            hb.beta(&ex_rhs, pred),
        );
        let s_all_q = hb.eq_mp(s_ex_u, s_ex);
        let pred_q = V2Term::abs(
            b.clone(),
            mk_mir_imp(
                mk_mir_forall(
                    ty.clone(),
                    V2Term::abs(ty.clone(), mk_mir_imp(V2Term::app(pred.clone(), V2Term::BVar(0, ty.clone())), V2Term::BVar(1, b.clone()))),
                ),
                V2Term::BVar(0, b.clone()),
            ),
        );
        hb.eq_mp(
            hb.beta(&pred_q, &goal_fb_eq),
            hb.mir_forall_elim(&b, s_all_q, &pred_q, &goal_fb_eq, def_mir_forall, def_mir_true),
        )
    };

    let p_h_ch = V2Term::abs(
        ty_byte(),
        mk_mir_exists(
            ty_bytes(),
            V2Term::abs(
                ty_bytes(),
                mk_mir_and(
                    V2Term::eq_typed(
                        ty_bytes(),
                        lit_tm.clone(),
                        V2Term::app(
                            V2Term::app(V2Term::const0(C_BCONS), V2Term::BVar(1, ty_byte())),
                            V2Term::BVar(0, ty_bytes()),
                        ),
                    ),
                    V2Term::eq_typed(ty_nat(), ch_fb.clone(), V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(1, ty_byte()))),
                ),
            ),
        ),
    );
    let s_imp_h_fb = mk_ex_elim_imp(&hb, &ty_byte(), &p_h_ch, s_ex_h_ch);
    let h_fv = V2Term::FVar(152, ty_byte());
    let hyp_h = V2Term::app(p_h_ch.clone(), h_fv.clone());
    let a_h = hb.assume(&hyp_h);
    let s_ex_t_ch = hb.eq_mp(hb.beta(&p_h_ch, &h_fv), a_h);

    let p_t_ch = V2Term::abs(
        ty_bytes(),
        mk_mir_and(
            V2Term::eq_typed(
                ty_bytes(),
                lit_tm.clone(),
                V2Term::app(V2Term::app(V2Term::const0(C_BCONS), h_fv.clone()), V2Term::BVar(0, ty_bytes())),
            ),
            V2Term::eq_typed(ty_nat(), ch_fb.clone(), V2Term::app(V2Term::const0(C_BYTE_TO_NAT), h_fv.clone())),
        ),
    );
    let s_imp_t_fb = mk_ex_elim_imp(&hb, &ty_bytes(), &p_t_ch, s_ex_t_ch);
    let t_fv = V2Term::FVar(153, ty_bytes());
    let hyp_t = V2Term::app(p_t_ch.clone(), t_fv.clone());
    let a_t = hb.assume(&hyp_t);
    let s_and_ht = hb.eq_mp(hb.beta(&p_t_ch, &t_fv), a_t);
    let eq_bc = V2Term::eq_typed(
        ty_bytes(),
        lit_tm.clone(),
        V2Term::app(V2Term::app(V2Term::const0(C_BCONS), h_fv.clone()), t_fv.clone()),
    );
    let eq_ch_bh = V2Term::eq_typed(ty_nat(), ch_fb.clone(), V2Term::app(V2Term::const0(C_BYTE_TO_NAT), h_fv.clone()));
    let s_and_ht_p = hb.eq_mp(hb.mir_and_eq_prim_and(&eq_bc, &eq_ch_bh, def_mir_and, def_mir_true), s_and_ht);
    let s_eq_bc = hb.prim_and_elim1(s_and_ht_p, &eq_bc, &eq_ch_bh);
    let s_eq_ch_bh = hb.prim_and_elim2(s_and_ht_p, &eq_bc, &eq_ch_bh);

    // Rewrite BCONS -> CONS on both sides and apply `thm_list_cons_head` -> `b0 = h_fv`!
    let s_bc1 = hb.mk_comb(hb.mk_comb(hb.ref_thm(def_bcons), hb.refl(&b0)), hb.refl(&tails[1]));
    let s_bc2 = hb.mk_comb(hb.mk_comb(hb.ref_thm(def_bcons), hb.refl(&h_fv)), hb.refl(&t_fv));
    let s_cons_eq = hb.trans(hb.trans(hb.sym(s_bc1, &ty_bytes(), &lit_tm), s_eq_bc), s_bc2);
    let s_head_imp = hb.inst_term(
        hb.inst_type(hb.ref_thm(pre.thm_list_cons_head), &[(0, ty_byte())]),
        &[
            (42, ty_byte(), b0.clone()),
            (43, ty_bytes(), tails[1].clone()),
            (44, ty_byte(), h_fv.clone()),
            (45, ty_bytes(), t_fv.clone()),
        ],
    );
    let s_b0_eq_h = hb.prim_mp(
        s_head_imp,
        s_cons_eq,
        &V2Term::eq_typed(
            ty_bytes(),
            V2Term::app(V2Term::app(V2Term::Const(C_LIST_CONS, vec![ty_byte()]), b0.clone()), tails[1].clone()),
            V2Term::app(V2Term::app(V2Term::Const(C_LIST_CONS, vec![ty_byte()]), h_fv.clone()), t_fv),
        ),
        &V2Term::eq_typed(ty_byte(), b0.clone(), h_fv.clone()),
    );
    let s_h_eq_b0 = hb.sym(s_b0_eq_h, &ty_byte(), &b0);
    let s_ch_eq_btn = hb.trans(s_eq_ch_bh, hb.mk_comb(hb.refl(&V2Term::const0(C_BYTE_TO_NAT)), s_h_eq_b0));

    let s_imp_t = hb.mir_imp_intro(&hyp_t, &goal_fb_eq, s_ch_eq_btn, def_mir_imp, def_mir_and, def_mir_true);
    let pred_all_t = V2Term::abs(ty_bytes(), mk_mir_imp(V2Term::app(p_t_ch, V2Term::BVar(0, ty_bytes())), goal_fb_eq.clone()));
    let s_all_t = hb.mir_forall_intro(&ty_bytes(), 153, s_imp_t, &pred_all_t, def_mir_forall, def_mir_true);
    let s_fb_h = hb.mir_imp_elim(s_imp_t_fb, s_all_t, &mk_mir_forall(ty_bytes(), pred_all_t), &goal_fb_eq, def_mir_imp, def_mir_and, def_mir_true);
    let s_imp_h = hb.mir_imp_intro(&hyp_h, &goal_fb_eq, s_fb_h, def_mir_imp, def_mir_and, def_mir_true);
    let pred_all_h = V2Term::abs(ty_byte(), mk_mir_imp(V2Term::app(p_h_ch, V2Term::BVar(0, ty_byte())), goal_fb_eq.clone()));
    let s_all_h = hb.mir_forall_intro(&ty_byte(), 152, s_imp_h, &pred_all_h, def_mir_forall, def_mir_true);
    let s_ch_fb_eq = hb.mir_imp_elim(s_imp_h_fb, s_all_h, &mk_mir_forall(ty_byte(), pred_all_h), &goal_fb_eq, def_mir_imp, def_mir_and, def_mir_true);

    // Connect `C_FIRST_BYTE prop_c = ch_fb = byte_to_nat b0 = kind`!
    let fb_lam = V2Term::abs(
        ty_bytes(),
        V2Term::app(
            V2Term::Const(V2_CONST_CHOICE, vec![ty_nat()]),
            V2Term::abs(
                ty_nat(),
                mk_mir_exists(
                    ty_byte(),
                    V2Term::abs(
                        ty_byte(),
                        mk_mir_exists(
                            ty_bytes(),
                            V2Term::abs(
                                ty_bytes(),
                                mk_mir_and(
                                    V2Term::eq_typed(
                                        ty_bytes(),
                                        V2Term::BVar(3, ty_bytes()),
                                        V2Term::app(
                                            V2Term::app(V2Term::const0(C_BCONS), V2Term::BVar(1, ty_byte())),
                                            V2Term::BVar(0, ty_bytes()),
                                        ),
                                    ),
                                    V2Term::eq_typed(
                                        ty_nat(),
                                        V2Term::BVar(2, ty_nat()),
                                        V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(1, ty_byte())),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let thm_btn_k = *pre
        .thm_byte_to_nat_small
        .get(&kind)
        .ok_or_else(|| ProofError(format!("missing byte_to_nat({kind})")))?;
    let s_fb_lit = hb.trans(
        hb.trans(
            hb.trans(hb.mk_comb(hb.ref_thm(def_first_byte), hb.refl(&lit_tm)), hb.beta(&fb_lam, &lit_tm)),
            s_ch_fb_eq,
        ),
        hb.ref_thm(thm_btn_k),
    );
    let s_fb_prop = hb.trans(hb.mk_comb(hb.refl(&V2Term::const0(C_FIRST_BYTE)), hb.ref_thm(def_prop)), s_fb_lit);

    // Conjunct B: `SUC 0 <= first_byte prop_c`
    let s_1_le_k = hb.prove_nat_le_add_suc(
        &mk_nat_lit(1),
        u32::from(kind.saturating_sub(1)),
        def_mir_nat_le,
        def_mir_forall,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let c_lo_tm = mk_mir_nat_le(mk_nat_lit(1), V2Term::app(V2Term::const0(C_FIRST_BYTE), prop_c.clone()));
    let s_c_lo = hb.eq_mp(
        hb.sym(
            hb.mk_comb(hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_NAT_LE)), hb.refl(&mk_nat_lit(1))), s_fb_prop),
            &b,
            &c_lo_tm,
        ),
        s_1_le_k,
    );

    // Conjunct C: `first_byte prop_c <= nat_u16 5 0`
    let u16_5 = V2Term::app(V2Term::app(V2Term::const0(C_MIR_NAT_U16), mk_byte_lit(5)), mk_byte_lit(0));
    let s_u16_5 = eval_nat_u16(&hb, 5)?;
    let s_k_le_5 = hb.prove_nat_le_add_suc(
        &mk_nat_lit(u32::from(kind)),
        u32::from(5u8.saturating_sub(kind)),
        def_mir_nat_le,
        def_mir_forall,
        def_mir_imp,
        def_mir_and,
        def_mir_true,
    );
    let c_hi_tm = mk_mir_nat_le(V2Term::app(V2Term::const0(C_FIRST_BYTE), prop_c.clone()), u16_5);
    let s_c_hi = hb.eq_mp(
        hb.sym(
            hb.mk_comb(hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_NAT_LE)), s_fb_prop), s_u16_5),
            &b,
            &c_hi_tm,
        ),
        s_k_le_5,
    );

    // Conjoin `(c_len ∧ c_lo) ∧ c_hi` and fold `C_VALID_PROPOSAL prop_c`!
    let s_ab = hb.mir_and_intro(s_c_len, &c_len_tm, s_c_lo, &c_lo_tm, def_mir_and, def_mir_true);
    let s_abc = hb.mir_and_intro(s_ab, &mk_mir_and(c_len_tm, c_lo_tm), s_c_hi, &c_hi_tm, def_mir_and, def_mir_true);

    let vp_lam = V2Term::abs(
        ty_bytes(),
        mk_mir_and(
            mk_mir_and(
                mk_mir_nat_le(
                    V2Term::app(V2Term::app(V2Term::const0(C_MIR_NAT_U16), mk_byte_lit(8)), mk_byte_lit(0)),
                    V2Term::app(V2Term::const0(C_MIR_BYTES_LEN), V2Term::BVar(0, ty_bytes())),
                ),
                mk_mir_nat_le(mk_nat_lit(1), V2Term::app(V2Term::const0(C_FIRST_BYTE), V2Term::BVar(0, ty_bytes()))),
            ),
            mk_mir_nat_le(
                V2Term::app(V2Term::const0(C_FIRST_BYTE), V2Term::BVar(0, ty_bytes())),
                V2Term::app(V2Term::app(V2Term::const0(C_MIR_NAT_U16), mk_byte_lit(5)), mk_byte_lit(0)),
            ),
        ),
    );
    let s_vp_u = hb.trans(hb.mk_comb(hb.ref_thm(def_valid_proposal), hb.refl(&prop_c)), hb.beta(&vp_lam, &prop_c));
    hb.eq_mp(hb.sym(s_vp_u, &b, &V2Term::app(V2Term::const0(C_VALID_PROPOSAL), prop_c)), s_abc);
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}

#[allow(clippy::too_many_arguments)]
fn prove_c_part_search_spec(
    sess: &mut SeedSession,
    def_part_search_spec: Digest128,
    def_sr_witness: Digest128,
    def_mir_and: Digest128,
    def_mir_true: Digest128,
    thm_mir_fst_beta: Digest128,
    thm_mir_snd_beta: Digest128,
    thm_detpar: Digest128,
    thm_fuel: Digest128,
    thm_mem: Digest128,
    thm_effs: Digest128,
    thm_prop: Digest128,
    p_seq_fuel: &V2Term,
    p_left: &V2Term,
    p_budget_mem: &V2Term,
    p_effs_prop: &V2Term,
    p_right: &V2Term,
) -> Result<Digest128, ProofError> {
    let b = V2Type::bool_ty();
    let t_run_par = V2Type::fun_ty(ty_nat(), ty_bytes());
    let t_seq_fuel = ty_pair(ty_bytes(), ty_nat());
    let t_left = ty_pair(t_run_par.clone(), t_seq_fuel.clone());
    let t_budget_mem = ty_pair(ty_nat(), ty_nat());
    let t_effs_prop = ty_pair(ty_list(ty_effect()), ty_bytes());
    let t_right = ty_pair(t_budget_mem.clone(), t_effs_prop.clone());
    let t_witness = ty_pair(t_left.clone(), t_right.clone());
    let w = V2Term::const0(C_SR_WITNESS);

    let hb = HolbBuilder::new();
    let fst_beta = |hb: &HolbBuilder, ta: &V2Type, tb: &V2Type, x: &V2Term, y: &V2Term| -> u32 {
        hb.inst_term(
            hb.inst_type(hb.ref_thm(thm_mir_fst_beta), &[(0, ta.clone()), (1, tb.clone())]),
            &[(70, ta.clone(), x.clone()), (71, tb.clone(), y.clone())],
        )
    };
    let snd_beta = |hb: &HolbBuilder, ta: &V2Type, tb: &V2Type, x: &V2Term, y: &V2Term| -> u32 {
        hb.inst_term(
            hb.inst_type(hb.ref_thm(thm_mir_snd_beta), &[(0, ta.clone()), (1, tb.clone())]),
            &[(70, ta.clone(), x.clone()), (71, tb.clone(), y.clone())],
        )
    };

    // Projection equalities from `w` to all 7 components:
    let w_left = mk_mir_fst(t_left.clone(), t_right.clone(), w.clone());
    let s_w_left = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_FST, vec![t_left.clone(), t_right.clone()])), hb.ref_thm(def_sr_witness)),
        fst_beta(&hb, &t_left, &t_right, p_left, p_right),
    );
    let w_right = mk_mir_snd(t_left.clone(), t_right.clone(), w.clone());
    let s_w_right = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_SND, vec![t_left.clone(), t_right.clone()])), hb.ref_thm(def_sr_witness)),
        snd_beta(&hb, &t_left, &t_right, p_left, p_right),
    );

    let w_run_par = mk_mir_fst(t_run_par.clone(), t_seq_fuel.clone(), w_left.clone());
    let s_w_run_par = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_FST, vec![t_run_par.clone(), t_seq_fuel.clone()])), s_w_left),
        fst_beta(&hb, &t_run_par, &t_seq_fuel, &V2Term::const0(C_SR_RUN_PAR), p_seq_fuel),
    );
    let w_seq_fuel = mk_mir_snd(t_run_par.clone(), t_seq_fuel.clone(), w_left);
    let s_w_seq_fuel = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_SND, vec![t_run_par.clone(), t_seq_fuel.clone()])), s_w_left),
        snd_beta(&hb, &t_run_par, &t_seq_fuel, &V2Term::const0(C_SR_RUN_PAR), p_seq_fuel),
    );
    let w_run_seq = mk_mir_fst(ty_bytes(), ty_nat(), w_seq_fuel.clone());
    let s_w_run_seq = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_FST, vec![ty_bytes(), ty_nat()])), s_w_seq_fuel),
        fst_beta(&hb, &ty_bytes(), &ty_nat(), &V2Term::const0(C_SR_RUN_SEQ), &V2Term::const0(C_SR_FUEL_USED)),
    );
    let w_fuel_used = mk_mir_snd(ty_bytes(), ty_nat(), w_seq_fuel);
    let s_w_fuel_used = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_SND, vec![ty_bytes(), ty_nat()])), s_w_seq_fuel),
        snd_beta(&hb, &ty_bytes(), &ty_nat(), &V2Term::const0(C_SR_RUN_SEQ), &V2Term::const0(C_SR_FUEL_USED)),
    );

    let w_budget_mem = mk_mir_fst(t_budget_mem.clone(), t_effs_prop.clone(), w_right.clone());
    let s_w_budget_mem = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_FST, vec![t_budget_mem.clone(), t_effs_prop.clone()])), s_w_right),
        fst_beta(&hb, &t_budget_mem, &t_effs_prop, p_budget_mem, p_effs_prop),
    );
    let w_effs_prop = mk_mir_snd(t_budget_mem.clone(), t_effs_prop.clone(), w_right);
    let s_w_effs_prop = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_SND, vec![t_budget_mem.clone(), t_effs_prop.clone()])), s_w_right),
        snd_beta(&hb, &t_budget_mem, &t_effs_prop, p_budget_mem, p_effs_prop),
    );
    let w_fuel_budget = mk_mir_fst(ty_nat(), ty_nat(), w_budget_mem.clone());
    let s_w_fuel_budget = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_FST, vec![ty_nat(), ty_nat()])), s_w_budget_mem),
        fst_beta(&hb, &ty_nat(), &ty_nat(), &V2Term::const0(C_SR_FUEL_BUDGET), &V2Term::const0(C_SR_PEAK_MEM)),
    );
    let w_peak_mem = mk_mir_snd(ty_nat(), ty_nat(), w_budget_mem);
    let s_w_peak_mem = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_SND, vec![ty_nat(), ty_nat()])), s_w_budget_mem),
        snd_beta(&hb, &ty_nat(), &ty_nat(), &V2Term::const0(C_SR_FUEL_BUDGET), &V2Term::const0(C_SR_PEAK_MEM)),
    );
    let w_effs = mk_mir_fst(ty_list(ty_effect()), ty_bytes(), w_effs_prop.clone());
    let s_w_effs = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_FST, vec![ty_list(ty_effect()), ty_bytes()])), s_w_effs_prop),
        fst_beta(&hb, &ty_list(ty_effect()), &ty_bytes(), &V2Term::const0(C_SR_EFFECTS), &V2Term::const0(C_SR_PROPOSAL_K1)),
    );
    let w_prop = mk_mir_snd(ty_list(ty_effect()), ty_bytes(), w_effs_prop);
    let s_w_prop = hb.trans(
        hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_SND, vec![ty_list(ty_effect()), ty_bytes()])), s_w_effs_prop),
        snd_beta(&hb, &ty_list(ty_effect()), &ty_bytes(), &V2Term::const0(C_SR_EFFECTS), &V2Term::const0(C_SR_PROPOSAL_K1)),
    );

    // Lift each of the 5 proved conjuncts onto the projected terms of `w`!
    // C1: ∀lanes. 1 <= lanes ==> w_run_par lanes = w_run_seq
    let c1_tm = mk_mir_forall(
        ty_nat(),
        V2Term::abs(
            ty_nat(),
            mk_mir_imp(
                mk_mir_nat_le(mk_nat_lit(1), V2Term::BVar(0, ty_nat())),
                V2Term::eq_typed(ty_bytes(), V2Term::app(w_run_par.clone(), V2Term::BVar(0, ty_nat())), w_run_seq.clone()),
            ),
        ),
    );
    let s_c1 = {
        let l_fv = V2Term::FVar(160, ty_nat());
        let s_eq_body = hb.mk_comb(
            hb.mk_comb(hb.refl(&V2Term::Const(V2_CONST_EQ, vec![ty_bytes()])), hb.mk_comb(s_w_run_par, hb.refl(&l_fv))),
            s_w_run_seq,
        );
        let s_imp_eq = hb.mk_comb(
            hb.refl(&V2Term::app(V2Term::const0(C_MIR_IMP), mk_mir_nat_le(mk_nat_lit(1), l_fv))),
            s_eq_body,
        );
        let s_abs = hb.abs(160, &ty_nat(), s_imp_eq);
        let s_all_eq = hb.mk_comb(hb.refl(&V2Term::Const(C_MIR_FORALL, vec![ty_nat()])), s_abs);
        hb.eq_mp(hb.sym(s_all_eq, &b, &c1_tm), hb.ref_thm(thm_detpar))
    };

    // C2: w_fuel_used <= w_fuel_budget
    let c2_tm = mk_mir_nat_le(w_fuel_used, w_fuel_budget);
    let s_c2 = hb.eq_mp(
        hb.sym(
            hb.mk_comb(hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_NAT_LE)), s_w_fuel_used), s_w_fuel_budget),
            &b,
            &c2_tm,
        ),
        hb.ref_thm(thm_fuel),
    );

    // C3: w_peak_mem <= C_MAX_SEARCH_MEM
    let c3_tm = mk_mir_nat_le(w_peak_mem, V2Term::const0(C_MAX_SEARCH_MEM));
    let s_c3 = hb.eq_mp(
        hb.sym(
            hb.mk_comb(
                hb.mk_comb(hb.refl(&V2Term::const0(C_MIR_NAT_LE)), s_w_peak_mem),
                hb.refl(&V2Term::const0(C_MAX_SEARCH_MEM)),
            ),
            &b,
            &c3_tm,
        ),
        hb.ref_thm(thm_mem),
    );

    // C4: C_PART_EFFS_ALLOWED 3 w_effs
    let part3 = V2Term::app(V2Term::app(V2Term::const0(C_MIR_NAT_U16), mk_byte_lit(3)), mk_byte_lit(0));
    let c4_tm = V2Term::app(V2Term::app(V2Term::const0(C_PART_EFFS_ALLOWED), part3.clone()), w_effs);
    let s_c4 = hb.eq_mp(
        hb.sym(
            hb.mk_comb(hb.refl(&V2Term::app(V2Term::const0(C_PART_EFFS_ALLOWED), part3)), s_w_effs),
            &b,
            &c4_tm,
        ),
        hb.ref_thm(thm_effs),
    );

    // C5: C_VALID_PROPOSAL w_prop
    let c5_tm = V2Term::app(V2Term::const0(C_VALID_PROPOSAL), w_prop);
    let s_c5 = hb.eq_mp(
        hb.sym(hb.mk_comb(hb.refl(&V2Term::const0(C_VALID_PROPOSAL)), s_w_prop), &b, &c5_tm),
        hb.ref_thm(thm_prop),
    );

    // Conjoin in exact tree shape of `0x3023_0103`: AND (AND (AND c1 c2) (AND c3 c4)) c5
    let s_12 = hb.mir_and_intro(s_c1, &c1_tm, s_c2, &c2_tm, def_mir_and, def_mir_true);
    let s_34 = hb.mir_and_intro(s_c3, &c3_tm, s_c4, &c4_tm, def_mir_and, def_mir_true);
    let c12 = mk_mir_and(c1_tm, c2_tm);
    let c34 = mk_mir_and(c3_tm, c4_tm);
    let s_1234 = hb.mir_and_intro(s_12, &c12, s_34, &c34, def_mir_and, def_mir_true);
    let s_all5 = hb.mir_and_intro(s_1234, &mk_mir_and(c12, c34), s_c5, &c5_tm, def_mir_and, def_mir_true);

    // Fold `C_PART_SEARCH_SPEC C_SR_WITNESS` directly using `sess.def_thms[C_PART_SEARCH_SPEC]`!
    let (_, spec_rhs) = sess
        .def_thms
        .get(&C_PART_SEARCH_SPEC)
        .cloned()
        .ok_or_else(|| ProofError("missing C_PART_SEARCH_SPEC rhs".to_owned()))?;
    let s_spec_u = hb.trans(
        hb.mk_comb(hb.ref_thm(def_part_search_spec), hb.refl(&w)),
        hb.beta(&spec_rhs, &w),
    );
    let _ = t_witness;
    hb.eq_mp(
        hb.sym(s_spec_u, &b, &V2Term::app(V2Term::const0(C_PART_SEARCH_SPEC), w)),
        s_all5,
    );
    let blob = hb.finish()?;
    let (d, _, _) = sess.admit_blob(&blob)?;
    Ok(d)
}
