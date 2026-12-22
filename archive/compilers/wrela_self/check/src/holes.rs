//! `.hld2` Proof Draft format, untrusted HOL-W v2 step checker,
//! `0x02 EXTRACT_GOALS`, and `0x03 STITCH_PROOF` with the exact locked
//! 37-op MP gadget (Lock 2 §3.2).
//!
//! Zero `CORE_ADMIT` in `EXTRACT_GOALS`; `NoHoleReachesCore` invariant enforced
//! structurally (stitched output is pure `HOLB` v2 with zero `0x2E` records).

use std::collections::BTreeMap;
use std::fmt;

use holw_sdk::v2::{
    bytes_to_hex, canon_term, canon_type, decode_holb_v2, encode_holb_v2, hv2_holb, hv2_thm,
    print_hol_v2_term, print_hol_v2_type, Digest128, V2Holb, V2ProofOp, V2Record, V2Term, V2Type,
    MAX_PROOF_OPS, MAX_RECORDS, MAX_SUBST_LEN, MAX_TY_ARITY, TAG_OP_BASE, TAG_TM_ABS, TAG_TM_APP,
    TAG_TM_BVAR, TAG_TM_CONST, TAG_TM_FVAR, TAG_TY_APP, TAG_TY_VAR, V2_CONST_CHOICE, V2_CONST_EQ,
    V2_TY_FUN,
};

use crate::wire::{
    check_v2_header, digest_alg_json_field, hv2_hld2, hv2_hole, json_escape, write_v2_header,
    BinReader, BinWriter, WireError, MAGIC_HLD2,
};

pub const TAG_OP_HOLE: u8 = 0x2E;
pub const MAX_HOLE_LABEL_LEN: usize = 128;

// ============================================================================
// HLD2 Data Structures & Codec
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoleOp {
    pub hole_id: u32,
    pub hyps: Vec<u32>,
    pub concl: u32,
    pub label: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Hld2Record {
    V2(V2Record),
    Hole(HoleOp),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hld2Draft {
    pub records: Vec<Hld2Record>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoleError {
    pub code: &'static str,
    pub message: String,
}

impl HoleError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for HoleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for HoleError {}

impl From<WireError> for HoleError {
    fn from(e: WireError) -> Self {
        Self::new("E_DECODE", e.to_string())
    }
}

pub fn encode_hld2(draft: &Hld2Draft) -> Result<Vec<u8>, HoleError> {
    if draft.records.len() > MAX_RECORDS {
        return Err(HoleError::new("E_LIMIT", "HLD2 record count exceeded"));
    }
    let mut w = BinWriter::with_capacity(draft.records.len() * 12 + 16);
    write_v2_header(&mut w, MAGIC_HLD2);
    w.write_u32(draft.records.len() as u32);

    let (mut n_ty, mut n_tm, mut n_op) = (0u32, 0u32, 0u32);
    let mut next_hole_id = 0u32;

    for rec in &draft.records {
        match rec {
            Hld2Record::V2(v2r) => match v2r {
                V2Record::TyVar { var_id } => {
                    w.write_u8(TAG_TY_VAR);
                    w.write_u16(*var_id);
                    n_ty += 1;
                }
                V2Record::TyApp { ctor_ext, args } => {
                    if args.len() > MAX_TY_ARITY as usize {
                        return Err(HoleError::new("E_LIMIT", "TyApp arity > MAX_TY_ARITY"));
                    }
                    for &a in args {
                        if a >= n_ty {
                            return Err(HoleError::new("E_DECODE", "forward type ref"));
                        }
                    }
                    w.write_u8(TAG_TY_APP);
                    w.write_u32(*ctor_ext);
                    w.write_u16(args.len() as u16);
                    for &a in args {
                        w.write_u32(a);
                    }
                    n_ty += 1;
                }
                V2Record::TmBVar { idx, ty_idx } => {
                    if *ty_idx >= n_ty {
                        return Err(HoleError::new("E_DECODE", "forward type ref"));
                    }
                    w.write_u8(TAG_TM_BVAR);
                    w.write_u32(*idx);
                    w.write_u32(*ty_idx);
                    n_tm += 1;
                }
                V2Record::TmFVar { id, ty_idx } => {
                    if *ty_idx >= n_ty {
                        return Err(HoleError::new("E_DECODE", "forward type ref"));
                    }
                    w.write_u8(TAG_TM_FVAR);
                    w.write_u32(*id);
                    w.write_u32(*ty_idx);
                    n_tm += 1;
                }
                V2Record::TmConst { const_ext, ty_args } => {
                    if ty_args.len() > MAX_TY_ARITY as usize {
                        return Err(HoleError::new("E_LIMIT", "Const arity > MAX_TY_ARITY"));
                    }
                    for &a in ty_args {
                        if a >= n_ty {
                            return Err(HoleError::new("E_DECODE", "forward type ref"));
                        }
                    }
                    w.write_u8(TAG_TM_CONST);
                    w.write_u32(*const_ext);
                    w.write_u16(ty_args.len() as u16);
                    for &a in ty_args {
                        w.write_u32(a);
                    }
                    n_tm += 1;
                }
                V2Record::TmApp { fn_idx, arg_idx } => {
                    if *fn_idx >= n_tm || *arg_idx >= n_tm {
                        return Err(HoleError::new("E_DECODE", "forward term ref"));
                    }
                    w.write_u8(TAG_TM_APP);
                    w.write_u32(*fn_idx);
                    w.write_u32(*arg_idx);
                    n_tm += 1;
                }
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                } => {
                    if *dom_ty_idx >= n_ty || *body_tm_idx >= n_tm {
                        return Err(HoleError::new("E_DECODE", "forward ref in ABS"));
                    }
                    w.write_u8(TAG_TM_ABS);
                    w.write_u32(*dom_ty_idx);
                    w.write_u32(*body_tm_idx);
                    n_tm += 1;
                }
                V2Record::Op(op) => {
                    if matches!(op, V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. }) {
                        return Err(HoleError::new(
                            "E_DRAFT_DEFINES",
                            "DEF_CONST/DEF_TYPE forbidden in .hld2 draft",
                        ));
                    }
                    write_v2_op(&mut w, op, n_ty, n_tm, n_op)?;
                    n_op += 1;
                }
            },
            Hld2Record::Hole(h) => {
                if h.hole_id != next_hole_id {
                    return Err(HoleError::new(
                        "E_HOLE_ID",
                        format!("expected dense hole_id {next_hole_id}, got {}", h.hole_id),
                    ));
                }
                if h.label.len() > MAX_HOLE_LABEL_LEN
                    || !h.label.bytes().all(|b| (0x20..=0x7E).contains(&b))
                {
                    return Err(HoleError::new(
                        "E_DECODE",
                        "hole label must be <= 128 printable ASCII bytes",
                    ));
                }
                for &ht in &h.hyps {
                    if ht >= n_tm {
                        return Err(HoleError::new("E_DECODE", "forward hole hyp term ref"));
                    }
                }
                if h.concl >= n_tm {
                    return Err(HoleError::new("E_DECODE", "forward hole concl term ref"));
                }
                w.write_u8(TAG_OP_HOLE);
                w.write_u32(h.hole_id);
                w.write_u32(h.hyps.len() as u32);
                for &ht in &h.hyps {
                    w.write_u32(ht);
                }
                w.write_u32(h.concl);
                w.write_str(&h.label);
                next_hole_id += 1;
                n_op += 1;
            }
        }
    }
    Ok(w.into_bytes())
}

fn write_v2_op(
    w: &mut BinWriter,
    op: &V2ProofOp,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
) -> Result<(), HoleError> {
    let chk_ty = |i: u32| {
        if i >= n_ty {
            Err(HoleError::new("E_DECODE", "forward type ref in op"))
        } else {
            Ok(())
        }
    };
    let chk_tm = |i: u32| {
        if i >= n_tm {
            Err(HoleError::new("E_DECODE", "forward term ref in op"))
        } else {
            Ok(())
        }
    };
    let chk_st = |i: u32| {
        if i >= n_op {
            Err(HoleError::new("E_DECODE", "forward step ref in op"))
        } else {
            Ok(())
        }
    };
    match op {
        V2ProofOp::Refl { term } => {
            chk_tm(*term)?;
            w.write_u8(TAG_OP_BASE);
            w.write_u32(*term);
        }
        V2ProofOp::Trans { s1, s2 } => {
            chk_st(*s1)?;
            chk_st(*s2)?;
            w.write_u8(TAG_OP_BASE + 1);
            w.write_u32(*s1);
            w.write_u32(*s2);
        }
        V2ProofOp::MkComb { s1, s2 } => {
            chk_st(*s1)?;
            chk_st(*s2)?;
            w.write_u8(TAG_OP_BASE + 2);
            w.write_u32(*s1);
            w.write_u32(*s2);
        }
        V2ProofOp::Abs { fvar_id, ty, step } => {
            chk_ty(*ty)?;
            chk_st(*step)?;
            w.write_u8(TAG_OP_BASE + 3);
            w.write_u32(*fvar_id);
            w.write_u32(*ty);
            w.write_u32(*step);
        }
        V2ProofOp::Beta { abs_t, arg } => {
            chk_tm(*abs_t)?;
            chk_tm(*arg)?;
            w.write_u8(TAG_OP_BASE + 4);
            w.write_u32(*abs_t);
            w.write_u32(*arg);
        }
        V2ProofOp::Assume { prop } => {
            chk_tm(*prop)?;
            w.write_u8(TAG_OP_BASE + 5);
            w.write_u32(*prop);
        }
        V2ProofOp::EqMp { s_eq, s_p } => {
            chk_st(*s_eq)?;
            chk_st(*s_p)?;
            w.write_u8(TAG_OP_BASE + 6);
            w.write_u32(*s_eq);
            w.write_u32(*s_p);
        }
        V2ProofOp::DeductAntisym { s1, s2 } => {
            chk_st(*s1)?;
            chk_st(*s2)?;
            w.write_u8(TAG_OP_BASE + 7);
            w.write_u32(*s1);
            w.write_u32(*s2);
        }
        V2ProofOp::InstType { subst, step } => {
            if subst.len() > MAX_SUBST_LEN {
                return Err(HoleError::new("E_LIMIT", "subst len exceeded"));
            }
            chk_st(*step)?;
            w.write_u8(TAG_OP_BASE + 8);
            w.write_u32(subst.len() as u32);
            for &(v, t) in subst {
                chk_ty(t)?;
                w.write_u16(v);
                w.write_u32(t);
            }
            w.write_u32(*step);
        }
        V2ProofOp::InstTerm { subst, step } => {
            if subst.len() > MAX_SUBST_LEN {
                return Err(HoleError::new("E_LIMIT", "subst len exceeded"));
            }
            chk_st(*step)?;
            w.write_u8(TAG_OP_BASE + 9);
            w.write_u32(subst.len() as u32);
            for &(id, ty, tm) in subst {
                chk_ty(ty)?;
                chk_tm(tm)?;
                w.write_u32(id);
                w.write_u32(ty);
                w.write_u32(tm);
            }
            w.write_u32(*step);
        }
        V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. } => {
            return Err(HoleError::new(
                "E_DRAFT_DEFINES",
                "DEF_CONST/DEF_TYPE forbidden in draft",
            ));
        }
        V2ProofOp::Axiom { k } => {
            if *k > 2 {
                return Err(HoleError::new("E_DECODE", "invalid axiom index"));
            }
            w.write_u8(TAG_OP_BASE + 12);
            w.write_u8(*k);
        }
        V2ProofOp::RefThm { digest } => {
            w.write_u8(TAG_OP_BASE + 13);
            w.write_digest128(digest);
        }
    }
    Ok(())
}

pub fn decode_hld2(bytes: &[u8]) -> Result<Hld2Draft, HoleError> {
    let mut r = BinReader::new(bytes);
    check_v2_header(&mut r, MAGIC_HLD2, "HLD2")?;
    let n_records = r.read_u32("HLD2 n_records")? as usize;
    if n_records > MAX_RECORDS || n_records > r.remaining() {
        return Err(HoleError::new("E_DECODE", "invalid HLD2 record count"));
    }

    let mut records = Vec::with_capacity(n_records.min(4096));
    let (mut n_ty, mut n_tm, mut n_op) = (0u32, 0u32, 0u32);
    let mut next_hole_id = 0u32;

    for _ in 0..n_records {
        let tag = r.read_u8("HLD2 rec tag")?;
        let rec = match tag {
            TAG_TY_VAR => {
                let var_id = r.read_u16("TyVar")?;
                n_ty += 1;
                Hld2Record::V2(V2Record::TyVar { var_id })
            }
            TAG_TY_APP => {
                let ctor_ext = r.read_u32("TyApp.ctor")?;
                let n = r.read_u16("TyApp.arity")? as usize;
                if n > MAX_TY_ARITY as usize {
                    return Err(HoleError::new("E_LIMIT", "TyApp arity > MAX_TY_ARITY"));
                }
                let mut args = Vec::with_capacity(n);
                for _ in 0..n {
                    let a = r.read_u32("TyApp.arg")?;
                    if a >= n_ty {
                        return Err(HoleError::new("E_DECODE", "forward type ref"));
                    }
                    args.push(a);
                }
                n_ty += 1;
                Hld2Record::V2(V2Record::TyApp { ctor_ext, args })
            }
            TAG_TM_BVAR => {
                let idx = r.read_u32("TmBVar.idx")?;
                let ty_idx = r.read_u32("TmBVar.ty")?;
                if ty_idx >= n_ty {
                    return Err(HoleError::new("E_DECODE", "forward type ref"));
                }
                n_tm += 1;
                Hld2Record::V2(V2Record::TmBVar { idx, ty_idx })
            }
            TAG_TM_FVAR => {
                let id = r.read_u32("TmFVar.id")?;
                let ty_idx = r.read_u32("TmFVar.ty")?;
                if ty_idx >= n_ty {
                    return Err(HoleError::new("E_DECODE", "forward type ref"));
                }
                n_tm += 1;
                Hld2Record::V2(V2Record::TmFVar { id, ty_idx })
            }
            TAG_TM_CONST => {
                let const_ext = r.read_u32("TmConst.ext")?;
                let n = r.read_u16("TmConst.arity")? as usize;
                if n > MAX_TY_ARITY as usize {
                    return Err(HoleError::new("E_LIMIT", "Const arity > MAX_TY_ARITY"));
                }
                let mut ty_args = Vec::with_capacity(n);
                for _ in 0..n {
                    let a = r.read_u32("TmConst.arg")?;
                    if a >= n_ty {
                        return Err(HoleError::new("E_DECODE", "forward type ref"));
                    }
                    ty_args.push(a);
                }
                n_tm += 1;
                Hld2Record::V2(V2Record::TmConst { const_ext, ty_args })
            }
            TAG_TM_APP => {
                let fn_idx = r.read_u32("TmApp.fn")?;
                let arg_idx = r.read_u32("TmApp.arg")?;
                if fn_idx >= n_tm || arg_idx >= n_tm {
                    return Err(HoleError::new("E_DECODE", "forward term ref"));
                }
                n_tm += 1;
                Hld2Record::V2(V2Record::TmApp { fn_idx, arg_idx })
            }
            TAG_TM_ABS => {
                let dom_ty_idx = r.read_u32("TmAbs.dom")?;
                let body_tm_idx = r.read_u32("TmAbs.body")?;
                if dom_ty_idx >= n_ty || body_tm_idx >= n_tm {
                    return Err(HoleError::new("E_DECODE", "forward ref in ABS"));
                }
                n_tm += 1;
                Hld2Record::V2(V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                })
            }
            0x20..=0x2D => {
                if (n_op as usize) >= MAX_PROOF_OPS {
                    return Err(HoleError::new("E_LIMIT", "op count exceeded"));
                }
                let op_code = tag - TAG_OP_BASE;
                if op_code == 10 || op_code == 11 {
                    return Err(HoleError::new(
                        "E_DRAFT_DEFINES",
                        "DEF_CONST/DEF_TYPE forbidden in .hld2 draft",
                    ));
                }
                let op = read_v2_op(&mut r, op_code, n_ty, n_tm, n_op)?;
                n_op += 1;
                Hld2Record::V2(V2Record::Op(op))
            }
            TAG_OP_HOLE => {
                if (n_op as usize) >= MAX_PROOF_OPS {
                    return Err(HoleError::new("E_LIMIT", "op count exceeded"));
                }
                let hole_id = r.read_u32("HOLE.id")?;
                if hole_id != next_hole_id {
                    return Err(HoleError::new(
                        "E_HOLE_ID",
                        format!("non-dense hole_id {hole_id}, expected {next_hole_id}"),
                    ));
                }
                let n_hyps = r.read_u32("HOLE.n_hyps")? as usize;
                if n_hyps > 1024 {
                    return Err(HoleError::new("E_LIMIT", "too many hole hyps"));
                }
                let mut hyps = Vec::with_capacity(n_hyps);
                for _ in 0..n_hyps {
                    let ht = r.read_u32("HOLE.hyp")?;
                    if ht >= n_tm {
                        return Err(HoleError::new("E_DECODE", "forward hole hyp ref"));
                    }
                    hyps.push(ht);
                }
                let concl = r.read_u32("HOLE.concl")?;
                if concl >= n_tm {
                    return Err(HoleError::new("E_DECODE", "forward hole concl ref"));
                }
                let label = r.read_str(MAX_HOLE_LABEL_LEN, "HOLE.label")?;
                if !label.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
                    return Err(HoleError::new("E_DECODE", "non-printable hole label"));
                }
                next_hole_id += 1;
                n_op += 1;
                Hld2Record::Hole(HoleOp {
                    hole_id,
                    hyps,
                    concl,
                    label,
                })
            }
            other => {
                return Err(HoleError::new(
                    "E_DECODE",
                    format!("unknown HLD2 record tag 0x{other:02x}"),
                ));
            }
        };
        records.push(rec);
    }
    r.expect_eof()?;
    Ok(Hld2Draft { records })
}

fn read_v2_op(
    r: &mut BinReader<'_>,
    op_code: u8,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
) -> Result<V2ProofOp, HoleError> {
    let chk_ty = |i: u32| {
        if i >= n_ty {
            Err(HoleError::new("E_DECODE", "forward type ref"))
        } else {
            Ok(())
        }
    };
    let chk_tm = |i: u32| {
        if i >= n_tm {
            Err(HoleError::new("E_DECODE", "forward term ref"))
        } else {
            Ok(())
        }
    };
    let chk_st = |i: u32| {
        if i >= n_op {
            Err(HoleError::new("E_DECODE", "forward step ref"))
        } else {
            Ok(())
        }
    };
    Ok(match op_code {
        0 => {
            let term = r.read_u32("Refl.term")?;
            chk_tm(term)?;
            V2ProofOp::Refl { term }
        }
        1 => {
            let s1 = r.read_u32("Trans.s1")?;
            let s2 = r.read_u32("Trans.s2")?;
            chk_st(s1)?;
            chk_st(s2)?;
            V2ProofOp::Trans { s1, s2 }
        }
        2 => {
            let s1 = r.read_u32("MkComb.s1")?;
            let s2 = r.read_u32("MkComb.s2")?;
            chk_st(s1)?;
            chk_st(s2)?;
            V2ProofOp::MkComb { s1, s2 }
        }
        3 => {
            let fvar_id = r.read_u32("Abs.fvar")?;
            let ty = r.read_u32("Abs.ty")?;
            let step = r.read_u32("Abs.step")?;
            chk_ty(ty)?;
            chk_st(step)?;
            V2ProofOp::Abs { fvar_id, ty, step }
        }
        4 => {
            let abs_t = r.read_u32("Beta.abs")?;
            let arg = r.read_u32("Beta.arg")?;
            chk_tm(abs_t)?;
            chk_tm(arg)?;
            V2ProofOp::Beta { abs_t, arg }
        }
        5 => {
            let prop = r.read_u32("Assume.prop")?;
            chk_tm(prop)?;
            V2ProofOp::Assume { prop }
        }
        6 => {
            let s_eq = r.read_u32("EqMp.s_eq")?;
            let s_p = r.read_u32("EqMp.s_p")?;
            chk_st(s_eq)?;
            chk_st(s_p)?;
            V2ProofOp::EqMp { s_eq, s_p }
        }
        7 => {
            let s1 = r.read_u32("Deduct.s1")?;
            let s2 = r.read_u32("Deduct.s2")?;
            chk_st(s1)?;
            chk_st(s2)?;
            V2ProofOp::DeductAntisym { s1, s2 }
        }
        8 => {
            let n = r.read_u32("InstType.n")? as usize;
            if n > MAX_SUBST_LEN {
                return Err(HoleError::new("E_LIMIT", "InstType subst len"));
            }
            let mut subst = Vec::with_capacity(n);
            for _ in 0..n {
                let v = r.read_u16("InstType.v")?;
                let t = r.read_u32("InstType.t")?;
                chk_ty(t)?;
                subst.push((v, t));
            }
            let step = r.read_u32("InstType.step")?;
            chk_st(step)?;
            V2ProofOp::InstType { subst, step }
        }
        9 => {
            let n = r.read_u32("InstTerm.n")? as usize;
            if n > MAX_SUBST_LEN {
                return Err(HoleError::new("E_LIMIT", "InstTerm subst len"));
            }
            let mut subst = Vec::with_capacity(n);
            for _ in 0..n {
                let id = r.read_u32("InstTerm.id")?;
                let ty = r.read_u32("InstTerm.ty")?;
                let tm = r.read_u32("InstTerm.tm")?;
                chk_ty(ty)?;
                chk_tm(tm)?;
                subst.push((id, ty, tm));
            }
            let step = r.read_u32("InstTerm.step")?;
            chk_st(step)?;
            V2ProofOp::InstTerm { subst, step }
        }
        12 => {
            let k = r.read_u8("Axiom.k")?;
            if k > 2 {
                return Err(HoleError::new("E_DECODE", "Axiom.k > 2"));
            }
            V2ProofOp::Axiom { k }
        }
        13 => {
            let digest = r.read_digest128("RefThm.digest")?;
            V2ProofOp::RefThm { digest }
        }
        _ => return Err(HoleError::new("E_DECODE", "unsupported op in draft")),
    })
}

// ============================================================================
// HOL-W v2 Primitive Logical Combinators (Lock 1 §1.2)
// ============================================================================

pub fn ty_bool() -> V2Type {
    V2Type::bool_ty()
}

pub fn ty_fun(a: V2Type, b: V2Type) -> V2Type {
    V2Type::fun_ty(a, b)
}

pub fn tm_ident_bool() -> V2Term {
    V2Term::abs(ty_bool(), V2Term::BVar(0, ty_bool()))
}

pub fn tm_k_bool() -> V2Term {
    V2Term::abs(ty_bool(), V2Term::abs(ty_bool(), V2Term::BVar(0, ty_bool())))
}

pub fn tm_true() -> V2Term {
    let i = tm_ident_bool();
    V2Term::eq_typed(ty_fun(ty_bool(), ty_bool()), i.clone(), i)
}

fn shift_bvars(tm: &V2Term, delta: u32, cutoff: u32) -> V2Term {
    match tm {
        V2Term::BVar(idx, ty) => {
            if *idx >= cutoff {
                V2Term::BVar(*idx + delta, ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, x) => V2Term::app(
            shift_bvars(f, delta, cutoff),
            shift_bvars(x, delta, cutoff),
        ),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), shift_bvars(body, delta, cutoff + 1)),
    }
}

pub fn tm_and(p: V2Term, q: V2Term) -> V2Term {
    let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
    let f = V2Term::BVar(0, bbb.clone());
    let ps = shift_bvars(&p, 1, 0);
    let qs = shift_bvars(&q, 1, 0);
    let l = V2Term::abs(bbb.clone(), V2Term::app(V2Term::app(f.clone(), ps), qs));
    let t = tm_true();
    let r = V2Term::abs(bbb.clone(), V2Term::app(V2Term::app(f, t.clone()), t));
    V2Term::eq_typed(ty_fun(bbb, ty_bool()), l, r)
}

pub fn tm_imp(p: V2Term, q: V2Term) -> V2Term {
    V2Term::eq_typed(ty_bool(), tm_and(p.clone(), q), p)
}

pub fn tm_curried_imp(hyps: &[V2Term], concl: V2Term) -> V2Term {
    let mut cur = concl;
    for h in hyps.iter().rev() {
        cur = tm_imp(h.clone(), cur);
    }
    cur
}

fn split_eq_v2(tm: &V2Term) -> Option<(&V2Type, &V2Term, &V2Term)> {
    if let V2Term::App(f, r) = tm {
        if let V2Term::App(c, l) = f.as_ref() {
            if let V2Term::Const(V2_CONST_EQ, ty_args) = c.as_ref() {
                if ty_args.len() == 1 {
                    return Some((&ty_args[0], l.as_ref(), r.as_ref()));
                }
            }
        }
    }
    None
}

fn bvar_depth(tm: &V2Term) -> u32 {
    match tm {
        V2Term::BVar(idx, _) => idx + 1,
        V2Term::FVar(_, _) | V2Term::Const(_, _) => 0,
        V2Term::App(f, x) => bvar_depth(f).max(bvar_depth(x)),
        V2Term::Abs(_, body) => bvar_depth(body).saturating_sub(1),
    }
}

fn ty_key(ty: &V2Type) -> Vec<u8> {
    canon_type(ty).unwrap_or_default()
}

fn tm_key(tm: &V2Term) -> Vec<u8> {
    canon_term(tm).unwrap_or_default()
}

fn collect_fvars(tm: &V2Term, out: &mut BTreeMap<(u32, Vec<u8>), V2Type>) {
    match tm {
        V2Term::BVar(_, _) | V2Term::Const(_, _) => {}
        V2Term::FVar(id, ty) => {
            out.insert((*id, ty_key(ty)), ty.clone());
        }
        V2Term::App(f, x) => {
            collect_fvars(f, out);
            collect_fvars(x, out);
        }
        V2Term::Abs(_, body) => collect_fvars(body, out),
    }
}

fn subst_ty_in_type(ty: &V2Type, map: &BTreeMap<u16, V2Type>) -> V2Type {
    match ty {
        V2Type::Var(v) => map.get(v).cloned().unwrap_or(V2Type::Var(*v)),
        V2Type::App(c, args) => V2Type::App(
            *c,
            args.iter().map(|a| subst_ty_in_type(a, map)).collect(),
        ),
    }
}

fn subst_ty_in_term(tm: &V2Term, map: &BTreeMap<u16, V2Type>) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => V2Term::BVar(*i, subst_ty_in_type(ty, map)),
        V2Term::FVar(id, ty) => V2Term::FVar(*id, subst_ty_in_type(ty, map)),
        V2Term::Const(ext, args) => V2Term::Const(
            *ext,
            args.iter().map(|a| subst_ty_in_type(a, map)).collect(),
        ),
        V2Term::App(f, x) => V2Term::app(subst_ty_in_term(f, map), subst_ty_in_term(x, map)),
        V2Term::Abs(dom, body) => {
            V2Term::abs(subst_ty_in_type(dom, map), subst_ty_in_term(body, map))
        }
    }
}

fn subst_term_in_term(tm: &V2Term, map: &BTreeMap<(u32, Vec<u8>), V2Term>) -> V2Term {
    match tm {
        V2Term::BVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::FVar(id, ty) => map
            .get(&(*id, ty_key(ty)))
            .cloned()
            .unwrap_or_else(|| tm.clone()),
        V2Term::App(f, x) => V2Term::app(subst_term_in_term(f, map), subst_term_in_term(x, map)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), subst_term_in_term(body, map)),
    }
}

fn abstract_fvar(tm: &V2Term, fvar_id: u32, fvar_ty: &V2Type, lvl: u32) -> V2Term {
    match tm {
        V2Term::BVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::FVar(id, ty) if *id == fvar_id && ty == fvar_ty => {
            V2Term::BVar(lvl, fvar_ty.clone())
        }
        V2Term::FVar(_, _) => tm.clone(),
        V2Term::App(f, x) => V2Term::app(
            abstract_fvar(f, fvar_id, fvar_ty, lvl),
            abstract_fvar(x, fvar_id, fvar_ty, lvl),
        ),
        V2Term::Abs(dom, body) => {
            V2Term::abs(dom.clone(), abstract_fvar(body, fvar_id, fvar_ty, lvl + 1))
        }
    }
}

fn inst_bvar(tm: &V2Term, arg: &V2Term, lvl: u32) -> V2Term {
    match tm {
        V2Term::BVar(idx, ty) => {
            if *idx == lvl {
                arg.clone()
            } else if *idx > lvl {
                V2Term::BVar(*idx - 1, ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, x) => V2Term::app(inst_bvar(f, arg, lvl), inst_bvar(x, arg, lvl)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), inst_bvar(body, arg, lvl + 1)),
    }
}

fn infer_type_basic(tm: &V2Term) -> Result<V2Type, HoleError> {
    match tm {
        V2Term::BVar(_, ty) | V2Term::FVar(_, ty) => Ok(ty.clone()),
        V2Term::Const(V2_CONST_EQ, args) if args.len() == 1 => {
            let a = args[0].clone();
            Ok(ty_fun(a.clone(), ty_fun(a, ty_bool())))
        }
        V2Term::Const(V2_CONST_CHOICE, args) if args.len() == 1 => {
            let a = args[0].clone();
            Ok(ty_fun(ty_fun(a.clone(), ty_bool()), a))
        }
        V2Term::Const(_, _) => Ok(ty_bool()),
        V2Term::App(f, _) => match infer_type_basic(f)? {
            V2Type::App(V2_TY_FUN, args) if args.len() == 2 => Ok(args[1].clone()),
            _ => Err(HoleError::new("E_TYPE", "App on non-function term")),
        },
        V2Term::Abs(dom, body) => Ok(ty_fun(dom.clone(), infer_type_basic(body)?)),
    }
}

fn axiom_term(k: u8) -> Result<V2Term, HoleError> {
    match k {
        0 => {
            let t0 = V2Type::Var(0);
            let t1 = V2Type::Var(1);
            let ft = ty_fun(t0.clone(), t1);
            let f = V2Term::FVar(0, ft.clone());
            let lhs = V2Term::abs(t0.clone(), V2Term::app(f.clone(), V2Term::BVar(0, t0)));
            Ok(V2Term::eq_typed(ft, lhs, f))
        }
        1 => {
            let t0 = V2Type::Var(0);
            let pb = ty_fun(t0.clone(), ty_bool());
            let p = V2Term::FVar(0, pb);
            let x = V2Term::FVar(1, t0.clone());
            let px = V2Term::app(p.clone(), x);
            let cp = V2Term::app(V2Term::Const(V2_CONST_CHOICE, vec![t0]), p.clone());
            let pcp = V2Term::app(p, cp);
            Ok(tm_imp(px, pcp))
        }
        2 => {
            let ind = V2Type::ind_ty();
            let ii = ty_fun(ind.clone(), ind.clone());
            let f = V2Term::FVar(0, ii.clone());
            let x = V2Term::FVar(1, ind.clone());
            let y = V2Term::FVar(2, ind.clone());
            let fx = V2Term::app(f.clone(), x.clone());
            let fy = V2Term::app(f.clone(), y.clone());
            let inj_body = tm_imp(
                V2Term::eq_typed(ind.clone(), fx.clone(), fy),
                V2Term::eq_typed(ind.clone(), x.clone(), y.clone()),
            );
            let mk_fa = |fid: u32, fty: V2Type, bd: V2Term| {
                let l = V2Term::abs(fty.clone(), abstract_fvar(&bd, fid, &fty, 0));
                let r = V2Term::abs(fty.clone(), tm_true());
                V2Term::eq_typed(ty_fun(fty, ty_bool()), l, r)
            };
            let mk_ex = |fid: u32, fty: V2Type, bd: V2Term, qid: u32| {
                let q = V2Term::FVar(qid, ty_bool());
                let fa = mk_fa(fid, fty, tm_imp(bd, q.clone()));
                mk_fa(qid, ty_bool(), tm_imp(fa, q))
            };
            let inj = mk_fa(1, ind.clone(), mk_fa(2, ind.clone(), inj_body));
            let ex = mk_ex(1, ind.clone(), V2Term::eq_typed(ind.clone(), fx, y), 10);
            let surj = mk_fa(2, ind.clone(), ex);
            let fls = V2Term::eq_typed(
                ty_fun(ty_bool(), ty_bool()),
                tm_ident_bool(),
                V2Term::abs(ty_bool(), tm_true()),
            );
            let both = tm_and(inj, tm_imp(surj, fls));
            Ok(mk_ex(0, ii, both, 11))
        }
        _ => Err(HoleError::new("E_DECODE", "invalid axiom index")),
    }
}

// ============================================================================
// Untrusted HOL-W v2 Step Checker (for EXTRACT_GOALS & STITCH_PROOF)
// ============================================================================

#[derive(Debug, Clone)]
struct StepSeq {
    /// Hyps keyed by canonical term bytes for deterministic portable order.
    hyps: BTreeMap<Vec<u8>, V2Term>,
    concl: V2Term,
}

fn check_step_op<F>(
    op: &V2ProofOp,
    tys: &[V2Type],
    tms: &[V2Term],
    steps: &[StepSeq],
    resolve_ref: &mut F,
) -> Result<StepSeq, HoleError>
where
    F: FnMut(&Digest128) -> Result<V2Term, HoleError>,
{
    match op {
        V2ProofOp::Refl { term } => {
            let t = &tms[*term as usize];
            if bvar_depth(t) != 0 {
                return Err(HoleError::new("E_RULE", "REFL on open bvar term"));
            }
            let ty = infer_type_basic(t)?;
            Ok(StepSeq {
                hyps: BTreeMap::new(),
                concl: V2Term::eq_typed(ty, t.clone(), t.clone()),
            })
        }
        V2ProofOp::Assume { prop } => {
            let p = &tms[*prop as usize];
            if bvar_depth(p) != 0 {
                return Err(HoleError::new("E_RULE", "ASSUME on open bvar term"));
            }
            let ty = infer_type_basic(p)?;
            if ty != ty_bool() {
                return Err(HoleError::new("E_TYPE", "ASSUME prop not bool"));
            }
            let mut hyps = BTreeMap::new();
            let c = canon_term(p).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
            hyps.insert(c, p.clone());
            Ok(StepSeq {
                hyps,
                concl: p.clone(),
            })
        }
        V2ProofOp::Trans { s1, s2 } => {
            let a = &steps[*s1 as usize];
            let b = &steps[*s2 as usize];
            let (ty1, l1, r1) =
                split_eq_v2(&a.concl).ok_or_else(|| HoleError::new("E_RULE", "TRANS s1 not eq"))?;
            let (_, l2, r2) =
                split_eq_v2(&b.concl).ok_or_else(|| HoleError::new("E_RULE", "TRANS s2 not eq"))?;
            if r1 != l2 {
                return Err(HoleError::new("E_RULE", "TRANS middle terms differ"));
            }
            let mut hyps = a.hyps.clone();
            for (k, v) in &b.hyps {
                hyps.insert(k.clone(), v.clone());
            }
            Ok(StepSeq {
                hyps,
                concl: V2Term::eq_typed(ty1.clone(), l1.clone(), r2.clone()),
            })
        }
        V2ProofOp::MkComb { s1, s2 } => {
            let a = &steps[*s1 as usize];
            let b = &steps[*s2 as usize];
            let (fty, fl, fr) = split_eq_v2(&a.concl)
                .ok_or_else(|| HoleError::new("E_RULE", "MK_COMB s1 not eq"))?;
            let (_, al, ar) = split_eq_v2(&b.concl)
                .ok_or_else(|| HoleError::new("E_RULE", "MK_COMB s2 not eq"))?;
            let cod = match fty {
                V2Type::App(V2_TY_FUN, args) if args.len() == 2 => args[1].clone(),
                _ => return Err(HoleError::new("E_TYPE", "MK_COMB lhs not function eq")),
            };
            let mut hyps = a.hyps.clone();
            for (k, v) in &b.hyps {
                hyps.insert(k.clone(), v.clone());
            }
            Ok(StepSeq {
                hyps,
                concl: V2Term::eq_typed(
                    cod,
                    V2Term::app(fl.clone(), al.clone()),
                    V2Term::app(fr.clone(), ar.clone()),
                ),
            })
        }
        V2ProofOp::Abs { fvar_id, ty, step } => {
            let s = &steps[*step as usize];
            let fty = &tys[*ty as usize];
            let (bty, l, r) =
                split_eq_v2(&s.concl).ok_or_else(|| HoleError::new("E_RULE", "ABS step not eq"))?;
            let fty_k = ty_key(fty);
            for h in s.hyps.values() {
                let mut fvs = BTreeMap::new();
                collect_fvars(h, &mut fvs);
                if fvs.contains_key(&(*fvar_id, fty_k.clone())) {
                    return Err(HoleError::new("E_RULE", "ABS var free in hyps"));
                }
            }
            let ll = V2Term::abs(fty.clone(), abstract_fvar(l, *fvar_id, fty, 0));
            let rr = V2Term::abs(fty.clone(), abstract_fvar(r, *fvar_id, fty, 0));
            Ok(StepSeq {
                hyps: s.hyps.clone(),
                concl: V2Term::eq_typed(ty_fun(fty.clone(), bty.clone()), ll, rr),
            })
        }
        V2ProofOp::Beta { abs_t, arg } => {
            let a = &tms[*abs_t as usize];
            let x = &tms[*arg as usize];
            if bvar_depth(a) != 0 || bvar_depth(x) != 0 {
                return Err(HoleError::new("E_RULE", "BETA on open bvar term"));
            }
            match a {
                V2Term::Abs(dom, body) => {
                    let xty = infer_type_basic(x)?;
                    if &xty != dom {
                        return Err(HoleError::new("E_TYPE", "BETA arg type mismatch"));
                    }
                    let rhs = inst_bvar(body, x, 0);
                    let rty = infer_type_basic(&rhs)?;
                    Ok(StepSeq {
                        hyps: BTreeMap::new(),
                        concl: V2Term::eq_typed(rty, V2Term::app(a.clone(), x.clone()), rhs),
                    })
                }
                _ => Err(HoleError::new("E_RULE", "BETA lhs not Abs")),
            }
        }
        V2ProofOp::EqMp { s_eq, s_p } => {
            let eq = &steps[*s_eq as usize];
            let p = &steps[*s_p as usize];
            let (_, l, r) = split_eq_v2(&eq.concl)
                .ok_or_else(|| HoleError::new("E_RULE", "EQ_MP s_eq not eq"))?;
            if l != &p.concl {
                return Err(HoleError::new("E_RULE", "EQ_MP lhs mismatch"));
            }
            let mut hyps = eq.hyps.clone();
            for (k, v) in &p.hyps {
                hyps.insert(k.clone(), v.clone());
            }
            Ok(StepSeq {
                hyps,
                concl: r.clone(),
            })
        }
        V2ProofOp::DeductAntisym { s1, s2 } => {
            let a = &steps[*s1 as usize];
            let b = &steps[*s2 as usize];
            let ca = canon_term(&a.concl).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
            let cb = canon_term(&b.concl).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
            let mut hyps = BTreeMap::new();
            for (k, v) in &a.hyps {
                if k != &cb {
                    hyps.insert(k.clone(), v.clone());
                }
            }
            for (k, v) in &b.hyps {
                if k != &ca {
                    hyps.insert(k.clone(), v.clone());
                }
            }
            Ok(StepSeq {
                hyps,
                concl: V2Term::eq_typed(ty_bool(), a.concl.clone(), b.concl.clone()),
            })
        }
        V2ProofOp::InstType { subst, step } => {
            let s = &steps[*step as usize];
            let mut map = BTreeMap::new();
            for &(v, ti) in subst {
                if map.insert(v, tys[ti as usize].clone()).is_some() {
                    return Err(HoleError::new("E_DUPLICATE", "duplicate tyvar in INST_TYPE"));
                }
            }
            let mut hyps = BTreeMap::new();
            for h in s.hyps.values() {
                let nh = subst_ty_in_term(h, &map);
                let c = canon_term(&nh).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
                hyps.insert(c, nh);
            }
            Ok(StepSeq {
                hyps,
                concl: subst_ty_in_term(&s.concl, &map),
            })
        }
        V2ProofOp::InstTerm { subst, step } => {
            let s = &steps[*step as usize];
            let mut map = BTreeMap::new();
            for &(id, ti, tmi) in subst {
                let fty = &tys[ti as usize];
                let repl = tms[tmi as usize].clone();
                if bvar_depth(&repl) != 0 {
                    return Err(HoleError::new("E_RULE", "INST_TERM open repl"));
                }
                if map.insert((id, ty_key(fty)), repl).is_some() {
                    return Err(HoleError::new("E_DUPLICATE", "duplicate fvar in INST_TERM"));
                }
            }
            let mut hyps = BTreeMap::new();
            for h in s.hyps.values() {
                let nh = subst_term_in_term(h, &map);
                let c = canon_term(&nh).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
                hyps.insert(c, nh);
            }
            Ok(StepSeq {
                hyps,
                concl: subst_term_in_term(&s.concl, &map),
            })
        }
        V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. } => Err(HoleError::new(
            "E_FRAGMENT_DEFINES",
            "DEF_CONST/DEF_TYPE forbidden in drafts/fragments",
        )),
        V2ProofOp::Axiom { k } => Ok(StepSeq {
            hyps: BTreeMap::new(),
            concl: axiom_term(*k)?,
        }),
        V2ProofOp::RefThm { digest } => {
            let concl = resolve_ref(digest)?;
            Ok(StepSeq {
                hyps: BTreeMap::new(),
                concl,
            })
        }
    }
}

// ============================================================================
// 0x02 EXTRACT_GOALS (Lock 2 §3.2, §6.2 — ZERO CORE_ADMIT)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedHole {
    pub hole_id: u32,
    pub label: String,
    pub op_index: u32,
    pub hole_digest: Digest128,
    pub hyps: Vec<V2Term>,
    pub hyps_canon: Vec<Vec<u8>>,
    pub concl: V2Term,
    pub concl_canon: Vec<u8>,
    pub required_fragment_goal: V2Term,
    pub free_vars: Vec<(u32, V2Type)>,
    pub forbidden_abs_vars: Vec<(u32, V2Type)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoalsReport {
    pub draft_digest: Digest128,
    pub skeleton_valid: bool,
    pub total_ops: u32,
    pub top_goal: V2Term,
    pub holes: Vec<ExtractedHole>,
}

impl GoalsReport {
    pub fn render_json(&self, fuel_used: u64) -> String {
        let mut top_s = String::new();
        print_hol_v2_term(&self.top_goal, &mut top_s);

        let holes_json: Vec<String> = self
            .holes
            .iter()
            .map(|h| {
                let hyps_s: Vec<String> = h
                    .hyps
                    .iter()
                    .map(|t| {
                        let mut s = String::new();
                        print_hol_v2_term(t, &mut s);
                        json_escape(&s)
                    })
                    .collect();
                let hyps_hex: Vec<String> = h
                    .hyps_canon
                    .iter()
                    .map(|b| json_escape(&bytes_to_hex(b)))
                    .collect();
                let mut cs = String::new();
                print_hol_v2_term(&h.concl, &mut cs);
                let mut req_s = String::new();
                print_hol_v2_term(&h.required_fragment_goal, &mut req_s);
                let fvs: Vec<String> = h
                    .free_vars
                    .iter()
                    .map(|(id, ty)| {
                        let mut ts = String::new();
                        print_hol_v2_type(ty, &mut ts);
                        format!("[{id},{}]", json_escape(&ts))
                    })
                    .collect();
                let forb: Vec<String> = h
                    .forbidden_abs_vars
                    .iter()
                    .map(|(id, ty)| {
                        let mut ts = String::new();
                        print_hol_v2_type(ty, &mut ts);
                        format!("[{id},{}]", json_escape(&ts))
                    })
                    .collect();
                format!(
                    "{{\"hole_id\":{},\"label\":{},\"op_index\":{},\"hole_digest\":{},\"hyps\":[{}],\"hyps_canon_hex\":[{}],\"concl\":{},\"concl_canon_hex\":{},\"required_fragment_goal\":{},\"free_vars\":[{}],\"forbidden_abs_vars\":[{}],\"top_catalog_matches\":[]}}",
                    h.hole_id,
                    json_escape(&h.label),
                    h.op_index,
                    json_escape(&h.hole_digest.to_hex()),
                    hyps_s.join(","),
                    hyps_hex.join(","),
                    json_escape(&cs),
                    json_escape(&bytes_to_hex(&h.concl_canon)),
                    json_escape(&req_s),
                    fvs.join(","),
                    forb.join(","),
                )
            })
            .collect();

        format!(
            "{{\"schema_version\":1,\"digest_alg\":{},\"draft_digest\":{},\"skeleton_valid\":{},\"total_ops\":{},\"top_goal\":{},\"holes\":[{}],\"error\":null,\"fuel_used\":{}}}\n",
            json_escape(digest_alg_json_field()),
            json_escape(&self.draft_digest.to_hex()),
            self.skeleton_valid,
            self.total_ops,
            json_escape(&top_s),
            holes_json.join(","),
            fuel_used
        )
    }
}

pub fn extract_goals<F>(hld2_bytes: &[u8], mut resolve_ref: F) -> Result<GoalsReport, HoleError>
where
    F: FnMut(&Digest128) -> Result<V2Term, HoleError>,
{
    let draft_digest = hv2_hld2(hld2_bytes);
    let draft = decode_hld2(hld2_bytes)?;

    let mut tys: Vec<V2Type> = Vec::new();
    let mut tms: Vec<V2Term> = Vec::new();
    let mut steps: Vec<StepSeq> = Vec::new();
    let mut holes: Vec<ExtractedHole> = Vec::new();

    for rec in &draft.records {
        match rec {
            Hld2Record::V2(V2Record::TyVar { var_id }) => tys.push(V2Type::Var(*var_id)),
            Hld2Record::V2(V2Record::TyApp { ctor_ext, args }) => {
                let a = args.iter().map(|&i| tys[i as usize].clone()).collect();
                tys.push(V2Type::App(*ctor_ext, a));
            }
            Hld2Record::V2(V2Record::TmBVar { idx, ty_idx }) => {
                tms.push(V2Term::BVar(*idx, tys[*ty_idx as usize].clone()));
            }
            Hld2Record::V2(V2Record::TmFVar { id, ty_idx }) => {
                tms.push(V2Term::FVar(*id, tys[*ty_idx as usize].clone()));
            }
            Hld2Record::V2(V2Record::TmConst { const_ext, ty_args }) => {
                let a = ty_args.iter().map(|&i| tys[i as usize].clone()).collect();
                tms.push(V2Term::Const(*const_ext, a));
            }
            Hld2Record::V2(V2Record::TmApp { fn_idx, arg_idx }) => {
                tms.push(V2Term::app(
                    tms[*fn_idx as usize].clone(),
                    tms[*arg_idx as usize].clone(),
                ));
            }
            Hld2Record::V2(V2Record::TmAbs {
                dom_ty_idx,
                body_tm_idx,
            }) => {
                tms.push(V2Term::abs(
                    tys[*dom_ty_idx as usize].clone(),
                    tms[*body_tm_idx as usize].clone(),
                ));
            }
            Hld2Record::V2(V2Record::Op(op)) => {
                let seq = check_step_op(op, &tys, &tms, &steps, &mut resolve_ref)?;
                steps.push(seq);
            }
            Hld2Record::Hole(h) => {
                let op_index = steps.len() as u32;
                let concl = tms[h.concl as usize].clone();
                if bvar_depth(&concl) != 0 || infer_type_basic(&concl)? != ty_bool() {
                    return Err(HoleError::new(
                        "E_HOLE_TYPE",
                        "hole conclusion must be closed bool",
                    ));
                }
                let mut hyp_map: BTreeMap<Vec<u8>, V2Term> = BTreeMap::new();
                for &hi in &h.hyps {
                    let ht = tms[hi as usize].clone();
                    if bvar_depth(&ht) != 0 || infer_type_basic(&ht)? != ty_bool() {
                        return Err(HoleError::new(
                            "E_HOLE_TYPE",
                            "hole hyp must be closed bool",
                        ));
                    }
                    let hc =
                        canon_term(&ht).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
                    hyp_map.insert(hc, ht);
                }
                let concl_canon =
                    canon_term(&concl).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
                let mut hyps = Vec::with_capacity(hyp_map.len());
                let mut hyps_canon = Vec::with_capacity(hyp_map.len());
                let mut hash_buf = Vec::new();
                hash_buf.extend_from_slice(&(hyp_map.len() as u32).to_le_bytes());
                for (hc, ht) in &hyp_map {
                    hash_buf.extend_from_slice(hc);
                    hyps_canon.push(hc.clone());
                    hyps.push(ht.clone());
                }
                hash_buf.extend_from_slice(&concl_canon);
                let hole_digest = hv2_hole(&hash_buf);

                let required_fragment_goal = tm_curried_imp(&hyps, concl.clone());
                let mut fvs = BTreeMap::new();
                collect_fvars(&concl, &mut fvs);
                let mut hyp_fvs = BTreeMap::new();
                for ht in &hyps {
                    collect_fvars(ht, &mut fvs);
                    collect_fvars(ht, &mut hyp_fvs);
                }
                holes.push(ExtractedHole {
                    hole_id: h.hole_id,
                    label: h.label.clone(),
                    op_index,
                    hole_digest,
                    hyps,
                    hyps_canon,
                    concl: concl.clone(),
                    concl_canon,
                    required_fragment_goal,
                    free_vars: fvs.into_iter().map(|((id, _), ty)| (id, ty)).collect(),
                    forbidden_abs_vars: hyp_fvs.into_iter().map(|((id, _), ty)| (id, ty)).collect(),
                });
                steps.push(StepSeq {
                    hyps: hyp_map,
                    concl,
                });
            }
        }
    }

    let last = steps
        .last()
        .ok_or_else(|| HoleError::new("E_EMPTY", "HLD2 draft has zero ops"))?;
    if !last.hyps.is_empty() {
        return Err(HoleError::new(
            "E_OPEN_HYPS",
            "draft final step must have empty hypotheses",
        ));
    }

    Ok(GoalsReport {
        draft_digest,
        skeleton_valid: true,
        total_ops: steps.len() as u32,
        top_goal: last.concl.clone(),
        holes,
    })
}

// ============================================================================
// 0x03 STITCH_PROOF — Exact Locked 37-Op MP Gadget (Lock 2 §3.2)
// ============================================================================

/// Hash-consed `V2Record` emitter preserving exact first-occurrence order
/// and reusing the constant MP gadget sub-steps `g1` and `g10..g16` once per file.
struct StitchPool {
    records: Vec<V2Record>,
    ty_map: BTreeMap<Vec<u8>, u32>,
    tm_map: BTreeMap<Vec<u8>, u32>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    /// First-emission cached constant steps `(g1, g16)` for `AND_ELIM2` (Lock 2 §3.2).
    cached_mp_const: Option<(u32, u32)>,
}

impl StitchPool {
    fn new() -> Self {
        Self {
            records: Vec::new(),
            ty_map: BTreeMap::new(),
            tm_map: BTreeMap::new(),
            n_ty: 0,
            n_tm: 0,
            n_op: 0,
            cached_mp_const: None,
        }
    }

    fn emit_ty(&mut self, ty: &V2Type) -> u32 {
        let key = ty_key(ty);
        if let Some(&idx) = self.ty_map.get(&key) {
            return idx;
        }
        let rec = match ty {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(ctor, args) => {
                let a = args.iter().map(|x| self.emit_ty(x)).collect();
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

    fn emit_tm(&mut self, tm: &V2Term) -> u32 {
        let key = tm_key(tm);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let rec = match tm {
            V2Term::BVar(i, ty) => {
                let ty_idx = self.emit_ty(ty);
                V2Record::TmBVar { idx: *i, ty_idx }
            }
            V2Term::FVar(id, ty) => {
                let ty_idx = self.emit_ty(ty);
                V2Record::TmFVar { id: *id, ty_idx }
            }
            V2Term::Const(ext, args) => {
                let a = args.iter().map(|x| self.emit_ty(x)).collect();
                V2Record::TmConst {
                    const_ext: *ext,
                    ty_args: a,
                }
            }
            V2Term::App(f, x) => {
                let fn_idx = self.emit_tm(f);
                let arg_idx = self.emit_tm(x);
                V2Record::TmApp { fn_idx, arg_idx }
            }
            V2Term::Abs(dom, body) => {
                let dom_ty_idx = self.emit_ty(dom);
                let body_tm_idx = self.emit_tm(body);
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

    fn emit_op(&mut self, op: V2ProofOp) -> u32 {
        let idx = self.n_op;
        self.n_op += 1;
        self.records.push(V2Record::Op(op));
        idx
    }

    /// Exact Lock 2 §3.2 `SYM(s: a = b; τ)` (5 ops):
    /// `r1=REFL(Const(EQ,[τ])); r2=MK_COMB(r1,s); r3=REFL(a); r4=MK_COMB(r2,r3); EQ_MP(r4,r3)`
    fn emit_sym(&mut self, s: u32, a: &V2Term, tau: &V2Type) -> u32 {
        let eq_c = self.emit_tm(&V2Term::Const(V2_CONST_EQ, vec![tau.clone()]));
        let a_idx = self.emit_tm(a);
        let r1 = self.emit_op(V2ProofOp::Refl { term: eq_c });
        let r2 = self.emit_op(V2ProofOp::MkComb { s1: r1, s2: s });
        let r3 = self.emit_op(V2ProofOp::Refl { term: a_idx });
        let r4 = self.emit_op(V2ProofOp::MkComb { s1: r2, s2: r3 });
        self.emit_op(V2ProofOp::EqMp { s_eq: r4, s_p: r3 })
    }

    /// Exact Lock 2 §3.2 `EQT_ELIM(s: q = T)` (7 ops):
    /// `t = SYM(s; bool); u = REFL(I); EQ_MP(t, u)`
    fn emit_eqt_elim(&mut self, s: u32, q: &V2Term) -> u32 {
        let t = self.emit_sym(s, q, &ty_bool());
        let i_idx = self.emit_tm(&tm_ident_bool());
        let u = self.emit_op(V2ProofOp::Refl { term: i_idx });
        self.emit_op(V2ProofOp::EqMp { s_eq: t, s_p: u })
    }

    /// Exact Lock 2 §3.2 `AND_ELIM2(s: and(p, q))` (30 ops on first emission;
    /// reuses constant sub-steps `g1` and `g10..g16` on subsequent emissions).
    fn emit_and_elim2(&mut self, s: u32, p: &V2Term, q: &V2Term) -> u32 {
        let bbb = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f = V2Term::BVar(0, bbb.clone());
        let l_tm = V2Term::abs(bbb.clone(), V2Term::app(V2Term::app(f.clone(), p.clone()), q.clone()));
        let t_tm = tm_true();
        let r_tm = V2Term::abs(
            bbb,
            V2Term::app(V2Term::app(f, t_tm.clone()), t_tm.clone()),
        );
        let k_tm = tm_k_bool();
        let i_tm = tm_ident_bool();

        let (g1, g16_cached) = if let Some(pair) = self.cached_mp_const {
            pair
        } else {
            let k_idx = self.emit_tm(&k_tm);
            let g1 = self.emit_op(V2ProofOp::Refl { term: k_idx });
            (g1, u32::MAX)
        };

        let l_idx = self.emit_tm(&l_tm);
        let k_idx = self.emit_tm(&k_tm);
        let p_idx = self.emit_tm(p);
        let q_idx = self.emit_tm(q);
        let i_idx = self.emit_tm(&i_tm);

        let g2 = self.emit_op(V2ProofOp::MkComb { s1: s, s2: g1 });
        let g3 = self.emit_op(V2ProofOp::Beta {
            abs_t: l_idx,
            arg: k_idx,
        });
        let g4 = self.emit_op(V2ProofOp::Beta {
            abs_t: k_idx,
            arg: p_idx,
        });
        let g5 = self.emit_op(V2ProofOp::Refl { term: q_idx });
        let g6 = self.emit_op(V2ProofOp::MkComb { s1: g4, s2: g5 });
        let g7 = self.emit_op(V2ProofOp::Beta {
            abs_t: i_idx,
            arg: q_idx,
        });
        let g8 = self.emit_op(V2ProofOp::Trans { s1: g6, s2: g7 });
        let g9 = self.emit_op(V2ProofOp::Trans { s1: g3, s2: g8 });

        let g16 = if g16_cached != u32::MAX {
            g16_cached
        } else {
            let r_idx = self.emit_tm(&r_tm);
            let t_idx = self.emit_tm(&t_tm);
            let g10 = self.emit_op(V2ProofOp::Beta {
                abs_t: r_idx,
                arg: k_idx,
            });
            let g11 = self.emit_op(V2ProofOp::Beta {
                abs_t: k_idx,
                arg: t_idx,
            });
            let g12 = self.emit_op(V2ProofOp::Refl { term: t_idx });
            let g13 = self.emit_op(V2ProofOp::MkComb { s1: g11, s2: g12 });
            let g14 = self.emit_op(V2ProofOp::Beta {
                abs_t: i_idx,
                arg: t_idx,
            });
            let g15 = self.emit_op(V2ProofOp::Trans { s1: g13, s2: g14 });
            let g16 = self.emit_op(V2ProofOp::Trans { s1: g10, s2: g15 });
            self.cached_mp_const = Some((g1, g16));
            g16
        };

        let lk_tm = V2Term::app(l_tm, k_tm);
        let g17 = self.emit_sym(g9, &lk_tm, &ty_bool());
        let g18 = self.emit_op(V2ProofOp::Trans { s1: g17, s2: g2 });
        let g19 = self.emit_op(V2ProofOp::Trans { s1: g18, s2: g16 });
        self.emit_eqt_elim(g19, q)
    }

    /// Exact Lock 2 §3.2 `MP(s: Γ ⊢ imp(p, q))` (37 ops on first emission):
    /// `a = ASSUME(p); sym_s = SYM(s; bool); e = EQ_MP(sym_s, a); AND_ELIM2(e)`
    fn emit_mp(&mut self, s: u32, p: &V2Term, q: &V2Term) -> u32 {
        let p_idx = self.emit_tm(p);
        let a = self.emit_op(V2ProofOp::Assume { prop: p_idx });
        let lhs_and = tm_and(p.clone(), q.clone());
        let sym_s = self.emit_sym(s, &lhs_and, &ty_bool());
        let e = self.emit_op(V2ProofOp::EqMp { s_eq: sym_s, s_p: a });
        self.emit_and_elim2(e, p, q)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StitchedProof {
    pub draft_digest: Digest128,
    pub holes_filled: u32,
    pub total_ops: u32,
    pub holb_bytes: Vec<u8>,
    pub out_blob_digest: Digest128,
    pub out_thm_digest: Digest128,
}

impl StitchedProof {
    pub fn render_json(&self, verified_by_seed: bool, fuel_used: u64) -> String {
        format!(
            "{{\"schema_version\":1,\"digest_alg\":{},\"ok\":true,\"draft_digest\":{},\"holes_filled\":{},\"holes_remaining\":0,\"total_ops\":{},\"out_blob_digest\":{},\"out_thm_digest\":{},\"verified_by_seed\":{},\"error\":null,\"fuel_used\":{}}}\n",
            json_escape(digest_alg_json_field()),
            json_escape(&self.draft_digest.to_hex()),
            self.holes_filled,
            self.total_ops,
            json_escape(&self.out_blob_digest.to_hex()),
            json_escape(&self.out_thm_digest.to_hex()),
            verified_by_seed,
            fuel_used,
        )
    }
}

/// Pure deterministic `STITCH_PROOF` (Lock 2 §3.2, §6.2):
/// Output bytes are a pure function of `(draft, fragments_by_hole_id)`.
pub fn stitch_proof<F>(
    hld2_bytes: &[u8],
    fragments: &[(u32, Vec<u8>)],
    mut resolve_ref: F,
) -> Result<StitchedProof, HoleError>
where
    F: FnMut(&Digest128) -> Result<V2Term, HoleError>,
{
    let goals = extract_goals(hld2_bytes, &mut resolve_ref)?;
    let draft = decode_hld2(hld2_bytes)?;

    // 1. Validate exact 1-to-1 fragment coverage (`E_MISSING_HOLE` / `E_DUPLICATE_FILL`).
    let mut frag_map: BTreeMap<u32, &[u8]> = BTreeMap::new();
    for (id, bytes) in fragments {
        if frag_map.insert(*id, bytes.as_slice()).is_some() {
            return Err(HoleError::new(
                "E_DUPLICATE_FILL",
                format!("duplicate fill for hole {id}"),
            ));
        }
    }
    for h in &goals.holes {
        if !frag_map.contains_key(&h.hole_id) {
            return Err(HoleError::new(
                "E_MISSING_HOLE",
                format!("missing fragment for hole {}", h.hole_id),
            ));
        }
    }
    if frag_map.len() != goals.holes.len() {
        return Err(HoleError::new(
            "E_EXTRA_FILL",
            "extra fragment for nonexistent hole_id",
        ));
    }

    // 2. Decode & validate every fragment before splicing.
    let mut decoded_frags: BTreeMap<u32, V2Holb> = BTreeMap::new();
    for h in &goals.holes {
        let fbytes = frag_map[&h.hole_id];
        let holb = decode_holb_v2(fbytes)
            .map_err(|e| HoleError::new("E_FRAGMENT_DECODE", e.to_string()))?;
        let mut ftys = Vec::new();
        let mut ftms = Vec::new();
        let mut fsteps = Vec::new();
        for rec in &holb.records {
            match rec {
                V2Record::TyVar { var_id } => ftys.push(V2Type::Var(*var_id)),
                V2Record::TyApp { ctor_ext, args } => {
                    let a = args.iter().map(|&i| ftys[i as usize].clone()).collect();
                    ftys.push(V2Type::App(*ctor_ext, a));
                }
                V2Record::TmBVar { idx, ty_idx } => {
                    ftms.push(V2Term::BVar(*idx, ftys[*ty_idx as usize].clone()));
                }
                V2Record::TmFVar { id, ty_idx } => {
                    ftms.push(V2Term::FVar(*id, ftys[*ty_idx as usize].clone()));
                }
                V2Record::TmConst { const_ext, ty_args } => {
                    let a = ty_args.iter().map(|&i| ftys[i as usize].clone()).collect();
                    ftms.push(V2Term::Const(*const_ext, a));
                }
                V2Record::TmApp { fn_idx, arg_idx } => {
                    ftms.push(V2Term::app(
                        ftms[*fn_idx as usize].clone(),
                        ftms[*arg_idx as usize].clone(),
                    ));
                }
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                } => {
                    ftms.push(V2Term::abs(
                        ftys[*dom_ty_idx as usize].clone(),
                        ftms[*body_tm_idx as usize].clone(),
                    ));
                }
                V2Record::Op(op) => {
                    if matches!(op, V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. }) {
                        return Err(HoleError::new(
                            "E_FRAGMENT_DEFINES",
                            format!("fragment for hole {} uses DEF_CONST/DEF_TYPE", h.hole_id),
                        ));
                    }
                    let seq = check_step_op(op, &ftys, &ftms, &fsteps, &mut resolve_ref)?;
                    fsteps.push(seq);
                }
            }
        }
        let flast = fsteps
            .last()
            .ok_or_else(|| HoleError::new("E_FRAGMENT_GOAL", "fragment has zero ops"))?;
        if !flast.hyps.is_empty() {
            return Err(HoleError::new(
                "E_FRAGMENT_GOAL",
                format!("fragment for hole {} has non-empty hyps", h.hole_id),
            ));
        }
        let got_c =
            canon_term(&flast.concl).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
        let req_c = canon_term(&h.required_fragment_goal)
            .map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
        if got_c != req_c {
            return Err(HoleError::new(
                "E_FRAGMENT_GOAL",
                format!("fragment conclusion mismatch for hole {}", h.hole_id),
            ));
        }
        decoded_frags.insert(h.hole_id, holb);
    }

    // 3. Emit records in draft order with unified hash-consing & MP gadget splicing.
    let mut pool = StitchPool::new();
    let mut d_tys: Vec<V2Type> = Vec::new();
    let mut d_ty_map: Vec<u32> = Vec::new();
    let mut d_tms: Vec<V2Term> = Vec::new();
    let mut d_tm_map: Vec<u32> = Vec::new();
    let mut d_step_map: Vec<u32> = Vec::new();

    for rec in &draft.records {
        match rec {
            Hld2Record::V2(V2Record::TyVar { var_id }) => {
                let ty = V2Type::Var(*var_id);
                let out_i = pool.emit_ty(&ty);
                d_tys.push(ty);
                d_ty_map.push(out_i);
            }
            Hld2Record::V2(V2Record::TyApp { ctor_ext, args }) => {
                let a = args.iter().map(|&i| d_tys[i as usize].clone()).collect();
                let ty = V2Type::App(*ctor_ext, a);
                let out_i = pool.emit_ty(&ty);
                d_tys.push(ty);
                d_ty_map.push(out_i);
            }
            Hld2Record::V2(V2Record::TmBVar { idx, ty_idx }) => {
                let tm = V2Term::BVar(*idx, d_tys[*ty_idx as usize].clone());
                let out_i = pool.emit_tm(&tm);
                d_tms.push(tm);
                d_tm_map.push(out_i);
            }
            Hld2Record::V2(V2Record::TmFVar { id, ty_idx }) => {
                let tm = V2Term::FVar(*id, d_tys[*ty_idx as usize].clone());
                let out_i = pool.emit_tm(&tm);
                d_tms.push(tm);
                d_tm_map.push(out_i);
            }
            Hld2Record::V2(V2Record::TmConst { const_ext, ty_args }) => {
                let a = ty_args.iter().map(|&i| d_tys[i as usize].clone()).collect();
                let tm = V2Term::Const(*const_ext, a);
                let out_i = pool.emit_tm(&tm);
                d_tms.push(tm);
                d_tm_map.push(out_i);
            }
            Hld2Record::V2(V2Record::TmApp { fn_idx, arg_idx }) => {
                let tm = V2Term::app(
                    d_tms[*fn_idx as usize].clone(),
                    d_tms[*arg_idx as usize].clone(),
                );
                let out_i = pool.emit_tm(&tm);
                d_tms.push(tm);
                d_tm_map.push(out_i);
            }
            Hld2Record::V2(V2Record::TmAbs {
                dom_ty_idx,
                body_tm_idx,
            }) => {
                let tm = V2Term::abs(
                    d_tys[*dom_ty_idx as usize].clone(),
                    d_tms[*body_tm_idx as usize].clone(),
                );
                let out_i = pool.emit_tm(&tm);
                d_tms.push(tm);
                d_tm_map.push(out_i);
            }
            Hld2Record::V2(V2Record::Op(op)) => {
                let remapped = remap_op(op, &d_ty_map, &d_tm_map, &d_step_map)?;
                let out_s = pool.emit_op(remapped);
                d_step_map.push(out_s);
            }
            Hld2Record::Hole(h) => {
                let hole_info = &goals.holes[h.hole_id as usize];
                let frag = &decoded_frags[&h.hole_id];
                let mut f_tys: Vec<V2Type> = Vec::new();
                let mut f_ty_map: Vec<u32> = Vec::new();
                let mut f_tms: Vec<V2Term> = Vec::new();
                let mut f_tm_map: Vec<u32> = Vec::new();
                let mut f_step_map: Vec<u32> = Vec::new();

                for frec in &frag.records {
                    match frec {
                        V2Record::TyVar { var_id } => {
                            let ty = V2Type::Var(*var_id);
                            let idx = pool.emit_ty(&ty);
                            f_tys.push(ty);
                            f_ty_map.push(idx);
                        }
                        V2Record::TyApp { ctor_ext, args } => {
                            let a = args.iter().map(|&i| f_tys[i as usize].clone()).collect();
                            let ty = V2Type::App(*ctor_ext, a);
                            let idx = pool.emit_ty(&ty);
                            f_tys.push(ty);
                            f_ty_map.push(idx);
                        }
                        V2Record::TmBVar { idx, ty_idx } => {
                            let tm = V2Term::BVar(*idx, f_tys[*ty_idx as usize].clone());
                            let out_i = pool.emit_tm(&tm);
                            f_tms.push(tm);
                            f_tm_map.push(out_i);
                        }
                        V2Record::TmFVar { id, ty_idx } => {
                            let tm = V2Term::FVar(*id, f_tys[*ty_idx as usize].clone());
                            let out_i = pool.emit_tm(&tm);
                            f_tms.push(tm);
                            f_tm_map.push(out_i);
                        }
                        V2Record::TmConst { const_ext, ty_args } => {
                            let a = ty_args.iter().map(|&i| f_tys[i as usize].clone()).collect();
                            let tm = V2Term::Const(*const_ext, a);
                            let out_i = pool.emit_tm(&tm);
                            f_tms.push(tm);
                            f_tm_map.push(out_i);
                        }
                        V2Record::TmApp { fn_idx, arg_idx } => {
                            let tm = V2Term::app(
                                f_tms[*fn_idx as usize].clone(),
                                f_tms[*arg_idx as usize].clone(),
                            );
                            let out_i = pool.emit_tm(&tm);
                            f_tms.push(tm);
                            f_tm_map.push(out_i);
                        }
                        V2Record::TmAbs {
                            dom_ty_idx,
                            body_tm_idx,
                        } => {
                            let tm = V2Term::abs(
                                f_tys[*dom_ty_idx as usize].clone(),
                                f_tms[*body_tm_idx as usize].clone(),
                            );
                            let out_i = pool.emit_tm(&tm);
                            f_tms.push(tm);
                            f_tm_map.push(out_i);
                        }
                        V2Record::Op(op) => {
                            let remapped = remap_op(op, &f_ty_map, &f_tm_map, &f_step_map)?;
                            let out_s = pool.emit_op(remapped);
                            f_step_map.push(out_s);
                        }
                    }
                }

                // Apply exact 37-op MP gadget once per hypothesis in canonical hyp order.
                let mut cur_step = *f_step_map
                    .last()
                    .ok_or_else(|| HoleError::new("E_FRAGMENT_GOAL", "empty fragment"))?;
                for i in 0..hole_info.hyps.len() {
                    let p = &hole_info.hyps[i];
                    let q = tm_curried_imp(&hole_info.hyps[i + 1..], hole_info.concl.clone());
                    cur_step = pool.emit_mp(cur_step, p, &q);
                }
                d_step_map.push(cur_step);
            }
        }
    }

    let total_ops = pool.n_op;
    let holb = V2Holb {
        records: pool.records,
    };
    let holb_bytes =
        encode_holb_v2(&holb).map_err(|e| HoleError::new("E_ENCODE", e.to_string()))?;
    let out_blob_digest = hv2_holb(&holb_bytes);
    let top_canon =
        canon_term(&goals.top_goal).map_err(|e| HoleError::new("E_CANON", e.to_string()))?;
    let out_thm_digest = hv2_thm(&top_canon);

    Ok(StitchedProof {
        draft_digest: goals.draft_digest,
        holes_filled: goals.holes.len() as u32,
        total_ops,
        holb_bytes,
        out_blob_digest,
        out_thm_digest,
    })
}

fn remap_op(
    op: &V2ProofOp,
    ty_map: &[u32],
    tm_map: &[u32],
    step_map: &[u32],
) -> Result<V2ProofOp, HoleError> {
    match op {
        V2ProofOp::Refl { term } => Ok(V2ProofOp::Refl {
            term: tm_map[*term as usize],
        }),
        V2ProofOp::Trans { s1, s2 } => Ok(V2ProofOp::Trans {
            s1: step_map[*s1 as usize],
            s2: step_map[*s2 as usize],
        }),
        V2ProofOp::MkComb { s1, s2 } => Ok(V2ProofOp::MkComb {
            s1: step_map[*s1 as usize],
            s2: step_map[*s2 as usize],
        }),
        V2ProofOp::Abs { fvar_id, ty, step } => Ok(V2ProofOp::Abs {
            fvar_id: *fvar_id,
            ty: ty_map[*ty as usize],
            step: step_map[*step as usize],
        }),
        V2ProofOp::Beta { abs_t, arg } => Ok(V2ProofOp::Beta {
            abs_t: tm_map[*abs_t as usize],
            arg: tm_map[*arg as usize],
        }),
        V2ProofOp::Assume { prop } => Ok(V2ProofOp::Assume {
            prop: tm_map[*prop as usize],
        }),
        V2ProofOp::EqMp { s_eq, s_p } => Ok(V2ProofOp::EqMp {
            s_eq: step_map[*s_eq as usize],
            s_p: step_map[*s_p as usize],
        }),
        V2ProofOp::DeductAntisym { s1, s2 } => Ok(V2ProofOp::DeductAntisym {
            s1: step_map[*s1 as usize],
            s2: step_map[*s2 as usize],
        }),
        V2ProofOp::InstType { subst, step } => Ok(V2ProofOp::InstType {
            subst: subst
                .iter()
                .map(|&(v, t)| (v, ty_map[t as usize]))
                .collect(),
            step: step_map[*step as usize],
        }),
        V2ProofOp::InstTerm { subst, step } => Ok(V2ProofOp::InstTerm {
            subst: subst
                .iter()
                .map(|&(id, ty, tm)| (id, ty_map[ty as usize], tm_map[tm as usize]))
                .collect(),
            step: step_map[*step as usize],
        }),
        V2ProofOp::Axiom { k } => Ok(V2ProofOp::Axiom { k: *k }),
        V2ProofOp::RefThm { digest } => Ok(V2ProofOp::RefThm { digest: *digest }),
        V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. } => Err(HoleError::new(
            "E_FRAGMENT_DEFINES",
            "DEF_CONST/DEF_TYPE forbidden during proof remapping",
        )),
    }
}
