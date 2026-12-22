#![forbid(unsafe_code)]

//! Stage 5 M1 (`PR-53b`) Proof Hole Extraction (`wrela goals`) and Deterministic
//! Proof Splicing (`wrela stitch`) over `.hld2` drafts and `.holb` v2 fragments
//! (Lock 2 §3.2).
//!
//! Zero-trust invariant: this module never admits theorems or mutates any CAS
//! ledger. Output `.holb` v2 blobs are verified live by `core/seed/` (`holw-seed`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

use holw_sdk::v2::{
    bytes_to_hex, canon_term, canon_type, decode_holb_v2, encode_holb_v2, hash_v2_thm, hv2_holb,
    hv2_tagged, print_hol_v2_term, print_hol_v2_type, Digest128, V2Error, V2Holb, V2ProofOp,
    V2Record, V2Term, V2Type, DIGEST_ALG_NAME_V2, DIGEST_ALG_V2, MAX_AST_DEPTH, MAX_HOLB_BYTES,
    MAX_PROOF_OPS, MAX_RECORDS, MAX_SUBST_LEN, MAX_TY_ARITY, TAG_OP_BASE, TAG_TM_ABS, TAG_TM_APP,
    TAG_TM_BVAR, TAG_TM_CONST, TAG_TM_FVAR, TAG_TY_APP, TAG_TY_VAR, V2_CONST_CHOICE, V2_CONST_EQ,
    V2_TY_BOOL, V2_TY_FUN, V2_TY_IND, WIRE_VERSION_V2,
};

pub type HTerm = V2Term;
pub type HType = V2Type;

pub const MAGIC_HLD2: &[u8; 4] = b"HLD2";
pub const TAG_OP_HOLE: u8 = 0x2E;
pub const TAG_V2_HLD2: &[u8] = b"WRELA-V2-HLD2\0";
pub const TAG_V2_HOLE: &[u8] = b"WRELA-V2-HOLE\0";
pub const MAX_HOLE_LABEL_LEN: usize = 128;
pub const HOLES_SCHEMA_VERSION: u32 = 1;

// ============================================================================
// Error Types
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HolesError {
    pub code: &'static str,
    pub message: String,
}

impl HolesError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for HolesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for HolesError {}

impl From<V2Error> for HolesError {
    fn from(err: V2Error) -> Self {
        Self::new("E_V2_CODEC", err.to_string())
    }
}

// ============================================================================
// .hld2 AST & Wire Codec (Lock 2 §3.2)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Hld2Record {
    V2(V2Record),
    Hole {
        hole_id: u32,
        hyps: Vec<u32>,
        concl: u32,
        label: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hld2Draft {
    pub records: Vec<Hld2Record>,
}

pub fn hv2_hld2(bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_HLD2, bytes)
}

pub fn compute_hole_digest(hyps_canon_sorted: &[Vec<u8>], concl_canon: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(
        4 + hyps_canon_sorted.iter().map(Vec::len).sum::<usize>() + concl_canon.len(),
    );
    payload.extend_from_slice(&(hyps_canon_sorted.len() as u32).to_le_bytes());
    for h in hyps_canon_sorted {
        payload.extend_from_slice(h);
    }
    payload.extend_from_slice(concl_canon);
    hv2_tagged(TAG_V2_HOLE, &payload)
}

fn validate_label(label: &str) -> Result<(), HolesError> {
    if label.len() > MAX_HOLE_LABEL_LEN {
        return Err(HolesError::new(
            "E_DECODE",
            format!("hole label exceeds {MAX_HOLE_LABEL_LEN} bytes"),
        ));
    }
    if !label.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        return Err(HolesError::new(
            "E_DECODE",
            "hole label must be printable ASCII (0x20..=0x7E)",
        ));
    }
    Ok(())
}

pub fn encode_hld2(draft: &Hld2Draft) -> Result<Vec<u8>, HolesError> {
    if draft.records.len() > MAX_RECORDS {
        return Err(HolesError::new("E_LIMIT", "draft record count exceeds MAX_RECORDS"));
    }
    let mut out = Vec::with_capacity(128 + draft.records.len() * 12);
    out.extend_from_slice(MAGIC_HLD2);
    out.push(WIRE_VERSION_V2);
    out.push(DIGEST_ALG_V2);
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&(draft.records.len() as u32).to_le_bytes());

    let mut n_ty = 0u32;
    let mut n_tm = 0u32;
    let mut n_op = 0u32;
    let mut n_holes = 0u32;
    let mut last_was_step = false;

    for rec in &draft.records {
        match rec {
            Hld2Record::V2(v2) => {
                encode_v2_record_checked(
                    v2,
                    &mut out,
                    &mut n_ty,
                    &mut n_tm,
                    &mut n_op,
                    &mut last_was_step,
                    true,
                )?;
            }
            Hld2Record::Hole {
                hole_id,
                hyps,
                concl,
                label,
            } => {
                if *hole_id != n_holes {
                    return Err(HolesError::new(
                        "E_DECODE",
                        format!("non-dense hole_id {hole_id}, expected {n_holes}"),
                    ));
                }
                if *concl >= n_tm {
                    return Err(HolesError::new("E_DECODE", "hole concl index out of range"));
                }
                for &h in hyps {
                    if h >= n_tm {
                        return Err(HolesError::new("E_DECODE", "hole hyp index out of range"));
                    }
                }
                validate_label(label)?;
                out.push(TAG_OP_HOLE);
                out.extend_from_slice(&hole_id.to_le_bytes());
                out.extend_from_slice(&(hyps.len() as u32).to_le_bytes());
                for &h in hyps {
                    out.extend_from_slice(&h.to_le_bytes());
                }
                out.extend_from_slice(&concl.to_le_bytes());
                out.extend_from_slice(&(label.len() as u32).to_le_bytes());
                out.extend_from_slice(label.as_bytes());
                n_holes = n_holes
                    .checked_add(1)
                    .ok_or_else(|| HolesError::new("E_LIMIT", "hole count overflow"))?;
                n_op = n_op
                    .checked_add(1)
                    .ok_or_else(|| HolesError::new("E_LIMIT", "op count overflow"))?;
                last_was_step = true;
            }
        }
        if n_op as usize > MAX_PROOF_OPS {
            return Err(HolesError::new("E_LIMIT", "draft op count exceeds MAX_PROOF_OPS"));
        }
    }

    if n_op == 0 || !last_was_step {
        return Err(HolesError::new(
            "E_DECODE",
            "draft must end with an op or HOLE record",
        ));
    }
    if out.len() > MAX_HOLB_BYTES {
        return Err(HolesError::new("E_LIMIT", ".hld2 exceeds MAX_HOLB_BYTES"));
    }
    Ok(out)
}

fn encode_v2_record_checked(
    rec: &V2Record,
    out: &mut Vec<u8>,
    n_ty: &mut u32,
    n_tm: &mut u32,
    n_op: &mut u32,
    last_was_step: &mut bool,
    forbid_defs: bool,
) -> Result<(), HolesError> {
    match rec {
        V2Record::TyVar { var_id } => {
            out.push(TAG_TY_VAR);
            out.extend_from_slice(&var_id.to_le_bytes());
            *n_ty += 1;
            *last_was_step = false;
        }
        V2Record::TyApp { ctor_ext, args } => {
            if args.len() > MAX_TY_ARITY as usize {
                return Err(HolesError::new("E_LIMIT", "type arity exceeds MAX_TY_ARITY"));
            }
            for &a in args {
                if a >= *n_ty {
                    return Err(HolesError::new("E_DECODE", "forward type reference"));
                }
            }
            out.push(TAG_TY_APP);
            out.extend_from_slice(&ctor_ext.to_le_bytes());
            out.extend_from_slice(&(args.len() as u16).to_le_bytes());
            for &a in args {
                out.extend_from_slice(&a.to_le_bytes());
            }
            *n_ty += 1;
            *last_was_step = false;
        }
        V2Record::TmBVar { idx, ty_idx } => {
            if *ty_idx >= *n_ty {
                return Err(HolesError::new("E_DECODE", "forward type reference in BVar"));
            }
            out.push(TAG_TM_BVAR);
            out.extend_from_slice(&idx.to_le_bytes());
            out.extend_from_slice(&ty_idx.to_le_bytes());
            *n_tm += 1;
            *last_was_step = false;
        }
        V2Record::TmFVar { id, ty_idx } => {
            if *ty_idx >= *n_ty {
                return Err(HolesError::new("E_DECODE", "forward type reference in FVar"));
            }
            out.push(TAG_TM_FVAR);
            out.extend_from_slice(&id.to_le_bytes());
            out.extend_from_slice(&ty_idx.to_le_bytes());
            *n_tm += 1;
            *last_was_step = false;
        }
        V2Record::TmConst { const_ext, ty_args } => {
            if ty_args.len() > MAX_TY_ARITY as usize {
                return Err(HolesError::new("E_LIMIT", "const arity exceeds MAX_TY_ARITY"));
            }
            for &a in ty_args {
                if a >= *n_ty {
                    return Err(HolesError::new("E_DECODE", "forward type reference in Const"));
                }
            }
            out.push(TAG_TM_CONST);
            out.extend_from_slice(&const_ext.to_le_bytes());
            out.extend_from_slice(&(ty_args.len() as u16).to_le_bytes());
            for &a in ty_args {
                out.extend_from_slice(&a.to_le_bytes());
            }
            *n_tm += 1;
            *last_was_step = false;
        }
        V2Record::TmApp { fn_idx, arg_idx } => {
            if *fn_idx >= *n_tm || *arg_idx >= *n_tm {
                return Err(HolesError::new("E_DECODE", "forward term reference in App"));
            }
            out.push(TAG_TM_APP);
            out.extend_from_slice(&fn_idx.to_le_bytes());
            out.extend_from_slice(&arg_idx.to_le_bytes());
            *n_tm += 1;
            *last_was_step = false;
        }
        V2Record::TmAbs {
            dom_ty_idx,
            body_tm_idx,
        } => {
            if *dom_ty_idx >= *n_ty || *body_tm_idx >= *n_tm {
                return Err(HolesError::new("E_DECODE", "forward ref in Abs"));
            }
            out.push(TAG_TM_ABS);
            out.extend_from_slice(&dom_ty_idx.to_le_bytes());
            out.extend_from_slice(&body_tm_idx.to_le_bytes());
            *n_tm += 1;
            *last_was_step = false;
        }
        V2Record::Op(op) => {
            encode_v2_op_checked(op, out, *n_ty, *n_tm, *n_op, forbid_defs)?;
            *n_op += 1;
            *last_was_step = true;
        }
    }
    Ok(())
}

fn encode_v2_op_checked(
    op: &V2ProofOp,
    out: &mut Vec<u8>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    forbid_defs: bool,
) -> Result<(), HolesError> {
    match op {
        V2ProofOp::Refl { term } => {
            if *term >= n_tm {
                return Err(HolesError::new("E_DECODE", "REFL term out of range"));
            }
            out.push(TAG_OP_BASE);
            out.extend_from_slice(&term.to_le_bytes());
        }
        V2ProofOp::Trans { s1, s2 } => {
            if *s1 >= n_op || *s2 >= n_op {
                return Err(HolesError::new("E_DECODE", "TRANS step out of range"));
            }
            out.push(TAG_OP_BASE + 1);
            out.extend_from_slice(&s1.to_le_bytes());
            out.extend_from_slice(&s2.to_le_bytes());
        }
        V2ProofOp::MkComb { s1, s2 } => {
            if *s1 >= n_op || *s2 >= n_op {
                return Err(HolesError::new("E_DECODE", "MK_COMB step out of range"));
            }
            out.push(TAG_OP_BASE + 2);
            out.extend_from_slice(&s1.to_le_bytes());
            out.extend_from_slice(&s2.to_le_bytes());
        }
        V2ProofOp::Abs { fvar_id, ty, step } => {
            if *ty >= n_ty || *step >= n_op {
                return Err(HolesError::new("E_DECODE", "ABS operand out of range"));
            }
            out.push(TAG_OP_BASE + 3);
            out.extend_from_slice(&fvar_id.to_le_bytes());
            out.extend_from_slice(&ty.to_le_bytes());
            out.extend_from_slice(&step.to_le_bytes());
        }
        V2ProofOp::Beta { abs_t, arg } => {
            if *abs_t >= n_tm || *arg >= n_tm {
                return Err(HolesError::new("E_DECODE", "BETA term out of range"));
            }
            out.push(TAG_OP_BASE + 4);
            out.extend_from_slice(&abs_t.to_le_bytes());
            out.extend_from_slice(&arg.to_le_bytes());
        }
        V2ProofOp::Assume { prop } => {
            if *prop >= n_tm {
                return Err(HolesError::new("E_DECODE", "ASSUME term out of range"));
            }
            out.push(TAG_OP_BASE + 5);
            out.extend_from_slice(&prop.to_le_bytes());
        }
        V2ProofOp::EqMp { s_eq, s_p } => {
            if *s_eq >= n_op || *s_p >= n_op {
                return Err(HolesError::new("E_DECODE", "EQ_MP step out of range"));
            }
            out.push(TAG_OP_BASE + 6);
            out.extend_from_slice(&s_eq.to_le_bytes());
            out.extend_from_slice(&s_p.to_le_bytes());
        }
        V2ProofOp::DeductAntisym { s1, s2 } => {
            if *s1 >= n_op || *s2 >= n_op {
                return Err(HolesError::new("E_DECODE", "DEDUCT_ANTISYM step out of range"));
            }
            out.push(TAG_OP_BASE + 7);
            out.extend_from_slice(&s1.to_le_bytes());
            out.extend_from_slice(&s2.to_le_bytes());
        }
        V2ProofOp::InstType { subst, step } => {
            if subst.len() > MAX_SUBST_LEN || *step >= n_op {
                return Err(HolesError::new("E_DECODE", "INST_TYPE operand out of range"));
            }
            out.push(TAG_OP_BASE + 8);
            out.extend_from_slice(&(subst.len() as u32).to_le_bytes());
            for &(v, ty) in subst {
                if ty >= n_ty {
                    return Err(HolesError::new("E_DECODE", "INST_TYPE ty out of range"));
                }
                out.extend_from_slice(&v.to_le_bytes());
                out.extend_from_slice(&ty.to_le_bytes());
            }
            out.extend_from_slice(&step.to_le_bytes());
        }
        V2ProofOp::InstTerm { subst, step } => {
            if subst.len() > MAX_SUBST_LEN || *step >= n_op {
                return Err(HolesError::new("E_DECODE", "INST_TERM operand out of range"));
            }
            out.push(TAG_OP_BASE + 9);
            out.extend_from_slice(&(subst.len() as u32).to_le_bytes());
            for &(id, ty, tm) in subst {
                if ty >= n_ty || tm >= n_tm {
                    return Err(HolesError::new("E_DECODE", "INST_TERM operand out of range"));
                }
                out.extend_from_slice(&id.to_le_bytes());
                out.extend_from_slice(&ty.to_le_bytes());
                out.extend_from_slice(&tm.to_le_bytes());
            }
            out.extend_from_slice(&step.to_le_bytes());
        }
        V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. } => {
            if forbid_defs {
                return Err(HolesError::new(
                    "E_DRAFT_DEFINES",
                    "DEF_CONST and DEF_TYPE are forbidden in .hld2 drafts and fragments",
                ));
            }
            return Err(HolesError::new(
                "E_FRAGMENT_DEFINES",
                "DEF_CONST and DEF_TYPE are forbidden",
            ));
        }
        V2ProofOp::Axiom { k } => {
            if *k > 2 {
                return Err(HolesError::new("E_AXIOM", format!("invalid axiom id {k}")));
            }
            out.push(TAG_OP_BASE + 12);
            out.push(*k);
        }
        V2ProofOp::RefThm { digest } => {
            out.push(TAG_OP_BASE + 13);
            out.extend_from_slice(&digest.0);
        }
    }
    Ok(())
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], HolesError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| HolesError::new("E_DECODE", "offset overflow"))?;
        if end > self.bytes.len() {
            return Err(HolesError::new("E_DECODE", "unexpected EOF"));
        }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, HolesError> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, HolesError> {
        let s = self.take(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }
    fn u32(&mut self) -> Result<u32, HolesError> {
        let s = self.take(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }
    fn digest(&mut self) -> Result<Digest128, HolesError> {
        let s = self.take(128)?;
        let mut d = [0u8; 128];
        d.copy_from_slice(s);
        Ok(Digest128(d))
    }
}

pub fn decode_hld2(bytes: &[u8]) -> Result<Hld2Draft, HolesError> {
    if bytes.len() > MAX_HOLB_BYTES {
        return Err(HolesError::new("E_LIMIT", ".hld2 exceeds MAX_HOLB_BYTES"));
    }
    let mut r = Reader::new(bytes);
    let magic = r.take(4)?;
    if magic != MAGIC_HLD2 {
        return Err(HolesError::new("E_DECODE", "bad .hld2 magic (expected HLD2)"));
    }
    let ver = r.u8()?;
    let alg = r.u8()?;
    let res = r.u16()?;
    if ver != WIRE_VERSION_V2 || alg != DIGEST_ALG_V2 || res != 0 {
        return Err(HolesError::new("E_DECODE", "bad .hld2 header version/alg/reserved"));
    }
    let n_records = r.u32()? as usize;
    if n_records == 0 || n_records > MAX_RECORDS {
        return Err(HolesError::new("E_LIMIT", "invalid .hld2 record count"));
    }

    let mut records = Vec::with_capacity(n_records.min(4096));
    let mut n_ty = 0u32;
    let mut n_tm = 0u32;
    let mut n_op = 0u32;
    let mut n_holes = 0u32;
    let mut last_was_step = false;

    for _ in 0..n_records {
        let tag = r.u8()?;
        match tag {
            TAG_TY_VAR => {
                let var_id = r.u16()?;
                records.push(Hld2Record::V2(V2Record::TyVar { var_id }));
                n_ty += 1;
                last_was_step = false;
            }
            TAG_TY_APP => {
                let ctor_ext = r.u32()?;
                let arity = r.u16()? as usize;
                if arity > MAX_TY_ARITY as usize {
                    return Err(HolesError::new("E_LIMIT", "type arity exceeds MAX_TY_ARITY"));
                }
                let mut args = Vec::with_capacity(arity);
                for _ in 0..arity {
                    let a = r.u32()?;
                    if a >= n_ty {
                        return Err(HolesError::new("E_DECODE", "forward type reference"));
                    }
                    args.push(a);
                }
                records.push(Hld2Record::V2(V2Record::TyApp { ctor_ext, args }));
                n_ty += 1;
                last_was_step = false;
            }
            TAG_TM_BVAR => {
                let idx = r.u32()?;
                let ty_idx = r.u32()?;
                if ty_idx >= n_ty {
                    return Err(HolesError::new("E_DECODE", "forward type ref in BVar"));
                }
                records.push(Hld2Record::V2(V2Record::TmBVar { idx, ty_idx }));
                n_tm += 1;
                last_was_step = false;
            }
            TAG_TM_FVAR => {
                let id = r.u32()?;
                let ty_idx = r.u32()?;
                if ty_idx >= n_ty {
                    return Err(HolesError::new("E_DECODE", "forward type ref in FVar"));
                }
                records.push(Hld2Record::V2(V2Record::TmFVar { id, ty_idx }));
                n_tm += 1;
                last_was_step = false;
            }
            TAG_TM_CONST => {
                let const_ext = r.u32()?;
                let arity = r.u16()? as usize;
                if arity > MAX_TY_ARITY as usize {
                    return Err(HolesError::new("E_LIMIT", "const arity exceeds MAX_TY_ARITY"));
                }
                let mut ty_args = Vec::with_capacity(arity);
                for _ in 0..arity {
                    let a = r.u32()?;
                    if a >= n_ty {
                        return Err(HolesError::new("E_DECODE", "forward type ref in Const"));
                    }
                    ty_args.push(a);
                }
                records.push(Hld2Record::V2(V2Record::TmConst { const_ext, ty_args }));
                n_tm += 1;
                last_was_step = false;
            }
            TAG_TM_APP => {
                let fn_idx = r.u32()?;
                let arg_idx = r.u32()?;
                if fn_idx >= n_tm || arg_idx >= n_tm {
                    return Err(HolesError::new("E_DECODE", "forward term ref in App"));
                }
                records.push(Hld2Record::V2(V2Record::TmApp { fn_idx, arg_idx }));
                n_tm += 1;
                last_was_step = false;
            }
            TAG_TM_ABS => {
                let dom_ty_idx = r.u32()?;
                let body_tm_idx = r.u32()?;
                if dom_ty_idx >= n_ty || body_tm_idx >= n_tm {
                    return Err(HolesError::new("E_DECODE", "forward ref in Abs"));
                }
                records.push(Hld2Record::V2(V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                }));
                n_tm += 1;
                last_was_step = false;
            }
            0x20..=0x2D => {
                let op_code = tag - TAG_OP_BASE;
                let op = match op_code {
                    0 => {
                        let term = r.u32()?;
                        if term >= n_tm {
                            return Err(HolesError::new("E_DECODE", "REFL term out of range"));
                        }
                        V2ProofOp::Refl { term }
                    }
                    1 => {
                        let s1 = r.u32()?;
                        let s2 = r.u32()?;
                        if s1 >= n_op || s2 >= n_op {
                            return Err(HolesError::new("E_DECODE", "TRANS step out of range"));
                        }
                        V2ProofOp::Trans { s1, s2 }
                    }
                    2 => {
                        let s1 = r.u32()?;
                        let s2 = r.u32()?;
                        if s1 >= n_op || s2 >= n_op {
                            return Err(HolesError::new("E_DECODE", "MK_COMB step out of range"));
                        }
                        V2ProofOp::MkComb { s1, s2 }
                    }
                    3 => {
                        let fvar_id = r.u32()?;
                        let ty = r.u32()?;
                        let step = r.u32()?;
                        if ty >= n_ty || step >= n_op {
                            return Err(HolesError::new("E_DECODE", "ABS operand out of range"));
                        }
                        V2ProofOp::Abs { fvar_id, ty, step }
                    }
                    4 => {
                        let abs_t = r.u32()?;
                        let arg = r.u32()?;
                        if abs_t >= n_tm || arg >= n_tm {
                            return Err(HolesError::new("E_DECODE", "BETA term out of range"));
                        }
                        V2ProofOp::Beta { abs_t, arg }
                    }
                    5 => {
                        let prop = r.u32()?;
                        if prop >= n_tm {
                            return Err(HolesError::new("E_DECODE", "ASSUME term out of range"));
                        }
                        V2ProofOp::Assume { prop }
                    }
                    6 => {
                        let s_eq = r.u32()?;
                        let s_p = r.u32()?;
                        if s_eq >= n_op || s_p >= n_op {
                            return Err(HolesError::new("E_DECODE", "EQ_MP step out of range"));
                        }
                        V2ProofOp::EqMp { s_eq, s_p }
                    }
                    7 => {
                        let s1 = r.u32()?;
                        let s2 = r.u32()?;
                        if s1 >= n_op || s2 >= n_op {
                            return Err(HolesError::new("E_DECODE", "DEDUCT_ANTISYM step out of range"));
                        }
                        V2ProofOp::DeductAntisym { s1, s2 }
                    }
                    8 => {
                        let n = r.u32()? as usize;
                        if n > MAX_SUBST_LEN {
                            return Err(HolesError::new("E_LIMIT", "INST_TYPE subst exceeds limit"));
                        }
                        let mut subst = Vec::with_capacity(n);
                        for _ in 0..n {
                            let v = r.u16()?;
                            let ty = r.u32()?;
                            if ty >= n_ty {
                                return Err(HolesError::new("E_DECODE", "INST_TYPE ty out of range"));
                            }
                            subst.push((v, ty));
                        }
                        let step = r.u32()?;
                        if step >= n_op {
                            return Err(HolesError::new("E_DECODE", "INST_TYPE step out of range"));
                        }
                        V2ProofOp::InstType { subst, step }
                    }
                    9 => {
                        let n = r.u32()? as usize;
                        if n > MAX_SUBST_LEN {
                            return Err(HolesError::new("E_LIMIT", "INST_TERM subst exceeds limit"));
                        }
                        let mut subst = Vec::with_capacity(n);
                        for _ in 0..n {
                            let id = r.u32()?;
                            let ty = r.u32()?;
                            let tm = r.u32()?;
                            if ty >= n_ty || tm >= n_tm {
                                return Err(HolesError::new("E_DECODE", "INST_TERM operand out of range"));
                            }
                            subst.push((id, ty, tm));
                        }
                        let step = r.u32()?;
                        if step >= n_op {
                            return Err(HolesError::new("E_DECODE", "INST_TERM step out of range"));
                        }
                        V2ProofOp::InstTerm { subst, step }
                    }
                    10 | 11 => {
                        return Err(HolesError::new(
                            "E_DRAFT_DEFINES",
                            "DEF_CONST and DEF_TYPE are forbidden in .hld2 drafts",
                        ));
                    }
                    12 => {
                        let k = r.u8()?;
                        if k > 2 {
                            return Err(HolesError::new("E_AXIOM", format!("invalid axiom id {k}")));
                        }
                        V2ProofOp::Axiom { k }
                    }
                    13 => {
                        let digest = r.digest()?;
                        V2ProofOp::RefThm { digest }
                    }
                    _ => return Err(HolesError::new("E_DECODE", "unknown op code")),
                };
                records.push(Hld2Record::V2(V2Record::Op(op)));
                n_op += 1;
                last_was_step = true;
            }
            TAG_OP_HOLE => {
                let hole_id = r.u32()?;
                if hole_id != n_holes {
                    return Err(HolesError::new(
                        "E_DECODE",
                        format!("non-dense hole_id {hole_id}, expected {n_holes}"),
                    ));
                }
                let n_hyps = r.u32()? as usize;
                if n_hyps > MAX_SUBST_LEN {
                    return Err(HolesError::new("E_LIMIT", "hole hyp count exceeds limit"));
                }
                let mut hyps = Vec::with_capacity(n_hyps);
                for _ in 0..n_hyps {
                    let h = r.u32()?;
                    if h >= n_tm {
                        return Err(HolesError::new("E_DECODE", "hole hyp index out of range"));
                    }
                    hyps.push(h);
                }
                let concl = r.u32()?;
                if concl >= n_tm {
                    return Err(HolesError::new("E_DECODE", "hole concl index out of range"));
                }
                let label_len = r.u32()? as usize;
                if label_len > MAX_HOLE_LABEL_LEN {
                    return Err(HolesError::new("E_DECODE", "hole label exceeds 128 bytes"));
                }
                let label_bytes = r.take(label_len)?;
                let label = String::from_utf8(label_bytes.to_vec())
                    .map_err(|_| HolesError::new("E_DECODE", "non-UTF8 hole label"))?;
                validate_label(&label)?;
                records.push(Hld2Record::Hole {
                    hole_id,
                    hyps,
                    concl,
                    label,
                });
                n_holes += 1;
                n_op += 1;
                last_was_step = true;
            }
            other => {
                return Err(HolesError::new(
                    "E_DECODE",
                    format!("unknown .hld2 record tag 0x{other:02x}"),
                ));
            }
        }
        if n_op as usize > MAX_PROOF_OPS {
            return Err(HolesError::new("E_LIMIT", "op count exceeds MAX_PROOF_OPS"));
        }
    }

    if r.remaining() != 0 {
        return Err(HolesError::new("E_DECODE", "trailing bytes in .hld2"));
    }
    if n_op == 0 || !last_was_step {
        return Err(HolesError::new(
            "E_DECODE",
            ".hld2 must end with an op or HOLE record",
        ));
    }

    Ok(Hld2Draft { records })
}

// ============================================================================
// Primitive Connective Builders & Term Helpers (Lock 1 §1.2)
// ============================================================================

pub fn ty_bbb() -> HType {
    HType::fun_ty(
        HType::bool_ty(),
        HType::fun_ty(HType::bool_ty(), HType::bool_ty()),
    )
}

pub fn mk_identity_bool() -> HTerm {
    HTerm::abs(HType::bool_ty(), HTerm::BVar(0, HType::bool_ty()))
}

pub fn mk_k2_bool() -> HTerm {
    HTerm::abs(
        HType::bool_ty(),
        HTerm::abs(HType::bool_ty(), HTerm::BVar(0, HType::bool_ty())),
    )
}

pub fn mk_k1_bool() -> HTerm {
    HTerm::abs(
        HType::bool_ty(),
        HTerm::abs(HType::bool_ty(), HTerm::BVar(1, HType::bool_ty())),
    )
}

pub fn mk_true() -> HTerm {
    let i = mk_identity_bool();
    HTerm::eq_typed(
        HType::fun_ty(HType::bool_ty(), HType::bool_ty()),
        i.clone(),
        i,
    )
}

pub fn mk_false() -> HTerm {
    let i = mk_identity_bool();
    let const_t = HTerm::abs(HType::bool_ty(), mk_true());
    HTerm::eq_typed(
        HType::fun_ty(HType::bool_ty(), HType::bool_ty()),
        i,
        const_t,
    )
}

pub fn mk_and(p: HTerm, q: HTerm) -> HTerm {
    let bbb = ty_bbb();
    let f = HTerm::BVar(0, bbb.clone());
    let lhs = HTerm::abs(bbb.clone(), HTerm::app(HTerm::app(f.clone(), p), q));
    let t = mk_true();
    let rhs = HTerm::abs(bbb.clone(), HTerm::app(HTerm::app(f, t.clone()), t));
    HTerm::eq_typed(HType::fun_ty(bbb, HType::bool_ty()), lhs, rhs)
}

pub fn mk_imp(p: HTerm, q: HTerm) -> HTerm {
    HTerm::eq_typed(HType::bool_ty(), mk_and(p.clone(), q), p)
}

pub fn mk_not(p: HTerm) -> HTerm {
    mk_imp(p, mk_false())
}

pub fn mk_forall(var_id: u32, ty: HType, body: HTerm) -> HTerm {
    let abs_body = abstract_fvar(&body, var_id, &ty, 0);
    let lhs = HTerm::abs(ty.clone(), abs_body);
    let rhs = HTerm::abs(ty.clone(), mk_true());
    HTerm::eq_typed(HType::fun_ty(ty, HType::bool_ty()), lhs, rhs)
}

pub fn mk_curried_imp(hyps: &[HTerm], concl: HTerm) -> HTerm {
    let mut acc = concl;
    for h in hyps.iter().rev() {
        acc = mk_imp(h.clone(), acc);
    }
    acc
}

pub fn view_eq(tm: &HTerm) -> Option<(&HType, &HTerm, &HTerm)> {
    let HTerm::App(f1, rhs) = tm else {
        return None;
    };
    let HTerm::App(eq_c, lhs) = f1.as_ref() else {
        return None;
    };
    let HTerm::Const(ext, ty_args) = eq_c.as_ref() else {
        return None;
    };
    if *ext == V2_CONST_EQ && ty_args.len() == 1 {
        Some((&ty_args[0], lhs.as_ref(), rhs.as_ref()))
    } else {
        None
    }
}

pub fn is_true_term(tm: &HTerm) -> bool {
    let Some((ty, l, r)) = view_eq(tm) else {
        return false;
    };
    let b2b = HType::fun_ty(HType::bool_ty(), HType::bool_ty());
    if *ty != b2b {
        return false;
    }
    let id = mk_identity_bool();
    *l == id && *r == id
}

pub fn view_and(tm: &HTerm) -> Option<(&HTerm, &HTerm)> {
    let (ty, lhs, rhs) = view_eq(tm)?;
    let bbb = ty_bbb();
    if *ty != HType::fun_ty(bbb.clone(), HType::bool_ty()) {
        return None;
    }
    let HTerm::Abs(d1, body1) = lhs else {
        return None;
    };
    let HTerm::Abs(d2, body2) = rhs else {
        return None;
    };
    if *d1 != bbb || *d2 != bbb {
        return None;
    }
    let HTerm::App(f_p, q) = body1.as_ref() else {
        return None;
    };
    let HTerm::App(f0, p) = f_p.as_ref() else {
        return None;
    };
    if *f0.as_ref() != HTerm::BVar(0, bbb.clone()) {
        return None;
    }
    let HTerm::App(rf_t1, rt2) = body2.as_ref() else {
        return None;
    };
    let HTerm::App(rf0, rt1) = rf_t1.as_ref() else {
        return None;
    };
    if *rf0.as_ref() != HTerm::BVar(0, bbb) || !is_true_term(rt1) || !is_true_term(rt2) {
        return None;
    }
    Some((p.as_ref(), q.as_ref()))
}

pub fn view_imp(tm: &HTerm) -> Option<(&HTerm, &HTerm)> {
    let (ty, lhs, rhs) = view_eq(tm)?;
    if *ty != HType::bool_ty() {
        return None;
    }
    let (p, q) = view_and(lhs)?;
    if p == rhs {
        Some((p, q))
    } else {
        None
    }
}

pub fn view_forall(tm: &HTerm) -> Option<(&HType, &HTerm)> {
    let (ty, lhs, rhs) = view_eq(tm)?;
    let HType::App(V2_TY_FUN, fun_args) = ty else {
        return None;
    };
    if fun_args.len() != 2 || fun_args[1] != HType::bool_ty() {
        return None;
    }
    let dom = &fun_args[0];
    let HTerm::Abs(d1, body) = lhs else {
        return None;
    };
    let HTerm::Abs(d2, t_rhs) = rhs else {
        return None;
    };
    if d1 == dom && d2 == dom && is_true_term(t_rhs) {
        Some((dom, body.as_ref()))
    } else {
        None
    }
}

pub fn bvar_depth(tm: &HTerm) -> u32 {
    match tm {
        HTerm::BVar(i, _) => i.saturating_add(1),
        HTerm::FVar(_, _) | HTerm::Const(_, _) => 0,
        HTerm::App(f, x) => bvar_depth(f).max(bvar_depth(x)),
        HTerm::Abs(_, body) => bvar_depth(body).saturating_sub(1),
    }
}

pub fn is_closed(tm: &HTerm) -> bool {
    bvar_depth(tm) == 0
}

pub fn inst_bvar(tm: &HTerm, target: u32, arg: &HTerm) -> HTerm {
    match tm {
        HTerm::BVar(i, ty) => {
            if *i == target {
                arg.clone()
            } else if *i > target {
                HTerm::BVar(*i - 1, ty.clone())
            } else {
                tm.clone()
            }
        }
        HTerm::FVar(_, _) | HTerm::Const(_, _) => tm.clone(),
        HTerm::App(f, x) => HTerm::app(inst_bvar(f, target, arg), inst_bvar(x, target, arg)),
        HTerm::Abs(dom, body) => HTerm::abs(dom.clone(), inst_bvar(body, target + 1, arg)),
    }
}

pub fn abstract_fvar(tm: &HTerm, fvar_id: u32, fvar_ty: &HType, level: u32) -> HTerm {
    match tm {
        HTerm::BVar(i, ty) => {
            if *i >= level {
                HTerm::BVar(*i + 1, ty.clone())
            } else {
                tm.clone()
            }
        }
        HTerm::FVar(id, ty) => {
            if *id == fvar_id && ty == fvar_ty {
                HTerm::BVar(level, ty.clone())
            } else {
                tm.clone()
            }
        }
        HTerm::Const(_, _) => tm.clone(),
        HTerm::App(f, x) => HTerm::app(
            abstract_fvar(f, fvar_id, fvar_ty, level),
            abstract_fvar(x, fvar_id, fvar_ty, level),
        ),
        HTerm::Abs(dom, body) => {
            HTerm::abs(dom.clone(), abstract_fvar(body, fvar_id, fvar_ty, level + 1))
        }
    }
}

pub fn subst_type_in_type(ty: &HType, map: &BTreeMap<u16, HType>) -> HType {
    match ty {
        HType::Var(v) => map.get(v).cloned().unwrap_or_else(|| ty.clone()),
        HType::App(ctor, args) => HType::App(
            *ctor,
            args.iter().map(|a| subst_type_in_type(a, map)).collect(),
        ),
    }
}

pub fn subst_type_in_term(tm: &HTerm, map: &BTreeMap<u16, HType>) -> HTerm {
    if map.is_empty() {
        return tm.clone();
    }
    match tm {
        HTerm::BVar(i, ty) => HTerm::BVar(*i, subst_type_in_type(ty, map)),
        HTerm::FVar(id, ty) => HTerm::FVar(*id, subst_type_in_type(ty, map)),
        HTerm::Const(ext, args) => HTerm::Const(
            *ext,
            args.iter().map(|a| subst_type_in_type(a, map)).collect(),
        ),
        HTerm::App(f, x) => HTerm::app(subst_type_in_term(f, map), subst_type_in_term(x, map)),
        HTerm::Abs(dom, body) => {
            HTerm::abs(subst_type_in_type(dom, map), subst_type_in_term(body, map))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FVarKey {
    pub id: u32,
    pub ty_canon: Vec<u8>,
}

impl FVarKey {
    pub fn new(id: u32, ty: &HType) -> Self {
        Self {
            id,
            ty_canon: canon_type(ty).unwrap_or_default(),
        }
    }
}

pub fn subst_fvars_in_term(tm: &HTerm, map: &BTreeMap<FVarKey, HTerm>) -> HTerm {
    if map.is_empty() {
        return tm.clone();
    }
    match tm {
        HTerm::BVar(_, _) | HTerm::Const(_, _) => tm.clone(),
        HTerm::FVar(id, ty) => map
            .get(&FVarKey::new(*id, ty))
            .cloned()
            .unwrap_or_else(|| tm.clone()),
        HTerm::App(f, x) => HTerm::app(subst_fvars_in_term(f, map), subst_fvars_in_term(x, map)),
        HTerm::Abs(dom, body) => HTerm::abs(dom.clone(), subst_fvars_in_term(body, map)),
    }
}

pub fn collect_free_vars(tm: &HTerm, out: &mut BTreeMap<(u32, Vec<u8>), HType>) {
    match tm {
        HTerm::FVar(id, ty) => {
            let key_bytes = canon_type(ty).unwrap_or_default();
            out.entry((*id, key_bytes)).or_insert_with(|| ty.clone());
        }
        HTerm::BVar(_, _) | HTerm::Const(_, _) => {}
        HTerm::App(f, x) => {
            collect_free_vars(f, out);
            collect_free_vars(x, out);
        }
        HTerm::Abs(_, body) => collect_free_vars(body, out),
    }
}

pub fn has_fvar(tm: &HTerm, fvar_id: u32, fvar_ty: &HType) -> bool {
    match tm {
        HTerm::FVar(id, ty) => *id == fvar_id && ty == fvar_ty,
        HTerm::BVar(_, _) | HTerm::Const(_, _) => false,
        HTerm::App(f, x) => has_fvar(f, fvar_id, fvar_ty) || has_fvar(x, fvar_id, fvar_ty),
        HTerm::Abs(_, body) => has_fvar(body, fvar_id, fvar_ty),
    }
}

pub fn max_fvar_id(tm: &HTerm) -> u32 {
    match tm {
        HTerm::FVar(id, _) => *id,
        HTerm::BVar(_, _) | HTerm::Const(_, _) => 0,
        HTerm::App(f, x) => max_fvar_id(f).max(max_fvar_id(x)),
        HTerm::Abs(_, body) => max_fvar_id(body),
    }
}

pub fn decode_canon_type(bytes: &[u8]) -> Result<(HType, usize), HolesError> {
    let mut r = Reader::new(bytes);
    let ty = decode_canon_type_rec(&mut r, 0)?;
    Ok((ty, r.pos))
}

fn decode_canon_type_rec(r: &mut Reader<'_>, depth: usize) -> Result<HType, HolesError> {
    if depth > MAX_AST_DEPTH {
        return Err(HolesError::new("E_LIMIT", "canon type depth exceeded"));
    }
    let tag = r.u8()?;
    match tag {
        TAG_TY_VAR => Ok(HType::Var(r.u16()?)),
        TAG_TY_APP => {
            let ctor_ext = r.u32()?;
            let n = r.u16()? as usize;
            if n > MAX_TY_ARITY as usize {
                return Err(HolesError::new("E_LIMIT", "canon type arity exceeded"));
            }
            let mut args = Vec::with_capacity(n);
            for _ in 0..n {
                args.push(decode_canon_type_rec(r, depth + 1)?);
            }
            Ok(HType::App(ctor_ext, args))
        }
        other => Err(HolesError::new(
            "E_DECODE",
            format!("bad canon type tag 0x{other:02x}"),
        )),
    }
}

pub fn decode_canon_term(bytes: &[u8]) -> Result<HTerm, HolesError> {
    let mut r = Reader::new(bytes);
    let tm = decode_canon_term_rec(&mut r, 0)?;
    if r.remaining() != 0 {
        return Err(HolesError::new("E_DECODE", "trailing bytes in canon term"));
    }
    Ok(tm)
}

fn decode_canon_term_rec(r: &mut Reader<'_>, depth: usize) -> Result<HTerm, HolesError> {
    if depth > MAX_AST_DEPTH {
        return Err(HolesError::new("E_LIMIT", "canon term depth exceeded"));
    }
    let tag = r.u8()?;
    match tag {
        TAG_TM_BVAR => {
            let idx = r.u32()?;
            let ty = decode_canon_type_rec(r, depth + 1)?;
            Ok(HTerm::BVar(idx, ty))
        }
        TAG_TM_FVAR => {
            let id = r.u32()?;
            let ty = decode_canon_type_rec(r, depth + 1)?;
            Ok(HTerm::FVar(id, ty))
        }
        TAG_TM_CONST => {
            let ext = r.u32()?;
            let n = r.u16()? as usize;
            if n > MAX_TY_ARITY as usize {
                return Err(HolesError::new("E_LIMIT", "canon const arity exceeded"));
            }
            let mut args = Vec::with_capacity(n);
            for _ in 0..n {
                args.push(decode_canon_type_rec(r, depth + 1)?);
            }
            Ok(HTerm::Const(ext, args))
        }
        TAG_TM_APP => {
            let f = decode_canon_term_rec(r, depth + 1)?;
            let x = decode_canon_term_rec(r, depth + 1)?;
            Ok(HTerm::app(f, x))
        }
        TAG_TM_ABS => {
            let dom = decode_canon_type_rec(r, depth + 1)?;
            let body = decode_canon_term_rec(r, depth + 1)?;
            Ok(HTerm::abs(dom, body))
        }
        other => Err(HolesError::new(
            "E_DECODE",
            format!("bad canon term tag 0x{other:02x}"),
        )),
    }
}

// ============================================================================
// Untrusted v2 Step Checker Environment
// ============================================================================

#[derive(Debug, Clone, Default)]
pub struct HoleEnv {
    pub ctor_arities: BTreeMap<u32, u16>,
    pub const_sigs: BTreeMap<u32, (u16, HType)>,
    pub thms: BTreeMap<[u8; 128], HTerm>,
}

impl HoleEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn lookup_ctor_arity(&self, ext: u32) -> Option<u16> {
        match ext {
            V2_TY_BOOL | V2_TY_IND => Some(0),
            V2_TY_FUN => Some(2),
            other => self.ctor_arities.get(&other).copied(),
        }
    }

    pub fn lookup_const_sig(&self, ext: u32) -> Option<(u16, HType)> {
        match ext {
            V2_CONST_EQ => Some((
                1,
                HType::fun_ty(
                    HType::Var(0),
                    HType::fun_ty(HType::Var(0), HType::bool_ty()),
                ),
            )),
            V2_CONST_CHOICE => Some((
                1,
                HType::fun_ty(
                    HType::fun_ty(HType::Var(0), HType::bool_ty()),
                    HType::Var(0),
                ),
            )),
            other => self.const_sigs.get(&other).cloned(),
        }
    }

    pub fn infer_type(&self, tm: &HTerm) -> Result<HType, HolesError> {
        match tm {
            HTerm::BVar(_, ty) | HTerm::FVar(_, ty) => Ok(ty.clone()),
            HTerm::Const(ext, args) => {
                let (arity, sig_ty) = self.lookup_const_sig(*ext).ok_or_else(|| {
                    HolesError::new("E_UNKNOWN_CONST", format!("unknown const 0x{ext:08x}"))
                })?;
                if args.len() != arity as usize {
                    return Err(HolesError::new(
                        "E_TYPE",
                        format!("const 0x{ext:08x} arity mismatch"),
                    ));
                }
                let mut subst = BTreeMap::new();
                for (i, a) in args.iter().enumerate() {
                    subst.insert(i as u16, a.clone());
                }
                Ok(subst_type_in_type(&sig_ty, &subst))
            }
            HTerm::App(f, x) => {
                let ft = self.infer_type(f)?;
                let xt = self.infer_type(x)?;
                match ft {
                    HType::App(V2_TY_FUN, ref fargs) if fargs.len() == 2 && fargs[0] == xt => {
                        Ok(fargs[1].clone())
                    }
                    _ => Err(HolesError::new("E_TYPE", "application type mismatch")),
                }
            }
            HTerm::Abs(dom, body) => {
                check_binder_consistency(body, 0, dom)?;
                let bt = self.infer_type(body)?;
                Ok(HType::fun_ty(dom.clone(), bt))
            }
        }
    }
}

fn check_binder_consistency(tm: &HTerm, level: u32, expected: &HType) -> Result<(), HolesError> {
    match tm {
        HTerm::BVar(i, ty) => {
            if *i == level && ty != expected {
                return Err(HolesError::new("E_TYPE", "binder type annotation mismatch"));
            }
            Ok(())
        }
        HTerm::FVar(_, _) | HTerm::Const(_, _) => Ok(()),
        HTerm::App(f, x) => {
            check_binder_consistency(f, level, expected)?;
            check_binder_consistency(x, level, expected)
        }
        HTerm::Abs(_, body) => check_binder_consistency(body, level + 1, expected),
    }
}

fn axiom_term(k: u8) -> Result<HTerm, HolesError> {
    match k {
        0 => {
            // AX_ETA: Eq_{'0->'1}(Abs('0, App(f, BVar(0,'0))), f)
            let t0 = HType::Var(0);
            let t1 = HType::Var(1);
            let fty = HType::fun_ty(t0.clone(), t1);
            let f = HTerm::FVar(0, fty.clone());
            let lhs = HTerm::abs(t0.clone(), HTerm::app(f.clone(), HTerm::BVar(0, t0)));
            Ok(HTerm::eq_typed(fty, lhs, f))
        }
        1 => {
            // AX_CHOICE: imp(App(P,x), App(P, App(Const(CHOICE,['0]), P)))
            let t0 = HType::Var(0);
            let pty = HType::fun_ty(t0.clone(), HType::bool_ty());
            let p = HTerm::FVar(0, pty);
            let x = HTerm::FVar(1, t0.clone());
            let lhs = HTerm::app(p.clone(), x);
            let ch = HTerm::app(HTerm::Const(V2_CONST_CHOICE, vec![t0]), p.clone());
            let rhs = HTerm::app(p, ch);
            Ok(mk_imp(lhs, rhs))
        }
        2 => {
            // AX_INFINITY
            let ind = HType::ind_ty();
            let fty = HType::fun_ty(ind.clone(), ind.clone());
            let f = HTerm::FVar(0, fty.clone());
            let x = HTerm::FVar(1, ind.clone());
            let y = HTerm::FVar(2, ind.clone());
            let fx = HTerm::app(f.clone(), x.clone());
            let fy = HTerm::app(f.clone(), y.clone());
            let inj = mk_forall(
                1,
                ind.clone(),
                mk_forall(
                    2,
                    ind.clone(),
                    mk_imp(
                        HTerm::eq_typed(ind.clone(), fx, fy.clone()),
                        HTerm::eq_typed(ind.clone(), x.clone(), y.clone()),
                    ),
                ),
            );
            let q10 = HTerm::FVar(10, HType::bool_ty());
            let ex_x = mk_forall(
                10,
                HType::bool_ty(),
                mk_imp(
                    mk_forall(
                        1,
                        ind.clone(),
                        mk_imp(HTerm::eq_typed(ind.clone(), HTerm::app(f, x), y), q10.clone()),
                    ),
                    q10,
                ),
            );
            let surj = mk_forall(2, ind, ex_x);
            let body = mk_and(inj, mk_not(surj));
            let q11 = HTerm::FVar(11, HType::bool_ty());
            let ex_f = mk_forall(
                11,
                HType::bool_ty(),
                mk_imp(mk_forall(0, fty, mk_imp(body, q11.clone())), q11),
            );
            Ok(ex_f)
        }
        _ => Err(HolesError::new("E_AXIOM", format!("invalid axiom id {k}"))),
    }
}

#[derive(Debug, Clone)]
struct CheckedStep {
    hyps: BTreeMap<Vec<u8>, HTerm>,
    concl: HTerm,
}

impl CheckedStep {
    fn new_empty(concl: HTerm) -> Self {
        Self {
            hyps: BTreeMap::new(),
            concl,
        }
    }
}

fn merge_hyps(
    a: &BTreeMap<Vec<u8>, HTerm>,
    b: &BTreeMap<Vec<u8>, HTerm>,
) -> BTreeMap<Vec<u8>, HTerm> {
    let mut out = a.clone();
    for (k, v) in b {
        out.entry(k.clone()).or_insert_with(|| v.clone());
    }
    out
}

fn check_v2_op(
    op: &V2ProofOp,
    types: &[HType],
    terms: &[HTerm],
    steps: &[CheckedStep],
    env: &HoleEnv,
) -> Result<CheckedStep, HolesError> {
    match op {
        V2ProofOp::Refl { term } => {
            let t = terms
                .get(*term as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "REFL term out of range"))?;
            if !is_closed(t) {
                return Err(HolesError::new("E_RULE", "REFL term must be closed"));
            }
            let ty = env.infer_type(t)?;
            Ok(CheckedStep::new_empty(HTerm::eq_typed(ty, t.clone(), t.clone())))
        }
        V2ProofOp::Trans { s1, s2 } => {
            let st1 = steps
                .get(*s1 as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "TRANS s1 out of range"))?;
            let st2 = steps
                .get(*s2 as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "TRANS s2 out of range"))?;
            let (ty1, a, b) = view_eq(&st1.concl)
                .ok_or_else(|| HolesError::new("E_RULE", "TRANS s1 is not an equality"))?;
            let (ty2, b2, c) = view_eq(&st2.concl)
                .ok_or_else(|| HolesError::new("E_RULE", "TRANS s2 is not an equality"))?;
            if ty1 != ty2 || b != b2 {
                return Err(HolesError::new("E_RULE", "TRANS middle terms do not match"));
            }
            Ok(CheckedStep {
                hyps: merge_hyps(&st1.hyps, &st2.hyps),
                concl: HTerm::eq_typed(ty1.clone(), a.clone(), c.clone()),
            })
        }
        V2ProofOp::MkComb { s1, s2 } => {
            let st1 = steps
                .get(*s1 as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "MK_COMB s1 out of range"))?;
            let st2 = steps
                .get(*s2 as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "MK_COMB s2 out of range"))?;
            let (fty, f, g) = view_eq(&st1.concl)
                .ok_or_else(|| HolesError::new("E_RULE", "MK_COMB s1 is not an equality"))?;
            let (xty, x, y) = view_eq(&st2.concl)
                .ok_or_else(|| HolesError::new("E_RULE", "MK_COMB s2 is not an equality"))?;
            let HType::App(V2_TY_FUN, ref fargs) = fty else {
                return Err(HolesError::new("E_TYPE", "MK_COMB s1 is not function equality"));
            };
            if fargs.len() != 2 || &fargs[0] != xty {
                return Err(HolesError::new("E_TYPE", "MK_COMB domain type mismatch"));
            }
            Ok(CheckedStep {
                hyps: merge_hyps(&st1.hyps, &st2.hyps),
                concl: HTerm::eq_typed(
                    fargs[1].clone(),
                    HTerm::app(f.clone(), x.clone()),
                    HTerm::app(g.clone(), y.clone()),
                ),
            })
        }
        V2ProofOp::Abs { fvar_id, ty, step } => {
            let vty = types
                .get(*ty as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "ABS ty out of range"))?;
            let st = steps
                .get(*step as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "ABS step out of range"))?;
            let (eq_ty, l, r) = view_eq(&st.concl)
                .ok_or_else(|| HolesError::new("E_RULE", "ABS step is not an equality"))?;
            for h in st.hyps.values() {
                if has_fvar(h, *fvar_id, vty) {
                    return Err(HolesError::new("E_RULE", "ABS variable is free in hypotheses"));
                }
            }
            let al = HTerm::abs(vty.clone(), abstract_fvar(l, *fvar_id, vty, 0));
            let ar = HTerm::abs(vty.clone(), abstract_fvar(r, *fvar_id, vty, 0));
            Ok(CheckedStep {
                hyps: st.hyps.clone(),
                concl: HTerm::eq_typed(HType::fun_ty(vty.clone(), eq_ty.clone()), al, ar),
            })
        }
        V2ProofOp::Beta { abs_t, arg } => {
            let at = terms
                .get(*abs_t as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "BETA abs_t out of range"))?;
            let ar = terms
                .get(*arg as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "BETA arg out of range"))?;
            if !is_closed(at) || !is_closed(ar) {
                return Err(HolesError::new("E_RULE", "BETA operands must be closed"));
            }
            let HTerm::Abs(dom, body) = at else {
                return Err(HolesError::new("E_RULE", "BETA abs_t is not an abstraction"));
            };
            let arg_ty = env.infer_type(ar)?;
            if &arg_ty != dom {
                return Err(HolesError::new("E_TYPE", "BETA argument type mismatch"));
            }
            let reduced = inst_bvar(body, 0, ar);
            let res_ty = env.infer_type(&reduced)?;
            Ok(CheckedStep::new_empty(HTerm::eq_typed(
                res_ty,
                HTerm::app(at.clone(), ar.clone()),
                reduced,
            )))
        }
        V2ProofOp::Assume { prop } => {
            let p = terms
                .get(*prop as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "ASSUME prop out of range"))?;
            if !is_closed(p) {
                return Err(HolesError::new("E_RULE", "ASSUME prop must be closed"));
            }
            if env.infer_type(p)? != HType::bool_ty() {
                return Err(HolesError::new("E_TYPE", "ASSUME prop must have type bool"));
            }
            let mut hyps = BTreeMap::new();
            hyps.insert(canon_term(p)?, p.clone());
            Ok(CheckedStep {
                hyps,
                concl: p.clone(),
            })
        }
        V2ProofOp::EqMp { s_eq, s_p } => {
            let st_eq = steps
                .get(*s_eq as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "EQ_MP s_eq out of range"))?;
            let st_p = steps
                .get(*s_p as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "EQ_MP s_p out of range"))?;
            let (ty, p, q) = view_eq(&st_eq.concl)
                .ok_or_else(|| HolesError::new("E_RULE", "EQ_MP s_eq is not an equality"))?;
            if *ty != HType::bool_ty() || st_p.concl != *p {
                return Err(HolesError::new("E_RULE", "EQ_MP premise mismatch"));
            }
            Ok(CheckedStep {
                hyps: merge_hyps(&st_eq.hyps, &st_p.hyps),
                concl: q.clone(),
            })
        }
        V2ProofOp::DeductAntisym { s1, s2 } => {
            let st1 = steps
                .get(*s1 as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "DEDUCT_ANTISYM s1 out of range"))?;
            let st2 = steps
                .get(*s2 as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "DEDUCT_ANTISYM s2 out of range"))?;
            let p_key = canon_term(&st1.concl)?;
            let q_key = canon_term(&st2.concl)?;
            let mut hyps = BTreeMap::new();
            for (k, v) in &st1.hyps {
                if *k != q_key {
                    hyps.insert(k.clone(), v.clone());
                }
            }
            for (k, v) in &st2.hyps {
                if *k != p_key {
                    hyps.insert(k.clone(), v.clone());
                }
            }
            Ok(CheckedStep {
                hyps,
                concl: HTerm::eq_typed(HType::bool_ty(), st1.concl.clone(), st2.concl.clone()),
            })
        }
        V2ProofOp::InstType { subst, step } => {
            let st = steps
                .get(*step as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "INST_TYPE step out of range"))?;
            let mut map = BTreeMap::new();
            for &(v, ty_idx) in subst {
                let ty = types
                    .get(ty_idx as usize)
                    .ok_or_else(|| HolesError::new("E_DECODE", "INST_TYPE ty out of range"))?;
                if map.insert(v, ty.clone()).is_some() {
                    return Err(HolesError::new("E_DUPLICATE", "duplicate var in INST_TYPE"));
                }
            }
            let mut hyps = BTreeMap::new();
            for h in st.hyps.values() {
                let nh = subst_type_in_term(h, &map);
                hyps.insert(canon_term(&nh)?, nh);
            }
            Ok(CheckedStep {
                hyps,
                concl: subst_type_in_term(&st.concl, &map),
            })
        }
        V2ProofOp::InstTerm { subst, step } => {
            let st = steps
                .get(*step as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "INST_TERM step out of range"))?;
            let mut map = BTreeMap::new();
            for &(id, ty_idx, tm_idx) in subst {
                let ty = types
                    .get(ty_idx as usize)
                    .ok_or_else(|| HolesError::new("E_DECODE", "INST_TERM ty out of range"))?;
                let tm = terms
                    .get(tm_idx as usize)
                    .ok_or_else(|| HolesError::new("E_DECODE", "INST_TERM tm out of range"))?;
                if !is_closed(tm) {
                    return Err(HolesError::new("E_RULE", "INST_TERM replacement must be closed"));
                }
                if env.infer_type(tm)? != *ty {
                    return Err(HolesError::new("E_TYPE", "INST_TERM type mismatch"));
                }
                if map.insert(FVarKey::new(id, ty), tm.clone()).is_some() {
                    return Err(HolesError::new("E_DUPLICATE", "duplicate key in INST_TERM"));
                }
            }
            let mut hyps = BTreeMap::new();
            for h in st.hyps.values() {
                let nh = subst_fvars_in_term(h, &map);
                hyps.insert(canon_term(&nh)?, nh);
            }
            Ok(CheckedStep {
                hyps,
                concl: subst_fvars_in_term(&st.concl, &map),
            })
        }
        V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. } => Err(HolesError::new(
            "E_FRAGMENT_DEFINES",
            "DEF_CONST and DEF_TYPE are forbidden",
        )),
        V2ProofOp::Axiom { k } => Ok(CheckedStep::new_empty(axiom_term(*k)?)),
        V2ProofOp::RefThm { digest } => {
            let concl = env.thms.get(&digest.0).ok_or_else(|| {
                HolesError::new(
                    "E_UNKNOWN_THM",
                    format!("unknown REF_THM {}", digest.to_hex()),
                )
            })?;
            Ok(CheckedStep::new_empty(concl.clone()))
        }
    }
}

fn materialize_v2_type(rec: &V2Record, types: &[HType], env: &HoleEnv) -> Result<Option<HType>, HolesError> {
    match rec {
        V2Record::TyVar { var_id } => Ok(Some(HType::Var(*var_id))),
        V2Record::TyApp { ctor_ext, args } => {
            if let Some(expected_arity) = env.lookup_ctor_arity(*ctor_ext) {
                if args.len() != expected_arity as usize {
                    return Err(HolesError::new(
                        "E_TYPE",
                        format!("ctor 0x{ctor_ext:08x} arity mismatch"),
                    ));
                }
            }
            let mut v = Vec::with_capacity(args.len());
            for &a in args {
                let t = types
                    .get(a as usize)
                    .ok_or_else(|| HolesError::new("E_DECODE", "type index out of range"))?;
                v.push(t.clone());
            }
            Ok(Some(HType::App(*ctor_ext, v)))
        }
        _ => Ok(None),
    }
}

fn materialize_v2_term(
    rec: &V2Record,
    types: &[HType],
    terms: &[HTerm],
    env: &HoleEnv,
) -> Result<Option<HTerm>, HolesError> {
    match rec {
        V2Record::TmBVar { idx, ty_idx } => {
            let ty = types
                .get(*ty_idx as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "BVar ty out of range"))?;
            Ok(Some(HTerm::BVar(*idx, ty.clone())))
        }
        V2Record::TmFVar { id, ty_idx } => {
            let ty = types
                .get(*ty_idx as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "FVar ty out of range"))?;
            Ok(Some(HTerm::FVar(*id, ty.clone())))
        }
        V2Record::TmConst { const_ext, ty_args } => {
            let mut v = Vec::with_capacity(ty_args.len());
            for &a in ty_args {
                let t = types
                    .get(a as usize)
                    .ok_or_else(|| HolesError::new("E_DECODE", "Const ty arg out of range"))?;
                v.push(t.clone());
            }
            let tm = HTerm::Const(*const_ext, v);
            let _ = env.infer_type(&tm)?;
            Ok(Some(tm))
        }
        V2Record::TmApp { fn_idx, arg_idx } => {
            let f = terms
                .get(*fn_idx as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "App fn out of range"))?;
            let x = terms
                .get(*arg_idx as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "App arg out of range"))?;
            let tm = HTerm::app(f.clone(), x.clone());
            let _ = env.infer_type(&tm)?;
            Ok(Some(tm))
        }
        V2Record::TmAbs {
            dom_ty_idx,
            body_tm_idx,
        } => {
            let dom = types
                .get(*dom_ty_idx as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "Abs dom out of range"))?;
            let body = terms
                .get(*body_tm_idx as usize)
                .ok_or_else(|| HolesError::new("E_DECODE", "Abs body out of range"))?;
            let tm = HTerm::abs(dom.clone(), body.clone());
            let _ = env.infer_type(&tm)?;
            Ok(Some(tm))
        }
        _ => Ok(None),
    }
}

// ============================================================================
// `extract_goals` (`wrela goals`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogMatchBrief {
    pub thm_hash: String,
    pub kind: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedHole {
    pub hole_id: u32,
    pub label: String,
    pub op_index: u32,
    pub hole_digest: Digest128,
    pub hyps: Vec<HTerm>,
    pub hyps_canon: Vec<Vec<u8>>,
    pub concl: HTerm,
    pub concl_canon: Vec<u8>,
    pub required_fragment_goal: HTerm,
    pub free_vars: Vec<(u32, HType)>,
    pub forbidden_abs_vars: Vec<(u32, HType)>,
    pub top_catalog_matches: Vec<CatalogMatchBrief>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoalsReport {
    pub schema_version: u32,
    pub draft_digest: Digest128,
    pub skeleton_valid: bool,
    pub total_ops: u32,
    pub top_goal: Option<HTerm>,
    pub holes: Vec<ExtractedHole>,
    pub error: Option<String>,
    pub elapsed_ms: u64,
}

pub fn extract_goals(draft_bytes: &[u8], env: &HoleEnv) -> Result<GoalsReport, HolesError> {
    let draft_digest = hv2_hld2(draft_bytes);
    let draft = decode_hld2(draft_bytes)?;

    let mut types: Vec<HType> = Vec::new();
    let mut terms: Vec<HTerm> = Vec::new();
    let mut steps: Vec<CheckedStep> = Vec::new();
    let mut holes: Vec<ExtractedHole> = Vec::new();

    for rec in &draft.records {
        match rec {
            Hld2Record::V2(v2) => {
                if let Some(ty) = materialize_v2_type(v2, &types, env)? {
                    types.push(ty);
                } else if let Some(tm) = materialize_v2_term(v2, &types, &terms, env)? {
                    terms.push(tm);
                } else if let V2Record::Op(op) = v2 {
                    let st = check_v2_op(op, &types, &terms, &steps, env)?;
                    steps.push(st);
                }
            }
            Hld2Record::Hole {
                hole_id,
                hyps,
                concl,
                label,
            } => {
                let op_index = steps.len() as u32;
                let concl_tm = terms
                    .get(*concl as usize)
                    .ok_or_else(|| HolesError::new("E_DECODE", "hole concl out of range"))?
                    .clone();
                if !is_closed(&concl_tm) {
                    return Err(HolesError::new("E_RULE", "hole concl must be closed"));
                }
                if env.infer_type(&concl_tm)? != HType::bool_ty() {
                    return Err(HolesError::new("E_TYPE", "hole concl must have type bool"));
                }
                let mut hyp_map: BTreeMap<Vec<u8>, HTerm> = BTreeMap::new();
                for &h_idx in hyps {
                    let h_tm = terms
                        .get(h_idx as usize)
                        .ok_or_else(|| HolesError::new("E_DECODE", "hole hyp out of range"))?
                        .clone();
                    if !is_closed(&h_tm) {
                        return Err(HolesError::new("E_RULE", "hole hyp must be closed"));
                    }
                    if env.infer_type(&h_tm)? != HType::bool_ty() {
                        return Err(HolesError::new("E_TYPE", "hole hyp must have type bool"));
                    }
                    let c = canon_term(&h_tm)?;
                    hyp_map.entry(c).or_insert(h_tm);
                }

                let hyps_canon: Vec<Vec<u8>> = hyp_map.keys().cloned().collect();
                let hyps_sorted: Vec<HTerm> = hyp_map.values().cloned().collect();
                let concl_canon = canon_term(&concl_tm)?;
                let hole_digest = compute_hole_digest(&hyps_canon, &concl_canon);
                let required_fragment_goal = mk_curried_imp(&hyps_sorted, concl_tm.clone());

                let mut fvars = BTreeMap::new();
                let mut forbidden = BTreeMap::new();
                for h in &hyps_sorted {
                    collect_free_vars(h, &mut fvars);
                    collect_free_vars(h, &mut forbidden);
                }
                collect_free_vars(&concl_tm, &mut fvars);

                let free_vars: Vec<(u32, HType)> =
                    fvars.into_iter().map(|((id, _), ty)| (id, ty)).collect();
                let forbidden_abs_vars: Vec<(u32, HType)> =
                    forbidden.into_iter().map(|((id, _), ty)| (id, ty)).collect();

                holes.push(ExtractedHole {
                    hole_id: *hole_id,
                    label: label.clone(),
                    op_index,
                    hole_digest,
                    hyps: hyps_sorted,
                    hyps_canon,
                    concl: concl_tm.clone(),
                    concl_canon,
                    required_fragment_goal,
                    free_vars,
                    forbidden_abs_vars,
                    top_catalog_matches: Vec::new(),
                });

                steps.push(CheckedStep {
                    hyps: hyp_map,
                    concl: concl_tm,
                });
            }
        }
    }

    let last = steps
        .last()
        .ok_or_else(|| HolesError::new("E_DECODE", "draft has zero ops"))?;
    if !last.hyps.is_empty() {
        return Err(HolesError::new(
            "E_RULE",
            "draft final step must have empty hypotheses",
        ));
    }

    Ok(GoalsReport {
        schema_version: HOLES_SCHEMA_VERSION,
        draft_digest,
        skeleton_valid: true,
        total_ops: steps.len() as u32,
        top_goal: Some(last.concl.clone()),
        holes,
        error: None,
        elapsed_ms: 0,
    })
}

// ============================================================================
// Deterministic Pool Emitter & Locked 37-op MP Gadget (`stitch`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum PoolTyKey {
    Var(u16),
    App(u32, Vec<u32>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum PoolTmKey {
    BVar(u32, u32),
    FVar(u32, u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Abs(u32, u32),
}

/// Deterministic structural hash-consing emitter for interleaved `V2Record` streams.
pub struct V2PoolEmitter {
    records: Vec<V2Record>,
    ty_map: BTreeMap<PoolTyKey, u32>,
    tm_map: BTreeMap<PoolTmKey, u32>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    mp_cached_g1_g16: Option<(u32, u32)>,
    cached_refl_id_bool: Option<u32>,
}

impl Default for V2PoolEmitter {
    fn default() -> Self {
        Self::new()
    }
}

impl V2PoolEmitter {
    pub fn new() -> Self {
        Self {
            records: Vec::new(),
            ty_map: BTreeMap::new(),
            tm_map: BTreeMap::new(),
            n_ty: 0,
            n_tm: 0,
            n_op: 0,
            mp_cached_g1_g16: None,
            cached_refl_id_bool: None,
        }
    }

    pub fn emit_type(&mut self, ty: &HType) -> u32 {
        match ty {
            HType::Var(v) => {
                let key = PoolTyKey::Var(*v);
                if let Some(&idx) = self.ty_map.get(&key) {
                    return idx;
                }
                let idx = self.n_ty;
                self.n_ty += 1;
                self.records.push(V2Record::TyVar { var_id: *v });
                self.ty_map.insert(key, idx);
                idx
            }
            HType::App(ctor, args) => {
                let arg_idxs: Vec<u32> = args.iter().map(|a| self.emit_type(a)).collect();
                let key = PoolTyKey::App(*ctor, arg_idxs.clone());
                if let Some(&idx) = self.ty_map.get(&key) {
                    return idx;
                }
                let idx = self.n_ty;
                self.n_ty += 1;
                self.records.push(V2Record::TyApp {
                    ctor_ext: *ctor,
                    args: arg_idxs,
                });
                self.ty_map.insert(key, idx);
                idx
            }
        }
    }

    pub fn emit_term(&mut self, tm: &HTerm) -> u32 {
        match tm {
            HTerm::BVar(i, ty) => {
                let ty_idx = self.emit_type(ty);
                let key = PoolTmKey::BVar(*i, ty_idx);
                if let Some(&idx) = self.tm_map.get(&key) {
                    return idx;
                }
                let idx = self.n_tm;
                self.n_tm += 1;
                self.records.push(V2Record::TmBVar { idx: *i, ty_idx });
                self.tm_map.insert(key, idx);
                idx
            }
            HTerm::FVar(id, ty) => {
                let ty_idx = self.emit_type(ty);
                let key = PoolTmKey::FVar(*id, ty_idx);
                if let Some(&idx) = self.tm_map.get(&key) {
                    return idx;
                }
                let idx = self.n_tm;
                self.n_tm += 1;
                self.records.push(V2Record::TmFVar { id: *id, ty_idx });
                self.tm_map.insert(key, idx);
                idx
            }
            HTerm::Const(ext, args) => {
                let ty_args: Vec<u32> = args.iter().map(|a| self.emit_type(a)).collect();
                let key = PoolTmKey::Const(*ext, ty_args.clone());
                if let Some(&idx) = self.tm_map.get(&key) {
                    return idx;
                }
                let idx = self.n_tm;
                self.n_tm += 1;
                self.records.push(V2Record::TmConst {
                    const_ext: *ext,
                    ty_args,
                });
                self.tm_map.insert(key, idx);
                idx
            }
            HTerm::App(f, x) => {
                let fn_idx = self.emit_term(f);
                let arg_idx = self.emit_term(x);
                let key = PoolTmKey::App(fn_idx, arg_idx);
                if let Some(&idx) = self.tm_map.get(&key) {
                    return idx;
                }
                let idx = self.n_tm;
                self.n_tm += 1;
                self.records.push(V2Record::TmApp { fn_idx, arg_idx });
                self.tm_map.insert(key, idx);
                idx
            }
            HTerm::Abs(dom, body) => {
                let dom_ty_idx = self.emit_type(dom);
                let body_tm_idx = self.emit_term(body);
                let key = PoolTmKey::Abs(dom_ty_idx, body_tm_idx);
                if let Some(&idx) = self.tm_map.get(&key) {
                    return idx;
                }
                let idx = self.n_tm;
                self.n_tm += 1;
                self.records.push(V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                });
                self.tm_map.insert(key, idx);
                idx
            }
        }
    }

    pub fn emit_ty_var(&mut self, var_id: u16) -> u32 {
        let key = PoolTyKey::Var(var_id);
        if let Some(&idx) = self.ty_map.get(&key) {
            return idx;
        }
        let idx = self.n_ty;
        self.n_ty += 1;
        self.records.push(V2Record::TyVar { var_id });
        self.ty_map.insert(key, idx);
        idx
    }

    pub fn emit_ty_app_raw(&mut self, ctor_ext: u32, args: Vec<u32>) -> u32 {
        let key = PoolTyKey::App(ctor_ext, args.clone());
        if let Some(&idx) = self.ty_map.get(&key) {
            return idx;
        }
        let idx = self.n_ty;
        self.n_ty += 1;
        self.records.push(V2Record::TyApp { ctor_ext, args });
        self.ty_map.insert(key, idx);
        idx
    }

    pub fn emit_tm_bvar_raw(&mut self, idx_b: u32, ty_idx: u32) -> u32 {
        let key = PoolTmKey::BVar(idx_b, ty_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(V2Record::TmBVar { idx: idx_b, ty_idx });
        self.tm_map.insert(key, idx);
        idx
    }

    pub fn emit_tm_fvar_raw(&mut self, id: u32, ty_idx: u32) -> u32 {
        let key = PoolTmKey::FVar(id, ty_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(V2Record::TmFVar { id, ty_idx });
        self.tm_map.insert(key, idx);
        idx
    }

    pub fn emit_tm_const_raw(&mut self, const_ext: u32, ty_args: Vec<u32>) -> u32 {
        let key = PoolTmKey::Const(const_ext, ty_args.clone());
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(V2Record::TmConst { const_ext, ty_args });
        self.tm_map.insert(key, idx);
        idx
    }

    pub fn emit_tm_app_raw(&mut self, fn_idx: u32, arg_idx: u32) -> u32 {
        let key = PoolTmKey::App(fn_idx, arg_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(V2Record::TmApp { fn_idx, arg_idx });
        self.tm_map.insert(key, idx);
        idx
    }

    pub fn emit_tm_abs_raw(&mut self, dom_ty_idx: u32, body_tm_idx: u32) -> u32 {
        let key = PoolTmKey::Abs(dom_ty_idx, body_tm_idx);
        if let Some(&idx) = self.tm_map.get(&key) {
            return idx;
        }
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(V2Record::TmAbs {
            dom_ty_idx,
            body_tm_idx,
        });
        self.tm_map.insert(key, idx);
        idx
    }

    pub fn push_op(&mut self, op: V2ProofOp) -> u32 {
        let idx = self.n_op;
        self.n_op += 1;
        self.records.push(V2Record::Op(op));
        idx
    }

    pub fn op_count(&self) -> u32 {
        self.n_op
    }

    pub fn into_holb(self) -> V2Holb {
        V2Holb {
            records: self.records,
        }
    }

    /// Exact locked 5-op `SYM(s: a=b; ty)` -> `Γ ⊢ b = a`.
    pub fn emit_sym(&mut self, s: u32, a: &HTerm, ty: &HType) -> u32 {
        let eq_c = self.emit_term(&HTerm::Const(V2_CONST_EQ, vec![ty.clone()]));
        let a_idx = self.emit_term(a);
        let r1 = self.push_op(V2ProofOp::Refl { term: eq_c });
        let r2 = self.push_op(V2ProofOp::MkComb { s1: r1, s2: s });
        let r3 = self.push_op(V2ProofOp::Refl { term: a_idx });
        let r4 = self.push_op(V2ProofOp::MkComb { s1: r2, s2: r3 });
        self.push_op(V2ProofOp::EqMp { s_eq: r4, s_p: r3 })
    }

    /// Exact locked 7-op `EQT_ELIM(s: q=T)` -> `Γ ⊢ q`.
    pub fn emit_eqt_elim(&mut self, s: u32, q: &HTerm) -> u32 {
        let t = self.emit_sym(s, q, &HType::bool_ty());
        let u = if let Some(u_idx) = self.cached_refl_id_bool {
            u_idx
        } else {
            let id_idx = self.emit_term(&mk_identity_bool());
            let idx = self.push_op(V2ProofOp::Refl { term: id_idx });
            self.cached_refl_id_bool = Some(idx);
            idx
        };
        self.push_op(V2ProofOp::EqMp { s_eq: t, s_p: u })
    }

    /// Emit reusable constant sub-steps `g1` (`REFL(k)`) and `g10..g16` (`App(R, k) = T`)
    /// once per stitched file (Lock 2 §3.2).
    fn ensure_and_elim2_constants(&mut self) -> (u32, u32) {
        if let Some(pair) = self.mp_cached_g1_g16 {
            return pair;
        }
        let bbb = ty_bbb();
        let k = mk_k2_bool();
        let id = mk_identity_bool();
        let t = mk_true();
        let r_abs = HTerm::abs(
            bbb.clone(),
            HTerm::app(HTerm::app(HTerm::BVar(0, bbb), t.clone()), t.clone()),
        );
        let k_idx = self.emit_term(&k);
        let id_idx = self.emit_term(&id);
        let t_idx = self.emit_term(&t);
        let r_idx = self.emit_term(&r_abs);

        let g1 = self.push_op(V2ProofOp::Refl { term: k_idx });
        let g10 = self.push_op(V2ProofOp::Beta {
            abs_t: r_idx,
            arg: k_idx,
        });
        let g11 = self.push_op(V2ProofOp::Beta {
            abs_t: k_idx,
            arg: t_idx,
        });
        let g12 = self.push_op(V2ProofOp::Refl { term: t_idx });
        let g13 = self.push_op(V2ProofOp::MkComb { s1: g11, s2: g12 });
        let g14 = self.push_op(V2ProofOp::Beta {
            abs_t: id_idx,
            arg: t_idx,
        });
        let g15 = self.push_op(V2ProofOp::Trans { s1: g13, s2: g14 });
        let g16 = self.push_op(V2ProofOp::Trans { s1: g10, s2: g15 });
        self.mp_cached_g1_g16 = Some((g1, g16));
        (g1, g16)
    }

    /// Exact locked 30-op `AND_ELIM2(s: and(p, q))` -> `Γ ⊢ q` (reusing `g1`, `g10..g16`).
    pub fn emit_and_elim2(&mut self, s: u32, p: &HTerm, q: &HTerm) -> u32 {
        let (g1, g16) = self.ensure_and_elim2_constants();
        let bbb = ty_bbb();
        let k = mk_k2_bool();
        let id = mk_identity_bool();
        let l_abs = HTerm::abs(
            bbb.clone(),
            HTerm::app(HTerm::app(HTerm::BVar(0, bbb), p.clone()), q.clone()),
        );
        let k_idx = self.emit_term(&k);
        let id_idx = self.emit_term(&id);
        let l_idx = self.emit_term(&l_abs);
        let p_idx = self.emit_term(p);
        let q_idx = self.emit_term(q);

        let g2 = self.push_op(V2ProofOp::MkComb { s1: s, s2: g1 });
        let g3 = self.push_op(V2ProofOp::Beta {
            abs_t: l_idx,
            arg: k_idx,
        });
        let g4 = self.push_op(V2ProofOp::Beta {
            abs_t: k_idx,
            arg: p_idx,
        });
        let g5 = self.push_op(V2ProofOp::Refl { term: q_idx });
        let g6 = self.push_op(V2ProofOp::MkComb { s1: g4, s2: g5 });
        let g7 = self.push_op(V2ProofOp::Beta {
            abs_t: id_idx,
            arg: q_idx,
        });
        let g8 = self.push_op(V2ProofOp::Trans { s1: g6, s2: g7 });
        let g9 = self.push_op(V2ProofOp::Trans { s1: g3, s2: g8 });
        let app_l_k = HTerm::app(l_abs, k);
        let g17 = self.emit_sym(g9, &app_l_k, &HType::bool_ty());
        let g18 = self.push_op(V2ProofOp::Trans { s1: g17, s2: g2 });
        let g19 = self.push_op(V2ProofOp::Trans { s1: g18, s2: g16 });
        self.emit_eqt_elim(g19, q)
    }

    /// Exact locked 37-op `MP(s: Γ ⊢ imp(p, q))` -> `{p} ∪ Γ ⊢ q`.
    pub fn emit_mp_assume(&mut self, s: u32, p: &HTerm, q: &HTerm) -> u32 {
        let p_idx = self.emit_term(p);
        let a = self.push_op(V2ProofOp::Assume { prop: p_idx });
        let and_pq = mk_and(p.clone(), q.clone());
        let sym_s = self.emit_sym(s, &and_pq, &HType::bool_ty());
        let e = self.push_op(V2ProofOp::EqMp { s_eq: sym_s, s_p: a });
        self.emit_and_elim2(e, p, q)
    }

    /// `MP` given an already-proved antecedent `s_ant: Δ ⊢ p` -> `Γ ∪ Δ ⊢ q`.
    pub fn emit_mp_step(&mut self, s_imp: u32, s_ant: u32, p: &HTerm, q: &HTerm) -> u32 {
        let and_pq = mk_and(p.clone(), q.clone());
        let sym_s = self.emit_sym(s_imp, &and_pq, &HType::bool_ty());
        let e = self.push_op(V2ProofOp::EqMp {
            s_eq: sym_s,
            s_p: s_ant,
        });
        self.emit_and_elim2(e, p, q)
    }

    /// `AND_ELIM1(s: Γ ⊢ and(p, q))` -> `Γ ⊢ p`.
    pub fn emit_and_elim1(&mut self, s: u32, p: &HTerm, q: &HTerm) -> u32 {
        let bbb = ty_bbb();
        let k1 = mk_k1_bool();
        let t = mk_true();
        let l_abs = HTerm::abs(
            bbb.clone(),
            HTerm::app(HTerm::app(HTerm::BVar(0, bbb.clone()), p.clone()), q.clone()),
        );
        let r_abs = HTerm::abs(
            bbb.clone(),
            HTerm::app(HTerm::app(HTerm::BVar(0, bbb), t.clone()), t.clone()),
        );
        let const_p = HTerm::abs(HType::bool_ty(), p.clone());
        let const_t = HTerm::abs(HType::bool_ty(), t.clone());

        let k1_idx = self.emit_term(&k1);
        let l_idx = self.emit_term(&l_abs);
        let r_idx = self.emit_term(&r_abs);
        let p_idx = self.emit_term(p);
        let q_idx = self.emit_term(q);
        let t_idx = self.emit_term(&t);
        let cp_idx = self.emit_term(&const_p);
        let ct_idx = self.emit_term(&const_t);

        let g1 = self.push_op(V2ProofOp::Refl { term: k1_idx });
        let g2 = self.push_op(V2ProofOp::MkComb { s1: s, s2: g1 });
        let g3 = self.push_op(V2ProofOp::Beta {
            abs_t: l_idx,
            arg: k1_idx,
        });
        let g4 = self.push_op(V2ProofOp::Beta {
            abs_t: k1_idx,
            arg: p_idx,
        });
        let g5 = self.push_op(V2ProofOp::Refl { term: q_idx });
        let g6 = self.push_op(V2ProofOp::MkComb { s1: g4, s2: g5 });
        let g7 = self.push_op(V2ProofOp::Beta {
            abs_t: cp_idx,
            arg: q_idx,
        });
        let g8 = self.push_op(V2ProofOp::Trans { s1: g6, s2: g7 });
        let g9 = self.push_op(V2ProofOp::Trans { s1: g3, s2: g8 });

        let g10 = self.push_op(V2ProofOp::Beta {
            abs_t: r_idx,
            arg: k1_idx,
        });
        let g11 = self.push_op(V2ProofOp::Beta {
            abs_t: k1_idx,
            arg: t_idx,
        });
        let g12 = self.push_op(V2ProofOp::Refl { term: t_idx });
        let g13 = self.push_op(V2ProofOp::MkComb { s1: g11, s2: g12 });
        let g14 = self.push_op(V2ProofOp::Beta {
            abs_t: ct_idx,
            arg: t_idx,
        });
        let g15 = self.push_op(V2ProofOp::Trans { s1: g13, s2: g14 });
        let g16 = self.push_op(V2ProofOp::Trans { s1: g10, s2: g15 });

        let app_l_k1 = HTerm::app(l_abs, k1);
        let g17 = self.emit_sym(g9, &app_l_k1, &HType::bool_ty());
        let g18 = self.push_op(V2ProofOp::Trans { s1: g17, s2: g2 });
        let g19 = self.push_op(V2ProofOp::Trans { s1: g18, s2: g16 });
        self.emit_eqt_elim(g19, p)
    }

    /// `EQT_INTRO(s: Γ ⊢ p)` -> `Γ ⊢ p = T`.
    pub fn emit_eqt_intro(&mut self, s: u32) -> u32 {
        let u = if let Some(u_idx) = self.cached_refl_id_bool {
            u_idx
        } else {
            let id_idx = self.emit_term(&mk_identity_bool());
            let idx = self.push_op(V2ProofOp::Refl { term: id_idx });
            self.cached_refl_id_bool = Some(idx);
            idx
        };
        self.push_op(V2ProofOp::DeductAntisym { s1: s, s2: u })
    }

    /// `AND_INTRO(s_p: Γ1 ⊢ p, s_q: Γ2 ⊢ q)` -> `Γ1 ∪ Γ2 ⊢ and(p, q)`.
    pub fn emit_and_intro(&mut self, s_p: u32, s_q: u32, fresh_fvar_id: u32) -> u32 {
        let ep = self.emit_eqt_intro(s_p);
        let eq = self.emit_eqt_intro(s_q);
        let bbb = ty_bbb();
        let bbb_idx = self.emit_type(&bbb);
        let f = HTerm::FVar(fresh_fvar_id, bbb);
        let f_idx = self.emit_term(&f);
        let rf = self.push_op(V2ProofOp::Refl { term: f_idx });
        let c1 = self.push_op(V2ProofOp::MkComb { s1: rf, s2: ep });
        let c2 = self.push_op(V2ProofOp::MkComb { s1: c1, s2: eq });
        self.push_op(V2ProofOp::Abs {
            fvar_id: fresh_fvar_id,
            ty: bbb_idx,
            step: c2,
        })
    }

    /// Fixed `DISCH(a, s: Γ ⊢ q)` -> `Γ \ {a} ⊢ imp(a, q)` (Lock 2 §3.4).
    pub fn emit_disch(&mut self, a: &HTerm, q: &HTerm, s_q: u32, fresh_fvar_id: u32) -> u32 {
        let and_aq = mk_and(a.clone(), q.clone());
        let and_idx = self.emit_term(&and_aq);
        let ass_and = self.push_op(V2ProofOp::Assume { prop: and_idx });
        let s1 = self.emit_and_elim1(ass_and, a, q);
        let a_idx = self.emit_term(a);
        let ass_a = self.push_op(V2ProofOp::Assume { prop: a_idx });
        let s2 = self.emit_and_intro(ass_a, s_q, fresh_fvar_id);
        self.push_op(V2ProofOp::DeductAntisym { s1: s2, s2: s1 })
    }
}

fn remap_op(op: &V2ProofOp, ty_map: &[u32], tm_map: &[u32], step_map: &[u32]) -> Result<V2ProofOp, HolesError> {
    let mt = |i: u32| -> Result<u32, HolesError> {
        ty_map
            .get(i as usize)
            .copied()
            .ok_or_else(|| HolesError::new("E_DECODE", "type remap out of range"))
    };
    let mm = |i: u32| -> Result<u32, HolesError> {
        tm_map
            .get(i as usize)
            .copied()
            .ok_or_else(|| HolesError::new("E_DECODE", "term remap out of range"))
    };
    let ms = |i: u32| -> Result<u32, HolesError> {
        step_map
            .get(i as usize)
            .copied()
            .ok_or_else(|| HolesError::new("E_DECODE", "step remap out of range"))
    };
    Ok(match op {
        V2ProofOp::Refl { term } => V2ProofOp::Refl { term: mm(*term)? },
        V2ProofOp::Trans { s1, s2 } => V2ProofOp::Trans {
            s1: ms(*s1)?,
            s2: ms(*s2)?,
        },
        V2ProofOp::MkComb { s1, s2 } => V2ProofOp::MkComb {
            s1: ms(*s1)?,
            s2: ms(*s2)?,
        },
        V2ProofOp::Abs { fvar_id, ty, step } => V2ProofOp::Abs {
            fvar_id: *fvar_id,
            ty: mt(*ty)?,
            step: ms(*step)?,
        },
        V2ProofOp::Beta { abs_t, arg } => V2ProofOp::Beta {
            abs_t: mm(*abs_t)?,
            arg: mm(*arg)?,
        },
        V2ProofOp::Assume { prop } => V2ProofOp::Assume { prop: mm(*prop)? },
        V2ProofOp::EqMp { s_eq, s_p } => V2ProofOp::EqMp {
            s_eq: ms(*s_eq)?,
            s_p: ms(*s_p)?,
        },
        V2ProofOp::DeductAntisym { s1, s2 } => V2ProofOp::DeductAntisym {
            s1: ms(*s1)?,
            s2: ms(*s2)?,
        },
        V2ProofOp::InstType { subst, step } => {
            let mut ns = Vec::with_capacity(subst.len());
            for &(v, ty) in subst {
                ns.push((v, mt(ty)?));
            }
            V2ProofOp::InstType {
                subst: ns,
                step: ms(*step)?,
            }
        }
        V2ProofOp::InstTerm { subst, step } => {
            let mut ns = Vec::with_capacity(subst.len());
            for &(id, ty, tm) in subst {
                ns.push((id, mt(ty)?, mm(tm)?));
            }
            V2ProofOp::InstTerm {
                subst: ns,
                step: ms(*step)?,
            }
        }
        V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. } => {
            return Err(HolesError::new(
                "E_FRAGMENT_DEFINES",
                "DEF_CONST/DEF_TYPE forbidden in drafts and fragments",
            ));
        }
        V2ProofOp::Axiom { k } => V2ProofOp::Axiom { k: *k },
        V2ProofOp::RefThm { digest } => V2ProofOp::RefThm { digest: *digest },
    })
}

fn check_fragment_holb(
    frag_bytes: &[u8],
    expected_goal: &HTerm,
    env: &HoleEnv,
) -> Result<V2Holb, HolesError> {
    let holb = decode_holb_v2(frag_bytes)?;
    let mut types = Vec::new();
    let mut terms = Vec::new();
    let mut steps = Vec::new();

    for rec in &holb.records {
        if let V2Record::Op(V2ProofOp::DefConst { .. } | V2ProofOp::DefType { .. }) = rec {
            return Err(HolesError::new(
                "E_FRAGMENT_DEFINES",
                "fragment must not contain DEF_CONST or DEF_TYPE",
            ));
        }
        if let Some(ty) = materialize_v2_type(rec, &types, env)? {
            types.push(ty);
        } else if let Some(tm) = materialize_v2_term(rec, &types, &terms, env)? {
            terms.push(tm);
        } else if let V2Record::Op(op) = rec {
            let st = check_v2_op(op, &types, &terms, &steps, env)?;
            steps.push(st);
        }
    }

    let last = steps
        .last()
        .ok_or_else(|| HolesError::new("E_DECODE", "fragment has zero ops"))?;
    if !last.hyps.is_empty() {
        return Err(HolesError::new(
            "E_FRAGMENT_GOAL",
            "fragment must be closed (empty hypotheses)",
        ));
    }
    if canon_term(&last.concl)? != canon_term(expected_goal)? {
        return Err(HolesError::new(
            "E_FRAGMENT_GOAL",
            "fragment conclusion does not match hole required_fragment_goal",
        ));
    }
    Ok(holb)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StitchResult {
    pub draft_digest: Digest128,
    pub holes_filled: u32,
    pub holes_remaining: u32,
    pub total_ops: u32,
    pub holb_bytes: Vec<u8>,
    pub out_blob_digest: Digest128,
    pub out_thm_digest: Digest128,
}

/// Deterministically splice closed `.holb` v2 fragments into a `.hld2` draft.
/// Output bytes are a pure deterministic function of `(draft_bytes, fills)`.
pub fn stitch_draft(
    draft_bytes: &[u8],
    fills: &[(u32, Vec<u8>)],
    env: &HoleEnv,
) -> Result<StitchResult, HolesError> {
    let goals_rep = extract_goals(draft_bytes, env)?;
    let draft = decode_hld2(draft_bytes)?;

    let mut fill_map: BTreeMap<u32, &[u8]> = BTreeMap::new();
    for (id, bytes) in fills {
        if fill_map.insert(*id, bytes.as_slice()).is_some() {
            return Err(HolesError::new(
                "E_DUPLICATE_FILL",
                format!("duplicate fill for hole_id {id}"),
            ));
        }
    }

    let expected_ids: BTreeSet<u32> = goals_rep.holes.iter().map(|h| h.hole_id).collect();
    for &id in &expected_ids {
        if !fill_map.contains_key(&id) {
            return Err(HolesError::new(
                "E_MISSING_HOLE",
                format!("missing fragment for hole_id {id}"),
            ));
        }
    }
    for &id in fill_map.keys() {
        if !expected_ids.contains(&id) {
            return Err(HolesError::new(
                "E_UNKNOWN_HOLE",
                format!("fill provided for nonexistent hole_id {id}"),
            ));
        }
    }

    // Validate all fragments up front so errors produce zero output.
    let mut decoded_frags: BTreeMap<u32, V2Holb> = BTreeMap::new();
    for hole in &goals_rep.holes {
        let frag_bytes = fill_map
            .get(&hole.hole_id)
            .ok_or_else(|| HolesError::new("E_MISSING_HOLE", "missing hole fill"))?;
        let holb = check_fragment_holb(frag_bytes, &hole.required_fragment_goal, env)?;
        decoded_frags.insert(hole.hole_id, holb);
    }

    // Splice records in draft order with structural hash-consing deduplication.
    let mut emitter = V2PoolEmitter::new();
    let mut draft_ty_map: Vec<u32> = Vec::new();
    let mut draft_tm_map: Vec<u32> = Vec::new();
    let mut draft_step_map: Vec<u32> = Vec::new();

    for rec in &draft.records {
        match rec {
            Hld2Record::V2(v2) => match v2 {
                V2Record::TyVar { var_id } => {
                    draft_ty_map.push(emitter.emit_ty_var(*var_id));
                }
                V2Record::TyApp { ctor_ext, args } => {
                    let mut margs = Vec::with_capacity(args.len());
                    for &a in args {
                        let ma = draft_ty_map
                            .get(a as usize)
                            .copied()
                            .ok_or_else(|| HolesError::new("E_DECODE", "draft ty map miss"))?;
                        margs.push(ma);
                    }
                    draft_ty_map.push(emitter.emit_ty_app_raw(*ctor_ext, margs));
                }
                V2Record::TmBVar { idx, ty_idx } => {
                    let mty = draft_ty_map
                        .get(*ty_idx as usize)
                        .copied()
                        .ok_or_else(|| HolesError::new("E_DECODE", "draft ty map miss"))?;
                    draft_tm_map.push(emitter.emit_tm_bvar_raw(*idx, mty));
                }
                V2Record::TmFVar { id, ty_idx } => {
                    let mty = draft_ty_map
                        .get(*ty_idx as usize)
                        .copied()
                        .ok_or_else(|| HolesError::new("E_DECODE", "draft ty map miss"))?;
                    draft_tm_map.push(emitter.emit_tm_fvar_raw(*id, mty));
                }
                V2Record::TmConst { const_ext, ty_args } => {
                    let mut margs = Vec::with_capacity(ty_args.len());
                    for &a in ty_args {
                        let ma = draft_ty_map
                            .get(a as usize)
                            .copied()
                            .ok_or_else(|| HolesError::new("E_DECODE", "draft ty map miss"))?;
                        margs.push(ma);
                    }
                    draft_tm_map.push(emitter.emit_tm_const_raw(*const_ext, margs));
                }
                V2Record::TmApp { fn_idx, arg_idx } => {
                    let mf = draft_tm_map
                        .get(*fn_idx as usize)
                        .copied()
                        .ok_or_else(|| HolesError::new("E_DECODE", "draft tm map miss"))?;
                    let ma = draft_tm_map
                        .get(*arg_idx as usize)
                        .copied()
                        .ok_or_else(|| HolesError::new("E_DECODE", "draft tm map miss"))?;
                    draft_tm_map.push(emitter.emit_tm_app_raw(mf, ma));
                }
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                } => {
                    let md = draft_ty_map
                        .get(*dom_ty_idx as usize)
                        .copied()
                        .ok_or_else(|| HolesError::new("E_DECODE", "draft ty map miss"))?;
                    let mb = draft_tm_map
                        .get(*body_tm_idx as usize)
                        .copied()
                        .ok_or_else(|| HolesError::new("E_DECODE", "draft tm map miss"))?;
                    draft_tm_map.push(emitter.emit_tm_abs_raw(md, mb));
                }
                V2Record::Op(op) => {
                    let rop = remap_op(op, &draft_ty_map, &draft_tm_map, &draft_step_map)?;
                    draft_step_map.push(emitter.push_op(rop));
                }
            },
            Hld2Record::Hole { hole_id, .. } => {
                let hole = goals_rep
                    .holes
                    .get(*hole_id as usize)
                    .ok_or_else(|| HolesError::new("E_DECODE", "hole index mismatch"))?;
                let frag = decoded_frags
                    .get(hole_id)
                    .ok_or_else(|| HolesError::new("E_MISSING_HOLE", "missing decoded fragment"))?;

                let mut frag_ty_map: Vec<u32> = Vec::new();
                let mut frag_tm_map: Vec<u32> = Vec::new();
                let mut frag_step_map: Vec<u32> = Vec::new();

                for frec in &frag.records {
                    match frec {
                        V2Record::TyVar { var_id } => {
                            frag_ty_map.push(emitter.emit_ty_var(*var_id));
                        }
                        V2Record::TyApp { ctor_ext, args } => {
                            let mut margs = Vec::with_capacity(args.len());
                            for &a in args {
                                let ma = frag_ty_map.get(a as usize).copied().ok_or_else(|| {
                                    HolesError::new("E_DECODE", "frag ty map miss")
                                })?;
                                margs.push(ma);
                            }
                            frag_ty_map.push(emitter.emit_ty_app_raw(*ctor_ext, margs));
                        }
                        V2Record::TmBVar { idx, ty_idx } => {
                            let mty = frag_ty_map.get(*ty_idx as usize).copied().ok_or_else(
                                || HolesError::new("E_DECODE", "frag ty map miss"),
                            )?;
                            frag_tm_map.push(emitter.emit_tm_bvar_raw(*idx, mty));
                        }
                        V2Record::TmFVar { id, ty_idx } => {
                            let mty = frag_ty_map.get(*ty_idx as usize).copied().ok_or_else(
                                || HolesError::new("E_DECODE", "frag ty map miss"),
                            )?;
                            frag_tm_map.push(emitter.emit_tm_fvar_raw(*id, mty));
                        }
                        V2Record::TmConst { const_ext, ty_args } => {
                            let mut margs = Vec::with_capacity(ty_args.len());
                            for &a in ty_args {
                                let ma = frag_ty_map.get(a as usize).copied().ok_or_else(|| {
                                    HolesError::new("E_DECODE", "frag ty map miss")
                                })?;
                                margs.push(ma);
                            }
                            frag_tm_map.push(emitter.emit_tm_const_raw(*const_ext, margs));
                        }
                        V2Record::TmApp { fn_idx, arg_idx } => {
                            let mf = frag_tm_map.get(*fn_idx as usize).copied().ok_or_else(
                                || HolesError::new("E_DECODE", "frag tm map miss"),
                            )?;
                            let ma = frag_tm_map.get(*arg_idx as usize).copied().ok_or_else(
                                || HolesError::new("E_DECODE", "frag tm map miss"),
                            )?;
                            frag_tm_map.push(emitter.emit_tm_app_raw(mf, ma));
                        }
                        V2Record::TmAbs {
                            dom_ty_idx,
                            body_tm_idx,
                        } => {
                            let md = frag_ty_map.get(*dom_ty_idx as usize).copied().ok_or_else(
                                || HolesError::new("E_DECODE", "frag ty map miss"),
                            )?;
                            let mb = frag_tm_map.get(*body_tm_idx as usize).copied().ok_or_else(
                                || HolesError::new("E_DECODE", "frag tm map miss"),
                            )?;
                            frag_tm_map.push(emitter.emit_tm_abs_raw(md, mb));
                        }
                        V2Record::Op(op) => {
                            let rop = remap_op(op, &frag_ty_map, &frag_tm_map, &frag_step_map)?;
                            frag_step_map.push(emitter.push_op(rop));
                        }
                    }
                }

                let mut cur_step = frag_step_map
                    .last()
                    .copied()
                    .ok_or_else(|| HolesError::new("E_DECODE", "empty fragment steps"))?;

                // Apply locked 37-op MP gadget k times in canonical hyp order.
                for idx in 0..hole.hyps.len() {
                    let p = &hole.hyps[idx];
                    let q = mk_curried_imp(&hole.hyps[idx + 1..], hole.concl.clone());
                    cur_step = emitter.emit_mp_assume(cur_step, p, &q);
                }

                draft_step_map.push(cur_step);
            }
        }
    }

    let total_ops = emitter.op_count();
    let out_holb = emitter.into_holb();
    let holb_bytes = encode_holb_v2(&out_holb)?;
    let out_blob_digest = hv2_holb(&holb_bytes);
    let top_goal = goals_rep
        .top_goal
        .as_ref()
        .ok_or_else(|| HolesError::new("E_DECODE", "missing top goal"))?;
    let out_thm_digest = hash_v2_thm(top_goal)?;

    Ok(StitchResult {
        draft_digest: goals_rep.draft_digest,
        holes_filled: goals_rep.holes.len() as u32,
        holes_remaining: 0,
        total_ops,
        holb_bytes,
        out_blob_digest,
        out_thm_digest,
    })
}

// ============================================================================
// Private Deterministic JSON Writers (Lock 2 §3.2 & §7.3)
// ============================================================================

fn push_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn fmt_term_sexp(tm: &HTerm) -> String {
    let mut s = String::new();
    print_hol_v2_term(tm, &mut s);
    s
}

fn fmt_type_sexp(ty: &HType) -> String {
    let mut s = String::new();
    print_hol_v2_type(ty, &mut s);
    s
}

impl GoalsReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512 + self.holes.len() * 256);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"digest_alg":"#,
            self.schema_version
        );
        push_json_escaped(&mut out, DIGEST_ALG_NAME_V2);
        out.push_str(r#","draft_digest":"#);
        push_json_escaped(&mut out, &self.draft_digest.to_hex());
        let _ = write!(
            out,
            r#","skeleton_valid":{},"total_ops":{},"top_goal":"#,
            if self.skeleton_valid { "true" } else { "false" },
            self.total_ops
        );
        match &self.top_goal {
            Some(g) => push_json_escaped(&mut out, &fmt_term_sexp(g)),
            None => out.push_str("null"),
        }
        out.push_str(r#","holes":["#);
        for (i, h) in self.holes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, r#"{{"hole_id":{},"label":"#, h.hole_id);
            push_json_escaped(&mut out, &h.label);
            let _ = write!(out, r#","op_index":{},"hole_digest":"#, h.op_index);
            push_json_escaped(&mut out, &h.hole_digest.to_hex());
            out.push_str(r#","hyps":["#);
            for (j, hyp) in h.hyps.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_escaped(&mut out, &fmt_term_sexp(hyp));
            }
            out.push_str(r#"],"hyps_canon_hex":["#);
            for (j, hc) in h.hyps_canon.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_escaped(&mut out, &bytes_to_hex(hc));
            }
            out.push_str(r#"],"concl":"#);
            push_json_escaped(&mut out, &fmt_term_sexp(&h.concl));
            out.push_str(r#","concl_canon_hex":"#);
            push_json_escaped(&mut out, &bytes_to_hex(&h.concl_canon));
            out.push_str(r#","required_fragment_goal":"#);
            push_json_escaped(&mut out, &fmt_term_sexp(&h.required_fragment_goal));
            out.push_str(r#","free_vars":["#);
            for (j, (vid, vty)) in h.free_vars.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                let _ = write!(out, "[{vid},");
                push_json_escaped(&mut out, &fmt_type_sexp(vty));
                out.push(']');
            }
            out.push_str(r#"],"forbidden_abs_vars":["#);
            for (j, (vid, vty)) in h.forbidden_abs_vars.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                let _ = write!(out, "[{vid},");
                push_json_escaped(&mut out, &fmt_type_sexp(vty));
                out.push(']');
            }
            out.push_str(r#"],"top_catalog_matches":["#);
            for (j, m) in h.top_catalog_matches.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str(r#"{"thm_hash":"#);
                push_json_escaped(&mut out, &m.thm_hash);
                out.push_str(r#","kind":"#);
                push_json_escaped(&mut out, &m.kind);
                out.push('}');
            }
            out.push_str("]}");
        }
        out.push_str(r#"],"error":"#);
        match &self.error {
            Some(e) => push_json_escaped(&mut out, e),
            None => out.push_str("null"),
        }
        let _ = write!(out, r#","elapsed_ms":{}}}"#, self.elapsed_ms);
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StitchJsonReport {
    pub ok: bool,
    pub draft_digest: Digest128,
    pub out_path: String,
    pub holes_filled: u32,
    pub holes_remaining: u32,
    pub total_ops: u32,
    pub out_blob_digest: Option<Digest128>,
    pub out_thm_digest: Option<Digest128>,
    pub verified_by_seed: bool,
    pub error: Option<String>,
    pub elapsed_ms: u64,
}

impl StitchJsonReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(640);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"digest_alg":"#,
            HOLES_SCHEMA_VERSION
        );
        push_json_escaped(&mut out, DIGEST_ALG_NAME_V2);
        let _ = write!(
            out,
            r#","ok":{},"draft_digest":"#,
            if self.ok { "true" } else { "false" }
        );
        push_json_escaped(&mut out, &self.draft_digest.to_hex());
        out.push_str(r#","out":"#);
        push_json_escaped(&mut out, &self.out_path);
        let _ = write!(
            out,
            r#","holes_filled":{},"holes_remaining":{},"total_ops":{},"out_blob_digest":"#,
            self.holes_filled, self.holes_remaining, self.total_ops
        );
        match &self.out_blob_digest {
            Some(d) => push_json_escaped(&mut out, &d.to_hex()),
            None => out.push_str("null"),
        }
        out.push_str(r#","out_thm_digest":"#);
        match &self.out_thm_digest {
            Some(d) => push_json_escaped(&mut out, &d.to_hex()),
            None => out.push_str("null"),
        }
        let _ = write!(
            out,
            r#","verified_by_seed":{},"error":"#,
            if self.verified_by_seed { "true" } else { "false" }
        );
        match &self.error {
            Some(e) => push_json_escaped(&mut out, e),
            None => out.push_str("null"),
        }
        let _ = write!(out, r#","elapsed_ms":{}}}"#, self.elapsed_ms);
        out
    }
}
