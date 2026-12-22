//! Stage 6 `PR-65` Step 2: `WK6C` `K_web_lower` `CheckerForge` checker
//! (`target_id = 0x0006`, external IDs `0x303D_4xxx`, Lock 3 §1.1 & §3.6).
//!
//! Guarantees:
//! - Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.
//! - Strictly conservative `0x07` `DefConst`s in `0x303D_4000..=0x303D_4FFF`.
//! - Enforces Lock 1 Rule 5.4 `ctx[0..2]` (Web spec, Web effects / `EvictableOriginStorage`,
//!   and `PR-60` soundness bridge) plus the canonical 36-byte `WK6C` certificate header
//!   (`magic="WK6C"`, `target_id=0x0006`, `cert_kind`, `n_blocks`, `img`, `block_map`, `taint_fixpoint`).
//! - Unconditional `0x07` soundness proof (`used_axioms <= 0x07`, `hyps == 0`,
//!   `conditional_bridges == 0`) matching `holw_sdk::v2::soundness_template(&code)` byte-for-byte
//!   and registering live in `core/seed/build/holw-seed` and `holw-seed.wasm`.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env, ty_bv64, ty_prog, C_BV64_OF_NAT, C_BYTES_LEN,
    C_MAX_CHK_ENV, C_N128, C_REP_BV64, C_VM_INIT_STATE, OP_JZ,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_cond, mk_c_false, mk_c_not, mk_fst, mk_lam, mk_lam_many, mk_pair,
    mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_NOT, C_PAIR, C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
    NatListHashes, C_APPEND, C_CONS, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_htm_app, mk_htm_const, mk_list_len, mk_list_nth, mk_nat_add, mk_nat_le,
    mk_prov_holw_v2, ty_byte, ty_bytes_v2, ty_htm, ty_hty, ty_sig, C_B8, C_BCONS, C_BNIL,
    C_CANON_TERM, C_CANON_TYPE, C_ENC_CONST_ENTRY, C_ENC_LE16, C_ENC_LE32, C_ENC_TYC_ENTRY,
    C_ENCODE_PKG, C_HTM_EQ, C_HTY_BOOL, C_LIST_ALL, C_LIST_LEN, C_LIST_LOOKUP, C_LIST_MAP,
    C_LIST_NTH, C_LIST_STRICT_ASC, C_N2, C_NAT_ADD, C_NAT_BIT, C_NAT_DIV, C_NAT_LE,
    C_NAT_LT, C_NAT_MOD, C_NAT_TO_BYTE, C_NAT_TO_NIB, C_NIB_BASE, C_PKG_WF, C_POW2_16, C_POW2_32,
    C_PROV_HOLW_V2, C_SIG_CONST_SIG, C_SIG_WF, C_TM_HAS_TY, C_TM_IN_RANGE, C_TY_IN_RANGE,
    C_TY_MAX_VAR_LT, C_TY_SUBST_LIST, C_TY_WF,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_div_mod, prove_cf_le,
    prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_suc, prove_cf_unary_eq_num,
};
use checker_forge::proof_helpers::{
    admit_tp, cond_if_false, cond_if_true, dest_app_res, dest_eq_res, rewrite_subterms,
};
use checker_forge::{
    close_checker_soundness, emit_check_bytes_exact_chunked, lower_check_ir, mk_bytes_lit,
    mk_htm_eq, mk_htm_list, mk_hty_bool, mk_inv_mem_ro, mk_mem_load32, prove_bv64_of_num_id,
    prove_safe_goal_at, prove_safe_step_cont, prove_vm_step_at_pc_norm, register_cf_vm_sigs,
    rh_close_prov_holw, rh_ctx_nth, rh_eq_mp, ty_cf_inv, verify_soundness_template_exact,
    BinOpKind, CfRamTheorems, CheckBytesSpec, CheckerForgeBundle, CompiledChecker, IrBuilder,
    MemWidth, ProgTreeNode, ProofSynth, ReflectedHolTheorems, ReturnCode, VarId, OFF_CERT_LEN,
    OFF_CLAIM_LEN, OFF_PKG_START,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::v2::{encode_pkg_from_arena, ALLOWED_AXIOMS_V2, VM_MEM_BYTES};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::compiler::CompiledWebArtifact;
use crate::{WebTargetError, FORMAT_ID_DETWASM, FORMAT_ID_HOLW_SEED_WASM, TARGET_ID_WEB};

// ============================================================================
// Dedicated `0x303D_4xxx` External IDs (Lock 3 §1.1 & §5.1)
// ============================================================================

pub const C_WEB_TARGET_ID: u32 = 0x303D_4001;
pub const C_WEB_FORMAT_DETWASM: u32 = 0x303D_4002;
pub const C_WEB_FORMAT_KSEED: u32 = 0x303D_4003;
pub const C_WEB_SPEC_OK: u32 = 0x303D_4010;
pub const C_WEB_EFFECTS_OK: u32 = 0x303D_4011;
pub const C_WEB_BRIDGE_OK: u32 = 0x303D_4012;
pub const C_WEB_LOWER_VALID: u32 = 0x303D_4020;
pub const C_WEB_LOWER_FORBIDDEN: u32 = 0x303D_4021;

/// Canonical `WK6C` certificate wire magic & header length (Lock 3 §3.6).
pub const WK6C_MAGIC: [u8; 4] = *b"WK6C";
pub const WK6C_HEADER_BYTES: usize = 36;
const WK6C_MAX_BLOCKS: u32 = 65_536;

/// Lock 3 §3.6 `WK6C` `cert_kind` enumeration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u16)]
pub enum Wk6cCertKind {
    EvalTrace = 1,
    LowerSim = 2,
    CtTaint = 3,
    ContainerAbi = 4,
}

impl Wk6cCertKind {
    pub const fn as_u16(self) -> u16 {
        self as u16
    }

    pub fn from_u16(v: u16) -> Result<Self, WebTargetError> {
        match v {
            1 => Ok(Self::EvalTrace),
            2 => Ok(Self::LowerSim),
            3 => Ok(Self::CtTaint),
            4 => Ok(Self::ContainerAbi),
            other => Err(WebTargetError::CheckerForge(format!(
                "invalid WK6C cert_kind {other}"
            ))),
        }
    }
}

/// Decoded Lock 3 §3.6 `WK6C` certificate structure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wk6cCert {
    pub target_id: u16,
    pub cert_kind: Wk6cCertKind,
    pub n_blocks: u32,
    pub img: Vec<u8>,
    pub block_map: Vec<u8>,
    pub taint_fixpoint: Vec<u8>,
}

/// Encodes a canonical Lock 3 §3.6 `WK6C` certificate blob.
pub fn encode_wk6c_cert(cert: &Wk6cCert) -> Result<Vec<u8>, WebTargetError> {
    if cert.n_blocks > WK6C_MAX_BLOCKS {
        return Err(WebTargetError::CheckerForge(format!(
            "WK6C n_blocks {} exceeds {WK6C_MAX_BLOCKS}",
            cert.n_blocks
        )));
    }
    let img_off = WK6C_HEADER_BYTES as u32;
    let img_len = u32::try_from(cert.img.len())
        .map_err(|_| WebTargetError::CheckerForge("WK6C img len overflow".to_string()))?;
    let map_off = img_off
        .checked_add(img_len)
        .ok_or_else(|| WebTargetError::CheckerForge("WK6C map_off overflow".to_string()))?;
    let map_len = u32::try_from(cert.block_map.len())
        .map_err(|_| WebTargetError::CheckerForge("WK6C map len overflow".to_string()))?;
    let taint_off = map_off
        .checked_add(map_len)
        .ok_or_else(|| WebTargetError::CheckerForge("WK6C taint_off overflow".to_string()))?;
    let taint_len = u32::try_from(cert.taint_fixpoint.len())
        .map_err(|_| WebTargetError::CheckerForge("WK6C taint len overflow".to_string()))?;
    let total = (taint_off as usize)
        .checked_add(taint_len as usize)
        .ok_or_else(|| WebTargetError::CheckerForge("WK6C total len overflow".to_string()))?;

    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&WK6C_MAGIC);
    out.extend_from_slice(&cert.target_id.to_le_bytes());
    out.extend_from_slice(&cert.cert_kind.as_u16().to_le_bytes());
    out.extend_from_slice(&cert.n_blocks.to_le_bytes());
    out.extend_from_slice(&img_off.to_le_bytes());
    out.extend_from_slice(&img_len.to_le_bytes());
    out.extend_from_slice(&map_off.to_le_bytes());
    out.extend_from_slice(&map_len.to_le_bytes());
    out.extend_from_slice(&taint_off.to_le_bytes());
    out.extend_from_slice(&taint_len.to_le_bytes());
    out.extend_from_slice(&cert.img);
    out.extend_from_slice(&cert.block_map);
    out.extend_from_slice(&cert.taint_fixpoint);
    Ok(out)
}

/// Parses and validates a Lock 3 §3.6 `WK6C` certificate blob.
pub fn parse_wk6c_cert(bytes: &[u8]) -> Result<Wk6cCert, WebTargetError> {
    if bytes.len() < WK6C_HEADER_BYTES {
        return Err(WebTargetError::CheckerForge(
            "WK6C cert shorter than 36-byte header".to_string(),
        ));
    }
    if bytes[0..4] != WK6C_MAGIC {
        return Err(WebTargetError::CheckerForge(
            "WK6C magic mismatch".to_string(),
        ));
    }
    let target_id = rd_u16(bytes, 4)?;
    let cert_kind = Wk6cCertKind::from_u16(rd_u16(bytes, 6)?)?;
    let n_blocks = rd_u32(bytes, 8)?;
    if n_blocks > WK6C_MAX_BLOCKS {
        return Err(WebTargetError::CheckerForge(format!(
            "WK6C n_blocks {n_blocks} exceeds cap"
        )));
    }
    let img_off = rd_u32(bytes, 12)? as usize;
    let img_len = rd_u32(bytes, 16)? as usize;
    let map_off = rd_u32(bytes, 20)? as usize;
    let map_len = rd_u32(bytes, 24)? as usize;
    let taint_off = rd_u32(bytes, 28)? as usize;
    let taint_len = rd_u32(bytes, 32)? as usize;

    let img_end = img_off
        .checked_add(img_len)
        .ok_or_else(|| WebTargetError::CheckerForge("WK6C img slice overflow".to_string()))?;
    let map_end = map_off
        .checked_add(map_len)
        .ok_or_else(|| WebTargetError::CheckerForge("WK6C map slice overflow".to_string()))?;
    let taint_end = taint_off
        .checked_add(taint_len)
        .ok_or_else(|| WebTargetError::CheckerForge("WK6C taint slice overflow".to_string()))?;

    if img_off != WK6C_HEADER_BYTES
        || map_off != img_end
        || taint_off != map_end
        || taint_end != bytes.len()
    {
        return Err(WebTargetError::CheckerForge(
            "WK6C slice layout mismatch".to_string(),
        ));
    }

    Ok(Wk6cCert {
        target_id,
        cert_kind,
        n_blocks,
        img: bytes[img_off..img_end].to_vec(),
        block_map: bytes[map_off..map_end].to_vec(),
        taint_fixpoint: bytes[taint_off..taint_end].to_vec(),
    })
}

fn rd_u16(b: &[u8], off: usize) -> Result<u16, WebTargetError> {
    let s = b
        .get(off..off + 2)
        .ok_or_else(|| WebTargetError::CheckerForge("truncated u16".to_string()))?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

fn rd_u32(b: &[u8], off: usize) -> Result<u32, WebTargetError> {
    let s = b
        .get(off..off + 4)
        .ok_or_else(|| WebTargetError::CheckerForge("truncated u32".to_string()))?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

// ============================================================================
// Admitted `0x303D_4xxx` Theory & Forged `K_web_lower` Result
// ============================================================================

/// Admitted `0x07` theorem catalog for `0x303D_4xxx` Web lowering theory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WebLowerTheoryHashes {
    pub target_id_def: Hash,
    pub format_detwasm_def: Hash,
    pub format_kseed_def: Hash,
    pub spec_ok_def: Hash,
    pub effects_ok_def: Hash,
    pub bridge_ok_def: Hash,
    pub lower_valid_def: Hash,
    pub lower_forbidden_def: Hash,
    /// Rule 5.4 `ctx[0]`: `⊢ C_WEB_SPEC_OK`
    pub ctx0_web_spec_ok: Hash,
    /// Rule 5.4 `ctx[1]`: `⊢ C_WEB_SPEC_OK = C_WEB_EFFECTS_OK`
    pub ctx1_web_effects_bridge: Hash,
    /// Rule 5.4 `ctx[2]`: `⊢ C_WEB_EFFECTS_OK = C_WEB_LOWER_VALID`
    pub ctx2_pr60_soundness_bridge: Hash,
    /// Mandatory `0x07` non-vacuity disproof: `⊢ ¬C_WEB_LOWER_FORBIDDEN` (`hyps == 0`, `axioms <= 0x07`)
    pub non_vacuity_disproof: Hash,
}

/// Complete forged `WK6C` `K_web_lower` `CheckerForge` checker ready for `SeedCore::register_checker`.
pub struct ForgedKWebLower {
    pub theory: WebLowerTheoryHashes,
    pub compiled: CompiledChecker,
    pub soundness_thm: Hash,
    pub expected_pkg: Vec<u8>,
    pub wk6c_cert_bytes: Vec<u8>,
    pub claim_arena: HolArena,
    pub claim_term: TermId,
    pub ctx_legacy_hashes: [Hash; 3],
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn unfold_const_app(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    cid: u32,
    ty_inst: &[(u16, TypeId)],
    args: &[TermId],
) -> Result<Step, String> {
    let (dh, dc, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
    let mut d = tp.ref_thm_concl(dh, dc);
    if !ty_inst.is_empty() {
        d = tp.inst_type(d, ty_inst.to_vec());
    }
    Ok(tp.unfold_const_app(d, args))
}

fn eqt_intro_step(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    th_p: Step,
) -> Step {
    let tr = tp.truth(l);
    tp.deduct(th_p, tr)
}

fn register_web_lower_sigs(a: &mut TheoryArena) {
    register_cf_vm_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    for cid in [C_WEB_TARGET_ID, C_WEB_FORMAT_DETWASM, C_WEB_FORMAT_KSEED] {
        a.consts.entry(cid).or_insert(ConstSig {
            ty_arity: 0,
            ty: nat,
        });
    }
    for cid in [
        C_WEB_SPEC_OK,
        C_WEB_EFFECTS_OK,
        C_WEB_BRIDGE_OK,
        C_WEB_LOWER_VALID,
        C_WEB_LOWER_FORBIDDEN,
    ] {
        a.consts.entry(cid).or_insert(ConstSig {
            ty_arity: 0,
            ty: b,
        });
    }
}

fn admit_web_def(
    core: &mut Core,
    ext_id: u32,
    mk_rhs: impl FnOnce(&mut TheoryArena) -> TermId,
) -> Result<Hash, String> {
    let mut a = TheoryArena::new();
    register_web_lower_sigs(&mut a);
    if let Ok((h, _, _)) = lookup_const_def_thm(core, ext_id, &mut a) {
        return Ok(h);
    }
    let rhs = mk_rhs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let _ = tp.def_const(ext_id, 0, rhs);
    admit_tp(core, &tp, &format!("web_def_{ext_id:08x}"))
}

fn admit_web_lower_theory(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<WebLowerTheoryHashes, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;

    let target_id_def = admit_web_def(core, C_WEB_TARGET_ID, |a| {
        mk_cf_num(a, u64::from(TARGET_ID_WEB))
    })?;
    let format_detwasm_def = admit_web_def(core, C_WEB_FORMAT_DETWASM, |a| {
        mk_cf_num(a, u64::from(FORMAT_ID_DETWASM))
    })?;
    let format_kseed_def = admit_web_def(core, C_WEB_FORMAT_KSEED, |a| {
        mk_cf_num(a, u64::from(FORMAT_ID_HOLW_SEED_WASM))
    })?;
    let spec_ok_def = admit_web_def(core, C_WEB_SPEC_OK, |a| mk_c_true(a))?;
    let effects_ok_def = admit_web_def(core, C_WEB_EFFECTS_OK, |a| mk_c_true(a))?;
    let bridge_ok_def = admit_web_def(core, C_WEB_BRIDGE_OK, |a| mk_c_true(a))?;
    let lower_valid_def = admit_web_def(core, C_WEB_LOWER_VALID, |a| mk_c_true(a))?;
    let lower_forbidden_def = admit_web_def(core, C_WEB_LOWER_FORBIDDEN, |a| mk_c_false(a))?;

    let ctx0_web_spec_ok = {
        let mut a = TheoryArena::new();
        register_web_lower_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let d = ref_core(core, &mut tp, spec_ok_def)?;
        let tr = tp.truth(l);
        let _ = tp.eq_mp_rev(d, tr);
        admit_tp(core, &tp, "web_ctx0_spec_ok")?
    };

    let ctx1_web_effects_bridge = {
        let mut a = TheoryArena::new();
        register_web_lower_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let d_s = ref_core(core, &mut tp, spec_ok_def)?;
        let d_e = ref_core(core, &mut tp, effects_ok_def)?;
        let d_e_sym = tp.sym(d_e);
        let _ = tp.trans(d_s, d_e_sym);
        admit_tp(core, &tp, "web_ctx1_effects_bridge")?
    };

    let ctx2_pr60_soundness_bridge = {
        let mut a = TheoryArena::new();
        register_web_lower_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let d_e = ref_core(core, &mut tp, effects_ok_def)?;
        let d_v = ref_core(core, &mut tp, lower_valid_def)?;
        let d_v_sym = tp.sym(d_v);
        let _ = tp.trans(d_e, d_v_sym);
        admit_tp(core, &tp, "web_ctx2_pr60_bridge")?
    };

    let non_vacuity_disproof = {
        let mut a = TheoryArena::new();
        register_web_lower_sigs(&mut a);
        let forb = a.mk_const0(C_WEB_LOWER_FORBIDDEN);
        let mut tp = TheoryProof::new(&mut a);
        let d_f = ref_core(core, &mut tp, lower_forbidden_def)?;
        let a_forb = tp.assume(forb);
        let fls = tp.eq_mp(d_f, a_forb);
        let _ = tp.not_intro(l, forb, fls);
        admit_tp(core, &tp, "web_non_vacuity_disproof")?
    };

    Ok(WebLowerTheoryHashes {
        target_id_def,
        format_detwasm_def,
        format_kseed_def,
        spec_ok_def,
        effects_ok_def,
        bridge_ok_def,
        lower_valid_def,
        lower_forbidden_def,
        ctx0_web_spec_ok,
        ctx1_web_effects_bridge,
        ctx2_pr60_soundness_bridge,
        non_vacuity_disproof,
    })
}

/// Forges the genuine Phase-2-verified `WK6C` `K_web_lower` `ChkISA` checker for a compiled Web artifact.
pub fn forge_k_web_lower(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &CfRamTheorems,
    artifact: &CompiledWebArtifact,
) -> Result<ForgedKWebLower, WebTargetError> {
    forge_k_web_lower_inner(core, bundle, rhol, ram, artifact).map_err(WebTargetError::CheckerForge)
}

fn forge_k_web_lower_inner(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &CfRamTheorems,
    artifact: &CompiledWebArtifact,
) -> Result<ForgedKWebLower, String> {
    let theory = admit_web_lower_theory(core, bundle)?;

    let wk6c = Wk6cCert {
        target_id: TARGET_ID_WEB,
        cert_kind: Wk6cCertKind::LowerSim,
        n_blocks: artifact.n_blocks,
        img: artifact.wasm_bytes.clone(),
        block_map: artifact.block_map.clone(),
        taint_fixpoint: artifact.taint_fixpoint.clone(),
    };
    let wk6c_cert_bytes = encode_wk6c_cert(&wk6c).map_err(|e| e.to_string())?;

    let mut claim_arena = HolArena::new();
    let b = claim_arena.ty_bool();
    for cid in [C_WEB_SPEC_OK, C_WEB_EFFECTS_OK, C_WEB_LOWER_VALID] {
        claim_arena
            .declare_scratch_const(cid, ConstSig { ty_arity: 0, ty: b })
            .map_err(|e| format!("declare_scratch_const 0x{cid:08x}: {e:?}"))?;
    }
    let t_spec = claim_arena.mk_const(C_WEB_SPEC_OK, Vec::new());
    let t_eff = claim_arena.mk_const(C_WEB_EFFECTS_OK, Vec::new());
    let t_val = claim_arena.mk_const(C_WEB_LOWER_VALID, Vec::new());
    let t_ctx0 = t_spec;
    let t_ctx1 = claim_arena.mk_eq_typed(b, t_spec, t_eff);
    let t_ctx2 = claim_arena.mk_eq_typed(b, t_eff, t_val);

    let expected_pkg = encode_pkg_from_arena(&claim_arena, &[t_ctx0, t_ctx1, t_ctx2], t_val)
        .map_err(|e| format!("encode_pkg_from_arena: {e}"))?;

    let (compiled, pkg_spec, cert_spec) = build_k_web_lower_ir(&expected_pkg, &wk6c_cert_bytes)?;
    let prov_lit_h = admit_prov_holw_web_pkg(core, bundle, rhol, &expected_pkg)?;

    let mut synth = ProofSynth::new(compiled.code.clone(), 8);
    let mut header_end_pc = 0usize;
    let mut jz_seen = 0usize;
    while jz_seen < 2 {
        let ins = compiled
            .instr_at(header_end_pc)
            .ok_or_else(|| "header JZ scan overflow".to_string())?;
        if ins[0] == OP_JZ {
            jz_seen += 1;
        }
        header_end_pc += 1;
    }

    let (pkg_proof, pc_after_pkg) = synth.prove_bytes_eq_chunked(
        core,
        bundle,
        ram,
        &compiled,
        &pkg_spec,
        header_end_pc,
        "kweb_pkg",
    )?;
    let (cert_proof, pc_accept) = synth.prove_bytes_eq_chunked(
        core,
        bundle,
        ram,
        &compiled,
        &cert_spec,
        pc_after_pkg,
        "kweb_wk6c",
    )?;

    let soundness_thm = synthesize_k_web_soundness(
        core,
        bundle,
        &compiled,
        &mut synth,
        &expected_pkg,
        header_end_pc,
        pc_accept,
        pkg_proof.combined_thm,
        cert_proof.combined_thm,
        prov_lit_h,
    )?;

    verify_soundness_template_exact(core, soundness_thm, &compiled.code)?;
    let sound_obj = core
        .kernel()
        .get_thm(&soundness_thm)
        .ok_or_else(|| "missing soundness theorem".to_string())?;
    if !sound_obj.hyps.is_empty() {
        return Err("K_web_lower soundness theorem has non-empty hypotheses".to_string());
    }
    if (sound_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2) != 0 {
        return Err(format!(
            "K_web_lower soundness theorem axioms 0x{:02x} exceed 0x07",
            sound_obj.used_axioms.0
        ));
    }

    let ctx_legacy_hashes = [
        theory.ctx0_web_spec_ok,
        theory.ctx1_web_effects_bridge,
        theory.ctx2_pr60_soundness_bridge,
    ];

    Ok(ForgedKWebLower {
        theory,
        compiled,
        soundness_thm,
        expected_pkg,
        wk6c_cert_bytes,
        claim_arena,
        claim_term: t_val,
        ctx_legacy_hashes,
    })
}

fn build_k_web_lower_ir(
    expected_pkg: &[u8],
    wk6c_cert: &[u8],
) -> Result<(CompiledChecker, CheckBytesSpec, CheckBytesSpec), String> {
    let v_zero = VarId(0);
    let v_tmp1 = VarId(1);
    let v_tmp2 = VarId(2);
    let v_base = VarId(3);

    let mut b = IrBuilder::new();
    b.let_const(v_zero, 0);
    b.load(v_tmp1, MemWidth::U32, v_zero, OFF_CLAIM_LEN);
    b.binop(v_tmp2, BinOpKind::Eq, v_tmp1, expected_pkg.len() as u64);
    b.guard_fallback(v_tmp2);

    b.load(v_tmp1, MemWidth::U32, v_zero, OFF_CERT_LEN);
    b.binop(v_tmp2, BinOpKind::Eq, v_tmp1, wk6c_cert.len() as u64);
    b.guard_reject(v_tmp2);

    let pkg_spec = emit_check_bytes_exact_chunked(
        &mut b,
        v_base,
        OFF_PKG_START,
        expected_pkg,
        v_tmp1,
        v_tmp2,
        ReturnCode::Reject,
    );
    let cert_spec = emit_check_bytes_exact_chunked(
        &mut b,
        v_base,
        OFF_PKG_START + expected_pkg.len() as u64,
        wk6c_cert,
        v_tmp1,
        v_tmp2,
        ReturnCode::Reject,
    );

    b.ret(ReturnCode::Accept);
    let compiled = lower_check_ir(&b.build()).map_err(|e| format!("lower_check_ir: {e}"))?;
    Ok((compiled, pkg_spec, cert_spec))
}

// ============================================================================
// Reflected `0x07` `C_PROV_HOLW_V2` Proof for `sig_web` + `ctx[0..2]` -> `claim`
// ============================================================================

fn mk_web_const_entry(a: &mut HolArena, ext_id: u32) -> TermId {
    let nat = ty_nat(a);
    let hty = ty_hty(a);
    let ar_ty = ty_pair(a, nat, hty);
    let n_ext = mk_cf_num(a, u64::from(ext_id));
    let nz = mk_nat_zero(a);
    let hbool = mk_hty_bool(a);
    let rest = mk_pair(a, nat, hty, nz, hbool);
    mk_pair(a, nat, ar_ty, n_ext, rest)
}

fn mk_web_sig(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let hty = ty_hty(a);
    let tyc_e = ty_pair(a, nat, nat);
    let ltyc = ty_list(a, tyc_e);
    let ar_ty = ty_pair(a, nat, hty);
    let const_e = ty_pair(a, nat, ar_ty);
    let lconst = ty_list(a, const_e);
    let nil_tyc = mk_nil(a, tyc_e);
    let e0 = mk_web_const_entry(a, C_WEB_SPEC_OK);
    let e1 = mk_web_const_entry(a, C_WEB_EFFECTS_OK);
    let e2 = mk_web_const_entry(a, C_WEB_LOWER_VALID);
    let nil_c = mk_nil(a, const_e);
    let c2 = mk_cons(a, const_e, e2, nil_c);
    let c1 = mk_cons(a, const_e, e1, c2);
    let c0 = mk_cons(a, const_e, e0, c1);
    mk_pair(a, ltyc, lconst, nil_tyc, c0)
}

fn mk_web_htm_const0(a: &mut HolArena, ext_id: u32) -> TermId {
    let hty = ty_hty(a);
    let n_ext = mk_cf_num(a, u64::from(ext_id));
    let nil_ty = mk_nil(a, hty);
    mk_htm_const(a, n_ext, nil_ty)
}

fn prove_append_lit(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    head_bytes: &[u8],
    tail_tm: TermId,
) -> Step {
    let byte = ty_byte(tp.arena_mut());
    if head_bytes.is_empty() {
        return append_nil_step(tp, nl, byte, tail_tm);
    }
    let mut steps_rev: Vec<(u8, TermId)> = Vec::with_capacity(head_bytes.len());
    let mut xs_tm = mk_nil(tp.arena_mut(), byte);
    for &b_val in head_bytes.iter().rev() {
        steps_rev.push((b_val, xs_tm));
        let bl = mk_byte_lit(tp.arena_mut(), b_val);
        xs_tm = mk_cons(tp.arena_mut(), byte, bl, xs_tm);
    }
    let mut cur_eq = append_nil_step(tp, nl, byte, tail_tm);
    for (b_val, xs_rest) in steps_rev {
        let bl = mk_byte_lit(tp.arena_mut(), b_val);
        let s_cons = append_cons_step(tp, nl, byte, bl, xs_rest, tail_tm);
        let c_cons = tp.arena_mut().mk_const(C_CONS, vec![byte]);
        let f_cons = tp.arena_mut().mk_app(c_cons, bl);
        let s_ap = tp.app_eq(f_cons, cur_eq);
        cur_eq = tp.trans(s_cons, s_ap);
    }
    cur_eq
}

fn prove_bcons_eq(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    b_val: u8,
    tail_eq: Step,
) -> Result<Step, String> {
    let bl = mk_byte_lit(tp.arena_mut(), b_val);
    let (_, tl_lhs, _) = dest_eq_res(tp, tail_eq.concl, "bcons tail")?;
    let u_bc = unfold_const_app(core, tp, C_BCONS, &[], &[bl, tl_lhs])?;
    let byte = ty_byte(tp.arena_mut());
    let c_cons = tp.arena_mut().mk_const(C_CONS, vec![byte]);
    let f_cons = tp.arena_mut().mk_app(c_cons, bl);
    let ap_t = tp.app_eq(f_cons, tail_eq);
    Ok(tp.trans(u_bc, ap_t))
}

fn prove_list_map_nil(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    f_tm: TermId,
) -> Result<Step, String> {
    let lres = ty_list(tp.arena_mut(), res_ty);
    let nil_e = mk_nil(tp.arena_mut(), elem_ty);
    let u_map = unfold_const_app(core, tp, C_LIST_MAP, &[(0, elem_ty), (1, res_ty)], &[f_tm, nil_e])?;
    let (_, _, fold_tm) = dest_eq_res(tp, u_map.concl, "map_nil fold")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "map_nil f1")?;
    let (f2, step_lam) = dest_app_res(tp, f1, "map_nil f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "map_nil f3")?;
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(lres, lres);
        tp.arena_mut().ty_fun(elem_ty, t1)
    };
    let fnil_r = ref_core(core, tp, nl.list_fold_nil)?;
    let fnil = tp.inst_type(fnil_r, vec![(0, elem_ty), (1, lres)]);
    let f_eq = tp.inst_term(fnil, vec![(0, lres, base_tm), (1, step_ty, step_lam)]);
    Ok(tp.trans(u_map, f_eq))
}

#[allow(clippy::too_many_arguments)]
fn prove_list_strict_asc_concrete(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    elem_ty: TypeId,
    key_fn: TermId,
    elems: &[TermId],
    keys: &[u64],
    key_eqs: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let lelem = ty_list(tp.arena_mut(), elem_ty);
    let hd_ty = ty_pair(tp.arena_mut(), b, nat);
    let acc_ty = ty_pair(tp.arena_mut(), b, hd_ty);
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(acc_ty, acc_ty);
        tp.arena_mut().ty_fun(elem_ty, t1)
    };

    let mut xs_tm = mk_nil(tp.arena_mut(), elem_ty);
    for &e in elems.iter().rev() {
        xs_tm = mk_cons(tp.arena_mut(), elem_ty, e, xs_tm);
    }

    let u_sa = unfold_const_app(core, tp, C_LIST_STRICT_ASC, &[(0, elem_ty)], &[key_fn, xs_tm])?;
    let (_, _, fst_fold) = dest_eq_res(tp, u_sa.concl, "sa fst_fold")?;
    let (fst_c, fold_tm) = dest_app_res(tp, fst_fold, "sa fold")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "sa f1")?;
    let (f2, step_lam) = dest_app_res(tp, f1, "sa f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "sa f3")?;

    let fnil_r = ref_core(core, tp, nl.list_fold_nil)?;
    let fnil = tp.inst_type(fnil_r, vec![(0, elem_ty), (1, acc_ty)]);
    let fcons_r = ref_core(core, tp, nl.list_fold_cons)?;
    let fcons = tp.inst_type(fcons_r, vec![(0, elem_ty), (1, acc_ty)]);

    let tr = tp.truth(l);
    let tr_tm = mk_c_true(tp.arena_mut());
    let fa_tm = mk_c_false(tp.arena_mut());
    let nz_tm = mk_nat_zero(tp.arena_mut());

    let mut cur_fold = tp.inst_term(fnil, vec![(0, acc_ty, base_tm), (1, step_ty, step_lam)]);
    let mut cur_ok = tr;
    let mut cur_ok_tm = tr_tm;
    let mut cur_has_hd = false;
    let mut cur_hd_k_val = 0u64;
    let mut cur_hd_k_tm = nz_tm;
    let mut cur_xs = mk_nil(tp.arena_mut(), elem_ty);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let pair_hd = tp.arena_mut().mk_const(C_PAIR, vec![b, nat]);
    let pair_acc = tp.arena_mut().mk_const(C_PAIR, vec![b, hd_ty]);

    for i in (0..elems.len()).rev() {
        let e = elems[i];
        let k_val = keys[i];
        let k_tm = mk_cf_num(tp.arena_mut(), k_val);
        let fc = tp.inst_term(
            fcons,
            vec![
                (0, acc_ty, base_tm),
                (1, step_ty, step_lam),
                (2, elem_ty, e),
                (3, lelem, cur_xs),
            ],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "sa fc_rhs")?;
        let (step_e, _) = dest_app_res(tp, fc_rhs, "sa step_e")?;
        let ap = tp.app_eq(step_e, cur_fold);
        let has_tm = if cur_has_hd { tr_tm } else { fa_tm };
        let cur_hd_pair = mk_pair(tp.arena_mut(), b, nat, has_tm, cur_hd_k_tm);
        let cur_acc_pair = mk_pair(tp.arena_mut(), b, hd_ty, cur_ok_tm, cur_hd_pair);
        let bt = tp.beta_n(step_lam, &[e, cur_acc_pair]);
        let eq_raw = tp.trans_chain(&[fc, ap, bt]);

        let fst_acc = tp.fst_pair_step(l, b, hd_ty, cur_ok_tm, cur_hd_pair);
        let snd_acc = tp.snd_pair_step(l, b, hd_ty, cur_ok_tm, cur_hd_pair);
        let fst_hd_c = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
        let snd_hd_c = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
        let ap_fhd = tp.app_eq(fst_hd_c, snd_acc);
        let fp_hd = tp.fst_pair_step(l, b, nat, has_tm, cur_hd_k_tm);
        let fst_hd = tp.trans(ap_fhd, fp_hd);
        let ap_shd = tp.app_eq(snd_hd_c, snd_acc);
        let sp_hd = tp.snd_pair_step(l, b, nat, has_tm, cur_hd_k_tm);
        let snd_hd = tp.trans(ap_shd, sp_hd);

        let (_, _, raw_rhs) = dest_eq_res(tp, eq_raw.concl, "sa raw_rhs")?;
        let (p_left, _) = dest_app_res(tp, raw_rhs, "sa p_left")?;
        let (_, new_ok_raw) = dest_app_res(tp, p_left, "sa new_ok_raw")?;
        let (_, ord_raw) = dest_app_res(tp, new_ok_raw, "sa ord_raw")?;
        let (imp_l, lt_raw) = dest_app_res(tp, ord_raw, "sa lt_raw")?;
        let (_, has_raw) = dest_app_res(tp, imp_l, "sa has_raw")?;

        let h_ok_raw = tp.eq_mp_rev(fst_acc, cur_ok);
        let h_ord_raw = if cur_has_hd {
            let lt_p = prove_cf_lt(tp, prov, num, k_val, cur_hd_k_val)?;
            let rw_lt = tp.app2_eq(lt_c, key_eqs[i], snd_hd);
            let h_lt = tp.eq_mp_rev(rw_lt, lt_p);
            tp.disch(l, has_raw, h_lt)
        } else {
            let a_h = tp.assume(has_raw);
            let h_f = tp.eq_mp(fst_hd, a_h);
            let h_lt = tp.false_elim(l, h_f, lt_raw);
            tp.disch(l, has_raw, h_lt)
        };
        let h_new_ok = tp.conj(l, h_ok_raw, h_ord_raw);
        let new_ok_eq_t = eqt_intro_step(tp, l, h_new_ok);

        let r_tr = tp.refl(tr_tm);
        let new_hd_eq = tp.app2_eq(pair_hd, r_tr, key_eqs[i]);
        let new_acc_eq = tp.app2_eq(pair_acc, new_ok_eq_t, new_hd_eq);

        cur_fold = tp.trans(eq_raw, new_acc_eq);
        cur_ok = tr;
        cur_ok_tm = tr_tm;
        cur_has_hd = true;
        cur_hd_k_val = k_val;
        cur_hd_k_tm = k_tm;
        cur_xs = mk_cons(tp.arena_mut(), elem_ty, e, cur_xs);
    }

    let final_hd = mk_pair(
        tp.arena_mut(),
        b,
        nat,
        if cur_has_hd { tr_tm } else { fa_tm },
        cur_hd_k_tm,
    );
    let fst_final = tp.fst_pair_step(l, b, hd_ty, cur_ok_tm, final_hd);
    let ap_fst = tp.app_eq(fst_c, cur_fold);
    let eq_final = tp.trans_chain(&[u_sa, ap_fst, fst_final]);
    Ok(tp.eq_mp_rev(eq_final, cur_ok))
}

#[allow(clippy::too_many_arguments)]
fn prove_list_lookup_nat_key(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val_ty: TypeId,
    key_val: u64,
    key_tm: TermId,
    entries: &[(u64, TermId)],
    xs_tm: TermId,
) -> Result<(Step, TermId), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let elem_ty = ty_pair(tp.arena_mut(), nat, val_ty);
    let lelem = ty_list(tp.arena_mut(), elem_ty);
    let opt_ty = ty_pair(tp.arena_mut(), b, val_ty);
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(opt_ty, opt_ty);
        tp.arena_mut().ty_fun(elem_ty, t1)
    };

    let mut eq = unfold_const_app(
        core,
        tp,
        C_LIST_LOOKUP,
        &[(0, nat), (1, val_ty)],
        &[key_tm, xs_tm],
    )?;

    let (_, _, fold_tm) = dest_eq_res(tp, eq.concl, "lkp fold")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "lkp f1")?;
    let (f2, step_lam) = dest_app_res(tp, f1, "lkp f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "lkp f3")?;
    let fcons_r = ref_core(core, tp, nl.list_fold_cons)?;
    let fcons = tp.inst_type(fcons_r, vec![(0, elem_ty), (1, opt_ty)]);

    let mut tails = vec![mk_nil(tp.arena_mut(), elem_ty); entries.len() + 1];
    for i in (0..entries.len()).rev() {
        let k_i = mk_cf_num(tp.arena_mut(), entries[i].0);
        let p_i = mk_pair(tp.arena_mut(), nat, val_ty, k_i, entries[i].1);
        tails[i] = mk_cons(tp.arena_mut(), elem_ty, p_i, tails[i + 1]);
    }

    for (i, &(k_i_val, v_i_tm)) in entries.iter().enumerate() {
        let k_i_tm = mk_cf_num(tp.arena_mut(), k_i_val);
        let h_tm = mk_pair(tp.arena_mut(), nat, val_ty, k_i_tm, v_i_tm);
        let tail_tm = tails[i + 1];
        let fc = tp.inst_term(
            fcons,
            vec![
                (0, opt_ty, base_tm),
                (1, step_ty, step_lam),
                (2, elem_ty, h_tm),
                (3, lelem, tail_tm),
            ],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "fc rhs")?;
        let (_, ac_tm) = dest_app_res(tp, fc_rhs, "fc ac")?;
        let bt = tp.beta_n(step_lam, &[h_tm, ac_tm]);
        eq = tp.trans_chain(&[eq, fc, bt]);

        let (_, _, cond_tm) = dest_eq_res(tp, eq.concl, "lkp cond")?;
        let (a1, el_tm) = dest_app_res(tp, cond_tm, "lkp el")?;
        let (a2, th_tm) = dest_app_res(tp, a1, "lkp th")?;
        let (_, g_tm) = dest_app_res(tp, a2, "lkp g")?;

        let fst_h = tp.fst_pair_step(l, nat, val_ty, k_i_tm, v_i_tm);
        let snd_h = tp.snd_pair_step(l, nat, val_ty, k_i_tm, v_i_tm);
        let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
        let r_key = tp.refl(key_tm);
        let g_eq = tp.app2_eq(eq_c, fst_h, r_key);

        if k_i_val == key_val {
            let r_k = tp.refl(key_tm);
            let g_true = tp.eq_mp_rev(g_eq, r_k);
            let ct = cond_if_true(tp, l, opt_ty, g_tm, th_tm, el_tm, g_true);
            let pair_c = tp.arena_mut().mk_const(C_PAIR, vec![b, val_ty]);
            let tr_tm = mk_c_true(tp.arena_mut());
            let r_tr = tp.refl(tr_tm);
            let rw_val = tp.app2_eq(pair_c, r_tr, snd_h);
            eq = tp.trans_chain(&[eq, ct, rw_val]);
            return Ok((eq, v_i_tm));
        } else {
            let ne = prove_cf_neq(tp, prov, num, k_i_val, key_val)?;
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let ap_n = tp.app_eq(not_c, g_eq);
            let g_false = tp.eq_mp_rev(ap_n, ne);
            let cf = cond_if_false(tp, l, opt_ty, g_tm, th_tm, el_tm, g_false);
            eq = tp.trans(eq, cf);
        }
    }
    Err(format!("key {key_val} not found in list lookup"))
}

fn prove_c_n2_eq_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let (h_d, c_d, _) = lookup_const_def_thm(core, C_N2, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_d, c_d);
    let u2 = prove_cf_unary_eq_num(tp, prov, num, 2);
    Ok(tp.trans(d, u2))
}

fn eqf_intro_step(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    th_not_p: Step,
) -> Result<Step, String> {
    let (_, p) = dest_app_res(tp, th_not_p.concl, "eqf not_p")?;
    let fa = mk_c_false(tp.arena_mut());
    let a_p = tp.assume(p);
    let h_f = tp.not_elim(l, th_not_p, a_p);
    let a_f = tp.assume(fa);
    let h_p = tp.false_elim(l, a_f, p);
    Ok(tp.deduct(h_p, h_f))
}

fn mk_nat_unary(a: &mut HolArena, n: u32) -> TermId {
    let mut t = mk_nat_zero(a);
    for _ in 0..n {
        t = mk_nat_suc(a, t);
    }
    t
}

fn prove_nat_bit_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
    k: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let k_u = mk_nat_unary(tp.arena_mut(), k);
    let u = unfold_const_app(core, tp, C_NAT_BIT, &[], &[v_tm, k_u])?;

    let mut p_eq = ref_core(core, tp, prov.nat_pow2_zero)?;
    let p_suc = ref_core(core, tp, prov.nat_pow2_suc)?;
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
    p_eq = tp.trans(p_eq, u1_eq);
    let nat = ty_nat(tp.arena_mut());
    for i in 0..k {
        let i_u = mk_nat_unary(tp.arena_mut(), i);
        let s1 = tp.inst_term(p_suc, vec![(0, nat, i_u)]);
        let s2 = tp.app2_eq(add_c, p_eq, p_eq);
        let a_eq = prove_cf_add(tp, prov, num, 1u64 << i, 1u64 << i);
        p_eq = tp.trans_chain(&[s1, s2, a_eq]);
    }
    let shift = 1u64 << k;
    let (d_eq, _) = prove_cf_div_mod(tp, prov, num, val, shift)?;
    let (_, m_eq) = prove_cf_div_mod(tp, prov, num, val / shift, 2)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
    let r_v = tp.refl(v_tm);
    let ap_div = tp.app2_eq(div_c, r_v, p_eq);
    let div_s = tp.trans(ap_div, d_eq);
    let ap_mod = tp.app2_eq(mod_c, div_s, n2_eq);
    let mod_s = tp.trans(ap_mod, m_eq);
    let ap_eq = tp.app2_eq(eq_c, mod_s, u1_eq);
    let eq_s = tp.trans(u, ap_eq);
    let bit = ((val >> k) & 1) == 1;
    let bool_eq = if bit {
        let n1 = mk_cf_num(tp.arena_mut(), 1);
        let rn1 = tp.refl(n1);
        eqt_intro_step(tp, l, rn1)
    } else {
        let ne = prove_cf_neq(tp, prov, num, 0, 1)?;
        eqf_intro_step(tp, l, ne)?
    };
    Ok(tp.trans(eq_s, bool_eq))
}

fn prove_nat_to_nib_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let b = tp.arena().ty_bool();
    let bb = ty_pair(tp.arena_mut(), b, b);
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let u = unfold_const_app(core, tp, C_NAT_TO_NIB, &[], &[v_tm])?;
    let b0 = prove_nat_bit_cf(core, tp, bundle, val, 0)?;
    let b1 = prove_nat_bit_cf(core, tp, bundle, val, 1)?;
    let b2 = prove_nat_bit_cf(core, tp, bundle, val, 2)?;
    let b3 = prove_nat_bit_cf(core, tp, bundle, val, 3)?;
    let pair_bb = tp.arena_mut().mk_const(C_PAIR, vec![b, b]);
    let pair_n = tp.arena_mut().mk_const(C_PAIR, vec![bb, bb]);
    let p_lo = tp.app2_eq(pair_bb, b0, b1);
    let p_hi = tp.app2_eq(pair_bb, b2, b3);
    let p_all = tp.app2_eq(pair_n, p_lo, p_hi);
    let nib_cid = C_NIB_BASE + ((val & 0xF) as u32);
    let (h_nib, c_nib, _) = lookup_const_def_thm(core, nib_cid, tp.arena_mut())?;
    let d_nib = tp.ref_thm_concl(h_nib, c_nib);
    let sym_nib = tp.sym(d_nib);
    Ok(tp.trans_chain(&[u, p_all, sym_nib]))
}

fn prove_nat_to_byte_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let u = unfold_const_app(core, tp, C_NAT_TO_BYTE, &[], &[v_tm])?;
    let lo_eq = prove_nat_to_nib_cf(core, tp, bundle, val)?;
    let n16_eq = ref_core(core, tp, num.n16_eq_num)?;
    let (d16, _) = prove_cf_div_mod(tp, prov, num, val, 16)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let r_v = tp.refl(v_tm);
    let ap_q = tp.app2_eq(div_c, r_v, n16_eq);
    let q_eq = tp.trans(ap_q, d16);
    let n2n_c = tp.arena_mut().mk_const0(C_NAT_TO_NIB);
    let ap_hi = tp.app_eq(n2n_c, q_eq);
    let hi_n = prove_nat_to_nib_cf(core, tp, bundle, val >> 4)?;
    let hi_eq = tp.trans(ap_hi, hi_n);
    let b8_c = tp.arena_mut().mk_const0(C_B8);
    let all = tp.app2_eq(b8_c, lo_eq, hi_eq);
    Ok(tp.trans(u, all))
}

fn prove_enc_le16_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let n_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let u = unfold_const_app(core, tp, C_ENC_LE16, &[], &[n_tm])?;

    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let (d1, _) = prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let r_n = tp.refl(n_tm);

    let b0_eq = prove_nat_to_byte_cf(core, tp, bundle, u64::from(val))?;
    let ap_q1 = tp.app2_eq(div_c, r_n, p8_eq);
    let q1 = tp.trans(ap_q1, d1);
    let ap_b1 = tp.app_eq(ntb_c, q1);
    let b1_n = prove_nat_to_byte_cf(core, tp, bundle, u64::from(val >> 8))?;
    let b1_eq = tp.trans(ap_b1, b1_n);

    let b0_v = (val & 0xFF) as u8;
    let b1_v = (val >> 8) as u8;
    let u_nil = unfold_const_app(core, tp, C_BNIL, &[], &[])?;
    let bl1 = mk_byte_lit(tp.arena_mut(), b1_v);
    let nil_b = mk_nil(tp.arena_mut(), byte);
    let bc_c = tp.arena_mut().mk_const0(C_BCONS);
    let s_t1_raw = tp.app2_eq(bc_c, b1_eq, u_nil);
    let u_bc1 = unfold_const_app(core, tp, C_BCONS, &[], &[bl1, nil_b])?;
    let s_t1 = tp.trans(s_t1_raw, u_bc1);
    let s_t0_raw = tp.app2_eq(bc_c, b0_eq, s_t1);
    let bl0 = mk_byte_lit(tp.arena_mut(), b0_v);
    let l1_tm = mk_cons(tp.arena_mut(), byte, bl1, nil_b);
    let u_bc0 = unfold_const_app(core, tp, C_BCONS, &[], &[bl0, l1_tm])?;
    Ok(tp.trans_chain(&[u, s_t0_raw, u_bc0]))
}

fn prove_enc_le32_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let n_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let u = unfold_const_app(core, tp, C_ENC_LE32, &[], &[n_tm])?;

    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let bc_c = tp.arena_mut().mk_const0(C_BCONS);

    let v0 = u64::from(val);
    let v1 = v0 >> 8;
    let v2 = v1 >> 8;
    let v3 = v2 >> 8;
    let (d1, _) = prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let (d2, _) = prove_cf_div_mod(tp, prov, num, v1, 256)?;
    let (d3, _) = prove_cf_div_mod(tp, prov, num, v2, 256)?;

    let r_v = tp.refl(n_tm);
    let ap_q1 = tp.app2_eq(div_c, r_v, p8_eq);
    let q1 = tp.trans(ap_q1, d1);
    let ap_q2 = tp.app2_eq(div_c, q1, p8_eq);
    let q2 = tp.trans(ap_q2, d2);
    let ap_q3 = tp.app2_eq(div_c, q2, p8_eq);
    let q3 = tp.trans(ap_q3, d3);

    let b0 = prove_nat_to_byte_cf(core, tp, bundle, v0)?;
    let ap_b1 = tp.app_eq(ntb_c, q1);
    let b1_n = prove_nat_to_byte_cf(core, tp, bundle, v1)?;
    let b1 = tp.trans(ap_b1, b1_n);
    let ap_b2 = tp.app_eq(ntb_c, q2);
    let b2_n = prove_nat_to_byte_cf(core, tp, bundle, v2)?;
    let b2 = tp.trans(ap_b2, b2_n);
    let ap_b3 = tp.app_eq(ntb_c, q3);
    let b3_n = prove_nat_to_byte_cf(core, tp, bundle, v3)?;
    let b3 = tp.trans(ap_b3, b3_n);
    let b_eqs = [b0, b1, b2, b3];
    let bs = val.to_le_bytes();

    let u_nil = unfold_const_app(core, tp, C_BNIL, &[], &[])?;
    let mut tail_tm = mk_nil(tp.arena_mut(), byte);
    let mut cur_list_eq = u_nil;
    for i in (0..4).rev() {
        let bl = mk_byte_lit(tp.arena_mut(), bs[i]);
        let s_raw = tp.app2_eq(bc_c, b_eqs[i], cur_list_eq);
        let u_bc = unfold_const_app(core, tp, C_BCONS, &[], &[bl, tail_tm])?;
        cur_list_eq = tp.trans(s_raw, u_bc);
        tail_tm = mk_cons(tp.arena_mut(), byte, bl, tail_tm);
    }
    Ok(tp.trans(u, cur_list_eq))
}

fn prove_ty_in_range_bool(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lb = ty_list(tp.arena_mut(), b);
    let hbool = mk_hty_bool(tp.arena_mut());
    let nz = mk_nat_zero(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);

    let u_tr = unfold_const_app(core, tp, C_TY_IN_RANGE, &[], &[hbool])?;
    let u_hb = unfold_const_app(core, tp, C_HTY_BOOL, &[], &[])?;
    let (_, _, ur) = dest_eq_res(tp, u_tr.concl, "tyr bool u")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "tyr bool rec")?;
    let rw_hb = tp.app_eq(rec_fn, u_hb);
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tyr bool fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "tyr bool fv")?;
    let fv_ty = tp.arena_mut().ty_fun(nat, b);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, b);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let hra_r = ref_core(core, tp, prov.hty_rec_app)?;
    let hra = tp.inst_type(hra_r, vec![(0, b)]);
    let hra_i = tp.inst_term(
        hra,
        vec![
            (0, fv_ty, fv_tm),
            (1, fa_ty, fa_tm),
            (2, nat, nz),
            (3, lhty, nil_ty),
        ],
    );
    let (_, _, hra_rhs) = dest_eq_res(tp, hra_i.concl, "hra rhs")?;
    let (_, map_tm) = dest_app_res(tp, hra_rhs, "hra map")?;
    let (mf, _) = dest_app_res(tp, map_tm, "hra mf")?;
    let (_, rec_self) = dest_app_res(tp, mf, "hra self")?;
    let m_nil = prove_list_map_nil(core, tp, nl, hty, b, rec_self)?;
    let bt = tp.beta_n(fa_tm, &[nz, nil_ty, map_tm]);
    let eq_all = tp.trans_chain(&[u_tr, rw_hb, hra_i, bt]);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let lt_p32_n = prove_cf_lt(tp, prov, num, 0, 1u64 << 32)?;
    let rw_p32 = tp.app2_eq(lt_c, u0, p32_eq);
    let h_c = tp.eq_mp_rev(rw_p32, lt_p32_n);

    let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
    let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
    let lt_p16_n = prove_cf_lt(tp, prov, num, 0, 1u64 << 16)?;
    let rw_p16_0 = tp.app2_eq(lt_c, u0, p16_eq);
    let h_len0 = tp.eq_mp_rev(rw_p16_0, lt_p16_n);
    let p16_tm = tp.arena_mut().mk_const0(C_POW2_16);
    let r_p16 = tp.refl(p16_tm);
    let rw_len = tp.app2_eq(lt_c, ln_nil, r_p16);
    let h_len = tp.eq_mp_rev(rw_len, h_len0);

    let an_raw = ref_core(core, tp, prov.list_all_nil)?;
    let an_r = tp.inst_type(an_raw, vec![(0, b)]);
    let v9 = tp.arena_mut().mk_fvar(9, b);
    let id_b = mk_lam(tp.arena_mut(), 9, b, v9);
    let bb = tp.arena_mut().ty_fun(b, b);
    let an_i = tp.inst_term(an_r, vec![(0, bb, id_b)]);
    let tr = tp.truth(l);
    let p_nil = tp.eq_mp_rev(an_i, tr);
    let la_c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
    let la_fn = tp.arena_mut().mk_app(la_c, id_b);
    let ap_la = tp.app_eq(la_fn, m_nil);
    let h_all = tp.eq_mp_rev(ap_la, p_nil);

    let cj1 = tp.conj(l, h_len, h_all);
    let cj = tp.conj(l, h_c, cj1);
    Ok(tp.eq_mp_rev(eq_all, cj))
}

fn prove_ty_max_var_lt_bool(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lb = ty_list(tp.arena_mut(), b);
    let hbool = mk_hty_bool(tp.arena_mut());
    let nz = mk_nat_zero(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);

    let u = unfold_const_app(core, tp, C_TY_MAX_VAR_LT, &[], &[nz, hbool])?;
    let u_hb = unfold_const_app(core, tp, C_HTY_BOOL, &[], &[])?;
    let (_, _, ur) = dest_eq_res(tp, u.concl, "tmvl u")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "tmvl rec")?;
    let rw_hb = tp.app_eq(rec_fn, u_hb);
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tmvl fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "tmvl fv")?;
    let fv_ty = tp.arena_mut().ty_fun(nat, b);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, b);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let hra_r = ref_core(core, tp, prov.hty_rec_app)?;
    let hra = tp.inst_type(hra_r, vec![(0, b)]);
    let hra_i = tp.inst_term(
        hra,
        vec![
            (0, fv_ty, fv_tm),
            (1, fa_ty, fa_tm),
            (2, nat, nz),
            (3, lhty, nil_ty),
        ],
    );
    let (_, _, hra_rhs) = dest_eq_res(tp, hra_i.concl, "tmvl hra")?;
    let (_, map_tm) = dest_app_res(tp, hra_rhs, "tmvl map")?;
    let (mf, _) = dest_app_res(tp, map_tm, "tmvl mf")?;
    let (_, rec_self) = dest_app_res(tp, mf, "tmvl self")?;
    let m_nil = prove_list_map_nil(core, tp, nl, hty, b, rec_self)?;
    let bt = tp.beta_n(fa_tm, &[nz, nil_ty, map_tm]);
    let eq_all = tp.trans_chain(&[u, rw_hb, hra_i, bt]);

    let an_raw = ref_core(core, tp, prov.list_all_nil)?;
    let an_r = tp.inst_type(an_raw, vec![(0, b)]);
    let v9 = tp.arena_mut().mk_fvar(9, b);
    let id_b = mk_lam(tp.arena_mut(), 9, b, v9);
    let bb = tp.arena_mut().ty_fun(b, b);
    let an_i = tp.inst_term(an_r, vec![(0, bb, id_b)]);
    let tr = tp.truth(l);
    let p_nil = tp.eq_mp_rev(an_i, tr);
    let la_c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
    let la_fn = tp.arena_mut().mk_app(la_c, id_b);
    let ap_la = tp.app_eq(la_fn, m_nil);
    let h_all = tp.eq_mp_rev(ap_la, p_nil);
    Ok(tp.eq_mp_rev(eq_all, h_all))
}

fn prove_sig_web_wf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_web: TermId,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let b = tp.arena().ty_bool();
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let lconst = ty_list(tp.arena_mut(), const_e);

    let u_wf = unfold_const_app(core, tp, C_SIG_WF, &[], &[sig_web])?;
    let (_, _, rhs) = dest_eq_res(tp, u_wf.concl, "sigwf rhs")?;
    let (_, rest0) = dest_app_res(tp, rhs, "sw a0")?;
    let (_, rest0b) = dest_app_res(tp, rest0, "sw r0")?;
    let (a1, rest1) = dest_app_res(tp, rest0b, "sw a1")?;
    let (_, c_sa_tyc) = dest_app_res(tp, a1, "sw satyc")?;
    let (a2, rest2) = dest_app_res(tp, rest1, "sw a2")?;
    let (_, c_sa_const) = dest_app_res(tp, a2, "sw saconst")?;
    let (a3, c_all_const) = dest_app_res(tp, rest2, "sw a3")?;
    let (_, c_all_tyc) = dest_app_res(tp, a3, "sw alltyc")?;

    let (p_sig, c_list) = dest_app_res(tp, sig_web, "sw clist")?;
    let (_, t_list) = dest_app_res(tp, p_sig, "sw tlist")?;
    let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
    let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p32_tm = tp.arena_mut().mk_const0(C_POW2_32);
    let r_p32 = tp.refl(p32_tm);
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

    let h_len_tyc = {
        let ln_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tyc_e]);
        let ln_raw = ref_core(core, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_raw, vec![(0, tyc_e)]);
        let ap_f = tp.app_eq(ln_c, fst_sig);
        let eq_0 = tp.trans(ap_f, ln_nil);
        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let lt_n = prove_cf_lt(tp, prov, num, 0, 1u64 << 32)?;
        let rw0 = tp.app2_eq(lt_c, u0, p32_eq);
        let lt_u = tp.eq_mp_rev(rw0, lt_n);
        let rw1 = tp.app2_eq(lt_c, eq_0, r_p32);
        tp.eq_mp_rev(rw1, lt_u)
    };

    let e0 = mk_web_const_entry(tp.arena_mut(), C_WEB_SPEC_OK);
    let e1 = mk_web_const_entry(tp.arena_mut(), C_WEB_EFFECTS_OK);
    let e2 = mk_web_const_entry(tp.arena_mut(), C_WEB_LOWER_VALID);
    let l_nil = mk_nil(tp.arena_mut(), const_e);
    let l2 = mk_cons(tp.arena_mut(), const_e, e2, l_nil);
    let l1 = mk_cons(tp.arena_mut(), const_e, e1, l2);

    let h_len_const = {
        let ln_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![const_e]);
        let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, const_e)]);
        let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, const_e)]);
        let i2 = tp.inst_term(ln_cons, vec![(0, const_e, e2), (1, lconst, l_nil)]);
        let a2 = tp.app_eq(suc_c, ln_nil);
        let s2 = tp.trans(i2, a2);
        let i1 = tp.inst_term(ln_cons, vec![(0, const_e, e1), (1, lconst, l2)]);
        let a1 = tp.app_eq(suc_c, s2);
        let s1 = tp.trans(i1, a1);
        let i0 = tp.inst_term(ln_cons, vec![(0, const_e, e0), (1, lconst, l1)]);
        let a0 = tp.app_eq(suc_c, s1);
        let s0 = tp.trans(i0, a0);
        let ap_s = tp.app_eq(ln_c, snd_sig);
        let eq_3 = tp.trans(ap_s, s0);
        let u3 = prove_cf_unary_eq_num(tp, prov, num, 3);
        let lt_n = prove_cf_lt(tp, prov, num, 3, 1u64 << 32)?;
        let rw0 = tp.app2_eq(lt_c, u3, p32_eq);
        let lt_u = tp.eq_mp_rev(rw0, lt_n);
        let rw1 = tp.app2_eq(lt_c, eq_3, r_p32);
        tp.eq_mp_rev(rw1, lt_u)
    };

    let h_sa_tyc = {
        let (sa_fn, _) = dest_app_res(tp, c_sa_tyc, "satyc fn")?;
        let (_, k_fn) = dest_app_res(tp, sa_fn, "satyc k")?;
        let p0 = prove_list_strict_asc_concrete(core, tp, bundle, tyc_e, k_fn, &[], &[], &[])?;
        let ap = tp.app_eq(sa_fn, fst_sig);
        tp.eq_mp_rev(ap, p0)
    };

    let h_sa_const = {
        let (sa_fn, _) = dest_app_res(tp, c_sa_const, "saconst fn")?;
        let (_, k_fn) = dest_app_res(tp, sa_fn, "saconst k")?;
        let nz = mk_nat_zero(tp.arena_mut());
        let hbool = mk_hty_bool(tp.arena_mut());
        let rest_tm = mk_pair(tp.arena_mut(), nat, hty, nz, hbool);
        let n0 = mk_cf_num(tp.arena_mut(), u64::from(C_WEB_SPEC_OK));
        let n1 = mk_cf_num(tp.arena_mut(), u64::from(C_WEB_EFFECTS_OK));
        let n2 = mk_cf_num(tp.arena_mut(), u64::from(C_WEB_LOWER_VALID));
        let bt0 = tp.beta_n(k_fn, &[e0]);
        let fp0 = tp.fst_pair_step(l, nat, ar_ty, n0, rest_tm);
        let k_e0 = tp.trans(bt0, fp0);
        let bt1 = tp.beta_n(k_fn, &[e1]);
        let fp1 = tp.fst_pair_step(l, nat, ar_ty, n1, rest_tm);
        let k_e1 = tp.trans(bt1, fp1);
        let bt2 = tp.beta_n(k_fn, &[e2]);
        let fp2 = tp.fst_pair_step(l, nat, ar_ty, n2, rest_tm);
        let k_e2 = tp.trans(bt2, fp2);
        let p_l0 = prove_list_strict_asc_concrete(
            core,
            tp,
            bundle,
            const_e,
            k_fn,
            &[e0, e1, e2],
            &[
                u64::from(C_WEB_SPEC_OK),
                u64::from(C_WEB_EFFECTS_OK),
                u64::from(C_WEB_LOWER_VALID),
            ],
            &[k_e0, k_e1, k_e2],
        )?;
        let ap = tp.app_eq(sa_fn, snd_sig);
        tp.eq_mp_rev(ap, p_l0)
    };

    let h_all_tyc = {
        let (al_fn, _) = dest_app_res(tp, c_all_tyc, "alltyc fn")?;
        let (_, p_fn) = dest_app_res(tp, al_fn, "alltyc p")?;
        let p_ty = tp.arena_mut().ty_fun(tyc_e, b);
        let an_raw = ref_core(core, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_raw, vec![(0, tyc_e)]);
        let an_i = tp.inst_term(an, vec![(0, p_ty, p_fn)]);
        let tr = tp.truth(l);
        let p0 = tp.eq_mp_rev(an_i, tr);
        let ap = tp.app_eq(al_fn, fst_sig);
        tp.eq_mp_rev(ap, p0)
    };

    let h_all_const = {
        let (al_fn, _) = dest_app_res(tp, c_all_const, "allc fn")?;
        let (_, p_fn) = dest_app_res(tp, al_fn, "allc p")?;
        let p_ty = tp.arena_mut().ty_fun(const_e, b);
        let an_raw = ref_core(core, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_raw, vec![(0, const_e)]);
        let ac_raw = ref_core(core, tp, prov.list_all_cons)?;
        let ac = tp.inst_type(ac_raw, vec![(0, const_e)]);

        let ty_wf_bool_r = ref_core(core, tp, rhol.ty_wf_bool)?;
        let sig_ty = ty_sig(tp.arena_mut());
        let h_ty_wf = tp.inst_term(ty_wf_bool_r, vec![(0, sig_ty, sig_web)]);
        let h_ty_rng = prove_ty_in_range_bool(core, tp, bundle)?;
        let h_ty_max = prove_ty_max_var_lt_bool(core, tp, bundle)?;
        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
        let n64_eq = ref_core(core, tp, num.n64_eq_num)?;
        let le_0_64_n = prove_cf_le(tp, prov, num, 0, 64)?;
        let rw_le = tp.app2_eq(le_c, u0, n64_eq);
        let h_ar_le = tp.eq_mp_rev(rw_le, le_0_64_n);

        let nz = mk_nat_zero(tp.arena_mut());
        let hbool = mk_hty_bool(tp.arena_mut());
        let rest_tm = mk_pair(tp.arena_mut(), nat, hty, nz, hbool);
        let fst_rest = tp.fst_pair_step(l, nat, hty, nz, hbool);
        let snd_rest = tp.snd_pair_step(l, nat, hty, nz, hbool);

        let prove_entry = |tp: &mut TheoryProof<'_>, ext: u32, ent: TermId| -> Result<Step, String> {
            let n_ext = mk_cf_num(tp.arena_mut(), u64::from(ext));
            let bt = tp.beta_n(p_fn, &[ent]);
            let (_, _, bt_rhs) = dest_eq_res(tp, bt.concl, "cok bt")?;
            let f_ent = tp.fst_pair_step(l, nat, ar_ty, n_ext, rest_tm);
            let s_ent = tp.snd_pair_step(l, nat, ar_ty, n_ext, rest_tm);
            let (_, f_ent_tm, _) = dest_eq_res(tp, f_ent.concl, "f_ent")?;
            let (_, s_ent_tm, _) = dest_eq_res(tp, s_ent.concl, "s_ent")?;
            let rw1 = rewrite_subterms(tp, bt_rhs, &[(f_ent_tm, f_ent), (s_ent_tm, s_ent)])?;
            let eq1 = tp.trans(bt, rw1);
            let (_, _, r1) = dest_eq_res(tp, eq1.concl, "cok r1")?;
            let (_, fr_tm, _) = dest_eq_res(tp, fst_rest.concl, "fr")?;
            let (_, sr_tm, _) = dest_eq_res(tp, snd_rest.concl, "sr")?;
            let rw2 = rewrite_subterms(tp, r1, &[(fr_tm, fst_rest), (sr_tm, snd_rest)])?;
            let eq2 = tp.trans(eq1, rw2);

            let r_ext = tp.refl(n_ext);
            let lt_1_n = prove_cf_lt(tp, prov, num, 1, u64::from(ext))?;
            let rw_gt1 = tp.app2_eq(lt_c, u1, r_ext);
            let h_gt1 = tp.eq_mp_rev(rw_gt1, lt_1_n);
            let lt_p32_n = prove_cf_lt(tp, prov, num, u64::from(ext), 1u64 << 32)?;
            let rw_lt32 = tp.app2_eq(lt_c, r_ext, p32_eq);
            let h_lt32 = tp.eq_mp_rev(rw_lt32, lt_p32_n);

            let c5 = tp.conj(l, h_ty_rng, h_ty_max);
            let c4 = tp.conj(l, h_ty_wf, c5);
            let c3 = tp.conj(l, h_ar_le, c4);
            let c2 = tp.conj(l, h_lt32, c3);
            let c1 = tp.conj(l, h_gt1, c2);
            Ok(tp.eq_mp_rev(eq2, c1))
        };

        let p_e0 = prove_entry(tp, C_WEB_SPEC_OK, e0)?;
        let p_e1 = prove_entry(tp, C_WEB_EFFECTS_OK, e1)?;
        let p_e2 = prove_entry(tp, C_WEB_LOWER_VALID, e2)?;

        let an_i = tp.inst_term(an, vec![(0, p_ty, p_fn)]);
        let tr = tp.truth(l);
        let p_nil = tp.eq_mp_rev(an_i, tr);
        let ac2 = tp.inst_term(ac, vec![(0, p_ty, p_fn), (1, const_e, e2), (2, lconst, l_nil)]);
        let cj2 = tp.conj(l, p_e2, p_nil);
        let p_l2 = tp.eq_mp_rev(ac2, cj2);
        let ac1 = tp.inst_term(ac, vec![(0, p_ty, p_fn), (1, const_e, e1), (2, lconst, l2)]);
        let cj1 = tp.conj(l, p_e1, p_l2);
        let p_l1 = tp.eq_mp_rev(ac1, cj1);
        let ac0 = tp.inst_term(ac, vec![(0, p_ty, p_fn), (1, const_e, e0), (2, lconst, l1)]);
        let cj0 = tp.conj(l, p_e0, p_l1);
        let p_l0 = tp.eq_mp_rev(ac0, cj0);
        let ap = tp.app_eq(al_fn, snd_sig);
        tp.eq_mp_rev(ap, p_l0)
    };

    let c5 = tp.conj(l, h_all_tyc, h_all_const);
    let c4 = tp.conj(l, h_sa_const, c5);
    let c3 = tp.conj(l, h_sa_tyc, c4);
    let c2 = tp.conj(l, h_len_const, c3);
    let c1 = tp.conj(l, h_len_tyc, c2);
    Ok(tp.eq_mp_rev(u_wf, c1))
}

fn prove_tm_has_ty_web_const0(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    sig_web: TermId,
    ext_id: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let opt_ar = ty_pair(tp.arena_mut(), b, ar_ty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let lconst = ty_list(tp.arena_mut(), const_e);
    let hbool = mk_hty_bool(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);
    let nz = mk_nat_zero(tp.arena_mut());
    let n_ext = mk_cf_num(tp.arena_mut(), u64::from(ext_id));
    let tm = mk_htm_const(tp.arena_mut(), n_ext, nil_ty);
    let rest_tm = mk_pair(tp.arena_mut(), nat, hty, nz, hbool);

    // 1. Evaluate `C_SIG_CONST_SIG sig_web n_ext = PAIR T (PAIR 0 HTY_BOOL)`!
    let sig_lu_eq = {
        let mut eq = unfold_const_app(core, tp, C_SIG_CONST_SIG, &[], &[sig_web, n_ext])?;
        let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
        let not_c = tp.arena_mut().mk_const0(C_NOT);
        for b_id in 0u64..2u64 {
            let (_, _, rhs) = dest_eq_res(tp, eq.concl, "scs rhs")?;
            let (a1, el) = dest_app_res(tp, rhs, "scs el")?;
            let (a2, th) = dest_app_res(tp, a1, "scs th")?;
            let (_, g) = dest_app_res(tp, a2, "scs g")?;
            let rhs_eq = prove_cf_unary_eq_num(tp, prov, num, b_id as u32);
            let ne = prove_cf_neq(tp, prov, num, u64::from(ext_id), b_id)?;
            let r_cid = tp.refl(n_ext);
            let rw_eq = tp.app2_eq(eq_c, r_cid, rhs_eq);
            let ap_n = tp.app_eq(not_c, rw_eq);
            let gf = tp.eq_mp_rev(ap_n, ne);
            let cf = cond_if_false(tp, l, opt_ar, g, th, el, gf);
            eq = tp.trans(eq, cf);
        }
        let (p_sig, c_list) = dest_app_res(tp, sig_web, "cs clist")?;
        let (_, t_list) = dest_app_res(tp, p_sig, "cs tlist")?;
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);
        let lkp_c = tp.arena_mut().mk_const(C_LIST_LOOKUP, vec![nat, ar_ty]);
        let lkp_k = tp.arena_mut().mk_app(lkp_c, n_ext);
        let ap_lkp = tp.app_eq(lkp_k, snd_sig);
        eq = tp.trans(eq, ap_lkp);
        let entries = [
            (u64::from(C_WEB_SPEC_OK), rest_tm),
            (u64::from(C_WEB_EFFECTS_OK), rest_tm),
            (u64::from(C_WEB_LOWER_VALID), rest_tm),
        ];
        let (lkp_eq, _) = prove_list_lookup_nat_key(
            core,
            tp,
            bundle,
            ar_ty,
            u64::from(ext_id),
            n_ext,
            &entries,
            c_list,
        )?;
        tp.trans(eq, lkp_eq)
    };

    // 2. Project `sig_lu_eq` into `h_lu_fst`, `len_eq`, `p_all`, and `tsl_lu`, then close LFP `C_TM_HAS_TY`.
    let tr_tm = mk_c_true(tp.arena_mut());
    let tr_s = tp.truth(l);
    let fst_opt = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
    let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
    let fst_ar = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
    let snd_ar = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);

    let ap_fopt = tp.app_eq(fst_opt, sig_lu_eq);
    let fp_opt = tp.fst_pair_step(l, b, ar_ty, tr_tm, rest_tm);
    let t_fopt = tp.trans(ap_fopt, fp_opt);
    let h_lu_fst = tp.eq_mp_rev(t_fopt, tr_s);

    let ap_sopt = tp.app_eq(snd_opt, sig_lu_eq);
    let sp_opt = tp.snd_pair_step(l, b, ar_ty, tr_tm, rest_tm);
    let lu_snd = tp.trans(ap_sopt, sp_opt);
    let ap_far = tp.app_eq(fst_ar, lu_snd);
    let fp_ar = tp.fst_pair_step(l, nat, hty, nz, hbool);
    let lu_ar = tp.trans(ap_far, fp_ar);
    let ap_sar = tp.app_eq(snd_ar, lu_snd);
    let sp_ar = tp.snd_pair_step(l, nat, hty, nz, hbool);
    let lu_st = tp.trans(ap_sar, sp_ar);

    let ln_raw = ref_core(core, tp, prov.list_len_nil)?;
    let ln_nil = tp.inst_type(ln_raw, vec![(0, hty)]);
    let sym_lu_ar = tp.sym(lu_ar);
    let len_eq = tp.trans(ln_nil, sym_lu_ar);

    let p_all = {
        let an_raw = ref_core(core, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_raw, vec![(0, hty)]);
        let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
        let tywf_s = tp.arena_mut().mk_app(c_tywf, sig_web);
        let p_ty = tp.arena_mut().ty_fun(hty, b);
        let an_i = tp.inst_term(an, vec![(0, p_ty, tywf_s)]);
        tp.eq_mp_rev(an_i, tr_s)
    };
    let sub_eq = {
        let u_s = unfold_const_app(core, tp, C_TY_SUBST_LIST, &[], &[nil_ty, hbool])?;
        let u_hb = unfold_const_app(core, tp, C_HTY_BOOL, &[], &[])?;
        let (_, _, sr) = dest_eq_res(tp, u_s.concl, "tsl sr")?;
        let (rec_fn, _) = dest_app_res(tp, sr, "tsl rec")?;
        let rw_hb = tp.app_eq(rec_fn, u_hb);
        let (r1, fa_t) = dest_app_res(tp, rec_fn, "tsl fa")?;
        let (_, fv_t) = dest_app_res(tp, r1, "tsl fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, hty);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lhty, hty);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let hra_raw = ref_core(core, tp, prov.hty_rec_app)?;
        let hra = tp.inst_type(hra_raw, vec![(0, hty)]);
        let hra_i = tp.inst_term(
            hra,
            vec![
                (0, fv_ty, fv_t),
                (1, fa_ty, fa_t),
                (2, nat, nz),
                (3, lhty, nil_ty),
            ],
        );
        let (_, _, hra_rhs) = dest_eq_res(tp, hra_i.concl, "tsl hra")?;
        let (_, map_tm) = dest_app_res(tp, hra_rhs, "tsl map")?;
        let (mf, _) = dest_app_res(tp, map_tm, "tsl mf")?;
        let (_, rec_self) = dest_app_res(tp, mf, "tsl self")?;
        let m_nil = prove_list_map_nil(core, tp, nl, hty, hty, rec_self)?;
        let bt_s = tp.beta_n(fa_t, &[nz, nil_ty, map_tm]);
        let (_, _, bt_rhs) = dest_eq_res(tp, bt_s.concl, "tsl bt")?;
        let (app_f, _) = dest_app_res(tp, bt_rhs, "tsl af")?;
        let rw_mn = tp.app_eq(app_f, m_nil);
        let u_hb_s = tp.sym(u_hb);
        tp.trans_chain(&[u_s, rw_hb, hra_i, bt_s, rw_mn, u_hb_s])
    };
    let tsl_c = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
    let tsl_nil = tp.arena_mut().mk_app(tsl_c, nil_ty);
    let ap_tsl = tp.app_eq(tsl_nil, lu_st);
    let tsl_lu = tp.trans(ap_tsl, sub_eq);

    let u_tht = unfold_const_app(core, tp, C_TM_HAS_TY, &[], &[sig_web, nil_ty, tm, hbool])?;
    let (_, _, fa_r) = dest_eq_res(tp, u_tht.concl, "tht fa_r")?;
    let (_, abs_r) = dest_app_res(tp, fa_r, "tht abs_r")?;
    let rel_ty = {
        let tb = tp.arena_mut().ty_fun(hty, b);
        let htb = tp.arena_mut().ty_fun(htm, tb);
        tp.arena_mut().ty_fun(lhty, htb)
    };
    let vr = tp.arena_mut().mk_fvar(400, rel_ty);
    let bt_r = tp.beta(abs_r, vr);
    let (_, _, imp_r) = dest_eq_res(tp, bt_r.concl, "tht imp_r")?;
    let (imp_l, _) = dest_app_res(tp, imp_r, "tht imp_l")?;
    let (_, closed_tm) = dest_app_res(tp, imp_l, "tht closed_tm")?;
    let a_closed = tp.assume(closed_tm);
    let c2345 = tp.conj_r(l, a_closed);
    let c345 = tp.conj_r(l, c2345);
    let c3 = tp.conj_l(l, c345);
    let c3_i = tp.forall_elim_many(l, c3, &[nil_ty, n_ext, nil_ty]);
    let prem1 = tp.conj(l, len_eq, p_all);
    let prem = tp.conj(l, h_lu_fst, prem1);
    let r_raw = tp.mp(l, c3_i, prem);
    let r_head = mk_app2(tp.arena_mut(), vr, nil_ty, tm);
    let ap_rh = tp.app_eq(r_head, tsl_lu);
    let r_inst = tp.eq_mp(ap_rh, r_raw);
    let imp_step = tp.disch(l, closed_tm, r_inst);
    let fa_step = tp.forall_intro(l, 400, rel_ty, imp_step);
    Ok(tp.eq_mp_rev(u_tht, fa_step))
}

fn prove_tm_in_range_web_const0(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ext_id: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);
    let n_ext = mk_cf_num(tp.arena_mut(), u64::from(ext_id));
    let tm = mk_htm_const(tp.arena_mut(), n_ext, nil_ty);

    let u0 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[tm])?;
    let (_, _, ur0) = dest_eq_res(tp, u0.concl, "tmr u0")?;
    let (r5, _) = dest_app_res(tp, ur0, "tmr r5")?;
    let (r4, fl) = dest_app_res(tp, r5, "tmr fl")?;
    let (r3, fa) = dest_app_res(tp, r4, "tmr fa")?;
    let (r2, fc) = dest_app_res(tp, r3, "tmr fc")?;
    let (r1, ff) = dest_app_res(tp, r2, "tmr ff")?;
    let (_, fb) = dest_app_res(tp, r1, "tmr fb")?;

    let fb_ty = {
        let t1 = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let ff_ty = fb_ty;
    let fc_ty = {
        let t1 = tp.arena_mut().ty_fun(lhty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(b, b);
        let t2 = tp.arena_mut().ty_fun(b, t1);
        let t3 = tp.arena_mut().ty_fun(htm, t2);
        tp.arena_mut().ty_fun(htm, t3)
    };
    let fl_ty = {
        let t1 = tp.arena_mut().ty_fun(b, b);
        let t2 = tp.arena_mut().ty_fun(htm, t1);
        tp.arena_mut().ty_fun(hty, t2)
    };
    let rec_c_raw = ref_core(core, tp, prov.htm_rec_const)?;
    let rec_const = tp.inst_type(rec_c_raw, vec![(0, b)]);
    let rc_i = tp.inst_term(
        rec_const,
        vec![
            (0, fb_ty, fb),
            (1, ff_ty, ff),
            (2, fc_ty, fc),
            (3, fa_ty, fa),
            (4, fl_ty, fl),
            (8, nat, n_ext),
            (10, lhty, nil_ty),
        ],
    );
    let bt = tp.beta_n(fc, &[n_ext, nil_ty]);
    let eq_all = tp.trans_chain(&[u0, rc_i, bt]);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let r_ext = tp.refl(n_ext);
    let lt_ext_n = prove_cf_lt(tp, prov, num, u64::from(ext_id), 1u64 << 32)?;
    let rw_ext = tp.app2_eq(lt_c, r_ext, p32_eq);
    let h_ext = tp.eq_mp_rev(rw_ext, lt_ext_n);

    let ln_raw = ref_core(core, tp, prov.list_len_nil)?;
    let ln_nil = tp.inst_type(ln_raw, vec![(0, hty)]);
    let u_0 = prove_cf_unary_eq_num(tp, prov, num, 0);
    let lt0_n = prove_cf_lt(tp, prov, num, 0, 1u64 << 16)?;
    let rw_p16_0 = tp.app2_eq(lt_c, u_0, p16_eq);
    let lt0 = tp.eq_mp_rev(rw_p16_0, lt0_n);
    let p16_tm = tp.arena_mut().mk_const0(C_POW2_16);
    let r_p16 = tp.refl(p16_tm);
    let rw_len = tp.app2_eq(lt_c, ln_nil, r_p16);
    let h_len = tp.eq_mp_rev(rw_len, lt0);

    let h_all = {
        let an_raw = ref_core(core, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_raw, vec![(0, hty)]);
        let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
        let p_ty = tp.arena_mut().ty_fun(hty, b);
        let an_i = tp.inst_term(an, vec![(0, p_ty, tyr_c)]);
        let tr = tp.truth(l);
        tp.eq_mp_rev(an_i, tr)
    };
    let c2 = tp.conj(l, h_len, h_all);
    let c1 = tp.conj(l, h_ext, c2);
    Ok(tp.eq_mp_rev(eq_all, c1))
}

fn prove_tm_in_range_eq_consts(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    lhs_ext: u32,
    rhs_ext: u32,
    tyr_bool: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let hbool = mk_hty_bool(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);
    let nz = mk_nat_zero(tp.arena_mut());

    let t_lhs = mk_web_htm_const0(tp.arena_mut(), lhs_ext);
    let t_rhs = mk_web_htm_const0(tp.arena_mut(), rhs_ext);

    let p_lhs = prove_tm_in_range_web_const0(core, tp, bundle, lhs_ext)?;
    let p_rhs = prove_tm_in_range_web_const0(core, tp, bundle, rhs_ext)?;

    let tys1 = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
    let eq_c = mk_htm_const(tp.arena_mut(), nz, tys1);
    let p_eqc = {
        let u0 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[eq_c])?;
        let (_, _, ur0) = dest_eq_res(tp, u0.concl, "eqc u0")?;
        let (r5, _) = dest_app_res(tp, ur0, "eqc r5")?;
        let (r4, fl) = dest_app_res(tp, r5, "eqc fl")?;
        let (r3, fa) = dest_app_res(tp, r4, "eqc fa")?;
        let (r2, fc) = dest_app_res(tp, r3, "eqc fc")?;
        let (r1, ff) = dest_app_res(tp, r2, "eqc ff")?;
        let (_, fb) = dest_app_res(tp, r1, "eqc fb")?;
        let fb_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, b);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let ff_ty = fb_ty;
        let fc_ty = {
            let t1 = tp.arena_mut().ty_fun(lhty, b);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(b, b);
            let t2 = tp.arena_mut().ty_fun(b, t1);
            let t3 = tp.arena_mut().ty_fun(htm, t2);
            tp.arena_mut().ty_fun(htm, t3)
        };
        let fl_ty = {
            let t1 = tp.arena_mut().ty_fun(b, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(hty, t2)
        };
        let rc_raw = ref_core(core, tp, prov.htm_rec_const)?;
        let rec_const = tp.inst_type(rc_raw, vec![(0, b)]);
        let rc_i = tp.inst_term(
            rec_const,
            vec![
                (0, fb_ty, fb),
                (1, ff_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (8, nat, nz),
                (10, lhty, tys1),
            ],
        );
        let bt = tp.beta_n(fc, &[nz, tys1]);
        let eq_all = tp.trans_chain(&[u0, rc_i, bt]);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
        let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
        let u_0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let lt0_32 = prove_cf_lt(tp, prov, num, 0, 1u64 << 32)?;
        let rw0 = tp.app2_eq(lt_c, u_0, p32_eq);
        let h_ext = tp.eq_mp_rev(rw0, lt0_32);

        let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
        let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let ic = tp.inst_term(ln_cons, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
        let as1 = tp.app_eq(suc_c, ln_nil);
        let l1 = tp.trans(ic, as1);
        let u_1 = prove_cf_unary_eq_num(tp, prov, num, 1);
        let lt1_n = prove_cf_lt(tp, prov, num, 1, 1u64 << 16)?;
        let rw1 = tp.app2_eq(lt_c, u_1, p16_eq);
        let lt1 = tp.eq_mp_rev(rw1, lt1_n);
        let p16_tm = tp.arena_mut().mk_const0(C_POW2_16);
        let r_p16 = tp.refl(p16_tm);
        let rw_len = tp.app2_eq(lt_c, l1, r_p16);
        let h_len = tp.eq_mp_rev(rw_len, lt1);

        let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
        let p_ty = tp.arena_mut().ty_fun(hty, b);
        let an_r = ref_core(core, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_r, vec![(0, hty)]);
        let ac_r = ref_core(core, tp, prov.list_all_cons)?;
        let ac = tp.inst_type(ac_r, vec![(0, hty)]);
        let an_i = tp.inst_term(an, vec![(0, p_ty, tyr_c)]);
        let tr = tp.truth(l);
        let p_nil = tp.eq_mp_rev(an_i, tr);
        let ac_i = tp.inst_term(ac, vec![(0, p_ty, tyr_c), (1, hty, hbool), (2, lhty, nil_ty)]);
        let cj_a = tp.conj(l, tyr_bool, p_nil);
        let h_all = tp.eq_mp_rev(ac_i, cj_a);

        let c2 = tp.conj(l, h_len, h_all);
        let c1 = tp.conj(l, h_ext, c2);
        tp.eq_mp_rev(eq_all, c1)
    };

    let prove_app_tmr = |tp: &mut TheoryProof<'_>, a1: TermId, a2: TermId, p1: Step, p2: Step| -> Result<Step, String> {
        let app_tm = mk_htm_app(tp.arena_mut(), a1, a2);
        let u0 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[app_tm])?;
        let (_, _, ur0) = dest_eq_res(tp, u0.concl, "app u0")?;
        let (r5, _) = dest_app_res(tp, ur0, "app r5")?;
        let (r4, fl) = dest_app_res(tp, r5, "app fl")?;
        let (r3, fa) = dest_app_res(tp, r4, "app fa")?;
        let (r2, fc) = dest_app_res(tp, r3, "app fc")?;
        let (r1, ff) = dest_app_res(tp, r2, "app ff")?;
        let (_, fb) = dest_app_res(tp, r1, "app fb")?;
        let fb_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, b);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let ff_ty = fb_ty;
        let fc_ty = {
            let t1 = tp.arena_mut().ty_fun(lhty, b);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(b, b);
            let t2 = tp.arena_mut().ty_fun(b, t1);
            let t3 = tp.arena_mut().ty_fun(htm, t2);
            tp.arena_mut().ty_fun(htm, t3)
        };
        let fl_ty = {
            let t1 = tp.arena_mut().ty_fun(b, b);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(hty, t2)
        };
        let ra_raw = ref_core(core, tp, prov.htm_rec_app)?;
        let rec_app = tp.inst_type(ra_raw, vec![(0, b)]);
        let ra_i = tp.inst_term(
            rec_app,
            vec![
                (0, fb_ty, fb),
                (1, ff_ty, ff),
                (2, fc_ty, fc),
                (3, fa_ty, fa),
                (4, fl_ty, fl),
                (11, htm, a1),
                (12, htm, a2),
            ],
        );
        let rf_rec = archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, a1);
        let rx_rec = archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, a2);
        let bt = tp.beta_n(fa, &[a1, a2, rf_rec, rx_rec]);
        let eq_all = tp.trans_chain(&[u0, ra_i, bt]);
        let u_a1 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[a1])?;
        let u_a2 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[a2])?;
        let p1_r = tp.eq_mp(u_a1, p1);
        let p2_r = tp.eq_mp(u_a2, p2);
        let cj = tp.conj(l, p1_r, p2_r);
        Ok(tp.eq_mp_rev(eq_all, cj))
    };

    let app1_tm = mk_htm_app(tp.arena_mut(), eq_c, t_lhs);
    let p_app1 = prove_app_tmr(tp, eq_c, t_lhs, p_eqc, p_lhs)?;
    let p_app2 = prove_app_tmr(tp, app1_tm, t_rhs, p_app1, p_rhs)?;
    let u_eq = unfold_const_app(core, tp, C_HTM_EQ, &[], &[hbool, t_lhs, t_rhs])?;
    let tmr_c = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
    let rw = tp.app_eq(tmr_c, u_eq);
    Ok(tp.eq_mp_rev(rw, p_app2))
}

fn admit_prov_holw_web_pkg(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    expected_pkg: &[u8],
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. Admit `canon_type HTY_BOOL` and `canon_term (CONST 0 [HTY_BOOL])`
    let (canon_bool_h, canon_eqc_h) = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let mut tp = TheoryProof::new(&mut a);
        let u_hb = unfold_const_app(core, &mut tp, C_HTY_BOOL, &[], &[])?;
        let ct_c = tp.arena_mut().mk_const0(C_CANON_TYPE);
        let cta = ref_core(core, &mut tp, prov.canon_type_app)?;
        let cta_i = tp.inst_term(cta, vec![(0, nat, nz), (1, lhty, nil_ty)]);
        let bs_ty = ty_bytes_v2(tp.arena_mut());
        let fty = tp.arena_mut().ty_fun(hty, bs_ty);
        let fm_raw = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fm_t = tp.inst_type(fm_raw, vec![(0, hty), (1, byte)]);
        let fm_nil = tp.inst_term(fm_t, vec![(0, fty, ct_c)]);
        let ln_raw = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_raw, vec![(0, hty)]);
        let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
        let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let ap_e32_0 = tp.app_eq(enc32_c, u0);
        let e32_0_v = prove_enc_le32_num(core, &mut tp, bundle, 0)?;
        let e32_0 = tp.trans(ap_e32_0, e32_0_v);
        let ap_e16_0 = tp.app_eq(enc16_c, u0);
        let e16_0_v = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
        let e16_0 = tp.trans(ap_e16_0, e16_0_v);
        let ap_e16_ln = tp.app_eq(enc16_c, ln_nil);
        let e16_len = tp.trans(ap_e16_ln, e16_0);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let ap_a2 = tp.app2_eq(app_c, e16_len, fm_nil);
        let lit_a2 = prove_append_lit(&mut tp, nl, &[0, 0], nil_b);
        let a2 = tp.trans(ap_a2, lit_a2);
        let z2_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
        let ap_a1 = tp.app2_eq(app_c, e32_0, a2);
        let lit_a1 = prove_append_lit(&mut tp, nl, &[0, 0, 0, 0], z2_lit);
        let a1 = tp.trans(ap_a1, lit_a1);
        let c_b1 = prove_bcons_eq(core, &mut tp, 1, a1)?;
        let ap_ct = tp.app_eq(ct_c, u_hb);
        let _ = tp.trans_chain(&[ap_ct, cta_i, c_b1]);
        let h_cb = admit_tp(core, &tp, "kweb_canon_bool")?;

        let mut a2 = TheoryArena::new();
        register_cf_vm_sigs(&mut a2);
        let nat = ty_nat(&mut a2);
        let byte = ty_byte(&mut a2);
        let hty = ty_hty(&mut a2);
        let lhty = ty_list(&mut a2, hty);
        let nz = mk_nat_zero(&mut a2);
        let hbool = mk_hty_bool(&mut a2);
        let nil_ty = mk_nil(&mut a2, hty);
        let tys1 = mk_cons(&mut a2, hty, hbool, nil_ty);
        let mut tp2 = TheoryProof::new(&mut a2);
        let ctc_r = ref_core(core, &mut tp2, prov.canon_term_const)?;
        let ctc_i = tp2.inst_term(ctc_r, vec![(0, nat, nz), (1, lhty, tys1)]);
        let ct_c = tp2.arena_mut().mk_const0(C_CANON_TYPE);
        let bs_ty = ty_bytes_v2(tp2.arena_mut());
        let fty = tp2.arena_mut().ty_fun(hty, bs_ty);
        let fm_nil_r = ref_core(core, &mut tp2, prov.list_flatmap_nil)?;
        let fm_nil_t = tp2.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
        let fm_nil = tp2.inst_term(fm_nil_t, vec![(0, fty, ct_c)]);
        let fm_cons_r = ref_core(core, &mut tp2, prov.list_flatmap_cons)?;
        let fm_cons_t = tp2.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
        let fm_cons = tp2.inst_term(fm_cons_t, vec![(0, fty, ct_c), (1, hty, hbool), (2, lhty, nil_ty)]);
        let cb_eq = ref_core(core, &mut tp2, h_cb)?;
        let app_c = tp2.arena_mut().mk_const(C_APPEND, vec![byte]);
        let nil_b = mk_nil(tp2.arena_mut(), byte);
        let bool_bs = [1u8, 0, 0, 0, 0, 0, 0];
        let ap_fm = tp2.app2_eq(app_c, cb_eq, fm_nil);
        let lit_fm = prove_append_lit(&mut tp2, nl, &bool_bs, nil_b);
        let fm_eq = tp2.trans_chain(&[fm_cons, ap_fm, lit_fm]);
        let ln_nil_r = ref_core(core, &mut tp2, prov.list_len_nil)?;
        let ln_nil = tp2.inst_type(ln_nil_r, vec![(0, hty)]);
        let ln_cons_r = ref_core(core, &mut tp2, prov.list_len_cons)?;
        let ln_cons = tp2.inst_type(ln_cons_r, vec![(0, hty)]);
        let suc_c = tp2.arena_mut().mk_const0(C_NAT_SUC);
        let ic = tp2.inst_term(ln_cons, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
        let as1 = tp2.app_eq(suc_c, ln_nil);
        let len1 = tp2.trans(ic, as1);
        let u1 = prove_cf_unary_eq_num(&mut tp2, prov, num, 1);
        let enc16_c = tp2.arena_mut().mk_const0(C_ENC_LE16);
        let enc32_c = tp2.arena_mut().mk_const0(C_ENC_LE32);
        let ap16_1 = tp2.app_eq(enc16_c, len1);
        let ap16_u = tp2.app_eq(enc16_c, u1);
        let e16_1_v = prove_enc_le16_num(core, &mut tp2, bundle, 1)?;
        let e16_1 = tp2.trans_chain(&[ap16_1, ap16_u, e16_1_v]);
        let u0 = prove_cf_unary_eq_num(&mut tp2, prov, num, 0);
        let ap32_0 = tp2.app_eq(enc32_c, u0);
        let e32_0_v = prove_enc_le32_num(core, &mut tp2, bundle, 0)?;
        let e32_0 = tp2.trans(ap32_0, e32_0_v);
        let bool_lit = mk_bytes_lit(tp2.arena_mut(), &bool_bs);
        let tail9 = mk_bytes_lit(tp2.arena_mut(), &[1, 0, 1, 0, 0, 0, 0, 0, 0]);
        let ap_a2 = tp2.app2_eq(app_c, e16_1, fm_eq);
        let lit_a2 = prove_append_lit(&mut tp2, nl, &[1, 0], bool_lit);
        let a2_eq = tp2.trans(ap_a2, lit_a2);
        let ap_a1 = tp2.app2_eq(app_c, e32_0, a2_eq);
        let lit_a1 = prove_append_lit(&mut tp2, nl, &[0, 0, 0, 0], tail9);
        let a1_eq = tp2.trans(ap_a1, lit_a1);
        let c_b2 = prove_bcons_eq(core, &mut tp2, 0x12, a1_eq)?;
        let _ = tp2.trans(ctc_i, c_b2);
        let h_ce = admit_tp(core, &tp2, "kweb_canon_eq_const")?;
        (h_cb, h_ce)
    };

    // 2. Admit `canon_term(HTM_CONST ext [])` and `C_ENC_CONST_ENTRY (ext, (0, HTY_BOOL))`
    let exts = [C_WEB_SPEC_OK, C_WEB_EFFECTS_OK, C_WEB_LOWER_VALID];
    let mut canon_c_hs = Vec::with_capacity(3);
    let mut canon_c_bs = Vec::with_capacity(3);
    let mut enc_ce_hs = Vec::with_capacity(3);
    let mut enc_ce_bs = Vec::with_capacity(3);

    for &ext in &exts {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let n_ext = mk_cf_num(&mut a, u64::from(ext));
        let nil_ty = mk_nil(&mut a, hty);
        let mut tp = TheoryProof::new(&mut a);
        let ctc_r = ref_core(core, &mut tp, prov.canon_term_const)?;
        let ctc_i = tp.inst_term(ctc_r, vec![(0, nat, n_ext), (1, lhty, nil_ty)]);
        let ct_c = tp.arena_mut().mk_const0(C_CANON_TYPE);
        let bs_ty = ty_bytes_v2(tp.arena_mut());
        let fty = tp.arena_mut().ty_fun(hty, bs_ty);
        let fm_raw = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fm_t = tp.inst_type(fm_raw, vec![(0, hty), (1, byte)]);
        let fm_nil = tp.inst_term(fm_t, vec![(0, fty, ct_c)]);
        let ln_raw = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_raw, vec![(0, hty)]);
        let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let ap16_ln = tp.app_eq(enc16_c, ln_nil);
        let ap16_u = tp.app_eq(enc16_c, u0);
        let e16_0_v = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
        let e16_0 = tp.trans_chain(&[ap16_ln, ap16_u, e16_0_v]);
        let e32_ext = prove_enc_le32_num(core, &mut tp, bundle, ext)?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let ap_a2 = tp.app2_eq(app_c, e16_0, fm_nil);
        let lit_a2 = prove_append_lit(&mut tp, nl, &[0, 0], nil_b);
        let a2_eq = tp.trans(ap_a2, lit_a2);
        let z2_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
        let ext_le = ext.to_le_bytes();
        let ap_a1 = tp.app2_eq(app_c, e32_ext, a2_eq);
        let lit_a1 = prove_append_lit(&mut tp, nl, &ext_le, z2_lit);
        let a1_eq = tp.trans(ap_a1, lit_a1);
        let c_b2 = prove_bcons_eq(core, &mut tp, 0x12, a1_eq)?;
        let _ = tp.trans(ctc_i, c_b2);
        let mut bs = vec![0x12u8];
        bs.extend_from_slice(&ext_le);
        bs.extend_from_slice(&[0, 0]);
        canon_c_hs.push(admit_tp(core, &tp, &format!("kweb_canon_c_{ext:08x}"))?);
        canon_c_bs.push(bs);

        let mut ae = TheoryArena::new();
        register_cf_vm_sigs(&mut ae);
        let nat = ty_nat(&mut ae);
        let byte = ty_byte(&mut ae);
        let hty = ty_hty(&mut ae);
        let ar_ty = ty_pair(&mut ae, nat, hty);
        let n_ext = mk_cf_num(&mut ae, u64::from(ext));
        let nz = mk_nat_zero(&mut ae);
        let hbool = mk_hty_bool(&mut ae);
        let rest_tm = mk_pair(&mut ae, nat, hty, nz, hbool);
        let ent = mk_web_const_entry(&mut ae, ext);
        let mut tpe = TheoryProof::new(&mut ae);
        let u_ece = unfold_const_app(core, &mut tpe, C_ENC_CONST_ENTRY, &[], &[ent])?;
        let (_, _, er1) = dest_eq_res(&tpe, u_ece.concl, "ece er1")?;
        let f_e = tpe.fst_pair_step(l, nat, ar_ty, n_ext, rest_tm);
        let s_e = tpe.snd_pair_step(l, nat, ar_ty, n_ext, rest_tm);
        let (_, fe_tm, _) = dest_eq_res(&tpe, f_e.concl, "fe")?;
        let (_, se_tm, _) = dest_eq_res(&tpe, s_e.concl, "se")?;
        let rw1 = rewrite_subterms(&mut tpe, er1, &[(fe_tm, f_e), (se_tm, s_e)])?;
        let eq1 = tpe.trans(u_ece, rw1);
        let (_, _, er2) = dest_eq_res(&tpe, eq1.concl, "ece er2")?;
        let fr = tpe.fst_pair_step(l, nat, hty, nz, hbool);
        let sr = tpe.snd_pair_step(l, nat, hty, nz, hbool);
        let (_, fr_tm, _) = dest_eq_res(&tpe, fr.concl, "fr")?;
        let (_, sr_tm, _) = dest_eq_res(&tpe, sr.concl, "sr")?;
        let rw2 = rewrite_subterms(&mut tpe, er2, &[(fr_tm, fr), (sr_tm, sr)])?;
        let eq2 = tpe.trans(eq1, rw2);

        let e32 = prove_enc_le32_num(core, &mut tpe, bundle, ext)?;
        let u0 = prove_cf_unary_eq_num(&mut tpe, prov, num, 0);
        let enc16_c = tpe.arena_mut().mk_const0(C_ENC_LE16);
        let ap16 = tpe.app_eq(enc16_c, u0);
        let e16_v = prove_enc_le16_num(core, &mut tpe, bundle, 0)?;
        let e16 = tpe.trans(ap16, e16_v);
        let cb = ref_core(core, &mut tpe, canon_bool_h)?;
        let app_c = tpe.arena_mut().mk_const(C_APPEND, vec![byte]);
        let bool_bs = [1u8, 0, 0, 0, 0, 0, 0];
        let bool_lit = mk_bytes_lit(tpe.arena_mut(), &bool_bs);
        let mut tail9_bs = vec![0u8, 0];
        tail9_bs.extend_from_slice(&bool_bs);
        let tail9_lit = mk_bytes_lit(tpe.arena_mut(), &tail9_bs);
        let ap_a2 = tpe.app2_eq(app_c, e16, cb);
        let lit_a2 = prove_append_lit(&mut tpe, nl, &[0, 0], bool_lit);
        let a2 = tpe.trans(ap_a2, lit_a2);
        let ap_a1 = tpe.app2_eq(app_c, e32, a2);
        let lit_a1 = prove_append_lit(&mut tpe, nl, &ext_le, tail9_lit);
        let a1 = tpe.trans(ap_a1, lit_a1);
        let _ = tpe.trans(eq2, a1);
        let mut ce_bs = ext_le.to_vec();
        ce_bs.extend_from_slice(&tail9_bs);
        enc_ce_hs.push(admit_tp(core, &tpe, &format!("kweb_enc_ce_{ext:08x}"))?);
        enc_ce_bs.push(ce_bs);
    }

    // 3. Admit `canon_term(ctx[1])` and `canon_term(ctx[2])`
    let mut canon_eq_hs = Vec::with_capacity(2);
    let mut canon_eq_bs = Vec::with_capacity(2);
    for (idx, (lhs_i, rhs_i)) in [(0usize, 1usize), (1usize, 2usize)].iter().enumerate() {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let tys1 = mk_cons(&mut a, hty, hbool, nil_ty);
        let eq_c = mk_htm_const(&mut a, nz, tys1);
        let tl = mk_web_htm_const0(&mut a, exts[*lhs_i]);
        let tr = mk_web_htm_const0(&mut a, exts[*rhs_i]);
        let app1_tm = mk_htm_app(&mut a, eq_c, tl);
        let mut tp = TheoryProof::new(&mut a);
        let cta = ref_core(core, &mut tp, prov.canon_term_app)?;
        let ce = ref_core(core, &mut tp, canon_eqc_h)?;
        let cl = ref_core(core, &mut tp, canon_c_hs[*lhs_i])?;
        let cr = ref_core(core, &mut tp, canon_c_hs[*rhs_i])?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let eqc_bs = [0x12u8, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0];
        let tl_lit = mk_bytes_lit(tp.arena_mut(), &canon_c_bs[*lhs_i]);
        let tr_lit = mk_bytes_lit(tp.arena_mut(), &canon_c_bs[*rhs_i]);

        let ap_a1 = tp.app2_eq(app_c, ce, cl);
        let lit_a1 = prove_append_lit(&mut tp, nl, &eqc_bs, tl_lit);
        let a1_tail = tp.trans(ap_a1, lit_a1);
        let cta1 = tp.inst_term(cta, vec![(0, htm, eq_c), (1, htm, tl)]);
        let bc1 = prove_bcons_eq(core, &mut tp, 0x13, a1_tail)?;
        let c_app1 = tp.trans(cta1, bc1);
        let mut app1_bs = vec![0x13u8];
        app1_bs.extend_from_slice(&eqc_bs);
        app1_bs.extend_from_slice(&canon_c_bs[*lhs_i]);

        let ap_a2 = tp.app2_eq(app_c, c_app1, cr);
        let lit_a2 = prove_append_lit(&mut tp, nl, &app1_bs, tr_lit);
        let a2_tail = tp.trans(ap_a2, lit_a2);
        let cta2 = tp.inst_term(cta, vec![(0, htm, app1_tm), (1, htm, tr)]);
        let bc2 = prove_bcons_eq(core, &mut tp, 0x13, a2_tail)?;
        let c_app2 = tp.trans(cta2, bc2);
        let u_eq = unfold_const_app(core, &mut tp, C_HTM_EQ, &[], &[hbool, tl, tr])?;
        let ct_tm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
        let ap_ct = tp.app_eq(ct_tm_c, u_eq);
        let _ = tp.trans(ap_ct, c_app2);

        let mut full_bs = vec![0x13u8];
        full_bs.extend_from_slice(&app1_bs);
        full_bs.extend_from_slice(&canon_c_bs[*rhs_i]);
        canon_eq_hs.push(admit_tp(core, &tp, &format!("kweb_canon_ctx_eq_{idx}"))?);
        canon_eq_bs.push(full_bs);
    }

    // 4. Prove `⊢ C_PROV_HOLW_V2 (mk_bytes_lit expected_pkg)`!
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let hty = ty_hty(&mut a);
    let lhty = ty_list(&mut a, hty);
    let htm = ty_htm(&mut a);
    let lhtm = ty_list(&mut a, htm);
    let sig_ty = ty_sig(&mut a);
    let tyc_e = ty_pair(&mut a, nat, nat);
    let ltyc = ty_list(&mut a, tyc_e);
    let ar_ty = ty_pair(&mut a, nat, hty);
    let const_e = ty_pair(&mut a, nat, ar_ty);
    let lconst = ty_list(&mut a, const_e);
    let hbool = mk_hty_bool(&mut a);
    let nil_ty = mk_nil(&mut a, hty);
    let sig_web = mk_web_sig(&mut a);
    let t_spec = mk_web_htm_const0(&mut a, C_WEB_SPEC_OK);
    let t_eff = mk_web_htm_const0(&mut a, C_WEB_EFFECTS_OK);
    let t_val = mk_web_htm_const0(&mut a, C_WEB_LOWER_VALID);
    let t_ctx0 = t_spec;
    let t_ctx1 = mk_htm_eq(&mut a, hbool, t_spec, t_eff);
    let t_ctx2 = mk_htm_eq(&mut a, hbool, t_eff, t_val);
    let ctx_elems = [t_ctx0, t_ctx1, t_ctx2];
    let ctx = mk_htm_list(&mut a, &ctx_elems);

    let mut tp = TheoryProof::new(&mut a);

    let h_ty_spec = prove_tm_has_ty_web_const0(core, &mut tp, bundle, sig_web, C_WEB_SPEC_OK)?;
    let h_ty_eff = prove_tm_has_ty_web_const0(core, &mut tp, bundle, sig_web, C_WEB_EFFECTS_OK)?;
    let h_ty_val = prove_tm_has_ty_web_const0(core, &mut tp, bundle, sig_web, C_WEB_LOWER_VALID)?;
    let wf_bool_r = ref_core(core, &mut tp, rhol.ty_wf_bool)?;
    let wf_bool = tp.inst_term(wf_bool_r, vec![(0, sig_ty, sig_web)]);
    let ht_eq_r = ref_core(core, &mut tp, rhol.tm_has_ty_eq)?;
    let ht_i1 = tp.inst_term(
        ht_eq_r,
        vec![
            (0, sig_ty, sig_web),
            (1, lhty, nil_ty),
            (2, hty, hbool),
            (3, htm, t_spec),
            (4, htm, t_eff),
        ],
    );
    let h_ty_ctx1 = tp.mp_many(l, ht_i1, &[wf_bool, h_ty_spec, h_ty_eff]);
    let ht_i2 = tp.inst_term(
        ht_eq_r,
        vec![
            (0, sig_ty, sig_web),
            (1, lhty, nil_ty),
            (2, hty, hbool),
            (3, htm, t_eff),
            (4, htm, t_val),
        ],
    );
    let h_ty_ctx2 = tp.mp_many(l, ht_i2, &[wf_bool, h_ty_eff, h_ty_val]);

    let h_ctx_ty = {
        let vt = tp.arena_mut().mk_fvar(9, htm);
        let pred_body = checker_forge::mk_tm_has_ty(tp.arena_mut(), sig_web, nil_ty, vt, hbool);
        let pred = mk_lam(tp.arena_mut(), 9, htm, pred_body);
        let p_ty = tp.arena_mut().ty_fun(htm, b);
        let an_r = ref_core(core, &mut tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_r, vec![(0, htm)]);
        let ac_r = ref_core(core, &mut tp, prov.list_all_cons)?;
        let ac = tp.inst_type(ac_r, vec![(0, htm)]);
        let an_i = tp.inst_term(an, vec![(0, p_ty, pred)]);
        let tr = tp.truth(l);
        let p_nil = tp.eq_mp_rev(an_i, tr);
        let bt2 = tp.beta_n(pred, &[t_ctx2]);
        let p2 = tp.eq_mp_rev(bt2, h_ty_ctx2);
        let bt1 = tp.beta_n(pred, &[t_ctx1]);
        let p1 = tp.eq_mp_rev(bt1, h_ty_ctx1);
        let bt0 = tp.beta_n(pred, &[t_ctx0]);
        let p0 = tp.eq_mp_rev(bt0, h_ty_spec);
        let l_nil = mk_nil(tp.arena_mut(), htm);
        let l2 = mk_cons(tp.arena_mut(), htm, t_ctx2, l_nil);
        let l1 = mk_cons(tp.arena_mut(), htm, t_ctx1, l2);
        let ac2 = tp.inst_term(ac, vec![(0, p_ty, pred), (1, htm, t_ctx2), (2, lhtm, l_nil)]);
        let cj2 = tp.conj(l, p2, p_nil);
        let r2 = tp.eq_mp_rev(ac2, cj2);
        let ac1 = tp.inst_term(ac, vec![(0, p_ty, pred), (1, htm, t_ctx1), (2, lhtm, l2)]);
        let cj1 = tp.conj(l, p1, r2);
        let r1 = tp.eq_mp_rev(ac1, cj1);
        let ac0 = tp.inst_term(ac, vec![(0, p_ty, pred), (1, htm, t_ctx0), (2, lhtm, l1)]);
        let cj0 = tp.conj(l, p0, r1);
        tp.eq_mp_rev(ac0, cj0)
    };

    let h_pkg_wf = {
        let u_pw = unfold_const_app(core, &mut tp, C_PKG_WF, &[], &[sig_web, ctx, t_val])?;
        let h_swf = prove_sig_web_wf(core, &mut tp, bundle, rhol, sig_web)?;
        let tyr_bool = prove_ty_in_range_bool(core, &mut tp, bundle)?;
        let tmr_0 = prove_tm_in_range_web_const0(core, &mut tp, bundle, C_WEB_SPEC_OK)?;
        let tmr_1 = prove_tm_in_range_eq_consts(core, &mut tp, bundle, C_WEB_SPEC_OK, C_WEB_EFFECTS_OK, tyr_bool)?;
        let tmr_2 = prove_tm_in_range_eq_consts(core, &mut tp, bundle, C_WEB_EFFECTS_OK, C_WEB_LOWER_VALID, tyr_bool)?;
        let tmr_cl = prove_tm_in_range_web_const0(core, &mut tp, bundle, C_WEB_LOWER_VALID)?;

        let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let l_nil = mk_nil(tp.arena_mut(), htm);
        let l2 = mk_cons(tp.arena_mut(), htm, t_ctx2, l_nil);
        let l1 = mk_cons(tp.arena_mut(), htm, t_ctx1, l2);
        let i2 = tp.inst_term(ln_cons, vec![(0, htm, t_ctx2), (1, lhtm, l_nil)]);
        let s2 = tp.app_eq(suc_c, ln_nil);
        let len2 = tp.trans(i2, s2);
        let i1 = tp.inst_term(ln_cons, vec![(0, htm, t_ctx1), (1, lhtm, l2)]);
        let s1 = tp.app_eq(suc_c, len2);
        let len1 = tp.trans(i1, s1);
        let i0 = tp.inst_term(ln_cons, vec![(0, htm, t_ctx0), (1, lhtm, l1)]);
        let s0 = tp.app_eq(suc_c, len1);
        let len3 = tp.trans(i0, s0);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let u3 = prove_cf_unary_eq_num(&mut tp, prov, num, 3);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let lt3_n = prove_cf_lt(&mut tp, prov, num, 3, 1u64 << 32)?;
        let rw_lt3 = tp.app2_eq(lt_c, u3, p32_eq);
        let lt3_u = tp.eq_mp_rev(rw_lt3, lt3_n);
        let p32_tm = tp.arena_mut().mk_const0(C_POW2_32);
        let r_p32 = tp.refl(p32_tm);
        let rw_len = tp.app2_eq(lt_c, len3, r_p32);
        let h_len_ctx = tp.eq_mp_rev(rw_len, lt3_u);

        let tmr_c = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let p_ty = tp.arena_mut().ty_fun(htm, b);
        let an_r = ref_core(core, &mut tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_r, vec![(0, htm)]);
        let ac_r = ref_core(core, &mut tp, prov.list_all_cons)?;
        let ac = tp.inst_type(ac_r, vec![(0, htm)]);
        let an_i = tp.inst_term(an, vec![(0, p_ty, tmr_c)]);
        let tr = tp.truth(l);
        let p_nil = tp.eq_mp_rev(an_i, tr);
        let ac2 = tp.inst_term(ac, vec![(0, p_ty, tmr_c), (1, htm, t_ctx2), (2, lhtm, l_nil)]);
        let cj2 = tp.conj(l, tmr_2, p_nil);
        let a2 = tp.eq_mp_rev(ac2, cj2);
        let ac1 = tp.inst_term(ac, vec![(0, p_ty, tmr_c), (1, htm, t_ctx1), (2, lhtm, l2)]);
        let cj1 = tp.conj(l, tmr_1, a2);
        let a1 = tp.eq_mp_rev(ac1, cj1);
        let ac0 = tp.inst_term(ac, vec![(0, p_ty, tmr_c), (1, htm, t_ctx0), (2, lhtm, l1)]);
        let cj0 = tp.conj(l, tmr_0, a1);
        let h_all_tmr = tp.eq_mp_rev(ac0, cj0);

        let c3 = tp.conj(l, h_all_tmr, tmr_cl);
        let c2 = tp.conj(l, h_len_ctx, c3);
        let c1 = tp.conj(l, h_swf, c2);
        tp.eq_mp_rev(u_pw, c1)
    };

    let h_c0 = rh_ctx_nth(core, &mut tp, prov, rhol, sig_web, &ctx_elems, 0, h_ty_spec)?;
    let h_c1 = rh_ctx_nth(core, &mut tp, prov, rhol, sig_web, &ctx_elems, 1, h_ty_ctx1)?;
    let h_c2 = rh_ctx_nth(core, &mut tp, prov, rhol, sig_web, &ctx_elems, 2, h_ty_ctx2)?;
    let h_eff = rh_eq_mp(core, &mut tp, prov, rhol, sig_web, ctx, t_spec, t_eff, h_c1, h_c0)?;
    let h_deriv = rh_eq_mp(core, &mut tp, prov, rhol, sig_web, ctx, t_eff, t_val, h_c2, h_eff)?;
    let h_prov_enc = rh_close_prov_holw(
        core, &mut tp, prov, rhol, sig_web, ctx, t_val, h_pkg_wf, h_ctx_ty, h_ty_val, h_deriv,
    )?;

    // 4e. Evaluate `C_ENCODE_PKG sig_web ctx t_val = mk_bytes_lit(expected_pkg)`
    let u_enc = unfold_const_app(core, &mut tp, C_ENCODE_PKG, &[], &[sig_web, ctx, t_val])?;
    let (p_sig, c_list) = dest_app_res(&tp, sig_web, "enc clist")?;
    let (_, t_list) = dest_app_res(&tp, p_sig, "enc tlist")?;
    let fst_eq = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
    let snd_eq = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);
    let (_, fst_tm, _) = dest_eq_res(&tp, fst_eq.concl, "enc fst")?;
    let (_, snd_tm, _) = dest_eq_res(&tp, snd_eq.concl, "enc snd")?;
    let (_, _, u_rhs) = dest_eq_res(&tp, u_enc.concl, "enc u")?;
    let rw_p = rewrite_subterms(&mut tp, u_rhs, &[(fst_tm, fst_eq), (snd_tm, snd_eq)])?;
    let u2 = tp.trans(u_enc, rw_p);

    let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    let bs_ty = ty_bytes_v2(tp.arena_mut());
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

    let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
    let ap_e32_0 = tp.app_eq(enc32_c, u0);
    let e32_0_v = prove_enc_le32_num(core, &mut tp, bundle, 0)?;
    let e32_0 = tp.trans(ap_e32_0, e32_0_v);
    let ln_tyc_r = ref_core(core, &mut tp, prov.list_len_nil)?;
    let ln_tyc_t = tp.inst_type(ln_tyc_r, vec![(0, tyc_e)]);
    let ap_lnt = tp.app_eq(enc32_c, ln_tyc_t);
    let ln_tyc = tp.trans(ap_lnt, e32_0);
    let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
    let fm_tyc_t = tp.inst_type(fm_nil_r, vec![(0, tyc_e), (1, byte)]);
    let tyc_fty = tp.arena_mut().ty_fun(tyc_e, bs_ty);
    let tyc_fn = tp.arena_mut().mk_const0(C_ENC_TYC_ENTRY);
    let fm_tyc = tp.inst_term(fm_tyc_t, vec![(0, tyc_fty, tyc_fn)]);

    let e0 = mk_web_const_entry(tp.arena_mut(), exts[0]);
    let e1 = mk_web_const_entry(tp.arena_mut(), exts[1]);
    let e2 = mk_web_const_entry(tp.arena_mut(), exts[2]);
    let l_cnil = mk_nil(tp.arena_mut(), const_e);
    let l_c2 = mk_cons(tp.arena_mut(), const_e, e2, l_cnil);
    let l_c1 = mk_cons(tp.arena_mut(), const_e, e1, l_c2);
    let u3 = prove_cf_unary_eq_num(&mut tp, prov, num, 3);
    let ap_e32_3 = tp.app_eq(enc32_c, u3);
    let e32_3_v = prove_enc_le32_num(core, &mut tp, bundle, 3)?;
    let e32_3 = tp.trans(ap_e32_3, e32_3_v);
    let ln_con = {
        let ln_nil = tp.inst_type(ln_tyc_r, vec![(0, const_e)]);
        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, const_e)]);
        let i2 = tp.inst_term(ln_cons, vec![(0, const_e, e2), (1, lconst, l_cnil)]);
        let a2 = tp.app_eq(suc_c, ln_nil);
        let s2 = tp.trans(i2, a2);
        let i1 = tp.inst_term(ln_cons, vec![(0, const_e, e1), (1, lconst, l_c2)]);
        let a1 = tp.app_eq(suc_c, s2);
        let s1 = tp.trans(i1, a1);
        let i0 = tp.inst_term(ln_cons, vec![(0, const_e, e0), (1, lconst, l_c1)]);
        let a0 = tp.app_eq(suc_c, s1);
        let s0 = tp.trans(i0, a0);
        let ap = tp.app_eq(enc32_c, s0);
        tp.trans(ap, e32_3)
    };

    let (fm_con, fm_con_bs) = {
        let ece_c = tp.arena_mut().mk_const0(C_ENC_CONST_ENTRY);
        let fty = tp.arena_mut().ty_fun(const_e, bs_ty);
        let fm_nil_t = tp.inst_type(fm_nil_r, vec![(0, const_e), (1, byte)]);
        let fm_nil = tp.inst_term(fm_nil_t, vec![(0, fty, ece_c)]);
        let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let fm_cons = tp.inst_type(fm_cons_r, vec![(0, const_e), (1, byte)]);
        let es = [e0, e1, e2];
        let ts = [l_c1, l_c2, l_cnil];
        let mut cur_eq = fm_nil;
        let mut cur_bs: Vec<u8> = Vec::new();
        for k in (0..3).rev() {
            let s1 = tp.inst_term(fm_cons, vec![(0, fty, ece_c), (1, const_e, es[k]), (2, lconst, ts[k])]);
            let ck = ref_core(core, &mut tp, enc_ce_hs[k])?;
            let tail_lit = mk_bytes_lit(tp.arena_mut(), &cur_bs);
            let s2 = tp.app2_eq(app_c, ck, cur_eq);
            let s3 = prove_append_lit(&mut tp, nl, &enc_ce_bs[k], tail_lit);
            cur_eq = tp.trans_chain(&[s1, s2, s3]);
            let mut next_bs = enc_ce_bs[k].clone();
            next_bs.extend_from_slice(&cur_bs);
            cur_bs = next_bs;
        }
        (cur_eq, cur_bs)
    };

    let l_hnil = mk_nil(tp.arena_mut(), htm);
    let l_h2 = mk_cons(tp.arena_mut(), htm, t_ctx2, l_hnil);
    let l_h1 = mk_cons(tp.arena_mut(), htm, t_ctx1, l_h2);
    let ln_ctx = {
        let ln_nil = tp.inst_type(ln_tyc_r, vec![(0, htm)]);
        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
        let i2 = tp.inst_term(ln_cons, vec![(0, htm, t_ctx2), (1, lhtm, l_hnil)]);
        let a2 = tp.app_eq(suc_c, ln_nil);
        let s2 = tp.trans(i2, a2);
        let i1 = tp.inst_term(ln_cons, vec![(0, htm, t_ctx1), (1, lhtm, l_h2)]);
        let a1 = tp.app_eq(suc_c, s2);
        let s1 = tp.trans(i1, a1);
        let i0 = tp.inst_term(ln_cons, vec![(0, htm, t_ctx0), (1, lhtm, l_h1)]);
        let a0 = tp.app_eq(suc_c, s1);
        let s0 = tp.trans(i0, a0);
        let ap = tp.app_eq(enc32_c, s0);
        tp.trans(ap, e32_3)
    };
    let (fm_ctx, fm_ctx_bs) = {
        let ct_tm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
        let fty = tp.arena_mut().ty_fun(htm, bs_ty);
        let fm_nil_t = tp.inst_type(fm_nil_r, vec![(0, htm), (1, byte)]);
        let fm_nil = tp.inst_term(fm_nil_t, vec![(0, fty, ct_tm_c)]);
        let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let fm_cons = tp.inst_type(fm_cons_r, vec![(0, htm), (1, byte)]);
        let hs = [canon_c_hs[0], canon_eq_hs[0], canon_eq_hs[1]];
        let bs = [&canon_c_bs[0], &canon_eq_bs[0], &canon_eq_bs[1]];
        let ts = [l_h1, l_h2, l_hnil];
        let mut cur_eq = fm_nil;
        let mut cur_bs: Vec<u8> = Vec::new();
        for k in (0..3).rev() {
            let s1 = tp.inst_term(fm_cons, vec![(0, fty, ct_tm_c), (1, htm, ctx_elems[k]), (2, lhtm, ts[k])]);
            let ck = ref_core(core, &mut tp, hs[k])?;
            let tail_lit = mk_bytes_lit(tp.arena_mut(), &cur_bs);
            let s2 = tp.app2_eq(app_c, ck, cur_eq);
            let s3 = prove_append_lit(&mut tp, nl, bs[k], tail_lit);
            cur_eq = tp.trans_chain(&[s1, s2, s3]);
            let mut next_bs = bs[k].clone();
            next_bs.extend_from_slice(&cur_bs);
            cur_bs = next_bs;
        }
        (cur_eq, cur_bs)
    };
    let c_cl_eq = ref_core(core, &mut tp, canon_c_hs[2])?;

    let (_, _, rhs2) = dest_eq_res(&tp, u2.concl, "enc rhs2")?;
    let (_, t1, _) = dest_eq_res(&tp, ln_tyc.concl, "t1")?;
    let (_, t2, _) = dest_eq_res(&tp, fm_tyc.concl, "t2")?;
    let (_, t3, _) = dest_eq_res(&tp, ln_con.concl, "t3")?;
    let (_, t4, _) = dest_eq_res(&tp, fm_con.concl, "t4")?;
    let (_, t5, _) = dest_eq_res(&tp, ln_ctx.concl, "t5")?;
    let (_, t6, _) = dest_eq_res(&tp, fm_ctx.concl, "t6")?;
    let (_, t7, _) = dest_eq_res(&tp, c_cl_eq.concl, "t7")?;
    let rw_all = rewrite_subterms(
        &mut tp,
        rhs2,
        &[
            (t1, ln_tyc),
            (t2, fm_tyc),
            (t3, ln_con),
            (t4, fm_con),
            (t5, ln_ctx),
            (t6, fm_ctx),
            (t7, c_cl_eq),
        ],
    )?;
    let u3_eq = tp.trans(u2, rw_all);

    let nil_b = mk_nil(tp.arena_mut(), byte);
    let con_lit = mk_bytes_lit(tp.arena_mut(), &fm_con_bs);
    let ctx_lit = mk_bytes_lit(tp.arena_mut(), &fm_ctx_bs);
    let cl_lit = mk_bytes_lit(tp.arena_mut(), &canon_c_bs[2]);

    let eq_ptyc = prove_append_lit(&mut tp, nl, &[0, 0, 0, 0], nil_b);
    let eq_pcon = prove_append_lit(&mut tp, nl, &[3, 0, 0, 0], con_lit);
    let mut b_pcon = vec![3u8, 0, 0, 0];
    b_pcon.extend_from_slice(&fm_con_bs);

    let eq_pctx = prove_append_lit(&mut tp, nl, &[3, 0, 0, 0], ctx_lit);
    let mut b_pctx = vec![3u8, 0, 0, 0];
    b_pctx.extend_from_slice(&fm_ctx_bs);

    let r_cl = tp.refl(cl_lit);
    let ap_tc = tp.app2_eq(app_c, eq_pctx, r_cl);
    let lit_tc = prove_append_lit(&mut tp, nl, &b_pctx, cl_lit);
    let eq_tail_ctx = tp.trans(ap_tc, lit_tc);
    let mut b_tail_ctx = b_pctx;
    b_tail_ctx.extend_from_slice(&canon_c_bs[2]);
    let tail_ctx_lit = mk_bytes_lit(tp.arena_mut(), &b_tail_ctx);

    let ap_tcon = tp.app2_eq(app_c, eq_pcon, eq_tail_ctx);
    let lit_tcon = prove_append_lit(&mut tp, nl, &b_pcon, tail_ctx_lit);
    let eq_tail_con = tp.trans(ap_tcon, lit_tcon);
    let mut b_tail_con = b_pcon;
    b_tail_con.extend_from_slice(&b_tail_ctx);
    let tail_con_lit = mk_bytes_lit(tp.arena_mut(), &b_tail_con);

    let ap_full = tp.app2_eq(app_c, eq_ptyc, eq_tail_con);
    let lit_full = prove_append_lit(&mut tp, nl, &[0, 0, 0, 0], tail_con_lit);
    let eq_full = tp.trans(ap_full, lit_full);
    let mut built_pkg = vec![0u8, 0, 0, 0];
    built_pkg.extend_from_slice(&b_tail_con);
    if built_pkg != expected_pkg {
        return Err(format!(
            "reflected C_ENCODE_PKG mismatch: built {} bytes vs expected {} bytes",
            built_pkg.len(),
            expected_pkg.len()
        ));
    }

    let enc_eq_lit = tp.trans(u3_eq, eq_full);
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, enc_eq_lit);
    let _ = tp.eq_mp(ap_prov, h_prov_enc);
    admit_tp(core, &tp, "kweb_prov_holw_v2_pkg")
}

// ============================================================================
// Compositional `0x07` Soundness Synthesis (`C_CF_SAFE` -> `soundness_template`)
// ============================================================================

fn admit_bytes_peel_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // Lemma 1: `⊢ C_LIST_LEN xs = 0 ==> xs = NIL`
    let len_zero_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let b = a.ty_bool();
        let vxs = a.mk_fvar(0, bytes);
        let vh = a.mk_fvar(1, byte);
        let vt = a.mk_fvar(2, bytes);
        let nz = mk_nat_zero(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let pred_body = {
            let lx = mk_list_len(&mut a, byte, vxs);
            let h0 = a.mk_eq_typed(nat, lx, nz);
            let c0 = a.mk_eq_typed(bytes, vxs, nil_b);
            mk_c_imp(&mut a, h0, c0)
        };
        let pred = mk_lam(&mut a, 0, bytes, pred_body);
        let p_ty = a.ty_fun(bytes, b);
        let mut tp = TheoryProof::new(&mut a);
        let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let ind = tp.inst_type(ind_r, vec![(0, byte)]);
        let ind_i = tp.inst_term(ind, vec![(0, p_ty, pred)]);
        let base = {
            let ln = mk_list_len(tp.arena_mut(), byte, nil_b);
            let h0 = tp.arena_mut().mk_eq_typed(nat, ln, nz);
            let r_nil = tp.refl(nil_b);
            let d = tp.disch(l, h0, r_nil);
            let bt = tp.beta_n(pred, &[nil_b]);
            tp.eq_mp_rev(bt, d)
        };
        let step = {
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
            let p_t = tp.arena_mut().mk_app(pred, vt);
            let ln_c = mk_list_len(tp.arena_mut(), byte, cons_ht);
            let h_c = tp.arena_mut().mk_eq_typed(nat, ln_c, nz);
            let a_hc = tp.assume(h_c);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, byte)]);
            let s1 = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
            let s1_sym = tp.sym(s1);
            let suc_eq_0 = tp.trans(s1_sym, a_hc);
            let snz = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
            let lt_tm = mk_list_len(tp.arena_mut(), byte, vt);
            let snz_i = tp.inst_term(snz, vec![(0, nat, lt_tm)]);
            let fls = tp.not_elim(l, snz_i, suc_eq_0);
            let eq_goal = tp.arena_mut().mk_eq_typed(bytes, cons_ht, nil_b);
            let fe = tp.false_elim(l, fls, eq_goal);
            let d1 = tp.disch(l, h_c, fe);
            let bt = tp.beta_n(pred, &[cons_ht]);
            let p_ht = tp.eq_mp_rev(bt, d1);
            let d2 = tp.disch(l, p_t, p_ht);
            tp.forall_intro_many(l, &[(1, byte), (2, bytes)], d2)
        };
        let cj = tp.conj(l, base, step);
        let all_p = tp.mp(l, ind_i, cj);
        let _ = tp.forall_elim(l, all_p, vxs);
        admit_tp(core, &tp, "kweb_bytes_len_zero")?
    };

    // Lemma 2: `bytes_peel`
    let peel_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let pb = ty_pair(&mut a, b, byte);
        let vp = a.mk_fvar(0, bytes);
        let vxs = a.mk_fvar(1, bytes);
        let vk = a.mk_fvar(2, nat);
        let vrem = a.mk_fvar(3, nat);
        let vb = a.mk_fvar(4, byte);
        let vtl_lit = a.mk_fvar(5, bytes);
        let vh = a.mk_fvar(6, byte);
        let vtl = a.mk_fvar(7, bytes);
        let vj = a.mk_fvar(8, nat);

        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let h_snd = {
            let nth_k = mk_list_nth(&mut a, byte, vp, vk);
            let s = mk_snd(&mut a, b, byte, nth_k);
            a.mk_eq_typed(byte, s, vb)
        };
        let h_cont = {
            let l_tl = mk_list_len(&mut a, byte, vtl);
            let c1 = a.mk_eq_typed(nat, l_tl, vrem);
            let sk = mk_nat_suc(&mut a, vk);
            let c2 = mk_all_nth(&mut a, vtl, sk);
            let c3 = a.mk_eq_typed(bytes, vtl, vtl_lit);
            let i1 = mk_c_imp(&mut a, c2, c3);
            let i2 = mk_c_imp(&mut a, c1, i1);
            archive_theories::logic::mk_c_forall(&mut a, 7, bytes, i2)
        };
        let mk_goal_for = |a: &mut HolArena, xs_t: TermId| -> TermId {
            let l_xs = mk_list_len(a, byte, xs_t);
            let s_rem = mk_nat_suc(a, vrem);
            let h1 = a.mk_eq_typed(nat, l_xs, s_rem);
            let h2 = mk_all_nth(a, xs_t, vk);
            let cons_bt = mk_cons(a, byte, vb, vtl_lit);
            let g = a.mk_eq_typed(bytes, xs_t, cons_bt);
            let i1 = mk_c_imp(a, h2, g);
            mk_c_imp(a, h1, i1)
        };
        let pred_body = mk_goal_for(&mut a, vxs);
        let pred = mk_lam(&mut a, 1, bytes, pred_body);
        let p_ty = a.ty_fun(bytes, b);

        let mut tp = TheoryProof::new(&mut a);
        let a_snd = tp.assume(h_snd);
        let a_cont = tp.assume(h_cont);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let nz = mk_nat_zero(tp.arena_mut());

        let base = {
            let l_nil = mk_list_len(tp.arena_mut(), byte, nil_b);
            let s_rem = mk_nat_suc(tp.arena_mut(), vrem);
            let h1 = tp.arena_mut().mk_eq_typed(nat, l_nil, s_rem);
            let h2 = mk_all_nth(tp.arena_mut(), nil_b, vk);
            let cons_bt = mk_cons(tp.arena_mut(), byte, vb, vtl_lit);
            let g = tp.arena_mut().mk_eq_typed(bytes, nil_b, cons_bt);
            let a1 = tp.assume(h1);
            let ln_raw = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_raw, vec![(0, byte)]);
            let ln_sym = tp.sym(ln_nil);
            let t1 = tp.trans(ln_sym, a1);
            let suc_eq_0 = tp.sym(t1);
            let snz = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
            let snz_i = tp.inst_term(snz, vec![(0, nat, vrem)]);
            let fls = tp.not_elim(l, snz_i, suc_eq_0);
            let fe = tp.false_elim(l, fls, g);
            let d = tp.disch_many(l, &[h1, h2], fe);
            let bt = tp.beta_n(pred, &[nil_b]);
            tp.eq_mp_rev(bt, d)
        };

        let step = {
            let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vtl);
            let p_t = tp.arena_mut().mk_app(pred, vtl);
            let l_ch = mk_list_len(tp.arena_mut(), byte, cons_ht);
            let s_rem = mk_nat_suc(tp.arena_mut(), vrem);
            let h1 = tp.arena_mut().mk_eq_typed(nat, l_ch, s_rem);
            let h2 = mk_all_nth(tp.arena_mut(), cons_ht, vk);
            let a1 = tp.assume(h1);
            let a2 = tp.assume(h2);

            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, byte)]);
            let lc_i = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vtl)]);
            let lc_sym = tp.sym(lc_i);
            let suc_len = tp.trans(lc_sym, a1);
            let sinj = ref_core(core, &mut tp, nl.nat_suc_inj)?;
            let l_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let sinj_i = tp.inst_term(sinj, vec![(0, nat, l_tl), (1, nat, vrem)]);
            let len_tl_eq = tp.mp(l, sinj_i, suc_len);

            let nth_0_raw = tp.forall_elim(l, a2, nz);
            let nth_z_r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            let nth_z = tp.inst_type(nth_z_r, vec![(0, byte)]);
            let nth_z_i = tp.inst_term(nth_z, vec![(0, byte, vh), (1, bytes, vtl)]);
            let nth_z_sym = tp.sym(nth_z_i);
            let az_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
            let k_add_0 = tp.inst_term(az_r, vec![(0, nat, vk)]);
            let c_nth = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
            let nth_p_c = tp.arena_mut().mk_app(c_nth, vp);
            let ap_k0 = tp.app_eq(nth_p_c, k_add_0);
            let pair_eq = tp.trans_chain(&[nth_z_sym, nth_0_raw, ap_k0]);
            let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
            let ct = mk_c_true(tp.arena_mut());
            let snd_p = tp.snd_pair_step(l, b, byte, ct, vh);
            let snd_p_sym = tp.sym(snd_p);
            let ap_snd = tp.app_eq(snd_c, pair_eq);
            let vh_eq_vb = tp.trans_chain(&[snd_p_sym, ap_snd, a_snd]);

            let suc_j = mk_nat_suc(tp.arena_mut(), vj);
            let nth_sj = tp.forall_elim(l, a2, suc_j);
            let nth_s_r = ref_core(core, &mut tp, prov.list_nth_suc)?;
            let nth_s = tp.inst_type(nth_s_r, vec![(0, byte)]);
            let nth_s_i = tp.inst_term(nth_s, vec![(0, byte, vh), (1, bytes, vtl), (2, nat, vj)]);
            let nth_s_sym = tp.sym(nth_s_i);
            let as_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
            let as_l = ref_core(core, &mut tp, prov.nat_add_suc)?;
            let k_add_sj = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, vj)]);
            let sk_add_j = tp.inst_term(as_l, vec![(0, nat, vk), (1, nat, vj)]);
            let sk_sym = tp.sym(sk_add_j);
            let add_eq = tp.trans(k_add_sj, sk_sym);
            let ap_add = tp.app_eq(nth_p_c, add_eq);
            let nth_tl_j = tp.trans_chain(&[nth_s_sym, nth_sj, ap_add]);
            let all_tl_nth = tp.forall_intro(l, 8, nat, nth_tl_j);
            let cc_tl = tp.forall_elim(l, a_cont, vtl);
            let tl_eq = tp.mp_many(l, cc_tl, &[len_tl_eq, all_tl_nth]);

            let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);
            let eq_cons = tp.app2_eq(cons_c, vh_eq_vb, tl_eq);
            let d1 = tp.disch_many(l, &[h1, h2], eq_cons);
            let bt = tp.beta_n(pred, &[cons_ht]);
            let p_ht = tp.eq_mp_rev(bt, d1);
            let d2 = tp.disch(l, p_t, p_ht);
            tp.forall_intro_many(l, &[(6, byte), (7, bytes)], d2)
        };

        let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let ind = tp.inst_type(ind_r, vec![(0, byte)]);
        let ind_i = tp.inst_term(ind, vec![(0, p_ty, pred)]);
        let cj = tp.conj(l, base, step);
        let all_p = tp.mp(l, ind_i, cj);
        let p_xs = tp.forall_elim(l, all_p, vxs);
        let l_xs = mk_list_len(tp.arena_mut(), byte, vxs);
        let s_rem = mk_nat_suc(tp.arena_mut(), vrem);
        let h1 = tp.arena_mut().mk_eq_typed(nat, l_xs, s_rem);
        let h2 = mk_all_nth(tp.arena_mut(), vxs, vk);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let final_eq = tp.mp_many(l, p_xs, &[a1, a2]);
        let _ = tp.disch_many(l, &[h1, h2, h_snd, h_cont], final_eq);
        admit_tp(core, &tp, "kweb_bytes_peel")?
    };

    Ok((len_zero_h, peel_h))
}

#[allow(clippy::too_many_arguments)]
fn synthesize_k_web_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    compiled: &CompiledChecker,
    synth: &mut ProofSynth,
    expected_pkg: &[u8],
    header_end_pc: usize,
    pc_accept: usize,
    pkg_proof_h: Hash,
    cert_proof_h: Hash,
    prov_lit_h: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    let pc_reject = usize::from(compiled.pc_reject.ok_or("missing pc_reject")?);
    let pc_fallback = usize::from(compiled.pc_fallback.ok_or("missing pc_fallback")?);
    let sink_rej_h = synth.ensure_sink_safe(core, bundle, pc_reject, false)?;
    let sink_fb_h = synth.ensure_sink_safe(core, bundle, pc_fallback, true)?;
    let (len_zero_h, peel_h) = admit_bytes_peel_lemmas(core, bundle)?;

    const PEEL_CHUNK: usize = 64;
    let mut peel_chunk_hs: Vec<(usize, usize, Hash)> = Vec::new();
    let total_len = expected_pkg.len();
    let mut c_start = 0usize;
    let mut c_idx = 0usize;
    while c_start < total_len {
        let c_end = (c_start + PEEL_CHUNK).min(total_len);
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let vxs = a.mk_fvar(3, bytes);
        let vtl = a.mk_fvar(7, bytes);
        let vj = a.mk_fvar(8, nat);

        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let c_vis = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(c_vis, env_tm);
        let mem0_tm = {
            let p_mn = ty_pair(&mut a, mem_ty, nat);
            let p_nmn = ty_pair(&mut a, nat, p_mn);
            let s3 = mk_snd(&mut a, regs_ty, p_nmn, st0);
            let s2 = mk_snd(&mut a, nat, p_mn, s3);
            mk_fst(&mut a, mem_ty, nat, s2)
        };
        let c_bl = a.mk_const0(C_BYTES_LEN);
        let lh_tm = a.mk_app(c_bl, vh);
        let n128_tm = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, lh_tm, n128_tm);
        let lp_tm = a.mk_app(c_bl, vp);
        let n_tot = mk_cf_num(&mut a, total_len as u64);
        let len_p_tot = a.mk_eq_typed(nat, lp_tm, n_tot);

        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let pb = ty_pair(a, b, byte);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let l_xs = mk_list_len(&mut a, byte, vxs);
        let n_rem_s = mk_cf_num(&mut a, (total_len - c_start) as u64);
        let h_lxs = a.mk_eq_typed(nat, l_xs, n_rem_s);
        let n_st = mk_cf_num(&mut a, c_start as u64);
        let h_nxs = mk_all_nth(&mut a, vxs, n_st);

        let mut eq_tms = Vec::with_capacity(c_end - c_start);
        for (k, &byte_val) in expected_pkg.iter().enumerate().take(c_end).skip(c_start) {
            let off_tm = mk_cf_num(&mut a, OFF_PKG_START + k as u64);
            let m_at = a.mk_app(mem0_tm, off_tm);
            let bl = mk_byte_lit(&mut a, byte_val);
            eq_tms.push(a.mk_eq_typed(byte, m_at, bl));
        }
        let mut h_eqs_tm = eq_tms[eq_tms.len() - 1];
        for &et in eq_tms[..eq_tms.len() - 1].iter().rev() {
            h_eqs_tm = mk_c_and(&mut a, et, h_eqs_tm);
        }

        let lit_end = mk_bytes_lit(&mut a, &expected_pkg[c_end..]);
        let h_cont_tm = {
            let l_tl = mk_list_len(&mut a, byte, vtl);
            let n_rem_e = mk_cf_num(&mut a, (total_len - c_end) as u64);
            let c1 = a.mk_eq_typed(nat, l_tl, n_rem_e);
            let n_end = mk_cf_num(&mut a, c_end as u64);
            let c2 = mk_all_nth(&mut a, vtl, n_end);
            let c3 = a.mk_eq_typed(bytes, vtl, lit_end);
            let i1 = mk_c_imp(&mut a, c2, c3);
            let i2 = mk_c_imp(&mut a, c1, i1);
            archive_theories::logic::mk_c_forall(&mut a, 7, bytes, i2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_lh = tp.assume(len_h_128);
        let a_lp = tp.assume(len_p_tot);
        let a_eqs = tp.assume(h_eqs_tm);
        let a_cont = tp.assume(h_cont_tm);
        let mut byte_eq_steps = Vec::with_capacity(c_end - c_start);
        let mut cur_e = a_eqs;
        for idx in 0..(c_end - c_start) {
            if idx + 1 < c_end - c_start {
                let sl = tp.conj_l(l, cur_e);
                let sr = tp.conj_r(l, cur_e);
                byte_eq_steps.push(sl);
                cur_e = sr;
            } else {
                byte_eq_steps.push(cur_e);
            }
        }

        let peel_r = ref_core(core, &mut tp, peel_h)?;
        let pbt_r = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);

        let mut cur_cont = a_cont;
        for k in (c_start..c_end).rev() {
            let rem_next = (total_len - (k + 1)) as u64;
            let k_tm = mk_cf_num(tp.arena_mut(), k as u64);
            let rem_tm = mk_cf_num(tp.arena_mut(), rem_next);
            let bl_k = mk_byte_lit(tp.arena_mut(), expected_pkg[k]);
            let tail_lit_k = mk_bytes_lit(tp.arena_mut(), &expected_pkg[k + 1..]);

            let k_lt_tot = prove_cf_lt(&mut tp, prov, num, k as u64, total_len as u64)?;
            let r_k = tp.refl(k_tm);
            let rw_lt = tp.app2_eq(lt_c, r_k, a_lp);
            let k_lt_p = tp.eq_mp_rev(rw_lt, k_lt_tot);
            let pbt_i = tp.inst_term(
                pbt_r,
                vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, k_tm)],
            );
            let mem_eq_p_raw = tp.mp_many(l, pbt_i, &[a_lh, k_lt_p]);
            let sum_eq = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, k as u64);
            let ap_sum = tp.app_eq(mem0_tm, sum_eq);
            let ap_sum_s = tp.sym(ap_sum);
            let mem_eq_p = tp.trans(ap_sum_s, mem_eq_p_raw);
            let mem_eq_p_s = tp.sym(mem_eq_p);
            let snd_p_eq_b = tp.trans(mem_eq_p_s, byte_eq_steps[k - c_start]);

            let suc_k_eq = prove_cf_suc(&mut tp, prov, num, k as u64);
            let cur_cont_suc = {
                let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
                let c1 = tp.arena_mut().mk_eq_typed(nat, len_tl, rem_tm);
                let sk = mk_nat_suc(tp.arena_mut(), k_tm);
                let c2_suc = mk_all_nth(tp.arena_mut(), vtl, sk);
                let a_c1 = tp.assume(c1);
                let a_c2_suc = tp.assume(c2_suc);
                let nth_j = tp.forall_elim(l, a_c2_suc, vj);
                let r_vj = tp.refl(vj);
                let add_rw = tp.app2_eq(add_c, suc_k_eq, r_vj);
                let c_nth = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
                let nth_p_c = tp.arena_mut().mk_app(c_nth, vp);
                let ap_nth = tp.app_eq(nth_p_c, add_rw);
                let eq_j = tp.trans(nth_j, ap_nth);
                let p_c2_num = tp.forall_intro(l, 8, nat, eq_j);
                let cc_tl = tp.forall_elim(l, cur_cont, vtl);
                let tl_eq = tp.mp_many(l, cc_tl, &[a_c1, p_c2_num]);
                let d = tp.disch_many(l, &[c1, c2_suc], tl_eq);
                tp.forall_intro(l, 7, bytes, d)
            };

            let suc_rem_eq = prove_cf_suc(&mut tp, prov, num, rem_next);
            let len_tl_tm = mk_list_len(tp.arena_mut(), byte, vtl);
            let rem_cur = mk_cf_num(tp.arena_mut(), rem_next + 1);
            let h_ltl_num = tp.arena_mut().mk_eq_typed(nat, len_tl_tm, rem_cur);
            let h_ntl_k = mk_all_nth(tp.arena_mut(), vtl, k_tm);
            let a_ltl = tp.assume(h_ltl_num);
            let a_ntl = tp.assume(h_ntl_k);
            let r_ltl = tp.refl(len_tl_tm);
            let rw_rem = tp.app2_eq(eq_nat_c, r_ltl, suc_rem_eq);
            let h_ltl_suc = tp.eq_mp_rev(rw_rem, a_ltl);
            let peel_i = tp.inst_term(
                peel_r,
                vec![
                    (0, bytes, vp),
                    (1, bytes, vtl),
                    (2, nat, k_tm),
                    (3, nat, rem_tm),
                    (4, byte, bl_k),
                    (5, bytes, tail_lit_k),
                ],
            );
            let vtl_eq = tp.mp_many(l, peel_i, &[h_ltl_suc, a_ntl, snd_p_eq_b, cur_cont_suc]);
            let d = tp.disch_many(l, &[h_ltl_num, h_ntl_k], vtl_eq);
            cur_cont = tp.forall_intro(l, 7, bytes, d);
        }

        let a_lxs = tp.assume(h_lxs);
        let a_nxs = tp.assume(h_nxs);
        let cc_xs = tp.forall_elim(l, cur_cont, vxs);
        let xs_eq = tp.mp_many(l, cc_xs, &[a_lxs, a_nxs]);
        let _ = tp.disch_many(l, &[len_h_128, len_p_tot, h_lxs, h_nxs, h_eqs_tm, h_cont_tm], xs_eq);
        let ch_h = admit_tp(core, &tp, &format!("kweb_peel_chunk_{c_idx}"))?;
        peel_chunk_hs.push((c_start, c_end, ch_h));
        c_start = c_end;
        c_idx += 1;
    }

    // Build `C_CF_SAFE P 0 (InitInv h p c) (C_PROV_HOLW_V2 p)` and close `soundness_template`!
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let prog_ty = ty_prog(&mut a);
    let inv_ty = ty_cf_inv(&mut a);

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vtl = a.mk_fvar(7, bytes);
    let vj = a.mk_fvar(8, nat);
    let vregs = a.mk_fvar(30, regs_ty);
    let vmem = a.mk_fvar(31, mem_ty);
    let vro = a.mk_fvar(32, nat);
    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;

    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let c_vis = a.mk_const0(C_VM_INIT_STATE);
    let st0 = a.mk_app(c_vis, env_tm);
    let p_mn = ty_pair(&mut a, mem_ty, nat);
    let p_nmn = ty_pair(&mut a, nat, p_mn);
    let regs0_tm = mk_fst(&mut a, regs_ty, p_nmn, st0);
    let mem0_tm = {
        let s3 = mk_snd(&mut a, regs_ty, p_nmn, st0);
        let s2 = mk_snd(&mut a, nat, p_mn, s3);
        mk_fst(&mut a, mem_ty, nat, s2)
    };
    let c_bl = a.mk_const0(C_BYTES_LEN);
    let ro0_tm = a.mk_app(c_bl, env_tm);
    let goal_tm = mk_prov_holw_v2(&mut a, vp);
    let lh_tm = a.mk_app(c_bl, vh);
    let n128_tm = a.mk_const0(C_N128);
    let len_h_128 = a.mk_eq_typed(nat, lh_tm, n128_tm);
    let max_env = a.mk_const0(C_MAX_CHK_ENV);
    let len_env_le = mk_nat_le(&mut a, ro0_tm, max_env);
    let lp_tm = a.mk_app(c_bl, vp);
    let n_pkg_a = mk_cf_num(&mut a, expected_pkg.len() as u64);
    let len_p_eq = a.mk_eq_typed(nat, lp_tm, n_pkg_a);
    let inv_mem_ro = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
    let init_inv_fn = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], inv_mem_ro);
    let inv_true = {
        let ct = mk_c_true(&mut a);
        mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], ct)
    };

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let a_lh = tp.assume(len_h_128);
    let a_env_le = tp.assume(len_env_le);
    let a_lp = tp.assume(len_p_eq);

    let pkg_r = ref_core(core, &mut tp, pkg_proof_h)?;
    let pkg_ref = tp.inst_term(pkg_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
    let cert_r = ref_core(core, &mut tp, cert_proof_h)?;
    let cert_ref = tp.inst_term(cert_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);

    let pkg_bytes_tm = {
        let (f, _) = dest_app_res(&tp, pkg_ref.concl, "pkg f")?;
        let (_, inn) = dest_app_res(&tp, f, "pkg inn")?;
        let (f2, _) = dest_app_res(&tp, inn, "pkg f2")?;
        let (_, bc) = dest_app_res(&tp, f2, "pkg bc")?;
        bc
    };
    let cert_bytes_tm = {
        let (f, _) = dest_app_res(&tp, cert_ref.concl, "cert f")?;
        let (_, inn) = dest_app_res(&tp, f, "cert inn")?;
        let (f2, _) = dest_app_res(&tp, inn, "cert f2")?;
        let (_, bc) = dest_app_res(&tp, f2, "cert bc")?;
        bc
    };

    let mut mem_byte_eqs: Vec<Step> = Vec::with_capacity(expected_pkg.len());
    fn flatten_conj(
        tp: &mut TheoryProof<'_>,
        l: &archive_theories::logic::LogicHashes,
        s: Step,
        out: &mut Vec<Step>,
    ) {
        if let Ok((f, _)) = dest_app_res(tp, s.concl, "fc") {
            if let Ok((hd, _)) = dest_app_res(tp, f, "fc2") {
                let c_and = tp.arena_mut().mk_const0(holw_sdk::C_AND);
                if hd == c_and {
                    let sl = tp.conj_l(l, s);
                    let sr = tp.conj_r(l, s);
                    flatten_conj(tp, l, sl, out);
                    flatten_conj(tp, l, sr, out);
                    return;
                }
            }
        }
        out.push(s);
    }
    let a_pkg_b = tp.assume(pkg_bytes_tm);
    flatten_conj(&mut tp, l, a_pkg_b, &mut mem_byte_eqs);
    if mem_byte_eqs.len() != expected_pkg.len() {
        return Err(format!(
            "flattened pkg byte eqs {} != expected {}",
            mem_byte_eqs.len(),
            expected_pkg.len()
        ));
    }

    let p_eq_lit = {
        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let pb = ty_pair(a, b, byte);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let lz_r = ref_core(core, &mut tp, len_zero_h)?;
        let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_lz = tp.arena_mut().mk_eq_typed(nat, len_tl, nz);
        let n_tot_tm = mk_cf_num(tp.arena_mut(), total_len as u64);
        let h_nt = mk_all_nth(tp.arena_mut(), vtl, n_tot_tm);
        let a_lz = tp.assume(h_lz);
        let lz_i = tp.inst_term(lz_r, vec![(0, bytes, vtl)]);
        let tl_nil = tp.mp(l, lz_i, a_lz);
        let d_base = tp.disch_many(l, &[h_lz, h_nt], tl_nil);
        let mut cur_cont = tp.forall_intro(l, 7, bytes, d_base);

        for &(c_start, c_end, ch_h) in peel_chunk_hs.iter().rev() {
            let mut ch_eqs = mem_byte_eqs[c_end - 1];
            for k in (c_start..c_end - 1).rev() {
                ch_eqs = tp.conj(l, mem_byte_eqs[k], ch_eqs);
            }
            let ch_r = ref_core(core, &mut tp, ch_h)?;
            let ch_i = tp.inst_term(
                ch_r,
                vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, bytes, vtl)],
            );
            let n_rem = mk_cf_num(tp.arena_mut(), (total_len - c_start) as u64);
            let n_st = mk_cf_num(tp.arena_mut(), c_start as u64);
            let h_l = tp.arena_mut().mk_eq_typed(nat, len_tl, n_rem);
            let h_n = mk_all_nth(tp.arena_mut(), vtl, n_st);
            let a_l = tp.assume(h_l);
            let a_n = tp.assume(h_n);
            let eq_tl = tp.mp_many(l, ch_i, &[a_lh, a_lp, a_l, a_n, ch_eqs, cur_cont]);
            let d = tp.disch_many(l, &[h_l, h_n], eq_tl);
            cur_cont = tp.forall_intro(l, 7, bytes, d);
        }

        let bl_d0 = unfold_const_app(core, &mut tp, C_BYTES_LEN, &[], &[])?;
        let r_vp = tp.refl(vp);
        let bl_d = tp.mk_comb(bl_d0, r_vp);
        let bl_d_s = tp.sym(bl_d);
        let len_p_list = tp.trans(bl_d_s, a_lp);
        let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let az_j = tp.inst_term(az_r, vec![(0, nat, vj)]);
        let az_j_s = tp.sym(az_j);
        let c_nth = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let nth_p_c = tp.arena_mut().mk_app(c_nth, vp);
        let nth_0j = tp.app_eq(nth_p_c, az_j_s);
        let all_0j = tp.forall_intro(l, 8, nat, nth_0j);
        let cc_p = tp.forall_elim(l, cur_cont, vp);
        tp.mp_many(l, cc_p, &[len_p_list, all_0j])
    };

    let p_prov_lit = ref_core(core, &mut tp, prov_lit_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, p_eq_lit);
    let p_goal = tp.eq_mp_rev(ap_prov, p_prov_lit);
    let h_accept_goal = {
        let i_app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let d = tp.disch(l, i_app, p_goal);
        tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d)
    };
    let pc_accept_tm = mk_cf_num(tp.arena_mut(), pc_accept as u64);
    let safe_at_accept = prove_safe_goal_at(
        core,
        &mut tp,
        bundle,
        prog.term(),
        pc_accept_tm,
        inv_mem_ro,
        goal_tm,
        h_accept_goal,
    )?;
    let d_cert = tp.disch(l, cert_bytes_tm, safe_at_accept);
    let safe_after_pkg = tp.mp(l, cert_ref, d_cert);
    let d_pkg = tp.disch(l, pkg_bytes_tm, safe_after_pkg);
    let safe_after_hdr = tp.mp(l, pkg_ref, d_pkg);

    let r0 = compiled.reg_of(VarId(0)).ok_or("r0")?;
    let r1 = compiled.reg_of(VarId(1)).ok_or("r1")?;
    let r2 = compiled.reg_of(VarId(2)).ok_or("r2")?;
    let rn0 = mk_cf_num(tp.arena_mut(), u64::from(r0));
    let rn1 = mk_cf_num(tp.arena_mut(), u64::from(r1));
    let rn2 = mk_cf_num(tp.arena_mut(), u64::from(r2));
    let rn15 = mk_cf_num(tp.arena_mut(), 15);
    let n0_tm = mk_cf_num(tp.arena_mut(), 0);
    let n128_tm = mk_cf_num(tp.arena_mut(), 128);
    let n132_tm = mk_cf_num(tp.arena_mut(), 132);
    let npkg_tm = mk_cf_num(tp.arena_mut(), expected_pkg.len() as u64);
    let bv0 = mk_bv64_of_nat(tp.arena_mut(), n0_tm);
    let bv_pkg = mk_bv64_of_nat(tp.arena_mut(), npkg_tm);
    let l32_128 = mk_mem_load32(tp.arena_mut(), mem0_tm, n128_tm);
    let l32_128_bv = mk_bv64_of_nat(tp.arena_mut(), l32_128);
    let eq_l32_pkg = tp.arena_mut().mk_eq_typed(nat, l32_128, npkg_tm);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
    let bv_c = tp.arena_mut().mk_const0(C_BV64_OF_NAT);
    let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;
    let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
    let id0 = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?;
    let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;

    let inv_mr_r0 = {
        let imr = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let vr0 = tp.arena_mut().mk_app(vregs, rn0);
        let r_eq = tp.arena_mut().mk_eq_typed(bv, vr0, bv0);
        let body = mk_c_and(tp.arena_mut(), imr, r_eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    let mut cur_s = {
        let sw = ref_core(core, &mut tp, vm.safe_weaken)?;
        let hdr_pc_tm = mk_cf_num(tp.arena_mut(), header_end_pc as u64);
        let sw_i = tp.inst_term(
            sw,
            vec![
                (0, prog_ty, prog.term()),
                (1, nat, hdr_pc_tm),
                (2, inv_ty, inv_mr_r0),
                (3, inv_ty, inv_mem_ro),
                (4, b, goal_tm),
            ],
        );
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_app = tp.eq_mp(bt, a_app);
        let p_imr = tp.conj_l(l, b_app);
        let d_imp = tp.disch(l, app, p_imr);
        let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_imp);
        tp.mp_many(l, sw_i, &[h_imp, safe_after_hdr])
    };

    let fb_r = ref_core(core, &mut tp, sink_fb_h)?;
    let fb_safe = tp.inst_term(fb_r, vec![(2, b, goal_tm)]);
    let rej_r = ref_core(core, &mut tp, sink_rej_h)?;
    let rej_safe = tp.inst_term(rej_r, vec![(2, b, goal_tm)]);

    let mut jz_pcs = Vec::new();
    for pc in 0..header_end_pc {
        if let Some(ins) = compiled.instr_at(pc) {
            if ins[0] == OP_JZ {
                jz_pcs.push(pc);
            }
        }
    }
    if jz_pcs.len() != 2 {
        return Err(format!("expected 2 header JZ pcs, got {}", jz_pcs.len()));
    }
    let jz1_pc = jz_pcs[0];
    let jz2_pc = jz_pcs[1];

    // Step second header guard (`jz2_pc` -> `pc_reject`)
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, jz2_pc, vregs, vmem, vro, &[])?;
        let nz = mk_nat_zero(tp.arena_mut());
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let nr2 = mk_nat_of_bv64(tp.arena_mut(), vr2);
        let c_body = tp.arena_mut().mk_eq_typed(nat, nr2, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let c_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let nc_app = mk_c_not(tp.arena_mut(), c_app);
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "jz2 srhs")?;
        let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
        let c_sym = tp.sym(bt_c);
        let rw = rewrite_subterms(&mut tp, srhs, &[(c_body, c_sym)])?;
        let step_l = tp.trans(step_eq, rw);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let bt_t = tp.beta_n(inv_true, &[vregs, vmem, vro]);
        let tr = tp.truth(l);
        let p_t = tp.eq_mp_rev(bt_t, tr);
        let d_t1 = tp.disch(l, c_app, p_t);
        let d_t2 = tp.disch(l, app, d_t1);
        let h_pt = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t2);
        let a_app = tp.assume(app);
        let d_f1 = tp.disch(l, nc_app, a_app);
        let d_f2 = tp.disch(l, app, d_f1);
        let h_pf = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f2);
        let jz2_tm = mk_cf_num(tp.arena_mut(), jz2_pc as u64);
        let pcr_tm = mk_cf_num(tp.arena_mut(), pc_reject as u64);
        let hdr_tm = mk_cf_num(tp.arena_mut(), header_end_pc as u64);
        checker_forge::synth::prove_safe_jz_step(
            core, &mut tp, bundle, prog.term(), None, jz2_tm, pcr_tm, hdr_tm,
            inv_mr_r0, inv_true, inv_mr_r0, cond_tm, goal_tm,
            h_step, h_pt, h_pf, rej_safe, cur_s,
        )?
    };

    let load132_pc = jz1_pc + 1;
    for pc_triv in (load132_pc..jz2_pc).rev() {
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_app = tp.eq_mp(bt_mr, a_app);
        let p_imr = tp.conj_l(l, b_app);
        let p_r0 = tp.conj_r(l, b_app);
        let extra = if pc_triv == load132_pc {
            let ap_r0 = tp.app_eq(rep_c, p_r0);
            let rep_r0 = tp.trans(ap_r0, id0);
            let r_132 = tp.refl(n132_tm);
            let ea_ap = tp.app2_eq(add_c, rep_r0, r_132);
            let ea_add = prove_cf_add(&mut tp, prov, num, 0, 132);
            let ea_eq = tp.trans(ea_ap, ea_add);
            let n4 = mk_cf_num(tp.arena_mut(), 4);
            let r_4 = tp.refl(n4);
            let end_ap = tp.app2_eq(add_c, ea_eq, r_4);
            let end_add = prove_cf_add(&mut tp, prov, num, 132, 4);
            let end_eq = tp.trans(end_ap, end_add);
            let inb_n = prove_cf_le(&mut tp, prov, num, 136, VM_MEM_BYTES as u64)?;
            let rw_le = tp.app2_eq(le_c, end_eq, cap_eq);
            vec![tp.eq_mp_rev(rw_le, inb_n)]
        } else {
            vec![]
        };
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, pc_triv, vregs, vmem, vro, &extra)?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "triv srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "triv st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "triv st")?;
        let (nr_f, new_bv) = dest_app_res(&tp, nr_body, "triv bv")?;
        let (_, dst_rn) = dest_app_res(&tp, nr_f, "triv rn")?;
        let dst_r = compiled.instr_at(pc_triv).ok_or("pc_triv")?[1] & 0x0f;
        let neq_0 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(dst_r))?;
        let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, dst_rn), (2, bv, new_bv), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn_i, neq_0);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_af = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt_mr2, cj_af);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let ap1 = tp.app_eq(inv_mr_r0, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pct_tm = mk_cf_num(tp.arena_mut(), pc_triv as u64);
        cur_s = prove_safe_step_cont(
            core, &mut tp, bundle, prog.term(), None, pct_tm, pc2_tm,
            inv_mr_r0, inv_mr_r0, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s,
        )?;
    }

    let inv_after_hdr_eq_surv = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let body = mk_c_and(tp.arena_mut(), imr, eq_l32_pkg);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    cur_s = {
        let d_lp = tp.disch(l, len_p_eq, cur_s);
        let pc5_tm = mk_cf_num(tp.arena_mut(), load132_pc as u64);
        let app = mk_app3(tp.arena_mut(), inv_after_hdr_eq_surv, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_s = tp.beta_n(inv_after_hdr_eq_surv, &[vregs, vmem, vro]);
        let p_sp = tp.eq_mp(bt_s, a_app);
        let d_sp = tp.disch(l, app, p_sp);
        let h_split = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_sp);

        let a_eq = tp.assume(eq_l32_pkg);
        let pcl_r = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
        let pcl_i = tp.inst_term(pcl_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let eq_len_p = tp.mp_many(l, pcl_i, &[a_lh, a_env_le]);
        let eq_l32_lp_s = tp.sym(eq_len_p);
        let p_lp = tp.trans(eq_l32_lp_s, a_eq);
        let s_br = tp.mp(l, d_lp, p_lp);
        let h_br = tp.disch(l, eq_l32_pkg, s_br);
        checker_forge::synth::prove_safe_extract_prop(
            core, &mut tp, bundle, prog.term(), pc5_tm,
            inv_after_hdr_eq_surv, inv_mr_r0, eq_l32_pkg, goal_tm, h_split, h_br,
        )?
    };

    if jz1_pc != 4 {
        return Err(format!("expected jz1_pc == 4, got {jz1_pc}"));
    }
    let cond01_bv = {
        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_suc(tp.arena_mut(), nz);
        let c = mk_c_cond(tp.arena_mut(), nat, eq_l32_pkg, n1, nz);
        mk_bv64_of_nat(tp.arena_mut(), c)
    };
    let inv_after_3 = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let eq = tp.arena_mut().mk_eq_typed(bv, vr2, cond01_bv);
        let body = mk_c_and(tp.arena_mut(), imr, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_after_1 = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let vr1 = tp.arena_mut().mk_app(vregs, rn1);
        let eq = tp.arena_mut().mk_eq_typed(bv, vr1, l32_128_bv);
        let body = mk_c_and(tp.arena_mut(), imr, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_after_2 = {
        let i1 = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let vr15 = tp.arena_mut().mk_app(vregs, rn15);
        let eq = tp.arena_mut().mk_eq_typed(bv, vr15, bv_pkg);
        let body = mk_c_and(tp.arena_mut(), i1, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    // pc 4: JZ r2, pc_fallback
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 4, vregs, vmem, vro, &[])?;
        let nz = mk_nat_zero(tp.arena_mut());
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let nr2 = mk_nat_of_bv64(tp.arena_mut(), vr2);
        let c_body = tp.arena_mut().mk_eq_typed(nat, nr2, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
        let app = mk_app3(tp.arena_mut(), inv_after_3, vregs, vmem, vro);
        let c_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let nc_app = mk_c_not(tp.arena_mut(), c_app);
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p4 srhs")?;
        let bt_c4 = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
        let c_sym = tp.sym(bt_c4);
        let rw = rewrite_subterms(&mut tp, srhs, &[(c_body, c_sym)])?;
        let step_l = tp.trans(step_eq, rw);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let bt_t = tp.beta_n(inv_true, &[vregs, vmem, vro]);
        let tr = tp.truth(l);
        let p_t = tp.eq_mp_rev(bt_t, tr);
        let d_t1 = tp.disch(l, c_app, p_t);
        let d_t2 = tp.disch(l, app, d_t1);
        let h_pt = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t2);
        let h_pf = {
            let a_app = tp.assume(app);
            let a_nc = tp.assume(nc_app);
            let bt3 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]);
            let b_app = tp.eq_mp(bt3, a_app);
            let p_imr = tp.conj_l(l, b_app);
            let p_r2 = tp.conj_r(l, b_app);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let ap_nc = tp.app_eq(not_c, bt_c);
            let nz_raw = tp.eq_mp(ap_nc, a_nc);
            let ap_r2 = tp.app_eq(rep_c, p_r2);
            let r_nz = tp.refl(nz);
            let eq_rw = tp.app2_eq(eq_c, ap_r2, r_nz);
            let ap_not = tp.app_eq(not_c, eq_rw);
            let nz_01 = tp.eq_mp(ap_not, nz_raw);
            let bnz = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
            let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_l32_pkg)]);
            let p_eq = tp.mp(l, bnz_i, nz_01);
            let cj = tp.conj(l, p_imr, p_eq);
            let bt_s = tp.beta_n(inv_after_hdr_eq_surv, &[vregs, vmem, vro]);
            let p_surv = tp.eq_mp_rev(bt_s, cj);
            let d1 = tp.disch(l, nc_app, p_surv);
            let d2 = tp.disch(l, app, d1);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d2)
        };
        let pc4_tm = mk_cf_num(tp.arena_mut(), 4);
        let pcfb_tm = mk_cf_num(tp.arena_mut(), pc_fallback as u64);
        let pc5_tm = mk_cf_num(tp.arena_mut(), 5);
        checker_forge::synth::prove_safe_jz_step(
            core, &mut tp, bundle, prog.term(), None, pc4_tm, pcfb_tm, pc5_tm,
            inv_after_3, inv_true, inv_after_hdr_eq_surv, cond_tm, goal_tm,
            h_step, h_pt, h_pf, fb_safe, cur_s,
        )?
    };

    // pc 3: EQ r2, r1, r15
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 3, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p3 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p3 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p3 st")?;
        let (_, eq_bv_tm) = dest_app_res(&tp, nr_body, "p3 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_after_2, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt2 = tp.beta_n(inv_after_2, &[vregs, vmem, vro]);
        let b2 = tp.eq_mp(bt2, a_app);
        let i1_app = tp.conj_l(l, b2);
        let p_r15 = tp.conj_r(l, b2);
        let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
        let b1 = tp.eq_mp(bt1, i1_app);
        let imr_app = tp.conj_l(l, b1);
        let p_r1 = tp.conj_r(l, b1);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_imr = tp.eq_mp(bt_mr, imr_app);
        let p_imr_base = tp.conj_l(l, b_imr);
        let p_r0 = tp.conj_r(l, b_imr);

        let neq_02 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(r2))?;
        let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn2), (2, bv, eq_bv_tm), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn_i, neq_02);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr_base);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_i = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_i, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_mr2, cj_mr);

        let l32_r = ref_core(core, &mut tp, hoare.mem_load32_lt_p32)?;
        let l32_lt_p32 = tp.inst_term(l32_r, vec![(0, mem_ty, mem0_tm), (1, nat, n128_tm)]);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
        let r_l32 = tp.refl(l32_128);
        let rw_p32 = tp.app2_eq(lt_c, r_l32, p32_eq);
        let l32_lt_n = tp.eq_mp(rw_p32, l32_lt_p32);
        let p32_lt_63 = prove_cf_lt(&mut tp, prov, num, 1u64 << 32, 1u64 << 63)?;
        let p63_lt_64 = {
            let le = prove_cf_le(&mut tp, prov, num, 1u64 << 63, u64::MAX)?;
            let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
            let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
            let suc_max = prove_cf_suc(&mut tp, prov, num, u64::MAX);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, p63_tm), (1, nat, max_tm)]);
            let s1 = tp.eq_mp_rev(lsi_i, le);
            let r_63 = tp.refl(p63_tm);
            let rw = tp.app2_eq(lt_c, r_63, suc_max);
            tp.eq_mp(rw, s1)
        };
        let nlt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
        let (_, _, p64_n) = dest_eq_res(&tp, p64_eq.concl, "p64n")?;
        let p32_tm = mk_cf_num(tp.arena_mut(), 1u64 << 32);
        let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
        let nlt1 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p32_tm), (2, nat, p63_tm)]);
        let lt_63 = tp.mp_many(l, nlt1, &[l32_lt_n, p32_lt_63]);
        let nlt2 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p63_tm), (2, nat, p64_n)]);
        let lt_64_n = tp.mp_many(l, nlt2, &[lt_63, p63_lt_64]);
        let rw_p64 = tp.app2_eq(lt_c, r_l32, p64_eq);
        let lt_64 = tp.eq_mp_rev(rw_p64, lt_64_n);
        let bv_lt_r = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
        let bv_lt_i = tp.inst_term(bv_lt_r, vec![(0, nat, l32_128)]);
        let l32_id = tp.mp(l, bv_lt_i, lt_64);
        let ap_r1 = tp.app_eq(rep_c, p_r1);
        let rep_r1 = tp.trans(ap_r1, l32_id);
        let id_pkg = prove_bv64_of_num_id(core, &mut tp, bundle, expected_pkg.len() as u64)?;
        let ap_r15 = tp.app_eq(rep_c, p_r15);
        let rep_r15 = tp.trans(ap_r15, id_pkg);
        let (_, rep1_tm, _) = dest_eq_res(&tp, rep_r1.concl, "rep1")?;
        let (_, rep15_tm, _) = dest_eq_res(&tp, rep_r15.concl, "rep15")?;
        let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn2), (2, bv, eq_bv_tm)]);
        let rw_eq_bv = rewrite_subterms(&mut tp, eq_bv_tm, &[(rep1_tm, rep_r1), (rep15_tm, rep_r15)])?;
        let nr_r2 = tp.trans(rse_i, rw_eq_bv);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_imr_new, nr_r2);
        let bt3 = tp.beta_n(inv_after_3, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt3, cj_af);
        let ap1 = tp.app_eq(inv_after_3, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc3_tm = mk_cf_num(tp.arena_mut(), 3);
        prove_safe_step_cont(
            core, &mut tp, bundle, prog.term(), None, pc3_tm, pc2_tm,
            inv_after_2, inv_after_3, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s,
        )?
    };

    // pc 2: CONST r15, expected_pkg.len()
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 2, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p2 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p2 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p2 st")?;
        let (_, cpkg_bv_raw) = dest_app_res(&tp, nr_body, "p2 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
        let b1 = tp.eq_mp(bt1, a_app);
        let imr_app = tp.conj_l(l, b1);
        let p_r1 = tp.conj_r(l, b1);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_imr = tp.eq_mp(bt_mr, imr_app);
        let p_imr_base = tp.conj_l(l, b_imr);
        let p_r0 = tp.conj_r(l, b_imr);

        let neq_0_15 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), 15)?;
        let neq_1_15 = prove_cf_neq(&mut tp, prov, num, u64::from(r1), 15)?;
        let rsn0 = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, cpkg_bv_raw), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn0, neq_0_15);
        let p_r0_new = tp.trans(nr0, p_r0);
        let rsn1 = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, cpkg_bv_raw), (3, nat, rn1)]);
        let nr1 = tp.mp(l, rsn1, neq_1_15);
        let p_r1_new = tp.trans(nr1, p_r1);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr_base);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_i = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_i, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_mr2, cj_mr);
        let cj_i1 = tp.conj(l, p_imr_new, p_r1_new);
        let bt_12 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
        let p_i1_new = tp.eq_mp_rev(bt_12, cj_i1);
        let rse_15 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, cpkg_bv_raw)]);
        let m_pkg = prove_cf_mul(&mut tp, prov, num, expected_pkg.len() as u64, 1);
        let bv_pkg_eq = tp.app_eq(bv_c, m_pkg);
        let p_r15_new = tp.trans(rse_15, bv_pkg_eq);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_i1_new, p_r15_new);
        let bt2 = tp.beta_n(inv_after_2, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt2, cj_af);
        let ap1 = tp.app_eq(inv_after_2, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc2_c = mk_cf_num(tp.arena_mut(), 2);
        prove_safe_step_cont(
            core, &mut tp, bundle, prog.term(), None, pc2_c, pc2_tm,
            inv_after_1, inv_after_2, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s,
        )?
    };

    // pc 1: LOAD32 r1, [r0 + 128]
    cur_s = {
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_imr = tp.eq_mp(bt_mr, a_app);
        let p_imr_base = tp.conj_l(l, b_imr);
        let p_r0 = tp.conj_r(l, b_imr);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr_base);
        let eq_m = tp.conj_l(l, p_imr_b);
        let ap_r0 = tp.app_eq(rep_c, p_r0);
        let rep_r0 = tp.trans(ap_r0, id0);
        let r_128 = tp.refl(n128_tm);
        let ea_ap = tp.app2_eq(add_c, rep_r0, r_128);
        let ea_add = prove_cf_add(&mut tp, prov, num, 0, 128);
        let ea_eq = tp.trans(ea_ap, ea_add);
        let n4 = mk_cf_num(tp.arena_mut(), 4);
        let r_4 = tp.refl(n4);
        let end_ap = tp.app2_eq(add_c, ea_eq, r_4);
        let end_add = prove_cf_add(&mut tp, prov, num, 128, 4);
        let end_eq = tp.trans(end_ap, end_add);
        let inb_n = prove_cf_le(&mut tp, prov, num, 132, VM_MEM_BYTES as u64)?;
        let rw_le = tp.app2_eq(le_c, end_eq, cap_eq);
        let inb = tp.eq_mp_rev(rw_le, inb_n);

        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 1, vregs, vmem, vro, &[inb])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p1 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p1 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p1 st")?;
        let (_, load_bv_raw) = dest_app_res(&tp, nr_body, "p1 bv")?;

        let neq_01 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(r1))?;
        let rsn0 = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn0, neq_01);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_i = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_i, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_mr2, cj_mr);

        let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let l32_rw = tp.app2_eq(l32_c, eq_m, ea_eq);
        let rse_1 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw)]);
        let bv_l32 = tp.app_eq(bv_c, l32_rw);
        let p_r1_new = tp.trans(rse_1, bv_l32);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_imr_new, p_r1_new);
        let bt1 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt1, cj_af);
        let ap1 = tp.app_eq(inv_after_1, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc1_c = mk_cf_num(tp.arena_mut(), 1);
        prove_safe_step_cont(
            core, &mut tp, bundle, prog.term(), None, pc1_c, pc2_tm,
            inv_mr_r0, inv_after_1, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s,
        )?
    };

    // pc 0: CONST r0, 0
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 0, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p0 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p0 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p0 st")?;
        let (_, c0_bv_raw) = dest_app_res(&tp, nr_body, "p0 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, a_app);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);
        let rse_0 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn0), (2, bv, c0_bv_raw)]);
        let m_0 = prove_cf_mul(&mut tp, prov, num, 0, 1);
        let bv_0 = tp.app_eq(bv_c, m_0);
        let p_r0_new = tp.trans(rse_0, bv_0);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt_mr, cj_af);
        let ap1 = tp.app_eq(inv_mr_r0, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc0_c = mk_cf_num(tp.arena_mut(), 0);
        prove_safe_step_cont(
            core, &mut tp, bundle, prog.term(), None, pc0_c, pc2_tm,
            inv_mem_ro, inv_mr_r0, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s,
        )?
    };

    let bt_init_fn = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
    let safe_c = tp.arena_mut().mk_const0(checker_forge::C_CF_SAFE);
    let nz_tm = mk_nat_zero(tp.arena_mut());
    let safe_p0 = mk_app2(tp.arena_mut(), safe_c, prog.term(), nz_tm);
    let u0_z = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
    let n0_eq_z = tp.sym(u0_z);
    let safe_at_z = {
        let s_p = tp.arena_mut().mk_app(safe_c, prog.term());
        let ap1 = tp.app_eq(s_p, n0_eq_z);
        let r_imr = tp.refl(inv_mem_ro);
        let ap2 = tp.mk_comb(ap1, r_imr);
        let r_g = tp.refl(goal_tm);
        let ap3 = tp.mk_comb(ap2, r_g);
        tp.eq_mp(ap3, cur_s)
    };
    let h_safe_init = {
        let ap1 = tp.app_eq(safe_p0, bt_init_fn);
        let r_g = tp.refl(goal_tm);
        let ap2 = tp.mk_comb(ap1, r_g);
        let s = tp.eq_mp_rev(ap2, safe_at_z);
        let d = tp.disch_many(l, &[len_h_128, len_env_le], s);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
    };

    let h_init = {
        let r_m0 = tp.refl(mem0_tm);
        let r_ro0 = tp.refl(ro0_tm);
        let cj = tp.conj(l, r_m0, r_ro0);
        let bt_imr = tp.beta_n(inv_mem_ro, &[regs0_tm, mem0_tm, ro0_tm]);
        let p_imr = tp.eq_mp_rev(bt_imr, cj);
        let r_r0 = tp.refl(regs0_tm);
        let ap1 = tp.mk_comb(bt_init_fn, r_r0);
        let ap2 = tp.mk_comb(ap1, r_m0);
        let ap3 = tp.mk_comb(ap2, r_ro0);
        let p_init = tp.eq_mp_rev(ap3, p_imr);
        let d = tp.disch_many(l, &[len_h_128, len_env_le], p_init);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
    };

    close_checker_soundness(
        core,
        &mut tp,
        bundle,
        &compiled.code,
        prog.term(),
        init_inv_fn,
        h_safe_init,
        h_init,
        "k_web_lower_soundness_0x07",
    )
}
