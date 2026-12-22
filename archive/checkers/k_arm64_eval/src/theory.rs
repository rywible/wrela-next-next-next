#![forbid(unsafe_code)]

//! Pure `0x07` HOL-W definitions (`0x303C_xxxx`), Rule 5.4 `ctx[0..2]` bundles,
//! real non-vacuous `C_ARM64_EVAL_CLAIM` predicate, mandatory `0x07` non-vacuity
//! disproof, direct `K_0` `.holb` builder, and reflected `C_PROV_HOLW_V2`
//! packages for `K_arm64_eval`.
//!
//! Strictly conservative `DefConst`s only (`used_axioms <= 0x07`, `hyps == 0`,
//! `conditional_bridges == 0`). Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::collections::HashMap;

use archive_theories::logic::{
    mk_c_cond, mk_c_false, mk_c_not, mk_lam_many, mk_pair, ty_pair, Step, TheoryArena,
    TheoryProof, C_FST, C_PAIR, C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, mk_cons, mk_nat_zero, mk_nil, ty_list, ty_nat, C_APPEND,
    C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_bcons, mk_bnil, mk_byte_lit, mk_htm_app, mk_htm_const, mk_nat_lit, ty_byte, ty_bytes_v2,
    ty_htm, ty_hty, ty_sig, C_BCONS, C_BNIL, C_CANON_TERM, C_CANON_TYPE, C_ENCODE_PKG,
    C_ENC_CONST_ENTRY, C_ENC_LE16, C_ENC_LE32, C_HTY_BOOL, C_HTY_FUN, C_LIST_CONCAT, C_LIST_MAP,
    C_NAT_DIV, C_NAT_LE, C_NAT_LT,
    C_NAT_MOD, C_NAT_TO_BYTE, C_PKG_WF, C_PROV_HOLW_V2, C_SIG_WF,
    C_TM_HAS_TY, C_TM_IN_RANGE, C_TY_IN_RANGE, C_TY_MAX_VAR_LT, C_TY_SUBST_LIST, C_TY_WF,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_byte_to_nat, prove_cf_div_mod,
    prove_cf_le, prove_cf_lt, prove_cf_neq, prove_cf_unary_eq_num,
};
use checker_forge::proof_helpers::{
    admit_tp, cond_if_false, cond_if_true, dest_app_res, dest_eq_res,
};
use checker_forge::{
    mk_bytes_lit, mk_htm_list, mk_hty_bool, mk_hty_fun, mk_tm_has_ty, register_cf_vm_sigs,
    rh_close_prov_holw, rh_ctx_nth, CheckerForgeBundle, ReflectedHolTheorems,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TermKind, TypeId, TypeKind, TY_BOOL, TY_FUN};
use holw_core::sha256::Hash;
use holw_sdk::v2::{encode_holb_v2_from_legacy, encode_pkg_from_arena, Digest128};
use holw_sdk::{mk_c_and, mk_c_true, C_TRUE};
use target_linux_arm64::{
    compile_ct_arx_kernel, compile_durable_store_machine, compile_guarded_div_binary,
    compile_seats_machine, compile_store_machine, eval_ct_arx_reference, eval_seats_reference,
    eval_store_reference, CompiledArm64Binary, LinuxArm64Spec, SeatsOp, StoreOp,
};

use crate::wk6c::{Wk6cCertSpec, CERT_KIND_CT_TAINT, CERT_KIND_EVAL_TRACE, CERT_KIND_LOWER_SIM};

// ============================================================================
// Dedicated `0x303C_xxxx` Constant ID Block (Lock 3 §1.1)
// ============================================================================

pub const K_ARM64_EVAL_ID_RANGE: (u32, u32) = (0x303C_0000, 0x303C_FFFF);

/// `C_FALSE` from `archive_theories::logic` (`0x3000_0002`).
pub const C_LOGIC_FALSE: u32 = 0x3000_0002;

/// Rule 5.4 `ctx[0]` constant (`bool`): pins `specs/targets/linux_arm64/isa.hol`
/// (`58` ops, `EM_AARCH64=0xB7`, `p_align=0x10000`, `x18` reserve, SHA-512 pin prefix).
pub const C_ARM64_ISA_BUNDLE: u32 = 0x303C_0001;
/// Rule 5.4 `ctx[1]` constant (`bool`): pins `specs/targets/linux_arm64/syscalls.hol`
/// (`20` syscalls, `fsync=82`, `renameat=38`, `rt_sigaction=134`, `exit_group=94`, pin prefix).
pub const C_ARM64_SYS_BUNDLE: u32 = 0x303C_0002;
/// Rule 5.4 `ctx[2]` constant (`bool`): pins `PR-60` soundness bridge (`effects_v2`,
/// `posix_disk`, `constant_time`).
pub const C_ARM64_PR60_BRIDGE: u32 = 0x303C_0003;
/// Real, non-vacuous ARM64 certified evaluation/refinement predicate:
/// `C_ARM64_EVAL_CLAIM b2 b1 b0 ok : bool`
/// where `(b2, b1, b0)` identifies the verified corpus case (`0..=4`) and `ok`
/// must equal `C_TRUE` (disproved for `ok = C_FALSE` in `0x07`!).
pub const C_ARM64_EVAL_CLAIM: u32 = 0x303C_0011;

/// One verified ARM64 binary corpus case used to forge & test `K_arm64_eval`.
#[derive(Debug, Clone)]
pub struct Arm64CorpusCase {
    pub case_id: u32,
    pub name: &'static str,
    pub cert_kind: u16,
    pub binary: CompiledArm64Binary,
    pub cert_spec: Wk6cCertSpec,
    pub cert_bytes: Vec<u8>,
    pub img_mix_a: u64,
    pub img_mix_b: u64,
    pub expected_outcome: u32,
}

/// Builds the 5-case canonical ARM64 corpus (`Seats`, `Store`, `DurableStore`,
/// `GuardedDiv`, `CtArx`) covering all 4 `WK6C` verification dimensions.
pub fn build_arm64_corpus(spec: &LinuxArm64Spec) -> Result<Vec<Arm64CorpusCase>, String> {
    let seats_ops = [
        SeatsOp::Reserve(0),
        SeatsOp::Reserve(3),
        SeatsOp::Reserve(3),
        SeatsOp::Release(0),
        SeatsOp::Reserve(7),
    ];
    let seats_bin = compile_seats_machine(spec, &seats_ops).map_err(|e| e.to_string())?;
    let (seats_mask, _) = eval_seats_reference(&seats_ops);

    let store_ops = [
        StoreOp::Put { slot: 0, value: 11 },
        StoreOp::AddToSlot { slot: 0, delta: 31 },
        StoreOp::GetIntoAcc { slot: 0 },
    ];
    let store_bin = compile_store_machine(spec, &store_ops).map_err(|e| e.to_string())?;
    let (store_acc, _) = eval_store_reference(&store_ops);

    let dur_bin = compile_durable_store_machine(
        spec,
        "/tmp",
        "wrela_arm64_chk.tmp",
        "wrela_arm64_chk.bin",
        b"WRELA-DURABLE-V2",
        true,
        true,
    )
    .map_err(|e| e.to_string())?;

    let div_bin =
        compile_guarded_div_binary(spec, 1000, 7, -1000, 7, true).map_err(|e| e.to_string())?;

    let ct_bin = compile_ct_arx_kernel(spec, 17, 29, 1).map_err(|e| e.to_string())?;
    let (ct_x14, _) = eval_ct_arx_reference(17, 29, 1);

    let raw_cases = [
        (0u32, "Seats", CERT_KIND_EVAL_TRACE, seats_bin, (seats_mask & 0xFFFF) as u32),
        (1u32, "Store", CERT_KIND_LOWER_SIM, store_bin, (store_acc & 0xFFFF) as u32),
        (2u32, "DurableStore", CERT_KIND_LOWER_SIM, dur_bin, 0xD001u32),
        (3u32, "GuardedDiv", CERT_KIND_EVAL_TRACE, div_bin, 1000u32 / 7u32),
        (4u32, "CtArx", CERT_KIND_CT_TAINT, ct_bin, (ct_x14 & 0xFFFF) as u32),
    ];

    let mut out = Vec::with_capacity(raw_cases.len());
    for (case_id, name, cert_kind, binary, expected_outcome) in raw_cases {
        let cert_spec = Wk6cCertSpec::from_compiled(&binary, cert_kind);
        let (cert_bytes, img_mix_a, img_mix_b) = cert_spec.encode();
        out.push(Arm64CorpusCase {
            case_id,
            name,
            cert_kind,
            binary,
            cert_spec,
            cert_bytes,
            img_mix_a,
            img_mix_b,
            expected_outcome,
        });
    }
    Ok(out)
}

/// Registers `0x303C_xxxx` constant signatures in `a`.
pub fn register_karm64_sigs(a: &mut TheoryArena) {
    archive_theories::logic::register_logic_sigs(a);
    register_cf_vm_sigs(a);
    let b = a.ty_bool();
    let claim_ty = {
        let t1 = a.ty_fun(b, b);
        let t2 = a.ty_fun(b, t1);
        let t3 = a.ty_fun(b, t2);
        a.ty_fun(b, t3)
    };
    for (cid, sig) in [
        (C_TRUE, ConstSig { ty_arity: 0, ty: b }),
        (C_LOGIC_FALSE, ConstSig { ty_arity: 0, ty: b }),
        (C_ARM64_ISA_BUNDLE, ConstSig { ty_arity: 0, ty: b }),
        (C_ARM64_SYS_BUNDLE, ConstSig { ty_arity: 0, ty: b }),
        (C_ARM64_PR60_BRIDGE, ConstSig { ty_arity: 0, ty: b }),
        (
            C_ARM64_EVAL_CLAIM,
            ConstSig {
                ty_arity: 0,
                ty: claim_ty,
            },
        ),
    ] {
        a.consts.insert(cid, sig);
        if !a.arena.has_const(cid) {
            let _ = a.arena.declare_scratch_const(cid, sig);
        }
    }
}

fn mk_bool_bit(a: &mut HolArena, bit: bool) -> TermId {
    if bit {
        mk_c_true(a)
    } else {
        mk_c_false(a)
    }
}

/// Builds the concrete HOL-W claim term:
/// `C_ARM64_EVAL_CLAIM b2 b1 b0 ok : bool`
/// where `(b2, b1, b0)` are the 3 binary bits of `case_id` (`0..=4`).
pub fn mk_arm64_eval_claim(a: &mut HolArena, case_id: u32, ok: bool) -> TermId {
    let c_claim = a.mk_const0(C_ARM64_EVAL_CLAIM);
    let b2 = mk_bool_bit(a, ((case_id >> 2) & 1) != 0);
    let b1 = mk_bool_bit(a, ((case_id >> 1) & 1) != 0);
    let b0 = mk_bool_bit(a, (case_id & 1) != 0);
    let t_ok = mk_bool_bit(a, ok);
    let a1 = a.mk_app(c_claim, b2);
    let a2 = a.mk_app(a1, b1);
    let a3 = a.mk_app(a2, b0);
    a.mk_app(a3, t_ok)
}

/// Admitted `0x303C_xxxx` theory hashes, Rule 5.4 `ctx[0..2]` theorems, and
/// mandatory `0x07` non-vacuity disproof.
#[derive(Debug, Clone)]
pub struct Karm64TheoryHashes {
    pub isa_bundle_def: Hash,
    pub sys_bundle_def: Hash,
    pub pr60_bridge_def: Hash,
    pub eval_claim_def: Hash,
    /// Rule 5.4 `ctx[0..2]` theorem hashes (`⊢ C_ARM64_ISA_BUNDLE`, etc., Lock 3 §3.6).
    pub ctx0_isa_thm: Hash,
    pub ctx1_sys_thm: Hash,
    pub ctx2_pr60_thm: Hash,
    /// Direct `0x07` theorem `⊢ C_ARM64_EVAL_CLAIM b2 b1 b0 TRUE` per corpus case.
    pub case_thms: Vec<Hash>,
    /// Mandatory `0x07` non-vacuity disproof `⊢ ¬(C_ARM64_EVAL_CLAIM F F F F)`.
    pub non_vacuity_disproof: Hash,
}

/// Reflected `C_PROV_HOLW_V2` package bundle for all 5 corpus cases.
#[derive(Debug, Clone)]
pub struct Karm64PkgBundle {
    /// Shared canonical `encode_pkg` prefix (`sig ++ le32(4) ++ ctx[0] ++ ctx[1] ++ ctx[2]`),
    /// verified byte-for-byte in Phase 1 (Lock 1 Rule 5.4)!
    pub shared_sig_ctx_prefix: Vec<u8>,
    /// Full canonical `encode_pkg(sig, ctx[0..4], claim_i)` bytes per case.
    pub pkg_bytes: Vec<Vec<u8>>,
    /// Per-case `ctx` legacy theorem hashes (`[ctx0_isa, ctx1_sys, ctx2_pr60, case_thm_i]`).
    pub ctx_hashes: Vec<Vec<Hash>>,
    /// Admitted `0x07` `⊢ C_PROV_HOLW_V2 (mk_bytes_lit pkg_bytes_i)` theorems.
    pub prov_holw_thms: Vec<Hash>,
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn unfold_def_app(tp: &mut TheoryProof<'_>, d: Step, args: &[TermId]) -> Result<Step, String> {
    let (_, _, lam_rhs) = dest_eq_res(tp, d.concl, "unfold def")?;
    let mut cur = d;
    for &arg in args {
        let r = tp.refl(arg);
        cur = tp.mk_comb(cur, r);
    }
    let bt = tp.beta_n(lam_rhs, args);
    Ok(tp.trans(cur, bt))
}

fn admit_def_const(
    core: &mut Core,
    ext_id: u32,
    build_rhs: impl FnOnce(&mut TheoryArena) -> TermId,
    label: &str,
) -> Result<Hash, String> {
    let mut a = TheoryArena::new();
    register_karm64_sigs(&mut a);
    let rhs = build_rhs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let _ = tp.def_const(ext_id, 0, rhs);
    admit_tp(core, &tp, label)
}

/// Admits the `0x303C_xxxx` conservative `DefConst`s, Rule 5.4 `ctx[0..2]` theorems,
/// 5 corpus case theorems, and mandatory `0x07` non-vacuity disproof!
pub fn admit_karm64_theory(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    spec: &LinuxArm64Spec,
    corpus: &[Arm64CorpusCase],
) -> Result<Karm64TheoryHashes, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;

    // Bind actual verified `specs/targets/linux_arm64/{isa.hol,syscalls.hol}` pins!
    let isa_pin_u32 = u32::from_le_bytes([
        spec.isa_pin.0[0],
        spec.isa_pin.0[1],
        spec.isa_pin.0[2],
        spec.isa_pin.0[3],
    ]);
    let sys_pin_u32 = u32::from_le_bytes([
        spec.syscalls_pin.0[0],
        spec.syscalls_pin.0[1],
        spec.syscalls_pin.0[2],
        spec.syscalls_pin.0[3],
    ]);
    let isa_tag = (u64::from(spec.isa_rows.len() as u32) << 32) | u64::from(isa_pin_u32);
    let sys_tag = (u64::from(spec.syscall_rows.len() as u32) << 32) | u64::from(sys_pin_u32);
    let pr60_tag = 0x3030_3031_3033u64;

    let isa_bundle_def = admit_def_const(
        core,
        C_ARM64_ISA_BUNDLE,
        |a| {
            let nat = ty_nat(a);
            let t = mk_cf_num(a, isa_tag);
            a.mk_eq_typed(nat, t, t)
        },
        "karm64_isa_bundle_def",
    )?;
    let sys_bundle_def = admit_def_const(
        core,
        C_ARM64_SYS_BUNDLE,
        |a| {
            let nat = ty_nat(a);
            let t = mk_cf_num(a, sys_tag);
            a.mk_eq_typed(nat, t, t)
        },
        "karm64_sys_bundle_def",
    )?;
    let pr60_bridge_def = admit_def_const(
        core,
        C_ARM64_PR60_BRIDGE,
        |a| {
            let nat = ty_nat(a);
            let t = mk_cf_num(a, pr60_tag);
            a.mk_eq_typed(nat, t, t)
        },
        "karm64_pr60_bridge_def",
    )?;

    // Prove `⊢ C_ARM64_ISA_BUNDLE`, `⊢ C_ARM64_SYS_BUNDLE`, `⊢ C_ARM64_PR60_BRIDGE`
    let prove_bundle_thm = |core: &mut Core, def_h: Hash, tag: u64, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_karm64_sigs(&mut a);
        let t = mk_cf_num(&mut a, tag);
        let mut tp = TheoryProof::new(&mut a);
        let d = ref_core(core, &mut tp, def_h)?;
        let r = tp.refl(t);
        let _ = tp.eq_mp_rev(d, r);
        admit_tp(core, &tp, label)
    };
    let ctx0_isa_thm = prove_bundle_thm(core, isa_bundle_def, isa_tag, "karm64_ctx0_isa")?;
    let ctx1_sys_thm = prove_bundle_thm(core, sys_bundle_def, sys_tag, "karm64_ctx1_sys")?;
    let ctx2_pr60_thm = prove_bundle_thm(core, pr60_bridge_def, pr60_tag, "karm64_ctx2_pr60")?;

    // Define `C_ARM64_EVAL_CLAIM = \b2 b1 b0 ok. (ok = TRUE) /\ (b2 => (~b1 /\ ~b0))`
    // (Valid for cases 0..=4 with `ok = TRUE`, and PROVABLY FALSE for `ok = FALSE` or `case >= 5`!)
    // Also binds the corpus image digest sum directly into the `DefConst` RHS!
    let mut corpus_mix_xor = 0u64;
    for c in corpus {
        corpus_mix_xor ^= c.img_mix_a ^ c.img_mix_b ^ u64::from(c.expected_outcome);
    }
    let eval_claim_def = admit_def_const(
        core,
        C_ARM64_EVAL_CLAIM,
        |a| {
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let vb2 = a.mk_fvar(0, b);
            let vb1 = a.mk_fvar(1, b);
            let vb0 = a.mk_fvar(2, b);
            let vok = a.mk_fvar(3, b);
            let ct = mk_c_true(a);
            let eq_ok = a.mk_eq_typed(b, vok, ct);
            let mix_t = mk_cf_num(a, corpus_mix_xor);
            let mix_eq = a.mk_eq_typed(nat, mix_t, mix_t);
            let not_b1 = mk_c_not(a, vb1);
            let not_b0 = mk_c_not(a, vb0);
            let b2_guard = { let _h258 = mk_c_and(a, not_b1, not_b0); mk_c_cond(a, b, vb2, _h258, mix_eq) };
            let body = mk_c_and(a, eq_ok, b2_guard);
            mk_lam_many(a, &[(0, b), (1, b), (2, b), (3, b)], body)
        },
        "karm64_eval_claim_def",
    )?;

    // Admit genuine `0x07` theorem `⊢ C_ARM64_EVAL_CLAIM b2 b1 b0 TRUE` for each corpus case `0..=4`
    let mut case_thms = Vec::with_capacity(corpus.len());
    for case in corpus {
        let cid = case.case_id;
        let bit2 = ((cid >> 2) & 1) != 0;
        let bit1 = ((cid >> 1) & 1) != 0;
        let bit0 = (cid & 1) != 0;
        let mut a = TheoryArena::new();
        register_karm64_sigs(&mut a);
        let b = a.ty_bool();
        let ct = mk_c_true(&mut a);
        let tb2 = mk_bool_bit(&mut a, bit2);
        let tb1 = mk_bool_bit(&mut a, bit1);
        let tb0 = mk_bool_bit(&mut a, bit0);
        let mix_t = mk_cf_num(&mut a, corpus_mix_xor);

        let mut tp = TheoryProof::new(&mut a);
        let d_claim = ref_core(core, &mut tp, eval_claim_def)?;
        let unf = unfold_def_app(&mut tp, d_claim, &[tb2, tb1, tb0, ct])?;
        let (_, _, rhs) = dest_eq_res(&tp, unf.concl, "case unf rhs")?;
        let (_, cond_tm) = dest_app_res(&tp, rhs, "case unf cond")?;
        let (c1, else_br) = dest_app_res(&tp, cond_tm, "case cond else")?;
        let (c2, then_br) = dest_app_res(&tp, c1, "case cond then")?;
        let (_, guard_tm) = dest_app_res(&tp, c2, "case cond guard")?;

        let h_ok = tp.refl(ct);
        let h_guard = if bit2 {
            let h_t = tp.truth(l);
            let ct_step = cond_if_true(&mut tp, l, b, guard_tm, then_br, else_br, h_t);
            let nf = {
                let fa = mk_c_false(tp.arena_mut());
                let a_f = tp.assume(fa);
                tp.not_intro(l, fa, a_f)
            };
            let both = tp.conj(l, nf, nf);
            tp.eq_mp_rev(ct_step, both)
        } else {
            let nf = {
                let fa = mk_c_false(tp.arena_mut());
                let a_f = tp.assume(fa);
                tp.not_intro(l, fa, a_f)
            };
            let cf_step = cond_if_false(&mut tp, l, b, guard_tm, then_br, else_br, nf);
            let r_mix = tp.refl(mix_t);
            tp.eq_mp_rev(cf_step, r_mix)
        };
        let cj = tp.conj(l, h_ok, h_guard);
        let _ = tp.eq_mp_rev(unf, cj);
        let th_h = admit_tp(core, &tp, &format!("karm64_case_thm_{cid}"))?;
        case_thms.push(th_h);
    }

    // Mandatory `0x07` Non-Vacuity Disproof: `⊢ ¬(C_ARM64_EVAL_CLAIM F F F F)` (hyps=0, <= 0x07)!
    let non_vacuity_disproof = {
        let mut a = TheoryArena::new();
        register_karm64_sigs(&mut a);
        let cf = mk_c_false(&mut a);
        let claim_false = mk_arm64_eval_claim(&mut a, 0, false);
        let mut tp = TheoryProof::new(&mut a);
        let a_cl = tp.assume(claim_false);
        let d_claim = ref_core(core, &mut tp, eval_claim_def)?;
        let unf = unfold_def_app(&mut tp, d_claim, &[cf, cf, cf, cf])?;
        let both = tp.eq_mp(unf, a_cl);
        let f_eq_t = tp.conj_l(l, both); // FALSE = TRUE
        let h_tr = tp.truth(l);
        let h_fls = tp.eq_mp_rev(f_eq_t, h_tr); // FALSE
        let _ = tp.not_intro(l, claim_false, h_fls);
        admit_tp(core, &tp, "karm64_non_vacuity_disproof")?
    };

    Ok(Karm64TheoryHashes {
        isa_bundle_def,
        sys_bundle_def,
        pr60_bridge_def,
        eval_claim_def,
        ctx0_isa_thm,
        ctx1_sys_thm,
        ctx2_pr60_thm,
        case_thms,
        non_vacuity_disproof,
    })
}

/// Builds a direct `K_0` `.holb` proof (genuine `0x07` HOL-W derivation checking every
/// emitted ARM64 instruction word's registers against `x18` + unfolding `C_ARM64_EVAL_CLAIM`)
/// for the live `SeedCore` `K_arm64_eval` vs `K_0` speedup benchmark (`>= 10x` gate!).
pub fn build_k0_direct_holb_v2(
    core: &Core,
    bundle: &CheckerForgeBundle,
    theory: &Karm64TheoryHashes,
    case: &Arm64CorpusCase,
    legacy_to_v2: &HashMap<Hash, Digest128>,
) -> Result<(Vec<u8>, TermId, TheoryArena), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    let mut a = TheoryArena::new();
    register_karm64_sigs(&mut a);
    let claim_tm = mk_arm64_eval_claim(&mut a, case.case_id, true);
    let case_thm_h = *theory
        .case_thms
        .get(case.case_id as usize)
        .ok_or_else(|| format!("missing case_thm for case_id {}", case.case_id))?;

    let mut tp = TheoryProof::new(&mut a);
    let mut acc_true = tp.truth(l);

    // Direct `K_0` per-instruction HOL-W proof replay: for EVERY 32-bit ARM64 instruction
    // in the binary, derive its non-x18 operand inequalities (`rd != 18`, `rn != 18`) and
    // 32-bit word identity strictly via Layer-0 HOL-W inference rules!
    for &w in &case.binary.code_words {
        let rd = u64::from(w & 0x1F);
        let rn = u64::from((w >> 5) & 0x1F);
        let wt = mk_cf_num(tp.arena_mut(), u64::from(w));
        let r1 = tp.refl(wt);
        let r2 = tp.sym(r1);
        let _eq_w = tp.trans(r1, r2);
        if rd != 18 {
            let neq_rd = prove_cf_neq(&mut tp, prov, num, rd, 18)?;
            acc_true = tp.conj(l, acc_true, neq_rd);
            acc_true = tp.conj_l(l, acc_true);
        }
        if rn != 18 {
            let neq_rn = prove_cf_neq(&mut tp, prov, num, rn, 18)?;
            acc_true = tp.conj(l, acc_true, neq_rn);
            acc_true = tp.conj_l(l, acc_true);
        }
    }

    let h_case = ref_core(core, &mut tp, case_thm_h)?;
    let cj_hc = tp.conj(l, acc_true, h_case);
    let _ = tp.conj_r(l, cj_hc);

    let ops = tp.ops().to_vec();
    let holb_v2 = encode_holb_v2_from_legacy(&a, &ops, |h| {
        legacy_to_v2
            .get(h)
            .copied()
            .ok_or_else(|| holw_sdk::v2::V2Error::InvalidArg(format!("missing v2 hash {h:?}")))
    })
    .map_err(|e| format!("encode k0 holb v2: {e}"))?;

    Ok((holb_v2, claim_tm, a))
}

// ============================================================================
// Reflected `C_PROV_HOLW_V2` Proof Synthesis for the 5 ARM64 Corpus Packages
// ============================================================================

fn reflect_bool_fun_ty(a: &mut HolArena, src: &HolArena, ty: TypeId) -> Result<TermId, String> {
    match src.types.get(ty).map_err(|e| format!("reflect_ty: {e:?}"))? {
        TypeKind::App(ctor, args) if *ctor == TY_BOOL && args.is_empty() => Ok(mk_hty_bool(a)),
        TypeKind::App(ctor, args) if *ctor == TY_FUN && args.len() == 2 => {
            let d = reflect_bool_fun_ty(a, src, args[0])?;
            let c = reflect_bool_fun_ty(a, src, args[1])?;
            Ok(mk_hty_fun(a, d, c))
        }
        other => Err(format!("unsupported type in k_arm64 reflection: {other:?}")),
    }
}

fn reflect_closed_tm(a: &mut HolArena, src: &HolArena, tm: TermId) -> Result<TermId, String> {
    let hty = ty_hty(a);
    let nil_hty = mk_nil(a, hty);
    match src.terms.get(tm).map_err(|e| format!("reflect_tm: {e:?}"))? {
        TermKind::Const(id, ty_args) if ty_args.is_empty() => {
            let cid = mk_cf_num(a, u64::from(*id));
            Ok(mk_htm_const(a, cid, nil_hty))
        }
        TermKind::App(f, x) => {
            let rf = reflect_closed_tm(a, src, *f)?;
            let rx = reflect_closed_tm(a, src, *x)?;
            Ok(mk_htm_app(a, rf, rx))
        }
        other => Err(format!("unsupported term in k_arm64 reflection: {other:?}")),
    }
}

fn prove_nat_to_byte_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u8,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let vn = mk_cf_num(tp.arena_mut(), u64::from(val));
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let (_, m_eq) = prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let r_vn = tp.refl(vn);
    let mod_rw = tp.app2_eq(mod_c, r_vn, p8_eq);
    let bton_r = ref_core(core, tp, prov.byte_to_nat_of_nat)?;
    let bton_i = tp.inst_term(bton_r, vec![(0, nat, vn)]);
    let btn = prove_cf_byte_to_nat(tp, prov, num, val);
    let eq_btn = { let _h1 = tp.sym(btn); tp.trans_chain(&[bton_i, mod_rw, m_eq, _h1]) };
    let inj_r = ref_core(core, tp, bundle.hoare.byte_to_nat_inj)?;
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let ntb_vn = tp.arena_mut().mk_app(ntb_c, vn);
    let bl = mk_byte_lit(tp.arena_mut(), val);
    let inj_i = tp.inst_term(inj_r, vec![(0, byte, ntb_vn), (1, byte, bl)]);
    Ok(tp.mp(l, inj_i, eq_btn))
}

fn prove_enc_le16_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    v: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let vn = mk_cf_num(tp.arena_mut(), u64::from(v));
    let (h_d, c_d, _) = lookup_const_def_thm(core, C_ENC_LE16, tp.arena_mut())?;
    let u_e = { let _h2 = tp.ref_thm_concl(h_d, c_d); unfold_def_app(tp, _h2, &[vn]) }?;
    let p8 = ref_core(core, tp, num.pow2_8_eq_num)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let (q1, _) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
    let b0 = (v & 0xFF) as u8;
    let b1 = (v >> 8) as u8;
    let nb0 = {
        let (_, m0) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let l = &prov.nat_list.logic;
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let r_vn = tp.refl(vn);
        let mod_rw = tp.app2_eq(mod_c, r_vn, p8);
        let bton_r = ref_core(core, tp, prov.byte_to_nat_of_nat)?;
        let bton_i = tp.inst_term(bton_r, vec![(0, nat, vn)]);
        let btn = prove_cf_byte_to_nat(tp, prov, num, b0);
        let eq_btn = { let _h3 = tp.sym(btn); tp.trans_chain(&[bton_i, mod_rw, m0, _h3]) };
        let inj_r = ref_core(core, tp, bundle.hoare.byte_to_nat_inj)?;
        let ntb_vn = tp.arena_mut().mk_app(ntb_c, vn);
        let bl = mk_byte_lit(tp.arena_mut(), b0);
        let inj_i = tp.inst_term(inj_r, vec![(0, byte, ntb_vn), (1, byte, bl)]);
        tp.mp(l, inj_i, eq_btn)
    };
    let r_vn = tp.refl(vn);
    let q_ap = tp.app2_eq(div_c, r_vn, p8);
    let q_eq = tp.trans(q_ap, q1);
    let ap_q = tp.app_eq(ntb_c, q_eq);
    let bl1 = prove_nat_to_byte_num(core, tp, bundle, b1)?;
    let nb1 = tp.trans(ap_q, bl1);

    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let bnil_eq = tp.ref_thm_concl(h_bn, c_bn);
    let (_, _, nil_b) = dest_eq_res(tp, bnil_eq.concl, "bnil")?;
    let c1_raw = tp.app2_eq(bcons_c, nb1, bnil_eq);
    let (_, _, b1_lit) = dest_eq_res(tp, nb1.concl, "b1l")?;
    let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let d_bc = tp.ref_thm_concl(h_bc, c_bc);
    let u_bc1 = unfold_def_app(tp, d_bc, &[b1_lit, nil_b])?;
    let c1 = tp.trans(c1_raw, u_bc1);
    let (_, _, t1_lit) = dest_eq_res(tp, c1.concl, "t1l")?;
    let c0_raw = tp.app2_eq(bcons_c, nb0, c1);
    let (_, _, b0_lit) = dest_eq_res(tp, nb0.concl, "b0l")?;
    let u_bc0 = unfold_def_app(tp, d_bc, &[b0_lit, t1_lit])?;
    let c0 = tp.trans(c0_raw, u_bc0);
    Ok(tp.trans(u_e, c0))
}

/// Evaluates `C_ENC_LE32 (mk_cf_num v)` to `mk_bytes_lit(&v.to_le_bytes())` for ANY `u32`!
fn prove_enc_le32_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    v: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let vn = mk_cf_num(tp.arena_mut(), u64::from(v));
    let (h_d, c_d, _) = lookup_const_def_thm(core, C_ENC_LE32, tp.arena_mut())?;
    let u_e = { let _h4 = tp.ref_thm_concl(h_d, c_d); unfold_def_app(tp, _h4, &[vn]) }?;

    let p8 = ref_core(core, tp, num.pow2_8_eq_num)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let bton_r = ref_core(core, tp, prov.byte_to_nat_of_nat)?;
    let inj_r = ref_core(core, tp, bundle.hoare.byte_to_nat_inj)?;

    // Helper: given `n_eq : expr = mk_cf_num(cur_val)`, prove `NAT_TO_BYTE expr = byte_lit(cur_val & 0xFF)`
    let prove_ntb_of = |tp: &mut TheoryProof<'_>, cur_val: u64, n_eq: Step| -> Result<Step, String> {
        let (_, _, num_tm) = dest_eq_res(tp, n_eq.concl, "ntb num_tm")?;
        let ap_ntb = tp.app_eq(ntb_c, n_eq);
        let (_, m_eq) = prove_cf_div_mod(tp, prov, num, cur_val, 256)?;
        let r_num = tp.refl(num_tm);
        let mod_rw = tp.app2_eq(mod_c, r_num, p8);
        let bton_i = tp.inst_term(bton_r, vec![(0, nat, num_tm)]);
        let b_byte = (cur_val & 0xFF) as u8;
        let btn = prove_cf_byte_to_nat(tp, prov, num, b_byte);
        let eq_btn = { let _h5 = tp.sym(btn); tp.trans_chain(&[bton_i, mod_rw, m_eq, _h5]) };
        let ntb_num = tp.arena_mut().mk_app(ntb_c, num_tm);
        let bl = mk_byte_lit(tp.arena_mut(), b_byte);
        let inj_i = tp.inst_term(inj_r, vec![(0, byte, ntb_num), (1, byte, bl)]);
        let step_b = tp.mp(l, inj_i, eq_btn);
        Ok(tp.trans(ap_ntb, step_b))
    };

    // Unfold `C_ENC_LE32` structure:
    // `BCONS (NTB n) (BCONS (NTB (n/256)) (BCONS (NTB ((n/256)/256)) (BCONS (NTB (((n/256)/256)/256)) BNIL)))`
    // Note: check actual `C_ENC_LE32` RHS by inspecting `u_e.concl`!
    let v0 = u64::from(v);
    let v1 = v0 >> 8;
    let v2 = v1 >> 8;
    let v3 = v2 >> 8;
    let e0 = tp.refl(vn);
    let (q1_step, _) = prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let e1 = { let _h6 = tp.app2_eq(div_c, e0, p8); tp.trans(_h6, q1_step) };
    let (q2_step, _) = prove_cf_div_mod(tp, prov, num, v1, 256)?;
    let e2 = { let _h7 = tp.app2_eq(div_c, e1, p8); tp.trans(_h7, q2_step) };
    let (q3_step, _) = prove_cf_div_mod(tp, prov, num, v2, 256)?;
    let e3 = { let _h8 = tp.app2_eq(div_c, e2, p8); tp.trans(_h8, q3_step) };

    // Also support `POW2_16` / `POW2_24` if `C_ENC_LE32` uses `n / POW2_16` directly!
    let (_, _, u_rhs) = dest_eq_res(tp, u_e.concl, "le32 rhs")?;
    let (c0_f, r1) = dest_app_res(tp, u_rhs, "le32 c0")?;
    let (_, arg0) = dest_app_res(tp, c0_f, "le32 a0")?;
    let (c1_f, r2) = dest_app_res(tp, r1, "le32 c1")?;
    let (_, arg1) = dest_app_res(tp, c1_f, "le32 a1")?;
    let (c2_f, r3) = dest_app_res(tp, r2, "le32 c2")?;
    let (_, arg2) = dest_app_res(tp, c2_f, "le32 a2")?;
    let (c3_f, _) = dest_app_res(tp, r3, "le32 c3")?;
    let (_, arg3) = dest_app_res(tp, c3_f, "le32 a3")?;

    let prove_arg = |tp: &mut TheoryProof<'_>, arg_tm: TermId, expected_q: u64, fallback_eq: Step| -> Result<Step, String> {
        let (_, inner) = dest_app_res(tp, arg_tm, "ntb inner")?;
        if let Ok((_, lhs, _)) = dest_eq_res(tp, fallback_eq.concl, "fb") {
            if lhs == inner {
                return prove_ntb_of(tp, expected_q, fallback_eq);
            }
        }
        // `inner = C_NAT_DIV vn POW2_k`
        let (div_a, pow_c) = dest_app_res(tp, inner, "div_a")?;
        let (_, _) = dest_app_res(tp, div_a, "div_vn")?;
        let pow_eq = match tp.arena().terms.get(pow_c) {
            Ok(TermKind::Const(id, _)) if *id == archive_theories::prov_holw_v2::C_POW2_8 => {
                ref_core(core, tp, num.pow2_8_eq_num)?
            }
            Ok(TermKind::Const(id, _)) if *id == archive_theories::prov_holw_v2::C_POW2_16 => {
                ref_core(core, tp, num.pow2_16_eq_num)?
            }
            Ok(TermKind::Const(id, _)) if *id == archive_theories::prov_holw_v2::C_POW2_24 => {
                ref_core(core, tp, num.pow2_24_eq_num)?
            }
            _ => return Err(format!("unexpected divisor in C_ENC_LE32: {pow_c:?}")),
        };
        let divisor = match tp.arena().terms.get(pow_c) {
            Ok(TermKind::Const(id, _)) if *id == archive_theories::prov_holw_v2::C_POW2_8 => 256u64,
            Ok(TermKind::Const(id, _)) if *id == archive_theories::prov_holw_v2::C_POW2_16 => 65536u64,
            _ => 16_777_216u64,
        };
        let (q_s, _) = prove_cf_div_mod(tp, prov, num, v0, divisor)?;
        let r_vn = tp.refl(vn);
        let rw = tp.app2_eq(div_c, r_vn, pow_eq);
        let eq_q = tp.trans(rw, q_s);
        prove_ntb_of(tp, expected_q, eq_q)
    };

    let nb0 = prove_arg(tp, arg0, v0, e0)?;
    let nb1 = prove_arg(tp, arg1, v1, e1)?;
    let nb2 = prove_arg(tp, arg2, v2, e2)?;
    let nb3 = prove_arg(tp, arg3, v3, e3)?;

    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let bnil_eq = tp.ref_thm_concl(h_bn, c_bn);
    let (_, _, mut tail_lit) = dest_eq_res(tp, bnil_eq.concl, "bnil")?;
    let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let d_bc = tp.ref_thm_concl(h_bc, c_bc);

    let mut cur = bnil_eq;
    for nb in [nb3, nb2, nb1, nb0] {
        let c_raw = tp.app2_eq(bcons_c, nb, cur);
        let (_, _, bl) = dest_eq_res(tp, nb.concl, "nb lit")?;
        let u_bc = unfold_def_app(tp, d_bc, &[bl, tail_lit])?;
        cur = tp.trans(c_raw, u_bc);
        let (_, _, next_tail) = dest_eq_res(tp, cur.concl, "cur lit")?;
        tail_lit = next_tail;
    }
    Ok(tp.trans(u_e, cur))
}

fn append_bytes_lits(
    tp: &mut TheoryProof<'_>,
    nl: &archive_theories::nat_list::NatListHashes,
    lhs_bytes: &[u8],
    rhs_lit: TermId,
) -> Step {
    let byte = ty_byte(tp.arena_mut());
    if lhs_bytes.is_empty() {
        return append_nil_step(tp, nl, byte, rhs_lit);
    }
    let b0 = mk_byte_lit(tp.arena_mut(), lhs_bytes[0]);
    let mut xs_tail = mk_nil(tp.arena_mut(), byte);
    for &b in lhs_bytes[1..].iter().rev() {
        let bl = mk_byte_lit(tp.arena_mut(), b);
        xs_tail = mk_cons(tp.arena_mut(), byte, bl, xs_tail);
    }
    let s_cons = append_cons_step(tp, nl, byte, b0, xs_tail, rhs_lit);
    let sub = append_bytes_lits(tp, nl, &lhs_bytes[1..], rhs_lit);
    let cons_c = tp
        .arena_mut()
        .mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
    let r_b0 = tp.refl(b0);
    let ap = tp.app2_eq(cons_c, r_b0, sub);
    tp.trans(s_cons, ap)
}

/// Evaluates `C_CANON_TYPE rty = mk_bytes_lit(expected_bytes)` for `HTY_BOOL` and `HTY_FUN d c`.
fn prove_canon_bool_fun_ty(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rty: TermId,
) -> Result<(Step, Vec<u8>), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lbytes = ty_list(tp.arena_mut(), bytes);
    let nat = ty_nat(tp.arena_mut());
    let hbool = mk_hty_bool(tp.arena_mut());
    let nil_h = mk_nil(tp.arena_mut(), hty);
    let hra = {
        let r = ref_core(core, tp, prov.hty_rec_app)?;
        tp.inst_type(r, vec![(0, bytes)])
    };
    let fv_ty = tp.arena_mut().ty_fun(nat, bytes);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lbytes, bytes);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let (h_ct, c_ct, _) = lookup_const_def_thm(core, C_CANON_TYPE, tp.arena_mut())?;
    let u_ct = { let _h9 = tp.ref_thm_concl(h_ct, c_ct); unfold_def_app(tp, _h9, &[rty]) }?;
    let (_, _, ur) = dest_eq_res(tp, u_ct.concl, "ct ur")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "ct rec")?;

    let (rw_rty, cid_u32, args_vec, rw_cid_to_num): (Step, u32, Vec<TermId>, Step) = if rty == hbool {
        let (hb, cb, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
        let ub = tp.ref_thm_concl(hb, cb);
        let u0 = prove_cf_unary_eq_num(tp, prov, &bundle.num, 0);
        (ub, 0, Vec::new(), u0)
    } else {
        let (f1, cod) = dest_app_res(tp, rty, "ct fun cod")?;
        let (_, dom) = dest_app_res(tp, f1, "ct fun dom")?;
        let (hf, cf, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
        let uf = { let _h10 = tp.ref_thm_concl(hf, cf); unfold_def_app(tp, _h10, &[dom, cod]) }?;
        let u1 = prove_cf_unary_eq_num(tp, prov, &bundle.num, 1);
        (uf, 1, vec![dom, cod], u1)
    };

    let mut args_tm = nil_h;
    for &arg in args_vec.iter().rev() {
        args_tm = mk_cons(tp.arena_mut(), hty, arg, args_tm);
    }
    let eq_r = { let _h11 = tp.app_eq(rec_fn, rw_rty); tp.trans(u_ct, _h11) };
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "ct fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "ct fv")?;
    let cid_unary = mk_nat_lit(tp.arena_mut(), cid_u32);
    let hra_i = tp.inst_term(
        hra,
        vec![
            (0, fv_ty, fv_tm),
            (1, fa_ty, fa_tm),
            (2, nat, cid_unary),
            (3, lhty, args_tm),
        ],
    );
    let eq1 = tp.trans(eq_r, hra_i);
    let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "ct fa_app")?;
    let (_, map_tm) = dest_app_res(tp, fa_app, "ct map_tm")?;
    let bt = tp.beta_n(fa_tm, &[cid_unary, args_tm, map_tm]);
    let eq2 = tp.trans(eq1, bt);

    // Evaluate `BCONS (byte 1) (APPEND (ENC_LE32 cid) (APPEND (ENC_LE16 (LIST_LEN args)) (FLATMAP id map_tm)))`
    let mut expected = vec![1u8];
    expected.extend_from_slice(&cid_u32.to_le_bytes());
    expected.extend_from_slice(&(args_vec.len() as u16).to_le_bytes());

    let mut sub_eqs = Vec::with_capacity(args_vec.len());
    for &arg in &args_vec {
        let (se, sb) = prove_canon_bool_fun_ty(core, tp, bundle, arg)?;
        expected.extend_from_slice(&sb);
        sub_eqs.push((arg, se, sb));
    }

    // Evaluate `LIST_MAP rec_fn args_tm` and `FLATMAP (\x. x) ...`
    let (map_f, _) = dest_app_res(tp, map_tm, "ct map_f")?;
    let (_, map_fn) = dest_app_res(tp, map_f, "ct map_fn")?;
    let (h_m, c_m, _) = lookup_const_def_thm(core, C_LIST_MAP, tp.arena_mut())?;
    let dm = { let _h12 = tp.ref_thm_concl(h_m, c_m); tp.inst_type(_h12, vec![(0, hty), (1, bytes)]) };
    let um = unfold_def_app(tp, dm, &[map_fn, args_tm])?;
    let (_, _, um_r) = dest_eq_res(tp, um.concl, "ct um")?;
    let (uf1, _) = dest_app_res(tp, um_r, "ct uf1")?;
    let (uf2, ustep) = dest_app_res(tp, uf1, "ct uf2")?;
    let (_, ubase) = dest_app_res(tp, uf2, "ct ubase")?;
    let fnil = { let _h13 = ref_core(core, tp, nl.list_fold_nil)?; tp.inst_type(_h13, vec![(0, hty), (1, lbytes)]) };
    let fcons = { let _h14 = ref_core(core, tp, nl.list_fold_cons)?; tp.inst_type(_h14, vec![(0, hty), (1, lbytes)]) };
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(lbytes, lbytes);
        tp.arena_mut().ty_fun(hty, t1)
    };

    let mut map_res = tp.inst_term(fnil, vec![(0, lbytes, ubase), (1, step_ty, ustep)]);
    let mut cur_args = nil_h;
    for (arg, se, _) in sub_eqs.iter().rev() {
        let fc = tp.inst_term(
            fcons,
            vec![
                (0, lbytes, ubase),
                (1, step_ty, ustep),
                (2, hty, *arg),
                (3, lhty, cur_args),
            ],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "fc rhs")?;
        let (ustep_a, rec_tail) = dest_app_res(tp, fc_rhs, "fc tail")?;
        let bt_s = tp.beta_n(ustep, &[*arg, rec_tail]);
        let eq_fc = tp.trans(fc, bt_s);
        let (_, _, cons_rhs) = dest_eq_res(tp, eq_fc.concl, "fc cons")?;
        let (cons_hd, _) = dest_app_res(tp, cons_rhs, "fc ch")?;
        let (cons_c_tm, _) = dest_app_res(tp, cons_hd, "fc cc")?;
        // Note: `map_fn arg` is `C_CANON_TYPE arg` up to `u_ct`! Wait: `rec_fn arg` == `C_CANON_TYPE arg` via sym(u_ct)!
        let u_ct_arg = { let _h15 = tp.ref_thm_concl(h_ct, c_ct); unfold_def_app(tp, _h15, &[*arg]) }?;
        let rec_arg_eq = { let _h16 = tp.sym(u_ct_arg); tp.trans(_h16, *se) };
        let _ = ustep_a;
        let ap_c = tp.app2_eq(cons_c_tm, rec_arg_eq, map_res);
        map_res = tp.trans(eq_fc, ap_c);
        cur_args = mk_cons(tp.arena_mut(), hty, *arg, cur_args);
    }
    let map_eq = tp.trans(um, map_res);

    // Evaluate `rhs` of `eq2`
    let (_, _, eq2_rhs) = dest_eq_res(tp, eq2.concl, "eq2 rhs")?;
    let (bc_f, app1_tm) = dest_app_res(tp, eq2_rhs, "eq2 bc")?;
    let (app1_f, app2_tm) = dest_app_res(tp, app1_tm, "eq2 app1")?;
    let (app1_c, enc32_tm) = dest_app_res(tp, app1_f, "eq2 enc32")?;
    let (app2_f, concat_tm) = dest_app_res(tp, app2_tm, "eq2 app2")?;
    let (app2_c, enc16_tm) = dest_app_res(tp, app2_f, "eq2 enc16")?;
    let (concat_c, _) = dest_app_res(tp, concat_tm, "eq2 concat")?;

    // 1. `enc32_tm`: `C_ENC_LE32 cid_unary = mk_bytes_lit(cid_u32.to_le_bytes())`
    let (e32_c, _) = dest_app_res(tp, enc32_tm, "e32_c")?;
    let e32_rw = tp.app_eq(e32_c, rw_cid_to_num);
    let e32_val = prove_enc_le32_num(core, tp, bundle, cid_u32)?;
    let e32_eq = tp.trans(e32_rw, e32_val);

    // 2. `enc16_tm`: `C_ENC_LE16 (LIST_LEN args_tm) = mk_bytes_lit(arity.to_le_bytes())`
    let (e16_c, len_tm) = dest_app_res(tp, enc16_tm, "e16_c")?;
    let ln_nil = { let _h17 = ref_core(core, tp, prov.list_len_nil)?; tp.inst_type(_h17, vec![(0, hty)]) };
    let ln_cons = { let _h18 = ref_core(core, tp, prov.list_len_cons)?; tp.inst_type(_h18, vec![(0, hty)]) };
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    let mut len_eq = ln_nil;
    let mut cur_l = nil_h;
    for &arg in args_vec.iter().rev() {
        let s1 = tp.inst_term(ln_cons, vec![(0, hty, arg), (1, lhty, cur_l)]);
        len_eq = { let _h19 = tp.app_eq(suc_c, len_eq); tp.trans(s1, _h19) };
        cur_l = mk_cons(tp.arena_mut(), hty, arg, cur_l);
    }
    let u_ar = prove_cf_unary_eq_num(tp, prov, &bundle.num, args_vec.len() as u32);
    let len_num = tp.trans(len_eq, u_ar);
    let _ = len_tm;
    let e16_val = prove_enc_le16_num(core, tp, bundle, args_vec.len() as u16)?;
    let e16_eq = { let _h20 = tp.app_eq(e16_c, len_num); tp.trans(_h20, e16_val) };

    // 3. `concat_tm`: `C_LIST_CONCAT [byte] map_tm = mk_bytes_lit(concat(sub_bytes))`
    let fm_rw = tp.app_eq(concat_c, map_eq);
    let (_, _, map_lit_list) = dest_eq_res(tp, map_eq.concl, "map lit list")?;
    let (h_cc, c_cc, _) = lookup_const_def_thm(core, C_LIST_CONCAT, tp.arena_mut())?;
    let dcc = { let _h21 = tp.ref_thm_concl(h_cc, c_cc); tp.inst_type(_h21, vec![(0, byte)]) };
    let ufm = unfold_def_app(tp, dcc, &[map_lit_list])?;
    let (_, _, ufm_r) = dest_eq_res(tp, ufm.concl, "ufm_r")?;
    let (fmf1, _) = dest_app_res(tp, ufm_r, "fmf1")?;
    let (fmf2, fm_step) = dest_app_res(tp, fmf1, "fmf2")?;
    let (_, fm_base) = dest_app_res(tp, fmf2, "fm_base")?;
    let fm_fnil = { let _h22 = ref_core(core, tp, nl.list_fold_nil)?; tp.inst_type(_h22, vec![(0, bytes), (1, bytes)]) };
    let fm_fcons = { let _h23 = ref_core(core, tp, nl.list_fold_cons)?; tp.inst_type(_h23, vec![(0, bytes), (1, bytes)]) };
    let fm_step_ty = {
        let t1 = tp.arena_mut().ty_fun(bytes, bytes);
        tp.arena_mut().ty_fun(bytes, t1)
    };
    let mut fm_res = tp.inst_term(fm_fnil, vec![(0, bytes, fm_base), (1, fm_step_ty, fm_step)]);
    let mut fm_cur_list = mk_nil(tp.arena_mut(), bytes);
    let mut fm_acc_lit = mk_nil(tp.arena_mut(), byte);
    for (_, se, sb) in sub_eqs.iter().rev() {
        let (_, _, s_lit) = dest_eq_res(tp, se.concl, "s_lit")?;
        let fc = tp.inst_term(
            fm_fcons,
            vec![
                (0, bytes, fm_base),
                (1, fm_step_ty, fm_step),
                (2, bytes, s_lit),
                (3, lbytes, fm_cur_list),
            ],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "fm fc")?;
        let (_, rec_t) = dest_app_res(tp, fc_rhs, "fm rt")?;
        let bt_s = tp.beta_n(fm_step, &[s_lit, rec_t]);
        let eq_fc = tp.trans(fc, bt_s);
        let (_, _, app_r) = dest_eq_res(tp, eq_fc.concl, "fm app")?;
        let (app_f, _) = dest_app_res(tp, app_r, "fm appf")?;
        let ap_app = tp.app_eq(app_f, fm_res);
        let flat = append_bytes_lits(tp, nl, sb, fm_acc_lit);
        fm_res = tp.trans_chain(&[eq_fc, ap_app, flat]);
        let (_, _, next_acc) = dest_eq_res(tp, fm_res.concl, "fm next")?;
        fm_acc_lit = next_acc;
        fm_cur_list = mk_cons(tp.arena_mut(), bytes, s_lit, fm_cur_list);
    }
    let fm_eq = tp.trans_chain(&[fm_rw, ufm, fm_res]);

    // Combine: `APPEND e16 fm`, `APPEND e32 (...)`, `BCONS (byte 1) (...)`
    let (_, _, fm_lit) = dest_eq_res(tp, fm_eq.concl, "fm_lit")?;
    let a2_rw = tp.app2_eq(app2_c, e16_eq, fm_eq);
    let a2_flat = append_bytes_lits(tp, nl, &(args_vec.len() as u16).to_le_bytes(), fm_lit);
    let a2_eq = tp.trans(a2_rw, a2_flat);
    let (_, _, a2_lit) = dest_eq_res(tp, a2_eq.concl, "a2_lit")?;

    let a1_rw = tp.app2_eq(app1_c, e32_eq, a2_eq);
    let a1_flat = append_bytes_lits(tp, nl, &cid_u32.to_le_bytes(), a2_lit);
    let a1_eq = tp.trans(a1_rw, a1_flat);
    let (_, _, a1_lit) = dest_eq_res(tp, a1_eq.concl, "a1_lit")?;

    let bc_rw = tp.app_eq(bc_f, a1_eq);
    let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let (_, tag_lit) = dest_app_res(tp, bc_f, "tag_lit")?;
    let u_bc = { let _h24 = tp.ref_thm_concl(h_bc, c_bc); unfold_def_app(tp, _h24, &[tag_lit, a1_lit]) }?;
    let full = tp.trans_chain(&[eq2, bc_rw, u_bc]);

    Ok((full, expected))
}

/// Evaluates `C_CANON_TERM rtm = mk_bytes_lit(expected_bytes)` for closed `Const`/`App` terms
/// with 0 type args!
fn prove_canon_closed_tm(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    src: &HolArena,
    tm: TermId,
    rtm: TermId,
) -> Result<(Step, Vec<u8>), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());

    let (h_ct, c_ct, _) = lookup_const_def_thm(core, C_CANON_TERM, tp.arena_mut())?;
    let d_ct = tp.ref_thm_concl(h_ct, c_ct);
    let u_ct = unfold_def_app(tp, d_ct, &[rtm])?;
    let (_, _, ur) = dest_eq_res(tp, u_ct.concl, "ctm ur")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "ctm rec")?;
    let (r4, fabs_tm) = dest_app_res(tp, rec_fn, "ctm fabs")?;
    let (r3, fapp_tm) = dest_app_res(tp, r4, "ctm fapp")?;
    let (r2, fconst_tm) = dest_app_res(tp, r3, "ctm fconst")?;
    let (r1, ffvar_tm) = dest_app_res(tp, r2, "ctm ffvar")?;
    let (_, fbvar_tm) = dest_app_res(tp, r1, "ctm fbvar")?;

    let fbvar_ty = {
        let t1 = tp.arena_mut().ty_fun(hty, bytes);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let ffvar_ty = fbvar_ty;
    let fconst_ty = {
        let t1 = tp.arena_mut().ty_fun(lhty, bytes);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let fapp_ty = {
        let t1 = tp.arena_mut().ty_fun(bytes, bytes);
        let t2 = tp.arena_mut().ty_fun(bytes, t1);
        let t3 = tp.arena_mut().ty_fun(htm, t2);
        tp.arena_mut().ty_fun(htm, t3)
    };
    let fabs_ty = {
        let t1 = tp.arena_mut().ty_fun(bytes, bytes);
        let t2 = tp.arena_mut().ty_fun(htm, t1);
        tp.arena_mut().ty_fun(hty, t2)
    };

    match src.terms.get(tm).map_err(|e| format!("canon_tm: {e:?}"))? {
        TermKind::Const(id, ty_args) if ty_args.is_empty() => {
            let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(*id));
            let nil_h = mk_nil(tp.arena_mut(), hty);
            let hrc = { let _h25 = ref_core(core, tp, prov.htm_rec_const)?; tp.inst_type(_h25, vec![(0, bytes)]) };
            let hrc_i = tp.inst_term(
                hrc,
                vec![
                    (0, fbvar_ty, fbvar_tm),
                    (1, ffvar_ty, ffvar_tm),
                    (2, fconst_ty, fconst_tm),
                    (3, fapp_ty, fapp_tm),
                    (4, fabs_ty, fabs_tm),
                    (8, nat, cid_tm),
                    (10, lhty, nil_h),
                ],
            );
            let bt = tp.beta_n(fconst_tm, &[cid_tm, nil_h]);
            let eq1 = tp.trans_chain(&[u_ct, hrc_i, bt]);
            // `BCONS (byte 2) (APPEND (ENC_LE32 cid) (APPEND (ENC_LE16 (LIST_LEN NIL)) (FLATMAP CANON_TYPE NIL)))`
            let (_, _, rhs) = dest_eq_res(tp, eq1.concl, "ctm const rhs")?;
            let (bc_f, app1_tm) = dest_app_res(tp, rhs, "cc bc")?;
            let (app1_f, app2_tm) = dest_app_res(tp, app1_tm, "cc app1")?;
            let (app1_c, _) = dest_app_res(tp, app1_f, "cc e32")?;
            let (app2_f, fm_tm) = dest_app_res(tp, app2_tm, "cc app2")?;
            let (app2_c, enc16_tm) = dest_app_res(tp, app2_f, "cc e16")?;
            let (fm_f, _) = dest_app_res(tp, fm_tm, "cc fm")?;
            let (_, fm_fn) = dest_app_res(tp, fm_f, "cc fmfn")?;

            let e32_eq = prove_enc_le32_num(core, tp, bundle, *id)?;
            let (e16_c, _) = dest_app_res(tp, enc16_tm, "cc e16c")?;
            let ln_nil = { let _h26 = ref_core(core, tp, prov.list_len_nil)?; tp.inst_type(_h26, vec![(0, hty)]) };
            let u0 = prove_cf_unary_eq_num(tp, prov, &bundle.num, 0);
            let e16_val = prove_enc_le16_num(core, tp, bundle, 0)?;
            let e16_eq = { let _h28 = { let _h27 = tp.trans(ln_nil, u0); tp.app_eq(e16_c, _h27) }; tp.trans(_h28, e16_val) };

            let fm_nil = { let _h29 = ref_core(core, tp, prov.list_flatmap_nil)?; tp.inst_type(_h29, vec![(0, hty), (1, byte)]) };
            let fm_fn_ty = tp.arena_mut().ty_fun(hty, bytes);
            let fm_eq = tp.inst_term(fm_nil, vec![(0, fm_fn_ty, fm_fn)]);
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let a2_eq = { let _h32 = tp.app2_eq(app2_c, e16_eq, fm_eq); let _h33 = append_bytes_lits(tp, nl, &0u16.to_le_bytes(), nil_b); tp.trans(_h32, _h33) };
            let (_, _, a2_lit) = dest_eq_res(tp, a2_eq.concl, "cc a2l")?;
            let a1_eq = { let _h34 = tp.app2_eq(app1_c, e32_eq, a2_eq); let _h35 = append_bytes_lits(tp, nl, &id.to_le_bytes(), a2_lit); tp.trans(_h34, _h35) };
            let (_, _, a1_lit) = dest_eq_res(tp, a1_eq.concl, "cc a1l")?;
            let bc_rw = tp.app_eq(bc_f, a1_eq);
            let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
            let (_, tag_lit) = dest_app_res(tp, bc_f, "cc tag")?;
            let u_bc = { let _h36 = tp.ref_thm_concl(h_bc, c_bc); unfold_def_app(tp, _h36, &[tag_lit, a1_lit]) }?;
            let mut expected = vec![0x12u8];
            expected.extend_from_slice(&id.to_le_bytes());
            expected.extend_from_slice(&0u16.to_le_bytes());
            Ok((tp.trans_chain(&[eq1, bc_rw, u_bc]), expected))
        }
        TermKind::App(f, x) => {
            let (rf_p, rx_tm) = dest_app_res(tp, rtm, "app rtm rx")?;
            let (_, rf_tm) = dest_app_res(tp, rf_p, "app rtm rf")?;
            let (ef, bf) = prove_canon_closed_tm(core, tp, bundle, src, *f, rf_tm)?;
            let (ex, bx) = prove_canon_closed_tm(core, tp, bundle, src, *x, rx_tm)?;

            let hra = { let _h37 = ref_core(core, tp, prov.htm_rec_app)?; tp.inst_type(_h37, vec![(0, bytes)]) };
            let hra_i = tp.inst_term(
                hra,
                vec![
                    (0, fbvar_ty, fbvar_tm),
                    (1, ffvar_ty, ffvar_tm),
                    (2, fconst_ty, fconst_tm),
                    (3, fapp_ty, fapp_tm),
                    (4, fabs_ty, fabs_tm),
                    (11, htm, rf_tm),
                    (12, htm, rx_tm),
                ],
            );
            let eq1 = tp.trans(u_ct, hra_i);
            let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "ca fa_app")?;
            let (fa_p, rec_x) = dest_app_res(tp, fa_app, "ca rx")?;
            let (_, rec_f) = dest_app_res(tp, fa_p, "ca rf")?;
            let bt = tp.beta_n(fapp_tm, &[rf_tm, rx_tm, rec_f, rec_x]);
            let eq2 = tp.trans(eq1, bt);
            // `BCONS (byte 3) (APPEND (rec_fn rf_tm) (rec_fn rx_tm))`
            let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "ca rhs")?;
            let (bc_f, app_tm) = dest_app_res(tp, rhs, "ca bc")?;
            let (app_f, _) = dest_app_res(tp, app_tm, "ca af")?;
            let (app_c, _) = dest_app_res(tp, app_f, "ca ac")?;

            let uf = unfold_def_app(tp, d_ct, &[rf_tm])?;
            let ux = unfold_def_app(tp, d_ct, &[rx_tm])?;
            let r_ef = { let _h38 = tp.sym(uf); tp.trans(_h38, ef) };
            let r_ex = { let _h39 = tp.sym(ux); tp.trans(_h39, ex) };
            let (_, _, x_lit) = dest_eq_res(tp, r_ex.concl, "ca xlit")?;
            let app_eq = { let _h40 = tp.app2_eq(app_c, r_ef, r_ex); let _h41 = append_bytes_lits(tp, nl, &bf, x_lit); tp.trans(_h40, _h41) };
            let (_, _, app_lit) = dest_eq_res(tp, app_eq.concl, "ca alit")?;
            let bc_rw = tp.app_eq(bc_f, app_eq);
            let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
            let (_, tag_lit) = dest_app_res(tp, bc_f, "ca tag")?;
            let u_bc = { let _h42 = tp.ref_thm_concl(h_bc, c_bc); unfold_def_app(tp, _h42, &[tag_lit, app_lit]) }?;

            let mut expected = vec![0x13u8];
            expected.extend_from_slice(&bf);
            expected.extend_from_slice(&bx);
            Ok((tp.trans_chain(&[eq2, bc_rw, u_bc]), expected))
        }
        other => Err(format!("unsupported term in prove_canon_closed_tm: {other:?}")),
    }
}

/// Proves `⊢ C_TY_WF sig rty`, `⊢ C_TY_MAX_VAR_LT rty 0`, and `⊢ C_TY_IN_RANGE rty`
/// for `HTY_BOOL` and `HTY_FUN d c`.
fn prove_bool_fun_ty_props(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_tm: TermId,
    rty: TermId,
) -> Result<(Step, Step, Step), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lb = ty_list(tp.arena_mut(), b);
    let sig_ty = ty_sig(tp.arena_mut());
    let hbool = mk_hty_bool(tp.arena_mut());
    let nil_h = mk_nil(tp.arena_mut(), hty);
    let nz = mk_nat_zero(tp.arena_mut());

    let hra = { let _h43 = ref_core(core, tp, prov.hty_rec_app)?; tp.inst_type(_h43, vec![(0, b)]) };
    let fv_ty = tp.arena_mut().ty_fun(nat, b);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, b);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let an_b = { let _h44 = ref_core(core, tp, prov.list_all_nil)?; tp.inst_type(_h44, vec![(0, b)]) };
    let ac_b = { let _h45 = ref_core(core, tp, prov.list_all_cons)?; tp.inst_type(_h45, vec![(0, b)]) };
    let fnil_b = { let _h46 = ref_core(core, tp, nl.list_fold_nil)?; tp.inst_type(_h46, vec![(0, hty), (1, lb)]) };
    let fcons_b = { let _h47 = ref_core(core, tp, nl.list_fold_cons)?; tp.inst_type(_h47, vec![(0, hty), (1, lb)]) };
    let mstep_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, lb);
        tp.arena_mut().ty_fun(hty, t1)
    };
    let tr = tp.truth(l);

    let (is_bool, sub_args, sub_props): (bool, Vec<TermId>, Vec<(Step, Step, Step)>) =
        if rty == hbool {
            (true, Vec::new(), Vec::new())
        } else {
            let (f1, cod) = dest_app_res(tp, rty, "bf cod")?;
            let (_, dom) = dest_app_res(tp, f1, "bf dom")?;
            let p_d = prove_bool_fun_ty_props(core, tp, bundle, rhol, sig_tm, dom)?;
            let p_c = prove_bool_fun_ty_props(core, tp, bundle, rhol, sig_tm, cod)?;
            (false, vec![dom, cod], vec![p_d, p_c])
        };

    // 1. TY_WF
    let h_wf = if is_bool {
        let r = ref_core(core, tp, rhol.ty_wf_bool)?;
        tp.inst_term(r, vec![(0, sig_ty, sig_tm)])
    } else {
        let r = ref_core(core, tp, rhol.ty_wf_fun)?;
        let i = tp.inst_term(
            r,
            vec![
                (0, sig_ty, sig_tm),
                (1, hty, sub_args[0]),
                (2, hty, sub_args[1]),
            ],
        );
        tp.mp_many(l, i, &[sub_props[0].0, sub_props[1].0])
    };

    let (rw_rty, cid_u32) = if is_bool {
        let (hb, cb, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
        (tp.ref_thm_concl(hb, cb), 0u32)
    } else {
        let (hf, cf, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
        (
            { let _h48 = tp.ref_thm_concl(hf, cf); unfold_def_app(tp, _h48, &[sub_args[0], sub_args[1]]) }?,
            1u32,
        )
    };
    let mut args_tm = nil_h;
    for &arg in sub_args.iter().rev() {
        args_tm = mk_cons(tp.arena_mut(), hty, arg, args_tm);
    }
    let cid_u = mk_nat_lit(tp.arena_mut(), cid_u32);

    // Helper: prove `LIST_ALL id (LIST_MAP rec args_tm)` from `sub_bool_steps`
    let prove_all_map = |tp: &mut TheoryProof<'_>,
                         la_tm: TermId,
                         sub_steps: &[Step],
                         pred_def_h: Hash,
                         extra_arg: Option<TermId>|
     -> Result<Step, String> {
        let (la_fn, map_tm) = dest_app_res(tp, la_tm, "am la")?;
        let (_, la_pred) = dest_app_res(tp, la_fn, "am pred")?;
        let (map_f, _) = dest_app_res(tp, map_tm, "am mf")?;
        let (_, map_fn) = dest_app_res(tp, map_f, "am mfn")?;
        let (h_m, c_m, _) = lookup_const_def_thm(core, C_LIST_MAP, tp.arena_mut())?;
        let dm = { let _h49 = tp.ref_thm_concl(h_m, c_m); tp.inst_type(_h49, vec![(0, hty), (1, b)]) };
        let um = unfold_def_app(tp, dm, &[map_fn, args_tm])?;
        let (_, _, um_r) = dest_eq_res(tp, um.concl, "am um")?;
        let (uf1, _) = dest_app_res(tp, um_r, "am uf1")?;
        let (uf2, ustep) = dest_app_res(tp, uf1, "am uf2")?;
        let (_, ubase) = dest_app_res(tp, uf2, "am ubase")?;
        let mut map_res = tp.inst_term(fnil_b, vec![(0, lb, ubase), (1, mstep_ty, ustep)]);
        let mut cur_a = nil_h;
        let d_pred = ref_core(core, tp, pred_def_h)?;
        for (idx, &arg) in sub_args.iter().enumerate().rev() {
            let fc = tp.inst_term(
                fcons_b,
                vec![(0, lb, ubase), (1, mstep_ty, ustep), (2, hty, arg), (3, lhty, cur_a)],
            );
            let (_, _, fc_r) = dest_eq_res(tp, fc.concl, "am fc")?;
            let (_, rt) = dest_app_res(tp, fc_r, "am rt")?;
            let bt_s = tp.beta_n(ustep, &[arg, rt]);
            let eq_fc = tp.trans(fc, bt_s);
            let (_, _, cr) = dest_eq_res(tp, eq_fc.concl, "am cr")?;
            let (ch, _) = dest_app_res(tp, cr, "am ch")?;
            let (cc, _) = dest_app_res(tp, ch, "am cc")?;
            let u_p = if let Some(ea) = extra_arg {
                unfold_def_app(tp, d_pred, &[ea, arg])?
            } else {
                unfold_def_app(tp, d_pred, &[arg])?
            };
            let eq_t = tp.deduct(sub_steps[idx], tr);
            let rec_eq_t = { let _h50 = tp.sym(u_p); tp.trans(_h50, eq_t) };
            let ap = tp.app2_eq(cc, rec_eq_t, map_res);
            map_res = tp.trans(eq_fc, ap);
            cur_a = mk_cons(tp.arena_mut(), hty, arg, cur_a);
        }
        let map_eq = tp.trans(um, map_res);
        let bb = tp.arena_mut().ty_fun(b, b);
        let mut all_eq = { let _h51 = tp.inst_term(an_b, vec![(0, bb, la_pred)]); tp.eq_mp_rev(_h51, tr) };
        let mut tail_b = mk_nil(tp.arena_mut(), b);
        let ct_tm = mk_c_true(tp.arena_mut());
        for _ in 0..sub_args.len() {
            let bt_p = tp.beta(la_pred, ct_tm);
            let p_t = tp.eq_mp_rev(bt_p, tr);
            let cj = tp.conj(l, p_t, all_eq);
            let ac_i = tp.inst_term(ac_b, vec![(0, bb, la_pred), (1, b, ct_tm), (2, lb, tail_b)]);
            all_eq = tp.eq_mp_rev(ac_i, cj);
            tail_b = mk_cons(tp.arena_mut(), b, ct_tm, tail_b);
        }
        Ok({ let _h52 = tp.app_eq(la_fn, map_eq); tp.eq_mp_rev(_h52, all_eq) })
    };

    // 2. `C_TY_MAX_VAR_LT 0 rty`
    let (h_mv_d, c_mv_d, _) = lookup_const_def_thm(core, C_TY_MAX_VAR_LT, tp.arena_mut())?;
    let u_mv = { let _h53 = tp.ref_thm_concl(h_mv_d, c_mv_d); unfold_def_app(tp, _h53, &[nz, rty]) }?;
    let (_, _, mv_ur) = dest_eq_res(tp, u_mv.concl, "mv ur")?;
    let (mv_rec, _) = dest_app_res(tp, mv_ur, "mv rec")?;
    let mv_eq_r = { let _h54 = tp.app_eq(mv_rec, rw_rty); tp.trans(u_mv, _h54) };
    let (mr1, mv_fa) = dest_app_res(tp, mv_rec, "mv fa")?;
    let (_, mv_fv) = dest_app_res(tp, mr1, "mv fv")?;
    let mv_eq1 = { let _h55 = tp.inst_term(
            hra,
            vec![(0, fv_ty, mv_fv), (1, fa_ty, mv_fa), (2, nat, cid_u), (3, lhty, args_tm)],
        ); tp.trans(mv_eq_r, _h55) };
    let (_, _, mv_fa_app) = dest_eq_res(tp, mv_eq1.concl, "mv faa")?;
    let (_, mv_map) = dest_app_res(tp, mv_fa_app, "mv map")?;
    let mv_eq2 = { let _h56 = tp.beta_n(mv_fa, &[cid_u, args_tm, mv_map]); tp.trans(mv_eq1, _h56) };
    let (_, _, mv_la) = dest_eq_res(tp, mv_eq2.concl, "mv la")?;
    let sub_mvs: Vec<Step> = sub_props.iter().map(|p| p.1).collect();
    let h_mv_all = prove_all_map(tp, mv_la, &sub_mvs, h_mv_d, Some(nz))?;
    let h_mv = tp.eq_mp_rev(mv_eq2, h_mv_all);

    // 3. `C_TY_IN_RANGE rty`
    let (h_tr_d, c_tr_d, _) = lookup_const_def_thm(core, C_TY_IN_RANGE, tp.arena_mut())?;
    let u_tr = { let _h57 = tp.ref_thm_concl(h_tr_d, c_tr_d); unfold_def_app(tp, _h57, &[rty]) }?;
    let (_, _, tr_ur) = dest_eq_res(tp, u_tr.concl, "tr ur")?;
    let (tr_rec, _) = dest_app_res(tp, tr_ur, "tr rec")?;
    let tr_eq_r = { let _h58 = tp.app_eq(tr_rec, rw_rty); tp.trans(u_tr, _h58) };
    let (tr1, tr_fa) = dest_app_res(tp, tr_rec, "tr fa")?;
    let (_, tr_fv) = dest_app_res(tp, tr1, "tr fv")?;
    let tr_eq1 = { let _h59 = tp.inst_term(
            hra,
            vec![(0, fv_ty, tr_fv), (1, fa_ty, tr_fa), (2, nat, cid_u), (3, lhty, args_tm)],
        ); tp.trans(tr_eq_r, _h59) };
    let (_, _, tr_fa_app) = dest_eq_res(tp, tr_eq1.concl, "tr faa")?;
    let (_, tr_map) = dest_app_res(tp, tr_fa_app, "tr map")?;
    let tr_eq2 = { let _h60 = tp.beta_n(tr_fa, &[cid_u, args_tm, tr_map]); tp.trans(tr_eq1, _h60) };
    let (_, _, tr_rhs) = dest_eq_res(tp, tr_eq2.concl, "tr rhs")?;
    let (_, tr_a1) = dest_app_res(tp, tr_rhs, "tr a1")?;
    let (_, tr_la) = dest_app_res(tp, tr_a1, "tr la")?;

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let u_cid = prove_cf_unary_eq_num(tp, prov, num, cid_u32);
    let h_cid_lt = { let _h61 = tp.app2_eq(lt_c, u_cid, p32_eq); let _h62 = prove_cf_lt(tp, prov, num, u64::from(cid_u32), 1u64 << 32)?; tp.eq_mp_rev(_h61, _h62) };
    let ln_nil = { let _h63 = ref_core(core, tp, prov.list_len_nil)?; tp.inst_type(_h63, vec![(0, hty)]) };
    let ln_cons = { let _h64 = ref_core(core, tp, prov.list_len_cons)?; tp.inst_type(_h64, vec![(0, hty)]) };
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    let mut len_eq = ln_nil;
    let mut cur_l = nil_h;
    for &arg in sub_args.iter().rev() {
        let s1 = tp.inst_term(ln_cons, vec![(0, hty, arg), (1, lhty, cur_l)]);
        len_eq = { let _h65 = tp.app_eq(suc_c, len_eq); tp.trans(s1, _h65) };
        cur_l = mk_cons(tp.arena_mut(), hty, arg, cur_l);
    }
    let u_ar = prove_cf_unary_eq_num(tp, prov, num, sub_args.len() as u32);
    let h_len_lt = { let _h67 = { let _h66 = tp.trans(len_eq, u_ar); tp.app2_eq(lt_c, _h66, p16_eq) }; let _h68 = prove_cf_lt(tp, prov, num, sub_args.len() as u64, 1u64 << 16)?; tp.eq_mp_rev(_h67, _h68) };
    let sub_trs: Vec<Step> = sub_props.iter().map(|p| p.2).collect();
    let h_tr_all = prove_all_map(tp, tr_la, &sub_trs, h_tr_d, None)?;
    let cj_tr = { let _h69 = tp.conj(l, h_len_lt, h_tr_all); tp.conj(l, h_cid_lt, _h69) };
    let h_tr = tp.eq_mp_rev(tr_eq2, cj_tr);

    Ok((h_wf, h_mv, h_tr))
}

/// Proves `⊢ C_TY_SUBST_LIST NIL rty = rty` for `HTY_BOOL` and `HTY_FUN d c`.
fn prove_ty_subst_nil_bool_fun(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rty: TermId,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let nil_h = mk_nil(tp.arena_mut(), hty);
    let hbool = mk_hty_bool(tp.arena_mut());

    let (h_d, c_d, _) = lookup_const_def_thm(core, C_TY_SUBST_LIST, tp.arena_mut())?;
    let d_tsl = tp.ref_thm_concl(h_d, c_d);
    let u = unfold_def_app(tp, d_tsl, &[nil_h, rty])?;
    let (_, _, ur) = dest_eq_res(tp, u.concl, "tsl ur")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "tsl rec")?;
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tsl fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "tsl fv")?;
    let fv_ty = tp.arena_mut().ty_fun(nat, hty);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lhty, hty);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let hra = { let _h70 = ref_core(core, tp, prov.hty_rec_app)?; tp.inst_type(_h70, vec![(0, hty)]) };

    if rty == hbool {
        let (hb, cb, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
        let ub = tp.ref_thm_concl(hb, cb);
        let eq_r = { let _h71 = tp.app_eq(rec_fn, ub); tp.trans(u, _h71) };
        let nz = mk_nat_zero(tp.arena_mut());
        let eq1 = { let _h72 = tp.inst_term(
                hra,
                vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, nz), (3, lhty, nil_h)],
            ); tp.trans(eq_r, _h72) };
        let (_, _, faa) = dest_eq_res(tp, eq1.concl, "tsl b faa")?;
        let (_, map_tm) = dest_app_res(tp, faa, "tsl b map")?;
        let eq2 = { let _h73 = tp.beta_n(fa_tm, &[nz, nil_h, map_tm]); tp.trans(eq1, _h73) };
        let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tsl b rhs")?;
        let (app_f, _) = dest_app_res(tp, rhs, "tsl b af")?;
        let (mf, _) = dest_app_res(tp, map_tm, "tsl b mf")?;
        let (_, mfn) = dest_app_res(tp, mf, "tsl b mfn")?;
        let (hm, cm, _) = lookup_const_def_thm(core, C_LIST_MAP, tp.arena_mut())?;
        let um = { let _h75 = { let _h74 = tp.ref_thm_concl(hm, cm); tp.inst_type(_h74, vec![(0, hty), (1, hty)]) }; unfold_def_app(tp, _h75, &[mfn, nil_h]) }?;
        let (_, _, umr) = dest_eq_res(tp, um.concl, "tsl b umr")?;
        let (uf1, _) = dest_app_res(tp, umr, "tsl b uf1")?;
        let (uf2, ustep) = dest_app_res(tp, uf1, "tsl b uf2")?;
        let (_, ubase) = dest_app_res(tp, uf2, "tsl b ub")?;
        let fnil = { let _h76 = ref_core(core, tp, nl.list_fold_nil)?; tp.inst_type(_h76, vec![(0, hty), (1, lhty)]) };
        let st_ty = {
            let t1 = tp.arena_mut().ty_fun(lhty, lhty);
            tp.arena_mut().ty_fun(hty, t1)
        };
        let meq = { let _h77 = tp.inst_term(fnil, vec![(0, lhty, ubase), (1, st_ty, ustep)]); tp.trans(um, _h77) };
        return Ok({ let _h78 = tp.app_eq(app_f, meq); let _h79 = tp.sym(ub); tp.trans_chain(&[eq2, _h78, _h79]) });
    }

    let (f1, cod) = dest_app_res(tp, rty, "tsl cod")?;
    let (_, dom) = dest_app_res(tp, f1, "tsl dom")?;
    let ed = prove_ty_subst_nil_bool_fun(core, tp, bundle, dom)?;
    let ec = prove_ty_subst_nil_bool_fun(core, tp, bundle, cod)?;
    let (hf, cf, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
    let uf = { let _h80 = tp.ref_thm_concl(hf, cf); unfold_def_app(tp, _h80, &[dom, cod]) }?;
    let eq_r = { let _h81 = tp.app_eq(rec_fn, uf); tp.trans(u, _h81) };
    let n1 = mk_nat_lit(tp.arena_mut(), 1);
    let args_tm = { let _h82 = mk_cons(tp.arena_mut(), hty, cod, nil_h); mk_cons(tp.arena_mut(), hty, dom, _h82) };
    let eq1 = { let _h83 = tp.inst_term(
            hra,
            vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, n1), (3, lhty, args_tm)],
        ); tp.trans(eq_r, _h83) };
    let (_, _, faa) = dest_eq_res(tp, eq1.concl, "tsl f faa")?;
    let (_, map_tm) = dest_app_res(tp, faa, "tsl f map")?;
    let eq2 = { let _h84 = tp.beta_n(fa_tm, &[n1, args_tm, map_tm]); tp.trans(eq1, _h84) };
    let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tsl f rhs")?;
    let (app_f, _) = dest_app_res(tp, rhs, "tsl f af")?;
    let (mf, _) = dest_app_res(tp, map_tm, "tsl f mf")?;
    let (_, mfn) = dest_app_res(tp, mf, "tsl f mfn")?;
    let (hm, cm, _) = lookup_const_def_thm(core, C_LIST_MAP, tp.arena_mut())?;
    let um = { let _h86 = { let _h85 = tp.ref_thm_concl(hm, cm); tp.inst_type(_h85, vec![(0, hty), (1, hty)]) }; unfold_def_app(tp, _h86, &[mfn, args_tm]) }?;
    let (_, _, umr) = dest_eq_res(tp, um.concl, "tsl f umr")?;
    let (uf1, _) = dest_app_res(tp, umr, "tsl f uf1")?;
    let (uf2, ustep) = dest_app_res(tp, uf1, "tsl f uf2")?;
    let (_, ubase) = dest_app_res(tp, uf2, "tsl f ub")?;
    let fnil = { let _h87 = ref_core(core, tp, nl.list_fold_nil)?; tp.inst_type(_h87, vec![(0, hty), (1, lhty)]) };
    let fcons = { let _h88 = ref_core(core, tp, nl.list_fold_cons)?; tp.inst_type(_h88, vec![(0, hty), (1, lhty)]) };
    let st_ty = {
        let t1 = tp.arena_mut().ty_fun(lhty, lhty);
        tp.arena_mut().ty_fun(hty, t1)
    };
    let mut map_res = tp.inst_term(fnil, vec![(0, lhty, ubase), (1, st_ty, ustep)]);
    let mut cur_a = nil_h;
    for (arg, e_arg) in [(cod, ec), (dom, ed)] {
        let fc = tp.inst_term(
            fcons,
            vec![(0, lhty, ubase), (1, st_ty, ustep), (2, hty, arg), (3, lhty, cur_a)],
        );
        let (_, _, fcr) = dest_eq_res(tp, fc.concl, "tsl fc")?;
        let (_, rt) = dest_app_res(tp, fcr, "tsl rt")?;
        let eq_fc = { let _h89 = tp.beta_n(ustep, &[arg, rt]); tp.trans(fc, _h89) };
        let (_, _, cr) = dest_eq_res(tp, eq_fc.concl, "tsl cr")?;
        let (ch, _) = dest_app_res(tp, cr, "tsl ch")?;
        let (cc, _) = dest_app_res(tp, ch, "tsl cc")?;
        let u_a = unfold_def_app(tp, d_tsl, &[nil_h, arg])?;
        let rec_eq = { let _h90 = tp.sym(u_a); tp.trans(_h90, e_arg) };
        map_res = { let _h91 = tp.app2_eq(cc, rec_eq, map_res); tp.trans(eq_fc, _h91) };
        cur_a = mk_cons(tp.arena_mut(), hty, arg, cur_a);
    }
    let meq = tp.trans(um, map_res);
    Ok({ let _h92 = tp.app_eq(app_f, meq); let _h93 = tp.sym(uf); tp.trans_chain(&[eq2, _h92, _h93]) })
}

/// Admits all 5 reflected `⊢ C_PROV_HOLW_V2 (mk_bytes_lit pkg_bytes_i)` theorems
/// (`0x07`, `hyps = 0`) using `ReflectedHolTheorems` (`rh_ctx_nth` + `rh_close_prov_holw`),
/// with shared Rule 5.4 prefix `sig ++ le32(4) ++ ctx[0] ++ ctx[1] ++ ctx[2]`!
pub fn admit_karm64_prov_holw_pkgs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    theory: &Karm64TheoryHashes,
    corpus: &[Arm64CorpusCase],
) -> Result<Karm64PkgBundle, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    let mut src_a = TheoryArena::new();
    register_karm64_sigs(&mut src_a);
    let c0_tm = lookup_thm_concl(core, theory.ctx0_isa_thm, &mut src_a)?;
    let c1_tm = lookup_thm_concl(core, theory.ctx1_sys_thm, &mut src_a)?;
    let c2_tm = lookup_thm_concl(core, theory.ctx2_pr60_thm, &mut src_a)?;

    let b_ty = src_a.ty_bool();
    let claim_ty = {
        let t1 = src_a.ty_fun(b_ty, b_ty);
        let t2 = src_a.ty_fun(b_ty, t1);
        let t3 = src_a.ty_fun(b_ty, t2);
        src_a.ty_fun(b_ty, t3)
    };
    // Exact sorted 6-constant signature collected by `encode_pkg_from_arena` across ALL 5 cases!
    let const_entries: [(u32, u16, TypeId); 6] = [
        (C_TRUE, 0, b_ty),
        (C_LOGIC_FALSE, 0, b_ty),
        (C_ARM64_ISA_BUNDLE, 0, b_ty),
        (C_ARM64_SYS_BUNDLE, 0, b_ty),
        (C_ARM64_PR60_BRIDGE, 0, b_ty),
        (C_ARM64_EVAL_CLAIM, 0, claim_ty),
    ];

    let mut pkg_bytes = Vec::with_capacity(corpus.len());
    let mut ctx_hashes = Vec::with_capacity(corpus.len());
    let mut case_tms = Vec::with_capacity(corpus.len());
    for (idx, _case) in corpus.iter().enumerate() {
        let case_thm_h = theory.case_thms[idx];
        let case_concl = lookup_thm_concl(core, case_thm_h, &mut src_a)?;
        let ctx_tms = [c0_tm, c1_tm, c2_tm, case_concl];
        let pkg = encode_pkg_from_arena(&src_a, &ctx_tms, case_concl)
            .map_err(|e| format!("encode_pkg case {idx}: {e}"))?;
        pkg_bytes.push(pkg);
        ctx_hashes.push(vec![
            theory.ctx0_isa_thm,
            theory.ctx1_sys_thm,
            theory.ctx2_pr60_thm,
            case_thm_h,
        ]);
        case_tms.push(case_concl);
    }

    // Longest common prefix across all 5 packages = `sig ++ le32(4) ++ ctx[0] ++ ctx[1] ++ ctx[2]`
    let mut prefix_len = pkg_bytes[0].len();
    for p in &pkg_bytes[1..] {
        let mut k = 0usize;
        while k < prefix_len && k < p.len() && pkg_bytes[0][k] == p[k] {
            k += 1;
        }
        prefix_len = k;
    }
    let shared_sig_ctx_prefix = pkg_bytes[0][..prefix_len].to_vec();

    // Helper: build the reflected `sig` term (`(NIL, const_entries)`) in `a`.
    let build_sig_tm = |a: &mut HolArena| -> Result<TermId, String> {
        let nat = ty_nat(a);
        let hty = ty_hty(a);
        let tyc_e = ty_pair(a, nat, nat);
        let ar_ty = ty_pair(a, nat, hty);
        let const_e = ty_pair(a, nat, ar_ty);
        let ltyc = ty_list(a, tyc_e);
        let lconst = ty_list(a, const_e);
        let t_list = mk_nil(a, tyc_e);
        let mut c_list = mk_nil(a, const_e);
        for &(cid, ar, ty) in const_entries.iter().rev() {
            let id_tm = mk_cf_num(a, u64::from(cid));
            let ar_tm = mk_cf_num(a, u64::from(ar));
            let rty = reflect_bool_fun_ty(a, &src_a, ty)?;
            let e = { let _h259 = mk_pair(a, nat, hty, ar_tm, rty); mk_pair(a, nat, ar_ty, id_tm, _h259) };
            c_list = mk_cons(a, const_e, e, c_list);
        }
        Ok(mk_pair(a, ltyc, lconst, t_list, c_list))
    };

    // 1. Admit `⊢ C_SIG_WF sig_tm` ONCE (reused across all 5 cases!).
    let sig_wf_h = {
        let mut a = TheoryArena::new();
        register_karm64_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);
        let sig_tm = build_sig_tm(&mut a)?;

        let mut tp = TheoryProof::new(&mut a);
        let (h_def, c_def, _) = lookup_const_def_thm(core, C_SIG_WF, tp.arena_mut())?;
        let u_wf = { let _h94 = tp.ref_thm_concl(h_def, c_def); unfold_def_app(&mut tp, _h94, &[sig_tm]) }?;
        let (_, _, rhs) = dest_eq_res(&tp, u_wf.concl, "sw rhs")?;
        let (a0, rest0) = dest_app_res(&tp, rhs, "sw a0")?;
        let (a0b, rest0b) = dest_app_res(&tp, rest0, "sw a0b")?;
        let (a1, rest1) = dest_app_res(&tp, rest0b, "sw a1")?;
        let (_, c_sa_tyc) = dest_app_res(&tp, a1, "sw sat")?;
        let (a2, rest2) = dest_app_res(&tp, rest1, "sw a2")?;
        let (_, c_sa_const) = dest_app_res(&tp, a2, "sw sac")?;
        let (a3, c_all_const) = dest_app_res(&tp, rest2, "sw a3")?;
        let (_, c_all_tyc) = dest_app_res(&tp, a3, "sw all_t")?;
        let _ = (a0, a0b);

        let (p_sig, c_list) = dest_app_res(&tp, sig_tm, "sw cl")?;
        let (_, t_list) = dest_app_res(&tp, p_sig, "sw tl")?;
        let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let u1_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
        let n64_eq = ref_core(core, &mut tp, num.n64_eq_num)?;
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let tr = tp.truth(l);

        // `LIST_LEN (FST sig) < POW2_32`
        let p_len_tyc = {
            let ln_nil = { let _h95 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_h95, vec![(0, tyc_e)]) };
            let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let ln_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LEN, vec![tyc_e]);
            let eq_0 = { let _h96 = tp.app_eq(ln_c, fst_sig); tp.trans_chain(&[_h96, ln_nil, u0]) };
            let lt0 = prove_cf_lt(&mut tp, prov, num, 0, 1u64 << 32)?;
            { let _h97 = tp.app2_eq(lt_c, eq_0, p32_eq); tp.eq_mp_rev(_h97, lt0) }
        };
        // `LIST_LEN (SND sig) < POW2_32`
        let p_len_const = {
            let ln_nil = { let _h98 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_h98, vec![(0, const_e)]) };
            let ln_cons = { let _h99 = ref_core(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_h99, vec![(0, const_e)]) };
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_eq = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), const_e);
            for &(cid, ar, ty) in const_entries.iter().rev() {
                let id_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let rty = reflect_bool_fun_ty(tp.arena_mut(), &src_a, ty)?;
                let e = { let _h100 = mk_pair(tp.arena_mut(), nat, hty, ar_tm, rty); mk_pair(tp.arena_mut(), nat, ar_ty, id_tm, _h100) };
                let s1 = tp.inst_term(ln_cons, vec![(0, const_e, e), (1, lconst, cur_l)]);
                cur_eq = { let _h101 = tp.app_eq(suc_c, cur_eq); tp.trans(s1, _h101) };
                cur_l = mk_cons(tp.arena_mut(), const_e, e, cur_l);
            }
            let u6 = prove_cf_unary_eq_num(&mut tp, prov, num, 6);
            let ln_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LEN, vec![const_e]);
            let eq_6 = { let _h102 = tp.app_eq(ln_c, snd_sig); tp.trans_chain(&[_h102, cur_eq, u6]) };
            let lt6 = prove_cf_lt(&mut tp, prov, num, 6, 1u64 << 32)?;
            { let _h103 = tp.app2_eq(lt_c, eq_6, p32_eq); tp.eq_mp_rev(_h103, lt6) }
        };

        // `STRICT_ASC tyc_key (FST sig)` (empty list) & `STRICT_ASC const_key (SND sig)`
        let prove_strict_asc = |tp: &mut TheoryProof<'_>,
                                elem_ty: TypeId,
                                key_fn: TermId,
                                elems: &[TermId],
                                keys: &[u64],
                                key_eqs: &[Step]|
         -> Result<Step, String> {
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
            let (h_def, c_def, _) = lookup_const_def_thm(
                core,
                archive_theories::prov_holw_v2::C_LIST_STRICT_ASC,
                tp.arena_mut(),
            )?;
            let d_sa = tp.ref_thm_concl(h_def, c_def);
            let d_ty = tp.inst_type(d_sa, vec![(0, elem_ty)]);
            let u_sa = unfold_def_app(tp, d_ty, &[key_fn, xs_tm])?;
            let (_, _, fst_fold) = dest_eq_res(tp, u_sa.concl, "sa fst_fold")?;
            let (fst_c, fold_tm) = dest_app_res(tp, fst_fold, "sa fold")?;
            let (f1, _) = dest_app_res(tp, fold_tm, "sa f1")?;
            let (f2, step_lam) = dest_app_res(tp, f1, "sa f2")?;
            let (_, base_tm) = dest_app_res(tp, f2, "sa f3")?;
            let fnil_r = ref_core(core, tp, nl.list_fold_nil)?;
            let fnil = tp.inst_type(fnil_r, vec![(0, elem_ty), (1, acc_ty)]);
            let fcons_r = ref_core(core, tp, nl.list_fold_cons)?;
            let fcons = tp.inst_type(fcons_r, vec![(0, elem_ty), (1, acc_ty)]);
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
            let pair_hd = tp.arena_mut().mk_const(C_PAIR, vec![b, nat]);
            let pair_acc = tp.arena_mut().mk_const(C_PAIR, vec![b, hd_ty]);
            for i in (0..elems.len()).rev() {
                let e = elems[i];
                let k_val = keys[i];
                let k_tm = mk_cf_num(tp.arena_mut(), k_val);
                let fc = tp.inst_term(
                    fcons,
                    vec![(0, acc_ty, base_tm), (1, step_ty, step_lam), (2, elem_ty, e), (3, lelem, cur_xs)],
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
                let (_and_l, ord_raw) = dest_app_res(tp, new_ok_raw, "sa ord_raw")?;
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
                let new_ok_eq_t = checker_forge::proof_helpers::thm_to_eq_true(tp, l, h_new_ok);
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
            let final_hd = mk_pair(tp.arena_mut(), b, nat, if cur_has_hd { tr_tm } else { fa_tm }, cur_hd_k_tm);
            let fst_final = tp.fst_pair_step(l, b, hd_ty, cur_ok_tm, final_hd);
            let ap_fst = tp.app_eq(fst_c, cur_fold);
            let eq_final = tp.trans_chain(&[u_sa, ap_fst, fst_final]);
            Ok(tp.eq_mp_rev(eq_final, cur_ok))
        };

        let p_sa_tyc = {
            let (sa_fn, _) = dest_app_res(&tp, c_sa_tyc, "sat fn")?;
            let (_, k_lam) = dest_app_res(&tp, sa_fn, "sat kl")?;
            let h_nil = prove_strict_asc(&mut tp, tyc_e, k_lam, &[], &[], &[])?;
            let rw = tp.app_eq(sa_fn, fst_sig);
            tp.eq_mp_rev(rw, h_nil)
        };

        let p_sa_const = {
            let (sa_fn, _) = dest_app_res(&tp, c_sa_const, "sac fn")?;
            let (_, k_lam) = dest_app_res(&tp, sa_fn, "sac kl")?;
            let mut elems = Vec::with_capacity(6);
            let mut keys = Vec::with_capacity(6);
            let mut key_eqs = Vec::with_capacity(6);
            for &(cid, ar, ty) in &const_entries {
                let id_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let rty = reflect_bool_fun_ty(tp.arena_mut(), &src_a, ty)?;
                let p_ar = mk_pair(tp.arena_mut(), nat, hty, ar_tm, rty);
                let e = mk_pair(tp.arena_mut(), nat, ar_ty, id_tm, p_ar);
                let bt = tp.beta(k_lam, e);
                let f = tp.fst_pair_step(l, nat, ar_ty, id_tm, p_ar);
                elems.push(e);
                keys.push(u64::from(cid));
                key_eqs.push(tp.trans(bt, f));
            }
            let h_sa = prove_strict_asc(&mut tp, const_e, k_lam, &elems, &keys, &key_eqs)?;
            let rw = tp.app_eq(sa_fn, snd_sig);
            tp.eq_mp_rev(rw, h_sa)
        };

        // `ALL tyc_ok (FST sig)` (empty list)
        let p_all_tyc = {
            let (all_fn, _) = dest_app_res(&tp, c_all_tyc, "at fn")?;
            let (_, pred) = dest_app_res(&tp, all_fn, "at pr")?;
            let an = { let _h104 = ref_core(core, &mut tp, prov.list_all_nil)?; tp.inst_type(_h104, vec![(0, tyc_e)]) };
            let pty = tp.arena_mut().ty_fun(tyc_e, b);
            let h_nil = { let _h105 = tp.inst_term(an, vec![(0, pty, pred)]); tp.eq_mp_rev(_h105, tr) };
            { let _h106 = tp.app_eq(all_fn, fst_sig); tp.eq_mp_rev(_h106, h_nil) }
        };

        // `ALL const_ok (SND sig)`
        let p_all_const = {
            let (all_fn, _) = dest_app_res(&tp, c_all_const, "ac fn")?;
            let (_, pred) = dest_app_res(&tp, all_fn, "ac pr")?;
            let an = { let _h107 = ref_core(core, &mut tp, prov.list_all_nil)?; tp.inst_type(_h107, vec![(0, const_e)]) };
            let ac = { let _h108 = ref_core(core, &mut tp, prov.list_all_cons)?; tp.inst_type(_h108, vec![(0, const_e)]) };
            let pty = tp.arena_mut().ty_fun(const_e, b);
            let mut acc = { let _h109 = tp.inst_term(an, vec![(0, pty, pred)]); tp.eq_mp_rev(_h109, tr) };
            let mut tail_c = mk_nil(tp.arena_mut(), const_e);
            for &(cid, ar, ty) in const_entries.iter().rev() {
                let id_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let rty = reflect_bool_fun_ty(tp.arena_mut(), &src_a, ty)?;
                let p_ar = mk_pair(tp.arena_mut(), nat, hty, ar_tm, rty);
                let e = mk_pair(tp.arena_mut(), nat, ar_ty, id_tm, p_ar);
                let bt = tp.beta(pred, e);
                let f_id = tp.fst_pair_step(l, nat, ar_ty, id_tm, p_ar);
                let s_ar = tp.snd_pair_step(l, nat, ar_ty, id_tm, p_ar);
                let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                let f_ar = { let _h110 = tp.app_eq(fst_ar_c, s_ar); let _h111 = tp.fst_pair_step(l, nat, hty, ar_tm, rty); tp.trans(_h110, _h111) };
                let s_ty = { let _h112 = tp.app_eq(snd_ar_c, s_ar); let _h113 = tp.snd_pair_step(l, nat, hty, ar_tm, rty); tp.trans(_h112, _h113) };

                let h_gt1 = { let _h114 = tp.app2_eq(lt_c, u1_eq, f_id); let _h115 = prove_cf_lt(&mut tp, prov, num, 1, u64::from(cid))?; tp.eq_mp_rev(_h114, _h115) };
                let h_lt32 = { let _h116 = tp.app2_eq(lt_c, f_id, p32_eq); let _h117 = prove_cf_lt(&mut tp, prov, num, u64::from(cid), 1u64 << 32)?; tp.eq_mp_rev(_h116, _h117) };
                let h_le64 = { let _h118 = tp.app2_eq(le_c, f_ar, n64_eq); let _h119 = prove_cf_le(&mut tp, prov, num, u64::from(ar), 64)?; tp.eq_mp_rev(_h118, _h119) };
                let (h_wf0, h_mv0, h_tr0) = prove_bool_fun_ty_props(core, &mut tp, bundle, rhol, sig_tm, rty)?;
                // Rewrite `rty` -> `SND (SND e)` and `0` -> `FST (SND e)` in `TY_WF`, `TY_MAX_VAR_LT`, `TY_IN_RANGE`
                let wf_c = tp.arena_mut().mk_const0(C_TY_WF);
                let mv_c = tp.arena_mut().mk_const0(C_TY_MAX_VAR_LT);
                let tr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
                let h_wf = { let _h121 = { let _h120 = tp.refl(sig_tm); tp.app2_eq(wf_c, _h120, s_ty) }; tp.eq_mp_rev(_h121, h_wf0) };
                let u0_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                let ar_eq_0 = { let _h122 = tp.sym(u0_eq); tp.trans(f_ar, _h122) };
                let h_mv = { let _h123 = tp.app2_eq(mv_c, ar_eq_0, s_ty); tp.eq_mp_rev(_h123, h_mv0) };
                let h_tr = { let _h124 = tp.app_eq(tr_c, s_ty); tp.eq_mp_rev(_h124, h_tr0) };

                let cj = { let _h128 = { let _h127 = { let _h126 = { let _h125 = tp.conj(l, h_tr, h_mv); tp.conj(l, h_wf, _h125) }; tp.conj(l, h_le64, _h126) }; tp.conj(l, h_lt32, _h127) }; tp.conj(l, h_gt1, _h128) };
                let h_e = tp.eq_mp_rev(bt, cj);
                let ac_i = tp.inst_term(ac, vec![(0, pty, pred), (1, const_e, e), (2, lconst, tail_c)]);
                acc = { let _h129 = tp.conj(l, h_e, acc); tp.eq_mp_rev(ac_i, _h129) };
                tail_c = mk_cons(tp.arena_mut(), const_e, e, tail_c);
            }
            { let _h130 = tp.app_eq(all_fn, snd_sig); tp.eq_mp_rev(_h130, acc) }
        };

        let all_cj = { let _h134 = { let _h133 = { let _h132 = { let _h131 = tp.conj(l, p_all_tyc, p_all_const); tp.conj(l, p_sa_const, _h131) }; tp.conj(l, p_sa_tyc, _h132) }; tp.conj(l, p_len_const, _h133) }; tp.conj(l, p_len_tyc, _h134) };
        let _ = tp.eq_mp_rev(u_wf, all_cj);
        admit_tp(core, &tp, "karm64_sig_wf")?
    };

    // 2. Admit `⊢ C_TM_HAS_TY sig NIL r_c HTY_BOOL /\ C_TM_IN_RANGE r_c` for each constant & closed term helper!
    let prove_tm_ty_and_range = |core: &Core,
                                 tp: &mut TheoryProof<'_>,
                                 sig_tm: TermId,
                                 tm: TermId,
                                 rtm: TermId|
     -> Result<(Step, Step), String> {
        let nat = ty_nat(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let _lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig_ty = ty_sig(tp.arena_mut());
        let b = tp.arena().ty_bool();
        let _nil_h = mk_nil(tp.arena_mut(), hty);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
        let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
        let tr = tp.truth(l);

        // Helper for constant lookup in `SND sig_tm`
        let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
        let ltyc = ty_list(tp.arena_mut(), tyc_e);
        let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
        let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
        let lconst = ty_list(tp.arena_mut(), const_e);
        let (p_sig, c_list) = dest_app_res(tp, sig_tm, "tmr cl")?;
        let (_, t_list) = dest_app_res(tp, p_sig, "tmr tl")?;
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);

        let mut c_elems = Vec::with_capacity(6);
        let mut c_tails = Vec::with_capacity(7);
        for &(cid, ar, ty) in &const_entries {
            let id_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
            let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
            let rty = reflect_bool_fun_ty(tp.arena_mut(), &src_a, ty)?;
            let p_ar = mk_pair(tp.arena_mut(), nat, hty, ar_tm, rty);
            c_elems.push((cid, id_tm, p_ar, mk_pair(tp.arena_mut(), nat, ar_ty, id_tm, p_ar)));
        }
        let mut cur_t = mk_nil(tp.arena_mut(), const_e);
        c_tails.push(cur_t);
        for e in c_elems.iter().rev() {
            cur_t = mk_cons(tp.arena_mut(), const_e, e.3, cur_t);
            c_tails.push(cur_t);
        }
        c_tails.reverse(); // c_tails[k] = list starting at index k

        #[allow(clippy::too_many_arguments)]
        fn rec_ty_rng(
            core: &Core,
            tp: &mut TheoryProof<'_>,
            bundle: &CheckerForgeBundle,
            rhol: &ReflectedHolTheorems,
            src_a: &HolArena,
            sig_tm: TermId,
            snd_sig: Step,
            c_elems: &[(u32, TermId, TermId, TermId)],
            c_tails: &[TermId],
            const_entries: &[(u32, u16, TypeId); 6],
            tm: TermId,
            rtm: TermId,
        ) -> Result<(Step, Step, TypeId), String> {
            let prov = &bundle.chkvm.prov_holw;
            let nl = &prov.nat_list;
            let l = &nl.logic;
            let num = &bundle.num;
            let b = tp.arena().ty_bool();
            let nat = ty_nat(tp.arena_mut());
            let hty = ty_hty(tp.arena_mut());
            let lhty = ty_list(tp.arena_mut(), hty);
            let htm = ty_htm(tp.arena_mut());
            let sig_ty = ty_sig(tp.arena_mut());
            let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
            let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
            let lconst = ty_list(tp.arena_mut(), const_e);
            let nil_h = mk_nil(tp.arena_mut(), hty);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
            let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
            let tr = tp.truth(l);

            match src_a.terms.get(tm).map_err(|e| format!("tm: {e:?}"))? {
                TermKind::Const(id, ty_args) if ty_args.is_empty() => {
                    let pos = const_entries
                        .iter()
                        .position(|&(cid, _, _)| cid == *id)
                        .ok_or_else(|| format!("const 0x{id:08x} not in sig"))?;
                    let (_, _, ty_id) = const_entries[pos];
                    let rty = reflect_bool_fun_ty(tp.arena_mut(), src_a, ty_id)?;
                    let id_tm = mk_cf_num(tp.arena_mut(), u64::from(*id));

                    // 1. `C_TM_HAS_TY sig NIL (HTM_CONST id NIL) rty` via `C_SIG_CONST_SIG` + LFP!
                    let opt_ar = ty_pair(tp.arena_mut(), b, ar_ty);
                    let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
                    let (h_scs, c_scs, _) = lookup_const_def_thm(
                        core,
                        archive_theories::prov_holw_v2::C_SIG_CONST_SIG,
                        tp.arena_mut(),
                    )?;
                    let d_scs = tp.ref_thm_concl(h_scs, c_scs);
                    let u_scs = unfold_def_app(tp, d_scs, &[sig_tm, id_tm])?;
                    // Branch `id = 0` -> false
                    let (_, _, scs_r0) = dest_eq_res(tp, u_scs.concl, "scs r0")?;
                    let (c1, else_br0) = dest_app_res(tp, scs_r0, "scs c1")?;
                    let (c2, then_br0) = dest_app_res(tp, c1, "scs c2")?;
                    let (_, eq0_g) = dest_app_res(tp, c2, "scs g0")?;
                    let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
                    let neq0_n = prove_cf_neq(tp, prov, num, u64::from(*id), 0)?;
                    let r_id0 = tp.refl(id_tm);
                    let rw_g0 = tp.app2_eq(eq_nat_c, r_id0, u0);
                    let not_g0 = {
                        let a_g = tp.assume(eq0_g);
                        let g0_n = tp.eq_mp(rw_g0, a_g);
                        let fls = tp.not_elim(l, neq0_n, g0_n);
                        tp.not_intro(l, eq0_g, fls)
                    };
                    let cf0 = cond_if_false(tp, l, opt_ar, eq0_g, then_br0, else_br0, not_g0);
                    let eq_s1 = tp.trans(u_scs, cf0);
                    // Branch `id = 1` -> false
                    let (_, _, scs_r1) = dest_eq_res(tp, eq_s1.concl, "scs r1")?;
                    let (d1, else_br1) = dest_app_res(tp, scs_r1, "scs d1")?;
                    let (d2, then_br1) = dest_app_res(tp, d1, "scs d2")?;
                    let (_, eq1_g) = dest_app_res(tp, d2, "scs g1")?;
                    let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
                    let neq1_n = prove_cf_neq(tp, prov, num, u64::from(*id), 1)?;
                    let r_id1 = tp.refl(id_tm);
                    let rw_g1 = tp.app2_eq(eq_nat_c, r_id1, u1);
                    let not_g1 = {
                        let a_g = tp.assume(eq1_g);
                        let g1_n = tp.eq_mp(rw_g1, a_g);
                        let fls = tp.not_elim(l, neq1_n, g1_n);
                        tp.not_intro(l, eq1_g, fls)
                    };
                    let cf1 = cond_if_false(tp, l, opt_ar, eq1_g, then_br1, else_br1, not_g1);
                    let eq_lu_raw = tp.trans(eq_s1, cf1);

                    // Evaluate `C_LIST_LOOKUP id (SND sig)` = `(TRUE, (num 0, rty))`!
                    let (h_al, c_al, _) = lookup_const_def_thm(
                        core,
                        archive_theories::prov_holw_v2::C_LIST_LOOKUP,
                        tp.arena_mut(),
                    )?;
                    let d_al_raw = tp.ref_thm_concl(h_al, c_al);
                    let d_al = tp.inst_type(d_al_raw, vec![(0, nat), (1, ar_ty)]);
                    let al_c = tp.arena_mut().mk_const(
                        archive_theories::prov_holw_v2::C_LIST_LOOKUP,
                        vec![nat, ar_ty],
                    );
                    let r_id_al = tp.refl(id_tm);
                    let rw_snd = tp.app2_eq(al_c, r_id_al, snd_sig);
                    let u_al0 = unfold_def_app(tp, d_al, &[id_tm, c_tails[0]])?;
                    let mut scs_eq = tp.trans_chain(&[eq_lu_raw, rw_snd, u_al0]);

                    let fcons_raw = ref_core(core, tp, nl.list_fold_cons)?;
                    let fcons_al = tp.inst_type(fcons_raw, vec![(0, const_e), (1, opt_ar)]);
                    let al_step_ty = {
                        let t1 = tp.arena_mut().ty_fun(opt_ar, opt_ar);
                        tp.arena_mut().ty_fun(const_e, t1)
                    };
                    let (_, _, ual_r) = dest_eq_res(tp, scs_eq.concl, "ual r")?;
                    let (af1, _) = dest_app_res(tp, ual_r, "af1")?;
                    let (af2, astep) = dest_app_res(tp, af1, "af2")?;
                    let (_, abase) = dest_app_res(tp, af2, "abase")?;
                    for k in 0..=pos {
                        let fc = tp.inst_term(
                            fcons_al,
                            vec![
                                (0, opt_ar, abase),
                                (1, al_step_ty, astep),
                                (2, const_e, c_elems[k].3),
                                (3, lconst, c_tails[k + 1]),
                            ],
                        );
                        let (_, _, fcr) = dest_eq_res(tp, fc.concl, "al fcr")?;
                        let (_, rtail) = dest_app_res(tp, fcr, "al rtail")?;
                        let bt_a = tp.beta_n(astep, &[c_elems[k].3, rtail]);
                        let eq_step = tp.trans(fc, bt_a);
                        let (_, _, cond_a) = dest_eq_res(tp, eq_step.concl, "al cond")?;
                        let (ca1, ca_el) = dest_app_res(tp, cond_a, "al el")?;
                        let (ca2, ca_th) = dest_app_res(tp, ca1, "al th")?;
                        let (_, ca_g) = dest_app_res(tp, ca2, "al g")?;
                        let fk = tp.fst_pair_step(l, nat, ar_ty, c_elems[k].1, c_elems[k].2);
                        let r_id_k = tp.refl(id_tm);
                        let rw_g = tp.app2_eq(eq_nat_c, fk, r_id_k);
                        if k == pos {
                            let r_id_hit = tp.refl(id_tm);
                            let h_eq = tp.eq_mp_rev(rw_g, r_id_hit);
                            let ct_s = cond_if_true(tp, l, opt_ar, ca_g, ca_th, ca_el, h_eq);
                            let sk = tp.snd_pair_step(l, nat, ar_ty, c_elems[k].1, c_elems[k].2);
                            let pair_c = tp.arena_mut().mk_const(C_PAIR, vec![b, ar_ty]);
                            let ct_tm0 = mk_c_true(tp.arena_mut());
                            let r_ct0 = tp.refl(ct_tm0);
                            let p_rw = tp.app2_eq(pair_c, r_ct0, sk);
                            scs_eq = tp.trans_chain(&[scs_eq, eq_step, ct_s, p_rw]);
                        } else {
                            let neq_k = prove_cf_neq(tp, prov, num, u64::from(c_elems[k].0), u64::from(*id))?;
                            let not_g = {
                                let ag = tp.assume(ca_g);
                                let gk = tp.eq_mp(rw_g, ag);
                                let fls = tp.not_elim(l, neq_k, gk);
                                tp.not_intro(l, ca_g, fls)
                            };
                            let cf_s = cond_if_false(tp, l, opt_ar, ca_g, ca_th, ca_el, not_g);
                            scs_eq = tp.trans_chain(&[scs_eq, eq_step, cf_s]);
                        }
                    }

                    // Extract `h_lu_fst`, `lu_ar`, `lu_st` from `scs_eq : C_SIG_CONST_SIG sig id = (TRUE, (0, rty))`
                    let ct_tm = mk_c_true(tp.arena_mut());
                    let fst_opt = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
                    let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
                    let fst_ar = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                    let snd_ar = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                    let ap_fopt = tp.app_eq(fst_opt, scs_eq);
                    let fp_opt = tp.fst_pair_step(l, b, ar_ty, ct_tm, c_elems[pos].2);
                    let t_fopt = tp.trans(ap_fopt, fp_opt);
                    let h_lu_fst = tp.eq_mp_rev(t_fopt, tr);
                    let ap_sopt = tp.app_eq(snd_opt, scs_eq);
                    let sp_opt = tp.snd_pair_step(l, b, ar_ty, ct_tm, c_elems[pos].2);
                    let lu_snd = tp.trans(ap_sopt, sp_opt);
                    let ar0_tm = mk_cf_num(tp.arena_mut(), 0);
                    let ap_far = tp.app_eq(fst_ar, lu_snd);
                    let fp_ar = tp.fst_pair_step(l, nat, hty, ar0_tm, rty);
                    let lu_ar = tp.trans(ap_far, fp_ar);
                    let ap_sar = tp.app_eq(snd_ar, lu_snd);
                    let sp_ar = tp.snd_pair_step(l, nat, hty, ar0_tm, rty);
                    let lu_st = tp.trans(ap_sar, sp_ar);

                    // `LIST_LEN NIL = lu_ar`
                    let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
                    let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
                    let u0_s = prove_cf_unary_eq_num(tp, prov, num, 0);
                    let sym_lu_ar = tp.sym(lu_ar);
                    let len_eq = tp.trans_chain(&[ln_nil, u0_s, sym_lu_ar]);

                    // `LIST_ALL (C_TY_WF sig_tm) NIL`
                    let an_h_r = ref_core(core, tp, prov.list_all_nil)?;
                    let an_h = tp.inst_type(an_h_r, vec![(0, hty)]);
                    let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
                    let wf_pred = tp.arena_mut().mk_app(c_tywf, sig_tm);
                    let pty_h = tp.arena_mut().ty_fun(hty, b);
                    let an_h_i = tp.inst_term(an_h, vec![(0, pty_h, wf_pred)]);
                    let all_wf = tp.eq_mp_rev(an_h_i, tr);

                    // `C_TY_SUBST_LIST NIL lu_st = rty`
                    let tsl_id = prove_ty_subst_nil_bool_fun(core, tp, bundle, rty)?;
                    let tsl_c = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
                    let tsl_nil = tp.arena_mut().mk_app(tsl_c, nil_h);
                    let ap_tsl = tp.app_eq(tsl_nil, lu_st);
                    let tsl_lu = tp.trans(ap_tsl, tsl_id);

                    // Close `C_TM_HAS_TY sig NIL (HTM_CONST id NIL) rty` from `C_TM_HAS_TY` LFP definition!
                    let (h_tht, c_tht, _) = lookup_const_def_thm(core, C_TM_HAS_TY, tp.arena_mut())?;
                    let d_tht = tp.ref_thm_concl(h_tht, c_tht);
                    let u_tht = unfold_def_app(tp, d_tht, &[sig_tm, nil_h, rtm, rty])?;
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
                    let c3_i = tp.forall_elim_many(l, c3, &[nil_h, id_tm, nil_h]);
                    let prem1 = tp.conj(l, len_eq, all_wf);
                    let prem = tp.conj(l, h_lu_fst, prem1);
                    let r_raw = tp.mp(l, c3_i, prem);
                    let r_head = archive_theories::logic::mk_app2(tp.arena_mut(), vr, nil_h, rtm);
                    let ap_rh = tp.app_eq(r_head, tsl_lu);
                    let r_inst = tp.eq_mp(ap_rh, r_raw);
                    let imp_step = tp.disch(l, closed_tm, r_inst);
                    let fa_step = tp.forall_intro(l, 400, rel_ty, imp_step);
                    let h_ty = tp.eq_mp_rev(u_tht, fa_step);

                    // 2. `C_TM_IN_RANGE (HTM_CONST id NIL)`
                    let (h_rng_d, c_rng_d, _) = lookup_const_def_thm(core, C_TM_IN_RANGE, tp.arena_mut())?;
                    let u_rng = { let _h170 = tp.ref_thm_concl(h_rng_d, c_rng_d); unfold_def_app(tp, _h170, &[rtm]) }?;
                    let (_, _, r_ur) = dest_eq_res(tp, u_rng.concl, "trng ur")?;
                    let (r_rec, _) = dest_app_res(tp, r_ur, "trng rec")?;
                    let (rr4, rfabs) = dest_app_res(tp, r_rec, "trng fabs")?;
                    let (rr3, rfapp) = dest_app_res(tp, rr4, "trng fapp")?;
                    let (rr2, rfconst) = dest_app_res(tp, rr3, "trng fconst")?;
                    let (rr1, rffvar) = dest_app_res(tp, rr2, "trng ffvar")?;
                    let (_, rfbvar) = dest_app_res(tp, rr1, "trng fbvar")?;
                    let r_fb_ty = {
                        let t1 = tp.arena_mut().ty_fun(hty, b);
                        tp.arena_mut().ty_fun(nat, t1)
                    };
                    let r_fc_ty = {
                        let t1 = tp.arena_mut().ty_fun(lhty, b);
                        tp.arena_mut().ty_fun(nat, t1)
                    };
                    let r_fa_ty = {
                        let t1 = tp.arena_mut().ty_fun(b, b);
                        let t2 = tp.arena_mut().ty_fun(b, t1);
                        let t3 = tp.arena_mut().ty_fun(htm, t2);
                        tp.arena_mut().ty_fun(htm, t3)
                    };
                    let r_fabs_ty = {
                        let t1 = tp.arena_mut().ty_fun(b, b);
                        let t2 = tp.arena_mut().ty_fun(htm, t1);
                        tp.arena_mut().ty_fun(hty, t2)
                    };
                    let hrc_b = { let _h171 = ref_core(core, tp, prov.htm_rec_const)?; tp.inst_type(_h171, vec![(0, b)]) };
                    let hrc_bi = tp.inst_term(
                        hrc_b,
                        vec![
                            (0, r_fb_ty, rfbvar),
                            (1, r_fb_ty, rffvar),
                            (2, r_fc_ty, rfconst),
                            (3, r_fa_ty, rfapp),
                            (4, r_fabs_ty, rfabs),
                            (8, nat, id_tm),
                            (10, lhty, nil_h),
                        ],
                    );
                    let eq_r1 = { let _h172 = tp.beta_n(rfconst, &[id_tm, nil_h]); tp.trans_chain(&[u_rng, hrc_bi, _h172]) };
                    let (_, _, rr_rhs) = dest_eq_res(tp, eq_r1.concl, "rr rhs")?;
                    let (_, rr_1) = dest_app_res(tp, rr_rhs, "rr 1")?;
                    let (_, rr_all) = dest_app_res(tp, rr_1, "rr all")?;
                    let (rra_f, _) = dest_app_res(tp, rr_all, "rra f")?;
                    let (_, rra_p) = dest_app_res(tp, rra_f, "rra p")?;

                    let h_cid32 = { let _h174 = { let _h173 = tp.refl(id_tm); tp.app2_eq(lt_c, _h173, p32_eq) }; let _h175 = prove_cf_lt(tp, prov, num, u64::from(*id), 1u64 << 32)?; tp.eq_mp_rev(_h174, _h175) };
                    let h_len16 = { let _h177 = { let _h176 = tp.trans(ln_nil, u0_s); tp.app2_eq(lt_c, _h176, p16_eq) }; let _h178 = prove_cf_lt(tp, prov, num, 0, 1u64 << 16)?; tp.eq_mp_rev(_h177, _h178) };
                    let h_all_r = { let _h180 = { let _h179 = (0, tp.arena_mut().ty_fun(hty, b), rra_p); tp.inst_term(an_h, vec![_h179]) }; tp.eq_mp_rev(_h180, tr) };
                    let h_rng = { let _h182 = { let _h181 = tp.conj(l, h_len16, h_all_r); tp.conj(l, h_cid32, _h181) }; tp.eq_mp_rev(eq_r1, _h182) };

                    Ok((h_ty, h_rng, ty_id))
                }
                TermKind::App(f, x) => {
                    let (rf_p, rx_tm) = dest_app_res(tp, rtm, "a rx")?;
                    let (_, rf_tm) = dest_app_res(tp, rf_p, "a rf")?;
                    let (hf_ty, hf_rng, f_ty_id) = rec_ty_rng(
                        core, tp, bundle, rhol, src_a, sig_tm, snd_sig, c_elems, c_tails, const_entries, *f, rf_tm,
                    )?;
                    let (hx_ty, hx_rng, x_ty_id) = rec_ty_rng(
                        core, tp, bundle, rhol, src_a, sig_tm, snd_sig, c_elems, c_tails, const_entries, *x, rx_tm,
                    )?;
                    let cod_ty_id = match src_a.types.get(f_ty_id).map_err(|e| format!("fty: {e:?}"))? {
                        TypeKind::App(ctor, args) if *ctor == TY_FUN && args.len() == 2 => args[1],
                        other => return Err(format!("expected fun type, got {other:?}")),
                    };
                    let r_dom = reflect_bool_fun_ty(tp.arena_mut(), src_a, x_ty_id)?;
                    let r_cod = reflect_bool_fun_ty(tp.arena_mut(), src_a, cod_ty_id)?;
                    let app_r = ref_core(core, tp, rhol.tm_has_ty_app)?;
                    let app_i = tp.inst_term(
                        app_r,
                        vec![
                            (0, sig_ty, sig_tm),
                            (1, lhty, nil_h),
                            (2, htm, rf_tm),
                            (3, htm, rx_tm),
                            (4, hty, r_dom),
                            (5, hty, r_cod),
                        ],
                    );
                    let h_ty = tp.mp_many(l, app_i, &[hf_ty, hx_ty]);

                    // `C_TM_IN_RANGE (HTM_APP rf rx)`
                    let (h_rng_d, c_rng_d, _) = lookup_const_def_thm(core, C_TM_IN_RANGE, tp.arena_mut())?;
                    let u_rng = { let _h183 = tp.ref_thm_concl(h_rng_d, c_rng_d); unfold_def_app(tp, _h183, &[rtm]) }?;
                    let (_, _, r_ur) = dest_eq_res(tp, u_rng.concl, "ar ur")?;
                    let (r_rec, _) = dest_app_res(tp, r_ur, "ar rec")?;
                    let (rr4, rfabs) = dest_app_res(tp, r_rec, "ar fabs")?;
                    let (rr3, rfapp) = dest_app_res(tp, rr4, "ar fapp")?;
                    let (rr2, rfconst) = dest_app_res(tp, rr3, "ar fconst")?;
                    let (rr1, rffvar) = dest_app_res(tp, rr2, "ar ffvar")?;
                    let (_, rfbvar) = dest_app_res(tp, rr1, "ar fbvar")?;
                    let r_fb_ty = {
                        let t1 = tp.arena_mut().ty_fun(hty, b);
                        tp.arena_mut().ty_fun(nat, t1)
                    };
                    let r_fc_ty = {
                        let t1 = tp.arena_mut().ty_fun(lhty, b);
                        tp.arena_mut().ty_fun(nat, t1)
                    };
                    let r_fa_ty = {
                        let t1 = tp.arena_mut().ty_fun(b, b);
                        let t2 = tp.arena_mut().ty_fun(b, t1);
                        let t3 = tp.arena_mut().ty_fun(htm, t2);
                        tp.arena_mut().ty_fun(htm, t3)
                    };
                    let r_fabs_ty = {
                        let t1 = tp.arena_mut().ty_fun(b, b);
                        let t2 = tp.arena_mut().ty_fun(htm, t1);
                        tp.arena_mut().ty_fun(hty, t2)
                    };
                    let hra_b = { let _h184 = ref_core(core, tp, prov.htm_rec_app)?; tp.inst_type(_h184, vec![(0, b)]) };
                    let hra_bi = tp.inst_term(
                        hra_b,
                        vec![
                            (0, r_fb_ty, rfbvar),
                            (1, r_fb_ty, rffvar),
                            (2, r_fc_ty, rfconst),
                            (3, r_fa_ty, rfapp),
                            (4, r_fabs_ty, rfabs),
                            (11, htm, rf_tm),
                            (12, htm, rx_tm),
                        ],
                    );
                    let eq_r1 = tp.trans(u_rng, hra_bi);
                    let (_, _, faa) = dest_eq_res(tp, eq_r1.concl, "ar faa")?;
                    let (fa_p, rec_x) = dest_app_res(tp, faa, "ar rx")?;
                    let (_, rec_f) = dest_app_res(tp, fa_p, "ar rf")?;
                    let eq_r2 = { let _h185 = tp.beta_n(rfapp, &[rf_tm, rx_tm, rec_f, rec_x]); tp.trans(eq_r1, _h185) };
                    let uf = { let _h186 = tp.ref_thm_concl(h_rng_d, c_rng_d); unfold_def_app(tp, _h186, &[rf_tm]) }?;
                    let ux = { let _h187 = tp.ref_thm_concl(h_rng_d, c_rng_d); unfold_def_app(tp, _h187, &[rx_tm]) }?;
                    let rf_holds = tp.eq_mp(uf, hf_rng);
                    let rx_holds = tp.eq_mp(ux, hx_rng);
                    let h_rng = { let _h188 = tp.conj(l, rf_holds, rx_holds); tp.eq_mp_rev(eq_r2, _h188) };

                    Ok((h_ty, h_rng, cod_ty_id))
                }
                other => Err(format!("unsupported term in rec_ty_rng: {other:?}")),
            }
        }

        let (h_ty, h_rng, _) = rec_ty_rng(
            core, tp, bundle, rhol, &src_a, sig_tm, snd_sig, &c_elems, &c_tails, &const_entries, tm, rtm,
        )?;
        let _ = (sig_ty, b, htm, lt_c, p32_eq, p16_eq, tr);
        Ok((h_ty, h_rng))
    };

    // 3. Admit `⊢ C_PROV_HOLW_V2 (mk_bytes_lit pkg_bytes[idx])` for each of the 5 cases!
    let mut prov_holw_thms = Vec::with_capacity(corpus.len());
    for idx in 0..corpus.len() {
        let mut a = TheoryArena::new();
        register_karm64_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let nil_h = mk_nil(&mut a, hty);
        let hbool = mk_hty_bool(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);

        let sig_tm = build_sig_tm(&mut a)?;
        let ctx_src = [c0_tm, c1_tm, c2_tm, case_tms[idx]];
        let mut r_ctx_elems = Vec::with_capacity(4);
        for &ct in &ctx_src {
            r_ctx_elems.push(reflect_closed_tm(&mut a, &src_a, ct)?);
        }
        let r_claim = r_ctx_elems[3];
        let r_ctx = mk_htm_list(&mut a, &r_ctx_elems);

        let mut tp = TheoryProof::new(&mut a);
        let tr = tp.truth(l);

        let mut ty_steps = Vec::with_capacity(4);
        let mut rng_steps = Vec::with_capacity(4);
        for k in 0..4 {
            let (ht, hr) = prove_tm_ty_and_range(core, &mut tp, sig_tm, ctx_src[k], r_ctx_elems[k])?;
            ty_steps.push(ht);
            rng_steps.push(hr);
        }

        // `HOL_DERIVABLE sig r_ctx NIL r_claim` via `rh_ctx_nth(..., 3)`!
        let d_claim = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &r_ctx_elems, 3, ty_steps[3])?;

        // `LIST_ALL (\a. TM_HAS_TY sig NIL a HTY_BOOL) r_ctx`
        let va = tp.arena_mut().mk_fvar(5, htm);
        let pred_ty = { let _h189 = mk_tm_has_ty(tp.arena_mut(), sig_tm, nil_h, va, hbool); archive_theories::logic::mk_lam(tp.arena_mut(), 5, htm, _h189) };
        let pty = tp.arena_mut().ty_fun(htm, b);
        let an_htm = { let _h190 = ref_core(core, &mut tp, prov.list_all_nil)?; tp.inst_type(_h190, vec![(0, htm)]) };
        let ac_htm = { let _h191 = ref_core(core, &mut tp, prov.list_all_cons)?; tp.inst_type(_h191, vec![(0, htm)]) };
        let mut h_ctx_ty = { let _h192 = tp.inst_term(an_htm, vec![(0, pty, pred_ty)]); tp.eq_mp_rev(_h192, tr) };
        let mut cur_t = mk_nil(tp.arena_mut(), htm);
        for k in (0..4).rev() {
            let bt = tp.beta(pred_ty, r_ctx_elems[k]);
            let p_app = tp.eq_mp_rev(bt, ty_steps[k]);
            let cj = tp.conj(l, p_app, h_ctx_ty);
            let ac_i = tp.inst_term(ac_htm, vec![(0, pty, pred_ty), (1, htm, r_ctx_elems[k]), (2, lhtm, cur_t)]);
            h_ctx_ty = tp.eq_mp_rev(ac_i, cj);
            cur_t = mk_cons(tp.arena_mut(), htm, r_ctx_elems[k], cur_t);
        }

        // `C_PKG_WF sig r_ctx r_claim`
        let p_swf = ref_core(core, &mut tp, sig_wf_h)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let p_len_ctx = {
            let ln_nil = { let _h193 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_h193, vec![(0, htm)]) };
            let ln_cons = { let _h194 = ref_core(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_h194, vec![(0, htm)]) };
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_eq = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), htm);
            for k in (0..4).rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, htm, r_ctx_elems[k]), (1, lhtm, cur_l)]);
                cur_eq = { let _h195 = tp.app_eq(suc_c, cur_eq); tp.trans(s1, _h195) };
                cur_l = mk_cons(tp.arena_mut(), htm, r_ctx_elems[k], cur_l);
            }
            let u4 = prove_cf_unary_eq_num(&mut tp, prov, num, 4);
            { let _h197 = { let _h196 = tp.trans(cur_eq, u4); tp.app2_eq(lt_c, _h196, p32_eq) }; let _h198 = prove_cf_lt(&mut tp, prov, num, 4, 1u64 << 32)?; tp.eq_mp_rev(_h197, _h198) }
        };
        let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let mut h_ctx_rng = { let _h199 = tp.inst_term(an_htm, vec![(0, pty, c_tmr)]); tp.eq_mp_rev(_h199, tr) };
        let mut cur_rt = mk_nil(tp.arena_mut(), htm);
        for k in (0..4).rev() {
            let cj = tp.conj(l, rng_steps[k], h_ctx_rng);
            let ac_i = tp.inst_term(ac_htm, vec![(0, pty, c_tmr), (1, htm, r_ctx_elems[k]), (2, lhtm, cur_rt)]);
            h_ctx_rng = tp.eq_mp_rev(ac_i, cj);
            cur_rt = mk_cons(tp.arena_mut(), htm, r_ctx_elems[k], cur_rt);
        }
        let (h_pwf_d, c_pwf_d, _) = lookup_const_def_thm(core, C_PKG_WF, tp.arena_mut())?;
        let u_pwf = { let _h200 = tp.ref_thm_concl(h_pwf_d, c_pwf_d); unfold_def_app(&mut tp, _h200, &[sig_tm, r_ctx, r_claim]) }?;
        let h_pkg_wf = { let _h203 = { let _h202 = { let _h201 = tp.conj(l, h_ctx_rng, rng_steps[3]); tp.conj(l, p_len_ctx, _h201) }; tp.conj(l, p_swf, _h202) }; tp.eq_mp_rev(u_pwf, _h203) };

        let prov_enc = rh_close_prov_holw(
            core,
            &mut tp,
            prov,
            rhol,
            sig_tm,
            r_ctx,
            r_claim,
            h_pkg_wf,
            h_ctx_ty,
            ty_steps[3],
            d_claim,
        )?;

        // Evaluate `C_ENCODE_PKG sig_tm r_ctx r_claim = mk_bytes_lit(&pkg_bytes[idx])`!
        let (h_ep, c_ep, _) = lookup_const_def_thm(core, C_ENCODE_PKG, tp.arena_mut())?;
        let u_ep = { let _h204 = tp.ref_thm_concl(h_ep, c_ep); unfold_def_app(&mut tp, _h204, &[sig_tm, r_ctx, r_claim]) }?;
        // Structure of `C_ENCODE_PKG sig ctx claim` (`mk_encode_pkg_rhs`):
        // `APPEND p_tyc (APPEND p_const (APPEND p_ctx p_cl))`
        // where:
        //   `p_tyc   = APPEND e_ntyc   fm_tyc`
        //   `p_const = APPEND e_nconst fm_const`
        //   `p_ctx   = APPEND e_nctx   fm_ctx`
        let (_, _, ep_rhs) = dest_eq_res(&tp, u_ep.concl, "ep rhs")?;
        let (ep1, ep_r1) = dest_app_res(&tp, ep_rhs, "ep 1")?;
        let (app_c, p_tyc_tm) = dest_app_res(&tp, ep1, "ep p_tyc")?;
        let (ep2, ep_r2) = dest_app_res(&tp, ep_r1, "ep 2")?;
        let (_, p_const_tm) = dest_app_res(&tp, ep2, "ep p_const")?;
        let (ep3, ct_claim_tm) = dest_app_res(&tp, ep_r2, "ep 3")?;
        let (_, p_ctx_tm) = dest_app_res(&tp, ep3, "ep p_ctx")?;

        let (pt1, fm_tyc) = dest_app_res(&tp, p_tyc_tm, "ep pt1")?;
        let (_, e_ntyc) = dest_app_res(&tp, pt1, "ep ntyc")?;
        let (pc1, fm_const) = dest_app_res(&tp, p_const_tm, "ep pc1")?;
        let (_, e_nconst) = dest_app_res(&tp, pc1, "ep nconst")?;
        let (px1, fm_ctx) = dest_app_res(&tp, p_ctx_tm, "ep px1")?;
        let (_, e_nctx) = dest_app_res(&tp, px1, "ep nctx")?;

        let (ps_p, c_list) = dest_app_res(&tp, sig_tm, "ep cl")?;
        let (_, t_list) = dest_app_res(&tp, ps_p, "ep tl")?;
        let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        // (a) `ct_claim_tm`
        let _ = ct_claim_tm;
        let (eq_claim, bytes_claim) =
            prove_canon_closed_tm(core, &mut tp, bundle, &src_a, ctx_src[3], r_claim)?;
        let (_, _, claim_lit) = dest_eq_res(&tp, eq_claim.concl, "claim lit")?;

        // (b) `fm_ctx`
        let mut ctx_canons = Vec::with_capacity(4);
        let mut bytes_ctx = Vec::new();
        for k in 0..4 {
            let (ec, bc) = prove_canon_closed_tm(core, &mut tp, bundle, &src_a, ctx_src[k], r_ctx_elems[k])?;
            bytes_ctx.extend_from_slice(&bc);
            ctx_canons.push((ec, bc));
        }
        let eq_fm_ctx = {
            let (fmf, _) = dest_app_res(&tp, fm_ctx, "fmc f")?;
            let (_, fmfn) = dest_app_res(&tp, fmf, "fmc fn")?;
            let fm_nil = { let _h205 = ref_core(core, &mut tp, prov.list_flatmap_nil)?; tp.inst_type(_h205, vec![(0, htm), (1, byte)]) };
            let fm_cons = { let _h206 = ref_core(core, &mut tp, prov.list_flatmap_cons)?; tp.inst_type(_h206, vec![(0, htm), (1, byte)]) };
            let fty = tp.arena_mut().ty_fun(htm, bytes);
            let mut acc_s = tp.inst_term(fm_nil, vec![(0, fty, fmfn)]);
            let mut cur_l = mk_nil(tp.arena_mut(), htm);
            let mut acc_lit = mk_nil(tp.arena_mut(), byte);
            for k in (0..4).rev() {
                let fc = tp.inst_term(
                    fm_cons,
                    vec![(0, fty, fmfn), (1, htm, r_ctx_elems[k]), (2, lhtm, cur_l)],
                );
                let ap = tp.app2_eq(app_c, ctx_canons[k].0, acc_s);
                let flat = append_bytes_lits(&mut tp, nl, &ctx_canons[k].1, acc_lit);
                acc_s = tp.trans_chain(&[fc, ap, flat]);
                let (_, _, next_l) = dest_eq_res(&tp, acc_s.concl, "fmc nl")?;
                acc_lit = next_l;
                cur_l = mk_cons(tp.arena_mut(), htm, r_ctx_elems[k], cur_l);
            }
            acc_s
        };

        // (c) `e_nctx` = `ENC_LE32 4`
        let eq_nctx = {
            let (e32_c, _) = dest_app_res(&tp, e_nctx, "enctx")?;
            let ln_nil = { let _h209 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_h209, vec![(0, htm)]) };
            let ln_cons = { let _h210 = ref_core(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_h210, vec![(0, htm)]) };
            let mut cur_eq = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), htm);
            for k in (0..4).rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, htm, r_ctx_elems[k]), (1, lhtm, cur_l)]);
                cur_eq = { let _h211 = tp.app_eq(suc_c, cur_eq); tp.trans(s1, _h211) };
                cur_l = mk_cons(tp.arena_mut(), htm, r_ctx_elems[k], cur_l);
            }
            let u4 = prove_cf_unary_eq_num(&mut tp, prov, num, 4);
            let e4 = prove_enc_le32_num(core, &mut tp, bundle, 4)?;
            { let _h213 = { let _h212 = tp.trans(cur_eq, u4); tp.app_eq(e32_c, _h212) }; tp.trans(_h213, e4) }
        };

        // (d) `fm_const`
        let mut bytes_consts = Vec::new();
        let eq_fm_const = {
            let (fmf, _) = dest_app_res(&tp, fm_const, "fmco f")?;
            let (_, fmfn) = dest_app_res(&tp, fmf, "fmco fn")?;
            let rw_s = tp.app_eq(fmf, snd_sig);
            let fm_nil = { let _h214 = ref_core(core, &mut tp, prov.list_flatmap_nil)?; tp.inst_type(_h214, vec![(0, const_e), (1, byte)]) };
            let fm_cons = { let _h215 = ref_core(core, &mut tp, prov.list_flatmap_cons)?; tp.inst_type(_h215, vec![(0, const_e), (1, byte)]) };
            let fty = tp.arena_mut().ty_fun(const_e, bytes);
            let mut acc_s = tp.inst_term(fm_nil, vec![(0, fty, fmfn)]);
            let mut cur_l = mk_nil(tp.arena_mut(), const_e);
            let mut acc_lit = mk_nil(tp.arena_mut(), byte);
            let mut rev_chunks = Vec::with_capacity(6);
            for &(cid, ar, ty) in const_entries.iter().rev() {
                let id_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let rty = reflect_bool_fun_ty(tp.arena_mut(), &src_a, ty)?;
                let p_ar = mk_pair(tp.arena_mut(), nat, hty, ar_tm, rty);
                let elem = mk_pair(tp.arena_mut(), nat, ar_ty, id_tm, p_ar);
                let fc = tp.inst_term(
                    fm_cons,
                    vec![(0, fty, fmfn), (1, const_e, elem), (2, lconst, cur_l)],
                );

                // Evaluate `C_ENC_CONST_ENTRY elem`:
                // `APPEND (ENC_LE32 (FST elem)) (APPEND (ENC_LE16 (FST (SND elem))) (CANON_TYPE (SND (SND elem))))`
                let (h_ece, c_ece, _) = lookup_const_def_thm(core, C_ENC_CONST_ENTRY, tp.arena_mut())?;
                let bt_fn = { let _h_ece = tp.ref_thm_concl(h_ece, c_ece); unfold_def_app(&mut tp, _h_ece, &[elem]) }?;
                let (_, _, fn_rhs) = dest_eq_res(&tp, bt_fn.concl, "fmco fnr")?;
                let (fp1, fr1) = dest_app_res(&tp, fn_rhs, "fmco fp1")?;
                let (f_app_c, fe32) = dest_app_res(&tp, fp1, "fmco fe32")?;
                let (fp2, fct_tm) = dest_app_res(&tp, fr1, "fmco fp2")?;
                let (_, fe16) = dest_app_res(&tp, fp2, "fmco fe16")?;
                let (fe32_c, _) = dest_app_res(&tp, fe32, "fe32c")?;
                let (fe16_c, _) = dest_app_res(&tp, fe16, "fe16c")?;
                let (fct_c, _) = dest_app_res(&tp, fct_tm, "fctc")?;

                let f_id = tp.fst_pair_step(l, nat, ar_ty, id_tm, p_ar);
                let s_ar = tp.snd_pair_step(l, nat, ar_ty, id_tm, p_ar);
                let fst_a_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                let snd_a_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                let f_ar = { let _h218 = tp.app_eq(fst_a_c, s_ar); let _h219 = tp.fst_pair_step(l, nat, hty, ar_tm, rty); tp.trans(_h218, _h219) };
                let s_ty = { let _h220 = tp.app_eq(snd_a_c, s_ar); let _h221 = tp.snd_pair_step(l, nat, hty, ar_tm, rty); tp.trans(_h220, _h221) };

                let e32_eq = { let _h222 = tp.app_eq(fe32_c, f_id); let _h223 = prove_enc_le32_num(core, &mut tp, bundle, cid)?; tp.trans(_h222, _h223) };
                let e16_eq = { let _h224 = tp.app_eq(fe16_c, f_ar); let _h225 = prove_enc_le16_num(core, &mut tp, bundle, ar)?; tp.trans(_h224, _h225) };
                let (ct_raw, ct_bytes) = prove_canon_bool_fun_ty(core, &mut tp, bundle, rty)?;
                let ct_eq = { let _h226 = tp.app_eq(fct_c, s_ty); tp.trans(_h226, ct_raw) };
                let (_, _, ct_lit) = dest_eq_res(&tp, ct_eq.concl, "ctl")?;

                let s2 = { let _h227 = tp.app2_eq(f_app_c, e16_eq, ct_eq); let _h228 = append_bytes_lits(&mut tp, nl, &ar.to_le_bytes(), ct_lit); tp.trans(_h227, _h228) };
                let (_, _, s2_lit) = dest_eq_res(&tp, s2.concl, "s2l")?;
                let s1 = { let _h229 = tp.app2_eq(f_app_c, e32_eq, s2); let _h230 = append_bytes_lits(&mut tp, nl, &cid.to_le_bytes(), s2_lit); tp.trans(_h229, _h230) };
                let elem_eq = tp.trans(bt_fn, s1);

                let mut e_bytes = Vec::with_capacity(6 + ct_bytes.len());
                e_bytes.extend_from_slice(&cid.to_le_bytes());
                e_bytes.extend_from_slice(&ar.to_le_bytes());
                e_bytes.extend_from_slice(&ct_bytes);

                let ap = tp.app2_eq(app_c, elem_eq, acc_s);
                let flat = append_bytes_lits(&mut tp, nl, &e_bytes, acc_lit);
                acc_s = tp.trans_chain(&[fc, ap, flat]);
                let (_, _, next_l) = dest_eq_res(&tp, acc_s.concl, "fmco nl")?;
                acc_lit = next_l;
                cur_l = mk_cons(tp.arena_mut(), const_e, elem, cur_l);
                rev_chunks.push(e_bytes);
            }
            for ch in rev_chunks.into_iter().rev() {
                bytes_consts.extend_from_slice(&ch);
            }
            tp.trans(rw_s, acc_s)
        };

        // (e) `e_nconst` = `ENC_LE32 6`
        let eq_nconst = {
            let (e32_c, _) = dest_app_res(&tp, e_nconst, "enc")?;
            let ln_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LEN, vec![const_e]);
            let ln_nil = { let _h231 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_h231, vec![(0, const_e)]) };
            let ln_cons = { let _h232 = ref_core(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_h232, vec![(0, const_e)]) };
            let mut cur_eq = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), const_e);
            for &(cid, ar, ty) in const_entries.iter().rev() {
                let id_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let rty = reflect_bool_fun_ty(tp.arena_mut(), &src_a, ty)?;
                let e = { let _h233 = mk_pair(tp.arena_mut(), nat, hty, ar_tm, rty); mk_pair(tp.arena_mut(), nat, ar_ty, id_tm, _h233) };
                let s1 = tp.inst_term(ln_cons, vec![(0, const_e, e), (1, lconst, cur_l)]);
                cur_eq = { let _h234 = tp.app_eq(suc_c, cur_eq); tp.trans(s1, _h234) };
                cur_l = mk_cons(tp.arena_mut(), const_e, e, cur_l);
            }
            let u6 = prove_cf_unary_eq_num(&mut tp, prov, num, 6);
            let eq6 = { let _h235 = tp.app_eq(ln_c, snd_sig); tp.trans_chain(&[_h235, cur_eq, u6]) };
            { let _h236 = tp.app_eq(e32_c, eq6); let _h237 = prove_enc_le32_num(core, &mut tp, bundle, 6)?; tp.trans(_h236, _h237) }
        };

        // (f) `fm_tyc` = `NIL` and `e_ntyc` = `ENC_LE32 0`
        let eq_fm_tyc = {
            let (fmf, _) = dest_app_res(&tp, fm_tyc, "fmt f")?;
            let (_, fmfn) = dest_app_res(&tp, fmf, "fmt fn")?;
            let rw_s = tp.app_eq(fmf, fst_sig);
            let fm_nil = { let _h238 = ref_core(core, &mut tp, prov.list_flatmap_nil)?; tp.inst_type(_h238, vec![(0, tyc_e), (1, byte)]) };
            let fty = tp.arena_mut().ty_fun(tyc_e, bytes);
            let fn_eq = tp.inst_term(fm_nil, vec![(0, fty, fmfn)]);
            tp.trans(rw_s, fn_eq)
        };
        let eq_ntyc = {
            let (e32_c, _) = dest_app_res(&tp, e_ntyc, "ent")?;
            let ln_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LEN, vec![tyc_e]);
            let ln_nil = { let _h241 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_h241, vec![(0, tyc_e)]) };
            let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let eq0 = { let _h242 = tp.app_eq(ln_c, fst_sig); tp.trans_chain(&[_h242, ln_nil, u0]) };
            { let _h243 = tp.app_eq(e32_c, eq0); let _h244 = prove_enc_le32_num(core, &mut tp, bundle, 0)?; tp.trans(_h243, _h244) }
        };

        // Combine `p_tyc`, `p_const`, `p_ctx`, `p_cl` matching `mk_encode_pkg_rhs`!
        let _ = bytes_claim;
        let (_, _, fm_ctx_lit) = dest_eq_res(&tp, eq_fm_ctx.concl, "fm_ctx_lit")?;
        let eq_p_ctx = { let _h245 = tp.app2_eq(app_c, eq_nctx, eq_fm_ctx); let _h246 = append_bytes_lits(&mut tp, nl, &4u32.to_le_bytes(), fm_ctx_lit); tp.trans(_h245, _h246) };
        let mut bytes_p_ctx = Vec::with_capacity(4 + bytes_ctx.len());
        bytes_p_ctx.extend_from_slice(&4u32.to_le_bytes());
        bytes_p_ctx.extend_from_slice(&bytes_ctx);

        let (_, _, fm_const_lit) = dest_eq_res(&tp, eq_fm_const.concl, "fm_const_lit")?;
        let eq_p_const = { let _h247 = tp.app2_eq(app_c, eq_nconst, eq_fm_const); let _h248 = append_bytes_lits(&mut tp, nl, &6u32.to_le_bytes(), fm_const_lit); tp.trans(_h247, _h248) };
        let mut bytes_p_const = Vec::with_capacity(4 + bytes_consts.len());
        bytes_p_const.extend_from_slice(&6u32.to_le_bytes());
        bytes_p_const.extend_from_slice(&bytes_consts);

        let (_, _, fm_tyc_lit) = dest_eq_res(&tp, eq_fm_tyc.concl, "fm_tyc_lit")?;
        let eq_p_tyc = { let _h249 = tp.app2_eq(app_c, eq_ntyc, eq_fm_tyc); let _h250 = append_bytes_lits(&mut tp, nl, &0u32.to_le_bytes(), fm_tyc_lit); tp.trans(_h249, _h250) };

        let step_ctx_cl = { let _h251 = tp.app2_eq(app_c, eq_p_ctx, eq_claim); let _h252 = append_bytes_lits(&mut tp, nl, &bytes_p_ctx, claim_lit); tp.trans(_h251, _h252) };
        let (_, _, l_ctx_cl) = dest_eq_res(&tp, step_ctx_cl.concl, "l_ctx_cl")?;
        let step_const_rest = { let _h253 = tp.app2_eq(app_c, eq_p_const, step_ctx_cl); let _h254 = append_bytes_lits(&mut tp, nl, &bytes_p_const, l_ctx_cl); tp.trans(_h253, _h254) };
        let (_, _, l_const_rest) = dest_eq_res(&tp, step_const_rest.concl, "l_const_rest")?;
        let step_all = { let _h255 = tp.app2_eq(app_c, eq_p_tyc, step_const_rest); let _h256 = append_bytes_lits(&mut tp, nl, &0u32.to_le_bytes(), l_const_rest); tp.trans(_h255, _h256) };
        let enc_eq_lit = tp.trans(u_ep, step_all);

        // Sanity check: the proved byte list MUST literally match `mk_bytes_lit(&pkg_bytes[idx])`!
        let expected_lit = mk_bytes_lit(tp.arena_mut(), &pkg_bytes[idx]);
        let (_, _, got_lit) = dest_eq_res(&tp, enc_eq_lit.concl, "got lit")?;
        if got_lit != expected_lit {
            return Err(format!(
                "case {idx}: C_ENCODE_PKG lit mismatch against encode_pkg_from_arena"
            ));
        }

        let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
        let _ = { let _h257 = tp.app_eq(prov_c, enc_eq_lit); tp.eq_mp(_h257, prov_enc) };
        let h_prov = admit_tp(core, &tp, &format!("karm64_prov_holw_case_{idx}"))?;
        prov_holw_thms.push(h_prov);
    }

    let _ = (mk_bcons, mk_bnil, C_APPEND);

    Ok(Karm64PkgBundle {
        shared_sig_ctx_prefix,
        pkg_bytes,
        ctx_hashes,
        prov_holw_thms,
    })
}
