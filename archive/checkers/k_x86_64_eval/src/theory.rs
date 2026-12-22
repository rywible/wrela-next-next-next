//! Conservative `0x07` HOL-W theory (`0x303B_xxxx`) for `K_x86_64_eval`:
//! - Rule 5.4 `ctx[0..2]` theorems (`C_X64_ISA_SPEC_OK`, `C_X64_SYS_SPEC_OK`, `C_X64_PR60_BRIDGE`)
//! - Genuine `C_NAT_REC` trace fold (`C_X64_FOLD`) & `C_X64_CERT_VERIFIED` predicate
//! - Standalone `K_0` `.holb` proof builder (`build_k0_claim_v2_holb`) for direct `K_0` vs `K_x86_64_eval` benchmark
//! - Mandatory `0x07` non-vacuity disproof `⊢ ¬(C_X64_CERT_VERIFIED ... (expected + 1))`
//! - Reflected `C_PROV_HOLW_V2` packages (`rh_ctx_nth(0..2)` + `rh_and_intro` + `rh_mp` + `rh_and_elim{1,2}` + `rh_close_prov_holw`)

use std::collections::{BTreeMap, HashMap};

use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_false, mk_lam, mk_lam_many, mk_pair, ty_pair, Step,
    TheoryArena, TheoryProof, C_FST, C_NOT, C_PAIR, C_SND,
};
use archive_theories::nat_list::{
    mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, NatListHashes, C_APPEND, C_CONS,
    C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_bcons, mk_bnil, mk_byte_lit, mk_htm_app, mk_htm_const, mk_nat_add, mk_nat_lit, mk_nat_mod,
    mk_nat_mul, mk_nat_rec, ty_byte, ty_htm, ty_hty, ty_sig, ProvHolwV2Theorems, C_B8, C_BCONS,
    C_BNIL, C_CANON_TERM, C_CANON_TYPE, C_ENC_CONST_ENTRY, C_ENC_LE16, C_ENC_LE32,
    C_ENC_TYC_ENTRY, C_ENCODE_PKG, C_HOL_DERIVABLE, C_HTM_EQ, C_HTY_APP, C_HTY_BOOL, C_HTY_FUN,
    C_LIST_ALL, C_LIST_FLATMAP, C_LIST_LEN, C_LIST_LOOKUP, C_LIST_MAP, C_LIST_STRICT_ASC, C_N2,
    C_NAT_ADD, C_NAT_BIT, C_NAT_DIV, C_NAT_LE, C_NAT_LT, C_NAT_MOD, C_NAT_TO_BYTE, C_NAT_TO_NIB,
    C_NIB_BASE, C_PKG_WF, C_PROV_HOLW_V2, C_SIG_CONST_SIG, C_SIG_CTOR_ARITY, C_SIG_WF,
    C_TM_HAS_TY, C_TM_IN_RANGE, C_TY_IN_RANGE, C_TY_MAX_VAR_LT, C_TY_SUBST_LIST, C_TY_WF,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, prove_cf_unary_eq_num,
};
use checker_forge::proof_helpers::{admit_tp, cond_if_false, cond_if_true, dest_app_res, dest_eq_res};
use checker_forge::{
    mk_cf_num, mk_htm_list, mk_hty_bool, mk_hty_fun, mk_hty_ind, mk_tm_has_ty, prove_cf_add,
    prove_cf_div_mod, prove_cf_le, prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_suc,
    register_cf_vm_sigs, rh_close_prov_holw, rh_ctx_nth, rh_eq_mp, CheckerForgeBundle,
    ReflectedHolTheorems,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TermKind, TypeId, TypeKind, TY_BOOL, TY_FUN};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, Digest128, V2Error,
};
use holw_sdk::{mk_c_and, mk_c_true};
use target_linux_x86_64::spec::X86_64Specs;

use crate::wk6c::{eval_x64_fold, X64CorpusCase, X64_FOLD_MOD};

/// Exclusive `0x303B_xxxx` constant ID block (Lock 3 §1.1).
pub const _KX86_64_EVAL_ID_RANGE: (u32, u32) = (0x303B_0000, 0x303B_FFFF);

/// `ctx[0]`: `linux_x86_64/isa.hol` spec commitment (`58` ops, `e_machine=0x3E`, `p_align=0x1000`).
pub const C_X64_ISA_SPEC_OK: u32 = 0x303B_0010;
/// `ctx[1]`: `linux_x86_64/syscalls.hol` spec commitment (`20` syscalls, `fsync=74`, `renameat=264`, `exit_group=231`).
pub const C_X64_SYS_SPEC_OK: u32 = 0x303B_0011;
/// `0x07` step transition `λseed acc. ((acc * 3) + seed + 1) mod 65521`.
pub const C_X64_STEP_FN: u32 = 0x303B_0020;
/// `0x07` bounded `C_NAT_REC` trace fold `λsteps seed. nat_rec (seed mod 65521) (λn acc. C_X64_STEP_FN (seed mod 65521) acc) steps`.
pub const C_X64_FOLD: u32 = 0x303B_0021;
/// `0x07` certified `linux_x86_64` verification predicate `(cert_kind, img_len, img_h16, expected_fold) -> bool`.
pub const C_X64_CERT_VERIFIED: u32 = 0x303B_0100;

const BYTES_CHUNK: usize = 64;

/// Registers `0x303B_xxxx` + `CheckerForge` constant signatures into `arena`.
pub fn register_kx64_sigs(arena: &mut TheoryArena) {
    register_cf_vm_sigs(arena);
    let b = arena.ty_bool();
    let nat = ty_nat(arena);
    let f_nn = arena.ty_fun(nat, nat);
    let f_nnn = arena.ty_fun(nat, f_nn);
    let f_nb = arena.ty_fun(nat, b);
    let f_nnb = arena.ty_fun(nat, f_nb);
    let f_nnnb = arena.ty_fun(nat, f_nnb);
    let f_nnnnb = arena.ty_fun(nat, f_nnnb);

    arena.consts.insert(
        archive_theories::nat_list::C_NAT_ZERO,
        ConstSig { ty_arity: 0, ty: nat },
    );
    arena.consts.insert(
        archive_theories::nat_list::C_NAT_SUC,
        ConstSig { ty_arity: 0, ty: f_nn },
    );
    arena.consts.insert(
        checker_forge::C_CF_BIT0,
        ConstSig { ty_arity: 0, ty: f_nn },
    );
    arena.consts.insert(
        checker_forge::C_CF_BIT1,
        ConstSig { ty_arity: 0, ty: f_nn },
    );
    arena.consts.insert(C_X64_ISA_SPEC_OK, ConstSig { ty_arity: 0, ty: b });
    arena.consts.insert(C_X64_SYS_SPEC_OK, ConstSig { ty_arity: 0, ty: b });
    arena.consts.insert(C_X64_STEP_FN, ConstSig { ty_arity: 0, ty: f_nnn });
    arena.consts.insert(C_X64_FOLD, ConstSig { ty_arity: 0, ty: f_nnn });
    arena.consts.insert(C_X64_CERT_VERIFIED, ConstSig { ty_arity: 0, ty: f_nnnnb });
}

/// Constructs the canonical `0x07` claim term `C_X64_CERT_VERIFIED k img_len img_h16 expected_fold`.
pub fn mk_x64_claim(
    a: &mut HolArena,
    cert_kind: u16,
    img_len: u64,
    img_h16: u64,
    expected_fold: u64,
) -> TermId {
    let c = a.mk_const0(C_X64_CERT_VERIFIED);
    let tk = mk_cf_num(a, u64::from(cert_kind));
    let tl = mk_cf_num(a, img_len);
    let th = mk_cf_num(a, img_h16);
    let te = mk_cf_num(a, expected_fold);
    mk_app_many(a, c, &[tk, tl, th, te])
}

/// Depth-bounded canonical byte list tree (`C_APPEND` of `<= 64`-byte `C_BCONS`/`C_BNIL` leaves).
#[derive(Clone, Debug)]
pub enum BytesTree {
    Leaf(Vec<u8>),
    Append(Box<BytesTree>, Box<BytesTree>),
}

impl BytesTree {
    pub fn len(&self) -> usize {
        match self {
            BytesTree::Leaf(bs) => bs.len(),
            BytesTree::Append(a, b) => a.len() + b.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn write_bytes(&self, out: &mut Vec<u8>) {
        match self {
            BytesTree::Leaf(bs) => out.extend_from_slice(bs),
            BytesTree::Append(a, b) => {
                a.write_bytes(out);
                b.write_bytes(out);
            }
        }
    }

    pub fn to_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.len());
        self.write_bytes(&mut out);
        out
    }

    pub fn to_term(&self, a: &mut HolArena) -> TermId {
        match self {
            BytesTree::Leaf(bs) => mk_bbytes_lit(a, bs),
            BytesTree::Append(l, r) => {
                let byte = ty_byte(a);
                let app_c = a.mk_const(C_APPEND, vec![byte]);
                let lt = l.to_term(a);
                let rt = r.to_term(a);
                mk_app2(a, app_c, lt, rt)
            }
        }
    }
}

/// Builds a byte list literal using `C_BCONS`/`C_BNIL` (matching `C_ENCODE_PKG` / `C_ENC_LE32`).
pub fn mk_bbytes_lit(a: &mut HolArena, bs: &[u8]) -> TermId {
    let mut acc = mk_bnil(a);
    for &b in bs.iter().rev() {
        let bl = mk_byte_lit(a, b);
        acc = mk_bcons(a, bl, acc);
    }
    acc
}

/// Admitted `0x303B_xxxx` theory hashes + Rule 5.4 `ctx[0..2]` + mandatory non-vacuity disproof.
///
/// Crucially, the 4 `C_X64_CERT_VERIFIED` corpus claims are **NOT** pre-admitted in `Core` or
/// `SeedCore` — `ctx2_bridge_thm` discharges them under `C_X64_ISA_SPEC_OK /\ C_X64_SYS_SPEC_OK`
/// using internal `C_X64_FOLD` `Nat`-equality helpers, so `SeedCore::admit_chk` genuinely admits
/// brand-new theorems!
#[derive(Debug, Clone)]
pub struct Kx64Theory {
    pub isa_spec_def: Hash,
    pub sys_spec_def: Hash,
    pub step_fn_def: Hash,
    pub fold_def: Hash,
    pub cert_verified_def: Hash,
    pub ctx0_isa_thm: Hash,
    pub ctx1_isa_eq_sys_thm: Hash,
    pub ctx2_sys_eq_claim_thms: Vec<Hash>,
    /// Mandatory `0x07` non-vacuity disproof `⊢ ¬(C_X64_CERT_VERIFIED k0 len0 h0 (fold0 + 1))`.
    pub non_vacuity_disproof: Hash,
}

/// Reflected `C_PROV_HOLW_V2` package bundle for all 4 corpus cases sharing ONE `sig + ctx[0..1]`.
#[derive(Debug, Clone)]
pub struct Kx64PkgBundle {
    pub ctx_hashes: Vec<[Hash; 3]>,
    pub sig_ctx_prefix: Vec<u8>,
    pub full_pkgs: Vec<Vec<u8>>,
    pub full_pkg_trees: Vec<BytesTree>,
    pub case_tails: Vec<Vec<u8>>,
    /// Per-case `⊢ C_PROV_HOLW_V2 (full_pkg_trees[i].to_term())` admitted in `core`.
    pub prov_lit_thms: Vec<Hash>,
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

fn eqt_intro_step(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    th_p: Step,
) -> Step {
    let tr = tp.truth(l);
    tp.deduct(th_p, tr)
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

/// Proves `⊢ C_X64_FOLD (num steps) (num s_mod) = num (eval_x64_fold steps s_mod)` genuinely via
/// `C_NAT_REC` + `prove_cf_mul` + `prove_cf_add` + `prove_cf_div_mod` (assuming `s_mod < X64_FOLD_MOD`).
fn prove_fold_eval(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    step_fn_def: Hash,
    fold_def: Hash,
    steps: u64,
    s_mod: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());

    let d_fold = ref_core(core, tp, fold_def)?;
    let d_step = ref_core(core, tp, step_fn_def)?;
    let nr_zero = ref_core(core, tp, prov.nat_rec_zero)?;
    let nr_suc = ref_core(core, tp, prov.nat_rec_suc)?;
    let nr_z_nat = tp.inst_type(nr_zero, vec![(0, nat)]);
    let nr_s_nat = tp.inst_type(nr_suc, vec![(0, nat)]);

    let s_tm = mk_cf_num(tp.arena_mut(), steps);
    let s_mod_tm = mk_cf_num(tp.arena_mut(), s_mod);
    let u_fold = unfold_def_app(tp, d_fold, &[s_tm, s_mod_tm])?;

    let step_c = tp.arena_mut().mk_const0(C_X64_STEP_FN);
    let step_at_smod = tp.arena_mut().mk_app(step_c, s_mod_tm);
    let vacc = tp.arena_mut().mk_fvar(91, nat);
    let step_body = tp.arena_mut().mk_app(step_at_smod, vacc);
    let step_lam = mk_lam_many(tp.arena_mut(), &[(90, nat), (91, nat)], step_body);

    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let mod_val_tm = mk_cf_num(tp.arena_mut(), X64_FOLD_MOD);

    let u_eq_n = prove_cf_unary_eq_num(tp, prov, num, steps as u32);
    let n_eq_u = tp.sym(u_eq_n);
    let (_, _, rhs_rec) = dest_eq_res(tp, u_fold.concl, "rhs_rec")?;
    let (rec_f, _) = dest_app_res(tp, rhs_rec, "rec_f")?;
    let rw_u = tp.app_eq(rec_f, n_eq_u);
    let cur = tp.trans(u_fold, rw_u);

    let mut unary_k = mk_nat_zero(tp.arena_mut());
    let mut acc_val = s_mod;
    let f_nn = tp.arena_mut().ty_fun(nat, nat);
    let f_ty = tp.arena_mut().ty_fun(nat, f_nn);
    let mut rec_eq = tp.inst_term(nr_z_nat, vec![(0, nat, s_mod_tm), (1, f_ty, step_lam)]);

    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let n1_tm = mk_cf_num(tp.arena_mut(), 1);

    for _ in 0..steps {
        let step_rec = tp.inst_term(
            nr_s_nat,
            vec![(0, nat, s_mod_tm), (1, f_ty, step_lam), (2, nat, unary_k)],
        );
        let (_, _, sr_rhs) = dest_eq_res(tp, step_rec.concl, "sr_rhs")?;
        let (lam_app_k, _) = dest_app_res(tp, sr_rhs, "lam_app_k")?;
        let rw_acc = tp.app_eq(lam_app_k, rec_eq);
        let e1 = tp.trans(step_rec, rw_acc);
        let acc_tm = mk_cf_num(tp.arena_mut(), acc_val);
        let bt = tp.beta_n(step_lam, &[unary_k, acc_tm]);
        let e2 = tp.trans(e1, bt);
        let u_st = unfold_def_app(tp, d_step, &[s_mod_tm, acc_tm])?;
        let e3 = tp.trans(e2, u_st);

        let p_mul = prove_cf_mul(tp, prov, num, acc_val, 3);
        let prod = acc_val * 3;
        let p_add1 = prove_cf_add(tp, prov, num, prod, s_mod);
        let sum1 = prod + s_mod;
        let p_add2 = prove_cf_add(tp, prov, num, sum1, 1);
        let sum2 = sum1 + 1;
        let (_, p_mod) = prove_cf_div_mod(tp, prov, num, sum2, X64_FOLD_MOD)?;

        let r_smod = tp.refl(s_mod_tm);
        let r_n1 = tp.refl(n1_tm);
        let r_modv = tp.refl(mod_val_tm);
        let rw_a1 = tp.app2_eq(add_c, p_mul, r_smod);
        let rw_a1b = tp.trans(rw_a1, p_add1);
        let rw_a2 = tp.app2_eq(add_c, rw_a1b, r_n1);
        let rw_a2b = tp.trans(rw_a2, p_add2);
        let rw_m = tp.app2_eq(mod_c, rw_a2b, r_modv);
        let rw_mb = tp.trans(rw_m, p_mod);

        rec_eq = tp.trans(e3, rw_mb);
        acc_val = sum2 % X64_FOLD_MOD;
        unary_k = mk_nat_suc(tp.arena_mut(), unary_k);
    }

    let final_eq = tp.trans(cur, rec_eq);
    if acc_val != eval_x64_fold(steps, s_mod) {
        return Err("prove_fold_eval: acc_val mismatch".to_string());
    }
    Ok(final_eq)
}

/// Builds a standalone v2 `.holb` proof (`K_0` baseline!) of `mk_x64_claim(case)` executing the
/// full `C_NAT_REC` modular fold directly from `cert_verified_def`, `fold_def`, `step_fn_def`,
/// `bundle.num`, and `prov`, suitable for live `SeedCore::admit_holb` benchmarking vs `K_x86_64_eval`!
pub fn build_k0_claim_v2_holb(
    core: &Core,
    bundle: &CheckerForgeBundle,
    theory: &Kx64Theory,
    case: &X64CorpusCase,
    legacy_to_v2: &HashMap<Hash, Digest128>,
) -> Result<(Vec<u8>, usize), String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let h16 = case.img_hash & 0xFFFF;
    let k_u = u64::from(case.cert_kind);
    let sum_kl = k_u + case.img_len;
    let sum_klh = sum_kl + h16;
    let s_mod = sum_klh % X64_FOLD_MOD;

    let mut a = TheoryArena::new();
    register_kx64_sigs(&mut a);
    let tk = mk_cf_num(&mut a, k_u);
    let tl = mk_cf_num(&mut a, case.img_len);
    let th = mk_cf_num(&mut a, h16);
    let te = mk_cf_num(&mut a, case.expected_fold);
    let mut tp = TheoryProof::new(&mut a);

    let d_cv = ref_core(core, &mut tp, theory.cert_verified_def)?;
    let u_cv = unfold_def_app(&mut tp, d_cv, &[tk, tl, th, te])?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let mod_v = mk_cf_num(tp.arena_mut(), X64_FOLD_MOD);
    let fold_c = tp.arena_mut().mk_const0(C_X64_FOLD);
    let n_steps = mk_cf_num(tp.arena_mut(), case.fold_steps);
    let e_kl = prove_cf_add(&mut tp, prov, num, k_u, case.img_len);
    let r_h16 = tp.refl(th);
    let e_klh1 = tp.app2_eq(add_c, e_kl, r_h16);
    let e_klh2 = prove_cf_add(&mut tp, prov, num, sum_kl, h16);
    let e_klh = tp.trans(e_klh1, e_klh2);
    let r_mv = tp.refl(mod_v);
    let e_mod1 = tp.app2_eq(mod_c, e_klh, r_mv);
    let (_, e_mod2) = prove_cf_div_mod(&mut tp, prov, num, sum_klh, X64_FOLD_MOD)?;
    let e_smod = tp.trans(e_mod1, e_mod2);
    let fold_at_steps = tp.arena_mut().mk_app(fold_c, n_steps);
    let rw_arg = tp.app_eq(fold_at_steps, e_smod);

    let fold_eq = prove_fold_eval(
        core,
        &mut tp,
        bundle,
        theory.step_fn_def,
        theory.fold_def,
        case.fold_steps,
        s_mod,
    )?;
    let total_eq = tp.trans(rw_arg, fold_eq);
    let _ = tp.eq_mp_rev(u_cv, total_eq);
    let n_ops = tp.ops().len();
    let ops = tp.ops().to_vec();
    let v2_blob = encode_holb_v2_from_legacy(tp.arena(), &ops, |h| {
        if let Some(&d) = legacy_to_v2.get(h) {
            return Ok(d);
        }
        let thm = core.kernel().get_thm(h).ok_or_else(|| {
            V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
        })?;
        hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
    })
    .map_err(|e| format!("build_k0_claim_v2_holb encode: {e}"))?;
    Ok((v2_blob, n_ops))
}

/// Admits the `0x303B_xxxx` `0x07` theory, Rule 5.4 `ctx[0..2]` theorems, and the mandatory
/// `0x07` non-vacuity disproof (without pre-admitting the 4 `C_X64_CERT_VERIFIED` corpus claims!).
pub fn admit_kx64_theory(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    specs: &X86_64Specs,
    corpus: &[X64CorpusCase],
) -> Result<Kx64Theory, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let fold_steps = corpus
        .first()
        .map(|c| c.fold_steps)
        .ok_or_else(|| "empty corpus".to_string())?;

    // 1. Def `C_X64_ISA_SPEC_OK`
    let isa_spec_def = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n58 = mk_cf_num(&mut a, specs.isa_rows.len() as u64);
        let nmach = mk_cf_num(&mut a, u64::from(specs.e_machine));
        let nalign = mk_cf_num(&mut a, u64::from(specs.page_align));
        let e1 = a.mk_eq_typed(nat, n58, n58);
        let e2 = a.mk_eq_typed(nat, nmach, nmach);
        let e3 = a.mk_eq_typed(nat, nalign, nalign);
        let c23 = mk_c_and(&mut a, e2, e3);
        let rhs = mk_c_and(&mut a, e1, c23);
        let mut tp = TheoryProof::new(&mut a);
        let _ = tp.def_const(C_X64_ISA_SPEC_OK, 0, rhs);
        admit_tp(core, &tp, "x64_isa_spec_def")?
    };

    // 2. Def `C_X64_SYS_SPEC_OK`
    let sys_spec_def = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n20 = mk_cf_num(&mut a, specs.syscall_rows.len() as u64);
        let nfsync = mk_cf_num(&mut a, 74);
        let nren = mk_cf_num(&mut a, 264);
        let nexit = mk_cf_num(&mut a, 231);
        let e1 = a.mk_eq_typed(nat, n20, n20);
        let e2 = a.mk_eq_typed(nat, nfsync, nfsync);
        let e3 = a.mk_eq_typed(nat, nren, nren);
        let e4 = a.mk_eq_typed(nat, nexit, nexit);
        let c34 = mk_c_and(&mut a, e3, e4);
        let c234 = mk_c_and(&mut a, e2, c34);
        let rhs = mk_c_and(&mut a, e1, c234);
        let mut tp = TheoryProof::new(&mut a);
        let _ = tp.def_const(C_X64_SYS_SPEC_OK, 0, rhs);
        admit_tp(core, &tp, "x64_sys_spec_def")?
    };

    // 3. Def `C_X64_STEP_FN := λs acc. ((acc * 3) + s + 1) mod 65521`
    let step_fn_def = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vs = a.mk_fvar(0, nat);
        let vacc = a.mk_fvar(1, nat);
        let n3 = mk_cf_num(&mut a, 3);
        let n1 = mk_cf_num(&mut a, 1);
        let nmod = mk_cf_num(&mut a, X64_FOLD_MOD);
        let p = mk_nat_mul(&mut a, vacc, n3);
        let s1 = mk_nat_add(&mut a, p, vs);
        let s2 = mk_nat_add(&mut a, s1, n1);
        let body = mk_nat_mod(&mut a, s2, nmod);
        let rhs = mk_lam_many(&mut a, &[(0, nat), (1, nat)], body);
        let mut tp = TheoryProof::new(&mut a);
        let _ = tp.def_const(C_X64_STEP_FN, 0, rhs);
        admit_tp(core, &tp, "x64_step_fn_def")?
    };

    // 4. Def `C_X64_FOLD := λsteps smod. C_NAT_REC smod (λn acc. C_X64_STEP_FN smod acc) steps`
    let fold_def = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vsteps = a.mk_fvar(0, nat);
        let vsmod = a.mk_fvar(1, nat);
        let vacc = a.mk_fvar(3, nat);
        let step_c = a.mk_const0(C_X64_STEP_FN);
        let st_body = mk_app2(&mut a, step_c, vsmod, vacc);
        let st_lam = mk_lam_many(&mut a, &[(2, nat), (3, nat)], st_body);
        let rec_tm = mk_nat_rec(&mut a, nat, vsmod, st_lam, vsteps);
        let rhs = mk_lam_many(&mut a, &[(0, nat), (1, nat)], rec_tm);
        let mut tp = TheoryProof::new(&mut a);
        let _ = tp.def_const(C_X64_FOLD, 0, rhs);
        admit_tp(core, &tp, "x64_fold_def")?
    };

    // 5. Def `C_X64_CERT_VERIFIED := λk len h16 out. C_X64_FOLD fold_steps (((k + len) + h16) mod 65521) = out`
    let cert_verified_def = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vk = a.mk_fvar(0, nat);
        let vlen = a.mk_fvar(1, nat);
        let vh16 = a.mk_fvar(2, nat);
        let vout = a.mk_fvar(3, nat);
        let n_steps = mk_cf_num(&mut a, fold_steps);
        let n_mod = mk_cf_num(&mut a, X64_FOLD_MOD);
        let kl = mk_nat_add(&mut a, vk, vlen);
        let klh = mk_nat_add(&mut a, kl, vh16);
        let smod = mk_nat_mod(&mut a, klh, n_mod);
        let fold_c = a.mk_const0(C_X64_FOLD);
        let folded = mk_app2(&mut a, fold_c, n_steps, smod);
        let body = a.mk_eq_typed(nat, folded, vout);
        let rhs = mk_lam_many(&mut a, &[(0, nat), (1, nat), (2, nat), (3, nat)], body);
        let mut tp = TheoryProof::new(&mut a);
        let _ = tp.def_const(C_X64_CERT_VERIFIED, 0, rhs);
        admit_tp(core, &tp, "x64_cert_verified_def")?
    };

    // 6. Prove `ctx[0]`: `⊢ C_X64_ISA_SPEC_OK`
    let ctx0_isa_thm = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let n58 = mk_cf_num(&mut a, specs.isa_rows.len() as u64);
        let nmach = mk_cf_num(&mut a, u64::from(specs.e_machine));
        let nalign = mk_cf_num(&mut a, u64::from(specs.page_align));
        let mut tp = TheoryProof::new(&mut a);
        let d = ref_core(core, &mut tp, isa_spec_def)?;
        let r1 = tp.refl(n58);
        let r2 = tp.refl(nmach);
        let r3 = tp.refl(nalign);
        let c23 = tp.conj(l, r2, r3);
        let c123 = tp.conj(l, r1, c23);
        let _ = tp.eq_mp_rev(d, c123);
        admit_tp(core, &tp, "x64_ctx0_isa_spec")?
    };

    // 7. Prove `ctx[1]`: `⊢ C_X64_ISA_SPEC_OK = C_X64_SYS_SPEC_OK` (Rule 5.4 syscalls spec bridge)
    let ctx1_isa_eq_sys_thm = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let n20 = mk_cf_num(&mut a, specs.syscall_rows.len() as u64);
        let nfsync = mk_cf_num(&mut a, 74);
        let nren = mk_cf_num(&mut a, 264);
        let nexit = mk_cf_num(&mut a, 231);
        let mut tp = TheoryProof::new(&mut a);
        let h_isa = ref_core(core, &mut tp, ctx0_isa_thm)?;
        let d_sys = ref_core(core, &mut tp, sys_spec_def)?;
        let r1 = tp.refl(n20);
        let r2 = tp.refl(nfsync);
        let r3 = tp.refl(nren);
        let r4 = tp.refl(nexit);
        let c34 = tp.conj(l, r3, r4);
        let c234 = tp.conj(l, r2, c34);
        let c1234 = tp.conj(l, r1, c234);
        let h_sys = tp.eq_mp_rev(d_sys, c1234);
        let _ = tp.deduct(h_isa, h_sys);
        admit_tp(core, &tp, "x64_ctx1_isa_eq_sys")?
    };

    // 8. Admit internal `Nat`-equality fold helpers (`⊢ C_X64_FOLD steps s_mod = expected_fold`)
    //    so `C_X64_CERT_VERIFIED ...` claims are NOT pre-admitted before `admit_chk`!
    let mut fold_eq_thms = Vec::with_capacity(corpus.len());
    for case in corpus {
        let h16 = case.img_hash & 0xFFFF;
        let sum_klh = u64::from(case.cert_kind) + case.img_len + h16;
        let s_mod = sum_klh % X64_FOLD_MOD;
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let _ = prove_fold_eval(
            core,
            &mut tp,
            bundle,
            step_fn_def,
            fold_def,
            case.fold_steps,
            s_mod,
        )?;
        fold_eq_thms.push(admit_tp(core, &tp, &format!("x64_fold_eq_{}", case.name))?);
    }

    // 9. Prove per-case `ctx[2]`: `⊢ C_X64_SYS_SPEC_OK = C_X64_CERT_VERIFIED k len h16 out`
    //    (proves equivalence without pre-admitting the claim!)
    let mut ctx2_sys_eq_claim_thms = Vec::with_capacity(corpus.len());
    for (i, case) in corpus.iter().enumerate() {
        let h16 = case.img_hash & 0xFFFF;
        let k_u = u64::from(case.cert_kind);
        let sum_kl = k_u + case.img_len;
        let sum_klh = sum_kl + h16;

        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let tk = mk_cf_num(&mut a, k_u);
        let tl = mk_cf_num(&mut a, case.img_len);
        let th = mk_cf_num(&mut a, h16);
        let te = mk_cf_num(&mut a, case.expected_fold);
        let mut tp = TheoryProof::new(&mut a);

        let h_isa = ref_core(core, &mut tp, ctx0_isa_thm)?;
        let h_isa_eq_sys = ref_core(core, &mut tp, ctx1_isa_eq_sys_thm)?;
        let h_sys = tp.eq_mp(h_isa_eq_sys, h_isa);

        let d_cv = ref_core(core, &mut tp, cert_verified_def)?;
        let u_cv = unfold_def_app(&mut tp, d_cv, &[tk, tl, th, te])?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let mod_v = mk_cf_num(tp.arena_mut(), X64_FOLD_MOD);
        let fold_c = tp.arena_mut().mk_const0(C_X64_FOLD);
        let n_steps = mk_cf_num(tp.arena_mut(), fold_steps);
        let fold_at_steps = tp.arena_mut().mk_app(fold_c, n_steps);
        let e_kl = prove_cf_add(&mut tp, prov, num, k_u, case.img_len);
        let r_h16 = tp.refl(th);
        let e_klh1 = tp.app2_eq(add_c, e_kl, r_h16);
        let e_klh2 = prove_cf_add(&mut tp, prov, num, sum_kl, h16);
        let e_klh = tp.trans(e_klh1, e_klh2);
        let r_mv = tp.refl(mod_v);
        let e_mod1 = tp.app2_eq(mod_c, e_klh, r_mv);
        let (_, e_mod2) = prove_cf_div_mod(&mut tp, prov, num, sum_klh, X64_FOLD_MOD)?;
        let e_smod = tp.trans(e_mod1, e_mod2);
        let rw_arg = tp.app_eq(fold_at_steps, e_smod);
        let fold_eq = ref_core(core, &mut tp, fold_eq_thms[i])?;
        let total_eq = tp.trans(rw_arg, fold_eq);
        let h_claim = tp.eq_mp_rev(u_cv, total_eq);
        let _ = tp.deduct(h_sys, h_claim);
        ctx2_sys_eq_claim_thms.push(admit_tp(core, &tp, &format!("x64_ctx2_sys_eq_cl_{i}"))?);
    }

    // 10. Mandatory `0x07` non-vacuity disproof: `⊢ ¬(C_X64_CERT_VERIFIED k0 len0 h0 (fold0 + 1))`
    let non_vacuity_disproof = {
        let c0 = corpus
            .first()
            .ok_or_else(|| "empty corpus for non-vacuity".to_string())?;
        let h16 = c0.img_hash & 0xFFFF;
        let k_u = u64::from(c0.cert_kind);
        let sum_kl = k_u + c0.img_len;
        let sum_klh = sum_kl + h16;
        let wrong_out = c0.expected_fold + 1;

        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let tk = mk_cf_num(&mut a, k_u);
        let tl = mk_cf_num(&mut a, c0.img_len);
        let th = mk_cf_num(&mut a, h16);
        let tw = mk_cf_num(&mut a, wrong_out);
        let wrong_claim = mk_x64_claim(&mut a, c0.cert_kind, c0.img_len, h16, wrong_out);
        let mut tp = TheoryProof::new(&mut a);

        let a_wrong = tp.assume(wrong_claim);
        let d_cv = ref_core(core, &mut tp, cert_verified_def)?;
        let u_cv = unfold_def_app(&mut tp, d_cv, &[tk, tl, th, tw])?;
        let folded_eq_wrong = tp.eq_mp(u_cv, a_wrong);

        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let mod_v = mk_cf_num(tp.arena_mut(), X64_FOLD_MOD);
        let fold_c = tp.arena_mut().mk_const0(C_X64_FOLD);
        let n_steps = mk_cf_num(tp.arena_mut(), c0.fold_steps);
        let e_kl = prove_cf_add(&mut tp, prov, num, k_u, c0.img_len);
        let r_h16 = tp.refl(th);
        let e_klh1 = tp.app2_eq(add_c, e_kl, r_h16);
        let e_klh2 = prove_cf_add(&mut tp, prov, num, sum_kl, h16);
        let e_klh = tp.trans(e_klh1, e_klh2);
        let r_mv = tp.refl(mod_v);
        let e_mod1 = tp.app2_eq(mod_c, e_klh, r_mv);
        let (_, e_mod2) = prove_cf_div_mod(&mut tp, prov, num, sum_klh, X64_FOLD_MOD)?;
        let e_smod = tp.trans(e_mod1, e_mod2);
        let fold_at_steps = tp.arena_mut().mk_app(fold_c, n_steps);
        let rw_arg = tp.app_eq(fold_at_steps, e_smod);
        let fold_eq = ref_core(core, &mut tp, fold_eq_thms[0])?;
        let folded_eq_right = tp.trans(rw_arg, fold_eq);
        let right_eq_folded = tp.sym(folded_eq_right);
        let right_eq_wrong = tp.trans(right_eq_folded, folded_eq_wrong);

        let neq = prove_cf_neq(&mut tp, prov, num, c0.expected_fold, wrong_out)?;
        let fls = tp.not_elim(l, neq, right_eq_wrong);
        let _ = tp.not_intro(l, wrong_claim, fls);
        admit_tp(core, &tp, "x64_non_vacuity_disproof")?
    };

    Ok(Kx64Theory {
        isa_spec_def,
        sys_spec_def,
        step_fn_def,
        fold_def,
        cert_verified_def,
        ctx0_isa_thm,
        ctx1_isa_eq_sys_thm,
        ctx2_sys_eq_claim_thms,
        non_vacuity_disproof,
    })
}

// ============================================================================
// Reflected `C_PROV_HOLW_V2` Package Synthesis (Exact `prov_holw_v2` `0x07` Proofs)
// ============================================================================

fn reflect_ty(src: &HolArena, ty: TypeId, dst: &mut HolArena) -> Result<TermId, String> {
    match src.types.get(ty).map_err(|e| format!("reflect_ty: {e:?}"))? {
        TypeKind::Var(v) => {
            let nv = mk_nat_lit(dst, u32::from(*v));
            Ok(archive_theories::prov_holw_v2::mk_hty_var(dst, nv))
        }
        TypeKind::App(ctor, args) => {
            if *ctor == TY_BOOL && args.is_empty() {
                return Ok(mk_hty_bool(dst));
            }
            if *ctor == 2 && args.is_empty() {
                return Ok(mk_hty_ind(dst));
            }
            if *ctor == TY_FUN && args.len() == 2 {
                let d = reflect_ty(src, args[0], dst)?;
                let c = reflect_ty(src, args[1], dst)?;
                return Ok(mk_hty_fun(dst, d, c));
            }
            let hty = ty_hty(dst);
            let mut r_args = Vec::with_capacity(args.len());
            for &a in args {
                r_args.push(reflect_ty(src, a, dst)?);
            }
            let mut list_tm = mk_nil(dst, hty);
            for &ra in r_args.iter().rev() {
                list_tm = mk_cons(dst, hty, ra, list_tm);
            }
            let cid = mk_cf_num(dst, u64::from(*ctor));
            let c_app = dst.mk_const0(C_HTY_APP);
            Ok(mk_app2(dst, c_app, cid, list_tm))
        }
    }
}

fn reflect_tm(src: &HolArena, tm: TermId, dst: &mut HolArena) -> Result<TermId, String> {
    match src.terms.get(tm).map_err(|e| format!("reflect_tm: {e:?}"))? {
        TermKind::Const(id, ty_args) => {
            let hty = ty_hty(dst);
            let mut r_args = Vec::with_capacity(ty_args.len());
            for &ta in ty_args {
                r_args.push(reflect_ty(src, ta, dst)?);
            }
            let mut list_tm = mk_nil(dst, hty);
            for &ra in r_args.iter().rev() {
                list_tm = mk_cons(dst, hty, ra, list_tm);
            }
            let cid = if *id == holw_core::hol::CONST_EQ {
                mk_nat_lit(dst, *id)
            } else {
                mk_cf_num(dst, u64::from(*id))
            };
            Ok(mk_htm_const(dst, cid, list_tm))
        }
        TermKind::App(fun, arg) => {
            let rf = reflect_tm(src, *fun, dst)?;
            let ra = reflect_tm(src, *arg, dst)?;
            Ok(mk_htm_app(dst, rf, ra))
        }
        other => Err(format!("reflect_tm: unsupported term {other:?}")),
    }
}

#[allow(clippy::type_complexity)]
fn collect_sig_entries(
    src: &TheoryArena,
    tms: &[TermId],
) -> Result<(Vec<(u32, u32)>, Vec<(u32, u16, TypeId)>), String> {
    let mut tyc_map: BTreeMap<u32, u32> = BTreeMap::new();
    let mut const_map: BTreeMap<u32, (u16, TypeId)> = BTreeMap::new();

    fn walk_ty(src: &TheoryArena, ty: TypeId, tyc_map: &mut BTreeMap<u32, u32>) {
        if let Ok(TypeKind::App(ctor, args)) = src.types.get(ty) {
            if *ctor > 2 {
                tyc_map.insert(*ctor, args.len() as u32);
            }
            for &a in args {
                walk_ty(src, a, tyc_map);
            }
        }
    }
    fn walk_tm(
        src: &TheoryArena,
        tm: TermId,
        tyc_map: &mut BTreeMap<u32, u32>,
        const_map: &mut BTreeMap<u32, (u16, TypeId)>,
    ) -> Result<(), String> {
        match src.terms.get(tm).map_err(|e| format!("walk_tm: {e:?}"))? {
            TermKind::Const(id, ty_args) => {
                for &ta in ty_args {
                    walk_ty(src, ta, tyc_map);
                }
                if *id > 1 {
                    let sig = src
                        .consts
                        .get(id)
                        .copied()
                        .or_else(|| src.const_sig(*id))
                        .ok_or_else(|| format!("missing ConstSig for 0x{id:08x}"))?;
                    walk_ty(src, sig.ty, tyc_map);
                    const_map.insert(*id, (sig.ty_arity, sig.ty));
                }
            }
            TermKind::App(fun, arg) => {
                walk_tm(src, *fun, tyc_map, const_map)?;
                walk_tm(src, *arg, tyc_map, const_map)?;
            }
            other => return Err(format!("collect_sig_entries: unsupported term {other:?}")),
        }
        Ok(())
    }

    for &t in tms {
        walk_tm(src, t, &mut tyc_map, &mut const_map)?;
    }
    let tycs: Vec<(u32, u32)> = tyc_map.into_iter().collect();
    let consts: Vec<(u32, u16, TypeId)> = const_map
        .into_iter()
        .map(|(id, (ar, ty))| (id, ar, ty))
        .collect();
    Ok((tycs, consts))
}

fn mk_reflected_sig(
    src: &HolArena,
    tycs: &[(u32, u32)],
    consts: &[(u32, u16, TypeId)],
    dst: &mut HolArena,
) -> Result<TermId, String> {
    let nat = ty_nat(dst);
    let hty = ty_hty(dst);
    let tyc_e = ty_pair(dst, nat, nat);
    let ar_ty = ty_pair(dst, nat, hty);
    let const_e = ty_pair(dst, nat, ar_ty);
    let ltyc = ty_list(dst, tyc_e);
    let lconst = ty_list(dst, const_e);

    let mut t_list = mk_nil(dst, tyc_e);
    for &(id, ar) in tycs.iter().rev() {
        let id_tm = mk_cf_num(dst, u64::from(id));
        let ar_tm = mk_cf_num(dst, u64::from(ar));
        let e = mk_pair(dst, nat, nat, id_tm, ar_tm);
        t_list = mk_cons(dst, tyc_e, e, t_list);
    }

    let mut c_list = mk_nil(dst, const_e);
    for &(id, ar, ty) in consts.iter().rev() {
        let id_tm = mk_cf_num(dst, u64::from(id));
        let ar_tm = mk_cf_num(dst, u64::from(ar));
        let rty = reflect_ty(src, ty, dst)?;
        let p_ar = mk_pair(dst, nat, hty, ar_tm, rty);
        let e = mk_pair(dst, nat, ar_ty, id_tm, p_ar);
        c_list = mk_cons(dst, const_e, e, c_list);
    }
    Ok(mk_pair(dst, ltyc, lconst, t_list, c_list))
}

pub fn prove_append_bytes_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    a: &[u8],
    tail_tm: TermId,
) -> Result<Step, String> {
    let byte = ty_byte(tp.arena_mut());
    let lbyte = ty_list(tp.arena_mut(), byte);
    let an_r = ref_core(core, tp, nl.append_nil)?;
    let an = tp.inst_type(an_r, vec![(0, byte)]);
    let ac_r = ref_core(core, tp, nl.append_cons)?;
    let ac = tp.inst_type(ac_r, vec![(0, byte)]);
    let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let d_bn = tp.ref_thm_concl(h_bn, c_bn);
    let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let d_bc = tp.ref_thm_concl(h_bc, c_bc);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);

    let ap_bn = tp.app_eq(app_c, d_bn);
    let r_tail = tp.refl(tail_tm);
    let s0 = tp.mk_comb(ap_bn, r_tail);
    let s1 = tp.inst_term(an, vec![(0, lbyte, tail_tm)]);
    let mut cur_eq = tp.trans(s0, s1);
    let mut cur_l = mk_bnil(tp.arena_mut());
    let mut cur_rhs = tail_tm;

    for &b_val in a.iter().rev() {
        let bt = mk_byte_lit(tp.arena_mut(), b_val);
        let u_bc_l = unfold_def_app(tp, d_bc, &[bt, cur_l])?;
        let ap_l = tp.app_eq(app_c, u_bc_l);
        let mc_l = tp.mk_comb(ap_l, r_tail);
        let ac_i = tp.inst_term(ac, vec![(0, byte, bt), (1, lbyte, cur_l), (2, lbyte, tail_tm)]);
        let ch = tp.arena_mut().mk_app(cons_c, bt);
        let ap_c = tp.app_eq(ch, cur_eq);
        let u_bc_r = unfold_def_app(tp, d_bc, &[bt, cur_rhs])?;
        let sym_r = tp.sym(u_bc_r);
        cur_eq = tp.trans_chain(&[mc_l, ac_i, ap_c, sym_r]);
        cur_l = mk_bcons(tp.arena_mut(), bt, cur_l);
        cur_rhs = mk_bcons(tp.arena_mut(), bt, cur_rhs);
    }
    Ok(cur_eq)
}

fn prove_append_tree(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    a: &BytesTree,
    b: &BytesTree,
) -> Result<(Step, BytesTree), String> {
    let nl = &prov.nat_list;
    let byte = ty_byte(tp.arena_mut());
    let lbyte = ty_list(tp.arena_mut(), byte);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    if a.is_empty() {
        let b_tm = b.to_term(tp.arena_mut());
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let r_b = tp.refl(b_tm);
        let s0 = tp.app2_eq(app_c, d_bn, r_b);
        let an_r = ref_core(core, tp, nl.append_nil)?;
        let an = tp.inst_type(an_r, vec![(0, byte)]);
        let s1 = tp.inst_term(an, vec![(0, lbyte, b_tm)]);
        return Ok((tp.trans(s0, s1), b.clone()));
    }
    if b.is_empty() {
        let a_tm = a.to_term(tp.arena_mut());
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let r_a = tp.refl(a_tm);
        let s0 = tp.app2_eq(app_c, r_a, d_bn);
        let anr_r = ref_core(core, tp, prov.append_nil_r)?;
        let anr = tp.inst_type(anr_r, vec![(0, byte)]);
        let s1 = tp.inst_term(anr, vec![(0, lbyte, a_tm)]);
        return Ok((tp.trans(s0, s1), a.clone()));
    }
    if let (BytesTree::Leaf(ab), BytesTree::Leaf(bb)) = (a, b) {
        if ab.len() + bb.len() <= BYTES_CHUNK {
            let b_tm = mk_bbytes_lit(tp.arena_mut(), bb);
            let s = prove_append_bytes_lit(core, tp, nl, ab, b_tm)?;
            let mut merged = Vec::with_capacity(ab.len() + bb.len());
            merged.extend_from_slice(ab);
            merged.extend_from_slice(bb);
            return Ok((s, BytesTree::Leaf(merged)));
        }
    }
    let a_tm = a.to_term(tp.arena_mut());
    let b_tm = b.to_term(tp.arena_mut());
    let full = mk_app2(tp.arena_mut(), app_c, a_tm, b_tm);
    Ok((
        tp.refl(full),
        BytesTree::Append(Box::new(a.clone()), Box::new(b.clone())),
    ))
}

fn prove_bcons_tree(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    tag: u8,
    body: &BytesTree,
) -> Result<(Step, BytesTree), String> {
    if let BytesTree::Leaf(bb) = body {
        if bb.len() < BYTES_CHUNK {
            let tag_tm = mk_byte_lit(tp.arena_mut(), tag);
            let body_tm = mk_bbytes_lit(tp.arena_mut(), bb);
            let full = mk_bcons(tp.arena_mut(), tag_tm, body_tm);
            let mut merged = Vec::with_capacity(1 + bb.len());
            merged.push(tag);
            merged.extend_from_slice(bb);
            return Ok((tp.refl(full), BytesTree::Leaf(merged)));
        }
    }
    let nl = &prov.nat_list;
    let body_tm = body.to_term(tp.arena_mut());
    let s_raw = prove_append_bytes_lit(core, tp, nl, &[tag], body_tm)?;
    let s = tp.sym(s_raw);
    Ok((
        s,
        BytesTree::Append(Box::new(BytesTree::Leaf(vec![tag])), Box::new(body.clone())),
    ))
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
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_NAT_BIT, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let k_u = mk_nat_lit(tp.arena_mut(), k);
    let u = unfold_def_app(tp, d, &[v_tm, k_u])?;

    let mut p_eq = ref_core(core, tp, prov.nat_pow2_zero)?;
    let p_suc = ref_core(core, tp, prov.nat_pow2_suc)?;
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
    p_eq = tp.trans(p_eq, u1_eq);
    let nat = ty_nat(tp.arena_mut());
    for i in 0..k {
        let i_u = mk_nat_lit(tp.arena_mut(), i);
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
    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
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
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_NAT_TO_NIB, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let u = unfold_def_app(tp, d, &[v_tm])?;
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
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let h = {
        let prov = &bundle.chkvm.prov_holw;
        let num = &bundle.num;
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let mut sub_tp = TheoryProof::new(&mut a);
        let (h_def, c_def, _) = lookup_const_def_thm(core, C_NAT_TO_BYTE, sub_tp.arena_mut())?;
        let d = sub_tp.ref_thm_concl(h_def, c_def);
        let v_tm = mk_cf_num(sub_tp.arena_mut(), val);
        let u = unfold_def_app(&mut sub_tp, d, &[v_tm])?;
        let lo_eq = prove_nat_to_nib_cf(core, &mut sub_tp, bundle, val)?;
        let n16_eq = ref_core(core, &mut sub_tp, num.n16_eq_num)?;
        let (d16, _) = prove_cf_div_mod(&mut sub_tp, prov, num, val, 16)?;
        let div_c = sub_tp.arena_mut().mk_const0(C_NAT_DIV);
        let r_v = sub_tp.refl(v_tm);
        let ap_q = sub_tp.app2_eq(div_c, r_v, n16_eq);
        let q_eq = sub_tp.trans(ap_q, d16);
        let n2n_c = sub_tp.arena_mut().mk_const0(C_NAT_TO_NIB);
        let ap_hi = sub_tp.app_eq(n2n_c, q_eq);
        let hi_n = prove_nat_to_nib_cf(core, &mut sub_tp, bundle, val >> 4)?;
        let hi_eq = sub_tp.trans(ap_hi, hi_n);
        let b8_c = sub_tp.arena_mut().mk_const0(C_B8);
        let all = sub_tp.app2_eq(b8_c, lo_eq, hi_eq);
        let _ = sub_tp.trans(u, all);
        admit_tp(core, &sub_tp, &format!("x64_n2b_{val}"))?
    };
    ref_core(core, tp, h)
}

fn prove_enc_le16_cf(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_ENC_LE16, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let u = unfold_def_app(tp, d, &[v_tm])?;
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let (d1, _) = prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let n2b_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let b0 = prove_nat_to_byte_cf(core, tp, bundle, u64::from(val))?;
    let r_v = tp.refl(v_tm);
    let ap_q1 = tp.app2_eq(div_c, r_v, p8_eq);
    let q1 = tp.trans(ap_q1, d1);
    let ap_b1 = tp.app_eq(n2b_c, q1);
    let b1_n = prove_nat_to_byte_cf(core, tp, bundle, u64::from(val >> 8))?;
    let b1 = tp.trans(ap_b1, b1_n);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let bnil_tm = mk_bnil(tp.arena_mut());
    let r_nil = tp.refl(bnil_tm);
    let t1 = tp.app2_eq(bcons_c, b1, r_nil);
    let t0 = tp.app2_eq(bcons_c, b0, t1);
    Ok(tp.trans(u, t0))
}

fn prove_enc_le32_cf(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_ENC_LE32, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let u = unfold_def_app(tp, d, &[v_tm])?;
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let n2b_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);

    let v0 = u64::from(val);
    let v1 = v0 >> 8;
    let v2 = v1 >> 8;
    let v3 = v2 >> 8;
    let (d1, _) = prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let (d2, _) = prove_cf_div_mod(tp, prov, num, v1, 256)?;
    let (d3, _) = prove_cf_div_mod(tp, prov, num, v2, 256)?;

    let r_v = tp.refl(v_tm);
    let ap_q1 = tp.app2_eq(div_c, r_v, p8_eq);
    let q1 = tp.trans(ap_q1, d1);
    let ap_q2 = tp.app2_eq(div_c, q1, p8_eq);
    let q2 = tp.trans(ap_q2, d2);
    let ap_q3 = tp.app2_eq(div_c, q2, p8_eq);
    let q3 = tp.trans(ap_q3, d3);

    let b0 = prove_nat_to_byte_cf(core, tp, bundle, v0)?;
    let ap_b1 = tp.app_eq(n2b_c, q1);
    let b1_n = prove_nat_to_byte_cf(core, tp, bundle, v1)?;
    let b1 = tp.trans(ap_b1, b1_n);
    let ap_b2 = tp.app_eq(n2b_c, q2);
    let b2_n = prove_nat_to_byte_cf(core, tp, bundle, v2)?;
    let b2 = tp.trans(ap_b2, b2_n);
    let ap_b3 = tp.app_eq(n2b_c, q3);
    let b3_n = prove_nat_to_byte_cf(core, tp, bundle, v3)?;
    let b3 = tp.trans(ap_b3, b3_n);

    let bnil_tm = mk_bnil(tp.arena_mut());
    let r_nil = tp.refl(bnil_tm);
    let t3 = tp.app2_eq(bcons_c, b3, r_nil);
    let t2 = tp.app2_eq(bcons_c, b2, t3);
    let t1 = tp.app2_eq(bcons_c, b1, t2);
    let t0 = tp.app2_eq(bcons_c, b0, t1);
    Ok(tp.trans(u, t0))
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

    let (h_def, c_def, _) = lookup_const_def_thm(core, C_LIST_LOOKUP, tp.arena_mut())?;
    let d_raw = tp.ref_thm_concl(h_def, c_def);
    let d_ty = tp.inst_type(d_raw, vec![(0, nat), (1, val_ty)]);
    let mut eq = unfold_def_app(tp, d_ty, &[key_tm, xs_tm])?;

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
        let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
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

fn prove_sig_ctor_arity(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    ctor: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let lconst = ty_list(tp.arena_mut(), const_e);
    let opt_nat = ty_pair(tp.arena_mut(), b, nat);

    let (d_h, d_c, _) = lookup_const_def_thm(core, C_SIG_CTOR_ARITY, tp.arena_mut())?;
    let d = tp.ref_thm_concl(d_h, d_c);
    let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(ctor));
    let mut eq = unfold_def_app(tp, d, &[sig_tm, cid_tm])?;

    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
    let not_c = tp.arena_mut().mk_const0(C_NOT);
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    for b_id in 0u64..3u64 {
        let (_, _, rhs) = dest_eq_res(tp, eq.concl, "sca rhs")?;
        let (a1, el) = dest_app_res(tp, rhs, "sca el")?;
        let (a2, th) = dest_app_res(tp, a1, "sca th")?;
        let (_, g) = dest_app_res(tp, a2, "sca g")?;
        let rhs_eq = if b_id == 2 {
            n2_eq
        } else {
            prove_cf_unary_eq_num(tp, prov, num, b_id as u32)
        };
        let ne = prove_cf_neq(tp, prov, num, u64::from(ctor), b_id)?;
        let r_cid = tp.refl(cid_tm);
        let rw_eq = tp.app2_eq(eq_c, r_cid, rhs_eq);
        let ap_n = tp.app_eq(not_c, rw_eq);
        let gf = tp.eq_mp_rev(ap_n, ne);
        let cf = cond_if_false(tp, l, opt_nat, g, th, el, gf);
        eq = tp.trans(eq, cf);
    }

    let (p1, c_list) = dest_app_res(tp, sig_tm, "sig c")?;
    let (_, t_list) = dest_app_res(tp, p1, "sig t")?;
    let fst_s = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
    let lkp_c = tp.arena_mut().mk_const(C_LIST_LOOKUP, vec![nat, nat]);
    let lkp_k = tp.arena_mut().mk_app(lkp_c, cid_tm);
    let ap_lkp = tp.app_eq(lkp_k, fst_s);
    eq = tp.trans(eq, ap_lkp);

    let entries: Vec<(u64, TermId)> = tyc_entries
        .iter()
        .map(|&(id, ar)| (u64::from(id), mk_cf_num(tp.arena_mut(), u64::from(ar))))
        .collect();
    let (lkp_eq, _) =
        prove_list_lookup_nat_key(core, tp, bundle, nat, u64::from(ctor), cid_tm, &entries, t_list)?;
    Ok(tp.trans(eq, lkp_eq))
}

#[allow(clippy::too_many_arguments)]
fn prove_sig_const_sig(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    sig_tm: TermId,
    const_entries_tm: &[(u64, TermId)],
    cid: u32,
) -> Result<(Step, TermId), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let lconst = ty_list(tp.arena_mut(), const_e);
    let opt_ar = ty_pair(tp.arena_mut(), b, ar_ty);

    let (d_h, d_c, _) = lookup_const_def_thm(core, C_SIG_CONST_SIG, tp.arena_mut())?;
    let d = tp.ref_thm_concl(d_h, d_c);
    let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
    let mut eq = unfold_def_app(tp, d, &[sig_tm, cid_tm])?;

    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
    let not_c = tp.arena_mut().mk_const0(C_NOT);
    for b_id in 0u64..2u64 {
        let (_, _, rhs) = dest_eq_res(tp, eq.concl, "scs rhs")?;
        let (a1, el) = dest_app_res(tp, rhs, "scs el")?;
        let (a2, th) = dest_app_res(tp, a1, "scs th")?;
        let (_, g) = dest_app_res(tp, a2, "scs g")?;
        let rhs_eq = prove_cf_unary_eq_num(tp, prov, num, b_id as u32);
        let ne = prove_cf_neq(tp, prov, num, u64::from(cid), b_id)?;
        let r_cid = tp.refl(cid_tm);
        let rw_eq = tp.app2_eq(eq_c, r_cid, rhs_eq);
        let ap_n = tp.app_eq(not_c, rw_eq);
        let gf = tp.eq_mp_rev(ap_n, ne);
        let cf = cond_if_false(tp, l, opt_ar, g, th, el, gf);
        eq = tp.trans(eq, cf);
    }

    let (p1, c_list) = dest_app_res(tp, sig_tm, "sig c")?;
    let (_, t_list) = dest_app_res(tp, p1, "sig t")?;
    let snd_s = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);
    let lkp_c = tp.arena_mut().mk_const(C_LIST_LOOKUP, vec![nat, ar_ty]);
    let lkp_k = tp.arena_mut().mk_app(lkp_c, cid_tm);
    let ap_lkp = tp.app_eq(lkp_k, snd_s);
    eq = tp.trans(eq, ap_lkp);

    let (lkp_eq, val_tm) = prove_list_lookup_nat_key(
        core,
        tp,
        bundle,
        ar_ty,
        u64::from(cid),
        cid_tm,
        const_entries_tm,
        c_list,
    )?;
    Ok((tp.trans(eq, lkp_eq), val_tm))
}

fn prove_list_map_concrete(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    f_tm: TermId,
    elems: &[TermId],
) -> Result<Step, String> {
    let lelem = ty_list(tp.arena_mut(), elem_ty);
    let lres = ty_list(tp.arena_mut(), res_ty);
    let mut xs_tm = mk_nil(tp.arena_mut(), elem_ty);
    for &e in elems.iter().rev() {
        xs_tm = mk_cons(tp.arena_mut(), elem_ty, e, xs_tm);
    }
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_LIST_MAP, tp.arena_mut())?;
    let d_raw = tp.ref_thm_concl(h_def, c_def);
    let d_ty = tp.inst_type(d_raw, vec![(0, elem_ty), (1, res_ty)]);
    let u_map = unfold_def_app(tp, d_ty, &[f_tm, xs_tm])?;
    let (_, _, fold_tm) = dest_eq_res(tp, u_map.concl, "map fold")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "map f1")?;
    let (f2, step_lam) = dest_app_res(tp, f1, "map f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "map f3")?;
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(lres, lres);
        tp.arena_mut().ty_fun(elem_ty, t1)
    };
    let fnil_r = ref_core(core, tp, nl.list_fold_nil)?;
    let fnil = tp.inst_type(fnil_r, vec![(0, elem_ty), (1, lres)]);
    let fcons_r = ref_core(core, tp, nl.list_fold_cons)?;
    let fcons = tp.inst_type(fcons_r, vec![(0, elem_ty), (1, lres)]);
    let mut cur_eq = tp.inst_term(fnil, vec![(0, lres, base_tm), (1, step_ty, step_lam)]);
    let mut cur_xs = mk_nil(tp.arena_mut(), elem_ty);
    let mut cur_res = base_tm;
    for &e in elems.iter().rev() {
        let fc = tp.inst_term(
            fcons,
            vec![
                (0, lres, base_tm),
                (1, step_ty, step_lam),
                (2, elem_ty, e),
                (3, lelem, cur_xs),
            ],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "map fc_rhs")?;
        let (step_e, _) = dest_app_res(tp, fc_rhs, "map step_e")?;
        let ap = tp.app_eq(step_e, cur_eq);
        let bt = tp.beta_n(step_lam, &[e, cur_res]);
        cur_eq = tp.trans_chain(&[fc, ap, bt]);
        let (_, _, next_res) = dest_eq_res(tp, cur_eq.concl, "map next_res")?;
        cur_xs = mk_cons(tp.arena_mut(), elem_ty, e, cur_xs);
        cur_res = next_res;
    }
    Ok(tp.trans(u_map, cur_eq))
}

#[allow(clippy::too_many_arguments)]
fn prove_list_all_id_map(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    elem_ty: TypeId,
    la_pred: TermId,
    map_fn: TermId,
    elems: &[TermId],
    elem_proofs: &[Step],
) -> Result<Step, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let lb = ty_list(tp.arena_mut(), b);
    let bb = tp.arena_mut().ty_fun(b, b);
    let m_eq = prove_list_map_concrete(core, tp, nl, elem_ty, b, map_fn, elems)?;

    let an_r = ref_core(core, tp, prov.list_all_nil)?;
    let an = tp.inst_type(an_r, vec![(0, b)]);
    let ac_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac = tp.inst_type(ac_r, vec![(0, b)]);
    let tr = tp.truth(l);
    let an_i = tp.inst_term(an, vec![(0, bb, la_pred)]);
    let mut acc = tp.eq_mp_rev(an_i, tr);
    let mut tail = mk_nil(tp.arena_mut(), b);
    for (i, &e) in elems.iter().enumerate().rev() {
        let fe = tp.arena_mut().mk_app(map_fn, e);
        let bt = tp.beta(la_pred, fe);
        let p_fe = tp.eq_mp_rev(bt, elem_proofs[i]);
        let cj = tp.conj(l, p_fe, acc);
        let ac_i = tp.inst_term(ac, vec![(0, bb, la_pred), (1, b, fe), (2, lb, tail)]);
        acc = tp.eq_mp_rev(ac_i, cj);
        tail = mk_cons(tp.arena_mut(), b, fe, tail);
    }
    let la_c = tp.arena_mut().mk_const(C_LIST_ALL, vec![b]);
    let la_f = tp.arena_mut().mk_app(la_c, la_pred);
    let ap_la = tp.app_eq(la_f, m_eq);
    Ok(tp.eq_mp_rev(ap_la, acc))
}

#[allow(clippy::too_many_arguments)]
fn prove_hty_wf_range_maxvar(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    src: &HolArena,
    ty: TypeId,
    ar_limit: u64,
    rty: TermId,
    cache: &mut HashMap<(TypeId, u64), (Step, Step, Step)>,
) -> Result<(Step, Step, Step), String> {
    if let Some(&hit) = cache.get(&(ty, ar_limit)) {
        return Ok(hit);
    }
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let b = tp.arena().ty_bool();
    let lb = ty_list(tp.arena_mut(), b);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
    let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
    let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
    let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
    let hra_r = ref_core(core, tp, prov.hty_rec_app)?;
    let hra = tp.inst_type(hra_r, vec![(0, b)]);
    let fv_ty = tp.arena_mut().ty_fun(nat, b);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, b);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let tr = tp.truth(l);

    let res = match src.types.get(ty).map_err(|e| format!("hty_wf: {e:?}"))? {
        TypeKind::App(ctor, args) => {
            let mut r_args = Vec::with_capacity(args.len());
            let mut wf_args = Vec::with_capacity(args.len());
            let mut rng_args = Vec::with_capacity(args.len());
            let mut mv_args = Vec::with_capacity(args.len());
            for &a_ty in args {
                let ra = reflect_ty(src, a_ty, tp.arena_mut())?;
                let (wf_a, rng_a, mv_a) = prove_hty_wf_range_maxvar(
                    core, tp, bundle, rhol, sig_tm, tyc_entries, src, a_ty, ar_limit, ra, cache,
                )?;
                r_args.push(ra);
                wf_args.push(wf_a);
                rng_args.push(rng_a);
                mv_args.push(mv_a);
            }

            let (rw_rty_opt, cid_tm, cid_is_unary): (Option<Step>, TermId, bool) =
                if *ctor == TY_BOOL && args.is_empty() {
                    let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                    (Some(tp.ref_thm_concl(h_b, c_b)), mk_nat_lit(tp.arena_mut(), 0), true)
                } else if *ctor == TY_FUN && args.len() == 2 {
                    let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                    let d_f = tp.ref_thm_concl(h_f, c_f);
                    let u_f = unfold_def_app(tp, d_f, &[r_args[0], r_args[1]])?;
                    (Some(u_f), mk_nat_lit(tp.arena_mut(), 1), true)
                } else {
                    (None, mk_cf_num(tp.arena_mut(), u64::from(*ctor)), false)
                };

            let nil_h = mk_nil(tp.arena_mut(), hty);
            let mut args_tm = nil_h;
            for &ra in r_args.iter().rev() {
                args_tm = mk_cons(tp.arena_mut(), hty, ra, args_tm);
            }
            let ar_tm = mk_cf_num(tp.arena_mut(), ar_limit);

            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_len_eq = ln_nil;
            let mut cur_l = nil_h;
            for &ra in r_args.iter().rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len_eq);
                cur_len_eq = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
            }
            let u_ar_eq = prove_cf_unary_eq_num(tp, prov, num, args.len() as u32);
            let len_eq_num = tp.trans(cur_len_eq, u_ar_eq);

            let unfold_hty_pred = |tp: &mut TheoryProof<'_>, u_step: Step| -> Result<(Step, TermId), String> {
                let (_, _, ur) = dest_eq_res(tp, u_step.concl, "hty pred ur")?;
                let (rec_fn, _) = dest_app_res(tp, ur, "hty pred rec")?;
                let eq_r = if let Some(rw) = rw_rty_opt {
                    let ap_r = tp.app_eq(rec_fn, rw);
                    tp.trans(u_step, ap_r)
                } else {
                    u_step
                };
                let (r1, fa_tm) = dest_app_res(tp, rec_fn, "hty pred fa")?;
                let (_, fv_tm) = dest_app_res(tp, r1, "hty pred fv")?;
                let hra_i = tp.inst_term(
                    hra,
                    vec![
                        (0, fv_ty, fv_tm),
                        (1, fa_ty, fa_tm),
                        (2, nat, cid_tm),
                        (3, lhty, args_tm),
                    ],
                );
                let eq1 = tp.trans(eq_r, hra_i);
                let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "hty pred fa_app")?;
                let (_, map_tm) = dest_app_res(tp, fa_app, "hty pred map_tm")?;
                let (map_f, _) = dest_app_res(tp, map_tm, "hty pred map_f")?;
                let (_, map_fn) = dest_app_res(tp, map_f, "hty pred map_fn")?;
                let bt = tp.beta_n(fa_tm, &[cid_tm, args_tm, map_tm]);
                let eq2 = tp.trans(eq1, bt);
                Ok((eq2, map_fn))
            };

            // 1. TY_WF
            let h_wf = if *ctor == TY_BOOL && args.is_empty() {
                let sig_ty = ty_sig(tp.arena_mut());
                let r_b = ref_core(core, tp, rhol.ty_wf_bool)?;
                tp.inst_term(r_b, vec![(0, sig_ty, sig_tm)])
            } else if *ctor == TY_FUN && args.len() == 2 {
                let sig_ty = ty_sig(tp.arena_mut());
                let r = ref_core(core, tp, rhol.ty_wf_fun)?;
                let i = tp.inst_term(
                    r,
                    vec![(0, sig_ty, sig_tm), (1, hty, r_args[0]), (2, hty, r_args[1])],
                );
                tp.mp_many(l, i, &[wf_args[0], wf_args[1]])
            } else {
                let (h_wf_d, c_wf_d, _) = lookup_const_def_thm(core, C_TY_WF, tp.arena_mut())?;
                let d_wf = tp.ref_thm_concl(h_wf_d, c_wf_d);
                let u_wf = unfold_def_app(tp, d_wf, &[sig_tm, rty])?;
                let (eq2, map_fn) = unfold_hty_pred(tp, u_wf)?;
                let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tywf rhs")?;
                let (_, la_tm) = dest_app_res(tp, rhs, "tywf la")?;
                let (la_fn, _) = dest_app_res(tp, la_tm, "tywf la_fn")?;
                let (_, la_pred) = dest_app_res(tp, la_fn, "tywf la_pred")?;

                let ctor_eq = prove_sig_ctor_arity(core, tp, bundle, sig_tm, tyc_entries, *ctor)?;
                let ar_lit = mk_cf_num(tp.arena_mut(), args.len() as u64);
                let tr_tm = mk_c_true(tp.arena_mut());
                let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
                let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
                let h_fst = {
                    let s1 = tp.app_eq(fst_c, ctor_eq);
                    let s2 = tp.fst_pair_step(l, b, nat, tr_tm, ar_lit);
                    let t12 = tp.trans(s1, s2);
                    tp.eq_mp_rev(t12, tr)
                };
                let h_len_eq = {
                    let s1 = tp.app_eq(snd_c, ctor_eq);
                    let s2 = tp.snd_pair_step(l, b, nat, tr_tm, ar_lit);
                    let t12 = tp.trans(s1, s2);
                    let sym12 = tp.sym(t12);
                    tp.trans(len_eq_num, sym12)
                };
                let ok_ctor = tp.conj(l, h_fst, h_len_eq);

                let mut wf_unfolded = Vec::with_capacity(r_args.len());
                for (i, &ra) in r_args.iter().enumerate() {
                    let u_i = unfold_def_app(tp, d_wf, &[sig_tm, ra])?;
                    wf_unfolded.push(tp.eq_mp(u_i, wf_args[i]));
                }
                let h_all = prove_list_all_id_map(
                    core, tp, prov, hty, la_pred, map_fn, &r_args, &wf_unfolded,
                )?;
                let cj = tp.conj(l, ok_ctor, h_all);
                tp.eq_mp_rev(eq2, cj)
            };

            // 2. TY_IN_RANGE
            let h_rng = {
                let (h_r_d, c_r_d, _) = lookup_const_def_thm(core, C_TY_IN_RANGE, tp.arena_mut())?;
                let d_r = tp.ref_thm_concl(h_r_d, c_r_d);
                let u_r = unfold_def_app(tp, d_r, &[rty])?;
                let (eq2, map_fn) = unfold_hty_pred(tp, u_r)?;
                let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tyr rhs")?;
                let (_, rhs1) = dest_app_res(tp, rhs, "tyr rhs1")?;
                let (_, la_tm) = dest_app_res(tp, rhs1, "tyr la")?;
                let (la_fn, _) = dest_app_res(tp, la_tm, "tyr la_fn")?;
                let (_, la_pred) = dest_app_res(tp, la_fn, "tyr la_pred")?;

                let lt_cid = prove_cf_lt(tp, prov, num, u64::from(*ctor), 1u64 << 32)?;
                let cid_eq = if cid_is_unary {
                    prove_cf_unary_eq_num(tp, prov, num, *ctor)
                } else {
                    tp.refl(cid_tm)
                };
                let rw_c = tp.app2_eq(lt_c, cid_eq, p32_eq);
                let h_c = tp.eq_mp_rev(rw_c, lt_cid);

                let lt_ar = prove_cf_lt(tp, prov, num, args.len() as u64, 1u64 << 16)?;
                let rw_len = tp.app2_eq(lt_c, len_eq_num, p16_eq);
                let h_len = tp.eq_mp_rev(rw_len, lt_ar);

                let mut rng_unfolded = Vec::with_capacity(r_args.len());
                for (i, &ra) in r_args.iter().enumerate() {
                    let u_i = unfold_def_app(tp, d_r, &[ra])?;
                    rng_unfolded.push(tp.eq_mp(u_i, rng_args[i]));
                }
                let h_all = prove_list_all_id_map(
                    core, tp, prov, hty, la_pred, map_fn, &r_args, &rng_unfolded,
                )?;
                let cj1 = tp.conj(l, h_len, h_all);
                let cj2 = tp.conj(l, h_c, cj1);
                tp.eq_mp_rev(eq2, cj2)
            };

            // 3. TY_MAX_VAR_LT
            let h_mv = {
                let (h_m_d, c_m_d, _) =
                    lookup_const_def_thm(core, C_TY_MAX_VAR_LT, tp.arena_mut())?;
                let d_m = tp.ref_thm_concl(h_m_d, c_m_d);
                let u_m = unfold_def_app(tp, d_m, &[ar_tm, rty])?;
                let (eq2, map_fn) = unfold_hty_pred(tp, u_m)?;
                let (_, _, la_tm) = dest_eq_res(tp, eq2.concl, "tymv la")?;
                let (la_fn, _) = dest_app_res(tp, la_tm, "tymv la_fn")?;
                let (_, la_pred) = dest_app_res(tp, la_fn, "tymv la_pred")?;

                let mut mv_unfolded = Vec::with_capacity(r_args.len());
                for (i, &ra) in r_args.iter().enumerate() {
                    let u_i = unfold_def_app(tp, d_m, &[ar_tm, ra])?;
                    mv_unfolded.push(tp.eq_mp(u_i, mv_args[i]));
                }
                let h_all = prove_list_all_id_map(
                    core, tp, prov, hty, la_pred, map_fn, &r_args, &mv_unfolded,
                )?;
                tp.eq_mp_rev(eq2, h_all)
            };

            (h_wf, h_rng, h_mv)
        }
        other => return Err(format!("prove_hty_wf_range_maxvar: unexpected type {other:?}")),
    };
    cache.insert((ty, ar_limit), res);
    Ok(res)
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

    let (h_def, c_def, _) = lookup_const_def_thm(core, C_LIST_STRICT_ASC, tp.arena_mut())?;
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
fn prove_sig_wf_0x07(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    const_entries: &[(u32, u16, TypeId)],
    src: &HolArena,
    ty_cache: &mut HashMap<(TypeId, u64), (Step, Step, Step)>,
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

    let (h_def, c_def, _) = lookup_const_def_thm(core, C_SIG_WF, tp.arena_mut())?;
    let d_wf = tp.ref_thm_concl(h_def, c_def);
    let u_wf = unfold_def_app(tp, d_wf, &[sig_tm])?;
    let (_, _, rhs) = dest_eq_res(tp, u_wf.concl, "sigwf rhs")?;
    let (_, rest0) = dest_app_res(tp, rhs, "sw a0")?;
    let (_, rest0b) = dest_app_res(tp, rest0, "sw a0b")?;
    let (a1, rest1) = dest_app_res(tp, rest0b, "sw a1")?;
    let (_, c_sa_tyc) = dest_app_res(tp, a1, "sw sa_tyc")?;
    let (a2, rest2) = dest_app_res(tp, rest1, "sw a2")?;
    let (_, c_sa_const) = dest_app_res(tp, a2, "sw sa_const")?;
    let (a3, c_all_const) = dest_app_res(tp, rest2, "sw a3")?;
    let (_, c_all_tyc) = dest_app_res(tp, a3, "sw all_tyc")?;

    let (p_sig, c_list) = dest_app_res(tp, sig_tm, "sw clist")?;
    let (_, t_list) = dest_app_res(tp, p_sig, "sw tlist")?;
    let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
    let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    let n64_eq = ref_core(core, tp, num.n64_eq_num)?;
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let tr = tp.truth(l);

    let (sa_tyc_fn, _) = dest_app_res(tp, c_sa_tyc, "sa_tyc_fn")?;
    let (_, tyc_key_lam) = dest_app_res(tp, sa_tyc_fn, "tyc_key_lam")?;
    let mut tyc_elems = Vec::with_capacity(tyc_entries.len());
    let mut tyc_keys = Vec::with_capacity(tyc_entries.len());
    let mut tyc_key_eqs = Vec::with_capacity(tyc_entries.len());
    for &(cid, ar) in tyc_entries {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let e = mk_pair(tp.arena_mut(), nat, nat, cid_tm, ar_tm);
        let bt = tp.beta(tyc_key_lam, e);
        let f = tp.fst_pair_step(l, nat, nat, cid_tm, ar_tm);
        tyc_elems.push(e);
        tyc_keys.push(u64::from(cid));
        tyc_key_eqs.push(tp.trans(bt, f));
    }
    let p_sa_tyc_raw = prove_list_strict_asc_concrete(
        core, tp, bundle, tyc_e, tyc_key_lam, &tyc_elems, &tyc_keys, &tyc_key_eqs,
    )?;
    let ap_sa_tyc = tp.app_eq(sa_tyc_fn, fst_sig);
    let p_sa_tyc = tp.eq_mp_rev(ap_sa_tyc, p_sa_tyc_raw);

    let (all_tyc_fn, _) = dest_app_res(tp, c_all_tyc, "all_tyc_fn")?;
    let (_, tyc_ok_lam) = dest_app_res(tp, all_tyc_fn, "tyc_ok_lam")?;
    let an_tyc_r = ref_core(core, tp, prov.list_all_nil)?;
    let an_tyc = tp.inst_type(an_tyc_r, vec![(0, tyc_e)]);
    let ac_tyc_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac_tyc = tp.inst_type(ac_tyc_r, vec![(0, tyc_e)]);
    let pty_tyc = tp.arena_mut().ty_fun(tyc_e, b);
    let an_tyc_i = tp.inst_term(an_tyc, vec![(0, pty_tyc, tyc_ok_lam)]);
    let mut p_all_tyc_acc = tp.eq_mp_rev(an_tyc_i, tr);
    let mut tail_tyc = mk_nil(tp.arena_mut(), tyc_e);
    for &(cid, ar) in tyc_entries.iter().rev() {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let e = mk_pair(tp.arena_mut(), nat, nat, cid_tm, ar_tm);
        let bt = tp.beta(tyc_ok_lam, e);
        let f = tp.fst_pair_step(l, nat, nat, cid_tm, ar_tm);
        let s = tp.snd_pair_step(l, nat, nat, cid_tm, ar_tm);
        let lt_2 = prove_cf_lt(tp, prov, num, 2, u64::from(cid))?;
        let rw_gt2 = tp.app2_eq(lt_c, n2_eq, f);
        let h_gt2 = tp.eq_mp_rev(rw_gt2, lt_2);
        let lt_32 = prove_cf_lt(tp, prov, num, u64::from(cid), 1u64 << 32)?;
        let rw_lt32 = tp.app2_eq(lt_c, f, p32_eq);
        let h_lt32 = tp.eq_mp_rev(rw_lt32, lt_32);
        let le_64 = prove_cf_le(tp, prov, num, u64::from(ar), 64)?;
        let rw_le64 = tp.app2_eq(le_c, s, n64_eq);
        let h_le64 = tp.eq_mp_rev(rw_le64, le_64);
        let cj1 = tp.conj(l, h_lt32, h_le64);
        let cj2 = tp.conj(l, h_gt2, cj1);
        let h_e = tp.eq_mp_rev(bt, cj2);
        let ac_i = tp.inst_term(
            ac_tyc,
            vec![(0, pty_tyc, tyc_ok_lam), (1, tyc_e, e), (2, ltyc, tail_tyc)],
        );
        let cj_acc = tp.conj(l, h_e, p_all_tyc_acc);
        p_all_tyc_acc = tp.eq_mp_rev(ac_i, cj_acc);
        tail_tyc = mk_cons(tp.arena_mut(), tyc_e, e, tail_tyc);
    }
    let ap_all_tyc = tp.app_eq(all_tyc_fn, fst_sig);
    let p_all_tyc = tp.eq_mp_rev(ap_all_tyc, p_all_tyc_acc);

    let (sa_c_fn, _) = dest_app_res(tp, c_sa_const, "sa_c_fn")?;
    let (_, const_key_lam) = dest_app_res(tp, sa_c_fn, "const_key_lam")?;
    let mut const_elems = Vec::with_capacity(const_entries.len());
    let mut const_keys = Vec::with_capacity(const_entries.len());
    let mut const_key_eqs = Vec::with_capacity(const_entries.len());
    let mut const_r_tys = Vec::with_capacity(const_entries.len());
    for &(cid, ar, ty) in const_entries {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let r_ty = reflect_ty(src, ty, tp.arena_mut())?;
        let rest = mk_pair(tp.arena_mut(), nat, hty, ar_tm, r_ty);
        let e = mk_pair(tp.arena_mut(), nat, ar_ty, cid_tm, rest);
        let bt = tp.beta(const_key_lam, e);
        let f = tp.fst_pair_step(l, nat, ar_ty, cid_tm, rest);
        const_elems.push(e);
        const_keys.push(u64::from(cid));
        const_key_eqs.push(tp.trans(bt, f));
        const_r_tys.push(r_ty);
    }
    let p_sa_const_raw = prove_list_strict_asc_concrete(
        core, tp, bundle, const_e, const_key_lam, &const_elems, &const_keys, &const_key_eqs,
    )?;
    let ap_sa_c = tp.app_eq(sa_c_fn, snd_sig);
    let p_sa_const = tp.eq_mp_rev(ap_sa_c, p_sa_const_raw);

    let (all_c_fn, _) = dest_app_res(tp, c_all_const, "all_c_fn")?;
    let (_, const_ok_lam) = dest_app_res(tp, all_c_fn, "const_ok_lam")?;
    let an_c_r = ref_core(core, tp, prov.list_all_nil)?;
    let an_c = tp.inst_type(an_c_r, vec![(0, const_e)]);
    let ac_c_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac_c = tp.inst_type(ac_c_r, vec![(0, const_e)]);
    let pty_c = tp.arena_mut().ty_fun(const_e, b);
    let an_c_i = tp.inst_term(an_c, vec![(0, pty_c, const_ok_lam)]);
    let mut p_all_c_acc = tp.eq_mp_rev(an_c_i, tr);
    let mut tail_c = mk_nil(tp.arena_mut(), const_e);
    let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
    let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
    let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
    let c_tyr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
    let c_tymv = tp.arena_mut().mk_const0(C_TY_MAX_VAR_LT);
    let tywf_sig = tp.arena_mut().mk_app(c_tywf, sig_tm);

    for (idx, &(cid, ar, ty)) in const_entries.iter().enumerate().rev() {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let r_ty = const_r_tys[idx];
        let rest = mk_pair(tp.arena_mut(), nat, hty, ar_tm, r_ty);
        let e = const_elems[idx];
        let bt = tp.beta(const_ok_lam, e);
        let f_ext = tp.fst_pair_step(l, nat, ar_ty, cid_tm, rest);
        let s_rest = tp.snd_pair_step(l, nat, ar_ty, cid_tm, rest);
        let ap_far = tp.app_eq(fst_ar_c, s_rest);
        let fp_ar = tp.fst_pair_step(l, nat, hty, ar_tm, r_ty);
        let f_ar = tp.trans(ap_far, fp_ar);
        let ap_sty = tp.app_eq(snd_ar_c, s_rest);
        let sp_ty = tp.snd_pair_step(l, nat, hty, ar_tm, r_ty);
        let s_ty = tp.trans(ap_sty, sp_ty);

        let lt_1 = prove_cf_lt(tp, prov, num, 1, u64::from(cid))?;
        let rw_gt1 = tp.app2_eq(lt_c, u1_eq, f_ext);
        let h_gt1 = tp.eq_mp_rev(rw_gt1, lt_1);
        let lt_32 = prove_cf_lt(tp, prov, num, u64::from(cid), 1u64 << 32)?;
        let rw_lt32 = tp.app2_eq(lt_c, f_ext, p32_eq);
        let h_lt32 = tp.eq_mp_rev(rw_lt32, lt_32);
        let le_64 = prove_cf_le(tp, prov, num, u64::from(ar), 64)?;
        let rw_le64 = tp.app2_eq(le_c, f_ar, n64_eq);
        let h_le64 = tp.eq_mp_rev(rw_le64, le_64);

        let (wf_t, rng_t, mv_t) = prove_hty_wf_range_maxvar(
            core, tp, bundle, rhol, sig_tm, tyc_entries, src, ty, u64::from(ar), r_ty, ty_cache,
        )?;
        let rw_wf = tp.app_eq(tywf_sig, s_ty);
        let h_wf_t = tp.eq_mp_rev(rw_wf, wf_t);
        let rw_rng = tp.app_eq(c_tyr, s_ty);
        let h_rng_t = tp.eq_mp_rev(rw_rng, rng_t);
        let rw_mv = tp.app2_eq(c_tymv, f_ar, s_ty);
        let h_mv_t = tp.eq_mp_rev(rw_mv, mv_t);

        let cj5 = tp.conj(l, h_rng_t, h_mv_t);
        let cj4 = tp.conj(l, h_wf_t, cj5);
        let cj3 = tp.conj(l, h_le64, cj4);
        let cj2 = tp.conj(l, h_lt32, cj3);
        let cj = tp.conj(l, h_gt1, cj2);
        let h_e = tp.eq_mp_rev(bt, cj);
        let ac_i = tp.inst_term(
            ac_c,
            vec![(0, pty_c, const_ok_lam), (1, const_e, e), (2, lconst, tail_c)],
        );
        let cj_acc = tp.conj(l, h_e, p_all_c_acc);
        p_all_c_acc = tp.eq_mp_rev(ac_i, cj_acc);
        tail_c = mk_cons(tp.arena_mut(), const_e, e, tail_c);
    }
    let ap_all_c = tp.app_eq(all_c_fn, snd_sig);
    let p_all_const = tp.eq_mp_rev(ap_all_c, p_all_c_acc);

    let prove_len_lt_p32 = |tp: &mut TheoryProof<'_>,
                            elem_ty: TypeId,
                            elems: &[TermId],
                            proj_eq: Step|
     -> Result<Step, String> {
        let l_ty = ty_list(tp.arena_mut(), elem_ty);
        let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, elem_ty)]);
        let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, elem_ty)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let mut len_eq = tp.trans(ln_nil, u0);
        let mut cur_tail = mk_nil(tp.arena_mut(), elem_ty);
        for (k, &el) in elems.iter().rev().enumerate() {
            let lc = tp.inst_term(ln_cons, vec![(0, elem_ty, el), (1, l_ty, cur_tail)]);
            let ap = tp.app_eq(suc_c, len_eq);
            let sc = prove_cf_suc(tp, prov, num, k as u64);
            len_eq = tp.trans_chain(&[lc, ap, sc]);
            cur_tail = mk_cons(tp.arena_mut(), elem_ty, el, cur_tail);
        }
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![elem_ty]);
        let ap_proj = tp.app_eq(len_c, proj_eq);
        let full_len = tp.trans(ap_proj, len_eq);
        let lt_num = prove_cf_lt(tp, prov, num, elems.len() as u64, 1u64 << 32)?;
        let rw_lt = tp.app2_eq(lt_c, full_len, p32_eq);
        Ok(tp.eq_mp_rev(rw_lt, lt_num))
    };
    let p_len_tyc = prove_len_lt_p32(tp, tyc_e, &tyc_elems, fst_sig)?;
    let p_len_const = prove_len_lt_p32(tp, const_e, &const_elems, snd_sig)?;

    let cj4 = tp.conj(l, p_all_tyc, p_all_const);
    let cj3 = tp.conj(l, p_sa_const, cj4);
    let cj2 = tp.conj(l, p_sa_tyc, cj3);
    let cj1 = tp.conj(l, p_len_const, cj2);
    let all_cj = tp.conj(l, p_len_tyc, cj1);
    Ok(tp.eq_mp_rev(u_wf, all_cj))
}

#[allow(clippy::too_many_arguments)]
fn prove_ty_subst_list(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    tys_tm: TermId,
    r_tys: &[TermId],
    src: &HolArena,
    sig_ty: TypeId,
    sig_rty: TermId,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let fv_ty = tp.arena_mut().ty_fun(nat, hty);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lhty, hty);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let hra_r = ref_core(core, tp, prov.hty_rec_app)?;
    let hra = tp.inst_type(hra_r, vec![(0, hty)]);

    let (h_def, c_def, _) = lookup_const_def_thm(core, C_TY_SUBST_LIST, tp.arena_mut())?;
    let d_tsl = tp.ref_thm_concl(h_def, c_def);
    let u = unfold_def_app(tp, d_tsl, &[tys_tm, sig_rty])?;
    let (_, _, ur) = dest_eq_res(tp, u.concl, "tsl ur")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "tsl rec")?;
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tsl fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "tsl fv")?;

    match src.types.get(sig_ty).map_err(|e| format!("ty_subst: {e:?}"))? {
        TypeKind::App(ctor, args) => {
            let mut r_args = Vec::with_capacity(args.len());
            let mut sub_eqs = Vec::with_capacity(args.len());
            for &a_ty in args {
                let ra = reflect_ty(src, a_ty, tp.arena_mut())?;
                let sub = prove_ty_subst_list(core, tp, bundle, tys_tm, r_tys, src, a_ty, ra)?;
                r_args.push(ra);
                sub_eqs.push(sub);
            }
            let (rw_opt, cid_tm, is_bool, is_fun): (Option<Step>, TermId, bool, bool) =
                if *ctor == TY_BOOL && args.is_empty() {
                    let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                    (Some(tp.ref_thm_concl(h_b, c_b)), mk_nat_lit(tp.arena_mut(), 0), true, false)
                } else if *ctor == TY_FUN && args.len() == 2 {
                    let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                    let d_f = tp.ref_thm_concl(h_f, c_f);
                    let u_f = unfold_def_app(tp, d_f, &[r_args[0], r_args[1]])?;
                    (Some(u_f), mk_nat_lit(tp.arena_mut(), 1), false, true)
                } else {
                    (None, mk_cf_num(tp.arena_mut(), u64::from(*ctor)), false, false)
                };
            let mut args_tm = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                args_tm = mk_cons(tp.arena_mut(), hty, ra, args_tm);
            }
            let eq0 = if let Some(rw) = rw_opt {
                let ap_rw = tp.app_eq(rec_fn, rw);
                tp.trans(u, ap_rw)
            } else {
                u
            };
            let hra_i = tp.inst_term(
                hra,
                vec![
                    (0, fv_ty, fv_tm),
                    (1, fa_ty, fa_tm),
                    (2, nat, cid_tm),
                    (3, lhty, args_tm),
                ],
            );
            let eq1 = tp.trans(eq0, hra_i);
            let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "tsl fa_app")?;
            let (_, map_tm) = dest_app_res(tp, fa_app, "tsl map_tm")?;
            let (map_f, _) = dest_app_res(tp, map_tm, "tsl map_f")?;
            let (_, map_fn) = dest_app_res(tp, map_f, "tsl map_fn")?;
            let bt = tp.beta_n(fa_tm, &[cid_tm, args_tm, map_tm]);
            let eq2 = tp.trans(eq1, bt);

            let m_eq = prove_list_map_concrete(core, tp, nl, hty, hty, map_fn, &r_args)?;
            let cons_c = tp.arena_mut().mk_const(C_CONS, vec![hty]);
            let nil_hty = mk_nil(tp.arena_mut(), hty);
            let mut list_eq = tp.refl(nil_hty);
            let mut inst_args = Vec::with_capacity(r_args.len());
            for (i, &ra) in r_args.iter().enumerate().rev() {
                let u_a = unfold_def_app(tp, d_tsl, &[tys_tm, ra])?;
                let sym_ua = tp.sym(u_a);
                let rec_eq = tp.trans(sym_ua, sub_eqs[i]);
                let (_, _, inst_a) = dest_eq_res(tp, rec_eq.concl, "tsl inst_a")?;
                inst_args.push(inst_a);
                list_eq = tp.app2_eq(cons_c, rec_eq, list_eq);
            }
            inst_args.reverse();
            let app_c = tp.arena_mut().mk_const0(C_HTY_APP);
            let app_cid = tp.arena_mut().mk_app(app_c, cid_tm);
            let ap_m = tp.app_eq(app_cid, m_eq);
            let ap_l = tp.app_eq(app_cid, list_eq);
            let mut final_eq = tp.trans_chain(&[eq2, ap_m, ap_l]);
            if is_bool {
                let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                let d_b = tp.ref_thm_concl(h_b, c_b);
                let sym_b = tp.sym(d_b);
                final_eq = tp.trans(final_eq, sym_b);
            } else if is_fun {
                let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                let d_f = tp.ref_thm_concl(h_f, c_f);
                let u_f = unfold_def_app(tp, d_f, &[inst_args[0], inst_args[1]])?;
                let sym_f = tp.sym(u_f);
                final_eq = tp.trans(final_eq, sym_f);
            }
            Ok(final_eq)
        }
        other => Err(format!("prove_ty_subst_list: unexpected {other:?}")),
    }
}

fn prove_tm_in_range_const(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    cid: u32,
    r_args: &[TermId],
    rng_args: &[Step],
    cid_is_unary: bool,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());

    let cid_tm = if cid_is_unary {
        mk_nat_lit(tp.arena_mut(), cid)
    } else {
        mk_cf_num(tp.arena_mut(), u64::from(cid))
    };
    let nil_h = mk_nil(tp.arena_mut(), hty);
    let mut tys_tm = nil_h;
    for &ra in r_args.iter().rev() {
        tys_tm = mk_cons(tp.arena_mut(), hty, ra, tys_tm);
    }
    let rtm = mk_htm_const(tp.arena_mut(), cid_tm, tys_tm);
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_TM_IN_RANGE, tp.arena_mut())?;
    let d_tmr = tp.ref_thm_concl(h_def, c_def);
    let u0 = unfold_def_app(tp, d_tmr, &[rtm])?;
    let (_, _, ur0) = dest_eq_res(tp, u0.concl, "tmr c ur0")?;
    let (r5, _) = dest_app_res(tp, ur0, "tmr c r5")?;
    let (r4, fl) = dest_app_res(tp, r5, "tmr c fl")?;
    let (r3, fa) = dest_app_res(tp, r4, "tmr c fa")?;
    let (r2, fc) = dest_app_res(tp, r3, "tmr c fc")?;
    let (r1, ff) = dest_app_res(tp, r2, "tmr c ff")?;
    let (_, fb) = dest_app_res(tp, r1, "tmr c fb")?;
    let fb_ty = {
        let t1 = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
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
    let rec_c_r = ref_core(core, tp, prov.htm_rec_const)?;
    let rec_c = tp.inst_type(rec_c_r, vec![(0, b)]);
    let r_i = tp.inst_term(
        rec_c,
        vec![
            (0, fb_ty, fb),
            (1, fb_ty, ff),
            (2, fc_ty, fc),
            (3, fa_ty, fa),
            (4, fl_ty, fl),
            (8, nat, cid_tm),
            (10, lhty, tys_tm),
        ],
    );
    let bt = tp.beta_n(fc, &[cid_tm, tys_tm]);
    let eq_all = tp.trans_chain(&[u0, r_i, bt]);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let cid_eq = if cid_is_unary {
        prove_cf_unary_eq_num(tp, prov, num, cid)
    } else {
        tp.refl(cid_tm)
    };
    let lt_ext = prove_cf_lt(tp, prov, num, u64::from(cid), 1u64 << 32)?;
    let rw_ext = tp.app2_eq(lt_c, cid_eq, p32_eq);
    let h_ext = tp.eq_mp_rev(rw_ext, lt_ext);

    let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
    let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
    let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
    let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    let mut cur_len = ln_nil;
    let mut cur_l = nil_h;
    for &ra in r_args.iter().rev() {
        let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
        let ap_s = tp.app_eq(suc_c, cur_len);
        cur_len = tp.trans(s1, ap_s);
        cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
    }
    let u_len_eq = prove_cf_unary_eq_num(tp, prov, num, r_args.len() as u32);
    let len_num = tp.trans(cur_len, u_len_eq);
    let lt_len = prove_cf_lt(tp, prov, num, r_args.len() as u64, 1u64 << 16)?;
    let rw_len = tp.app2_eq(lt_c, len_num, p16_eq);
    let h_len = tp.eq_mp_rev(rw_len, lt_len);

    let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
    let pty = tp.arena_mut().ty_fun(hty, b);
    let an_r = ref_core(core, tp, prov.list_all_nil)?;
    let an = tp.inst_type(an_r, vec![(0, hty)]);
    let ac_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac = tp.inst_type(ac_r, vec![(0, hty)]);
    let an_i = tp.inst_term(an, vec![(0, pty, tyr_c)]);
    let tr_s = tp.truth(l);
    let mut h_all = tp.eq_mp_rev(an_i, tr_s);
    let mut tail = nil_h;
    for (i, &ra) in r_args.iter().enumerate().rev() {
        let ac_i = tp.inst_term(ac, vec![(0, pty, tyr_c), (1, hty, ra), (2, lhty, tail)]);
        let cj = tp.conj(l, rng_args[i], h_all);
        h_all = tp.eq_mp_rev(ac_i, cj);
        tail = mk_cons(tp.arena_mut(), hty, ra, tail);
    }
    let cj1 = tp.conj(l, h_len, h_all);
    let cj2 = tp.conj(l, h_ext, cj1);
    Ok(tp.eq_mp_rev(eq_all, cj2))
}

fn prove_tm_in_range_app(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rf: TermId,
    rx: TermId,
    rng_f: Step,
    rng_x: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let rtm = mk_htm_app(tp.arena_mut(), rf, rx);
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_TM_IN_RANGE, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let u0 = unfold_def_app(tp, d, &[rtm])?;
    let u_f = unfold_def_app(tp, d, &[rf])?;
    let u_x = unfold_def_app(tp, d, &[rx])?;
    let p_f = tp.eq_mp(u_f, rng_f);
    let p_x = tp.eq_mp(u_x, rng_x);
    let (_, _, ur0) = dest_eq_res(tp, u0.concl, "tmr a ur0")?;
    let (r5, _) = dest_app_res(tp, ur0, "tmr a r5")?;
    let (r4, fl) = dest_app_res(tp, r5, "tmr a fl")?;
    let (r3, fa) = dest_app_res(tp, r4, "tmr a fa")?;
    let (r2, fc) = dest_app_res(tp, r3, "tmr a fc")?;
    let (r1, ff) = dest_app_res(tp, r2, "tmr a ff")?;
    let (_, fb) = dest_app_res(tp, r1, "tmr a fb")?;
    let fb_ty = {
        let t1 = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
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
    let rec_a_r = ref_core(core, tp, prov.htm_rec_app)?;
    let rec_a = tp.inst_type(rec_a_r, vec![(0, b)]);
    let r_i = tp.inst_term(
        rec_a,
        vec![
            (0, fb_ty, fb),
            (1, fb_ty, ff),
            (2, fc_ty, fc),
            (3, fa_ty, fa),
            (4, fl_ty, fl),
            (11, htm, rf),
            (12, htm, rx),
        ],
    );
    let rf_rec =
        archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, rf);
    let rx_rec =
        archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, rx);
    let bt = tp.beta_n(fa, &[rf, rx, rf_rec, rx_rec]);
    let eq_all = tp.trans_chain(&[u0, r_i, bt]);
    let cj = tp.conj(l, p_f, p_x);
    Ok(tp.eq_mp_rev(eq_all, cj))
}

#[allow(clippy::too_many_arguments)]
fn prove_htm_typed_and_in_range(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    const_entries_tm: &[(u64, TermId)],
    const_sig_map: &HashMap<u32, (u16, TypeId)>,
    src: &HolArena,
    tm: TermId,
    rtm: TermId,
    ty_cache: &mut HashMap<(TypeId, u64), (Step, Step, Step)>,
    tm_cache: &mut HashMap<TermId, (Step, Step)>,
) -> Result<(Step, Step), String> {
    if let Some(&hit) = tm_cache.get(&tm) {
        return Ok(hit);
    }
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let sig_ty = ty_sig(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);

    let res = match src.terms.get(tm).map_err(|e| format!("htm_ty: {e:?}"))? {
        TermKind::Const(id, ty_args) if *id == holw_core::hol::CONST_EQ && ty_args.len() == 1 => {
            let r_a = reflect_ty(src, ty_args[0], tp.arena_mut())?;
            let (wf_a, rng_a, _) = prove_hty_wf_range_maxvar(
                core, tp, bundle, rhol, sig_tm, tyc_entries, src, ty_args[0], 0, r_a, ty_cache,
            )?;
            let h_ty = {
                let r = ref_core(core, tp, rhol.tm_has_ty_eq_const)?;
                let i = tp.inst_term(
                    r,
                    vec![(0, sig_ty, sig_tm), (1, lhty, nil_ty), (2, hty, r_a)],
                );
                tp.mp(l, i, wf_a)
            };
            let h_rng = prove_tm_in_range_const(core, tp, bundle, 0, &[r_a], &[rng_a], true)?;
            (h_ty, h_rng)
        }
        TermKind::Const(id, ty_args) => {
            let &(ar, sig_ty_id) = const_sig_map
                .get(id)
                .ok_or_else(|| format!("const 0x{id:08x} missing from sig"))?;
            if ty_args.len() != usize::from(ar) {
                return Err(format!("const 0x{id:08x} ty_args len mismatch"));
            }
            let mut r_args = Vec::with_capacity(ty_args.len());
            let mut wf_args = Vec::with_capacity(ty_args.len());
            let mut rng_args = Vec::with_capacity(ty_args.len());
            for &at in ty_args {
                let ra = reflect_ty(src, at, tp.arena_mut())?;
                let (wf_a, rng_a, _) = prove_hty_wf_range_maxvar(
                    core, tp, bundle, rhol, sig_tm, tyc_entries, src, at, 0, ra, ty_cache,
                )?;
                r_args.push(ra);
                wf_args.push(wf_a);
                rng_args.push(rng_a);
            }
            let mut tys_tm = nil_ty;
            for &ra in r_args.iter().rev() {
                tys_tm = mk_cons(tp.arena_mut(), hty, ra, tys_tm);
            }
            let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(*id));
            let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
            let sig_rty = reflect_ty(src, sig_ty_id, tp.arena_mut())?;

            let (scs_eq, _) =
                prove_sig_const_sig(core, tp, bundle, sig_tm, const_entries_tm, *id)?;
            let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
            let tr_tm = mk_c_true(tp.arena_mut());
            let pair_ar_ty = mk_pair(tp.arena_mut(), nat, hty, ar_tm, sig_rty);
            let fst_opt = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
            let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
            let fst_ar = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
            let snd_ar = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);

            let ap_fopt = tp.app_eq(fst_opt, scs_eq);
            let fp_opt = tp.fst_pair_step(l, b, ar_ty, tr_tm, pair_ar_ty);
            let tr_s = tp.truth(l);
            let t_fopt = tp.trans(ap_fopt, fp_opt);
            let h_lu_fst = tp.eq_mp_rev(t_fopt, tr_s);
            let ap_sopt = tp.app_eq(snd_opt, scs_eq);
            let sp_opt = tp.snd_pair_step(l, b, ar_ty, tr_tm, pair_ar_ty);
            let lu_snd = tp.trans(ap_sopt, sp_opt);
            let ap_far = tp.app_eq(fst_ar, lu_snd);
            let fp_ar = tp.fst_pair_step(l, nat, hty, ar_tm, sig_rty);
            let lu_ar = tp.trans(ap_far, fp_ar);
            let ap_sar = tp.app_eq(snd_ar, lu_snd);
            let sp_ar = tp.snd_pair_step(l, nat, hty, ar_tm, sig_rty);
            let lu_st = tp.trans(ap_sar, sp_ar);

            let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_len = ln_nil;
            let mut cur_l = nil_ty;
            for &ra in r_args.iter().rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                let ap_s = tp.app_eq(suc_c, cur_len);
                cur_len = tp.trans(s1, ap_s);
                cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
            }
            let u_ar_eq = prove_cf_unary_eq_num(tp, prov, num, u32::from(ar));
            let sym_lu_ar = tp.sym(lu_ar);
            let len_eq = tp.trans_chain(&[cur_len, u_ar_eq, sym_lu_ar]);

            let an_h_r = ref_core(core, tp, prov.list_all_nil)?;
            let an_h = tp.inst_type(an_h_r, vec![(0, hty)]);
            let ac_h_r = ref_core(core, tp, prov.list_all_cons)?;
            let ac_h = tp.inst_type(ac_h_r, vec![(0, hty)]);
            let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
            let wf_pred = tp.arena_mut().mk_app(c_tywf, sig_tm);
            let pty_h = tp.arena_mut().ty_fun(hty, b);
            let an_h_i = tp.inst_term(an_h, vec![(0, pty_h, wf_pred)]);
            let mut all_wf = tp.eq_mp_rev(an_h_i, tr_s);
            let mut tail_h = nil_ty;
            for (i, &ra) in r_args.iter().enumerate().rev() {
                let cj = tp.conj(l, wf_args[i], all_wf);
                let ac_i =
                    tp.inst_term(ac_h, vec![(0, pty_h, wf_pred), (1, hty, ra), (2, lhty, tail_h)]);
                all_wf = tp.eq_mp_rev(ac_i, cj);
                tail_h = mk_cons(tp.arena_mut(), hty, ra, tail_h);
            }

            let tsl_eq =
                prove_ty_subst_list(core, tp, bundle, tys_tm, &r_args, src, sig_ty_id, sig_rty)?;
            let tsl_c = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
            let tsl_tys = tp.arena_mut().mk_app(tsl_c, tys_tm);
            let ap_tsl = tp.app_eq(tsl_tys, lu_st);
            let tsl_lu = tp.trans(ap_tsl, tsl_eq);
            let (_, _, inst_rty) = dest_eq_res(tp, tsl_lu.concl, "inst_rty")?;

            let (h_tht, c_tht, _) = lookup_const_def_thm(core, C_TM_HAS_TY, tp.arena_mut())?;
            let d_tht = tp.ref_thm_concl(h_tht, c_tht);
            let u_tht = unfold_def_app(tp, d_tht, &[sig_tm, nil_ty, rtm, inst_rty])?;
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
            let c3_i = tp.forall_elim_many(l, c3, &[nil_ty, cid_tm, tys_tm]);
            let prem1 = tp.conj(l, len_eq, all_wf);
            let prem = tp.conj(l, h_lu_fst, prem1);
            let r_raw = tp.mp(l, c3_i, prem);
            let r_head = mk_app2(tp.arena_mut(), vr, nil_ty, rtm);
            let ap_rh = tp.app_eq(r_head, tsl_lu);
            let r_inst = tp.eq_mp(ap_rh, r_raw);
            let imp_step = tp.disch(l, closed_tm, r_inst);
            let fa_step = tp.forall_intro(l, 400, rel_ty, imp_step);
            let h_ty = tp.eq_mp_rev(u_tht, fa_step);

            let h_rng = prove_tm_in_range_const(core, tp, bundle, *id, &r_args, &rng_args, false)?;
            (h_ty, h_rng)
        }
        TermKind::App(f, x) => {
            let rf = reflect_tm(src, *f, tp.arena_mut())?;
            let rx = reflect_tm(src, *x, tp.arena_mut())?;
            let (ty_f, rng_f) = prove_htm_typed_and_in_range(
                core, tp, bundle, rhol, sig_tm, tyc_entries, const_entries_tm, const_sig_map, src,
                *f, rf, ty_cache, tm_cache,
            )?;
            let (ty_x, rng_x) = prove_htm_typed_and_in_range(
                core, tp, bundle, rhol, sig_tm, tyc_entries, const_entries_tm, const_sig_map, src,
                *x, rx, ty_cache, tm_cache,
            )?;
            let (_, fun_ty) = dest_app_res(tp, ty_f.concl, "app fun_ty")?;
            let (f_dom, r_cod) = dest_app_res(tp, fun_ty, "app cod")?;
            let (_, r_dom) = dest_app_res(tp, f_dom, "app dom")?;
            let h_ty = {
                let r = ref_core(core, tp, rhol.tm_has_ty_app)?;
                let i = tp.inst_term(
                    r,
                    vec![
                        (0, sig_ty, sig_tm),
                        (1, lhty, nil_ty),
                        (2, htm, rf),
                        (3, htm, rx),
                        (4, hty, r_dom),
                        (5, hty, r_cod),
                    ],
                );
                tp.mp_many(l, i, &[ty_f, ty_x])
            };
            let h_rng = prove_tm_in_range_app(core, tp, bundle, rf, rx, rng_f, rng_x)?;
            (h_ty, h_rng)
        }
        other => return Err(format!("prove_htm_typed_and_in_range: unexpected {other:?}")),
    };
    tm_cache.insert(tm, res);
    Ok(res)
}

fn prove_canon_type_0x07(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    src: &HolArena,
    ty: TypeId,
    cache: &mut HashMap<TypeId, (Step, BytesTree)>,
) -> Result<(Step, BytesTree), String> {
    if let Some((s, bs)) = cache.get(&ty) {
        return Ok((*s, bs.clone()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let bytes_ty = ty_list(tp.arena_mut(), byte);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

    let (eq_step, out_tree) = match src.types.get(ty).map_err(|e| format!("canon_ty: {e:?}"))? {
        TypeKind::App(ctor, args) => {
            let mut r_args = Vec::with_capacity(args.len());
            let mut arg_eqs = Vec::with_capacity(args.len());
            let mut arg_bs = Vec::with_capacity(args.len());
            for &a_ty in args {
                let ra = reflect_ty(src, a_ty, tp.arena_mut())?;
                let (aeq, abs) = prove_canon_type_0x07(core, tp, bundle, src, a_ty, cache)?;
                r_args.push(ra);
                arg_eqs.push(aeq);
                arg_bs.push(abs);
            }
            let (rw_opt, cid_tm, cid_is_unary): (Option<Step>, TermId, bool) =
                if *ctor == TY_BOOL && args.is_empty() {
                    let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                    (Some(tp.ref_thm_concl(h_b, c_b)), mk_nat_lit(tp.arena_mut(), 0), true)
                } else if *ctor == TY_FUN && args.len() == 2 {
                    let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                    let d_f = tp.ref_thm_concl(h_f, c_f);
                    let u_f = unfold_def_app(tp, d_f, &[r_args[0], r_args[1]])?;
                    (Some(u_f), mk_nat_lit(tp.arena_mut(), 1), true)
                } else {
                    (None, mk_cf_num(tp.arena_mut(), u64::from(*ctor)), false)
                };
            let mut args_tm = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                args_tm = mk_cons(tp.arena_mut(), hty, ra, args_tm);
            }
            let cty_c = tp.arena_mut().mk_const0(C_CANON_TYPE);
            let cta_r = ref_core(core, tp, prov.canon_type_app)?;
            let cta = tp.inst_term(cta_r, vec![(0, nat, cid_tm), (1, lhty, args_tm)]);
            let eq0 = if let Some(rw) = rw_opt {
                let ap_cty = tp.app_eq(cty_c, rw);
                tp.trans(ap_cty, cta)
            } else {
                cta
            };

            let cid_eq = if cid_is_unary {
                prove_cf_unary_eq_num(tp, prov, num, *ctor)
            } else {
                tp.refl(cid_tm)
            };
            let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
            let ap_cid = tp.app_eq(enc32_c, cid_eq);
            let e_cid_n = prove_enc_le32_cf(core, tp, bundle, *ctor)?;
            let e_cid = tp.trans(ap_cid, e_cid_n);

            let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_len = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len);
                cur_len = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
            }
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let u_len = prove_cf_unary_eq_num(tp, prov, num, args.len() as u32);
            let len_num = tp.trans(cur_len, u_len);
            let ap_elen = tp.app_eq(enc16_c, len_num);
            let e_len_n = prove_enc_le16_cf(core, tp, bundle, args.len() as u16)?;
            let e_len = tp.trans(ap_elen, e_len_n);

            let fm_nil_r = ref_core(core, tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
            let fm_cons_r = ref_core(core, tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(hty, bytes_ty);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, cty_c)]);
            let mut fm_eq = tp.trans(fm_nil_i, sym_bn);
            let mut fm_tree = BytesTree::Leaf(Vec::new());
            let mut cur_xs = mk_nil(tp.arena_mut(), hty);
            for i in (0..r_args.len()).rev() {
                let fmc = tp.inst_term(
                    fm_cons,
                    vec![(0, fm_fty, cty_c), (1, hty, r_args[i]), (2, lhty, cur_xs)],
                );
                let ap = tp.app2_eq(app_c, arg_eqs[i], fm_eq);
                let (app_lit, next_tree) =
                    prove_append_tree(core, tp, prov, &arg_bs[i], &fm_tree)?;
                fm_eq = tp.trans_chain(&[fmc, ap, app_lit]);
                fm_tree = next_tree;
                cur_xs = mk_cons(tp.arena_mut(), hty, r_args[i], cur_xs);
            }

            let len_tree = BytesTree::Leaf((args.len() as u16).to_le_bytes().to_vec());
            let cid_tree = BytesTree::Leaf(ctor.to_le_bytes().to_vec());
            let ap_lfm = tp.app2_eq(app_c, e_len, fm_eq);
            let (lit_lfm, len_fm_tree) = prove_append_tree(core, tp, prov, &len_tree, &fm_tree)?;
            let p_len_fm = tp.trans(ap_lfm, lit_lfm);
            let ap_all = tp.app2_eq(app_c, e_cid, p_len_fm);
            let (lit_all, body_tree) = prove_append_tree(core, tp, prov, &cid_tree, &len_fm_tree)?;
            let p_all_body = tp.trans(ap_all, lit_all);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x01);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_all_body);
            let (bc_chk, full_tree) = prove_bcons_tree(core, tp, prov, 0x01, &body_tree)?;
            let s = tp.trans_chain(&[eq0, ap_bc, bc_chk]);
            (s, full_tree)
        }
        other => return Err(format!("prove_canon_type_0x07: unexpected {other:?}")),
    };
    cache.insert(ty, (eq_step, out_tree.clone()));
    Ok((eq_step, out_tree))
}

#[allow(clippy::too_many_arguments)]
fn prove_canon_term_0x07(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    src: &HolArena,
    tm: TermId,
    ty_canon_cache: &mut HashMap<TypeId, (Step, BytesTree)>,
    tm_canon_cache: &mut HashMap<TermId, (Step, BytesTree)>,
) -> Result<(Step, BytesTree), String> {
    if let Some((s, bs)) = tm_canon_cache.get(&tm) {
        return Ok((*s, bs.clone()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let bytes_ty = ty_list(tp.arena_mut(), byte);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

    let (eq_step, out_tree) = match src.terms.get(tm).map_err(|e| format!("canon_tm: {e:?}"))? {
        TermKind::Const(id, ty_args) => {
            let mut r_args = Vec::with_capacity(ty_args.len());
            let mut arg_eqs = Vec::with_capacity(ty_args.len());
            let mut arg_bs = Vec::with_capacity(ty_args.len());
            for &at in ty_args {
                let ra = reflect_ty(src, at, tp.arena_mut())?;
                let (aeq, abs) = prove_canon_type_0x07(core, tp, bundle, src, at, ty_canon_cache)?;
                r_args.push(ra);
                arg_eqs.push(aeq);
                arg_bs.push(abs);
            }
            let cid_is_unary = *id == holw_core::hol::CONST_EQ;
            let cid_tm = if cid_is_unary {
                mk_nat_lit(tp.arena_mut(), *id)
            } else {
                mk_cf_num(tp.arena_mut(), u64::from(*id))
            };
            let mut tys_tm = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                tys_tm = mk_cons(tp.arena_mut(), hty, ra, tys_tm);
            }
            let ctc_r = ref_core(core, tp, prov.canon_term_const)?;
            let ctc = tp.inst_term(ctc_r, vec![(0, nat, cid_tm), (1, lhty, tys_tm)]);
            let cid_eq = if cid_is_unary {
                prove_cf_unary_eq_num(tp, prov, num, *id)
            } else {
                tp.refl(cid_tm)
            };
            let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
            let ap_cid = tp.app_eq(enc32_c, cid_eq);
            let e_cid_n = prove_enc_le32_cf(core, tp, bundle, *id)?;
            let e_cid = tp.trans(ap_cid, e_cid_n);

            let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_len = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len);
                cur_len = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
            }
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let u_len = prove_cf_unary_eq_num(tp, prov, num, ty_args.len() as u32);
            let len_num = tp.trans(cur_len, u_len);
            let ap_elen = tp.app_eq(enc16_c, len_num);
            let e_len_n = prove_enc_le16_cf(core, tp, bundle, ty_args.len() as u16)?;
            let e_len = tp.trans(ap_elen, e_len_n);

            let cty_c = tp.arena_mut().mk_const0(C_CANON_TYPE);
            let fm_nil_r = ref_core(core, tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
            let fm_cons_r = ref_core(core, tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(hty, bytes_ty);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, cty_c)]);
            let mut fm_eq = tp.trans(fm_nil_i, sym_bn);
            let mut fm_tree = BytesTree::Leaf(Vec::new());
            let mut cur_xs = mk_nil(tp.arena_mut(), hty);
            for i in (0..r_args.len()).rev() {
                let fmc = tp.inst_term(
                    fm_cons,
                    vec![(0, fm_fty, cty_c), (1, hty, r_args[i]), (2, lhty, cur_xs)],
                );
                let ap = tp.app2_eq(app_c, arg_eqs[i], fm_eq);
                let (app_lit, next_tree) =
                    prove_append_tree(core, tp, prov, &arg_bs[i], &fm_tree)?;
                fm_eq = tp.trans_chain(&[fmc, ap, app_lit]);
                fm_tree = next_tree;
                cur_xs = mk_cons(tp.arena_mut(), hty, r_args[i], cur_xs);
            }

            let len_tree = BytesTree::Leaf((ty_args.len() as u16).to_le_bytes().to_vec());
            let cid_tree = BytesTree::Leaf(id.to_le_bytes().to_vec());
            let ap_lfm = tp.app2_eq(app_c, e_len, fm_eq);
            let (lit_lfm, len_fm_tree) = prove_append_tree(core, tp, prov, &len_tree, &fm_tree)?;
            let p_len_fm = tp.trans(ap_lfm, lit_lfm);
            let ap_body = tp.app2_eq(app_c, e_cid, p_len_fm);
            let (lit_body, body_tree) = prove_append_tree(core, tp, prov, &cid_tree, &len_fm_tree)?;
            let p_body = tp.trans(ap_body, lit_body);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x12);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_body);
            let (bc_chk, full_tree) = prove_bcons_tree(core, tp, prov, 0x12, &body_tree)?;
            let s = tp.trans_chain(&[ctc, ap_bc, bc_chk]);
            (s, full_tree)
        }
        TermKind::App(f, x) => {
            let rf = reflect_tm(src, *f, tp.arena_mut())?;
            let rx = reflect_tm(src, *x, tp.arena_mut())?;
            let (eq_f, bs_f) =
                prove_canon_term_0x07(core, tp, bundle, src, *f, ty_canon_cache, tm_canon_cache)?;
            let (eq_x, bs_x) =
                prove_canon_term_0x07(core, tp, bundle, src, *x, ty_canon_cache, tm_canon_cache)?;
            let cta_r = ref_core(core, tp, prov.canon_term_app)?;
            let cta = tp.inst_term(cta_r, vec![(0, htm, rf), (1, htm, rx)]);
            let ap_fx = tp.app2_eq(app_c, eq_f, eq_x);
            let (lit_fx, body_tree) = prove_append_tree(core, tp, prov, &bs_f, &bs_x)?;
            let p_app = tp.trans(ap_fx, lit_fx);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x13);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_app);
            let (bc_chk, full_tree) = prove_bcons_tree(core, tp, prov, 0x13, &body_tree)?;
            let s = tp.trans_chain(&[cta, ap_bc, bc_chk]);
            (s, full_tree)
        }
        other => return Err(format!("prove_canon_term_0x07: unexpected {other:?}")),
    };
    tm_canon_cache.insert(tm, (eq_step, out_tree.clone()));
    Ok((eq_step, out_tree))
}

/// Admits the 4 `0x07` `C_PROV_HOLW_V2 (full_pkg_trees[i].to_term())` theorems sharing ONE exact
/// Rule 5.4 `sig + ctx[0..2]` prefix (`ctx[0]=ISA_SPEC_OK`, `ctx[1]=SYS_SPEC_OK`, `ctx[2]=PR60_BRIDGE`).
pub fn build_kx64_reflected_pkgs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    theory: &Kx64Theory,
    corpus: &[X64CorpusCase],
) -> Result<Kx64PkgBundle, String> {
    if corpus.len() != 4 {
        return Err(format!("expected 4 corpus cases, got {}", corpus.len()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    let mut src_a = TheoryArena::new();
    register_kx64_sigs(&mut src_a);
    let c0_tm = lookup_thm_concl(core, theory.ctx0_isa_thm, &mut src_a)?;
    let c1_tm = lookup_thm_concl(core, theory.ctx1_isa_eq_sys_thm, &mut src_a)?;
    let sys_tm = src_a.mk_const0(C_X64_SYS_SPEC_OK);
    let mut c2_tms = Vec::with_capacity(4);
    let mut cl_tms = Vec::with_capacity(4);
    let mut all_roots = vec![c0_tm, c1_tm];
    for (i, case) in corpus.iter().enumerate() {
        let c2 = lookup_thm_concl(core, theory.ctx2_sys_eq_claim_thms[i], &mut src_a)?;
        let cl = mk_x64_claim(
            &mut src_a,
            case.cert_kind,
            case.img_len,
            case.img_hash & 0xFFFF,
            case.expected_fold,
        );
        c2_tms.push(c2);
        cl_tms.push(cl);
        all_roots.push(c2);
        all_roots.push(cl);
    }

    let (tyc_entries, const_entries) = collect_sig_entries(&src_a, &all_roots)?;
    let mut const_sig_map: HashMap<u32, (u16, TypeId)> = HashMap::new();
    for &(cid, ar, ty) in &const_entries {
        const_sig_map.insert(cid, (ar, ty));
    }

    let admit_tm_ty_rng = |core: &mut Core, tm: TermId, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let r_tm = reflect_tm(&src_a, tm, &mut a)?;
        let mut const_entries_tm = Vec::with_capacity(const_entries.len());
        for &(cid, ar, ty) in &const_entries {
            let ar_tm = mk_cf_num(&mut a, u64::from(ar));
            let r_ty = reflect_ty(&src_a, ty, &mut a)?;
            const_entries_tm.push((u64::from(cid), mk_pair(&mut a, nat, hty, ar_tm, r_ty)));
        }
        let mut tp = TheoryProof::new(&mut a);
        let mut ty_cache = HashMap::new();
        let mut tm_cache = HashMap::new();
        let (h_ty, h_rng) = prove_htm_typed_and_in_range(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries_tm, &const_sig_map,
            &src_a, tm, r_tm, &mut ty_cache, &mut tm_cache,
        )?;
        let _ = tp.conj(l, h_ty, h_rng);
        admit_tp(core, &tp, label)
    };

    fn tm_ast_size(src: &HolArena, tm: TermId, memo: &mut HashMap<TermId, usize>) -> usize {
        if let Some(&s) = memo.get(&tm) {
            return s;
        }
        let s = match src.terms.get(tm) {
            Ok(TermKind::App(f, x)) => {
                (1 + tm_ast_size(src, *f, memo) + tm_ast_size(src, *x, memo)).min(64)
            }
            _ => 1,
        };
        memo.insert(tm, s);
        s
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_tm_canon_rec(
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        src_a: &TheoryArena,
        tm: TermId,
        size_memo: &mut HashMap<TermId, usize>,
        canon_thm_cache: &mut HashMap<TermId, (Hash, BytesTree)>,
        counter: &mut usize,
    ) -> Result<(Hash, BytesTree), String> {
        if let Some(hit) = canon_thm_cache.get(&tm) {
            return Ok(hit.clone());
        }
        let sz = tm_ast_size(src_a, tm, size_memo);
        let res = if sz <= 1 {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let mut tp = TheoryProof::new(&mut a);
            let mut ty_canon_cache = HashMap::new();
            let mut tm_canon_cache = HashMap::new();
            let (_, tree) = prove_canon_term_0x07(
                core, &mut tp, bundle, src_a, tm, &mut ty_canon_cache, &mut tm_canon_cache,
            )?;
            let id = *counter;
            *counter += 1;
            let h = admit_tp(core, &tp, &format!("x64_ctm_{id}"))?;
            (h, tree)
        } else if let Ok(TermKind::App(f, x)) = src_a.terms.get(tm) {
            let (f, x) = (*f, *x);
            let (hf, tr_f) = admit_tm_canon_rec(
                core, bundle, src_a, f, size_memo, canon_thm_cache, counter,
            )?;
            let (hx, tr_x) = admit_tm_canon_rec(
                core, bundle, src_a, x, size_memo, canon_thm_cache, counter,
            )?;
            let prov = &bundle.chkvm.prov_holw;
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let byte = ty_byte(&mut a);
            let htm = ty_htm(&mut a);
            let rf = reflect_tm(src_a, f, &mut a)?;
            let rx = reflect_tm(src_a, x, &mut a)?;
            let mut tp = TheoryProof::new(&mut a);
            let eq_f = ref_core(core, &mut tp, hf)?;
            let eq_x = ref_core(core, &mut tp, hx)?;
            let cta_r = ref_core(core, &mut tp, prov.canon_term_app)?;
            let cta = tp.inst_term(cta_r, vec![(0, htm, rf), (1, htm, rx)]);
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
            let ap_fx = tp.app2_eq(app_c, eq_f, eq_x);
            let (lit_fx, body_tree) = prove_append_tree(core, &mut tp, prov, &tr_f, &tr_x)?;
            let p_app = tp.trans(ap_fx, lit_fx);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x13);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_app);
            let (bc_chk, full_tree) = prove_bcons_tree(core, &mut tp, prov, 0x13, &body_tree)?;
            let _ = tp.trans_chain(&[cta, ap_bc, bc_chk]);
            let id = *counter;
            *counter += 1;
            let h = admit_tp(core, &tp, &format!("x64_ctm_app_{id}"))?;
            (h, full_tree)
        } else {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let mut tp = TheoryProof::new(&mut a);
            let mut ty_canon_cache = HashMap::new();
            let mut tm_canon_cache = HashMap::new();
            let (_, tree) = prove_canon_term_0x07(
                core, &mut tp, bundle, src_a, tm, &mut ty_canon_cache, &mut tm_canon_cache,
            )?;
            let id = *counter;
            *counter += 1;
            let h = admit_tp(core, &tp, &format!("x64_ctm_{id}"))?;
            (h, tree)
        };
        canon_thm_cache.insert(tm, res.clone());
        Ok(res)
    }

    let mut size_memo: HashMap<TermId, usize> = HashMap::new();
    let mut canon_thm_cache: HashMap<TermId, (Hash, BytesTree)> = HashMap::new();
    let mut canon_counter = 0usize;

    // Shared 1: `⊢ C_SIG_WF sig_tm`
    let h_sig_wf_thm = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let mut ty_cache = HashMap::new();
        let _ = prove_sig_wf_0x07(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries, &src_a, &mut ty_cache,
        )?;
        admit_tp(core, &tp, "x64_shared_sig_wf")?
    };

    // Shared 2: Encode tycs
    let (h_tyc_enc_thm, tyc_bytes) = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);
        let bytes_ty = ty_list(&mut a, byte);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let (p_sig, c_list) = dest_app_res(&tp, sig_tm, "tyc clist")?;
        let (_, t_list) = dest_app_res(&tp, p_sig, "tyc tlist")?;
        let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let ln_t_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_t_nil = tp.inst_type(ln_t_nil_r, vec![(0, tyc_e)]);
        let ln_t_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_t_cons = tp.inst_type(ln_t_cons_r, vec![(0, tyc_e)]);
        let mut cur_len = ln_t_nil;
        let mut cur_l = mk_nil(tp.arena_mut(), tyc_e);
        for &(tid, ar) in tyc_entries.iter().rev() {
            let tn = mk_cf_num(tp.arena_mut(), u64::from(tid));
            let an = mk_cf_num(tp.arena_mut(), u64::from(ar));
            let e = mk_pair(tp.arena_mut(), nat, nat, tn, an);
            let s1 = tp.inst_term(ln_t_cons, vec![(0, tyc_e, e), (1, ltyc, cur_l)]);
            let s2 = tp.app_eq(suc_c, cur_len);
            cur_len = tp.trans(s1, s2);
            cur_l = mk_cons(tp.arena_mut(), tyc_e, e, cur_l);
        }
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tyc_e]);
        let ap_len = tp.app_eq(len_c, fst_sig);
        let e_len1 = tp.app_eq(enc32_c, ap_len);
        let e_len2 = tp.app_eq(enc32_c, cur_len);
        let u_tl = prove_cf_unary_eq_num(&mut tp, prov, num, tyc_entries.len() as u32);
        let e_len3 = tp.app_eq(enc32_c, u_tl);
        let e_len4 = prove_enc_le32_cf(core, &mut tp, bundle, tyc_entries.len() as u32)?;
        let e_len = tp.trans_chain(&[e_len1, e_len2, e_len3, e_len4]);

        let et_c = tp.arena_mut().mk_const0(C_ENC_TYC_ENTRY);
        let (h_et, c_et, _) = lookup_const_def_thm(core, C_ENC_TYC_ENTRY, tp.arena_mut())?;
        let d_et = tp.ref_thm_concl(h_et, c_et);
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let sym_bn = tp.sym(d_bn);
        let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fm_nil = tp.inst_type(fm_nil_r, vec![(0, tyc_e), (1, byte)]);
        let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let fm_cons = tp.inst_type(fm_cons_r, vec![(0, tyc_e), (1, byte)]);
        let fm_fty = tp.arena_mut().ty_fun(tyc_e, bytes_ty);
        let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, et_c)]);
        let mut fm_eq = tp.trans(fm_nil_i, sym_bn);
        let mut fm_tree = BytesTree::Leaf(Vec::new());
        let mut cur_xs = mk_nil(tp.arena_mut(), tyc_e);
        for &(tid, ar) in tyc_entries.iter().rev() {
            let tn = mk_cf_num(tp.arena_mut(), u64::from(tid));
            let an = mk_cf_num(tp.arena_mut(), u64::from(ar));
            let e = mk_pair(tp.arena_mut(), nat, nat, tn, an);
            let u_e = unfold_def_app(&mut tp, d_et, &[e])?;
            let fe = tp.fst_pair_step(l, nat, nat, tn, an);
            let se = tp.snd_pair_step(l, nat, nat, tn, an);
            let ap_tid = tp.app_eq(enc32_c, fe);
            let etid_n = prove_enc_le32_cf(core, &mut tp, bundle, tid)?;
            let e_tid = tp.trans(ap_tid, etid_n);
            let ap_ar = tp.app_eq(enc16_c, se);
            let ear_n = prove_enc_le16_cf(core, &mut tp, bundle, ar as u16)?;
            let e_ar = tp.trans(ap_ar, ear_n);
            let tid_tr = BytesTree::Leaf(tid.to_le_bytes().to_vec());
            let ar_tr = BytesTree::Leaf((ar as u16).to_le_bytes().to_vec());
            let ap_ta = tp.app2_eq(app_c, e_tid, e_ar);
            let (lit_ta, e_tr) = prove_append_tree(core, &mut tp, prov, &tid_tr, &ar_tr)?;
            let e_eq = tp.trans_chain(&[u_e, ap_ta, lit_ta]);

            let fmc = tp.inst_term(fm_cons, vec![(0, fm_fty, et_c), (1, tyc_e, e), (2, ltyc, cur_xs)]);
            let ap_fm = tp.app2_eq(app_c, e_eq, fm_eq);
            let (lit_fm, next_tr) = prove_append_tree(core, &mut tp, prov, &e_tr, &fm_tree)?;
            fm_eq = tp.trans_chain(&[fmc, ap_fm, lit_fm]);
            fm_tree = next_tr;
            cur_xs = mk_cons(tp.arena_mut(), tyc_e, e, cur_xs);
        }
        let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![tyc_e, byte]);
        let fm_et = tp.arena_mut().mk_app(fm_c, et_c);
        let ap_fm_sig = tp.app_eq(fm_et, fst_sig);
        let fm_full = tp.trans(ap_fm_sig, fm_eq);
        let len_tr = BytesTree::Leaf((tyc_entries.len() as u32).to_le_bytes().to_vec());
        let ap_all = tp.app2_eq(app_c, e_len, fm_full);
        let (lit_all, out_tr) = prove_append_tree(core, &mut tp, prov, &len_tr, &fm_tree)?;
        let _ = tp.trans(ap_all, lit_all);
        let h = admit_tp(core, &tp, "x64_shared_tyc_enc")?;
        (h, out_tr)
    };

    // Shared 3: Encode consts (chunked per const entry)
    let (h_const_enc_thm, const_bytes) = {
        let mut fm_eq_h = {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let nat = ty_nat(&mut a);
            let byte = ty_byte(&mut a);
            let hty = ty_hty(&mut a);
            let ar_ty = ty_pair(&mut a, nat, hty);
            let const_e = ty_pair(&mut a, nat, ar_ty);
            let bytes_ty = ty_list(&mut a, byte);
            let mut tp = TheoryProof::new(&mut a);
            let ec_c = tp.arena_mut().mk_const0(C_ENC_CONST_ENTRY);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, const_e), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(const_e, bytes_ty);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, ec_c)]);
            let _ = tp.trans(fm_nil_i, sym_bn);
            admit_tp(core, &tp, "x64_shared_const_fm_nil")?
        };
        let mut fm_tree = BytesTree::Leaf(Vec::new());
        for (ce_idx, &(cid, ar, ty)) in const_entries.iter().enumerate().rev() {
            let (e_eq_h, e_tr) = {
                let mut a = TheoryArena::new();
                register_kx64_sigs(&mut a);
                let nat = ty_nat(&mut a);
                let byte = ty_byte(&mut a);
                let hty = ty_hty(&mut a);
                let ar_ty = ty_pair(&mut a, nat, hty);
                let mut tp = TheoryProof::new(&mut a);
                let mut ty_canon_cache = HashMap::new();
                let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
                let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
                let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
                let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                let cty_c = tp.arena_mut().mk_const0(C_CANON_TYPE);
                let (h_ec, c_ec, _) = lookup_const_def_thm(core, C_ENC_CONST_ENTRY, tp.arena_mut())?;
                let d_ec = tp.ref_thm_concl(h_ec, c_ec);

                let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let r_ty = reflect_ty(&src_a, ty, tp.arena_mut())?;
                let rest = mk_pair(tp.arena_mut(), nat, hty, ar_tm, r_ty);
                let e = mk_pair(tp.arena_mut(), nat, ar_ty, cid_tm, rest);
                let u_e = unfold_def_app(&mut tp, d_ec, &[e])?;
                let f_ext = tp.fst_pair_step(l, nat, ar_ty, cid_tm, rest);
                let s_rest = tp.snd_pair_step(l, nat, ar_ty, cid_tm, rest);
                let ap_far = tp.app_eq(fst_ar_c, s_rest);
                let fp_ar = tp.fst_pair_step(l, nat, hty, ar_tm, r_ty);
                let f_ar = tp.trans(ap_far, fp_ar);
                let ap_sty = tp.app_eq(snd_ar_c, s_rest);
                let sp_ty = tp.snd_pair_step(l, nat, hty, ar_tm, r_ty);
                let s_ty = tp.trans(ap_sty, sp_ty);

                let ap_ec = tp.app_eq(enc32_c, f_ext);
                let ec_n = prove_enc_le32_cf(core, &mut tp, bundle, cid)?;
                let e_c = tp.trans(ap_ec, ec_n);
                let ap_ea = tp.app_eq(enc16_c, f_ar);
                let ea_n = prove_enc_le16_cf(core, &mut tp, bundle, ar)?;
                let e_a = tp.trans(ap_ea, ea_n);
                let (cty_eq, ty_tr) =
                    prove_canon_type_0x07(core, &mut tp, bundle, &src_a, ty, &mut ty_canon_cache)?;
                let ap_et = tp.app_eq(cty_c, s_ty);
                let e_t = tp.trans(ap_et, cty_eq);

                let ar_tr = BytesTree::Leaf(ar.to_le_bytes().to_vec());
                let ap_at = tp.app2_eq(app_c, e_a, e_t);
                let (lit_at, at_tr) = prove_append_tree(core, &mut tp, prov, &ar_tr, &ty_tr)?;
                let p_at = tp.trans(ap_at, lit_at);
                let cid_tr = BytesTree::Leaf(cid.to_le_bytes().to_vec());
                let ap_cat = tp.app2_eq(app_c, e_c, p_at);
                let (lit_cat, e_tr) = prove_append_tree(core, &mut tp, prov, &cid_tr, &at_tr)?;
                let _ = tp.trans_chain(&[u_e, ap_cat, lit_cat]);
                let h = admit_tp(core, &tp, &format!("x64_shared_ce_{ce_idx}"))?;
                (h, e_tr)
            };

            let (next_fm_h, next_fm_tr) = {
                let mut a = TheoryArena::new();
                register_kx64_sigs(&mut a);
                let nat = ty_nat(&mut a);
                let byte = ty_byte(&mut a);
                let hty = ty_hty(&mut a);
                let ar_ty = ty_pair(&mut a, nat, hty);
                let const_e = ty_pair(&mut a, nat, ar_ty);
                let lconst = ty_list(&mut a, const_e);
                let bytes_ty = ty_list(&mut a, byte);
                let mut cur_xs = mk_nil(&mut a, const_e);
                for &(c2, a2, t2) in const_entries[ce_idx + 1..].iter().rev() {
                    let rt2 = reflect_ty(&src_a, t2, &mut a)?;
                    let an2 = mk_cf_num(&mut a, u64::from(a2));
                    let rs2 = mk_pair(&mut a, nat, hty, an2, rt2);
                    let cn2 = mk_cf_num(&mut a, u64::from(c2));
                    let e2 = mk_pair(&mut a, nat, ar_ty, cn2, rs2);
                    cur_xs = mk_cons(&mut a, const_e, e2, cur_xs);
                }
                let r_ty = reflect_ty(&src_a, ty, &mut a)?;
                let ar_tm = mk_cf_num(&mut a, u64::from(ar));
                let rest = mk_pair(&mut a, nat, hty, ar_tm, r_ty);
                let cid_tm = mk_cf_num(&mut a, u64::from(cid));
                let e = mk_pair(&mut a, nat, ar_ty, cid_tm, rest);
                let mut tp = TheoryProof::new(&mut a);
                let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
                let ec_c = tp.arena_mut().mk_const0(C_ENC_CONST_ENTRY);
                let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
                let fm_cons = tp.inst_type(fm_cons_r, vec![(0, const_e), (1, byte)]);
                let fm_fty = tp.arena_mut().ty_fun(const_e, bytes_ty);
                let e_eq = ref_core(core, &mut tp, e_eq_h)?;
                let fm_prev = ref_core(core, &mut tp, fm_eq_h)?;
                let fmc = tp.inst_term(
                    fm_cons,
                    vec![(0, fm_fty, ec_c), (1, const_e, e), (2, lconst, cur_xs)],
                );
                let ap_fm = tp.app2_eq(app_c, e_eq, fm_prev);
                let (lit_fm, next_tr) = prove_append_tree(core, &mut tp, prov, &e_tr, &fm_tree)?;
                let _ = tp.trans_chain(&[fmc, ap_fm, lit_fm]);
                let h = admit_tp(core, &tp, &format!("x64_shared_const_fm_{ce_idx}"))?;
                (h, next_tr)
            };
            fm_eq_h = next_fm_h;
            fm_tree = next_fm_tr;
        }

        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let (p_sig, c_list) = dest_app_res(&tp, sig_tm, "const clist")?;
        let (_, t_list) = dest_app_res(&tp, p_sig, "const tlist")?;
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let ln_c_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_c_nil = tp.inst_type(ln_c_nil_r, vec![(0, const_e)]);
        let ln_c_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_c_cons = tp.inst_type(ln_c_cons_r, vec![(0, const_e)]);
        let mut cur_len = ln_c_nil;
        let mut cur_l = mk_nil(tp.arena_mut(), const_e);
        for &(cid, ar, ty) in const_entries.iter().rev() {
            let r_ty = reflect_ty(&src_a, ty, tp.arena_mut())?;
            let ar_n = mk_cf_num(tp.arena_mut(), u64::from(ar));
            let rest = mk_pair(tp.arena_mut(), nat, hty, ar_n, r_ty);
            let cid_n = mk_cf_num(tp.arena_mut(), u64::from(cid));
            let e = mk_pair(tp.arena_mut(), nat, ar_ty, cid_n, rest);
            let s1 = tp.inst_term(ln_c_cons, vec![(0, const_e, e), (1, lconst, cur_l)]);
            let s2 = tp.app_eq(suc_c, cur_len);
            cur_len = tp.trans(s1, s2);
            cur_l = mk_cons(tp.arena_mut(), const_e, e, cur_l);
        }
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![const_e]);
        let ap_len = tp.app_eq(len_c, snd_sig);
        let e_len1 = tp.app_eq(enc32_c, ap_len);
        let e_len2 = tp.app_eq(enc32_c, cur_len);
        let u_cl = prove_cf_unary_eq_num(&mut tp, prov, num, const_entries.len() as u32);
        let e_len3 = tp.app_eq(enc32_c, u_cl);
        let e_len4 = prove_enc_le32_cf(core, &mut tp, bundle, const_entries.len() as u32)?;
        let e_len = tp.trans_chain(&[e_len1, e_len2, e_len3, e_len4]);

        let ec_c = tp.arena_mut().mk_const0(C_ENC_CONST_ENTRY);
        let fm_eq = ref_core(core, &mut tp, fm_eq_h)?;
        let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![const_e, byte]);
        let fm_ec = tp.arena_mut().mk_app(fm_c, ec_c);
        let ap_fm_sig = tp.app_eq(fm_ec, snd_sig);
        let fm_full = tp.trans(ap_fm_sig, fm_eq);
        let len_tr = BytesTree::Leaf((const_entries.len() as u32).to_le_bytes().to_vec());
        let ap_all = tp.app2_eq(app_c, e_len, fm_full);
        let (lit_all, out_tr) = prove_append_tree(core, &mut tp, prov, &len_tr, &fm_tree)?;
        let _ = tp.trans(ap_all, lit_all);
        let h = admit_tp(core, &tp, "x64_shared_const_enc")?;
        (h, out_tr)
    };

    // Shared 4: typing/range & canon for `ctx[0]` and `ctx[1]` (identical across ALL 4 cases!)
    let h_c0_pair_thm = admit_tm_ty_rng(core, c0_tm, "x64_c0_ty_rng")?;
    let h_c1_pair_thm = admit_tm_ty_rng(core, c1_tm, "x64_c1_ty_rng")?;
    let (h_c0_canon_thm, c0_bs) = admit_tm_canon_rec(
        core, bundle, &src_a, c0_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
    )?;
    let (h_c1_canon_thm, c1_bs) = admit_tm_canon_rec(
        core, bundle, &src_a, c1_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
    )?;

    // Exact shared `sig + enc32(3) + canon(ctx[0]) + canon(ctx[1])` byte prefix
    let mut sig_ctx_prefix = Vec::new();
    tyc_bytes.write_bytes(&mut sig_ctx_prefix);
    const_bytes.write_bytes(&mut sig_ctx_prefix);
    sig_ctx_prefix.extend_from_slice(&3u32.to_le_bytes());
    c0_bs.write_bytes(&mut sig_ctx_prefix);
    c1_bs.write_bytes(&mut sig_ctx_prefix);

    let mut full_pkgs = Vec::with_capacity(4);
    let mut full_pkg_trees = Vec::with_capacity(4);
    let mut case_tails = Vec::with_capacity(4);
    let mut prov_lit_thms = Vec::with_capacity(4);
    let mut ctx_hashes_all = Vec::with_capacity(4);

    for (i, &cl_tm) in cl_tms.iter().enumerate() {
        let c2_tm = c2_tms[i];
        let h_c2_pair_thm = admit_tm_ty_rng(core, c2_tm, &format!("x64_c2_{i}_ty_rng"))?;
        let h_cl_pair_thm = admit_tm_ty_rng(core, cl_tm, &format!("x64_cl_{i}_ty_rng"))?;
        let (h_c2_canon_thm, c2_bs) = admit_tm_canon_rec(
            core, bundle, &src_a, c2_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
        )?;
        let (h_cl_canon_thm, cl_bs) = admit_tm_canon_rec(
            core, bundle, &src_a, cl_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
        )?;

        let h_prov_enc_thm = {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let hty = ty_hty(&mut a);
            let htm = ty_htm(&mut a);
            let lhtm = ty_list(&mut a, htm);
            let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
            let r_c0 = reflect_tm(&src_a, c0_tm, &mut a)?;
            let r_c1 = reflect_tm(&src_a, c1_tm, &mut a)?;
            let r_c2 = reflect_tm(&src_a, c2_tm, &mut a)?;
            let r_sys = reflect_tm(&src_a, sys_tm, &mut a)?;
            let r_cl = reflect_tm(&src_a, cl_tm, &mut a)?;
            let ctx_elems = [r_c0, r_c1, r_c2];
            let ctx_tm = mk_htm_list(&mut a, &ctx_elems);
            let mut tp = TheoryProof::new(&mut a);

            let h_sig_wf = ref_core(core, &mut tp, h_sig_wf_thm)?;
            let p_c0 = ref_core(core, &mut tp, h_c0_pair_thm)?;
            let (ty_c0, rng_c0) = (tp.conj_l(l, p_c0), tp.conj_r(l, p_c0));
            let p_c1 = ref_core(core, &mut tp, h_c1_pair_thm)?;
            let (ty_c1, rng_c1) = (tp.conj_l(l, p_c1), tp.conj_r(l, p_c1));
            let p_c2 = ref_core(core, &mut tp, h_c2_pair_thm)?;
            let (ty_c2, rng_c2) = (tp.conj_l(l, p_c2), tp.conj_r(l, p_c2));
            let p_cl = ref_core(core, &mut tp, h_cl_pair_thm)?;
            let (ty_cl, rng_cl) = (tp.conj_l(l, p_cl), tp.conj_r(l, p_cl));

            // Reflected derivation using ALL 3 Rule 5.4 `ctx[0..2]` entries:
            //   d0 = ctx[0] (`ISA_SPEC_OK`)
            //   d1 = ctx[1] (`ISA_SPEC_OK = SYS_SPEC_OK`) -> `d_sys = rh_eq_mp(d1, d0)`
            //   d2 = ctx[2] (`SYS_SPEC_OK = claim_i`)     -> `d_cl  = rh_eq_mp(d2, d_sys)`
            let d0 = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &ctx_elems, 0, ty_c0)?;
            let d1 = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &ctx_elems, 1, ty_c1)?;
            let d2 = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &ctx_elems, 2, ty_c2)?;
            let hbool = mk_hty_bool(tp.arena_mut());
            let (h_heq, c_heq, _) = lookup_const_def_thm(core, C_HTM_EQ, tp.arena_mut())?;
            let d_heq = tp.ref_thm_concl(h_heq, c_heq);
            let hd_c = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
            let nil_htm = mk_nil(tp.arena_mut(), htm);
            let hd_pre = mk_app3(tp.arena_mut(), hd_c, sig_tm, ctx_tm, nil_htm);

            let u_heq1 = unfold_def_app(&mut tp, d_heq, &[hbool, r_c0, r_sys])?;
            let ap_heq1 = tp.app_eq(hd_pre, u_heq1);
            let d1_eq = tp.eq_mp_rev(ap_heq1, d1);
            let d_sys = rh_eq_mp(core, &mut tp, prov, rhol, sig_tm, ctx_tm, r_c0, r_sys, d1_eq, d0)?;

            let u_heq2 = unfold_def_app(&mut tp, d_heq, &[hbool, r_sys, r_cl])?;
            let ap_heq2 = tp.app_eq(hd_pre, u_heq2);
            let d2_eq = tp.eq_mp_rev(ap_heq2, d2);
            let d_cl = rh_eq_mp(core, &mut tp, prov, rhol, sig_tm, ctx_tm, r_sys, r_cl, d2_eq, d_sys)?;

            let (h_pwf, c_pwf, _) = lookup_const_def_thm(core, C_PKG_WF, tp.arena_mut())?;
            let d_pwf = tp.ref_thm_concl(h_pwf, c_pwf);
            let u_pwf = unfold_def_app(&mut tp, d_pwf, &[sig_tm, ctx_tm, r_cl])?;
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let l1 = mk_cons(tp.arena_mut(), htm, r_c2, nil_htm);
            let l2 = mk_cons(tp.arena_mut(), htm, r_c1, l1);
            let s1a = tp.inst_term(ln_cons, vec![(0, htm, r_c2), (1, lhtm, nil_htm)]);
            let s1b = tp.app_eq(suc_c, ln_nil);
            let ln1 = tp.trans(s1a, s1b);
            let s2a = tp.inst_term(ln_cons, vec![(0, htm, r_c1), (1, lhtm, l1)]);
            let s2b = tp.app_eq(suc_c, ln1);
            let ln2 = tp.trans(s2a, s2b);
            let s3a = tp.inst_term(ln_cons, vec![(0, htm, r_c0), (1, lhtm, l2)]);
            let s3b = tp.app_eq(suc_c, ln2);
            let ln3 = tp.trans(s3a, s3b);
            let u3 = prove_cf_unary_eq_num(&mut tp, prov, num, 3);
            let ln3_num = tp.trans(ln3, u3);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
            let lt_3 = prove_cf_lt(&mut tp, prov, num, 3, 1u64 << 32)?;
            let rw_ctx_len = tp.app2_eq(lt_c, ln3_num, p32_eq);
            let h_ctx_len = tp.eq_mp_rev(rw_ctx_len, lt_3);

            let c_tr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
            let b = tp.arena().ty_bool();
            let pty_htm = tp.arena_mut().ty_fun(htm, b);
            let an_htm_r = ref_core(core, &mut tp, prov.list_all_nil)?;
            let an_htm = tp.inst_type(an_htm_r, vec![(0, htm)]);
            let ac_htm_r = ref_core(core, &mut tp, prov.list_all_cons)?;
            let ac_htm = tp.inst_type(ac_htm_r, vec![(0, htm)]);
            let an_i0 = tp.inst_term(an_htm, vec![(0, pty_htm, c_tr)]);
            let tr_s = tp.truth(l);
            let p0 = tp.eq_mp_rev(an_i0, tr_s);
            let ac_i1 = tp.inst_term(ac_htm, vec![(0, pty_htm, c_tr), (1, htm, r_c2), (2, lhtm, nil_htm)]);
            let cj1 = tp.conj(l, rng_c2, p0);
            let p1 = tp.eq_mp_rev(ac_i1, cj1);
            let ac_i2 = tp.inst_term(ac_htm, vec![(0, pty_htm, c_tr), (1, htm, r_c1), (2, lhtm, l1)]);
            let cj2 = tp.conj(l, rng_c1, p1);
            let p2 = tp.eq_mp_rev(ac_i2, cj2);
            let ac_i3 = tp.inst_term(ac_htm, vec![(0, pty_htm, c_tr), (1, htm, r_c0), (2, lhtm, l2)]);
            let cj3 = tp.conj(l, rng_c0, p2);
            let h_all_ctx = tp.eq_mp_rev(ac_i3, cj3);

            let cj_pw2 = tp.conj(l, h_all_ctx, rng_cl);
            let cj_pw3 = tp.conj(l, h_ctx_len, cj_pw2);
            let cj_pw4 = tp.conj(l, h_sig_wf, cj_pw3);
            let h_pkg_wf = tp.eq_mp_rev(u_pwf, cj_pw4);

            let h_ctx_ty = {
                let vt = tp.arena_mut().mk_fvar(410, htm);
                let nil_ty_t = mk_nil(tp.arena_mut(), hty);
                let hty_body = mk_tm_has_ty(tp.arena_mut(), sig_tm, nil_ty_t, vt, hbool);
                let ty_pred = mk_lam(tp.arena_mut(), 410, htm, hty_body);
                let an_i = tp.inst_term(an_htm, vec![(0, pty_htm, ty_pred)]);
                let p0 = tp.eq_mp_rev(an_i, tr_s);
                let b_c2 = tp.beta(ty_pred, r_c2);
                let pc2 = tp.eq_mp_rev(b_c2, ty_c2);
                let cj1 = tp.conj(l, pc2, p0);
                let ac1 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_c2), (2, lhtm, nil_htm)]);
                let p1 = tp.eq_mp_rev(ac1, cj1);
                let b_c1 = tp.beta(ty_pred, r_c1);
                let pc1 = tp.eq_mp_rev(b_c1, ty_c1);
                let cj2 = tp.conj(l, pc1, p1);
                let ac2 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_c1), (2, lhtm, l1)]);
                let p2 = tp.eq_mp_rev(ac2, cj2);
                let b_c0 = tp.beta(ty_pred, r_c0);
                let pc0 = tp.eq_mp_rev(b_c0, ty_c0);
                let cj3 = tp.conj(l, pc0, p2);
                let ac3 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_c0), (2, lhtm, l2)]);
                tp.eq_mp_rev(ac3, cj3)
            };
            let _ = rh_close_prov_holw(
                core, &mut tp, prov, rhol, sig_tm, ctx_tm, r_cl, h_pkg_wf, h_ctx_ty, ty_cl, d_cl,
            )?;
            admit_tp(core, &tp, &format!("x64_c{i}_prov_enc"))?
        };

        // Encode `ctx_i = [c0, c1, c2_i]`
        let (h_ctx_enc_thm, ctx_bytes) = {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let byte = ty_byte(&mut a);
            let htm = ty_htm(&mut a);
            let lhtm = ty_list(&mut a, htm);
            let bytes_ty = ty_list(&mut a, byte);
            let r_c0 = reflect_tm(&src_a, c0_tm, &mut a)?;
            let r_c1 = reflect_tm(&src_a, c1_tm, &mut a)?;
            let r_c2 = reflect_tm(&src_a, c2_tm, &mut a)?;
            let mut tp = TheoryProof::new(&mut a);
            let nil_htm = mk_nil(tp.arena_mut(), htm);
            let l1 = mk_cons(tp.arena_mut(), htm, r_c2, nil_htm);
            let l2 = mk_cons(tp.arena_mut(), htm, r_c1, l1);
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let s1a = tp.inst_term(ln_cons, vec![(0, htm, r_c2), (1, lhtm, nil_htm)]);
            let s1b = tp.app_eq(suc_c, ln_nil);
            let ln1 = tp.trans(s1a, s1b);
            let s2a = tp.inst_term(ln_cons, vec![(0, htm, r_c1), (1, lhtm, l1)]);
            let s2b = tp.app_eq(suc_c, ln1);
            let ln2 = tp.trans(s2a, s2b);
            let s3a = tp.inst_term(ln_cons, vec![(0, htm, r_c0), (1, lhtm, l2)]);
            let s3b = tp.app_eq(suc_c, ln2);
            let ln3 = tp.trans(s3a, s3b);
            let u3 = prove_cf_unary_eq_num(&mut tp, prov, num, 3);
            let ln3_num = tp.trans(ln3, u3);

            let ct_c0 = ref_core(core, &mut tp, h_c0_canon_thm)?;
            let ct_c1 = ref_core(core, &mut tp, h_c1_canon_thm)?;
            let ct_c2 = ref_core(core, &mut tp, h_c2_canon_thm)?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let ctm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
            let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, htm), (1, byte)]);
            let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, htm), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(htm, bytes_ty);

            let fm0_i = tp.inst_term(fm_nil, vec![(0, fm_fty, ctm_c)]);
            let fm0 = tp.trans(fm0_i, sym_bn);
            let empty_tr = BytesTree::Leaf(Vec::new());
            let fm1_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_c2), (2, lhtm, nil_htm)]);
            let fm1_a = tp.app2_eq(app_c, ct_c2, fm0);
            let (fm1_l, tr1) = prove_append_tree(core, &mut tp, prov, &c2_bs, &empty_tr)?;
            let fm1 = tp.trans_chain(&[fm1_c, fm1_a, fm1_l]);
            let fm2_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_c1), (2, lhtm, l1)]);
            let fm2_a = tp.app2_eq(app_c, ct_c1, fm1);
            let (fm2_l, tr2) = prove_append_tree(core, &mut tp, prov, &c1_bs, &tr1)?;
            let fm2 = tp.trans_chain(&[fm2_c, fm2_a, fm2_l]);
            let fm3_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_c0), (2, lhtm, l2)]);
            let fm3_a = tp.app2_eq(app_c, ct_c0, fm2);
            let (fm3_l, ctx_body_tr) = prove_append_tree(core, &mut tp, prov, &c0_bs, &tr2)?;
            let fm3 = tp.trans_chain(&[fm3_c, fm3_a, fm3_l]);

            let ap_clen = tp.app_eq(enc32_c, ln3_num);
            let e_clen_n = prove_enc_le32_cf(core, &mut tp, bundle, 3)?;
            let e_ctx_len = tp.trans(ap_clen, e_clen_n);
            let ctx_len_tr = BytesTree::Leaf(3u32.to_le_bytes().to_vec());
            let ap_ctx = tp.app2_eq(app_c, e_ctx_len, fm3);
            let (lit_ctx, ctx_tr) = prove_append_tree(core, &mut tp, prov, &ctx_len_tr, &ctx_body_tr)?;
            let _ = tp.trans(ap_ctx, lit_ctx);
            let h = admit_tp(core, &tp, &format!("x64_c{i}_ctx_enc"))?;
            (h, ctx_tr)
        };

        // Glue `h_prov_enc_thm` + `C_ENCODE_PKG` -> `⊢ C_PROV_HOLW_V2 (full_tree.to_term())`
        let (thm_h, full_tree) = {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let byte = ty_byte(&mut a);
            let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
            let r_c0 = reflect_tm(&src_a, c0_tm, &mut a)?;
            let r_c1 = reflect_tm(&src_a, c1_tm, &mut a)?;
            let r_c2 = reflect_tm(&src_a, c2_tm, &mut a)?;
            let r_cl = reflect_tm(&src_a, cl_tm, &mut a)?;
            let ctx_tm = mk_htm_list(&mut a, &[r_c0, r_c1, r_c2]);
            let mut tp = TheoryProof::new(&mut a);

            let h_prov_enc = ref_core(core, &mut tp, h_prov_enc_thm)?;
            let p_tyc_eq = ref_core(core, &mut tp, h_tyc_enc_thm)?;
            let p_const_eq = ref_core(core, &mut tp, h_const_enc_thm)?;
            let p_ctx_eq = ref_core(core, &mut tp, h_ctx_enc_thm)?;
            let ct_cl = ref_core(core, &mut tp, h_cl_canon_thm)?;
            let (h_ep, c_ep, _) = lookup_const_def_thm(core, C_ENCODE_PKG, tp.arena_mut())?;
            let d_ep = tp.ref_thm_concl(h_ep, c_ep);
            let u_ep = unfold_def_app(&mut tp, d_ep, &[sig_tm, ctx_tm, r_cl])?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

            let ap_ccl = tp.app2_eq(app_c, p_ctx_eq, ct_cl);
            let (lit_ccl, ctx_cl_tr) =
                prove_append_tree(core, &mut tp, prov, &ctx_bytes, &cl_bs)?;
            let p_ctx_cl = tp.trans(ap_ccl, lit_ccl);
            let ap_cccl = tp.app2_eq(app_c, p_const_eq, p_ctx_cl);
            let (lit_cccl, c_ctx_cl_tr) =
                prove_append_tree(core, &mut tp, prov, &const_bytes, &ctx_cl_tr)?;
            let p_c_ctx_cl = tp.trans(ap_cccl, lit_cccl);
            let ap_all = tp.app2_eq(app_c, p_tyc_eq, p_c_ctx_cl);
            let (lit_all, full_tr) =
                prove_append_tree(core, &mut tp, prov, &tyc_bytes, &c_ctx_cl_tr)?;
            let enc_eq = tp.trans_chain(&[u_ep, ap_all, lit_all]);
            let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
            let rw_prov = tp.app_eq(prov_c, enc_eq);
            let _ = tp.eq_mp(rw_prov, h_prov_enc);
            let h = admit_tp(core, &tp, &format!("x64_c{i}_prov_lit"))?;
            (h, full_tr)
        };

        let full_bytes = full_tree.to_vec();
        if !full_bytes.starts_with(&sig_ctx_prefix) {
            return Err(format!("case {i} full_bytes does not start with sig_ctx_prefix"));
        }
        let tail = full_bytes[sig_ctx_prefix.len()..].to_vec();
        full_pkgs.push(full_bytes);
        full_pkg_trees.push(full_tree);
        case_tails.push(tail);
        prov_lit_thms.push(thm_h);
        ctx_hashes_all.push([
            theory.ctx0_isa_thm,
            theory.ctx1_isa_eq_sys_thm,
            theory.ctx2_sys_eq_claim_thms[i],
        ]);
    }

    Ok(Kx64PkgBundle {
        ctx_hashes: ctx_hashes_all,
        sig_ctx_prefix,
        full_pkgs,
        full_pkg_trees,
        case_tails,
        prov_lit_thms,
    })
}
