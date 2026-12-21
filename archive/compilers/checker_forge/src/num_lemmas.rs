//! Pure `0x07` binary-numeral arithmetic, byte/nibble decoding, and `Word32`
//! unpacking over `prov_holw_v2`'s `0x3012_xxxx` `Nat` operators (ID block
//! `0x301C_0000..=0x301C_003F`).
//!
//! Avoids unary `SUC^k(ZERO)` depth blowup (`MAX_AST_DEPTH = 1024`) so arbitrary
//! 64-bit `ChkISA` constants, PCs up to `65536`, and memory bounds up to `8 MiB`
//! have AST depth `<= 65` and `O(log n)` arithmetic proofs.
//!
//! Zero `unsafe`, zero panics.

use std::collections::HashMap;

use archive_theories::chkvm::{register_chkvm_v2_sigs, ty_word32, C_W32};
use archive_theories::logic::{
    mk_app_many, mk_c_not, mk_fst, mk_lam, mk_pair, mk_snd, ty_pair, Step, TheoryArena,
    TheoryProof,
};
use archive_theories::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat, C_NAT_SUC};
use archive_theories::prov_holw_v2::{
    mk_b8_const_app, mk_byte_lit, mk_byte_to_nat, mk_nat_add, mk_nat_div, mk_nat_le, mk_nat_lit,
    mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_sub, mk_nib_const, mk_nib_to_nat, ty_byte, ty_nib,
    ProvHolwV2Theorems, C_B8, C_BYTE_TO_NAT, C_N16, C_N64, C_NAT_ADD, C_NAT_LE, C_NAT_LT,
    C_NAT_MUL, C_NAT_SUB, C_NIB_BASE, C_NIB_TO_NAT, C_POW2_16, C_POW2_24, C_POW2_32, C_POW2_64,
    C_POW2_8,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TermKind, TypeId, TypeKind};
use holw_core::holb::hash_thm_concl;
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::proof_helpers::{
    admit_def, admit_tp, admit_unfold, dest_app_res, dest_eq_res, nat_induction_step,
};

// ============================================================================
// Dedicated ID Block (`0x301C_0000..=0x301C_003F`)
// ============================================================================

/// Binary zero-LSB digit over `prov_holw_v2::C_NAT_ADD`: `BIT0 n = n + n`.
pub const C_CF_BIT0: u32 = 0x301C_0001;
/// Binary one-LSB digit over `prov_holw_v2::C_NAT_ADD`: `BIT1 n = SUC (n + n)`.
pub const C_CF_BIT1: u32 = 0x301C_0002;

// ============================================================================
// Kernel Term Copy & DefConst Lookup Helpers (Zero RHS Duplication!)
// ============================================================================

/// Copies a `TypeId` from `src` arena into `dst` arena (preserving exact IDs).
pub fn copy_type_between(
    src: &HolArena,
    dst: &mut HolArena,
    ty: TypeId,
    cache: &mut HashMap<TypeId, TypeId>,
) -> Result<TypeId, String> {
    if let Some(&mapped) = cache.get(&ty) {
        return Ok(mapped);
    }
    let kind = src
        .types
        .get(ty)
        .map_err(|e| format!("copy_type_between: {e:?}"))?
        .clone();
    let out = match kind {
        TypeKind::Var(v) => dst.ty_var(v),
        TypeKind::App(ctor, args) => {
            let mut margs = Vec::with_capacity(args.len());
            for a in args {
                margs.push(copy_type_between(src, dst, a, cache)?);
            }
            dst.ty_app(ctor, margs)
        }
    };
    cache.insert(ty, out);
    Ok(out)
}

/// Copies a `TermId` from `src` arena into `dst` arena (preserving exact IDs).
pub fn copy_term_between(
    src: &HolArena,
    dst: &mut HolArena,
    tm: TermId,
    ty_cache: &mut HashMap<TypeId, TypeId>,
    tm_cache: &mut HashMap<TermId, TermId>,
) -> Result<TermId, String> {
    if let Some(&mapped) = tm_cache.get(&tm) {
        return Ok(mapped);
    }
    let kind = src
        .terms
        .get(tm)
        .map_err(|e| format!("copy_term_between: {e:?}"))?
        .clone();
    let out = match kind {
        TermKind::BVar(i, ty) => {
            let mty = copy_type_between(src, dst, ty, ty_cache)?;
            dst.mk_bvar(i, mty)
        }
        TermKind::FVar(id, ty) => {
            let mty = copy_type_between(src, dst, ty, ty_cache)?;
            dst.mk_fvar(id, mty)
        }
        TermKind::Const(id, args) => {
            let mut margs = Vec::with_capacity(args.len());
            for a in args {
                margs.push(copy_type_between(src, dst, a, ty_cache)?);
            }
            dst.mk_const(id, margs)
        }
        TermKind::App(f, x) => {
            let mf = copy_term_between(src, dst, f, ty_cache, tm_cache)?;
            let mx = copy_term_between(src, dst, x, ty_cache, tm_cache)?;
            dst.mk_app(mf, mx)
        }
        TermKind::Abs(dom, body) => {
            let mdom = copy_type_between(src, dst, dom, ty_cache)?;
            let mbody = copy_term_between(src, dst, body, ty_cache, tm_cache)?;
            dst.mk_abs(mdom, mbody)
        }
        _ => return Err("copy_term_between: legacy literal term forbidden in v2".to_string()),
    };
    tm_cache.insert(tm, out);
    Ok(out)
}

/// Looks up the admitted `DefConst` equation `⊢ Const(cid, ['0..'k-1]) = rhs` in `core`
/// and materializes its conclusion in `dst`, returning `(thm_hash, concl_in_dst, rhs_in_dst)`.
pub fn lookup_const_def_thm(
    core: &Core,
    cid: u32,
    dst: &mut HolArena,
) -> Result<(Hash, TermId, TermId), String> {
    let ka = core.kernel().arena();
    let sig = ka
        .const_sig(cid)
        .ok_or_else(|| format!("const 0x{cid:08x} missing from kernel"))?;
    let rhs_k = core
        .kernel()
        .const_def(cid)
        .ok_or_else(|| format!("const 0x{cid:08x} has no DefConst rhs in kernel"))?;
    let mut ty_cache = HashMap::new();
    let mut tm_cache = HashMap::new();
    let ty_dst = copy_type_between(ka, dst, sig.ty, &mut ty_cache)?;
    let rhs_dst = copy_term_between(ka, dst, rhs_k, &mut ty_cache, &mut tm_cache)?;
    let ty_args: Vec<TypeId> = (0..sig.ty_arity).map(|i| dst.ty_var(i)).collect();
    let lhs_dst = dst.mk_const(cid, ty_args);
    let concl = dst.mk_eq_typed(ty_dst, lhs_dst, rhs_dst);
    let h = hash_thm_concl(dst, concl)
        .map_err(|e| format!("hash const def 0x{cid:08x}: {e:?}"))?;
    if core.kernel().get_thm(&h).is_none() {
        return Err(format!(
            "DefConst theorem for 0x{cid:08x} not found in kernel"
        ));
    }
    Ok((h, concl, rhs_dst))
}

/// Looks up an admitted theorem `h` in `core` and materializes its exact
/// conclusion `TermId` inside `dst`.
pub fn lookup_thm_concl(core: &Core, h: Hash, dst: &mut HolArena) -> Result<TermId, String> {
    let thm = core
        .kernel()
        .get_thm(&h)
        .ok_or_else(|| "lookup_thm_concl: theorem not found in kernel".to_string())?;
    let mut ty_cache = HashMap::new();
    let mut tm_cache = HashMap::new();
    copy_term_between(
        core.kernel().arena(),
        dst,
        thm.concl,
        &mut ty_cache,
        &mut tm_cache,
    )
}

/// Admits `⊢ C v0 ... v_{k-1} = beta_n(rhs, [v0..v_{k-1}])` for a 0-arity-type
/// constant already defined in `core` via `DefConst`.
pub fn admit_unfold_kernel_const<F>(
    core: &mut Core,
    cid: u32,
    mk_arg_tys: F,
    reg_sigs: fn(&mut TheoryArena),
    label: &str,
) -> Result<Hash, String>
where
    F: FnOnce(&mut HolArena) -> Vec<TypeId>,
{
    let mut a = TheoryArena::new();
    reg_sigs(&mut a);
    let (def_h, def_concl, rhs) = lookup_const_def_thm(core, cid, &mut a)?;
    let arg_tys = mk_arg_tys(&mut a);
    let mut vars = Vec::with_capacity(arg_tys.len());
    for (i, &ty) in arg_tys.iter().enumerate() {
        vars.push(a.mk_fvar(i as u32, ty));
    }
    let mut tp = TheoryProof::new(&mut a);
    let mut step = tp.ref_thm_concl(def_h, def_concl);
    for &v in &vars {
        let rv = tp.refl(v);
        step = tp.mk_comb(step, rv);
    }
    let b = tp.beta_n(rhs, &vars);
    let _ = tp.trans(step, b);
    admit_tp(core, &tp, label)
}

// ============================================================================
// Binary Numeral Signatures & Constructors
// ============================================================================

pub fn register_cf_num_sigs(a: &mut TheoryArena) {
    register_chkvm_v2_sigs(a);
    let nat = ty_nat(a);
    let nn = a.ty_fun(nat, nat);
    a.consts
        .entry(C_CF_BIT0)
        .or_insert(ConstSig { ty_arity: 0, ty: nn });
    a.consts
        .entry(C_CF_BIT1)
        .or_insert(ConstSig { ty_arity: 0, ty: nn });
}

pub fn mk_cf_bit0(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_CF_BIT0);
    a.mk_app(c, x)
}

pub fn mk_cf_bit1(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_CF_BIT1);
    a.mk_app(c, x)
}

/// Canonical binary `TY_NAT` numeral over `C_CF_BIT0` / `C_CF_BIT1` (depth <= 65 for `u64`).
pub fn mk_cf_num(a: &mut HolArena, n: u64) -> TermId {
    if n == 0 {
        return mk_nat_zero(a);
    }
    let half = mk_cf_num(a, n >> 1);
    if (n & 1) == 0 {
        mk_cf_bit0(a, half)
    } else {
        mk_cf_bit1(a, half)
    }
}

// ============================================================================
// Exported Binary Arithmetic & Byte/Word Theorem Bundle
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfNumTheorems {
    pub bit0_def: Hash,
    pub bit0_unf: Hash,
    pub bit1_def: Hash,
    pub bit1_unf: Hash,
    pub bit0_zero: Hash,
    pub suc_zero: Hash,
    pub suc_b0: Hash,
    pub suc_b1: Hash,
    pub add_b0_b0: Hash,
    pub add_b0_b1: Hash,
    pub add_b1_b0: Hash,
    pub add_b1_b1: Hash,
    pub mul_zero_r: Hash,
    pub mul_comm: Hash,
    pub mul_distrib_r: Hash,
    pub mul_b0_l: Hash,
    pub mul_b1_l: Hash,
    pub le_from_add: Hash,
    pub lt_from_add_suc: Hash,
    pub sub_from_add: Hash,
    pub neq_sym_of_lt: Hash,
    pub nib_to_nat: [Hash; 16],
    pub byte_to_nat_b8: Hash,
    pub w32_unf: Hash,
    pub n16_eq_num: Hash,
    pub n64_eq_num: Hash,
    pub n128_eq_num: Hash,
    pub pow2_8_eq_num: Hash,
    pub pow2_16_eq_num: Hash,
    pub pow2_24_eq_num: Hash,
    pub pow2_32_eq_num: Hash,
    pub pow2_48_eq_num: Hash,
    pub pow2_64_eq_num: Hash,
    pub vm_mem_bytes_eq_num: Hash,
    pub max_chk_env_eq_num: Hash,
}

fn mk_bit0_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let vx = a.mk_fvar(0, nat);
    let sum = mk_nat_add(a, vx, vx);
    mk_lam(a, 0, nat, sum)
}

fn mk_bit1_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let vx = a.mk_fvar(0, nat);
    let sum = mk_nat_add(a, vx, vx);
    let s = mk_nat_suc(a, sum);
    mk_lam(a, 0, nat, s)
}

/// Admits the complete `0x07` binary numeral + byte/word arithmetic library.
pub fn admit_cf_num_theorems(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
) -> Result<CfNumTheorems, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let bit0_def = admit_def(core, C_CF_BIT0, 0, register_cf_num_sigs, mk_bit0_rhs)?;
    let bit0_unf = admit_unfold(
        core,
        C_CF_BIT0,
        0,
        bit0_def,
        |a| vec![ty_nat(a)],
        register_cf_num_sigs,
        mk_bit0_rhs,
    )?;
    let bit1_def = admit_def(core, C_CF_BIT1, 0, register_cf_num_sigs, mk_bit1_rhs)?;
    let bit1_unf = admit_unfold(
        core,
        C_CF_BIT1,
        0,
        bit1_def,
        |a| vec![ty_nat(a)],
        register_cf_num_sigs,
        mk_bit1_rhs,
    )?;

    // `bit0_zero`: `⊢ BIT0 0 = 0`
    let bit0_zero = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let b0_s = {
            let lhs = mk_cf_bit0(&mut a, vx);
            let rhs = mk_nat_add(&mut a, vx, vx);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let az_s = {
            let lhs = mk_nat_add(&mut a, nz, vx);
            a.mk_eq_typed(nat, lhs, vx)
        };
        let mut tp = TheoryProof::new(&mut a);
        let u = {
            let r = tp.ref_thm_concl(bit0_unf, b0_s);
            tp.inst_term(r, vec![(0, nat, nz)])
        };
        let az = {
            let r = tp.ref_thm_concl(prov.nat_add_zero, az_s);
            tp.inst_term(r, vec![(0, nat, nz)])
        };
        let _ = tp.trans(u, az);
        admit_tp(core, &tp, "cf_bit0_zero")?
    };

    // `suc_zero`: `⊢ SUC 0 = BIT1 0`
    let suc_zero = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let b1_s = {
            let lhs = mk_cf_bit1(&mut a, vx);
            let s = mk_nat_add(&mut a, vx, vx);
            let rhs = mk_nat_suc(&mut a, s);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let az_s = {
            let lhs = mk_nat_add(&mut a, nz, vx);
            a.mk_eq_typed(nat, lhs, vx)
        };
        let mut tp = TheoryProof::new(&mut a);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let u = {
            let r = tp.ref_thm_concl(bit1_unf, b1_s);
            tp.inst_term(r, vec![(0, nat, nz)])
        };
        let az = {
            let r = tp.ref_thm_concl(prov.nat_add_zero, az_s);
            tp.inst_term(r, vec![(0, nat, nz)])
        };
        let saz = tp.app_eq(suc_c, az);
        let b1_eq = tp.trans(u, saz);
        let _ = tp.sym(b1_eq);
        admit_tp(core, &tp, "cf_suc_zero")?
    };

    // `suc_b0`: `⊢ SUC (BIT0 x) = BIT1 x`
    let suc_b0 = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let b0_s = {
            let lhs = mk_cf_bit0(&mut a, vx);
            let rhs = mk_nat_add(&mut a, vx, vx);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let b1_s = {
            let lhs = mk_cf_bit1(&mut a, vx);
            let sum = mk_nat_add(&mut a, vx, vx);
            let rhs = mk_nat_suc(&mut a, sum);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let u0 = tp.ref_thm_concl(bit0_unf, b0_s);
        let u1 = tp.ref_thm_concl(bit1_unf, b1_s);
        let s_u0 = tp.app_eq(suc_c, u0);
        let u1_s = tp.sym(u1);
        let _ = tp.trans(s_u0, u1_s);
        admit_tp(core, &tp, "cf_suc_b0")?
    };

    // `suc_b1`: `⊢ SUC (BIT1 x) = BIT0 (SUC x)`
    let suc_b1 = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let sx = mk_nat_suc(&mut a, vx);
        let b0_s = {
            let lhs = mk_cf_bit0(&mut a, vx);
            let rhs = mk_nat_add(&mut a, vx, vx);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let b1_s = {
            let lhs = mk_cf_bit1(&mut a, vx);
            let sum = mk_nat_add(&mut a, vx, vx);
            let rhs = mk_nat_suc(&mut a, sum);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let asl_s = {
            let lhs = mk_nat_add(&mut a, sx, vy);
            let s0 = mk_nat_add(&mut a, vx, vy);
            let rhs = mk_nat_suc(&mut a, s0);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let asr_s = {
            let sy = mk_nat_suc(&mut a, vy);
            let lhs = mk_nat_add(&mut a, vx, sy);
            let s0 = mk_nat_add(&mut a, vx, vy);
            let rhs = mk_nat_suc(&mut a, s0);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let u1 = tp.ref_thm_concl(bit1_unf, b1_s);
        let u0 = {
            let r = tp.ref_thm_concl(bit0_unf, b0_s);
            tp.inst_term(r, vec![(0, nat, sx)])
        };
        let asl = {
            let r = tp.ref_thm_concl(prov.nat_add_suc, asl_s);
            tp.inst_term(r, vec![(0, nat, vx), (1, nat, sx)])
        };
        let asr = {
            let r = tp.ref_thm_concl(prov.nat_add_suc_r, asr_s);
            tp.inst_term(r, vec![(0, nat, vx), (1, nat, vx)])
        };
        let s_u1 = tp.app_eq(suc_c, u1);
        let s_asr = tp.app_eq(suc_c, asr);
        let rhs_eq = tp.trans_chain(&[u0, asl, s_asr]);
        let rhs_sym = tp.sym(rhs_eq);
        let _ = tp.trans(s_u1, rhs_sym);
        admit_tp(core, &tp, "cf_suc_b1")?
    };

    // Helper: `⊢ (x + x) + (y + y) = (x + y) + (x + y)`
    let double_add = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let v0 = a.mk_fvar(0, nat);
        let v1 = a.mk_fvar(1, nat);
        let v2 = a.mk_fvar(2, nat);
        let ac_s = {
            let l_tm = mk_nat_add(&mut a, v0, v1);
            let r_tm = mk_nat_add(&mut a, v1, v0);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let aa_s = {
            let a01 = mk_nat_add(&mut a, v0, v1);
            let l_tm = mk_nat_add(&mut a, a01, v2);
            let a12 = mk_nat_add(&mut a, v1, v2);
            let r_tm = mk_nat_add(&mut a, v0, a12);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let ac_r = tp.ref_thm_concl(prov.nat_add_comm, ac_s);
        let aa_r = tp.ref_thm_concl(prov.nat_add_assoc, aa_s);
        let yy = mk_nat_add(tp.arena_mut(), v1, v1);
        let xy = mk_nat_add(tp.arena_mut(), v0, v1);
        let yx = mk_nat_add(tp.arena_mut(), v1, v0);
        // (x + x) + (y + y) = x + (x + (y + y))
        let s1 = tp.inst_term(aa_r, vec![(0, nat, v0), (1, nat, v0), (2, nat, yy)]);
        // x + (y + y) = (x + y) + y
        let s2_in = {
            let t = tp.inst_term(aa_r, vec![(0, nat, v0), (1, nat, v1), (2, nat, v1)]);
            tp.sym(t)
        };
        // (x + y) + y = y + (x + y)
        let s3_in = tp.inst_term(ac_r, vec![(0, nat, xy), (1, nat, v1)]);
        // y + (x + y) = (y + x) + y
        let s4_in = {
            let t = tp.inst_term(aa_r, vec![(0, nat, v1), (1, nat, v0), (2, nat, v1)]);
            tp.sym(t)
        };
        // (y + x) + y -> (x + y) + y? No, we want x + (y + (x + y)) -> (x + y) + (x + y)!
        let _ = (s4_in, yx);
        // Simpler:
        // (x + x) + (y + y)
        //  = x + (x + (y + y))      [s1]
        //  = x + ((x + y) + y)      [s2]
        //  = x + (y + (x + y))      [s3]
        //  = (x + y) + (x + y)      [sym(assoc x y (x+y))]
        let s23 = tp.trans(s2_in, s3_in);
        let rx = tp.refl(v0);
        let s2 = tp.app2_eq(add_c, rx, s23);
        let s3 = {
            let t = tp.inst_term(aa_r, vec![(0, nat, v0), (1, nat, v1), (2, nat, xy)]);
            tp.sym(t)
        };
        let _ = tp.trans_chain(&[s1, s2, s3]);
        admit_tp(core, &tp, "cf_double_add")?
    };

    // `add_b0_b0`, `add_b0_b1`, `add_b1_b0`, `add_b1_b1`
    let prove_add_bb = |core: &mut Core, lhs_b1: bool, rhs_b1: bool, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let b0_s = {
            let l_tm = mk_cf_bit0(&mut a, vx);
            let r_tm = mk_nat_add(&mut a, vx, vx);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let b1_s = {
            let l_tm = mk_cf_bit1(&mut a, vx);
            let s = mk_nat_add(&mut a, vx, vx);
            let r_tm = mk_nat_suc(&mut a, s);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let da_s = {
            let xx = mk_nat_add(&mut a, vx, vx);
            let yy = mk_nat_add(&mut a, vy, vy);
            let xy = mk_nat_add(&mut a, vx, vy);
            let l_tm = mk_nat_add(&mut a, xx, yy);
            let r_tm = mk_nat_add(&mut a, xy, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let asl_s = {
            let sx = mk_nat_suc(&mut a, vx);
            let l_tm = mk_nat_add(&mut a, sx, vy);
            let xy = mk_nat_add(&mut a, vx, vy);
            let r_tm = mk_nat_suc(&mut a, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let asr_s = {
            let sy = mk_nat_suc(&mut a, vy);
            let l_tm = mk_nat_add(&mut a, vx, sy);
            let xy = mk_nat_add(&mut a, vx, vy);
            let r_tm = mk_nat_suc(&mut a, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let sb1_s = {
            let b1x = mk_cf_bit1(&mut a, vx);
            let l_tm = mk_nat_suc(&mut a, b1x);
            let sx = mk_nat_suc(&mut a, vx);
            let r_tm = mk_cf_bit0(&mut a, sx);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };

        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let u0_r = tp.ref_thm_concl(bit0_unf, b0_s);
        let u1_r = tp.ref_thm_concl(bit1_unf, b1_s);
        let da = tp.ref_thm_concl(double_add, da_s);
        let asl_r = tp.ref_thm_concl(prov.nat_add_suc, asl_s);
        let asr_r = tp.ref_thm_concl(prov.nat_add_suc_r, asr_s);
        let sb1_r = tp.ref_thm_concl(suc_b1, sb1_s);

        let xx = mk_nat_add(tp.arena_mut(), vx, vx);
        let yy = mk_nat_add(tp.arena_mut(), vy, vy);
        let xy = mk_nat_add(tp.arena_mut(), vx, vy);
        let ul = if lhs_b1 {
            tp.inst_term(u1_r, vec![(0, nat, vx)])
        } else {
            tp.inst_term(u0_r, vec![(0, nat, vx)])
        };
        let ur = if rhs_b1 {
            tp.inst_term(u1_r, vec![(0, nat, vy)])
        } else {
            tp.inst_term(u0_r, vec![(0, nat, vy)])
        };
        let e1 = tp.app2_eq(add_c, ul, ur);
        match (lhs_b1, rhs_b1) {
            (false, false) => {
                let u_res = tp.inst_term(u0_r, vec![(0, nat, xy)]);
                let u_res_s = tp.sym(u_res);
                let _ = tp.trans_chain(&[e1, da, u_res_s]);
            }
            (false, true) => {
                let e2 = tp.inst_term(asr_r, vec![(0, nat, xx), (1, nat, yy)]);
                let e3 = tp.app_eq(suc_c, da);
                let u_res = tp.inst_term(u1_r, vec![(0, nat, xy)]);
                let u_res_s = tp.sym(u_res);
                let _ = tp.trans_chain(&[e1, e2, e3, u_res_s]);
            }
            (true, false) => {
                let e2 = tp.inst_term(asl_r, vec![(0, nat, xx), (1, nat, yy)]);
                let e3 = tp.app_eq(suc_c, da);
                let u_res = tp.inst_term(u1_r, vec![(0, nat, xy)]);
                let u_res_s = tp.sym(u_res);
                let _ = tp.trans_chain(&[e1, e2, e3, u_res_s]);
            }
            (true, true) => {
                let syy = mk_nat_suc(tp.arena_mut(), yy);
                let e2 = tp.inst_term(asl_r, vec![(0, nat, xx), (1, nat, syy)]);
                let e3_in = tp.inst_term(asr_r, vec![(0, nat, xx), (1, nat, yy)]);
                let e3 = tp.app_eq(suc_c, e3_in);
                let e4_in = tp.app_eq(suc_c, da);
                let e4 = tp.app_eq(suc_c, e4_in);
                let u1_xy = tp.inst_term(u1_r, vec![(0, nat, xy)]);
                let u1_xy_s = tp.sym(u1_xy);
                let e5 = tp.app_eq(suc_c, u1_xy_s);
                let e6 = tp.inst_term(sb1_r, vec![(0, nat, xy)]);
                let _ = tp.trans_chain(&[e1, e2, e3, e4, e5, e6]);
            }
        }
        admit_tp(core, &tp, label)
    };

    let add_b0_b0 = prove_add_bb(core, false, false, "cf_add_b0_b0")?;
    let add_b0_b1 = prove_add_bb(core, false, true, "cf_add_b0_b1")?;
    let add_b1_b0 = prove_add_bb(core, true, false, "cf_add_b1_b0")?;
    let add_b1_b1 = prove_add_bb(core, true, true, "cf_add_b1_b1")?;

    // `mul_zero_r`: `⊢ x * 0 = 0`
    let mul_zero_r = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let vm = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let mz_s = {
            let l_tm = mk_nat_mul(&mut a, nz, vn);
            a.mk_eq_typed(nat, l_tm, nz)
        };
        let ms_s = {
            let sn = mk_nat_suc(&mut a, vn);
            let l_tm = mk_nat_mul(&mut a, sn, vm);
            let nm = mk_nat_mul(&mut a, vn, vm);
            let r_tm = mk_nat_add(&mut a, vm, nm);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let az_s = {
            let l_tm = mk_nat_add(&mut a, nz, vn);
            a.mk_eq_typed(nat, l_tm, vn)
        };
        let pred_body = {
            let l_tm = mk_nat_mul(&mut a, vn, nz);
            a.mk_eq_typed(nat, l_tm, nz)
        };
        let pred = mk_lam(&mut a, 0, nat, pred_body);
        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mz = {
            let r = tp.ref_thm_concl(prov.nat_mul_zero, mz_s);
            tp.inst_term(r, vec![(0, nat, nz)])
        };
        let ms_r = tp.ref_thm_concl(prov.nat_mul_suc, ms_s);
        let az_r = tp.ref_thm_concl(prov.nat_add_zero, az_s);
        let pz = {
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, mz)
        };
        let p_n = tp.arena_mut().mk_app(pred, vn);
        let a_pn = tp.assume(p_n);
        let bn = tp.beta(pred, vn);
        let ih = tp.eq_mp(bn, a_pn);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let s1 = tp.inst_term(ms_r, vec![(0, nat, vn), (1, nat, nz)]);
        let r0 = tp.refl(nz);
        let s2 = tp.app2_eq(add_c, r0, ih);
        let s3 = tp.inst_term(az_r, vec![(0, nat, nz)]);
        let eq_sn = tp.trans_chain(&[s1, s2, s3]);
        let bsn = tp.beta(pred, sn);
        let p_sn = tp.eq_mp_rev(bsn, eq_sn);
        let imp = tp.disch(l, p_n, p_sn);
        let all_st = tp.forall_intro(l, 0, nat, imp);
        let all_n = nat_induction_step(&mut tp, nl, pred, pz, all_st);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "cf_mul_zero_r")?
    };

    // `mul_distrib_r`: `⊢ (x + y) * z = x * z + y * z`
    let mul_distrib_r = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vz = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let az_s = {
            let l_tm = mk_nat_add(&mut a, nz, vx);
            a.mk_eq_typed(nat, l_tm, vx)
        };
        let as_s = {
            let sx = mk_nat_suc(&mut a, vx);
            let l_tm = mk_nat_add(&mut a, sx, vy);
            let xy = mk_nat_add(&mut a, vx, vy);
            let r_tm = mk_nat_suc(&mut a, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let aa_s = {
            let a01 = mk_nat_add(&mut a, vx, vy);
            let l_tm = mk_nat_add(&mut a, a01, vz);
            let a12 = mk_nat_add(&mut a, vy, vz);
            let r_tm = mk_nat_add(&mut a, vx, a12);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mz_s = {
            let l_tm = mk_nat_mul(&mut a, nz, vx);
            a.mk_eq_typed(nat, l_tm, nz)
        };
        let ms_s = {
            let sx = mk_nat_suc(&mut a, vx);
            let l_tm = mk_nat_mul(&mut a, sx, vy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_add(&mut a, vy, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let pred_body = {
            let xy = mk_nat_add(&mut a, vx, vy);
            let l_tm = mk_nat_mul(&mut a, xy, vz);
            let xz = mk_nat_mul(&mut a, vx, vz);
            let yz = mk_nat_mul(&mut a, vy, vz);
            let r_tm = mk_nat_add(&mut a, xz, yz);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let pred = mk_lam(&mut a, 0, nat, pred_body);

        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let az_r = tp.ref_thm_concl(prov.nat_add_zero, az_s);
        let as_r = tp.ref_thm_concl(prov.nat_add_suc, as_s);
        let aa_r = tp.ref_thm_concl(prov.nat_add_assoc, aa_s);
        let mz_r = tp.ref_thm_concl(prov.nat_mul_zero, mz_s);
        let ms_r = tp.ref_thm_concl(prov.nat_mul_suc, ms_s);

        let yz = mk_nat_mul(tp.arena_mut(), vy, vz);
        let xz = mk_nat_mul(tp.arena_mut(), vx, vz);
        let xy = mk_nat_add(tp.arena_mut(), vx, vy);

        // Base x = 0
        let pz = {
            let az_y = tp.inst_term(az_r, vec![(0, nat, vy)]);
            let r_z = tp.refl(vz);
            let lhs = tp.app2_eq(mul_c, az_y, r_z);
            let mz_z = tp.inst_term(mz_r, vec![(0, nat, vz)]);
            let r_yz = tp.refl(yz);
            let r1 = tp.app2_eq(add_c, mz_z, r_yz);
            let r2 = tp.inst_term(az_r, vec![(0, nat, yz)]);
            let rhs = tp.trans(r1, r2);
            let rhs_s = tp.sym(rhs);
            let eq = tp.trans(lhs, rhs_s);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, eq)
        };

        // Step x -> SUC x
        let p_x = tp.arena_mut().mk_app(pred, vx);
        let a_px = tp.assume(p_x);
        let bx = tp.beta(pred, vx);
        let ih = tp.eq_mp(bx, a_px);
        let sx = mk_nat_suc(tp.arena_mut(), vx);
        let r_z = tp.refl(vz);
        let as_xy = tp.inst_term(as_r, vec![(0, nat, vx), (1, nat, vy)]);
        let l1 = tp.app2_eq(mul_c, as_xy, r_z);
        let l2 = tp.inst_term(ms_r, vec![(0, nat, xy), (1, nat, vz)]);
        let l3 = tp.app2_eq(add_c, r_z, ih);
        let l4 = {
            let t = tp.inst_term(aa_r, vec![(0, nat, vz), (1, nat, xz), (2, nat, yz)]);
            tp.sym(t)
        };
        let ms_xz = tp.inst_term(ms_r, vec![(0, nat, vx), (1, nat, vz)]);
        let ms_xz_s = tp.sym(ms_xz);
        let r_yz = tp.refl(yz);
        let l5 = tp.app2_eq(add_c, ms_xz_s, r_yz);
        let eq_sx = tp.trans_chain(&[l1, l2, l3, l4, l5]);
        let bsx = tp.beta(pred, sx);
        let p_sx = tp.eq_mp_rev(bsx, eq_sx);
        let imp = tp.disch(l, p_x, p_sx);
        let all_st = tp.forall_intro(l, 0, nat, imp);
        let all_x = nat_induction_step(&mut tp, nl, pred, pz, all_st);
        let _ = tp.forall_elim(l, all_x, vx);
        admit_tp(core, &tp, "cf_mul_distrib_r")?
    };

    // `mul_suc_r`: `⊢ x * SUC y = x + x * y` -> then `mul_comm`: `⊢ x * y = y * x`
    let mul_suc_r = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vz = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let sy = mk_nat_suc(&mut a, vy);
        let az_s = {
            let l_tm = mk_nat_add(&mut a, nz, vx);
            a.mk_eq_typed(nat, l_tm, vx)
        };
        let as_s = {
            let sx = mk_nat_suc(&mut a, vx);
            let l_tm = mk_nat_add(&mut a, sx, vy);
            let xy = mk_nat_add(&mut a, vx, vy);
            let r_tm = mk_nat_suc(&mut a, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let ac_s = {
            let l_tm = mk_nat_add(&mut a, vx, vy);
            let r_tm = mk_nat_add(&mut a, vy, vx);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let aa_s = {
            let a01 = mk_nat_add(&mut a, vx, vy);
            let l_tm = mk_nat_add(&mut a, a01, vz);
            let a12 = mk_nat_add(&mut a, vy, vz);
            let r_tm = mk_nat_add(&mut a, vx, a12);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mz_s = {
            let l_tm = mk_nat_mul(&mut a, nz, vx);
            a.mk_eq_typed(nat, l_tm, nz)
        };
        let ms_s = {
            let sx = mk_nat_suc(&mut a, vx);
            let l_tm = mk_nat_mul(&mut a, sx, vy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_add(&mut a, vy, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let pred_body = {
            let l_tm = mk_nat_mul(&mut a, vx, sy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_add(&mut a, vx, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let pred = mk_lam(&mut a, 0, nat, pred_body);

        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let az_r = tp.ref_thm_concl(prov.nat_add_zero, az_s);
        let as_r = tp.ref_thm_concl(prov.nat_add_suc, as_s);
        let ac_r = tp.ref_thm_concl(prov.nat_add_comm, ac_s);
        let aa_r = tp.ref_thm_concl(prov.nat_add_assoc, aa_s);
        let mz_r = tp.ref_thm_concl(prov.nat_mul_zero, mz_s);
        let ms_r = tp.ref_thm_concl(prov.nat_mul_suc, ms_s);

        let pz = {
            let l0 = tp.inst_term(mz_r, vec![(0, nat, sy)]);
            let r0 = tp.inst_term(mz_r, vec![(0, nat, vy)]);
            let rz = tp.refl(nz);
            let r1 = tp.app2_eq(add_c, rz, r0);
            let r2 = tp.inst_term(az_r, vec![(0, nat, nz)]);
            let r_eq = tp.trans(r1, r2);
            let r_sym = tp.sym(r_eq);
            let eq = tp.trans(l0, r_sym);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, eq)
        };

        let p_x = tp.arena_mut().mk_app(pred, vx);
        let a_px = tp.assume(p_x);
        let bx = tp.beta(pred, vx);
        let ih = tp.eq_mp(bx, a_px);
        let sx = mk_nat_suc(tp.arena_mut(), vx);
        let xy = mk_nat_mul(tp.arena_mut(), vx, vy);
        let x_xy = mk_nat_add(tp.arena_mut(), vx, xy);
        let y_xy = mk_nat_add(tp.arena_mut(), vy, xy);
        // SUC x * SUC y = SUC y + x * SUC y = SUC y + (x + x * y) = SUC (y + (x + x * y))
        //   = SUC ((y + x) + x * y) = SUC ((x + y) + x * y) = SUC (x + (y + x * y))
        //   = SUC x + (y + x * y) = SUC x + SUC x * y
        let e1 = tp.inst_term(ms_r, vec![(0, nat, vx), (1, nat, sy)]);
        let r_sy = tp.refl(sy);
        let e2 = tp.app2_eq(add_c, r_sy, ih);
        let e3 = tp.inst_term(as_r, vec![(0, nat, vy), (1, nat, x_xy)]);
        let a1 = {
            let t = tp.inst_term(aa_r, vec![(0, nat, vy), (1, nat, vx), (2, nat, xy)]);
            tp.sym(t)
        };
        let c_yx = tp.inst_term(ac_r, vec![(0, nat, vy), (1, nat, vx)]);
        let r_xy = tp.refl(xy);
        let a2 = tp.app2_eq(add_c, c_yx, r_xy);
        let a3 = tp.inst_term(aa_r, vec![(0, nat, vx), (1, nat, vy), (2, nat, xy)]);
        let inner = tp.trans_chain(&[a1, a2, a3]);
        let e4 = tp.app_eq(suc_c, inner);
        let e5 = {
            let t = tp.inst_term(as_r, vec![(0, nat, vx), (1, nat, y_xy)]);
            tp.sym(t)
        };
        let ms_xy = tp.inst_term(ms_r, vec![(0, nat, vx), (1, nat, vy)]);
        let ms_xy_s = tp.sym(ms_xy);
        let r_sx = tp.refl(sx);
        let e6 = tp.app2_eq(add_c, r_sx, ms_xy_s);
        let eq_sx = tp.trans_chain(&[e1, e2, e3, e4, e5, e6]);
        let bsx = tp.beta(pred, sx);
        let p_sx = tp.eq_mp_rev(bsx, eq_sx);
        let imp = tp.disch(l, p_x, p_sx);
        let all_st = tp.forall_intro(l, 0, nat, imp);
        let all_x = nat_induction_step(&mut tp, nl, pred, pz, all_st);
        let _ = tp.forall_elim(l, all_x, vx);
        admit_tp(core, &tp, "cf_mul_suc_r")?
    };

    let mul_comm = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let mzl_s = {
            let l_tm = mk_nat_mul(&mut a, nz, vx);
            a.mk_eq_typed(nat, l_tm, nz)
        };
        let mzr_s = {
            let l_tm = mk_nat_mul(&mut a, vx, nz);
            a.mk_eq_typed(nat, l_tm, nz)
        };
        let msl_s = {
            let sx = mk_nat_suc(&mut a, vx);
            let l_tm = mk_nat_mul(&mut a, sx, vy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_add(&mut a, vy, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let msr_s = {
            let sy = mk_nat_suc(&mut a, vy);
            let l_tm = mk_nat_mul(&mut a, vx, sy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_add(&mut a, vx, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let pred_body = {
            let l_tm = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_mul(&mut a, vy, vx);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let pred = mk_lam(&mut a, 0, nat, pred_body);

        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mzl_r = tp.ref_thm_concl(prov.nat_mul_zero, mzl_s);
        let mzr_r = tp.ref_thm_concl(mul_zero_r, mzr_s);
        let msl_r = tp.ref_thm_concl(prov.nat_mul_suc, msl_s);
        let msr_r = tp.ref_thm_concl(mul_suc_r, msr_s);

        let pz = {
            let l0 = tp.inst_term(mzl_r, vec![(0, nat, vy)]);
            let r0 = tp.inst_term(mzr_r, vec![(0, nat, vy)]);
            let r0_s = tp.sym(r0);
            let eq = tp.trans(l0, r0_s);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, eq)
        };
        let p_x = tp.arena_mut().mk_app(pred, vx);
        let a_px = tp.assume(p_x);
        let bx = tp.beta(pred, vx);
        let ih = tp.eq_mp(bx, a_px);
        let sx = mk_nat_suc(tp.arena_mut(), vx);
        let l1 = tp.inst_term(msl_r, vec![(0, nat, vx), (1, nat, vy)]);
        let r_y = tp.refl(vy);
        let l2 = tp.app2_eq(add_c, r_y, ih);
        let r1 = tp.inst_term(msr_r, vec![(0, nat, vy), (1, nat, vx)]);
        let r1_s = tp.sym(r1);
        let eq_sx = tp.trans_chain(&[l1, l2, r1_s]);
        let bsx = tp.beta(pred, sx);
        let p_sx = tp.eq_mp_rev(bsx, eq_sx);
        let imp = tp.disch(l, p_x, p_sx);
        let all_st = tp.forall_intro(l, 0, nat, imp);
        let all_x = nat_induction_step(&mut tp, nl, pred, pz, all_st);
        let _ = tp.forall_elim(l, all_x, vx);
        admit_tp(core, &tp, "cf_mul_comm")?
    };

    // `mul_b0_l`: `⊢ BIT0 x * y = BIT0 (x * y)`
    let mul_b0_l = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vz = a.mk_fvar(2, nat);
        let b0_s = {
            let l_tm = mk_cf_bit0(&mut a, vx);
            let r_tm = mk_nat_add(&mut a, vx, vx);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let dr_s = {
            let xy = mk_nat_add(&mut a, vx, vy);
            let l_tm = mk_nat_mul(&mut a, xy, vz);
            let xz = mk_nat_mul(&mut a, vx, vz);
            let yz = mk_nat_mul(&mut a, vy, vz);
            let r_tm = mk_nat_add(&mut a, xz, yz);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mut tp = TheoryProof::new(&mut a);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let u0_r = tp.ref_thm_concl(bit0_unf, b0_s);
        let dr_r = tp.ref_thm_concl(mul_distrib_r, dr_s);
        let xy = mk_nat_mul(tp.arena_mut(), vx, vy);
        let r_y = tp.refl(vy);
        let e1 = tp.app2_eq(mul_c, u0_r, r_y);
        let e2 = tp.inst_term(dr_r, vec![(0, nat, vx), (1, nat, vx), (2, nat, vy)]);
        let e3 = {
            let t = tp.inst_term(u0_r, vec![(0, nat, xy)]);
            tp.sym(t)
        };
        let _ = tp.trans_chain(&[e1, e2, e3]);
        admit_tp(core, &tp, "cf_mul_b0_l")?
    };

    // `mul_b1_l`: `⊢ BIT1 x * y = y + BIT0 (x * y)`
    let mul_b1_l = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let sb0_s = {
            let b0x = mk_cf_bit0(&mut a, vx);
            let l_tm = mk_nat_suc(&mut a, b0x);
            let r_tm = mk_cf_bit1(&mut a, vx);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let ms_s = {
            let sx = mk_nat_suc(&mut a, vx);
            let l_tm = mk_nat_mul(&mut a, sx, vy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_add(&mut a, vy, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mb0_s = {
            let b0x = mk_cf_bit0(&mut a, vx);
            let l_tm = mk_nat_mul(&mut a, b0x, vy);
            let xy = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_cf_bit0(&mut a, xy);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let sb0 = tp.ref_thm_concl(suc_b0, sb0_s);
        let sb0_s_st = tp.sym(sb0);
        let b0x = mk_cf_bit0(tp.arena_mut(), vx);
        let r_y = tp.refl(vy);
        let e1 = tp.app2_eq(mul_c, sb0_s_st, r_y);
        let ms_r = tp.ref_thm_concl(prov.nat_mul_suc, ms_s);
        let e2 = tp.inst_term(ms_r, vec![(0, nat, b0x), (1, nat, vy)]);
        let mb0 = tp.ref_thm_concl(mul_b0_l, mb0_s);
        let e3 = tp.app2_eq(add_c, r_y, mb0);
        let _ = tp.trans_chain(&[e1, e2, e3]);
        admit_tp(core, &tp, "cf_mul_b1_l")?
    };

    // `le_from_add`: `⊢ x + d = y ==> x <= y`
    let le_from_add = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vd = a.mk_fvar(1, nat);
        let vy = a.mk_fvar(2, nat);
        let lr_s = mk_nat_le(&mut a, vx, vx);
        let lar_s = {
            let h = mk_nat_le(&mut a, vx, vy);
            let sum = mk_nat_add(&mut a, vy, vd);
            let c = mk_nat_le(&mut a, vx, sum);
            mk_c_imp(&mut a, h, c)
        };
        let hyp = {
            let sum = mk_nat_add(&mut a, vx, vd);
            a.mk_eq_typed(nat, sum, vy)
        };
        let mut tp = TheoryProof::new(&mut a);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let lr = tp.ref_thm_concl(prov.nat_le_refl, lr_s);
        let lar_r = {
            // nat_le_add_r uses vars (0, 1, 2): `v0 <= v1 ==> v0 <= v1 + v2`
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let v2 = tp.arena_mut().mk_fvar(2, nat);
            let h = mk_nat_le(tp.arena_mut(), v0, v1);
            let sum = mk_nat_add(tp.arena_mut(), v1, v2);
            let c = mk_nat_le(tp.arena_mut(), v0, sum);
            let s = mk_c_imp(tp.arena_mut(), h, c);
            tp.ref_thm_concl(prov.nat_le_add_r, s)
        };
        let _ = lar_s;
        let lar_i = tp.inst_term(lar_r, vec![(0, nat, vx), (1, nat, vx), (2, nat, vd)]);
        let x_le_xd = tp.mp(l, lar_i, lr);
        let a_hyp = tp.assume(hyp);
        let rx = tp.refl(vx);
        let rw = tp.app2_eq(le_c, rx, a_hyp);
        let x_le_y = tp.eq_mp(rw, x_le_xd);
        let _ = tp.disch(l, hyp, x_le_y);
        admit_tp(core, &tp, "cf_le_from_add")?
    };

    // `lt_from_add_suc`: `⊢ x + SUC d = y ==> x < y`
    let lt_from_add_suc = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vd = a.mk_fvar(1, nat);
        let vy = a.mk_fvar(2, nat);
        let lfa_s = {
            let sum = mk_nat_add(&mut a, vx, vd);
            let h = a.mk_eq_typed(nat, sum, vy);
            let c = mk_nat_le(&mut a, vx, vy);
            mk_c_imp(&mut a, h, c)
        };
        let asr_s = {
            let sd = mk_nat_suc(&mut a, vd);
            let l_tm = mk_nat_add(&mut a, vx, sd);
            let xd = mk_nat_add(&mut a, vx, vd);
            let r_tm = mk_nat_suc(&mut a, xd);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let lsi_s = {
            let sy = mk_nat_suc(&mut a, vd);
            let l_tm = mk_nat_lt(&mut a, vx, sy);
            let r_tm = mk_nat_le(&mut a, vx, vd);
            a.mk_eq_typed(b, l_tm, r_tm)
        };
        let hyp = {
            let sd = mk_nat_suc(&mut a, vd);
            let sum = mk_nat_add(&mut a, vx, sd);
            a.mk_eq_typed(nat, sum, vy)
        };
        let mut tp = TheoryProof::new(&mut a);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let lfa_r = tp.ref_thm_concl(le_from_add, lfa_s);
        let asr_r = tp.ref_thm_concl(prov.nat_add_suc_r, asr_s);
        let lsi_r = tp.ref_thm_concl(prov.nat_lt_suc_iff, lsi_s);
        let xd = mk_nat_add(tp.arena_mut(), vx, vd);
        let r_xd = tp.refl(xd);
        let lfa_i = tp.inst_term(lfa_r, vec![(0, nat, vx), (1, nat, vd), (2, nat, xd)]);
        let x_le_xd = tp.mp(l, lfa_i, r_xd);
        let lsi_i = tp.inst_term(lsi_r, vec![(0, nat, vx), (1, nat, xd)]);
        let x_lt_sxd = tp.eq_mp_rev(lsi_i, x_le_xd);
        let a_hyp = tp.assume(hyp);
        let asr_s_st = tp.sym(asr_r);
        let eq_y = tp.trans(asr_s_st, a_hyp);
        let rx = tp.refl(vx);
        let rw = tp.app2_eq(lt_c, rx, eq_y);
        let x_lt_y = tp.eq_mp(rw, x_lt_sxd);
        let _ = tp.disch(l, hyp, x_lt_y);
        admit_tp(core, &tp, "cf_lt_from_add_suc")?
    };

    // `sub_from_add`: `⊢ y + d = x ==> x - y = d`
    let sub_from_add = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vd = a.mk_fvar(2, nat);
        let sac_s = {
            let sum = mk_nat_add(&mut a, vx, vy);
            let l_tm = mk_nat_sub(&mut a, sum, vx);
            a.mk_eq_typed(nat, l_tm, vy)
        };
        let hyp = {
            let sum = mk_nat_add(&mut a, vy, vd);
            a.mk_eq_typed(nat, sum, vx)
        };
        let mut tp = TheoryProof::new(&mut a);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let sac_r = tp.ref_thm_concl(prov.nat_sub_add_cancel, sac_s);
        let a_hyp = tp.assume(hyp);
        let eq_x_s = tp.sym(a_hyp);
        let ry = tp.refl(vy);
        let s1 = tp.app2_eq(sub_c, eq_x_s, ry);
        let sac_i = tp.inst_term(sac_r, vec![(0, nat, vy), (1, nat, vd)]);
        let res = tp.trans(s1, sac_i);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "cf_sub_from_add")?
    };

    // `neq_sym_of_lt`: `⊢ x < y ==> ~(y = x)`
    let neq_sym_of_lt = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let lne_s = {
            let h = mk_nat_lt(&mut a, vx, vy);
            let eq = a.mk_eq_typed(nat, vx, vy);
            let neq = mk_c_not(&mut a, eq);
            mk_c_imp(&mut a, h, neq)
        };
        let h_lt = mk_nat_lt(&mut a, vx, vy);
        let h_eq = a.mk_eq_typed(nat, vy, vx);
        let mut tp = TheoryProof::new(&mut a);
        let lne = tp.ref_thm_concl(prov.nat_lt_not_eq, lne_s);
        let a_lt = tp.assume(h_lt);
        let neq_xy = tp.mp(l, lne, a_lt);
        let a_eq = tp.assume(h_eq);
        let eq_xy = tp.sym(a_eq);
        let fls = tp.not_elim(l, neq_xy, eq_xy);
        let neq_yx = tp.not_intro(l, h_eq, fls);
        let _ = tp.disch(l, h_lt, neq_yx);
        admit_tp(core, &tp, "cf_neq_sym_of_lt")?
    };

    // Unfold `C_W32`, `C_B8`, `C_NIB_TO_NAT`, `C_BYTE_TO_NAT`, and prove `nib_to_nat[0..16]`!
    let w32_unf = admit_unfold_kernel_const(
        core,
        C_W32,
        |a| vec![ty_nib(a); 8],
        register_cf_num_sigs,
        "cf_w32_unf",
    )?;
    let b8_unf = admit_unfold_kernel_const(
        core,
        C_B8,
        |a| vec![ty_nib(a); 2],
        register_cf_num_sigs,
        "cf_b8_unf",
    )?;
    let nib_to_nat_unf = admit_unfold_kernel_const(
        core,
        C_NIB_TO_NAT,
        |a| vec![ty_nib(a)],
        register_cf_num_sigs,
        "cf_nib_to_nat_unf",
    )?;
    let byte_to_nat_unf = admit_unfold_kernel_const(
        core,
        C_BYTE_TO_NAT,
        |a| vec![ty_byte(a)],
        register_cf_num_sigs,
        "cf_byte_to_nat_unf",
    )?;

    // Build a partial CfNumTheorems-like helper for arithmetic inside bootstrap
    let boot = CfNumBoot {
        prov: prov.clone(),
        bit0_zero,
        suc_zero,
        suc_b0,
        suc_b1,
        add_b0_b0,
        add_b0_b1,
        add_b1_b0,
        add_b1_b1,
        mul_zero_r,
        mul_b0_l,
        mul_b1_l,
    };

    // Prove `n16_eq_num` (`C_N16 = num 16`), `n64`, `n128`, `pow2_8..64`, `vm_mem_bytes`, `max_chk_env`
    let prove_const_num = |core: &mut Core,
                           cid: u32,
                           val: u64,
                           eval_rhs: &dyn Fn(&mut TheoryProof<'_>, &CfNumBoot) -> Result<Step, String>,
                           label: &str|
     -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let (dh, dconcl, _rhs) = lookup_const_def_thm(core, cid, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let d = tp.ref_thm_concl(dh, dconcl);
        let rhs_eq = eval_rhs(&mut tp, &boot)?;
        let res = tp.trans(d, rhs_eq);
        let expected_rhs = mk_cf_num(tp.arena_mut(), val);
        let (_, _, actual_rhs) = dest_eq_res(&tp, res.concl, label)?;
        if actual_rhs != expected_rhs {
            return Err(format!("{label}: rhs mismatch for val {val}"));
        }
        admit_tp(core, &tp, label)
    };

    let n8_eq_num = prove_const_num(
        core,
        archive_theories::prov_holw_v2::C_N8,
        8,
        &|tp, b| Ok(b.prove_unary_eq_num(tp, 8)),
        "cf_n8_eq_num",
    )?;
    let n16_eq_num = prove_const_num(
        core,
        C_N16,
        16,
        &|tp, b| {
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let n8 = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_N8);
            let n8_s = {
                let nat = ty_nat(tp.arena_mut());
                let r = mk_cf_num(tp.arena_mut(), 8);
                tp.arena_mut().mk_eq_typed(nat, n8, r)
            };
            let e8 = tp.ref_thm_concl(n8_eq_num, n8_s);
            let s1 = tp.app2_eq(add_c, e8, e8);
            let s2 = b.prove_add(tp, 8, 8);
            Ok(tp.trans(s1, s2))
        },
        "cf_n16_eq_num",
    )?;
    let pow2_8_eq_num = prove_const_num(
        core,
        C_POW2_8,
        256,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c16 = tp.arena_mut().mk_const0(C_N16);
            let s16 = {
                let nat = ty_nat(tp.arena_mut());
                let r = mk_cf_num(tp.arena_mut(), 16);
                tp.arena_mut().mk_eq_typed(nat, c16, r)
            };
            let e16 = tp.ref_thm_concl(n16_eq_num, s16);
            let s1 = tp.app2_eq(mul_c, e16, e16);
            let s2 = b.prove_mul(tp, 16, 16);
            Ok(tp.trans(s1, s2))
        },
        "cf_pow2_8_eq_num",
    )?;
    let n4_eq_num = prove_const_num(
        core,
        archive_theories::prov_holw_v2::C_N4,
        4,
        &|tp, b| Ok(b.prove_unary_eq_num(tp, 4)),
        "cf_n4_eq_num",
    )?;
    let n64_eq_num = prove_const_num(
        core,
        C_N64,
        64,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c4 = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_N4);
            let c16 = tp.arena_mut().mk_const0(C_N16);
            let nat = ty_nat(tp.arena_mut());
            let r4 = mk_cf_num(tp.arena_mut(), 4);
            let r16 = mk_cf_num(tp.arena_mut(), 16);
            let s4 = tp.arena_mut().mk_eq_typed(nat, c4, r4);
            let s16 = tp.arena_mut().mk_eq_typed(nat, c16, r16);
            let e4 = tp.ref_thm_concl(n4_eq_num, s4);
            let e16 = tp.ref_thm_concl(n16_eq_num, s16);
            let s1 = tp.app2_eq(mul_c, e4, e16);
            let s2 = b.prove_mul(tp, 4, 16);
            Ok(tp.trans(s1, s2))
        },
        "cf_n64_eq_num",
    )?;
    let n128_eq_num = prove_const_num(
        core,
        archive_theories::chkvm::C_N128,
        128,
        &|tp, b| {
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let c64 = tp.arena_mut().mk_const0(C_N64);
            let s64 = {
                let nat = ty_nat(tp.arena_mut());
                let r = mk_cf_num(tp.arena_mut(), 64);
                tp.arena_mut().mk_eq_typed(nat, c64, r)
            };
            let e64 = tp.ref_thm_concl(n64_eq_num, s64);
            let s1 = tp.app2_eq(add_c, e64, e64);
            let s2 = b.prove_add(tp, 64, 64);
            Ok(tp.trans(s1, s2))
        },
        "cf_n128_eq_num",
    )?;
    let pow2_16_eq_num = prove_const_num(
        core,
        C_POW2_16,
        65_536,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c = tp.arena_mut().mk_const0(C_POW2_8);
            let sc = {
                let nat = ty_nat(tp.arena_mut());
                let r = mk_cf_num(tp.arena_mut(), 256);
                tp.arena_mut().mk_eq_typed(nat, c, r)
            };
            let ec = tp.ref_thm_concl(pow2_8_eq_num, sc);
            let s1 = tp.app2_eq(mul_c, ec, ec);
            let s2 = b.prove_mul(tp, 256, 256);
            Ok(tp.trans(s1, s2))
        },
        "cf_pow2_16_eq_num",
    )?;
    let pow2_24_eq_num = prove_const_num(
        core,
        C_POW2_24,
        1u64 << 24,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c8 = tp.arena_mut().mk_const0(C_POW2_8);
            let c16 = tp.arena_mut().mk_const0(C_POW2_16);
            let nat = ty_nat(tp.arena_mut());
            let r8 = mk_cf_num(tp.arena_mut(), 256);
            let r16 = mk_cf_num(tp.arena_mut(), 65_536);
            let s8 = tp.arena_mut().mk_eq_typed(nat, c8, r8);
            let s16 = tp.arena_mut().mk_eq_typed(nat, c16, r16);
            let e8 = tp.ref_thm_concl(pow2_8_eq_num, s8);
            let e16 = tp.ref_thm_concl(pow2_16_eq_num, s16);
            let s1 = tp.app2_eq(mul_c, e8, e16);
            let s2 = b.prove_mul(tp, 256, 65_536);
            Ok(tp.trans(s1, s2))
        },
        "cf_pow2_24_eq_num",
    )?;
    let pow2_32_eq_num = prove_const_num(
        core,
        C_POW2_32,
        1u64 << 32,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c16 = tp.arena_mut().mk_const0(C_POW2_16);
            let nat = ty_nat(tp.arena_mut());
            let r16 = mk_cf_num(tp.arena_mut(), 65_536);
            let s16 = tp.arena_mut().mk_eq_typed(nat, c16, r16);
            let e16 = tp.ref_thm_concl(pow2_16_eq_num, s16);
            let s1 = tp.app2_eq(mul_c, e16, e16);
            let s2 = b.prove_mul(tp, 65_536, 65_536);
            Ok(tp.trans(s1, s2))
        },
        "cf_pow2_32_eq_num",
    )?;
    let pow2_48_eq_num = prove_const_num(
        core,
        archive_theories::chkvm::C_POW2_48,
        1u64 << 48,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c16 = tp.arena_mut().mk_const0(C_POW2_16);
            let c32 = tp.arena_mut().mk_const0(C_POW2_32);
            let nat = ty_nat(tp.arena_mut());
            let r16 = mk_cf_num(tp.arena_mut(), 65_536);
            let r32 = mk_cf_num(tp.arena_mut(), 1u64 << 32);
            let s16 = tp.arena_mut().mk_eq_typed(nat, c16, r16);
            let s32 = tp.arena_mut().mk_eq_typed(nat, c32, r32);
            let e16 = tp.ref_thm_concl(pow2_16_eq_num, s16);
            let e32 = tp.ref_thm_concl(pow2_32_eq_num, s32);
            let s1 = tp.app2_eq(mul_c, e16, e32);
            let s2 = b.prove_mul(tp, 65_536, 1u64 << 32);
            Ok(tp.trans(s1, s2))
        },
        "cf_pow2_48_eq_num",
    )?;
    // `C_POW2_64 = BIT0 (num (1u64 << 63))` (since 2^64 overflows u64, keep as `num(2^32) * num(2^32)` or `BIT0(num(2^63))`!)
    let pow2_64_eq_num = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let (dh, dconcl, _) = lookup_const_def_thm(core, C_POW2_64, &mut a)?;
        let nat = ty_nat(&mut a);
        let c32 = a.mk_const0(C_POW2_32);
        let r32 = mk_cf_num(&mut a, 1u64 << 32);
        let s32 = a.mk_eq_typed(nat, c32, r32);
        let mut tp = TheoryProof::new(&mut a);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let d = tp.ref_thm_concl(dh, dconcl);
        let e32 = tp.ref_thm_concl(pow2_32_eq_num, s32);
        let s1 = tp.app2_eq(mul_c, e32, e32);
        // `num(2^32) * num(2^32)` = `BIT0^32 (num(2^32))` = `BIT0 (num(2^63))`!
        let mut cur = tp.trans(d, s1);
        // Apply `mul_b0_l` 32 times to `BIT0^32(BIT1 0) * num(2^32)`!
        let mb0_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let l_tm = {
                let b0 = mk_cf_bit0(tp.arena_mut(), v0);
                mk_nat_mul(tp.arena_mut(), b0, v1)
            };
            let r_tm = {
                let xy = mk_nat_mul(tp.arena_mut(), v0, v1);
                mk_cf_bit0(tp.arena_mut(), xy)
            };
            tp.arena_mut().mk_eq_typed(nat, l_tm, r_tm)
        };
        let mb0_r = tp.ref_thm_concl(mul_b0_l, mb0_s);
        let mb1_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let v1 = tp.arena_mut().mk_fvar(1, nat);
            let l_tm = {
                let b1 = mk_cf_bit1(tp.arena_mut(), v0);
                mk_nat_mul(tp.arena_mut(), b1, v1)
            };
            let r_tm = {
                let xy = mk_nat_mul(tp.arena_mut(), v0, v1);
                let b0 = mk_cf_bit0(tp.arena_mut(), xy);
                mk_nat_add(tp.arena_mut(), v1, b0)
            };
            tp.arena_mut().mk_eq_typed(nat, l_tm, r_tm)
        };
        let mb1_r = tp.ref_thm_concl(mul_b1_l, mb1_s);
        let mz_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let nz = mk_nat_zero(tp.arena_mut());
            let l_tm = mk_nat_mul(tp.arena_mut(), nz, v0);
            tp.arena_mut().mk_eq_typed(nat, l_tm, nz)
        };
        let mz_r = tp.ref_thm_concl(prov.nat_mul_zero, mz_s);
        let azr_s = {
            let v0 = tp.arena_mut().mk_fvar(0, nat);
            let nz = mk_nat_zero(tp.arena_mut());
            let l_tm = mk_nat_add(tp.arena_mut(), v0, nz);
            tp.arena_mut().mk_eq_typed(nat, l_tm, v0)
        };
        let azr_r = tp.ref_thm_concl(prov.nat_add_zero_r, azr_s);
        let b0z_s = {
            let nz = mk_nat_zero(tp.arena_mut());
            let l_tm = mk_cf_bit0(tp.arena_mut(), nz);
            tp.arena_mut().mk_eq_typed(nat, l_tm, nz)
        };
        let b0z = tp.ref_thm_concl(bit0_zero, b0z_s);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let b0_c = tp.arena_mut().mk_const0(C_CF_BIT0);
        // Base: `1 * r32 = r32`
        let nz = mk_nat_zero(tp.arena_mut());
        let step_1 = {
            let s1 = tp.inst_term(mb1_r, vec![(0, nat, nz), (1, nat, r32)]);
            let s2_m = tp.inst_term(mz_r, vec![(0, nat, r32)]);
            let s2_b = tp.app_eq(b0_c, s2_m);
            let s2_z = tp.trans(s2_b, b0z);
            let rr = tp.refl(r32);
            let s2 = tp.app2_eq(add_c, rr, s2_z);
            let s3 = tp.inst_term(azr_r, vec![(0, nat, r32)]);
            tp.trans_chain(&[s1, s2, s3])
        };
        // Wrap 32 times with `BIT0`
        let mut mul_eq = step_1;
        for sh in 0..32u32 {
            let x_k = mk_cf_num(tp.arena_mut(), 1u64 << sh);
            let st_b = tp.inst_term(mb0_r, vec![(0, nat, x_k), (1, nat, r32)]);
            let lifted = tp.app_eq(b0_c, mul_eq);
            mul_eq = tp.trans(st_b, lifted);
        }
        cur = tp.trans(cur, mul_eq);
        let _ = cur;
        admit_tp(core, &tp, "cf_pow2_64_eq_num")?
    };

    let vm_mem_bytes_eq_num = prove_const_num(
        core,
        archive_theories::chkvm::C_VM_MEM_BYTES,
        8_388_608,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c128 = tp.arena_mut().mk_const0(archive_theories::chkvm::C_N128);
            let c16 = tp.arena_mut().mk_const0(C_POW2_16);
            let nat = ty_nat(tp.arena_mut());
            let r128 = mk_cf_num(tp.arena_mut(), 128);
            let r16 = mk_cf_num(tp.arena_mut(), 65_536);
            let s128 = tp.arena_mut().mk_eq_typed(nat, c128, r128);
            let s16 = tp.arena_mut().mk_eq_typed(nat, c16, r16);
            let e128 = tp.ref_thm_concl(n128_eq_num, s128);
            let e16 = tp.ref_thm_concl(pow2_16_eq_num, s16);
            let s1 = tp.app2_eq(mul_c, e128, e16);
            let s2 = b.prove_mul(tp, 128, 65_536);
            Ok(tp.trans(s1, s2))
        },
        "cf_vm_mem_bytes_eq_num",
    )?;
    let max_chk_env_eq_num = prove_const_num(
        core,
        archive_theories::chkvm::C_MAX_CHK_ENV,
        4_194_304,
        &|tp, b| {
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let c64 = tp.arena_mut().mk_const0(C_N64);
            let c16 = tp.arena_mut().mk_const0(C_POW2_16);
            let nat = ty_nat(tp.arena_mut());
            let r64 = mk_cf_num(tp.arena_mut(), 64);
            let r16 = mk_cf_num(tp.arena_mut(), 65_536);
            let s64 = tp.arena_mut().mk_eq_typed(nat, c64, r64);
            let s16 = tp.arena_mut().mk_eq_typed(nat, c16, r16);
            let e64 = tp.ref_thm_concl(n64_eq_num, s64);
            let e16 = tp.ref_thm_concl(pow2_16_eq_num, s16);
            let s1 = tp.app2_eq(mul_c, e64, e16);
            let s2 = b.prove_mul(tp, 64, 65_536);
            Ok(tp.trans(s1, s2))
        },
        "cf_max_chk_env_eq_num",
    )?;

    // Prove `nib_to_nat[k]`: `⊢ C_NIB_TO_NAT (C_NIB_k) = num(k)` for k = 0..16!
    let mut nib_to_nat = [[0u8; 32]; 16];
    for (k_idx, slot) in nib_to_nat.iter_mut().enumerate() {
        let k = k_idx as u8;
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bb = ty_pair(&mut a, b_ty, b_ty);
        let nib = ty_nib(&mut a);
        let (nib_def_h, nib_def_c, nib_rhs) =
            lookup_const_def_thm(core, C_NIB_BASE + u32::from(k), &mut a)?;
        let (ntn_u_h, ntn_u_c) = {
            let vn = a.mk_fvar(0, nib);
            let (_, _, ntn_rhs) = lookup_const_def_thm(core, C_NIB_TO_NAT, &mut a)?;
            let mut tmp_tp = TheoryProof::new(&mut a);
            let bt = tmp_tp.beta(ntn_rhs, vn);
            let (_, _, body) = dest_eq_res(&tmp_tp, bt.concl, "ntn_u")?;
            let lhs = mk_nib_to_nat(tmp_tp.arena_mut(), vn);
            let c = tmp_tp.arena_mut().mk_eq_typed(nat, lhs, body);
            (nib_to_nat_unf, c)
        };
        let (n2_h, n2_c) = {
            let c2 = a.mk_const0(archive_theories::prov_holw_v2::C_N2);
            let l2 = mk_nat_lit(&mut a, 2);
            let c = a.mk_eq_typed(nat, c2, l2);
            let h = hash_thm_concl(&a, c).map_err(|e| format!("n2 hash: {e:?}"))?;
            (h, c)
        };
        let (n4_h, n4_c) = {
            let c4 = a.mk_const0(archive_theories::prov_holw_v2::C_N4);
            let l4 = mk_nat_lit(&mut a, 4);
            let c = a.mk_eq_typed(nat, c4, l4);
            let h = hash_thm_concl(&a, c).map_err(|e| format!("n4 hash: {e:?}"))?;
            (h, c)
        };
        let (n8_h, n8_c) = {
            let c8 = a.mk_const0(archive_theories::prov_holw_v2::C_N8);
            let l8 = mk_nat_lit(&mut a, 8);
            let c = a.mk_eq_typed(nat, c8, l8);
            let h = hash_thm_concl(&a, c).map_err(|e| format!("n8 hash: {e:?}"))?;
            (h, c)
        };
        let mut tp = TheoryProof::new(&mut a);
        let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let fst_n_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![bb, bb]);
        let snd_n_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![bb, bb]);
        let fst_b_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![b_ty, b_ty]);
        let snd_b_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b_ty, b_ty]);
        let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![nat]);

        let ndef = tp.ref_thm_concl(nib_def_h, nib_def_c);
        let u = {
            let r = tp.ref_thm_concl(ntn_u_h, ntn_u_c);
            let nib_k = mk_nib_const(tp.arena_mut(), k);
            tp.inst_term(r, vec![(0, nib, nib_k)])
        };
        // Destruct `nib_rhs = PAIR (PAIR b0 b1) (PAIR b2 b3)`
        let (p_lo, p_hi) = {
            let (p1, hi) = dest_app_res(&tp, nib_rhs, "nib_rhs hi")?;
            let (_, lo) = dest_app_res(&tp, p1, "nib_rhs lo")?;
            (lo, hi)
        };
        let (b0, b1) = {
            let (p1, x1) = dest_app_res(&tp, p_lo, "p_lo b1")?;
            let (_, x0) = dest_app_res(&tp, p1, "p_lo b0")?;
            (x0, x1)
        };
        let (b2, b3) = {
            let (p1, x3) = dest_app_res(&tp, p_hi, "p_hi b3")?;
            let (_, x2) = dest_app_res(&tp, p1, "p_hi b2")?;
            (x2, x3)
        };
        let lo_eq = {
            let e1 = tp.app_eq(fst_n_c, ndef);
            let e2 = tp.fst_pair_step(l, bb, bb, p_lo, p_hi);
            tp.trans(e1, e2)
        };
        let hi_eq = {
            let e1 = tp.app_eq(snd_n_c, ndef);
            let e2 = tp.snd_pair_step(l, bb, bb, p_lo, p_hi);
            tp.trans(e1, e2)
        };
        let bit_eqs = [
            {
                let e1 = tp.app_eq(fst_b_c, lo_eq);
                let e2 = tp.fst_pair_step(l, b_ty, b_ty, b0, b1);
                tp.trans(e1, e2)
            },
            {
                let e1 = tp.app_eq(snd_b_c, lo_eq);
                let e2 = tp.snd_pair_step(l, b_ty, b_ty, b0, b1);
                tp.trans(e1, e2)
            },
            {
                let e1 = tp.app_eq(fst_b_c, hi_eq);
                let e2 = tp.fst_pair_step(l, b_ty, b_ty, b2, b3);
                tp.trans(e1, e2)
            },
            {
                let e1 = tp.app_eq(snd_b_c, hi_eq);
                let e2 = tp.snd_pair_step(l, b_ty, b_ty, b2, b3);
                tp.trans(e1, e2)
            },
        ];
        // Inspect the exact RHS of `u` so we reduce each COND branch directly!
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "ntn_u rhs")?;
        // `u_rhs = ADD (ADD t0 t1) (ADD t2 t3)` where `t_i = COND bit_i w_i 0`
        let (a_01, a_23) = {
            let (p1, x) = dest_app_res(&tp, u_rhs, "a23")?;
            let (_, y) = dest_app_res(&tp, p1, "a01")?;
            (y, x)
        };
        let (t0, t1) = {
            let (p1, x) = dest_app_res(&tp, a_01, "t1")?;
            let (_, y) = dest_app_res(&tp, p1, "t0")?;
            (y, x)
        };
        let (t2, t3) = {
            let (p1, x) = dest_app_res(&tp, a_23, "t3")?;
            let (_, y) = dest_app_res(&tp, p1, "t2")?;
            (y, x)
        };
        let n2_d = tp.ref_thm_concl(n2_h, n2_c);
        let n4_d = tp.ref_thm_concl(n4_h, n4_c);
        let n8_d = tp.ref_thm_concl(n8_h, n8_c);

        let eval_bit_term = |tp: &mut TheoryProof<'_>,
                             cond_tm: TermId,
                             beq: Step,
                             bit_set: bool,
                             w_val: u64,
                             w_to_num: Option<Step>|
         -> Result<(Step, u64), String> {
            let (p1, e_tm) = dest_app_res(tp, cond_tm, "cond else")?;
            let (_, th_tm) = dest_app_res(tp, p1, "cond then")?;
            let r_th = tp.refl(th_tm);
            let r_el = tp.refl(e_tm);
            let c1 = tp.app_many_eq(cond_c, &[beq, r_th, r_el]);
            if bit_set {
                let c2 = tp.cond_true_step(l, nat, th_tm, e_tm);
                let c12 = tp.trans(c1, c2);
                let to_n = match w_to_num {
                    Some(st) => {
                        let u_eq = boot.prove_unary_eq_num(tp, w_val as u32);
                        tp.trans(st, u_eq)
                    }
                    None => boot.prove_unary_eq_num(tp, w_val as u32),
                };
                Ok((tp.trans(c12, to_n), w_val))
            } else {
                let c2 = tp.cond_false_step(l, nat, th_tm, e_tm);
                Ok((tp.trans(c1, c2), 0))
            }
        };
        let (s0, v0) = eval_bit_term(&mut tp, t0, bit_eqs[0], (k & 1) != 0, 1, None)?;
        let (s1, v1) = eval_bit_term(&mut tp, t1, bit_eqs[1], (k & 2) != 0, 2, Some(n2_d))?;
        let (s2, v2) = eval_bit_term(&mut tp, t2, bit_eqs[2], (k & 4) != 0, 4, Some(n4_d))?;
        let (s3, v3) = eval_bit_term(&mut tp, t3, bit_eqs[3], (k & 8) != 0, 8, Some(n8_d))?;

        let s01 = {
            let a1 = tp.app2_eq(add_c, s0, s1);
            let a2 = boot.prove_add(&mut tp, v0, v1);
            tp.trans(a1, a2)
        };
        let s23 = {
            let a1 = tp.app2_eq(add_c, s2, s3);
            let a2 = boot.prove_add(&mut tp, v2, v3);
            tp.trans(a1, a2)
        };
        let s_all = {
            let a1 = tp.app2_eq(add_c, s01, s23);
            let a2 = boot.prove_add(&mut tp, v0 + v1, v2 + v3);
            tp.trans(a1, a2)
        };
        let _ = (ntn_c, tp.trans(u, s_all));
        *slot = admit_tp(core, &tp, &format!("cf_nib_to_nat_{k}"))?;
    }

    // `byte_to_nat_b8`: `⊢ C_BYTE_TO_NAT (C_B8 lo hi) = C_NIB_TO_NAT lo + num(16) * C_NIB_TO_NAT hi`
    let byte_to_nat_b8 = {
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nib = ty_nib(&mut a);
        let byte = ty_byte(&mut a);
        let vlo = a.mk_fvar(0, nib);
        let vhi = a.mk_fvar(1, nib);
        let vb = a.mk_fvar(0, byte);
        let b8_u_s = {
            let lhs = mk_b8_const_app(&mut a, vlo, vhi);
            let rhs = mk_pair(&mut a, nib, nib, vlo, vhi);
            a.mk_eq_typed(byte, lhs, rhs)
        };
        let (_, _, btn_rhs) = lookup_const_def_thm(core, C_BYTE_TO_NAT, &mut a)?;
        let btn_u_s = {
            let mut tmp_tp = TheoryProof::new(&mut a);
            let bt = tmp_tp.beta(btn_rhs, vb);
            let (_, _, body) = dest_eq_res(&tmp_tp, bt.concl, "btn_u")?;
            let lhs = mk_byte_to_nat(tmp_tp.arena_mut(), vb);
            tmp_tp.arena_mut().mk_eq_typed(nat, lhs, body)
        };
        let n16_s = {
            let c16 = a.mk_const0(C_N16);
            let r16 = mk_cf_num(&mut a, 16);
            a.mk_eq_typed(nat, c16, r16)
        };
        let mc_s = {
            let vx = a.mk_fvar(0, nat);
            let vy = a.mk_fvar(1, nat);
            let l_tm = mk_nat_mul(&mut a, vx, vy);
            let r_tm = mk_nat_mul(&mut a, vy, vx);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
        let b8_u = tp.ref_thm_concl(b8_unf, b8_u_s);
        let btn_u = {
            let r = tp.ref_thm_concl(byte_to_nat_unf, btn_u_s);
            let pr = mk_pair(tp.arena_mut(), nib, nib, vlo, vhi);
            tp.inst_term(r, vec![(0, byte, pr)])
        };
        let e1 = tp.app_eq(btn_c, b8_u);
        let e12 = tp.trans(e1, btn_u);
        // `e12` RHS is `ADD (NIB_TO_NAT (FST (PAIR vlo vhi))) (MUL (NIB_TO_NAT (SND (PAIR vlo vhi))) C_N16)`
        // or `MUL C_N16 ...` — inspect dynamically!
        let (_, _, rhs) = dest_eq_res(&tp, e12.concl, "btn rhs")?;
        let (p_a, mul_tm) = dest_app_res(&tp, rhs, "btn mul")?;
        let (_, _) = dest_app_res(&tp, p_a, "btn lo")?;
        let (p_m, m_arg2) = dest_app_res(&tp, mul_tm, "btn m2")?;
        let (_, m_arg1) = dest_app_res(&tp, p_m, "btn m1")?;
        let fp = tp.fst_pair_step(l, nib, nib, vlo, vhi);
        let sp = tp.snd_pair_step(l, nib, nib, vlo, vhi);
        let lo_eq = tp.app_eq(ntn_c, fp);
        let hi_eq = tp.app_eq(ntn_c, sp);
        let e16 = tp.ref_thm_concl(n16_eq_num, n16_s);
        let c16 = tp.arena_mut().mk_const0(C_N16);
        let hi_term = mk_nib_to_nat(tp.arena_mut(), vhi);
        let mul_eq = if m_arg1 == c16 {
            tp.app2_eq(mul_c, e16, hi_eq)
        } else {
            let _ = m_arg2;
            let m1 = tp.app2_eq(mul_c, hi_eq, e16);
            let n16_num = mk_cf_num(tp.arena_mut(), 16);
            let mc_r = tp.ref_thm_concl(mul_comm, mc_s);
            let mc = tp.inst_term(mc_r, vec![(0, nat, hi_term), (1, nat, n16_num)]);
            tp.trans(m1, mc)
        };
        let e3 = tp.app2_eq(add_c, lo_eq, mul_eq);
        let _ = tp.trans(e12, e3);
        admit_tp(core, &tp, "cf_byte_to_nat_b8")?
    };

    Ok(CfNumTheorems {
        bit0_def,
        bit0_unf,
        bit1_def,
        bit1_unf,
        bit0_zero,
        suc_zero,
        suc_b0,
        suc_b1,
        add_b0_b0,
        add_b0_b1,
        add_b1_b0,
        add_b1_b1,
        mul_zero_r,
        mul_comm,
        mul_distrib_r,
        mul_b0_l,
        mul_b1_l,
        le_from_add,
        lt_from_add_suc,
        sub_from_add,
        neq_sym_of_lt,
        nib_to_nat,
        byte_to_nat_b8,
        w32_unf,
        n16_eq_num,
        n64_eq_num,
        n128_eq_num,
        pow2_8_eq_num,
        pow2_16_eq_num,
        pow2_24_eq_num,
        pow2_32_eq_num,
        pow2_48_eq_num,
        pow2_64_eq_num,
        vm_mem_bytes_eq_num,
        max_chk_env_eq_num,
    })
}

struct CfNumBoot {
    prov: ProvHolwV2Theorems,
    bit0_zero: Hash,
    suc_zero: Hash,
    suc_b0: Hash,
    suc_b1: Hash,
    add_b0_b0: Hash,
    add_b0_b1: Hash,
    add_b1_b0: Hash,
    add_b1_b1: Hash,
    mul_zero_r: Hash,
    mul_b0_l: Hash,
    mul_b1_l: Hash,
}

impl CfNumBoot {
    fn from_thms(prov: &ProvHolwV2Theorems, t: &CfNumTheorems) -> Self {
        Self {
            prov: prov.clone(),
            bit0_zero: t.bit0_zero,
            suc_zero: t.suc_zero,
            suc_b0: t.suc_b0,
            suc_b1: t.suc_b1,
            add_b0_b0: t.add_b0_b0,
            add_b0_b1: t.add_b0_b1,
            add_b1_b0: t.add_b1_b0,
            add_b1_b1: t.add_b1_b1,
            mul_zero_r: t.mul_zero_r,
            mul_b0_l: t.mul_b0_l,
            mul_b1_l: t.mul_b1_l,
        }
    }

    fn prove_suc(&self, tp: &mut TheoryProof<'_>, n: u64) -> Step {
        let nat = ty_nat(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());
        if n == 0 {
            let lhs = mk_nat_suc(tp.arena_mut(), nz);
            let rhs = mk_cf_bit1(tp.arena_mut(), nz);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            return tp.ref_thm_concl(self.suc_zero, s);
        }
        let k = n >> 1;
        let kt = mk_cf_num(tp.arena_mut(), k);
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        if (n & 1) == 0 {
            let b0 = mk_cf_bit0(tp.arena_mut(), v0);
            let lhs = mk_nat_suc(tp.arena_mut(), b0);
            let rhs = mk_cf_bit1(tp.arena_mut(), v0);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            let r = tp.ref_thm_concl(self.suc_b0, s);
            tp.inst_term(r, vec![(0, nat, kt)])
        } else {
            let b1 = mk_cf_bit1(tp.arena_mut(), v0);
            let lhs = mk_nat_suc(tp.arena_mut(), b1);
            let sv = mk_nat_suc(tp.arena_mut(), v0);
            let rhs = mk_cf_bit0(tp.arena_mut(), sv);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            let r = tp.ref_thm_concl(self.suc_b1, s);
            let e1 = tp.inst_term(r, vec![(0, nat, kt)]);
            let rec = self.prove_suc(tp, k);
            let b0_c = tp.arena_mut().mk_const0(C_CF_BIT0);
            let e2 = tp.app_eq(b0_c, rec);
            tp.trans(e1, e2)
        }
    }

    fn prove_unary_eq_num(&self, tp: &mut TheoryProof<'_>, k: u32) -> Step {
        let nz = mk_nat_zero(tp.arena_mut());
        let mut cur = tp.refl(nz);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        for i in 0..k {
            let s1 = tp.app_eq(suc_c, cur);
            let s2 = self.prove_suc(tp, u64::from(i));
            cur = tp.trans(s1, s2);
        }
        cur
    }

    fn prove_add(&self, tp: &mut TheoryProof<'_>, a: u64, b: u64) -> Step {
        let nat = ty_nat(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        if a == 0 {
            let bt = mk_cf_num(tp.arena_mut(), b);
            let lhs = mk_nat_add(tp.arena_mut(), nz, v0);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, v0);
            let r = tp.ref_thm_concl(self.prov.nat_add_zero, s);
            return tp.inst_term(r, vec![(0, nat, bt)]);
        }
        if b == 0 {
            let at = mk_cf_num(tp.arena_mut(), a);
            let lhs = mk_nat_add(tp.arena_mut(), v0, nz);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, v0);
            let r = tp.ref_thm_concl(self.prov.nat_add_zero_r, s);
            return tp.inst_term(r, vec![(0, nat, at)]);
        }
        let ha = a >> 1;
        let hb = b >> 1;
        let hat = mk_cf_num(tp.arena_mut(), ha);
        let hbt = mk_cf_num(tp.arena_mut(), hb);
        let b0_c = tp.arena_mut().mk_const0(C_CF_BIT0);
        let b1_c = tp.arena_mut().mk_const0(C_CF_BIT1);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        match (a & 1, b & 1) {
            (0, 0) => {
                let s = {
                    let l0 = mk_cf_bit0(tp.arena_mut(), v0);
                    let l1 = mk_cf_bit0(tp.arena_mut(), v1);
                    let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
                    let ab = mk_nat_add(tp.arena_mut(), v0, v1);
                    let rhs = mk_cf_bit0(tp.arena_mut(), ab);
                    tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
                };
                let r = tp.ref_thm_concl(self.add_b0_b0, s);
                let e1 = tp.inst_term(r, vec![(0, nat, hat), (1, nat, hbt)]);
                let rec = self.prove_add(tp, ha, hb);
                let e2 = tp.app_eq(b0_c, rec);
                tp.trans(e1, e2)
            }
            (0, 1) => {
                let s = {
                    let l0 = mk_cf_bit0(tp.arena_mut(), v0);
                    let l1 = mk_cf_bit1(tp.arena_mut(), v1);
                    let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
                    let ab = mk_nat_add(tp.arena_mut(), v0, v1);
                    let rhs = mk_cf_bit1(tp.arena_mut(), ab);
                    tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
                };
                let r = tp.ref_thm_concl(self.add_b0_b1, s);
                let e1 = tp.inst_term(r, vec![(0, nat, hat), (1, nat, hbt)]);
                let rec = self.prove_add(tp, ha, hb);
                let e2 = tp.app_eq(b1_c, rec);
                tp.trans(e1, e2)
            }
            (1, 0) => {
                let s = {
                    let l0 = mk_cf_bit1(tp.arena_mut(), v0);
                    let l1 = mk_cf_bit0(tp.arena_mut(), v1);
                    let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
                    let ab = mk_nat_add(tp.arena_mut(), v0, v1);
                    let rhs = mk_cf_bit1(tp.arena_mut(), ab);
                    tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
                };
                let r = tp.ref_thm_concl(self.add_b1_b0, s);
                let e1 = tp.inst_term(r, vec![(0, nat, hat), (1, nat, hbt)]);
                let rec = self.prove_add(tp, ha, hb);
                let e2 = tp.app_eq(b1_c, rec);
                tp.trans(e1, e2)
            }
            _ => {
                let s = {
                    let l0 = mk_cf_bit1(tp.arena_mut(), v0);
                    let l1 = mk_cf_bit1(tp.arena_mut(), v1);
                    let lhs = mk_nat_add(tp.arena_mut(), l0, l1);
                    let ab = mk_nat_add(tp.arena_mut(), v0, v1);
                    let sab = mk_nat_suc(tp.arena_mut(), ab);
                    let rhs = mk_cf_bit0(tp.arena_mut(), sab);
                    tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
                };
                let r = tp.ref_thm_concl(self.add_b1_b1, s);
                let e1 = tp.inst_term(r, vec![(0, nat, hat), (1, nat, hbt)]);
                let rec = self.prove_add(tp, ha, hb);
                let e2 = tp.app_eq(suc_c, rec);
                let e3 = self.prove_suc(tp, ha + hb);
                let e23 = tp.trans(e2, e3);
                let e4 = tp.app_eq(b0_c, e23);
                tp.trans(e1, e4)
            }
        }
    }

    fn prove_mul(&self, tp: &mut TheoryProof<'_>, a: u64, b: u64) -> Step {
        let nat = ty_nat(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());
        let v0 = tp.arena_mut().mk_fvar(0, nat);
        let v1 = tp.arena_mut().mk_fvar(1, nat);
        if a == 0 {
            let bt = mk_cf_num(tp.arena_mut(), b);
            let lhs = mk_nat_mul(tp.arena_mut(), nz, v0);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
            let r = tp.ref_thm_concl(self.prov.nat_mul_zero, s);
            return tp.inst_term(r, vec![(0, nat, bt)]);
        }
        if b == 0 {
            let at = mk_cf_num(tp.arena_mut(), a);
            let lhs = mk_nat_mul(tp.arena_mut(), v0, nz);
            let s = tp.arena_mut().mk_eq_typed(nat, lhs, nz);
            let r = tp.ref_thm_concl(self.mul_zero_r, s);
            return tp.inst_term(r, vec![(0, nat, at)]);
        }
        let ha = a >> 1;
        let hat = mk_cf_num(tp.arena_mut(), ha);
        let bt = mk_cf_num(tp.arena_mut(), b);
        let b0_c = tp.arena_mut().mk_const0(C_CF_BIT0);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        if (a & 1) == 0 {
            let s = {
                let b0 = mk_cf_bit0(tp.arena_mut(), v0);
                let lhs = mk_nat_mul(tp.arena_mut(), b0, v1);
                let xy = mk_nat_mul(tp.arena_mut(), v0, v1);
                let rhs = mk_cf_bit0(tp.arena_mut(), xy);
                tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
            };
            let r = tp.ref_thm_concl(self.mul_b0_l, s);
            let e1 = tp.inst_term(r, vec![(0, nat, hat), (1, nat, bt)]);
            let rec = self.prove_mul(tp, ha, b);
            let e2 = tp.app_eq(b0_c, rec);
            let e12 = tp.trans(e1, e2);
            if ha * b == 0 {
                let b0z_s = {
                    let lhs = mk_cf_bit0(tp.arena_mut(), nz);
                    tp.arena_mut().mk_eq_typed(nat, lhs, nz)
                };
                let b0z = tp.ref_thm_concl(self.bit0_zero, b0z_s);
                tp.trans(e12, b0z)
            } else {
                e12
            }
        } else {
            let s = {
                let b1 = mk_cf_bit1(tp.arena_mut(), v0);
                let lhs = mk_nat_mul(tp.arena_mut(), b1, v1);
                let xy = mk_nat_mul(tp.arena_mut(), v0, v1);
                let b0 = mk_cf_bit0(tp.arena_mut(), xy);
                let rhs = mk_nat_add(tp.arena_mut(), v1, b0);
                tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
            };
            let r = tp.ref_thm_concl(self.mul_b1_l, s);
            let e1 = tp.inst_term(r, vec![(0, nat, hat), (1, nat, bt)]);
            let rec = self.prove_mul(tp, ha, b);
            let e2_b = tp.app_eq(b0_c, rec);
            let prod_h = ha * b;
            let e2_norm = if prod_h == 0 {
                let b0z_s = {
                    let lhs = mk_cf_bit0(tp.arena_mut(), nz);
                    tp.arena_mut().mk_eq_typed(nat, lhs, nz)
                };
                let b0z = tp.ref_thm_concl(self.bit0_zero, b0z_s);
                tp.trans(e2_b, b0z)
            } else {
                e2_b
            };
            let rb = tp.refl(bt);
            let e2 = tp.app2_eq(add_c, rb, e2_norm);
            let e3 = self.prove_add(tp, b, 2 * prod_h);
            tp.trans_chain(&[e1, e2, e3])
        }
    }
}

// ============================================================================
// Public Proof Builders Over `CfNumTheorems`
// ============================================================================

/// Proves `⊢ SUC (num n) = num (n + 1)` in `O(log n)` steps.
pub fn prove_cf_suc(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    n: u64,
) -> Step {
    CfNumBoot::from_thms(prov, num).prove_suc(tp, n)
}

/// Proves `⊢ mk_nat_lit(k) = num(k)` for small `k`.
pub fn prove_cf_unary_eq_num(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    k: u32,
) -> Step {
    CfNumBoot::from_thms(prov, num).prove_unary_eq_num(tp, k)
}

/// Proves `⊢ num(a) + num(b) = num(a + b)` in `O(log(a+b))` steps.
pub fn prove_cf_add(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    a: u64,
    b: u64,
) -> Step {
    CfNumBoot::from_thms(prov, num).prove_add(tp, a, b)
}

/// Proves `⊢ num(a) * num(b) = num(a * b)` in `O((log a) * (log b))` steps.
pub fn prove_cf_mul(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    a: u64,
    b: u64,
) -> Step {
    CfNumBoot::from_thms(prov, num).prove_mul(tp, a, b)
}

/// Proves `⊢ num(a) <= num(b)` for `a <= b`.
pub fn prove_cf_le(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    a: u64,
    b: u64,
) -> Result<Step, String> {
    if a > b {
        return Err(format!("prove_cf_le: {a} > {b}"));
    }
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let schema = {
        let sum = mk_nat_add(tp.arena_mut(), v0, v1);
        let h = tp.arena_mut().mk_eq_typed(nat, sum, v2);
        let c = mk_nat_le(tp.arena_mut(), v0, v2);
        mk_c_imp(tp.arena_mut(), h, c)
    };
    let d = b - a;
    let at = mk_cf_num(tp.arena_mut(), a);
    let dt = mk_cf_num(tp.arena_mut(), d);
    let bt = mk_cf_num(tp.arena_mut(), b);
    let add_eq = prove_cf_add(tp, prov, num, a, d);
    let r = tp.ref_thm_concl(num.le_from_add, schema);
    let ri = tp.inst_term(r, vec![(0, nat, at), (1, nat, dt), (2, nat, bt)]);
    Ok(tp.mp(l, ri, add_eq))
}

/// Proves `⊢ num(a) < num(b)` for `a < b`.
pub fn prove_cf_lt(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    a: u64,
    b: u64,
) -> Result<Step, String> {
    if a >= b {
        return Err(format!("prove_cf_lt: {a} >= {b}"));
    }
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let schema = {
        let s1 = mk_nat_suc(tp.arena_mut(), v1);
        let sum = mk_nat_add(tp.arena_mut(), v0, s1);
        let h = tp.arena_mut().mk_eq_typed(nat, sum, v2);
        let c = mk_nat_lt(tp.arena_mut(), v0, v2);
        mk_c_imp(tp.arena_mut(), h, c)
    };
    let d = b - a - 1;
    let at = mk_cf_num(tp.arena_mut(), a);
    let dt = mk_cf_num(tp.arena_mut(), d);
    let bt = mk_cf_num(tp.arena_mut(), b);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let suc_d = prove_cf_suc(tp, prov, num, d);
    let ra = tp.refl(at);
    let e1 = tp.app2_eq(add_c, ra, suc_d);
    let e2 = prove_cf_add(tp, prov, num, a, d + 1);
    let eq_b = tp.trans(e1, e2);
    let r = tp.ref_thm_concl(num.lt_from_add_suc, schema);
    let ri = tp.inst_term(r, vec![(0, nat, at), (1, nat, dt), (2, nat, bt)]);
    Ok(tp.mp(l, ri, eq_b))
}

/// Proves `⊢ num(a) - num(b) = num(a - b)` for `b <= a`.
pub fn prove_cf_sub(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    a: u64,
    b: u64,
) -> Result<Step, String> {
    if b > a {
        return Err(format!("prove_cf_sub: {b} > {a}"));
    }
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let schema = {
        let sum = mk_nat_add(tp.arena_mut(), v1, v2);
        let h = tp.arena_mut().mk_eq_typed(nat, sum, v0);
        let sub = mk_nat_sub(tp.arena_mut(), v0, v1);
        let c = tp.arena_mut().mk_eq_typed(nat, sub, v2);
        mk_c_imp(tp.arena_mut(), h, c)
    };
    let d = a - b;
    let at = mk_cf_num(tp.arena_mut(), a);
    let bt = mk_cf_num(tp.arena_mut(), b);
    let dt = mk_cf_num(tp.arena_mut(), d);
    let add_eq = prove_cf_add(tp, prov, num, b, d);
    let r = tp.ref_thm_concl(num.sub_from_add, schema);
    let ri = tp.inst_term(r, vec![(0, nat, at), (1, nat, bt), (2, nat, dt)]);
    Ok(tp.mp(l, ri, add_eq))
}

/// Proves `⊢ ~(num(a) = num(b))` for `a != b`.
pub fn prove_cf_neq(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    a: u64,
    b: u64,
) -> Result<Step, String> {
    if a == b {
        return Err(format!("prove_cf_neq: {a} == {b}"));
    }
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let at = mk_cf_num(tp.arena_mut(), a);
    let bt = mk_cf_num(tp.arena_mut(), b);
    if a < b {
        let lt = prove_cf_lt(tp, prov, num, a, b)?;
        let s = {
            let h = mk_nat_lt(tp.arena_mut(), v0, v1);
            let eq = tp.arena_mut().mk_eq_typed(nat, v0, v1);
            let c = mk_c_not(tp.arena_mut(), eq);
            mk_c_imp(tp.arena_mut(), h, c)
        };
        let r = tp.ref_thm_concl(prov.nat_lt_not_eq, s);
        let ri = tp.inst_term(r, vec![(0, nat, at), (1, nat, bt)]);
        Ok(tp.mp(l, ri, lt))
    } else {
        let lt = prove_cf_lt(tp, prov, num, b, a)?;
        let s = {
            let h = mk_nat_lt(tp.arena_mut(), v0, v1);
            let eq = tp.arena_mut().mk_eq_typed(nat, v1, v0);
            let c = mk_c_not(tp.arena_mut(), eq);
            mk_c_imp(tp.arena_mut(), h, c)
        };
        let r = tp.ref_thm_concl(num.neq_sym_of_lt, s);
        let ri = tp.inst_term(r, vec![(0, nat, bt), (1, nat, at)]);
        Ok(tp.mp(l, ri, lt))
    }
}

/// Proves `(⊢ num(a) / num(d) = num(a/d), ⊢ num(a) % num(d) = num(a%d))` for `d > 0`.
pub fn prove_cf_div_mod(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    a: u64,
    d: u64,
) -> Result<(Step, Step), String> {
    if d == 0 {
        return Err("prove_cf_div_mod: division by zero".to_string());
    }
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let v0 = tp.arena_mut().mk_fvar(0, nat);
    let v1 = tp.arena_mut().mk_fvar(1, nat);
    let v2 = tp.arena_mut().mk_fvar(2, nat);
    let v3 = tp.arena_mut().mk_fvar(3, nat);
    let v4 = tp.arena_mut().mk_fvar(4, nat);
    let nz = mk_nat_zero(tp.arena_mut());

    // `prov.nat_div_mod`: `⊢ ~(v1 = 0) ==> v1 * (v0 / v1) + (v0 % v1) = v0 /\ (v0 % v1) < v1`
    let dm_schema = {
        let h = {
            let eq = tp.arena_mut().mk_eq_typed(nat, v1, nz);
            mk_c_not(tp.arena_mut(), eq)
        };
        let dv = mk_nat_div(tp.arena_mut(), v0, v1);
        let md = mk_nat_mod(tp.arena_mut(), v0, v1);
        let prod = mk_nat_mul(tp.arena_mut(), v1, dv);
        let sum = mk_nat_add(tp.arena_mut(), prod, md);
        let c1 = tp.arena_mut().mk_eq_typed(nat, sum, v0);
        let c2 = mk_nat_lt(tp.arena_mut(), md, v1);
        let c = mk_c_and(tp.arena_mut(), c1, c2);
        mk_c_imp(tp.arena_mut(), h, c)
    };
    // `prov.nat_div_mod_unique`:
    // `⊢ ~(v0 = 0) ==> v2 < v0 ==> v4 < v0 ==> v0 * v1 + v2 = v0 * v3 + v4 ==> v1 = v3 /\ v2 = v4`
    let dmu_schema = {
        let h0 = {
            let eq = tp.arena_mut().mk_eq_typed(nat, v0, nz);
            mk_c_not(tp.arena_mut(), eq)
        };
        let h1 = mk_nat_lt(tp.arena_mut(), v2, v0);
        let h2 = mk_nat_lt(tp.arena_mut(), v4, v0);
        let lhs = {
            let m = mk_nat_mul(tp.arena_mut(), v0, v1);
            mk_nat_add(tp.arena_mut(), m, v2)
        };
        let rhs = {
            let m = mk_nat_mul(tp.arena_mut(), v0, v3);
            mk_nat_add(tp.arena_mut(), m, v4)
        };
        let h3 = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let c1 = tp.arena_mut().mk_eq_typed(nat, v1, v3);
        let c2 = tp.arena_mut().mk_eq_typed(nat, v2, v4);
        let c = mk_c_and(tp.arena_mut(), c1, c2);
        let i3 = mk_c_imp(tp.arena_mut(), h3, c);
        let i2 = mk_c_imp(tp.arena_mut(), h2, i3);
        let i1 = mk_c_imp(tp.arena_mut(), h1, i2);
        mk_c_imp(tp.arena_mut(), h0, i1)
    };

    let q = a / d;
    let rem = a % d;
    let at = mk_cf_num(tp.arena_mut(), a);
    let dt = mk_cf_num(tp.arena_mut(), d);
    let qt = mk_cf_num(tp.arena_mut(), q);
    let rt = mk_cf_num(tp.arena_mut(), rem);
    let dv_tm = mk_nat_div(tp.arena_mut(), at, dt);
    let md_tm = mk_nat_mod(tp.arena_mut(), at, dt);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

    let d_ne_0 = prove_cf_neq(tp, prov, num, d, 0)?;
    let dm_r = tp.ref_thm_concl(prov.nat_div_mod, dm_schema);
    let dm_i = tp.inst_term(dm_r, vec![(0, nat, at), (1, nat, dt)]);
    let dm = tp.mp(l, dm_i, d_ne_0);
    let dm_eq = tp.conj_l(l, dm); // `d * (a / d) + (a % d) = a`
    let dm_lt = tp.conj_r(l, dm); // `(a % d) < d`

    let lt_rd = prove_cf_lt(tp, prov, num, rem, d)?;
    let mul_dq = prove_cf_mul(tp, prov, num, d, q);
    let r_rem = tp.refl(rt);
    let s1 = tp.app2_eq(add_c, mul_dq, r_rem);
    let s2 = prove_cf_add(tp, prov, num, d * q, rem);
    let dqr_eq_a = tp.trans(s1, s2);
    let a_eq_dqr = tp.sym(dqr_eq_a);
    let eq_both = tp.trans(dm_eq, a_eq_dqr);

    let dmu_r = tp.ref_thm_concl(prov.nat_div_mod_unique, dmu_schema);
    let dmu_i = tp.inst_term(
        dmu_r,
        vec![
            (0, nat, dt),
            (1, nat, dv_tm),
            (2, nat, md_tm),
            (3, nat, qt),
            (4, nat, rt),
        ],
    );
    let both = tp.mp_many(l, dmu_i, &[d_ne_0, dm_lt, lt_rd, eq_both]);
    Ok((tp.conj_l(l, both), tp.conj_r(l, both)))
}

/// Proves `⊢ C_BYTE_TO_NAT (mk_byte_lit b) = num(b)` in O(1) steps!
pub fn prove_cf_byte_to_nat(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    b: u8,
) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let nib = ty_nib(tp.arena_mut());
    let lo = b & 0x0f;
    let hi = (b >> 4) & 0x0f;
    let lo_c = mk_nib_const(tp.arena_mut(), lo);
    let hi_c = mk_nib_const(tp.arena_mut(), hi);
    let vlo = tp.arena_mut().mk_fvar(0, nib);
    let vhi = tp.arena_mut().mk_fvar(1, nib);
    let b8_s = {
        let lhs = {
            let b8 = mk_b8_const_app(tp.arena_mut(), vlo, vhi);
            mk_byte_to_nat(tp.arena_mut(), b8)
        };
        let n_lo = mk_nib_to_nat(tp.arena_mut(), vlo);
        let n_hi = mk_nib_to_nat(tp.arena_mut(), vhi);
        let n16 = mk_cf_num(tp.arena_mut(), 16);
        let m = mk_nat_mul(tp.arena_mut(), n16, n_hi);
        let rhs = mk_nat_add(tp.arena_mut(), n_lo, m);
        tp.arena_mut().mk_eq_typed(nat, lhs, rhs)
    };
    let u = {
        let r = tp.ref_thm_concl(num.byte_to_nat_b8, b8_s);
        tp.inst_term(r, vec![(0, nib, lo_c), (1, nib, hi_c)])
    };
    let s_lo = {
        let lhs = mk_nib_to_nat(tp.arena_mut(), lo_c);
        let rhs = mk_cf_num(tp.arena_mut(), u64::from(lo));
        let sc = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        tp.ref_thm_concl(num.nib_to_nat[usize::from(lo)], sc)
    };
    let s_hi = {
        let lhs = mk_nib_to_nat(tp.arena_mut(), hi_c);
        let rhs = mk_cf_num(tp.arena_mut(), u64::from(hi));
        let sc = tp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        tp.ref_thm_concl(num.nib_to_nat[usize::from(hi)], sc)
    };
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let n16 = mk_cf_num(tp.arena_mut(), 16);
    let r16 = tp.refl(n16);
    let m1 = tp.app2_eq(mul_c, r16, s_hi);
    let m2 = prove_cf_mul(tp, prov, num, 16, u64::from(hi));
    let m12 = tp.trans(m1, m2);
    let a1 = tp.app2_eq(add_c, s_lo, m12);
    let a2 = prove_cf_add(tp, prov, num, u64::from(lo), 16 * u64::from(hi));
    tp.trans_chain(&[u, a1, a2])
}

/// Proves `⊢ C_W32 n0..n7 = ((mk_byte_lit w[0], mk_byte_lit w[1]), (mk_byte_lit w[2], mk_byte_lit w[3]))`!
pub fn prove_cf_word32_unpack(
    tp: &mut TheoryProof<'_>,
    num: &CfNumTheorems,
    word: [u8; 4],
) -> Step {
    let nib = ty_nib(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bb = ty_pair(tp.arena_mut(), byte, byte);
    let w32 = ty_word32(tp.arena_mut());
    let mut vars = Vec::with_capacity(8);
    for i in 0..8u32 {
        vars.push(tp.arena_mut().mk_fvar(i, nib));
    }
    let schema = {
        let c = tp.arena_mut().mk_const0(C_W32);
        let lhs = mk_app_many(tp.arena_mut(), c, &vars);
        let b0 = mk_b8_const_app(tp.arena_mut(), vars[0], vars[1]);
        let b1 = mk_b8_const_app(tp.arena_mut(), vars[2], vars[3]);
        let b2 = mk_b8_const_app(tp.arena_mut(), vars[4], vars[5]);
        let b3 = mk_b8_const_app(tp.arena_mut(), vars[6], vars[7]);
        let lo = mk_pair(tp.arena_mut(), byte, byte, b0, b1);
        let hi = mk_pair(tp.arena_mut(), byte, byte, b2, b3);
        let rhs = mk_pair(tp.arena_mut(), bb, bb, lo, hi);
        tp.arena_mut().mk_eq_typed(w32, lhs, rhs)
    };
    let w = u32::from_le_bytes(word);
    let mut subst = Vec::with_capacity(8);
    for j in 0..8u32 {
        let nv = ((w >> (4 * j)) & 0x0f) as u8;
        let nc = mk_nib_const(tp.arena_mut(), nv);
        subst.push((j, nib, nc));
    }
    let r = tp.ref_thm_concl(num.w32_unf, schema);
    tp.inst_term(r, subst)
}

/// Builds the exact `Word32` HOL-W term `C_W32 n0..n7` for 4-byte LE instruction `word`.
pub fn mk_cf_word32_lit(a: &mut HolArena, word: [u8; 4]) -> TermId {
    let w = u32::from_le_bytes(word);
    let mut cur = a.mk_const0(C_W32);
    for j in 0..8u32 {
        let nv = ((w >> (4 * j)) & 0x0f) as u8;
        let nc = mk_nib_const(a, nv);
        cur = a.mk_app(cur, nc);
    }
    cur
}

/// Builds the pair form `((byte w[0], byte w[1]), (byte w[2], byte w[3]))`.
pub fn mk_cf_word32_pair(a: &mut HolArena, word: [u8; 4]) -> TermId {
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    let b0 = mk_byte_lit(a, word[0]);
    let b1 = mk_byte_lit(a, word[1]);
    let b2 = mk_byte_lit(a, word[2]);
    let b3 = mk_byte_lit(a, word[3]);
    let lo = mk_pair(a, byte, byte, b0, b1);
    let hi = mk_pair(a, byte, byte, b2, b3);
    mk_pair(a, bb, bb, lo, hi)
}

/// Extracts `(FST (FST w), SND (FST w), FST (SND w), SND (SND w))` equality steps for a `Word32` pair.
pub fn unpack_word32_byte_eqs(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    w_eq_pair: Step,
) -> Result<[Step; 4], String> {
    let byte = ty_byte(tp.arena_mut());
    let bb = ty_pair(tp.arena_mut(), byte, byte);
    let (_, _, pair_tm) = dest_eq_res(tp, w_eq_pair.concl, "w32 pair")?;
    let (p1, p_hi) = dest_app_res(tp, pair_tm, "w32 hi")?;
    let (_, p_lo) = dest_app_res(tp, p1, "w32 lo")?;
    let (p2, b1) = dest_app_res(tp, p_lo, "w32 b1")?;
    let (_, b0) = dest_app_res(tp, p2, "w32 b0")?;
    let (p3, b3) = dest_app_res(tp, p_hi, "w32 b3")?;
    let (_, b2) = dest_app_res(tp, p3, "w32 b2")?;
    let fst_bb = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![bb, bb]);
    let snd_bb = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![bb, bb]);
    let fst_b = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![byte, byte]);
    let snd_b = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![byte, byte]);
    let lo_eq = {
        let e1 = tp.app_eq(fst_bb, w_eq_pair);
        let e2 = tp.fst_pair_step(l, bb, bb, p_lo, p_hi);
        tp.trans(e1, e2)
    };
    let hi_eq = {
        let e1 = tp.app_eq(snd_bb, w_eq_pair);
        let e2 = tp.snd_pair_step(l, bb, bb, p_lo, p_hi);
        tp.trans(e1, e2)
    };
    let e_b0 = {
        let s1 = tp.app_eq(fst_b, lo_eq);
        let s2 = tp.fst_pair_step(l, byte, byte, b0, b1);
        tp.trans(s1, s2)
    };
    let e_b1 = {
        let s1 = tp.app_eq(snd_b, lo_eq);
        let s2 = tp.snd_pair_step(l, byte, byte, b0, b1);
        tp.trans(s1, s2)
    };
    let e_b2 = {
        let s1 = tp.app_eq(fst_b, hi_eq);
        let s2 = tp.fst_pair_step(l, byte, byte, b2, b3);
        tp.trans(s1, s2)
    };
    let e_b3 = {
        let s1 = tp.app_eq(snd_b, hi_eq);
        let s2 = tp.snd_pair_step(l, byte, byte, b2, b3);
        tp.trans(s1, s2)
    };
    let _ = (mk_fst, mk_snd);
    Ok([e_b0, e_b1, e_b2, e_b3])
}

#[cfg(test)]
mod tests {
    use super::*;
    use archive_theories::chkvm::admit_chkvm_v2;

    #[test]
    fn cf_num_theorems_and_evaluators_admit_0x07() -> Result<(), String> {
        let mut core = Core::in_memory();
        let chkvm = admit_chkvm_v2(&mut core).map_err(|e| format!("admit_chkvm_v2: {e}"))?;
        let prov = &chkvm.prov_holw;
        let num = admit_cf_num_theorems(&mut core, prov)?;
        for &h in &[
            num.bit0_def,
            num.bit1_def,
            num.add_b1_b1,
            num.mul_b1_l,
            num.byte_to_nat_b8,
            num.pow2_64_eq_num,
            num.vm_mem_bytes_eq_num,
            num.max_chk_env_eq_num,
        ] {
            let thm = core
                .kernel()
                .get_thm(&h)
                .ok_or_else(|| "thm missing in kernel".to_string())?;
            assert!(thm.hyps.is_empty());
            assert_eq!(thm.used_axioms.0 & !0x07, 0);
        }

        // Exercise binary arithmetic + byte/word32 unpacking on non-trivial u64 values.
        let mut a = TheoryArena::new();
        register_cf_num_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let _ = prove_cf_add(&mut tp, prov, &num, 136, 4096);
        let _ = prove_cf_mul(&mut tp, prov, &num, 65_536, 128);
        let _ = prove_cf_lt(&mut tp, prov, &num, 136, 4_194_304)?;
        let _ = prove_cf_sub(&mut tp, prov, &num, 5000, 136)?;
        let _ = prove_cf_neq(&mut tp, prov, &num, 22, 17)?;
        let _ = prove_cf_div_mod(&mut tp, prov, &num, 0x73, 16)?;
        let _ = prove_cf_byte_to_nat(&mut tp, prov, &num, 0xFE);
        let w_eq = prove_cf_word32_unpack(&mut tp, &num, [22, 1, 0, 0]);
        let _ = unpack_word32_byte_eqs(&mut tp, &prov.nat_list.logic, w_eq)?;
        let th_h = admit_tp(&mut core, &tp, "cf_num_smoke")?;
        let thm = core
            .kernel()
            .get_thm(&th_h)
            .ok_or_else(|| "smoke missing in kernel".to_string())?;
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !0x07, 0);
        Ok(())
    }
}
