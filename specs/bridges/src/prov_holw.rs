//! Kernel-pinned `Prov_HOLW` reflection bridge constants, layout specs, and term builders.
//!
//! All IDs in `0x300B_0000..=0x300B_00FF` and `PROV_HOLW_PIN_HEX` are audited against
//! `core/src/pins.rs`. Derived soundness and induction proofs live in `archive/theories/`.

use holw_core::hol::{HolArena, TermId, TypeId, CONST_PACK_WCHK_INPUT};

/// Pinned `HOLW-DEFINITIONS-V1` SHA-256 digest checked by `core/src/pins.rs::prov`.
pub const PROV_HOLW_PIN_HEX: &str =
    "95eef4517e687a50c5d25ce06c52c2ab89f1e741468c39140af28f20eada5081";

/// Canonical `WCHK` input framing sizes (`claim_hash[32] || claim_len[4] || cert_len[4]`).
pub const WCHK_CLAIM_HASH_BYTES: usize = 32;
pub const WCHK_LEN_FIELD_BYTES: usize = 4;
pub const WCHK_HEADER_BYTES: usize = WCHK_CLAIM_HASH_BYTES + 2 * WCHK_LEN_FIELD_BYTES;

/// Witnessed `DefType` enumerating HOL-W primitive inference rule tags (`0..=15`).
pub const TY_HOLW_RULE: u32 = 0x300B_0000;
pub const C_IS_HOLW_RULE_REP: u32 = 0x300B_0001;
pub const C_ABS_HOLW_RULE: u32 = 0x300B_0002;
pub const C_REP_HOLW_RULE: u32 = 0x300B_0003;

// Structured derivation tree constructors (`HolDeriv = List<Bool> -> Pair<Nat, Bytes>`)
pub const C_BPATH_HEAD: u32 = 0x300B_0004;
pub const C_BPATH_TAIL: u32 = 0x300B_0005;
pub const C_DERIV_ATOM: u32 = 0x300B_0006;
pub const C_DERIV_UN: u32 = 0x300B_0007;
pub const C_DERIV_BIN: u32 = 0x300B_0008;
pub const C_DERIV_TAG: u32 = 0x300B_0009;
/// Real canonical conclusion extractor: `C_ENCODE_DERIV := \d:HolDeriv. SND (d NIL)`.
pub const C_ENCODE_DERIV: u32 = 0x300B_000A;

/// Canonical closed `Bytes` witness formula for `Refl` (provable in `Prov_HOLW`).
pub const HOLW_REFL_WITNESS_BYTES: &[u8] = b"HOLW:REFL";
/// Canonical closed `Bytes` sentinel excluded from `Prov_HOLW` rules.
pub const HOLW_FALSE_SENTINEL_BYTES: &[u8] = b"HOLW:FALSE";

// 10 injective primitive HOL-W inference rule constructors over `HolDeriv` (tags 1..=10)
pub const C_RULE_REFL: u32 = 0x300B_0010;
pub const C_RULE_TRANS: u32 = 0x300B_0011;
pub const C_RULE_MK_COMB: u32 = 0x300B_0012;
pub const C_RULE_ABS: u32 = 0x300B_0013;
pub const C_RULE_BETA: u32 = 0x300B_0014;
pub const C_RULE_ASSUME: u32 = 0x300B_0015;
pub const C_RULE_EQ_MP: u32 = 0x300B_0016;
pub const C_RULE_DEDUCT_ANTISYM: u32 = 0x300B_0017;
pub const C_RULE_INST_TYPE: u32 = 0x300B_0018;
pub const C_RULE_INST_TERM: u32 = 0x300B_0019;

// 6 injective foundational axiom base-case constructors over `HolDeriv` (tags 11..=16)
pub const C_AX_BASE_ETA: u32 = 0x300B_0020;
pub const C_AX_BASE_CHOICE: u32 = 0x300B_0021;
pub const C_AX_BASE_INFINITY: u32 = 0x300B_0022;
pub const C_AX_BASE_WASM_REFL: u32 = 0x300B_0023;
pub const C_AX_BASE_WASM_SMALL_STEP: u32 = 0x300B_0024;
pub const C_AX_BASE_WASM_BRIDGE: u32 = 0x300B_0025;

// Inductive provability and relative soundness predicates
pub const C_PROV_DERIV: u32 = 0x300B_002F;
pub const C_PROV_HOLW_CLOSED: u32 = 0x300B_0030;
pub const C_PROV_HOLW: u32 = 0x300B_0031;
pub const C_K0_PROV_HOLW: u32 = 0x300B_0032;
pub const C_PACK_CHECK_INPUT: u32 = 0x300B_0033;
pub const C_DETVM_ACCEPTS: u32 = 0x300B_0034;
pub const C_CHECKER_SOUND: u32 = 0x300B_0035;
pub const C_CHECKER_SIMULATES: u32 = 0x300B_0036;
pub const C_CHECKER_BYTE_REFINES: u32 = 0x300B_0037;
pub const C_CHECKER_SIM_REFINES: u32 = 0x300B_0038;

// Witnessed structured check envelope (`CheckEnvelope ~= Pair<Bytes, Bytes>`)
pub const TY_CHECK_ENVELOPE: u32 = 0x300B_0040;
pub const C_IS_CHECK_ENVELOPE_REP: u32 = 0x300B_0041;
pub const C_ABS_CHECK_ENVELOPE: u32 = 0x300B_0042;
pub const C_REP_CHECK_ENVELOPE: u32 = 0x300B_0043;
pub const C_MK_ENVELOPE: u32 = 0x300B_0044;
pub const C_ENVELOPE_CLAIM: u32 = 0x300B_0045;
pub const C_ENVELOPE_CERT: u32 = 0x300B_0046;
pub const C_ENCODE_ENVELOPE: u32 = 0x300B_0047;

// 34-probe polynomial equivalence fragment (`deg <= 32` over `U32` / `WASM_STEP`)
pub const C_POLY34_AGREES: u32 = 0x300B_0060;
pub const C_POLY34_CERT_SPEC: u32 = 0x300B_0061;
pub const C_IS_ABS_U32: u32 = 0x300B_0062;
pub const C_AST_PARSE_CLOSED: u32 = 0x300B_0063;
pub const C_AST_PARSE: u32 = 0x300B_0064;
pub const C_POLY34_CLAIM_VALID: u32 = 0x300B_0065;

/// Number of distinguishing probes in `C_POLY34_AGREES` (`0..34`).
pub const POLY34_PROBE_COUNT: u32 = 34;

fn mk_app2(a: &mut HolArena, f: TermId, x: TermId, y: TermId) -> TermId {
    let fx = a.mk_app(f, x);
    a.mk_app(fx, y)
}

fn mk_app3(a: &mut HolArena, f: TermId, x: TermId, y: TermId, z: TermId) -> TermId {
    let fxy = mk_app2(a, f, x, y);
    a.mk_app(fxy, z)
}

fn mk_app_many(a: &mut HolArena, mut f: TermId, args: &[TermId]) -> TermId {
    for &arg in args {
        f = a.mk_app(f, arg);
    }
    f
}

pub fn ty_holw_rule(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_HOLW_RULE, Vec::new())
}

pub fn ty_check_envelope(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_CHECK_ENVELOPE, Vec::new())
}

pub fn ty_ast_pred(a: &mut HolArena) -> TypeId {
    let tu32 = a.ty_u32();
    let b = a.ty_bool();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let fn_b = a.ty_fun(u32_u32, b);
    let u32_fn_b = a.ty_fun(tu32, fn_b);
    a.ty_fun(tu32, u32_fn_b)
}

pub fn mk_prov_deriv_app(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_PROV_DERIV);
    a.mk_app(c, d)
}

pub fn mk_prov_holw_app(a: &mut HolArena, phi: TermId) -> TermId {
    let c = a.mk_const0(C_PROV_HOLW);
    a.mk_app(c, phi)
}

pub fn mk_pack_wchk_app(a: &mut HolArena, pi: TermId, phi: TermId) -> TermId {
    let c = a.mk_const0(CONST_PACK_WCHK_INPUT);
    mk_app2(a, c, pi, phi)
}

pub fn mk_detvm_accepts_app(
    a: &mut HolArena,
    k: TermId,
    pi: TermId,
    phi: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const0(C_DETVM_ACCEPTS);
    mk_app_many(a, c, &[k, pi, phi, fuel])
}

pub fn mk_checker_sound_app(a: &mut HolArena, k: TermId) -> TermId {
    let c = a.mk_const0(C_CHECKER_SOUND);
    a.mk_app(c, k)
}

pub fn mk_checker_simulates_app(a: &mut HolArena, k_new: TermId, k_old: TermId) -> TermId {
    let c = a.mk_const0(C_CHECKER_SIMULATES);
    mk_app2(a, c, k_new, k_old)
}

pub fn mk_checker_byte_refines_app(a: &mut HolArena, k: TermId, spec: TermId) -> TermId {
    let c = a.mk_const0(C_CHECKER_BYTE_REFINES);
    mk_app2(a, c, k, spec)
}

pub fn mk_checker_sim_refines_app(
    a: &mut HolArena,
    k_new: TermId,
    k_old: TermId,
    spec: TermId,
) -> TermId {
    let c = a.mk_const0(C_CHECKER_SIM_REFINES);
    mk_app3(a, c, k_new, k_old, spec)
}

pub fn mk_poly34_agrees_app(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_POLY34_AGREES);
    mk_app2(a, c, p, q)
}
