//! Verified narrow DetWasm emitters for PR-29 Artifact-1 fragment checkers.
//!
//! Included cleanly into `archive-provers` via `#[path = "../../checkers/decider_wasm_emitters.rs"]`.
//! Every emitted checker is strictly an **untrusted Artifact-1 executable decider**:
//! returning `VmOutcome::Ok(Some(Val::I32(1)))` NEVER grants logical authority on its
//! own without a `Core`-admitted Artifact-2 HOL-W soundness theorem and checked
//! fragment membership proofs.

use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, ParseError, VmOutcome};
use holw_sdk::WasmBuilder;

/// Packs two 8-bit `(mask, bias)` pairs into a 32-bit DetWasm input word.
#[inline]
pub const fn pack_bv8_mask_bias_pair(m1: u8, c1: u8, m2: u8, c2: u8) -> u32 {
    (m1 as u32) | ((c1 as u32) << 8) | ((m2 as u32) << 16) | ((c2 as u32) << 24)
}

/// Packs two degree-<=2 `Z/32Z` coefficient triples `(c0, c1, c2)` and `(d0, d1, d2)`
/// (each in `0..32`, 5 bits each = 30 bits total) into one 32-bit DetWasm input word.
#[inline]
pub const fn pack_quad_z32_pair(c0: u32, c1: u32, c2: u32, d0: u32, d1: u32, d2: u32) -> u32 {
    (c0 & 31)
        | ((c1 & 31) << 5)
        | ((c2 & 31) << 10)
        | ((d0 & 31) << 15)
        | ((d1 & 31) << 20)
        | ((d2 & 31) << 25)
}

/// Emits a verified narrow DetWasm checker for Fragment 1 (`xor_affine_bv8`),
/// probing the 9 canonical GF(2)^8 basis inputs `{0, 1, 2, 4, 8, 16, 32, 64, 128}`.
///
/// Returns `1` iff both packed affine maps agree on all 9 basis probes, else `0`.
pub fn emit_xor_affine_bv8_basis_checker_wasm() -> Result<Vec<u8>, ParseError> {
    let mut wb = WasmBuilder::with_export("check");
    // Locals:
    // 0: packed param
    // 1: m1, 2: c1, 3: m2, 4: c2, 5: acc (1 if all probes equal so far)
    wb.local_i32s(5);

    wb.local_get(0).i32_const(255).i32_and().local_set(1);
    wb.local_get(0)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(2);
    wb.local_get(0)
        .i32_const(16)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(3);
    wb.local_get(0)
        .i32_const(24)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(4);
    wb.i32_const(1).local_set(5);

    for probe in [0i32, 1, 2, 4, 8, 16, 32, 64, 128] {
        // lhs = ((probe & m1) ^ c1) & 255
        wb.i32_const(probe)
            .local_get(1)
            .i32_and()
            .local_get(2)
            .i32_xor()
            .i32_const(255)
            .i32_and();
        // rhs = ((probe & m2) ^ c2) & 255
        wb.i32_const(probe)
            .local_get(3)
            .i32_and()
            .local_get(4)
            .i32_xor()
            .i32_const(255)
            .i32_and();
        wb.i32_eq().local_get(5).i32_and().local_set(5);
    }

    wb.local_get(5);
    wb.finish_verified()
}

/// Emits a verified narrow DetWasm checker for Fragment 2 (`quad_poly_mod32`),
/// probing the minimal 3-element Newton separating set `{0, 1, 2}` over `Z/32Z`.
///
/// Returns `1` iff both packed quadratic polynomials agree mod 32 at `x = 0, 1, 2`, else `0`.
pub fn emit_quad_poly_mod32_checker_wasm() -> Result<Vec<u8>, ParseError> {
    let mut wb = WasmBuilder::with_export("check");
    // Locals: 0=packed, 1=c0, 2=c1, 3=c2, 4=d0, 5=d1, 6=d2, 7=acc
    wb.local_i32s(7);

    wb.local_get(0).i32_const(31).i32_and().local_set(1);
    wb.local_get(0)
        .i32_const(5)
        .i32_shr_u()
        .i32_const(31)
        .i32_and()
        .local_set(2);
    wb.local_get(0)
        .i32_const(10)
        .i32_shr_u()
        .i32_const(31)
        .i32_and()
        .local_set(3);
    wb.local_get(0)
        .i32_const(15)
        .i32_shr_u()
        .i32_const(31)
        .i32_and()
        .local_set(4);
    wb.local_get(0)
        .i32_const(20)
        .i32_shr_u()
        .i32_const(31)
        .i32_and()
        .local_set(5);
    wb.local_get(0)
        .i32_const(25)
        .i32_shr_u()
        .i32_const(31)
        .i32_and()
        .local_set(6);
    wb.i32_const(1).local_set(7);

    for x in [0i32, 1, 2] {
        // lhs = (c0 + c1*x + c2*x*x) & 31
        wb.local_get(1)
            .local_get(2)
            .i32_const(x)
            .i32_mul()
            .i32_add()
            .local_get(3)
            .i32_const(x * x)
            .i32_mul()
            .i32_add()
            .i32_const(31)
            .i32_and();
        // rhs = (d0 + d1*x + d2*x*x) & 31
        wb.local_get(4)
            .local_get(5)
            .i32_const(x)
            .i32_mul()
            .i32_add()
            .local_get(6)
            .i32_const(x * x)
            .i32_mul()
            .i32_add()
            .i32_const(31)
            .i32_and();
        wb.i32_eq().local_get(7).i32_and().local_set(7);
    }

    wb.local_get(7);
    wb.finish_verified()
}

/// Emits a verified narrow DetWasm checker for Fragment 3 (`mask_xor_bv8`),
/// probing ONLY the 2 extremal Boolean-lattice endpoints `{0x00, 0xFF}`.
///
/// Returns `1` iff both packed `(m, c)` maps agree at `0` and `255`, else `0`.
pub fn emit_mask_xor_bv8_checker_wasm() -> Result<Vec<u8>, ParseError> {
    let mut wb = WasmBuilder::with_export("check");
    wb.local_i32s(5);

    wb.local_get(0).i32_const(255).i32_and().local_set(1);
    wb.local_get(0)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(2);
    wb.local_get(0)
        .i32_const(16)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(3);
    wb.local_get(0)
        .i32_const(24)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(4);
    wb.i32_const(1).local_set(5);

    for probe in [0i32, 255] {
        wb.i32_const(probe)
            .local_get(1)
            .i32_and()
            .local_get(2)
            .i32_xor()
            .i32_const(255)
            .i32_and();
        wb.i32_const(probe)
            .local_get(3)
            .i32_and()
            .local_get(4)
            .i32_xor()
            .i32_const(255)
            .i32_and();
        wb.i32_eq().local_get(5).i32_and().local_set(5);
    }

    wb.local_get(5);
    wb.finish_verified()
}

/// Emits a real narrow DetWasm module that unconditionally returns
/// `VmOutcome::Ok(Some(Val::I32(1)))` (for Negative Control 3: uncertified Wasm checker).
pub fn emit_uncertified_always_one_checker_wasm() -> Result<Vec<u8>, ParseError> {
    let mut wb = WasmBuilder::with_export("check");
    wb.i32_const(1);
    wb.finish_verified()
}

/// Parses and executes a DetWasm checker module on a 4-byte little-endian `u32` input.
pub fn run_fragment_checker_wasm(
    wasm_bytes: &[u8],
    packed_arg: u32,
    fuel: u64,
) -> Result<(VmOutcome, u64), ParseError> {
    let module = parse_det_wasm(wasm_bytes)?;
    let res = eval_module_bytes(&module, &packed_arg.to_le_bytes(), fuel);
    Ok((res.outcome, res.fuel_used))
}
