#![no_std]

//! Untrusted Artifact 1 checker source for Fragment 2 (`quad_poly_mod32`, PR-29).
//!
//! Checks equivalence of two packed degree-<=2 polynomials over `Z/32Z`:
//! `p(x) = (c0 + c1*x + c2*x^2) mod 32` and `q(x) = (d0 + d1*x + d2*x^2) mod 32`
//! on the minimal 3-probe Newton separating set `{0, 1, 2}`.
//! Grants ZERO logical authority without `archive/theories::deciders::quad_poly_mod32_sound`
//! and checked HOL-W fragment membership proofs.

fn eval_quad(c0: u32, c1: u32, c2: u32, x: u32) -> u32 {
    (c0 + c1 * x + c2 * x * x) & 31
}

pub fn check(packed: u32) -> u32 {
    let c0: u32 = packed & 31;
    let c1: u32 = (packed >> 5) & 31;
    let c2: u32 = (packed >> 10) & 31;
    let d0: u32 = (packed >> 15) & 31;
    let d1: u32 = (packed >> 20) & 31;
    let d2: u32 = (packed >> 25) & 31;
    let mut ok: u32 = 1;
    let mut x: u32 = 0;
    while x < 3 {
        if eval_quad(c0, c1, c2, x) != eval_quad(d0, d1, d2, x) {
            ok = 0;
        }
        x = x + 1;
    }
    ok
}
