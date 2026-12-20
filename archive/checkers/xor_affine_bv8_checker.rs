#![no_std]

//! Untrusted Artifact 1 checker source for Fragment 1 (`xor_affine_bv8`, PR-29).
//!
//! Checks equivalence of two packed 8-bit XOR-affine maps `f(x) = (x & m) ^ c`
//! on the minimal 9-element GF(2)^8 basis `{0, 1, 2, 4, 8, 16, 32, 64, 128}`.
//! Grants ZERO logical authority without `archive/theories::deciders::xor_affine_bv8_sound`
//! and checked HOL-W fragment membership proofs.

fn eval_affine(mask: u32, bias: u32, x: u32) -> u32 {
    ((x & mask) ^ bias) & 255
}

pub fn check(packed: u32) -> u32 {
    let m1: u32 = packed & 255;
    let c1: u32 = (packed >> 8) & 255;
    let m2: u32 = (packed >> 16) & 255;
    let c2: u32 = (packed >> 24) & 255;
    let mut ok: u32 = 1;
    if eval_affine(m1, c1, 0) != eval_affine(m2, c2, 0) {
        ok = 0;
    }
    let mut bit: u32 = 1;
    while bit < 256 {
        if eval_affine(m1, c1, bit) != eval_affine(m2, c2, bit) {
            ok = 0;
        }
        bit = bit << 1;
    }
    ok
}
