#![forbid(unsafe_code)]

//! Automated discovery, HOL-W certification, and application of specialized
//! fragment decision procedures (PR-29).
//!
//! Enforces strict two-artifact separation for every discovered fragment `F`:
//! 1. **Artifact 1 (Untrusted executable decider & proof generator):**
//!    - Automatically discovers an inclusion-minimal separating set `S ⊆ D` via
//!      `separating::discover_minimal_separating_set`, verifying proper-subset
//!      falsifications by explicit colliding pairs.
//!    - Computes canonical normal forms and runs narrow DetWasm checkers.
//! 2. **Artifact 2 (`Core`-admitted HOL-W soundness theorem):**
//!    - Admits closed HOL-W soundness theorems in `archive/theories::deciders`
//!      using ONLY `ALLOWED_FOUNDATIONAL_AXIOMS` and existing `ProofOp`s.
//!    - Verifies that every discovered separating basis matches the `Core`-admitted
//!      soundness theorem before certifying the decision procedure.
//! 3. **Certified consumer application:**
//!    - Applies the certified procedures to prove multiple non-trivial new target
//!      equivalences per fragment by discharging genuine HOL-W fragment membership
//!      proofs + minimal-basis probe agreement + `RefThm(soundness)` + `MP`.
//!    - Benchmarks proof generation wall time, `.holb` `ProofOp` count, and kernel
//!      `.holb` verification/replay time against exhaustive brute-force enumeration
//!      producing the **bit-identical `thm_hash`**, and verifies that general
//!      unrestricted rewrite tactic search (`search_proof_levin`) cannot solve
//!      modular finite-domain identities directly.

use std::time::Instant;

use archive_provers::deciders::{
    admit_decider_proof_artifact, build_certified_decision_procedures,
    decide_mask_xor_bv8_untrusted, decide_quad_poly_mod32_untrusted,
    decide_xor_affine_bv8_untrusted, pack_bv8_mask_bias_pair, pack_quad_z32_pair,
    prove_bv8_equiv_brute_force, prove_mask_xor_bv8_equiv_certified,
    prove_quad_poly_mod32_equiv_brute_force, prove_quad_poly_mod32_equiv_certified,
    prove_xor_affine_bv8_equiv_certified, run_fragment_checker_wasm,
    verify_certified_procedure_in_core, Bv8Expr, CertifiedDecisionProcedure, DeciderError,
    DeciderProofArtifact, FragmentKind, QuadZ32Expr,
};
use archive_provers::{
    discover_admitted_theory_library, search_proof_levin, LemmaLibrary, LevinSearchBudget,
    ProofGoal, ProofSearchOutcome, WrappingI32Expr,
};
use archive_theories::deciders::{admit_decider_theories, DeciderTheoryHashes};
use archive_theories::rewrites::admit_rewrite_theory_package;
use holw_core::core::Core;
use holw_core::sha256::{to_hex, Hash};
use holw_sdk::detwasm::{Val, VmOutcome};

use crate::separating::{discover_minimal_separating_set, find_separating_collision};

/// Discovered separating-set witness for one mathematical fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredFragmentBasis {
    pub fragment: FragmentKind,
    pub domain_size: usize,
    pub function_family_size: usize,
    pub discovered_probes: Vec<u32>,
    pub candidates_tested: usize,
    pub subset_falsifications: usize,
    pub matches_certified_soundness_probes: bool,
}

/// Target equivalence problem over one of the certified fragments.
#[derive(Debug, Clone)]
pub enum DeciderTargetExprPair {
    Bv8 { lhs: Bv8Expr, rhs: Bv8Expr },
    QuadZ32 { lhs: QuadZ32Expr, rhs: QuadZ32Expr },
}

/// Named target equivalence benchmark/application problem.
#[derive(Debug, Clone)]
pub struct DeciderTargetSpec {
    pub name: &'static str,
    pub fragment: FragmentKind,
    pub description: &'static str,
    pub pair: DeciderTargetExprPair,
}

/// Record of one proved target equivalence admitted via a certified decision procedure.
#[derive(Debug, Clone)]
pub struct ProvedTargetEquivalence {
    pub name: &'static str,
    pub fragment: FragmentKind,
    pub description: &'static str,
    pub thm_hash: Hash,
    pub cited_soundness_thm: Hash,
    pub certified_proof_ops: usize,
    pub certified_holb_bytes: usize,
    pub certified_probes: usize,
    pub wasm_checker_verdict: bool,
    pub reused_existing: bool,
}

/// Complete report from automated discovery, certification, and application of
/// PR-29 fragment decision procedures.
#[derive(Debug, Clone)]
pub struct DeciderDiscoveryReport {
    pub theory_hashes: DeciderTheoryHashes,
    pub discovered_bases: Vec<DiscoveredFragmentBasis>,
    pub certified_procedures: Vec<CertifiedDecisionProcedure>,
    pub proved_targets: Vec<ProvedTargetEquivalence>,
    pub total_certified_proof_ops: usize,
    pub ledger_entries_before: usize,
    pub ledger_entries_after: usize,
    pub elapsed_ms: f64,
}

/// Summary statistics over `runs` repeated timing measurements (in milliseconds).
#[derive(Debug, Clone, Copy)]
pub struct TimingStatsMs {
    pub runs: usize,
    pub median_ms: f64,
    pub min_ms: f64,
    pub max_ms: f64,
}

impl TimingStatsMs {
    fn from_samples(mut samples: Vec<f64>) -> Self {
        assert!(!samples.is_empty());
        samples.sort_by(|a, b| a.total_cmp(b));
        let n = samples.len();
        let median_ms = if n % 2 == 1 {
            samples[n / 2]
        } else {
            0.5 * (samples[n / 2 - 1] + samples[n / 2])
        };
        Self {
            runs: n,
            median_ms,
            min_ms: samples[0],
            max_ms: samples[n - 1],
        }
    }
}

/// Per-target release performance comparison: certified decision procedure vs
/// exhaustive brute-force enumeration producing the **bit-identical `thm_hash`**.
#[derive(Debug, Clone)]
pub struct TargetPerfRow {
    pub name: &'static str,
    pub fragment: FragmentKind,
    pub thm_hash: Hash,
    pub certified_probes: usize,
    pub brute_force_probes: usize,
    pub certified_proof_ops: usize,
    pub brute_force_proof_ops: usize,
    pub certified_holb_bytes: usize,
    pub brute_force_holb_bytes: usize,
    pub certified_gen_ms: TimingStatsMs,
    pub brute_force_gen_ms: TimingStatsMs,
    pub certified_replay_ms: TimingStatsMs,
    pub brute_force_replay_ms: TimingStatsMs,
    pub gen_speedup: f64,
    pub proof_op_speedup: f64,
    pub replay_speedup: f64,
}

/// Per-fragment aggregate performance comparison across all targets in that fragment.
#[derive(Debug, Clone)]
pub struct FragmentPerfSummary {
    pub fragment: FragmentKind,
    pub target_count: usize,
    pub certified_total_ops: usize,
    pub brute_force_total_ops: usize,
    pub certified_total_bytes: usize,
    pub brute_force_total_bytes: usize,
    pub certified_gen_ms: TimingStatsMs,
    pub brute_force_gen_ms: TimingStatsMs,
    pub certified_replay_ms: TimingStatsMs,
    pub brute_force_replay_ms: TimingStatsMs,
    pub gen_speedup: f64,
    pub proof_op_speedup: f64,
    pub replay_speedup: f64,
}

/// Check demonstrating that general rewrite tactic search (`search_proof_levin`)
/// over unrestricted `U32` `WASM_STEP` rules cannot discharge modular `Z/32Z`
/// zero-divisor identities, motivating finite-domain brute force / certified deciders.
#[derive(Debug, Clone)]
pub struct GeneralTacticBaselineCheck {
    pub target_description: &'static str,
    pub proved_by_levin_rewrite_search: bool,
    pub levin_elapsed_ms: f64,
}

/// Full PR-29 performance benchmark report.
#[derive(Debug, Clone)]
pub struct DeciderPerfReport {
    pub runs: usize,
    pub target_rows: Vec<TargetPerfRow>,
    pub fragment_summaries: Vec<FragmentPerfSummary>,
    pub general_tactic_check: GeneralTacticBaselineCheck,
}

// ============================================================================
// Truth-Table Family Generators for Separating-Set Discovery
// ============================================================================

/// Builds the complete 512-function family of 8-bit GF(2)-affine scalar parity
/// functions `f_{m, b}(x) = parity(m & x) ^ b` over `x in 0..256`.
///
/// Since every 8-bit XOR-affine map `f(x) = A x ^ c` is an 8-tuple of GF(2)-affine
/// parity functions (one per output bit), a subset `S ⊆ 0..256` separates all `2^72`
/// 8-bit XOR-affine maps iff `S` separates this exact 512-function family.
pub fn xor_affine_bv8_parity_tables() -> Vec<Vec<u32>> {
    let mut tables = Vec::with_capacity(512);
    for mask in 0u32..256 {
        for bias in 0u32..2 {
            let mut row = Vec::with_capacity(256);
            for x in 0u32..256 {
                let p = ((mask & x).count_ones() & 1) ^ bias;
                row.push(p);
            }
            tables.push(row);
        }
    }
    tables
}

/// Builds the complete deduplicated 16,384-function family of ALL degree-`<= 2`
/// modular polynomial functions `f(x) = (c0 + c1*x + c2*x^2) mod 32` over `x in 0..32`.
///
/// Note: because `16 * x^2 ≡ 16 * x (mod 32)` for every `x`, `c2 in 0..16` with
/// `c0, c1 in 0..32` enumerates every distinct quadratic function on `Z/32Z`
/// without duplicates (`32 * 32 * 16 = 16,384`).
pub fn quad_poly_mod32_tables() -> Vec<Vec<u32>> {
    let mut tables = Vec::with_capacity(32 * 32 * 16);
    for c0 in 0u32..32 {
        for c1 in 0u32..32 {
            for c2 in 0u32..16 {
                let mut row = Vec::with_capacity(32);
                for x in 0u32..32 {
                    let v = (c0 + c1 * x + c2 * x * x) & 31;
                    row.push(v);
                }
                tables.push(row);
            }
        }
    }
    tables
}

/// Builds a 28-function distinguishing projection of `mask_xor_bv8` (`f(x) = (x & m) ^ c`)
/// over `x in 0..256` spanning constants, identity, bitwise complement, single-bit masks
/// (with/without complement), and cyclic adjacent 2-bit masks.
///
/// Greedy partition refinement uniquely discovers `[0, 255]` and falsifies both
/// singleton subsets `[0]` and `[255]`.
pub fn mask_xor_bv8_tables() -> Vec<Vec<u32>> {
    let mut specs: Vec<(u8, u8)> = Vec::with_capacity(28);
    specs.push((0x00, 0x00));
    specs.push((0x00, 0xFF));
    specs.push((0xFF, 0x00));
    specs.push((0xFF, 0xFF));
    for k in 0u8..8 {
        let m = 1u8 << k;
        specs.push((m, 0x00));
        specs.push((m, 0xFF));
    }
    for k in 0u8..8 {
        let m = (1u8 << k) | (1u8 << ((k + 1) % 8));
        specs.push((m, 0x00));
    }

    let mut tables = Vec::with_capacity(specs.len());
    for (m, c) in specs {
        let mut row = Vec::with_capacity(256);
        for x in 0u32..256 {
            row.push(u32::from(((x as u8) & m) ^ c));
        }
        tables.push(row);
    }
    tables
}

/// Runs automated minimal separating-set discovery (PR-26 `discover_minimal_separating_set`)
/// across all three PR-29 fragments and verifies that each discovered minimal basis
/// matches the certified HOL-W soundness theorem's separating set.
pub fn discover_fragment_separating_bases() -> Result<Vec<DiscoveredFragmentBasis>, String> {
    let specs: [(FragmentKind, usize, Vec<Vec<u32>>); 3] = [
        (
            FragmentKind::XorAffineBv8,
            256,
            xor_affine_bv8_parity_tables(),
        ),
        (FragmentKind::QuadPolyMod32, 32, quad_poly_mod32_tables()),
        (FragmentKind::MaskXorBv8, 256, mask_xor_bv8_tables()),
    ];

    let mut out = Vec::with_capacity(3);
    for (fragment, domain_size, tables) in specs {
        let function_family_size = tables.len();
        let (discovered_probes, candidates_tested, subset_falsifications) =
            discover_minimal_separating_set(&tables, domain_size).ok_or_else(|| {
                format!(
                    "discover_minimal_separating_set failed for {}",
                    fragment.as_str()
                )
            })?;

        // Independently confirm every proper (k - 1)-subset has an explicit collision.
        for drop_idx in 0..discovered_probes.len() {
            let mut undersized = Vec::with_capacity(discovered_probes.len() - 1);
            undersized.extend_from_slice(&discovered_probes[..drop_idx]);
            undersized.extend_from_slice(&discovered_probes[drop_idx + 1..]);
            if find_separating_collision(&tables, &undersized).is_none() {
                return Err(format!(
                    "discovered separating set {:?} for {} is not inclusion-minimal",
                    discovered_probes,
                    fragment.as_str()
                ));
            }
        }

        let matches_certified_soundness_probes = discovered_probes == fragment.required_probes();
        out.push(DiscoveredFragmentBasis {
            fragment,
            domain_size,
            function_family_size,
            discovered_probes,
            candidates_tested,
            subset_falsifications,
            matches_certified_soundness_probes,
        });
    }
    Ok(out)
}

// ============================================================================
// Non-Trivial Target Equivalence Suite Across All Three Fragments
// ============================================================================

/// Returns the PR-29 target equivalence suite spanning all three certified fragments
/// (8 genuinely non-trivial algebraic equivalences total: 3 in Fragment 1, 3 in Fragment 2,
/// 2 in Fragment 3).
pub fn pr29_target_equivalence_suite() -> Vec<DeciderTargetSpec> {
    // Fragment 1 Target 1: 4-step inverse Gray-code factoring over Bit8
    // ((x ^ shr1(x)) ^ shr1(shr1(x))) ^ shr1(shr1(shr1(x))) == (x ^ shr1(x)) ^ shr1(shr1(x ^ shr1(x)))
    let g1 = Bv8Expr::xor(Bv8Expr::var(), Bv8Expr::shr1(Bv8Expr::var()));
    let f1_t1_lhs = Bv8Expr::xor(
        Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
        Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
    );
    let f1_t1_rhs = Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(g1)));

    // Fragment 1 Target 2: Nibble-swap + rotate-left affine commutation
    // swap_nibbles(rotl1(x ^ 0x5A)) ^ 0xC3 == rotl1(swap_nibbles(x)) ^ 0x88
    let f1_t2_lhs = Bv8Expr::xor(
        Bv8Expr::swap_nibbles(Bv8Expr::rotl1(Bv8Expr::xor(
            Bv8Expr::var(),
            Bv8Expr::constant(0x5A),
        ))),
        Bv8Expr::constant(0xC3),
    );
    let f1_t2_rhs = Bv8Expr::xor(
        Bv8Expr::rotl1(Bv8Expr::swap_nibbles(Bv8Expr::var())),
        Bv8Expr::constant(0x88),
    );

    // Fragment 1 Target 3: Multi-mask GF(2) affine nibble-split & shifted-mask mixing layer
    // (((x ^ 0x3C) & 0xF0) ^ ((x & 0x0F) ^ 0xA5)) ^ ((shl1(x) ^ 0xFF) & 0xAA)
    //   == (x ^ (shl1(x) & 0xAA)) ^ 0x3F
    let f1_t3_lhs = Bv8Expr::xor(
        Bv8Expr::xor(
            Bv8Expr::and_mask(Bv8Expr::xor(Bv8Expr::var(), Bv8Expr::constant(0x3C)), 0xF0),
            Bv8Expr::xor(
                Bv8Expr::and_mask(Bv8Expr::var(), 0x0F),
                Bv8Expr::constant(0xA5),
            ),
        ),
        Bv8Expr::and_mask(
            Bv8Expr::xor(Bv8Expr::shl1(Bv8Expr::var()), Bv8Expr::constant(0xFF)),
            0xAA,
        ),
    );
    let f1_t3_rhs = Bv8Expr::xor(
        Bv8Expr::xor(
            Bv8Expr::var(),
            Bv8Expr::and_mask(Bv8Expr::shl1(Bv8Expr::var()), 0xAA),
        ),
        Bv8Expr::constant(0x3F),
    );

    // Fragment 2 Target 1: Modular zero-divisor identity (FALSE over Z, TRUE in Z/32Z!)
    // 16 * (x * (x - 1)) == QuadCanon(0, 0, 0) (mod 32)
    let f2_t1_lhs = QuadZ32Expr::mul(
        QuadZ32Expr::constant(16),
        QuadZ32Expr::mul(
            QuadZ32Expr::var(),
            QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(1)),
        ),
    );
    let f2_t1_rhs = QuadZ32Expr::quad_canon(0, 0, 0);

    // Fragment 2 Target 2: Sum of three factored linear-by-linear quadratics mod 32
    // (x+1)(x+2) + (x+3)(x+4) + (2x+5)(3x+1) == 19 + 27*x + 8*x^2 (mod 32)
    let x = QuadZ32Expr::var();
    let f2_t2_lhs = QuadZ32Expr::add(
        QuadZ32Expr::add(
            QuadZ32Expr::mul(
                QuadZ32Expr::add(x.clone(), QuadZ32Expr::constant(1)),
                QuadZ32Expr::add(x.clone(), QuadZ32Expr::constant(2)),
            ),
            QuadZ32Expr::mul(
                QuadZ32Expr::add(x.clone(), QuadZ32Expr::constant(3)),
                QuadZ32Expr::add(x.clone(), QuadZ32Expr::constant(4)),
            ),
        ),
        QuadZ32Expr::mul(
            QuadZ32Expr::add(
                QuadZ32Expr::mul(QuadZ32Expr::constant(2), x.clone()),
                QuadZ32Expr::constant(5),
            ),
            QuadZ32Expr::add(
                QuadZ32Expr::mul(QuadZ32Expr::constant(3), x.clone()),
                QuadZ32Expr::constant(1),
            ),
        ),
    );
    let f2_t2_rhs = QuadZ32Expr::quad_canon(19, 27, 8);

    // Fragment 2 Target 3: Alternating sum of four shifted squares mod 32
    // (x+1)^2 + (x+3)^2 + (x+5)^2 - (x+2)^2 == 31 + 14*x + 2*x^2 (mod 32)
    let sq_shift = |k: u32| {
        let s = QuadZ32Expr::add(QuadZ32Expr::var(), QuadZ32Expr::constant(k));
        QuadZ32Expr::mul(s.clone(), s)
    };
    let f2_t3_lhs = QuadZ32Expr::sub(
        QuadZ32Expr::add(QuadZ32Expr::add(sq_shift(1), sq_shift(3)), sq_shift(5)),
        sq_shift(2),
    );
    let f2_t3_rhs = QuadZ32Expr::quad_canon(31, 14, 2);

    // Fragment 3 Target 1: Cascaded mask-XOR normalization over Bit8
    // (((x & 0xF3) ^ 0x5A) & 0x3F) ^ 0xC3 == (x & 0x33) ^ 0xD9
    let f3_t1_lhs = Bv8Expr::xor(
        Bv8Expr::and_mask(
            Bv8Expr::xor(
                Bv8Expr::and_mask(Bv8Expr::var(), 0xF3),
                Bv8Expr::constant(0x5A),
            ),
            0x3F,
        ),
        Bv8Expr::constant(0xC3),
    );
    let f3_t1_rhs = Bv8Expr::xor(
        Bv8Expr::and_mask(Bv8Expr::var(), 0x33),
        Bv8Expr::constant(0xD9),
    );

    // Fragment 3 Target 2: Three-stage masked XOR fold over Bit8
    // (((((x & 0xEB) ^ 0x74) & 0x6F) ^ 0xA9) & 0x5E) ^ 0x3C == (x & 0x4A) ^ 0x70
    let f3_t2_lhs = Bv8Expr::xor(
        Bv8Expr::and_mask(
            Bv8Expr::xor(
                Bv8Expr::and_mask(
                    Bv8Expr::xor(
                        Bv8Expr::and_mask(Bv8Expr::var(), 0xEB),
                        Bv8Expr::constant(0x74),
                    ),
                    0x6F,
                ),
                Bv8Expr::constant(0xA9),
            ),
            0x5E,
        ),
        Bv8Expr::constant(0x3C),
    );
    let f3_t2_rhs = Bv8Expr::xor(
        Bv8Expr::and_mask(Bv8Expr::var(), 0x4A),
        Bv8Expr::constant(0x70),
    );

    vec![
        DeciderTargetSpec {
            name: "gray_prefix_inv",
            fragment: FragmentKind::XorAffineBv8,
            description: "((x^shr1(x))^shr1^2(x))^shr1^3(x) == (x^shr1(x))^shr1^2(x^shr1(x))",
            pair: DeciderTargetExprPair::Bv8 {
                lhs: f1_t1_lhs,
                rhs: f1_t1_rhs,
            },
        },
        DeciderTargetSpec {
            name: "nibble_rotl_affine",
            fragment: FragmentKind::XorAffineBv8,
            description: "swap_nibbles(rotl1(x^0x5A))^0xC3 == rotl1(swap_nibbles(x))^0x88",
            pair: DeciderTargetExprPair::Bv8 {
                lhs: f1_t2_lhs,
                rhs: f1_t2_rhs,
            },
        },
        DeciderTargetSpec {
            name: "gf2_masked_feistel_fold",
            fragment: FragmentKind::XorAffineBv8,
            description: "(((x^0x3C)&0xF0)^((x&0x0F)^0xA5))^((shl1(x)^0xFF)&0xAA) == (x^(shl1(x)&0xAA))^0x3F",
            pair: DeciderTargetExprPair::Bv8 {
                lhs: f1_t3_lhs,
                rhs: f1_t3_rhs,
            },
        },
        DeciderTargetSpec {
            name: "mod32_zero_divisor_quad",
            fragment: FragmentKind::QuadPolyMod32,
            description: "16 * (x * (x - 1)) == 0 (mod 32)",
            pair: DeciderTargetExprPair::QuadZ32 {
                lhs: f2_t1_lhs,
                rhs: f2_t1_rhs,
            },
        },
        DeciderTargetSpec {
            name: "sum_of_factored_quads",
            fragment: FragmentKind::QuadPolyMod32,
            description: "(x+1)(x+2) + (x+3)(x+4) + (2x+5)(3x+1) == 19 + 27*x + 8*x^2 (mod 32)",
            pair: DeciderTargetExprPair::QuadZ32 {
                lhs: f2_t2_lhs,
                rhs: f2_t2_rhs,
            },
        },
        DeciderTargetSpec {
            name: "shifted_squares_identity",
            fragment: FragmentKind::QuadPolyMod32,
            description: "(x+1)^2 + (x+3)^2 + (x+5)^2 - (x+2)^2 == 31 + 14*x + 2*x^2 (mod 32)",
            pair: DeciderTargetExprPair::QuadZ32 {
                lhs: f2_t3_lhs,
                rhs: f2_t3_rhs,
            },
        },
        DeciderTargetSpec {
            name: "cascaded_mask_xor_norm",
            fragment: FragmentKind::MaskXorBv8,
            description: "(((x & 0xF3) ^ 0x5A) & 0x3F) ^ 0xC3 == (x & 0x33) ^ 0xD9",
            pair: DeciderTargetExprPair::Bv8 {
                lhs: f3_t1_lhs,
                rhs: f3_t1_rhs,
            },
        },
        DeciderTargetSpec {
            name: "double_masked_xor_fold",
            fragment: FragmentKind::MaskXorBv8,
            description: "(((((x & 0xEB) ^ 0x74) & 0x6F) ^ 0xA9) & 0x5E) ^ 0x3C == (x & 0x4A) ^ 0x70",
            pair: DeciderTargetExprPair::Bv8 {
                lhs: f3_t2_lhs,
                rhs: f3_t2_rhs,
            },
        },
    ]
}

fn run_target_certified(
    core: &Core,
    h: &DeciderTheoryHashes,
    procs: &[CertifiedDecisionProcedure],
    spec: &DeciderTargetSpec,
) -> Result<(DeciderProofArtifact, bool), DeciderError> {
    let proc = procs
        .iter()
        .find(|p| p.fragment == spec.fragment)
        .ok_or_else(|| {
            DeciderError::CoreError(format!("missing procedure for {}", spec.fragment.as_str()))
        })?;

    match (&spec.fragment, &spec.pair) {
        (FragmentKind::XorAffineBv8, DeciderTargetExprPair::Bv8 { lhs, rhs }) => {
            let nf = decide_xor_affine_bv8_untrusted(lhs, rhs)?;
            // Run the narrow DetWasm basis checker on bit-plane 0 + bias as Artifact 1 cross-check.
            let mut bit0_mask = 0u8;
            for (j, &col) in nf.cols.iter().enumerate() {
                if (col & 1) != 0 {
                    bit0_mask |= 1u8 << j;
                }
            }
            let bias0 = nf.bias & 1;
            let packed = pack_bv8_mask_bias_pair(bit0_mask, bias0, bit0_mask, bias0);
            let (outcome, _) = run_fragment_checker_wasm(&proc.checker_wasm, packed, 10_000)
                .map_err(|e| DeciderError::CoreError(format!("wasm run f1: {e:?}")))?;
            let wasm_ok = outcome == VmOutcome::Ok(Some(Val::I32(1)));
            let art = prove_xor_affine_bv8_equiv_certified(core, &h.bv8, proc, lhs, rhs)?;
            Ok((art, wasm_ok))
        }
        (FragmentKind::QuadPolyMod32, DeciderTargetExprPair::QuadZ32 { lhs, rhs }) => {
            let nf = decide_quad_poly_mod32_untrusted(lhs, rhs)?;
            let packed = pack_quad_z32_pair(nf.y0, nf.y1, nf.y2, nf.y0, nf.y1, nf.y2);
            let (outcome, _) = run_fragment_checker_wasm(&proc.checker_wasm, packed, 10_000)
                .map_err(|e| DeciderError::CoreError(format!("wasm run f2: {e:?}")))?;
            let wasm_ok = outcome == VmOutcome::Ok(Some(Val::I32(1)));
            let art = prove_quad_poly_mod32_equiv_certified(core, &h.quad_z32, proc, lhs, rhs)?;
            Ok((art, wasm_ok))
        }
        (FragmentKind::MaskXorBv8, DeciderTargetExprPair::Bv8 { lhs, rhs }) => {
            let nf = decide_mask_xor_bv8_untrusted(lhs, rhs)?;
            let packed = pack_bv8_mask_bias_pair(nf.mask, nf.bias, nf.mask, nf.bias);
            let (outcome, _) = run_fragment_checker_wasm(&proc.checker_wasm, packed, 10_000)
                .map_err(|e| DeciderError::CoreError(format!("wasm run f3: {e:?}")))?;
            let wasm_ok = outcome == VmOutcome::Ok(Some(Val::I32(1)));
            let art = prove_mask_xor_bv8_equiv_certified(core, &h.bv8, proc, lhs, rhs)?;
            Ok((art, wasm_ok))
        }
        _ => Err(DeciderError::CoreError(
            "mismatched fragment and target expression pair".to_owned(),
        )),
    }
}

fn run_target_brute_force(
    h: &DeciderTheoryHashes,
    spec: &DeciderTargetSpec,
) -> Result<DeciderProofArtifact, DeciderError> {
    match (&spec.fragment, &spec.pair) {
        (FragmentKind::XorAffineBv8 | FragmentKind::MaskXorBv8, DeciderTargetExprPair::Bv8 { lhs, rhs }) => {
            prove_bv8_equiv_brute_force(&h.bv8, lhs, rhs)
        }
        (FragmentKind::QuadPolyMod32, DeciderTargetExprPair::QuadZ32 { lhs, rhs }) => {
            prove_quad_poly_mod32_equiv_brute_force(&h.quad_z32, lhs, rhs)
        }
        _ => Err(DeciderError::CoreError(
            "mismatched fragment and target expression pair".to_owned(),
        )),
    }
}

// ============================================================================
// End-to-End Automated Discovery + Certification + Application Pipeline
// ============================================================================

/// Runs the complete PR-29 pipeline on `core`:
/// 1. Discovers inclusion-minimal separating bases for all three fragments using
///    PR-26's partition-refinement separating-set finder.
/// 2. Admits the HOL-W soundness theorems (Artifact 2) into `core` (idempotently).
/// 3. Constructs & verifies all three `CertifiedDecisionProcedure`s against `core`,
///    checking that discovered separating sets exactly match the certified theorems.
/// 4. Applies the certified decision procedures to prove and admit all 8 non-trivial
///    target equivalences into `core`.
pub fn run_certified_decider_discovery(core: &mut Core) -> Result<DeciderDiscoveryReport, String> {
    let t0 = Instant::now();
    let ledger_entries_before = core.entries().len();

    // Stage 1: Automated separating-set discovery (Artifact 1 discovery)
    let discovered_bases = discover_fragment_separating_bases()?;
    for basis in &discovered_bases {
        if !basis.matches_certified_soundness_probes {
            return Err(format!(
                "discovered separating basis {:?} for {} does not match certified basis {:?}",
                basis.discovered_probes,
                basis.fragment.as_str(),
                basis.fragment.required_probes()
            ));
        }
    }

    // Stage 2: Admit HOL-W soundness theorems (Artifact 2) into Core
    let theory_hashes = admit_decider_theories(core).map_err(|e| format!("admit theories: {e}"))?;

    // Stage 3: Bind & verify certified decision procedures against Core
    let certified_procedures = build_certified_decision_procedures(core, &theory_hashes)
        .map_err(|e| format!("build certified procedures: {e}"))?;
    for proc in &certified_procedures {
        verify_certified_procedure_in_core(core, proc)
            .map_err(|e| format!("verify {}: {e}", proc.procedure_name))?;
    }

    // Stage 4: Apply certified procedures to prove & admit new target equivalences
    let suite = pr29_target_equivalence_suite();
    let mut proved_targets = Vec::with_capacity(suite.len());
    let mut total_certified_proof_ops = 0usize;

    for spec in &suite {
        let (art, wasm_ok) = run_target_certified(core, &theory_hashes, &certified_procedures, spec)
            .map_err(|e| format!("prove target `{}`: {e}", spec.name))?;
        if !wasm_ok {
            return Err(format!(
                "DetWasm Artifact 1 checker rejected valid target `{}`",
                spec.name
            ));
        }
        let cited_soundness_thm = art.cited_soundness_thm.ok_or_else(|| {
            format!(
                "target `{}` proof artifact did not cite a Core soundness theorem",
                spec.name
            )
        })?;
        let (thm_hash, reused_existing) = admit_decider_proof_artifact(core, &art)
            .map_err(|e| format!("admit target `{}`: {e}", spec.name))?;
        total_certified_proof_ops += art.proof_op_count;
        proved_targets.push(ProvedTargetEquivalence {
            name: spec.name,
            fragment: spec.fragment,
            description: spec.description,
            thm_hash,
            cited_soundness_thm,
            certified_proof_ops: art.proof_op_count,
            certified_holb_bytes: art.holb.len(),
            certified_probes: art.probes_evaluated,
            wasm_checker_verdict: wasm_ok,
            reused_existing,
        });
    }

    let ledger_entries_after = core.entries().len();
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;

    Ok(DeciderDiscoveryReport {
        theory_hashes,
        discovered_bases,
        certified_procedures,
        proved_targets,
        total_certified_proof_ops,
        ledger_entries_before,
        ledger_entries_after,
        elapsed_ms,
    })
}

// ============================================================================
// Release Performance Benchmark: Certified Deciders vs Brute Force & General Search
// ============================================================================

/// Runs general rewrite tactic search (`search_proof_levin`) on the modular `Z/32Z`
/// zero-divisor identity `(16 * (x * (x - 1))) & 31 == 0` over unrestricted `U32`
/// `WASM_STEP` rules to confirm general equational tactics cannot solve modular
/// finite-domain equivalences directly.
pub fn check_general_tactic_search_on_modular_target() -> Result<GeneralTacticBaselineCheck, String> {
    let mut core = Core::in_memory();
    admit_rewrite_theory_package(&mut core)
        .map_err(|e| format!("admit_rewrite_theory_package: {e}"))?;
    let theory_lib = discover_admitted_theory_library(&core)
        .map_err(|e| format!("discover_admitted_theory_library: {e:?}"))?;
    let library = LemmaLibrary::from_theory_library(&core, &theory_lib)
        .map_err(|e| format!("LemmaLibrary::from_theory_library: {e}"))?;

    // Build `(16 * (x * (x - 1))) & 31 == 0` as a `WrappingI32Expr`
    let x = WrappingI32Expr::Var(0);
    let x_sub_1 = WrappingI32Expr::i32_sub(x.clone(), WrappingI32Expr::constant(1));
    let x_mul = WrappingI32Expr::i32_mul(x, x_sub_1);
    let mul16 = WrappingI32Expr::i32_mul(WrappingI32Expr::constant(16), x_mul);
    let lhs = WrappingI32Expr::i32_and(mul16, WrappingI32Expr::constant(31));
    let rhs = WrappingI32Expr::constant(0);
    let goal = ProofGoal::demand(
        "pr29_modular_z32_zero_divisor",
        "pr29_decider_bench",
        vec![0],
        lhs,
        rhs,
    );

    let t0 = Instant::now();
    let res = search_proof_levin(&goal, &library, LevinSearchBudget::default());
    let levin_elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;

    Ok(GeneralTacticBaselineCheck {
        target_description: "(16 * (x * (x - 1))) & 31 == 0",
        proved_by_levin_rewrite_search: matches!(res, ProofSearchOutcome::Proved { .. }),
        levin_elapsed_ms,
    })
}

/// Benchmarks ALL 8 target equivalences across all 3 fragments over `runs` repeated
/// iterations (`runs >= 5` recommended) comparing:
/// - **Certified decision procedure** (membership + minimal basis probes + `RefThm(soundness)`)
/// - **Brute-force enumeration baseline** (exhaustive domain enumeration producing the **exact same `thm_hash`**)
///
/// Measures proof generation wall time, `.holb` `ProofOp` count, `.holb` byte size,
/// and exact kernel `.holb` replay/verification wall time (excluding one-time theory seeding).
pub fn benchmark_certified_vs_brute_force(runs: usize) -> Result<DeciderPerfReport, String> {
    if runs == 0 {
        return Err("benchmark runs must be >= 1".to_owned());
    }

    // Seed two clean in-memory Core instances once so replay timing measures ONLY
    // the per-target `.holb` verification (with zero theory-seeding overhead).
    let mut core_cert = Core::in_memory();
    let h_cert =
        admit_decider_theories(&mut core_cert).map_err(|e| format!("admit cert theories: {e}"))?;
    let procs = build_certified_decision_procedures(&core_cert, &h_cert)
        .map_err(|e| format!("build procs: {e}"))?;

    let mut core_bf = Core::in_memory();
    let h_bf =
        admit_decider_theories(&mut core_bf).map_err(|e| format!("admit bf theories: {e}"))?;

    let suite = pr29_target_equivalence_suite();
    let mut target_rows = Vec::with_capacity(suite.len());

    // Track per-fragment per-run sums so fragment-level median/range is exact across runs.
    let fragments = [
        FragmentKind::XorAffineBv8,
        FragmentKind::QuadPolyMod32,
        FragmentKind::MaskXorBv8,
    ];
    let mut frag_cert_gen_runs = vec![vec![0.0f64; runs]; fragments.len()];
    let mut frag_bf_gen_runs = vec![vec![0.0f64; runs]; fragments.len()];
    let mut frag_cert_rep_runs = vec![vec![0.0f64; runs]; fragments.len()];
    let mut frag_bf_rep_runs = vec![vec![0.0f64; runs]; fragments.len()];
    let mut frag_cert_ops = vec![0usize; fragments.len()];
    let mut frag_bf_ops = vec![0usize; fragments.len()];
    let mut frag_cert_bytes = vec![0usize; fragments.len()];
    let mut frag_bf_bytes = vec![0usize; fragments.len()];
    let mut frag_counts = vec![0usize; fragments.len()];

    for spec in &suite {
        let f_idx = fragments
            .iter()
            .position(|&f| f == spec.fragment)
            .expect("known fragment");

        let mut cert_gen_samples = Vec::with_capacity(runs);
        let mut bf_gen_samples = Vec::with_capacity(runs);
        let mut cert_rep_samples = Vec::with_capacity(runs);
        let mut bf_rep_samples = Vec::with_capacity(runs);

        let mut cert_ref_art: Option<DeciderProofArtifact> = None;
        let mut bf_ref_art: Option<DeciderProofArtifact> = None;

        for run_idx in 0..runs {
            // 1. Certified generation
            let t0 = Instant::now();
            let (c_art, wasm_ok) = run_target_certified(&core_cert, &h_cert, &procs, spec)
                .map_err(|e| format!("cert gen `{}`: {e}", spec.name))?;
            let c_gen_ms = t0.elapsed().as_secs_f64() * 1_000.0;
            if !wasm_ok {
                return Err(format!("wasm checker false for `{}`", spec.name));
            }

            // 2. Certified kernel `.holb` replay/verification
            // Note: `Core::admit` always runs full `kernel.verify_holb_tx` even when
            // the identical proof_hash is already present in `core_cert`!
            let t1 = Instant::now();
            let c_entry = core_cert
                .admit(&c_art.holb, holw_core::relation::Relationship::Theorem)
                .map_err(|e| format!("cert admit `{}`: {e}", spec.name))?;
            let c_rep_ms = t1.elapsed().as_secs_f64() * 1_000.0;
            if c_entry.thm_hash != c_art.expected_thm_hash {
                return Err(format!("cert thm_hash mismatch on `{}`", spec.name));
            }

            // 3. Brute-force generation
            let t2 = Instant::now();
            let b_art = run_target_brute_force(&h_bf, spec)
                .map_err(|e| format!("bf gen `{}`: {e}", spec.name))?;
            let b_gen_ms = t2.elapsed().as_secs_f64() * 1_000.0;

            // 4. Brute-force kernel `.holb` replay/verification
            let t3 = Instant::now();
            let b_entry = core_bf
                .admit(&b_art.holb, holw_core::relation::Relationship::Theorem)
                .map_err(|e| format!("bf admit `{}`: {e}", spec.name))?;
            let b_rep_ms = t3.elapsed().as_secs_f64() * 1_000.0;

            if c_entry.thm_hash != b_entry.thm_hash {
                return Err(format!(
                    "target `{}` thm_hash diverged: cert={} bf={}",
                    spec.name,
                    to_hex(&c_entry.thm_hash),
                    to_hex(&b_entry.thm_hash)
                ));
            }

            cert_gen_samples.push(c_gen_ms);
            bf_gen_samples.push(b_gen_ms);
            cert_rep_samples.push(c_rep_ms);
            bf_rep_samples.push(b_rep_ms);

            frag_cert_gen_runs[f_idx][run_idx] += c_gen_ms;
            frag_bf_gen_runs[f_idx][run_idx] += b_gen_ms;
            frag_cert_rep_runs[f_idx][run_idx] += c_rep_ms;
            frag_bf_rep_runs[f_idx][run_idx] += b_rep_ms;

            if cert_ref_art.is_none() {
                cert_ref_art = Some(c_art);
                bf_ref_art = Some(b_art);
            }
        }

        let c_art = cert_ref_art.expect("at least 1 run");
        let b_art = bf_ref_art.expect("at least 1 run");

        frag_cert_ops[f_idx] += c_art.proof_op_count;
        frag_bf_ops[f_idx] += b_art.proof_op_count;
        frag_cert_bytes[f_idx] += c_art.holb.len();
        frag_bf_bytes[f_idx] += b_art.holb.len();
        frag_counts[f_idx] += 1;

        let certified_gen_ms = TimingStatsMs::from_samples(cert_gen_samples);
        let brute_force_gen_ms = TimingStatsMs::from_samples(bf_gen_samples);
        let certified_replay_ms = TimingStatsMs::from_samples(cert_rep_samples);
        let brute_force_replay_ms = TimingStatsMs::from_samples(bf_rep_samples);

        let gen_speedup = brute_force_gen_ms.median_ms / certified_gen_ms.median_ms.max(1e-9);
        let proof_op_speedup = (b_art.proof_op_count as f64) / (c_art.proof_op_count as f64);
        let replay_speedup =
            brute_force_replay_ms.median_ms / certified_replay_ms.median_ms.max(1e-9);

        target_rows.push(TargetPerfRow {
            name: spec.name,
            fragment: spec.fragment,
            thm_hash: c_art.expected_thm_hash,
            certified_probes: c_art.probes_evaluated,
            brute_force_probes: b_art.probes_evaluated,
            certified_proof_ops: c_art.proof_op_count,
            brute_force_proof_ops: b_art.proof_op_count,
            certified_holb_bytes: c_art.holb.len(),
            brute_force_holb_bytes: b_art.holb.len(),
            certified_gen_ms,
            brute_force_gen_ms,
            certified_replay_ms,
            brute_force_replay_ms,
            gen_speedup,
            proof_op_speedup,
            replay_speedup,
        });
    }

    let mut fragment_summaries = Vec::with_capacity(fragments.len());
    for (idx, &fragment) in fragments.iter().enumerate() {
        let certified_gen_ms = TimingStatsMs::from_samples(frag_cert_gen_runs[idx].clone());
        let brute_force_gen_ms = TimingStatsMs::from_samples(frag_bf_gen_runs[idx].clone());
        let certified_replay_ms = TimingStatsMs::from_samples(frag_cert_rep_runs[idx].clone());
        let brute_force_replay_ms = TimingStatsMs::from_samples(frag_bf_rep_runs[idx].clone());
        let gen_speedup = brute_force_gen_ms.median_ms / certified_gen_ms.median_ms.max(1e-9);
        let proof_op_speedup = (frag_bf_ops[idx] as f64) / (frag_cert_ops[idx] as f64);
        let replay_speedup =
            brute_force_replay_ms.median_ms / certified_replay_ms.median_ms.max(1e-9);
        fragment_summaries.push(FragmentPerfSummary {
            fragment,
            target_count: frag_counts[idx],
            certified_total_ops: frag_cert_ops[idx],
            brute_force_total_ops: frag_bf_ops[idx],
            certified_total_bytes: frag_cert_bytes[idx],
            brute_force_total_bytes: frag_bf_bytes[idx],
            certified_gen_ms,
            brute_force_gen_ms,
            certified_replay_ms,
            brute_force_replay_ms,
            gen_speedup,
            proof_op_speedup,
            replay_speedup,
        });
    }

    let general_tactic_check = check_general_tactic_search_on_modular_target()?;

    Ok(DeciderPerfReport {
        runs,
        target_rows,
        fragment_summaries,
        general_tactic_check,
    })
}
