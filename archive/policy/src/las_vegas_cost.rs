//! Expected-fuel scoring, worst-case fallback fuel cap enforcement, and
//! `Core`-admitted soundness theorem checks for Las Vegas certifying-fallback
//! wrappers (PR-34).
//!
//! Lives in its own dedicated module so it composes with `CostModel` and
//! `Core` without modifying `cost_model.rs`, `utility.rs`, or `activate.rs`.

use std::fmt;

use archive_theories::las_vegas::{
    expected_lv_wrap_safe_sound_hash, expected_lv_wrap_sound_hash,
};
use holw_core::core::Core;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{to_hex, Hash};

use crate::cost_model::{score_module_bytes, CostModel, CostScoreBreakdown};

/// Fixed-point basis-point denominator (`10_000 bps = 1.0000 = 100%`).
pub const BPS_SCALE: u64 = 10_000;

/// Policy configuration for scoring and gating a Las Vegas certifying-fallback wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LasVegasCostConfig {
    /// Fallback probability `eps_fallback` in basis points (`0..=10_000`, where
    /// `100` = 1.00% fallback rate and `10_000` = 100% fallback rate).
    pub eps_fallback_bps: u64,
    /// Hard deployment fuel cap enforced on worst-case fallback execution:
    /// `worst_case_fuel <= max_fallback_fuel_cap`.
    pub max_fallback_fuel_cap: u64,
    /// Require an admitted `Core` theorem matching `LV_WRAP` or `LV_WRAP_SAFE` soundness.
    pub require_generic_lv_thm: bool,
    /// Require an admitted `Core` `Relationship::Implements` theorem for the wrapper module.
    pub require_wrapper_implements_thm: bool,
    /// Require an admitted `Core` `Relationship::ResourceBound` theorem for the wrapper module
    /// with `max_fuel <= max_fallback_fuel_cap`.
    pub require_wrapper_resource_bound_thm: bool,
}

impl LasVegasCostConfig {
    pub fn strict(eps_fallback_bps: u64, max_fallback_fuel_cap: u64) -> Self {
        Self {
            eps_fallback_bps,
            max_fallback_fuel_cap,
            require_generic_lv_thm: true,
            require_wrapper_implements_thm: true,
            require_wrapper_resource_bound_thm: true,
        }
    }
}

/// Admitted `Core` theorem hashes backing a Las Vegas certifying-fallback wrapper.
///
/// Notice `P_fast` has **zero** theorem fields here: total `eps = 0` spec
/// soundness comes strictly from the generic `LV_WRAP` soundness theorem, the
/// runtime validator `D` soundness theorem, and the verified fallback
/// `P_verified` soundness theorem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LasVegasProofBundle {
    pub wrapper_module_hash: Hash,
    pub generic_lv_sound_thm: Option<Hash>,
    /// Claimed `Core`-admitted validator soundness theorem (`∀ x y. D x y ==> Spec x y`).
    pub validator_sound_thm: Option<Hash>,
    /// Canonical expected hash for the validator soundness theorem of the target spec.
    pub expected_validator_sound_thm: Hash,
    /// Claimed `Core`-admitted fallback soundness theorem (`Spec(x, P_verified(x))`).
    pub fallback_sound_thm: Option<Hash>,
    /// Canonical expected hash for the fallback soundness theorem.
    pub expected_fallback_sound_thm: Hash,
    /// Optional `Core`-admitted `Relationship::Implements` theorem for `wrapper_module_hash`.
    pub wrapper_implements_thm: Option<Hash>,
    /// Optional `Core`-admitted `Relationship::ResourceBound` theorem for `wrapper_module_hash`.
    pub wrapper_resource_bound_thm: Option<Hash>,
}

/// Measured component fuel/cost inputs for a Las Vegas certifying-fallback wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LasVegasComponentCosts {
    /// Average fast-path fuel `cost(P_fast)`.
    pub fast_avg_fuel: u64,
    /// Worst-case guarded fast-path fuel `cost(P_fast_worst)` (bounded by step/guard caps).
    pub fast_worst_fuel: u64,
    /// Average runtime validator fuel `cost(D)`.
    pub validator_avg_fuel: u64,
    /// Worst-case runtime validator fuel `cost(D_worst)`.
    pub validator_worst_fuel: u64,
    /// Average verified fallback fuel `cost(P_verified)`.
    pub fallback_avg_fuel: u64,
    /// Worst-case verified fallback fuel `cost(P_verified_worst)`.
    pub fallback_worst_fuel: u64,
    /// Wrapper glue overhead fuel (local setup / flag dispatch).
    pub wrapper_overhead_fuel: u64,
    /// Directly measured average wrapper fuel scaled by `100` (optional telemetry).
    pub observed_wrapper_avg_fuel_x100: u64,
    /// Directly measured peak fuel observed when running the emitted wrapper module.
    pub observed_wrapper_worst_fuel: u64,
    /// `CostModel` name used when measuring/scoring.
    pub cost_model_name: String,
    /// Optional aggregate `CostScoreBreakdown` over the workload.
    pub workload_breakdown: Option<CostScoreBreakdown>,
}

/// Verified expected-fuel and worst-case cap summary for a Las Vegas wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LasVegasCostSummary {
    /// Exact numerator of `expected_fuel = expected_fuel_x10000 / 10_000`:
    /// `(cost(P_fast) + cost(D) + overhead) * 10_000 + eps_fallback_bps * cost(P_verified)`.
    pub expected_fuel_x10000: u128,
    /// Conservative integer ceiling of `expected_fuel`.
    pub expected_fuel_ceil: u64,
    /// Integer floor of `expected_fuel`.
    pub expected_fuel_floor: u64,
    /// Analytical worst-case fallback fuel:
    /// `cost(P_fast_worst) + cost(D_worst) + cost(P_verified_worst) + overhead`.
    pub analytical_worst_case_fuel: u64,
    /// Effective worst-case fuel `max(analytical_worst_case_fuel, observed_wrapper_worst_fuel)`.
    pub worst_case_fuel: u64,
    /// Enforced hard worst-case fallback deployment fuel cap.
    pub max_fallback_fuel_cap: u64,
    /// Fallback probability `eps_fallback` in basis points (`0..=10_000`).
    pub eps_fallback_bps: u64,
    /// Baseline `P_verified` average fuel scaled by `10_000`.
    pub baseline_avg_fuel_x10000: u128,
    /// Expected speedup over baseline in basis points (`20_000` = `2.00x`).
    pub expected_speedup_bps: u64,
    /// Observed speedup over baseline in basis points (from `observed_wrapper_avg_fuel_x100`).
    pub observed_speedup_bps: u64,
    /// Verified `Core` theorem hashes.
    pub generic_lv_sound_thm: Option<Hash>,
    pub validator_sound_thm: Hash,
    pub fallback_sound_thm: Hash,
    pub wrapper_implements_thm: Option<Hash>,
    pub wrapper_resource_bound_thm: Option<Hash>,
    pub components: LasVegasComponentCosts,
}

impl LasVegasCostSummary {
    /// Reduced rational `(numerator, denominator)` representation of `expected_fuel`.
    pub fn expected_fuel_rational(&self) -> (u128, u128) {
        let g = gcd_u128(self.expected_fuel_x10000, u128::from(BPS_SCALE));
        (
            self.expected_fuel_x10000 / g,
            u128::from(BPS_SCALE) / g,
        )
    }

    /// True iff worst-case fallback fuel stays within `max_fallback_fuel_cap`.
    pub fn within_worst_case_cap(&self) -> bool {
        self.worst_case_fuel <= self.max_fallback_fuel_cap
    }
}

/// Explicit rejection reasons when gating a Las Vegas certifying-fallback wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LasVegasRejection {
    InvalidFallbackRateBps(u64),
    MissingGenericSoundnessTheorem,
    UnprovedValidator {
        reason: String,
    },
    UnprovedOrBrokenFallback {
        reason: String,
    },
    MissingOrInvalidImplementsProof {
        reason: String,
    },
    MissingOrInvalidResourceBound {
        reason: String,
    },
    WorstCaseFuelExceedsCap {
        worst_case_fuel: u64,
        max_fallback_fuel_cap: u64,
    },
    TheoremNotAdmitted {
        role: &'static str,
        thm_hash: Hash,
    },
    TheoremHasOpenHypotheses {
        role: &'static str,
        thm_hash: Hash,
    },
    TheoremUsesForbiddenAxioms {
        role: &'static str,
        thm_hash: Hash,
        forbidden_mask: u32,
    },
    TheoremHashMismatch {
        role: &'static str,
        expected: Hash,
        actual: Hash,
    },
    CostModelEvalError(String),
}

impl fmt::Display for LasVegasRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidFallbackRateBps(bps) => {
                write!(f, "invalid eps_fallback_bps {bps} (must be <= {BPS_SCALE})")
            }
            Self::MissingGenericSoundnessTheorem => {
                write!(f, "missing Core-admitted generic LV_WRAP soundness theorem")
            }
            Self::UnprovedValidator { reason } => {
                write!(f, "unproved runtime validator D rejected: {reason}")
            }
            Self::UnprovedOrBrokenFallback { reason } => {
                write!(f, "unproved or broken fallback P_verified rejected: {reason}")
            }
            Self::MissingOrInvalidImplementsProof { reason } => {
                write!(f, "invalid wrapper Implements proof: {reason}")
            }
            Self::MissingOrInvalidResourceBound { reason } => {
                write!(f, "invalid wrapper ResourceBound proof: {reason}")
            }
            Self::WorstCaseFuelExceedsCap {
                worst_case_fuel,
                max_fallback_fuel_cap,
            } => write!(
                f,
                "worst-case fallback fuel {worst_case_fuel} exceeds deployment cap {max_fallback_fuel_cap}"
            ),
            Self::TheoremNotAdmitted { role, thm_hash } => write!(
                f,
                "{role} theorem {} is not admitted in Core",
                to_hex(thm_hash)
            ),
            Self::TheoremHasOpenHypotheses { role, thm_hash } => write!(
                f,
                "{role} theorem {} has open hypotheses",
                to_hex(thm_hash)
            ),
            Self::TheoremUsesForbiddenAxioms {
                role,
                thm_hash,
                forbidden_mask,
            } => write!(
                f,
                "{role} theorem {} uses forbidden axioms 0x{forbidden_mask:x}",
                to_hex(thm_hash)
            ),
            Self::TheoremHashMismatch {
                role,
                expected,
                actual,
            } => write!(
                f,
                "{role} theorem hash mismatch: expected {}, got {}",
                to_hex(expected),
                to_hex(actual)
            ),
            Self::CostModelEvalError(msg) => write!(f, "cost model evaluation error: {msg}"),
        }
    }
}

impl std::error::Error for LasVegasRejection {}

/// Compute exact expected fuel scaled by `BPS_SCALE = 10_000`:
/// `expected_fuel_x10000 = (cost(P_fast) + cost(D) + overhead) * 10_000 + eps_fallback_bps * cost(P_verified)`.
pub fn compute_las_vegas_expected_fuel_x10000(
    fast_cost: u64,
    validator_cost: u64,
    fallback_cost: u64,
    wrapper_overhead: u64,
    eps_fallback_bps: u64,
) -> Result<u128, LasVegasRejection> {
    if eps_fallback_bps > BPS_SCALE {
        return Err(LasVegasRejection::InvalidFallbackRateBps(eps_fallback_bps));
    }
    let fast_total = u128::from(fast_cost)
        .saturating_add(u128::from(validator_cost))
        .saturating_add(u128::from(wrapper_overhead));
    let fast_scaled = fast_total.saturating_mul(u128::from(BPS_SCALE));
    let fallback_scaled = u128::from(fallback_cost).saturating_mul(u128::from(eps_fallback_bps));
    Ok(fast_scaled.saturating_add(fallback_scaled))
}

/// Compute hard worst-case fallback fuel:
/// `worst_case_fuel = cost(P_fast_worst) + cost(D_worst) + cost(P_verified_worst) + overhead`.
pub fn compute_las_vegas_worst_case_fuel(
    fast_worst: u64,
    validator_worst: u64,
    fallback_worst: u64,
    wrapper_overhead: u64,
) -> u64 {
    fast_worst
        .saturating_add(validator_worst)
        .saturating_add(fallback_worst)
        .saturating_add(wrapper_overhead)
}

fn verify_admitted_closed_thm(
    core: &Core,
    role: &'static str,
    thm_hash: Hash,
) -> Result<(), LasVegasRejection> {
    let entry = core
        .by_thm(&thm_hash)
        .ok_or(LasVegasRejection::TheoremNotAdmitted { role, thm_hash })?;
    let thm = core
        .kernel()
        .get_thm(&thm_hash)
        .ok_or(LasVegasRejection::TheoremNotAdmitted { role, thm_hash })?;
    if !thm.hyps.is_empty() {
        return Err(LasVegasRejection::TheoremHasOpenHypotheses { role, thm_hash });
    }
    let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad != 0 {
        return Err(LasVegasRejection::TheoremUsesForbiddenAxioms {
            role,
            thm_hash,
            forbidden_mask: bad,
        });
    }
    Ok(())
}

/// Score a Las Vegas certifying-fallback wrapper's expected fuel and worst-case
/// fallback fuel while strictly verifying all `Core`-admitted soundness proofs
/// (`LV_WRAP`, validator `D`, fallback `P_verified`, wrapper `Implements` and
/// `ResourceBound`) and enforcing `worst_case_fuel <= max_fallback_fuel_cap`.
pub fn score_and_verify_las_vegas_wrapper(
    core: &Core,
    config: &LasVegasCostConfig,
    proofs: &LasVegasProofBundle,
    components: LasVegasComponentCosts,
    baseline_avg_fuel_x10000: u128,
) -> Result<LasVegasCostSummary, LasVegasRejection> {
    if config.eps_fallback_bps > BPS_SCALE {
        return Err(LasVegasRejection::InvalidFallbackRateBps(
            config.eps_fallback_bps,
        ));
    }

    // 1. Verify generic `LV_WRAP` or `LV_WRAP_SAFE` soundness theorem in `Core`.
    let generic_lv_sound_thm = if config.require_generic_lv_thm {
        let thm_hash = proofs
            .generic_lv_sound_thm
            .ok_or(LasVegasRejection::MissingGenericSoundnessTheorem)?;
        verify_admitted_closed_thm(core, "generic_lv_wrap_sound", thm_hash)?;
        let expected_direct = expected_lv_wrap_sound_hash()
            .map_err(|e| LasVegasRejection::CostModelEvalError(format!("{e:?}")))?;
        let expected_safe = expected_lv_wrap_safe_sound_hash()
            .map_err(|e| LasVegasRejection::CostModelEvalError(format!("{e:?}")))?;
        if thm_hash != expected_direct && thm_hash != expected_safe {
            return Err(LasVegasRejection::TheoremHashMismatch {
                role: "generic_lv_wrap_sound",
                expected: expected_safe,
                actual: thm_hash,
            });
        }
        Some(thm_hash)
    } else {
        proofs.generic_lv_sound_thm
    };

    // 2. Verify runtime validator `D` soundness theorem (`D(x, y) ==> Spec(x, y)`).
    let validator_sound_thm = proofs.validator_sound_thm.ok_or_else(|| {
        LasVegasRejection::UnprovedValidator {
            reason: "missing validator soundness theorem hash".to_owned(),
        }
    })?;
    verify_admitted_closed_thm(core, "validator_sound", validator_sound_thm)?;
    if validator_sound_thm != proofs.expected_validator_sound_thm {
        return Err(LasVegasRejection::TheoremHashMismatch {
            role: "validator_sound",
            expected: proofs.expected_validator_sound_thm,
            actual: validator_sound_thm,
        });
    }

    // 3. Verify fallback `P_verified` soundness theorem (`Spec(x, P_verified(x))`).
    let fallback_sound_thm = proofs.fallback_sound_thm.ok_or_else(|| {
        LasVegasRejection::UnprovedOrBrokenFallback {
            reason: "missing verified fallback soundness theorem hash".to_owned(),
        }
    })?;
    verify_admitted_closed_thm(core, "fallback_sound", fallback_sound_thm)?;
    if fallback_sound_thm != proofs.expected_fallback_sound_thm {
        return Err(LasVegasRejection::TheoremHashMismatch {
            role: "fallback_sound",
            expected: proofs.expected_fallback_sound_thm,
            actual: fallback_sound_thm,
        });
    }

    // 4. Verify wrapper `Implements` theorem (if required).
    let wrapper_implements_thm = if config.require_wrapper_implements_thm {
        let h = proofs.wrapper_implements_thm.ok_or_else(|| {
            LasVegasRejection::MissingOrInvalidImplementsProof {
                reason: "missing wrapper Implements theorem hash".to_owned(),
            }
        })?;
        verify_admitted_closed_thm(core, "wrapper_implements", h)?;
        let matches_rel = core.entries_by_thm(&h).iter().any(|e| {
            matches!(
                e.relationship,
                Relationship::Implements { module_hash, .. }
                    if module_hash == proofs.wrapper_module_hash
            )
        });
        if !matches_rel {
            return Err(LasVegasRejection::MissingOrInvalidImplementsProof {
                reason: format!(
                    "theorem {} is not admitted as Relationship::Implements for wrapper module {}",
                    to_hex(&h),
                    to_hex(&proofs.wrapper_module_hash)
                ),
            });
        }
        Some(h)
    } else {
        proofs.wrapper_implements_thm
    };

    // 5. Verify wrapper `ResourceBound` theorem and its cap (if required).
    let wrapper_resource_bound_thm = if config.require_wrapper_resource_bound_thm {
        let h = proofs.wrapper_resource_bound_thm.ok_or_else(|| {
            LasVegasRejection::MissingOrInvalidResourceBound {
                reason: "missing wrapper ResourceBound theorem hash".to_owned(),
            }
        })?;
        verify_admitted_closed_thm(core, "wrapper_resource_bound", h)?;
        let rb_fuel = core.entries_by_thm(&h).iter().find_map(|e| match e.relationship {
            Relationship::ResourceBound {
                module_hash,
                max_fuel,
            } if module_hash == proofs.wrapper_module_hash => Some(max_fuel),
            _ => None,
        });
        let Some(proved_max_fuel) = rb_fuel else {
            return Err(LasVegasRejection::MissingOrInvalidResourceBound {
                reason: format!(
                    "theorem {} is not admitted as Relationship::ResourceBound for wrapper module {}",
                    to_hex(&h),
                    to_hex(&proofs.wrapper_module_hash)
                ),
            });
        };
        if proved_max_fuel > config.max_fallback_fuel_cap {
            return Err(LasVegasRejection::WorstCaseFuelExceedsCap {
                worst_case_fuel: proved_max_fuel,
                max_fallback_fuel_cap: config.max_fallback_fuel_cap,
            });
        }
        Some(h)
    } else {
        proofs.wrapper_resource_bound_thm
    };

    // 6. Compute exact expected fuel and worst-case fallback fuel; enforce hard cap.
    let expected_fuel_x10000 = compute_las_vegas_expected_fuel_x10000(
        components.fast_avg_fuel,
        components.validator_avg_fuel,
        components.fallback_avg_fuel,
        components.wrapper_overhead_fuel,
        config.eps_fallback_bps,
    )?;
    let expected_fuel_floor = (expected_fuel_x10000 / u128::from(BPS_SCALE)) as u64;
    let expected_fuel_ceil = expected_fuel_x10000.div_ceil(u128::from(BPS_SCALE)) as u64;

    let analytical_worst_case_fuel = compute_las_vegas_worst_case_fuel(
        components.fast_worst_fuel,
        components.validator_worst_fuel,
        components.fallback_worst_fuel,
        components.wrapper_overhead_fuel,
    );
    let worst_case_fuel = analytical_worst_case_fuel.max(components.observed_wrapper_worst_fuel);

    if worst_case_fuel > config.max_fallback_fuel_cap {
        return Err(LasVegasRejection::WorstCaseFuelExceedsCap {
            worst_case_fuel,
            max_fallback_fuel_cap: config.max_fallback_fuel_cap,
        });
    }

    let expected_speedup_bps = baseline_avg_fuel_x10000
        .saturating_mul(u128::from(BPS_SCALE))
        .checked_div(expected_fuel_x10000)
        .unwrap_or(0)
        .min(u128::from(u64::MAX)) as u64;

    let observed_avg_x10000 = u128::from(components.observed_wrapper_avg_fuel_x100)
        .saturating_mul(100);
    let observed_speedup_bps = baseline_avg_fuel_x10000
        .saturating_mul(u128::from(BPS_SCALE))
        .checked_div(observed_avg_x10000)
        .unwrap_or(0)
        .min(u128::from(u64::MAX)) as u64;

    Ok(LasVegasCostSummary {
        expected_fuel_x10000,
        expected_fuel_ceil,
        expected_fuel_floor,
        analytical_worst_case_fuel,
        worst_case_fuel,
        max_fallback_fuel_cap: config.max_fallback_fuel_cap,
        eps_fallback_bps: config.eps_fallback_bps,
        baseline_avg_fuel_x10000,
        expected_speedup_bps,
        observed_speedup_bps,
        generic_lv_sound_thm,
        validator_sound_thm,
        fallback_sound_thm,
        wrapper_implements_thm,
        wrapper_resource_bound_thm,
        components,
    })
}

/// Measure a DetWasm module over a u32 workload using a pluggable `CostModel`,
/// returning `(avg_unit_fuel_x100, worst_unit_fuel, aggregate_breakdown)`.
pub fn measure_wrapper_with_cost_model(
    wasm: &[u8],
    inputs: &[u32],
    fuel_per_input: u64,
    model: &CostModel,
) -> Result<(u64, u64, CostScoreBreakdown), LasVegasRejection> {
    let mut total = CostScoreBreakdown {
        code_size_bytes: wasm.len(),
        code_size_penalty: (wasm.len() as u64).saturating_mul(model.code_size_weight_per_byte),
        ..CostScoreBreakdown::default()
    };
    let mut worst_unit_fuel = 0u64;
    for &x in inputs {
        let scored = score_module_bytes(wasm, &x.to_le_bytes(), fuel_per_input, model)
            .map_err(|e| LasVegasRejection::CostModelEvalError(e.to_string()))?;
        worst_unit_fuel = worst_unit_fuel.max(scored.fuel_used);
        total.accumulate_runtime(&scored.breakdown);
    }
    total.recompute_total();
    let count = inputs.len().max(1) as u64;
    let avg_x100 = total.unit_fuel.saturating_mul(100) / count;
    Ok((avg_x100, worst_unit_fuel, total))
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

#[cfg(test)]
mod tests {
    use archive_theories::las_vegas::admit_las_vegas_theory;
    use holw_core::core::Core;

    use super::*;

    fn sample_components(fallback_worst: u64) -> LasVegasComponentCosts {
        LasVegasComponentCosts {
            fast_avg_fuel: 65,
            fast_worst_fuel: 90,
            validator_avg_fuel: 22,
            validator_worst_fuel: 24,
            fallback_avg_fuel: 1_631,
            fallback_worst_fuel: fallback_worst,
            wrapper_overhead_fuel: 8,
            observed_wrapper_avg_fuel_x100: 9_500,
            observed_wrapper_worst_fuel: 90 + 24 + fallback_worst + 8,
            cost_model_name: "unit_fuel".to_owned(),
            workload_breakdown: None,
        }
    }

    #[test]
    fn expected_fuel_exact_basis_points_and_worst_case_cap() {
        // fast=65, D=22, overhead=8 => fast_total=95; fallback=1631; eps=250 bps (2.5%)
        // expected = 95 + 0.025 * 1631 = 95 + 40.775 = 135.775 => 1_357_750 / 10_000
        let x10000 = compute_las_vegas_expected_fuel_x10000(65, 22, 1_631, 8, 250)
            .expect("valid expected fuel");
        assert_eq!(x10000, 1_357_750);
        assert_eq!(compute_las_vegas_worst_case_fuel(90, 24, 5_633, 8), 5_755);
        assert!(matches!(
            compute_las_vegas_expected_fuel_x10000(65, 22, 1_631, 8, 10_001),
            Err(LasVegasRejection::InvalidFallbackRateBps(10_001))
        ));
    }

    #[test]
    fn policy_rejects_unproved_validator_broken_fallback_and_cap_violation() {
        let mut core = Core::in_memory();
        let h = admit_las_vegas_theory(&mut core).expect("admit theory");
        let cfg = LasVegasCostConfig {
            eps_fallback_bps: 100, // 1.00%
            max_fallback_fuel_cap: 6_000,
            require_generic_lv_thm: true,
            require_wrapper_implements_thm: false,
            require_wrapper_resource_bound_thm: false,
        };
        let valid_proofs = LasVegasProofBundle {
            wrapper_module_hash: [1u8; 32],
            generic_lv_sound_thm: Some(h.lv_wrap_safe_sound),
            validator_sound_thm: Some(h.isqrt_validator_sound),
            expected_validator_sound_thm: h.isqrt_validator_sound,
            fallback_sound_thm: Some(h.isqrt_lv_wrap_safe_sound),
            expected_fallback_sound_thm: h.isqrt_lv_wrap_safe_sound,
            wrapper_implements_thm: None,
            wrapper_resource_bound_thm: None,
        };

        // Positive: passes with >10x expected speedup and worst-case <= 6_000 cap
        let summary = score_and_verify_las_vegas_wrapper(
            &core,
            &cfg,
            &valid_proofs,
            sample_components(5_633),
            16_310_600,
        )
        .expect("valid summary");
        assert_eq!(summary.worst_case_fuel, 5_755);
        assert!(summary.within_worst_case_cap());
        assert!(summary.expected_speedup_bps >= 100_000); // > 10x

        // Negative 1a: missing validator theorem hash
        let mut no_val = valid_proofs.clone();
        no_val.validator_sound_thm = None;
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &cfg,
                &no_val,
                sample_components(5_633),
                16_310_600
            ),
            Err(LasVegasRejection::UnprovedValidator { .. })
        ));

        // Negative 1b: unadmitted validator theorem hash
        let mut fake_val = valid_proofs.clone();
        fake_val.validator_sound_thm = Some([0xAAu8; 32]);
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &cfg,
                &fake_val,
                sample_components(5_633),
                16_310_600
            ),
            Err(LasVegasRejection::TheoremNotAdmitted {
                role: "validator_sound",
                ..
            })
        ));

        // Negative 1c: wrong admitted theorem substituted for validator
        let mut spoof_val = valid_proofs.clone();
        spoof_val.validator_sound_thm = Some(h.lv_wrap_def);
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &cfg,
                &spoof_val,
                sample_components(5_633),
                16_310_600
            ),
            Err(LasVegasRejection::TheoremHashMismatch {
                role: "validator_sound",
                ..
            })
        ));

        // Negative 2: missing or mismatched fallback theorem
        let mut no_fb = valid_proofs.clone();
        no_fb.fallback_sound_thm = None;
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &cfg,
                &no_fb,
                sample_components(5_633),
                16_310_600
            ),
            Err(LasVegasRejection::UnprovedOrBrokenFallback { .. })
        ));

        // Negative 3: worst-case fallback fuel exceeds deployment cap (even with low expected fuel!)
        let tight_cfg = LasVegasCostConfig {
            max_fallback_fuel_cap: 4_000,
            ..cfg
        };
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &tight_cfg,
                &valid_proofs,
                sample_components(5_633),
                16_310_600
            ),
            Err(LasVegasRejection::WorstCaseFuelExceedsCap {
                worst_case_fuel: 5_755,
                max_fallback_fuel_cap: 4_000
            })
        ));
    }
}
