//! Layer-2 calibrated error-band and Goodhart regression gate types.

use std::fmt;

use holw_core::sha256::{sha256, Hash};

pub const ALPHA_BPS_SCALE: u64 = 10_000;
pub const CALIBRATION_MANIFEST_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS: u32 = 5_000;

/// Conservative integer fixed-point interval bounds `[lower, upper]` for a cost score
/// under calibrated multiplicative distortion `alpha = alpha_bps / 10_000`:
/// `lower = max(1, floor(point * 10_000 / (10_000 + alpha_bps)))` (0 when point == 0),
/// `upper = ceil(point * (10_000 + alpha_bps) / 10_000)`.
pub const fn cost_interval_bounds(point: u64, alpha_bps: u32) -> (u64, u64) {
    if point == 0 {
        return (0, 0);
    }
    if alpha_bps == 0 {
        return (point, point);
    }
    let scale = ALPHA_BPS_SCALE as u128;
    let factor = scale + (alpha_bps as u128);
    let p = point as u128;
    let lo_raw = (p * scale) / factor;
    let lower = if lo_raw == 0 { 1 } else { lo_raw as u64 };
    let hi_raw = (p * factor).div_ceil(scale);
    let upper = if hi_raw > u64::MAX as u128 {
        u64::MAX
    } else {
        hi_raw as u64
    };
    (lower, upper)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CostInterval {
    pub point: u64,
    pub lower: u64,
    pub upper: u64,
    pub alpha_bps: u32,
    pub snapshot_hash: Hash,
}

impl CostInterval {
    pub const fn from_point(point: u64, alpha_bps: u32, snapshot_hash: Hash) -> Self {
        let (lower, upper) = cost_interval_bounds(point, alpha_bps);
        Self {
            point,
            lower,
            upper,
            alpha_bps,
            snapshot_hash,
        }
    }

    pub const fn exact(point: u64) -> Self {
        Self {
            point,
            lower: point,
            upper: point,
            alpha_bps: 0,
            snapshot_hash: [0u8; 32],
        }
    }

    /// Strict lower-cost interval dominance: worst-case cost of `self` is strictly
    /// lower than best-case cost of `incumbent`.
    pub const fn strictly_dominates_cost(&self, incumbent: &Self) -> bool {
        self.upper < incumbent.lower
    }

    pub fn alpha_f64(&self) -> f64 {
        f64::from(self.alpha_bps) / (ALPHA_BPS_SCALE as f64)
    }

    pub fn min_speedup_ratio(&self) -> f64 {
        let one_plus = 1.0 + self.alpha_f64();
        one_plus * one_plus
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CalibratedErrorBand {
    pub schema_version: u32,
    pub cost_model_name: String,
    pub alpha_bps: u32,
    pub snapshot_hash: Hash,
}

impl CalibratedErrorBand {
    pub fn new(cost_model_name: impl Into<String>, alpha_bps: u32, snapshot_hash: Hash) -> Self {
        Self {
            schema_version: CALIBRATION_MANIFEST_SCHEMA_VERSION,
            cost_model_name: cost_model_name.into(),
            alpha_bps,
            snapshot_hash,
        }
    }

    pub fn pinned_synthetic(cost_model_name: impl Into<String>, alpha_bps: u32) -> Self {
        let cost_model_name = cost_model_name.into();
        let mut buf = Vec::with_capacity(64 + cost_model_name.len());
        buf.extend_from_slice(b"wrela.calibrated_error_band.v1");
        buf.extend_from_slice(&CALIBRATION_MANIFEST_SCHEMA_VERSION.to_le_bytes());
        buf.extend_from_slice(&(cost_model_name.len() as u64).to_le_bytes());
        buf.extend_from_slice(cost_model_name.as_bytes());
        buf.extend_from_slice(&alpha_bps.to_le_bytes());
        let snapshot_hash = sha256(&buf);
        Self {
            schema_version: CALIBRATION_MANIFEST_SCHEMA_VERSION,
            cost_model_name,
            alpha_bps,
            snapshot_hash,
        }
    }

    pub const fn interval_for(&self, point_cost: u64) -> CostInterval {
        CostInterval::from_point(point_cost, self.alpha_bps, self.snapshot_hash)
    }

    pub const fn cost_lower(&self, point_cost: u64) -> u64 {
        cost_interval_bounds(point_cost, self.alpha_bps).0
    }

    pub const fn cost_upper(&self, point_cost: u64) -> u64 {
        cost_interval_bounds(point_cost, self.alpha_bps).1
    }

    pub fn alpha_f64(&self) -> f64 {
        f64::from(self.alpha_bps) / (ALPHA_BPS_SCALE as f64)
    }

    pub fn min_speedup_ratio(&self) -> f64 {
        let one_plus = 1.0 + self.alpha_f64();
        one_plus * one_plus
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CacheMode {
    Warm,
    ColdFlush,
}

impl CacheMode {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Warm => "warm",
            Self::ColdFlush => "cold_flush",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "warm" => Ok(Self::Warm),
            "cold" | "cold_flush" | "cold-flush" => Ok(Self::ColdFlush),
            other => Err(format!(
                "unknown cache mode `{other}` (expected warm|cold|cold_flush)"
            )),
        }
    }
}

impl fmt::Display for CacheMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoodhartViolation {
    pub cpu: String,
    pub jit: String,
    pub cache_mode: CacheMode,
    pub family: String,
    pub baseline_name: String,
    pub candidate_name: String,
    pub baseline_model_cost: u64,
    pub candidate_model_cost: u64,
    pub predicted_speedup_bps: u64,
    pub baseline_native_ns_x1000: u64,
    pub candidate_native_ns_x1000: u64,
}

impl fmt::Display for GoodhartViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Goodhart regression on ({}/{}/{}) family={}: `{}` vs baseline `{}` predicted {:.2}x speedup (cost {} -> {}), but real native time regressed ({:.3}ns -> {:.3}ns)",
            self.cpu,
            self.jit,
            self.cache_mode,
            self.family,
            self.candidate_name,
            self.baseline_name,
            (self.predicted_speedup_bps as f64) / (ALPHA_BPS_SCALE as f64),
            self.baseline_model_cost,
            self.candidate_model_cost,
            (self.baseline_native_ns_x1000 as f64) / 1000.0,
            (self.candidate_native_ns_x1000 as f64) / 1000.0,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoodhartCellObservation {
    pub cpu: String,
    pub jit: String,
    pub cache_mode: CacheMode,
    pub baseline_native_ns_x1000: u64,
    pub candidate_native_ns_x1000: u64,
}

/// Optional promotion-time sanity check that rejects out-of-band Goodhart candidates
/// (candidates predicted to beat baseline by > 50% while regressing on any real calibration cell).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoodhartSanityCheck {
    pub violations: Vec<GoodhartViolation>,
}

impl GoodhartSanityCheck {
    pub fn from_violations(all: &[GoodhartViolation], candidate_name: Option<&str>) -> Self {
        let violations = all
            .iter()
            .filter(|v| candidate_name.is_none_or(|name| v.candidate_name == name))
            .cloned()
            .collect();
        Self { violations }
    }

    pub fn from_observations(
        family: impl Into<String>,
        baseline_name: impl Into<String>,
        candidate_name: impl Into<String>,
        baseline_model_cost: u64,
        candidate_model_cost: u64,
        observations: &[GoodhartCellObservation],
        min_predicted_gain_bps: u32,
    ) -> Self {
        let family = family.into();
        let baseline_name = baseline_name.into();
        let candidate_name = candidate_name.into();
        let mut violations = Vec::new();
        if candidate_model_cost > 0
            && u128::from(baseline_model_cost) * u128::from(ALPHA_BPS_SCALE)
                > u128::from(candidate_model_cost)
                    * (u128::from(ALPHA_BPS_SCALE) + u128::from(min_predicted_gain_bps))
        {
            let predicted_speedup_bps = ((u128::from(baseline_model_cost)
                * u128::from(ALPHA_BPS_SCALE))
                / u128::from(candidate_model_cost))
            .min(u128::from(u64::MAX)) as u64;
            for obs in observations {
                if obs.candidate_native_ns_x1000 > obs.baseline_native_ns_x1000 {
                    violations.push(GoodhartViolation {
                        cpu: obs.cpu.clone(),
                        jit: obs.jit.clone(),
                        cache_mode: obs.cache_mode,
                        family: family.clone(),
                        baseline_name: baseline_name.clone(),
                        candidate_name: candidate_name.clone(),
                        baseline_model_cost,
                        candidate_model_cost,
                        predicted_speedup_bps,
                        baseline_native_ns_x1000: obs.baseline_native_ns_x1000,
                        candidate_native_ns_x1000: obs.candidate_native_ns_x1000,
                    });
                }
            }
        }
        Self { violations }
    }

    pub fn verify(&self) -> Result<(), Box<GoodhartViolation>> {
        if let Some(first) = self.violations.first() {
            Err(Box::new(first.clone()))
        } else {
            Ok(())
        }
    }
}
