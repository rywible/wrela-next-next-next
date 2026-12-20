//! PR-36: Exact dyadic risk arithmetic, commit-then-challenge receipts,
//! cumulative union-bound risk ledger, blast-radius guard, and adaptive
//! proof-escalation queue.
//!
//! Zero external crates, zero floating-point rounding in risk or utility
//! inequalities, and zero edits to `core/`.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::File;
use std::io::Read;

use holw_core::core::Core;
use holw_core::hol::{HolArena, TermKind, CONST_EVAL_WASM};
use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};
use holw_core::wasm::{Val, VmOutcome};

use crate::obligation::ProofScope;

/// Maximum dyadic shift allowed when parsing or combining risk values (prevents OOM DoS).
pub const MAX_DYADIC_RISK_SHIFT: u32 = 65_536;

// ============================================================================
// Exact Arbitrary-Precision Unsigned Integer (Base 2^64)
// ============================================================================

/// Little-endian arbitrary-precision unsigned integer with canonical representation
/// (no trailing zero limbs; zero is represented by an empty `limbs` vector).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExactBigUint {
    limbs: Vec<u64>,
}

impl ExactBigUint {
    pub const fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self { limbs: vec![v] }
        }
    }

    pub fn from_u128(v: u128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let lo = v as u64;
        let hi = (v >> 64) as u64;
        if hi == 0 {
            Self { limbs: vec![lo] }
        } else {
            Self {
                limbs: vec![lo, hi],
            }
        }
    }

    pub fn from_limbs(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self { limbs }
    }

    pub fn limbs(&self) -> &[u64] {
        &self.limbs
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn to_u128(&self) -> Option<u128> {
        match self.limbs.as_slice() {
            [] => Some(0),
            [lo] => Some(u128::from(*lo)),
            [lo, hi] => Some(u128::from(*lo) | (u128::from(*hi) << 64)),
            _ => None,
        }
    }

    pub fn bit_len(&self) -> u32 {
        match self.limbs.last() {
            None => 0,
            Some(&top) => ((self.limbs.len() - 1) as u32) * 64 + (64 - top.leading_zeros()),
        }
    }

    pub fn trailing_zeros(&self) -> u32 {
        for (idx, &limb) in self.limbs.iter().enumerate() {
            if limb != 0 {
                return (idx as u32) * 64 + limb.trailing_zeros();
            }
        }
        0
    }

    pub fn shl(&self, bits: u32) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let word_shift = (bits / 64) as usize;
        let bit_shift = bits % 64;
        let mut out = vec![0u64; word_shift + self.limbs.len() + 1];
        if bit_shift == 0 {
            out[word_shift..word_shift + self.limbs.len()].copy_from_slice(&self.limbs);
        } else {
            let mut carry = 0u64;
            for (i, &limb) in self.limbs.iter().enumerate() {
                out[word_shift + i] = (limb << bit_shift) | carry;
                carry = limb >> (64 - bit_shift);
            }
            out[word_shift + self.limbs.len()] = carry;
        }
        Self::from_limbs(out)
    }

    pub fn shr(&self, bits: u32) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let word_shift = (bits / 64) as usize;
        if word_shift >= self.limbs.len() {
            return Self::zero();
        }
        let bit_shift = bits % 64;
        let rem = self.limbs.len() - word_shift;
        let mut out = vec![0u64; rem];
        if bit_shift == 0 {
            out.copy_from_slice(&self.limbs[word_shift..]);
        } else {
            for (i, slot) in out.iter_mut().enumerate().take(rem) {
                let lo = self.limbs[word_shift + i] >> bit_shift;
                let hi = if word_shift + i + 1 < self.limbs.len() {
                    self.limbs[word_shift + i + 1] << (64 - bit_shift)
                } else {
                    0
                };
                *slot = lo | hi;
            }
        }
        Self::from_limbs(out)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let max_len = self.limbs.len().max(rhs.limbs.len());
        let mut out = Vec::with_capacity(max_len + 1);
        let mut carry = 0u128;
        for i in 0..max_len {
            let a = u128::from(*self.limbs.get(i).unwrap_or(&0));
            let b = u128::from(*rhs.limbs.get(i).unwrap_or(&0));
            let sum = a + b + carry;
            out.push(sum as u64);
            carry = sum >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self::from_limbs(out)
    }

    pub fn checked_sub(&self, rhs: &Self) -> Option<Self> {
        if self < rhs {
            return None;
        }
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0u128;
        for i in 0..self.limbs.len() {
            let a = u128::from(self.limbs[i]);
            let b = u128::from(*rhs.limbs.get(i).unwrap_or(&0)) + borrow;
            if a >= b {
                out.push((a - b) as u64);
                borrow = 0;
            } else {
                out.push(((1u128 << 64) + a - b) as u64);
                borrow = 1;
            }
        }
        Some(Self::from_limbs(out))
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + rhs.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let prod = u128::from(a) * u128::from(b) + u128::from(out[i + j]) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            let mut k = i + rhs.limbs.len();
            while carry != 0 {
                let sum = u128::from(out[k]) + carry;
                out[k] = sum as u64;
                carry = sum >> 64;
                k += 1;
            }
        }
        Self::from_limbs(out)
    }

    pub fn to_lower_hex(&self) -> String {
        if self.is_zero() {
            return "0".to_owned();
        }
        let mut s = String::with_capacity(self.limbs.len() * 16);
        for (idx, &limb) in self.limbs.iter().rev().enumerate() {
            if idx == 0 {
                s.push_str(&format!("{limb:x}"));
            } else {
                s.push_str(&format!("{limb:016x}"));
            }
        }
        s
    }

    pub fn from_hex_str(raw: &str) -> Result<Self, String> {
        let hex = raw.trim_start_matches("0x").trim_start_matches("0X");
        if hex.is_empty() {
            return Err("empty hex integer".to_owned());
        }
        if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid hex integer `{raw}`"));
        }
        let trimmed = hex.trim_start_matches('0');
        if trimmed.is_empty() {
            return Ok(Self::zero());
        }
        let mut limbs = Vec::with_capacity(trimmed.len().div_ceil(16));
        let mut end = trimmed.len();
        while end > 0 {
            let start = end.saturating_sub(16);
            let chunk = &trimmed[start..end];
            let limb = u64::from_str_radix(chunk, 16)
                .map_err(|_| format!("invalid hex chunk `{chunk}`"))?;
            limbs.push(limb);
            end = start;
        }
        Ok(Self::from_limbs(limbs))
    }

    fn from_decimal_str(raw: &str) -> Result<Self, String> {
        if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid decimal integer `{raw}`"));
        }
        let ten = Self::from_u64(10);
        let mut acc = Self::zero();
        for b in raw.bytes() {
            acc = acc.mul(&ten).add(&Self::from_u64(u64::from(b - b'0')));
        }
        Ok(acc)
    }
}

impl Ord for ExactBigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        self.limbs.len().cmp(&other.limbs.len()).then_with(|| {
            for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                match a.cmp(b) {
                    Ordering::Equal => continue,
                    non_eq => return non_eq,
                }
            }
            Ordering::Equal
        })
    }
}

impl PartialOrd for ExactBigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

// ============================================================================
// Exact Dyadic Rational Risk (`mantissa / 2^shift`)
// ============================================================================

/// Exact non-negative dyadic rational `mantissa / 2^shift` normalized so:
/// - `zero` has `mantissa = 0, shift = 0`
/// - any nonzero value has either `shift == 0` or `mantissa` odd.
///
/// Guarantees ZERO floating-point precision loss even at `eps = 2^-128` or `2^-256`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DyadicRisk {
    mantissa: ExactBigUint,
    shift: u32,
}

impl DyadicRisk {
    pub const fn zero() -> Self {
        Self {
            mantissa: ExactBigUint::zero(),
            shift: 0,
        }
    }

    pub fn one() -> Self {
        Self {
            mantissa: ExactBigUint::one(),
            shift: 0,
        }
    }

    pub fn from_neg_log2(k: u16) -> Self {
        Self::normalize(ExactBigUint::one(), u32::from(k))
    }

    pub fn from_u64_shifted(num: u64, shift: u32) -> Result<Self, RiskLedgerError> {
        if shift > MAX_DYADIC_RISK_SHIFT {
            return Err(RiskLedgerError::InvalidRiskParameter(format!(
                "dyadic shift {shift} exceeds max {MAX_DYADIC_RISK_SHIFT}"
            )));
        }
        Ok(Self::normalize(ExactBigUint::from_u64(num), shift))
    }

    pub fn from_mantissa_shifted(limbs: Vec<u64>, shift: u32) -> Result<Self, RiskLedgerError> {
        if shift > MAX_DYADIC_RISK_SHIFT {
            return Err(RiskLedgerError::InvalidRiskParameter(format!(
                "dyadic shift {shift} exceeds max {MAX_DYADIC_RISK_SHIFT}"
            )));
        }
        Ok(Self::normalize(ExactBigUint::from_limbs(limbs), shift))
    }

    fn normalize(mantissa: ExactBigUint, shift: u32) -> Self {
        if mantissa.is_zero() {
            return Self::zero();
        }
        if shift == 0 {
            return Self { mantissa, shift: 0 };
        }
        let tz = mantissa.trailing_zeros().min(shift);
        if tz == 0 {
            Self { mantissa, shift }
        } else {
            Self {
                mantissa: mantissa.shr(tz),
                shift: shift - tz,
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        self.mantissa.is_zero()
    }

    pub fn mantissa(&self) -> &ExactBigUint {
        &self.mantissa
    }

    pub fn mantissa_limbs(&self) -> &[u64] {
        self.mantissa.limbs()
    }

    pub const fn shift(&self) -> u32 {
        self.shift
    }

    /// Returns `true` iff `self <= 1`.
    pub fn is_valid_probability(&self) -> bool {
        *self <= Self::one()
    }

    /// Exact addition `self + rhs`, returning `None` only if the combined shift exceeds
    /// `MAX_DYADIC_RISK_SHIFT`.
    pub fn checked_add(&self, rhs: &Self) -> Option<Self> {
        if self.is_zero() {
            return Some(rhs.clone());
        }
        if rhs.is_zero() {
            return Some(self.clone());
        }
        let max_shift = self.shift.max(rhs.shift);
        if max_shift > MAX_DYADIC_RISK_SHIFT {
            return None;
        }
        let a = self.mantissa.shl(max_shift - self.shift);
        let b = rhs.mantissa.shl(max_shift - rhs.shift);
        Some(Self::normalize(a.add(&b), max_shift))
    }

    /// Exact subtraction `self - rhs`, returning `None` if `self < rhs`.
    pub fn checked_sub(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            return Some(self.clone());
        }
        if self < rhs {
            return None;
        }
        let max_shift = self.shift.max(rhs.shift);
        if max_shift > MAX_DYADIC_RISK_SHIFT {
            return None;
        }
        let a = self.mantissa.shl(max_shift - self.shift);
        let b = rhs.mantissa.shl(max_shift - rhs.shift);
        let diff = a.checked_sub(&b)?;
        Some(Self::normalize(diff, max_shift))
    }

    /// Tightest `k` such that `self <= 2^-k` when `0 < self <= 1`.
    pub fn tight_neg_log2_bound(&self) -> Option<u32> {
        if self.is_zero() || !self.is_valid_probability() {
            return None;
        }
        let bits = self.mantissa.bit_len();
        if self.mantissa.is_one() {
            Some(self.shift)
        } else {
            self.shift.checked_sub(bits)
        }
    }

    /// Lossless canonical token for tamper-evident audit logs (`"0"` or `"<hex>p-<shift>"`).
    pub fn encode_canonical(&self) -> String {
        if self.is_zero() {
            "0".to_owned()
        } else {
            format!("{}p-{}", self.mantissa.to_lower_hex(), self.shift)
        }
    }

    /// Parses canonical `"0"`, `"<hex>p-<shift>"`, `"2^-<k>"`, or `"<dec>*2^-<k>"`.
    pub fn parse_canonical(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if s == "0" {
            return Ok(Self::zero());
        }
        if s == "1" {
            return Ok(Self::one());
        }
        if let Some(exp_str) = s.strip_prefix("2^-") {
            let shift = exp_str
                .parse::<u32>()
                .map_err(|_| format!("invalid DyadicRisk exponent `{s}`"))?;
            if shift > MAX_DYADIC_RISK_SHIFT {
                return Err(format!("DyadicRisk shift {shift} exceeds max"));
            }
            return Ok(Self::normalize(ExactBigUint::one(), shift));
        }
        if let Some((hex_part, shift_part)) = s.split_once("p-") {
            let mantissa = ExactBigUint::from_hex_str(hex_part)?;
            let shift = shift_part
                .parse::<u32>()
                .map_err(|_| format!("invalid DyadicRisk shift in `{s}`"))?;
            if shift > MAX_DYADIC_RISK_SHIFT {
                return Err(format!("DyadicRisk shift {shift} exceeds max"));
            }
            return Ok(Self::normalize(mantissa, shift));
        }
        if let Some((num_part, shift_part)) = s.split_once("*2^-") {
            let mantissa = if num_part.starts_with("0x") || num_part.starts_with("0X") {
                ExactBigUint::from_hex_str(num_part)?
            } else {
                ExactBigUint::from_decimal_str(num_part)?
            };
            let shift = shift_part
                .parse::<u32>()
                .map_err(|_| format!("invalid DyadicRisk shift in `{s}`"))?;
            if shift > MAX_DYADIC_RISK_SHIFT {
                return Err(format!("DyadicRisk shift {shift} exceeds max"));
            }
            return Ok(Self::normalize(mantissa, shift));
        }
        Err(format!("invalid DyadicRisk literal `{s}`"))
    }

    pub fn hash_into(&self, buf: &mut Vec<u8>) {
        buf.extend_from_slice(&self.shift.to_le_bytes());
        buf.extend_from_slice(&(self.mantissa.limbs.len() as u32).to_le_bytes());
        for &limb in &self.mantissa.limbs {
            buf.extend_from_slice(&limb.to_le_bytes());
        }
    }
}

impl Ord for DyadicRisk {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_zero(), other.is_zero()) {
            (true, true) => return Ordering::Equal,
            (true, false) => return Ordering::Less,
            (false, true) => return Ordering::Greater,
            (false, false) => {}
        }
        // Fast O(1) MSB exponent comparison: floor(log2(m / 2^s)) = (bit_len - 1) - s.
        let exp_a = i64::from(self.mantissa.bit_len()) - 1 - i64::from(self.shift);
        let exp_b = i64::from(other.mantissa.bit_len()) - 1 - i64::from(other.shift);
        match exp_a.cmp(&exp_b) {
            Ordering::Equal => {
                let max_shift = self.shift.max(other.shift);
                let a = self.mantissa.shl(max_shift - self.shift);
                let b = other.mantissa.shl(max_shift - other.shift);
                a.cmp(&b)
            }
            non_eq => non_eq,
        }
    }
}

impl PartialOrd for DyadicRisk {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for DyadicRisk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return f.write_str("0");
        }
        if self.shift == 0 {
            if let Some(v) = self.mantissa.to_u128() {
                return write!(f, "{v}");
            }
            return write!(f, "0x{}", self.mantissa.to_lower_hex());
        }
        if self.mantissa.is_one() {
            return write!(f, "2^-{}", self.shift);
        }
        if let Some(v) = self.mantissa.to_u128() {
            return write!(f, "{v}*2^-{}", self.shift);
        }
        write!(f, "0x{}*2^-{}", self.mantissa.to_lower_hex(), self.shift)
    }
}

// ============================================================================
// Exact Expected Continuation Utility Switch Inequality
// ============================================================================

/// Exact integer verification of the PR-36 expected continuation utility inequality:
/// `(1 - eps) * V_fast - eps * L_bug > V_continue`
///
/// For `eps = m / 2^s` (`0 <= eps <= 1`), multiplies both sides by `2^s > 0` and checks:
/// - Reject immediately if `eps > 1` or `V_fast <= V_continue`.
/// - Otherwise check `2^s * (V_fast - V_continue) > m * (V_fast + L_bug)` using exact
///   `ExactBigUint` arithmetic with ZERO floating-point rounding!
pub fn expected_continuation_utility_dominates_u64(
    v_fast: u64,
    v_continue: u64,
    l_bug: u64,
    eps: &DyadicRisk,
) -> Result<bool, RiskLedgerError> {
    if !eps.is_valid_probability() {
        return Err(RiskLedgerError::InvalidRiskParameter(format!(
            "eps={eps} exceeds 1"
        )));
    }
    if v_fast <= v_continue {
        return Ok(false);
    }
    if eps.is_zero() {
        return Ok(true);
    }
    let delta = u128::from(v_fast - v_continue);
    let risk_base = u128::from(v_fast) + u128::from(l_bug);
    let lhs = ExactBigUint::from_u128(delta).shl(eps.shift());
    let rhs = eps.mantissa().mul(&ExactBigUint::from_u128(risk_base));
    Ok(lhs > rhs)
}

/// Exact signed `i64` version of `(1 - eps) * V_fast - eps * L_bug > V_continue`,
/// used when evaluating `DeploymentUtility` / `UtilityInterval` bounds that may be negative.
///
/// Rearranges `(2^s - m) * V_fast - m * L_bug > 2^s * V_continue` cleanly into exact
/// sign-magnitude big-integer comparison with ZERO floating-point rounding.
pub fn expected_continuation_utility_dominates_i64(
    v_fast: i64,
    v_continue: i64,
    l_bug: u64,
    eps: &DyadicRisk,
) -> Result<bool, RiskLedgerError> {
    if !eps.is_valid_probability() {
        return Err(RiskLedgerError::InvalidRiskParameter(format!(
            "eps={eps} exceeds 1"
        )));
    }
    if eps.is_zero() {
        return Ok(v_fast > v_continue);
    }
    // Check `2^s * (V_fast - V_continue) > m * (V_fast + L_bug)` using signed `i128` deltas!
    let delta: i128 = i128::from(v_fast) - i128::from(v_continue);
    let risk_base: i128 = i128::from(v_fast) + i128::from(l_bug);

    let lhs_neg = delta < 0;
    let lhs_mag = ExactBigUint::from_u128(delta.unsigned_abs()).shl(eps.shift());
    let rhs_neg = risk_base < 0;
    let rhs_mag = eps
        .mantissa()
        .mul(&ExactBigUint::from_u128(risk_base.unsigned_abs()));

    let lhs_is_zero = lhs_mag.is_zero();
    let rhs_is_zero = rhs_mag.is_zero();
    let cmp = match (lhs_neg && !lhs_is_zero, rhs_neg && !rhs_is_zero) {
        (false, true) => Ordering::Greater,
        (true, false) => Ordering::Less,
        (false, false) => lhs_mag.cmp(&rhs_mag),
        (true, true) => rhs_mag.cmp(&lhs_mag),
    };
    Ok(cmp == Ordering::Greater)
}

// ============================================================================
// Explicit Risk-Ledger Errors
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RiskLedgerError {
    InvalidRiskParameter(String),
    RiskPolicyTampered {
        expected: Hash,
        got: Hash,
    },
    CommitmentMismatch(String),
    MissingPreCommitment(Hash),
    InvalidChallengeOrder {
        committed_at_seq: u64,
        challenge_seq: u64,
    },
    PredictableOrReplayedEntropy(String),
    ChallengeBindingMismatch(String),
    ScopeViolation(String),
    ExpectedUtilityNotBetter {
        v_fast: u64,
        v_continue: u64,
        l_bug: u64,
        eps: DyadicRisk,
    },
    RiskBudgetExceeded {
        current: DyadicRisk,
        requested: DyadicRisk,
        budget: DyadicRisk,
    },
    BlastRadiusExceeded {
        observed: u64,
        max_allowed: u64,
    },
    MissingDeductiveIncumbent,
    EscalationJobError(String),
    DeductiveContamination {
        deductive_thm: Hash,
        probabilistic_thm: Hash,
    },
    EntropyIo(String),
}

impl fmt::Display for RiskLedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRiskParameter(msg) => write!(f, "invalid risk parameter: {msg}"),
            Self::RiskPolicyTampered { expected, got } => write!(
                f,
                "risk policy hash tampered: expected {}, got {}",
                to_hex(expected),
                to_hex(got)
            ),
            Self::CommitmentMismatch(msg) => write!(f, "candidate commitment mismatch: {msg}"),
            Self::MissingPreCommitment(h) => write!(
                f,
                "missing pre-challenge commitment for digest {}",
                to_hex(h)
            ),
            Self::InvalidChallengeOrder {
                committed_at_seq,
                challenge_seq,
            } => write!(
                f,
                "challenge sequence {challenge_seq} must be strictly greater than commitment sequence {committed_at_seq}"
            ),
            Self::PredictableOrReplayedEntropy(msg) => {
                write!(f, "predictable or replayed host challenge entropy: {msg}")
            }
            Self::ChallengeBindingMismatch(msg) => {
                write!(f, "probabilistic checker challenge binding mismatch: {msg}")
            }
            Self::ScopeViolation(msg) => write!(f, "probabilistic scope violation: {msg}"),
            Self::ExpectedUtilityNotBetter {
                v_fast,
                v_continue,
                l_bug,
                eps,
            } => write!(
                f,
                "expected continuation utility failed: (1 - {eps}) * {v_fast} - {eps} * {l_bug} <= {v_continue}"
            ),
            Self::RiskBudgetExceeded {
                current,
                requested,
                budget,
            } => write!(
                f,
                "cumulative risk budget exceeded: {current} + {requested} > {budget}"
            ),
            Self::BlastRadiusExceeded {
                observed,
                max_allowed,
            } => write!(
                f,
                "blast radius {observed} exceeds pinned ceiling {max_allowed}"
            ),
            Self::MissingDeductiveIncumbent => {
                write!(f, "no verified eps=0 deductive incumbent recorded for fallback")
            }
            Self::EscalationJobError(msg) => write!(f, "escalation job error: {msg}"),
            Self::DeductiveContamination {
                deductive_thm,
                probabilistic_thm,
            } => write!(
                f,
                "deductive theorem {} transitively cites ProbabilisticBound theorem {}",
                to_hex(deductive_thm),
                to_hex(probabilistic_thm)
            ),
            Self::EntropyIo(msg) => write!(f, "host entropy I/O error: {msg}"),
        }
    }
}

impl std::error::Error for RiskLedgerError {}

// ============================================================================
// Pinned Risk Policy (`L_bug`, `eps_budget`, `max_blast_radius`, floor)
// ============================================================================

/// Immutable operator-pinned risk parameters hashed into `risk_policy_hash` and
/// bound into `PinnedUtilityAnchor` and every PR-36 activation audit record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RiskPolicySpec {
    pub l_bug: u64,
    pub eps_budget: DyadicRisk,
    pub max_blast_radius: u64,
    pub min_eps_neg_log2: u16,
    pub risk_policy_hash: Hash,
}

impl RiskPolicySpec {
    pub fn compute_hash(
        l_bug: u64,
        eps_budget: &DyadicRisk,
        max_blast_radius: u64,
        min_eps_neg_log2: u16,
    ) -> Hash {
        let mut buf = Vec::with_capacity(96);
        buf.extend_from_slice(b"wrela.pr36.risk_policy.v1");
        buf.extend_from_slice(&l_bug.to_le_bytes());
        eps_budget.hash_into(&mut buf);
        buf.extend_from_slice(&max_blast_radius.to_le_bytes());
        buf.extend_from_slice(&min_eps_neg_log2.to_le_bytes());
        sha256(&buf)
    }

    pub fn new(
        l_bug: u64,
        eps_budget: DyadicRisk,
        max_blast_radius: u64,
        min_eps_neg_log2: u16,
    ) -> Result<Self, RiskLedgerError> {
        let risk_policy_hash =
            Self::compute_hash(l_bug, &eps_budget, max_blast_radius, min_eps_neg_log2);
        let spec = Self {
            l_bug,
            eps_budget,
            max_blast_radius,
            min_eps_neg_log2,
            risk_policy_hash,
        };
        spec.verify_invariants()?;
        Ok(spec)
    }

    pub fn verify_invariants(&self) -> Result<(), RiskLedgerError> {
        if self.l_bug == 0 {
            return Err(RiskLedgerError::InvalidRiskParameter(
                "l_bug must be >= 1".to_owned(),
            ));
        }
        if self.eps_budget.is_zero() || !self.eps_budget.is_valid_probability() {
            return Err(RiskLedgerError::InvalidRiskParameter(format!(
                "eps_budget must lie in (0, 1], got {}",
                self.eps_budget
            )));
        }
        if self.max_blast_radius == 0 {
            return Err(RiskLedgerError::InvalidRiskParameter(
                "max_blast_radius must be >= 1".to_owned(),
            ));
        }
        if self.min_eps_neg_log2 == 0 {
            return Err(RiskLedgerError::InvalidRiskParameter(
                "min_eps_neg_log2 floor must be >= 1".to_owned(),
            ));
        }
        let expected = Self::compute_hash(
            self.l_bug,
            &self.eps_budget,
            self.max_blast_radius,
            self.min_eps_neg_log2,
        );
        if self.risk_policy_hash != expected {
            return Err(RiskLedgerError::RiskPolicyTampered {
                expected,
                got: self.risk_policy_hash,
            });
        }
        Ok(())
    }

    /// Combines a base `contract_rules_digest` with `self.risk_policy_hash` for binding
    /// into `PinnedUtilityAnchor`.
    pub fn bind_into_rules_digest(&self, base_rules_digest: &Hash) -> Hash {
        let mut buf = Vec::with_capacity(96);
        buf.extend_from_slice(b"wrela.pr36.anchored_rules.v1");
        buf.extend_from_slice(base_rules_digest);
        buf.extend_from_slice(&self.risk_policy_hash);
        sha256(&buf)
    }
}

// ============================================================================
// Host Entropy Source & Commit-Then-Challenge Protocol
// ============================================================================

/// Pluggable host entropy boundary (implemented by [`OsHostEntropy`] for `/dev/urandom`
/// in production and [`ScriptedHostEntropy`] in deterministic tests).
pub trait HostEntropySource {
    fn draw_32_bytes(&mut self) -> Result<[u8; 32], RiskLedgerError>;
}

/// Production host entropy source drawing 32 bytes directly from `/dev/urandom`.
#[derive(Debug, Default, Clone, Copy)]
pub struct OsHostEntropy;

impl HostEntropySource for OsHostEntropy {
    fn draw_32_bytes(&mut self) -> Result<[u8; 32], RiskLedgerError> {
        let mut f = File::open("/dev/urandom")
            .map_err(|e| RiskLedgerError::EntropyIo(format!("open /dev/urandom: {e}")))?;
        let mut buf = [0u8; 32];
        f.read_exact(&mut buf)
            .map_err(|e| RiskLedgerError::EntropyIo(format!("read /dev/urandom: {e}")))?;
        Ok(buf)
    }
}

/// Deterministic host entropy sequence for reproducible unit/integration tests and
/// negative controls (never used to bypass entropy validation!).
#[derive(Debug, Clone)]
pub struct ScriptedHostEntropy {
    draws: Vec<[u8; 32]>,
    cursor: usize,
}

impl ScriptedHostEntropy {
    pub fn new(draws: Vec<[u8; 32]>) -> Self {
        Self { draws, cursor: 0 }
    }

    /// Generates `count` high-entropy distinct 32-byte draws from an explicit host salt
    /// unrelated to any candidate hash.
    pub fn from_host_salt(salt: &[u8], count: usize) -> Self {
        let draws = (0..count)
            .map(|idx| {
                let mut buf = Vec::with_capacity(salt.len() + 32);
                buf.extend_from_slice(b"wrela.pr36.host_salt.v1");
                buf.extend_from_slice(salt);
                buf.extend_from_slice(&(idx as u64).to_le_bytes());
                sha256(&buf)
            })
            .collect();
        Self::new(draws)
    }
}

impl HostEntropySource for ScriptedHostEntropy {
    fn draw_32_bytes(&mut self) -> Result<[u8; 32], RiskLedgerError> {
        let Some(&bytes) = self.draws.get(self.cursor) else {
            return Err(RiskLedgerError::EntropyIo(
                "scripted host entropy exhausted".to_owned(),
            ));
        };
        self.cursor += 1;
        Ok(bytes)
    }
}

/// Step A of Commit-Then-Challenge: cryptographic commitment to a candidate's CAS
/// content hash recorded BEFORE any host challenge entropy is drawn.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateCommitment {
    pub candidate_hash: Hash,
    pub committed_at_seq: u64,
    pub prev_audit_hash: Hash,
    pub commitment_digest: Hash,
}

impl CandidateCommitment {
    pub fn compute_digest(
        candidate_hash: &Hash,
        committed_at_seq: u64,
        prev_audit_hash: &Hash,
    ) -> Hash {
        let mut buf = Vec::with_capacity(112);
        buf.extend_from_slice(b"wrela.pr36.commitment.v1");
        buf.extend_from_slice(candidate_hash);
        buf.extend_from_slice(&committed_at_seq.to_le_bytes());
        buf.extend_from_slice(prev_audit_hash);
        sha256(&buf)
    }

    pub fn new(candidate_hash: Hash, committed_at_seq: u64, prev_audit_hash: Hash) -> Self {
        let commitment_digest =
            Self::compute_digest(&candidate_hash, committed_at_seq, &prev_audit_hash);
        Self {
            candidate_hash,
            committed_at_seq,
            prev_audit_hash,
            commitment_digest,
        }
    }

    pub fn verify(&self) -> Result<(), RiskLedgerError> {
        let expected = Self::compute_digest(
            &self.candidate_hash,
            self.committed_at_seq,
            &self.prev_audit_hash,
        );
        if self.commitment_digest != expected {
            return Err(RiskLedgerError::CommitmentMismatch(format!(
                "expected {}, got {}",
                to_hex(&expected),
                to_hex(&self.commitment_digest)
            )));
        }
        Ok(())
    }
}

/// Step B of Commit-Then-Challenge: post-commit host entropy receipt cryptographically
/// bound to `commitment_digest`, `candidate_hash`, `raw_host_entropy`, and `prev_audit_hash`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChallengeReceipt {
    pub commitment: CandidateCommitment,
    pub challenge_seq: u64,
    pub raw_host_entropy: [u8; 32],
    pub challenge_digest: Hash,
}

impl ChallengeReceipt {
    pub fn compute_challenge_digest(
        commitment_digest: &Hash,
        candidate_hash: &Hash,
        raw_host_entropy: &[u8; 32],
        prev_audit_hash: &Hash,
    ) -> Hash {
        let mut buf = Vec::with_capacity(160);
        buf.extend_from_slice(b"wrela.pr36.challenge.v1");
        buf.extend_from_slice(commitment_digest);
        buf.extend_from_slice(candidate_hash);
        buf.extend_from_slice(raw_host_entropy);
        buf.extend_from_slice(prev_audit_hash);
        sha256(&buf)
    }

    /// Validates that `raw_host_entropy` is non-zero, non-constant, not trivially derived
    /// from the candidate/commitment/prev-audit hash, and not previously replayed.
    pub fn validate_entropy(
        commitment: &CandidateCommitment,
        raw_host_entropy: &[u8; 32],
        used_nonces: &BTreeSet<[u8; 32]>,
    ) -> Result<(), RiskLedgerError> {
        if *raw_host_entropy == [0u8; 32] {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(
                "all-zero challenge entropy rejected".to_owned(),
            ));
        }
        if raw_host_entropy.iter().all(|&b| b == raw_host_entropy[0]) {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                "constant-byte (0x{:02x}) challenge entropy rejected",
                raw_host_entropy[0]
            )));
        }
        if *raw_host_entropy == commitment.candidate_hash {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(
                "challenge entropy equals candidate_hash".to_owned(),
            ));
        }
        if *raw_host_entropy == commitment.commitment_digest {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(
                "challenge entropy equals commitment_digest".to_owned(),
            ));
        }
        if *raw_host_entropy == commitment.prev_audit_hash {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(
                "challenge entropy equals prev_audit_hash".to_owned(),
            ));
        }
        if *raw_host_entropy == sha256(&commitment.candidate_hash) {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(
                "challenge entropy equals sha256(candidate_hash)".to_owned(),
            ));
        }
        if *raw_host_entropy == sha256(&commitment.commitment_digest) {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(
                "challenge entropy equals sha256(commitment_digest)".to_owned(),
            ));
        }
        if *raw_host_entropy == sha256(&commitment.prev_audit_hash) {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(
                "challenge entropy equals sha256(prev_audit_hash)".to_owned(),
            ));
        }
        if used_nonces.contains(raw_host_entropy) {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                "challenge entropy nonce {} was already used",
                to_hex(raw_host_entropy)
            )));
        }
        Ok(())
    }

    pub fn draw(
        commitment: CandidateCommitment,
        challenge_seq: u64,
        entropy_source: &mut dyn HostEntropySource,
        used_nonces: &BTreeSet<[u8; 32]>,
    ) -> Result<Self, RiskLedgerError> {
        commitment.verify()?;
        if challenge_seq <= commitment.committed_at_seq {
            return Err(RiskLedgerError::InvalidChallengeOrder {
                committed_at_seq: commitment.committed_at_seq,
                challenge_seq,
            });
        }
        let raw_host_entropy = entropy_source.draw_32_bytes()?;
        Self::validate_entropy(&commitment, &raw_host_entropy, used_nonces)?;
        let challenge_digest = Self::compute_challenge_digest(
            &commitment.commitment_digest,
            &commitment.candidate_hash,
            &raw_host_entropy,
            &commitment.prev_audit_hash,
        );
        Ok(Self {
            commitment,
            challenge_seq,
            raw_host_entropy,
            challenge_digest,
        })
    }

    pub fn verify(&self, used_nonces: &BTreeSet<[u8; 32]>) -> Result<(), RiskLedgerError> {
        self.commitment.verify()?;
        if self.challenge_seq <= self.commitment.committed_at_seq {
            return Err(RiskLedgerError::InvalidChallengeOrder {
                committed_at_seq: self.commitment.committed_at_seq,
                challenge_seq: self.challenge_seq,
            });
        }
        Self::validate_entropy(&self.commitment, &self.raw_host_entropy, used_nonces)?;
        let expected = Self::compute_challenge_digest(
            &self.commitment.commitment_digest,
            &self.commitment.candidate_hash,
            &self.raw_host_entropy,
            &self.commitment.prev_audit_hash,
        );
        if self.challenge_digest != expected {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "challenge_digest mismatch: expected {}, got {}",
                to_hex(&expected),
                to_hex(&self.challenge_digest)
            )));
        }
        Ok(())
    }
}

// ============================================================================
// Post-Commit Challenge Derivation & PR-35 Checker WasmEval Binding
// ============================================================================

/// Kind of PR-35 probabilistic checker whose `WasmEval` input bytes are bound to
/// `ChallengeReceipt::challenge_digest`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ProbabilisticCheckerKind {
    SchwartzZippel,
    Freivalds,
    CustomChallengeBound,
}

impl ProbabilisticCheckerKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SchwartzZippel => "schwartz_zippel",
            Self::Freivalds => "freivalds",
            Self::CustomChallengeBound => "custom_challenge_bound",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "schwartz_zippel" => Ok(Self::SchwartzZippel),
            "freivalds" => Ok(Self::Freivalds),
            "custom_challenge_bound" => Ok(Self::CustomChallengeBound),
            other => Err(format!("unknown ProbabilisticCheckerKind `{other}`")),
        }
    }
}

impl fmt::Display for ProbabilisticCheckerKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

fn expand_challenge_stream(tag: &[u8], challenge_digest: &Hash, num_u32: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(num_u32);
    let mut block_idx = 0u64;
    while out.len() < num_u32 {
        let mut buf = Vec::with_capacity(tag.len() + 40);
        buf.extend_from_slice(tag);
        buf.extend_from_slice(challenge_digest);
        buf.extend_from_slice(&block_idx.to_le_bytes());
        let block = sha256(&buf);
        for chunk in block.as_chunks::<4>().0 {
            if out.len() == num_u32 {
                break;
            }
            out.push(u32::from_le_bytes(*chunk));
        }
        block_idx += 1;
    }
    out
}

/// Deterministically derives PR-35 Schwartz-Zippel challenge vectors in `F_prime^num_vars`
/// strictly from `challenge_digest`.
pub fn derive_sz_challenges_from_digest(
    challenge_digest: &Hash,
    prime: u32,
    num_vars: usize,
    trials: usize,
) -> Vec<Vec<u32>> {
    assert!(prime >= 2, "Schwartz-Zippel prime must be >= 2");
    let words = expand_challenge_stream(
        b"wrela.pr36.sz_chal.v1",
        challenge_digest,
        trials.saturating_mul(num_vars),
    );
    let mut idx = 0usize;
    let mut out = Vec::with_capacity(trials);
    for _ in 0..trials {
        let mut v = Vec::with_capacity(num_vars);
        for _ in 0..num_vars {
            v.push(words[idx] % prime);
            idx += 1;
        }
        out.push(v);
    }
    out
}

/// Deterministically derives PR-35 Freivalds challenge vectors in `F_prime^n`
/// strictly from `challenge_digest`.
pub fn derive_freivalds_challenges_from_digest(
    challenge_digest: &Hash,
    prime: u32,
    n: usize,
    trials: usize,
) -> Vec<Vec<u16>> {
    assert!(prime >= 2 && prime <= u32::from(u16::MAX) + 1);
    let words = expand_challenge_stream(
        b"wrela.pr36.fv_chal.v1",
        challenge_digest,
        trials.saturating_mul(n),
    );
    let mut idx = 0usize;
    let mut out = Vec::with_capacity(trials);
    for _ in 0..trials {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push((words[idx] % prime) as u16);
            idx += 1;
        }
        out.push(v);
    }
    out
}

/// Bundle proving a probabilistic promotion passed a PR-35 randomized checker bound to
/// the exact post-commit `challenge_digest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbabilisticPromotionEvidence {
    pub checker_kind: ProbabilisticCheckerKind,
    pub max_eps_neg_log2: u16,
    pub blast_radius: u64,
    pub soundness_thm_hash: Hash,
    pub target_bound_thm_hash: Hash,
    pub wasm_eval_thm_hash: Hash,
    pub checker_wasm_hash: Hash,
    pub challenge_receipt: ChallengeReceipt,
}

/// Inspects a `Core`-admitted `WasmEval` theorem to extract `(wasm_hash, input_bytes, fuel)`
/// and verify that its outcome is `VmOutcome::Ok(Some(Val::I32(1)))`.
pub fn inspect_wasm_eval_accept_thm(
    core: &Core,
    wasm_eval_thm_hash: Hash,
) -> Result<(Hash, Vec<u8>, u64), RiskLedgerError> {
    let entry = core.by_thm(&wasm_eval_thm_hash).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(format!(
            "wasm_eval_thm {} not admitted in Core",
            to_hex(&wasm_eval_thm_hash)
        ))
    })?;
    if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "wasm_eval_thm {} uses forbidden axioms 0x{:x}",
            to_hex(&wasm_eval_thm_hash),
            entry.used_axioms
        )));
    }
    let thm = core.kernel().get_thm(&wasm_eval_thm_hash).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch("wasm_eval_thm missing from kernel".to_owned())
    })?;
    if !thm.hyps.is_empty() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval_thm has open hypotheses".to_owned(),
        ));
    }
    let arena = core.kernel().arena();
    extract_wasm_eval_accept_from_concl(arena, thm.concl)
}

fn extract_wasm_eval_accept_from_concl(
    arena: &HolArena,
    concl: holw_core::hol::TermId,
) -> Result<(Hash, Vec<u8>, u64), RiskLedgerError> {
    // Conclusion has shape `((= (CONST_EVAL_WASM wasm_hash input_bytes fuel)) OutcomeLit(Ok(Some(I32(1)))))`
    let TermKind::App(eq_lhs, rhs) = arena
        .terms
        .get(concl)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval conclusion is not an equality".to_owned(),
        ));
    };
    match arena
        .terms
        .get(*rhs)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    {
        TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))) => {}
        other => {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "wasm_eval outcome is not Ok(Some(I32(1))): {other:?}"
            )));
        }
    }
    let TermKind::App(_eq_c, lhs) = arena
        .terms
        .get(*eq_lhs)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval equality lhs malformed".to_owned(),
        ));
    };
    let TermKind::App(app2, fuel_tm) = arena
        .terms
        .get(*lhs)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval lhs missing fuel arg".to_owned(),
        ));
    };
    let TermKind::App(app1, input_tm) = arena
        .terms
        .get(*app2)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval lhs missing input arg".to_owned(),
        ));
    };
    let TermKind::App(eval_c, hash_tm) = arena
        .terms
        .get(*app1)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval lhs missing hash arg".to_owned(),
        ));
    };
    match arena
        .terms
        .get(*eval_c)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    {
        TermKind::Const(id, _) if *id == CONST_EVAL_WASM => {}
        other => {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "wasm_eval lhs head is not CONST_EVAL_WASM: {other:?}"
            )));
        }
    }
    let TermKind::HashLit(wasm_hash) = arena
        .terms
        .get(*hash_tm)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval wasm hash is not HashLit".to_owned(),
        ));
    };
    let TermKind::BytesLit(input_bytes) = arena
        .terms
        .get(*input_tm)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval input is not BytesLit".to_owned(),
        ));
    };
    let TermKind::U64Lit(fuel) = arena
        .terms
        .get(*fuel_tm)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "wasm_eval fuel is not U64Lit".to_owned(),
        ));
    };
    Ok((*wasm_hash, input_bytes.clone(), *fuel))
}

fn read_u32_le(bytes: &[u8], offset: usize) -> Result<u32, RiskLedgerError> {
    let slice = bytes.get(offset..offset + 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(format!(
            "checker input truncated at offset {offset}"
        ))
    })?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

/// Verifies that the admitted PR-35 checker theorems (`soundness_thm_hash`,
/// `target_bound_thm_hash`, `wasm_eval_thm_hash`) are valid in `core` AND that the
/// `WasmEval` input bytes were evaluated against the exact `challenge_digest`-derived
/// challenge vectors!
#[allow(clippy::too_many_arguments)]
pub fn verify_probabilistic_checker_binding(
    core: &Core,
    checker_kind: ProbabilisticCheckerKind,
    checker_wasm_hash: Hash,
    soundness_thm_hash: Hash,
    target_bound_thm_hash: Hash,
    wasm_eval_thm_hash: Hash,
    challenge_digest: &Hash,
) -> Result<(), RiskLedgerError> {
    for (role, thm_hash) in [
        ("soundness_thm", soundness_thm_hash),
        ("target_bound_thm", target_bound_thm_hash),
    ] {
        let entry = core.by_thm(&thm_hash).ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(format!(
                "{role} {} not admitted in Core",
                to_hex(&thm_hash)
            ))
        })?;
        if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "{role} {} uses forbidden axioms 0x{:x}",
                to_hex(&thm_hash),
                entry.used_axioms
            )));
        }
        let thm = core.kernel().get_thm(&thm_hash).ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(format!("{role} missing from kernel"))
        })?;
        if !thm.hyps.is_empty() {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "{role} has open hypotheses"
            )));
        }
    }

    let (actual_wasm_hash, input_bytes, _fuel) =
        inspect_wasm_eval_accept_thm(core, wasm_eval_thm_hash)?;
    if actual_wasm_hash != checker_wasm_hash {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "wasm_eval executed module {} != declared checker {}",
            to_hex(&actual_wasm_hash),
            to_hex(&checker_wasm_hash)
        )));
    }

    match checker_kind {
        ProbabilisticCheckerKind::SchwartzZippel => {
            if input_bytes.len() < 20 {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Schwartz-Zippel input shorter than 20-byte header".to_owned(),
                ));
            }
            let prime = read_u32_le(&input_bytes, 0)?;
            let num_vars = read_u32_le(&input_bytes, 4)? as usize;
            let num_trials = read_u32_le(&input_bytes, 8)? as usize;
            let p_len = read_u32_le(&input_bytes, 12)? as usize;
            let q_len = read_u32_le(&input_bytes, 16)? as usize;
            if prime < 2 || num_vars == 0 || num_trials == 0 {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Schwartz-Zippel input header has invalid prime/num_vars/num_trials".to_owned(),
                ));
            }
            let chal_offset = 20usize
                .checked_add(p_len.checked_mul(8).ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("p_len overflow".to_owned())
                })?)
                .and_then(|v| v.checked_add(q_len.checked_mul(8)?))
                .ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("header offset overflow".to_owned())
                })?;
            let expected_chal_bytes = num_trials
                .checked_mul(num_vars)
                .and_then(|v| v.checked_mul(4))
                .ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("challenge size overflow".to_owned())
                })?;
            if input_bytes.len() != chal_offset.saturating_add(expected_chal_bytes) {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "Schwartz-Zippel input length {} != expected {}",
                    input_bytes.len(),
                    chal_offset.saturating_add(expected_chal_bytes)
                )));
            }
            let expected_chals =
                derive_sz_challenges_from_digest(challenge_digest, prime, num_vars, num_trials);
            let mut expected_tail = Vec::with_capacity(expected_chal_bytes);
            for vec in &expected_chals {
                for &coord in vec {
                    expected_tail.extend_from_slice(&coord.to_le_bytes());
                }
            }
            if &input_bytes[chal_offset..] != expected_tail.as_slice() {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Schwartz-Zippel WasmEval challenge vectors do not match post-commit challenge_digest"
                        .to_owned(),
                ));
            }
        }
        ProbabilisticCheckerKind::Freivalds => {
            if input_bytes.len() < 12 {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Freivalds input shorter than 12-byte header".to_owned(),
                ));
            }
            let prime = read_u32_le(&input_bytes, 0)?;
            let n = read_u32_le(&input_bytes, 4)? as usize;
            let num_trials = read_u32_le(&input_bytes, 8)? as usize;
            if prime < 2 || prime > u32::from(u16::MAX) + 1 || n == 0 || num_trials == 0 {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Freivalds input header has invalid prime/n/num_trials".to_owned(),
                ));
            }
            let mats_bytes = n
                .checked_mul(n)
                .and_then(|v| v.checked_mul(6))
                .ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("matrix size overflow".to_owned())
                })?;
            let chal_offset = 12usize.checked_add(mats_bytes).ok_or_else(|| {
                RiskLedgerError::ChallengeBindingMismatch("freivalds offset overflow".to_owned())
            })?;
            let expected_chal_bytes = num_trials
                .checked_mul(n)
                .and_then(|v| v.checked_mul(2))
                .ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("challenge size overflow".to_owned())
                })?;
            if input_bytes.len() != chal_offset.saturating_add(expected_chal_bytes) {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "Freivalds input length {} != expected {}",
                    input_bytes.len(),
                    chal_offset.saturating_add(expected_chal_bytes)
                )));
            }
            let expected_chals =
                derive_freivalds_challenges_from_digest(challenge_digest, prime, n, num_trials);
            let mut expected_tail = Vec::with_capacity(expected_chal_bytes);
            for vec in &expected_chals {
                for &coord in vec {
                    expected_tail.extend_from_slice(&coord.to_le_bytes());
                }
            }
            if &input_bytes[chal_offset..] != expected_tail.as_slice() {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Freivalds WasmEval challenge vectors do not match post-commit challenge_digest"
                        .to_owned(),
                ));
            }
        }
        ProbabilisticCheckerKind::CustomChallengeBound => {
            if input_bytes.len() < 32 || &input_bytes[input_bytes.len() - 32..] != challenge_digest {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "custom checker WasmEval input does not end with exact post-commit challenge_digest"
                        .to_owned(),
                ));
            }
        }
    }
    Ok(())
}

// ============================================================================
// Adaptive Proof-Escalation Queue & Cumulative Union-Bound Risk Ledger
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EscalationTrigger {
    CumulativeRiskCeiling,
    BlastRadiusCeiling,
    ManualEscalation,
}

impl EscalationTrigger {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CumulativeRiskCeiling => "cumulative_risk_ceiling",
            Self::BlastRadiusCeiling => "blast_radius_ceiling",
            Self::ManualEscalation => "manual_escalation",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "cumulative_risk_ceiling" => Ok(Self::CumulativeRiskCeiling),
            "blast_radius_ceiling" => Ok(Self::BlastRadiusCeiling),
            "manual_escalation" => Ok(Self::ManualEscalation),
            other => Err(format!("unknown EscalationTrigger `{other}`")),
        }
    }
}

impl fmt::Display for EscalationTrigger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EscalationJobStatus {
    Queued,
    Discharged { deductive_thm_hash: Hash },
}

impl EscalationJobStatus {
    pub fn encode(&self) -> String {
        match self {
            Self::Queued => "queued".to_owned(),
            Self::Discharged { deductive_thm_hash } => {
                format!("discharged:{}", to_hex(deductive_thm_hash))
            }
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        if s == "queued" {
            return Ok(Self::Queued);
        }
        if let Some(hex) = s.strip_prefix("discharged:") {
            let h = from_hex(hex)
                .ok_or_else(|| format!("invalid discharged deductive_thm_hash `{hex}`"))?;
            return Ok(Self::Discharged {
                deductive_thm_hash: h,
            });
        }
        Err(format!("unknown EscalationJobStatus `{s}`"))
    }
}

impl fmt::Display for EscalationJobStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Queued => f.write_str("queued"),
            Self::Discharged { deductive_thm_hash } => {
                write!(f, "discharged({})", &to_hex(deductive_thm_hash)[..16])
            }
        }
    }
}

/// Typed background proof-escalation job queued whenever a probabilistic deployment hits
/// the cumulative risk cap or blast-radius ceiling and falls back to `eps = 0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofEscalationJob {
    pub job_id: Hash,
    pub candidate_module_hash: Hash,
    pub current_eps_neg_log2: u16,
    pub target_scope: ProofScope,
    pub trigger_reason: EscalationTrigger,
    pub queued_at_seq: u64,
    pub status: EscalationJobStatus,
}

impl ProofEscalationJob {
    pub fn compute_job_id(
        candidate_module_hash: &Hash,
        current_eps_neg_log2: u16,
        target_scope: ProofScope,
        trigger_reason: EscalationTrigger,
        queued_at_seq: u64,
    ) -> Hash {
        let mut buf = Vec::with_capacity(96);
        buf.extend_from_slice(b"wrela.pr36.escalation_job.v1");
        buf.extend_from_slice(candidate_module_hash);
        buf.extend_from_slice(&current_eps_neg_log2.to_le_bytes());
        target_scope.encode_digest_bytes(&mut buf);
        let trig = trigger_reason.as_str();
        buf.extend_from_slice(&(trig.len() as u64).to_le_bytes());
        buf.extend_from_slice(trig.as_bytes());
        buf.extend_from_slice(&queued_at_seq.to_le_bytes());
        sha256(&buf)
    }

    pub fn new_queued(
        candidate_module_hash: Hash,
        current_eps_neg_log2: u16,
        target_scope: ProofScope,
        trigger_reason: EscalationTrigger,
        queued_at_seq: u64,
    ) -> Result<Self, RiskLedgerError> {
        if !target_scope.is_deductive() {
            return Err(RiskLedgerError::ScopeViolation(format!(
                "escalation target_scope must be deductive (eps=0), got {target_scope}"
            )));
        }
        if current_eps_neg_log2 == 0 {
            return Err(RiskLedgerError::InvalidRiskParameter(
                "current_eps_neg_log2 must be >= 1 for probabilistic escalation".to_owned(),
            ));
        }
        let job_id = Self::compute_job_id(
            &candidate_module_hash,
            current_eps_neg_log2,
            target_scope,
            trigger_reason,
            queued_at_seq,
        );
        Ok(Self {
            job_id,
            candidate_module_hash,
            current_eps_neg_log2,
            target_scope,
            trigger_reason,
            queued_at_seq,
            status: EscalationJobStatus::Queued,
        })
    }

    pub fn verify_job_id(&self) -> Result<(), RiskLedgerError> {
        if !self.target_scope.is_deductive() {
            return Err(RiskLedgerError::ScopeViolation(format!(
                "escalation target_scope must be deductive (eps=0), got {}",
                self.target_scope
            )));
        }
        let expected = Self::compute_job_id(
            &self.candidate_module_hash,
            self.current_eps_neg_log2,
            self.target_scope,
            self.trigger_reason,
            self.queued_at_seq,
        );
        if self.job_id != expected {
            return Err(RiskLedgerError::EscalationJobError(format!(
                "job_id mismatch: expected {}, got {}",
                to_hex(&expected),
                to_hex(&self.job_id)
            )));
        }
        Ok(())
    }
}

/// Active probabilistic risk allocation held by a candidate until discharged to `eps = 0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RiskAllocation {
    pub candidate_module_hash: Hash,
    pub eps: DyadicRisk,
    pub max_eps_neg_log2: u16,
    pub blast_radius: u64,
    pub admitted_at_seq: u64,
    pub checker_kind: ProbabilisticCheckerKind,
    pub soundness_thm_hash: Hash,
    pub target_bound_thm_hash: Hash,
    pub wasm_eval_thm_hash: Hash,
    pub checker_wasm_hash: Hash,
    pub challenge_digest: Hash,
}

/// Persisted PR-36 risk-ledger & commit-then-challenge metadata embedded into v6
/// `ActivationRecord`s and hashed into `wrela.activation_record.v6`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RiskAuditRecord {
    pub policy: RiskPolicySpec,
    pub cumulative_risk_before: DyadicRisk,
    pub cumulative_risk_after: DyadicRisk,
    pub entry_eps: DyadicRisk,
    pub blast_radius: u64,
    pub last_deductive_incumbent: Hash,
    pub challenge_receipt: Option<ChallengeReceipt>,
    pub checker_kind: Option<ProbabilisticCheckerKind>,
    pub soundness_thm_hash: Option<Hash>,
    pub target_bound_thm_hash: Option<Hash>,
    pub wasm_eval_thm_hash: Option<Hash>,
    pub checker_wasm_hash: Option<Hash>,
    pub escalation_job: Option<ProofEscalationJob>,
}

pub const PR36_RISK_AUDIT_KEYS: &[&str] = &[
    "rl_l_bug",
    "rl_eps_budget",
    "rl_max_blast",
    "rl_min_neg_log2",
    "rl_policy_hash",
    "rl_cum_before",
    "rl_cum_after",
    "rl_entry_eps",
    "rl_blast",
    "rl_last_ded",
    "rl_commit_seq",
    "rl_commit_prev",
    "rl_commit_dig",
    "rl_chal_seq",
    "rl_chal_ent",
    "rl_chal_dig",
    "rl_chk_kind",
    "rl_snd_thm",
    "rl_bnd_thm",
    "rl_eval_thm",
    "rl_chk_wasm",
    "rl_esc_id",
    "rl_esc_cand",
    "rl_esc_eps_k",
    "rl_esc_target",
    "rl_esc_trig",
    "rl_esc_qseq",
    "rl_esc_status",
];

impl RiskAuditRecord {
    pub fn hash_into(&self, buf: &mut Vec<u8>) {
        buf.extend_from_slice(&self.policy.l_bug.to_le_bytes());
        self.policy.eps_budget.hash_into(buf);
        buf.extend_from_slice(&self.policy.max_blast_radius.to_le_bytes());
        buf.extend_from_slice(&self.policy.min_eps_neg_log2.to_le_bytes());
        buf.extend_from_slice(&self.policy.risk_policy_hash);
        self.cumulative_risk_before.hash_into(buf);
        self.cumulative_risk_after.hash_into(buf);
        self.entry_eps.hash_into(buf);
        buf.extend_from_slice(&self.blast_radius.to_le_bytes());
        buf.extend_from_slice(&self.last_deductive_incumbent);

        match &self.challenge_receipt {
            Some(r) => {
                buf.push(1);
                buf.extend_from_slice(&r.commitment.candidate_hash);
                buf.extend_from_slice(&r.commitment.committed_at_seq.to_le_bytes());
                buf.extend_from_slice(&r.commitment.prev_audit_hash);
                buf.extend_from_slice(&r.commitment.commitment_digest);
                buf.extend_from_slice(&r.challenge_seq.to_le_bytes());
                buf.extend_from_slice(&r.raw_host_entropy);
                buf.extend_from_slice(&r.challenge_digest);
            }
            None => buf.push(0),
        }
        match self.checker_kind {
            Some(k) => {
                buf.push(1);
                let s = k.as_str();
                buf.extend_from_slice(&(s.len() as u64).to_le_bytes());
                buf.extend_from_slice(s.as_bytes());
            }
            None => buf.push(0),
        }
        for opt in [
            self.soundness_thm_hash,
            self.target_bound_thm_hash,
            self.wasm_eval_thm_hash,
            self.checker_wasm_hash,
        ] {
            match opt {
                Some(h) => {
                    buf.push(1);
                    buf.extend_from_slice(&h);
                }
                None => buf.push(0),
            }
        }
        match &self.escalation_job {
            Some(job) => {
                buf.push(1);
                buf.extend_from_slice(&job.job_id);
                buf.extend_from_slice(&job.candidate_module_hash);
                buf.extend_from_slice(&job.current_eps_neg_log2.to_le_bytes());
                job.target_scope.encode_digest_bytes(buf);
                let trig = job.trigger_reason.as_str();
                buf.extend_from_slice(&(trig.len() as u64).to_le_bytes());
                buf.extend_from_slice(trig.as_bytes());
                buf.extend_from_slice(&job.queued_at_seq.to_le_bytes());
                let st = job.status.encode();
                buf.extend_from_slice(&(st.len() as u64).to_le_bytes());
                buf.extend_from_slice(st.as_bytes());
            }
            None => buf.push(0),
        }
    }

    pub fn encode_fields(&self, out: &mut String) {
        use std::fmt::Write as _;

        let opt_hash = |h: Option<Hash>| -> String {
            h.as_ref().map_or_else(|| "none".to_owned(), to_hex)
        };
        let (commit_seq, commit_prev, commit_dig, chal_seq, chal_ent, chal_dig) =
            match &self.challenge_receipt {
                Some(r) => (
                    r.commitment.committed_at_seq.to_string(),
                    to_hex(&r.commitment.prev_audit_hash),
                    to_hex(&r.commitment.commitment_digest),
                    r.challenge_seq.to_string(),
                    to_hex(&r.raw_host_entropy),
                    to_hex(&r.challenge_digest),
                ),
                None => (
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                ),
            };
        let chk_kind = self
            .checker_kind
            .map_or_else(|| "none".to_owned(), |k| k.as_str().to_owned());
        let (esc_id, esc_cand, esc_k, esc_target, esc_trig, esc_qseq, esc_status) =
            match &self.escalation_job {
                Some(j) => (
                    to_hex(&j.job_id),
                    to_hex(&j.candidate_module_hash),
                    j.current_eps_neg_log2.to_string(),
                    j.target_scope.to_string(),
                    j.trigger_reason.as_str().to_owned(),
                    j.queued_at_seq.to_string(),
                    j.status.encode(),
                ),
                None => (
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                    "none".to_owned(),
                ),
            };

        let _ = write!(
            out,
            ";rl_l_bug={};rl_eps_budget={};rl_max_blast={};rl_min_neg_log2={};rl_policy_hash={};rl_cum_before={};rl_cum_after={};rl_entry_eps={};rl_blast={};rl_last_ded={};rl_commit_seq={};rl_commit_prev={};rl_commit_dig={};rl_chal_seq={};rl_chal_ent={};rl_chal_dig={};rl_chk_kind={};rl_snd_thm={};rl_bnd_thm={};rl_eval_thm={};rl_chk_wasm={};rl_esc_id={};rl_esc_cand={};rl_esc_eps_k={};rl_esc_target={};rl_esc_trig={};rl_esc_qseq={};rl_esc_status={}",
            self.policy.l_bug,
            self.policy.eps_budget.encode_canonical(),
            self.policy.max_blast_radius,
            self.policy.min_eps_neg_log2,
            to_hex(&self.policy.risk_policy_hash),
            self.cumulative_risk_before.encode_canonical(),
            self.cumulative_risk_after.encode_canonical(),
            self.entry_eps.encode_canonical(),
            self.blast_radius,
            to_hex(&self.last_deductive_incumbent),
            commit_seq,
            commit_prev,
            commit_dig,
            chal_seq,
            chal_ent,
            chal_dig,
            chk_kind,
            opt_hash(self.soundness_thm_hash),
            opt_hash(self.target_bound_thm_hash),
            opt_hash(self.wasm_eval_thm_hash),
            opt_hash(self.checker_wasm_hash),
            esc_id,
            esc_cand,
            esc_k,
            esc_target,
            esc_trig,
            esc_qseq,
            esc_status,
        );
    }

    pub fn decode_fields(
        fields: &BTreeMap<&str, &str>,
        candidate_hash: Hash,
    ) -> Result<Self, String> {
        let req = |k: &str| -> Result<&str, String> {
            fields
                .get(k)
                .copied()
                .ok_or_else(|| format!("missing PR-36 risk audit field: {k}"))
        };
        let req_hash = |k: &str| -> Result<Hash, String> {
            let s = req(k)?;
            from_hex(s).ok_or_else(|| format!("invalid hex hash in field {k}: {s}"))
        };
        let opt_hash = |k: &str| -> Result<Option<Hash>, String> {
            let s = req(k)?;
            if s == "none" {
                Ok(None)
            } else {
                from_hex(s)
                    .map(Some)
                    .ok_or_else(|| format!("invalid hex hash in field {k}: {s}"))
            }
        };
        let req_u64 = |k: &str| -> Result<u64, String> {
            req(k)?
                .parse::<u64>()
                .map_err(|_| format!("invalid u64 in field {k}"))
        };
        let opt_u64 = |k: &str| -> Result<Option<u64>, String> {
            let s = req(k)?;
            if s == "none" {
                Ok(None)
            } else {
                s.parse::<u64>()
                    .map(Some)
                    .map_err(|_| format!("invalid u64 in field {k}"))
            }
        };
        let opt_u16 = |k: &str| -> Result<Option<u16>, String> {
            let s = req(k)?;
            if s == "none" {
                Ok(None)
            } else {
                s.parse::<u16>()
                    .map(Some)
                    .map_err(|_| format!("invalid u16 in field {k}"))
            }
        };

        let l_bug = req_u64("rl_l_bug")?;
        let eps_budget = DyadicRisk::parse_canonical(req("rl_eps_budget")?)?;
        let max_blast_radius = req_u64("rl_max_blast")?;
        let min_eps_neg_log2 = req("rl_min_neg_log2")?
            .parse::<u16>()
            .map_err(|_| "invalid u16 in field rl_min_neg_log2".to_owned())?;
        let risk_policy_hash = req_hash("rl_policy_hash")?;
        let policy = RiskPolicySpec {
            l_bug,
            eps_budget,
            max_blast_radius,
            min_eps_neg_log2,
            risk_policy_hash,
        };
        policy
            .verify_invariants()
            .map_err(|e| format!("invalid persisted risk policy: {e}"))?;

        let cumulative_risk_before = DyadicRisk::parse_canonical(req("rl_cum_before")?)?;
        let cumulative_risk_after = DyadicRisk::parse_canonical(req("rl_cum_after")?)?;
        let entry_eps = DyadicRisk::parse_canonical(req("rl_entry_eps")?)?;
        let blast_radius = req_u64("rl_blast")?;
        let last_deductive_incumbent = req_hash("rl_last_ded")?;

        let challenge_receipt = match (
            opt_u64("rl_commit_seq")?,
            opt_hash("rl_commit_prev")?,
            opt_hash("rl_commit_dig")?,
            opt_u64("rl_chal_seq")?,
            opt_hash("rl_chal_ent")?,
            opt_hash("rl_chal_dig")?,
        ) {
            (None, None, None, None, None, None) => None,
            (
                Some(committed_at_seq),
                Some(prev_audit_hash),
                Some(commitment_digest),
                Some(challenge_seq),
                Some(raw_host_entropy),
                Some(challenge_digest),
            ) => Some(ChallengeReceipt {
                commitment: CandidateCommitment {
                    candidate_hash,
                    committed_at_seq,
                    prev_audit_hash,
                    commitment_digest,
                },
                challenge_seq,
                raw_host_entropy,
                challenge_digest,
            }),
            _ => {
                return Err("incomplete PR-36 commit-then-challenge fields".to_owned());
            }
        };

        let checker_kind = match req("rl_chk_kind")? {
            "none" => None,
            other => Some(ProbabilisticCheckerKind::parse(other)?),
        };
        let soundness_thm_hash = opt_hash("rl_snd_thm")?;
        let target_bound_thm_hash = opt_hash("rl_bnd_thm")?;
        let wasm_eval_thm_hash = opt_hash("rl_eval_thm")?;
        let checker_wasm_hash = opt_hash("rl_chk_wasm")?;

        let escalation_job = match (
            opt_hash("rl_esc_id")?,
            opt_hash("rl_esc_cand")?,
            opt_u16("rl_esc_eps_k")?,
            req("rl_esc_target")?,
            req("rl_esc_trig")?,
            opt_u64("rl_esc_qseq")?,
            req("rl_esc_status")?,
        ) {
            (None, None, None, "none", "none", None, "none") => None,
            (
                Some(job_id),
                Some(candidate_module_hash),
                Some(current_eps_neg_log2),
                target_s,
                trig_s,
                Some(queued_at_seq),
                status_s,
            ) => {
                let job = ProofEscalationJob {
                    job_id,
                    candidate_module_hash,
                    current_eps_neg_log2,
                    target_scope: ProofScope::parse(target_s)?,
                    trigger_reason: EscalationTrigger::parse(trig_s)?,
                    queued_at_seq,
                    status: EscalationJobStatus::parse(status_s)?,
                };
                job.verify_job_id()
                    .map_err(|e| format!("invalid persisted escalation job: {e}"))?;
                Some(job)
            }
            _ => {
                return Err("incomplete PR-36 escalation job fields".to_owned());
            }
        };

        Ok(Self {
            policy,
            cumulative_risk_before,
            cumulative_risk_after,
            entry_eps,
            blast_radius,
            last_deductive_incumbent,
            challenge_receipt,
            checker_kind,
            soundness_thm_hash,
            target_bound_thm_hash,
            wasm_eval_thm_hash,
            checker_wasm_hash,
            escalation_job,
        })
    }
}

/// Stateful cumulative union-bound risk ledger maintained by [`crate::Activator`] and
/// deterministically reconstructed during [`crate::verify_activation_audit_log`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RiskLedger {
    pub policy: RiskPolicySpec,
    pub cumulative_risk: DyadicRisk,
    pub active_allocations: BTreeMap<Hash, RiskAllocation>,
    pub probabilistic_thm_hashes: BTreeSet<Hash>,
    pub used_entropy_nonces: BTreeSet<[u8; 32]>,
    pub pending_commitments: BTreeMap<Hash, CandidateCommitment>,
    pub last_deductive_incumbent: Option<Hash>,
    pub escalation_queue: Vec<ProofEscalationJob>,
    pub challenge_clock: u64,
}

impl RiskLedger {
    pub fn new(policy: RiskPolicySpec, initial_deductive_incumbent: Option<Hash>) -> Result<Self, RiskLedgerError> {
        policy.verify_invariants()?;
        Ok(Self {
            policy,
            cumulative_risk: DyadicRisk::zero(),
            active_allocations: BTreeMap::new(),
            probabilistic_thm_hashes: BTreeSet::new(),
            used_entropy_nonces: BTreeSet::new(),
            pending_commitments: BTreeMap::new(),
            last_deductive_incumbent: initial_deductive_incumbent,
            escalation_queue: Vec::new(),
            challenge_clock: 0,
        })
    }

    pub fn remaining_budget(&self) -> DyadicRisk {
        self.policy
            .eps_budget
            .checked_sub(&self.cumulative_risk)
            .unwrap_or_else(DyadicRisk::zero)
    }

    pub fn budget_ok(&self) -> bool {
        self.cumulative_risk <= self.policy.eps_budget
    }

    pub fn record_deductive_incumbent(&mut self, module_hash: Hash) {
        self.last_deductive_incumbent = Some(module_hash);
    }

    pub fn tag_probabilistic_theorem(&mut self, thm_hash: Hash) {
        self.probabilistic_thm_hashes.insert(thm_hash);
    }

    /// Step A: Commit candidate hash strictly before any host challenge is drawn.
    pub fn commit_candidate(
        &mut self,
        candidate_hash: Hash,
        prev_audit_hash: Hash,
    ) -> CandidateCommitment {
        self.challenge_clock = self.challenge_clock.saturating_add(1);
        let commitment =
            CandidateCommitment::new(candidate_hash, self.challenge_clock, prev_audit_hash);
        self.pending_commitments
            .insert(commitment.commitment_digest, commitment.clone());
        commitment
    }

    /// Step B: Draw post-commit host entropy strictly after `commitment` was registered.
    pub fn draw_host_challenge(
        &mut self,
        commitment: &CandidateCommitment,
        entropy_source: &mut dyn HostEntropySource,
    ) -> Result<ChallengeReceipt, RiskLedgerError> {
        commitment.verify()?;
        let Some(stored) = self.pending_commitments.get(&commitment.commitment_digest) else {
            return Err(RiskLedgerError::MissingPreCommitment(
                commitment.commitment_digest,
            ));
        };
        if stored != commitment {
            return Err(RiskLedgerError::CommitmentMismatch(
                "commitment does not match activator's recorded pre-commitment".to_owned(),
            ));
        }
        self.challenge_clock = self.challenge_clock.saturating_add(1);
        let receipt = ChallengeReceipt::draw(
            commitment.clone(),
            self.challenge_clock,
            entropy_source,
            &self.used_entropy_nonces,
        )?;
        Ok(receipt)
    }

    /// Validates a probabilistic promotion against all risk-ledger invariants without
    /// mutating state, returning the projected `new_cumulative_risk`.
    pub fn check_probabilistic_promotion(
        &self,
        evidence: &ProbabilisticPromotionEvidence,
        expected_candidate: Hash,
        expected_prev_audit_hash: Hash,
        require_pending_commitment: bool,
    ) -> Result<DyadicRisk, RiskLedgerError> {
        self.policy.verify_invariants()?;
        if evidence.max_eps_neg_log2 < self.policy.min_eps_neg_log2 {
            return Err(RiskLedgerError::ScopeViolation(format!(
                "candidate eps=2^-{} weaker than pinned policy floor 2^-{}",
                evidence.max_eps_neg_log2, self.policy.min_eps_neg_log2
            )));
        }
        if evidence.blast_radius > self.policy.max_blast_radius {
            return Err(RiskLedgerError::BlastRadiusExceeded {
                observed: evidence.blast_radius,
                max_allowed: self.policy.max_blast_radius,
            });
        }
        if evidence.challenge_receipt.commitment.candidate_hash != expected_candidate {
            return Err(RiskLedgerError::CommitmentMismatch(format!(
                "commitment candidate {} != promoted candidate {}",
                to_hex(&evidence.challenge_receipt.commitment.candidate_hash),
                to_hex(&expected_candidate)
            )));
        }
        if evidence.challenge_receipt.commitment.prev_audit_hash != expected_prev_audit_hash {
            return Err(RiskLedgerError::CommitmentMismatch(format!(
                "commitment prev_audit_hash {} != current audit tip {}",
                to_hex(&evidence.challenge_receipt.commitment.prev_audit_hash),
                to_hex(&expected_prev_audit_hash)
            )));
        }
        if require_pending_commitment {
            let dig = evidence.challenge_receipt.commitment.commitment_digest;
            match self.pending_commitments.get(&dig) {
                Some(stored) if *stored == evidence.challenge_receipt.commitment => {}
                Some(_) => {
                    return Err(RiskLedgerError::CommitmentMismatch(
                        "challenge receipt commitment differs from recorded pre-commitment"
                            .to_owned(),
                    ));
                }
                None => return Err(RiskLedgerError::MissingPreCommitment(dig)),
            }
        }
        evidence
            .challenge_receipt
            .verify(&self.used_entropy_nonces)?;

        let eps = DyadicRisk::from_neg_log2(evidence.max_eps_neg_log2);
        let projected = self
            .cumulative_risk
            .checked_add(&eps)
            .ok_or_else(|| RiskLedgerError::InvalidRiskParameter("risk addition overflow".to_owned()))?;
        if projected > self.policy.eps_budget {
            return Err(RiskLedgerError::RiskBudgetExceeded {
                current: self.cumulative_risk.clone(),
                requested: eps,
                budget: self.policy.eps_budget.clone(),
            });
        }
        Ok(projected)
    }

    /// Commits an already-validated probabilistic promotion into ledger state.
    pub fn apply_probabilistic_promotion(
        &mut self,
        evidence: &ProbabilisticPromotionEvidence,
        admitted_at_seq: u64,
        new_cumulative: DyadicRisk,
    ) {
        let eps = DyadicRisk::from_neg_log2(evidence.max_eps_neg_log2);
        self.pending_commitments
            .remove(&evidence.challenge_receipt.commitment.commitment_digest);
        self.used_entropy_nonces
            .insert(evidence.challenge_receipt.raw_host_entropy);
        self.cumulative_risk = new_cumulative;
        self.probabilistic_thm_hashes
            .insert(evidence.soundness_thm_hash);
        self.probabilistic_thm_hashes
            .insert(evidence.target_bound_thm_hash);
        self.probabilistic_thm_hashes
            .insert(evidence.wasm_eval_thm_hash);
        self.active_allocations.insert(
            evidence.challenge_receipt.commitment.candidate_hash,
            RiskAllocation {
                candidate_module_hash: evidence.challenge_receipt.commitment.candidate_hash,
                eps,
                max_eps_neg_log2: evidence.max_eps_neg_log2,
                blast_radius: evidence.blast_radius,
                admitted_at_seq,
                checker_kind: evidence.checker_kind,
                soundness_thm_hash: evidence.soundness_thm_hash,
                target_bound_thm_hash: evidence.target_bound_thm_hash,
                wasm_eval_thm_hash: evidence.wasm_eval_thm_hash,
                checker_wasm_hash: evidence.checker_wasm_hash,
                challenge_digest: evidence.challenge_receipt.challenge_digest,
            },
        );
    }

    /// Discharges a queued escalation job after a deductive `eps = 0` proof is verified,
    /// freeing the candidate's probabilistic risk allocation while keeping its historical
    /// probabilistic theorem hashes permanently isolated from deductive `RefThm` chains.
    pub fn discharge_escalation_job(
        &mut self,
        job_id: Hash,
        candidate_module_hash: Hash,
        deductive_thm_hash: Hash,
    ) -> Result<(ProofEscalationJob, DyadicRisk, DyadicRisk), RiskLedgerError> {
        let Some(job) = self
            .escalation_queue
            .iter_mut()
            .find(|j| j.job_id == job_id)
        else {
            return Err(RiskLedgerError::EscalationJobError(format!(
                "escalation job {} not found",
                to_hex(&job_id)
            )));
        };
        if job.candidate_module_hash != candidate_module_hash {
            return Err(RiskLedgerError::EscalationJobError(format!(
                "escalation job {} belongs to {}, not {}",
                to_hex(&job_id),
                to_hex(&job.candidate_module_hash),
                to_hex(&candidate_module_hash)
            )));
        }
        if job.status != EscalationJobStatus::Queued {
            return Err(RiskLedgerError::EscalationJobError(format!(
                "escalation job {} is already discharged",
                to_hex(&job_id)
            )));
        }
        let cum_before = self.cumulative_risk.clone();
        if let Some(alloc) = self.active_allocations.remove(&candidate_module_hash) {
            self.cumulative_risk = self
                .cumulative_risk
                .checked_sub(&alloc.eps)
                .ok_or_else(|| {
                    RiskLedgerError::EscalationJobError(
                        "cumulative risk underflow when freeing discharged allocation".to_owned(),
                    )
                })?;
        }
        job.status = EscalationJobStatus::Discharged { deductive_thm_hash };
        let updated_job = job.clone();
        self.last_deductive_incumbent = Some(candidate_module_hash);
        Ok((updated_job, cum_before, self.cumulative_risk.clone()))
    }

    pub fn queued_escalations(&self) -> Vec<&ProofEscalationJob> {
        self.escalation_queue
            .iter()
            .filter(|j| matches!(j.status, EscalationJobStatus::Queued))
            .collect()
    }

    pub fn discharged_escalations(&self) -> Vec<&ProofEscalationJob> {
        self.escalation_queue
            .iter()
            .filter(|j| matches!(j.status, EscalationJobStatus::Discharged { .. }))
            .collect()
    }
}

// ============================================================================
// Deductive `RefThm` Chain Isolation Verifier (Direct + Transitive!)
// ============================================================================

/// Rejects any deductive (`eps = 0`) theorem `root_thm_hash` whose hash or transitive
/// `used_thms` / `RefThm` dependency graph in `core` reaches ANY theorem tagged under
/// `ProofScope::ProbabilisticBound`.
pub fn verify_deductive_thm_isolation(
    core: &Core,
    root_thm_hash: Hash,
    probabilistic_thms: &BTreeSet<Hash>,
) -> Result<(), RiskLedgerError> {
    if probabilistic_thms.is_empty() {
        return Ok(());
    }
    let mut visited = BTreeSet::new();
    let mut stack = vec![root_thm_hash];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        if probabilistic_thms.contains(&cur) {
            return Err(RiskLedgerError::DeductiveContamination {
                deductive_thm: root_thm_hash,
                probabilistic_thm: cur,
            });
        }
        for entry in core.entries_by_thm(&cur) {
            for &dep in &entry.used_thms {
                if !visited.contains(&dep) {
                    stack.push(dep);
                }
            }
        }
        if let Some(thm) = core.kernel().get_thm(&cur) {
            for &dep in &thm.used_thms {
                if !visited.contains(&dep) {
                    stack.push(dep);
                }
            }
        }
    }
    Ok(())
}

/// Inspects raw `.holb` proof bytes BEFORE `Core::admit` and rejects if ANY `RefThm(h)`
/// instruction directly or transitively cites a `ProbabilisticBound` theorem.
pub fn verify_holb_deductive_isolation(
    core: &Core,
    holb_bytes: &[u8],
    probabilistic_thms: &BTreeSet<Hash>,
) -> Result<(), RiskLedgerError> {
    if probabilistic_thms.is_empty() {
        return Ok(());
    }
    let mut arena = HolArena::new();
    let ops = holw_core::holb::decode_holb(&mut arena, holb_bytes).map_err(|e| {
        RiskLedgerError::ScopeViolation(format!("failed to decode .holb for isolation check: {e:?}"))
    })?;
    for op in ops {
        if let holw_core::hol::ProofOp::RefThm(dep_hash) = op {
            verify_deductive_thm_isolation(core, dep_hash, probabilistic_thms)?;
        }
    }
    Ok(())
}

// ============================================================================
// Replay Summary View for `wrela explain` and `wrela replay`
// ============================================================================

/// Read-only risk view of a deployed artifact reconstructed from verified audit logs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeployedArtifactRiskView {
    pub seq: u64,
    pub label: String,
    pub module_hash: Hash,
    pub activation_mode: String,
    pub proof_scope: ProofScope,
    pub proved_eps: DyadicRisk,
    pub blast_radius: u64,
    pub is_active: bool,
}

/// Complete read-only risk-ledger summary reconstructed from `verify_activation_audit_log`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RiskLedgerReplaySummary {
    pub has_risk_ledger: bool,
    pub risk_policy: Option<RiskPolicySpec>,
    pub active_module_hash: Option<Hash>,
    pub active_proof_scope: Option<ProofScope>,
    pub active_proved_eps: DyadicRisk,
    pub active_incumbent_mode: String,
    pub last_deductive_incumbent: Option<Hash>,
    pub cumulative_risk_used: DyadicRisk,
    pub remaining_risk_budget: Option<DyadicRisk>,
    pub risk_budget_ok: bool,
    pub queued_escalation_jobs: Vec<ProofEscalationJob>,
    pub discharged_escalation_jobs: Vec<ProofEscalationJob>,
    pub deployed_artifacts: Vec<DeployedArtifactRiskView>,
}

impl RiskLedgerReplaySummary {
    pub fn proved_eps_label(scope: ProofScope, eps: &DyadicRisk) -> String {
        if scope.is_deductive() || eps.is_zero() {
            "eps=0".to_owned()
        } else if let Some(k) = scope.max_eps_neg_log2() {
            format!("eps<=2^-{k}")
        } else {
            format!("eps<={eps}")
        }
    }
}
