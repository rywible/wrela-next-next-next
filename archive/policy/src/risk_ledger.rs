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
use std::sync::OnceLock;

/// Pinned SHA-256 of the verified PR-35 Schwartz-Zippel DetWasm checker.
pub const CANONICAL_SZ_CHECKER_WASM_SHA256: &str =
    "83ff85e77e8bb252333244d23bcf163847eda502dd1207f396deb22a48b2381a";
/// Pinned SHA-256 of the verified PR-35 Freivalds DetWasm checker.
pub const CANONICAL_FREIVALDS_CHECKER_WASM_SHA256: &str =
    "4838971d7f4436cf441cd3659b248cef8190cb634437e4a751cfa660c20b8865";

use archive_theories::godel_switch::{
    C_NAT_ADD, C_NAT_BIT0, C_NAT_BIT1, C_NAT_LE, C_NAT_MOD, C_NAT_MUL,
};
use archive_theories::logic::{C_FORALL, C_NOT};
use archive_theories::nat_list::{
    C_CONS, C_NAT_SUC, C_NAT_ZERO, C_NIL, TY_LIST, TY_NAT,
};
use archive_theories::probability::{
    C_ALL_PASS, C_EQUIV_MPOLY, C_FIN_RANGE, C_IS_MAT_MOD, C_IS_MPOLY_DEG_LE, C_IS_PRIME,
    C_MAT_MUL_MOD, C_MAT_VEC_MOD, C_MK_MAT, C_MPOLY_ADD, C_MPOLY_CONST, C_MPOLY_MUL, C_MPOLY_SUB,
    C_MPOLY_VAR, C_NAT_POW, C_PR_LE, C_TRIAL_SPACE,
};
pub use archive_theories::probability::{admit_probability_theories, ProbabilityTheoryHashes};
use holw_core::core::Core;
use holw_core::hol::{
    HolArena, TermId, TermKind, TypeId, TypeKind, CONST_CHOICE, CONST_ENCODE_I32_LE, CONST_EQ,
    CONST_EVAL_WASM, CONST_IND_TYPE_ID, CONST_OUTCOME_OK_I32, CONST_WASM_DECODE_OK,
    CONST_WASM_IS_OK, CONST_WASM_STEP, TY_BOOL, TY_BYTES, TY_FUN, TY_HASH, TY_OUTCOME, TY_U32,
    TY_U64,
};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::{C_AND, C_IMP, C_TRUE};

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

    /// Validates that `raw_host_entropy` is non-zero, non-constant, non-periodic, not trivially
    /// derived from the candidate/commitment/prev-audit hash, passes basic statistical entropy
    /// bounds (`distinct >= 16`, `max_byte_freq <= 5`, `popcount in 88..=168`), and was not
    /// previously replayed.
    ///
    /// Note: production unpredictability comes from [`OsHostEntropy`] (`getrandom` / `/dev/urandom`);
    /// these checks provide deterministic defense-in-depth against degenerate, periodic, skewed, or
    /// trivially derived challenge buffers.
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
        for (label, seed) in [
            ("candidate_hash", &commitment.candidate_hash),
            ("commitment_digest", &commitment.commitment_digest),
            ("prev_audit_hash", &commitment.prev_audit_hash),
        ] {
            let mut tagged1 = [0u8; 33];
            tagged1[..32].copy_from_slice(seed);
            for tag in [0u8, 1u8, b'0', b'1'] {
                tagged1[32] = tag;
                if *raw_host_entropy == sha256(&tagged1) {
                    return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                        "challenge entropy equals sha256({label} || 0x{tag:02x})"
                    )));
                }
            }
            let mut tagged4 = [0u8; 36];
            tagged4[..32].copy_from_slice(seed);
            for tag_u32 in [0u32, 1u32] {
                tagged4[32..36].copy_from_slice(&tag_u32.to_le_bytes());
                if *raw_host_entropy == sha256(&tagged4) {
                    return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                        "challenge entropy equals sha256({label} || {tag_u32}u32_le)"
                    )));
                }
            }
        }
        if used_nonces.contains(raw_host_entropy) {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                "challenge entropy nonce {} was already used",
                to_hex(raw_host_entropy)
            )));
        }
        for period in [4usize, 8, 16] {
            let unit = &raw_host_entropy[..period];
            if raw_host_entropy.chunks_exact(period).all(|chunk| chunk == unit) {
                return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                    "periodic ({period}-byte repeat) challenge entropy rejected"
                )));
            }
        }
        let mut counts = [0u8; 256];
        let mut distinct = 0u32;
        let mut max_freq = 0u8;
        let mut popcount = 0u32;
        for &b in raw_host_entropy {
            let slot = &mut counts[usize::from(b)];
            if *slot == 0 {
                distinct += 1;
            }
            *slot = slot.saturating_add(1);
            if *slot > max_freq {
                max_freq = *slot;
            }
            popcount += b.count_ones();
        }
        if distinct < 16 {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                "low-entropy challenge buffer rejected: only {distinct} distinct bytes (minimum 16)"
            )));
        }
        if max_freq > 5 {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                "skewed challenge entropy rejected: byte repeated {max_freq}/32 times (maximum 5)"
            )));
        }
        if !(88..=168).contains(&popcount) {
            return Err(RiskLedgerError::PredictableOrReplayedEntropy(format!(
                "degenerate challenge bit-weight rejected: {popcount}/256 set bits (expected 88..=168)"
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
}

impl ProbabilisticCheckerKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SchwartzZippel => "schwartz_zippel",
            Self::Freivalds => "freivalds",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "schwartz_zippel" => Ok(Self::SchwartzZippel),
            "freivalds" => Ok(Self::Freivalds),
            other => Err(format!("unknown ProbabilisticCheckerKind `{other}`")),
        }
    }
}

/// Returns the pinned SHA-256 hash of the verified PR-35 Schwartz-Zippel DetWasm checker.
pub fn canonical_sz_checker_wasm_hash() -> Hash {
    from_hex(CANONICAL_SZ_CHECKER_WASM_SHA256)
        .expect("pinned canonical PR-35 Schwartz-Zippel checker hash is valid hex")
}

/// Returns the pinned SHA-256 hash of the verified PR-35 Freivalds DetWasm checker.
pub fn canonical_freivalds_checker_wasm_hash() -> Hash {
    from_hex(CANONICAL_FREIVALDS_CHECKER_WASM_SHA256)
        .expect("pinned canonical PR-35 Freivalds checker hash is valid hex")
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
    match holw_sdk::outcome_lit_from_kind(
        arena
            .terms
            .get(*rhs)
            .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?,
    ) {
        Some(VmOutcome::Ok(Some(Val::I32(1)))) => {}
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

const MAX_HOL_NAT_DECODE_DEPTH: usize = 4_096;

#[inline]
fn is_builtin_hol_type(ty_id: u32) -> bool {
    matches!(
        ty_id,
        TY_BOOL
            | TY_FUN
            | TY_BYTES
            | TY_HASH
            | TY_U64
            | TY_OUTCOME
            | TY_U32
            | CONST_IND_TYPE_ID
    )
}

#[inline]
fn is_builtin_hol_const(cid: u32) -> bool {
    matches!(
        cid,
        CONST_EQ
            | CONST_EVAL_WASM
            | CONST_CHOICE
            | CONST_WASM_DECODE_OK
            | CONST_WASM_STEP
            | CONST_WASM_IS_OK
            | CONST_ENCODE_I32_LE
            | CONST_OUTCOME_OK_I32
    )
}

#[derive(Debug, Clone)]
struct ExpectedPr35Closure {
    /// Every `ty_arity <= 1` `DefConst` in the transitive closure of PR-35: `const_id -> hash(rhs)`.
    const_defs: BTreeMap<u32, Hash>,
    /// Every `ty_arity >= 2` `DefConst` in the transitive closure of PR-35: `const_id -> def_thm_hash` (`⊢ c = rhs`, 0 axioms).
    poly_const_defs: BTreeMap<u32, Hash>,
    /// Every `DefType` in the transitive closure of PR-35: `ty_id -> hash(rep_abs_thm.concl)`.
    type_rep_abs: BTreeMap<u32, Hash>,
    /// All `abs_id`/`rep_id` bijection constants minted by `type_rep_abs`.
    type_bijection_consts: BTreeSet<u32>,
}

fn extract_rep_abs_const_ids(arena: &HolArena, ra_concl: TermId) -> Option<(u32, u32)> {
    let (_, _, ra_rhs) = strip_eq(arena, ra_concl)?;
    let Ok(TermKind::Abs(_, eq_r)) = arena.terms.get(ra_rhs) else {
        return None;
    };
    let (_, rep_abs_r, _) = strip_eq(arena, *eq_r)?;
    let Ok(TermKind::App(rep_c, abs_r)) = arena.terms.get(rep_abs_r) else {
        return None;
    };
    let Ok(TermKind::Const(rep_id, _)) = arena.terms.get(*rep_c) else {
        return None;
    };
    let Ok(TermKind::App(abs_c, _)) = arena.terms.get(*abs_r) else {
        return None;
    };
    let Ok(TermKind::Const(abs_id, _)) = arena.terms.get(*abs_c) else {
        return None;
    };
    Some((*abs_id, *rep_id))
}

fn expected_pr35_closure() -> &'static ExpectedPr35Closure {
    static CACHE: OnceLock<ExpectedPr35Closure> = OnceLock::new();
    CACHE.get_or_init(|| {
        let mut canon = Core::in_memory();
        let th = admit_probability_theories(&mut canon)
            .expect("canonical PR-35 probability theories must admit");
        let arena = canon.kernel().arena();

        // Index zero-axiom defining equations `⊢ Const(cid, [tv0..tvk]) = rhs` for polymorphic
        // `ty_arity >= 2` constants (which `Kernel::const_def` does not store directly).
        let mut poly_def_index: BTreeMap<u32, (Hash, TermId)> = BTreeMap::new();
        for entry in canon.entries() {
            let Some(thm) = canon.kernel().get_thm(&entry.thm_hash) else {
                continue;
            };
            if !thm.hyps.is_empty() || thm.used_axioms.0 != 0 {
                continue;
            }
            let Some((_, lhs, rhs)) = strip_eq(arena, thm.concl) else {
                continue;
            };
            let Ok(TermKind::Const(cid, ty_args)) = arena.terms.get(lhs) else {
                continue;
            };
            if is_builtin_hol_const(*cid) || canon.kernel().const_def(*cid).is_some() {
                continue;
            }
            let canonical_tvs = ty_args
                .iter()
                .enumerate()
                .all(|(i, ty)| matches!(arena.types.get(*ty), Ok(TypeKind::Var(v)) if usize::from(*v) == i));
            if canonical_tvs {
                poly_def_index
                    .entry(*cid)
                    .or_insert((entry.thm_hash, rhs));
            }
        }

        let mut const_defs: BTreeMap<u32, Hash> = BTreeMap::new();
        let mut poly_const_defs: BTreeMap<u32, Hash> = BTreeMap::new();
        let mut type_rep_abs: BTreeMap<u32, Hash> = BTreeMap::new();
        let mut type_bijection_consts: BTreeSet<u32> = BTreeSet::new();

        let mut term_queue: Vec<TermId> = Vec::new();
        let mut type_queue: Vec<TypeId> = Vec::new();
        let mut visited_terms: BTreeSet<TermId> = BTreeSet::new();
        let mut visited_types: BTreeSet<TypeId> = BTreeSet::new();
        let mut seen_consts: BTreeSet<u32> = BTreeSet::new();
        let mut seen_types: BTreeSet<u32> = BTreeSet::new();

        // Seed from both amplified soundness theorems + all constants/types inspected in PR-35/36.
        for seed_thm in [
            th.sz.schwartz_zippel_amplified_sound,
            th.fv.freivalds_amplified_sound,
        ] {
            let concl = canon
                .kernel()
                .get_thm(&seed_thm)
                .expect("canonical PR-35 soundness thm present")
                .concl;
            term_queue.push(concl);
        }
        let seed_consts = [
            C_TRUE,
            C_IMP,
            C_AND,
            C_NOT,
            C_PR_LE,
            C_TRIAL_SPACE,
            C_FIN_RANGE,
            C_ALL_PASS,
            C_IS_PRIME,
            C_IS_MPOLY_DEG_LE,
            C_EQUIV_MPOLY,
            C_MPOLY_CONST,
            C_MPOLY_VAR,
            C_MPOLY_ADD,
            C_MPOLY_SUB,
            C_MPOLY_MUL,
            C_IS_MAT_MOD,
            C_MAT_MUL_MOD,
            C_MAT_VEC_MOD,
            C_MK_MAT,
            C_NAT_POW,
            C_NAT_LE,
            C_NAT_ADD,
            C_NAT_MUL,
            C_NAT_MOD,
            C_NAT_ZERO,
            C_NAT_SUC,
            C_NAT_BIT0,
            C_NAT_BIT1,
            C_NIL,
            C_CONS,
        ];
        for cid in seed_consts {
            seen_consts.insert(cid);
            if let Some(rhs) = canon.kernel().const_def(cid) {
                let h = hash_thm_concl(arena, rhs).expect("hash canonical seed const def");
                const_defs.insert(cid, h);
                term_queue.push(rhs);
            } else if let Some(&(def_thm_hash, rhs)) = poly_def_index.get(&cid) {
                poly_const_defs.insert(cid, def_thm_hash);
                term_queue.push(rhs);
            }
        }
        for ty_id in [TY_NAT, TY_LIST] {
            seen_types.insert(ty_id);
            let ra = canon
                .kernel()
                .rep_abs_thm(ty_id)
                .expect("canonical seed DefType present");
            let ra_h = hash_thm_concl(arena, ra.concl).expect("hash canonical seed rep_abs");
            type_rep_abs.insert(ty_id, ra_h);
            let (abs_id, rep_id) =
                extract_rep_abs_const_ids(arena, ra.concl).expect("extract abs/rep consts");
            type_bijection_consts.insert(abs_id);
            type_bijection_consts.insert(rep_id);
            term_queue.push(ra.concl);
        }

        // Fixed-point BFS over the full transitive constant & type definition closure.
        while !term_queue.is_empty() || !type_queue.is_empty() {
            while let Some(tm) = term_queue.pop() {
                if !visited_terms.insert(tm) {
                    continue;
                }
                match arena.terms.get(tm).expect("valid canonical term") {
                    TermKind::BVar(_, ty) | TermKind::FVar(_, ty) => type_queue.push(*ty),
                    TermKind::App(f, a) => {
                        term_queue.push(*f);
                        term_queue.push(*a);
                    }
                    TermKind::Abs(ty, body) => {
                        type_queue.push(*ty);
                        term_queue.push(*body);
                    }
                    TermKind::Const(cid, ty_args) => {
                        for &ty in ty_args {
                            type_queue.push(ty);
                        }
                        if !is_builtin_hol_const(*cid) && seen_consts.insert(*cid) {
                            if let Some(rhs) = canon.kernel().const_def(*cid) {
                                let h = hash_thm_concl(arena, rhs)
                                    .expect("hash canonical const def");
                                const_defs.insert(*cid, h);
                                term_queue.push(rhs);
                            } else if let Some(&(def_thm_hash, rhs)) = poly_def_index.get(cid) {
                                poly_const_defs.insert(*cid, def_thm_hash);
                                term_queue.push(rhs);
                            }
                        }
                    }
                    TermKind::HashLit(_)
                    | TermKind::BytesLit(_)
                    | TermKind::U32Lit(_)
                    | TermKind::U64Lit(_)
                    | TermKind::OutcomeLit(_) => {}
                }
            }
            while let Some(ty) = type_queue.pop() {
                if !visited_types.insert(ty) {
                    continue;
                }
                if let TypeKind::App(ty_id, args) = arena.types.get(ty).expect("valid canonical ty")
                {
                    for &arg in args {
                        type_queue.push(arg);
                    }
                    if !is_builtin_hol_type(*ty_id) && seen_types.insert(*ty_id) {
                        let ra = canon
                            .kernel()
                            .rep_abs_thm(*ty_id)
                            .expect("canonical DefType in transitive closure must have rep_abs");
                        let ra_h = hash_thm_concl(arena, ra.concl)
                            .expect("hash canonical DefType rep_abs");
                        type_rep_abs.insert(*ty_id, ra_h);
                        let (abs_id, rep_id) = extract_rep_abs_const_ids(arena, ra.concl)
                            .expect("extract canonical abs/rep consts");
                        type_bijection_consts.insert(abs_id);
                        type_bijection_consts.insert(rep_id);
                        term_queue.push(ra.concl);
                    }
                }
            }
        }

        // Invariant: zero unclassified symbols in the canonical PR-35 transitive closure.
        for &cid in &seen_consts {
            assert!(
                const_defs.contains_key(&cid)
                    || poly_const_defs.contains_key(&cid)
                    || type_bijection_consts.contains(&cid),
                "unclassified PR-35 constant 0x{cid:08x} in canonical closure"
            );
        }
        for &ty_id in &seen_types {
            assert!(
                type_rep_abs.contains_key(&ty_id),
                "unclassified PR-35 type 0x{ty_id:08x} in canonical closure"
            );
        }

        ExpectedPr35Closure {
            const_defs,
            poly_const_defs,
            type_rep_abs,
            type_bijection_consts,
        }
    })
}

fn verify_pr35_core_defs(core: &Core, checked_concls: &[TermId]) -> Result<(), RiskLedgerError> {
    let expected = expected_pr35_closure();
    let arena = core.kernel().arena();

    // 1. Authenticate every `DefType` in the PR-35 transitive closure via its kernel-minted
    //    `rep_abs_thm` (pins `ty_id`, `ty_arity`, `abs_id`, `rep_id`, and defining predicate `P`).
    for (&ty_id, &exp_ra_hash) in &expected.type_rep_abs {
        let Some(ra) = core.kernel().rep_abs_thm(ty_id) else {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 type 0x{ty_id:08x} is not defined via canonical DefType in Core"
            )));
        };
        if !ra.hyps.is_empty() {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 type 0x{ty_id:08x} rep_abs theorem has open hypotheses"
            )));
        }
        if (ra.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 type 0x{ty_id:08x} rep_abs theorem uses forbidden axioms 0x{:x}",
                ra.used_axioms.0
            )));
        }
        let actual = hash_thm_concl(arena, ra.concl).map_err(|e| {
            RiskLedgerError::ChallengeBindingMismatch(format!(
                "hash PR-35 type 0x{ty_id:08x} rep_abs: {e:?}"
            ))
        })?;
        if actual != exp_ra_hash {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 type 0x{ty_id:08x} DefType tampered: expected {}, got {}",
                to_hex(&exp_ra_hash),
                to_hex(&actual)
            )));
        }
    }

    // 2. Authenticate every `ty_arity <= 1` `DefConst` in the PR-35 transitive closure directly
    //    against `Kernel::const_def(cid)` (catches hostile `C_NAT_LE`, `C_COUNT`, `C_TRIAL_SPACE`,
    //    `C_IS_PRIME`, `C_EQUIV_MPOLY`, `C_MPOLY_*`, `C_MAT_MUL_MOD`, `C_MK_MAT`, etc.).
    for (&cid, &exp_hash) in &expected.const_defs {
        let Some(rhs) = core.kernel().const_def(cid) else {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 constant 0x{cid:08x} is not defined in Core"
            )));
        };
        let actual = hash_thm_concl(arena, rhs).map_err(|e| {
            RiskLedgerError::ChallengeBindingMismatch(format!(
                "hash PR-35 constant 0x{cid:08x} def: {e:?}"
            ))
        })?;
        if actual != exp_hash {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 constant 0x{cid:08x} definition tampered: expected {}, got {}",
                to_hex(&exp_hash),
                to_hex(&actual)
            )));
        }
    }

    // 3. Authenticate every polymorphic (`ty_arity >= 2`) `DefConst` in the PR-35 transitive
    //    closure via its closed zero-axiom defining equation `⊢ c = canonical_rhs` in Core.
    for (&cid, &exp_def_thm_hash) in &expected.poly_const_defs {
        let Some(thm) = core.kernel().get_thm(&exp_def_thm_hash) else {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 polymorphic constant 0x{cid:08x} missing canonical defining theorem {}",
                to_hex(&exp_def_thm_hash)
            )));
        };
        if !thm.hyps.is_empty() || thm.used_axioms.0 != 0 {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 polymorphic constant 0x{cid:08x} defining theorem is not closed/axiom-free"
            )));
        }
        let actual = hash_thm_concl(arena, thm.concl).map_err(|e| {
            RiskLedgerError::ChallengeBindingMismatch(format!(
                "hash PR-35 polymorphic constant 0x{cid:08x} def thm: {e:?}"
            ))
        })?;
        if actual != exp_def_thm_hash {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "PR-35 polymorphic constant 0x{cid:08x} defining theorem hash mismatch"
            )));
        }
    }

    // 4. Reject any foreign/unauthenticated constant or type ID appearing anywhere inside the
    //    submitted soundness or target-bound theorem conclusions.
    let mut term_stack: Vec<TermId> = checked_concls.to_vec();
    let mut type_stack: Vec<TypeId> = Vec::new();
    let mut seen_terms: BTreeSet<TermId> = BTreeSet::new();
    let mut seen_types: BTreeSet<TypeId> = BTreeSet::new();
    while !term_stack.is_empty() || !type_stack.is_empty() {
        while let Some(tm) = term_stack.pop() {
            if !seen_terms.insert(tm) {
                continue;
            }
            let kind = arena.terms.get(tm).map_err(|e| {
                RiskLedgerError::ChallengeBindingMismatch(format!("hol term walk: {e:?}"))
            })?;
            match kind {
                TermKind::BVar(_, ty) | TermKind::FVar(_, ty) => type_stack.push(*ty),
                TermKind::App(f, a) => {
                    term_stack.push(*f);
                    term_stack.push(*a);
                }
                TermKind::Abs(ty, body) => {
                    type_stack.push(*ty);
                    term_stack.push(*body);
                }
                TermKind::Const(cid, ty_args) => {
                    for &ty in ty_args {
                        type_stack.push(ty);
                    }
                    if !is_builtin_hol_const(*cid)
                        && !expected.const_defs.contains_key(cid)
                        && !expected.poly_const_defs.contains_key(cid)
                        && !expected.type_bijection_consts.contains(cid)
                    {
                        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                            "unauthenticated HOL constant 0x{cid:08x} in probabilistic theorem"
                        )));
                    }
                }
                TermKind::HashLit(_)
                | TermKind::BytesLit(_)
                | TermKind::U32Lit(_)
                | TermKind::U64Lit(_)
                | TermKind::OutcomeLit(_) => {}
            }
        }
        while let Some(ty) = type_stack.pop() {
            if !seen_types.insert(ty) {
                continue;
            }
            let kind = arena.types.get(ty).map_err(|e| {
                RiskLedgerError::ChallengeBindingMismatch(format!("hol type walk: {e:?}"))
            })?;
            if let TypeKind::App(ty_id, args) = kind {
                for &arg in args {
                    type_stack.push(arg);
                }
                if !is_builtin_hol_type(*ty_id) && !expected.type_rep_abs.contains_key(ty_id) {
                    return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                        "unauthenticated HOL type 0x{ty_id:08x} in probabilistic theorem"
                    )));
                }
            }
        }
    }

    Ok(())
}

fn is_const_true_term(arena: &HolArena, t: TermId) -> bool {
    matches!(arena.terms.get(t), Ok(TermKind::Const(id, args)) if *id == C_TRUE && args.is_empty())
}

fn is_ty_nat(arena: &HolArena, ty: TypeId) -> bool {
    matches!(arena.types.get(ty), Ok(TypeKind::App(c, args)) if *c == TY_NAT && args.is_empty())
}

fn is_ty_list_nat(arena: &HolArena, ty: TypeId) -> bool {
    matches!(arena.types.get(ty), Ok(TypeKind::App(c, args)) if *c == TY_LIST && args.len() == 1 && is_ty_nat(arena, args[0]))
}

fn is_ty_mat_nat(arena: &HolArena, ty: TypeId) -> bool {
    matches!(arena.types.get(ty), Ok(TypeKind::App(c, args)) if *c == TY_LIST && args.len() == 1 && is_ty_list_nat(arena, args[0]))
}

fn is_ty_mpoly_fn(arena: &HolArena, ty: TypeId) -> bool {
    matches!(arena.types.get(ty), Ok(TypeKind::App(c, args)) if *c == TY_FUN && args.len() == 2 && is_ty_list_nat(arena, args[0]) && is_ty_nat(arena, args[1]))
}

fn strip_const_app(
    arena: &HolArena,
    mut t: TermId,
    expected_const_id: u32,
    expected_arity: usize,
) -> Option<(Vec<TypeId>, Vec<TermId>)> {
    let mut rev_args = Vec::with_capacity(expected_arity);
    for _ in 0..expected_arity {
        let Ok(TermKind::App(f, a)) = arena.terms.get(t) else {
            return None;
        };
        rev_args.push(*a);
        t = *f;
    }
    let Ok(TermKind::Const(id, ty_args)) = arena.terms.get(t) else {
        return None;
    };
    if *id != expected_const_id {
        return None;
    }
    rev_args.reverse();
    Some((ty_args.clone(), rev_args))
}

fn strip_imp(arena: &HolArena, t: TermId) -> Option<(TermId, TermId)> {
    let (ty_args, args) = strip_const_app(arena, t, C_IMP, 2)?;
    if !ty_args.is_empty() {
        return None;
    }
    Some((args[0], args[1]))
}

fn strip_not(arena: &HolArena, t: TermId) -> Option<TermId> {
    let (ty_args, args) = strip_const_app(arena, t, C_NOT, 1)?;
    if !ty_args.is_empty() {
        return None;
    }
    Some(args[0])
}

fn strip_eq(arena: &HolArena, t: TermId) -> Option<(TypeId, TermId, TermId)> {
    let (ty_args, args) = strip_const_app(arena, t, CONST_EQ, 2)?;
    if ty_args.len() != 1 {
        return None;
    }
    Some((ty_args[0], args[0], args[1]))
}

fn decode_hol_nat_rec(
    arena: &HolArena,
    t: TermId,
    depth: usize,
) -> Result<ExactBigUint, RiskLedgerError> {
    if depth > MAX_HOL_NAT_DECODE_DEPTH {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "HOL-W Nat numeral exceeded decode depth limit".to_owned(),
        ));
    }
    match arena
        .terms
        .get(t)
        .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
    {
        TermKind::Const(id, ty_args) if *id == C_NAT_ZERO && ty_args.is_empty() => {
            Ok(ExactBigUint::zero())
        }
        TermKind::App(f, arg) => match arena
            .terms
            .get(*f)
            .map_err(|e| RiskLedgerError::ChallengeBindingMismatch(format!("hol term: {e:?}")))?
        {
            TermKind::Const(id, ty_args) if *id == C_NAT_SUC && ty_args.is_empty() => {
                Ok(decode_hol_nat_rec(arena, *arg, depth + 1)?.add(&ExactBigUint::one()))
            }
            TermKind::Const(id, ty_args) if *id == C_NAT_BIT0 && ty_args.is_empty() => {
                Ok(decode_hol_nat_rec(arena, *arg, depth + 1)?.shl(1))
            }
            TermKind::Const(id, ty_args) if *id == C_NAT_BIT1 && ty_args.is_empty() => Ok(
                decode_hol_nat_rec(arena, *arg, depth + 1)?
                    .shl(1)
                    .add(&ExactBigUint::one()),
            ),
            _ => Err(RiskLedgerError::ChallengeBindingMismatch(
                "expected ground HOL-W Nat numeral".to_owned(),
            )),
        },
        _ => Err(RiskLedgerError::ChallengeBindingMismatch(
            "expected ground HOL-W Nat numeral".to_owned(),
        )),
    }
}

fn decode_hol_nat(arena: &HolArena, t: TermId) -> Result<ExactBigUint, RiskLedgerError> {
    decode_hol_nat_rec(arena, t, 0)
}

fn decode_hol_nat_u64(
    arena: &HolArena,
    t: TermId,
    label: &str,
) -> Result<u64, RiskLedgerError> {
    let v = decode_hol_nat(arena, t)?;
    let Some(u128_v) = v.to_u128() else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "HOL-W Nat {label} exceeds u64"
        )));
    };
    u64::try_from(u128_v).map_err(|_| {
        RiskLedgerError::ChallengeBindingMismatch(format!("HOL-W Nat {label} exceeds u64"))
    })
}

fn exact_biguint_pow_capped(
    base: &ExactBigUint,
    exp: u64,
    max_bits: u32,
) -> Result<ExactBigUint, RiskLedgerError> {
    if exp == 0 {
        return Ok(ExactBigUint::one());
    }
    if base.is_zero() {
        return Ok(ExactBigUint::zero());
    }
    if base.is_one() {
        return Ok(ExactBigUint::one());
    }
    let est_bits = u128::from(base.bit_len().saturating_sub(1)).saturating_mul(u128::from(exp));
    if est_bits > u128::from(max_bits) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "HOL-W NAT_POW result bit-length exceeds safety cap ({max_bits} bits)"
        )));
    }
    let mut acc = ExactBigUint::one();
    let mut cur = base.clone();
    let mut e = exp;
    while e > 0 {
        if (e & 1) == 1 {
            acc = acc.mul(&cur);
            if acc.bit_len() > max_bits {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "HOL-W NAT_POW result exceeds {max_bits} bits"
                )));
            }
        }
        e >>= 1;
        if e > 0 {
            cur = cur.mul(&cur);
            if cur.bit_len() > max_bits {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "HOL-W NAT_POW intermediate exceeds {max_bits} bits"
                )));
            }
        }
    }
    Ok(acc)
}

fn decode_hol_nat_or_pow(
    arena: &HolArena,
    t: TermId,
    label: &str,
) -> Result<ExactBigUint, RiskLedgerError> {
    if let Some((ty_args, args)) = strip_const_app(arena, t, C_NAT_POW, 2) {
        if ty_args.is_empty() {
            let base = decode_hol_nat(arena, args[0])?;
            let exp = decode_hol_nat_u64(arena, args[1], label)?;
            return exact_biguint_pow_capped(&base, exp, MAX_DYADIC_RISK_SHIFT);
        }
    }
    decode_hol_nat(arena, t)
}

/// Decodes the proved rational error bound `num / den` from a HOL-W `C_PR_LE`
/// conclusion and requires `den > 0` AND `num / den <= 2^-required_max_eps_neg_log2`,
/// returning the exact integer `proved_neg_log2 = floor(-log2(num / den))` (or
/// `u32::MAX` when `num == 0`).
fn decode_and_check_pr_le_bound(
    arena: &HolArena,
    num_tm: TermId,
    den_tm: TermId,
    required_max_eps_neg_log2: u16,
) -> Result<u32, RiskLedgerError> {
    let num = decode_hol_nat_or_pow(arena, num_tm, "pr_le_num")?;

    // Fast, exact O(1) path for PR-35's canonical `den = NAT_POW 2 proved_exp`:
    if let Some((ty_args, args)) = strip_const_app(arena, den_tm, C_NAT_POW, 2) {
        if ty_args.is_empty() {
            let base = decode_hol_nat(arena, args[0])?;
            let exp = decode_hol_nat_u64(arena, args[1], "pr_le_den_exp")?;
            if base.is_zero() && exp > 0 {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "PR_LE denominator evaluates to 0 (vacuous bound)".to_owned(),
                ));
            }
            if base == ExactBigUint::from_u64(2) {
                if num.is_zero() {
                    return Ok(u32::MAX);
                }
                let num_minus_one = num
                    .checked_sub(&ExactBigUint::one())
                    .expect("nonzero ExactBigUint >= 1");
                let ceil_log2_num = u64::from(num_minus_one.bit_len());
                let proved_neg_log2 = exp.saturating_sub(ceil_log2_num);
                let needed_exp = u64::from(required_max_eps_neg_log2).saturating_add(ceil_log2_num);
                if exp < needed_exp {
                    return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                        "PR_LE target bound proves only eps <= 2^-{proved_neg_log2} (< required 2^-{required_max_eps_neg_log2})"
                    )));
                }
                return Ok(u32::try_from(proved_neg_log2).unwrap_or(u32::MAX));
            }
            let den = exact_biguint_pow_capped(&base, exp, MAX_DYADIC_RISK_SHIFT)?;
            return check_rational_bound_against_pow2(&num, &den, required_max_eps_neg_log2);
        }
    }

    let den = decode_hol_nat(arena, den_tm)?;
    check_rational_bound_against_pow2(&num, &den, required_max_eps_neg_log2)
}

fn check_rational_bound_against_pow2(
    num: &ExactBigUint,
    den: &ExactBigUint,
    required_max_eps_neg_log2: u16,
) -> Result<u32, RiskLedgerError> {
    if den.is_zero() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "PR_LE denominator is 0 (vacuous bound)".to_owned(),
        ));
    }
    if num.is_zero() {
        return Ok(u32::MAX);
    }
    let lhs = num.shl(u32::from(required_max_eps_neg_log2));
    if lhs > *den {
        let approx_neg_log2 = den.bit_len().saturating_sub(num.bit_len());
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "PR_LE target bound ratio exceeds required 2^-{required_max_eps_neg_log2} (approx 2^-{approx_neg_log2})"
        )));
    }
    let mut k = den.bit_len().saturating_sub(num.bit_len());
    while num.shl(k) > *den && k > 0 {
        k -= 1;
    }
    while k < u32::MAX && num.shl(k + 1) <= *den {
        k += 1;
    }
    Ok(k)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DecodedSzTargetBound {
    prime: u64,
    dim: usize,
    trials: usize,
    proved_neg_log2: u32,
    p_tm: TermId,
    q_tm: TermId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DecodedFreivaldsTargetBound {
    prime: u64,
    dim: usize,
    trials: usize,
    proved_neg_log2: u32,
    a_tm: TermId,
    b_tm: TermId,
    c_tm: TermId,
}

fn thm_depends_on(core: &Core, root_thm_hash: Hash, required_dep: Hash) -> bool {
    if root_thm_hash == required_dep {
        return false;
    }
    let mut visited = BTreeSet::new();
    let mut stack = vec![root_thm_hash];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        for entry in core.entries_by_thm(&cur) {
            for &dep in &entry.used_thms {
                if dep == required_dep {
                    return true;
                }
                if !visited.contains(&dep) {
                    stack.push(dep);
                }
            }
        }
        if let Some(thm) = core.kernel().get_thm(&cur) {
            for &dep in &thm.used_thms {
                if dep == required_dep {
                    return true;
                }
                if !visited.contains(&dep) {
                    stack.push(dep);
                }
            }
        }
    }
    false
}

fn expect_fvar(
    arena: &HolArena,
    t: TermId,
    ty_check: impl FnOnce(&HolArena, TypeId) -> bool,
    role: &str,
) -> Result<(u32, TypeId), RiskLedgerError> {
    let Ok(TermKind::FVar(id, ty)) = arena.terms.get(t) else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "soundness theorem {role} is not a free variable"
        )));
    };
    if !ty_check(arena, *ty) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "soundness theorem {role} has unexpected HOL type"
        )));
    }
    Ok((*id, *ty))
}

fn verify_sz_soundness_concl(arena: &HolArena, concl: TermId) -> Result<(), RiskLedgerError> {
    let (h_pr, r1) = strip_imp(arena, concl).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness conclusion missing IS_PRIME premise".to_owned(),
        )
    })?;
    let (h_p, r2) = strip_imp(arena, r1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness conclusion missing first IS_MPOLY_DEG_LE premise".to_owned(),
        )
    })?;
    let (h_q, r3) = strip_imp(arena, r2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness conclusion missing second IS_MPOLY_DEG_LE premise"
                .to_owned(),
        )
    })?;
    let (h_neq, r4) = strip_imp(arena, r3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness conclusion missing NOT EQUIV_MPOLY premise".to_owned(),
        )
    })?;
    let (h_rat, goal) = strip_imp(arena, r4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness conclusion missing rational error premise".to_owned(),
        )
    })?;

    let (pr_ty, pr_args) = strip_const_app(arena, h_pr, C_IS_PRIME, 1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness premise 1 is not IS_PRIME".to_owned(),
        )
    })?;
    if !pr_ty.is_empty() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "IS_PRIME unexpected type args".to_owned(),
        ));
    }
    let vq = pr_args[0];
    let vq_id = expect_fvar(arena, vq, is_ty_nat, "q")?;

    let (mp1_ty, mp1_args) = strip_const_app(arena, h_p, C_IS_MPOLY_DEG_LE, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness premise 2 is not IS_MPOLY_DEG_LE".to_owned(),
        )
    })?;
    if !mp1_ty.is_empty() || mp1_args[0] != vq {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness premise 2 q mismatch".to_owned(),
        ));
    }
    let (vm, vd, vp) = (mp1_args[1], mp1_args[2], mp1_args[3]);
    let vm_id = expect_fvar(arena, vm, is_ty_nat, "m")?;
    let vd_id = expect_fvar(arena, vd, is_ty_nat, "d")?;
    let vp_id = expect_fvar(arena, vp, is_ty_mpoly_fn, "P")?;

    let (mp2_ty, mp2_args) = strip_const_app(arena, h_q, C_IS_MPOLY_DEG_LE, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness premise 3 is not IS_MPOLY_DEG_LE".to_owned(),
        )
    })?;
    if !mp2_ty.is_empty() || mp2_args[0] != vq || mp2_args[1] != vm || mp2_args[2] != vd {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness premise 3 (q, m, d) mismatch".to_owned(),
        ));
    }
    let vqf = mp2_args[3];
    let vqf_id = expect_fvar(arena, vqf, is_ty_mpoly_fn, "Q")?;

    let eqv_tm = strip_not(arena, h_neq).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness premise 4 is not NOT(...)".to_owned(),
        )
    })?;
    let (eqv_ty, eqv_args) =
        strip_const_app(arena, eqv_tm, C_EQUIV_MPOLY, 4).ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(
                "Schwartz-Zippel soundness premise 4 is not NOT(EQUIV_MPOLY ...)".to_owned(),
            )
        })?;
    if !eqv_ty.is_empty()
        || eqv_args[0] != vq
        || eqv_args[1] != vm
        || eqv_args[2] != vp
        || eqv_args[3] != vqf
    {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness EQUIV_MPOLY argument mismatch".to_owned(),
        ));
    }

    let (le_ty, le_args) = strip_const_app(arena, h_rat, C_NAT_LE, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness premise 5 is not NAT_LE".to_owned(),
        )
    })?;
    if !le_ty.is_empty() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "NAT_LE unexpected type args".to_owned(),
        ));
    }
    let (_, lm_args) = strip_const_app(arena, le_args[0], C_NAT_MUL, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness rational LHS is not NAT_MUL".to_owned(),
        )
    })?;
    let (_, dp_args) = strip_const_app(arena, lm_args[0], C_NAT_POW, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness rational LHS missing NAT_POW d k".to_owned(),
        )
    })?;
    let (_, rm_args) = strip_const_app(arena, le_args[1], C_NAT_MUL, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness rational RHS is not NAT_MUL".to_owned(),
        )
    })?;
    let (_, qp_args) = strip_const_app(arena, rm_args[1], C_NAT_POW, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness rational RHS missing NAT_POW q k".to_owned(),
        )
    })?;
    let (vk, ven, ved) = (dp_args[1], rm_args[0], lm_args[1]);
    if dp_args[0] != vd || qp_args[0] != vq || qp_args[1] != vk {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness rational bound variable mismatch".to_owned(),
        ));
    }
    let vk_id = expect_fvar(arena, vk, is_ty_nat, "k")?;
    let ven_id = expect_fvar(arena, ven, is_ty_nat, "eps_num")?;
    let ved_id = expect_fvar(arena, ved, is_ty_nat, "eps_den")?;

    let nat_vars = [vq_id, vm_id, vd_id, vk_id, ven_id, ved_id];
    let distinct_nat: BTreeSet<(u32, TypeId)> = nat_vars.into_iter().collect();
    if distinct_nat.len() != nat_vars.len() || vp_id == vqf_id {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel soundness theorem variables are not distinct".to_owned(),
        ));
    }

    verify_sz_pr_le_goal(arena, goal, vq, vm, vp, vqf, vk, ven, ved)
}

#[allow(clippy::too_many_arguments)]
fn verify_sz_pr_le_goal(
    arena: &HolArena,
    goal: TermId,
    q_tm: TermId,
    m_tm: TermId,
    p_tm: TermId,
    qf_tm: TermId,
    k_tm: TermId,
    num_tm: TermId,
    den_tm: TermId,
) -> Result<(), RiskLedgerError> {
    let (pr_ty, pr_args) = strip_const_app(arena, goal, C_PR_LE, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel conclusion RHS is not PR_LE".to_owned(),
        )
    })?;
    if pr_ty.len() != 1 || !is_ty_mat_nat(arena, pr_ty[0]) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel PR_LE element type is not List (List Nat)".to_owned(),
        ));
    }
    if pr_args[2] != num_tm || pr_args[3] != den_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel PR_LE rational bound terms mismatch".to_owned(),
        ));
    }

    let (ap_ty, ap_args) = strip_const_app(arena, pr_args[0], C_ALL_PASS, 1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel PR_LE event is not ALL_PASS".to_owned(),
        )
    })?;
    if ap_ty.len() != 1 || !is_ty_list_nat(arena, ap_ty[0]) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel ALL_PASS element type is not List Nat".to_owned(),
        ));
    }
    let Ok(TermKind::Abs(ev_ty, ev_body)) = arena.terms.get(ap_args[0]) else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel ALL_PASS predicate is not a lambda".to_owned(),
        ));
    };
    if !is_ty_list_nat(arena, *ev_ty) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel ALL_PASS lambda binder is not List Nat".to_owned(),
        ));
    }
    let Some((eq_ty, eq_lhs, eq_rhs)) = strip_eq(arena, *ev_body) else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel event body is not an equality".to_owned(),
        ));
    };
    if !is_ty_nat(arena, eq_ty) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel event equality is not over Nat".to_owned(),
        ));
    }
    let (Ok(TermKind::App(p_ev, p_arg)), Ok(TermKind::App(q_ev, q_arg))) =
        (arena.terms.get(eq_lhs), arena.terms.get(eq_rhs))
    else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel event equality is not (P v = Q v)".to_owned(),
        ));
    };
    if *p_ev != p_tm || *q_ev != qf_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel event polynomials do not match EQUIV_MPOLY polynomials".to_owned(),
        ));
    }
    if !matches!(arena.terms.get(*p_arg), Ok(TermKind::BVar(0, ty)) if *ty == *ev_ty)
        || !matches!(arena.terms.get(*q_arg), Ok(TermKind::BVar(0, ty)) if *ty == *ev_ty)
    {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel event polynomials are not evaluated at bound sample vector".to_owned(),
        ));
    }

    let (ts2_ty, ts2_args) =
        strip_const_app(arena, pr_args[1], C_TRIAL_SPACE, 2).ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(
                "Schwartz-Zippel sample space is not outer TRIAL_SPACE".to_owned(),
            )
        })?;
    if ts2_ty.len() != 1 || !is_ty_list_nat(arena, ts2_ty[0]) || ts2_args[1] != k_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel outer TRIAL_SPACE type or trials mismatch".to_owned(),
        ));
    }
    let (ts1_ty, ts1_args) =
        strip_const_app(arena, ts2_args[0], C_TRIAL_SPACE, 2).ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(
                "Schwartz-Zippel sample space missing inner TRIAL_SPACE".to_owned(),
            )
        })?;
    if ts1_ty.len() != 1 || !is_ty_nat(arena, ts1_ty[0]) || ts1_args[1] != m_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel inner TRIAL_SPACE type or num_vars mismatch".to_owned(),
        ));
    }
    let (fr_ty, fr_args) = strip_const_app(arena, ts1_args[0], C_FIN_RANGE, 1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel sample space missing FIN_RANGE".to_owned(),
        )
    })?;
    if !fr_ty.is_empty() || fr_args[0] != q_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel FIN_RANGE prime mismatch".to_owned(),
        ));
    }
    Ok(())
}

fn verify_freivalds_soundness_concl(arena: &HolArena, concl: TermId) -> Result<(), RiskLedgerError> {
    let (h_pr, r1) = strip_imp(arena, concl).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness conclusion missing IS_PRIME premise".to_owned(),
        )
    })?;
    let (h_ma, r2) = strip_imp(arena, r1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness conclusion missing IS_MAT_MOD A premise".to_owned(),
        )
    })?;
    let (h_mb, r3) = strip_imp(arena, r2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness conclusion missing IS_MAT_MOD B premise".to_owned(),
        )
    })?;
    let (h_mc, r4) = strip_imp(arena, r3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness conclusion missing IS_MAT_MOD C premise".to_owned(),
        )
    })?;
    let (h_neq, r5) = strip_imp(arena, r4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness conclusion missing NOT(MAT_MUL_MOD A B = C) premise".to_owned(),
        )
    })?;
    let (h_rat, goal) = strip_imp(arena, r5).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness conclusion missing rational error premise".to_owned(),
        )
    })?;

    let (pr_ty, pr_args) = strip_const_app(arena, h_pr, C_IS_PRIME, 1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness premise 1 is not IS_PRIME".to_owned(),
        )
    })?;
    if !pr_ty.is_empty() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "IS_PRIME unexpected type args".to_owned(),
        ));
    }
    let vq = pr_args[0];
    let vq_id = expect_fvar(arena, vq, is_ty_nat, "q")?;

    let (_, ma_args) = strip_const_app(arena, h_ma, C_IS_MAT_MOD, 3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness premise 2 is not IS_MAT_MOD".to_owned(),
        )
    })?;
    if ma_args[0] != vq {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness IS_MAT_MOD A q mismatch".to_owned(),
        ));
    }
    let (vn, va) = (ma_args[1], ma_args[2]);
    let vn_id = expect_fvar(arena, vn, is_ty_nat, "n")?;
    let va_id = expect_fvar(arena, va, is_ty_mat_nat, "A")?;

    let (_, mb_args) = strip_const_app(arena, h_mb, C_IS_MAT_MOD, 3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness premise 3 is not IS_MAT_MOD".to_owned(),
        )
    })?;
    if mb_args[0] != vq || mb_args[1] != vn {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness IS_MAT_MOD B (q, n) mismatch".to_owned(),
        ));
    }
    let vb = mb_args[2];
    let vb_id = expect_fvar(arena, vb, is_ty_mat_nat, "B")?;

    let (_, mc_args) = strip_const_app(arena, h_mc, C_IS_MAT_MOD, 3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness premise 4 is not IS_MAT_MOD".to_owned(),
        )
    })?;
    if mc_args[0] != vq || mc_args[1] != vn {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness IS_MAT_MOD C (q, n) mismatch".to_owned(),
        ));
    }
    let vc = mc_args[2];
    let vc_id = expect_fvar(arena, vc, is_ty_mat_nat, "C")?;

    let eq_ab_c = strip_not(arena, h_neq).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness premise 5 is not NOT(...)".to_owned(),
        )
    })?;
    let (eq_ty, eq_lhs, eq_rhs) = strip_eq(arena, eq_ab_c).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness premise 5 is not NOT(MAT_MUL_MOD ... = C)".to_owned(),
        )
    })?;
    if !is_ty_mat_nat(arena, eq_ty) || eq_rhs != vc {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness matrix equality RHS mismatch".to_owned(),
        ));
    }
    let (_, mm_args) = strip_const_app(arena, eq_lhs, C_MAT_MUL_MOD, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness matrix equality LHS is not MAT_MUL_MOD".to_owned(),
        )
    })?;
    if mm_args[0] != vq || mm_args[1] != vn || mm_args[2] != va || mm_args[3] != vb {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness MAT_MUL_MOD args mismatch".to_owned(),
        ));
    }

    let (_, le_args) = strip_const_app(arena, h_rat, C_NAT_LE, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness premise 6 is not NAT_LE".to_owned(),
        )
    })?;
    let ved = le_args[0];
    let (_, rm_args) = strip_const_app(arena, le_args[1], C_NAT_MUL, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness rational RHS is not NAT_MUL".to_owned(),
        )
    })?;
    let ven = rm_args[0];
    let (_, qp_args) = strip_const_app(arena, rm_args[1], C_NAT_POW, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness rational RHS missing NAT_POW q k".to_owned(),
        )
    })?;
    if qp_args[0] != vq {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness NAT_POW base != q".to_owned(),
        ));
    }
    let vk = qp_args[1];
    let vk_id = expect_fvar(arena, vk, is_ty_nat, "k")?;
    let ven_id = expect_fvar(arena, ven, is_ty_nat, "eps_num")?;
    let ved_id = expect_fvar(arena, ved, is_ty_nat, "eps_den")?;

    let nat_vars = [vq_id, vn_id, vk_id, ven_id, ved_id];
    let distinct_nat: BTreeSet<(u32, TypeId)> = nat_vars.into_iter().collect();
    let mat_vars = [va_id, vb_id, vc_id];
    let distinct_mat: BTreeSet<(u32, TypeId)> = mat_vars.into_iter().collect();
    if distinct_nat.len() != nat_vars.len() || distinct_mat.len() != mat_vars.len() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds soundness theorem variables are not distinct".to_owned(),
        ));
    }

    verify_freivalds_pr_le_goal(arena, goal, vq, vn, va, vb, vc, vk, ven, ved)
}

#[allow(clippy::too_many_arguments)]
fn verify_freivalds_pr_le_goal(
    arena: &HolArena,
    goal: TermId,
    q_tm: TermId,
    n_tm: TermId,
    a_tm: TermId,
    b_tm: TermId,
    c_tm: TermId,
    k_tm: TermId,
    num_tm: TermId,
    den_tm: TermId,
) -> Result<(), RiskLedgerError> {
    let (pr_ty, pr_args) = strip_const_app(arena, goal, C_PR_LE, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds conclusion RHS is not PR_LE".to_owned(),
        )
    })?;
    if pr_ty.len() != 1 || !is_ty_mat_nat(arena, pr_ty[0]) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds PR_LE element type is not List (List Nat)".to_owned(),
        ));
    }
    if pr_args[2] != num_tm || pr_args[3] != den_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds PR_LE rational bound terms mismatch".to_owned(),
        ));
    }

    let (ap_ty, ap_args) = strip_const_app(arena, pr_args[0], C_ALL_PASS, 1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds PR_LE event is not ALL_PASS".to_owned(),
        )
    })?;
    if ap_ty.len() != 1 || !is_ty_list_nat(arena, ap_ty[0]) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds ALL_PASS element type is not List Nat".to_owned(),
        ));
    }
    let Ok(TermKind::Abs(ev_ty, ev_body)) = arena.terms.get(ap_args[0]) else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds ALL_PASS predicate is not a lambda".to_owned(),
        ));
    };
    if !is_ty_list_nat(arena, *ev_ty) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds ALL_PASS lambda binder is not List Nat".to_owned(),
        ));
    }
    let Some((eq_ty, eq_lhs, eq_rhs)) = strip_eq(arena, *ev_body) else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds event body is not an equality".to_owned(),
        ));
    };
    if !is_ty_list_nat(arena, eq_ty) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds event equality is not over List Nat".to_owned(),
        ));
    }
    let (_, abr_args) = strip_const_app(arena, eq_lhs, C_MAT_VEC_MOD, 3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds event LHS is not MAT_VEC_MOD q A (MAT_VEC_MOD q B r)".to_owned(),
        )
    })?;
    let (_, br_args) = strip_const_app(arena, abr_args[2], C_MAT_VEC_MOD, 3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds event LHS inner term is not MAT_VEC_MOD q B r".to_owned(),
        )
    })?;
    let (_, cr_args) = strip_const_app(arena, eq_rhs, C_MAT_VEC_MOD, 3).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds event RHS is not MAT_VEC_MOD q C r".to_owned(),
        )
    })?;
    if abr_args[0] != q_tm
        || abr_args[1] != a_tm
        || br_args[0] != q_tm
        || br_args[1] != b_tm
        || cr_args[0] != q_tm
        || cr_args[1] != c_tm
    {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds event matrices or prime do not match MAT_MUL_MOD claim".to_owned(),
        ));
    }
    if !matches!(arena.terms.get(br_args[2]), Ok(TermKind::BVar(0, ty)) if *ty == *ev_ty)
        || !matches!(arena.terms.get(cr_args[2]), Ok(TermKind::BVar(0, ty)) if *ty == *ev_ty)
    {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds event matrices are not applied to bound challenge vector".to_owned(),
        ));
    }

    let (ts2_ty, ts2_args) =
        strip_const_app(arena, pr_args[1], C_TRIAL_SPACE, 2).ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(
                "Freivalds sample space is not outer TRIAL_SPACE".to_owned(),
            )
        })?;
    if ts2_ty.len() != 1 || !is_ty_list_nat(arena, ts2_ty[0]) || ts2_args[1] != k_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds outer TRIAL_SPACE type or trials mismatch".to_owned(),
        ));
    }
    let (ts1_ty, ts1_args) =
        strip_const_app(arena, ts2_args[0], C_TRIAL_SPACE, 2).ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(
                "Freivalds sample space missing inner TRIAL_SPACE".to_owned(),
            )
        })?;
    if ts1_ty.len() != 1 || !is_ty_nat(arena, ts1_ty[0]) || ts1_args[1] != n_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds inner TRIAL_SPACE type or matrix dim mismatch".to_owned(),
        ));
    }
    let (fr_ty, fr_args) = strip_const_app(arena, ts1_args[0], C_FIN_RANGE, 1).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds sample space missing FIN_RANGE".to_owned(),
        )
    })?;
    if !fr_ty.is_empty() || fr_args[0] != q_tm {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds FIN_RANGE prime mismatch".to_owned(),
        ));
    }
    Ok(())
}

fn inspect_sz_target_bound_concl(
    arena: &HolArena,
    concl: TermId,
    required_max_eps_neg_log2: u16,
) -> Result<DecodedSzTargetBound, RiskLedgerError> {
    let (lhs, rhs) = strip_imp(arena, concl).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel target_bound_thm conclusion is not an implication".to_owned(),
        )
    })?;
    let eqv_tm = strip_not(arena, lhs).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel target_bound_thm premise is not NOT(EQUIV_MPOLY ...)".to_owned(),
        )
    })?;
    let (eqv_ty, eqv_args) = strip_const_app(arena, eqv_tm, C_EQUIV_MPOLY, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel target_bound_thm premise is not EQUIV_MPOLY".to_owned(),
        )
    })?;
    if !eqv_ty.is_empty() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "EQUIV_MPOLY unexpected type args".to_owned(),
        ));
    }
    let (q_tm, m_tm, p_tm, qf_tm) = (eqv_args[0], eqv_args[1], eqv_args[2], eqv_args[3]);
    let (_, pr_args) = strip_const_app(arena, rhs, C_PR_LE, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel target_bound_thm conclusion RHS is not PR_LE".to_owned(),
        )
    })?;
    let (_, ts2_args) = strip_const_app(arena, pr_args[1], C_TRIAL_SPACE, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel target_bound_thm missing outer TRIAL_SPACE".to_owned(),
        )
    })?;
    let k_tm = ts2_args[1];
    let num_tm = pr_args[2];
    let den_tm = pr_args[3];

    verify_sz_pr_le_goal(arena, rhs, q_tm, m_tm, p_tm, qf_tm, k_tm, num_tm, den_tm)?;

    let prime = decode_hol_nat_u64(arena, q_tm, "sz_prime")?;
    let num_vars = usize::try_from(decode_hol_nat_u64(arena, m_tm, "sz_num_vars")?).map_err(
        |_| RiskLedgerError::ChallengeBindingMismatch("sz_num_vars overflows usize".to_owned()),
    )?;
    let trials = usize::try_from(decode_hol_nat_u64(arena, k_tm, "sz_trials")?).map_err(|_| {
        RiskLedgerError::ChallengeBindingMismatch("sz_trials overflows usize".to_owned())
    })?;
    let proved_neg_log2 =
        decode_and_check_pr_le_bound(arena, num_tm, den_tm, required_max_eps_neg_log2)?;

    Ok(DecodedSzTargetBound {
        prime,
        dim: num_vars,
        trials,
        proved_neg_log2,
        p_tm,
        q_tm: qf_tm,
    })
}

fn inspect_freivalds_target_bound_concl(
    arena: &HolArena,
    concl: TermId,
    required_max_eps_neg_log2: u16,
) -> Result<DecodedFreivaldsTargetBound, RiskLedgerError> {
    let (lhs, rhs) = strip_imp(arena, concl).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds target_bound_thm conclusion is not an implication".to_owned(),
        )
    })?;
    let eq_ab_c = strip_not(arena, lhs).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds target_bound_thm premise is not NOT(MAT_MUL_MOD ... = C)".to_owned(),
        )
    })?;
    let (eq_ty, eq_lhs, c_tm) = strip_eq(arena, eq_ab_c).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds target_bound_thm premise is not a matrix equality".to_owned(),
        )
    })?;
    if !is_ty_mat_nat(arena, eq_ty) {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds target_bound_thm premise equality is not over List (List Nat)".to_owned(),
        ));
    }
    let (mm_ty, mm_args) = strip_const_app(arena, eq_lhs, C_MAT_MUL_MOD, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds target_bound_thm premise LHS is not MAT_MUL_MOD".to_owned(),
        )
    })?;
    if !mm_ty.is_empty() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "MAT_MUL_MOD unexpected type args".to_owned(),
        ));
    }
    let (q_tm, n_tm, a_tm, b_tm) = (mm_args[0], mm_args[1], mm_args[2], mm_args[3]);
    let (_, pr_args) = strip_const_app(arena, rhs, C_PR_LE, 4).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds target_bound_thm conclusion RHS is not PR_LE".to_owned(),
        )
    })?;
    let (_, ts2_args) = strip_const_app(arena, pr_args[1], C_TRIAL_SPACE, 2).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds target_bound_thm missing outer TRIAL_SPACE".to_owned(),
        )
    })?;
    let k_tm = ts2_args[1];
    let num_tm = pr_args[2];
    let den_tm = pr_args[3];

    verify_freivalds_pr_le_goal(arena, rhs, q_tm, n_tm, a_tm, b_tm, c_tm, k_tm, num_tm, den_tm)?;

    let prime = decode_hol_nat_u64(arena, q_tm, "freivalds_prime")?;
    let n = usize::try_from(decode_hol_nat_u64(arena, n_tm, "freivalds_n")?).map_err(|_| {
        RiskLedgerError::ChallengeBindingMismatch("freivalds_n overflows usize".to_owned())
    })?;
    let trials = usize::try_from(decode_hol_nat_u64(arena, k_tm, "freivalds_trials")?).map_err(
        |_| RiskLedgerError::ChallengeBindingMismatch("freivalds_trials overflows usize".to_owned()),
    )?;
    let proved_neg_log2 =
        decode_and_check_pr_le_bound(arena, num_tm, den_tm, required_max_eps_neg_log2)?;

    Ok(DecodedFreivaldsTargetBound {
        prime,
        dim: n,
        trials,
        proved_neg_log2,
        a_tm,
        b_tm,
        c_tm,
    })
}

fn decode_hol_mpoly_to_rpn_bytes(
    arena: &HolArena,
    tm: TermId,
    expected_prime: u64,
    num_vars: usize,
    depth: u32,
    out: &mut Vec<u8>,
) -> Result<(), RiskLedgerError> {
    if depth > 128 {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Schwartz-Zippel polynomial AST exceeds depth limit".to_owned(),
        ));
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_MPOLY_CONST, 2) {
        if !ty_args.is_empty() {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_MPOLY_CONST unexpected type args".to_owned(),
            ));
        }
        let q = decode_hol_nat_u64(arena, args[0], "mpoly_const_prime")?;
        if q != expected_prime {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "C_MPOLY_CONST prime {q} != expected {expected_prime}"
            )));
        }
        let c = decode_hol_nat_u64(arena, args[1], "mpoly_const_val")? % expected_prime;
        let c_u32 = u32::try_from(c).map_err(|_| {
            RiskLedgerError::ChallengeBindingMismatch("mpoly constant overflows u32".to_owned())
        })?;
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&c_u32.to_le_bytes());
        return Ok(());
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_MPOLY_VAR, 2) {
        if !ty_args.is_empty() {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_MPOLY_VAR unexpected type args".to_owned(),
            ));
        }
        let q = decode_hol_nat_u64(arena, args[0], "mpoly_var_prime")?;
        if q != expected_prime {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "C_MPOLY_VAR prime {q} != expected {expected_prime}"
            )));
        }
        let idx = decode_hol_nat_u64(arena, args[1], "mpoly_var_idx")?;
        if idx as usize >= num_vars {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "C_MPOLY_VAR index {idx} out of bounds for num_vars={num_vars}"
            )));
        }
        let idx_u32 = u32::try_from(idx).map_err(|_| {
            RiskLedgerError::ChallengeBindingMismatch("mpoly var idx overflows u32".to_owned())
        })?;
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&idx_u32.to_le_bytes());
        return Ok(());
    }
    for (cid, tag) in [
        (C_MPOLY_ADD, 2u32),
        (C_MPOLY_SUB, 3u32),
        (C_MPOLY_MUL, 4u32),
    ] {
        if let Some((ty_args, args)) = strip_const_app(arena, tm, cid, 3) {
            if !ty_args.is_empty() {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "C_MPOLY binary op unexpected type args".to_owned(),
                ));
            }
            let q = decode_hol_nat_u64(arena, args[0], "mpoly_bin_prime")?;
            if q != expected_prime {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "C_MPOLY binary op prime {q} != expected {expected_prime}"
                )));
            }
            decode_hol_mpoly_to_rpn_bytes(arena, args[1], expected_prime, num_vars, depth + 1, out)?;
            decode_hol_mpoly_to_rpn_bytes(arena, args[2], expected_prime, num_vars, depth + 1, out)?;
            out.extend_from_slice(&tag.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
            return Ok(());
        }
    }
    Err(RiskLedgerError::ChallengeBindingMismatch(
        "Schwartz-Zippel polynomial term uses unsupported constructor (cannot bind to RPN payload)"
            .to_owned(),
    ))
}

fn eval_hol_nat_expr_ij(
    arena: &HolArena,
    tm: TermId,
    i_val: u128,
    j_val: u128,
    depth: u32,
) -> Result<u128, RiskLedgerError> {
    if depth > 128 {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "Freivalds matrix entry expression exceeds depth limit".to_owned(),
        ));
    }
    match arena.terms.get(tm) {
        Ok(TermKind::BVar(1, ty)) if is_ty_nat(arena, *ty) => return Ok(i_val),
        Ok(TermKind::BVar(0, ty)) if is_ty_nat(arena, *ty) => return Ok(j_val),
        Ok(TermKind::Const(id, ty_args)) if *id == C_NAT_ZERO && ty_args.is_empty() => {
            return Ok(0);
        }
        _ => {}
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_NAT_SUC, 1) {
        if ty_args.is_empty() {
            return eval_hol_nat_expr_ij(arena, args[0], i_val, j_val, depth + 1)?
                .checked_add(1)
                .ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("C_NAT_SUC overflow".to_owned())
                });
        }
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_NAT_BIT0, 1) {
        if ty_args.is_empty() {
            return eval_hol_nat_expr_ij(arena, args[0], i_val, j_val, depth + 1)?
                .checked_mul(2)
                .ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("C_NAT_BIT0 overflow".to_owned())
                });
        }
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_NAT_BIT1, 1) {
        if ty_args.is_empty() {
            return eval_hol_nat_expr_ij(arena, args[0], i_val, j_val, depth + 1)?
                .checked_mul(2)
                .and_then(|v| v.checked_add(1))
                .ok_or_else(|| {
                    RiskLedgerError::ChallengeBindingMismatch("C_NAT_BIT1 overflow".to_owned())
                });
        }
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_NAT_ADD, 2) {
        if ty_args.is_empty() {
            let l = eval_hol_nat_expr_ij(arena, args[0], i_val, j_val, depth + 1)?;
            let r = eval_hol_nat_expr_ij(arena, args[1], i_val, j_val, depth + 1)?;
            return l.checked_add(r).ok_or_else(|| {
                RiskLedgerError::ChallengeBindingMismatch("C_NAT_ADD overflow".to_owned())
            });
        }
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_NAT_MUL, 2) {
        if ty_args.is_empty() {
            let l = eval_hol_nat_expr_ij(arena, args[0], i_val, j_val, depth + 1)?;
            let r = eval_hol_nat_expr_ij(arena, args[1], i_val, j_val, depth + 1)?;
            return l.checked_mul(r).ok_or_else(|| {
                RiskLedgerError::ChallengeBindingMismatch("C_NAT_MUL overflow".to_owned())
            });
        }
    }
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_NAT_MOD, 2) {
        if ty_args.is_empty() {
            let l = eval_hol_nat_expr_ij(arena, args[0], i_val, j_val, depth + 1)?;
            let r = eval_hol_nat_expr_ij(arena, args[1], i_val, j_val, depth + 1)?;
            if r == 0 {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "C_NAT_MOD by zero in matrix expression".to_owned(),
                ));
            }
            return Ok(l % r);
        }
    }
    Err(RiskLedgerError::ChallengeBindingMismatch(
        "Freivalds matrix entry term uses unsupported constructor".to_owned(),
    ))
}

fn decode_hol_list(arena: &HolArena, mut tm: TermId, max_len: usize) -> Result<Vec<TermId>, RiskLedgerError> {
    let mut items = Vec::new();
    loop {
        if let Ok(TermKind::Const(id, ty_args)) = arena.terms.get(tm) {
            if *id == C_NIL && ty_args.len() == 1 {
                return Ok(items);
            }
        }
        let Some((ty_args, args)) = strip_const_app(arena, tm, C_CONS, 2) else {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "Freivalds explicit matrix term is not a concrete CONS/NIL list".to_owned(),
            ));
        };
        if ty_args.len() != 1 {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_CONS unexpected type args".to_owned(),
            ));
        }
        if items.len() >= max_len {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "Freivalds explicit matrix list exceeds declared dimension".to_owned(),
            ));
        }
        items.push(args[0]);
        tm = args[1];
    }
}

fn decode_hol_mat_to_u16_bytes(
    arena: &HolArena,
    tm: TermId,
    expected_n: usize,
    expected_prime: u64,
    out: &mut Vec<u8>,
) -> Result<(), RiskLedgerError> {
    if let Some((ty_args, args)) = strip_const_app(arena, tm, C_MK_MAT, 2) {
        if !ty_args.is_empty() {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_MK_MAT unexpected type args".to_owned(),
            ));
        }
        let n = decode_hol_nat_u64(arena, args[0], "mk_mat_n")? as usize;
        if n != expected_n {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "C_MK_MAT dim {n} != expected {expected_n}"
            )));
        }
        let Ok(TermKind::Abs(ty_i, inner)) = arena.terms.get(args[1]) else {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_MK_MAT entry function is not a lambda over i".to_owned(),
            ));
        };
        if !is_ty_nat(arena, *ty_i) {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_MK_MAT outer binder is not Nat".to_owned(),
            ));
        }
        let Ok(TermKind::Abs(ty_j, body)) = arena.terms.get(*inner) else {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_MK_MAT entry function is not a nested lambda over j".to_owned(),
            ));
        };
        if !is_ty_nat(arena, *ty_j) {
            return Err(RiskLedgerError::ChallengeBindingMismatch(
                "C_MK_MAT inner binder is not Nat".to_owned(),
            ));
        }
        for i in 0..expected_n {
            for j in 0..expected_n {
                let v = eval_hol_nat_expr_ij(arena, *body, i as u128, j as u128, 0)?;
                if v >= u128::from(expected_prime) {
                    return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                        "C_MK_MAT entry ({i},{j}) = {v} >= prime {expected_prime}"
                    )));
                }
                let u = u16::try_from(v).map_err(|_| {
                    RiskLedgerError::ChallengeBindingMismatch("matrix entry overflows u16".to_owned())
                })?;
                out.extend_from_slice(&u.to_le_bytes());
            }
        }
        return Ok(());
    }

    let rows = decode_hol_list(arena, tm, expected_n)?;
    if rows.len() != expected_n {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "Freivalds explicit matrix row count {} != expected {expected_n}",
            rows.len()
        )));
    }
    for (i, row_tm) in rows.into_iter().enumerate() {
        let cols = decode_hol_list(arena, row_tm, expected_n)?;
        if cols.len() != expected_n {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "Freivalds explicit matrix row {i} len {} != expected {expected_n}",
                cols.len()
            )));
        }
        for (j, cell_tm) in cols.into_iter().enumerate() {
            let v = decode_hol_nat_u64(arena, cell_tm, "mat_cell")?;
            if v >= expected_prime {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "Freivalds explicit matrix entry ({i},{j}) = {v} >= prime {expected_prime}"
                )));
            }
            let u = u16::try_from(v).map_err(|_| {
                RiskLedgerError::ChallengeBindingMismatch("matrix entry overflows u16".to_owned())
            })?;
            out.extend_from_slice(&u.to_le_bytes());
        }
    }
    Ok(())
}

fn looks_like_sz_target_bound(arena: &HolArena, concl: TermId) -> bool {
    let Some((lhs, _)) = strip_imp(arena, concl) else {
        return false;
    };
    let Some(inner) = strip_not(arena, lhs) else {
        return false;
    };
    strip_const_app(arena, inner, C_EQUIV_MPOLY, 4).is_some()
}

fn looks_like_freivalds_target_bound(arena: &HolArena, concl: TermId) -> bool {
    let Some((lhs, _)) = strip_imp(arena, concl) else {
        return false;
    };
    let Some(inner) = strip_not(arena, lhs) else {
        return false;
    };
    let Some((_, eq_lhs, _)) = strip_eq(arena, inner) else {
        return false;
    };
    strip_const_app(arena, eq_lhs, C_MAT_MUL_MOD, 4).is_some()
}

/// Verifies that the admitted PR-35 checker theorems (`soundness_thm_hash`,
/// `target_bound_thm_hash`, `wasm_eval_thm_hash`) are valid in `core`, structurally
/// establish `eps <= 2^-required_max_eps_neg_log2` for this checker kind and exact
/// `(prime, dim, trials)` parameters, AND that the `WasmEval` input bytes were
/// evaluated against the exact `challenge_digest`-derived challenge vectors.
#[allow(clippy::too_many_arguments)]
pub fn verify_probabilistic_checker_binding(
    core: &Core,
    checker_kind: ProbabilisticCheckerKind,
    checker_wasm_hash: Hash,
    soundness_thm_hash: Hash,
    target_bound_thm_hash: Hash,
    wasm_eval_thm_hash: Hash,
    challenge_digest: &Hash,
    required_max_eps_neg_log2: u16,
) -> Result<(), RiskLedgerError> {
    if required_max_eps_neg_log2 == 0 {
        return Err(RiskLedgerError::ScopeViolation(
            "required_max_eps_neg_log2 must be >= 1".to_owned(),
        ));
    }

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
        if is_const_true_term(core.kernel().arena(), thm.concl) {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "{role} cannot be trivial theorem TRUE"
            )));
        }
    }

    let arena = core.kernel().arena();
    let snd_thm = core.kernel().get_thm(&soundness_thm_hash).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch("soundness_thm missing from kernel".to_owned())
    })?;
    let bnd_thm = core
        .kernel()
        .get_thm(&target_bound_thm_hash)
        .ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(
                "target_bound_thm missing from kernel".to_owned(),
            )
        })?;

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
            let expected_checker = canonical_sz_checker_wasm_hash();
            if checker_wasm_hash != expected_checker {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "Schwartz-Zippel checker wasm {} != canonical PR-35 SZ checker {}",
                    to_hex(&checker_wasm_hash),
                    to_hex(&expected_checker)
                )));
            }
            verify_pr35_core_defs(core, &[snd_thm.concl, bnd_thm.concl])?;
            verify_sz_soundness_concl(arena, snd_thm.concl)?;
            if !thm_depends_on(core, target_bound_thm_hash, soundness_thm_hash) {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Schwartz-Zippel target_bound_thm does not depend on soundness_thm".to_owned(),
                ));
            }
            let bound = inspect_sz_target_bound_concl(
                arena,
                bnd_thm.concl,
                required_max_eps_neg_log2,
            )?;
            debug_assert!(bound.proved_neg_log2 >= u32::from(required_max_eps_neg_log2));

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
            if bound.prime != u64::from(prime)
                || bound.dim != num_vars
                || bound.trials != num_trials
            {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "Schwartz-Zippel target_bound_thm params (prime={}, num_vars={}, trials={}) != WasmEval input params (prime={prime}, num_vars={num_vars}, trials={num_trials})",
                    bound.prime, bound.dim, bound.trials
                )));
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
            let mut expected_p_rpn = Vec::with_capacity(p_len * 8);
            decode_hol_mpoly_to_rpn_bytes(
                arena,
                bound.p_tm,
                bound.prime,
                bound.dim,
                0,
                &mut expected_p_rpn,
            )?;
            let mut expected_q_rpn = Vec::with_capacity(q_len * 8);
            decode_hol_mpoly_to_rpn_bytes(
                arena,
                bound.q_tm,
                bound.prime,
                bound.dim,
                0,
                &mut expected_q_rpn,
            )?;
            let q_offset = 20usize + p_len * 8;
            if expected_p_rpn.len() != p_len * 8 || &input_bytes[20..q_offset] != expected_p_rpn.as_slice() {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Schwartz-Zippel WasmEval P polynomial RPN payload does not match target_bound_thm AST"
                        .to_owned(),
                ));
            }
            if expected_q_rpn.len() != q_len * 8 || &input_bytes[q_offset..chal_offset] != expected_q_rpn.as_slice() {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Schwartz-Zippel WasmEval Q polynomial RPN payload does not match target_bound_thm AST"
                        .to_owned(),
                ));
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
            let expected_checker = canonical_freivalds_checker_wasm_hash();
            if checker_wasm_hash != expected_checker {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "Freivalds checker wasm {} != canonical PR-35 Freivalds checker {}",
                    to_hex(&checker_wasm_hash),
                    to_hex(&expected_checker)
                )));
            }
            verify_pr35_core_defs(core, &[snd_thm.concl, bnd_thm.concl])?;
            verify_freivalds_soundness_concl(arena, snd_thm.concl)?;
            if !thm_depends_on(core, target_bound_thm_hash, soundness_thm_hash) {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Freivalds target_bound_thm does not depend on soundness_thm".to_owned(),
                ));
            }
            let bound = inspect_freivalds_target_bound_concl(
                arena,
                bnd_thm.concl,
                required_max_eps_neg_log2,
            )?;
            debug_assert!(bound.proved_neg_log2 >= u32::from(required_max_eps_neg_log2));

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
            if bound.prime != u64::from(prime) || bound.dim != n || bound.trials != num_trials {
                return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                    "Freivalds target_bound_thm params (prime={}, n={}, trials={}) != WasmEval input params (prime={prime}, n={n}, trials={num_trials})",
                    bound.prime, bound.dim, bound.trials
                )));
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
            let mut expected_mats = Vec::with_capacity(mats_bytes);
            decode_hol_mat_to_u16_bytes(arena, bound.a_tm, bound.dim, bound.prime, &mut expected_mats)?;
            decode_hol_mat_to_u16_bytes(arena, bound.b_tm, bound.dim, bound.prime, &mut expected_mats)?;
            decode_hol_mat_to_u16_bytes(arena, bound.c_tm, bound.dim, bound.prime, &mut expected_mats)?;
            if expected_mats.len() != mats_bytes || &input_bytes[12..chal_offset] != expected_mats.as_slice() {
                return Err(RiskLedgerError::ChallengeBindingMismatch(
                    "Freivalds WasmEval (A, B, C) matrix payload does not match target_bound_thm AST"
                        .to_owned(),
                ));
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
    }
    Ok(())
}

const PROBABILISTIC_CANDIDATE_PROBE_DOMAIN: &[u8] = b"WRELA-PROB-PROBE-V1";

/// Derives 16 unpredictable 4-byte post-commit candidate probes deterministically
/// from a `ChallengeReceipt::challenge_digest`:
/// `sha256(b"WRELA-PROB-PROBE-V1" || challenge_digest || (i as u32).to_le_bytes())[0..4]`.
pub fn derive_probabilistic_candidate_probes(challenge_digest: &Hash) -> [[u8; 4]; 16] {
    let mut probes = [[0u8; 4]; 16];
    let mut buf = Vec::with_capacity(PROBABILISTIC_CANDIDATE_PROBE_DOMAIN.len() + 36);
    buf.extend_from_slice(PROBABILISTIC_CANDIDATE_PROBE_DOMAIN);
    buf.extend_from_slice(challenge_digest);
    let idx_offset = buf.len();
    buf.extend_from_slice(&0u32.to_le_bytes());
    for (i, slot) in probes.iter_mut().enumerate() {
        buf[idx_offset..idx_offset + 4].copy_from_slice(&(i as u32).to_le_bytes());
        let digest = sha256(&buf);
        slot.copy_from_slice(&digest[..4]);
    }
    probes
}

fn is_candidate_eval_app(arena: &HolArena, t: TermId, candidate_module_hash: &Hash) -> bool {
    let Some((ty_args, args)) = strip_const_app(arena, t, CONST_EVAL_WASM, 3) else {
        return false;
    };
    if !ty_args.is_empty() {
        return false;
    }
    matches!(
        arena.terms.get(args[0]),
        Ok(TermKind::HashLit(h)) if h == candidate_module_hash
    )
}

fn is_ok_outcome_term(arena: &HolArena, t: TermId) -> bool {
    if matches!(holw_sdk::dest_outcome_lit(arena, t), Some(VmOutcome::Ok(_))) {
        return true;
    }
    matches!(
        strip_const_app(arena, t, CONST_OUTCOME_OK_I32, 1),
        Some((ty_args, _)) if ty_args.is_empty()
    )
}

fn has_canonical_logic_def(core: &Core, cid: u32) -> bool {
    let expected = expected_pr35_closure();
    if let Some(&exp_hash) = expected.const_defs.get(&cid) {
        let Some(rhs) = core.kernel().const_def(cid) else {
            return false;
        };
        return hash_thm_concl(core.kernel().arena(), rhs).ok() == Some(exp_hash);
    }
    if let Some(&exp_def_thm_hash) = expected.poly_const_defs.get(&cid) {
        let Some(thm) = core.kernel().get_thm(&exp_def_thm_hash) else {
            return false;
        };
        return thm.hyps.is_empty() && thm.used_axioms.0 == 0;
    }
    false
}

/// Exact structural check that a closed HOL-W conclusion proves an equality equating
/// `EVAL_WASM(candidate_module_hash, _, _)` directly to an `Ok` outcome (`OutcomeLit(Ok(_))`
/// or `App(CONST_OUTCOME_OK_I32, _)`), either at top-level or inside canonical conjunction
/// (`C_AND`) / universal quantifier (`C_FORALL`) bodies.
///
/// Never treats `EVAL_WASM(cand)` and `Ok(_)` as independent booleans across unrelated
/// conjuncts, and never descends into implications (`C_IMP`) or negations (`C_NOT`).
fn term_proves_candidate_eval_ok(
    core: &Core,
    root: TermId,
    candidate_module_hash: &Hash,
) -> bool {
    let arena = core.kernel().arena();
    let mut stack = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Some((_, lhs, rhs)) = strip_eq(arena, t) {
            if (is_candidate_eval_app(arena, lhs, candidate_module_hash)
                && is_ok_outcome_term(arena, rhs))
                || (is_candidate_eval_app(arena, rhs, candidate_module_hash)
                    && is_ok_outcome_term(arena, lhs))
            {
                return true;
            }
            continue;
        }
        if let Some((ty_args, args)) = strip_const_app(arena, t, C_AND, 2) {
            if ty_args.is_empty() && has_canonical_logic_def(core, C_AND) {
                stack.push(args[0]);
                stack.push(args[1]);
            }
            continue;
        }
        if let Some((ty_args, args)) = strip_const_app(arena, t, C_FORALL, 1) {
            if ty_args.len() == 1 && has_canonical_logic_def(core, C_FORALL) {
                if let Ok(TermKind::Abs(_, body)) = arena.terms.get(args[0]) {
                    stack.push(*body);
                }
            }
            continue;
        }
    }
    false
}

fn term_mentions_target_hash(arena: &HolArena, root: TermId, target_hash: &Hash) -> bool {
    let mut stack = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let Ok(kind) = arena.terms.get(t) else {
            continue;
        };
        match kind {
            TermKind::HashLit(h) if h == target_hash => return true,
            TermKind::BytesLit(b) if b.as_slice() == target_hash.as_slice() => return true,
            TermKind::App(f, a) => {
                stack.push(*f);
                stack.push(*a);
            }
            TermKind::Abs(_, body) => stack.push(*body),
            _ => {}
        }
    }
    false
}

fn entry_binds_target_bound(
    core: &Core,
    entry: &holw_core::relation::AdmitEntry,
    concl: TermId,
    target_bound_thm_hash: Hash,
) -> bool {
    entry.thm_hash == target_bound_thm_hash
        || entry.used_thms.contains(&target_bound_thm_hash)
        || thm_depends_on(core, entry.thm_hash, target_bound_thm_hash)
        || term_mentions_target_hash(core.kernel().arena(), concl, &target_bound_thm_hash)
}

/// Verifies that `candidate_module_hash` is a valid, non-trapping DetWasm binary in CAS
/// (across canonical probes `[0; 4]`, `[1, 0, 0, 0]` AND 16 unpredictable post-commit probes
/// derived from `challenge_digest`) AND is explicitly bound by an admitted, closed,
/// foundational HOL-W theorem in `Core` that BOTH structurally proves
/// `EVAL_WASM(candidate_module_hash, _, _) = Ok(_)` AND is cryptographically linked in the
/// proof DAG or conclusion to `target_bound_thm_hash`.
pub fn verify_candidate_module_binding(
    core: &Core,
    candidate_module_hash: Hash,
    target_bound_thm_hash: Hash,
    wasm_eval_thm_hash: Hash,
    challenge_digest: &Hash,
) -> Result<(), RiskLedgerError> {
    if core.by_thm(&target_bound_thm_hash).is_none() {
        return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
            "target_bound_thm {} is not admitted in Core",
            to_hex(&target_bound_thm_hash)
        )));
    }
    let wasm = core.get_wasm(&candidate_module_hash).map_err(|_| {
        RiskLedgerError::ChallengeBindingMismatch(format!(
            "candidate module {} is not registered in CAS",
            to_hex(&candidate_module_hash)
        ))
    })?;
    let parsed = parse_det_wasm(&wasm).map_err(|e| {
        RiskLedgerError::ChallengeBindingMismatch(format!(
            "candidate module {} failed DetWasm parse: {e:?}",
            to_hex(&candidate_module_hash)
        ))
    })?;
    let post_commit_probes = derive_probabilistic_candidate_probes(challenge_digest);
    for probe in [[0u8; 4], [1, 0, 0, 0]]
        .into_iter()
        .chain(post_commit_probes)
    {
        let run = eval_module_bytes(&parsed, &probe, 100_000);
        if let VmOutcome::Trap(trap) = run.outcome {
            return Err(RiskLedgerError::ChallengeBindingMismatch(format!(
                "candidate module {} trapped ({trap:?}) on probe {probe:?}",
                to_hex(&candidate_module_hash)
            )));
        }
    }

    // If `wasm_eval_thm_hash` itself proves `EVAL_WASM(cand) = Ok(_)` and binds `target_bound_thm_hash`, accept.
    if let Some(entry) = core.by_thm(&wasm_eval_thm_hash) {
        if entry.used_modules.contains(&candidate_module_hash)
            && (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) == 0
        {
            if let Some(thm) = core.kernel().get_thm(&wasm_eval_thm_hash) {
                if thm.hyps.is_empty()
                    && term_proves_candidate_eval_ok(core, thm.concl, &candidate_module_hash)
                    && entry_binds_target_bound(core, entry, thm.concl, target_bound_thm_hash)
                {
                    return Ok(());
                }
            }
        }
    }

    // Otherwise require a distinct admitted closed foundational theorem in `Core`
    // whose `used_modules` includes `candidate_module_hash`, whose conclusion structurally
    // proves `EVAL_WASM(candidate_module_hash, _, _) = Ok(_)`, AND which cites or embeds
    // `target_bound_thm_hash`.
    for entry in core.entries() {
        if !entry.used_modules.contains(&candidate_module_hash) {
            continue;
        }
        if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
            continue;
        }
        let Some(thm) = core.kernel().get_thm(&entry.thm_hash) else {
            continue;
        };
        if !thm.hyps.is_empty() {
            continue;
        }
        if term_proves_candidate_eval_ok(core, thm.concl, &candidate_module_hash)
            && entry_binds_target_bound(core, entry, thm.concl, target_bound_thm_hash)
        {
            return Ok(());
        }
    }

    Err(RiskLedgerError::ChallengeBindingMismatch(format!(
        "candidate module {} has no admitted closed foundational HOL-W Ok-evaluation theorem bound to target_bound_thm {} in Core",
        to_hex(&candidate_module_hash),
        to_hex(&target_bound_thm_hash),
    )))
}

/// Shared structural probabilistic claim verifier binding BOTH the probabilistic checker
/// claim AND `candidate_module_hash` to admitted foundational HOL-W theorems in `Core`.
#[allow(clippy::too_many_arguments)]
pub fn verify_probabilistic_claim_binding_for_candidate(
    core: &Core,
    candidate_module_hash: Hash,
    checker_wasm_hash: Hash,
    soundness_thm_hash: Hash,
    target_bound_thm_hash: Hash,
    wasm_eval_thm_hash: Hash,
    challenge_digest: &Hash,
    required_max_eps_neg_log2: u16,
) -> Result<(), RiskLedgerError> {
    verify_probabilistic_claim_binding(
        core,
        checker_wasm_hash,
        soundness_thm_hash,
        target_bound_thm_hash,
        wasm_eval_thm_hash,
        challenge_digest,
        required_max_eps_neg_log2,
    )?;
    verify_candidate_module_binding(
        core,
        candidate_module_hash,
        target_bound_thm_hash,
        wasm_eval_thm_hash,
        challenge_digest,
    )
}

/// Shared structural probabilistic claim verifier invoked by `Obligation::verify`
/// when `ObligationDomain::ProbabilisticClaim` does not carry an explicit
/// `ProbabilisticCheckerKind`: infers certified Schwartz-Zippel vs Freivalds from
/// the admitted HOL-W theorem conclusions and runs the exact same
/// [`verify_probabilistic_checker_binding`] check (rejecting any unrecognized or
/// unproved custom/reflexivity theorem).
#[allow(clippy::too_many_arguments)]
pub fn verify_probabilistic_claim_binding(
    core: &Core,
    checker_wasm_hash: Hash,
    soundness_thm_hash: Hash,
    target_bound_thm_hash: Hash,
    wasm_eval_thm_hash: Hash,
    challenge_digest: &Hash,
    required_max_eps_neg_log2: u16,
) -> Result<(), RiskLedgerError> {
    let snd_thm = core.kernel().get_thm(&soundness_thm_hash).ok_or_else(|| {
        RiskLedgerError::ChallengeBindingMismatch(format!(
            "soundness_thm {} not admitted in Core",
            to_hex(&soundness_thm_hash)
        ))
    })?;
    let bnd_thm = core
        .kernel()
        .get_thm(&target_bound_thm_hash)
        .ok_or_else(|| {
            RiskLedgerError::ChallengeBindingMismatch(format!(
                "target_bound_thm {} not admitted in Core",
                to_hex(&target_bound_thm_hash)
            ))
        })?;
    let arena = core.kernel().arena();
    let inferred_kind = if verify_sz_soundness_concl(arena, snd_thm.concl).is_ok()
        || looks_like_sz_target_bound(arena, bnd_thm.concl)
    {
        ProbabilisticCheckerKind::SchwartzZippel
    } else if verify_freivalds_soundness_concl(arena, snd_thm.concl).is_ok()
        || looks_like_freivalds_target_bound(arena, bnd_thm.concl)
    {
        ProbabilisticCheckerKind::Freivalds
    } else {
        return Err(RiskLedgerError::ChallengeBindingMismatch(
            "unrecognized probabilistic soundness/bound theorem: only certified Schwartz-Zippel and Freivalds PR_LE proofs are accepted"
                .to_owned(),
        ));
    };
    verify_probabilistic_checker_binding(
        core,
        inferred_kind,
        checker_wasm_hash,
        soundness_thm_hash,
        target_bound_thm_hash,
        wasm_eval_thm_hash,
        challenge_digest,
        required_max_eps_neg_log2,
    )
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

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::hol::{FoundationalAxiomKind, HolArena, TermKind};
    use holw_core::relation::Relationship;
    use holw_core::sha256::sha256;
    use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
    use holw_sdk::{mk_eval_eq_term, ProofBuilder, WasmBuilder};

    use super::{
        verify_candidate_module_binding, CandidateCommitment, ChallengeReceipt, HostEntropySource,
        OsHostEntropy, RiskLedgerError,
    };

    fn emit_const_wasm(ret: i32) -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        wb.i32_const(ret);
        wb.finish_narrow_verified().expect("valid narrow wasm")
    }

    fn admit_dummy_target_bound(core: &mut Core, tag: &[u8]) -> [u8; 32] {
        let holb = {
            let mut arena = HolArena::new();
            let b = arena.intern_bytes(tag);
            let mut pb = ProofBuilder::new(&mut arena);
            let _ = pb.refl(b);
            pb.encode_holb().expect("encode dummy target bound")
        };
        core.admit(&holb, Relationship::Theorem)
            .expect("admit dummy target bound")
            .thm_hash
    }

    #[test]
    fn interrogate_rejects_ast_conjunction_trap_and_ok_bypass() {
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");

        // Build a non-trapping candidate that requires > 1 fuel (so fuel=1 traps OutOfFuel!)
        let cand_wasm = {
            let mut wb = WasmBuilder::with_export("check");
            wb.i32_const(1).i32_const(0).i32_add().i32_const(0).i32_add();
            wb.finish_narrow_verified().expect("valid narrow wasm")
        };
        let cand_h = core.put_wasm(&cand_wasm).expect("put cand");
        let parsed = parse_det_wasm(&cand_wasm).expect("parse cand");
        assert_eq!(
            eval_module_bytes(&parsed, &[0u8; 4], 1).outcome,
            VmOutcome::Trap(Trap::OutOfFuel)
        );

        let target_bound_thm = admit_dummy_target_bound(&mut core, b"target_bound_ast_bypass");
        let challenge_digest = sha256(b"challenge_ast_bypass");

        // Attack 1: `(EVAL_WASM(cand, [0;4], 1) = Trap(OutOfFuel)) /\ (Ok(1) = Ok(1))`
        // EVEN WITH DAG linkage to `target_bound_thm`!
        let bypass_holb = {
            let mut arena = HolArena::new();
            let h_lit = arena.intern_term(TermKind::HashLit(cand_h));
            let inp = arena.intern_bytes(&[0u8; 4]);
            let f_lit = arena.intern_term(TermKind::U64Lit(1));
            let lhs_tm = mk_eval_eq_term(
                &mut arena,
                h_lit,
                inp,
                f_lit,
                VmOutcome::Trap(Trap::OutOfFuel),
            );
            let ok_lit =
                holw_sdk::intern_outcome_lit(&mut arena, VmOutcome::Ok(Some(Val::I32(1))));
            let ty_out = arena.ty_outcome();
            let rhs_tm = arena.mk_eq_typed(ty_out, ok_lit, ok_lit);
            let mut pb = ProofBuilder::new(&mut arena);
            let truth = pb.ref_thm(prelude.refs.truth);
            let and_def = pb.ref_thm(prelude.refs.and_def);
            let tb = pb.ref_thm(target_bound_thm);
            let ev_trap = pb.wasm_eval(cand_h, vec![0u8; 4], 1);
            let ok_refl = pb.refl(ok_lit);
            let conj = pb.conj(ev_trap, lhs_tm, ok_refl, rhs_tm, truth, and_def);
            let eq = pb.deduct(tb, conj);
            let _ = pb.eq_mp(eq, tb);
            pb.encode_holb().expect("encode ast conjunction bypass")
        };
        let bypass_entry = core
            .admit(&bypass_holb, Relationship::Theorem)
            .expect("admit ast conjunction bypass");

        let err = verify_candidate_module_binding(
            &core,
            cand_h,
            target_bound_thm,
            bypass_entry.thm_hash,
            &challenge_digest,
        )
        .expect_err("(EVAL_WASM(cand)=Trap) /\\ (Ok(1)=Ok(1)) bypass must be rejected");
        assert!(
            matches!(err, RiskLedgerError::ChallengeBindingMismatch(_)),
            "expected ChallengeBindingMismatch, got {err:?}"
        );
    }

    #[test]
    fn interrogate_rejects_almost_always_trapping_divzero_candidate() {
        // Binary that returns 0 ONLY on {0, 1, 7, 15} and traps DivByZero on all other
        // 4,294,967,292 u32 inputs!
        let trap_wasm = {
            let mut wb = WasmBuilder::with_export("check");
            // if (x == 0 || x == 1 || x == 7 || x == 15) return 0; else return 1 / 0;
            wb.local_get(0)
                .i32_eqz()
                .local_get(0)
                .i32_const(1)
                .i32_eq()
                .i32_or()
                .local_get(0)
                .i32_const(7)
                .i32_eq()
                .i32_or()
                .local_get(0)
                .i32_const(15)
                .i32_eq()
                .i32_or();
            wb.if_i32();
            wb.i32_const(0);
            wb.else_();
            wb.i32_const(1).i32_const(0).i32_div_s();
            wb.end();
            wb.finish_narrow_verified()
                .expect("valid narrow trapping wasm")
        };

        let parsed = parse_det_wasm(&trap_wasm).expect("parse trap wasm");
        for good in [0u32, 1, 7, 15] {
            assert_eq!(
                eval_module_bytes(&parsed, &good.to_le_bytes(), 1000).outcome,
                VmOutcome::Ok(Some(Val::I32(0)))
            );
        }
        assert_eq!(
            eval_module_bytes(&parsed, &2u32.to_le_bytes(), 1000).outcome,
            VmOutcome::Trap(Trap::DivByZero)
        );

        let mut core = Core::in_memory();
        let cand_h = core.put_wasm(&trap_wasm).expect("put trap wasm");
        let target_bound_thm = admit_dummy_target_bound(&mut core, b"target_bound_divzero_999999");
        let challenge_digest = sha256(b"post_commit_challenge_divzero_999999");

        // Even with a genuine DAG-linked WasmEval Ok theorem on [0; 4]:
        let bind_holb = {
            let mut arena = HolArena::new();
            let mut pb = ProofBuilder::new(&mut arena);
            let tb = pb.ref_thm(target_bound_thm);
            let ev = pb.wasm_eval(cand_h, vec![0u8; 4], 1000);
            let eq = pb.deduct(tb, ev);
            let _ = pb.eq_mp(eq, tb);
            pb.encode_holb().expect("encode bind holb")
        };
        let bind_entry = core
            .admit(&bind_holb, Relationship::Theorem)
            .expect("admit bind thm");

        let err = verify_candidate_module_binding(
            &core,
            cand_h,
            target_bound_thm,
            bind_entry.thm_hash,
            &challenge_digest,
        )
        .expect_err("99.99999991%-trapping DivByZero candidate must be rejected");
        assert!(
            matches!(err, RiskLedgerError::ChallengeBindingMismatch(ref m) if m.contains("trapped")),
            "expected trapped ChallengeBindingMismatch, got {err:?}"
        );
    }

    #[test]
    fn interrogate_rejects_unlinked_standalone_wasm_eval_and_requires_target_bound_dag() {
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let ok_h = core.put_wasm(&emit_const_wasm(7)).expect("put ok");
        let target_bound_thm = admit_dummy_target_bound(&mut core, b"target_bound_dag_a");
        let other_target_bound_thm = admit_dummy_target_bound(&mut core, b"target_bound_dag_b");
        let challenge_digest = sha256(b"challenge_dag_binding");

        // 1. Standalone 1-op WasmEval without citing `target_bound_thm` -> REJECTED!
        let standalone_holb = {
            let mut arena = HolArena::new();
            let mut pb = ProofBuilder::new(&mut arena);
            let _ = pb.wasm_eval(ok_h, vec![0u8; 4], 64);
            pb.encode_holb().expect("encode standalone holb")
        };
        let standalone_entry = core
            .admit(&standalone_holb, Relationship::Theorem)
            .expect("admit standalone");
        let err_unlinked = verify_candidate_module_binding(
            &core,
            ok_h,
            target_bound_thm,
            standalone_entry.thm_hash,
            &challenge_digest,
        )
        .expect_err("standalone WasmEval missing DAG link to target_bound_thm must be rejected");
        assert!(matches!(
            err_unlinked,
            RiskLedgerError::ChallengeBindingMismatch(_)
        ));

        // 2. Theorem citing `target_bound_thm` via RefThm -> ACCEPTED for `target_bound_thm`,
        //    but REJECTED for unrelated `other_target_bound_thm`!
        let linked_holb = {
            let mut arena = HolArena::new();
            let mut pb = ProofBuilder::new(&mut arena);
            let tb = pb.ref_thm(target_bound_thm);
            let ev = pb.wasm_eval(ok_h, vec![1, 0, 0, 0], 64);
            let eq = pb.deduct(tb, ev);
            let _ = pb.eq_mp(eq, tb);
            pb.encode_holb().expect("encode linked holb")
        };
        let linked_entry = core
            .admit(&linked_holb, Relationship::Theorem)
            .expect("admit linked");
        assert!(verify_candidate_module_binding(
            &core,
            ok_h,
            target_bound_thm,
            linked_entry.thm_hash,
            &challenge_digest,
        )
        .is_ok());
        assert!(verify_candidate_module_binding(
            &core,
            ok_h,
            other_target_bound_thm,
            linked_entry.thm_hash,
            &challenge_digest,
        )
        .is_err());

        // 3. Conclusion embedding `HashLit(other_target_bound_thm)` inside a canonical conjunction
        //    with `EVAL_WASM(ok_h, [0;4], 64) = Ok(7)` -> ACCEPTED for `other_target_bound_thm`!
        let hash_embed_holb = {
            let mut arena = HolArena::new();
            let h_lit = arena.intern_term(TermKind::HashLit(ok_h));
            let inp = arena.intern_bytes(&[0u8; 4]);
            let f_lit = arena.intern_term(TermKind::U64Lit(64));
            let lhs_tm = mk_eval_eq_term(
                &mut arena,
                h_lit,
                inp,
                f_lit,
                VmOutcome::Ok(Some(Val::I32(7))),
            );
            let tb_lit = arena.intern_term(TermKind::HashLit(other_target_bound_thm));
            let ty_h = arena.ty_hash();
            let rhs_tm = arena.mk_eq_typed(ty_h, tb_lit, tb_lit);
            let mut pb = ProofBuilder::new(&mut arena);
            let truth = pb.ref_thm(prelude.refs.truth);
            let and_def = pb.ref_thm(prelude.refs.and_def);
            let ev = pb.wasm_eval(ok_h, vec![0u8; 4], 64);
            let r_tb = pb.refl(tb_lit);
            let _ = pb.conj(ev, lhs_tm, r_tb, rhs_tm, truth, and_def);
            pb.encode_holb().expect("encode hash embed holb")
        };
        let hash_embed_entry = core
            .admit(&hash_embed_holb, Relationship::Theorem)
            .expect("admit hash embed");
        assert!(verify_candidate_module_binding(
            &core,
            ok_h,
            other_target_bound_thm,
            hash_embed_entry.thm_hash,
            &challenge_digest,
        )
        .is_ok());
        let _ = FoundationalAxiomKind::HolEta;
    }

    #[test]
    fn interrogate_validate_entropy_rejects_skewed_periodic_and_derived_buffers() {
        let cand_h = sha256(b"entropy_test_candidate");
        let prev_tip = sha256(b"entropy_test_prev_tip");
        let commit = CandidateCommitment::new(cand_h, 1, prev_tip);
        let empty = BTreeSet::new();

        // 1. 23/32-zero buffer + 9 non-zero bytes (even tuned so popcount == 64 and distinct == 10!)
        let mut skewed_zeros = [0u8; 32];
        skewed_zeros[23..32].copy_from_slice(&[0xff, 0xfe, 0xfd, 0xfb, 0xf7, 0xef, 0xdf, 0xbf, 0x7f]);
        let err_zero = ChallengeReceipt::validate_entropy(&commit, &skewed_zeros, &empty)
            .expect_err("23/32-zero entropy buffer must be rejected");
        assert!(matches!(
            err_zero,
            RiskLedgerError::PredictableOrReplayedEntropy(_)
        ));

        // 2. 4x-periodic 8-byte pattern (had 8 distinct bytes and popcount 136!)
        let unit8 = [0x13u8, 0x27, 0x4b, 0x6d, 0x8e, 0xa5, 0xc9, 0xf1];
        let mut periodic8 = [0u8; 32];
        for chunk in periodic8.as_chunks_mut::<8>().0 {
            chunk.copy_from_slice(&unit8);
        }
        let err_p8 = ChallengeReceipt::validate_entropy(&commit, &periodic8, &empty)
            .expect_err("4x-periodic 8-byte pattern must be rejected");
        assert!(matches!(
            err_p8,
            RiskLedgerError::PredictableOrReplayedEntropy(_)
        ));

        // 3. 2x-periodic 16-byte pattern (16 distinct bytes, balanced popcount, max_freq == 2!)
        let unit16 = [
            0x13u8, 0x27, 0x3b, 0x4d, 0x5e, 0x69, 0x75, 0x8a, 0x96, 0xa3, 0xb5, 0xc6, 0xd9, 0xe4,
            0xf1, 0x0f,
        ];
        let mut periodic16 = [0u8; 32];
        periodic16[..16].copy_from_slice(&unit16);
        periodic16[16..].copy_from_slice(&unit16);
        let err_p16 = ChallengeReceipt::validate_entropy(&commit, &periodic16, &empty)
            .expect_err("2x-periodic 16-byte pattern must be rejected");
        assert!(matches!(
            err_p16,
            RiskLedgerError::PredictableOrReplayedEntropy(_)
        ));

        // 4. 8x-periodic 4-byte pattern
        let unit4 = [0x3cu8, 0x5a, 0x96, 0xc3];
        let mut periodic4 = [0u8; 32];
        for chunk in periodic4.as_chunks_mut::<4>().0 {
            chunk.copy_from_slice(&unit4);
        }
        assert!(matches!(
            ChallengeReceipt::validate_entropy(&commit, &periodic4, &empty),
            Err(RiskLedgerError::PredictableOrReplayedEntropy(_))
        ));

        // 5. Simple suffix derivations `sha256(candidate_hash || [1])` and `sha256(candidate_hash || [0])`
        for suffix in [0u8, 1u8] {
            let mut derived_in = [0u8; 33];
            derived_in[..32].copy_from_slice(&cand_h);
            derived_in[32] = suffix;
            let derived = sha256(&derived_in);
            assert!(
                matches!(
                    ChallengeReceipt::validate_entropy(&commit, &derived, &empty),
                    Err(RiskLedgerError::PredictableOrReplayedEntropy(_))
                ),
                "sha256(candidate_hash || [{suffix}]) must be rejected"
            );
        }

        // 6. Legitimate uniform SHA-256 and OsHostEntropy buffers pass!
        let good_sha = sha256(b"legitimate_uniform_host_entropy_sample_v2");
        assert!(ChallengeReceipt::validate_entropy(&commit, &good_sha, &empty).is_ok());
        let mut os_ent = OsHostEntropy;
        let os_buf = os_ent.draw_32_bytes().expect("draw os entropy");
        assert!(ChallengeReceipt::validate_entropy(&commit, &os_buf, &empty).is_ok());
    }
}
