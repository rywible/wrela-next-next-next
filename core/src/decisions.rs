//! Pure decisions shared by kernel admission, replay and the evaluator.
use crate::wasm_axioms::{BlockAluOp, SymbolicAluOp};

#[inline]
pub(crate) const fn block_eval(op: BlockAluOp, a: u32, b: u32) -> u32 {
    op.eval(a, b)
}

#[inline]
pub(crate) const fn symbolic_eval(op: SymbolicAluOp, a: u32, b: u32) -> u32 {
    op.eval(a, b)
}

#[inline]
pub(crate) fn access_ok(base: u32, offset: u32, width: u32, len: u64) -> bool {
    base as u64 + offset as u64 + width as u64 <= len
}

#[inline]
pub(crate) fn clear_page(page: &mut [u8]) {
    page.fill(0);
}

// A saturating sum cannot distinguish overflow from a valid charge when
// fuel == u64::MAX. Check the remaining budget before performing the add.
#[inline]
pub(crate) fn charge(used: u64, cost: u64, fuel: u64) -> Option<u64> {
    if used <= fuel && cost <= fuel - used { Some(used + cost) } else { None }
}

#[inline]
pub(crate) fn keep_hypothesis(hypothesis: u32, discharged: u32) -> bool {
    hypothesis != discharged
}

#[inline]
pub(crate) fn trans_matches(right: u32, left: u32, ty_right: u32, ty_left: u32) -> bool {
    right == left && ty_right == ty_left
}

#[inline]
pub(crate) const fn merge_axioms(left: u32, right: u32) -> u32 {
    left | right
}

#[inline]
pub(crate) fn forbidden_axioms(mask: u32, allowed: u32) -> u32 {
    mask & !allowed
}

#[inline]
pub(crate) fn direct_evidence(canonical_prov: bool, exact_accepts: bool, simulation: bool,
                              witnessed_accept: bool, witnessed_oof: bool) -> bool {
    witnessed_accept && witnessed_oof && canonical_prov && (exact_accepts || simulation)
}

#[inline]
pub(crate) fn bridge_allowed(approved: bool, rejected_probe: bool) -> bool {
    approved && rejected_probe
}

#[inline]
pub(crate) fn dominates(pinned: bool, hashes_match: bool, install: u128, lower: u64,
                        upper: u64, current: u128) -> bool {
    pinned && hashes_match && current <= upper as u128 && upper < lower && lower as u128 <= install
}

#[inline]
pub(crate) fn append_envelope(out: &mut Vec<u8>, digest: &[u8; 32], claim: &[u8], cert: &[u8]) {
    out.extend_from_slice(digest);
    out.extend_from_slice(&(claim.len() as u32).to_le_bytes());
    out.extend_from_slice(&(cert.len() as u32).to_le_bytes());
    out.extend_from_slice(claim);
    out.extend_from_slice(cert);
}
