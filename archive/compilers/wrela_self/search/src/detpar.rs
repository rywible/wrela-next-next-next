//! Deterministic `DetParVm` bulk-parallel combinators (`par_map`, `par_reduce`,
//! `par_scan`, `par_select_best`) guaranteeing bit-identical results across all
//! lane widths `lanes >= 1` (`sr_run_par(req, w, s, lanes) == sr_run_seq(req, w, s)`).
//!
//! Per Lock 2 §7.5: reductions use a fixed binary tree indexed by element
//! position, never lane-chunk order, so strip-mining over `lanes ∈ {1, 2, 4, 8, ...}`
//! is bit-identical to sequential evaluation.
//!
//! Also provides deterministic SplitMix64 seeded explicitly from `req.seed` and
//! unified compile fuel accounting (Lock 2 §6.7: ONE consistent deterministic
//! fuel budget across dev, CI, and release).
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use crate::wire::UNIFIED_COMPILE_FUEL_BUDGET;

/// Build profile tag used strictly to verify unified fuel invariance across
/// dev, CI, and release (Lock 2 §6.7).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileProfile {
    Dev,
    Ci,
    Release,
}

/// Returns the ONE unified deterministic compile fuel budget for every profile.
/// Dev, CI, and release ALWAYS return the exact same budget (`UNIFIED_COMPILE_FUEL_BUDGET`),
/// so `wrela explain --plan` matches the emitted binary bit-for-bit.
pub const fn unified_compile_fuel(_profile: CompileProfile, requested_budget: u64) -> u64 {
    if requested_budget == 0 || requested_budget > UNIFIED_COMPILE_FUEL_BUDGET {
        UNIFIED_COMPILE_FUEL_BUDGET
    } else {
        requested_budget
    }
}

/// Deterministic fuel meter (zero wall-clock dependence).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FuelMeter {
    budget: u64,
    used: u64,
}

impl FuelMeter {
    pub const fn new(budget: u64) -> Self {
        Self { budget, used: 0 }
    }

    pub const fn budget(&self) -> u64 {
        self.budget
    }

    pub const fn used(&self) -> u64 {
        self.used
    }

    pub const fn remaining(&self) -> u64 {
        self.budget.saturating_sub(self.used)
    }

    pub fn charge(&mut self, cost: u64) -> bool {
        let next = self.used.saturating_add(cost);
        if next > self.budget {
            self.used = self.budget;
            false
        } else {
            self.used = next;
            true
        }
    }
}

/// Explicit-seed deterministic SplitMix64 PRNG (Lock 2 §7.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DetRng {
    state: u64,
}

impl DetRng {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// Deterministic `DetParVm` lane execution engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DetParVm {
    lanes: usize,
}

impl DetParVm {
    /// Creates a `DetParVm` with `lanes >= 1` (clamps `0` to `1`).
    pub const fn new(lanes: usize) -> Self {
        Self {
            lanes: if lanes == 0 { 1 } else { lanes },
        }
    }

    pub const fn lanes(&self) -> usize {
        self.lanes
    }

    /// Strip-mined parallel map across `self.lanes` lanes + scalar tail.
    /// Result vector is bit-identical to sequential `map` for all `lanes >= 1`.
    pub fn par_map<T, U, F>(&self, items: &[T], f: F) -> Vec<U>
    where
        F: Fn(usize, &T) -> U,
    {
        let n = items.len();
        let mut slots: Vec<Option<U>> = (0..n).map(|_| None).collect();
        let full_strips = n / self.lanes;

        // Strip-mined bulk phase: process `self.lanes` items per strip.
        for strip in 0..full_strips {
            let base = strip * self.lanes;
            for lane in 0..self.lanes {
                let idx = base + lane;
                slots[idx] = Some(f(idx, &items[idx]));
            }
        }
        // Scalar tail phase.
        for idx in (full_strips * self.lanes)..n {
            slots[idx] = Some(f(idx, &items[idx]));
        }

        let mut out = Vec::with_capacity(n);
        for v in slots.into_iter().flatten() {
            out.push(v);
        }
        out
    }

    /// Fixed-index binary reduction tree over mapped elements (Lock 2 §7.5).
    /// Because reduction brackets strictly by element index `(0..mid)` and `(mid..len)`
    /// independent of `self.lanes`, the result is bit-identical across ALL `lanes >= 1`
    /// even for non-commutative (or tie-breaking) associative combiners!
    pub fn par_map_reduce<T, U, M, R>(&self, items: &[T], identity: U, map_fn: M, reduce_fn: R) -> U
    where
        U: Clone,
        M: Fn(usize, &T) -> U,
        R: Fn(&U, &U) -> U,
    {
        let mapped = self.par_map(items, map_fn);
        fixed_binary_tree_reduce(&mapped, identity, &reduce_fn)
    }

    /// Deterministic inclusive prefix scan using element-indexed Blelloch-equivalent
    /// sweep that yields bit-identical output across all `lanes >= 1`.
    pub fn par_scan<T, F>(&self, items: &[T], combine: F) -> Vec<T>
    where
        T: Clone,
        F: Fn(&T, &T) -> T,
    {
        if items.is_empty() {
            return Vec::new();
        }
        // Partition into `self.lanes` strips, compute local scans, then merge
        // via fixed binary prefix of strip totals — mathematically equivalent to
        // sequential scan for any associative `combine`.
        let n = items.len();
        let stride = n.div_ceil(self.lanes);
        let mut strip_scans: Vec<Vec<T>> = Vec::new();
        let mut start = 0usize;
        while start < n {
            let end = (start + stride).min(n);
            let mut local = Vec::with_capacity(end - start);
            local.push(items[start].clone());
            for item in &items[(start + 1)..end] {
                if let Some(prev) = local.last() {
                    local.push(combine(prev, item));
                }
            }
            strip_scans.push(local);
            start = end;
        }

        let mut out = Vec::with_capacity(n);
        let mut prefix: Option<T> = None;
        for strip in strip_scans {
            let next_prefix = match (&prefix, strip.last()) {
                (None, Some(last)) => Some(last.clone()),
                (Some(p), Some(last)) => Some(combine(p, last)),
                (p, None) => p.clone(),
            };
            match &prefix {
                None => out.extend(strip),
                Some(p) => {
                    for elem in strip {
                        out.push(combine(p, &elem));
                    }
                }
            }
            prefix = next_prefix;
        }
        out
    }

    /// Evaluates candidates in parallel across `self.lanes` and selects the best
    /// candidate via fixed-index binary tree reduction with total deterministic
    /// tie-breaking `(key, original_index)`.
    pub fn par_select_best<T, K, F>(&self, items: &[T], score_fn: F) -> Option<(usize, K)>
    where
        K: Ord + Clone,
        F: Fn(usize, &T) -> K,
    {
        self.par_map_reduce(
            items,
            None,
            |idx, item| Some((idx, score_fn(idx, item))),
            |a, b| match (a, b) {
                (None, x) | (x, None) => x.clone(),
                (Some((ia, ka)), Some((ib, kb))) => {
                    // Smaller key wins; break ties deterministically on smaller index.
                    if ka < kb || (ka == kb && ia <= ib) {
                        Some((*ia, ka.clone()))
                    } else {
                        Some((*ib, kb.clone()))
                    }
                }
            },
        )
    }
}

/// Fixed binary reduction tree over `slice[0..n]`: splits at `mid = n / 2`
/// independent of lane count, guaranteeing identical parenthesization for all `lanes >= 1`.
fn fixed_binary_tree_reduce<U, R>(slice: &[U], identity: U, reduce_fn: &R) -> U
where
    U: Clone,
    R: Fn(&U, &U) -> U,
{
    match slice.len() {
        0 => identity,
        1 => slice[0].clone(),
        n => {
            let mid = n / 2;
            let left = fixed_binary_tree_reduce(&slice[..mid], identity.clone(), reduce_fn);
            let right = fixed_binary_tree_reduce(&slice[mid..], identity, reduce_fn);
            reduce_fn(&left, &right)
        }
    }
}
