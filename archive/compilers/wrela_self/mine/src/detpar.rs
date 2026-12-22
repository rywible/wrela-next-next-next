//! Lock 2 §7.5 `DetParVm` deterministic parallel reduction (fixed binary tree indexed by
//! element position) + Lock 2 §3.1 deterministic `SplitMix64` PRNG and boundary generators.

/// Deterministic `SplitMix64` PRNG (Vigna) seeded strictly from explicit u64 input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    #[inline]
    pub fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

/// Lock 2 §3.1 Bv32 boundary words (matching `archive/discovery/src/probes.rs`).
pub const BV32_BOUNDARY_WORDS: [u32; 11] = [
    0,
    1,
    2,
    31,
    32,
    33,
    34,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_fffe,
    0xffff_ffff,
];

/// Lock 2 §3.1 Bv64 boundary words.
pub const BV64_BOUNDARY_WORDS: [u64; 13] = [
    0,
    1,
    2,
    31,
    32,
    63,
    64,
    0xffff_ffff,
    0x1_0000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
];

/// Lock 2 §3.1 Nat boundary values.
pub const NAT_BOUNDARY_VALUES: [u64; 18] = [
    0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 34, 63, 64, 127, 128, 255, 256,
];

/// Lock 2 §3.1 LinMem boundary offsets for a given `(ro_end, len)`.
pub fn linmem_boundary_offsets(ro_end: u32, len: u32) -> Vec<u32> {
    let mut out = vec![0, 1, 3, 4, 7, 8, 128, 132, 136];
    if ro_end > 0 {
        out.push(ro_end - 1);
    }
    out.push(ro_end);
    for d in [8u32, 4, 1, 0] {
        if let Some(v) = len.checked_sub(d) {
            out.push(v);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Deterministic `DetParVm` map + fixed binary-tree reduction over `items`.
///
/// Strip-mines across `lanes` (`lanes >= 1`) into deterministic per-lane batches,
/// reassembles outputs strictly by original element index, and folds them using
/// a fixed balanced binary tree indexed by position — guaranteeing bit-identical
/// output across all `lanes ∈ {1, 2, 4, 8, ...}` (Lock 2 §7.5 & `C_PART_MINE_SPEC`).
pub fn detpar_map_reduce<T, U, M, R>(
    items: &[T],
    lanes: usize,
    map_fn: M,
    reduce_fn: R,
) -> Option<U>
where
    M: Fn(usize, &T) -> U,
    R: Fn(U, U) -> U,
{
    if items.is_empty() {
        return None;
    }
    let eff_lanes = lanes.max(1);
    let n = items.len();
    let mut mapped: Vec<Option<U>> = Vec::with_capacity(n);
    for _ in 0..n {
        mapped.push(None);
    }

    // Strip-mined execution across `eff_lanes` virtual lanes, writing strictly to slot `idx`.
    for lane in 0..eff_lanes {
        let mut idx = lane;
        while idx < n {
            mapped[idx] = Some(map_fn(idx, &items[idx]));
            idx += eff_lanes;
        }
    }

    let mut level: Vec<U> = mapped.into_iter().flatten().collect();
    // Fixed binary-tree reduction indexed strictly by element position.
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut iter = level.into_iter();
        while let Some(left) = iter.next() {
            match iter.next() {
                Some(right) => next.push(reduce_fn(left, right)),
                None => next.push(left),
            }
        }
        level = next;
    }
    level.into_iter().next()
}

/// Deterministic `DetParVm` strip-mined parallel map preserving exact index order.
pub fn detpar_map<T, U, M>(items: &[T], lanes: usize, map_fn: M) -> Vec<U>
where
    M: Fn(usize, &T) -> U,
{
    let n = items.len();
    if n == 0 {
        return Vec::new();
    }
    let eff_lanes = lanes.max(1);
    let mut slots: Vec<Option<U>> = Vec::with_capacity(n);
    for _ in 0..n {
        slots.push(None);
    }
    for lane in 0..eff_lanes {
        let mut idx = lane;
        while idx < n {
            slots[idx] = Some(map_fn(idx, &items[idx]));
            idx += eff_lanes;
        }
    }
    slots.into_iter().flatten().collect()
}
