//! Fast empirical evaluation over deterministic boundary words plus seeded
//! `SplitMix64` PRNG vectors for equivalence clustering and early falsification.

use archive_provers::WrappingI32Expr;
use holw_core::wasm_axioms::SymbolicAluOp;

use crate::expr::alpha_normalize_pair;

/// Deterministic wrapping-`i32` boundary words guaranteed to appear in every
/// discovery probe suite:
/// - `0`, `1`, `2`: additive/multiplicative units and small parity/polynomial checks
/// - `31`, `32`: Wasm shift-mask wraparound (`& 31`) boundary
/// - `33`: counterexample to the 33-factor falling product `F_33(x) = 0 mod 2^32`
/// - `34`: counterexample to the `x == 34` indicator impostor
/// - `0x7fff_ffff` (`i32::MAX`): signed overflow boundary (`x + 1` wraps to `i32::MIN`)
/// - `0x8000_0000` (`i32::MIN`): signed negation fixed point and MSB boundary
/// - `0xffff_fffe`, `0xffff_ffff` (`u32::MAX` / `-1`): unsigned wraparound & all-ones mask
pub const BOUNDARY_WORDS: [u32; 11] = [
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

/// Deterministic `SplitMix64` PRNG (Vigna) seeded directly from the caller's seed.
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

/// Deterministic empirical probe suite combining boundary words, critical
/// cross-boundary combinations, and seeded `SplitMix64` PRNG vectors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeSuite {
    seed: u64,
    boundary_count: usize,
    random_count: usize,
    vectors: Vec<[u32; 4]>,
    cols: [Vec<u32>; 4],
}

impl ProbeSuite {
    /// Builds a deterministic probe suite for up to 4 variables from `seed` and
    /// `random_vectors` additional `SplitMix64` rows.
    pub fn new(seed: u64, random_vectors: usize) -> Self {
        let mut vectors = Vec::with_capacity(30 + random_vectors);

        // 1. All 11 required boundary words in x0 (and rotated across x1, x2, x3).
        for (i, &w) in BOUNDARY_WORDS.iter().enumerate() {
            let x1 = BOUNDARY_WORDS[(i * 3 + 1) % BOUNDARY_WORDS.len()];
            let x2 = BOUNDARY_WORDS[(i * 5 + 2) % BOUNDARY_WORDS.len()];
            let x3 = BOUNDARY_WORDS[(i * 7 + 3) % BOUNDARY_WORDS.len()];
            vectors.push([w, x1, x2, x3]);
        }

        // 2. Critical diagonal, asymmetric, shift-mask, and overflow boundary tuples.
        const EXTRA_BOUNDARY: [[u32; 4]; 19] = [
            [0, 0, 0, 0],
            [1, 1, 1, 1],
            [31, 31, 31, 31],
            [32, 32, 32, 32],
            [33, 33, 33, 33],
            [34, 34, 34, 34],
            [0x7fff_ffff, 0x7fff_ffff, 0x7fff_ffff, 0x7fff_ffff],
            [0x8000_0000, 0x8000_0000, 0x8000_0000, 0x8000_0000],
            [0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff],
            [0, 1, 2, 31],
            [1, 0, 0xffff_ffff, 32],
            [1, 32, 31, 0],
            [0x7fff_ffff, 1, 0x8000_0000, 0xffff_ffff],
            [0x8000_0000, 1, 0x7fff_ffff, 0],
            [0xffff_ffff, 1, 0, 0xffff_fffe],
            [0xffff_fffe, 2, 1, 33],
            [2, 31, 33, 34],
            [33, 34, 0, 1],
            [0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 1],
        ];
        vectors.extend_from_slice(&EXTRA_BOUNDARY);
        let boundary_count = vectors.len();

        // 3. Seeded SplitMix64 PRNG vectors.
        let mut rng = SplitMix64::new(seed ^ 0x5752_454c_415f_5052);
        for _ in 0..random_vectors {
            vectors.push([
                rng.next_u32(),
                rng.next_u32(),
                rng.next_u32(),
                rng.next_u32(),
            ]);
        }

        let len = vectors.len();
        let mut cols = [
            Vec::with_capacity(len),
            Vec::with_capacity(len),
            Vec::with_capacity(len),
            Vec::with_capacity(len),
        ];
        for v in &vectors {
            cols[0].push(v[0]);
            cols[1].push(v[1]);
            cols[2].push(v[2]);
            cols[3].push(v[3]);
        }

        Self {
            seed,
            boundary_count,
            random_count: random_vectors,
            vectors,
            cols,
        }
    }

    pub fn seed(&self) -> u64 {
        self.seed
    }

    pub fn len(&self) -> usize {
        self.vectors.len()
    }

    pub fn is_empty(&self) -> bool {
        self.vectors.is_empty()
    }

    pub fn boundary_count(&self) -> usize {
        self.boundary_count
    }

    pub fn random_count(&self) -> usize {
        self.random_count
    }

    pub fn vectors(&self) -> &[[u32; 4]] {
        &self.vectors
    }

    pub fn column(&self, var_idx: usize) -> Option<&[u32]> {
        self.cols.get(var_idx).map(Vec::as_slice)
    }

    /// Builds a deep stage-2 confirmation suite run ONLY on candidates that survive
    /// the fast stage-1 probe suite. Covers the full `11 x 11 = 121` Cartesian product
    /// of `BOUNDARY_WORDS` plus adversarial relational tuples (`(r, !r)`, `(r, r+1)`,
    /// `(r, r-1)`, small integers, and uniform `SplitMix64` vectors) to eliminate
    /// accidental multi-variable coincidences with negligible runtime overhead.
    pub fn new_confirmation(seed: u64, extra_random: usize) -> Self {
        let mut vectors = Vec::with_capacity(121 + 48 + extra_random);

        // 1. Complete 11 x 11 Cartesian product of BOUNDARY_WORDS in (x0, x1),
        //    with rotated boundary words in (x2, x3).
        for (i, &a) in BOUNDARY_WORDS.iter().enumerate() {
            for (j, &b) in BOUNDARY_WORDS.iter().enumerate() {
                let c = BOUNDARY_WORDS[(i + j * 3) % BOUNDARY_WORDS.len()];
                let d = BOUNDARY_WORDS[(i * 5 + j + 1) % BOUNDARY_WORDS.len()];
                vectors.push([a, b, c, d]);
            }
        }
        let boundary_count = vectors.len();

        // 2. Adversarial relational vectors (bitwise complements, ±1 neighbors,
        //    sparse powers of two, and small values) + uniform SplitMix64 vectors.
        let mut rng = SplitMix64::new(seed ^ 0x434f_4e46_4952_4d32);
        for k in 0..16u32 {
            let r = rng.next_u32();
            vectors.push([r, !r, r.wrapping_add(1), r.wrapping_sub(1)]);
            vectors.push([!r, r, r ^ (1u32 << (k & 31)), 1u32 << (k & 31)]);
            vectors.push([r & 0xff, (r >> 8) & 0xff, k, k.wrapping_mul(3)]);
        }
        for _ in 0..extra_random {
            vectors.push([
                rng.next_u32(),
                rng.next_u32(),
                rng.next_u32(),
                rng.next_u32(),
            ]);
        }

        let len = vectors.len();
        let mut cols = [
            Vec::with_capacity(len),
            Vec::with_capacity(len),
            Vec::with_capacity(len),
            Vec::with_capacity(len),
        ];
        for v in &vectors {
            cols[0].push(v[0]);
            cols[1].push(v[1]);
            cols[2].push(v[2]);
            cols[3].push(v[3]);
        }

        Self {
            seed,
            boundary_count,
            random_count: vectors.len() - boundary_count,
            vectors,
            cols,
        }
    }
}

/// Concrete counterexample witnessing falsification of a candidate conjecture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Counterexample {
    pub probe_index: usize,
    pub inputs: [u32; 4],
    pub lhs_val: u32,
    pub rhs_val: u32,
}

/// Outcome of empirical probe verification on a candidate equality.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProbeCheck {
    Survived { probes_passed: usize },
    Falsified(Counterexample),
}

/// Evaluates a `WrappingI32Expr` on a 4-slot probe environment.
#[inline]
pub fn eval_expr_probe(expr: &WrappingI32Expr, env: &[u32; 4]) -> Result<u32, String> {
    match expr {
        WrappingI32Expr::Var(idx) => env
            .get(*idx as usize)
            .copied()
            .ok_or_else(|| format!("variable x{idx} exceeds 4-slot probe vector")),
        WrappingI32Expr::Const(v) => Ok(*v),
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            if *op == SymbolicAluOp::I32Eqz {
                return Err("I32Eqz must use WrappingI32Expr::UnaryEqz".to_owned());
            }
            let a = eval_expr_probe(lhs, env)?;
            let b = eval_expr_probe(rhs, env)?;
            Ok(op.eval(a, b))
        }
        WrappingI32Expr::UnaryEqz(a) => {
            let v = eval_expr_probe(a, env)?;
            Ok(SymbolicAluOp::I32Eqz.eval(v, 0))
        }
    }
}

/// Evaluates an expression across every probe in `suite`.
pub fn eval_expr_outputs(
    expr: &WrappingI32Expr,
    suite: &ProbeSuite,
) -> Result<Vec<u32>, String> {
    let mut out = Vec::with_capacity(suite.len());
    for env in suite.vectors() {
        out.push(eval_expr_probe(expr, env)?);
    }
    Ok(out)
}

/// Vectorized bottom-up evaluation of a binary `SymbolicAluOp` over precomputed
/// child output slices.
#[inline]
pub fn eval_binop_outputs(op: SymbolicAluOp, lhs: &[u32], rhs: &[u32], out: &mut Vec<u32>) {
    debug_assert_eq!(lhs.len(), rhs.len());
    out.clear();
    out.reserve(lhs.len());
    match op {
        SymbolicAluOp::I32Add => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a.wrapping_add(b));
            }
        }
        SymbolicAluOp::I32Sub => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a.wrapping_sub(b));
            }
        }
        SymbolicAluOp::I32Mul => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a.wrapping_mul(b));
            }
        }
        SymbolicAluOp::I32Xor => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a ^ b);
            }
        }
        SymbolicAluOp::I32And => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a & b);
            }
        }
        SymbolicAluOp::I32Or => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a | b);
            }
        }
        SymbolicAluOp::I32Shl => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a.wrapping_shl(b));
            }
        }
        SymbolicAluOp::I32ShrU => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(a.wrapping_shr(b));
            }
        }
        SymbolicAluOp::I32Eq => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(u32::from(a == b));
            }
        }
        SymbolicAluOp::I32Ne => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(u32::from(a != b));
            }
        }
        SymbolicAluOp::I32LtU => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(u32::from(a < b));
            }
        }
        SymbolicAluOp::I32LeS => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(u32::from((a as i32) <= (b as i32)));
            }
        }
        SymbolicAluOp::I32GeU => {
            for (&a, &b) in lhs.iter().zip(rhs.iter()) {
                out.push(u32::from(a >= b));
            }
        }
        SymbolicAluOp::I32Eqz => {
            for &a in lhs {
                out.push(u32::from(a == 0));
            }
        }
    }
}

/// Vectorized bottom-up evaluation of unary `I32Eqz`.
#[inline]
pub fn eval_eqz_outputs(arg: &[u32], out: &mut Vec<u32>) {
    out.clear();
    out.reserve(arg.len());
    for &a in arg {
        out.push(u32::from(a == 0));
    }
}

/// Fast deterministic 64-bit behavioral fingerprint for equivalence clustering.
/// Always paired with exact vector equality on bucket hits to rule out collisions.
#[inline]
pub fn fingerprint_outputs(outputs: &[u32]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &w in outputs {
        h ^= u64::from(w);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h
}

/// Fast early-exit empirical falsifier for a candidate equality `lhs = rhs`.
/// Normalizes variable indices first if any variable exceeds slot 3 so arbitrary
/// alpha-renamed expressions (e.g. `Var(7)`) are evaluated cleanly against `suite`.
pub fn check_equivalence_probes(
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
    suite: &ProbeSuite,
) -> Result<ProbeCheck, String> {
    let needs_norm = max_var_id(lhs).max(max_var_id(rhs)).is_some_and(|m| m >= 4);
    if needs_norm {
        let (nl, nr, binders) = alpha_normalize_pair(lhs, rhs);
        if binders.len() > 4 {
            return Err(format!(
                "candidate uses {} distinct variables (max 4 supported by ProbeSuite)",
                binders.len()
            ));
        }
        return check_equivalence_probes_direct(&nl, &nr, suite);
    }
    check_equivalence_probes_direct(lhs, rhs, suite)
}

fn check_equivalence_probes_direct(
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
    suite: &ProbeSuite,
) -> Result<ProbeCheck, String> {
    for (idx, env) in suite.vectors().iter().enumerate() {
        let lv = eval_expr_probe(lhs, env)?;
        let rv = eval_expr_probe(rhs, env)?;
        if lv != rv {
            return Ok(ProbeCheck::Falsified(Counterexample {
                probe_index: idx,
                inputs: *env,
                lhs_val: lv,
                rhs_val: rv,
            }));
        }
    }
    Ok(ProbeCheck::Survived {
        probes_passed: suite.len(),
    })
}

/// Compares two precomputed output vectors directly with early exit.
#[inline]
pub fn compare_output_vectors(
    lhs_out: &[u32],
    rhs_out: &[u32],
    suite: &ProbeSuite,
) -> ProbeCheck {
    debug_assert_eq!(lhs_out.len(), rhs_out.len());
    debug_assert_eq!(lhs_out.len(), suite.len());
    for (idx, (&lv, &rv)) in lhs_out.iter().zip(rhs_out.iter()).enumerate() {
        if lv != rv {
            return ProbeCheck::Falsified(Counterexample {
                probe_index: idx,
                inputs: suite.vectors()[idx],
                lhs_val: lv,
                rhs_val: rv,
            });
        }
    }
    ProbeCheck::Survived {
        probes_passed: lhs_out.len(),
    }
}

fn max_var_id(expr: &WrappingI32Expr) -> Option<u32> {
    match expr {
        WrappingI32Expr::Var(v) => Some(*v),
        WrappingI32Expr::Const(_) => None,
        WrappingI32Expr::UnaryEqz(a) => max_var_id(a),
        WrappingI32Expr::BinOp { lhs, rhs, .. } => max_var_id(lhs).max(max_var_id(rhs)),
    }
}

/// Helper building the `n`-factor falling product `F_n(x) = x*(x-1)*...*(x-(n-1)) mod 2^32`.
/// For `n = 33`, agrees with `0` on `0..=32` and fails at `x = 33` (`33! mod 2^32 = 0x8000_0000`).
/// For `n = 34`, identically `0` on all `u32` (`2^32 | 34!`).
pub fn falling_product_expr(n: u32) -> WrappingI32Expr {
    if n == 0 {
        return WrappingI32Expr::constant(1);
    }
    let mut acc = WrappingI32Expr::var(0);
    for k in 1..n {
        let factor = WrappingI32Expr::i32_sub(WrappingI32Expr::var(0), WrappingI32Expr::constant(k));
        acc = WrappingI32Expr::i32_mul(acc, factor);
    }
    acc
}
