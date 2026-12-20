//! Small-domain separating-set discovery over finite bitwidth and algebraic fragments.
//!
//! Identifies inclusion-minimal distinguishing input subsets `S ⊆ D` such that
//! agreeing on `S` uniquely separates every pair of distinct functions in the
//! fragment `F`, while removing any probe from `S` produces an explicit
//! colliding pair `(f, g)`.

use std::collections::{BTreeMap, BTreeSet};

use archive_theories::rewrites::{C_AGREES_AT_0, C_FRAG_CONST_U32, C_IS_SEPARATING_PRED};
use holw_core::hol::{HolArena, HolError, TermKind};
use holw_core::holb::hash_thm_concl;
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::SymbolicAluOp;

/// Specification of a discovered minimal separating set for a small-domain fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeparatingSetSpec {
    pub fragment_id: String,
    pub domain_name: String,
    pub domain_size: usize,
    pub function_count: usize,
    pub probes: Vec<u32>,
    /// True when this fragment corresponds directly to `archive/theories`'s
    /// admitted `const_u32_sep_0` (`C_IS_SEPARATING_PRED C_FRAG_CONST_U32 C_AGREES_AT_0`).
    pub matches_core_const_u32_sep: bool,
}

/// Discovery outcome for one small-domain fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeparatingFragmentEvaluation {
    pub spec: SeparatingSetSpec,
    /// Total probe-set checks performed (candidate set + proper-subset falsifications).
    pub candidates_tested: usize,
    /// Number of undersized proper-subset probe sets falsified by colliding pairs.
    pub subset_falsifications: usize,
    /// Verified inclusion-minimality: removing any single probe breaks separation.
    pub minimal: bool,
}

/// Checks whether `probes` separates all functions in `tables` (each table has
/// length `domain_size`). Returns `None` if `probes` separates all functions, or
/// `Some((i, j))` naming two distinct functions that agree on every probe in `probes`.
pub fn find_separating_collision(tables: &[Vec<u32>], probes: &[u32]) -> Option<(usize, usize)> {
    let mut seen: BTreeMap<Vec<u32>, usize> = BTreeMap::new();
    for (idx, tbl) in tables.iter().enumerate() {
        let mut sig = Vec::with_capacity(probes.len());
        for &p in probes {
            sig.push(tbl[p as usize]);
        }
        if let Some(&prev) = seen.get(&sig) {
            return Some((prev, idx));
        }
        seen.insert(sig, idx);
    }
    None
}

/// Returns `true` iff `probes` uniquely separates every function in `tables`.
pub fn is_separating_set(tables: &[Vec<u32>], probes: &[u32]) -> bool {
    find_separating_collision(tables, probes).is_none()
}

/// Greedy partition-refinement search followed by exact inclusion-minimality pruning.
///
/// Returns `(minimal_probes, checks_performed, subset_falsifications)` or `None`
/// if `tables` contains duplicate functions that no subset of `0..domain_size` separates.
pub fn discover_minimal_separating_set(
    tables: &[Vec<u32>],
    domain_size: usize,
) -> Option<(Vec<u32>, usize, usize)> {
    if tables.len() <= 1 {
        return Some((Vec::new(), 1, 0));
    }

    let mut probes: Vec<u32> = Vec::new();
    let mut blocks: Vec<Vec<usize>> = vec![(0..tables.len()).collect()];
    let mut used = vec![false; domain_size];
    let mut checks = 0usize;

    // 1. Greedy partition refinement choosing the probe that maximizes refined block count.
    while blocks.iter().any(|b| b.len() > 1) {
        let mut best_x: Option<usize> = None;
        let mut best_splits: usize = 0;

        for (x, &is_used) in used.iter().enumerate() {
            if is_used {
                continue;
            }
            checks += 1;
            let mut new_block_count = 0usize;
            for block in &blocks {
                if block.len() <= 1 {
                    new_block_count += block.len();
                    continue;
                }
                let mut distinct_vals: Vec<u32> = Vec::new();
                for &fi in block {
                    let v = tables[fi][x];
                    if !distinct_vals.contains(&v) {
                        distinct_vals.push(v);
                    }
                }
                new_block_count += distinct_vals.len();
            }
            if new_block_count > best_splits {
                best_splits = new_block_count;
                best_x = Some(x);
            }
        }

        let chosen = best_x?;
        if best_splits <= blocks.len() {
            // No remaining input refines any ambiguous block -> non-unique tables.
            return None;
        }
        used[chosen] = true;
        probes.push(chosen as u32);

        let mut next_blocks = Vec::with_capacity(best_splits);
        for block in blocks {
            if block.len() <= 1 {
                next_blocks.push(block);
                continue;
            }
            let mut groups: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
            for fi in block {
                groups.entry(tables[fi][chosen]).or_default().push(fi);
            }
            for (_, g) in groups {
                next_blocks.push(g);
            }
        }
        blocks = next_blocks;
    }

    probes.sort_unstable();

    // 2. Exact inclusion-minimality pruning (drop any redundant probe from the right).
    let mut i = probes.len();
    let mut subset_falsifications = 0usize;
    while i > 0 {
        i -= 1;
        let mut candidate = Vec::with_capacity(probes.len() - 1);
        candidate.extend_from_slice(&probes[..i]);
        candidate.extend_from_slice(&probes[i + 1..]);
        checks += 1;
        if find_separating_collision(tables, &candidate).is_none() {
            probes = candidate;
        } else {
            subset_falsifications += 1;
        }
    }

    // 3. Final certification check on the pruned set itself.
    checks += 1;
    if find_separating_collision(tables, &probes).is_some() {
        return None;
    }

    Some((probes, checks, subset_falsifications))
}

/// Computes the canonical HOL-W theorem conclusion hash for a separating-set conjecture.
///
/// For `const_u32` (`matches_core_const_u32_sep = true`), reconstructs the exact
/// `archive/theories::rewrites::const_u32_sep_0` conclusion
/// `C_IS_SEPARATING_PRED C_FRAG_CONST_U32 C_AGREES_AT_0` so already-admitted
/// separation theorems in `Core` are detected as subsumed!
pub fn separating_set_canonical_thm_hash(spec: &SeparatingSetSpec) -> Result<Hash, HolError> {
    let mut arena = HolArena::new();
    let c_sep = arena.mk_const0(C_IS_SEPARATING_PRED);
    if spec.matches_core_const_u32_sep && spec.probes.as_slice() == [0] {
        let c_frag = arena.mk_const0(C_FRAG_CONST_U32);
        let c_ag0 = arena.mk_const0(C_AGREES_AT_0);
        let t1 = arena.mk_app(c_sep, c_frag);
        let concl = arena.mk_app(t1, c_ag0);
        return hash_thm_concl(&arena, concl);
    }

    let mut frag_bytes = Vec::with_capacity(spec.fragment_id.len() + spec.domain_name.len() + 16);
    frag_bytes.extend_from_slice(b"SEP-FRAG-V1:");
    frag_bytes.extend_from_slice(spec.fragment_id.as_bytes());
    frag_bytes.push(b':');
    frag_bytes.extend_from_slice(spec.domain_name.as_bytes());
    frag_bytes.extend_from_slice(&(spec.domain_size as u32).to_le_bytes());

    let mut probe_bytes = Vec::with_capacity(spec.probes.len() * 4 + 4);
    probe_bytes.extend_from_slice(&(spec.probes.len() as u32).to_le_bytes());
    for &p in &spec.probes {
        probe_bytes.extend_from_slice(&p.to_le_bytes());
    }

    let t_frag = arena.intern_term(TermKind::BytesLit(frag_bytes));
    let t_probes = arena.intern_term(TermKind::BytesLit(probe_bytes));
    let t1 = arena.mk_app(c_sep, t_frag);
    let concl = arena.mk_app(t1, t_probes);
    hash_thm_concl(&arena, concl)
}

fn dedup_tables(raw: Vec<Vec<u32>>) -> Vec<Vec<u32>> {
    let set: BTreeSet<Vec<u32>> = raw.into_iter().collect();
    set.into_iter().collect()
}

/// Truth tables for `f(x) = c` on `D = 0..16`.
pub fn fragment_const_mod16() -> Vec<Vec<u32>> {
    (0..16u32).map(|c| vec![c; 16]).collect()
}

/// Truth tables for linear polynomials `f(x) = (a*x + b) mod 16` on `D = 0..16`.
pub fn fragment_linear_poly_mod16() -> Vec<Vec<u32>> {
    let mut raw = Vec::with_capacity(256);
    for a in 0..16u32 {
        for b in 0..16u32 {
            let tbl = (0..16u32)
                .map(|x| a.wrapping_mul(x).wrapping_add(b) & 0xf)
                .collect();
            raw.push(tbl);
        }
    }
    dedup_tables(raw)
}

/// Truth tables for all quadratic polynomials `f(x) = (c0 + c1*x + c2*x*(x-1)) mod 16` on `D = 0..16`.
pub fn fragment_quad_poly_mod16() -> Vec<Vec<u32>> {
    let mut raw = Vec::with_capacity(16 * 16 * 8);
    for c0 in 0..16u32 {
        for c1 in 0..16u32 {
            for c2 in 0..8u32 {
                let tbl = (0..16u32)
                    .map(|x| {
                        let f2 = x.wrapping_mul(x.wrapping_sub(1));
                        c0.wrapping_add(c1.wrapping_mul(x))
                            .wrapping_add(c2.wrapping_mul(f2))
                            & 0xf
                    })
                    .collect();
                raw.push(tbl);
            }
        }
    }
    dedup_tables(raw)
}

/// Truth tables for ALL polynomial functions modulo 8 on `D = 0..8`.
/// Since `v_2(4!) = 3`, degree-3 Newton falling basis spans all 1,024 polynomial functions mod 8,
/// and the provably minimum separating set has size 4 (`[0, 1, 2, 3]`).
pub fn fragment_all_poly_mod8() -> Vec<Vec<u32>> {
    let mut raw = Vec::with_capacity(8 * 8 * 4 * 4);
    for c0 in 0..8u32 {
        for c1 in 0..8u32 {
            for c2 in 0..4u32 {
                for c3 in 0..4u32 {
                    let tbl = (0..8u32)
                        .map(|x| {
                            let f2 = x.wrapping_mul(x.wrapping_sub(1));
                            let f3 = f2.wrapping_mul(x.wrapping_sub(2));
                            c0.wrapping_add(c1.wrapping_mul(x))
                                .wrapping_add(c2.wrapping_mul(f2))
                                .wrapping_add(c3.wrapping_mul(f3))
                                & 0x7
                        })
                        .collect();
                    raw.push(tbl);
                }
            }
        }
    }
    dedup_tables(raw)
}

/// Truth tables for 4-bit GF(2)-affine parity functions `p(x) = parity(m & x) ^ b` on `D = 0..16`.
/// Provably minimum separating set has size 5 (`[0, 1, 2, 4, 8]`, `1 + bitwidth`).
pub fn fragment_xor_affine_4bit() -> Vec<Vec<u32>> {
    let mut raw = Vec::with_capacity(32);
    for mask in 0..16u32 {
        for bias in 0..2u32 {
            let tbl = (0..16u32)
                .map(|x| ((mask & x).count_ones() & 1) ^ bias)
                .collect();
            raw.push(tbl);
        }
    }
    dedup_tables(raw)
}

/// Truth tables for 4-bit masked-AND XOR maps `f(x) = (x & m) ^ c` on `D = 0..16`.
/// Provably minimum separating set has size 2 (`[0, 15]`).
pub fn fragment_bitwise_mask_and_4bit() -> Vec<Vec<u32>> {
    let mut raw = Vec::with_capacity(256);
    for m in 0..16u32 {
        for c in 0..16u32 {
            let tbl = (0..16u32).map(|x| ((x & m) ^ c) & 0xf).collect();
            raw.push(tbl);
        }
    }
    dedup_tables(raw)
}

/// Truth tables for 4-bit masked-OR XOR maps `f(x) = (x | m) ^ c` on `D = 0..16`.
/// Provably minimum separating set has size 2 (`[0, 15]`).
pub fn fragment_bitwise_mask_or_4bit() -> Vec<Vec<u32>> {
    let mut raw = Vec::with_capacity(256);
    for m in 0..16u32 {
        for c in 0..16u32 {
            let tbl = (0..16u32).map(|x| ((x | m) ^ c) & 0xf).collect();
            raw.push(tbl);
        }
    }
    dedup_tables(raw)
}

/// Truth tables for 3-bit depth-1 unary `WASM_STEP` expressions `op(x, c)` and `op(c, x)`
/// over `{+, -, ^, &, |}` with `c in 0..8` on `D = 0..8`.
pub fn fragment_wasm_step_depth1_3bit() -> Vec<Vec<u32>> {
    const OPS: [SymbolicAluOp; 5] = [
        SymbolicAluOp::I32Add,
        SymbolicAluOp::I32Sub,
        SymbolicAluOp::I32Xor,
        SymbolicAluOp::I32And,
        SymbolicAluOp::I32Or,
    ];
    let mut raw = Vec::new();
    for c in 0..8u32 {
        raw.push(vec![c; 8]);
        for op in OPS {
            raw.push((0..8u32).map(|x| op.eval(x, c) & 0x7).collect());
            raw.push((0..8u32).map(|x| op.eval(c, x) & 0x7).collect());
        }
    }
    raw.push((0..8u32).collect());
    dedup_tables(raw)
}

/// Discovers minimal separating sets across all built-in small-domain bitwidth &
/// algebraic fragments, respecting `max_fragments`.
pub fn discover_small_domain_separating_sets(
    max_fragments: usize,
) -> Vec<SeparatingFragmentEvaluation> {
    type Builder = (&'static str, &'static str, usize, bool, fn() -> Vec<Vec<u32>>);
    const FRAGMENTS: [Builder; 8] = [
        (
            "const_u32_fragment",
            "u4(0..16)",
            16,
            true,
            fragment_const_mod16,
        ),
        (
            "linear_poly_mod16",
            "Z/16Z(0..16)",
            16,
            false,
            fragment_linear_poly_mod16,
        ),
        (
            "quad_poly_mod16",
            "Z/16Z(0..16)",
            16,
            false,
            fragment_quad_poly_mod16,
        ),
        (
            "poly_all_mod8",
            "Z/8Z(0..8)",
            8,
            false,
            fragment_all_poly_mod8,
        ),
        (
            "xor_affine_4bit",
            "GF(2)^4(0..16)",
            16,
            false,
            fragment_xor_affine_4bit,
        ),
        (
            "bitwise_mask_and_4bit",
            "u4(0..16)",
            16,
            false,
            fragment_bitwise_mask_and_4bit,
        ),
        (
            "bitwise_mask_or_4bit",
            "u4(0..16)",
            16,
            false,
            fragment_bitwise_mask_or_4bit,
        ),
        (
            "wasm_step_depth1_3bit",
            "u3(0..8)",
            8,
            false,
            fragment_wasm_step_depth1_3bit,
        ),
    ];

    let mut results = Vec::new();
    for (fragment_id, domain_name, domain_size, matches_core, build) in
        FRAGMENTS.into_iter().take(max_fragments)
    {
        let tables = build();
        let function_count = tables.len();
        if let Some((probes, checks, subset_falsifications)) =
            discover_minimal_separating_set(&tables, domain_size)
        {
            // Independently double-check strict minimality on every single probe.
            let minimal = (0..probes.len()).all(|drop_idx| {
                let mut sub = Vec::with_capacity(probes.len() - 1);
                sub.extend_from_slice(&probes[..drop_idx]);
                sub.extend_from_slice(&probes[drop_idx + 1..]);
                find_separating_collision(&tables, &sub).is_some()
            });
            results.push(SeparatingFragmentEvaluation {
                spec: SeparatingSetSpec {
                    fragment_id: fragment_id.to_owned(),
                    domain_name: domain_name.to_owned(),
                    domain_size,
                    function_count,
                    probes,
                    matches_core_const_u32_sep: matches_core,
                },
                candidates_tested: checks,
                subset_falsifications,
                minimal,
            });
        }
    }
    results
}
