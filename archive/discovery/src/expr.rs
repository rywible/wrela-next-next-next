//! Expression cost, canonicalization modulo alpha-equivalence and symmetry,
//! HOL-W theorem-hash reconstruction, and lossless AST parsing/formatting for
//! `WrappingI32Expr`.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use archive_provers::{expected_symbolic_rewrite_thm_hash, WrappingI32Expr};
use holw_core::hol::{HolArena, HolError};
use holw_core::holb::hash_thm_concl;
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::SymbolicAluOp;

/// All 13 binary `SymbolicAluOp`s (excluding unary `I32Eqz`).
pub const BINARY_ALU_OPS: [SymbolicAluOp; 13] = [
    SymbolicAluOp::I32Add,
    SymbolicAluOp::I32Sub,
    SymbolicAluOp::I32Mul,
    SymbolicAluOp::I32Xor,
    SymbolicAluOp::I32And,
    SymbolicAluOp::I32Or,
    SymbolicAluOp::I32Shl,
    SymbolicAluOp::I32ShrU,
    SymbolicAluOp::I32Eq,
    SymbolicAluOp::I32Ne,
    SymbolicAluOp::I32LtU,
    SymbolicAluOp::I32LeS,
    SymbolicAluOp::I32GeU,
];

/// Computes the AST depth of a `WrappingI32Expr` (leaves have depth 0).
pub fn expr_depth(expr: &WrappingI32Expr) -> usize {
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => 0,
        WrappingI32Expr::UnaryEqz(a) => 1 + expr_depth(a),
        WrappingI32Expr::BinOp { lhs, rhs, .. } => 1 + expr_depth(lhs).max(expr_depth(rhs)),
    }
}

/// Deterministic Wasm-aligned syntactic/execution cost of an expression.
/// Used to choose minimal-cost canonical normal forms within equivalence classes.
pub fn expr_cost(expr: &WrappingI32Expr) -> usize {
    match expr {
        WrappingI32Expr::Var(_) => 1,
        WrappingI32Expr::Const(0 | 1) => 1,
        WrappingI32Expr::Const(_) => 2,
        WrappingI32Expr::UnaryEqz(a) => 2 + expr_cost(a),
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            let op_w = match op {
                SymbolicAluOp::I32Add
                | SymbolicAluOp::I32Sub
                | SymbolicAluOp::I32And
                | SymbolicAluOp::I32Or
                | SymbolicAluOp::I32Xor => 2,
                SymbolicAluOp::I32Shl
                | SymbolicAluOp::I32ShrU
                | SymbolicAluOp::I32Eq
                | SymbolicAluOp::I32Ne
                | SymbolicAluOp::I32LtU
                | SymbolicAluOp::I32LeS
                | SymbolicAluOp::I32GeU
                | SymbolicAluOp::I32Eqz => 3,
                SymbolicAluOp::I32Mul => 4,
            };
            op_w + expr_cost(lhs) + expr_cost(rhs)
        }
    }
}

/// Compact syntactic description length of an expression.
pub fn expr_description_length(expr: &WrappingI32Expr) -> usize {
    match expr {
        WrappingI32Expr::Var(_) => 1,
        WrappingI32Expr::Const(0 | 1) => 1,
        WrappingI32Expr::Const(v) if *v <= 64 => 2,
        WrappingI32Expr::Const(_) => 3,
        WrappingI32Expr::UnaryEqz(a) => 1 + expr_description_length(a),
        WrappingI32Expr::BinOp { lhs, rhs, .. } => {
            1 + expr_description_length(lhs) + expr_description_length(rhs)
        }
    }
}

/// Returns a 14-bit bitmask of `SymbolicAluOp`s appearing in `expr`.
pub fn expr_op_mask(expr: &WrappingI32Expr) -> u16 {
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => 0,
        WrappingI32Expr::UnaryEqz(a) => (1u16 << SymbolicAluOp::I32Eqz.to_tag()) | expr_op_mask(a),
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            (1u16 << op.to_tag()) | expr_op_mask(lhs) | expr_op_mask(rhs)
        }
    }
}

/// Returns a bitmask of variable indices (`0..=7`) referenced by `expr`.
pub fn expr_arity_mask(expr: &WrappingI32Expr) -> u8 {
    match expr {
        WrappingI32Expr::Var(v) if *v < 8 => 1u8 << *v,
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => 0,
        WrappingI32Expr::UnaryEqz(a) => expr_arity_mask(a),
        WrappingI32Expr::BinOp { lhs, rhs, .. } => expr_arity_mask(lhs) | expr_arity_mask(rhs),
    }
}

fn alpha_rename_rec(
    expr: &WrappingI32Expr,
    map: &mut BTreeMap<u32, u32>,
    next_id: &mut u32,
) -> WrappingI32Expr {
    match expr {
        WrappingI32Expr::Var(v) => {
            let mapped = *map.entry(*v).or_insert_with(|| {
                let id = *next_id;
                *next_id += 1;
                id
            });
            WrappingI32Expr::Var(mapped)
        }
        WrappingI32Expr::Const(c) => WrappingI32Expr::Const(*c),
        WrappingI32Expr::UnaryEqz(a) => {
            WrappingI32Expr::i32_eqz(alpha_rename_rec(a, map, next_id))
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => WrappingI32Expr::bin(
            *op,
            alpha_rename_rec(lhs, map, next_id),
            alpha_rename_rec(rhs, map, next_id),
        ),
    }
}

/// Normalizes a pair of expressions modulo alpha-renaming by traversing `lhs`
/// then `rhs` left-to-right and assigning canonical binders `0, 1, ..., k-1`.
pub fn alpha_normalize_pair(
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
) -> (WrappingI32Expr, WrappingI32Expr, Vec<u32>) {
    let mut map = BTreeMap::new();
    let mut next_id = 0u32;
    let nl = alpha_rename_rec(lhs, &mut map, &mut next_id);
    let nr = alpha_rename_rec(rhs, &mut map, &mut next_id);
    let binders = (0..next_id).collect();
    (nl, nr, binders)
}

/// Canonicalized equality `lhs = rhs` modulo alpha-equivalence and symmetry.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CanonicalEquation {
    pub lhs: WrappingI32Expr,
    pub rhs: WrappingI32Expr,
    pub binders: Vec<u32>,
}

fn cmp_orientation(
    a: &(WrappingI32Expr, WrappingI32Expr, Vec<u32>),
    b: &(WrappingI32Expr, WrappingI32Expr, Vec<u32>),
) -> Ordering {
    // Prefer the simpler / cheaper expression on RHS so equations orient naturally
    // as simplifications `complex_lhs = simple_rhs`. Tie-break totally on AST order.
    let key = |p: &(WrappingI32Expr, WrappingI32Expr, Vec<u32>)| {
        (
            expr_cost(&p.1),
            p.1.node_count(),
            expr_cost(&p.0),
            p.0.node_count(),
        )
    };
    key(a)
        .cmp(&key(b))
        .then_with(|| a.1.cmp(&b.1))
        .then_with(|| a.0.cmp(&b.0))
        .then_with(|| a.2.cmp(&b.2))
}

impl CanonicalEquation {
    /// Canonicalizes `(lhs, rhs)` modulo both alpha-renaming and symmetry (`a = b` vs `b = a`).
    pub fn from_pair(lhs: &WrappingI32Expr, rhs: &WrappingI32Expr) -> Self {
        let fwd = alpha_normalize_pair(lhs, rhs);
        let rev = alpha_normalize_pair(rhs, lhs);
        let (cl, cr, binders) = if cmp_orientation(&fwd, &rev) != Ordering::Greater {
            fwd
        } else {
            rev
        };
        Self {
            lhs: cl,
            rhs: cr,
            binders,
        }
    }

    /// Returns `true` if this equation is a reflexive tautology `e = e`.
    pub fn is_reflexive(&self) -> bool {
        self.lhs == self.rhs
    }

    /// Combined description length of the equation.
    pub fn description_length(&self) -> usize {
        expr_description_length(&self.lhs) + expr_description_length(&self.rhs)
    }

    /// Combined operator bitmask of both sides.
    pub fn op_mask(&self) -> u16 {
        expr_op_mask(&self.lhs) | expr_op_mask(&self.rhs)
    }

    /// Canonical closed-lambda HOL-W theorem hash:
    /// `hash_thm_concl((\v0... lhs) = (\v0... rhs))`.
    pub fn canonical_thm_hash(&self) -> Result<Hash, HolError> {
        expected_symbolic_rewrite_thm_hash(&self.lhs, &self.rhs, &self.binders)
    }

    /// All equivalent HOL-W conclusion hashes to check against `Core::kernel().get_thm`
    /// for subsumption: forward & reversed closed-lambda equalities, binder permutations
    /// for 2-variable identities, and unabstracted open-`FVar` equalities (e.g. `AluIdentity`).
    pub fn subsumption_thm_hashes(&self) -> Result<Vec<Hash>, HolError> {
        let mut out = Vec::with_capacity(6);
        let fwd = expected_symbolic_rewrite_thm_hash(&self.lhs, &self.rhs, &self.binders)?;
        out.push(fwd);
        let rev = expected_symbolic_rewrite_thm_hash(&self.rhs, &self.lhs, &self.binders)?;
        if !out.contains(&rev) {
            out.push(rev);
        }

        // For 2-variable identities, also check swapped binder order `[1, 0]`.
        if self.binders.as_slice() == [0, 1] {
            let swapped = [1, 0];
            for (l, r) in [(&self.lhs, &self.rhs), (&self.rhs, &self.lhs)] {
                let h = expected_symbolic_rewrite_thm_hash(l, r, &swapped)?;
                if !out.contains(&h) {
                    out.push(h);
                }
            }
        }

        // Also check open-FVar equality (without outer lambda abstraction), matching
        // directly admitted `AluIdentity` / `AluStepEval` theorems.
        for (l, r) in [(&self.lhs, &self.rhs), (&self.rhs, &self.lhs)] {
            let mut arena = HolArena::new();
            let tl = l.to_hol_term(&mut arena)?;
            let tr = r.to_hol_term(&mut arena)?;
            let tu32 = arena.ty_u32();
            let concl = arena.mk_eq_typed(tu32, tl, tr);
            let h = hash_thm_concl(&arena, concl)?;
            if !out.contains(&h) {
                out.push(h);
            }
        }

        Ok(out)
    }
}

/// Parses a `WrappingI32Expr` formatted by `Display` (e.g. `((x + 0) * 1)`, `eqz((x ^ x1))`).
pub fn parse_wrapping_expr(input: &str) -> Result<WrappingI32Expr, String> {
    let mut p = ExprParser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    let expr = p.parse_expr()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!(
            "trailing characters in expression at byte {}: `{}`",
            p.pos,
            &input[p.pos..]
        ));
    }
    Ok(expr)
}

struct ExprParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> ExprParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn starts_with(&self, s: &str) -> bool {
        self.bytes[self.pos..].starts_with(s.as_bytes())
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        self.skip_ws();
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            Some(b) => Err(format!(
                "expected '{}' at byte {}, found '{}'",
                expected as char, self.pos, b as char
            )),
            None => Err(format!(
                "unexpected EOF waiting for '{}'",
                expected as char
            )),
        }
    }

    fn parse_expr(&mut self) -> Result<WrappingI32Expr, String> {
        self.skip_ws();
        if self.starts_with("eqz(") {
            self.pos += 4;
            let inner = self.parse_expr()?;
            self.expect_byte(b')')?;
            return Ok(WrappingI32Expr::i32_eqz(inner));
        }
        match self.peek() {
            Some(b'(') => {
                self.pos += 1;
                let lhs = self.parse_expr()?;
                let op = self.parse_binop()?;
                let rhs = self.parse_expr()?;
                self.expect_byte(b')')?;
                Ok(WrappingI32Expr::bin(op, lhs, rhs))
            }
            Some(b'x') => {
                self.pos += 1;
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos == start {
                    Ok(WrappingI32Expr::Var(0))
                } else {
                    let s = std::str::from_utf8(&self.bytes[start..self.pos])
                        .map_err(|_| "invalid utf8 var index".to_owned())?;
                    let idx: u32 = s
                        .parse()
                        .map_err(|_| format!("invalid variable index `x{s}`"))?;
                    Ok(WrappingI32Expr::Var(idx))
                }
            }
            Some(b) if b.is_ascii_digit() => {
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                let s = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid utf8 literal".to_owned())?;
                let val: u32 = s
                    .parse()
                    .map_err(|_| format!("invalid u32 literal `{s}`"))?;
                Ok(WrappingI32Expr::Const(val))
            }
            Some(b) => Err(format!(
                "unexpected token '{}' at byte {}",
                b as char, self.pos
            )),
            None => Err("unexpected EOF while parsing expression".to_owned()),
        }
    }

    fn parse_binop(&mut self) -> Result<SymbolicAluOp, String> {
        self.skip_ws();
        // Match longest tokens first so `<=s`, `>=u`, `>>u`, `<<`, `==`, `!=`, `<u` are unambiguous.
        const TOKENS: [(&str, SymbolicAluOp); 13] = [
            (">>u", SymbolicAluOp::I32ShrU),
            ("<=s", SymbolicAluOp::I32LeS),
            (">=u", SymbolicAluOp::I32GeU),
            ("<<", SymbolicAluOp::I32Shl),
            ("==", SymbolicAluOp::I32Eq),
            ("!=", SymbolicAluOp::I32Ne),
            ("<u", SymbolicAluOp::I32LtU),
            ("+", SymbolicAluOp::I32Add),
            ("-", SymbolicAluOp::I32Sub),
            ("*", SymbolicAluOp::I32Mul),
            ("^", SymbolicAluOp::I32Xor),
            ("&", SymbolicAluOp::I32And),
            ("|", SymbolicAluOp::I32Or),
        ];
        for (tok, op) in TOKENS {
            if self.starts_with(tok) {
                self.pos += tok.len();
                return Ok(op);
            }
        }
        Err(format!("unknown binary operator at byte {}", self.pos))
    }
}
