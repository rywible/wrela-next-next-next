use std::collections::{BTreeMap, BTreeSet};

use holw_core::sha256::Hash;
use holw_core::wasm_axioms::SymbolicAluOp;

use crate::egraph::OptExpr;

pub use wrela_lower::{
    expected_symbolic_rewrite_thm_hash, prove_extracted_rewrite, ArithDomain, ExprChild,
    ExtractedRewrite, ProverBudget, ProverOutcome, RewriteDirection, RewriteProofArtifact,
    RewriteRule, RewriteStep, WrappingI32Expr,
};

/// A previously admitted closed-lambda `WASM_STEP` equality lemma registered for reuse
/// via `ProofOp::RefThm` during proof-producing e-graph saturation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PriorLemmaSpec {
    pub thm_hash: Hash,
    pub lhs_pattern: WrappingI32Expr,
    pub rhs_pattern: WrappingI32Expr,
    pub binders: Vec<u32>,
}

/// Cost model for extracting minimal-instruction wrapping-i32 expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WrappingI32CostModel {
    pub var_cost: u64,
    pub const_cost: u64,
    pub cheap_alu_cost: u64,
    pub mul_cost: u64,
    pub eqz_cost: u64,
}

impl Default for WrappingI32CostModel {
    fn default() -> Self {
        Self {
            var_cost: 1,
            const_cost: 1,
            cheap_alu_cost: 2,
            mul_cost: 4,
            eqz_cost: 1,
        }
    }
}

impl WrappingI32CostModel {
    fn node_cost(&self, node: ConcreteNode) -> u64 {
        match node {
            ConcreteNode::Var(_) => self.var_cost,
            ConcreteNode::Const(_) => self.const_cost,
            ConcreteNode::UnaryEqz(_) => self.eqz_cost,
            ConcreteNode::BinOp(tag, _, _) => match SymbolicAluOp::from_tag(tag) {
                Some(SymbolicAluOp::I32Mul) => self.mul_cost,
                _ => self.cheap_alu_cost,
            },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ConcreteNode {
    Var(u32),
    Const(u32),
    BinOp(u8, u32, u32),
    UnaryEqz(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CanonNode {
    Var(u32),
    Const(u32),
    BinOp(u8, u32, u32),
    UnaryEqz(u32),
}

#[derive(Debug, Clone)]
enum ProofEdgeKind {
    Congruence,
    AluIdentityConstRhs {
        op: SymbolicAluOp,
        a_nid: u32,
        b_nid: u32,
        const_nid: u32,
    },
    AluIdentitySameOperands {
        op: SymbolicAluOp,
        a_nid: u32,
        b_nid: u32,
    },
    AluIdentityEqzForward,
    AluIdentityEqzBackward {
        b_nid: u32,
        zero_nid: u32,
    },
    AluConstFoldBin {
        op: SymbolicAluOp,
        a: u32,
        b: u32,
        a_nid: u32,
        ca_nid: u32,
        b_nid: u32,
        cb_nid: u32,
    },
    AluConstFoldEqz {
        a: u32,
        a_nid: u32,
        ca_nid: u32,
    },
    PriorLemma {
        lemma_idx: usize,
        lhs_inst_nid: u32,
    },
}

#[derive(Debug, Clone)]
struct DirectedProofEdge {
    orig_from: u32,
    orig_to: u32,
    kind: ProofEdgeKind,
    #[allow(dead_code)]
    timestamp: u64,
}

#[derive(Debug, Clone)]
struct PendingAction {
    from_nid: u32,
    rhs: PendingRhs,
    kind: PendingKind,
}

#[derive(Debug, Clone)]
enum PendingRhs {
    Existing(u32),
    Const(u32),
    EqZero(u32),
    UnaryEqz(u32),
    Expr(WrappingI32Expr, BTreeMap<u32, u32>),
}

#[derive(Debug, Clone)]
enum PendingKind {
    AluIdentityConstRhs {
        op: SymbolicAluOp,
        a_nid: u32,
        b_nid: u32,
        const_nid: u32,
    },
    AluIdentitySameOperands {
        op: SymbolicAluOp,
        a_nid: u32,
        b_nid: u32,
    },
    AluIdentityEqzForward,
    AluIdentityEqzBackward {
        b_nid: u32,
        zero_nid: u32,
    },
    AluConstFoldBin {
        op: SymbolicAluOp,
        a: u32,
        b: u32,
        a_nid: u32,
        ca_nid: u32,
        b_nid: u32,
        cb_nid: u32,
    },
    AluConstFoldEqz {
        a: u32,
        a_nid: u32,
        ca_nid: u32,
    },
    PriorLemma {
        lemma_idx: usize,
        lhs_pattern: WrappingI32Expr,
        subst: BTreeMap<u32, u32>,
    },
}

/// Proof-producing e-graph specialized to exact wrapping-`i32` (`WASM_STEP`) arithmetic.
///
/// Tracks a timestamped Flatt-style congruence/rewrite proof forest so extraction yields
/// both the minimum-cost `WrappingI32Expr` and an explicit step-by-step `ExtractedRewrite`
/// verifiable by `archive_provers::prove_extracted_rewrite`.
#[derive(Debug, Clone, Default)]
pub struct WrappingI32EGraph {
    nodes: Vec<ConcreteNode>,
    concrete_intern: BTreeMap<ConcreteNode, u32>,
    uf_parent: Vec<u32>,
    classes: BTreeMap<u32, BTreeSet<u32>>,
    hashcons: BTreeMap<CanonNode, u32>,
    proof_parent: Vec<Option<(u32, DirectedProofEdge)>>,
    next_ts: u64,
    lemmas: Vec<PriorLemmaSpec>,
}

impl WrappingI32EGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_prior_lemmas(lemmas: Vec<PriorLemmaSpec>) -> Self {
        Self {
            lemmas,
            ..Self::default()
        }
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn eclass_count(&self) -> usize {
        self.classes.len()
    }

    fn find(&self, mut id: u32) -> u32 {
        while self.uf_parent[id as usize] != id {
            id = self.uf_parent[id as usize];
        }
        id
    }

    fn find_mut(&mut self, id: u32) -> u32 {
        let root = self.find(id);
        let mut cur = id;
        while self.uf_parent[cur as usize] != root {
            let next = self.uf_parent[cur as usize];
            self.uf_parent[cur as usize] = root;
            cur = next;
        }
        root
    }

    fn canonicalize(&self, node: ConcreteNode) -> CanonNode {
        match node {
            ConcreteNode::Var(v) => CanonNode::Var(v),
            ConcreteNode::Const(c) => CanonNode::Const(c),
            ConcreteNode::BinOp(tag, l, r) => CanonNode::BinOp(tag, self.find(l), self.find(r)),
            ConcreteNode::UnaryEqz(a) => CanonNode::UnaryEqz(self.find(a)),
        }
    }

    fn make_proof_root(&mut self, node: u32) {
        let mut chain: Vec<(u32, u32, DirectedProofEdge)> = Vec::new();
        let mut cur = node;
        while let Some((par, edge)) = self.proof_parent[cur as usize].clone() {
            chain.push((cur, par, edge));
            cur = par;
        }
        self.proof_parent[node as usize] = None;
        for (child, par, edge) in chain {
            self.proof_parent[par as usize] = Some((child, edge));
        }
    }

    fn union_with_edge(&mut self, from_nid: u32, to_nid: u32, kind: ProofEdgeKind) -> bool {
        let ra = self.find_mut(from_nid);
        let rb = self.find_mut(to_nid);
        if ra == rb {
            return false;
        }
        let ts = self.next_ts;
        self.next_ts += 1;
        let edge = DirectedProofEdge {
            orig_from: from_nid,
            orig_to: to_nid,
            kind,
            timestamp: ts,
        };
        self.make_proof_root(from_nid);
        self.proof_parent[from_nid as usize] = Some((to_nid, edge));

        let (keep, drop_id) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.uf_parent[drop_id as usize] = keep;
        if let Some(dropped) = self.classes.remove(&drop_id) {
            self.classes
                .get_mut(&keep)
                .expect("canonical eclass exists")
                .extend(dropped);
        }
        true
    }

    fn add_concrete(&mut self, cnode: ConcreteNode) -> u32 {
        if let Some(&existing) = self.concrete_intern.get(&cnode) {
            return existing;
        }
        let nid = self.nodes.len() as u32;
        self.nodes.push(cnode);
        self.concrete_intern.insert(cnode, nid);
        self.uf_parent.push(nid);
        let mut set = BTreeSet::new();
        set.insert(nid);
        self.classes.insert(nid, set);
        self.proof_parent.push(None);

        let canon = self.canonicalize(cnode);
        if let Some(&rep_nid) = self.hashcons.get(&canon) {
            let _ = self.union_with_edge(nid, rep_nid, ProofEdgeKind::Congruence);
        } else {
            self.hashcons.insert(canon, nid);
        }
        nid
    }

    pub fn add_expr(&mut self, expr: &WrappingI32Expr) -> Result<u32, String> {
        match expr {
            WrappingI32Expr::Var(v) => Ok(self.add_concrete(ConcreteNode::Var(*v))),
            WrappingI32Expr::Const(c) => Ok(self.add_concrete(ConcreteNode::Const(*c))),
            WrappingI32Expr::BinOp { op, lhs, rhs } => {
                if *op == SymbolicAluOp::I32Eqz {
                    return Err("I32Eqz must use UnaryEqz".to_owned());
                }
                let l = self.add_expr(lhs)?;
                let r = self.add_expr(rhs)?;
                Ok(self.add_concrete(ConcreteNode::BinOp(op.to_tag(), l, r)))
            }
            WrappingI32Expr::UnaryEqz(a) => {
                let ca = self.add_expr(a)?;
                Ok(self.add_concrete(ConcreteNode::UnaryEqz(ca)))
            }
        }
    }

    fn instantiate_pattern(&mut self, pat: &WrappingI32Expr, subst: &BTreeMap<u32, u32>) -> u32 {
        match pat {
            WrappingI32Expr::Var(v) => subst
                .get(v)
                .copied()
                .unwrap_or_else(|| self.add_concrete(ConcreteNode::Const(0))),
            WrappingI32Expr::Const(c) => self.add_concrete(ConcreteNode::Const(*c)),
            WrappingI32Expr::BinOp { op, lhs, rhs } => {
                let l = self.instantiate_pattern(lhs, subst);
                let r = self.instantiate_pattern(rhs, subst);
                self.add_concrete(ConcreteNode::BinOp(op.to_tag(), l, r))
            }
            WrappingI32Expr::UnaryEqz(a) => {
                let ca = self.instantiate_pattern(a, subst);
                self.add_concrete(ConcreteNode::UnaryEqz(ca))
            }
        }
    }

    fn node_to_expr(&self, nid: u32) -> WrappingI32Expr {
        match self.nodes[nid as usize] {
            ConcreteNode::Var(v) => WrappingI32Expr::Var(v),
            ConcreteNode::Const(c) => WrappingI32Expr::Const(c),
            ConcreteNode::BinOp(tag, l, r) => WrappingI32Expr::BinOp {
                op: SymbolicAluOp::from_tag(tag).expect("valid SymbolicAluOp tag"),
                lhs: Box::new(self.node_to_expr(l)),
                rhs: Box::new(self.node_to_expr(r)),
            },
            ConcreteNode::UnaryEqz(a) => WrappingI32Expr::UnaryEqz(Box::new(self.node_to_expr(a))),
        }
    }

    fn rebuild(&mut self) {
        loop {
            let mut new_hashcons: BTreeMap<CanonNode, u32> = BTreeMap::new();
            let mut merges: Vec<(u32, u32)> = Vec::new();
            for nid in 0..(self.nodes.len() as u32) {
                let canon = self.canonicalize(self.nodes[nid as usize]);
                if let Some(&prev) = new_hashcons.get(&canon) {
                    if self.find(prev) != self.find(nid) {
                        merges.push((nid, prev));
                    }
                } else {
                    new_hashcons.insert(canon, nid);
                }
            }
            self.hashcons = new_hashcons;
            if merges.is_empty() {
                break;
            }
            let mut any = false;
            for (a, b) in merges {
                if self.union_with_edge(a, b, ProofEdgeKind::Congruence) {
                    any = true;
                }
            }
            if !any {
                break;
            }
        }
    }

    fn const_node_in_class(&self, nid: u32) -> Option<(u32, u32)> {
        let root = self.find(nid);
        let cls = self.classes.get(&root)?;
        for &member in cls {
            if let ConcreteNode::Const(v) = self.nodes[member as usize] {
                return Some((member, v));
            }
        }
        None
    }

    fn specific_const_in_class(&self, nid: u32, target: u32) -> Option<u32> {
        let root = self.find(nid);
        let cls = self.classes.get(&root)?;
        cls.iter()
            .find(|&&member| self.nodes[member as usize] == ConcreteNode::Const(target))
            .copied()
    }

    fn match_pattern_in_egraph(
        &self,
        pat: &WrappingI32Expr,
        nid: u32,
        env: &mut BTreeMap<u32, u32>,
    ) -> bool {
        match pat {
            WrappingI32Expr::Var(v) => match env.get(v) {
                Some(&prev_nid) => self.find(prev_nid) == self.find(nid),
                None => {
                    env.insert(*v, nid);
                    true
                }
            },
            WrappingI32Expr::Const(c) => self.specific_const_in_class(nid, *c).is_some(),
            WrappingI32Expr::BinOp { op, lhs, rhs } => {
                let root = self.find(nid);
                let Some(cls) = self.classes.get(&root) else {
                    return false;
                };
                let tag = op.to_tag();
                for &member in cls {
                    if let ConcreteNode::BinOp(mtag, ml, mr) = self.nodes[member as usize] {
                        if mtag == tag {
                            let saved = env.clone();
                            if self.match_pattern_in_egraph(lhs, ml, env)
                                && self.match_pattern_in_egraph(rhs, mr, env)
                            {
                                return true;
                            }
                            *env = saved;
                        }
                    }
                }
                false
            }
            WrappingI32Expr::UnaryEqz(a) => {
                let root = self.find(nid);
                let Some(cls) = self.classes.get(&root) else {
                    return false;
                };
                for &member in cls {
                    if let ConcreteNode::UnaryEqz(ma) = self.nodes[member as usize] {
                        let saved = env.clone();
                        if self.match_pattern_in_egraph(a, ma, env) {
                            return true;
                        }
                        *env = saved;
                    }
                }
                false
            }
        }
    }

    fn collect_actions(&self) -> Vec<PendingAction> {
        let mut actions = Vec::new();
        for nid in 0..(self.nodes.len() as u32) {
            // 1. Registered PriorLemma rules (matched first so they can compress proofs!)
            for (lemma_idx, lemma) in self.lemmas.iter().enumerate() {
                let mut env = BTreeMap::new();
                if self.match_pattern_in_egraph(&lemma.lhs_pattern, nid, &mut env) {
                    actions.push(PendingAction {
                        from_nid: nid,
                        rhs: PendingRhs::Expr(lemma.rhs_pattern.clone(), env.clone()),
                        kind: PendingKind::PriorLemma {
                            lemma_idx,
                            lhs_pattern: lemma.lhs_pattern.clone(),
                            subst: env,
                        },
                    });
                }
            }

            // 2. Foundational WasmAxiomKind::AluIdentity + AluStepEval rules
            match self.nodes[nid as usize] {
                ConcreteNode::Var(_) | ConcreteNode::Const(_) => {}
                ConcreteNode::UnaryEqz(a_nid) => {
                    // Forward AluIdentity(I32Eqz): eqz(a) => (a == 0)
                    actions.push(PendingAction {
                        from_nid: nid,
                        rhs: PendingRhs::EqZero(a_nid),
                        kind: PendingKind::AluIdentityEqzForward,
                    });
                    // Const fold: eqz(Const(va)) => Const(eqz(va))
                    if let Some((ca_nid, va)) = self.const_node_in_class(a_nid) {
                        let res = SymbolicAluOp::I32Eqz.eval(va, 0);
                        actions.push(PendingAction {
                            from_nid: nid,
                            rhs: PendingRhs::Const(res),
                            kind: PendingKind::AluConstFoldEqz {
                                a: va,
                                a_nid,
                                ca_nid,
                            },
                        });
                    }
                }
                ConcreteNode::BinOp(tag, a_nid, b_nid) => {
                    let op = SymbolicAluOp::from_tag(tag).expect("valid SymbolicAluOp tag");
                    match op {
                        SymbolicAluOp::I32Add
                        | SymbolicAluOp::I32Shl
                        | SymbolicAluOp::I32ShrU => {
                            if let Some(const_nid) = self.specific_const_in_class(b_nid, 0) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::Existing(a_nid),
                                    kind: PendingKind::AluIdentityConstRhs {
                                        op,
                                        a_nid,
                                        b_nid,
                                        const_nid,
                                    },
                                });
                            }
                        }
                        SymbolicAluOp::I32Mul => {
                            if let Some(const_nid) = self.specific_const_in_class(b_nid, 1) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::Existing(a_nid),
                                    kind: PendingKind::AluIdentityConstRhs {
                                        op,
                                        a_nid,
                                        b_nid,
                                        const_nid,
                                    },
                                });
                            }
                        }
                        SymbolicAluOp::I32Sub | SymbolicAluOp::I32Xor => {
                            if self.find(a_nid) == self.find(b_nid) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::Const(0),
                                    kind: PendingKind::AluIdentitySameOperands { op, a_nid, b_nid },
                                });
                            }
                        }
                        SymbolicAluOp::I32And | SymbolicAluOp::I32Or => {
                            if self.find(a_nid) == self.find(b_nid) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::Existing(a_nid),
                                    kind: PendingKind::AluIdentitySameOperands { op, a_nid, b_nid },
                                });
                            }
                        }
                        SymbolicAluOp::I32Eq => {
                            if self.find(a_nid) == self.find(b_nid) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::Const(1),
                                    kind: PendingKind::AluIdentitySameOperands { op, a_nid, b_nid },
                                });
                            }
                            // Backward AluIdentity(I32Eqz): (a == 0) => eqz(a)
                            if let Some(zero_nid) = self.specific_const_in_class(b_nid, 0) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::UnaryEqz(a_nid),
                                    kind: PendingKind::AluIdentityEqzBackward { b_nid, zero_nid },
                                });
                            }
                        }
                        SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => {
                            if self.find(a_nid) == self.find(b_nid) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::Const(1),
                                    kind: PendingKind::AluIdentitySameOperands { op, a_nid, b_nid },
                                });
                            }
                        }
                        SymbolicAluOp::I32Ne | SymbolicAluOp::I32LtU => {
                            if self.find(a_nid) == self.find(b_nid) {
                                actions.push(PendingAction {
                                    from_nid: nid,
                                    rhs: PendingRhs::Const(0),
                                    kind: PendingKind::AluIdentitySameOperands { op, a_nid, b_nid },
                                });
                            }
                        }
                        SymbolicAluOp::I32Eqz => {}
                    }

                    // Exact constant folding via AluStepEval
                    if let (Some((ca_nid, va)), Some((cb_nid, vb))) = (
                        self.const_node_in_class(a_nid),
                        self.const_node_in_class(b_nid),
                    ) {
                        let res = op.eval(va, vb);
                        actions.push(PendingAction {
                            from_nid: nid,
                            rhs: PendingRhs::Const(res),
                            kind: PendingKind::AluConstFoldBin {
                                op,
                                a: va,
                                b: vb,
                                a_nid,
                                ca_nid,
                                b_nid,
                                cb_nid,
                            },
                        });
                    }
                }
            }
        }
        actions
    }

    pub fn saturate(&mut self, max_iters: usize, max_nodes: usize) -> usize {
        let mut total_unions = 0usize;
        for _ in 0..max_iters {
            let before_nodes = self.nodes.len();
            let actions = self.collect_actions();
            let mut unions = 0usize;

            for act in actions {
                if self.nodes.len() >= max_nodes {
                    break;
                }
                // Instantiate RHS and edge metadata before checking union so timestamp ordering holds.
                let (to_nid, edge_kind) = match (act.rhs, act.kind) {
                    (
                        PendingRhs::Existing(target),
                        PendingKind::AluIdentityConstRhs {
                            op,
                            a_nid,
                            b_nid,
                            const_nid,
                        },
                    ) => (
                        target,
                        ProofEdgeKind::AluIdentityConstRhs {
                            op,
                            a_nid,
                            b_nid,
                            const_nid,
                        },
                    ),
                    (
                        PendingRhs::Existing(target),
                        PendingKind::AluIdentitySameOperands { op, a_nid, b_nid },
                    ) => (
                        target,
                        ProofEdgeKind::AluIdentitySameOperands { op, a_nid, b_nid },
                    ),
                    (
                        PendingRhs::Const(c),
                        PendingKind::AluIdentitySameOperands { op, a_nid, b_nid },
                    ) => (
                        self.add_concrete(ConcreteNode::Const(c)),
                        ProofEdgeKind::AluIdentitySameOperands { op, a_nid, b_nid },
                    ),
                    (PendingRhs::EqZero(a_nid), PendingKind::AluIdentityEqzForward) => {
                        let z = self.add_concrete(ConcreteNode::Const(0));
                        let eq = self.add_concrete(ConcreteNode::BinOp(
                            SymbolicAluOp::I32Eq.to_tag(),
                            a_nid,
                            z,
                        ));
                        (eq, ProofEdgeKind::AluIdentityEqzForward)
                    }
                    (
                        PendingRhs::UnaryEqz(a_nid),
                        PendingKind::AluIdentityEqzBackward { b_nid, zero_nid },
                    ) => (
                        self.add_concrete(ConcreteNode::UnaryEqz(a_nid)),
                        ProofEdgeKind::AluIdentityEqzBackward { b_nid, zero_nid },
                    ),
                    (
                        PendingRhs::Const(res),
                        PendingKind::AluConstFoldBin {
                            op,
                            a,
                            b,
                            a_nid,
                            ca_nid,
                            b_nid,
                            cb_nid,
                        },
                    ) => (
                        self.add_concrete(ConcreteNode::Const(res)),
                        ProofEdgeKind::AluConstFoldBin {
                            op,
                            a,
                            b,
                            a_nid,
                            ca_nid,
                            b_nid,
                            cb_nid,
                        },
                    ),
                    (
                        PendingRhs::Const(res),
                        PendingKind::AluConstFoldEqz { a, a_nid, ca_nid },
                    ) => (
                        self.add_concrete(ConcreteNode::Const(res)),
                        ProofEdgeKind::AluConstFoldEqz { a, a_nid, ca_nid },
                    ),
                    (
                        PendingRhs::Expr(rhs_pat, rhs_subst),
                        PendingKind::PriorLemma {
                            lemma_idx,
                            lhs_pattern,
                            subst,
                        },
                    ) => {
                        // Instantiate lhs_pattern first so its Congruence edges precede this union timestamp!
                        let lhs_inst_nid = self.instantiate_pattern(&lhs_pattern, &subst);
                        let rhs_inst_nid = self.instantiate_pattern(&rhs_pat, &rhs_subst);
                        (
                            rhs_inst_nid,
                            ProofEdgeKind::PriorLemma {
                                lemma_idx,
                                lhs_inst_nid,
                            },
                        )
                    }
                    _ => continue,
                };

                if self.union_with_edge(act.from_nid, to_nid, edge_kind) {
                    unions += 1;
                    total_unions += 1;
                }
            }
            self.rebuild();
            if unions == 0 && self.nodes.len() == before_nodes {
                break;
            }
        }
        total_unions
    }

    fn extract_best_node(
        &mut self,
        root_nid: u32,
        cost_model: &WrappingI32CostModel,
    ) -> Result<(u64, u32), String> {
        let root_class = self.find(root_nid);
        let mut best: BTreeMap<u32, (u64, u32)> = BTreeMap::new();
        let max_rounds = self.classes.len().saturating_mul(4).max(8);

        for _ in 0..max_rounds {
            let mut changed = false;
            for (&cid, members) in &self.classes {
                for &nid in members {
                    let cnode = self.nodes[nid as usize];
                    let base = cost_model.node_cost(cnode);
                    let total_opt = match cnode {
                        ConcreteNode::Var(_) | ConcreteNode::Const(_) => Some(base),
                        ConcreteNode::UnaryEqz(a) => {
                            best.get(&self.find(a)).map(|&(ca, _)| base.saturating_add(ca))
                        }
                        ConcreteNode::BinOp(_, l, r) => best
                            .get(&self.find(l))
                            .zip(best.get(&self.find(r)))
                            .map(|(&(cl, _), &(cr, _))| {
                                base.saturating_add(cl).saturating_add(cr)
                            }),
                    };
                    let Some(total) = total_opt else {
                        continue;
                    };
                    let replace = match best.get(&cid) {
                        None => true,
                        Some(&(cur_cost, cur_nid)) => {
                            total < cur_cost
                                || (total == cur_cost
                                    && self.nodes[nid as usize] < self.nodes[cur_nid as usize])
                        }
                    };
                    if replace {
                        best.insert(cid, (total, nid));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let &(root_cost, _) = best
            .get(&root_class)
            .ok_or_else(|| format!("no extractable finite expression for e-class {root_class}"))?;
        let mut visiting = BTreeSet::new();
        let best_nid = self.rebuild_best_concrete(root_class, &best, &mut visiting)?;
        Ok((root_cost, best_nid))
    }

    fn rebuild_best_concrete(
        &mut self,
        cid: u32,
        best: &BTreeMap<u32, (u64, u32)>,
        visiting: &mut BTreeSet<u32>,
    ) -> Result<u32, String> {
        let root = self.find(cid);
        if !visiting.insert(root) {
            return Err(format!("cycle detected while extracting e-class {root}"));
        }
        let &(_, chosen_nid) = best
            .get(&root)
            .ok_or_else(|| format!("missing best node for e-class {root}"))?;
        let rebuilt = match self.nodes[chosen_nid as usize] {
            ConcreteNode::Var(_) | ConcreteNode::Const(_) => chosen_nid,
            ConcreteNode::UnaryEqz(a) => {
                let ra = self.rebuild_best_concrete(a, best, visiting)?;
                self.add_concrete(ConcreteNode::UnaryEqz(ra))
            }
            ConcreteNode::BinOp(tag, l, r) => {
                let rl = self.rebuild_best_concrete(l, best, visiting)?;
                let rr = self.rebuild_best_concrete(r, best, visiting)?;
                self.add_concrete(ConcreteNode::BinOp(tag, rl, rr))
            }
        };
        visiting.remove(&root);
        Ok(rebuilt)
    }

    fn find_tree_path(&self, start: u32, end: u32) -> Result<Vec<(u32, u32, DirectedProofEdge)>, String> {
        if start == end {
            return Ok(Vec::new());
        }
        // Walk start -> tree root
        let mut start_chain: Vec<(u32, u32, DirectedProofEdge)> = Vec::new();
        let mut start_pos: BTreeMap<u32, usize> = BTreeMap::new();
        let mut cur = start;
        start_pos.insert(cur, 0);
        while let Some((par, edge)) = &self.proof_parent[cur as usize] {
            start_chain.push((cur, *par, edge.clone()));
            cur = *par;
            start_pos.insert(cur, start_chain.len());
        }

        // Walk end -> first ancestor in start_pos (LCA)
        let mut end_chain: Vec<(u32, u32, DirectedProofEdge)> = Vec::new();
        let mut cur_end = end;
        let lca_idx = loop {
            if let Some(&idx) = start_pos.get(&cur_end) {
                break idx;
            }
            let Some((par, edge)) = &self.proof_parent[cur_end as usize] else {
                return Err(format!(
                    "nodes {start} and {end} are not connected in proof forest"
                ));
            };
            end_chain.push((cur_end, *par, edge.clone()));
            cur_end = *par;
        };

        let mut path = Vec::with_capacity(lca_idx + end_chain.len());
        path.extend(start_chain.into_iter().take(lca_idx));
        for (child, par, edge) in end_chain.into_iter().rev() {
            path.push((par, child, edge));
        }
        Ok(path)
    }

    fn explain_pair(
        &self,
        start_nid: u32,
        end_nid: u32,
        path: &mut Vec<ExprChild>,
        cur_root: &mut WrappingI32Expr,
        steps: &mut Vec<RewriteStep>,
    ) -> Result<(), String> {
        if start_nid == end_nid {
            return Ok(());
        }
        let hops = self.find_tree_path(start_nid, end_nid)?;
        for (u, v, edge) in hops {
            let forward = if u == edge.orig_from && v == edge.orig_to {
                true
            } else if u == edge.orig_to && v == edge.orig_from {
                false
            } else {
                return Err(format!(
                    "proof forest edge ({}, {}) does not match hop ({u}, {v})",
                    edge.orig_from, edge.orig_to
                ));
            };
            self.explain_hop(u, v, forward, &edge.kind, path, cur_root, steps)?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn explain_hop(
        &self,
        u: u32,
        v: u32,
        forward: bool,
        kind: &ProofEdgeKind,
        path: &mut Vec<ExprChild>,
        cur_root: &mut WrappingI32Expr,
        steps: &mut Vec<RewriteStep>,
    ) -> Result<(), String> {
        let emit_step = |path: &[ExprChild],
                         rule: RewriteRule,
                         new_sub: WrappingI32Expr,
                         cur_root: &mut WrappingI32Expr,
                         steps: &mut Vec<RewriteStep>|
         -> Result<(), String> {
            let next_root = cur_root.replace_at(path, &new_sub)?;
            if next_root != *cur_root {
                steps.push(RewriteStep {
                    path: path.to_vec(),
                    rule,
                    after: next_root.clone(),
                });
                *cur_root = next_root;
            }
            Ok(())
        };

        match kind {
            ProofEdgeKind::Congruence => match (self.nodes[u as usize], self.nodes[v as usize]) {
                (ConcreteNode::BinOp(t1, l1, r1), ConcreteNode::BinOp(t2, l2, r2)) if t1 == t2 => {
                    path.push(ExprChild::Lhs);
                    self.explain_pair(l1, l2, path, cur_root, steps)?;
                    path.pop();
                    path.push(ExprChild::Rhs);
                    self.explain_pair(r1, r2, path, cur_root, steps)?;
                    path.pop();
                    Ok(())
                }
                (ConcreteNode::UnaryEqz(a1), ConcreteNode::UnaryEqz(a2)) => {
                    path.push(ExprChild::UnaryArg);
                    self.explain_pair(a1, a2, path, cur_root, steps)?;
                    path.pop();
                    Ok(())
                }
                (a, b) if a == b => Ok(()),
                (a, b) => Err(format!("invalid Congruence hop between {a:?} and {b:?}")),
            },
            ProofEdgeKind::AluIdentityConstRhs {
                op,
                a_nid,
                b_nid,
                const_nid,
            } => {
                if forward {
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*b_nid, *const_nid, path, cur_root, steps)?;
                    path.pop();
                    emit_step(
                        path,
                        RewriteRule::AluIdentity {
                            op: *op,
                            direction: RewriteDirection::Forward,
                        },
                        self.node_to_expr(*a_nid),
                        cur_root,
                        steps,
                    )
                } else {
                    let expanded = WrappingI32Expr::bin(
                        *op,
                        self.node_to_expr(*a_nid),
                        self.node_to_expr(*const_nid),
                    );
                    emit_step(
                        path,
                        RewriteRule::AluIdentity {
                            op: *op,
                            direction: RewriteDirection::Backward,
                        },
                        expanded,
                        cur_root,
                        steps,
                    )?;
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*const_nid, *b_nid, path, cur_root, steps)?;
                    path.pop();
                    Ok(())
                }
            }
            ProofEdgeKind::AluIdentitySameOperands { op, a_nid, b_nid } => {
                if forward {
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*b_nid, *a_nid, path, cur_root, steps)?;
                    path.pop();
                    emit_step(
                        path,
                        RewriteRule::AluIdentity {
                            op: *op,
                            direction: RewriteDirection::Forward,
                        },
                        self.node_to_expr(v),
                        cur_root,
                        steps,
                    )
                } else {
                    let a_expr = self.node_to_expr(*a_nid);
                    let expanded = WrappingI32Expr::bin(*op, a_expr.clone(), a_expr);
                    emit_step(
                        path,
                        RewriteRule::AluIdentity {
                            op: *op,
                            direction: RewriteDirection::Backward,
                        },
                        expanded,
                        cur_root,
                        steps,
                    )?;
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*a_nid, *b_nid, path, cur_root, steps)?;
                    path.pop();
                    Ok(())
                }
            }
            ProofEdgeKind::AluIdentityEqzForward => {
                let dir = if forward {
                    RewriteDirection::Forward
                } else {
                    RewriteDirection::Backward
                };
                emit_step(
                    path,
                    RewriteRule::AluIdentity {
                        op: SymbolicAluOp::I32Eqz,
                        direction: dir,
                    },
                    self.node_to_expr(v),
                    cur_root,
                    steps,
                )
            }
            ProofEdgeKind::AluIdentityEqzBackward { b_nid, zero_nid } => {
                if forward {
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*b_nid, *zero_nid, path, cur_root, steps)?;
                    path.pop();
                    emit_step(
                        path,
                        RewriteRule::AluIdentity {
                            op: SymbolicAluOp::I32Eqz,
                            direction: RewriteDirection::Backward,
                        },
                        self.node_to_expr(v),
                        cur_root,
                        steps,
                    )
                } else {
                    let ConcreteNode::UnaryEqz(a_nid) = self.nodes[u as usize] else {
                        return Err("expected UnaryEqz on reverse AluIdentityEqzBackward".to_owned());
                    };
                    let eq_zero =
                        WrappingI32Expr::i32_eq(self.node_to_expr(a_nid), WrappingI32Expr::Const(0));
                    emit_step(
                        path,
                        RewriteRule::AluIdentity {
                            op: SymbolicAluOp::I32Eqz,
                            direction: RewriteDirection::Forward,
                        },
                        eq_zero,
                        cur_root,
                        steps,
                    )?;
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*zero_nid, *b_nid, path, cur_root, steps)?;
                    path.pop();
                    Ok(())
                }
            }
            ProofEdgeKind::AluConstFoldBin {
                op,
                a,
                b,
                a_nid,
                ca_nid,
                b_nid,
                cb_nid,
            } => {
                if forward {
                    path.push(ExprChild::Lhs);
                    self.explain_pair(*a_nid, *ca_nid, path, cur_root, steps)?;
                    path.pop();
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*b_nid, *cb_nid, path, cur_root, steps)?;
                    path.pop();
                    emit_step(
                        path,
                        RewriteRule::AluConstFold {
                            op: *op,
                            a: *a,
                            b: *b,
                            direction: RewriteDirection::Forward,
                        },
                        self.node_to_expr(v),
                        cur_root,
                        steps,
                    )
                } else {
                    let expanded = WrappingI32Expr::bin(
                        *op,
                        WrappingI32Expr::Const(*a),
                        WrappingI32Expr::Const(*b),
                    );
                    emit_step(
                        path,
                        RewriteRule::AluConstFold {
                            op: *op,
                            a: *a,
                            b: *b,
                            direction: RewriteDirection::Backward,
                        },
                        expanded,
                        cur_root,
                        steps,
                    )?;
                    path.push(ExprChild::Lhs);
                    self.explain_pair(*ca_nid, *a_nid, path, cur_root, steps)?;
                    path.pop();
                    path.push(ExprChild::Rhs);
                    self.explain_pair(*cb_nid, *b_nid, path, cur_root, steps)?;
                    path.pop();
                    Ok(())
                }
            }
            ProofEdgeKind::AluConstFoldEqz { a, a_nid, ca_nid } => {
                if forward {
                    path.push(ExprChild::UnaryArg);
                    self.explain_pair(*a_nid, *ca_nid, path, cur_root, steps)?;
                    path.pop();
                    emit_step(
                        path,
                        RewriteRule::AluConstFold {
                            op: SymbolicAluOp::I32Eqz,
                            a: *a,
                            b: 0,
                            direction: RewriteDirection::Forward,
                        },
                        self.node_to_expr(v),
                        cur_root,
                        steps,
                    )
                } else {
                    let expanded = WrappingI32Expr::i32_eqz(WrappingI32Expr::Const(*a));
                    emit_step(
                        path,
                        RewriteRule::AluConstFold {
                            op: SymbolicAluOp::I32Eqz,
                            a: *a,
                            b: 0,
                            direction: RewriteDirection::Backward,
                        },
                        expanded,
                        cur_root,
                        steps,
                    )?;
                    path.push(ExprChild::UnaryArg);
                    self.explain_pair(*ca_nid, *a_nid, path, cur_root, steps)?;
                    path.pop();
                    Ok(())
                }
            }
            ProofEdgeKind::PriorLemma {
                lemma_idx,
                lhs_inst_nid,
            } => {
                let lemma = &self.lemmas[*lemma_idx];
                if forward {
                    self.explain_pair(u, *lhs_inst_nid, path, cur_root, steps)?;
                    emit_step(
                        path,
                        RewriteRule::PriorLemma {
                            thm_hash: lemma.thm_hash,
                            lhs_pattern: lemma.lhs_pattern.clone(),
                            rhs_pattern: lemma.rhs_pattern.clone(),
                            binders: lemma.binders.clone(),
                            direction: RewriteDirection::Forward,
                        },
                        self.node_to_expr(v),
                        cur_root,
                        steps,
                    )
                } else {
                    emit_step(
                        path,
                        RewriteRule::PriorLemma {
                            thm_hash: lemma.thm_hash,
                            lhs_pattern: lemma.lhs_pattern.clone(),
                            rhs_pattern: lemma.rhs_pattern.clone(),
                            binders: lemma.binders.clone(),
                            direction: RewriteDirection::Backward,
                        },
                        self.node_to_expr(*lhs_inst_nid),
                        cur_root,
                        steps,
                    )?;
                    self.explain_pair(*lhs_inst_nid, v, path, cur_root, steps)
                }
            }
        }
    }

    pub fn extract_rewrite(
        &mut self,
        root_nid: u32,
        binders: &[u32],
        cost_model: &WrappingI32CostModel,
    ) -> Result<ExtractedRewrite, String> {
        let original = self.node_to_expr(root_nid);
        let (_, best_nid) = self.extract_best_node(root_nid, cost_model)?;
        let extracted = self.node_to_expr(best_nid);
        let mut cur_root = original.clone();
        let mut path = Vec::new();
        let mut steps = Vec::new();
        self.explain_pair(root_nid, best_nid, &mut path, &mut cur_root, &mut steps)?;
        if cur_root != extracted {
            return Err(format!(
                "e-graph explanation ended at `{cur_root}` instead of extracted `{extracted}`"
            ));
        }
        Ok(ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: binders.to_vec(),
            original,
            extracted,
            steps,
        })
    }
}

/// Runs proof-producing e-graph saturation and extraction for an exact wrapping-`i32`
/// expression. Strictly rejects non-exact domains (`Q16Approx`) before saturation.
pub fn optimize_wrapping_i32(
    expr: &WrappingI32Expr,
    binders: &[u32],
    domain: ArithDomain,
    prior_lemmas: &[PriorLemmaSpec],
    cost_model: &WrappingI32CostModel,
    max_iters: usize,
    max_nodes: usize,
) -> Result<ExtractedRewrite, String> {
    if domain != ArithDomain::ExactWrappingI32 {
        return Err(format!(
            "optimize_wrapping_i32 refuses non-exact domain {:?} (Q16/epsilon-approx contracts are strictly separated)",
            domain
        ));
    }
    expr.check_well_formed(binders)?;
    let mut eg = WrappingI32EGraph::with_prior_lemmas(prior_lemmas.to_vec());
    let root = eg.add_expr(expr)?;
    let _ = eg.saturate(max_iters, max_nodes);
    eg.extract_rewrite(root, binders, cost_model)
}

/// Converts a general `OptExpr` into an exact `WrappingI32Expr`, rejecting `OptExpr::Q16Mul`
/// and non-wrapping-i32 operations so Q16 rounding / epsilon contracts stay strictly separate.
pub fn wrapping_i32_from_opt_expr(
    expr: &OptExpr,
    param_order: &[String],
) -> Result<WrappingI32Expr, String> {
    match expr {
        OptExpr::Const(v) => Ok(WrappingI32Expr::Const(*v as i32 as u32)),
        OptExpr::Bool(b) => Ok(WrappingI32Expr::Const(u32::from(*b))),
        OptExpr::Var(name) => {
            let idx = param_order
                .iter()
                .position(|p| p == name)
                .ok_or_else(|| format!("unbound variable `{name}` in wrapping-i32 OptExpr"))?;
            Ok(WrappingI32Expr::Var(idx as u32))
        }
        OptExpr::Add(a, b) => Ok(WrappingI32Expr::i32_add(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::Sub(a, b) => Ok(WrappingI32Expr::i32_sub(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::Mul(a, b) => Ok(WrappingI32Expr::i32_mul(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::BitAnd(a, b) => Ok(WrappingI32Expr::i32_and(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::BitOr(a, b) => Ok(WrappingI32Expr::i32_or(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::BitXor(a, b) => Ok(WrappingI32Expr::i32_xor(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::Shl(a, b) => Ok(WrappingI32Expr::i32_shl(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::Eq(a, b) => Ok(WrappingI32Expr::i32_eq(
            wrapping_i32_from_opt_expr(a, param_order)?,
            wrapping_i32_from_opt_expr(b, param_order)?,
        )),
        OptExpr::Not(a) => Ok(WrappingI32Expr::i32_eqz(wrapping_i32_from_opt_expr(
            a,
            param_order,
        )?)),
        OptExpr::Q16Mul(_, _) => Err(
            "OptExpr::Q16Mul rejected by exact wrapping-i32 extractor (Q16 rounding/epsilon contract preserved)"
                .to_owned(),
        ),
        other => Err(format!(
            "OptExpr `{other}` is outside exact wrapping-i32 symbolic fragment"
        )),
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use wrela_lower::{
        admit_wrapping_i32_rewrite, DEFAULT_WRAPPING_I32_FUEL, DEFAULT_WRAPPING_I32_PROBES,
    };

    use crate::egraph::OptExpr;

    use super::{
        optimize_wrapping_i32, prove_extracted_rewrite, wrapping_i32_from_opt_expr, ArithDomain,
        PriorLemmaSpec, ProverBudget, ProverOutcome, WrappingI32CostModel, WrappingI32Expr,
    };

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> PathBuf {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_opt_wrap32_test_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn egraph_extracts_add0_mul1_and_nested_wrapping_i32_rewrites_with_replayable_proofs() {
        let cm = WrappingI32CostModel::default();
        let x = WrappingI32Expr::var(0);

        // 1. Canonical PR-18 case: (x + 0) * 1 => x
        let expr1 = WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(1),
        );
        let rw1 = optimize_wrapping_i32(
            &expr1,
            &[0],
            ArithDomain::ExactWrappingI32,
            &[],
            &cm,
            16,
            2000,
        )
        .expect("extract (x + 0) * 1");
        assert_eq!(rw1.extracted, x);
        assert!(!rw1.steps.is_empty());

        let dir = temp_cas("egraph_e2e");
        let mut core = Core::open(&dir).expect("open cas");
        let rep1 = admit_wrapping_i32_rewrite(
            &mut core,
            &rw1,
            ProverBudget::default(),
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
            true,
        )
        .expect("admit (x + 0) * 1");
        assert!(rep1.used_extracted_candidate);
        assert!(rep1.validation.extracted_max_fuel < rep1.validation.baseline_max_fuel);
        assert!(rep1.active_plan.code_size < rep1.baseline_plan.code_size);

        // 2. Deeper nested multi-step rewrite exercising Add, Mul, Shl, ShrU, Or, Sub, Xor, And, LtU:
        //    (((x + 0) * 1) | ((x << 0) >>u 0)) + (((x - x) ^ (x <u x)) & (0 | 0))  ==>  x
        let left_branch = WrappingI32Expr::i32_or(
            expr1.clone(),
            WrappingI32Expr::i32_shr_u(
                WrappingI32Expr::i32_shl(x.clone(), WrappingI32Expr::constant(0)),
                WrappingI32Expr::constant(0),
            ),
        );
        let right_branch = WrappingI32Expr::i32_and(
            WrappingI32Expr::i32_xor(
                WrappingI32Expr::i32_sub(x.clone(), x.clone()),
                WrappingI32Expr::i32_lt_u(x.clone(), x.clone()),
            ),
            WrappingI32Expr::i32_or(WrappingI32Expr::constant(0), WrappingI32Expr::constant(0)),
        );
        let deep_expr = WrappingI32Expr::i32_add(left_branch, right_branch);
        let rw_deep = optimize_wrapping_i32(
            &deep_expr,
            &[0],
            ArithDomain::ExactWrappingI32,
            &[],
            &cm,
            16,
            4000,
        )
        .expect("extract deep nested expr");
        assert_eq!(rw_deep.extracted, x);
        let ProverOutcome::Proved(art_deep) =
            prove_extracted_rewrite(&rw_deep, ProverBudget::default())
        else {
            panic!("expected deep nested rewrite to prove");
        };
        let deep_entry = core
            .admit(&art_deep.holb, Relationship::Theorem)
            .expect("admit deep nested theorem");
        assert_eq!(deep_entry.thm_hash, art_deep.expected_thm_hash);

        // 3. Shared e-class operands: (x + 0) - (x * 1) => 0 (requires explaining Lhs & Rhs congruence before I32Sub!)
        let shared_sub = WrappingI32Expr::i32_sub(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::i32_mul(x.clone(), WrappingI32Expr::constant(1)),
        );
        let rw_sub = optimize_wrapping_i32(
            &shared_sub,
            &[0],
            ArithDomain::ExactWrappingI32,
            &[],
            &cm,
            16,
            2000,
        )
        .expect("extract (x + 0) - (x * 1)");
        assert_eq!(rw_sub.extracted, WrappingI32Expr::constant(0));
        let ProverOutcome::Proved(art_sub) =
            prove_extracted_rewrite(&rw_sub, ProverBudget::default())
        else {
            panic!("expected (x + 0) - (x * 1) => 0 to prove");
        };
        let sub_entry = core
            .admit(&art_sub.holb, Relationship::Theorem)
            .expect("admit shared_sub theorem");
        assert_eq!(sub_entry.thm_hash, art_sub.expected_thm_hash);

        // 4. (x == 0) + (x != x) => eqz(x) (uses backward AluIdentity(I32Eqz) via Sym!)
        let eqz_expr = WrappingI32Expr::i32_add(
            WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::i32_ne(x.clone(), x.clone()),
        );
        let rw_eqz = optimize_wrapping_i32(
            &eqz_expr,
            &[0],
            ArithDomain::ExactWrappingI32,
            &[],
            &cm,
            16,
            2000,
        )
        .expect("extract eqz rewrite");
        assert_eq!(rw_eqz.extracted, WrappingI32Expr::i32_eqz(x.clone()));
        let ProverOutcome::Proved(art_eqz) =
            prove_extracted_rewrite(&rw_eqz, ProverBudget::default())
        else {
            panic!("expected (x == 0) + (x != x) => eqz(x) to prove");
        };
        let eqz_entry = core
            .admit(&art_eqz.holb, Relationship::Theorem)
            .expect("admit eqz theorem");
        assert_eq!(eqz_entry.thm_hash, art_eqz.expected_thm_hash);

        // 5. PriorLemma RefThm reuse inside e-graph extraction!
        let lemma_hash = rep1.symbolic_expr_thm_hash.expect("lemma admitted");
        let lemma_spec = PriorLemmaSpec {
            thm_hash: lemma_hash,
            lhs_pattern: expr1.clone(),
            rhs_pattern: x.clone(),
            binders: vec![0],
        };
        let nested_for_lemma = WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(
                WrappingI32Expr::i32_and(x.clone(), x.clone()),
                WrappingI32Expr::constant(0),
            ),
            WrappingI32Expr::constant(1),
        );
        let rw_lem = optimize_wrapping_i32(
            &nested_for_lemma,
            &[0],
            ArithDomain::ExactWrappingI32,
            &[lemma_spec],
            &cm,
            16,
            2000,
        )
        .expect("extract using prior lemma");
        assert_eq!(rw_lem.extracted, x);
        let ProverOutcome::Proved(art_lem) =
            prove_extracted_rewrite(&rw_lem, ProverBudget::default())
        else {
            panic!("expected prior-lemma extraction to prove");
        };
        assert!(
            art_lem.used_prior_lemmas.contains(&lemma_hash),
            "e-graph extraction should reuse registered prior lemma via RefThm"
        );
        let lem_entry = core
            .admit(&art_lem.holb, Relationship::Theorem)
            .expect("admit prior-lemma extraction");
        assert!(lem_entry.used_thms.contains(&lemma_hash));

        // 6. Clean-slate Core::replay from disk with zero e-graph state present.
        for e in core.entries() {
            assert_eq!(e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }
        let replayed = Core::replay(&dir).expect("clean-slate Core::replay");
        assert_eq!(replayed.entries().len(), core.entries().len());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn q16_approx_is_strictly_rejected_at_optimizer_boundary() {
        let cm = WrappingI32CostModel::default();
        let x = WrappingI32Expr::var(0);
        let expr = WrappingI32Expr::i32_add(x, WrappingI32Expr::constant(0));
        assert!(optimize_wrapping_i32(
            &expr,
            &[0],
            ArithDomain::Q16Approx { max_abs_error: 256 },
            &[],
            &cm,
            16,
            1000,
        )
        .is_err());

        let q16_opt = OptExpr::Q16Mul(
            Box::new(OptExpr::Var("x".to_owned())),
            Box::new(OptExpr::Const(65_536)),
        );
        assert!(wrapping_i32_from_opt_expr(&q16_opt, &["x".to_owned()]).is_err());
    }
}
