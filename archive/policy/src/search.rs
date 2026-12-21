use std::fmt::Write as _;

use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use mini_rust_to_wasm::compile_source_to_wasm;

use crate::domain::{PairTask, CHECKER_FUEL};

const BASE_EVAL_HELPERS: &str = r#"#![no_std]

fn eval_op(op: u32, x: u32) -> u32 {
    let v: u32 = x & 15;
    if op < 8 {
        if op < 4 {
            if op < 2 {
                if op == 0 {
                    v
                } else {
                    (v + 1) & 15
                }
            } else if op == 2 {
                (v + 15) & 15
            } else {
                v ^ 15
            }
        } else if op < 6 {
            if op == 4 {
                ((v ^ 15) + 1) & 15
            } else {
                v ^ 1
            }
        } else if op == 6 {
            v ^ 8
        } else {
            v ^ 3
        }
    } else if op < 12 {
        if op < 10 {
            if op == 8 {
                v ^ 12
            } else {
                ((v << 1) | (v >> 3)) & 15
            }
        } else if op == 10 {
            ((v >> 1) | (v << 3)) & 15
        } else {
            ((v << 2) | (v >> 2)) & 15
        }
    } else if op < 14 {
        if op == 12 {
            (v << 1) & 15
        } else {
            v >> 1
        }
    } else if op == 14 {
        v & 3
    } else {
        v & 12
    }
}

fn eval_prog(op0: u32, op1: u32, x: u32) -> u32 {
    eval_op(op1, eval_op(op0, x))
}
"#;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RuleSet {
    pub syntactic_eq: bool,
    pub involution_cancel: bool,
    pub commutative_abelian: bool,
    pub idempotent_mask: bool,
    pub early_exit_probe: bool,
}

impl RuleSet {
    pub const BASELINE: Self = Self {
        syntactic_eq: false,
        involution_cancel: false,
        commutative_abelian: false,
        idempotent_mask: false,
        early_exit_probe: false,
    };

    pub const fn from_mask(mask: u8) -> Self {
        Self {
            syntactic_eq: (mask & 1) != 0,
            involution_cancel: (mask & 2) != 0,
            commutative_abelian: (mask & 4) != 0,
            idempotent_mask: (mask & 8) != 0,
            early_exit_probe: (mask & 16) != 0,
        }
    }

    pub const fn to_mask(self) -> u8 {
        (self.syntactic_eq as u8)
            | ((self.involution_cancel as u8) << 1)
            | ((self.commutative_abelian as u8) << 2)
            | ((self.idempotent_mask as u8) << 3)
            | ((self.early_exit_probe as u8) << 4)
    }

    pub fn label(self) -> String {
        let mut parts = Vec::new();
        if self.syntactic_eq {
            parts.push("syntactic_eq");
        }
        if self.involution_cancel {
            parts.push("involution_cancel");
        }
        if self.commutative_abelian {
            parts.push("commutative_abelian");
        }
        if self.idempotent_mask {
            parts.push("idempotent_mask");
        }
        if self.early_exit_probe {
            parts.push("early_exit_probe");
        }
        if parts.is_empty() {
            "baseline_v0".to_owned()
        } else {
            parts.join("+")
        }
    }
}

pub fn render_candidate_source(rules: RuleSet) -> String {
    let mut src = String::with_capacity(2048);
    src.push_str(BASE_EVAL_HELPERS);

    if rules.involution_cancel {
        src.push_str(
            r#"
fn is_id_pair(a: u32, b: u32) -> bool {
    if a == b {
        return a == 0 || (a >= 3 && a <= 8) || a == 11;
    }
    (a == 1 && b == 2) || (a == 2 && b == 1) || (a == 9 && b == 10) || (a == 10 && b == 9)
}
"#,
        );
    }

    if rules.commutative_abelian {
        src.push_str(
            r#"
fn is_xor_family(op: u32) -> bool {
    op == 3 || (op >= 5 && op <= 8)
}

fn commutes(a: u32, b: u32) -> bool {
    (is_xor_family(a) && is_xor_family(b))
        || (a == 3 && b >= 9 && b <= 11)
        || (b == 3 && a >= 9 && a <= 11)
}
"#,
        );
    }

    if rules.idempotent_mask {
        src.push_str(
            r#"
fn collapse_idem(a: u32, b: u32) -> u32 {
    if a == b && (a == 14 || a == 15) {
        return a;
    }
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    16
}
"#,
        );
    }

    src.push_str(
        r#"
pub fn check(packed: u32) -> u32 {
    let l0: u32 = packed & 15;
    let l1: u32 = (packed >> 4) & 15;
    let r0: u32 = (packed >> 8) & 15;
    let r1: u32 = (packed >> 12) & 15;
"#,
    );

    if rules.syntactic_eq {
        src.push_str(
            r#"    if l0 == r0 && l1 == r1 {
        return 1;
    }
    if (l0 == 0 && r1 == 0 && l1 == r0) || (l1 == 0 && r0 == 0 && l0 == r1) {
        return 1;
    }
"#,
        );
    }

    if rules.involution_cancel {
        src.push_str(
            r#"    if is_id_pair(l0, l1) && is_id_pair(r0, r1) {
        return 1;
    }
"#,
        );
    }

    if rules.commutative_abelian {
        src.push_str(
            r#"    if l0 == r1 && l1 == r0 && commutes(l0, l1) {
        return 1;
    }
"#,
        );
    }

    if rules.idempotent_mask {
        src.push_str(
            r#"    let cl: u32 = collapse_idem(l0, l1);
    if cl < 16 && cl == collapse_idem(r0, r1) {
        return 1;
    }
"#,
        );
    }

    if rules.early_exit_probe {
        src.push_str(
            r#"    if eval_prog(l0, l1, 0) != eval_prog(r0, r1, 0) {
        return 0;
    }
    if eval_prog(l0, l1, 1) != eval_prog(r0, r1, 1) {
        return 0;
    }
    let mut x: u32 = 2;
    while x < 16 {
        if eval_prog(l0, l1, x) != eval_prog(r0, r1, x) {
            return 0;
        }
        x = x + 1;
    }
    1
}
"#,
        );
    } else {
        src.push_str(
            r#"    let mut all_eq: u32 = 1;
    let mut x: u32 = 0;
    while x < 16 {
        let lv: u32 = eval_prog(l0, l1, x);
        let rv: u32 = eval_prog(r0, r1, x);
        if lv != rv {
            all_eq = 0;
        }
        x = x + 1;
    }
    all_eq
}
"#,
        );
    }

    src
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CorpusEval {
    pub correct: usize,
    pub total: usize,
    pub accepted_equiv: usize,
    pub expected_equiv_total: usize,
    pub false_accepts: usize,
    pub false_rejects: usize,
    pub total_fuel: u64,
    pub max_pair_fuel: u64,
    pub per_pair_fuel: Vec<u64>,
}

impl CorpusEval {
    pub const fn is_perfect(&self) -> bool {
        self.correct == self.total && self.false_accepts == 0 && self.false_rejects == 0
    }
}

pub fn evaluate_checker_on_corpus(
    checker_wasm: &[u8],
    corpus: &[PairTask],
    fuel_per_pair: u64,
) -> Result<CorpusEval, String> {
    let module = parse_det_wasm(checker_wasm).map_err(|e| format!("wasm parse: {e:?}"))?;
    let mut correct = 0usize;
    let mut accepted_equiv = 0usize;
    let mut expected_equiv_total = 0usize;
    let mut false_accepts = 0usize;
    let mut false_rejects = 0usize;
    let mut total_fuel = 0u64;
    let mut max_pair_fuel = 0u64;
    let mut per_pair_fuel = Vec::with_capacity(corpus.len());

    for pair in corpus {
        if pair.expected_equiv {
            expected_equiv_total += 1;
        }
        let run = eval_module_bytes(&module, &pair.packed16().to_le_bytes(), fuel_per_pair);
        total_fuel = total_fuel.saturating_add(run.fuel_used);
        if run.fuel_used > max_pair_fuel {
            max_pair_fuel = run.fuel_used;
        }
        per_pair_fuel.push(run.fuel_used);
        match (run.outcome, pair.expected_equiv) {
            (VmOutcome::Ok(Some(Val::I32(1))), true) => {
                correct += 1;
                accepted_equiv += 1;
            }
            (VmOutcome::Ok(Some(Val::I32(0))), false) => {
                correct += 1;
            }
            (VmOutcome::Ok(Some(Val::I32(1))), false) => {
                false_accepts += 1;
            }
            (VmOutcome::Ok(Some(Val::I32(0))), true) => {
                false_rejects += 1;
            }
            (other, _) => {
                return Err(format!(
                    "checker trapped or returned non-bool on {}: {other:?}",
                    pair.name
                ));
            }
        }
    }

    Ok(CorpusEval {
        correct,
        total: corpus.len(),
        accepted_equiv,
        expected_equiv_total,
        false_accepts,
        false_rejects,
        total_fuel,
        max_pair_fuel,
        per_pair_fuel,
    })
}

#[derive(Debug, Clone)]
pub struct CandidateRecord {
    pub rules: RuleSet,
    pub label: String,
    pub source: String,
    pub wasm: Vec<u8>,
    pub train_eval: CorpusEval,
}

#[derive(Debug, Clone)]
pub struct SearchResult {
    pub baseline_train: CorpusEval,
    pub candidates_evaluated: usize,
    pub total_search_fuel: u64,
    pub winner: CandidateRecord,
    pub ranked: Vec<(String, u64, usize)>,
}

pub fn search_best_challenger(
    baseline_wasm: &[u8],
    train: &[PairTask],
) -> Result<SearchResult, String> {
    let baseline_train = evaluate_checker_on_corpus(baseline_wasm, train, CHECKER_FUEL)?;
    if !baseline_train.is_perfect() {
        return Err("baseline checker failed training corpus".into());
    }

    let mut total_search_fuel = baseline_train.total_fuel;
    let mut best: Option<CandidateRecord> = None;
    let mut ranked = Vec::new();
    let mut candidates_evaluated = 0usize;

    for mask in 1u8..32u8 {
        let rules = RuleSet::from_mask(mask);
        let source = render_candidate_source(rules);
        let wasm = compile_source_to_wasm(&source)
            .map_err(|e| format!("compile candidate mask={mask}: {e}"))?;
        let train_eval = evaluate_checker_on_corpus(&wasm, train, CHECKER_FUEL)?;
        total_search_fuel = total_search_fuel.saturating_add(train_eval.total_fuel);
        candidates_evaluated += 1;

        let label = rules.label();
        ranked.push((label.clone(), train_eval.total_fuel, wasm.len()));

        if !train_eval.is_perfect() {
            continue;
        }
        let rec = CandidateRecord {
            rules,
            label,
            source,
            wasm,
            train_eval,
        };
        let is_better = match &best {
            None => rec.train_eval.total_fuel < baseline_train.total_fuel,
            Some(cur) => {
                rec.train_eval.total_fuel < cur.train_eval.total_fuel
                    || (rec.train_eval.total_fuel == cur.train_eval.total_fuel
                        && rec.wasm.len() < cur.wasm.len())
            }
        };
        if is_better {
            best = Some(rec);
        }
    }

    ranked.sort_by_key(|&(_, fuel, sz)| (fuel, sz));
    let winner = best.ok_or_else(|| "search found no candidate faster than baseline".to_owned())?;
    Ok(SearchResult {
        baseline_train,
        candidates_evaluated,
        total_search_fuel,
        winner,
        ranked,
    })
}

pub fn render_reject_all_source() -> String {
    "#![no_std]\npub fn check(_packed: u32) -> u32 {\n    0\n}\n".to_owned()
}

pub fn render_unsound_x0_only_source() -> String {
    let mut src = String::from(BASE_EVAL_HELPERS);
    src.push_str(
        r#"
pub fn check(packed: u32) -> u32 {
    let l0: u32 = packed & 15;
    let l1: u32 = (packed >> 4) & 15;
    let r0: u32 = (packed >> 8) & 15;
    let r1: u32 = (packed >> 12) & 15;
    if eval_prog(l0, l1, 0) == eval_prog(r0, r1, 0) {
        return 1;
    }
    0
}
"#,
    );
    src
}

pub fn render_train_overfitter_source(train: &[PairTask]) -> String {
    let mut src = String::from("#![no_std]\n\npub fn check(packed: u32) -> u32 {\n    let pair: u32 = packed & 65535;\n");
    for pair in train.iter().filter(|p| p.expected_equiv) {
        let _ = writeln!(src, "    if pair == {} {{ return 1; }}", pair.packed16());
    }
    src.push_str("    0\n}\n");
    src
}
