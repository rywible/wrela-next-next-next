use std::collections::BTreeSet;

use crate::isa::{Program, TruthTable};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskSpec {
    pub name: String,
    pub table: TruthTable,
}

pub const TRAINING_SPEC_CODES: [&str; 12] = [
    "lo inc",
    "lo dbl",
    "hi dec",
    "shr not",
    "even xor8",
    "odd rol",
    "dbl mul3",
    "shr odd",
    "even neg",
    "mul3 inc",
    "ror lo",
    "rol hi",
];

pub const HELD_OUT_SPEC_CODES: [&str; 12] = [
    "lo dec",
    "lo mul3",
    "hi inc",
    "shr neg",
    "even rol",
    "odd xor8",
    "dbl dec",
    "shr even",
    "even not",
    "mul3 dec",
    "lo inc dbl",
    "hi dec mul3",
];

fn build_tasks(codes: &[&str]) -> Vec<TaskSpec> {
    codes
        .iter()
        .map(|&code| {
            let prog = Program::parse(code).expect("valid task generator");
            TaskSpec {
                name: code.to_owned(),
                table: prog.table_ref(),
            }
        })
        .collect()
}

pub fn training_tasks() -> Vec<TaskSpec> {
    build_tasks(&TRAINING_SPEC_CODES)
}

pub fn held_out_tasks() -> Vec<TaskSpec> {
    build_tasks(&HELD_OUT_SPEC_CODES)
}

pub fn assert_disjoint_corpora(train: &[TaskSpec], held_out: &[TaskSpec]) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for t in train {
        if !seen.insert(t.table) {
            return Err(format!("duplicate training truth table: {}", t.name));
        }
    }
    for h in held_out {
        if !seen.insert(h.table) {
            return Err(format!(
                "held-out task collides with training or another held-out task: {}",
                h.name
            ));
        }
    }
    Ok(())
}
