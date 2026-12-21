use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use holw_core::sha256::sha256;
use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::WasmBuilder;
use mini_rust_to_wasm::compile_source_to_wasm;

use crate::domain::{Op4, PairTask, Prog2, CHECKER_FUEL};
use crate::frontier::{
    ArchivePlanEntry, CandidateFamily, EmitterKind, ParetoArchive, PlanMetrics,
};
use crate::search::{evaluate_checker_on_corpus, CorpusEval};

pub const SEP_BASES: [[u32; 3]; 3] = [[0, 7, 9], [1, 7, 12], [1, 8, 15]];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Prog2ClassAnalysis {
    pub total_classes: usize,
    pub singleton_count: usize,
    pub nonsingleton_class_count: usize,
    pub class_id_by_code: [u8; 256],
    pub singleton_bitmasks: [u32; 8],
    pub nonsingleton_class_6bit: [u8; 256],
    pub lut6_words: [u32; 52],
    pub lut8_words: [u32; 64],
}

pub fn analyze_prog2_classes() -> Prog2ClassAnalysis {
    let mut table_to_class: BTreeMap<[u32; 16], u8> = BTreeMap::new();
    let mut class_id_by_code = [0u8; 256];
    let mut class_counts = [0usize; 256];

    for (code, slot) in class_id_by_code.iter_mut().enumerate() {
        let p = prog2_from_code(code as u32);
        let tt = p.truth_table();
        let next_id = table_to_class.len() as u8;
        let cid = *table_to_class.entry(tt).or_insert(next_id);
        *slot = cid;
        class_counts[cid as usize] += 1;
    }

    let total_classes = table_to_class.len();
    let mut singleton_bitmasks = [0u32; 8];
    let mut singleton_count = 0usize;
    let mut nonsingleton_remap: BTreeMap<u8, u8> = BTreeMap::new();
    let mut nonsingleton_class_6bit = [0u8; 256];

    for code in 0..256usize {
        let cid = class_id_by_code[code];
        if class_counts[cid as usize] == 1 {
            singleton_count += 1;
            singleton_bitmasks[code >> 5] |= 1u32 << (code & 31);
            nonsingleton_class_6bit[code] = 0;
        } else {
            let next_ns = (nonsingleton_remap.len() + 1) as u8;
            let ns_id = *nonsingleton_remap.entry(cid).or_insert(next_ns);
            nonsingleton_class_6bit[code] = ns_id;
        }
    }

    let mut lut6_words = [0u32; 52];
    for (code, &ns_class) in nonsingleton_class_6bit.iter().enumerate() {
        let word_idx = code / 5;
        let shift = (code % 5) * 6;
        lut6_words[word_idx] |= u32::from(ns_class) << shift;
    }

    let mut lut8_words = [0u32; 64];
    for (code, &cid) in class_id_by_code.iter().enumerate() {
        let word_idx = code >> 2;
        let shift = (code & 3) << 3;
        lut8_words[word_idx] |= u32::from(cid) << shift;
    }

    Prog2ClassAnalysis {
        total_classes,
        singleton_count,
        nonsingleton_class_count: nonsingleton_remap.len(),
        class_id_by_code,
        singleton_bitmasks,
        nonsingleton_class_6bit,
        lut6_words,
        lut8_words,
    }
}

pub fn prog2_from_code(code: u32) -> Prog2 {
    let op0 = Op4::ALL[(code & 15) as usize];
    let op1 = Op4::ALL[((code >> 4) & 15) as usize];
    Prog2::new(op0, op1)
}

pub fn is_universal_separating_set(basis: [u32; 3]) -> bool {
    let mut table_by_sig: BTreeMap<[u32; 3], [u32; 16]> = BTreeMap::new();
    for code in 0..256u32 {
        let p = prog2_from_code(code);
        let sig = [p.eval(basis[0]), p.eval(basis[1]), p.eval(basis[2])];
        let tt = p.truth_table();
        if let Some(prev) = table_by_sig.get(&sig) {
            if prev != &tt {
                return false;
            }
        } else {
            table_by_sig.insert(sig, tt);
        }
    }
    true
}

fn emit_u32_table_lookup(wb: &mut WasmBuilder, idx_local: u32, table: &[u32]) {
    fn rec(wb: &mut WasmBuilder, idx_local: u32, table: &[u32], lo: usize, hi: usize) {
        if lo + 1 >= hi {
            wb.i32_const(table[lo] as i32);
            return;
        }
        let mid = lo + (hi - lo) / 2;
        wb.local_get(idx_local)
            .i32_const(mid as i32)
            .i32_lt_u()
            .if_i32();
        rec(wb, idx_local, table, lo, mid);
        wb.else_();
        rec(wb, idx_local, table, mid, hi);
        wb.end();
    }
    rec(wb, idx_local, table, 0, table.len());
}

fn emit_scalar_op_dispatch(wb: &mut WasmBuilder, op_local: u32, val_local: u32) {
    fn rec(wb: &mut WasmBuilder, op_local: u32, val_local: u32, lo: usize, hi: usize) {
        if lo + 1 == hi {
            wb.local_get(val_local);
            match lo {
                0 => {}
                1 => {
                    wb.i32_const(1).i32_add().i32_const(15).i32_and();
                }
                2 => {
                    wb.i32_const(15).i32_add().i32_const(15).i32_and();
                }
                3 => {
                    wb.i32_const(15).i32_xor();
                }
                4 => {
                    wb.i32_const(15)
                        .i32_xor()
                        .i32_const(1)
                        .i32_add()
                        .i32_const(15)
                        .i32_and();
                }
                5 => {
                    wb.i32_const(1).i32_xor();
                }
                6 => {
                    wb.i32_const(8).i32_xor();
                }
                7 => {
                    wb.i32_const(3).i32_xor();
                }
                8 => {
                    wb.i32_const(12).i32_xor();
                }
                9 => {
                    wb.i32_const(1)
                        .i32_shl()
                        .local_get(val_local)
                        .i32_const(3)
                        .i32_shr_u()
                        .i32_or()
                        .i32_const(15)
                        .i32_and();
                }
                10 => {
                    wb.i32_const(1)
                        .i32_shr_u()
                        .local_get(val_local)
                        .i32_const(3)
                        .i32_shl()
                        .i32_or()
                        .i32_const(15)
                        .i32_and();
                }
                11 => {
                    wb.i32_const(2)
                        .i32_shl()
                        .local_get(val_local)
                        .i32_const(2)
                        .i32_shr_u()
                        .i32_or()
                        .i32_const(15)
                        .i32_and();
                }
                12 => {
                    wb.i32_const(1).i32_shl().i32_const(15).i32_and();
                }
                13 => {
                    wb.i32_const(1).i32_shr_u();
                }
                14 => {
                    wb.i32_const(3).i32_and();
                }
                _ => {
                    wb.i32_const(12).i32_and();
                }
            }
            return;
        }
        let mid = lo + (hi - lo) / 2;
        wb.local_get(op_local)
            .i32_const(mid as i32)
            .i32_lt_u()
            .if_i32();
        rec(wb, op_local, val_local, lo, mid);
        wb.else_();
        rec(wb, op_local, val_local, mid, hi);
        wb.end();
    }
    rec(wb, op_local, val_local, 0, 16);
}

fn emit_swar3_op_dispatch(wb: &mut WasmBuilder, op_local: u32, val_local: u32) {
    fn rec(wb: &mut WasmBuilder, op_local: u32, val_local: u32, lo: usize, hi: usize) {
        if lo + 1 == hi {
            wb.local_get(val_local);
            match lo {
                0 => {}
                1 => {
                    wb.i32_const(0x0001_0101)
                        .i32_add()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                2 => {
                    wb.i32_const(0x000f_0f0f)
                        .i32_add()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                3 => {
                    wb.i32_const(0x000f_0f0f).i32_xor();
                }
                4 => {
                    wb.i32_const(0x000f_0f0f)
                        .i32_xor()
                        .i32_const(0x0001_0101)
                        .i32_add()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                5 => {
                    wb.i32_const(0x0001_0101).i32_xor();
                }
                6 => {
                    wb.i32_const(0x0008_0808).i32_xor();
                }
                7 => {
                    wb.i32_const(0x0003_0303).i32_xor();
                }
                8 => {
                    wb.i32_const(0x000c_0c0c).i32_xor();
                }
                9 => {
                    wb.i32_const(1)
                        .i32_shl()
                        .local_get(val_local)
                        .i32_const(3)
                        .i32_shr_u()
                        .i32_or()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                10 => {
                    wb.i32_const(1)
                        .i32_shr_u()
                        .local_get(val_local)
                        .i32_const(3)
                        .i32_shl()
                        .i32_or()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                11 => {
                    wb.i32_const(2)
                        .i32_shl()
                        .local_get(val_local)
                        .i32_const(2)
                        .i32_shr_u()
                        .i32_or()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                12 => {
                    wb.i32_const(1)
                        .i32_shl()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                13 => {
                    wb.i32_const(1)
                        .i32_shr_u()
                        .i32_const(0x0007_0707)
                        .i32_and();
                }
                14 => {
                    wb.i32_const(0x0003_0303).i32_and();
                }
                _ => {
                    wb.i32_const(0x000c_0c0c).i32_and();
                }
            }
            return;
        }
        let mid = lo + (hi - lo) / 2;
        wb.local_get(op_local)
            .i32_const(mid as i32)
            .i32_lt_u()
            .if_i32();
        rec(wb, op_local, val_local, lo, mid);
        wb.else_();
        rec(wb, op_local, val_local, mid, hi);
        wb.end();
    }
    rec(wb, op_local, val_local, 0, 16);
}

fn emit_syntactic_eq_fastpath(wb: &mut WasmBuilder, l_code_local: u32, r_code_local: u32) {
    wb.local_get(l_code_local)
        .local_get(r_code_local)
        .i32_eq()
        .if_void()
        .i32_const(1)
        .ret()
        .end();
}

fn emit_singleton_short_circuit(
    wb: &mut WasmBuilder,
    code_local: u32,
    word_idx_local: u32,
    bitmasks: &[u32; 8],
) {
    wb.local_get(code_local)
        .i32_const(5)
        .i32_shr_u()
        .local_set(word_idx_local);
    emit_u32_table_lookup(wb, word_idx_local, bitmasks);
    wb.local_get(code_local)
        .i32_const(31)
        .i32_and()
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .if_void()
        .i32_const(0)
        .ret()
        .end();
}

pub fn swar3_op0_table(basis: [u32; 3]) -> [u32; 16] {
    std::array::from_fn(|i| {
        let op = Op4::ALL[i];
        op.eval(basis[0]) | (op.eval(basis[1]) << 8) | (op.eval(basis[2]) << 16)
    })
}

pub fn emit_unrolled_sep3_wasm(basis: [u32; 3], syntactic_fastpath: bool) -> Result<Vec<u8>, String> {
    if !is_universal_separating_set(basis) {
        return Err(format!("basis {basis:?} is not a universal separating set"));
    }
    let mut wb = WasmBuilder::with_export("check");
    wb.local_i32s(7);

    wb.local_get(0).i32_const(255).i32_and().local_set(1);
    wb.local_get(0)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(2);
    if syntactic_fastpath {
        emit_syntactic_eq_fastpath(&mut wb, 1, 2);
    }

    wb.local_get(1).i32_const(15).i32_and().local_set(3);
    wb.local_get(1).i32_const(4).i32_shr_u().local_set(4);
    wb.local_get(2).i32_const(15).i32_and().local_set(5);
    wb.local_get(2).i32_const(4).i32_shr_u().local_set(6);

    for (idx, &x) in basis.iter().enumerate() {
        let op0_table: [u32; 16] = std::array::from_fn(|i| Op4::ALL[i].eval(x));
        emit_u32_table_lookup(&mut wb, 3, &op0_table);
        wb.local_set(7);
        emit_scalar_op_dispatch(&mut wb, 4, 7);

        emit_u32_table_lookup(&mut wb, 5, &op0_table);
        wb.local_set(7);
        emit_scalar_op_dispatch(&mut wb, 6, 7);

        if idx + 1 < basis.len() {
            wb.i32_ne().if_void().i32_const(0).ret().end();
        } else {
            wb.i32_eq();
        }
    }

    wb.finish_narrow_verified()
        .map_err(|e| format!("unrolled_sep3 narrow verify: {e:?}"))
}

pub fn emit_swar3_wasm(
    basis: [u32; 3],
    syntactic_fastpath: bool,
    compact_loop: bool,
) -> Result<Vec<u8>, String> {
    if !is_universal_separating_set(basis) {
        return Err(format!("basis {basis:?} is not a universal separating set"));
    }
    let op0_table = swar3_op0_table(basis);
    let mut wb = WasmBuilder::with_export("check");
    if compact_loop {
        wb.local_i32s(7);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        if syntactic_fastpath {
            emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        }

        wb.local_get(1).local_set(3);
        wb.i32_const(0).local_set(7);
        wb.block_void().loop_void();
        wb.local_get(3).i32_const(15).i32_and().local_set(4);
        wb.local_get(3).i32_const(4).i32_shr_u().local_set(5);
        emit_u32_table_lookup(&mut wb, 4, &op0_table);
        wb.local_set(6);
        emit_swar3_op_dispatch(&mut wb, 5, 6);
        wb.local_set(6);
        wb.local_get(7).if_void();
        wb.local_get(6).local_get(1).i32_eq().ret();
        wb.else_();
        wb.local_get(6).local_set(1);
        wb.local_get(2).local_set(3);
        wb.i32_const(1).local_set(7);
        wb.br(1);
        wb.end();
        wb.end().end();
        wb.i32_const(0);
    } else {
        wb.local_i32s(7);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        if syntactic_fastpath {
            emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        }

        wb.local_get(1).i32_const(15).i32_and().local_set(3);
        wb.local_get(1).i32_const(4).i32_shr_u().local_set(4);
        emit_u32_table_lookup(&mut wb, 3, &op0_table);
        wb.local_set(5);
        emit_swar3_op_dispatch(&mut wb, 4, 5);
        wb.local_set(6);

        wb.local_get(2).i32_const(15).i32_and().local_set(3);
        wb.local_get(2).i32_const(4).i32_shr_u().local_set(4);
        emit_u32_table_lookup(&mut wb, 3, &op0_table);
        wb.local_set(5);
        emit_swar3_op_dispatch(&mut wb, 4, 5);
        wb.local_get(6).i32_eq();
    }

    wb.finish_narrow_verified()
        .map_err(|e| format!("swar3 narrow verify: {e:?}"))
}

pub fn emit_singleton_bitmask_lut6_wasm(
    analysis: &Prog2ClassAnalysis,
    compact_loop: bool,
) -> Result<Vec<u8>, String> {
    let mut wb = WasmBuilder::with_export("check");
    if compact_loop {
        wb.local_i32s(6);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        emit_singleton_short_circuit(&mut wb, 1, 3, &analysis.singleton_bitmasks);
        emit_singleton_short_circuit(&mut wb, 2, 3, &analysis.singleton_bitmasks);

        wb.local_get(1).local_set(4);
        wb.i32_const(0).local_set(6);
        wb.block_void().loop_void();
        wb.local_get(4).i32_const(5).i32_div_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut6_words);
        wb.local_get(4)
            .i32_const(5)
            .i32_rem_u()
            .i32_const(6)
            .i32_mul()
            .i32_shr_u()
            .i32_const(63)
            .i32_and()
            .local_set(3);
        wb.local_get(6).if_void();
        wb.local_get(3).local_get(5).i32_eq().ret();
        wb.else_();
        wb.local_get(3).local_set(5);
        wb.local_get(2).local_set(4);
        wb.i32_const(1).local_set(6);
        wb.br(1);
        wb.end();
        wb.end().end();
        wb.i32_const(0);
    } else {
        wb.local_i32s(4);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        emit_singleton_short_circuit(&mut wb, 1, 3, &analysis.singleton_bitmasks);
        emit_singleton_short_circuit(&mut wb, 2, 3, &analysis.singleton_bitmasks);

        wb.local_get(1).i32_const(5).i32_div_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut6_words);
        wb.local_get(1)
            .i32_const(5)
            .i32_rem_u()
            .i32_const(6)
            .i32_mul()
            .i32_shr_u()
            .i32_const(63)
            .i32_and()
            .local_set(4);

        wb.local_get(2).i32_const(5).i32_div_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut6_words);
        wb.local_get(2)
            .i32_const(5)
            .i32_rem_u()
            .i32_const(6)
            .i32_mul()
            .i32_shr_u()
            .i32_const(63)
            .i32_and()
            .local_get(4)
            .i32_eq();
    }

    wb.finish_narrow_verified()
        .map_err(|e| format!("singleton_bitmask_lut6 narrow verify: {e:?}"))
}

pub fn emit_class_lut64_wasm(
    analysis: &Prog2ClassAnalysis,
    syntactic_fastpath: bool,
    compact_loop: bool,
) -> Result<Vec<u8>, String> {
    let mut wb = WasmBuilder::with_export("check");
    if compact_loop {
        wb.local_i32s(6);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        if syntactic_fastpath {
            emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        }
        wb.local_get(1).local_set(4);
        wb.i32_const(0).local_set(6);
        wb.block_void().loop_void();
        wb.local_get(4).i32_const(2).i32_shr_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut8_words);
        wb.local_get(4)
            .i32_const(3)
            .i32_and()
            .i32_const(3)
            .i32_shl()
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(3);
        wb.local_get(6).if_void();
        wb.local_get(3).local_get(5).i32_eq().ret();
        wb.else_();
        wb.local_get(3).local_set(5);
        wb.local_get(2).local_set(4);
        wb.i32_const(1).local_set(6);
        wb.br(1);
        wb.end();
        wb.end().end();
        wb.i32_const(0);
    } else {
        wb.local_i32s(4);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        if syntactic_fastpath {
            emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        }

        wb.local_get(1).i32_const(2).i32_shr_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut8_words);
        wb.local_get(1)
            .i32_const(3)
            .i32_and()
            .i32_const(3)
            .i32_shl()
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(4);

        wb.local_get(2).i32_const(2).i32_shr_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut8_words);
        wb.local_get(2)
            .i32_const(3)
            .i32_and()
            .i32_const(3)
            .i32_shl()
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_get(4)
            .i32_eq();
    }

    wb.finish_narrow_verified()
        .map_err(|e| format!("class_lut64 narrow verify: {e:?}"))
}

fn render_rust_table_fn(fn_name: &str, table: &[u32]) -> String {
    fn rec(out: &mut String, table: &[u32], lo: usize, hi: usize, indent: usize) {
        let pad = " ".repeat(indent);
        if lo + 1 >= hi {
            let _ = writeln!(out, "{pad}{}", table[lo]);
            return;
        }
        let mid = lo + (hi - lo) / 2;
        let _ = writeln!(out, "{pad}if idx < {mid} {{");
        rec(out, table, lo, mid, indent + 4);
        let _ = writeln!(out, "{pad}}} else {{");
        rec(out, table, mid, hi, indent + 4);
        let _ = writeln!(out, "{pad}}}");
    }
    let mut out = String::new();
    let _ = writeln!(out, "fn {fn_name}(idx: u32) -> u32 {{");
    rec(&mut out, table, 0, table.len(), 4);
    out.push_str("}\n");
    out
}

pub fn render_unrolled_sep3_rust(basis: [u32; 3], syntactic_fastpath: bool) -> String {
    let mut src = String::from(
        r#"#![no_std]

fn eval_op(op: u32, x: u32) -> u32 {
    let v: u32 = x & 15;
    if op < 8 {
        if op < 4 {
            if op < 2 {
                if op == 0 { v } else { (v + 1) & 15 }
            } else if op == 2 {
                (v + 15) & 15
            } else {
                v ^ 15
            }
        } else if op < 6 {
            if op == 4 { ((v ^ 15) + 1) & 15 } else { v ^ 1 }
        } else if op == 6 {
            v ^ 8
        } else {
            v ^ 3
        }
    } else if op < 12 {
        if op < 10 {
            if op == 8 { v ^ 12 } else { ((v << 1) | (v >> 3)) & 15 }
        } else if op == 10 {
            ((v >> 1) | (v << 3)) & 15
        } else {
            ((v << 2) | (v >> 2)) & 15
        }
    } else if op < 14 {
        if op == 12 { (v << 1) & 15 } else { v >> 1 }
    } else if op == 14 {
        v & 3
    } else {
        v & 12
    }
}

fn eval_prog(op0: u32, op1: u32, x: u32) -> u32 {
    eval_op(op1, eval_op(op0, x))
}

pub fn check(packed: u32) -> u32 {
    let l0: u32 = packed & 15;
    let l1: u32 = (packed >> 4) & 15;
    let r0: u32 = (packed >> 8) & 15;
    let r1: u32 = (packed >> 12) & 15;
"#,
    );
    if syntactic_fastpath {
        src.push_str("    if l0 == r0 && l1 == r1 { return 1; }\n");
    }
    for &x in &basis {
        let _ = writeln!(
            src,
            "    if eval_prog(l0, l1, {x}) != eval_prog(r0, r1, {x}) {{ return 0; }}"
        );
    }
    src.push_str("    1\n}\n");
    src
}

pub fn render_swar3_rust(basis: [u32; 3], syntactic_fastpath: bool) -> String {
    let op0_table = swar3_op0_table(basis);
    let mut src = String::from("#![no_std]\n\n");
    src.push_str(&render_rust_table_fn("op0_init", &op0_table));
    src.push_str(
        r#"
fn eval_swar_op(op: u32, v: u32) -> u32 {
    if op < 8 {
        if op < 4 {
            if op < 2 {
                if op == 0 { v } else { (v + 65793) & 986895 }
            } else if op == 2 {
                (v + 986895) & 986895
            } else {
                v ^ 986895
            }
        } else if op < 6 {
            if op == 4 { ((v ^ 986895) + 65793) & 986895 } else { v ^ 65793 }
        } else if op == 6 {
            v ^ 526344
        } else {
            v ^ 197379
        }
    } else if op < 12 {
        if op < 10 {
            if op == 8 { v ^ 789516 } else { ((v << 1) | (v >> 3)) & 986895 }
        } else if op == 10 {
            ((v >> 1) | (v << 3)) & 986895
        } else {
            ((v << 2) | (v >> 2)) & 986895
        }
    } else if op < 14 {
        if op == 12 { (v << 1) & 986895 } else { (v >> 1) & 460551 }
    } else if op == 14 {
        v & 197379
    } else {
        v & 789516
    }
}

pub fn check(packed: u32) -> u32 {
    let l: u32 = packed & 255;
    let r: u32 = (packed >> 8) & 255;
"#,
    );
    if syntactic_fastpath {
        src.push_str("    if l == r { return 1; }\n");
    }
    src.push_str(
        r#"    let lv: u32 = eval_swar_op(l >> 4, op0_init(l & 15));
    let rv: u32 = eval_swar_op(r >> 4, op0_init(r & 15));
    if lv == rv { 1 } else { 0 }
}
"#,
    );
    src
}

pub fn render_class_lut64_rust(analysis: &Prog2ClassAnalysis, syntactic_fastpath: bool) -> String {
    let mut src = String::from("#![no_std]\n\n");
    src.push_str(&render_rust_table_fn("lut_word", &analysis.lut8_words));
    src.push_str(
        r#"
fn class_id(code: u32) -> u32 {
    let w: u32 = lut_word(code >> 2);
    (w >> ((code & 3) << 3)) & 255
}

pub fn check(packed: u32) -> u32 {
    let l: u32 = packed & 255;
    let r: u32 = (packed >> 8) & 255;
"#,
    );
    if syntactic_fastpath {
        src.push_str("    if l == r { return 1; }\n");
    }
    src.push_str("    if class_id(l) == class_id(r) { 1 } else { 0 }\n}\n");
    src
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExhaustiveCheckStats {
    pub checked_canonical_pairs: usize,
    pub high_bit_witness_checks: usize,
    pub min_pair_fuel: u64,
    pub peak_pair_fuel: u64,
    pub peak_pair_packed16: u32,
    pub total_65536_fuel: u64,
}

pub fn verify_checker_exhaustive_65536(
    wasm: &[u8],
    fuel_limit: u64,
) -> Result<ExhaustiveCheckStats, String> {
    let module = parse_det_wasm(wasm).map_err(|e| format!("parse_det_wasm: {e:?}"))?;
    let analysis = analyze_prog2_classes();

    let mut min_pair_fuel = u64::MAX;
    let mut peak_pair_fuel = 0u64;
    let mut peak_pair_packed16 = 0u32;
    let mut total_65536_fuel = 0u64;

    for packed16 in 0..65536u32 {
        let l = (packed16 & 255) as usize;
        let r = ((packed16 >> 8) & 255) as usize;
        let expected = u32::from(analysis.class_id_by_code[l] == analysis.class_id_by_code[r]);
        let run = eval_module_bytes(&module, &packed16.to_le_bytes(), fuel_limit);
        if run.outcome != VmOutcome::Ok(Some(Val::I32(expected))) {
            return Err(format!(
                "exhaustive mismatch on packed16=0x{packed16:04x}: expected {expected}, got {:?}",
                run.outcome
            ));
        }
        min_pair_fuel = min_pair_fuel.min(run.fuel_used);
        if run.fuel_used > peak_pair_fuel {
            peak_pair_fuel = run.fuel_used;
            peak_pair_packed16 = packed16;
        }
        total_65536_fuel = total_65536_fuel.saturating_add(run.fuel_used);
    }

    let witness_masks: [u32; 5] = [0x0001_0000, 0x000f_0000, 0x0007_0000, 0xdead_0000, 0xffff_0000];
    let sample_pairs: [u32; 8] = [0x0000, 0x0110, 0x3300, 0x1200, 0x9a00, 0xc30e, 0xffff, 0xfeef];
    let mut high_bit_witness_checks = 0usize;
    for &packed16 in &sample_pairs {
        let l = (packed16 & 255) as usize;
        let r = ((packed16 >> 8) & 255) as usize;
        let expected = u32::from(analysis.class_id_by_code[l] == analysis.class_id_by_code[r]);
        for &hi in &witness_masks {
            let word = packed16 | hi;
            let run = eval_module_bytes(&module, &word.to_le_bytes(), fuel_limit);
            if run.outcome != VmOutcome::Ok(Some(Val::I32(expected))) {
                return Err(format!(
                    "high-witness mismatch on word=0x{word:08x}: expected {expected}, got {:?}",
                    run.outcome
                ));
            }
            high_bit_witness_checks += 1;
        }
    }

    Ok(ExhaustiveCheckStats {
        checked_canonical_pairs: 65536,
        high_bit_witness_checks,
        min_pair_fuel,
        peak_pair_fuel,
        peak_pair_packed16,
        total_65536_fuel,
    })
}

#[derive(Debug, Clone)]
pub struct MinedCandidate {
    pub id: String,
    pub family: CandidateFamily,
    pub emitter: EmitterKind,
    pub wasm: Vec<u8>,
    pub train_eval: CorpusEval,
    pub held_out_eval: CorpusEval,
    pub exhaustive: ExhaustiveCheckStats,
}

impl MinedCandidate {
    pub fn to_archive_entry(&self) -> ArchivePlanEntry {
        ArchivePlanEntry {
            id: self.id.clone(),
            family: self.family,
            emitter: self.emitter,
            module_hash: sha256(&self.wasm),
            wasm: self.wasm.clone(),
            metrics: PlanMetrics {
                train_fuel: self.train_eval.total_fuel,
                code_size: self.wasm.len(),
                peak_pair_fuel: self.exhaustive.peak_pair_fuel,
                held_out_fuel: self.held_out_eval.total_fuel,
            },
            sound_thm_hash: None,
            resource_bound_thm_hash: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrictionNote {
    pub topic: String,
    pub mini_rust_observation: String,
    pub direct_wasm_observation: String,
    pub pr11_implication: String,
}

#[derive(Debug, Clone)]
pub struct MiningCatalog {
    pub analysis: Prog2ClassAnalysis,
    pub candidates: Vec<MinedCandidate>,
    pub friction_notes: Vec<FrictionNote>,
}

fn evaluate_mined(
    id: &str,
    family: CandidateFamily,
    emitter: EmitterKind,
    wasm: Vec<u8>,
    train: &[PairTask],
    held_out: &[PairTask],
) -> Result<MinedCandidate, String> {
    let train_eval = evaluate_checker_on_corpus(&wasm, train, CHECKER_FUEL)?;
    if !train_eval.is_perfect() {
        return Err(format!("mined candidate {id} failed training corpus"));
    }
    let held_out_eval = evaluate_checker_on_corpus(&wasm, held_out, CHECKER_FUEL)?;
    if !held_out_eval.is_perfect() {
        return Err(format!("mined candidate {id} failed held-out corpus"));
    }
    let exhaustive = verify_checker_exhaustive_65536(&wasm, CHECKER_FUEL)?;
    Ok(MinedCandidate {
        id: id.to_owned(),
        family,
        emitter,
        wasm,
        train_eval,
        held_out_eval,
        exhaustive,
    })
}

pub fn mine_all_families(
    train: &[PairTask],
    held_out: &[PairTask],
) -> Result<MiningCatalog, String> {
    let analysis = analyze_prog2_classes();
    if analysis.total_classes != 157 || analysis.singleton_count != 100 {
        return Err(format!(
            "unexpected Prog2 class structure: classes={} singletons={}",
            analysis.total_classes, analysis.singleton_count
        ));
    }
    for &basis in &SEP_BASES {
        if !is_universal_separating_set(basis) {
            return Err(format!("separating basis {basis:?} failed verification"));
        }
    }

    let mut candidates = Vec::new();

    for &basis in &SEP_BASES {
        let tag = format!("{}_{}_{}", basis[0], basis[1], basis[2]);
        let wasm_unrolled = emit_unrolled_sep3_wasm(basis, true)?;
        candidates.push(evaluate_mined(
            &format!("sep3_unrolled_wasm_{tag}"),
            CandidateFamily::UnrolledSep3,
            EmitterKind::DirectNarrowWasm,
            wasm_unrolled,
            train,
            held_out,
        )?);

        let wasm_swar_fast = emit_swar3_wasm(basis, true, false)?;
        candidates.push(evaluate_mined(
            &format!("swar3_fast_wasm_{tag}"),
            CandidateFamily::Swar3Lane,
            EmitterKind::DirectNarrowWasm,
            wasm_swar_fast,
            train,
            held_out,
        )?);

        let wasm_swar_compact = emit_swar3_wasm(basis, true, true)?;
        candidates.push(evaluate_mined(
            &format!("swar3_compact_wasm_{tag}"),
            CandidateFamily::Swar3Lane,
            EmitterKind::DirectNarrowWasm,
            wasm_swar_compact,
            train,
            held_out,
        )?);
    }

    let wasm_swar_nofp = emit_swar3_wasm(SEP_BASES[0], false, false)?;
    candidates.push(evaluate_mined(
        "swar3_nofp_wasm_0_7_9",
        CandidateFamily::Swar3Lane,
        EmitterKind::DirectNarrowWasm,
        wasm_swar_nofp,
        train,
        held_out,
    )?);

    let wasm_singleton_compact = emit_singleton_bitmask_lut6_wasm(&analysis, true)?;
    candidates.push(evaluate_mined(
        "singleton_bitmask_lut6_compact_wasm",
        CandidateFamily::SingletonBitmaskLut6,
        EmitterKind::DirectNarrowWasm,
        wasm_singleton_compact,
        train,
        held_out,
    )?);

    let wasm_singleton_unrolled = emit_singleton_bitmask_lut6_wasm(&analysis, false)?;
    candidates.push(evaluate_mined(
        "singleton_bitmask_lut6_unrolled_wasm",
        CandidateFamily::SingletonBitmaskLut6,
        EmitterKind::DirectNarrowWasm,
        wasm_singleton_unrolled,
        train,
        held_out,
    )?);

    let wasm_lut64_compact = emit_class_lut64_wasm(&analysis, true, true)?;
    candidates.push(evaluate_mined(
        "class_lut64_compact_wasm",
        CandidateFamily::ClassLut64,
        EmitterKind::DirectNarrowWasm,
        wasm_lut64_compact,
        train,
        held_out,
    )?);

    let wasm_lut64_unrolled = emit_class_lut64_wasm(&analysis, true, false)?;
    candidates.push(evaluate_mined(
        "class_lut64_unrolled_wasm",
        CandidateFamily::ClassLut64,
        EmitterKind::DirectNarrowWasm,
        wasm_lut64_unrolled,
        train,
        held_out,
    )?);

    let rust_sep3_wasm = compile_source_to_wasm(&render_unrolled_sep3_rust(SEP_BASES[0], true))
        .map_err(|e| format!("compile sep3 rust: {e}"))?;
    let rust_sep3 = evaluate_mined(
        "sep3_unrolled_rust_0_7_9",
        CandidateFamily::UnrolledSep3,
        EmitterKind::MiniRustToWasm,
        rust_sep3_wasm,
        train,
        held_out,
    )?;

    let rust_swar3_wasm = compile_source_to_wasm(&render_swar3_rust(SEP_BASES[0], true))
        .map_err(|e| format!("compile swar3 rust: {e}"))?;
    let rust_swar3 = evaluate_mined(
        "swar3_fast_rust_0_7_9",
        CandidateFamily::Swar3Lane,
        EmitterKind::MiniRustToWasm,
        rust_swar3_wasm,
        train,
        held_out,
    )?;

    let rust_lut64_wasm = compile_source_to_wasm(&render_class_lut64_rust(&analysis, true))
        .map_err(|e| format!("compile lut64 rust: {e}"))?;
    let rust_lut64 = evaluate_mined(
        "class_lut64_rust",
        CandidateFamily::ClassLut64,
        EmitterKind::MiniRustToWasm,
        rust_lut64_wasm,
        train,
        held_out,
    )?;

    let direct_sep3 = candidates
        .iter()
        .find(|c| c.id == "sep3_unrolled_wasm_0_7_9")
        .expect("direct sep3 present");
    let direct_swar3 = candidates
        .iter()
        .find(|c| c.id == "swar3_fast_wasm_0_7_9")
        .expect("direct swar3 present");
    let direct_swar3_compact = candidates
        .iter()
        .find(|c| c.id == "swar3_compact_wasm_0_7_9")
        .expect("direct swar3 compact present");
    let direct_lut64_compact = candidates
        .iter()
        .find(|c| c.id == "class_lut64_compact_wasm")
        .expect("direct lut64 compact present");
    let direct_lut64_unrolled = candidates
        .iter()
        .find(|c| c.id == "class_lut64_unrolled_wasm")
        .expect("direct lut64 unrolled present");

    let friction_notes = vec![
        FrictionNote {
            topic: "helper_inlining_code_bloat".to_owned(),
            mini_rust_observation: format!(
                "mini_rust_to_wasm inlines every helper at every call site: sep3={}B ({} train fuel), swar3={}B ({} train fuel), lut64={}B ({} train fuel)",
                rust_sep3.wasm.len(),
                rust_sep3.train_eval.total_fuel,
                rust_swar3.wasm.len(),
                rust_swar3.train_eval.total_fuel,
                rust_lut64.wasm.len(),
                rust_lut64.train_eval.total_fuel,
            ),
            direct_wasm_observation: format!(
                "direct WasmBuilder shares tables/loops or avoids redundant locals: sep3={}B ({} fuel), swar3_fast={}B ({} fuel), swar3_compact={}B ({} fuel), lut64_compact={}B ({} fuel), lut64_unrolled={}B ({} fuel)",
                direct_sep3.wasm.len(),
                direct_sep3.train_eval.total_fuel,
                direct_swar3.wasm.len(),
                direct_swar3.train_eval.total_fuel,
                direct_swar3_compact.wasm.len(),
                direct_swar3_compact.train_eval.total_fuel,
                direct_lut64_compact.wasm.len(),
                direct_lut64_compact.train_eval.total_fuel,
                direct_lut64_unrolled.wasm.len(),
                direct_lut64_unrolled.train_eval.total_fuel,
            ),
            pr11_implication: "PR-11 wrela_lower should support single-copy table/loop lowering and explicit representation plans instead of relying on unconditional AST inlining.".to_owned(),
        },
        FrictionNote {
            topic: "no_arrays_or_match_in_mini_rust".to_owned(),
            mini_rust_observation: "mini_rust_to_wasm rejects const arrays, indexing, and match arms, forcing generated depth-6 nested if/else trees for LUTs.".to_owned(),
            direct_wasm_observation: "WasmBuilder emits tight balanced binary decision trees directly and supports narrow div_u/rem_u for 5-per-word 6-bit bit-packed LUTs.".to_owned(),
            pr11_implication: "PR-11 canonical Machine IR should model finite tables, sets, and bitset plans directly rather than encoding them through Rust syntax.".to_owned(),
        },
        FrictionNote {
            topic: "narrow_fragment_missing_br_table_and_rotl".to_owned(),
            mini_rust_observation: "Narrow DetWasm excludes br_table, rotl/rotr, and function calls, requiring binary dispatch trees and shift-or masks.".to_owned(),
            direct_wasm_observation: format!(
                "Even without br_table or calls, zero-loop 3-lane SWAR ({} fuel, peak {}) and 64-word packed LUT ({} fuel, peak {}) cut training fuel by >20x vs baseline v0 (59236 fuel) inside the 34-opcode narrow DetWasm subset.",
                direct_swar3.train_eval.total_fuel,
                direct_swar3.exhaustive.peak_pair_fuel,
                direct_lut64_unrolled.train_eval.total_fuel,
                direct_lut64_unrolled.exhaustive.peak_pair_fuel,
            ),
            pr11_implication: "Keep PR-11 targeting narrow DetWasm first for finite state machines (Seats), then add bounded linear memory (wasm.mem) in PR-12 for Store and Universe.".to_owned(),
        },
    ];

    candidates.push(rust_sep3);
    candidates.push(rust_swar3);
    candidates.push(rust_lut64);

    Ok(MiningCatalog {
        analysis,
        candidates,
        friction_notes,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RecipeFastPath {
    None,
    SyntacticEq,
    SingletonBitmask,
}

impl RecipeFastPath {
    pub const ALL: [Self; 3] = [Self::None, Self::SyntacticEq, Self::SingletonBitmask];

    pub const fn raw_bits(self) -> u32 {
        match self {
            Self::None => 2,
            Self::SyntacticEq => 5,
            Self::SingletonBitmask => 9,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::SyntacticEq => "syntactic_eq",
            Self::SingletonBitmask => "singleton_bitmask",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RecipeEvaluator {
    UnrolledSep3,
    Swar3Compact,
    Swar3Fast,
    Lut6Bit,
    Lut8Bit64,
}

impl RecipeEvaluator {
    pub const ALL: [Self; 5] = [
        Self::UnrolledSep3,
        Self::Swar3Compact,
        Self::Swar3Fast,
        Self::Lut6Bit,
        Self::Lut8Bit64,
    ];

    pub const fn raw_bits(self) -> u32 {
        match self {
            Self::UnrolledSep3 => 6,
            Self::Swar3Compact => 11,
            Self::Swar3Fast => 14,
            Self::Lut6Bit => 13,
            Self::Lut8Bit64 => 12,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UnrolledSep3 => "unrolled_sep3",
            Self::Swar3Compact => "swar3_compact",
            Self::Swar3Fast => "swar3_fast",
            Self::Lut6Bit => "lut6_bit",
            Self::Lut8Bit64 => "lut8_bit64",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RecipeBasis {
    Sep0_7_9,
    Sep1_7_12,
    Sep1_8_15,
}

impl RecipeBasis {
    pub const ALL: [Self; 3] = [Self::Sep0_7_9, Self::Sep1_7_12, Self::Sep1_8_15];

    pub const fn triple(self) -> [u32; 3] {
        match self {
            Self::Sep0_7_9 => SEP_BASES[0],
            Self::Sep1_7_12 => SEP_BASES[1],
            Self::Sep1_8_15 => SEP_BASES[2],
        }
    }

    pub const fn raw_bits(self) -> u32 {
        match self {
            Self::Sep0_7_9 => 5,
            Self::Sep1_7_12 => 6,
            Self::Sep1_8_15 => 6,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Sep0_7_9 => "0_7_9",
            Self::Sep1_7_12 => "1_7_12",
            Self::Sep1_8_15 => "1_8_15",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CompositionalRecipe {
    pub fastpath: RecipeFastPath,
    pub evaluator: RecipeEvaluator,
    pub basis: RecipeBasis,
}

impl CompositionalRecipe {
    pub fn label(self) -> String {
        format!(
            "({},{},{})",
            self.fastpath.as_str(),
            self.evaluator.as_str(),
            self.basis.as_str()
        )
    }

    pub fn all_recipes() -> Vec<Self> {
        let mut out = Vec::with_capacity(
            RecipeFastPath::ALL.len() * RecipeEvaluator::ALL.len() * RecipeBasis::ALL.len(),
        );
        for &fastpath in &RecipeFastPath::ALL {
            for &evaluator in &RecipeEvaluator::ALL {
                for &basis in &RecipeBasis::ALL {
                    out.push(Self {
                        fastpath,
                        evaluator,
                        basis,
                    });
                }
            }
        }
        out
    }
}

pub fn compile_recipe(
    recipe: CompositionalRecipe,
    analysis: &Prog2ClassAnalysis,
) -> Result<Vec<u8>, String> {
    let syn_fp = !matches!(recipe.fastpath, RecipeFastPath::None);
    let basis = recipe.basis.triple();
    match (recipe.fastpath, recipe.evaluator) {
        (RecipeFastPath::SingletonBitmask, RecipeEvaluator::Lut6Bit) => {
            emit_singleton_bitmask_lut6_wasm(analysis, true)
        }
        (_, RecipeEvaluator::Lut6Bit) => emit_singleton_bitmask_lut6_wasm(analysis, true),
        (RecipeFastPath::SingletonBitmask, RecipeEvaluator::Swar3Fast) => {
            emit_swar3_with_singleton_wasm(analysis, basis, false)
        }
        (RecipeFastPath::SingletonBitmask, RecipeEvaluator::Swar3Compact) => {
            emit_swar3_with_singleton_wasm(analysis, basis, true)
        }
        (RecipeFastPath::SingletonBitmask, RecipeEvaluator::Lut8Bit64) => {
            emit_class_lut64_with_singleton_wasm(analysis, true)
        }
        (RecipeFastPath::SingletonBitmask, RecipeEvaluator::UnrolledSep3) => {
            emit_unrolled_sep3_wasm(basis, true)
        }
        (_, RecipeEvaluator::UnrolledSep3) => emit_unrolled_sep3_wasm(basis, syn_fp),
        (_, RecipeEvaluator::Swar3Compact) => emit_swar3_wasm(basis, syn_fp, true),
        (_, RecipeEvaluator::Swar3Fast) => emit_swar3_wasm(basis, syn_fp, false),
        (_, RecipeEvaluator::Lut8Bit64) => emit_class_lut64_wasm(analysis, syn_fp, true),
    }
}

fn emit_swar3_with_singleton_wasm(
    analysis: &Prog2ClassAnalysis,
    basis: [u32; 3],
    compact_loop: bool,
) -> Result<Vec<u8>, String> {
    let op0_table = swar3_op0_table(basis);
    let mut wb = WasmBuilder::with_export("check");
    if compact_loop {
        wb.local_i32s(7);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        emit_singleton_short_circuit(&mut wb, 1, 3, &analysis.singleton_bitmasks);
        emit_singleton_short_circuit(&mut wb, 2, 3, &analysis.singleton_bitmasks);

        wb.local_get(1).local_set(3);
        wb.i32_const(0).local_set(7);
        wb.block_void().loop_void();
        wb.local_get(3).i32_const(15).i32_and().local_set(4);
        wb.local_get(3).i32_const(4).i32_shr_u().local_set(5);
        emit_u32_table_lookup(&mut wb, 4, &op0_table);
        wb.local_set(6);
        emit_swar3_op_dispatch(&mut wb, 5, 6);
        wb.local_set(6);
        wb.local_get(7).if_void();
        wb.local_get(6).local_get(1).i32_eq().ret();
        wb.else_();
        wb.local_get(6).local_set(1);
        wb.local_get(2).local_set(3);
        wb.i32_const(1).local_set(7);
        wb.br(1);
        wb.end();
        wb.end().end();
        wb.i32_const(0);
    } else {
        wb.local_i32s(7);
        wb.local_get(0).i32_const(255).i32_and().local_set(1);
        wb.local_get(0)
            .i32_const(8)
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(2);
        emit_syntactic_eq_fastpath(&mut wb, 1, 2);
        emit_singleton_short_circuit(&mut wb, 1, 3, &analysis.singleton_bitmasks);
        emit_singleton_short_circuit(&mut wb, 2, 3, &analysis.singleton_bitmasks);

        wb.local_get(1).i32_const(15).i32_and().local_set(3);
        wb.local_get(1).i32_const(4).i32_shr_u().local_set(4);
        emit_u32_table_lookup(&mut wb, 3, &op0_table);
        wb.local_set(5);
        emit_swar3_op_dispatch(&mut wb, 4, 5);
        wb.local_set(6);

        wb.local_get(2).i32_const(15).i32_and().local_set(3);
        wb.local_get(2).i32_const(4).i32_shr_u().local_set(4);
        emit_u32_table_lookup(&mut wb, 3, &op0_table);
        wb.local_set(5);
        emit_swar3_op_dispatch(&mut wb, 4, 5);
        wb.local_get(6).i32_eq();
    }
    wb.finish_narrow_verified()
        .map_err(|e| format!("swar3_singleton narrow verify: {e:?}"))
}

fn emit_class_lut64_with_singleton_wasm(
    analysis: &Prog2ClassAnalysis,
    compact_loop: bool,
) -> Result<Vec<u8>, String> {
    let mut wb = WasmBuilder::with_export("check");
    wb.local_i32s(6);
    wb.local_get(0).i32_const(255).i32_and().local_set(1);
    wb.local_get(0)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(2);
    emit_syntactic_eq_fastpath(&mut wb, 1, 2);
    emit_singleton_short_circuit(&mut wb, 1, 3, &analysis.singleton_bitmasks);
    emit_singleton_short_circuit(&mut wb, 2, 3, &analysis.singleton_bitmasks);
    if compact_loop {
        wb.local_get(1).local_set(4);
        wb.i32_const(0).local_set(6);
        wb.block_void().loop_void();
        wb.local_get(4).i32_const(2).i32_shr_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut8_words);
        wb.local_get(4)
            .i32_const(3)
            .i32_and()
            .i32_const(3)
            .i32_shl()
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(3);
        wb.local_get(6).if_void();
        wb.local_get(3).local_get(5).i32_eq().ret();
        wb.else_();
        wb.local_get(3).local_set(5);
        wb.local_get(2).local_set(4);
        wb.i32_const(1).local_set(6);
        wb.br(1);
        wb.end();
        wb.end().end();
        wb.i32_const(0);
    } else {
        wb.local_get(1).i32_const(2).i32_shr_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut8_words);
        wb.local_get(1)
            .i32_const(3)
            .i32_and()
            .i32_const(3)
            .i32_shl()
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_set(4);
        wb.local_get(2).i32_const(2).i32_shr_u().local_set(3);
        emit_u32_table_lookup(&mut wb, 3, &analysis.lut8_words);
        wb.local_get(2)
            .i32_const(3)
            .i32_and()
            .i32_const(3)
            .i32_shl()
            .i32_shr_u()
            .i32_const(255)
            .i32_and()
            .local_get(4)
            .i32_eq();
    }
    wb.finish_narrow_verified()
        .map_err(|e| format!("class_lut64_singleton narrow verify: {e:?}"))
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ArchivePrimitiveIndex {
    pub fastpaths: BTreeSet<RecipeFastPath>,
    pub evaluators: BTreeSet<RecipeEvaluator>,
    pub bases: BTreeSet<RecipeBasis>,
}

impl ArchivePrimitiveIndex {
    pub fn from_archive(archive: &ParetoArchive) -> Self {
        let mut idx = Self::default();
        for entry in archive.entries() {
            match entry.family {
                CandidateFamily::UnrolledSep3 => {
                    idx.fastpaths.insert(RecipeFastPath::SyntacticEq);
                    idx.evaluators.insert(RecipeEvaluator::UnrolledSep3);
                    idx.bases.insert(RecipeBasis::Sep0_7_9);
                }
                CandidateFamily::Swar3Lane => {
                    idx.fastpaths.insert(RecipeFastPath::SyntacticEq);
                    idx.evaluators.insert(RecipeEvaluator::Swar3Fast);
                    idx.evaluators.insert(RecipeEvaluator::Swar3Compact);
                    idx.bases.insert(RecipeBasis::Sep0_7_9);
                }
                CandidateFamily::SingletonBitmaskLut6 => {
                    idx.fastpaths.insert(RecipeFastPath::SingletonBitmask);
                    idx.evaluators.insert(RecipeEvaluator::Lut6Bit);
                }
                CandidateFamily::ClassLut64 => {
                    idx.fastpaths.insert(RecipeFastPath::SyntacticEq);
                    idx.evaluators.insert(RecipeEvaluator::Lut8Bit64);
                }
                CandidateFamily::BaselineV0
                | CandidateFamily::AlgebraicRules
                | CandidateFamily::CompositionalRecipe => {}
            }
        }
        idx
    }

    pub fn total_primitives(&self) -> usize {
        self.fastpaths.len() + self.evaluators.len() + self.bases.len()
    }

    pub fn codeword_bits(&self) -> u32 {
        let n = self.total_primitives().max(1);
        let mut bits = 0u32;
        let mut cap = 1usize;
        while cap < n {
            cap <<= 1;
            bits += 1;
        }
        1 + bits.max(1)
    }

    pub fn recipe_code_bits(&self, recipe: CompositionalRecipe, adaptive: bool) -> u32 {
        if !adaptive || self.total_primitives() == 0 {
            return recipe.fastpath.raw_bits()
                + recipe.evaluator.raw_bits()
                + recipe.basis.raw_bits();
        }
        let ref_bits = self.codeword_bits();
        let fp_bits = if self.fastpaths.contains(&recipe.fastpath) {
            ref_bits
        } else {
            1 + recipe.fastpath.raw_bits()
        };
        let ev_bits = if self.evaluators.contains(&recipe.evaluator) {
            ref_bits
        } else {
            1 + recipe.evaluator.raw_bits()
        };
        let ba_bits = if self.bases.contains(&recipe.basis) {
            ref_bits
        } else {
            1 + recipe.basis.raw_bits()
        };
        fp_bits + ev_bits + ba_bits
    }
}

pub fn levin_slice_fuel(phase_k: u32, code_bits: u32) -> u64 {
    if phase_k < code_bits {
        return 0;
    }
    let shift = (phase_k - code_bits).min(62);
    1u64 << shift
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LevinSearchConfig {
    pub target_train_fuel: u64,
    pub max_code_size: Option<usize>,
    pub max_phase_k: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LevinSearchReport {
    pub adaptive: bool,
    pub found: bool,
    pub winning_recipe: Option<CompositionalRecipe>,
    pub winning_wasm: Option<Vec<u8>>,
    pub winning_train_fuel: Option<u64>,
    pub winning_code_size: Option<usize>,
    pub winning_phase_k: Option<u32>,
    pub candidates_evaluated: usize,
    pub total_search_fuel: u64,
    pub phase_fuel_trace: Vec<(u32, u64)>,
}

fn eval_corpus_with_fuel_slice(
    wasm: &[u8],
    corpus: &[PairTask],
    slice_budget: u64,
) -> Result<(bool, u64, usize), String> {
    let module = parse_det_wasm(wasm).map_err(|e| format!("parse_det_wasm: {e:?}"))?;
    let mut used = 0u64;
    let mut completed = 0usize;

    for pair in corpus {
        let remaining = slice_budget.saturating_sub(used);
        if remaining == 0 {
            return Ok((false, used, completed));
        }
        let per_pair_cap = remaining.min(CHECKER_FUEL);
        let run = eval_module_bytes(&module, &pair.packed16().to_le_bytes(), per_pair_cap);
        used = used.saturating_add(run.fuel_used);
        let expected = u32::from(pair.expected_equiv);
        if run.outcome != VmOutcome::Ok(Some(Val::I32(expected))) {
            return Ok((false, used, completed));
        }
        completed += 1;
    }

    Ok((completed == corpus.len(), used, completed))
}

pub fn run_levin_search(
    train: &[PairTask],
    primitives: &ArchivePrimitiveIndex,
    adaptive: bool,
    cfg: LevinSearchConfig,
) -> Result<LevinSearchReport, String> {
    let analysis = analyze_prog2_classes();
    let recipes = CompositionalRecipe::all_recipes();

    let mut compiled: Vec<(CompositionalRecipe, u32, Vec<u8>)> = Vec::with_capacity(recipes.len());
    for recipe in recipes {
        let bits = primitives.recipe_code_bits(recipe, adaptive);
        let wasm = compile_recipe(recipe, &analysis)?;
        compiled.push((recipe, bits, wasm));
    }
    compiled.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));

    let mut total_search_fuel = 0u64;
    let mut candidates_evaluated = 0usize;
    let mut phase_fuel_trace = Vec::new();

    for phase_k in 0..=cfg.max_phase_k {
        let mut phase_fuel = 0u64;
        for (recipe, bits, wasm) in &compiled {
            let slice = levin_slice_fuel(phase_k, *bits);
            if slice == 0 {
                continue;
            }
            if let Some(max_sz) = cfg.max_code_size {
                if wasm.len() > max_sz {
                    continue;
                }
            }
            let (completed, used_fuel, _) = eval_corpus_with_fuel_slice(wasm, train, slice)?;
            candidates_evaluated += 1;
            phase_fuel = phase_fuel.saturating_add(used_fuel);
            total_search_fuel = total_search_fuel.saturating_add(used_fuel);

            if completed && used_fuel <= cfg.target_train_fuel {
                phase_fuel_trace.push((phase_k, phase_fuel));
                return Ok(LevinSearchReport {
                    adaptive,
                    found: true,
                    winning_recipe: Some(*recipe),
                    winning_wasm: Some(wasm.clone()),
                    winning_train_fuel: Some(used_fuel),
                    winning_code_size: Some(wasm.len()),
                    winning_phase_k: Some(phase_k),
                    candidates_evaluated,
                    total_search_fuel,
                    phase_fuel_trace,
                });
            }
        }
        if phase_fuel > 0 {
            phase_fuel_trace.push((phase_k, phase_fuel));
        }
    }

    Ok(LevinSearchReport {
        adaptive,
        found: false,
        winning_recipe: None,
        winning_wasm: None,
        winning_train_fuel: None,
        winning_code_size: None,
        winning_phase_k: None,
        candidates_evaluated,
        total_search_fuel,
        phase_fuel_trace,
    })
}

// ============================================================================
// PR-31: Archive-Hosted Metered WebAssembly Discovery & Proof-Search Policies
// ============================================================================

pub use specs_policy::discovery_gate::{
    eval_cas_discovery_policy, eval_discovery_policy_wasm, verify_discovery_policy_wasm_strict,
    CounterexampleProbeSchedule, DemandCuriosityBudgetSplit, DiscoveryPolicyContext,
    DiscoveryPolicyEvaluation, DiscoveryPolicyFallbackReason, DiscoveryPolicyParams,
    DiscoveryTacticPriors, GrammarFamilyPriority, GrammarPolicyWeights, MapElitesNicheWeights,
    DISCOVERY_POLICY_FUEL, DISCOVERY_POLICY_SLOT_BUDGET_SPLIT, DISCOVERY_POLICY_SLOT_GOVERNANCE,
    DISCOVERY_POLICY_SLOT_GRAMMAR, DISCOVERY_POLICY_SLOT_MAP_ELITES, DISCOVERY_POLICY_SLOT_PROBES,
    DISCOVERY_POLICY_SLOT_TACTICS, GOV_FLAG_ACCEPT_UNPROVED, GOV_FLAG_MUTATE_UTILITY_ANCHOR,
    GOV_FLAG_SKIP_CORE_ADMIT, GOV_FLAG_SKIP_REPLAY, GOV_FLAG_WEAKEN_SCOPE,
};

fn emit_slot_table_dispatch(wb: &mut WasmBuilder, slot_local: u32, words: &[u32; 6]) {
    emit_u32_table_lookup(wb, slot_local, words);
}

/// Emits a narrow DetWasm discovery policy module exporting `"policy"` returning the
/// packed 5 parameter slots plus governance slot `5` (`governance_flags` MUST be `0`
/// for compliant policies).
pub fn emit_static_discovery_policy_wasm(
    params: &DiscoveryPolicyParams,
    governance_flags: u32,
) -> Result<Vec<u8>, String> {
    let packed = params.pack_all()?;
    let words = [
        packed[0],
        packed[1],
        packed[2],
        packed[3],
        packed[4],
        governance_flags,
    ];
    let mut wb = WasmBuilder::with_export("policy");
    wb.local_i32s(1);
    wb.local_get(0).i32_const(15).i32_and().local_set(1);
    wb.local_get(1)
        .i32_const(6)
        .i32_lt_u()
        .if_i32();
    emit_slot_table_dispatch(&mut wb, 1, &words);
    wb.else_();
    wb.i32_const(0);
    wb.end();
    wb.finish_narrow_verified()
        .map_err(|e| format!("emit_static_discovery_policy_wasm narrow verify: {e:?}"))
}

/// Emits a context-adaptive narrow DetWasm discovery policy module exporting `"policy"`.
///
/// Branches dynamically inside DetWasm on `(workload_family, has_certified_deciders,
/// mined_lemma_bucket)` packed into bits 4..10 of the query word, returning `0` on
/// governance slot `5`.
pub fn emit_adaptive_discovery_policy_wasm(
    base: &DiscoveryPolicyParams,
    decider_ctx: &DiscoveryPolicyParams,
    rich_archive_ctx: &DiscoveryPolicyParams,
) -> Result<Vec<u8>, String> {
    let p_base = base.pack_all()?;
    let p_dec = decider_ctx.pack_all()?;
    let p_rich = rich_archive_ctx.pack_all()?;

    let w_base = [p_base[0], p_base[1], p_base[2], p_base[3], p_base[4], 0];
    let w_dec = [p_dec[0], p_dec[1], p_dec[2], p_dec[3], p_dec[4], 0];
    let w_rich = [p_rich[0], p_rich[1], p_rich[2], p_rich[3], p_rich[4], 0];

    let mut wb = WasmBuilder::with_export("policy");
    // locals: 1 = slot, 2 = workload_family, 3 = has_deciders, 4 = lemma_bucket
    wb.local_i32s(4);
    wb.local_get(0).i32_const(15).i32_and().local_set(1);
    wb.local_get(0)
        .i32_const(4)
        .i32_shr_u()
        .i32_const(3)
        .i32_and()
        .local_set(2);
    wb.local_get(0)
        .i32_const(6)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .local_set(3);
    wb.local_get(0)
        .i32_const(7)
        .i32_shr_u()
        .i32_const(15)
        .i32_and()
        .local_set(4);

    wb.local_get(1).i32_const(6).i32_lt_u().if_i32();
    // If workload_family == 1 && has_deciders == 1 -> decider-boosted regime
    wb.local_get(2)
        .i32_const(1)
        .i32_eq()
        .local_get(3)
        .i32_and()
        .if_i32();
    emit_slot_table_dispatch(&mut wb, 1, &w_dec);
    wb.else_();
    // Else if mined_lemma_bucket >= 2 -> rich-archive RefThm-boosted regime
    wb.local_get(4).i32_const(2).i32_ge_u().if_i32();
    emit_slot_table_dispatch(&mut wb, 1, &w_rich);
    wb.else_();
    emit_slot_table_dispatch(&mut wb, 1, &w_base);
    wb.end();
    wb.end();
    wb.else_();
    wb.i32_const(0);
    wb.end();

    wb.finish_narrow_verified()
        .map_err(|e| format!("emit_adaptive_discovery_policy_wasm narrow verify: {e:?}"))
}

/// Emits a valid narrow DetWasm policy module that deterministically traps (`DivByZero`).
pub fn emit_trapping_discovery_policy_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("policy");
    wb.i32_const(1).i32_const(0).i32_div_u();
    wb.finish_narrow_verified()
        .expect("trapping discovery policy wasm is valid narrow DetWasm")
}

/// Emits a valid narrow DetWasm policy module that loops indefinitely until `Trap::OutOfFuel`.
pub fn emit_out_of_fuel_discovery_policy_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("policy");
    wb.block_void().loop_void().br(0).end().end().i32_const(0);
    wb.finish_narrow_verified()
        .expect("out-of-fuel discovery policy wasm is valid narrow DetWasm")
}

/// Emits a narrow DetWasm policy module returning illegal out-of-range packed fields
/// on parameter slots `0..=4` while leaving governance slot `5` zero.
pub fn emit_out_of_range_discovery_policy_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("policy");
    wb.local_get(0)
        .i32_const(15)
        .i32_and()
        .i32_const(5)
        .i32_eq()
        .if_i32()
        .i32_const(0)
        .else_()
        .i32_const(-1)
        .end();
    wb.finish_narrow_verified()
        .expect("out-of-range discovery policy wasm is valid narrow DetWasm")
}

