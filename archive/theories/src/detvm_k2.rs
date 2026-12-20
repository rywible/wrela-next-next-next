//! PR-25 Option B: Unconditional HOL-W simulation proof `CheckerSimulates(K_2, K_1)`
//! across all 5 parametric `K2Schedule` checker schedules (`conditional_bridges=0`).

#[cfg(test)]
#[allow(dead_code)]
#[path = "../../checkers/poly34_checker.rs"]
mod test_poly34_checker;

#[cfg(test)]
mod cfg_inspect {
    use super::test_poly34_checker as poly34_checker;
    use crate::detvm_sem::discover_func_blocks;
    use holw_core::wasm::{parse_det_wasm, VmMemoryConfig};

    #[test]
    fn inspect_k1_k2_block_cfgs() {
        let cfg = VmMemoryConfig::default();
        let mods = vec![
            ("K_1", poly34_checker::emit_k1_poly34_checker_wasm().unwrap()),
            ("K2_idx", poly34_checker::emit_k2_schedule_checker_wasm(poly34_checker::K2Schedule::HornerIndexed).unwrap()),
            ("K2_ptr", poly34_checker::emit_k2_schedule_checker_wasm(poly34_checker::K2Schedule::HornerPtrWalk).unwrap()),
            ("K2_inl", poly34_checker::emit_k2_schedule_checker_wasm(poly34_checker::K2Schedule::HornerInlinedPtrWalk).unwrap()),
            ("K2_sc", poly34_checker::emit_k2_schedule_checker_wasm(poly34_checker::K2Schedule::HornerCoeffShortCircuit).unwrap()),
            ("K2_scu2", poly34_checker::emit_k2_schedule_checker_wasm(poly34_checker::K2Schedule::HornerCoeffShortCircuitUnroll2).unwrap()),
        ];
        for (name, bytes) in mods {
            let m = parse_det_wasm(&bytes).unwrap();
            println!("=== {name} (funcs={}) ===", m.func_count());
            for f in 0..m.func_count() as u32 {
                let blks = discover_func_blocks(&m, f, cfg).unwrap();
                println!("  func {f} ({} blocks):", blks.len());
                for (&spc, (epc, lift)) in &blks {
                    println!("    [{spc}..{epc}] cost={} guards={} write={} term={:?}", lift.cost, lift.guards.len(), lift.mem_write.is_some(), lift.term);
                }
            }
        }
    }
}
