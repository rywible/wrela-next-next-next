//! Generation 2: prove CheckerSound directly from the selected RPN bytecode.
//! No appeal to an equivalence between the two instruction schedules is needed.
use crate::detvm_k1::admit_k1_unconditional_soundness;
use crate::detvm_sem::DetVmSemHashes;
use holw_core::core::{build_register_checker_holb, Core, CoreError};
use holw_core::relation::Relationship;
use holw_core::sha256::{sha256, Hash};

pub fn admit_k2_unconditional_soundness(
    core: &mut Core,
    sem: &DetVmSemHashes,
    wasm: &[u8],
    parent_witness: Hash,
    inputs: [&[u8]; 3],
    fuel: u64,
) -> Result<Hash, CoreError> {
    let [accept, reject, fallback] = inputs;
    let hash = sha256(wasm);
    // Re-run the structural induction for this program, not the parent's
    // program. All cost, load, store and branch steps are kernel-reflected.
    let sound = admit_k1_unconditional_soundness(core, sem, hash, wasm, accept, fuel, reject, fallback)?;
    // The same primitive conjunction proof used by registration also ties the
    // new certificate to an actual theorem previously checked by the parent.
    let proof = build_register_checker_holb(sound, parent_witness)?;
    Ok(core.admit(&proof, Relationship::Theorem)?.thm_hash)
}

#[cfg(test)]
mod cfg_inspect {
    use crate::test_poly34_checker as poly34_checker;
    use crate::detvm_sem::discover_func_blocks;
    use holw_sdk::detwasm::{parse_det_wasm, VmMemoryConfig};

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
