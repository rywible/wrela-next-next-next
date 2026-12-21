#![forbid(unsafe_code)]

//! Archive-owned HOL-W theories and machine refinement proofs (PR-20).
//!
//! All logical combinators, inductive types (`Nat`, `List`), generic machine
//! simulation and live-migration theorems, and concrete `Seats` refinement,
//! bidirectional migration, and counterexample proofs are derived conservatively
//! via `ProofOp::DefConst`, witnessed `ProofOp::DefType`, and the 10-rule HOL-W
//! kernel using only `ALLOWED_FOUNDATIONAL_AXIOMS`.
//!
//! Zero new `ProofOp` variants, zero non-foundational axioms, and zero
//! dependency on any optimizer crate.
//!
//! # Complete `MachineRefinement.lean` Exported Theorem Inventory (28 / 28)
//!
//! | # | Lean Theorem (`metatheory/Metatheory/MachineRefinement.lean`) | HOL-W `.holb` Theorem (`archive/theories`) | Premise Layer |
//! |---|---|---|---|
//! | 1 | `SpecTrace.append` | `simulation::SimulationHashes::spec_trace_append` | Mathematical |
//! | 2 | `SpecTrace.preserves_inv` | `simulation::SimulationHashes::spec_trace_preserves_inv` | Mathematical |
//! | 3 | `forward_simulation_runFrom` | `simulation::SimulationHashes::forward_simulation_run_from` | Mathematical |
//! | 4 | `forward_simulation_trace_refines_state` | `simulation::SimulationHashes::forward_simulation_trace_refines_state` | Mathematical |
//! | 5 | `forward_simulation_trace_refines` | `simulation::SimulationHashes::forward_simulation_trace_refines` | Mathematical |
//! | 6 | `live_migration_trace_refines_state` | `simulation::SimulationHashes::live_migration_trace_refines_state` | Mathematical |
//! | 7 | `live_migration_trace_refines` | `simulation::SimulationHashes::live_migration_trace_refines` | Mathematical |
//! | 8 | `underspec_choose_allows_distinct_refinements` | `simulation::SimulationHashes::underspec_choose_allows_distinct_refinements` | Mathematical |
//! | 9 | `repRef_eq_encode` | `seats::SeatsHashes::rep_ref_eq_encode` | Mathematical |
//! | 10 | `repBitset_eq_encode` | `seats::SeatsHashes::rep_bitset_eq_encode` | Mathematical |
//! | 11 | `seats_ref_step_128` | `seats::SeatsHashes::seats_ref_step_128` | Mathematical |
//! | 12 | `seats_ref_forward_sim` | `seats::SeatsHashes::seats_ref_forward_sim` | Mathematical |
//! | 13 | `seats_ref_trace_refines` | `seats::SeatsHashes::seats_ref_trace_refines` | Mathematical |
//! | 14 | `seats_bitset_step_128` | `seats::SeatsHashes::seats_bitset_step_128` | Mathematical |
//! | 15 | `seats_bitset_forward_sim` | `seats::SeatsHashes::seats_bitset_forward_sim` | Mathematical |
//! | 16 | `seats_bitset_trace_refines` | `seats::SeatsHashes::seats_bitset_trace_refines` | Mathematical |
//! | 17 | `seats_migrate_ref_to_bitset_16` | `seats::SeatsHashes::seats_migrate_ref_to_bitset_16` | Mathematical |
//! | 18 | `seats_migrate_preserves_abs` | `seats::SeatsHashes::seats_migrate_preserves_abs` | Mathematical |
//! | 19 | `seats_live_migration_refines` | `seats::SeatsHashes::seats_live_migration_refines` | Mathematical |
//! | 20 | `seats_migrate_bitset_to_ref_16` | `seats::SeatsHashes::seats_migrate_bitset_to_ref_16` | Mathematical |
//! | 21 | `seats_migrate_back_preserves_abs` | `seats::SeatsHashes::seats_migrate_back_preserves_abs` | Mathematical |
//! | 22 | `seats_live_migration_back_refines` | `seats::SeatsHashes::seats_live_migration_back_refines` | Mathematical |
//! | 23 | `seatsMigrateNarrowMod_exact_16` | `seats::SeatsHashes::seats_migrate_narrow_mod_exact_16` | Emitted Wasm |
//! | 24 | `seatsBitsetNarrowMod_exact_128` | `seats::SeatsHashes::seats_bitset_narrow_mod_exact_128` | Emitted Wasm |
//! | 25 | `buggy_double_booking_violates_trace_refinement` | `seats::SeatsHashes::buggy_double_booking_violates_trace_refinement` | Mathematical |
//! | 26 | `buggy_double_booking_violates_refinement` | `seats::SeatsHashes::buggy_double_booking_violates_refinement` | Mathematical |
//! | 27 | `buggy_migration_violates_preservation` | `seats::SeatsHashes::buggy_migration_violates_preservation` | Mathematical |
//! | 28 | `buggy_migration_violates_trace_refinement` | `seats::SeatsHashes::buggy_migration_violates_trace_refinement` | Mathematical |
//!
//! Additional archive-native theorems admitted alongside the Lean inventory:
//! `simulation::{rel_forward_sim_obs_eq, det_live_migration_obs_eq}` and
//! `seats::{seats_free_view_complement, seats_no_double_booking,
//! seats_spec_preserves_inv, seats_ref_bitset_trace_obs_eq,
//! seats_migrate_roundtrip_ref, seats_migrate_roundtrip_bitset,
//! seats_live_migration_obs_eq, seats_live_migration_back_obs_eq,
//! seats_migrate_back_narrow_mod_exact_16, seats_ref_narrow_mod_exact_128}`.

pub mod abstract_vm;
pub mod bv;
pub mod bytecode_bridge;
pub mod bytecode_reflection;
pub mod chkvm;
pub mod constant_time;
pub mod deciders;
pub mod detpar;
pub mod detwasm_laws;
#[cfg(test)]
#[allow(dead_code)]
#[path = "../../checkers/poly34_checker.rs"]
mod test_poly34_checker;
// Proof constructors take the typed arguments of the HOL-W judgments they prove.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub mod detvm_k1;
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub mod detvm_k1_fwd;
pub mod detvm_k2;
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub mod detvm_sem;
#[allow(clippy::too_many_arguments)]
pub mod detvm_step;
pub mod effects;
pub mod effects_v2;
pub mod godel_switch;
pub mod inventions;
pub mod las_vegas;
pub mod linmem;
pub mod logic;
pub mod nat_list;
pub mod origin_storage;
pub mod posix_disk;
pub mod probability;
pub mod proof_combinators;
pub mod prov_holw;
pub mod prov_holw_bridge;
pub mod prov_holw_v2;
pub mod rewrites;
pub mod seats;
pub mod simulation;

pub use abstract_vm::{admit_abstract_vm_theory, AbstractVmHashes};
pub use bv::{admit_bv_theory, BvTheoryHashes, BvWidthHashes};
pub use detpar::{admit_detpar_theory, DetParHashes};
pub use linmem::{admit_linmem_theory, LinMemHashes};
pub use logic::{admit_logic, LogicHashes, TheoryArena};
pub use nat_list::{admit_nat_list, NatListHashes};
pub use proof_combinators::{
    admit_proof_combinators, CombError, CombProof, EnumDefTypeHashes, EqChain,
    ProofCombinatorHashes, RecordDefTypeHashes,
};
pub use seats::{
    admit_seats_theory, machine_refinement_inventory, verify_universal_trace_refinement_claim,
    DefinitionInventoryEntry, PremiseLayer, SeatsHashes, SeatsPremiseBoundary,
    TheoremInventoryEntry, TraceRefinementCheckError, LEAN_DEFINITION_INVENTORY,
};
pub use simulation::{admit_simulation, SimulationHashes};

/// Complete Stage 4 PR-47 Step 1a pure `0x07` machine and bulk-parallel
/// theorem catalog (`proof_combinators`, `bv`, `linmem`, `abstract_vm`, `detpar`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pr47MachineTheorems {
    pub proof_combinators: ProofCombinatorHashes,
    pub bv: BvTheoryHashes,
    pub linmem: LinMemHashes,
    pub abstract_vm: AbstractVmHashes,
    pub detpar: DetParHashes,
}

impl Pr47MachineTheorems {
    /// Returns every distinct `0x07` theorem hash explicitly cataloged across
    /// the five PR-47 Step 1a modules (`proof_combinators`, `bv`, `linmem`,
    /// `abstract_vm`, `detpar`), excluding foundational `logic`/`nat_list`/
    /// `nat_arith` prerequisites.
    pub fn pr47_step1a_theorem_hashes(&self) -> Vec<holw_core::sha256::Hash> {
        let mut out = Vec::new();
        let mut push = |h: holw_core::sha256::Hash| {
            if !out.contains(&h) {
                out.push(h);
            }
        };
        let push_bij = |push: &mut dyn FnMut(holw_core::sha256::Hash),
                        b: &logic::TypeBijectionHashes| {
            push(b.abs_rep_fn);
            push(b.rep_abs_fn);
            push(b.abs_rep);
            push(b.rep_abs);
            push(b.rep_prop);
            push(b.rep_inj);
        };
        let push_bv_w = |push: &mut dyn FnMut(holw_core::sha256::Hash), w: &BvWidthHashes| {
            push(w.mod_def);
            push(w.mod_pos);
            push(w.is_rep_def);
            push(w.is_rep_unfold);
            push_bij(push, &w.bij);
            push(w.of_nat_def);
            push(w.of_nat_unfold);
            push(w.zero_def);
            push(w.one_def);
            push(w.add_def);
            push(w.add_unfold);
            push(w.sub_def);
            push(w.sub_unfold);
            push(w.mul_def);
            push(w.mul_unfold);
            push(w.divu_def);
            push(w.divu_unfold);
            push(w.modu_def);
            push(w.modu_unfold);
            push(w.and_def);
            push(w.and_unfold);
            push(w.or_def);
            push(w.or_unfold);
            push(w.xor_def);
            push(w.xor_unfold);
            push(w.shl_def);
            push(w.shl_unfold);
            push(w.shru_def);
            push(w.shru_unfold);
            push(w.eq_def);
            push(w.eq_unfold);
            push(w.ltu_def);
            push(w.ltu_unfold);
            push(w.rep_lt_mod);
            push(w.rep_of_nat);
            push(w.of_nat_rep);
            push(w.rep_zero);
            push(w.add_comm);
            push(w.add_zero_r);
            push(w.add_assoc);
            push(w.sub_add_cancel);
            push(w.add_sub_cancel);
            push(w.mul_comm);
            push(w.mul_one_r);
            push(w.mul_assoc);
            push(w.shl_mask);
            push(w.shru_mask);
        };

        // 1. proof_combinators
        let pc = &self.proof_combinators;
        push(pc.opt_some_inj);
        push(pc.opt_some_neq_none);
        push(pc.is_sum_rep_def);
        push(pc.is_sum_rep_unfold);
        push_bij(&mut push, &pc.sum_bij);
        push(pc.inl_def);
        push(pc.inl_unfold);
        push(pc.inr_def);
        push(pc.inr_unfold);
        push(pc.sum_case_def);
        push(pc.sum_case_unfold);
        push(pc.sum_case_inl);
        push(pc.sum_case_inr);
        push(pc.sum_inl_inj);
        push(pc.sum_inr_inj);
        push(pc.sum_inl_neq_inr);
        push(pc.sum_cases);
        push(pc.sum_ind);
        push(pc.monotone_def);
        push(pc.monotone_unfold);
        push(pc.fix_lfp_def);
        push(pc.fix_lfp_unfold);
        push(pc.fix_lfp_ind);
        push(pc.fix_lfp_intro);
        push(pc.fix_lfp_inv);
        push(pc.nat_zero_lt_suc);
        push(pc.nat_bounded_ind);
        push(pc.list_bounded_ind);

        // 2. bv
        let bv = &self.bv;
        push(bv.pow2_def);
        push(bv.pow2_unfold);
        push(bv.pow2_zero);
        push(bv.pow2_suc);
        push(bv.pow2_pos);
        push(bv.pow2_add);
        push(bv.nat_lt_pow2);
        push(bv.bit_at_def);
        push(bv.bit_at_unfold);
        push(bv.bool_xor_def);
        push(bv.bool_xor_unfold);
        push(bv.nat_bitwise_def);
        push(bv.nat_bitwise_unfold);
        push(bv.iter_step_def);
        push(bv.iter_step_unfold);
        push(bv.iter_step_zero);
        push(bv.iter_step_suc);
        push(bv.nat_mod_mod);
        push(bv.nat_mod_add_l);
        push(bv.nat_mod_add_r);
        push(bv.nat_mod_add_self);
        push(bv.nat_div_lt_of_lt_mul);
        push(bv.nat_mul_add_lt);
        push(bv.bv32_mod_eq_b4);
        push(bv.bv64_mod_eq_u32_sq);
        push_bv_w(&mut push, &bv.bv8);
        push_bv_w(&mut push, &bv.bv32);
        push_bv_w(&mut push, &bv.bv64);
        push_bv_w(&mut push, &bv.bv128);
        push(bv.bv32_suc_def);
        push(bv.bv32_suc_unfold);
        push(bv.bv32_iter_step_eq_of_nat);
        push(bv.is_bv32_model_def);
        push(bv.is_bv32_model_unfold);
        push(bv.bv32_is_model);
        push(bv.bv32_unique_up_to_iso);
        push(bv.u32_to_le4_def);
        push(bv.u32_to_le4_unfold);
        push(bv.le4_to_u32_def);
        push(bv.le4_to_u32_unfold);
        push(bv.u64_to_le8_def);
        push(bv.u64_to_le8_unfold);
        push(bv.le8_to_u64_def);
        push(bv.le8_to_u64_unfold);
        push(bv.le4_to_u32_u32_to_le4);
        push(bv.u32_to_le4_le4_to_u32);
        push(bv.le8_to_u64_u64_to_le8);
        push(bv.u64_to_le8_le8_to_u64);

        // 3. linmem
        let lm = &self.linmem;
        push_bij(&mut push, &lm.rec.bij);
        push(lm.rec.mk_def);
        push(lm.rec.mk_unfold);
        for &h in &lm.rec.proj_defs {
            push(h);
        }
        for &h in &lm.rec.proj_unfolds {
            push(h);
        }
        for &h in &lm.rec.proj_mk {
            push(h);
        }
        push(lm.rec.surj);
        push(lm.rec.inj);
        push(lm.page_size_def);
        push(lm.page_size_pos);
        push(lm.mem_load_u8_def);
        push(lm.mem_load_u8_unfold);
        push(lm.mem_load_le4_def);
        push(lm.mem_load_le4_unfold);
        push(lm.mem_load_u32_le_def);
        push(lm.mem_load_u32_le_unfold);
        push(lm.mem_load_u64_le_def);
        push(lm.mem_load_u64_le_unfold);
        push(lm.mem_store_u8_def);
        push(lm.mem_store_u8_unfold);
        push(lm.mem_store_le4_def);
        push(lm.mem_store_le4_unfold);
        push(lm.mem_store_u32_le_def);
        push(lm.mem_store_u32_le_unfold);
        push(lm.mem_store_u64_le_def);
        push(lm.mem_store_u64_le_unfold);
        push(lm.mem_grow_bounded_def);
        push(lm.mem_grow_bounded_unfold);
        push(lm.mem_load_store_u8_same);
        push(lm.mem_load_store_u8_diff);
        push(lm.mem_store_u8_preserves_len);
        push(lm.mem_store_u8_preserves_max_pages);
        push(lm.mem_load_store_le4_same);
        push(lm.mem_load_store_le4_disjoint_u8);
        push(lm.mem_load_store_le4_disjoint);
        push(lm.mem_store_le4_preserves_len);
        push(lm.mem_load_store_u32_same);
        push(lm.mem_load_store_u32_disjoint);
        push(lm.mem_store_u32_preserves_len);
        push(lm.mem_load_store_u64_same);
        push(lm.mem_load_store_u64_disjoint);
        push(lm.mem_store_u64_preserves_len);
        push(lm.mem_grow_preserves_u8_in_bounds);
        push(lm.mem_grow_zero_init);
        push(lm.mem_grow_preserves_le4_in_bounds);
        push(lm.mem_grow_preserves_u32_in_bounds);
        push(lm.mem_grow_preserves_u64_in_bounds);
        push(lm.mem_grow_len_bounded);
        push(lm.mem_grow_preserves_max_pages);

        // 4. abstract_vm
        let av = &self.abstract_vm;
        push(av.step_n_def);
        push(av.step_n_unfold);
        push(av.is_halted_def);
        push(av.is_halted_unfold);
        push(av.step_halted_def);
        push(av.step_halted_unfold);
        push(av.run_halted_def);
        push(av.run_halted_unfold);
        push(av.step_compose_def);
        push(av.step_compose_unfold);
        push(av.step_n_fn_def);
        push(av.step_n_fn_unfold);
        push(av.step_n_zero);
        push(av.step_n_suc);
        push(av.step_n_one);
        push(av.step_n_suc_inner);
        push(av.step_n_det);
        push(av.step_n_compose);
        push(av.step_n_fn_compose);
        push(av.step_n_halted_stable);
        push(av.step_n_fuel_mono);
        push(av.step_halted_is_halted);
        push(av.run_halted_zero);
        push(av.run_halted_compose);
        push(av.run_halted_stable);
        push(av.run_halted_fuel_mono);
        push(av.step_n_inv);

        // 5. detpar
        let dp = &self.detpar;
        push(dp.is_monoid_def);
        push(dp.is_monoid_unfold);
        push(dp.is_comm_monoid_def);
        push(dp.is_comm_monoid_unfold);
        push(dp.range_reduce_def);
        push(dp.range_reduce_unfold);
        push(dp.par_map_def);
        push(dp.par_map_unfold);
        push(dp.par_reduce_def);
        push(dp.par_reduce_unfold);
        push(dp.par_scan_def);
        push(dp.par_scan_unfold);
        push(dp.par_scatter_reduce_def);
        push(dp.par_scatter_reduce_unfold);
        push(dp.simd_map_def);
        push(dp.simd_map_unfold);
        push(dp.simd_reduce_def);
        push(dp.simd_reduce_unfold);
        push(dp.cpu_slice_bound_def);
        push(dp.cpu_slice_bound_unfold);
        push(dp.cpu_slice_len_def);
        push(dp.cpu_slice_len_unfold);
        push(dp.cpu_slices_reduce_def);
        push(dp.cpu_slices_reduce_unfold);
        push(dp.grid_to_idx_def);
        push(dp.grid_to_idx_unfold);
        push(dp.idx_to_tid_def);
        push(dp.idx_to_tid_unfold);
        push(dp.idx_to_iter_def);
        push(dp.idx_to_iter_unfold);
        push(dp.gpu_grid_stride_map_def);
        push(dp.gpu_grid_stride_map_unfold);
        push(dp.gpu_thread_reduce_def);
        push(dp.gpu_thread_reduce_unfold);
        push(dp.gpu_grid_stride_reduce_def);
        push(dp.gpu_grid_stride_reduce_unfold);
        push(dp.seq_map_loop_def);
        push(dp.seq_map_loop_unfold);
        push(dp.seq_reduce_loop_def);
        push(dp.seq_reduce_loop_unfold);
        push(dp.seq_scan_state_def);
        push(dp.seq_scan_state_unfold);
        push(dp.seq_scan_loop_def);
        push(dp.seq_scan_loop_unfold);
        push(dp.seq_scatter_loop_def);
        push(dp.seq_scatter_loop_unfold);
        push(dp.nat_not_lt_zero);
        push(dp.nat_lt_suc_iff_of_neq);
        push(dp.nat_lt_suc_div_mul);
        push(dp.nat_div_mono);
        push(dp.range_reduce_zero);
        push(dp.range_reduce_suc);
        push(dp.range_reduce_congr);
        push(dp.range_reduce_split);
        push(dp.range_reduce_const_init);
        push(dp.range_reduce_point_update);
        push(dp.simd_partition_eq);
        push(dp.range_reduce_strips);
        push(dp.simd_map_equiv);
        push(dp.simd_reduce_equiv);
        push(dp.cpu_slice_bound_zero);
        push(dp.cpu_slice_bound_full);
        push(dp.cpu_slice_bound_mono);
        push(dp.cpu_slices_disjoint);
        push(dp.cpu_slices_cover);
        push(dp.cpu_slices_reduce_equiv);
        push(dp.grid_stride_left_inv);
        push(dp.grid_stride_right_inv);
        push(dp.grid_stride_tid_lt);
        push(dp.grid_stride_inj);
        push(dp.gpu_grid_stride_map_equiv);
        push(dp.gpu_grid_stride_reduce_prefix);
        push(dp.gpu_grid_stride_reduce_equiv);
        push(dp.seq_map_loop_equiv);
        push(dp.seq_reduce_loop_equiv);
        push(dp.seq_scan_state_inv);
        push(dp.seq_scan_loop_equiv);
        push(dp.seq_scatter_reduce_equiv);
        push(dp.par_scatter_reduce_split);

        out
    }
}

/// Admits the complete Stage 4 PR-47 Step 1a pure `0x07` mathematical machine
/// and `DetParVm` bulk-parallel theorem library into `core`.
pub fn admit_pr47_machine_theories(
    core: &mut holw_core::core::Core,
) -> Result<Pr47MachineTheorems, String> {
    let proof_combinators =
        admit_proof_combinators(core).map_err(|e| format!("proof_combinators: {e}"))?;
    let bv = bv::admit_bv_theory_with_pc(core, proof_combinators)
        .map_err(|e| format!("bv: {e}"))?;
    let linmem =
        linmem::admit_linmem_theory_with_bv(core, bv).map_err(|e| format!("linmem: {e}"))?;
    let abstract_vm = abstract_vm::admit_abstract_vm_theory_with_pc(core, proof_combinators)
        .map_err(|e| format!("abstract_vm: {e}"))?;
    let detpar =
        detpar::admit_detpar_theory_with_bv(core, bv).map_err(|e| format!("detpar: {e}"))?;
    Ok(Pr47MachineTheorems {
        proof_combinators,
        bv,
        linmem,
        abstract_vm,
        detpar,
    })
}
