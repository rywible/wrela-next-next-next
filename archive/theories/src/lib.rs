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

pub mod bytecode_bridge;
pub mod bytecode_reflection;
pub mod chkvm;
pub mod deciders;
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
pub mod godel_switch;
pub mod inventions;
pub mod las_vegas;
pub mod logic;
pub mod nat_list;
pub mod probability;
pub mod prov_holw;
pub mod prov_holw_v2;
pub mod rewrites;
pub mod seats;
pub mod simulation;

pub use logic::{admit_logic, LogicHashes, TheoryArena};
pub use nat_list::{admit_nat_list, NatListHashes};
pub use seats::{
    admit_seats_theory, machine_refinement_inventory, verify_universal_trace_refinement_claim,
    DefinitionInventoryEntry, PremiseLayer, SeatsHashes, SeatsPremiseBoundary,
    TheoremInventoryEntry, TraceRefinementCheckError, LEAN_DEFINITION_INVENTORY,
};
pub use simulation::{admit_simulation, SimulationHashes};
