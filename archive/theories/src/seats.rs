//! Concrete `Seats` machine refinement, bidirectional live migration, narrow
//! DetWasm verification, negative counterexample theorems, premise boundary,
//! and complete Lean-to-HOL-W theorem inventory.
//!
//! Ports Sections 3–7 of `metatheory/Metatheory/MachineRefinement.lean`
//! completely inside HOL-W with zero non-foundational axioms and zero
//! optimizer dependencies.

use std::collections::HashMap;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    AxiomSet, ConstSig, HolArena, TermId, TermKind, TypeId, TypeKind, CONST_EVAL_WASM,
};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_core::wasm::{Val, VmOutcome};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, WasmBuilder, C_AND, C_TRUE};

use crate::logic::{
    admit_or_reuse_def_const, admit_type_with_bijection, admit_unfold_eq, dest_app, mk_app2,
    mk_app3, mk_app_many, mk_c_cond, mk_c_exists, mk_c_false, mk_c_forall, mk_c_not, mk_c_or,
    mk_forall_many, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step,
    TheoryArena, TheoryProof, TypeBijectionHashes, C_COND, C_FALSE, C_FST, C_NOT, C_OR, C_PAIR, C_SND,
};
use crate::nat_list::{
    append_cons_step, append_nil_step, mk_append, mk_cons, mk_nil, register_nat_list_sigs, ty_list,
    C_CONS,
};
use crate::simulation::{
    admit_simulation, allowed_trace_unfold_step, det_live_migration_obs_eq_step,
    forward_sim_trace_refines_step, forward_sim_unfold_step, impl_run_from_cons_step,
    impl_run_from_nil_step, impl_run_unfold_step, live_migration_trace_refines_step,
    mk_allowed_trace, mk_forward_sim, mk_impl_run, mk_impl_run_from, mk_rel_forward_sim,
    mk_run_with_migration, mk_spec_trace, register_simulation_sigs, rel_forward_sim_obs_eq_step,
    rel_forward_sim_unfold_step, run_with_migration_unfold_step, spec_trace_cons_inv_step,
    ty_impl_step, ty_spec_step, SimulationHashes, C_SPEC_TRACE,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3002_0000..0x3002_00FF`)
// ============================================================================

pub const TY_SEAT: u32 = 0x3002_0000;
pub const C_ABS_SEAT: u32 = 0x3002_0001;
pub const C_REP_SEAT: u32 = 0x3002_0002;

pub const TY_SEAT_MASK: u32 = 0x3002_0003;
pub const C_ABS_MASK: u32 = 0x3002_0004;
pub const C_REP_MASK: u32 = 0x3002_0005;

pub const TY_SEATS_EVENT: u32 = 0x3002_0006;
pub const C_ABS_EVENT: u32 = 0x3002_0007;
pub const C_REP_EVENT: u32 = 0x3002_0008;

pub const TY_SEATS_REPLY: u32 = 0x3002_0009;
pub const C_ABS_REPLY: u32 = 0x3002_000A;
pub const C_REP_REPLY: u32 = 0x3002_000B;

pub const TY_REP_REF: u32 = 0x3002_000C;
pub const C_ABS_REP_REF: u32 = 0x3002_000D;
pub const C_REP_REP_REF: u32 = 0x3002_000E;

pub const TY_REP_BITSET: u32 = 0x3002_000F;
pub const C_ABS_REP_BITSET: u32 = 0x3002_0010;
pub const C_REP_REP_BITSET: u32 = 0x3002_0011;

pub const C_SEAT_0: u32 = 0x3002_0020;
pub const C_SEAT_1: u32 = 0x3002_0021;
pub const C_SEAT_2: u32 = 0x3002_0022;
pub const C_SEAT_3: u32 = 0x3002_0023;
pub const C_RESERVE: u32 = 0x3002_0024;
pub const C_RELEASE: u32 = 0x3002_0025;
pub const C_REPLY_BOOKED: u32 = 0x3002_0026;
pub const C_REPLY_BUSY: u32 = 0x3002_0027;
pub const C_REPLY_RELEASED: u32 = 0x3002_0028;

pub const C_SEAT_IN_MASK: u32 = 0x3002_0029;
pub const C_MASK_SET_BIT: u32 = 0x3002_002A;
pub const C_MASK_CLEAR_BIT: u32 = 0x3002_002B;
pub const C_SEATS_FREE_VIEW: u32 = 0x3002_002C;
pub const C_SEATS_SPEC_INIT: u32 = 0x3002_002D;
pub const C_SEATS_SPEC_INV: u32 = 0x3002_002E;
pub const C_SEATS_SPEC_STEP: u32 = 0x3002_002F;
pub const C_SEATS_SPEC_STEP_REL: u32 = 0x3002_0030;

pub const C_ENCODE_REF_WORD: u32 = 0x3002_0031;
pub const C_ABS_REF_WORD: u32 = 0x3002_0032;
pub const C_IS_VALID_REP_REF: u32 = 0x3002_0033;
pub const C_ABS_REF: u32 = 0x3002_0034;

pub const C_ENCODE_BITSET_WORD: u32 = 0x3002_0035;
pub const C_ABS_BITSET_WORD: u32 = 0x3002_0036;
pub const C_IS_VALID_REP_BITSET: u32 = 0x3002_0037;
pub const C_ABS_BITSET: u32 = 0x3002_0038;

pub const C_SEATS_REF_STEP_WORD: u32 = 0x3002_0039;
pub const C_SEATS_BITSET_STEP_WORD: u32 = 0x3002_003A;
pub const C_MIGRATE_REF_TO_BITSET_WORD: u32 = 0x3002_003B;
pub const C_MIGRATE_BITSET_TO_REF_WORD: u32 = 0x3002_003C;

pub const C_SEATS_REF_INIT: u32 = 0x3002_003D;
pub const C_SEATS_REF_STEP: u32 = 0x3002_003E;
pub const C_SEATS_BITSET_INIT: u32 = 0x3002_003F;
pub const C_SEATS_BITSET_STEP: u32 = 0x3002_0040;
pub const C_MIGRATE_REF_TO_BITSET: u32 = 0x3002_0041;
pub const C_MIGRATE_BITSET_TO_REF: u32 = 0x3002_0042;
pub const C_SEATS_SIM_REL: u32 = 0x3002_0043;
pub const C_SEATS_SIM_REL_REV: u32 = 0x3002_0044;

pub const C_REF_MASK_BYTES: u32 = 0x3002_0050;
pub const C_BITSET_MASK_BYTES: u32 = 0x3002_0051;
pub const C_REF_MASK_OUTCOME: u32 = 0x3002_0052;
pub const C_BITSET_MASK_OUTCOME: u32 = 0x3002_0053;
pub const C_PACK_BITSET_INPUT: u32 = 0x3002_0054;
pub const C_PACK_BITSET_OUTPUT: u32 = 0x3002_0055;
pub const C_PACK_REF_INPUT: u32 = 0x3002_0056;
pub const C_PACK_REF_OUTPUT: u32 = 0x3002_0057;

pub const C_BUGGY_DOUBLE_BOOK_STEP_WORD: u32 = 0x3002_0060;
pub const C_BUGGY_DOUBLE_BOOK_STEP: u32 = 0x3002_0061;
pub const C_BUGGY_MIGRATE_WORD: u32 = 0x3002_0062;
pub const C_BUGGY_MIGRATE: u32 = 0x3002_0063;

pub const SEATS_BITSET_FUEL: u64 = 64;
pub const SEATS_MIGRATE_FUEL: u64 = 64;
pub const SEATS_REF_FUEL: u64 = 512;

// ============================================================================
// Public Hash Records, Premise Boundary & Complete Lean Inventory
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoolAlgHashes {
    pub and_t_l: Hash,
    pub and_f_l: Hash,
    pub and_t_r: Hash,
    pub and_f_r: Hash,
    pub or_t_l: Hash,
    pub or_f_l: Hash,
    pub or_t_r: Hash,
    pub or_f_r: Hash,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeatsHashes {
    pub sim: SimulationHashes,
    pub bool_alg: BoolAlgHashes,

    // Witnessed DefTypes
    pub seat_bij: TypeBijectionHashes,
    pub rep_seat_abs_val: Hash,
    pub mask_bij: TypeBijectionHashes,
    pub rep_mask_abs_val: Hash,
    pub event_bij: TypeBijectionHashes,
    pub rep_event_abs_val: Hash,
    pub reply_bij: TypeBijectionHashes,

    // Constructors & distinctness
    pub seat_defs: [Hash; 4],
    pub rep_seat_vals: [Hash; 4],
    pub reserve_def: Hash,
    pub reserve_unfold: Hash,
    pub rep_event_reserve: Hash,
    pub release_def: Hash,
    pub release_unfold: Hash,
    pub rep_event_release: Hash,
    pub booked_def: Hash,
    pub busy_def: Hash,
    pub released_def: Hash,
    pub rep_reply_booked: Hash,
    pub rep_reply_busy: Hash,
    pub rep_reply_released: Hash,
    pub busy_neq_booked: Hash,
    pub booked_neq_released: Hash,
    pub busy_neq_released: Hash,

    // Exhaustive finite domain eliminators
    pub seat_cases: Hash,
    pub seat_mask_bits_elim: Hash,
    pub seat_mask_cases: Hash,
    pub seats_event_cases: Hash,

    // Abstract Seats specification
    pub seat_in_mask_def: Hash,
    pub seat_in_mask_unfold: Hash,
    pub mask_set_bit_def: Hash,
    pub mask_set_bit_unfold: Hash,
    pub mask_clear_bit_def: Hash,
    pub mask_clear_bit_unfold: Hash,
    pub seats_free_view_def: Hash,
    pub seats_free_view_unfold: Hash,
    pub seats_spec_init_def: Hash,
    pub seats_spec_inv_def: Hash,
    pub seats_spec_inv_unfold: Hash,
    pub seats_spec_step_def: Hash,
    pub seats_spec_step_unfold: Hash,
    pub seats_spec_step_rel_def: Hash,
    pub seats_spec_step_rel_unfold: Hash,

    pub seats_free_view_complement: Hash,
    pub seats_no_double_booking: Hash,
    pub seats_spec_preserves_inv: Hash,

    // Representation types & canonical encodings
    pub encode_ref_word_def: Hash,
    pub encode_ref_word_unfold: Hash,
    pub abs_ref_word_def: Hash,
    pub abs_ref_word_unfold: Hash,
    pub is_valid_rep_ref_def: Hash,
    pub is_valid_rep_ref_unfold: Hash,
    pub rep_ref_bij: TypeBijectionHashes,
    pub abs_ref_def: Hash,
    pub abs_ref_unfold: Hash,
    pub abs_ref_word_encode: Hash,
    pub is_valid_rep_ref_encode: Hash,
    pub rep_ref_eq_encode: Hash,
    pub abs_ref_inj: Hash,

    pub encode_bitset_word_def: Hash,
    pub encode_bitset_word_unfold: Hash,
    pub abs_bitset_word_def: Hash,
    pub abs_bitset_word_unfold: Hash,
    pub is_valid_rep_bitset_def: Hash,
    pub is_valid_rep_bitset_unfold: Hash,
    pub rep_bitset_bij: TypeBijectionHashes,
    pub abs_bitset_def: Hash,
    pub abs_bitset_unfold: Hash,
    pub abs_bitset_word_encode: Hash,
    pub is_valid_rep_bitset_encode: Hash,
    pub rep_bitset_eq_encode: Hash,
    pub abs_bitset_inj: Hash,

    // Concrete transitions & migrations
    pub seats_ref_step_word_def: Hash,
    pub seats_ref_step_word_unfold: Hash,
    pub seats_bitset_step_word_def: Hash,
    pub seats_bitset_step_word_unfold: Hash,
    pub migrate_ref_to_bitset_word_def: Hash,
    pub migrate_ref_to_bitset_word_unfold: Hash,
    pub migrate_bitset_to_ref_word_def: Hash,
    pub migrate_bitset_to_ref_word_unfold: Hash,

    pub seats_ref_init_def: Hash,
    pub seats_ref_step_def: Hash,
    pub seats_ref_step_unfold: Hash,
    pub seats_bitset_init_def: Hash,
    pub seats_bitset_step_def: Hash,
    pub seats_bitset_step_unfold: Hash,
    pub migrate_ref_to_bitset_def: Hash,
    pub migrate_ref_to_bitset_unfold: Hash,
    pub migrate_bitset_to_ref_def: Hash,
    pub migrate_bitset_to_ref_unfold: Hash,
    pub seats_sim_rel_def: Hash,
    pub seats_sim_rel_unfold: Hash,
    pub seats_sim_rel_rev_def: Hash,
    pub seats_sim_rel_rev_unfold: Hash,

    // Section 5 theorems (Lean #11–#22 + obs-eq / roundtrip)
    pub seats_ref_step_128: Hash,
    pub seats_ref_forward_sim: Hash,
    pub seats_ref_trace_refines: Hash,
    pub seats_bitset_step_128: Hash,
    pub seats_bitset_forward_sim: Hash,
    pub seats_bitset_trace_refines: Hash,
    pub seats_ref_bitset_rel_sim: Hash,
    pub seats_ref_bitset_trace_obs_eq: Hash,

    pub seats_migrate_ref_to_bitset_16: Hash,
    pub seats_migrate_preserves_abs: Hash,
    pub seats_live_migration_refines: Hash,
    pub seats_migrate_bitset_to_ref_16: Hash,
    pub seats_migrate_back_preserves_abs: Hash,
    pub seats_live_migration_back_refines: Hash,
    pub seats_migrate_roundtrip_ref: Hash,
    pub seats_migrate_roundtrip_bitset: Hash,
    pub seats_live_migration_obs_eq: Hash,
    pub seats_live_migration_back_obs_eq: Hash,

    // Section 6 DetWasm byte encodings & exact narrow module theorems (Lean #23–#24 + ref & migrate_back)
    pub ref_mask_bytes_def: Hash,
    pub ref_mask_bytes_unfold: Hash,
    pub bitset_mask_bytes_def: Hash,
    pub bitset_mask_bytes_unfold: Hash,
    pub ref_mask_outcome_def: Hash,
    pub ref_mask_outcome_unfold: Hash,
    pub bitset_mask_outcome_def: Hash,
    pub bitset_mask_outcome_unfold: Hash,
    pub pack_bitset_input_def: Hash,
    pub pack_bitset_input_unfold: Hash,
    pub pack_bitset_output_def: Hash,
    pub pack_bitset_output_unfold: Hash,
    pub pack_ref_input_def: Hash,
    pub pack_ref_input_unfold: Hash,
    pub pack_ref_output_def: Hash,
    pub pack_ref_output_unfold: Hash,

    pub ref_wasm_hash: Hash,
    pub bitset_wasm_hash: Hash,
    pub migrate_fwd_wasm_hash: Hash,
    pub migrate_back_wasm_hash: Hash,

    pub seats_migrate_narrow_mod_exact_16: Hash,
    pub seats_migrate_back_narrow_mod_exact_16: Hash,
    pub seats_bitset_narrow_mod_exact_128: Hash,
    pub seats_ref_narrow_mod_exact_128: Hash,

    // Section 7 negative counterexample definitions & theorems (Lean #25–#28)
    pub buggy_double_book_step_word_def: Hash,
    pub buggy_double_book_step_word_unfold: Hash,
    pub buggy_double_book_step_def: Hash,
    pub buggy_double_book_step_unfold: Hash,
    pub buggy_migrate_word_def: Hash,
    pub buggy_migrate_word_unfold: Hash,
    pub buggy_migrate_def: Hash,
    pub buggy_migrate_unfold: Hash,

    pub buggy_double_booking_violates_trace_refinement: Hash,
    pub buggy_double_booking_violates_refinement: Hash,
    pub buggy_migration_violates_preservation: Hash,
    pub buggy_migration_violates_trace_refinement: Hash,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PremiseLayer {
    /// Pure mathematical machine theory (zero `WASM_EVAL_REFL` / `WASM_SMALL_STEP`).
    MathematicalTheory,
    /// Emitted DetWasm bytecode equivalence checks (`WASM_EVAL_REFL` over finite domain).
    EmittedWasmBytes,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MathPremiseEntry {
    pub name: &'static str,
    pub thm_hash: Hash,
    pub used_axioms: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmBytePremiseEntry {
    pub name: &'static str,
    pub thm_hash: Hash,
    pub module_hash: Hash,
    pub domain_cases: u32,
    pub fuel_bound: u64,
    pub used_axioms: u32,
}

/// Explicit, auditable separation between mathematical `Seats` machine theory
/// theorems and emitted `.wasm` byte-level `WasmEval` theorems.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatsPremiseBoundary {
    pub mathematical_theorems: Vec<MathPremiseEntry>,
    pub wasm_byte_theorems: Vec<WasmBytePremiseEntry>,
    pub union_used_axioms: u32,
}

impl SeatsPremiseBoundary {
    pub fn audit(core: &Core, h: &SeatsHashes) -> Result<Self, String> {
        let math_specs: [(&'static str, Hash); 34] = [
            ("simulation.spec_trace_append", h.sim.spec_trace_append),
            ("simulation.spec_trace_preserves_inv", h.sim.spec_trace_preserves_inv),
            ("simulation.forward_simulation_run_from", h.sim.forward_simulation_run_from),
            ("simulation.forward_simulation_trace_refines_state", h.sim.forward_simulation_trace_refines_state),
            ("simulation.forward_simulation_trace_refines", h.sim.forward_simulation_trace_refines),
            ("simulation.live_migration_trace_refines_state", h.sim.live_migration_trace_refines_state),
            ("simulation.live_migration_trace_refines", h.sim.live_migration_trace_refines),
            ("simulation.underspec_choose_allows_distinct_refinements", h.sim.underspec_choose_allows_distinct_refinements),
            ("seats.rep_ref_eq_encode", h.rep_ref_eq_encode),
            ("seats.rep_bitset_eq_encode", h.rep_bitset_eq_encode),
            ("seats.seats_free_view_complement", h.seats_free_view_complement),
            ("seats.seats_no_double_booking", h.seats_no_double_booking),
            ("seats.seats_spec_preserves_inv", h.seats_spec_preserves_inv),
            ("seats.seats_ref_step_128", h.seats_ref_step_128),
            ("seats.seats_ref_forward_sim", h.seats_ref_forward_sim),
            ("seats.seats_ref_trace_refines", h.seats_ref_trace_refines),
            ("seats.seats_bitset_step_128", h.seats_bitset_step_128),
            ("seats.seats_bitset_forward_sim", h.seats_bitset_forward_sim),
            ("seats.seats_bitset_trace_refines", h.seats_bitset_trace_refines),
            ("seats.seats_ref_bitset_trace_obs_eq", h.seats_ref_bitset_trace_obs_eq),
            ("seats.seats_migrate_ref_to_bitset_16", h.seats_migrate_ref_to_bitset_16),
            ("seats.seats_migrate_preserves_abs", h.seats_migrate_preserves_abs),
            ("seats.seats_live_migration_refines", h.seats_live_migration_refines),
            ("seats.seats_migrate_bitset_to_ref_16", h.seats_migrate_bitset_to_ref_16),
            ("seats.seats_migrate_back_preserves_abs", h.seats_migrate_back_preserves_abs),
            ("seats.seats_live_migration_back_refines", h.seats_live_migration_back_refines),
            ("seats.seats_migrate_roundtrip_ref", h.seats_migrate_roundtrip_ref),
            ("seats.seats_migrate_roundtrip_bitset", h.seats_migrate_roundtrip_bitset),
            ("seats.seats_live_migration_obs_eq", h.seats_live_migration_obs_eq),
            ("seats.seats_live_migration_back_obs_eq", h.seats_live_migration_back_obs_eq),
            ("seats.buggy_double_booking_violates_trace_refinement", h.buggy_double_booking_violates_trace_refinement),
            ("seats.buggy_double_booking_violates_refinement", h.buggy_double_booking_violates_refinement),
            ("seats.buggy_migration_violates_preservation", h.buggy_migration_violates_preservation),
            ("seats.buggy_migration_violates_trace_refinement", h.buggy_migration_violates_trace_refinement),
        ];

        let mut union_used_axioms = 0u32;
        let mut mathematical_theorems = Vec::with_capacity(math_specs.len());
        for (name, thm_hash) in math_specs {
            let entry = core
                .by_thm(&thm_hash)
                .ok_or_else(|| format!("missing mathematical theorem `{name}` in Core ledger"))?;
            let thm = core
                .kernel()
                .get_thm(&thm_hash)
                .ok_or_else(|| format!("missing mathematical theorem `{name}` in kernel"))?;
            if !thm.hyps.is_empty() {
                return Err(format!("mathematical theorem `{name}` has open hypotheses"));
            }
            if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
                return Err(format!(
                    "mathematical theorem `{name}` uses forbidden axioms 0x{:x}",
                    entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS
                ));
            }
            if (entry.used_axioms & (AxiomSet::WASM_EVAL_REFL.0 | AxiomSet::WASM_SMALL_STEP.0)) != 0 {
                return Err(format!(
                    "mathematical theorem `{name}` unexpectedly depends on Wasm axioms 0x{:x}",
                    entry.used_axioms
                ));
            }
            if !entry.used_modules.is_empty() {
                return Err(format!(
                    "mathematical theorem `{name}` unexpectedly cites Wasm modules"
                ));
            }
            union_used_axioms |= entry.used_axioms;
            mathematical_theorems.push(MathPremiseEntry {
                name,
                thm_hash,
                used_axioms: entry.used_axioms,
            });
        }

        let wasm_specs: [(&'static str, Hash, Hash, u32, u64); 4] = [
            (
                "seats.seats_migrate_narrow_mod_exact_16",
                h.seats_migrate_narrow_mod_exact_16,
                h.migrate_fwd_wasm_hash,
                16,
                SEATS_MIGRATE_FUEL,
            ),
            (
                "seats.seats_migrate_back_narrow_mod_exact_16",
                h.seats_migrate_back_narrow_mod_exact_16,
                h.migrate_back_wasm_hash,
                16,
                SEATS_MIGRATE_FUEL,
            ),
            (
                "seats.seats_bitset_narrow_mod_exact_128",
                h.seats_bitset_narrow_mod_exact_128,
                h.bitset_wasm_hash,
                128,
                SEATS_BITSET_FUEL,
            ),
            (
                "seats.seats_ref_narrow_mod_exact_128",
                h.seats_ref_narrow_mod_exact_128,
                h.ref_wasm_hash,
                128,
                SEATS_REF_FUEL,
            ),
        ];

        let mut wasm_byte_theorems = Vec::with_capacity(wasm_specs.len());
        for (name, thm_hash, module_hash, domain_cases, fuel_bound) in wasm_specs {
            let entry = core
                .by_thm(&thm_hash)
                .ok_or_else(|| format!("missing Wasm byte theorem `{name}` in Core ledger"))?;
            let thm = core
                .kernel()
                .get_thm(&thm_hash)
                .ok_or_else(|| format!("missing Wasm byte theorem `{name}` in kernel"))?;
            if !thm.hyps.is_empty() {
                return Err(format!("Wasm byte theorem `{name}` has open hypotheses"));
            }
            if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
                return Err(format!(
                    "Wasm byte theorem `{name}` uses forbidden axioms 0x{:x}",
                    entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS
                ));
            }
            if (entry.used_axioms & AxiomSet::WASM_EVAL_REFL.0) == 0 {
                return Err(format!(
                    "Wasm byte theorem `{name}` did not invoke ProofOp::WasmEval"
                ));
            }
            if !entry.used_modules.contains(&module_hash) {
                return Err(format!(
                    "Wasm byte theorem `{name}` does not cite expected module hash"
                ));
            }
            union_used_axioms |= entry.used_axioms;
            wasm_byte_theorems.push(WasmBytePremiseEntry {
                name,
                thm_hash,
                module_hash,
                domain_cases,
                fuel_bound,
                used_axioms: entry.used_axioms,
            });
        }

        Ok(Self {
            mathematical_theorems,
            wasm_byte_theorems,
            union_used_axioms,
        })
    }
}

/// Complete mapping entry from an exported theorem in
/// `metatheory/Metatheory/MachineRefinement.lean` to its HOL-W `.holb` theorem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoremInventoryEntry {
    pub index: usize,
    pub lean_name: &'static str,
    pub lean_section: &'static str,
    pub holw_module: &'static str,
    pub holw_name: &'static str,
    pub thm_hash: Hash,
    pub premise_layer: PremiseLayer,
}

/// Complete mapping entry for every exported Lean definition/type/abbrev in
/// `metatheory/Metatheory/MachineRefinement.lean`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DefinitionInventoryEntry {
    pub lean_name: &'static str,
    pub lean_kind: &'static str,
    pub holw_counterpart: &'static str,
}

/// All 49 exported definitions, structures, inductives, and abbrevs in
/// `metatheory/Metatheory/MachineRefinement.lean`.
pub const LEAN_DEFINITION_INVENTORY: &[DefinitionInventoryEntry] = &[
    DefinitionInventoryEntry { lean_name: "SpecMachine", lean_kind: "structure", holw_counterpart: "simulation::{init, inv, step_rel} parameters (ty_spec_step)" },
    DefinitionInventoryEntry { lean_name: "ImplMachine", lean_kind: "structure", holw_counterpart: "simulation::{init, step} parameters (ty_impl_step)" },
    DefinitionInventoryEntry { lean_name: "SpecTrace", lean_kind: "inductive", holw_counterpart: "simulation::C_SPEC_TRACE (impredicative inductive predicate)" },
    DefinitionInventoryEntry { lean_name: "AllowedTrace", lean_kind: "def", holw_counterpart: "simulation::C_ALLOWED_TRACE" },
    DefinitionInventoryEntry { lean_name: "ImplMachine.runFrom", lean_kind: "def", holw_counterpart: "simulation::C_IMPL_RUN_FROM (via nat_list::C_LIST_FOLD)" },
    DefinitionInventoryEntry { lean_name: "ImplMachine.run", lean_kind: "def", holw_counterpart: "simulation::C_IMPL_RUN" },
    DefinitionInventoryEntry { lean_name: "runWithMigration", lean_kind: "def", holw_counterpart: "simulation::C_RUN_WITH_MIGRATION" },
    DefinitionInventoryEntry { lean_name: "ForwardSimulation", lean_kind: "structure", holw_counterpart: "simulation::C_FORWARD_SIM (+ C_REL_FORWARD_SIM)" },
    DefinitionInventoryEntry { lean_name: "chooseBoolSpec", lean_kind: "def", holw_counterpart: "simulation::C_CHOOSE_BOOL_STEP (with Unit init)" },
    DefinitionInventoryEntry { lean_name: "alwaysFalseImpl", lean_kind: "def", holw_counterpart: "simulation::C_ALWAYS_FALSE_STEP (with Unit init)" },
    DefinitionInventoryEntry { lean_name: "alwaysTrueImpl", lean_kind: "def", holw_counterpart: "simulation::C_ALWAYS_TRUE_STEP (with Unit init)" },
    DefinitionInventoryEntry { lean_name: "Seat", lean_kind: "abbrev", holw_counterpart: "seats::TY_SEAT (DefType over Pair<Bool, Bool>)" },
    DefinitionInventoryEntry { lean_name: "SeatMask", lean_kind: "abbrev", holw_counterpart: "seats::TY_SEAT_MASK (DefType over Bit4)" },
    DefinitionInventoryEntry { lean_name: "SeatsEvent", lean_kind: "inductive", holw_counterpart: "seats::TY_SEATS_EVENT (DefType over Pair<Bool, Seat>; C_RESERVE/C_RELEASE)" },
    DefinitionInventoryEntry { lean_name: "SeatsReply", lean_kind: "inductive", holw_counterpart: "seats::TY_SEATS_REPLY (3-element DefType; C_REPLY_BOOKED/BUSY/RELEASED)" },
    DefinitionInventoryEntry { lean_name: "SeatsReply.toTag", lean_kind: "def", holw_counterpart: "seats::C_PACK_BITSET_OUTPUT / C_PACK_REF_OUTPUT reply tag branch" },
    DefinitionInventoryEntry { lean_name: "SeatsObs", lean_kind: "abbrev", holw_counterpart: "Pair<TY_SEATS_REPLY, TY_SEAT_MASK>" },
    DefinitionInventoryEntry { lean_name: "seatInMask", lean_kind: "def", holw_counterpart: "seats::C_SEAT_IN_MASK" },
    DefinitionInventoryEntry { lean_name: "maskSetBit", lean_kind: "def", holw_counterpart: "seats::C_MASK_SET_BIT" },
    DefinitionInventoryEntry { lean_name: "maskClearBit", lean_kind: "def", holw_counterpart: "seats::C_MASK_CLEAR_BIT" },
    DefinitionInventoryEntry { lean_name: "seatsFreeView", lean_kind: "def", holw_counterpart: "seats::C_SEATS_FREE_VIEW" },
    DefinitionInventoryEntry { lean_name: "seatsSpecStep", lean_kind: "def", holw_counterpart: "seats::C_SEATS_SPEC_STEP" },
    DefinitionInventoryEntry { lean_name: "seatsSpec", lean_kind: "def", holw_counterpart: "seats::{C_SEATS_SPEC_INIT, C_SEATS_SPEC_INV, C_SEATS_SPEC_STEP_REL}" },
    DefinitionInventoryEntry { lean_name: "encodeRefWord", lean_kind: "def", holw_counterpart: "seats::C_ENCODE_REF_WORD" },
    DefinitionInventoryEntry { lean_name: "absRefWord", lean_kind: "def", holw_counterpart: "seats::C_ABS_REF_WORD" },
    DefinitionInventoryEntry { lean_name: "isValidRepRef", lean_kind: "def", holw_counterpart: "seats::C_IS_VALID_REP_REF" },
    DefinitionInventoryEntry { lean_name: "RepRef", lean_kind: "abbrev", holw_counterpart: "seats::TY_REP_REF (witnessed DefType over Word16)" },
    DefinitionInventoryEntry { lean_name: "absRef", lean_kind: "def", holw_counterpart: "seats::C_ABS_REF" },
    DefinitionInventoryEntry { lean_name: "encodeBitsetWord", lean_kind: "def", holw_counterpart: "seats::C_ENCODE_BITSET_WORD" },
    DefinitionInventoryEntry { lean_name: "absBitsetWord", lean_kind: "def", holw_counterpart: "seats::C_ABS_BITSET_WORD" },
    DefinitionInventoryEntry { lean_name: "isValidRepBitset", lean_kind: "def", holw_counterpart: "seats::C_IS_VALID_REP_BITSET" },
    DefinitionInventoryEntry { lean_name: "RepBitset", lean_kind: "abbrev", holw_counterpart: "seats::TY_REP_BITSET (witnessed DefType over Word16)" },
    DefinitionInventoryEntry { lean_name: "absBitset", lean_kind: "def", holw_counterpart: "seats::C_ABS_BITSET" },
    DefinitionInventoryEntry { lean_name: "seatsRefStepWord", lean_kind: "def", holw_counterpart: "seats::C_SEATS_REF_STEP_WORD" },
    DefinitionInventoryEntry { lean_name: "seatsBitsetStepWord", lean_kind: "def", holw_counterpart: "seats::C_SEATS_BITSET_STEP_WORD" },
    DefinitionInventoryEntry { lean_name: "migrateRefToBitsetWord", lean_kind: "def", holw_counterpart: "seats::C_MIGRATE_REF_TO_BITSET_WORD" },
    DefinitionInventoryEntry { lean_name: "migrateBitsetToRefWord", lean_kind: "def", holw_counterpart: "seats::C_MIGRATE_BITSET_TO_REF_WORD" },
    DefinitionInventoryEntry { lean_name: "seatsRefImpl", lean_kind: "def", holw_counterpart: "seats::{C_SEATS_REF_INIT, C_SEATS_REF_STEP}" },
    DefinitionInventoryEntry { lean_name: "seatsBitsetImpl", lean_kind: "def", holw_counterpart: "seats::{C_SEATS_BITSET_INIT, C_SEATS_BITSET_STEP}" },
    DefinitionInventoryEntry { lean_name: "migrateRefToBitset", lean_kind: "def", holw_counterpart: "seats::C_MIGRATE_REF_TO_BITSET" },
    DefinitionInventoryEntry { lean_name: "migrateBitsetToRef", lean_kind: "def", holw_counterpart: "seats::C_MIGRATE_BITSET_TO_REF" },
    DefinitionInventoryEntry { lean_name: "packSeatsInputWord", lean_kind: "def", holw_counterpart: "seats::{C_PACK_BITSET_INPUT, C_PACK_REF_INPUT}" },
    DefinitionInventoryEntry { lean_name: "packSeatsOutputWord", lean_kind: "def", holw_counterpart: "seats::{C_PACK_BITSET_OUTPUT, C_PACK_REF_OUTPUT}" },
    DefinitionInventoryEntry { lean_name: "seatsMigrateNarrowMod", lean_kind: "def", holw_counterpart: "seats::seats_migrate_ref_to_bitset_narrow_wasm()" },
    DefinitionInventoryEntry { lean_name: "seatsBitsetNarrowMod", lean_kind: "def", holw_counterpart: "seats::seats_bitset_narrow_wasm()" },
    DefinitionInventoryEntry { lean_name: "buggyDoubleBookingStepWord", lean_kind: "def", holw_counterpart: "seats::C_BUGGY_DOUBLE_BOOK_STEP_WORD" },
    DefinitionInventoryEntry { lean_name: "buggyDoubleBookingImpl", lean_kind: "def", holw_counterpart: "seats::{C_SEATS_BITSET_INIT, C_BUGGY_DOUBLE_BOOK_STEP}" },
    DefinitionInventoryEntry { lean_name: "buggyStateDroppingMigrateWord", lean_kind: "def", holw_counterpart: "seats::C_BUGGY_MIGRATE_WORD" },
    DefinitionInventoryEntry { lean_name: "buggyStateDroppingMigrate", lean_kind: "def", holw_counterpart: "seats::C_BUGGY_MIGRATE" },
];

/// Return the complete 1-to-1 inventory of ALL 28 exported theorems in
/// `metatheory/Metatheory/MachineRefinement.lean` mapped to their admitted
/// HOL-W `.holb` theorems.
pub fn machine_refinement_inventory(h: &SeatsHashes) -> Vec<TheoremInventoryEntry> {
    vec![
        TheoremInventoryEntry { index: 1, lean_name: "SpecTrace.append", lean_section: "1. Generic Machines", holw_module: "simulation", holw_name: "spec_trace_append", thm_hash: h.sim.spec_trace_append, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 2, lean_name: "SpecTrace.preserves_inv", lean_section: "1. Generic Machines", holw_module: "simulation", holw_name: "spec_trace_preserves_inv", thm_hash: h.sim.spec_trace_preserves_inv, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 3, lean_name: "forward_simulation_runFrom", lean_section: "1. Generic Machines", holw_module: "simulation", holw_name: "forward_simulation_run_from", thm_hash: h.sim.forward_simulation_run_from, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 4, lean_name: "forward_simulation_trace_refines_state", lean_section: "1. Generic Machines", holw_module: "simulation", holw_name: "forward_simulation_trace_refines_state", thm_hash: h.sim.forward_simulation_trace_refines_state, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 5, lean_name: "forward_simulation_trace_refines", lean_section: "1. Generic Machines", holw_module: "simulation", holw_name: "forward_simulation_trace_refines", thm_hash: h.sim.forward_simulation_trace_refines, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 6, lean_name: "live_migration_trace_refines_state", lean_section: "1. Generic Machines", holw_module: "simulation", holw_name: "live_migration_trace_refines_state", thm_hash: h.sim.live_migration_trace_refines_state, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 7, lean_name: "live_migration_trace_refines", lean_section: "1. Generic Machines", holw_module: "simulation", holw_name: "live_migration_trace_refines", thm_hash: h.sim.live_migration_trace_refines, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 8, lean_name: "underspec_choose_allows_distinct_refinements", lean_section: "2. Underspecification", holw_module: "simulation", holw_name: "underspec_choose_allows_distinct_refinements", thm_hash: h.sim.underspec_choose_allows_distinct_refinements, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 9, lean_name: "repRef_eq_encode", lean_section: "4. Representations", holw_module: "seats", holw_name: "rep_ref_eq_encode", thm_hash: h.rep_ref_eq_encode, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 10, lean_name: "repBitset_eq_encode", lean_section: "4. Representations", holw_module: "seats", holw_name: "rep_bitset_eq_encode", thm_hash: h.rep_bitset_eq_encode, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 11, lean_name: "seats_ref_step_128", lean_section: "5. Seats Simulation", holw_module: "seats", holw_name: "seats_ref_step_128", thm_hash: h.seats_ref_step_128, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 12, lean_name: "seats_ref_forward_sim", lean_section: "5. Seats Simulation", holw_module: "seats", holw_name: "seats_ref_forward_sim", thm_hash: h.seats_ref_forward_sim, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 13, lean_name: "seats_ref_trace_refines", lean_section: "5. Seats Simulation", holw_module: "seats", holw_name: "seats_ref_trace_refines", thm_hash: h.seats_ref_trace_refines, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 14, lean_name: "seats_bitset_step_128", lean_section: "5. Seats Simulation", holw_module: "seats", holw_name: "seats_bitset_step_128", thm_hash: h.seats_bitset_step_128, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 15, lean_name: "seats_bitset_forward_sim", lean_section: "5. Seats Simulation", holw_module: "seats", holw_name: "seats_bitset_forward_sim", thm_hash: h.seats_bitset_forward_sim, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 16, lean_name: "seats_bitset_trace_refines", lean_section: "5. Seats Simulation", holw_module: "seats", holw_name: "seats_bitset_trace_refines", thm_hash: h.seats_bitset_trace_refines, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 17, lean_name: "seats_migrate_ref_to_bitset_16", lean_section: "5. Seats Migration", holw_module: "seats", holw_name: "seats_migrate_ref_to_bitset_16", thm_hash: h.seats_migrate_ref_to_bitset_16, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 18, lean_name: "seats_migrate_preserves_abs", lean_section: "5. Seats Migration", holw_module: "seats", holw_name: "seats_migrate_preserves_abs", thm_hash: h.seats_migrate_preserves_abs, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 19, lean_name: "seats_live_migration_refines", lean_section: "5. Seats Migration", holw_module: "seats", holw_name: "seats_live_migration_refines", thm_hash: h.seats_live_migration_refines, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 20, lean_name: "seats_migrate_bitset_to_ref_16", lean_section: "5. Seats Migration", holw_module: "seats", holw_name: "seats_migrate_bitset_to_ref_16", thm_hash: h.seats_migrate_bitset_to_ref_16, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 21, lean_name: "seats_migrate_back_preserves_abs", lean_section: "5. Seats Migration", holw_module: "seats", holw_name: "seats_migrate_back_preserves_abs", thm_hash: h.seats_migrate_back_preserves_abs, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 22, lean_name: "seats_live_migration_back_refines", lean_section: "5. Seats Migration", holw_module: "seats", holw_name: "seats_live_migration_back_refines", thm_hash: h.seats_live_migration_back_refines, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 23, lean_name: "seatsMigrateNarrowMod_exact_16", lean_section: "6. DetWasm Bridge", holw_module: "seats", holw_name: "seats_migrate_narrow_mod_exact_16", thm_hash: h.seats_migrate_narrow_mod_exact_16, premise_layer: PremiseLayer::EmittedWasmBytes },
        TheoremInventoryEntry { index: 24, lean_name: "seatsBitsetNarrowMod_exact_128", lean_section: "6. DetWasm Bridge", holw_module: "seats", holw_name: "seats_bitset_narrow_mod_exact_128", thm_hash: h.seats_bitset_narrow_mod_exact_128, premise_layer: PremiseLayer::EmittedWasmBytes },
        TheoremInventoryEntry { index: 25, lean_name: "buggy_double_booking_violates_trace_refinement", lean_section: "7. Negative Controls", holw_module: "seats", holw_name: "buggy_double_booking_violates_trace_refinement", thm_hash: h.buggy_double_booking_violates_trace_refinement, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 26, lean_name: "buggy_double_booking_violates_refinement", lean_section: "7. Negative Controls", holw_module: "seats", holw_name: "buggy_double_booking_violates_refinement", thm_hash: h.buggy_double_booking_violates_refinement, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 27, lean_name: "buggy_migration_violates_preservation", lean_section: "7. Negative Controls", holw_module: "seats", holw_name: "buggy_migration_violates_preservation", thm_hash: h.buggy_migration_violates_preservation, premise_layer: PremiseLayer::MathematicalTheory },
        TheoremInventoryEntry { index: 28, lean_name: "buggy_migration_violates_trace_refinement", lean_section: "7. Negative Controls", holw_module: "seats", holw_name: "buggy_migration_violates_trace_refinement", thm_hash: h.buggy_migration_violates_trace_refinement, premise_layer: PremiseLayer::MathematicalTheory },
    ]
}

// ============================================================================
// Pure-Rust Reference Encodings & Narrow DetWasm Module Builders
// (Byte-for-byte identical to `tools/wrela_lower/src/seats_wasm.rs` and
//  `MachineRefinement.lean` Section 6, with zero optimizer dependencies.)
// ============================================================================

pub fn encode_ref_u32(mask: u8) -> u32 {
    let v = u32::from(mask & 0x0F);
    (v & 1) | (((v >> 1) & 1) << 4) | (((v >> 2) & 1) << 8) | (((v >> 3) & 1) << 12)
}

pub fn encode_bitset_u32(mask: u8) -> u32 {
    u32::from(mask & 0x0F)
}

pub fn seats_spec_step_rust(mask: u8, is_release: bool, seat: u8) -> (u8, u8, u8) {
    let taken = mask & 0x0F;
    let bit = 1u8 << (seat & 3);
    if is_release {
        let next = taken & !bit & 0x0F;
        (next, 2, (!next) & 0x0F)
    } else if (taken & bit) != 0 {
        (taken, 1, (!taken) & 0x0F)
    } else {
        let next = (taken | bit) & 0x0F;
        (next, 0, (!next) & 0x0F)
    }
}

pub fn pack_seats_input_u32(rep: u32, is_release: bool, seat: u8) -> u32 {
    let ev_bit = if is_release { 1u32 << 16 } else { 0 };
    (rep & 0xFFFF) | ev_bit | (u32::from(seat & 3) << 17)
}

pub fn pack_seats_output_u32(next_rep: u32, reply_tag: u8, free_mask: u8) -> u32 {
    (next_rep & 0xFFFF)
        | (u32::from(reply_tag & 3) << 16)
        | (u32::from(free_mask & 0x0F) << 20)
}

pub fn seats_ref_narrow_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_i32s(9);
    b.local_get(0).i32_const(0xFFFF).i32_and().local_set(1);
    b.local_get(0).i32_const(16).i32_shr_u().i32_const(1).i32_and().local_set(2);
    b.local_get(0).i32_const(17).i32_shr_u().i32_const(3).i32_and().local_set(3);

    // Scan 1: linear scan i = 0..4 for seat occupancy.
    b.i32_const(0).local_set(4);
    b.i32_const(0).local_set(5);
    b.block_void().loop_void();
    b.local_get(4).i32_const(4).i32_ge_u().br_if(1);
    b.local_get(1).local_get(4).i32_const(2).i32_shl().i32_shr_u().i32_const(1).i32_and().local_set(9);
    b.local_get(4).local_get(3).i32_eq().if_void();
    b.local_get(9).if_void();
    b.i32_const(1).local_set(5);
    b.end();
    b.end();
    b.local_get(4).i32_const(1).i32_add().local_set(4);
    b.br(0);
    b.end().end();

    // Dispatch on ev: 0 = reserve, 1 = release
    b.local_get(2).i32_eqz().if_void();
    {
        b.local_get(5).if_void();
        {
            b.local_get(1).local_set(6);
            b.i32_const(1).local_set(7);
        }
        b.else_();
        {
            b.i32_const(0).local_set(4);
            b.i32_const(0).local_set(6);
            b.block_void().loop_void();
            b.local_get(4).i32_const(4).i32_ge_u().br_if(1);
            b.local_get(1).local_get(4).i32_const(2).i32_shl().i32_shr_u().i32_const(1).i32_and().local_set(9);
            b.local_get(4).local_get(3).i32_eq().if_void();
            b.i32_const(1).local_set(9);
            b.end();
            b.local_get(6).local_get(9).local_get(4).i32_const(2).i32_shl().i32_shl().i32_or().local_set(6);
            b.local_get(4).i32_const(1).i32_add().local_set(4);
            b.br(0);
            b.end().end();
            b.i32_const(0).local_set(7);
        }
        b.end();
    }
    b.else_();
    {
        b.i32_const(0).local_set(4);
        b.i32_const(0).local_set(6);
        b.block_void().loop_void();
        b.local_get(4).i32_const(4).i32_ge_u().br_if(1);
        b.local_get(1).local_get(4).i32_const(2).i32_shl().i32_shr_u().i32_const(1).i32_and().local_set(9);
        b.local_get(4).local_get(3).i32_eq().if_void();
        b.i32_const(0).local_set(9);
        b.end();
        b.local_get(6).local_get(9).local_get(4).i32_const(2).i32_shl().i32_shl().i32_or().local_set(6);
        b.local_get(4).i32_const(1).i32_add().local_set(4);
        b.br(0);
        b.end().end();
        b.i32_const(2).local_set(7);
    }
    b.end();

    // Scan 3: linear scan computing observable `free` view mask.
    b.i32_const(0).local_set(4);
    b.i32_const(0).local_set(8);
    b.block_void().loop_void();
    b.local_get(4).i32_const(4).i32_ge_u().br_if(1);
    b.local_get(6).local_get(4).i32_const(2).i32_shl().i32_shr_u().i32_const(1).i32_and().i32_eqz().if_void();
    b.local_get(8).i32_const(1).local_get(4).i32_shl().i32_or().local_set(8);
    b.end();
    b.local_get(4).i32_const(1).i32_add().local_set(4);
    b.br(0);
    b.end().end();

    b.local_get(6)
        .local_get(7).i32_const(16).i32_shl().i32_or()
        .local_get(8).i32_const(20).i32_shl().i32_or();
    b.finish_narrow_verified().expect("valid seats_ref narrow wasm")
}

pub fn seats_bitset_narrow_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_i32s(4);
    b.local_get(0).i32_const(15).i32_and().local_set(1);
    b.i32_const(1).local_get(0).i32_const(17).i32_shr_u().i32_const(3).i32_and().i32_shl().local_set(2);
    b.local_get(0).i32_const(16).i32_shr_u().i32_const(1).i32_and().if_void();
    {
        b.local_get(1).i32_const(15).local_get(2).i32_xor().i32_and().local_set(3);
        b.i32_const(2).local_set(4);
    }
    b.else_();
    {
        b.local_get(1).local_get(2).i32_and().if_void();
        {
            b.local_get(1).local_set(3);
            b.i32_const(1).local_set(4);
        }
        b.else_();
        {
            b.local_get(1).local_get(2).i32_or().local_set(3);
            b.i32_const(0).local_set(4);
        }
        b.end();
    }
    b.end();
    b.local_get(3)
        .local_get(4).i32_const(16).i32_shl().i32_or()
        .i32_const(15).local_get(3).i32_xor().i32_const(20).i32_shl().i32_or();
    b.finish_narrow_verified().expect("valid seats_bitset narrow wasm")
}

pub fn seats_migrate_ref_to_bitset_narrow_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_get(0).i32_const(1).i32_and();
    b.local_get(0).i32_const(4).i32_shr_u().i32_const(1).i32_and().i32_const(1).i32_shl().i32_or();
    b.local_get(0).i32_const(8).i32_shr_u().i32_const(1).i32_and().i32_const(2).i32_shl().i32_or();
    b.local_get(0).i32_const(12).i32_shr_u().i32_const(1).i32_and().i32_const(3).i32_shl().i32_or();
    b.finish_narrow_verified().expect("valid migrate_ref_to_bitset narrow wasm")
}

pub fn seats_migrate_bitset_to_ref_narrow_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_get(0).i32_const(1).i32_and();
    b.local_get(0).i32_const(1).i32_shr_u().i32_const(1).i32_and().i32_const(4).i32_shl().i32_or();
    b.local_get(0).i32_const(2).i32_shr_u().i32_const(1).i32_and().i32_const(8).i32_shl().i32_or();
    b.local_get(0).i32_const(3).i32_shr_u().i32_const(1).i32_and().i32_const(12).i32_shl().i32_or();
    b.finish_narrow_verified().expect("valid migrate_bitset_to_ref narrow wasm")
}

pub fn buggy_double_booking_narrow_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_i32s(4);
    b.local_get(0).i32_const(15).i32_and().local_set(1);
    b.i32_const(1).local_get(0).i32_const(17).i32_shr_u().i32_const(3).i32_and().i32_shl().local_set(2);
    b.local_get(0).i32_const(16).i32_shr_u().i32_const(1).i32_and().if_void();
    {
        b.local_get(1).i32_const(15).local_get(2).i32_xor().i32_and().local_set(3);
        b.i32_const(2).local_set(4);
    }
    b.else_();
    {
        b.local_get(1).local_get(2).i32_or().local_set(3);
        b.i32_const(0).local_set(4);
    }
    b.end();
    b.local_get(3)
        .local_get(4).i32_const(16).i32_shl().i32_or()
        .i32_const(15).local_get(3).i32_xor().i32_const(20).i32_shl().i32_or();
    b.finish_narrow_verified().expect("valid buggy double-booking narrow wasm")
}

pub fn buggy_state_dropping_migrate_narrow_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_get(0).i32_const(1).i32_and();
    b.local_get(0).i32_const(4).i32_shr_u().i32_const(1).i32_and().i32_const(1).i32_shl().i32_or();
    b.local_get(0).i32_const(8).i32_shr_u().i32_const(1).i32_and().i32_const(2).i32_shl().i32_or();
    b.finish_narrow_verified().expect("valid buggy state-dropping migrate narrow wasm")
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_bool2(a: &mut HolArena) -> TypeId {
    let b = a.ty_bool();
    ty_pair(a, b, b)
}

pub fn ty_bit4(a: &mut HolArena) -> TypeId {
    let b2 = ty_bool2(a);
    ty_pair(a, b2, b2)
}

pub fn ty_word16(a: &mut HolArena) -> TypeId {
    let b4 = ty_bit4(a);
    let b8 = ty_pair(a, b4, b4);
    ty_pair(a, b8, b8)
}

pub fn ty_seat(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SEAT, Vec::new())
}

pub fn ty_seat_mask(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SEAT_MASK, Vec::new())
}

pub fn ty_seats_event(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SEATS_EVENT, Vec::new())
}

pub fn ty_seats_reply(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SEATS_REPLY, Vec::new())
}

pub fn ty_seats_obs(a: &mut HolArena) -> TypeId {
    let r = ty_seats_reply(a);
    let m = ty_seat_mask(a);
    ty_pair(a, r, m)
}

pub fn ty_rep_ref(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_REP_REF, Vec::new())
}

pub fn ty_rep_bitset(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_REP_BITSET, Vec::new())
}

pub fn mk_bool_lit(a: &mut HolArena, v: bool) -> TermId {
    if v { mk_c_true(a) } else { mk_c_false(a) }
}

pub fn mk_bit4(a: &mut HolArena, b0: TermId, b1: TermId, b2: TermId, b3: TermId) -> TermId {
    let b = a.ty_bool();
    let b2_ty = ty_pair(a, b, b);
    let lo = mk_pair(a, b, b, b0, b1);
    let hi = mk_pair(a, b, b, b2, b3);
    mk_pair(a, b2_ty, b2_ty, lo, hi)
}

pub fn mk_bit4_get(a: &mut HolArena, x: TermId, idx: u8) -> TermId {
    let b = a.ty_bool();
    let b2_ty = ty_pair(a, b, b);
    match idx {
        0 => {
            let lo = mk_fst(a, b2_ty, b2_ty, x);
            mk_fst(a, b, b, lo)
        }
        1 => {
            let lo = mk_fst(a, b2_ty, b2_ty, x);
            mk_snd(a, b, b, lo)
        }
        2 => {
            let hi = mk_snd(a, b2_ty, b2_ty, x);
            mk_fst(a, b, b, hi)
        }
        _ => {
            let hi = mk_snd(a, b2_ty, b2_ty, x);
            mk_snd(a, b, b, hi)
        }
    }
}

pub fn mk_zero_nibble(a: &mut HolArena) -> TermId {
    let f = mk_c_false(a);
    mk_bit4(a, f, f, f, f)
}

pub fn mk_nibble_bit(a: &mut HolArena, bit: TermId) -> TermId {
    let f = mk_c_false(a);
    mk_bit4(a, bit, f, f, f)
}

pub fn mk_word16(a: &mut HolArena, n0: TermId, n1: TermId, n2: TermId, n3: TermId) -> TermId {
    let b4 = ty_bit4(a);
    let b8 = ty_pair(a, b4, b4);
    let lo = mk_pair(a, b4, b4, n0, n1);
    let hi = mk_pair(a, b4, b4, n2, n3);
    mk_pair(a, b8, b8, lo, hi)
}

pub fn mk_word16_get(a: &mut HolArena, w: TermId, idx: u8) -> TermId {
    let b4 = ty_bit4(a);
    let b8 = ty_pair(a, b4, b4);
    match idx {
        0 => {
            let lo = mk_fst(a, b8, b8, w);
            mk_fst(a, b4, b4, lo)
        }
        1 => {
            let lo = mk_fst(a, b8, b8, w);
            mk_snd(a, b4, b4, lo)
        }
        2 => {
            let hi = mk_snd(a, b8, b8, w);
            mk_fst(a, b4, b4, hi)
        }
        _ => {
            let hi = mk_snd(a, b8, b8, w);
            mk_snd(a, b4, b4, hi)
        }
    }
}

pub fn mk_abs_seat(a: &mut HolArena, p: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_SEAT);
    a.mk_app(c, p)
}

pub fn mk_rep_seat(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_REP_SEAT);
    a.mk_app(c, s)
}

pub fn mk_abs_mask(a: &mut HolArena, b4: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_MASK);
    a.mk_app(c, b4)
}

pub fn mk_rep_mask(a: &mut HolArena, m: TermId) -> TermId {
    let c = a.mk_const0(C_REP_MASK);
    a.mk_app(c, m)
}

pub fn mk_abs_event(a: &mut HolArena, p: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_EVENT);
    a.mk_app(c, p)
}

pub fn mk_rep_event(a: &mut HolArena, e: TermId) -> TermId {
    let c = a.mk_const0(C_REP_EVENT);
    a.mk_app(c, e)
}

pub fn mk_abs_reply(a: &mut HolArena, p: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_REPLY);
    a.mk_app(c, p)
}

pub fn mk_rep_reply(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_REP_REPLY);
    a.mk_app(c, r)
}

pub fn mk_abs_rep_ref(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_REP_REF);
    a.mk_app(c, w)
}

pub fn mk_rep_rep_ref(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_REP_REP_REF);
    a.mk_app(c, r)
}

pub fn mk_abs_rep_bitset(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_REP_BITSET);
    a.mk_app(c, w)
}

pub fn mk_rep_rep_bitset(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_REP_REP_BITSET);
    a.mk_app(c, r)
}

pub fn mk_seat_lit(a: &mut HolArena, idx: u8) -> TermId {
    match idx & 3 {
        0 => a.mk_const0(C_SEAT_0),
        1 => a.mk_const0(C_SEAT_1),
        2 => a.mk_const0(C_SEAT_2),
        _ => a.mk_const0(C_SEAT_3),
    }
}

pub fn mk_mask_lit(a: &mut HolArena, mask: u8) -> TermId {
    let b0 = mk_bool_lit(a, (mask & 1) != 0);
    let b1 = mk_bool_lit(a, (mask & 2) != 0);
    let b2 = mk_bool_lit(a, (mask & 4) != 0);
    let b3 = mk_bool_lit(a, (mask & 8) != 0);
    let b4 = mk_bit4(a, b0, b1, b2, b3);
    mk_abs_mask(a, b4)
}

pub fn mk_reserve(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_RESERVE);
    a.mk_app(c, s)
}

pub fn mk_release(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_RELEASE);
    a.mk_app(c, s)
}

pub fn mk_event_lit(a: &mut HolArena, is_release: bool, seat: u8) -> TermId {
    let s = mk_seat_lit(a, seat);
    if is_release { mk_release(a, s) } else { mk_reserve(a, s) }
}

pub fn mk_reply_lit(a: &mut HolArena, tag: u8) -> TermId {
    match tag {
        0 => a.mk_const0(C_REPLY_BOOKED),
        1 => a.mk_const0(C_REPLY_BUSY),
        _ => a.mk_const0(C_REPLY_RELEASED),
    }
}

pub fn register_seats_sigs(a: &mut TheoryArena) {
    register_simulation_sigs(a);
    let b = a.ty_bool();
    let b2 = ty_bool2(a);
    let b4 = ty_bit4(a);
    let w16 = ty_word16(a);
    let bytes = a.ty_bytes();
    let out = a.ty_outcome();

    for ty_id in [
        TY_SEAT,
        TY_SEAT_MASK,
        TY_SEATS_EVENT,
        TY_SEATS_REPLY,
        TY_REP_REF,
        TY_REP_BITSET,
    ] {
        a.type_arities.entry(ty_id).or_insert(0);
    }

    let t_seat = ty_seat(a);
    let t_mask = ty_seat_mask(a);
    let t_ev = ty_seats_event(a);
    let t_rep = ty_seats_reply(a);
    let t_obs = ty_seats_obs(a);
    let t_rr = ty_rep_ref(a);
    let t_rb = ty_rep_bitset(a);
    let t_b_seat = ty_pair(a, b, t_seat);

    fn reg(a: &mut TheoryArena, id: u32, ty: TypeId) {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty });
    }

    let ty_abs_seat = a.ty_fun(b2, t_seat);
    let ty_rep_seat = a.ty_fun(t_seat, b2);
    reg(a, C_ABS_SEAT, ty_abs_seat);
    reg(a, C_REP_SEAT, ty_rep_seat);

    let ty_abs_mask = a.ty_fun(b4, t_mask);
    let ty_rep_mask = a.ty_fun(t_mask, b4);
    reg(a, C_ABS_MASK, ty_abs_mask);
    reg(a, C_REP_MASK, ty_rep_mask);

    let ty_abs_ev = a.ty_fun(t_b_seat, t_ev);
    let ty_rep_ev = a.ty_fun(t_ev, t_b_seat);
    reg(a, C_ABS_EVENT, ty_abs_ev);
    reg(a, C_REP_EVENT, ty_rep_ev);

    let ty_abs_rep = a.ty_fun(b2, t_rep);
    let ty_rep_rep = a.ty_fun(t_rep, b2);
    reg(a, C_ABS_REPLY, ty_abs_rep);
    reg(a, C_REP_REPLY, ty_rep_rep);

    let ty_abs_rr = a.ty_fun(w16, t_rr);
    let ty_rep_rr = a.ty_fun(t_rr, w16);
    reg(a, C_ABS_REP_REF, ty_abs_rr);
    reg(a, C_REP_REP_REF, ty_rep_rr);

    let ty_abs_rb = a.ty_fun(w16, t_rb);
    let ty_rep_rb = a.ty_fun(t_rb, w16);
    reg(a, C_ABS_REP_BITSET, ty_abs_rb);
    reg(a, C_REP_REP_BITSET, ty_rep_rb);

    for cid in [C_SEAT_0, C_SEAT_1, C_SEAT_2, C_SEAT_3] {
        reg(a, cid, t_seat);
    }
    let seat_to_ev = a.ty_fun(t_seat, t_ev);
    reg(a, C_RESERVE, seat_to_ev);
    reg(a, C_RELEASE, seat_to_ev);
    for cid in [C_REPLY_BOOKED, C_REPLY_BUSY, C_REPLY_RELEASED] {
        reg(a, cid, t_rep);
    }

    let s_b = a.ty_fun(t_seat, b);
    let ms_b = a.ty_fun(t_mask, s_b);
    reg(a, C_SEAT_IN_MASK, ms_b);
    let s_m = a.ty_fun(t_seat, t_mask);
    let ms_m = a.ty_fun(t_mask, s_m);
    reg(a, C_MASK_SET_BIT, ms_m);
    reg(a, C_MASK_CLEAR_BIT, ms_m);
    let m_m = a.ty_fun(t_mask, t_mask);
    reg(a, C_SEATS_FREE_VIEW, m_m);
    reg(a, C_SEATS_SPEC_INIT, t_mask);
    let m_b = a.ty_fun(t_mask, b);
    reg(a, C_SEATS_SPEC_INV, m_b);
    let spec_res = ty_pair(a, t_mask, t_obs);
    let ev_sres = a.ty_fun(t_ev, spec_res);
    let m_ev_sres = a.ty_fun(t_mask, ev_sres);
    reg(a, C_SEATS_SPEC_STEP, m_ev_sres);
    let spec_rel_ty = ty_spec_step(a, t_mask, t_ev, t_obs);
    reg(a, C_SEATS_SPEC_STEP_REL, spec_rel_ty);

    let m_w = a.ty_fun(t_mask, w16);
    let w_m = a.ty_fun(w16, t_mask);
    let w_b = a.ty_fun(w16, b);
    let rr_m = a.ty_fun(t_rr, t_mask);
    let rb_m = a.ty_fun(t_rb, t_mask);
    reg(a, C_ENCODE_REF_WORD, m_w);
    reg(a, C_ABS_REF_WORD, w_m);
    reg(a, C_IS_VALID_REP_REF, w_b);
    reg(a, C_ABS_REF, rr_m);
    reg(a, C_ENCODE_BITSET_WORD, m_w);
    reg(a, C_ABS_BITSET_WORD, w_m);
    reg(a, C_IS_VALID_REP_BITSET, w_b);
    reg(a, C_ABS_BITSET, rb_m);

    let w_obs = ty_pair(a, w16, t_obs);
    let ev_wobs = a.ty_fun(t_ev, w_obs);
    let w_ev_wobs = a.ty_fun(w16, ev_wobs);
    let w_w = a.ty_fun(w16, w16);
    reg(a, C_SEATS_REF_STEP_WORD, w_ev_wobs);
    reg(a, C_SEATS_BITSET_STEP_WORD, w_ev_wobs);
    reg(a, C_MIGRATE_REF_TO_BITSET_WORD, w_w);
    reg(a, C_MIGRATE_BITSET_TO_REF_WORD, w_w);

    let rr_step = ty_impl_step(a, t_rr, t_ev, t_obs);
    let rb_step = ty_impl_step(a, t_rb, t_ev, t_obs);
    let rr_rb = a.ty_fun(t_rr, t_rb);
    let rb_rr = a.ty_fun(t_rb, t_rr);
    let sim_rel_ty = {
        let rb_b = a.ty_fun(t_rb, b);
        a.ty_fun(t_rr, rb_b)
    };
    let sim_rel_rev_ty = {
        let rr_b = a.ty_fun(t_rr, b);
        a.ty_fun(t_rb, rr_b)
    };
    reg(a, C_SEATS_REF_INIT, t_rr);
    reg(a, C_SEATS_REF_STEP, rr_step);
    reg(a, C_SEATS_BITSET_INIT, t_rb);
    reg(a, C_SEATS_BITSET_STEP, rb_step);
    reg(a, C_MIGRATE_REF_TO_BITSET, rr_rb);
    reg(a, C_MIGRATE_BITSET_TO_REF, rb_rr);
    reg(a, C_SEATS_SIM_REL, sim_rel_ty);
    reg(a, C_SEATS_SIM_REL_REV, sim_rel_rev_ty);

    let m_bytes = a.ty_fun(t_mask, bytes);
    let m_out = a.ty_fun(t_mask, out);
    let ev_bytes = a.ty_fun(t_ev, bytes);
    let m_ev_bytes = a.ty_fun(t_mask, ev_bytes);
    let obs_out = a.ty_fun(t_obs, out);
    let m_obs_out = a.ty_fun(t_mask, obs_out);
    reg(a, C_REF_MASK_BYTES, m_bytes);
    reg(a, C_BITSET_MASK_BYTES, m_bytes);
    reg(a, C_REF_MASK_OUTCOME, m_out);
    reg(a, C_BITSET_MASK_OUTCOME, m_out);
    reg(a, C_PACK_BITSET_INPUT, m_ev_bytes);
    reg(a, C_PACK_BITSET_OUTPUT, m_obs_out);
    reg(a, C_PACK_REF_INPUT, m_ev_bytes);
    reg(a, C_PACK_REF_OUTPUT, m_obs_out);

    reg(a, C_BUGGY_DOUBLE_BOOK_STEP_WORD, w_ev_wobs);
    reg(a, C_BUGGY_DOUBLE_BOOK_STEP, rb_step);
    reg(a, C_BUGGY_MIGRATE_WORD, w_w);
    reg(a, C_BUGGY_MIGRATE, rr_rb);
}

// ============================================================================
// Private Definition RHS Builders (Shared between `DefConst` and `SeatsReducer`)
// ============================================================================

fn mk_slot_match(a: &mut HolArena, s: TermId, idx: u8) -> TermId {
    let b = a.ty_bool();
    let rs = mk_rep_seat(a, s);
    let f = mk_fst(a, b, b, rs);
    let g = mk_snd(a, b, b, rs);
    let nf = mk_c_not(a, f);
    let ng = mk_c_not(a, g);
    match idx {
        0 => mk_c_and(a, nf, ng),
        1 => mk_c_and(a, nf, g),
        2 => mk_c_and(a, f, ng),
        _ => mk_c_and(a, f, g),
    }
}

fn mk_seat_in_mask_body(a: &mut HolArena, vm: TermId, vs: TermId) -> TermId {
    let b = a.ty_bool();
    let rm = mk_rep_mask(a, vm);
    let b0 = mk_bit4_get(a, rm, 0);
    let b1 = mk_bit4_get(a, rm, 1);
    let b2 = mk_bit4_get(a, rm, 2);
    let b3 = mk_bit4_get(a, rm, 3);
    let rs = mk_rep_seat(a, vs);
    let f = mk_fst(a, b, b, rs);
    let g = mk_snd(a, b, b, rs);
    let hi = mk_c_cond(a, b, g, b3, b2);
    let lo = mk_c_cond(a, b, g, b1, b0);
    mk_c_cond(a, b, f, hi, lo)
}

fn mk_mask_update_bit_body(a: &mut HolArena, vm: TermId, vs: TermId, val: TermId) -> TermId {
    let b = a.ty_bool();
    let rm = mk_rep_mask(a, vm);
    let nb0 = {
        let m0 = mk_slot_match(a, vs, 0);
        let old = mk_bit4_get(a, rm, 0);
        mk_c_cond(a, b, m0, val, old)
    };
    let nb1 = {
        let m1 = mk_slot_match(a, vs, 1);
        let old = mk_bit4_get(a, rm, 1);
        mk_c_cond(a, b, m1, val, old)
    };
    let nb2 = {
        let m2 = mk_slot_match(a, vs, 2);
        let old = mk_bit4_get(a, rm, 2);
        mk_c_cond(a, b, m2, val, old)
    };
    let nb3 = {
        let m3 = mk_slot_match(a, vs, 3);
        let old = mk_bit4_get(a, rm, 3);
        mk_c_cond(a, b, m3, val, old)
    };
    let b4 = mk_bit4(a, nb0, nb1, nb2, nb3);
    mk_abs_mask(a, b4)
}

fn mk_seats_free_view_body(a: &mut HolArena, vm: TermId) -> TermId {
    let rm = mk_rep_mask(a, vm);
    let nb0 = { let x = mk_bit4_get(a, rm, 0); mk_c_not(a, x) };
    let nb1 = { let x = mk_bit4_get(a, rm, 1); mk_c_not(a, x) };
    let nb2 = { let x = mk_bit4_get(a, rm, 2); mk_c_not(a, x) };
    let nb3 = { let x = mk_bit4_get(a, rm, 3); mk_c_not(a, x) };
    let b4 = mk_bit4(a, nb0, nb1, nb2, nb3);
    mk_abs_mask(a, b4)
}

fn mk_seats_spec_step_body(a: &mut HolArena, vm: TermId, vev: TermId) -> TermId {
    let b = a.ty_bool();
    let t_seat = ty_seat(a);
    let t_mask = ty_seat_mask(a);
    let t_rep = ty_seats_reply(a);
    let t_obs = ty_seats_obs(a);
    let t_res = ty_pair(a, t_mask, t_obs);
    let rev = mk_rep_event(a, vev);
    let is_rel = mk_fst(a, b, t_seat, rev);
    let s = mk_snd(a, b, t_seat, rev);

    let c_set = a.mk_const0(C_MASK_SET_BIT);
    let c_clr = a.mk_const0(C_MASK_CLEAR_BIT);
    let c_in = a.mk_const0(C_SEAT_IN_MASK);
    let c_free = a.mk_const0(C_SEATS_FREE_VIEW);
    let r_booked = a.mk_const0(C_REPLY_BOOKED);
    let r_busy = a.mk_const0(C_REPLY_BUSY);
    let r_rel = a.mk_const0(C_REPLY_RELEASED);

    let m_clr = mk_app2(a, c_clr, vm, s);
    let f_clr = a.mk_app(c_free, m_clr);
    let o_rel = mk_pair(a, t_rep, t_mask, r_rel, f_clr);
    let br_rel = mk_pair(a, t_mask, t_obs, m_clr, o_rel);

    let is_taken = mk_app2(a, c_in, vm, s);
    let f_same = a.mk_app(c_free, vm);
    let o_busy = mk_pair(a, t_rep, t_mask, r_busy, f_same);
    let br_busy = mk_pair(a, t_mask, t_obs, vm, o_busy);

    let m_set = mk_app2(a, c_set, vm, s);
    let f_set = a.mk_app(c_free, m_set);
    let o_booked = mk_pair(a, t_rep, t_mask, r_booked, f_set);
    let br_booked = mk_pair(a, t_mask, t_obs, m_set, o_booked);

    let br_res = mk_c_cond(a, t_res, is_taken, br_busy, br_booked);
    mk_c_cond(a, t_res, is_rel, br_rel, br_res)
}

fn mk_encode_ref_word_body(a: &mut HolArena, vm: TermId) -> TermId {
    let rm = mk_rep_mask(a, vm);
    let n0 = { let x = mk_bit4_get(a, rm, 0); mk_nibble_bit(a, x) };
    let n1 = { let x = mk_bit4_get(a, rm, 1); mk_nibble_bit(a, x) };
    let n2 = { let x = mk_bit4_get(a, rm, 2); mk_nibble_bit(a, x) };
    let n3 = { let x = mk_bit4_get(a, rm, 3); mk_nibble_bit(a, x) };
    mk_word16(a, n0, n1, n2, n3)
}

fn mk_abs_ref_word_body(a: &mut HolArena, vw: TermId) -> TermId {
    let b0 = { let n = mk_word16_get(a, vw, 0); mk_bit4_get(a, n, 0) };
    let b1 = { let n = mk_word16_get(a, vw, 1); mk_bit4_get(a, n, 0) };
    let b2 = { let n = mk_word16_get(a, vw, 2); mk_bit4_get(a, n, 0) };
    let b3 = { let n = mk_word16_get(a, vw, 3); mk_bit4_get(a, n, 0) };
    let b4 = mk_bit4(a, b0, b1, b2, b3);
    mk_abs_mask(a, b4)
}

fn mk_encode_bitset_word_body(a: &mut HolArena, vm: TermId) -> TermId {
    let rm = mk_rep_mask(a, vm);
    let z = mk_zero_nibble(a);
    mk_word16(a, rm, z, z, z)
}

fn mk_abs_bitset_word_body(a: &mut HolArena, vw: TermId) -> TermId {
    let n0 = mk_word16_get(a, vw, 0);
    mk_abs_mask(a, n0)
}

fn mk_ref_rebuild_word(a: &mut HolArena, vw: TermId, s: TermId, new_bit: TermId) -> TermId {
    let b = a.ty_bool();
    let s0 = { let n = mk_word16_get(a, vw, 0); mk_bit4_get(a, n, 0) };
    let s1 = { let n = mk_word16_get(a, vw, 1); mk_bit4_get(a, n, 0) };
    let s2 = { let n = mk_word16_get(a, vw, 2); mk_bit4_get(a, n, 0) };
    let s3 = { let n = mk_word16_get(a, vw, 3); mk_bit4_get(a, n, 0) };
    let n0 = { let m = mk_slot_match(a, s, 0); let v = mk_c_cond(a, b, m, new_bit, s0); mk_nibble_bit(a, v) };
    let n1 = { let m = mk_slot_match(a, s, 1); let v = mk_c_cond(a, b, m, new_bit, s1); mk_nibble_bit(a, v) };
    let n2 = { let m = mk_slot_match(a, s, 2); let v = mk_c_cond(a, b, m, new_bit, s2); mk_nibble_bit(a, v) };
    let n3 = { let m = mk_slot_match(a, s, 3); let v = mk_c_cond(a, b, m, new_bit, s3); mk_nibble_bit(a, v) };
    mk_word16(a, n0, n1, n2, n3)
}

fn mk_ref_scan_free(a: &mut HolArena, vw: TermId) -> TermId {
    let nb0 = { let n = mk_word16_get(a, vw, 0); let x = mk_bit4_get(a, n, 0); mk_c_not(a, x) };
    let nb1 = { let n = mk_word16_get(a, vw, 1); let x = mk_bit4_get(a, n, 0); mk_c_not(a, x) };
    let nb2 = { let n = mk_word16_get(a, vw, 2); let x = mk_bit4_get(a, n, 0); mk_c_not(a, x) };
    let nb3 = { let n = mk_word16_get(a, vw, 3); let x = mk_bit4_get(a, n, 0); mk_c_not(a, x) };
    let b4 = mk_bit4(a, nb0, nb1, nb2, nb3);
    mk_abs_mask(a, b4)
}

fn mk_seats_ref_step_word_body(a: &mut HolArena, vw: TermId, vev: TermId) -> TermId {
    let b = a.ty_bool();
    let w16 = ty_word16(a);
    let t_seat = ty_seat(a);
    let t_mask = ty_seat_mask(a);
    let t_rep = ty_seats_reply(a);
    let t_obs = ty_seats_obs(a);
    let t_res = ty_pair(a, w16, t_obs);
    let rev = mk_rep_event(a, vev);
    let is_rel = mk_fst(a, b, t_seat, rev);
    let s = mk_snd(a, b, t_seat, rev);
    let ct = mk_c_true(a);
    let cf = mk_c_false(a);

    // Linear scan across all 4 unpacked slots to check occupancy of `s`.
    let s0 = { let n = mk_word16_get(a, vw, 0); mk_bit4_get(a, n, 0) };
    let s1 = { let n = mk_word16_get(a, vw, 1); mk_bit4_get(a, n, 0) };
    let s2 = { let n = mk_word16_get(a, vw, 2); mk_bit4_get(a, n, 0) };
    let s3 = { let n = mk_word16_get(a, vw, 3); mk_bit4_get(a, n, 0) };
    let h0 = { let m = mk_slot_match(a, s, 0); mk_c_and(a, m, s0) };
    let h1 = { let m = mk_slot_match(a, s, 1); mk_c_and(a, m, s1) };
    let h2 = { let m = mk_slot_match(a, s, 2); mk_c_and(a, m, s2) };
    let h3 = { let m = mk_slot_match(a, s, 3); mk_c_and(a, m, s3) };
    let o01 = mk_c_or(a, h0, h1);
    let o012 = mk_c_or(a, o01, h2);
    let scan_taken = mk_c_or(a, o012, h3);

    let r_booked = a.mk_const0(C_REPLY_BOOKED);
    let r_busy = a.mk_const0(C_REPLY_BUSY);
    let r_rel = a.mk_const0(C_REPLY_RELEASED);

    let w_rel = mk_ref_rebuild_word(a, vw, s, cf);
    let f_rel = mk_ref_scan_free(a, w_rel);
    let obs_rel = mk_pair(a, t_rep, t_mask, r_rel, f_rel);
    let br_rel = mk_pair(a, w16, t_obs, w_rel, obs_rel);

    let f_busy = mk_ref_scan_free(a, vw);
    let obs_busy = mk_pair(a, t_rep, t_mask, r_busy, f_busy);
    let br_busy = mk_pair(a, w16, t_obs, vw, obs_busy);

    let w_book = mk_ref_rebuild_word(a, vw, s, ct);
    let f_book = mk_ref_scan_free(a, w_book);
    let obs_book = mk_pair(a, t_rep, t_mask, r_booked, f_book);
    let br_book = mk_pair(a, w16, t_obs, w_book, obs_book);

    let br_res = mk_c_cond(a, t_res, scan_taken, br_busy, br_book);
    mk_c_cond(a, t_res, is_rel, br_rel, br_res)
}

fn mk_bit4_not(a: &mut HolArena, x: TermId) -> TermId {
    let nb0 = { let b = mk_bit4_get(a, x, 0); mk_c_not(a, b) };
    let nb1 = { let b = mk_bit4_get(a, x, 1); mk_c_not(a, b) };
    let nb2 = { let b = mk_bit4_get(a, x, 2); mk_c_not(a, b) };
    let nb3 = { let b = mk_bit4_get(a, x, 3); mk_c_not(a, b) };
    mk_bit4(a, nb0, nb1, nb2, nb3)
}

fn mk_seats_bitset_step_word_body(a: &mut HolArena, vw: TermId, vev: TermId, buggy: bool) -> TermId {
    let b = a.ty_bool();
    let w16 = ty_word16(a);
    let t_seat = ty_seat(a);
    let t_mask = ty_seat_mask(a);
    let t_rep = ty_seats_reply(a);
    let t_obs = ty_seats_obs(a);
    let t_res = ty_pair(a, w16, t_obs);
    let rev = mk_rep_event(a, vev);
    let is_rel = mk_fst(a, b, t_seat, rev);
    let s = mk_snd(a, b, t_seat, rev);

    let taken = mk_word16_get(a, vw, 0);
    let t0 = mk_bit4_get(a, taken, 0);
    let t1 = mk_bit4_get(a, taken, 1);
    let t2 = mk_bit4_get(a, taken, 2);
    let t3 = mk_bit4_get(a, taken, 3);
    let m0 = mk_slot_match(a, s, 0);
    let m1 = mk_slot_match(a, s, 1);
    let m2 = mk_slot_match(a, s, 2);
    let m3 = mk_slot_match(a, s, 3);

    let z = mk_zero_nibble(a);
    let r_booked = a.mk_const0(C_REPLY_BOOKED);
    let r_busy = a.mk_const0(C_REPLY_BUSY);
    let r_rel = a.mk_const0(C_REPLY_RELEASED);

    // release: taken & (~bit)
    let nt_rel = {
        let c0 = { let nm = mk_c_not(a, m0); mk_c_and(a, t0, nm) };
        let c1 = { let nm = mk_c_not(a, m1); mk_c_and(a, t1, nm) };
        let c2 = { let nm = mk_c_not(a, m2); mk_c_and(a, t2, nm) };
        let c3 = { let nm = mk_c_not(a, m3); mk_c_and(a, t3, nm) };
        mk_bit4(a, c0, c1, c2, c3)
    };
    let w_rel = mk_word16(a, nt_rel, z, z, z);
    let f_rel = { let inv = mk_bit4_not(a, nt_rel); mk_abs_mask(a, inv) };
    let obs_rel = mk_pair(a, t_rep, t_mask, r_rel, f_rel);
    let br_rel = mk_pair(a, w16, t_obs, w_rel, obs_rel);

    // reserve (booked): taken | bit
    let nt_book = {
        let c0 = mk_c_or(a, t0, m0);
        let c1 = mk_c_or(a, t1, m1);
        let c2 = mk_c_or(a, t2, m2);
        let c3 = mk_c_or(a, t3, m3);
        mk_bit4(a, c0, c1, c2, c3)
    };
    let w_book = mk_word16(a, nt_book, z, z, z);
    let f_book = { let inv = mk_bit4_not(a, nt_book); mk_abs_mask(a, inv) };
    let obs_book = mk_pair(a, t_rep, t_mask, r_booked, f_book);
    let br_book = mk_pair(a, w16, t_obs, w_book, obs_book);

    let br_res = if buggy {
        br_book
    } else {
        // (taken & bit) != 0
        let a0 = mk_c_and(a, t0, m0);
        let a1 = mk_c_and(a, t1, m1);
        let a2 = mk_c_and(a, t2, m2);
        let a3 = mk_c_and(a, t3, m3);
        let p01 = mk_c_or(a, a0, a1);
        let p23 = mk_c_or(a, a2, a3);
        let is_taken = mk_c_or(a, p01, p23);

        let w_busy = mk_word16(a, taken, z, z, z);
        let f_busy = { let inv = mk_bit4_not(a, taken); mk_abs_mask(a, inv) };
        let obs_busy = mk_pair(a, t_rep, t_mask, r_busy, f_busy);
        let br_busy = mk_pair(a, w16, t_obs, w_busy, obs_busy);
        mk_c_cond(a, t_res, is_taken, br_busy, br_book)
    };
    mk_c_cond(a, t_res, is_rel, br_rel, br_res)
}

fn mk_migrate_ref_to_bitset_word_body(a: &mut HolArena, vw: TermId, drop_seat3: bool) -> TermId {
    let b0 = { let n = mk_word16_get(a, vw, 0); mk_bit4_get(a, n, 0) };
    let b1 = { let n = mk_word16_get(a, vw, 1); mk_bit4_get(a, n, 0) };
    let b2 = { let n = mk_word16_get(a, vw, 2); mk_bit4_get(a, n, 0) };
    let b3 = if drop_seat3 {
        mk_c_false(a)
    } else {
        let n = mk_word16_get(a, vw, 3);
        mk_bit4_get(a, n, 0)
    };
    let lo = mk_bit4(a, b0, b1, b2, b3);
    let z = mk_zero_nibble(a);
    mk_word16(a, lo, z, z, z)
}

fn mk_migrate_bitset_to_ref_word_body(a: &mut HolArena, vw: TermId) -> TermId {
    let n0_in = mk_word16_get(a, vw, 0);
    let n0 = { let x = mk_bit4_get(a, n0_in, 0); mk_nibble_bit(a, x) };
    let n1 = { let x = mk_bit4_get(a, n0_in, 1); mk_nibble_bit(a, x) };
    let n2 = { let x = mk_bit4_get(a, n0_in, 2); mk_nibble_bit(a, x) };
    let n3 = { let x = mk_bit4_get(a, n0_in, 3); mk_nibble_bit(a, x) };
    mk_word16(a, n0, n1, n2, n3)
}

/// 4-level binary `COND` tree over a `SeatMask` (16 leaves, depth 4).
fn mk_mask_cond_tree(
    a: &mut HolArena,
    res_ty: TypeId,
    vm: TermId,
    mut leaf: impl FnMut(&mut HolArena, u8) -> TermId,
) -> TermId {
    let rm = mk_rep_mask(a, vm);
    let b0 = mk_bit4_get(a, rm, 0);
    let b1 = mk_bit4_get(a, rm, 1);
    let b2 = mk_bit4_get(a, rm, 2);
    let b3 = mk_bit4_get(a, rm, 3);
    let mut leaves = [TermId(0); 16];
    for (m, slot) in leaves.iter_mut().enumerate() {
        *slot = leaf(a, m as u8);
    }
    let mut l1 = [TermId(0); 8];
    for i in 0..8 {
        l1[i] = mk_c_cond(a, res_ty, b0, leaves[2 * i + 1], leaves[2 * i]);
    }
    let mut l2 = [TermId(0); 4];
    for i in 0..4 {
        l2[i] = mk_c_cond(a, res_ty, b1, l1[2 * i + 1], l1[2 * i]);
    }
    let l3_0 = mk_c_cond(a, res_ty, b2, l2[1], l2[0]);
    let l3_1 = mk_c_cond(a, res_ty, b2, l2[3], l2[2]);
    mk_c_cond(a, res_ty, b3, l3_1, l3_0)
}

/// Curried `SeatMask -> SeatsEvent -> Bytes` tree: outer 3-level `COND` on `ev`
/// selects a closed `λm: SeatMask. <16-leaf COND tree>`, so `InstTerm` skips
/// all 8 inner subtrees in O(1) via `has_fvar == false` / `bvar_depth == 0`.
fn mk_pack_input_body(
    a: &mut HolArena,
    vm: TermId,
    vev: TermId,
    encode_rep: impl Fn(u8) -> u32,
) -> TermId {
    let b = a.ty_bool();
    let t_seat = ty_seat(a);
    let t_mask = ty_seat_mask(a);
    let bytes = a.ty_bytes();
    let fn_ty = a.ty_fun(t_mask, bytes);
    let rev = mk_rep_event(a, vev);
    let is_rel = mk_fst(a, b, t_seat, rev);
    let s = mk_snd(a, b, t_seat, rev);
    let rs = mk_rep_seat(a, s);
    let s_hi = mk_fst(a, b, b, rs);
    let s_lo = mk_snd(a, b, b, rs);

    let mk_branch = |a: &mut HolArena, rel: bool, seat: u8| -> TermId {
        let km = a.mk_fvar(90, t_mask);
        let body = mk_mask_cond_tree(a, bytes, km, |a, m| {
            let word = pack_seats_input_u32(encode_rep(m), rel, seat);
            a.intern_bytes(&word.to_le_bytes())
        });
        mk_lam(a, 90, t_mask, body)
    };
    let r0 = mk_branch(a, false, 0);
    let r1 = mk_branch(a, false, 1);
    let r2 = mk_branch(a, false, 2);
    let r3 = mk_branch(a, false, 3);
    let l0 = mk_branch(a, true, 0);
    let l1 = mk_branch(a, true, 1);
    let l2 = mk_branch(a, true, 2);
    let l3 = mk_branch(a, true, 3);

    let res_lo = mk_c_cond(a, fn_ty, s_lo, r1, r0);
    let res_hi = mk_c_cond(a, fn_ty, s_lo, r3, r2);
    let br_res = mk_c_cond(a, fn_ty, s_hi, res_hi, res_lo);

    let rel_lo = mk_c_cond(a, fn_ty, s_lo, l1, l0);
    let rel_hi = mk_c_cond(a, fn_ty, s_lo, l3, l2);
    let br_rel = mk_c_cond(a, fn_ty, s_hi, rel_hi, rel_lo);

    let sel = mk_c_cond(a, fn_ty, is_rel, br_rel, br_res);
    a.mk_app(sel, vm)
}

/// Curried `SeatMask -> SeatsObs -> Outcome` tree covering all `16 × 3 × 16 = 768`
/// combinations `(next_m, reply, free_m)` with O(1) subtree skipping via closed
/// curried lambdas (only ~45 term nodes visited per evaluation).
fn mk_pack_output_body(
    a: &mut HolArena,
    vnext: TermId,
    vobs: TermId,
    encode_rep: impl Fn(u8) -> u32,
) -> TermId {
    let b = a.ty_bool();
    let t_mask = ty_seat_mask(a);
    let t_rep = ty_seats_reply(a);
    let out = a.ty_outcome();
    let fn1_ty = a.ty_fun(t_mask, out);
    let fn2_ty = a.ty_fun(t_mask, fn1_ty);

    let rep = mk_fst(a, t_rep, t_mask, vobs);
    let free = mk_snd(a, t_rep, t_mask, vobs);
    let rr = mk_rep_reply(a, rep);
    let r_hi = mk_fst(a, b, b, rr);
    let r_lo = mk_snd(a, b, b, rr);

    let mk_for_reply = |a: &mut HolArena, reply_tag: u8| -> TermId {
        let kn = a.mk_fvar(91, t_mask);
        let body_n = mk_mask_cond_tree(a, fn1_ty, kn, |a, next_m| {
            let kf = a.mk_fvar(92, t_mask);
            let next_rep = encode_rep(next_m);
            let body_f = mk_mask_cond_tree(a, out, kf, |a, free_m| {
                let word = pack_seats_output_u32(next_rep, reply_tag, free_m);
                a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(word)))))
            });
            mk_lam(a, 92, t_mask, body_f)
        });
        mk_lam(a, 91, t_mask, body_n)
    };

    let g_booked = mk_for_reply(a, 0);
    let g_busy = mk_for_reply(a, 1);
    let g_released = mk_for_reply(a, 2);

    let g_lo = mk_c_cond(a, fn2_ty, r_lo, g_busy, g_booked);
    let g_sel = mk_c_cond(a, fn2_ty, r_hi, g_released, g_lo);
    mk_app2(a, g_sel, vnext, free)
}

// ============================================================================
// Memoized Symbolic Equational Reducer (`SeatsReducer`)
// ============================================================================

fn collect_spine(a: &HolArena, mut t: TermId) -> (TermId, Vec<TermId>) {
    let mut rev_args = Vec::new();
    while let Ok((f, arg)) = dest_app(a, t) {
        rev_args.push(arg);
        t = f;
    }
    rev_args.reverse();
    (t, rev_args)
}

fn eq_rhs(a: &HolArena, s: Step) -> TermId {
    a.dest_eq(s.concl).expect("expected equality step").2
}

fn is_const0(a: &HolArena, t: TermId, cid: u32) -> bool {
    matches!(a.terms.get(t), Ok(TermKind::Const(id, args)) if *id == cid && args.is_empty())
}

fn dest_pair_term(a: &HolArena, t: TermId) -> Option<(TypeId, TypeId, TermId, TermId)> {
    let (head, args) = collect_spine(a, t);
    if args.len() != 2 {
        return None;
    }
    match a.terms.get(head) {
        Ok(TermKind::Const(id, ty_args)) if *id == C_PAIR && ty_args.len() == 2 => {
            Some((ty_args[0], ty_args[1], args[0], args[1]))
        }
        _ => None,
    }
}

struct SeatsReducer<'a> {
    h: &'a SeatsHashes,
    memo: HashMap<TermId, Step>,
}

impl<'a> SeatsReducer<'a> {
    fn new(h: &'a SeatsHashes) -> Self {
        Self {
            h,
            memo: HashMap::new(),
        }
    }

    fn l(&self) -> &'a LogicHashes {
        &self.h.sim.nat_list.logic
    }

    fn inst_bool1(&self, tp: &mut TheoryProof<'_>, thm_hash: Hash, mk_lhs: impl FnOnce(&mut HolArena, TermId) -> TermId, mk_rhs: impl FnOnce(&mut HolArena, TermId) -> TermId, arg: TermId) -> Step {
        let schema = {
            let a = tp.arena_mut();
            let b = a.ty_bool();
            let v0 = a.mk_fvar(0, b);
            let lhs = mk_lhs(a, v0);
            let rhs = mk_rhs(a, v0);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let b = tp.arena().ty_bool();
        let r = tp.ref_thm_concl(thm_hash, schema);
        tp.inst_term(r, vec![(0, b, arg)])
    }

    fn unfold_seats_const(&self, tp: &mut TheoryProof<'_>, cid: u32, args: &[TermId]) -> Option<Step> {
        let h = self.h;
        match cid {
            C_SEATS_SPEC_INIT if args.is_empty() => {
                let schema = {
                    let a = tp.arena_mut();
                    let t_mask = ty_seat_mask(a);
                    let lhs = a.mk_const0(C_SEATS_SPEC_INIT);
                    let rhs = mk_mask_lit(a, 0);
                    a.mk_eq_typed(t_mask, lhs, rhs)
                };
                Some(tp.ref_thm_concl(h.seats_spec_init_def, schema))
            }
            C_SEAT_IN_MASK if args.len() == 2 => {
                let (t_m, t_s, schema) = {
                    let a = tp.arena_mut();
                    let b = a.ty_bool();
                    let t_m = ty_seat_mask(a);
                    let t_s = ty_seat(a);
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_s);
                    let c = a.mk_const0(C_SEAT_IN_MASK);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_seat_in_mask_body(a, v0, v1);
                    (t_m, t_s, a.mk_eq_typed(b, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.seat_in_mask_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_s, args[1])]))
            }
            C_MASK_SET_BIT if args.len() == 2 => {
                let (t_m, t_s, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let t_s = ty_seat(a);
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_s);
                    let c = a.mk_const0(C_MASK_SET_BIT);
                    let lhs = mk_app2(a, c, v0, v1);
                    let ct = mk_c_true(a);
                    let rhs = mk_mask_update_bit_body(a, v0, v1, ct);
                    (t_m, t_s, a.mk_eq_typed(t_m, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.mask_set_bit_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_s, args[1])]))
            }
            C_MASK_CLEAR_BIT if args.len() == 2 => {
                let (t_m, t_s, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let t_s = ty_seat(a);
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_s);
                    let c = a.mk_const0(C_MASK_CLEAR_BIT);
                    let lhs = mk_app2(a, c, v0, v1);
                    let cf = mk_c_false(a);
                    let rhs = mk_mask_update_bit_body(a, v0, v1, cf);
                    (t_m, t_s, a.mk_eq_typed(t_m, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.mask_clear_bit_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_s, args[1])]))
            }
            C_SEATS_FREE_VIEW if args.len() == 1 => {
                let (t_m, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let v0 = a.mk_fvar(0, t_m);
                    let c = a.mk_const0(C_SEATS_FREE_VIEW);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_seats_free_view_body(a, v0);
                    (t_m, a.mk_eq_typed(t_m, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.seats_free_view_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0])]))
            }
            C_SEATS_SPEC_STEP if args.len() == 2 => {
                let (t_m, t_ev, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let t_ev = ty_seats_event(a);
                    let t_obs = ty_seats_obs(a);
                    let t_res = ty_pair(a, t_m, t_obs);
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_ev);
                    let c = a.mk_const0(C_SEATS_SPEC_STEP);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_seats_spec_step_body(a, v0, v1);
                    (t_m, t_ev, a.mk_eq_typed(t_res, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.seats_spec_step_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_ev, args[1])]))
            }
            C_ENCODE_REF_WORD if args.len() == 1 => {
                let (t_m, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let w16 = ty_word16(a);
                    let v0 = a.mk_fvar(0, t_m);
                    let c = a.mk_const0(C_ENCODE_REF_WORD);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_encode_ref_word_body(a, v0);
                    (t_m, a.mk_eq_typed(w16, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.encode_ref_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0])]))
            }
            C_ABS_REF_WORD if args.len() == 1 => {
                let (w16, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let w16 = ty_word16(a);
                    let v0 = a.mk_fvar(0, w16);
                    let c = a.mk_const0(C_ABS_REF_WORD);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_abs_ref_word_body(a, v0);
                    (w16, a.mk_eq_typed(t_m, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.abs_ref_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0])]))
            }
            C_ENCODE_BITSET_WORD if args.len() == 1 => {
                let (t_m, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let w16 = ty_word16(a);
                    let v0 = a.mk_fvar(0, t_m);
                    let c = a.mk_const0(C_ENCODE_BITSET_WORD);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_encode_bitset_word_body(a, v0);
                    (t_m, a.mk_eq_typed(w16, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.encode_bitset_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0])]))
            }
            C_ABS_BITSET_WORD if args.len() == 1 => {
                let (w16, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let w16 = ty_word16(a);
                    let v0 = a.mk_fvar(0, w16);
                    let c = a.mk_const0(C_ABS_BITSET_WORD);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_abs_bitset_word_body(a, v0);
                    (w16, a.mk_eq_typed(t_m, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.abs_bitset_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0])]))
            }
            C_SEATS_REF_STEP_WORD if args.len() == 2 => {
                let (w16, t_ev, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let t_ev = ty_seats_event(a);
                    let t_obs = ty_seats_obs(a);
                    let t_res = ty_pair(a, w16, t_obs);
                    let v0 = a.mk_fvar(0, w16);
                    let v1 = a.mk_fvar(1, t_ev);
                    let c = a.mk_const0(C_SEATS_REF_STEP_WORD);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_seats_ref_step_word_body(a, v0, v1);
                    (w16, t_ev, a.mk_eq_typed(t_res, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.seats_ref_step_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0]), (1, t_ev, args[1])]))
            }
            C_SEATS_BITSET_STEP_WORD if args.len() == 2 => {
                let (w16, t_ev, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let t_ev = ty_seats_event(a);
                    let t_obs = ty_seats_obs(a);
                    let t_res = ty_pair(a, w16, t_obs);
                    let v0 = a.mk_fvar(0, w16);
                    let v1 = a.mk_fvar(1, t_ev);
                    let c = a.mk_const0(C_SEATS_BITSET_STEP_WORD);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_seats_bitset_step_word_body(a, v0, v1, false);
                    (w16, t_ev, a.mk_eq_typed(t_res, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.seats_bitset_step_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0]), (1, t_ev, args[1])]))
            }
            C_MIGRATE_REF_TO_BITSET_WORD if args.len() == 1 => {
                let (w16, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let v0 = a.mk_fvar(0, w16);
                    let c = a.mk_const0(C_MIGRATE_REF_TO_BITSET_WORD);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_migrate_ref_to_bitset_word_body(a, v0, false);
                    (w16, a.mk_eq_typed(w16, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.migrate_ref_to_bitset_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0])]))
            }
            C_MIGRATE_BITSET_TO_REF_WORD if args.len() == 1 => {
                let (w16, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let v0 = a.mk_fvar(0, w16);
                    let c = a.mk_const0(C_MIGRATE_BITSET_TO_REF_WORD);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_migrate_bitset_to_ref_word_body(a, v0);
                    (w16, a.mk_eq_typed(w16, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.migrate_bitset_to_ref_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0])]))
            }
            C_BUGGY_DOUBLE_BOOK_STEP_WORD if args.len() == 2 => {
                let (w16, t_ev, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let t_ev = ty_seats_event(a);
                    let t_obs = ty_seats_obs(a);
                    let t_res = ty_pair(a, w16, t_obs);
                    let v0 = a.mk_fvar(0, w16);
                    let v1 = a.mk_fvar(1, t_ev);
                    let c = a.mk_const0(C_BUGGY_DOUBLE_BOOK_STEP_WORD);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_seats_bitset_step_word_body(a, v0, v1, true);
                    (w16, t_ev, a.mk_eq_typed(t_res, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.buggy_double_book_step_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0]), (1, t_ev, args[1])]))
            }
            C_BUGGY_MIGRATE_WORD if args.len() == 1 => {
                let (w16, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let v0 = a.mk_fvar(0, w16);
                    let c = a.mk_const0(C_BUGGY_MIGRATE_WORD);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_migrate_ref_to_bitset_word_body(a, v0, true);
                    (w16, a.mk_eq_typed(w16, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.buggy_migrate_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0])]))
            }
            C_REF_MASK_BYTES if args.len() == 1 => {
                let (t_m, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let bytes = a.ty_bytes();
                    let v0 = a.mk_fvar(0, t_m);
                    let c = a.mk_const0(C_REF_MASK_BYTES);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_mask_cond_tree(a, bytes, v0, |a, m| {
                        a.intern_bytes(&encode_ref_u32(m).to_le_bytes())
                    });
                    (t_m, a.mk_eq_typed(bytes, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.ref_mask_bytes_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0])]))
            }
            C_BITSET_MASK_BYTES if args.len() == 1 => {
                let (t_m, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let bytes = a.ty_bytes();
                    let v0 = a.mk_fvar(0, t_m);
                    let c = a.mk_const0(C_BITSET_MASK_BYTES);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_mask_cond_tree(a, bytes, v0, |a, m| {
                        a.intern_bytes(&encode_bitset_u32(m).to_le_bytes())
                    });
                    (t_m, a.mk_eq_typed(bytes, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.bitset_mask_bytes_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0])]))
            }
            C_REF_MASK_OUTCOME if args.len() == 1 => {
                let (t_m, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let out = a.ty_outcome();
                    let v0 = a.mk_fvar(0, t_m);
                    let c = a.mk_const0(C_REF_MASK_OUTCOME);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_mask_cond_tree(a, out, v0, |a, m| {
                        a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(
                            encode_ref_u32(m),
                        )))))
                    });
                    (t_m, a.mk_eq_typed(out, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.ref_mask_outcome_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0])]))
            }
            C_BITSET_MASK_OUTCOME if args.len() == 1 => {
                let (t_m, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let out = a.ty_outcome();
                    let v0 = a.mk_fvar(0, t_m);
                    let c = a.mk_const0(C_BITSET_MASK_OUTCOME);
                    let lhs = a.mk_app(c, v0);
                    let rhs = mk_mask_cond_tree(a, out, v0, |a, m| {
                        a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(
                            encode_bitset_u32(m),
                        )))))
                    });
                    (t_m, a.mk_eq_typed(out, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.bitset_mask_outcome_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0])]))
            }
            C_PACK_BITSET_INPUT if args.len() == 2 => {
                let (t_m, t_ev, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let t_ev = ty_seats_event(a);
                    let bytes = a.ty_bytes();
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_ev);
                    let c = a.mk_const0(C_PACK_BITSET_INPUT);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_pack_input_body(a, v0, v1, encode_bitset_u32);
                    (t_m, t_ev, a.mk_eq_typed(bytes, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.pack_bitset_input_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_ev, args[1])]))
            }
            C_PACK_BITSET_OUTPUT if args.len() == 2 => {
                let (t_m, t_obs, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let t_obs = ty_seats_obs(a);
                    let out = a.ty_outcome();
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_obs);
                    let c = a.mk_const0(C_PACK_BITSET_OUTPUT);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_pack_output_body(a, v0, v1, encode_bitset_u32);
                    (t_m, t_obs, a.mk_eq_typed(out, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.pack_bitset_output_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_obs, args[1])]))
            }
            C_PACK_REF_INPUT if args.len() == 2 => {
                let (t_m, t_ev, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let t_ev = ty_seats_event(a);
                    let bytes = a.ty_bytes();
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_ev);
                    let c = a.mk_const0(C_PACK_REF_INPUT);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_pack_input_body(a, v0, v1, encode_ref_u32);
                    (t_m, t_ev, a.mk_eq_typed(bytes, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.pack_ref_input_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_ev, args[1])]))
            }
            C_PACK_REF_OUTPUT if args.len() == 2 => {
                let (t_m, t_obs, schema) = {
                    let a = tp.arena_mut();
                    let t_m = ty_seat_mask(a);
                    let t_obs = ty_seats_obs(a);
                    let out = a.ty_outcome();
                    let v0 = a.mk_fvar(0, t_m);
                    let v1 = a.mk_fvar(1, t_obs);
                    let c = a.mk_const0(C_PACK_REF_OUTPUT);
                    let lhs = mk_app2(a, c, v0, v1);
                    let rhs = mk_pack_output_body(a, v0, v1, encode_ref_u32);
                    (t_m, t_obs, a.mk_eq_typed(out, lhs, rhs))
                };
                let r = tp.ref_thm_concl(h.pack_ref_output_unfold, schema);
                Some(tp.inst_term(r, vec![(0, t_m, args[0]), (1, t_obs, args[1])]))
            }
            _ => None,
        }
    }

    fn unfold_arity(cid: u32) -> Option<usize> {
        match cid {
            C_SEATS_SPEC_INIT => Some(0),
            C_SEATS_FREE_VIEW
            | C_ENCODE_REF_WORD
            | C_ABS_REF_WORD
            | C_ENCODE_BITSET_WORD
            | C_ABS_BITSET_WORD
            | C_MIGRATE_REF_TO_BITSET_WORD
            | C_MIGRATE_BITSET_TO_REF_WORD
            | C_BUGGY_MIGRATE_WORD
            | C_REF_MASK_BYTES
            | C_BITSET_MASK_BYTES
            | C_REF_MASK_OUTCOME
            | C_BITSET_MASK_OUTCOME => Some(1),
            C_SEAT_IN_MASK
            | C_MASK_SET_BIT
            | C_MASK_CLEAR_BIT
            | C_SEATS_SPEC_STEP
            | C_SEATS_REF_STEP_WORD
            | C_SEATS_BITSET_STEP_WORD
            | C_BUGGY_DOUBLE_BOOK_STEP_WORD
            | C_PACK_BITSET_INPUT
            | C_PACK_BITSET_OUTPUT
            | C_PACK_REF_INPUT
            | C_PACK_REF_OUTPUT => Some(2),
            _ => None,
        }
    }

    fn apply_tail(&mut self, tp: &mut TheoryProof<'_>, head_eq: Step, tail: &[TermId]) -> Step {
        let mut cur = head_eq;
        for &arg in tail {
            let r_arg = tp.refl(arg);
            cur = tp.mk_comb(cur, r_arg);
        }
        let cur_rhs = eq_rhs(tp.arena(), cur);
        let rest = self.reduce(tp, cur_rhs);
        tp.trans(cur, rest)
    }

    /// Reduce `t` to normal form, returning a kernel-verified equality `⊢ t = t_nf`.
    fn reduce(&mut self, tp: &mut TheoryProof<'_>, t: TermId) -> Step {
        if let Some(&cached) = self.memo.get(&t) {
            return cached;
        }
        let res = self.reduce_uncached(tp, t);
        self.memo.insert(t, res);
        res
    }

    fn reduce_uncached(&mut self, tp: &mut TheoryProof<'_>, t: TermId) -> Step {
        let (head, args) = collect_spine(tp.arena(), t);

        // Exposed beta-redex `(λx. body) arg0 ...`
        if matches!(tp.arena().terms.get(head), Ok(TermKind::Abs(_, _))) && !args.is_empty() {
            let r0 = self.reduce(tp, args[0]);
            let a0 = eq_rhs(tp.arena(), r0);
            let rh = tp.refl(head);
            let c0 = tp.mk_comb(rh, r0);
            let b0 = tp.beta(head, a0);
            let step0 = tp.trans(c0, b0);
            return self.apply_tail(tp, step0, &args[1..]);
        }

        let const_info = match tp.arena().terms.get(head) {
            Ok(TermKind::Const(cid, ty_args)) => Some((*cid, ty_args.clone())),
            _ => None,
        };

        if let Some((cid, ty_args)) = const_info {
            let l = self.l();
            let ba = &self.h.bool_alg;

            // 1. Short-circuiting COND (including over-applied curried COND tables).
            if cid == C_COND && ty_args.len() == 1 && args.len() >= 3 {
                let res_ty = ty_args[0];
                let rc = self.reduce(tp, args[0]);
                let c_nf = eq_rhs(tp.arena(), rc);
                if is_const0(tp.arena(), c_nf, C_TRUE) {
                    let r_then = tp.refl(args[1]);
                    let r_else = tp.refl(args[2]);
                    let c_eq = tp.app_many_eq(head, &[rc, r_then, r_else]);
                    let ct_step = tp.cond_true_step(l, res_ty, args[1], args[2]);
                    let chosen = tp.trans(c_eq, ct_step);
                    return self.apply_tail(tp, chosen, &args[3..]);
                }
                if is_const0(tp.arena(), c_nf, C_FALSE) {
                    let r_then = tp.refl(args[1]);
                    let r_else = tp.refl(args[2]);
                    let c_eq = tp.app_many_eq(head, &[rc, r_then, r_else]);
                    let cf_step = tp.cond_false_step(l, res_ty, args[1], args[2]);
                    let chosen = tp.trans(c_eq, cf_step);
                    return self.apply_tail(tp, chosen, &args[3..]);
                }
                let rt = self.reduce(tp, args[1]);
                let re = self.reduce(tp, args[2]);
                let mut eqs = vec![rc, rt, re];
                for &extra in &args[3..] {
                    eqs.push(self.reduce(tp, extra));
                }
                return tp.app_many_eq(head, &eqs);
            }

            // 2. Boolean NOT
            if cid == C_NOT && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                if is_const0(tp.arena(), x_nf, C_TRUE) {
                    let schema = {
                        let a = tp.arena_mut();
                        let b = a.ty_bool();
                        let ct = mk_c_true(a);
                        let cf = mk_c_false(a);
                        let nt = mk_c_not(a, ct);
                        a.mk_eq_typed(b, nt, cf)
                    };
                    let step = tp.ref_thm_concl(l.not_t_eq, schema);
                    return tp.trans(c_eq, step);
                }
                if is_const0(tp.arena(), x_nf, C_FALSE) {
                    let schema = {
                        let a = tp.arena_mut();
                        let b = a.ty_bool();
                        let ct = mk_c_true(a);
                        let cf = mk_c_false(a);
                        let nf = mk_c_not(a, cf);
                        a.mk_eq_typed(b, nf, ct)
                    };
                    let step = tp.ref_thm_concl(l.not_f_eq, schema);
                    return tp.trans(c_eq, step);
                }
                return c_eq;
            }

            // 3. Boolean AND (short-circuiting)
            if cid == C_AND && args.len() == 2 {
                let ra = self.reduce(tp, args[0]);
                let a_nf = eq_rhs(tp.arena(), ra);
                if is_const0(tp.arena(), a_nf, C_FALSE) {
                    let rb = tp.refl(args[1]);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.and_f_l,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_and(a, cf, v)
                        },
                        |a, _| mk_c_false(a),
                        args[1],
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), a_nf, C_TRUE) {
                    let rb = self.reduce(tp, args[1]);
                    let b_nf = eq_rhs(tp.arena(), rb);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.and_t_l,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_and(a, ct, v)
                        },
                        |_, v| v,
                        b_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                let rb = self.reduce(tp, args[1]);
                let b_nf = eq_rhs(tp.arena(), rb);
                let c_eq = tp.app2_eq(head, ra, rb);
                if is_const0(tp.arena(), b_nf, C_TRUE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.and_t_r,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_and(a, v, ct)
                        },
                        |_, v| v,
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), b_nf, C_FALSE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.and_f_r,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_and(a, v, cf)
                        },
                        |a, _| mk_c_false(a),
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                return c_eq;
            }

            // 4. Boolean OR (short-circuiting)
            if cid == C_OR && args.len() == 2 {
                let ra = self.reduce(tp, args[0]);
                let a_nf = eq_rhs(tp.arena(), ra);
                if is_const0(tp.arena(), a_nf, C_TRUE) {
                    let rb = tp.refl(args[1]);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.or_t_l,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_or(a, ct, v)
                        },
                        |a, _| mk_c_true(a),
                        args[1],
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), a_nf, C_FALSE) {
                    let rb = self.reduce(tp, args[1]);
                    let b_nf = eq_rhs(tp.arena(), rb);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.or_f_l,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_or(a, cf, v)
                        },
                        |_, v| v,
                        b_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                let rb = self.reduce(tp, args[1]);
                let b_nf = eq_rhs(tp.arena(), rb);
                let c_eq = tp.app2_eq(head, ra, rb);
                if is_const0(tp.arena(), b_nf, C_TRUE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.or_t_r,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_or(a, v, ct)
                        },
                        |a, _| mk_c_true(a),
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), b_nf, C_FALSE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.or_f_r,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_or(a, v, cf)
                        },
                        |_, v| v,
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                return c_eq;
            }

            // 5. Pair projections FST / SND
            if (cid == C_FST || cid == C_SND) && args.len() == 1 {
                let rp = self.reduce(tp, args[0]);
                let p_nf = eq_rhs(tp.arena(), rp);
                let c_eq = tp.app_eq(head, rp);
                if let Some((ta, tb, pa, pb)) = dest_pair_term(tp.arena(), p_nf) {
                    let proj = if cid == C_FST {
                        tp.fst_pair_step(l, ta, tb, pa, pb)
                    } else {
                        tp.snd_pair_step(l, ta, tb, pa, pb)
                    };
                    let step = tp.trans(c_eq, proj);
                    let rhs = eq_rhs(tp.arena(), step);
                    let r_rhs = self.reduce(tp, rhs);
                    return tp.trans(step, r_rhs);
                }
                return c_eq;
            }

            // 6. REP_SEAT / REP_MASK / REP_EVENT / REP_REPLY eliminators
            if cid == C_REP_SEAT && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                for (k, &sc) in [C_SEAT_0, C_SEAT_1, C_SEAT_2, C_SEAT_3].iter().enumerate() {
                    if is_const0(tp.arena(), x_nf, sc) {
                        let schema = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let b2 = ty_bool2(a);
                            let s = a.mk_const0(sc);
                            let lhs = mk_rep_seat(a, s);
                            let hi = mk_bool_lit(a, (k & 2) != 0);
                            let lo = mk_bool_lit(a, (k & 1) != 0);
                            let rhs = mk_pair(a, b, b, hi, lo);
                            a.mk_eq_typed(b2, lhs, rhs)
                        };
                        let law = tp.ref_thm_concl(self.h.rep_seat_vals[k], schema);
                        return tp.trans(c_eq, law);
                    }
                }
                if let Ok((f, inner)) = dest_app(tp.arena(), x_nf) {
                    if is_const0(tp.arena(), f, C_ABS_SEAT) {
                        let (b2, schema) = {
                            let a = tp.arena_mut();
                            let b2 = ty_bool2(a);
                            let v0 = a.mk_fvar(0, b2);
                            let ab = mk_abs_seat(a, v0);
                            let lhs = mk_rep_seat(a, ab);
                            (b2, a.mk_eq_typed(b2, lhs, v0))
                        };
                        let r = tp.ref_thm_concl(self.h.rep_seat_abs_val, schema);
                        let law = tp.inst_term(r, vec![(0, b2, inner)]);
                        let step = tp.trans(c_eq, law);
                        let rhs = eq_rhs(tp.arena(), step);
                        let r_rhs = self.reduce(tp, rhs);
                        return tp.trans(step, r_rhs);
                    }
                }
                return c_eq;
            }

            if cid == C_REP_MASK && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                if let Ok((f, inner)) = dest_app(tp.arena(), x_nf) {
                    if is_const0(tp.arena(), f, C_ABS_MASK) {
                        let (b4, schema) = {
                            let a = tp.arena_mut();
                            let b4 = ty_bit4(a);
                            let v0 = a.mk_fvar(0, b4);
                            let ab = mk_abs_mask(a, v0);
                            let lhs = mk_rep_mask(a, ab);
                            (b4, a.mk_eq_typed(b4, lhs, v0))
                        };
                        let r = tp.ref_thm_concl(self.h.rep_mask_abs_val, schema);
                        let law = tp.inst_term(r, vec![(0, b4, inner)]);
                        let step = tp.trans(c_eq, law);
                        let rhs = eq_rhs(tp.arena(), step);
                        let r_rhs = self.reduce(tp, rhs);
                        return tp.trans(step, r_rhs);
                    }
                }
                return c_eq;
            }

            if cid == C_REP_EVENT && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                if let Ok((f, inner)) = dest_app(tp.arena(), x_nf) {
                    if is_const0(tp.arena(), f, C_RESERVE) {
                        let (t_s, schema) = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let t_s = ty_seat(a);
                            let pty = ty_pair(a, b, t_s);
                            let v0 = a.mk_fvar(0, t_s);
                            let ev = mk_reserve(a, v0);
                            let lhs = mk_rep_event(a, ev);
                            let cf = mk_c_false(a);
                            let rhs = mk_pair(a, b, t_s, cf, v0);
                            (t_s, a.mk_eq_typed(pty, lhs, rhs))
                        };
                        let r = tp.ref_thm_concl(self.h.rep_event_reserve, schema);
                        let law = tp.inst_term(r, vec![(0, t_s, inner)]);
                        return tp.trans(c_eq, law);
                    }
                    if is_const0(tp.arena(), f, C_RELEASE) {
                        let (t_s, schema) = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let t_s = ty_seat(a);
                            let pty = ty_pair(a, b, t_s);
                            let v0 = a.mk_fvar(0, t_s);
                            let ev = mk_release(a, v0);
                            let lhs = mk_rep_event(a, ev);
                            let ct = mk_c_true(a);
                            let rhs = mk_pair(a, b, t_s, ct, v0);
                            (t_s, a.mk_eq_typed(pty, lhs, rhs))
                        };
                        let r = tp.ref_thm_concl(self.h.rep_event_release, schema);
                        let law = tp.inst_term(r, vec![(0, t_s, inner)]);
                        return tp.trans(c_eq, law);
                    }
                    if is_const0(tp.arena(), f, C_ABS_EVENT) {
                        let (pty, schema) = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let t_s = ty_seat(a);
                            let pty = ty_pair(a, b, t_s);
                            let v0 = a.mk_fvar(0, pty);
                            let ev = mk_abs_event(a, v0);
                            let lhs = mk_rep_event(a, ev);
                            (pty, a.mk_eq_typed(pty, lhs, v0))
                        };
                        let r = tp.ref_thm_concl(self.h.rep_event_abs_val, schema);
                        let law = tp.inst_term(r, vec![(0, pty, inner)]);
                        let step = tp.trans(c_eq, law);
                        let rhs = eq_rhs(tp.arena(), step);
                        let r_rhs = self.reduce(tp, rhs);
                        return tp.trans(step, r_rhs);
                    }
                }
                return c_eq;
            }

            if cid == C_REP_REPLY && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                for (rc, thm, hi, lo) in [
                    (C_REPLY_BOOKED, self.h.rep_reply_booked, false, false),
                    (C_REPLY_BUSY, self.h.rep_reply_busy, false, true),
                    (C_REPLY_RELEASED, self.h.rep_reply_released, true, false),
                ] {
                    if is_const0(tp.arena(), x_nf, rc) {
                        let schema = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let b2 = ty_bool2(a);
                            let rep = a.mk_const0(rc);
                            let lhs = mk_rep_reply(a, rep);
                            let bhi = mk_bool_lit(a, hi);
                            let blo = mk_bool_lit(a, lo);
                            let rhs = mk_pair(a, b, b, bhi, blo);
                            a.mk_eq_typed(b2, lhs, rhs)
                        };
                        let law = tp.ref_thm_concl(thm, schema);
                        return tp.trans(c_eq, law);
                    }
                }
                return c_eq;
            }

            // 7. Unfoldable Seats constants (call-by-value)
            if let Some(arity) = Self::unfold_arity(cid) {
                if args.len() >= arity {
                    let mut red_eqs = Vec::with_capacity(arity);
                    let mut red_args = Vec::with_capacity(arity);
                    for &arg in &args[..arity] {
                        let r = self.reduce(tp, arg);
                        red_args.push(eq_rhs(tp.arena(), r));
                        red_eqs.push(r);
                    }
                    let c_eq = if arity == 0 {
                        tp.refl(head)
                    } else {
                        tp.app_many_eq(head, &red_eqs)
                    };
                    if let Some(unf) = self.unfold_seats_const(tp, cid, &red_args) {
                        let step = tp.trans(c_eq, unf);
                        return self.apply_tail(tp, step, &args[arity..]);
                    }
                }
            }
        }

        // Default: reduce each argument structurally.
        if args.is_empty() {
            tp.refl(t)
        } else {
            let mut eqs = Vec::with_capacity(args.len());
            for &arg in &args {
                eqs.push(self.reduce(tp, arg));
            }
            tp.app_many_eq(head, &eqs)
        }
    }
}

// ============================================================================
// Reusable Case-Split & Bijection Step Helpers
// ============================================================================

fn normalize_forall_pred(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    fvar_id: u32,
    ty: TypeId,
    pred: TermId,
    raw: Step,
) -> Step {
    let kx = tp.arena_mut().mk_fvar(fvar_id, ty);
    let p_kx = tp.forall_elim(l, raw, kx);
    let body = if matches!(tp.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
        let b = tp.beta(pred, kx);
        tp.eq_mp(b, p_kx)
    } else {
        p_kx
    };
    tp.forall_intro(l, fvar_id, ty, body)
}

fn apply_seat_cases(tp: &mut TheoryProof<'_>, h: &SeatsHashes, pred: TermId, cases: [Step; 4]) -> Step {
    let l = &h.sim.nat_list.logic;
    let (p_ty, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let ts = ty_seat(a);
        let p_ty = a.ty_fun(ts, b);
        let vp = a.mk_fvar(0, p_ty);
        let vs = a.mk_fvar(1, ts);
        let p0 = { let s = mk_seat_lit(a, 0); a.mk_app(vp, s) };
        let p1 = { let s = mk_seat_lit(a, 1); a.mk_app(vp, s) };
        let p2 = { let s = mk_seat_lit(a, 2); a.mk_app(vp, s) };
        let p3 = { let s = mk_seat_lit(a, 3); a.mk_app(vp, s) };
        let ps = a.mk_app(vp, vs);
        let all_s = mk_c_forall(a, 1, ts, ps);
        let i3 = mk_c_imp(a, p3, all_s);
        let i2 = mk_c_imp(a, p2, i3);
        let i1 = mk_c_imp(a, p1, i2);
        (p_ty, mk_c_imp(a, p0, i1))
    };
    let r = tp.ref_thm_concl(h.seat_cases, schema);
    let inst = tp.inst_term(r, vec![(0, p_ty, pred)]);
    let mut folded = Vec::with_capacity(4);
    for (k, c) in cases.into_iter().enumerate() {
        let s_k = mk_seat_lit(tp.arena_mut(), k as u8);
        let expected = tp.arena_mut().mk_app(pred, s_k);
        if c.concl == expected {
            folded.push(c);
        } else {
            let b = tp.beta(pred, s_k);
            folded.push(tp.eq_mp_rev(b, c));
        }
    }
    let raw = tp.mp_many(l, inst, &folded);
    let ts = ty_seat(tp.arena_mut());
    normalize_forall_pred(tp, l, 999_001, ts, pred, raw)
}

fn apply_seat_mask_bits_elim(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    pred: TermId,
    th_all_bits: Step,
) -> Step {
    let l = &h.sim.nat_list.logic;
    let (p_ty, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let tm = ty_seat_mask(a);
        let p_ty = a.ty_fun(tm, b);
        let vp = a.mk_fvar(0, p_ty);
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let vm = a.mk_fvar(5, tm);
        let b4 = mk_bit4(a, b0, b1, b2, b3);
        let m_bits = mk_abs_mask(a, b4);
        let p_bits = a.mk_app(vp, m_bits);
        let all_bits = mk_forall_many(a, &[(1, b), (2, b), (3, b), (4, b)], p_bits);
        let pm = a.mk_app(vp, vm);
        let all_m = mk_c_forall(a, 5, tm, pm);
        (p_ty, mk_c_imp(a, all_bits, all_m))
    };
    let r = tp.ref_thm_concl(h.seat_mask_bits_elim, schema);
    let inst = tp.inst_term(r, vec![(0, p_ty, pred)]);
    let th_folded = if matches!(tp.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
        let b = tp.arena().ty_bool();
        let k0 = tp.arena_mut().mk_fvar(999_010, b);
        let k1 = tp.arena_mut().mk_fvar(999_011, b);
        let k2 = tp.arena_mut().mk_fvar(999_012, b);
        let k3 = tp.arena_mut().mk_fvar(999_013, b);
        let body = tp.forall_elim_many(l, th_all_bits, &[k0, k1, k2, k3]);
        let m_arg = {
            let a = tp.arena_mut();
            let b4 = mk_bit4(a, k0, k1, k2, k3);
            mk_abs_mask(a, b4)
        };
        let beq = tp.beta(pred, m_arg);
        let p_app = tp.eq_mp_rev(beq, body);
        tp.forall_intro_many(
            l,
            &[(999_010, b), (999_011, b), (999_012, b), (999_013, b)],
            p_app,
        )
    } else {
        th_all_bits
    };
    let raw = tp.mp(l, inst, th_folded);
    let tm = ty_seat_mask(tp.arena_mut());
    normalize_forall_pred(tp, l, 999_002, tm, pred, raw)
}

fn apply_seat_mask_cases(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    pred: TermId,
    cases: &[Step; 16],
) -> Step {
    let l = &h.sim.nat_list.logic;
    let (p_ty, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let tm = ty_seat_mask(a);
        let p_ty = a.ty_fun(tm, b);
        let vp = a.mk_fvar(0, p_ty);
        let vm = a.mk_fvar(1, tm);
        let pm = a.mk_app(vp, vm);
        let mut cur = mk_c_forall(a, 1, tm, pm);
        for m in (0..16u8).rev() {
            let ml = mk_mask_lit(a, m);
            let pml = a.mk_app(vp, ml);
            cur = mk_c_imp(a, pml, cur);
        }
        (p_ty, cur)
    };
    let r = tp.ref_thm_concl(h.seat_mask_cases, schema);
    let inst = tp.inst_term(r, vec![(0, p_ty, pred)]);
    let mut folded = Vec::with_capacity(16);
    for (m, &c) in cases.iter().enumerate() {
        let ml = mk_mask_lit(tp.arena_mut(), m as u8);
        let expected = tp.arena_mut().mk_app(pred, ml);
        if c.concl == expected {
            folded.push(c);
        } else {
            let b = tp.beta(pred, ml);
            folded.push(tp.eq_mp_rev(b, c));
        }
    }
    let raw = tp.mp_many(l, inst, &folded);
    let tm = ty_seat_mask(tp.arena_mut());
    normalize_forall_pred(tp, l, 999_003, tm, pred, raw)
}

fn apply_seats_event_cases(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    pred: TermId,
    cases: &[Step; 8],
) -> Step {
    let l = &h.sim.nat_list.logic;
    let (p_ty, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let tev = ty_seats_event(a);
        let p_ty = a.ty_fun(tev, b);
        let vp = a.mk_fvar(0, p_ty);
        let vev = a.mk_fvar(1, tev);
        let pev = a.mk_app(vp, vev);
        let mut cur = mk_c_forall(a, 1, tev, pev);
        for idx in (0..8u8).rev() {
            let ev = mk_event_lit(a, idx >= 4, idx & 3);
            let p_e = a.mk_app(vp, ev);
            cur = mk_c_imp(a, p_e, cur);
        }
        (p_ty, cur)
    };
    let r = tp.ref_thm_concl(h.seats_event_cases, schema);
    let inst = tp.inst_term(r, vec![(0, p_ty, pred)]);
    let mut folded = Vec::with_capacity(8);
    for (idx, &c) in cases.iter().enumerate() {
        let ev = mk_event_lit(tp.arena_mut(), idx >= 4, (idx as u8) & 3);
        let expected = tp.arena_mut().mk_app(pred, ev);
        if c.concl == expected {
            folded.push(c);
        } else {
            let b = tp.beta(pred, ev);
            folded.push(tp.eq_mp_rev(b, c));
        }
    }
    let raw = tp.mp_many(l, inst, &folded);
    let tev = ty_seats_event(tp.arena_mut());
    normalize_forall_pred(tp, l, 999_004, tev, pred, raw)
}

fn rep_ref_eq_encode_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, r_tm: TermId) -> Step {
    let (t_rr, schema) = {
        let a = tp.arena_mut();
        let t_rr = ty_rep_ref(a);
        let w16 = ty_word16(a);
        let vr = a.mk_fvar(0, t_rr);
        let lhs = mk_rep_rep_ref(a, vr);
        let c_abs = a.mk_const0(C_ABS_REF);
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let ar = a.mk_app(c_abs, vr);
        let rhs = a.mk_app(c_enc, ar);
        let eq = a.mk_eq_typed(w16, lhs, rhs);
        (t_rr, mk_c_forall(a, 0, t_rr, eq))
    };
    let r = tp.ref_thm_concl(h.rep_ref_eq_encode, schema);
    let _ = t_rr;
    tp.forall_elim(&h.sim.nat_list.logic, r, r_tm)
}

fn rep_bitset_eq_encode_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, b_tm: TermId) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let t_rb = ty_rep_bitset(a);
        let w16 = ty_word16(a);
        let vb = a.mk_fvar(0, t_rb);
        let lhs = mk_rep_rep_bitset(a, vb);
        let c_abs = a.mk_const0(C_ABS_BITSET);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let ab = a.mk_app(c_abs, vb);
        let rhs = a.mk_app(c_enc, ab);
        let eq = a.mk_eq_typed(w16, lhs, rhs);
        mk_c_forall(a, 0, t_rb, eq)
    };
    let r = tp.ref_thm_concl(h.rep_bitset_eq_encode, schema);
    tp.forall_elim(&h.sim.nat_list.logic, r, b_tm)
}

fn rep_rep_ref_abs_from_valid(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    w_tm: TermId,
    th_valid: Step,
) -> Step {
    let (w16, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let c_val = a.mk_const0(C_IS_VALID_REP_REF);
        let lhs = a.mk_app(c_val, vw);
        let aw = mk_abs_rep_ref(a, vw);
        let raw = mk_rep_rep_ref(a, aw);
        let rhs = a.mk_eq_typed(w16, raw, vw);
        (w16, a.mk_eq_typed(b, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.rep_ref_bij.rep_abs, schema);
    let inst = tp.inst_term(r, vec![(0, w16, w_tm)]);
    tp.eq_mp(inst, th_valid)
}

fn rep_rep_bitset_abs_from_valid(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    w_tm: TermId,
    th_valid: Step,
) -> Step {
    let (w16, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let c_val = a.mk_const0(C_IS_VALID_REP_BITSET);
        let lhs = a.mk_app(c_val, vw);
        let aw = mk_abs_rep_bitset(a, vw);
        let raw = mk_rep_rep_bitset(a, aw);
        let rhs = a.mk_eq_typed(w16, raw, vw);
        (w16, a.mk_eq_typed(b, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.rep_bitset_bij.rep_abs, schema);
    let inst = tp.inst_term(r, vec![(0, w16, w_tm)]);
    tp.eq_mp(inst, th_valid)
}

fn abs_ref_unfold_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, r_tm: TermId) -> Step {
    let (t_rr, schema) = {
        let a = tp.arena_mut();
        let t_rr = ty_rep_ref(a);
        let t_m = ty_seat_mask(a);
        let vr = a.mk_fvar(0, t_rr);
        let c_abs = a.mk_const0(C_ABS_REF);
        let c_aw = a.mk_const0(C_ABS_REF_WORD);
        let lhs = a.mk_app(c_abs, vr);
        let rr = mk_rep_rep_ref(a, vr);
        let rhs = a.mk_app(c_aw, rr);
        (t_rr, a.mk_eq_typed(t_m, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.abs_ref_unfold, schema);
    tp.inst_term(r, vec![(0, t_rr, r_tm)])
}

fn abs_bitset_unfold_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, b_tm: TermId) -> Step {
    let (t_rb, schema) = {
        let a = tp.arena_mut();
        let t_rb = ty_rep_bitset(a);
        let t_m = ty_seat_mask(a);
        let vb = a.mk_fvar(0, t_rb);
        let c_abs = a.mk_const0(C_ABS_BITSET);
        let c_aw = a.mk_const0(C_ABS_BITSET_WORD);
        let lhs = a.mk_app(c_abs, vb);
        let rb = mk_rep_rep_bitset(a, vb);
        let rhs = a.mk_app(c_aw, rb);
        (t_rb, a.mk_eq_typed(t_m, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.abs_bitset_unfold, schema);
    tp.inst_term(r, vec![(0, t_rb, b_tm)])
}

fn abs_ref_word_encode_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, m_tm: TermId) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let t_m = ty_seat_mask(a);
        let vm = a.mk_fvar(0, t_m);
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let c_aw = a.mk_const0(C_ABS_REF_WORD);
        let enc = a.mk_app(c_enc, vm);
        let lhs = a.mk_app(c_aw, enc);
        let eq = a.mk_eq_typed(t_m, lhs, vm);
        mk_c_forall(a, 0, t_m, eq)
    };
    let r = tp.ref_thm_concl(h.abs_ref_word_encode, schema);
    tp.forall_elim(&h.sim.nat_list.logic, r, m_tm)
}

fn is_valid_rep_ref_encode_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, m_tm: TermId) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let t_m = ty_seat_mask(a);
        let vm = a.mk_fvar(0, t_m);
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let c_val = a.mk_const0(C_IS_VALID_REP_REF);
        let enc = a.mk_app(c_enc, vm);
        let body = a.mk_app(c_val, enc);
        mk_c_forall(a, 0, t_m, body)
    };
    let r = tp.ref_thm_concl(h.is_valid_rep_ref_encode, schema);
    tp.forall_elim(&h.sim.nat_list.logic, r, m_tm)
}

fn abs_bitset_word_encode_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, m_tm: TermId) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let t_m = ty_seat_mask(a);
        let vm = a.mk_fvar(0, t_m);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_aw = a.mk_const0(C_ABS_BITSET_WORD);
        let enc = a.mk_app(c_enc, vm);
        let lhs = a.mk_app(c_aw, enc);
        let eq = a.mk_eq_typed(t_m, lhs, vm);
        mk_c_forall(a, 0, t_m, eq)
    };
    let r = tp.ref_thm_concl(h.abs_bitset_word_encode, schema);
    tp.forall_elim(&h.sim.nat_list.logic, r, m_tm)
}

fn is_valid_rep_bitset_encode_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, m_tm: TermId) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let t_m = ty_seat_mask(a);
        let vm = a.mk_fvar(0, t_m);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_val = a.mk_const0(C_IS_VALID_REP_BITSET);
        let enc = a.mk_app(c_enc, vm);
        let body = a.mk_app(c_val, enc);
        mk_c_forall(a, 0, t_m, body)
    };
    let r = tp.ref_thm_concl(h.is_valid_rep_bitset_encode, schema);
    tp.forall_elim(&h.sim.nat_list.logic, r, m_tm)
}

fn admit_bool_alg_law(
    core: &mut Core,
    l: &LogicHashes,
    build_eq: impl Fn(&mut HolArena, TermId) -> (TermId, TermId),
    t_thm: Hash,
    f_thm: Hash,
    t_is_refl: bool,
    f_is_refl: bool,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_nat_list_sigs(&mut a);
    let b = a.ty_bool();
    let v0 = a.mk_fvar(0, b);
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);
    let (lt, rt) = build_eq(&mut a, ct);
    let (lf, rf) = build_eq(&mut a, cf);
    let (l0, r0) = build_eq(&mut a, v0);
    let eq0 = a.mk_eq_typed(b, l0, r0);
    let pred = mk_lam(&mut a, 0, b, eq0);

    let mut tp = TheoryProof::new(&mut a);
    let th_t = if t_is_refl {
        tp.refl(lt)
    } else {
        let s = tp.arena_mut().mk_eq_typed(b, lt, rt);
        tp.ref_thm_concl(t_thm, s)
    };
    let th_f = if f_is_refl {
        tp.refl(lf)
    } else {
        let s = tp.arena_mut().mk_eq_typed(b, lf, rf);
        tp.ref_thm_concl(f_thm, s)
    };
    let all = tp.bool_ind_step(l, pred, th_t, th_f);
    let _ = tp.forall_elim(l, all, v0);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

// ============================================================================
// Main Admission Function: `admit_seats_theory`
// ============================================================================

/// Admit the complete `Seats` machine theory, generic forward simulation &
/// live-migration theorems, narrow DetWasm equivalence theorems, and negative
/// counterexample proofs into `core`.
///
/// Idempotent: safe to call repeatedly on the same `Core`.
/// Foundational-only: uses zero non-foundational axioms.
pub fn admit_seats_theory(core: &mut Core) -> Result<SeatsHashes, CoreError> {
    let sim = admit_simulation(core)?;
    let l = sim.nat_list.logic;
    let z = [0u8; 32];
    let z_bij = TypeBijectionHashes {
        abs_rep_fn: z,
        rep_abs_fn: z,
        abs_rep: z,
        rep_abs: z,
        rep_prop: z,
        rep_inj: z,
    };

    // ---- Phase A: Boolean algebraic reduction laws ----
    let bool_alg = BoolAlgHashes {
        and_t_l: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let ct = mk_c_true(a);
                (mk_c_and(a, ct, v), v)
            },
            l.and_tt_eq,
            l.and_tf_eq,
            false,
            false,
        )?,
        and_f_l: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let cf = mk_c_false(a);
                (mk_c_and(a, cf, v), cf)
            },
            l.and_ft_eq,
            l.and_ff_eq,
            false,
            false,
        )?,
        and_t_r: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let ct = mk_c_true(a);
                (mk_c_and(a, v, ct), v)
            },
            l.and_tt_eq,
            l.and_ft_eq,
            false,
            false,
        )?,
        and_f_r: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let cf = mk_c_false(a);
                (mk_c_and(a, v, cf), cf)
            },
            l.and_tf_eq,
            l.and_ff_eq,
            false,
            false,
        )?,
        or_t_l: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let ct = mk_c_true(a);
                (mk_c_or(a, ct, v), ct)
            },
            l.or_tt_eq,
            l.or_tf_eq,
            false,
            false,
        )?,
        or_f_l: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let cf = mk_c_false(a);
                (mk_c_or(a, cf, v), v)
            },
            l.or_ft_eq,
            l.or_ff_eq,
            false,
            false,
        )?,
        or_t_r: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let ct = mk_c_true(a);
                (mk_c_or(a, v, ct), ct)
            },
            l.or_tt_eq,
            l.or_ft_eq,
            false,
            false,
        )?,
        or_f_r: admit_bool_alg_law(
            core,
            &l,
            |a, v| {
                let cf = mk_c_false(a);
                (mk_c_or(a, v, cf), v)
            },
            l.or_tf_eq,
            l.or_ff_eq,
            false,
            false,
        )?,
    };

    let mut h = SeatsHashes {
        sim,
        bool_alg,
        seat_bij: z_bij,
        rep_seat_abs_val: z,
        mask_bij: z_bij,
        rep_mask_abs_val: z,
        event_bij: z_bij,
        rep_event_abs_val: z,
        reply_bij: z_bij,
        seat_defs: [z; 4],
        rep_seat_vals: [z; 4],
        reserve_def: z,
        reserve_unfold: z,
        rep_event_reserve: z,
        release_def: z,
        release_unfold: z,
        rep_event_release: z,
        booked_def: z,
        busy_def: z,
        released_def: z,
        rep_reply_booked: z,
        rep_reply_busy: z,
        rep_reply_released: z,
        busy_neq_booked: z,
        booked_neq_released: z,
        busy_neq_released: z,
        seat_cases: z,
        seat_mask_bits_elim: z,
        seat_mask_cases: z,
        seats_event_cases: z,
        seat_in_mask_def: z,
        seat_in_mask_unfold: z,
        mask_set_bit_def: z,
        mask_set_bit_unfold: z,
        mask_clear_bit_def: z,
        mask_clear_bit_unfold: z,
        seats_free_view_def: z,
        seats_free_view_unfold: z,
        seats_spec_init_def: z,
        seats_spec_inv_def: z,
        seats_spec_inv_unfold: z,
        seats_spec_step_def: z,
        seats_spec_step_unfold: z,
        seats_spec_step_rel_def: z,
        seats_spec_step_rel_unfold: z,
        seats_free_view_complement: z,
        seats_no_double_booking: z,
        seats_spec_preserves_inv: z,
        encode_ref_word_def: z,
        encode_ref_word_unfold: z,
        abs_ref_word_def: z,
        abs_ref_word_unfold: z,
        is_valid_rep_ref_def: z,
        is_valid_rep_ref_unfold: z,
        rep_ref_bij: z_bij,
        abs_ref_def: z,
        abs_ref_unfold: z,
        abs_ref_word_encode: z,
        is_valid_rep_ref_encode: z,
        rep_ref_eq_encode: z,
        abs_ref_inj: z,
        encode_bitset_word_def: z,
        encode_bitset_word_unfold: z,
        abs_bitset_word_def: z,
        abs_bitset_word_unfold: z,
        is_valid_rep_bitset_def: z,
        is_valid_rep_bitset_unfold: z,
        rep_bitset_bij: z_bij,
        abs_bitset_def: z,
        abs_bitset_unfold: z,
        abs_bitset_word_encode: z,
        is_valid_rep_bitset_encode: z,
        rep_bitset_eq_encode: z,
        abs_bitset_inj: z,
        seats_ref_step_word_def: z,
        seats_ref_step_word_unfold: z,
        seats_bitset_step_word_def: z,
        seats_bitset_step_word_unfold: z,
        migrate_ref_to_bitset_word_def: z,
        migrate_ref_to_bitset_word_unfold: z,
        migrate_bitset_to_ref_word_def: z,
        migrate_bitset_to_ref_word_unfold: z,
        seats_ref_init_def: z,
        seats_ref_step_def: z,
        seats_ref_step_unfold: z,
        seats_bitset_init_def: z,
        seats_bitset_step_def: z,
        seats_bitset_step_unfold: z,
        migrate_ref_to_bitset_def: z,
        migrate_ref_to_bitset_unfold: z,
        migrate_bitset_to_ref_def: z,
        migrate_bitset_to_ref_unfold: z,
        seats_sim_rel_def: z,
        seats_sim_rel_unfold: z,
        seats_sim_rel_rev_def: z,
        seats_sim_rel_rev_unfold: z,
        seats_ref_step_128: z,
        seats_ref_forward_sim: z,
        seats_ref_trace_refines: z,
        seats_bitset_step_128: z,
        seats_bitset_forward_sim: z,
        seats_bitset_trace_refines: z,
        seats_ref_bitset_rel_sim: z,
        seats_ref_bitset_trace_obs_eq: z,
        seats_migrate_ref_to_bitset_16: z,
        seats_migrate_preserves_abs: z,
        seats_live_migration_refines: z,
        seats_migrate_bitset_to_ref_16: z,
        seats_migrate_back_preserves_abs: z,
        seats_live_migration_back_refines: z,
        seats_migrate_roundtrip_ref: z,
        seats_migrate_roundtrip_bitset: z,
        seats_live_migration_obs_eq: z,
        seats_live_migration_back_obs_eq: z,
        ref_mask_bytes_def: z,
        ref_mask_bytes_unfold: z,
        bitset_mask_bytes_def: z,
        bitset_mask_bytes_unfold: z,
        ref_mask_outcome_def: z,
        ref_mask_outcome_unfold: z,
        bitset_mask_outcome_def: z,
        bitset_mask_outcome_unfold: z,
        pack_bitset_input_def: z,
        pack_bitset_input_unfold: z,
        pack_bitset_output_def: z,
        pack_bitset_output_unfold: z,
        pack_ref_input_def: z,
        pack_ref_input_unfold: z,
        pack_ref_output_def: z,
        pack_ref_output_unfold: z,
        ref_wasm_hash: z,
        bitset_wasm_hash: z,
        migrate_fwd_wasm_hash: z,
        migrate_back_wasm_hash: z,
        seats_migrate_narrow_mod_exact_16: z,
        seats_migrate_back_narrow_mod_exact_16: z,
        seats_bitset_narrow_mod_exact_128: z,
        seats_ref_narrow_mod_exact_128: z,
        buggy_double_book_step_word_def: z,
        buggy_double_book_step_word_unfold: z,
        buggy_double_book_step_def: z,
        buggy_double_book_step_unfold: z,
        buggy_migrate_word_def: z,
        buggy_migrate_word_unfold: z,
        buggy_migrate_def: z,
        buggy_migrate_unfold: z,
        buggy_double_booking_violates_trace_refinement: z,
        buggy_double_booking_violates_refinement: z,
        buggy_migration_violates_preservation: z,
        buggy_migration_violates_trace_refinement: z,
    };

    // ---- Phase B: Witnessed DefTypes (`Seat`, `SeatMask`, `SeatsEvent`, `SeatsReply`) ----
    let admit_total_rep_abs = |core: &mut Core,
                               rep_abs_hash: Hash,
                               abs_id: u32,
                               rep_id: u32,
                               mk_rep_ty: fn(&mut HolArena) -> TypeId|
     -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let rep_ty = mk_rep_ty(&mut a);
        let b = a.ty_bool();
        let v0 = a.mk_fvar(0, rep_ty);
        let ct = mk_c_true(&mut a);
        let pred = a.mk_abs(rep_ty, ct);
        let pr = a.mk_app(pred, v0);
        let abs_c = a.mk_const0(abs_id);
        let rep_c = a.mk_const0(rep_id);
        let av0 = a.mk_app(abs_c, v0);
        let rav0 = a.mk_app(rep_c, av0);
        let eq = a.mk_eq_typed(rep_ty, rav0, v0);
        let ra_schema = a.mk_eq_typed(b, pr, eq);

        let mut tp = TheoryProof::new(&mut a);
        let ra = tp.ref_thm_concl(rep_abs_hash, ra_schema);
        let br = tp.beta(pred, v0);
        let truth = tp.truth(&l);
        let pr_th = tp.eq_mp_rev(br, truth);
        let _ = tp.eq_mp(ra, pr_th);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    h.seat_bij = admit_type_with_bijection(
        core,
        &l,
        TY_SEAT,
        0,
        C_ABS_SEAT,
        C_REP_SEAT,
        register_simulation_sigs,
        |a| {
            let b2 = ty_bool2(a);
            let ct = mk_c_true(a);
            (a.mk_abs(b2, ct), b2)
        },
        |tp| {
            let b = tp.arena().ty_bool();
            let b2 = ty_bool2(tp.arena_mut());
            let ct = mk_c_true(tp.arena_mut());
            let pred = tp.arena_mut().mk_abs(b2, ct);
            let cf = mk_c_false(tp.arena_mut());
            let w = mk_pair(tp.arena_mut(), b, b, cf, cf);
            let br = tp.beta(pred, w);
            let tr = tp.truth(&l);
            tp.eq_mp_rev(br, tr)
        },
    )?;
    h.rep_seat_abs_val = admit_total_rep_abs(core, h.seat_bij.rep_abs, C_ABS_SEAT, C_REP_SEAT, ty_bool2)?;

    h.mask_bij = admit_type_with_bijection(
        core,
        &l,
        TY_SEAT_MASK,
        0,
        C_ABS_MASK,
        C_REP_MASK,
        register_simulation_sigs,
        |a| {
            let b4 = ty_bit4(a);
            let ct = mk_c_true(a);
            (a.mk_abs(b4, ct), b4)
        },
        |tp| {
            let b4 = ty_bit4(tp.arena_mut());
            let ct = mk_c_true(tp.arena_mut());
            let pred = tp.arena_mut().mk_abs(b4, ct);
            let w = mk_zero_nibble(tp.arena_mut());
            let br = tp.beta(pred, w);
            let tr = tp.truth(&l);
            tp.eq_mp_rev(br, tr)
        },
    )?;
    h.rep_mask_abs_val = admit_total_rep_abs(core, h.mask_bij.rep_abs, C_ABS_MASK, C_REP_MASK, ty_bit4)?;

    // Seat constructors SEAT_0..SEAT_3 and REP_SEAT SEAT_k = (hi, lo)
    for (k, &sc) in [C_SEAT_0, C_SEAT_1, C_SEAT_2, C_SEAT_3].iter().enumerate() {
        let hi = (k & 2) != 0;
        let lo = (k & 1) != 0;
        let def_h = admit_or_reuse_def_const(core, sc, 0, register_seats_sigs, |a| {
            let b = a.ty_bool();
            let bhi = mk_bool_lit(a, hi);
            let blo = mk_bool_lit(a, lo);
            let pr = mk_pair(a, b, b, bhi, blo);
            mk_abs_seat(a, pr)
        })?;
        h.seat_defs[k] = def_h;

        h.rep_seat_vals[k] = {
            let mut a = TheoryArena::new();
            register_seats_sigs(&mut a);
            let b = a.ty_bool();
            let b2 = ty_bool2(&mut a);
            let ts = ty_seat(&mut a);
            let s_c = a.mk_const0(sc);
            let bhi = mk_bool_lit(&mut a, hi);
            let blo = mk_bool_lit(&mut a, lo);
            let pr = mk_pair(&mut a, b, b, bhi, blo);
            let ab = mk_abs_seat(&mut a, pr);
            let def_concl = a.mk_eq_typed(ts, s_c, ab);
            let v0 = a.mk_fvar(0, b2);
            let ab0 = mk_abs_seat(&mut a, v0);
            let rab0 = mk_rep_seat(&mut a, ab0);
            let ra_schema = a.mk_eq_typed(b2, rab0, v0);
            let rep_c = a.mk_const0(C_REP_SEAT);

            let mut tp = TheoryProof::new(&mut a);
            let d = tp.ref_thm_concl(def_h, def_concl);
            let e1 = tp.app_eq(rep_c, d);
            let ra_r = tp.ref_thm_concl(h.rep_seat_abs_val, ra_schema);
            let e2 = tp.inst_term(ra_r, vec![(0, b2, pr)]);
            let _ = tp.trans(e1, e2);
            core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
        };
    }

    // TY_SEATS_EVENT
    h.event_bij = admit_type_with_bijection(
        core,
        &l,
        TY_SEATS_EVENT,
        0,
        C_ABS_EVENT,
        C_REP_EVENT,
        register_seats_sigs,
        |a| {
            let b = a.ty_bool();
            let ts = ty_seat(a);
            let pty = ty_pair(a, b, ts);
            let ct = mk_c_true(a);
            (a.mk_abs(pty, ct), pty)
        },
        |tp| {
            let b = tp.arena().ty_bool();
            let ts = ty_seat(tp.arena_mut());
            let pty = ty_pair(tp.arena_mut(), b, ts);
            let ct = mk_c_true(tp.arena_mut());
            let pred = tp.arena_mut().mk_abs(pty, ct);
            let cf = mk_c_false(tp.arena_mut());
            let s0 = mk_seat_lit(tp.arena_mut(), 0);
            let w = mk_pair(tp.arena_mut(), b, ts, cf, s0);
            let br = tp.beta(pred, w);
            let tr = tp.truth(&l);
            tp.eq_mp_rev(br, tr)
        },
    )?;
    h.rep_event_abs_val = admit_total_rep_abs(core, h.event_bij.rep_abs, C_ABS_EVENT, C_REP_EVENT, |a| {
        let b = a.ty_bool();
        let ts = ty_seat(a);
        ty_pair(a, b, ts)
    })?;

    // C_RESERVE & C_RELEASE
    h.reserve_def = admit_or_reuse_def_const(core, C_RESERVE, 0, register_seats_sigs, |a| {
        let b = a.ty_bool();
        let ts = ty_seat(a);
        let vs = a.mk_fvar(0, ts);
        let cf = mk_c_false(a);
        let pr = mk_pair(a, b, ts, cf, vs);
        let body = mk_abs_event(a, pr);
        mk_lam(a, 0, ts, body)
    })?;
    h.reserve_unfold = admit_unfold_eq(
        core,
        C_RESERVE,
        0,
        h.reserve_def,
        |a| vec![ty_seat(a)],
        register_seats_sigs,
        |a| {
            let b = a.ty_bool();
            let ts = ty_seat(a);
            let vs = a.mk_fvar(0, ts);
            let cf = mk_c_false(a);
            let pr = mk_pair(a, b, ts, cf, vs);
            let body = mk_abs_event(a, pr);
            mk_lam(a, 0, ts, body)
        },
    )?;
    h.rep_event_reserve = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let ts = ty_seat(&mut a);
        let tev = ty_seats_event(&mut a);
        let pty = ty_pair(&mut a, b, ts);
        let vs = a.mk_fvar(0, ts);
        let cf = mk_c_false(&mut a);
        let pr = mk_pair(&mut a, b, ts, cf, vs);
        let ev = mk_reserve(&mut a, vs);
        let ab = mk_abs_event(&mut a, pr);
        let unf_s = a.mk_eq_typed(tev, ev, ab);
        let vp = a.mk_fvar(0, pty);
        let abp = mk_abs_event(&mut a, vp);
        let rabp = mk_rep_event(&mut a, abp);
        let ra_s = a.mk_eq_typed(pty, rabp, vp);
        let rep_c = a.mk_const0(C_REP_EVENT);

        let mut tp = TheoryProof::new(&mut a);
        let u = tp.ref_thm_concl(h.reserve_unfold, unf_s);
        let e1 = tp.app_eq(rep_c, u);
        let ra_r = tp.ref_thm_concl(h.rep_event_abs_val, ra_s);
        let e2 = tp.inst_term(ra_r, vec![(0, pty, pr)]);
        let _ = tp.trans(e1, e2);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.release_def = admit_or_reuse_def_const(core, C_RELEASE, 0, register_seats_sigs, |a| {
        let b = a.ty_bool();
        let ts = ty_seat(a);
        let vs = a.mk_fvar(0, ts);
        let ct = mk_c_true(a);
        let pr = mk_pair(a, b, ts, ct, vs);
        let body = mk_abs_event(a, pr);
        mk_lam(a, 0, ts, body)
    })?;
    h.release_unfold = admit_unfold_eq(
        core,
        C_RELEASE,
        0,
        h.release_def,
        |a| vec![ty_seat(a)],
        register_seats_sigs,
        |a| {
            let b = a.ty_bool();
            let ts = ty_seat(a);
            let vs = a.mk_fvar(0, ts);
            let ct = mk_c_true(a);
            let pr = mk_pair(a, b, ts, ct, vs);
            let body = mk_abs_event(a, pr);
            mk_lam(a, 0, ts, body)
        },
    )?;
    h.rep_event_release = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let ts = ty_seat(&mut a);
        let tev = ty_seats_event(&mut a);
        let pty = ty_pair(&mut a, b, ts);
        let vs = a.mk_fvar(0, ts);
        let ct = mk_c_true(&mut a);
        let pr = mk_pair(&mut a, b, ts, ct, vs);
        let ev = mk_release(&mut a, vs);
        let ab = mk_abs_event(&mut a, pr);
        let unf_s = a.mk_eq_typed(tev, ev, ab);
        let vp = a.mk_fvar(0, pty);
        let abp = mk_abs_event(&mut a, vp);
        let rabp = mk_rep_event(&mut a, abp);
        let ra_s = a.mk_eq_typed(pty, rabp, vp);
        let rep_c = a.mk_const0(C_REP_EVENT);

        let mut tp = TheoryProof::new(&mut a);
        let u = tp.ref_thm_concl(h.release_unfold, unf_s);
        let e1 = tp.app_eq(rep_c, u);
        let ra_r = tp.ref_thm_concl(h.rep_event_abs_val, ra_s);
        let e2 = tp.inst_term(ra_r, vec![(0, pty, pr)]);
        let _ = tp.trans(e1, e2);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // TY_SEATS_REPLY (3 elements: (F,F)=BOOKED, (F,T)=BUSY, (T,F)=RELEASED)
    let mk_reply_pred = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let b2 = ty_bool2(a);
        let vp = a.mk_fvar(0, b2);
        let f = mk_fst(a, b, b, vp);
        let s = mk_snd(a, b, b, vp);
        let both = mk_c_and(a, f, s);
        let body = mk_c_not(a, both);
        mk_lam(a, 0, b2, body)
    };
    h.reply_bij = admit_type_with_bijection(
        core,
        &l,
        TY_SEATS_REPLY,
        0,
        C_ABS_REPLY,
        C_REP_REPLY,
        register_seats_sigs,
        |a| (mk_reply_pred(a), ty_bool2(a)),
        |tp| {
            let b = tp.arena().ty_bool();
            let pred = mk_reply_pred(tp.arena_mut());
            let cf = mk_c_false(tp.arena_mut());
            let w = mk_pair(tp.arena_mut(), b, b, cf, cf);
            let br = tp.beta(pred, w);
            let fst_w = tp.fst_pair_step(&l, b, b, cf, cf);
            let snd_w = tp.snd_pair_step(&l, b, b, cf, cf);
            let c_and = tp.arena_mut().mk_const0(C_AND);
            let and_eq = tp.app2_eq(c_and, fst_w, snd_w);
            let aff_s = {
                let a = tp.arena_mut();
                let aff = mk_c_and(a, cf, cf);
                a.mk_eq_typed(b, aff, cf)
            };
            let aff = tp.ref_thm_concl(l.and_ff_eq, aff_s);
            let inner = tp.trans(and_eq, aff);
            let c_not = tp.arena_mut().mk_const0(C_NOT);
            let not_eq = tp.app_eq(c_not, inner);
            let nf_s = {
                let a = tp.arena_mut();
                let ct = mk_c_true(a);
                let nf = mk_c_not(a, cf);
                a.mk_eq_typed(b, nf, ct)
            };
            let nf = tp.ref_thm_concl(l.not_f_eq, nf_s);
            let eq_t = tp.trans_chain(&[br, not_eq, nf]);
            let tr = tp.truth(&l);
            tp.eq_mp_rev(eq_t, tr)
        },
    )?;

    let admit_reply_ctor = |core: &mut Core, cid: u32, hi: bool, lo: bool, and_eq_hash: Hash| -> Result<(Hash, Hash), CoreError> {
        let def_h = admit_or_reuse_def_const(core, cid, 0, register_seats_sigs, |a| {
            let b = a.ty_bool();
            let bhi = mk_bool_lit(a, hi);
            let blo = mk_bool_lit(a, lo);
            let pr = mk_pair(a, b, b, bhi, blo);
            mk_abs_reply(a, pr)
        })?;
        let rep_h = {
            let mut a = TheoryArena::new();
            register_seats_sigs(&mut a);
            let b = a.ty_bool();
            let b2 = ty_bool2(&mut a);
            let trep = ty_seats_reply(&mut a);
            let rc = a.mk_const0(cid);
            let bhi = mk_bool_lit(&mut a, hi);
            let blo = mk_bool_lit(&mut a, lo);
            let pr = mk_pair(&mut a, b, b, bhi, blo);
            let ab = mk_abs_reply(&mut a, pr);
            let def_concl = a.mk_eq_typed(trep, rc, ab);
            let pred = mk_reply_pred(&mut a);
            let v0 = a.mk_fvar(0, b2);
            let pv0 = a.mk_app(pred, v0);
            let ab0 = mk_abs_reply(&mut a, v0);
            let rab0 = mk_rep_reply(&mut a, ab0);
            let eq0 = a.mk_eq_typed(b2, rab0, v0);
            let ra_schema = a.mk_eq_typed(b, pv0, eq0);
            let rep_c = a.mk_const0(C_REP_REPLY);
            let cf = mk_c_false(&mut a);
            let ct = mk_c_true(&mut a);

            let mut tp = TheoryProof::new(&mut a);
            let d = tp.ref_thm_concl(def_h, def_concl);
            let e1 = tp.app_eq(rep_c, d);
            // Prove `pred pr`
            let br = tp.beta(pred, pr);
            let f_pr = tp.fst_pair_step(&l, b, b, bhi, blo);
            let s_pr = tp.snd_pair_step(&l, b, b, bhi, blo);
            let c_and = tp.arena_mut().mk_const0(C_AND);
            let a_eq = tp.app2_eq(c_and, f_pr, s_pr);
            let and_s = {
                let a = tp.arena_mut();
                let lhs = mk_c_and(a, bhi, blo);
                a.mk_eq_typed(b, lhs, cf)
            };
            let and_f = tp.ref_thm_concl(and_eq_hash, and_s);
            let inner = tp.trans(a_eq, and_f);
            let c_not = tp.arena_mut().mk_const0(C_NOT);
            let not_eq = tp.app_eq(c_not, inner);
            let nf_s = {
                let a = tp.arena_mut();
                let lhs = mk_c_not(a, cf);
                a.mk_eq_typed(b, lhs, ct)
            };
            let nf = tp.ref_thm_concl(l.not_f_eq, nf_s);
            let eq_t = tp.trans_chain(&[br, not_eq, nf]);
            let tr = tp.truth(&l);
            let pred_pr = tp.eq_mp_rev(eq_t, tr);
            let ra_r = tp.ref_thm_concl(h.reply_bij.rep_abs, ra_schema);
            let ra_i = tp.inst_term(ra_r, vec![(0, b2, pr)]);
            let e2 = tp.eq_mp(ra_i, pred_pr);
            let _ = tp.trans(e1, e2);
            core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
        };
        Ok((def_h, rep_h))
    };

    let (bd, br) = admit_reply_ctor(core, C_REPLY_BOOKED, false, false, l.and_ff_eq)?;
    h.booked_def = bd;
    h.rep_reply_booked = br;
    let (zd, zr) = admit_reply_ctor(core, C_REPLY_BUSY, false, true, l.and_ft_eq)?;
    h.busy_def = zd;
    h.rep_reply_busy = zr;
    let (rd, rr) = admit_reply_ctor(core, C_REPLY_RELEASED, true, false, l.and_tf_eq)?;
    h.released_def = rd;
    h.rep_reply_released = rr;

    // Reply distinctness theorems (`NOT (r1 = r2)`)
    let admit_reply_neq = |core: &mut Core,
                           c1: u32,
                           rep1: Hash,
                           hi1: bool,
                           lo1: bool,
                           c2: u32,
                           rep2: Hash,
                           hi2: bool,
                           lo2: bool|
     -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let b2 = ty_bool2(&mut a);
        let trep = ty_seats_reply(&mut a);
        let r1 = a.mk_const0(c1);
        let r2 = a.mk_const0(c2);
        let hyp = a.mk_eq_typed(trep, r1, r2);
        let p1 = {
            let x = mk_bool_lit(&mut a, hi1);
            let y = mk_bool_lit(&mut a, lo1);
            mk_pair(&mut a, b, b, x, y)
        };
        let p2 = {
            let x = mk_bool_lit(&mut a, hi2);
            let y = mk_bool_lit(&mut a, lo2);
            mk_pair(&mut a, b, b, x, y)
        };
        let s1 = { let lhs = mk_rep_reply(&mut a, r1); a.mk_eq_typed(b2, lhs, p1) };
        let s2 = { let lhs = mk_rep_reply(&mut a, r2); a.mk_eq_typed(b2, lhs, p2) };
        let rep_c = a.mk_const0(C_REP_REPLY);

        let mut tp = TheoryProof::new(&mut a);
        let a_eq = tp.assume(hyp);
        let r_eq = tp.app_eq(rep_c, a_eq);
        let e1 = tp.ref_thm_concl(rep1, s1);
        let e1s = tp.sym(e1);
        let e2 = tp.ref_thm_concl(rep2, s2);
        let peq = tp.trans_chain(&[e1s, r_eq, e2]);
        let inj = tp.pair_inj_step(&l, b, b, peq);
        let diff = if hi1 != hi2 { tp.conj_l(&l, inj) } else { tp.conj_r(&l, inj) };
        let t_eq_f = if (hi1 != hi2 && hi1) || (hi1 == hi2 && lo1) { diff } else { tp.sym(diff) };
        let tr = tp.truth(&l);
        let fals = tp.eq_mp(t_eq_f, tr);
        let _ = tp.not_intro(&l, hyp, fals);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };
    h.busy_neq_booked = admit_reply_neq(core, C_REPLY_BUSY, h.rep_reply_busy, false, true, C_REPLY_BOOKED, h.rep_reply_booked, false, false)?;
    h.booked_neq_released = admit_reply_neq(core, C_REPLY_BOOKED, h.rep_reply_booked, false, false, C_REPLY_RELEASED, h.rep_reply_released, true, false)?;
    h.busy_neq_released = admit_reply_neq(core, C_REPLY_BUSY, h.rep_reply_busy, false, true, C_REPLY_RELEASED, h.rep_reply_released, true, false)?;

    // Exhaustive finite eliminators: `seat_cases`, `seat_mask_bits_elim`, `seat_mask_cases`, `seats_event_cases`
    h.seat_cases = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let ts = ty_seat(&mut a);
        let p_ty = a.ty_fun(ts, b);
        let vp = a.mk_fvar(0, p_ty);
        let vs = a.mk_fvar(1, ts);
        let hyps: [TermId; 4] = [
            { let s = mk_seat_lit(&mut a, 0); a.mk_app(vp, s) },
            { let s = mk_seat_lit(&mut a, 1); a.mk_app(vp, s) },
            { let s = mk_seat_lit(&mut a, 2); a.mk_app(vp, s) },
            { let s = mk_seat_lit(&mut a, 3); a.mk_app(vp, s) },
        ];
        let ar_schema = {
            let v0 = a.mk_fvar(0, ts);
            let rs = mk_rep_seat(&mut a, v0);
            let ars = mk_abs_seat(&mut a, rs);
            a.mk_eq_typed(ts, ars, v0)
        };
        let b2 = ty_bool2(&mut a);
        let seat_def_schemas: [TermId; 4] = [0u8, 1, 2, 3].map(|k| {
            let sc = mk_seat_lit(&mut a, k);
            let hi = mk_bool_lit(&mut a, (k & 2) != 0);
            let lo = mk_bool_lit(&mut a, (k & 1) != 0);
            let pr = mk_pair(&mut a, b, b, hi, lo);
            let ab = mk_abs_seat(&mut a, pr);
            a.mk_eq_typed(ts, sc, ab)
        });
        let _ = b2;

        let mut tp = TheoryProof::new(&mut a);
        let a_h: [Step; 4] = hyps.map(|x| tp.assume(x));
        let vhi = tp.arena_mut().mk_fvar(10, b);
        let vlo = tp.arena_mut().mk_fvar(11, b);
        let p_pair_body = {
            let a = tp.arena_mut();
            let pr = mk_pair(a, b, b, vhi, vlo);
            let ab = mk_abs_seat(a, pr);
            a.mk_app(vp, ab)
        };

        let prove_leaf = |tp: &mut TheoryProof<'_>, k: usize| -> Step {
            let d = tp.ref_thm_concl(h.seat_defs[k], seat_def_schemas[k]);
            let eq_p = tp.app_eq(vp, d);
            tp.eq_mp(eq_p, a_h[k])
        };
        let c0 = prove_leaf(&mut tp, 0);
        let c1 = prove_leaf(&mut tp, 1);
        let c2 = prove_leaf(&mut tp, 2);
        let c3 = prove_leaf(&mut tp, 3);

        // Inner bool_ind for hi = FALSE (c1 for T, c0 for F) and hi = TRUE (c3 for T, c2 for F)
        let pred_lo_f = {
            let a = tp.arena_mut();
            let cf = mk_c_false(a);
            let pr = mk_pair(a, b, b, cf, vlo);
            let ab = mk_abs_seat(a, pr);
            let app = a.mk_app(vp, ab);
            mk_lam(a, 11, b, app)
        };
        let pred_lo_t = {
            let a = tp.arena_mut();
            let ct = mk_c_true(a);
            let pr = mk_pair(a, b, b, ct, vlo);
            let ab = mk_abs_seat(a, pr);
            let app = a.mk_app(vp, ab);
            mk_lam(a, 11, b, app)
        };
        let all_lo_f = tp.bool_ind_step(&l, pred_lo_f, c1, c0);
        let all_lo_t = tp.bool_ind_step(&l, pred_lo_t, c3, c2);
        let pred_hi = {
            let a = tp.arena_mut();
            let all_lo = mk_c_forall(a, 11, b, p_pair_body);
            mk_lam(a, 10, b, all_lo)
        };
        let all_hi = tp.bool_ind_step(&l, pred_hi, all_lo_t, all_lo_f);

        let rs = mk_rep_seat(tp.arena_mut(), vs);
        let r_hi = mk_fst(tp.arena_mut(), b, b, rs);
        let r_lo = mk_snd(tp.arena_mut(), b, b, rs);
        let p_abs_pair = tp.forall_elim_many(&l, all_hi, &[r_hi, r_lo]);
        let surj = tp.pair_surj_step(&l, b, b, rs);
        let abs_c = tp.arena_mut().mk_const0(C_ABS_SEAT);
        let e1 = tp.app_eq(abs_c, surj);
        let ar_r = tp.ref_thm_concl(h.seat_bij.abs_rep, ar_schema);
        let e2 = tp.inst_term(ar_r, vec![(0, ts, vs)]);
        let eq_s = tp.trans(e1, e2);
        let eq_ps = tp.app_eq(vp, eq_s);
        let p_vs = tp.eq_mp(eq_ps, p_abs_pair);
        let all_s = tp.forall_intro(&l, 1, ts, p_vs);
        let _ = tp.disch_many(&l, &hyps, all_s);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seat_mask_bits_elim = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let b2 = ty_bool2(&mut a);
        let tm = ty_seat_mask(&mut a);
        let p_ty = a.ty_fun(tm, b);
        let vp = a.mk_fvar(0, p_ty);
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2v = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let vm = a.mk_fvar(5, tm);
        let hyp = {
            let b4 = mk_bit4(&mut a, b0, b1, b2v, b3);
            let m = mk_abs_mask(&mut a, b4);
            let pm = a.mk_app(vp, m);
            mk_forall_many(&mut a, &[(1, b), (2, b), (3, b), (4, b)], pm)
        };
        let ar_schema = {
            let v0 = a.mk_fvar(0, tm);
            let rm = mk_rep_mask(&mut a, v0);
            let arm = mk_abs_mask(&mut a, rm);
            a.mk_eq_typed(tm, arm, v0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let rm = mk_rep_mask(tp.arena_mut(), vm);
        let lo = mk_fst(tp.arena_mut(), b2, b2, rm);
        let hi = mk_snd(tp.arena_mut(), b2, b2, rm);
        let x0 = mk_fst(tp.arena_mut(), b, b, lo);
        let x1 = mk_snd(tp.arena_mut(), b, b, lo);
        let x2 = mk_fst(tp.arena_mut(), b, b, hi);
        let x3 = mk_snd(tp.arena_mut(), b, b, hi);
        let p_bits = tp.forall_elim_many(&l, a_h, &[x0, x1, x2, x3]);
        let s_lo = tp.pair_surj_step(&l, b, b, lo);
        let s_hi = tp.pair_surj_step(&l, b, b, hi);
        let p_c = tp.arena_mut().mk_const(C_PAIR, vec![b2, b2]);
        let e_pair = tp.app2_eq(p_c, s_lo, s_hi);
        let s_rm = tp.pair_surj_step(&l, b2, b2, rm);
        let e_rm = tp.trans(e_pair, s_rm);
        let abs_c = tp.arena_mut().mk_const0(C_ABS_MASK);
        let e1 = tp.app_eq(abs_c, e_rm);
        let ar_r = tp.ref_thm_concl(h.mask_bij.abs_rep, ar_schema);
        let e2 = tp.inst_term(ar_r, vec![(0, tm, vm)]);
        let eq_m = tp.trans(e1, e2);
        let eq_pm = tp.app_eq(vp, eq_m);
        let p_vm = tp.eq_mp(eq_pm, p_bits);
        let all_m = tp.forall_intro(&l, 5, tm, p_vm);
        let _ = tp.disch(&l, hyp, all_m);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seat_mask_cases = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let p_ty = a.ty_fun(tm, b);
        let vp = a.mk_fvar(0, p_ty);
        let hyps: Vec<TermId> = (0..16u8)
            .map(|m| {
                let ml = mk_mask_lit(&mut a, m);
                a.mk_app(vp, ml)
            })
            .collect();
        let mut tp = TheoryProof::new(&mut a);
        let a_h: Vec<Step> = hyps.iter().map(|&x| tp.assume(x)).collect();

        // Build 4-level bool_ind over (b0, b1, b2, b3): bit0 = var 10, bit1 = 11, bit2 = 12, bit3 = 13.
        let v0 = tp.arena_mut().mk_fvar(10, b);
        let v1 = tp.arena_mut().mk_fvar(11, b);
        let v2 = tp.arena_mut().mk_fvar(12, b);
        let v3 = tp.arena_mut().mk_fvar(13, b);

        // Level 3 (innermost: quantify b3 given concrete b0, b1, b2)
        let mut lvl3 = Vec::with_capacity(8);
        for low3 in 0..8u8 {
            let t_idx = (low3 | 8) as usize;
            let f_idx = low3 as usize;
            let pred3 = {
                let a = tp.arena_mut();
                let x0 = mk_bool_lit(a, (low3 & 1) != 0);
                let x1 = mk_bool_lit(a, (low3 & 2) != 0);
                let x2 = mk_bool_lit(a, (low3 & 4) != 0);
                let b4 = mk_bit4(a, x0, x1, x2, v3);
                let m = mk_abs_mask(a, b4);
                let pm = a.mk_app(vp, m);
                mk_lam(a, 13, b, pm)
            };
            lvl3.push(tp.bool_ind_step(&l, pred3, a_h[t_idx], a_h[f_idx]));
        }
        // Level 2 (quantify b2 given concrete b0, b1)
        let mut lvl2 = Vec::with_capacity(4);
        for low2 in 0..4u8 {
            let t_idx = (low2 | 4) as usize;
            let f_idx = low2 as usize;
            let pred2 = {
                let a = tp.arena_mut();
                let x0 = mk_bool_lit(a, (low2 & 1) != 0);
                let x1 = mk_bool_lit(a, (low2 & 2) != 0);
                let b4 = mk_bit4(a, x0, x1, v2, v3);
                let m = mk_abs_mask(a, b4);
                let pm = a.mk_app(vp, m);
                let inner = mk_c_forall(a, 13, b, pm);
                mk_lam(a, 12, b, inner)
            };
            lvl2.push(tp.bool_ind_step(&l, pred2, lvl3[t_idx], lvl3[f_idx]));
        }
        // Level 1 (quantify b1 given concrete b0)
        let mut lvl1 = Vec::with_capacity(2);
        for low1 in 0..2u8 {
            let t_idx = (low1 | 2) as usize;
            let f_idx = low1 as usize;
            let pred1 = {
                let a = tp.arena_mut();
                let x0 = mk_bool_lit(a, (low1 & 1) != 0);
                let b4 = mk_bit4(a, x0, v1, v2, v3);
                let m = mk_abs_mask(a, b4);
                let pm = a.mk_app(vp, m);
                let inner = mk_forall_many(a, &[(12, b), (13, b)], pm);
                mk_lam(a, 11, b, inner)
            };
            lvl1.push(tp.bool_ind_step(&l, pred1, lvl2[t_idx], lvl2[f_idx]));
        }
        // Level 0 (quantify b0)
        let pred0 = {
            let a = tp.arena_mut();
            let b4 = mk_bit4(a, v0, v1, v2, v3);
            let m = mk_abs_mask(a, b4);
            let pm = a.mk_app(vp, m);
            let inner = mk_forall_many(a, &[(11, b), (12, b), (13, b)], pm);
            mk_lam(a, 10, b, inner)
        };
        let all_bits = tp.bool_ind_step(&l, pred0, lvl1[1], lvl1[0]);
        let all_m = apply_seat_mask_bits_elim(&mut tp, &h, vp, all_bits);
        let _ = tp.disch_many(&l, &hyps, all_m);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_event_cases = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let ts = ty_seat(&mut a);
        let tev = ty_seats_event(&mut a);
        let p_ty = a.ty_fun(tev, b);
        let vp = a.mk_fvar(0, p_ty);
        let vev = a.mk_fvar(1, tev);
        let hyps: Vec<TermId> = (0..8u8)
            .map(|idx| {
                let ev = mk_event_lit(&mut a, idx >= 4, idx & 3);
                a.mk_app(vp, ev)
            })
            .collect();
        let ar_schema = {
            let v0 = a.mk_fvar(0, tev);
            let re = mk_rep_event(&mut a, v0);
            let are = mk_abs_event(&mut a, re);
            a.mk_eq_typed(tev, are, v0)
        };
        let res_unf_s = {
            let v0 = a.mk_fvar(0, ts);
            let lhs = mk_reserve(&mut a, v0);
            let cf = mk_c_false(&mut a);
            let pr = mk_pair(&mut a, b, ts, cf, v0);
            let rhs = mk_abs_event(&mut a, pr);
            a.mk_eq_typed(tev, lhs, rhs)
        };
        let rel_unf_s = {
            let v0 = a.mk_fvar(0, ts);
            let lhs = mk_release(&mut a, v0);
            let ct = mk_c_true(&mut a);
            let pr = mk_pair(&mut a, b, ts, ct, v0);
            let rhs = mk_abs_event(&mut a, pr);
            a.mk_eq_typed(tev, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h: Vec<Step> = hyps.iter().map(|&x| tp.assume(x)).collect();
        let res_u = tp.ref_thm_concl(h.reserve_unfold, res_unf_s);
        let rel_u = tp.ref_thm_concl(h.release_unfold, rel_unf_s);

        let mut res_cases = [a_h[0]; 4];
        let mut rel_cases = [a_h[4]; 4];
        for k in 0..4usize {
            let sk = mk_seat_lit(tp.arena_mut(), k as u8);
            let ur = tp.inst_term(res_u, vec![(0, ts, sk)]);
            let eq_p = tp.app_eq(vp, ur);
            res_cases[k] = tp.eq_mp(eq_p, a_h[k]);

            let ul = tp.inst_term(rel_u, vec![(0, ts, sk)]);
            let eq_pl = tp.app_eq(vp, ul);
            rel_cases[k] = tp.eq_mp(eq_pl, a_h[4 + k]);
        }
        let ks = tp.arena_mut().mk_fvar(10, ts);
        let kb = tp.arena_mut().mk_fvar(11, b);
        let pred_res = {
            let a = tp.arena_mut();
            let cf = mk_c_false(a);
            let pr = mk_pair(a, b, ts, cf, ks);
            let ab = mk_abs_event(a, pr);
            let app = a.mk_app(vp, ab);
            mk_lam(a, 10, ts, app)
        };
        let pred_rel = {
            let a = tp.arena_mut();
            let ct = mk_c_true(a);
            let pr = mk_pair(a, b, ts, ct, ks);
            let ab = mk_abs_event(a, pr);
            let app = a.mk_app(vp, ab);
            mk_lam(a, 10, ts, app)
        };
        let all_res = apply_seat_cases(&mut tp, &h, pred_res, res_cases);
        let all_rel = apply_seat_cases(&mut tp, &h, pred_rel, rel_cases);

        let pred_b = {
            let a = tp.arena_mut();
            let pr = mk_pair(a, b, ts, kb, ks);
            let ab = mk_abs_event(a, pr);
            let app = a.mk_app(vp, ab);
            let all_s = mk_c_forall(a, 10, ts, app);
            mk_lam(a, 11, b, all_s)
        };
        let all_bs = tp.bool_ind_step(&l, pred_b, all_rel, all_res);

        let rev = mk_rep_event(tp.arena_mut(), vev);
        let is_rel = mk_fst(tp.arena_mut(), b, ts, rev);
        let seat = mk_snd(tp.arena_mut(), b, ts, rev);
        let p_ab = tp.forall_elim_many(&l, all_bs, &[is_rel, seat]);
        let surj = tp.pair_surj_step(&l, b, ts, rev);
        let abs_c = tp.arena_mut().mk_const0(C_ABS_EVENT);
        let e1 = tp.app_eq(abs_c, surj);
        let ar_r = tp.ref_thm_concl(h.event_bij.abs_rep, ar_schema);
        let e2 = tp.inst_term(ar_r, vec![(0, tev, vev)]);
        let eq_ev = tp.trans(e1, e2);
        let eq_p = tp.app_eq(vp, eq_ev);
        let p_vev = tp.eq_mp(eq_p, p_ab);
        let all_ev = tp.forall_intro(&l, 1, tev, p_vev);
        let _ = tp.disch_many(&l, &hyps, all_ev);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- Phase C: Abstract `Seats` Specification & Domain Theorems ----
    h.seat_in_mask_def = admit_or_reuse_def_const(core, C_SEAT_IN_MASK, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let ts = ty_seat(a);
        let vm = a.mk_fvar(0, tm);
        let vs = a.mk_fvar(1, ts);
        let body = mk_seat_in_mask_body(a, vm, vs);
        mk_lam_many(a, &[(0, tm), (1, ts)], body)
    })?;
    h.seat_in_mask_unfold = admit_unfold_eq(
        core,
        C_SEAT_IN_MASK,
        0,
        h.seat_in_mask_def,
        |a| vec![ty_seat_mask(a), ty_seat(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let ts = ty_seat(a);
            let vm = a.mk_fvar(0, tm);
            let vs = a.mk_fvar(1, ts);
            let body = mk_seat_in_mask_body(a, vm, vs);
            mk_lam_many(a, &[(0, tm), (1, ts)], body)
        },
    )?;

    h.mask_set_bit_def = admit_or_reuse_def_const(core, C_MASK_SET_BIT, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let ts = ty_seat(a);
        let vm = a.mk_fvar(0, tm);
        let vs = a.mk_fvar(1, ts);
        let ct = mk_c_true(a);
        let body = mk_mask_update_bit_body(a, vm, vs, ct);
        mk_lam_many(a, &[(0, tm), (1, ts)], body)
    })?;
    h.mask_set_bit_unfold = admit_unfold_eq(
        core,
        C_MASK_SET_BIT,
        0,
        h.mask_set_bit_def,
        |a| vec![ty_seat_mask(a), ty_seat(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let ts = ty_seat(a);
            let vm = a.mk_fvar(0, tm);
            let vs = a.mk_fvar(1, ts);
            let ct = mk_c_true(a);
            let body = mk_mask_update_bit_body(a, vm, vs, ct);
            mk_lam_many(a, &[(0, tm), (1, ts)], body)
        },
    )?;

    h.mask_clear_bit_def = admit_or_reuse_def_const(core, C_MASK_CLEAR_BIT, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let ts = ty_seat(a);
        let vm = a.mk_fvar(0, tm);
        let vs = a.mk_fvar(1, ts);
        let cf = mk_c_false(a);
        let body = mk_mask_update_bit_body(a, vm, vs, cf);
        mk_lam_many(a, &[(0, tm), (1, ts)], body)
    })?;
    h.mask_clear_bit_unfold = admit_unfold_eq(
        core,
        C_MASK_CLEAR_BIT,
        0,
        h.mask_clear_bit_def,
        |a| vec![ty_seat_mask(a), ty_seat(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let ts = ty_seat(a);
            let vm = a.mk_fvar(0, tm);
            let vs = a.mk_fvar(1, ts);
            let cf = mk_c_false(a);
            let body = mk_mask_update_bit_body(a, vm, vs, cf);
            mk_lam_many(a, &[(0, tm), (1, ts)], body)
        },
    )?;

    h.seats_free_view_def = admit_or_reuse_def_const(core, C_SEATS_FREE_VIEW, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let vm = a.mk_fvar(0, tm);
        let body = mk_seats_free_view_body(a, vm);
        mk_lam(a, 0, tm, body)
    })?;
    h.seats_free_view_unfold = admit_unfold_eq(
        core,
        C_SEATS_FREE_VIEW,
        0,
        h.seats_free_view_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let vm = a.mk_fvar(0, tm);
            let body = mk_seats_free_view_body(a, vm);
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.seats_spec_init_def = admit_or_reuse_def_const(core, C_SEATS_SPEC_INIT, 0, register_seats_sigs, |a| {
        mk_mask_lit(a, 0)
    })?;

    h.seats_spec_inv_def = admit_or_reuse_def_const(core, C_SEATS_SPEC_INV, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let ct = mk_c_true(a);
        a.mk_abs(tm, ct)
    })?;
    h.seats_spec_inv_unfold = admit_unfold_eq(
        core,
        C_SEATS_SPEC_INV,
        0,
        h.seats_spec_inv_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let ct = mk_c_true(a);
            a.mk_abs(tm, ct)
        },
    )?;

    h.seats_spec_step_def = admit_or_reuse_def_const(core, C_SEATS_SPEC_STEP, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let tev = ty_seats_event(a);
        let vm = a.mk_fvar(0, tm);
        let vev = a.mk_fvar(1, tev);
        let body = mk_seats_spec_step_body(a, vm, vev);
        mk_lam_many(a, &[(0, tm), (1, tev)], body)
    })?;
    h.seats_spec_step_unfold = admit_unfold_eq(
        core,
        C_SEATS_SPEC_STEP,
        0,
        h.seats_spec_step_def,
        |a| vec![ty_seat_mask(a), ty_seats_event(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let tev = ty_seats_event(a);
            let vm = a.mk_fvar(0, tm);
            let vev = a.mk_fvar(1, tev);
            let body = mk_seats_spec_step_body(a, vm, vev);
            mk_lam_many(a, &[(0, tm), (1, tev)], body)
        },
    )?;

    h.seats_spec_step_rel_def = admit_or_reuse_def_const(core, C_SEATS_SPEC_STEP_REL, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let tev = ty_seats_event(a);
        let tobs = ty_seats_obs(a);
        let tres = ty_pair(a, tm, tobs);
        let vs = a.mk_fvar(0, tm);
        let ve = a.mk_fvar(1, tev);
        let vs2 = a.mk_fvar(2, tm);
        let vo = a.mk_fvar(3, tobs);
        let c = a.mk_const0(C_SEATS_SPEC_STEP);
        let lhs = mk_app2(a, c, vs, ve);
        let rhs = mk_pair(a, tm, tobs, vs2, vo);
        let body = a.mk_eq_typed(tres, lhs, rhs);
        mk_lam_many(a, &[(0, tm), (1, tev), (2, tm), (3, tobs)], body)
    })?;
    h.seats_spec_step_rel_unfold = admit_unfold_eq(
        core,
        C_SEATS_SPEC_STEP_REL,
        0,
        h.seats_spec_step_rel_def,
        |a| vec![ty_seat_mask(a), ty_seats_event(a), ty_seat_mask(a), ty_seats_obs(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let tev = ty_seats_event(a);
            let tobs = ty_seats_obs(a);
            let tres = ty_pair(a, tm, tobs);
            let vs = a.mk_fvar(0, tm);
            let ve = a.mk_fvar(1, tev);
            let vs2 = a.mk_fvar(2, tm);
            let vo = a.mk_fvar(3, tobs);
            let c = a.mk_const0(C_SEATS_SPEC_STEP);
            let lhs = mk_app2(a, c, vs, ve);
            let rhs = mk_pair(a, tm, tobs, vs2, vo);
            let body = a.mk_eq_typed(tres, lhs, rhs);
            mk_lam_many(a, &[(0, tm), (1, tev), (2, tm), (3, tobs)], body)
        },
    )?;

    // Domain theorem 1: `seats_free_view_complement : ∀m s. SEAT_IN_MASK (SEATS_FREE_VIEW m) s = NOT (SEAT_IN_MASK m s)`
    h.seats_free_view_complement = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let ts = ty_seat(&mut a);
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let m_bits = {
            let b4 = mk_bit4(&mut a, b0, b1, b2, b3);
            mk_abs_mask(&mut a, b4)
        };
        let c_in = a.mk_const0(C_SEAT_IN_MASK);
        let c_free = a.mk_const0(C_SEATS_FREE_VIEW);

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(&h);
        let mut seat_thms = [Step { id: 0, concl: TermId(0) }; 4];
        for (k, slot) in seat_thms.iter_mut().enumerate() {
            let sk = mk_seat_lit(tp.arena_mut(), k as u8);
            let fm = tp.arena_mut().mk_app(c_free, m_bits);
            let lhs = mk_app2(tp.arena_mut(), c_in, fm, sk);
            let rhs = {
                let x = mk_app2(tp.arena_mut(), c_in, m_bits, sk);
                mk_c_not(tp.arena_mut(), x)
            };
            let rl = red.reduce(&mut tp, lhs);
            let rr = red.reduce(&mut tp, rhs);
            let rrs = tp.sym(rr);
            *slot = tp.trans(rl, rrs);
        }
        let vs = tp.arena_mut().mk_fvar(10, ts);
        let pred_s = {
            let a = tp.arena_mut();
            let fm = a.mk_app(c_free, m_bits);
            let lhs = mk_app2(a, c_in, fm, vs);
            let rhs = {
                let x = mk_app2(a, c_in, m_bits, vs);
                mk_c_not(a, x)
            };
            let eq = a.mk_eq_typed(b, lhs, rhs);
            mk_lam(a, 10, ts, eq)
        };
        let all_s = apply_seat_cases(&mut tp, &h, pred_s, seat_thms);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], all_s);
        let vm = tp.arena_mut().mk_fvar(11, tm);
        let pred_m = {
            let a = tp.arena_mut();
            let fm = a.mk_app(c_free, vm);
            let lhs = mk_app2(a, c_in, fm, vs);
            let rhs = {
                let x = mk_app2(a, c_in, vm, vs);
                mk_c_not(a, x)
            };
            let eq = a.mk_eq_typed(b, lhs, rhs);
            let inner = mk_c_forall(a, 10, ts, eq);
            mk_lam(a, 11, tm, inner)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, &h, pred_m, all_bits);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Domain theorem 2: `seats_no_double_booking : ∀m s. SEAT_IN_MASK m s → FST (SEATS_SPEC_STEP m (RESERVE s)) = m ∧ FST (SND (SEATS_SPEC_STEP m (RESERVE s))) = BUSY`
    h.seats_no_double_booking = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let ts = ty_seat(&mut a);
        let trep = ty_seats_reply(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let tres = ty_pair(&mut a, tm, tobs);
        let vm = a.mk_fvar(0, tm);
        let vs = a.mk_fvar(1, ts);
        let c_in = a.mk_const0(C_SEAT_IN_MASK);
        let c_free = a.mk_const0(C_SEATS_FREE_VIEW);
        let r_busy = a.mk_const0(C_REPLY_BUSY);
        let hyp = mk_app2(&mut a, c_in, vm, vs);

        let mut tp = TheoryProof::new(&mut a);
        let a_taken = tp.assume(hyp);
        let truth = tp.truth(&l);
        let taken_eq_t = tp.deduct(a_taken, truth);

        let ev = mk_reserve(tp.arena_mut(), vs);
        let mut red = SeatsReducer::new(&h);
        // Unfold step_tm; reduce REP_EVENT (RESERVE vs) -> (FALSE, vs) and COND FALSE -> COND (SEAT_IN_MASK vm vs) busy booked
        let unf = red
            .unfold_seats_const(&mut tp, C_SEATS_SPEC_STEP, &[vm, ev])
            .expect("unfold spec step");
        // Reduce outer COND (FST (REP_EVENT (RESERVE vs))) ...
        let rhs0 = eq_rhs(tp.arena(), unf);
        let (cond_h, cond_args) = collect_spine(tp.arena(), rhs0);
        assert_eq!(cond_args.len(), 3);
        let r_is_rel = red.reduce(&mut tp, cond_args[0]);
        let r_then = tp.refl(cond_args[1]);
        let r_else = tp.refl(cond_args[2]);
        let c1 = tp.app_many_eq(cond_h, &[r_is_rel, r_then, r_else]);
        let cf1 = tp.cond_false_step(&l, tres, cond_args[1], cond_args[2]);
        let to_res = tp.trans_chain(&[unf, c1, cf1]);

        // Now rhs is COND (SEAT_IN_MASK vm (SND (REP_EVENT (RESERVE vs)))) br_busy br_booked
        let rhs1 = eq_rhs(tp.arena(), to_res);
        let (c2_h, c2_args) = collect_spine(tp.arena(), rhs1);
        assert_eq!(c2_args.len(), 3);
        // Reduce the seat arg inside SEAT_IN_MASK vm (SND (REP_EVENT (RESERVE vs))) to vs
        let (_, in_args) = collect_spine(tp.arena(), c2_args[0]);
        let r_s = red.reduce(&mut tp, in_args[1]);
        let r_vm = tp.refl(vm);
        let in_eq = tp.app2_eq(c_in, r_vm, r_s);
        let in_eq_t = tp.trans(in_eq, taken_eq_t);
        let r_busy_br = tp.refl(c2_args[1]);
        let r_book_br = tp.refl(c2_args[2]);
        let c2 = tp.app_many_eq(c2_h, &[in_eq_t, r_busy_br, r_book_br]);
        let ct2 = tp.cond_true_step(&l, tres, c2_args[1], c2_args[2]);
        let step_eq = tp.trans_chain(&[to_res, c2, ct2]);

        let free_m = tp.arena_mut().mk_app(c_free, vm);
        let obs_busy = mk_pair(tp.arena_mut(), trep, tm, r_busy, free_m);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![tm, tobs]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![tm, tobs]);
        let fst_obs_c = tp.arena_mut().mk_const(C_FST, vec![trep, tm]);

        let e_fst1 = tp.app_eq(fst_c, step_eq);
        let e_fst2 = tp.fst_pair_step(&l, tm, tobs, vm, obs_busy);
        let eq_state = tp.trans(e_fst1, e_fst2);

        let e_snd1 = tp.app_eq(snd_c, step_eq);
        let e_snd2 = tp.snd_pair_step(&l, tm, tobs, vm, obs_busy);
        let eq_obs = tp.trans(e_snd1, e_snd2);
        let e_rep1 = tp.app_eq(fst_obs_c, eq_obs);
        let e_rep2 = tp.fst_pair_step(&l, trep, tm, r_busy, free_m);
        let eq_reply = tp.trans(e_rep1, e_rep2);

        let both = tp.conj(&l, eq_state, eq_reply);
        let imp = tp.disch(&l, hyp, both);
        let _ = tp.forall_intro_many(&l, &[(0, tm), (1, ts)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Domain theorem 3: `seats_spec_preserves_inv : ∀s e s' o. SEATS_SPEC_INV s → SEATS_SPEC_STEP_REL s e s' o → SEATS_SPEC_INV s'`
    h.seats_spec_preserves_inv = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let vs = a.mk_fvar(0, tm);
        let ve = a.mk_fvar(1, tev);
        let vs2 = a.mk_fvar(2, tm);
        let vo = a.mk_fvar(3, tobs);
        let c_inv = a.mk_const0(C_SEATS_SPEC_INV);
        let c_rel = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let inv_s = a.mk_app(c_inv, vs);
        let rel_step = mk_app_many(&mut a, c_rel, &[vs, ve, vs2, vo]);
        let inv_unf_s = {
            let v0 = a.mk_fvar(0, tm);
            let lhs = a.mk_app(c_inv, v0);
            let ct = mk_c_true(&mut a);
            a.mk_eq_typed(b, lhs, ct)
        };

        let mut tp = TheoryProof::new(&mut a);
        let u = tp.ref_thm_concl(h.seats_spec_inv_unfold, inv_unf_s);
        let u2 = tp.inst_term(u, vec![(0, tm, vs2)]);
        let tr = tp.truth(&l);
        let inv_s2 = tp.eq_mp_rev(u2, tr);
        let imp = tp.disch_many(&l, &[inv_s, rel_step], inv_s2);
        let _ = tp.forall_intro_many(&l, &[(0, tm), (1, tev), (2, tm), (3, tobs)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- Phase D: `RepRef`, `RepBitset`, Canonical Encodings & Lean #9–#10 ----
    h.encode_ref_word_def = admit_or_reuse_def_const(core, C_ENCODE_REF_WORD, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let vm = a.mk_fvar(0, tm);
        let body = mk_encode_ref_word_body(a, vm);
        mk_lam(a, 0, tm, body)
    })?;
    h.encode_ref_word_unfold = admit_unfold_eq(
        core,
        C_ENCODE_REF_WORD,
        0,
        h.encode_ref_word_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let vm = a.mk_fvar(0, tm);
            let body = mk_encode_ref_word_body(a, vm);
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.abs_ref_word_def = admit_or_reuse_def_const(core, C_ABS_REF_WORD, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let body = mk_abs_ref_word_body(a, vw);
        mk_lam(a, 0, w16, body)
    })?;
    h.abs_ref_word_unfold = admit_unfold_eq(
        core,
        C_ABS_REF_WORD,
        0,
        h.abs_ref_word_def,
        |a| vec![ty_word16(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let body = mk_abs_ref_word_body(a, vw);
            mk_lam(a, 0, w16, body)
        },
    )?;

    h.is_valid_rep_ref_def = admit_or_reuse_def_const(core, C_IS_VALID_REP_REF, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let c_abs = a.mk_const0(C_ABS_REF_WORD);
        let aw = a.mk_app(c_abs, vw);
        let eaw = a.mk_app(c_enc, aw);
        let body = a.mk_eq_typed(w16, eaw, vw);
        mk_lam(a, 0, w16, body)
    })?;
    h.is_valid_rep_ref_unfold = admit_unfold_eq(
        core,
        C_IS_VALID_REP_REF,
        0,
        h.is_valid_rep_ref_def,
        |a| vec![ty_word16(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
            let c_abs = a.mk_const0(C_ABS_REF_WORD);
            let aw = a.mk_app(c_abs, vw);
            let eaw = a.mk_app(c_enc, aw);
            let body = a.mk_eq_typed(w16, eaw, vw);
            mk_lam(a, 0, w16, body)
        },
    )?;

    h.abs_ref_word_encode = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let m_bits = { let b4 = mk_bit4(&mut a, b0, b1, b2, b3); mk_abs_mask(&mut a, b4) };
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let c_abs = a.mk_const0(C_ABS_REF_WORD);
        let lhs = { let e = a.mk_app(c_enc, m_bits); a.mk_app(c_abs, e) };

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(&h);
        let eq = red.reduce(&mut tp, lhs);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], eq);
        let vm = tp.arena_mut().mk_fvar(10, tm);
        let pred = {
            let a = tp.arena_mut();
            let e = a.mk_app(c_enc, vm);
            let ae = a.mk_app(c_abs, e);
            let body = a.mk_eq_typed(tm, ae, vm);
            mk_lam(a, 10, tm, body)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, &h, pred, all_bits);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.is_valid_rep_ref_encode = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let w16 = ty_word16(&mut a);
        let vm = a.mk_fvar(0, tm);
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let c_abs = a.mk_const0(C_ABS_REF_WORD);
        let c_val = a.mk_const0(C_IS_VALID_REP_REF);
        let unf_s = {
            let vw = a.mk_fvar(0, w16);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_abs, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(w16, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let enc_m = tp.arena_mut().mk_app(c_enc, vm);
        let aw_eq = abs_ref_word_encode_step(&mut tp, &h, vm);
        let eaw_eq = tp.app_eq(c_enc, aw_eq);
        let u_r = tp.ref_thm_concl(h.is_valid_rep_ref_unfold, unf_s);
        let u = tp.inst_term(u_r, vec![(0, w16, enc_m)]);
        let val = tp.eq_mp_rev(u, eaw_eq);
        let _ = tp.forall_intro(&l, 0, tm, val);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.rep_ref_bij = admit_type_with_bijection(
        core,
        &l,
        TY_REP_REF,
        0,
        C_ABS_REP_REF,
        C_REP_REP_REF,
        register_seats_sigs,
        |a| (a.mk_const0(C_IS_VALID_REP_REF), ty_word16(a)),
        |tp| {
            let m0 = mk_mask_lit(tp.arena_mut(), 0);
            is_valid_rep_ref_encode_step(tp, &h, m0)
        },
    )?;

    h.abs_ref_def = admit_or_reuse_def_const(core, C_ABS_REF, 0, register_seats_sigs, |a| {
        let trr = ty_rep_ref(a);
        let vr = a.mk_fvar(0, trr);
        let c_aw = a.mk_const0(C_ABS_REF_WORD);
        let rw = mk_rep_rep_ref(a, vr);
        let body = a.mk_app(c_aw, rw);
        mk_lam(a, 0, trr, body)
    })?;
    h.abs_ref_unfold = admit_unfold_eq(
        core,
        C_ABS_REF,
        0,
        h.abs_ref_def,
        |a| vec![ty_rep_ref(a)],
        register_seats_sigs,
        |a| {
            let trr = ty_rep_ref(a);
            let vr = a.mk_fvar(0, trr);
            let c_aw = a.mk_const0(C_ABS_REF_WORD);
            let rw = mk_rep_rep_ref(a, vr);
            let body = a.mk_app(c_aw, rw);
            mk_lam(a, 0, trr, body)
        },
    )?;

    // Lean #9: `repRef_eq_encode : ∀r: RepRef. REP_REP_REF r = ENCODE_REF_WORD (ABS_REF r)`
    h.rep_ref_eq_encode = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let trr = ty_rep_ref(&mut a);
        let w16 = ty_word16(&mut a);
        let vr = a.mk_fvar(0, trr);
        let c_val = a.mk_const0(C_IS_VALID_REP_REF);
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let c_aw = a.mk_const0(C_ABS_REF_WORD);
        let rp_s = { let rr = mk_rep_rep_ref(&mut a, vr); a.mk_app(c_val, rr) };
        let unf_s = {
            let vw = a.mk_fvar(0, w16);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_aw, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(w16, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let rr = mk_rep_rep_ref(tp.arena_mut(), vr);
        let rp = tp.ref_thm_concl(h.rep_ref_bij.rep_prop, rp_s);
        let u_r = tp.ref_thm_concl(h.is_valid_rep_ref_unfold, unf_s);
        let u = tp.inst_term(u_r, vec![(0, w16, rr)]);
        let eq1 = tp.eq_mp(u, rp); // ENCODE_REF_WORD (ABS_REF_WORD (REP_REP_REF r)) = REP_REP_REF r
        let au = abs_ref_unfold_step(&mut tp, &h, vr); // ABS_REF r = ABS_REF_WORD (REP_REP_REF r)
        let e_au = tp.app_eq(c_enc, au);
        let eq2 = tp.trans(e_au, eq1);
        let eq_fin = tp.sym(eq2);
        let _ = tp.forall_intro(&l, 0, trr, eq_fin);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `abs_ref_inj : ∀r1 r2. ABS_REF r1 = ABS_REF r2 → r1 = r2`
    h.abs_ref_inj = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let trr = ty_rep_ref(&mut a);
        let tm = ty_seat_mask(&mut a);
        let w16 = ty_word16(&mut a);
        let vr1 = a.mk_fvar(0, trr);
        let vr2 = a.mk_fvar(1, trr);
        let c_abs = a.mk_const0(C_ABS_REF);
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let hyp = {
            let a1 = a.mk_app(c_abs, vr1);
            let a2 = a.mk_app(c_abs, vr2);
            a.mk_eq_typed(tm, a1, a2)
        };
        let inj_s = {
            let r1 = mk_rep_rep_ref(&mut a, vr1);
            let r2 = mk_rep_rep_ref(&mut a, vr2);
            let eqw = a.mk_eq_typed(w16, r1, r2);
            let eqr = a.mk_eq_typed(trr, vr1, vr2);
            mk_c_imp(&mut a, eqw, eqr)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let e1 = rep_ref_eq_encode_step(&mut tp, &h, vr1);
        let e2 = rep_ref_eq_encode_step(&mut tp, &h, vr2);
        let e2s = tp.sym(e2);
        let em = tp.app_eq(c_enc, a_h);
        let req = tp.trans_chain(&[e1, em, e2s]);
        let inj = tp.ref_thm_concl(h.rep_ref_bij.rep_inj, inj_s);
        let eqr = tp.mp(&l, inj, req);
        let imp = tp.disch(&l, hyp, eqr);
        let _ = tp.forall_intro_many(&l, &[(0, trr), (1, trr)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Bitset representation types & Lean #10 `repBitset_eq_encode`
    h.encode_bitset_word_def = admit_or_reuse_def_const(core, C_ENCODE_BITSET_WORD, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let vm = a.mk_fvar(0, tm);
        let body = mk_encode_bitset_word_body(a, vm);
        mk_lam(a, 0, tm, body)
    })?;
    h.encode_bitset_word_unfold = admit_unfold_eq(
        core,
        C_ENCODE_BITSET_WORD,
        0,
        h.encode_bitset_word_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let vm = a.mk_fvar(0, tm);
            let body = mk_encode_bitset_word_body(a, vm);
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.abs_bitset_word_def = admit_or_reuse_def_const(core, C_ABS_BITSET_WORD, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let body = mk_abs_bitset_word_body(a, vw);
        mk_lam(a, 0, w16, body)
    })?;
    h.abs_bitset_word_unfold = admit_unfold_eq(
        core,
        C_ABS_BITSET_WORD,
        0,
        h.abs_bitset_word_def,
        |a| vec![ty_word16(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let body = mk_abs_bitset_word_body(a, vw);
            mk_lam(a, 0, w16, body)
        },
    )?;

    h.is_valid_rep_bitset_def = admit_or_reuse_def_const(core, C_IS_VALID_REP_BITSET, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_abs = a.mk_const0(C_ABS_BITSET_WORD);
        let aw = a.mk_app(c_abs, vw);
        let eaw = a.mk_app(c_enc, aw);
        let body = a.mk_eq_typed(w16, eaw, vw);
        mk_lam(a, 0, w16, body)
    })?;
    h.is_valid_rep_bitset_unfold = admit_unfold_eq(
        core,
        C_IS_VALID_REP_BITSET,
        0,
        h.is_valid_rep_bitset_def,
        |a| vec![ty_word16(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
            let c_abs = a.mk_const0(C_ABS_BITSET_WORD);
            let aw = a.mk_app(c_abs, vw);
            let eaw = a.mk_app(c_enc, aw);
            let body = a.mk_eq_typed(w16, eaw, vw);
            mk_lam(a, 0, w16, body)
        },
    )?;

    h.abs_bitset_word_encode = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let m_bits = { let b4 = mk_bit4(&mut a, b0, b1, b2, b3); mk_abs_mask(&mut a, b4) };
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_abs = a.mk_const0(C_ABS_BITSET_WORD);
        let lhs = { let e = a.mk_app(c_enc, m_bits); a.mk_app(c_abs, e) };

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(&h);
        let eq = red.reduce(&mut tp, lhs);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], eq);
        let vm = tp.arena_mut().mk_fvar(10, tm);
        let pred = {
            let a = tp.arena_mut();
            let e = a.mk_app(c_enc, vm);
            let ae = a.mk_app(c_abs, e);
            let body = a.mk_eq_typed(tm, ae, vm);
            mk_lam(a, 10, tm, body)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, &h, pred, all_bits);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.is_valid_rep_bitset_encode = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let w16 = ty_word16(&mut a);
        let vm = a.mk_fvar(0, tm);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_abs = a.mk_const0(C_ABS_BITSET_WORD);
        let c_val = a.mk_const0(C_IS_VALID_REP_BITSET);
        let unf_s = {
            let vw = a.mk_fvar(0, w16);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_abs, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(w16, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let enc_m = tp.arena_mut().mk_app(c_enc, vm);
        let aw_eq = abs_bitset_word_encode_step(&mut tp, &h, vm);
        let eaw_eq = tp.app_eq(c_enc, aw_eq);
        let u_r = tp.ref_thm_concl(h.is_valid_rep_bitset_unfold, unf_s);
        let u = tp.inst_term(u_r, vec![(0, w16, enc_m)]);
        let val = tp.eq_mp_rev(u, eaw_eq);
        let _ = tp.forall_intro(&l, 0, tm, val);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.rep_bitset_bij = admit_type_with_bijection(
        core,
        &l,
        TY_REP_BITSET,
        0,
        C_ABS_REP_BITSET,
        C_REP_REP_BITSET,
        register_seats_sigs,
        |a| (a.mk_const0(C_IS_VALID_REP_BITSET), ty_word16(a)),
        |tp| {
            let m0 = mk_mask_lit(tp.arena_mut(), 0);
            is_valid_rep_bitset_encode_step(tp, &h, m0)
        },
    )?;

    h.abs_bitset_def = admit_or_reuse_def_const(core, C_ABS_BITSET, 0, register_seats_sigs, |a| {
        let trb = ty_rep_bitset(a);
        let vb = a.mk_fvar(0, trb);
        let c_aw = a.mk_const0(C_ABS_BITSET_WORD);
        let rw = mk_rep_rep_bitset(a, vb);
        let body = a.mk_app(c_aw, rw);
        mk_lam(a, 0, trb, body)
    })?;
    h.abs_bitset_unfold = admit_unfold_eq(
        core,
        C_ABS_BITSET,
        0,
        h.abs_bitset_def,
        |a| vec![ty_rep_bitset(a)],
        register_seats_sigs,
        |a| {
            let trb = ty_rep_bitset(a);
            let vb = a.mk_fvar(0, trb);
            let c_aw = a.mk_const0(C_ABS_BITSET_WORD);
            let rw = mk_rep_rep_bitset(a, vb);
            let body = a.mk_app(c_aw, rw);
            mk_lam(a, 0, trb, body)
        },
    )?;

    // Lean #10: `repBitset_eq_encode : ∀b: RepBitset. REP_REP_BITSET b = ENCODE_BITSET_WORD (ABS_BITSET b)`
    h.rep_bitset_eq_encode = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let trb = ty_rep_bitset(&mut a);
        let w16 = ty_word16(&mut a);
        let vb = a.mk_fvar(0, trb);
        let c_val = a.mk_const0(C_IS_VALID_REP_BITSET);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_aw = a.mk_const0(C_ABS_BITSET_WORD);
        let rp_s = { let rb = mk_rep_rep_bitset(&mut a, vb); a.mk_app(c_val, rb) };
        let unf_s = {
            let vw = a.mk_fvar(0, w16);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_aw, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(w16, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let rb = mk_rep_rep_bitset(tp.arena_mut(), vb);
        let rp = tp.ref_thm_concl(h.rep_bitset_bij.rep_prop, rp_s);
        let u_r = tp.ref_thm_concl(h.is_valid_rep_bitset_unfold, unf_s);
        let u = tp.inst_term(u_r, vec![(0, w16, rb)]);
        let eq1 = tp.eq_mp(u, rp);
        let au = abs_bitset_unfold_step(&mut tp, &h, vb);
        let e_au = tp.app_eq(c_enc, au);
        let eq2 = tp.trans(e_au, eq1);
        let eq_fin = tp.sym(eq2);
        let _ = tp.forall_intro(&l, 0, trb, eq_fin);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `abs_bitset_inj : ∀b1 b2. ABS_BITSET b1 = ABS_BITSET b2 → b1 = b2`
    h.abs_bitset_inj = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tm = ty_seat_mask(&mut a);
        let w16 = ty_word16(&mut a);
        let vb1 = a.mk_fvar(0, trb);
        let vb2 = a.mk_fvar(1, trb);
        let c_abs = a.mk_const0(C_ABS_BITSET);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let hyp = {
            let a1 = a.mk_app(c_abs, vb1);
            let a2 = a.mk_app(c_abs, vb2);
            a.mk_eq_typed(tm, a1, a2)
        };
        let inj_s = {
            let r1 = mk_rep_rep_bitset(&mut a, vb1);
            let r2 = mk_rep_rep_bitset(&mut a, vb2);
            let eqw = a.mk_eq_typed(w16, r1, r2);
            let eqr = a.mk_eq_typed(trb, vb1, vb2);
            mk_c_imp(&mut a, eqw, eqr)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let e1 = rep_bitset_eq_encode_step(&mut tp, &h, vb1);
        let e2 = rep_bitset_eq_encode_step(&mut tp, &h, vb2);
        let e2s = tp.sym(e2);
        let em = tp.app_eq(c_enc, a_h);
        let req = tp.trans_chain(&[e1, em, e2s]);
        let inj = tp.ref_thm_concl(h.rep_bitset_bij.rep_inj, inj_s);
        let eqr = tp.mp(&l, inj, req);
        let imp = tp.disch(&l, hyp, eqr);
        let _ = tp.forall_intro_many(&l, &[(0, trb), (1, trb)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- Phase E: Concrete Steps, Forward Simulations, Migrations (Lean #11–#22 + Bonus) ----
    h.seats_ref_step_word_def = admit_or_reuse_def_const(core, C_SEATS_REF_STEP_WORD, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let tev = ty_seats_event(a);
        let vw = a.mk_fvar(0, w16);
        let vev = a.mk_fvar(1, tev);
        let body = mk_seats_ref_step_word_body(a, vw, vev);
        mk_lam_many(a, &[(0, w16), (1, tev)], body)
    })?;
    h.seats_ref_step_word_unfold = admit_unfold_eq(
        core,
        C_SEATS_REF_STEP_WORD,
        0,
        h.seats_ref_step_word_def,
        |a| vec![ty_word16(a), ty_seats_event(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let tev = ty_seats_event(a);
            let vw = a.mk_fvar(0, w16);
            let vev = a.mk_fvar(1, tev);
            let body = mk_seats_ref_step_word_body(a, vw, vev);
            mk_lam_many(a, &[(0, w16), (1, tev)], body)
        },
    )?;

    h.seats_bitset_step_word_def = admit_or_reuse_def_const(core, C_SEATS_BITSET_STEP_WORD, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let tev = ty_seats_event(a);
        let vw = a.mk_fvar(0, w16);
        let vev = a.mk_fvar(1, tev);
        let body = mk_seats_bitset_step_word_body(a, vw, vev, false);
        mk_lam_many(a, &[(0, w16), (1, tev)], body)
    })?;
    h.seats_bitset_step_word_unfold = admit_unfold_eq(
        core,
        C_SEATS_BITSET_STEP_WORD,
        0,
        h.seats_bitset_step_word_def,
        |a| vec![ty_word16(a), ty_seats_event(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let tev = ty_seats_event(a);
            let vw = a.mk_fvar(0, w16);
            let vev = a.mk_fvar(1, tev);
            let body = mk_seats_bitset_step_word_body(a, vw, vev, false);
            mk_lam_many(a, &[(0, w16), (1, tev)], body)
        },
    )?;

    h.migrate_ref_to_bitset_word_def = admit_or_reuse_def_const(core, C_MIGRATE_REF_TO_BITSET_WORD, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let body = mk_migrate_ref_to_bitset_word_body(a, vw, false);
        mk_lam(a, 0, w16, body)
    })?;
    h.migrate_ref_to_bitset_word_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_REF_TO_BITSET_WORD,
        0,
        h.migrate_ref_to_bitset_word_def,
        |a| vec![ty_word16(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let body = mk_migrate_ref_to_bitset_word_body(a, vw, false);
            mk_lam(a, 0, w16, body)
        },
    )?;

    h.migrate_bitset_to_ref_word_def = admit_or_reuse_def_const(core, C_MIGRATE_BITSET_TO_REF_WORD, 0, register_seats_sigs, |a| {
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let body = mk_migrate_bitset_to_ref_word_body(a, vw);
        mk_lam(a, 0, w16, body)
    })?;
    h.migrate_bitset_to_ref_word_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_BITSET_TO_REF_WORD,
        0,
        h.migrate_bitset_to_ref_word_def,
        |a| vec![ty_word16(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let body = mk_migrate_bitset_to_ref_word_body(a, vw);
            mk_lam(a, 0, w16, body)
        },
    )?;

    // Lifted machine init, step, migrations, and simulation relations
    h.seats_ref_init_def = admit_or_reuse_def_const(core, C_SEATS_REF_INIT, 0, register_seats_sigs, |a| {
        let c_enc = a.mk_const0(C_ENCODE_REF_WORD);
        let init = a.mk_const0(C_SEATS_SPEC_INIT);
        let w = a.mk_app(c_enc, init);
        mk_abs_rep_ref(a, w)
    })?;
    let mk_ref_step_rhs = |a: &mut HolArena| {
        let trr = ty_rep_ref(a);
        let tev = ty_seats_event(a);
        let w16 = ty_word16(a);
        let tobs = ty_seats_obs(a);
        let vr = a.mk_fvar(0, trr);
        let vev = a.mk_fvar(1, tev);
        let c_sw = a.mk_const0(C_SEATS_REF_STEP_WORD);
        let rw = mk_rep_rep_ref(a, vr);
        let res = mk_app2(a, c_sw, rw, vev);
        let nw = mk_fst(a, w16, tobs, res);
        let obs = mk_snd(a, w16, tobs, res);
        let nr = mk_abs_rep_ref(a, nw);
        let body = mk_pair(a, trr, tobs, nr, obs);
        mk_lam_many(a, &[(0, trr), (1, tev)], body)
    };
    h.seats_ref_step_def = admit_or_reuse_def_const(core, C_SEATS_REF_STEP, 0, register_seats_sigs, mk_ref_step_rhs)?;
    h.seats_ref_step_unfold = admit_unfold_eq(
        core,
        C_SEATS_REF_STEP,
        0,
        h.seats_ref_step_def,
        |a| vec![ty_rep_ref(a), ty_seats_event(a)],
        register_seats_sigs,
        mk_ref_step_rhs,
    )?;

    h.seats_bitset_init_def = admit_or_reuse_def_const(core, C_SEATS_BITSET_INIT, 0, register_seats_sigs, |a| {
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let init = a.mk_const0(C_SEATS_SPEC_INIT);
        let w = a.mk_app(c_enc, init);
        mk_abs_rep_bitset(a, w)
    })?;
    let mk_bitset_step_rhs = |a: &mut HolArena| {
        let trb = ty_rep_bitset(a);
        let tev = ty_seats_event(a);
        let w16 = ty_word16(a);
        let tobs = ty_seats_obs(a);
        let vb = a.mk_fvar(0, trb);
        let vev = a.mk_fvar(1, tev);
        let c_sw = a.mk_const0(C_SEATS_BITSET_STEP_WORD);
        let rw = mk_rep_rep_bitset(a, vb);
        let res = mk_app2(a, c_sw, rw, vev);
        let nw = mk_fst(a, w16, tobs, res);
        let obs = mk_snd(a, w16, tobs, res);
        let nb = mk_abs_rep_bitset(a, nw);
        let body = mk_pair(a, trb, tobs, nb, obs);
        mk_lam_many(a, &[(0, trb), (1, tev)], body)
    };
    h.seats_bitset_step_def = admit_or_reuse_def_const(core, C_SEATS_BITSET_STEP, 0, register_seats_sigs, mk_bitset_step_rhs)?;
    h.seats_bitset_step_unfold = admit_unfold_eq(
        core,
        C_SEATS_BITSET_STEP,
        0,
        h.seats_bitset_step_def,
        |a| vec![ty_rep_bitset(a), ty_seats_event(a)],
        register_seats_sigs,
        mk_bitset_step_rhs,
    )?;

    let mk_mig_fwd_rhs = |a: &mut HolArena| {
        let trr = ty_rep_ref(a);
        let vr = a.mk_fvar(0, trr);
        let c_mw = a.mk_const0(C_MIGRATE_REF_TO_BITSET_WORD);
        let rw = mk_rep_rep_ref(a, vr);
        let out = a.mk_app(c_mw, rw);
        let body = mk_abs_rep_bitset(a, out);
        mk_lam(a, 0, trr, body)
    };
    h.migrate_ref_to_bitset_def = admit_or_reuse_def_const(core, C_MIGRATE_REF_TO_BITSET, 0, register_seats_sigs, mk_mig_fwd_rhs)?;
    h.migrate_ref_to_bitset_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_REF_TO_BITSET,
        0,
        h.migrate_ref_to_bitset_def,
        |a| vec![ty_rep_ref(a)],
        register_seats_sigs,
        mk_mig_fwd_rhs,
    )?;

    let mk_mig_back_rhs = |a: &mut HolArena| {
        let trb = ty_rep_bitset(a);
        let vb = a.mk_fvar(0, trb);
        let c_mw = a.mk_const0(C_MIGRATE_BITSET_TO_REF_WORD);
        let rw = mk_rep_rep_bitset(a, vb);
        let out = a.mk_app(c_mw, rw);
        let body = mk_abs_rep_ref(a, out);
        mk_lam(a, 0, trb, body)
    };
    h.migrate_bitset_to_ref_def = admit_or_reuse_def_const(core, C_MIGRATE_BITSET_TO_REF, 0, register_seats_sigs, mk_mig_back_rhs)?;
    h.migrate_bitset_to_ref_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_BITSET_TO_REF,
        0,
        h.migrate_bitset_to_ref_def,
        |a| vec![ty_rep_bitset(a)],
        register_seats_sigs,
        mk_mig_back_rhs,
    )?;

    let mk_sim_rel_rhs = |a: &mut HolArena| {
        let trr = ty_rep_ref(a);
        let trb = ty_rep_bitset(a);
        let tm = ty_seat_mask(a);
        let vr = a.mk_fvar(0, trr);
        let vb = a.mk_fvar(1, trb);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let ar = a.mk_app(c_ar, vr);
        let ab = a.mk_app(c_ab, vb);
        let body = a.mk_eq_typed(tm, ar, ab);
        mk_lam_many(a, &[(0, trr), (1, trb)], body)
    };
    h.seats_sim_rel_def = admit_or_reuse_def_const(core, C_SEATS_SIM_REL, 0, register_seats_sigs, mk_sim_rel_rhs)?;
    h.seats_sim_rel_unfold = admit_unfold_eq(
        core,
        C_SEATS_SIM_REL,
        0,
        h.seats_sim_rel_def,
        |a| vec![ty_rep_ref(a), ty_rep_bitset(a)],
        register_seats_sigs,
        mk_sim_rel_rhs,
    )?;

    let mk_sim_rel_rev_rhs = |a: &mut HolArena| {
        let trb = ty_rep_bitset(a);
        let trr = ty_rep_ref(a);
        let tm = ty_seat_mask(a);
        let vb = a.mk_fvar(0, trb);
        let vr = a.mk_fvar(1, trr);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_ar = a.mk_const0(C_ABS_REF);
        let ab = a.mk_app(c_ab, vb);
        let ar = a.mk_app(c_ar, vr);
        let body = a.mk_eq_typed(tm, ab, ar);
        mk_lam_many(a, &[(0, trb), (1, trr)], body)
    };
    h.seats_sim_rel_rev_def = admit_or_reuse_def_const(core, C_SEATS_SIM_REL_REV, 0, register_seats_sigs, mk_sim_rel_rev_rhs)?;
    h.seats_sim_rel_rev_unfold = admit_unfold_eq(
        core,
        C_SEATS_SIM_REL_REV,
        0,
        h.seats_sim_rel_rev_def,
        |a| vec![ty_rep_bitset(a), ty_rep_ref(a)],
        register_seats_sigs,
        mk_sim_rel_rev_rhs,
    )?;

    // Shared prover for Lean #11 (`seats_ref_step_128`) & Lean #14 (`seats_bitset_step_128`)
    let admit_step_128 = |core: &mut Core,
                          h: &SeatsHashes,
                          c_enc_id: u32,
                          c_abs_w_id: u32,
                          c_valid_id: u32,
                          valid_unf_hash: Hash,
                          c_step_w_id: u32|
     -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let w16 = ty_word16(&mut a);
        let tres = ty_pair(&mut a, tm, tobs);

        let c_enc = a.mk_const0(c_enc_id);
        let c_aw = a.mk_const0(c_abs_w_id);
        let c_val = a.mk_const0(c_valid_id);
        let c_sw = a.mk_const0(c_step_w_id);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);

        let val_unf_s = {
            let vw = a.mk_fvar(0, w16);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_aw, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(w16, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mk_goal_for = |a: &mut HolArena, m_tm: TermId, ev_tm: TermId| -> TermId {
            let enc = a.mk_app(c_enc, m_tm);
            let res = mk_app2(a, c_sw, enc, ev_tm);
            let nw = mk_fst(a, w16, tobs, res);
            let obs = mk_snd(a, w16, tobs, res);
            let g1 = a.mk_app(c_val, nw);
            let sp = mk_app2(a, c_spec, m_tm, ev_tm);
            let anw = a.mk_app(c_aw, nw);
            let rhs = mk_pair(a, tm, tobs, anw, obs);
            let g2 = a.mk_eq_typed(tres, sp, rhs);
            mk_c_and(a, g1, g2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(h);

        let prove_branch = |tp: &mut TheoryProof<'_>, red: &mut SeatsReducer<'_>, m_tm: TermId, ev_tm: TermId| -> Step {
            let enc = tp.arena_mut().mk_app(c_enc, m_tm);
            let res = mk_app2(tp.arena_mut(), c_sw, enc, ev_tm);
            let nw = mk_fst(tp.arena_mut(), w16, tobs, res);
            let obs = mk_snd(tp.arena_mut(), w16, tobs, res);

            // Conjunct 1: `IS_VALID (FST res)`
            let r_nw = red.reduce(tp, nw);
            let nw_nf = eq_rhs(tp.arena(), r_nw);
            let eaw = {
                let aw = tp.arena_mut().mk_app(c_aw, nw_nf);
                tp.arena_mut().mk_app(c_enc, aw)
            };
            let r_eaw = red.reduce(tp, eaw);
            let u_r = tp.ref_thm_concl(valid_unf_hash, val_unf_s);
            let u = tp.inst_term(u_r, vec![(0, w16, nw_nf)]);
            let val_nf = tp.eq_mp_rev(u, r_eaw);
            let eq_val = tp.app_eq(c_val, r_nw);
            let g1 = tp.eq_mp_rev(eq_val, val_nf);

            // Conjunct 2: `SEATS_SPEC_STEP m ev = PAIR (ABS_WORD (FST res)) (SND res)`
            let sp = mk_app2(tp.arena_mut(), c_spec, m_tm, ev_tm);
            let rhs = {
                let anw = tp.arena_mut().mk_app(c_aw, nw);
                mk_pair(tp.arena_mut(), tm, tobs, anw, obs)
            };
            let rl = red.reduce(tp, sp);
            let rr = red.reduce(tp, rhs);
            let rrs = tp.sym(rr);
            let g2 = tp.trans(rl, rrs);

            tp.conj(&l, g1, g2)
        };

        let vb = [
            tp.arena_mut().mk_fvar(1, b),
            tp.arena_mut().mk_fvar(2, b),
            tp.arena_mut().mk_fvar(3, b),
            tp.arena_mut().mk_fvar(4, b),
        ];
        let m_bits = {
            let a = tp.arena_mut();
            let b4 = mk_bit4(a, vb[0], vb[1], vb[2], vb[3]);
            mk_abs_mask(a, b4)
        };

        let mut ev_cases = [Step { id: 0, concl: TermId(0) }; 8];
        for (idx, ev_slot) in ev_cases.iter_mut().enumerate() {
            let is_rel = idx >= 4;
            let k = idx & 3;
            let ev_tm = mk_event_lit(tp.arena_mut(), is_rel, k as u8);
            if is_rel {
                *ev_slot = prove_branch(&mut tp, &mut red, m_bits, ev_tm);
            } else {
                // Split only on bit `k` via `bool_ind_step`, keeping the other 3 bits symbolic.
                let ct = mk_c_true(tp.arena_mut());
                let cf = mk_c_false(tp.arena_mut());
                let mut bt = vb;
                let mut bf = vb;
                bt[k] = ct;
                bf[k] = cf;
                let mt = {
                    let a = tp.arena_mut();
                    let b4 = mk_bit4(a, bt[0], bt[1], bt[2], bt[3]);
                    mk_abs_mask(a, b4)
                };
                let mf = {
                    let a = tp.arena_mut();
                    let b4 = mk_bit4(a, bf[0], bf[1], bf[2], bf[3]);
                    mk_abs_mask(a, b4)
                };
                let th_t = prove_branch(&mut tp, &mut red, mt, ev_tm);
                let th_f = prove_branch(&mut tp, &mut red, mf, ev_tm);
                let pred_bk = {
                    let a = tp.arena_mut();
                    let g = mk_goal_for(a, m_bits, ev_tm);
                    mk_lam(a, (k + 1) as u32, b, g)
                };
                let all_bk = tp.bool_ind_step(&l, pred_bk, th_t, th_f);
                *ev_slot = tp.forall_elim(&l, all_bk, vb[k]);
            }
        }

        let vev = tp.arena_mut().mk_fvar(10, tev);
        let pred_ev = {
            let a = tp.arena_mut();
            let g = mk_goal_for(a, m_bits, vev);
            mk_lam(a, 10, tev, g)
        };
        let all_ev = apply_seats_event_cases(&mut tp, h, pred_ev, &ev_cases);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], all_ev);
        let vm = tp.arena_mut().mk_fvar(11, tm);
        let pred_m = {
            let a = tp.arena_mut();
            let g = mk_goal_for(a, vm, vev);
            let inner = mk_c_forall(a, 10, tev, g);
            mk_lam(a, 11, tm, inner)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, h, pred_m, all_bits);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    // Lean #11: `seats_ref_step_128`
    h.seats_ref_step_128 = admit_step_128(
        core,
        &h,
        C_ENCODE_REF_WORD,
        C_ABS_REF_WORD,
        C_IS_VALID_REP_REF,
        h.is_valid_rep_ref_unfold,
        C_SEATS_REF_STEP_WORD,
    )?;

    // Shared prover for Lean #12 (`seats_ref_forward_sim`) & Lean #15 (`seats_bitset_forward_sim`)
    let admit_forward_sim_for = |core: &mut Core,
                                 h: &SeatsHashes,
                                 is_ref: bool|
     -> Result<Hash, CoreError> {
        let (ty_rep_fn, c_init_id, init_def_h, c_step_id, step_unf_h, c_abs_id, c_enc_id, c_aw_id, c_val_id, c_sw_id, c_abs_rep_id, c_rep_rep_id, step_128_h) =
            if is_ref {
                (
                    ty_rep_ref as fn(&mut HolArena) -> TypeId,
                    C_SEATS_REF_INIT,
                    h.seats_ref_init_def,
                    C_SEATS_REF_STEP,
                    h.seats_ref_step_unfold,
                    C_ABS_REF,
                    C_ENCODE_REF_WORD,
                    C_ABS_REF_WORD,
                    C_IS_VALID_REP_REF,
                    C_SEATS_REF_STEP_WORD,
                    C_ABS_REP_REF,
                    C_REP_REP_REF,
                    h.seats_ref_step_128,
                )
            } else {
                (
                    ty_rep_bitset as fn(&mut HolArena) -> TypeId,
                    C_SEATS_BITSET_INIT,
                    h.seats_bitset_init_def,
                    C_SEATS_BITSET_STEP,
                    h.seats_bitset_step_unfold,
                    C_ABS_BITSET,
                    C_ENCODE_BITSET_WORD,
                    C_ABS_BITSET_WORD,
                    C_IS_VALID_REP_BITSET,
                    C_SEATS_BITSET_STEP_WORD,
                    C_ABS_REP_BITSET,
                    C_REP_REP_BITSET,
                    h.seats_bitset_step_128,
                )
            };

        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tr = ty_rep_fn(&mut a);
        let tm = ty_seat_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let w16 = ty_word16(&mut a);
        let tres_m = ty_pair(&mut a, tm, tobs);
        let tres_r = ty_pair(&mut a, tr, tobs);

        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let i_init = a.mk_const0(c_init_id);
        let i_step = a.mk_const0(c_step_id);
        let c_abs = a.mk_const0(c_abs_id);
        let c_enc = a.mk_const0(c_enc_id);
        let c_aw = a.mk_const0(c_aw_id);
        let c_val = a.mk_const0(c_val_id);
        let c_sw = a.mk_const0(c_sw_id);
        let c_abs_rep = a.mk_const0(c_abs_rep_id);
        let c_rep_rep = a.mk_const0(c_rep_rep_id);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);

        let init_def_s = {
            let enc0 = a.mk_app(c_enc, s_init);
            let ab0 = a.mk_app(c_abs_rep, enc0);
            a.mk_eq_typed(tr, i_init, ab0)
        };
        let step_unf_s = {
            let vr = a.mk_fvar(0, tr);
            let vev = a.mk_fvar(1, tev);
            let lhs = mk_app2(&mut a, i_step, vr, vev);
            let rw = a.mk_app(c_rep_rep, vr);
            let res = mk_app2(&mut a, c_sw, rw, vev);
            let nw = mk_fst(&mut a, w16, tobs, res);
            let obs = mk_snd(&mut a, w16, tobs, res);
            let nr = a.mk_app(c_abs_rep, nw);
            let rhs = mk_pair(&mut a, tr, tobs, nr, obs);
            a.mk_eq_typed(tres_r, lhs, rhs)
        };
        let step128_s = {
            let vm = a.mk_fvar(0, tm);
            let vev = a.mk_fvar(1, tev);
            let enc = a.mk_app(c_enc, vm);
            let res = mk_app2(&mut a, c_sw, enc, vev);
            let nw = mk_fst(&mut a, w16, tobs, res);
            let obs = mk_snd(&mut a, w16, tobs, res);
            let g1 = a.mk_app(c_val, nw);
            let sp = mk_app2(&mut a, c_spec, vm, vev);
            let anw = a.mk_app(c_aw, nw);
            let rhs = mk_pair(&mut a, tm, tobs, anw, obs);
            let g2 = a.mk_eq_typed(tres_m, sp, rhs);
            let body = mk_c_and(&mut a, g1, g2);
            mk_forall_many(&mut a, &[(0, tm), (1, tev)], body)
        };
        let spec_rel_unf_s = {
            let b = a.ty_bool();
            let v0 = a.mk_fvar(0, tm);
            let v1 = a.mk_fvar(1, tev);
            let v2 = a.mk_fvar(2, tm);
            let v3 = a.mk_fvar(3, tobs);
            let lhs = mk_app_many(&mut a, s_step, &[v0, v1, v2, v3]);
            let sp = mk_app2(&mut a, c_spec, v0, v1);
            let pr = mk_pair(&mut a, tm, tobs, v2, v3);
            let rhs = a.mk_eq_typed(tres_m, sp, pr);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);

        // 1. `init_eq : ABS i_init = SEATS_SPEC_INIT`
        let enc0 = tp.arena_mut().mk_app(c_enc, s_init);
        let init_d = tp.ref_thm_concl(init_def_h, init_def_s);
        let init_abs_u = if is_ref {
            abs_ref_unfold_step(&mut tp, h, i_init)
        } else {
            abs_bitset_unfold_step(&mut tp, h, i_init)
        };
        let rep_init = tp.app_eq(c_rep_rep, init_d);
        let val0 = if is_ref {
            is_valid_rep_ref_encode_step(&mut tp, h, s_init)
        } else {
            is_valid_rep_bitset_encode_step(&mut tp, h, s_init)
        };
        let ra0 = if is_ref {
            rep_rep_ref_abs_from_valid(&mut tp, h, enc0, val0)
        } else {
            rep_rep_bitset_abs_from_valid(&mut tp, h, enc0, val0)
        };
        let rep_eq0 = tp.trans(rep_init, ra0);
        let aw_rep0 = tp.app_eq(c_aw, rep_eq0);
        let aw_enc0 = if is_ref {
            abs_ref_word_encode_step(&mut tp, h, s_init)
        } else {
            abs_bitset_word_encode_step(&mut tp, h, s_init)
        };
        let init_eq = tp.trans_chain(&[init_abs_u, aw_rep0, aw_enc0]);

        // 2. `step_sim : ∀r ev. SEATS_SPEC_STEP_REL (ABS r) ev (ABS (FST (i_step r ev))) (SND (i_step r ev))`
        let vr = tp.arena_mut().mk_fvar(5, tr);
        let vev = tp.arena_mut().mk_fvar(6, tev);
        let ar = tp.arena_mut().mk_app(c_abs, vr);
        let rw = tp.arena_mut().mk_app(c_rep_rep, vr);
        let enc_ar = tp.arena_mut().mk_app(c_enc, ar);
        let rw_eq_enc = if is_ref {
            rep_ref_eq_encode_step(&mut tp, h, vr)
        } else {
            rep_bitset_eq_encode_step(&mut tp, h, vr)
        };
        let enc_eq_rw = tp.sym(rw_eq_enc);

        let s128_r = tp.ref_thm_concl(step_128_h, step128_s);
        let s128 = tp.forall_elim_many(&l, s128_r, &[ar, vev]);
        let h_val_enc = tp.conj_l(&l, s128);
        let h_eq_enc = tp.conj_r(&l, s128);

        // Rewrite `ENCODE (ABS r)` to `REP r` in both `h_val_enc` and `h_eq_enc`
        let r_ev = tp.refl(vev);
        let res_eq = tp.app2_eq(c_sw, enc_eq_rw, r_ev);
        let fst_w_c = tp.arena_mut().mk_const(C_FST, vec![w16, tobs]);
        let snd_w_c = tp.arena_mut().mk_const(C_SND, vec![w16, tobs]);
        let nw_eq = tp.app_eq(fst_w_c, res_eq);
        let obs_eq = tp.app_eq(snd_w_c, res_eq);

        let val_rw_eq = tp.app_eq(c_val, nw_eq);
        let h_val_rw = tp.eq_mp(val_rw_eq, h_val_enc);

        let res_rw = mk_app2(tp.arena_mut(), c_sw, rw, vev);
        let nw_rw = mk_fst(tp.arena_mut(), w16, tobs, res_rw);
        let obs_rw = mk_snd(tp.arena_mut(), w16, tobs, res_rw);
        let nr_rw = tp.arena_mut().mk_app(c_abs_rep, nw_rw);

        // `ABS (ABS_REP nw_rw) = ABS_WORD nw_rw`
        let ra_nw = if is_ref {
            rep_rep_ref_abs_from_valid(&mut tp, h, nw_rw, h_val_rw)
        } else {
            rep_rep_bitset_abs_from_valid(&mut tp, h, nw_rw, h_val_rw)
        };
        let abs_nr_u = if is_ref {
            abs_ref_unfold_step(&mut tp, h, nr_rw)
        } else {
            abs_bitset_unfold_step(&mut tp, h, nr_rw)
        };
        let aw_ra = tp.app_eq(c_aw, ra_nw);
        let abs_nr_eq = tp.trans(abs_nr_u, aw_ra); // ABS nr_rw = ABS_WORD nw_rw

        // Relate `FST (i_step vr vev) = nr_rw` and `SND (i_step vr vev) = obs_rw`
        let su_r = tp.ref_thm_concl(step_unf_h, step_unf_s);
        let su = tp.inst_term(su_r, vec![(0, tr, vr), (1, tev, vev)]);
        let fst_r_c = tp.arena_mut().mk_const(C_FST, vec![tr, tobs]);
        let snd_r_c = tp.arena_mut().mk_const(C_SND, vec![tr, tobs]);
        let f1 = tp.app_eq(fst_r_c, su);
        let f2 = tp.fst_pair_step(&l, tr, tobs, nr_rw, obs_rw);
        let fst_step_eq = tp.trans(f1, f2);
        let s1 = tp.app_eq(snd_r_c, su);
        let s2 = tp.snd_pair_step(&l, tr, tobs, nr_rw, obs_rw);
        let snd_step_eq = tp.trans(s1, s2);

        let abs_fst_eq1 = tp.app_eq(c_abs, fst_step_eq);
        let abs_fst_eq = tp.trans(abs_fst_eq1, abs_nr_eq); // ABS (FST (i_step r ev)) = ABS_WORD nw_rw

        // Chain `SEATS_SPEC_STEP (ABS r) ev = PAIR (ABS_WORD nw_enc) obs_enc = PAIR (ABS_WORD nw_rw) obs_rw = PAIR (ABS (FST (i_step r ev))) (SND (i_step r ev))`
        let aw_nw_eq = tp.app_eq(c_aw, nw_eq);
        let p_m_c = tp.arena_mut().mk_const(C_PAIR, vec![tm, tobs]);
        let pr_enc_to_rw = tp.app2_eq(p_m_c, aw_nw_eq, obs_eq);
        let abs_fst_s = tp.sym(abs_fst_eq);
        let snd_step_s = tp.sym(snd_step_eq);
        let pr_rw_to_step = tp.app2_eq(p_m_c, abs_fst_s, snd_step_s);
        let spec_eq = tp.trans_chain(&[h_eq_enc, pr_enc_to_rw, pr_rw_to_step]);

        let step_app = mk_app2(tp.arena_mut(), i_step, vr, vev);
        let fst_step = mk_fst(tp.arena_mut(), tr, tobs, step_app);
        let abs_fst_step = tp.arena_mut().mk_app(c_abs, fst_step);
        let snd_step = mk_snd(tp.arena_mut(), tr, tobs, step_app);

        let rel_u_r = tp.ref_thm_concl(h.seats_spec_step_rel_unfold, spec_rel_unf_s);
        let rel_u = tp.inst_term(
            rel_u_r,
            vec![(0, tm, ar), (1, tev, vev), (2, tm, abs_fst_step), (3, tobs, snd_step)],
        );
        let step_rel_th = tp.eq_mp_rev(rel_u, spec_eq);
        let step_all = tp.forall_intro_many(&l, &[(5, tr), (6, tev)], step_rel_th);
        let both = tp.conj(&l, init_eq, step_all);
        let fs_unf = forward_sim_unfold_step(
            &mut tp, &h.sim, tm, tr, tev, tobs, s_init, s_step, i_init, i_step, c_abs,
        );
        let _ = tp.eq_mp_rev(fs_unf, both);
        let _ = enc_ar;
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    // Lean #12: `seats_ref_forward_sim`
    h.seats_ref_forward_sim = admit_forward_sim_for(core, &h, true)?;

    // Lean #13: `seats_ref_trace_refines`
    h.seats_ref_trace_refines = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let i_init = a.mk_const0(C_SEATS_REF_INIT);
        let i_step = a.mk_const0(C_SEATS_REF_STEP);
        let c_abs = a.mk_const0(C_ABS_REF);
        let fs_s = mk_forward_sim(&mut a, tm, trr, tev, tobs, s_init, s_step, i_init, i_step, c_abs);
        let mut tp = TheoryProof::new(&mut a);
        let sim_th = tp.ref_thm_concl(h.seats_ref_forward_sim, fs_s);
        let _ = forward_sim_trace_refines_step(
            &mut tp, &h.sim, tm, trr, tev, tobs, s_init, s_step, i_init, i_step, c_abs, sim_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Lean #14: `seats_bitset_step_128`
    h.seats_bitset_step_128 = admit_step_128(
        core,
        &h,
        C_ENCODE_BITSET_WORD,
        C_ABS_BITSET_WORD,
        C_IS_VALID_REP_BITSET,
        h.is_valid_rep_bitset_unfold,
        C_SEATS_BITSET_STEP_WORD,
    )?;

    // Lean #15: `seats_bitset_forward_sim`
    h.seats_bitset_forward_sim = admit_forward_sim_for(core, &h, false)?;

    // Lean #16: `seats_bitset_trace_refines`
    h.seats_bitset_trace_refines = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let i_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let i_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_abs = a.mk_const0(C_ABS_BITSET);
        let fs_s = mk_forward_sim(&mut a, tm, trb, tev, tobs, s_init, s_step, i_init, i_step, c_abs);
        let mut tp = TheoryProof::new(&mut a);
        let sim_th = tp.ref_thm_concl(h.seats_bitset_forward_sim, fs_s);
        let _ = forward_sim_trace_refines_step(
            &mut tp, &h.sim, tm, trb, tev, tobs, s_init, s_step, i_init, i_step, c_abs, sim_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Relational forward simulation `REL_FORWARD_SIM seatsRef seatsBitset SEATS_SIM_REL`
    // and direct observation-trace equality `∀tr. SND (IMPL_RUN seatsRef tr) = SND (IMPL_RUN seatsBitset tr)`
    h.seats_ref_bitset_rel_sim = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let tres_m = ty_pair(&mut a, tm, tobs);

        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let r_init = a.mk_const0(C_SEATS_REF_INIT);
        let r_step = a.mk_const0(C_SEATS_REF_STEP);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_rel = a.mk_const0(C_SEATS_SIM_REL);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);

        let fs_r_s = mk_forward_sim(&mut a, tm, trr, tev, tobs, s_init, s_step, r_init, r_step, c_ar);
        let fs_b_s = mk_forward_sim(&mut a, tm, trb, tev, tobs, s_init, s_step, b_init, b_step, c_ab);
        let rel_unf_s = {
            let vr = a.mk_fvar(0, trr);
            let vb = a.mk_fvar(1, trb);
            let lhs = mk_app2(&mut a, c_rel, vr, vb);
            let ar = a.mk_app(c_ar, vr);
            let ab = a.mk_app(c_ab, vb);
            let rhs = a.mk_eq_typed(tm, ar, ab);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let srel_unf_s = {
            let v0 = a.mk_fvar(0, tm);
            let v1 = a.mk_fvar(1, tev);
            let v2 = a.mk_fvar(2, tm);
            let v3 = a.mk_fvar(3, tobs);
            let lhs = mk_app_many(&mut a, s_step, &[v0, v1, v2, v3]);
            let sp = mk_app2(&mut a, c_spec, v0, v1);
            let pr = mk_pair(&mut a, tm, tobs, v2, v3);
            let rhs = a.mk_eq_typed(tres_m, sp, pr);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let fs_r = tp.ref_thm_concl(h.seats_ref_forward_sim, fs_r_s);
        let fs_r_u = forward_sim_unfold_step(&mut tp, &h.sim, tm, trr, tev, tobs, s_init, s_step, r_init, r_step, c_ar);
        let fs_r_b = tp.eq_mp(fs_r_u, fs_r);
        let r_init_eq = tp.conj_l(&l, fs_r_b);
        let r_step_all = tp.conj_r(&l, fs_r_b);

        let fs_b = tp.ref_thm_concl(h.seats_bitset_forward_sim, fs_b_s);
        let fs_b_u = forward_sim_unfold_step(&mut tp, &h.sim, tm, trb, tev, tobs, s_init, s_step, b_init, b_step, c_ab);
        let fs_b_b = tp.eq_mp(fs_b_u, fs_b);
        let b_init_eq = tp.conj_l(&l, fs_b_b);
        let b_step_all = tp.conj_r(&l, fs_b_b);

        // Init: `SEATS_SIM_REL r_init b_init`
        let b_init_s = tp.sym(b_init_eq);
        let init_ab_eq = tp.trans(r_init_eq, b_init_s);
        let ru_r = tp.ref_thm_concl(h.seats_sim_rel_unfold, rel_unf_s);
        let ru_init = tp.inst_term(ru_r, vec![(0, trr, r_init), (1, trb, b_init)]);
        let rel_init = tp.eq_mp_rev(ru_init, init_ab_eq);

        // Step: `∀r b ev. R r b → R nr nb ∧ obs_r = obs_b`
        let vr = tp.arena_mut().mk_fvar(5, trr);
        let vb = tp.arena_mut().mk_fvar(6, trb);
        let vev = tp.arena_mut().mk_fvar(7, tev);
        let hyp = mk_app2(tp.arena_mut(), c_rel, vr, vb);
        let a_h = tp.assume(hyp);
        let ru_rb = tp.inst_term(ru_r, vec![(0, trr, vr), (1, trb, vb)]);
        let eq_ar_ab = tp.eq_mp(ru_rb, a_h);

        let sr = mk_app2(tp.arena_mut(), r_step, vr, vev);
        let nr = mk_fst(tp.arena_mut(), trr, tobs, sr);
        let or_ = mk_snd(tp.arena_mut(), trr, tobs, sr);
        let sb = mk_app2(tp.arena_mut(), b_step, vb, vev);
        let nb = mk_fst(tp.arena_mut(), trb, tobs, sb);
        let ob_ = mk_snd(tp.arena_mut(), trb, tobs, sb);
        let ar = tp.arena_mut().mk_app(c_ar, vr);
        let ab = tp.arena_mut().mk_app(c_ab, vb);
        let anr = tp.arena_mut().mk_app(c_ar, nr);
        let anb = tp.arena_mut().mk_app(c_ab, nb);

        let sru_r = tp.ref_thm_concl(h.seats_spec_step_rel_unfold, srel_unf_s);
        let sr_rel = tp.forall_elim_many(&l, r_step_all, &[vr, vev]);
        let sru1 = tp.inst_term(sru_r, vec![(0, tm, ar), (1, tev, vev), (2, tm, anr), (3, tobs, or_)]);
        let eq_sp_r = tp.eq_mp(sru1, sr_rel);

        let sb_rel = tp.forall_elim_many(&l, b_step_all, &[vb, vev]);
        let sru2 = tp.inst_term(sru_r, vec![(0, tm, ab), (1, tev, vev), (2, tm, anb), (3, tobs, ob_)]);
        let eq_sp_b = tp.eq_mp(sru2, sb_rel);

        let r_ev = tp.refl(vev);
        let sp_eq = tp.app2_eq(c_spec, eq_ar_ab, r_ev);
        let eq_sp_r_s = tp.sym(eq_sp_r);
        let pair_eq = tp.trans_chain(&[eq_sp_r_s, sp_eq, eq_sp_b]);
        let inj = tp.pair_inj_step(&l, tm, tobs, pair_eq);
        let eq_anr_anb = tp.conj_l(&l, inj);
        let eq_obs = tp.conj_r(&l, inj);
        let ru_next = tp.inst_term(ru_r, vec![(0, trr, nr), (1, trb, nb)]);
        let rel_next = tp.eq_mp_rev(ru_next, eq_anr_anb);
        let post = tp.conj(&l, rel_next, eq_obs);
        let imp = tp.disch(&l, hyp, post);
        let step_all = tp.forall_intro_many(&l, &[(5, trr), (6, trb), (7, tev)], imp);
        let both = tp.conj(&l, rel_init, step_all);
        let rfs_u = rel_forward_sim_unfold_step(&mut tp, &h.sim, trr, trb, tev, tobs, r_init, r_step, b_init, b_step, c_rel);
        let _ = tp.eq_mp_rev(rfs_u, both);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_ref_bitset_trace_obs_eq = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let r_init = a.mk_const0(C_SEATS_REF_INIT);
        let r_step = a.mk_const0(C_SEATS_REF_STEP);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_rel = a.mk_const0(C_SEATS_SIM_REL);
        let rfs_s = mk_rel_forward_sim(&mut a, trr, trb, tev, tobs, r_init, r_step, b_init, b_step, c_rel);
        let mut tp = TheoryProof::new(&mut a);
        let sim_th = tp.ref_thm_concl(h.seats_ref_bitset_rel_sim, rfs_s);
        let _ = rel_forward_sim_obs_eq_step(
            &mut tp, &h.sim, trr, trb, tev, tobs, r_init, r_step, b_init, b_step, c_rel, sim_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Lean #17: `seats_migrate_ref_to_bitset_16` & Lean #20: `seats_migrate_bitset_to_ref_16`
    let admit_migrate_16 = |core: &mut Core,
                            h: &SeatsHashes,
                            c_src_enc: u32,
                            c_mig_w: u32,
                            c_dst_enc: u32,
                            c_dst_aw: u32,
                            c_dst_val: u32,
                            dst_val_unf: Hash|
     -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let w16 = ty_word16(&mut a);
        let c_se = a.mk_const0(c_src_enc);
        let c_mw = a.mk_const0(c_mig_w);
        let c_de = a.mk_const0(c_dst_enc);
        let c_daw = a.mk_const0(c_dst_aw);
        let c_dv = a.mk_const0(c_dst_val);
        let val_unf_s = {
            let vw = a.mk_fvar(0, w16);
            let lhs = a.mk_app(c_dv, vw);
            let aw = a.mk_app(c_daw, vw);
            let eaw = a.mk_app(c_de, aw);
            let rhs = a.mk_eq_typed(w16, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let m_bits = { let b4 = mk_bit4(&mut a, b0, b1, b2, b3); mk_abs_mask(&mut a, b4) };

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(h);
        let out_tm = {
            let enc = tp.arena_mut().mk_app(c_se, m_bits);
            tp.arena_mut().mk_app(c_mw, enc)
        };
        let r_out = red.reduce(&mut tp, out_tm);
        let out_nf = eq_rhs(tp.arena(), r_out);
        let eaw = {
            let aw = tp.arena_mut().mk_app(c_daw, out_nf);
            tp.arena_mut().mk_app(c_de, aw)
        };
        let r_eaw = red.reduce(&mut tp, eaw);
        let u_r = tp.ref_thm_concl(dst_val_unf, val_unf_s);
        let u = tp.inst_term(u_r, vec![(0, w16, out_nf)]);
        let val_nf = tp.eq_mp_rev(u, r_eaw);
        let eq_v = tp.app_eq(c_dv, r_out);
        let g1 = tp.eq_mp_rev(eq_v, val_nf);

        let aw_out = tp.arena_mut().mk_app(c_daw, out_tm);
        let g2 = red.reduce(&mut tp, aw_out);
        let both = tp.conj(&l, g1, g2);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], both);
        let vm = tp.arena_mut().mk_fvar(10, tm);
        let pred = {
            let a = tp.arena_mut();
            let enc = a.mk_app(c_se, vm);
            let out = a.mk_app(c_mw, enc);
            let c1 = a.mk_app(c_dv, out);
            let aw = a.mk_app(c_daw, out);
            let c2 = a.mk_eq_typed(tm, aw, vm);
            let body = mk_c_and(a, c1, c2);
            mk_lam(a, 10, tm, body)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, h, pred, all_bits);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    h.seats_migrate_ref_to_bitset_16 = admit_migrate_16(
        core,
        &h,
        C_ENCODE_REF_WORD,
        C_MIGRATE_REF_TO_BITSET_WORD,
        C_ENCODE_BITSET_WORD,
        C_ABS_BITSET_WORD,
        C_IS_VALID_REP_BITSET,
        h.is_valid_rep_bitset_unfold,
    )?;
    h.seats_migrate_bitset_to_ref_16 = admit_migrate_16(
        core,
        &h,
        C_ENCODE_BITSET_WORD,
        C_MIGRATE_BITSET_TO_REF_WORD,
        C_ENCODE_REF_WORD,
        C_ABS_REF_WORD,
        C_IS_VALID_REP_REF,
        h.is_valid_rep_ref_unfold,
    )?;

    // Shared prover for Lean #18 (`seats_migrate_preserves_abs`) & Lean #21 (`seats_migrate_back_preserves_abs`)
    let admit_mig_preserves_abs = |core: &mut Core, h: &SeatsHashes, fwd: bool| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let (t_src, t_dst, c_src_enc, c_src_abs, c_src_rep, c_mig_w, c_mig, mig_unf_h, c_dst_abs, c_dst_aw, c_dst_val, c_dst_abs_rep, c_dst_rep_rep, mig16_h) =
            if fwd {
                (
                    ty_rep_ref(&mut a),
                    ty_rep_bitset(&mut a),
                    C_ENCODE_REF_WORD,
                    C_ABS_REF,
                    C_REP_REP_REF,
                    C_MIGRATE_REF_TO_BITSET_WORD,
                    C_MIGRATE_REF_TO_BITSET,
                    h.migrate_ref_to_bitset_unfold,
                    C_ABS_BITSET,
                    C_ABS_BITSET_WORD,
                    C_IS_VALID_REP_BITSET,
                    C_ABS_REP_BITSET,
                    C_REP_REP_BITSET,
                    h.seats_migrate_ref_to_bitset_16,
                )
            } else {
                (
                    ty_rep_bitset(&mut a),
                    ty_rep_ref(&mut a),
                    C_ENCODE_BITSET_WORD,
                    C_ABS_BITSET,
                    C_REP_REP_BITSET,
                    C_MIGRATE_BITSET_TO_REF_WORD,
                    C_MIGRATE_BITSET_TO_REF,
                    h.migrate_bitset_to_ref_unfold,
                    C_ABS_REF,
                    C_ABS_REF_WORD,
                    C_IS_VALID_REP_REF,
                    C_ABS_REP_REF,
                    C_REP_REP_REF,
                    h.seats_migrate_bitset_to_ref_16,
                )
            };
        let c_se = a.mk_const0(c_src_enc);
        let c_sa = a.mk_const0(c_src_abs);
        let c_sr = a.mk_const0(c_src_rep);
        let c_mw = a.mk_const0(c_mig_w);
        let c_m = a.mk_const0(c_mig);
        let c_da = a.mk_const0(c_dst_abs);
        let c_daw = a.mk_const0(c_dst_aw);
        let c_dv = a.mk_const0(c_dst_val);
        let c_dar = a.mk_const0(c_dst_abs_rep);
        let c_drr = a.mk_const0(c_dst_rep_rep);

        let mig16_s = {
            let vm = a.mk_fvar(0, tm);
            let enc = a.mk_app(c_se, vm);
            let out = a.mk_app(c_mw, enc);
            let c1 = a.mk_app(c_dv, out);
            let aw = a.mk_app(c_daw, out);
            let c2 = a.mk_eq_typed(tm, aw, vm);
            let body = mk_c_and(&mut a, c1, c2);
            mk_c_forall(&mut a, 0, tm, body)
        };
        let mig_unf_s = {
            let vx = a.mk_fvar(0, t_src);
            let lhs = a.mk_app(c_m, vx);
            let rx = a.mk_app(c_sr, vx);
            let out = a.mk_app(c_mw, rx);
            let rhs = a.mk_app(c_dar, out);
            a.mk_eq_typed(t_dst, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let vx = tp.arena_mut().mk_fvar(5, t_src);
        let sax = tp.arena_mut().mk_app(c_sa, vx);
        let rx = tp.arena_mut().mk_app(c_sr, vx);
        let out_rx = tp.arena_mut().mk_app(c_mw, rx);
        let mx = tp.arena_mut().mk_app(c_m, vx);

        let rx_eq_enc = if fwd {
            rep_ref_eq_encode_step(&mut tp, h, vx)
        } else {
            rep_bitset_eq_encode_step(&mut tp, h, vx)
        };
        let enc_eq_rx = tp.sym(rx_eq_enc);
        let out_eq = tp.app_eq(c_mw, enc_eq_rx);

        let m16_r = tp.ref_thm_concl(mig16_h, mig16_s);
        let m16 = tp.forall_elim(&l, m16_r, sax);
        let val_enc = tp.conj_l(&l, m16);
        let aw_enc = tp.conj_r(&l, m16);
        let eq_dv = tp.app_eq(c_dv, out_eq);
        let val_rx = tp.eq_mp(eq_dv, val_enc);

        let ra_out = if fwd {
            rep_rep_bitset_abs_from_valid(&mut tp, h, out_rx, val_rx)
        } else {
            rep_rep_ref_abs_from_valid(&mut tp, h, out_rx, val_rx)
        };

        let mu_r = tp.ref_thm_concl(mig_unf_h, mig_unf_s);
        let mu = tp.inst_term(mu_r, vec![(0, t_src, vx)]);
        let da_u = if fwd {
            abs_bitset_unfold_step(&mut tp, h, mx)
        } else {
            abs_ref_unfold_step(&mut tp, h, mx)
        };
        let drr_mu = tp.app_eq(c_drr, mu);
        let rep_m_eq = tp.trans(drr_mu, ra_out);
        let daw_eq1 = tp.app_eq(c_daw, rep_m_eq);
        let out_eq_s = tp.sym(out_eq);
        let daw_eq2 = tp.app_eq(c_daw, out_eq_s);
        let eq_fin = tp.trans_chain(&[da_u, daw_eq1, daw_eq2, aw_enc]);
        let _ = tp.forall_intro(&l, 5, t_src, eq_fin);
        let _ = c_da;
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    // Lean #18 & #21
    h.seats_migrate_preserves_abs = admit_mig_preserves_abs(core, &h, true)?;
    h.seats_migrate_back_preserves_abs = admit_mig_preserves_abs(core, &h, false)?;

    // Lean #19: `seats_live_migration_refines`
    h.seats_live_migration_refines = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let r_init = a.mk_const0(C_SEATS_REF_INIT);
        let r_step = a.mk_const0(C_SEATS_REF_STEP);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_mig = a.mk_const0(C_MIGRATE_REF_TO_BITSET);
        let fs1_s = mk_forward_sim(&mut a, tm, trr, tev, tobs, s_init, s_step, r_init, r_step, c_ar);
        let fs2_s = mk_forward_sim(&mut a, tm, trb, tev, tobs, s_init, s_step, b_init, b_step, c_ab);
        let mig_s = {
            let vr = a.mk_fvar(0, trr);
            let mr = a.mk_app(c_mig, vr);
            let abm = a.mk_app(c_ab, mr);
            let ar = a.mk_app(c_ar, vr);
            let eq = a.mk_eq_typed(tm, abm, ar);
            mk_c_forall(&mut a, 0, trr, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let sim1 = tp.ref_thm_concl(h.seats_ref_forward_sim, fs1_s);
        let sim2 = tp.ref_thm_concl(h.seats_bitset_forward_sim, fs2_s);
        let mig_th = tp.ref_thm_concl(h.seats_migrate_preserves_abs, mig_s);
        let _ = live_migration_trace_refines_step(
            &mut tp, &h.sim, tm, trr, trb, tev, tobs, s_init, s_step, r_init, r_step, b_init,
            b_step, c_ar, c_ab, c_mig, sim1, sim2, mig_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Lean #22: `seats_live_migration_back_refines`
    h.seats_live_migration_back_refines = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let r_init = a.mk_const0(C_SEATS_REF_INIT);
        let r_step = a.mk_const0(C_SEATS_REF_STEP);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_mig = a.mk_const0(C_MIGRATE_BITSET_TO_REF);
        let fs1_s = mk_forward_sim(&mut a, tm, trb, tev, tobs, s_init, s_step, b_init, b_step, c_ab);
        let fs2_s = mk_forward_sim(&mut a, tm, trr, tev, tobs, s_init, s_step, r_init, r_step, c_ar);
        let mig_s = {
            let vb = a.mk_fvar(0, trb);
            let mb = a.mk_app(c_mig, vb);
            let arm = a.mk_app(c_ar, mb);
            let ab = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, arm, ab);
            mk_c_forall(&mut a, 0, trb, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let sim1 = tp.ref_thm_concl(h.seats_bitset_forward_sim, fs1_s);
        let sim2 = tp.ref_thm_concl(h.seats_ref_forward_sim, fs2_s);
        let mig_th = tp.ref_thm_concl(h.seats_migrate_back_preserves_abs, mig_s);
        let _ = live_migration_trace_refines_step(
            &mut tp, &h.sim, tm, trb, trr, tev, tobs, s_init, s_step, b_init, b_step, r_init,
            r_step, c_ab, c_ar, c_mig, sim1, sim2, mig_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Roundtrip migration identities: `mig_back (mig r) = r` and `mig (mig_back b) = b`
    h.seats_migrate_roundtrip_ref = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_mf = a.mk_const0(C_MIGRATE_REF_TO_BITSET);
        let c_mb = a.mk_const0(C_MIGRATE_BITSET_TO_REF);
        let mf_s = {
            let vr = a.mk_fvar(0, trr);
            let mvr = a.mk_app(c_mf, vr);
            let lhs = a.mk_app(c_ab, mvr);
            let rhs = a.mk_app(c_ar, vr);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trr, eq)
        };
        let mb_s = {
            let vb = a.mk_fvar(0, trb);
            let mvb = a.mk_app(c_mb, vb);
            let lhs = a.mk_app(c_ar, mvb);
            let rhs = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trb, eq)
        };
        let inj_s = {
            let r1 = a.mk_fvar(0, trr);
            let r2 = a.mk_fvar(1, trr);
            let a1 = a.mk_app(c_ar, r1);
            let a2 = a.mk_app(c_ar, r2);
            let h_eq = a.mk_eq_typed(tm, a1, a2);
            let g_eq = a.mk_eq_typed(trr, r1, r2);
            let imp = mk_c_imp(&mut a, h_eq, g_eq);
            mk_forall_many(&mut a, &[(0, trr), (1, trr)], imp)
        };
        let mut tp = TheoryProof::new(&mut a);
        let vr = tp.arena_mut().mk_fvar(5, trr);
        let mf_vr = tp.arena_mut().mk_app(c_mf, vr);
        let mb_mf_vr = tp.arena_mut().mk_app(c_mb, mf_vr);
        let mb_r = tp.ref_thm_concl(h.seats_migrate_back_preserves_abs, mb_s);
        let e1 = tp.forall_elim(&l, mb_r, mf_vr);
        let mf_r = tp.ref_thm_concl(h.seats_migrate_preserves_abs, mf_s);
        let e2 = tp.forall_elim(&l, mf_r, vr);
        let abs_eq = tp.trans(e1, e2);
        let inj_r = tp.ref_thm_concl(h.abs_ref_inj, inj_s);
        let inj = tp.forall_elim_many(&l, inj_r, &[mb_mf_vr, vr]);
        let rt = tp.mp(&l, inj, abs_eq);
        let _ = tp.forall_intro(&l, 5, trr, rt);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_migrate_roundtrip_bitset = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_mf = a.mk_const0(C_MIGRATE_REF_TO_BITSET);
        let c_mb = a.mk_const0(C_MIGRATE_BITSET_TO_REF);
        let mf_s = {
            let vr = a.mk_fvar(0, trr);
            let mvr = a.mk_app(c_mf, vr);
            let lhs = a.mk_app(c_ab, mvr);
            let rhs = a.mk_app(c_ar, vr);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trr, eq)
        };
        let mb_s = {
            let vb = a.mk_fvar(0, trb);
            let mvb = a.mk_app(c_mb, vb);
            let lhs = a.mk_app(c_ar, mvb);
            let rhs = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trb, eq)
        };
        let inj_s = {
            let b1 = a.mk_fvar(0, trb);
            let b2 = a.mk_fvar(1, trb);
            let a1 = a.mk_app(c_ab, b1);
            let a2 = a.mk_app(c_ab, b2);
            let h_eq = a.mk_eq_typed(tm, a1, a2);
            let g_eq = a.mk_eq_typed(trb, b1, b2);
            let imp = mk_c_imp(&mut a, h_eq, g_eq);
            mk_forall_many(&mut a, &[(0, trb), (1, trb)], imp)
        };
        let mut tp = TheoryProof::new(&mut a);
        let vb = tp.arena_mut().mk_fvar(5, trb);
        let mb_vb = tp.arena_mut().mk_app(c_mb, vb);
        let mf_mb_vb = tp.arena_mut().mk_app(c_mf, mb_vb);
        let mf_r = tp.ref_thm_concl(h.seats_migrate_preserves_abs, mf_s);
        let e1 = tp.forall_elim(&l, mf_r, mb_vb);
        let mb_r = tp.ref_thm_concl(h.seats_migrate_back_preserves_abs, mb_s);
        let e2 = tp.forall_elim(&l, mb_r, vb);
        let abs_eq = tp.trans(e1, e2);
        let inj_r = tp.ref_thm_concl(h.abs_bitset_inj, inj_s);
        let inj = tp.forall_elim_many(&l, inj_r, &[mf_mb_vb, vb]);
        let rt = tp.mp(&l, inj, abs_eq);
        let _ = tp.forall_intro(&l, 5, trb, rt);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Mid-trace deterministic observation equality for live migration (both directions)
    h.seats_live_migration_obs_eq = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let r_init = a.mk_const0(C_SEATS_REF_INIT);
        let r_step = a.mk_const0(C_SEATS_REF_STEP);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_mig = a.mk_const0(C_MIGRATE_REF_TO_BITSET);
        let c_rel = a.mk_const0(C_SEATS_SIM_REL);

        let rfs_s = mk_rel_forward_sim(&mut a, trr, trb, tev, tobs, r_init, r_step, b_init, b_step, c_rel);
        let mig_s = {
            let vr = a.mk_fvar(0, trr);
            let mr = a.mk_app(c_mig, vr);
            let abm = a.mk_app(c_ab, mr);
            let ar = a.mk_app(c_ar, vr);
            let eq = a.mk_eq_typed(tm, abm, ar);
            mk_c_forall(&mut a, 0, trr, eq)
        };
        let rel_unf_s = {
            let vr = a.mk_fvar(0, trr);
            let vb = a.mk_fvar(1, trb);
            let lhs = mk_app2(&mut a, c_rel, vr, vb);
            let ar = a.mk_app(c_ar, vr);
            let ab = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, ar, ab);
            a.mk_eq_typed(b, lhs, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let rfs = tp.ref_thm_concl(h.seats_ref_bitset_rel_sim, rfs_s);
        let rfs_u = rel_forward_sim_unfold_step(&mut tp, &h.sim, trr, trb, tev, tobs, r_init, r_step, b_init, b_step, c_rel);
        let rfs_b = tp.eq_mp(rfs_u, rfs);
        let h_step = tp.conj_r(&l, rfs_b);

        let vr = tp.arena_mut().mk_fvar(13, trr);
        let mr = tp.arena_mut().mk_app(c_mig, vr);
        let mig_ref = tp.ref_thm_concl(h.seats_migrate_preserves_abs, mig_s);
        let mig_r = tp.forall_elim(&l, mig_ref, vr);
        let mig_r_s = tp.sym(mig_r);
        let ru_r = tp.ref_thm_concl(h.seats_sim_rel_unfold, rel_unf_s);
        let ru = tp.inst_term(ru_r, vec![(0, trr, vr), (1, trb, mr)]);
        let h_mig_body = tp.eq_mp_rev(ru, mig_r_s);
        let h_mig = tp.forall_intro(&l, 13, trr, h_mig_body);

        let _ = det_live_migration_obs_eq_step(
            &mut tp, &h.sim, trr, trb, tev, tobs, r_init, r_step, b_step, c_mig, c_rel, h_step, h_mig,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_live_migration_back_obs_eq = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let r_init = a.mk_const0(C_SEATS_REF_INIT);
        let r_step = a.mk_const0(C_SEATS_REF_STEP);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_mig_back = a.mk_const0(C_MIGRATE_BITSET_TO_REF);
        let c_rel = a.mk_const0(C_SEATS_SIM_REL);
        let c_rel_rev = a.mk_const0(C_SEATS_SIM_REL_REV);

        let rfs_s = mk_rel_forward_sim(&mut a, trr, trb, tev, tobs, r_init, r_step, b_init, b_step, c_rel);
        let rel_unf_s = {
            let vr = a.mk_fvar(0, trr);
            let vb = a.mk_fvar(1, trb);
            let lhs = mk_app2(&mut a, c_rel, vr, vb);
            let ar = a.mk_app(c_ar, vr);
            let ab = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, ar, ab);
            a.mk_eq_typed(b, lhs, eq)
        };
        let rel_rev_unf_s = {
            let vb = a.mk_fvar(0, trb);
            let vr = a.mk_fvar(1, trr);
            let lhs = mk_app2(&mut a, c_rel_rev, vb, vr);
            let ab = a.mk_app(c_ab, vb);
            let ar = a.mk_app(c_ar, vr);
            let eq = a.mk_eq_typed(tm, ab, ar);
            a.mk_eq_typed(b, lhs, eq)
        };
        let mig_b_s = {
            let vb = a.mk_fvar(0, trb);
            let mb = a.mk_app(c_mig_back, vb);
            let arm = a.mk_app(c_ar, mb);
            let ab = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, arm, ab);
            mk_c_forall(&mut a, 0, trb, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let rfs = tp.ref_thm_concl(h.seats_ref_bitset_rel_sim, rfs_s);
        let rfs_u = rel_forward_sim_unfold_step(&mut tp, &h.sim, trr, trb, tev, tobs, r_init, r_step, b_init, b_step, c_rel);
        let rfs_b = tp.eq_mp(rfs_u, rfs);
        let h_step_fwd = tp.conj_r(&l, rfs_b);
        let ru_r = tp.ref_thm_concl(h.seats_sim_rel_unfold, rel_unf_s);
        let rur_r = tp.ref_thm_concl(h.seats_sim_rel_rev_unfold, rel_rev_unf_s);

        // Derive reversed step preservation for `SEATS_SIM_REL_REV`
        let vb = tp.arena_mut().mk_fvar(10, trb);
        let vr = tp.arena_mut().mk_fvar(11, trr);
        let vev = tp.arena_mut().mk_fvar(12, tev);
        let hyp = mk_app2(tp.arena_mut(), c_rel_rev, vb, vr);
        let a_h = tp.assume(hyp);
        let rur_br = tp.inst_term(rur_r, vec![(0, trb, vb), (1, trr, vr)]);
        let ab_eq_ar = tp.eq_mp(rur_br, a_h);
        let ar_eq_ab = tp.sym(ab_eq_ar);
        let ru_rb = tp.inst_term(ru_r, vec![(0, trr, vr), (1, trb, vb)]);
        let rel_rb = tp.eq_mp_rev(ru_rb, ar_eq_ab);
        let fwd_imp = tp.forall_elim_many(&l, h_step_fwd, &[vr, vb, vev]);
        let fwd_res = tp.mp(&l, fwd_imp, rel_rb);
        let rel_nr_nb = tp.conj_l(&l, fwd_res);
        let obs_r_eq_b = tp.conj_r(&l, fwd_res);

        let sr = mk_app2(tp.arena_mut(), r_step, vr, vev);
        let nr = mk_fst(tp.arena_mut(), trr, tobs, sr);
        let sb = mk_app2(tp.arena_mut(), b_step, vb, vev);
        let nb = mk_fst(tp.arena_mut(), trb, tobs, sb);
        let ru_n = tp.inst_term(ru_r, vec![(0, trr, nr), (1, trb, nb)]);
        let anr_eq_anb = tp.eq_mp(ru_n, rel_nr_nb);
        let anb_eq_anr = tp.sym(anr_eq_anb);
        let rur_n = tp.inst_term(rur_r, vec![(0, trb, nb), (1, trr, nr)]);
        let rel_rev_n = tp.eq_mp_rev(rur_n, anb_eq_anr);
        let obs_b_eq_r = tp.sym(obs_r_eq_b);
        let post = tp.conj(&l, rel_rev_n, obs_b_eq_r);
        let imp = tp.disch(&l, hyp, post);
        let h_step_rev = tp.forall_intro_many(&l, &[(10, trb), (11, trr), (12, tev)], imp);

        // `∀b. SEATS_SIM_REL_REV b (MIGRATE_BITSET_TO_REF b)`
        let kb = tp.arena_mut().mk_fvar(13, trb);
        let mb = tp.arena_mut().mk_app(c_mig_back, kb);
        let mig_b_ref = tp.ref_thm_concl(h.seats_migrate_back_preserves_abs, mig_b_s);
        let mig_b = tp.forall_elim(&l, mig_b_ref, kb);
        let mig_b_s = tp.sym(mig_b);
        let rur_m = tp.inst_term(rur_r, vec![(0, trb, kb), (1, trr, mb)]);
        let h_mig_body = tp.eq_mp_rev(rur_m, mig_b_s);
        let h_mig_rev = tp.forall_intro(&l, 13, trb, h_mig_body);

        let _ = det_live_migration_obs_eq_step(
            &mut tp, &h.sim, trb, trr, tev, tobs, b_init, b_step, r_step, c_mig_back, c_rel_rev,
            h_step_rev, h_mig_rev,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- Phase F: Narrow DetWasm Byte-Encoding Bridge & Exact Module Theorems (Lean #23–#24 + Bonus) ----
    h.ref_mask_bytes_def = admit_or_reuse_def_const(core, C_REF_MASK_BYTES, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let bytes = a.ty_bytes();
        let vm = a.mk_fvar(0, tm);
        let body = mk_mask_cond_tree(a, bytes, vm, |a, m| {
            a.intern_bytes(&encode_ref_u32(m).to_le_bytes())
        });
        mk_lam(a, 0, tm, body)
    })?;
    h.ref_mask_bytes_unfold = admit_unfold_eq(
        core,
        C_REF_MASK_BYTES,
        0,
        h.ref_mask_bytes_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let bytes = a.ty_bytes();
            let vm = a.mk_fvar(0, tm);
            let body = mk_mask_cond_tree(a, bytes, vm, |a, m| {
                a.intern_bytes(&encode_ref_u32(m).to_le_bytes())
            });
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.bitset_mask_bytes_def = admit_or_reuse_def_const(core, C_BITSET_MASK_BYTES, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let bytes = a.ty_bytes();
        let vm = a.mk_fvar(0, tm);
        let body = mk_mask_cond_tree(a, bytes, vm, |a, m| {
            a.intern_bytes(&encode_bitset_u32(m).to_le_bytes())
        });
        mk_lam(a, 0, tm, body)
    })?;
    h.bitset_mask_bytes_unfold = admit_unfold_eq(
        core,
        C_BITSET_MASK_BYTES,
        0,
        h.bitset_mask_bytes_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let bytes = a.ty_bytes();
            let vm = a.mk_fvar(0, tm);
            let body = mk_mask_cond_tree(a, bytes, vm, |a, m| {
                a.intern_bytes(&encode_bitset_u32(m).to_le_bytes())
            });
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.ref_mask_outcome_def = admit_or_reuse_def_const(core, C_REF_MASK_OUTCOME, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let out = a.ty_outcome();
        let vm = a.mk_fvar(0, tm);
        let body = mk_mask_cond_tree(a, out, vm, |a, m| {
            a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(
                encode_ref_u32(m),
            )))))
        });
        mk_lam(a, 0, tm, body)
    })?;
    h.ref_mask_outcome_unfold = admit_unfold_eq(
        core,
        C_REF_MASK_OUTCOME,
        0,
        h.ref_mask_outcome_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let out = a.ty_outcome();
            let vm = a.mk_fvar(0, tm);
            let body = mk_mask_cond_tree(a, out, vm, |a, m| {
                a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(
                    encode_ref_u32(m),
                )))))
            });
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.bitset_mask_outcome_def = admit_or_reuse_def_const(core, C_BITSET_MASK_OUTCOME, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let out = a.ty_outcome();
        let vm = a.mk_fvar(0, tm);
        let body = mk_mask_cond_tree(a, out, vm, |a, m| {
            a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(
                encode_bitset_u32(m),
            )))))
        });
        mk_lam(a, 0, tm, body)
    })?;
    h.bitset_mask_outcome_unfold = admit_unfold_eq(
        core,
        C_BITSET_MASK_OUTCOME,
        0,
        h.bitset_mask_outcome_def,
        |a| vec![ty_seat_mask(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let out = a.ty_outcome();
            let vm = a.mk_fvar(0, tm);
            let body = mk_mask_cond_tree(a, out, vm, |a, m| {
                a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(
                    encode_bitset_u32(m),
                )))))
            });
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.pack_bitset_input_def = admit_or_reuse_def_const(core, C_PACK_BITSET_INPUT, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let tev = ty_seats_event(a);
        let vm = a.mk_fvar(0, tm);
        let vev = a.mk_fvar(1, tev);
        let body = mk_pack_input_body(a, vm, vev, encode_bitset_u32);
        mk_lam_many(a, &[(0, tm), (1, tev)], body)
    })?;
    h.pack_bitset_input_unfold = admit_unfold_eq(
        core,
        C_PACK_BITSET_INPUT,
        0,
        h.pack_bitset_input_def,
        |a| vec![ty_seat_mask(a), ty_seats_event(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let tev = ty_seats_event(a);
            let vm = a.mk_fvar(0, tm);
            let vev = a.mk_fvar(1, tev);
            let body = mk_pack_input_body(a, vm, vev, encode_bitset_u32);
            mk_lam_many(a, &[(0, tm), (1, tev)], body)
        },
    )?;

    h.pack_bitset_output_def = admit_or_reuse_def_const(core, C_PACK_BITSET_OUTPUT, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let tobs = ty_seats_obs(a);
        let vn = a.mk_fvar(0, tm);
        let vo = a.mk_fvar(1, tobs);
        let body = mk_pack_output_body(a, vn, vo, encode_bitset_u32);
        mk_lam_many(a, &[(0, tm), (1, tobs)], body)
    })?;
    h.pack_bitset_output_unfold = admit_unfold_eq(
        core,
        C_PACK_BITSET_OUTPUT,
        0,
        h.pack_bitset_output_def,
        |a| vec![ty_seat_mask(a), ty_seats_obs(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let tobs = ty_seats_obs(a);
            let vn = a.mk_fvar(0, tm);
            let vo = a.mk_fvar(1, tobs);
            let body = mk_pack_output_body(a, vn, vo, encode_bitset_u32);
            mk_lam_many(a, &[(0, tm), (1, tobs)], body)
        },
    )?;

    h.pack_ref_input_def = admit_or_reuse_def_const(core, C_PACK_REF_INPUT, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let tev = ty_seats_event(a);
        let vm = a.mk_fvar(0, tm);
        let vev = a.mk_fvar(1, tev);
        let body = mk_pack_input_body(a, vm, vev, encode_ref_u32);
        mk_lam_many(a, &[(0, tm), (1, tev)], body)
    })?;
    h.pack_ref_input_unfold = admit_unfold_eq(
        core,
        C_PACK_REF_INPUT,
        0,
        h.pack_ref_input_def,
        |a| vec![ty_seat_mask(a), ty_seats_event(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let tev = ty_seats_event(a);
            let vm = a.mk_fvar(0, tm);
            let vev = a.mk_fvar(1, tev);
            let body = mk_pack_input_body(a, vm, vev, encode_ref_u32);
            mk_lam_many(a, &[(0, tm), (1, tev)], body)
        },
    )?;

    h.pack_ref_output_def = admit_or_reuse_def_const(core, C_PACK_REF_OUTPUT, 0, register_seats_sigs, |a| {
        let tm = ty_seat_mask(a);
        let tobs = ty_seats_obs(a);
        let vn = a.mk_fvar(0, tm);
        let vo = a.mk_fvar(1, tobs);
        let body = mk_pack_output_body(a, vn, vo, encode_ref_u32);
        mk_lam_many(a, &[(0, tm), (1, tobs)], body)
    })?;
    h.pack_ref_output_unfold = admit_unfold_eq(
        core,
        C_PACK_REF_OUTPUT,
        0,
        h.pack_ref_output_def,
        |a| vec![ty_seat_mask(a), ty_seats_obs(a)],
        register_seats_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let tobs = ty_seats_obs(a);
            let vn = a.mk_fvar(0, tm);
            let vo = a.mk_fvar(1, tobs);
            let body = mk_pack_output_body(a, vn, vo, encode_ref_u32);
            mk_lam_many(a, &[(0, tm), (1, tobs)], body)
        },
    )?;

    h.ref_wasm_hash = core.put_wasm(&seats_ref_narrow_wasm())?;
    h.bitset_wasm_hash = core.put_wasm(&seats_bitset_narrow_wasm())?;
    h.migrate_fwd_wasm_hash = core.put_wasm(&seats_migrate_ref_to_bitset_narrow_wasm())?;
    h.migrate_back_wasm_hash = core.put_wasm(&seats_migrate_bitset_to_ref_narrow_wasm())?;

    // Lean #23: `seatsMigrateNarrowMod_exact_16` + bonus `seats_migrate_back_narrow_mod_exact_16`
    h.seats_migrate_narrow_mod_exact_16 =
        prove_narrow_migrate_exact_16(core, &h, h.migrate_fwd_wasm_hash, true, SEATS_MIGRATE_FUEL)?;
    h.seats_migrate_back_narrow_mod_exact_16 =
        prove_narrow_migrate_exact_16(core, &h, h.migrate_back_wasm_hash, false, SEATS_MIGRATE_FUEL)?;

    // Lean #24: `seatsBitsetNarrowMod_exact_128` + bonus `seats_ref_narrow_mod_exact_128`
    h.seats_bitset_narrow_mod_exact_128 =
        prove_narrow_step_exact_128(core, &h, h.bitset_wasm_hash, false, SEATS_BITSET_FUEL)?;
    h.seats_ref_narrow_mod_exact_128 =
        prove_narrow_step_exact_128(core, &h, h.ref_wasm_hash, true, SEATS_REF_FUEL)?;

    // ---- Phase G: Negative Counterexample Definitions & Theorems (Lean #25–#28) ----
    h.buggy_double_book_step_word_def =
        admit_or_reuse_def_const(core, C_BUGGY_DOUBLE_BOOK_STEP_WORD, 0, register_seats_sigs, |a| {
            let w16 = ty_word16(a);
            let tev = ty_seats_event(a);
            let vw = a.mk_fvar(0, w16);
            let vev = a.mk_fvar(1, tev);
            let body = mk_seats_bitset_step_word_body(a, vw, vev, true);
            mk_lam_many(a, &[(0, w16), (1, tev)], body)
        })?;
    h.buggy_double_book_step_word_unfold = admit_unfold_eq(
        core,
        C_BUGGY_DOUBLE_BOOK_STEP_WORD,
        0,
        h.buggy_double_book_step_word_def,
        |a| vec![ty_word16(a), ty_seats_event(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let tev = ty_seats_event(a);
            let vw = a.mk_fvar(0, w16);
            let vev = a.mk_fvar(1, tev);
            let body = mk_seats_bitset_step_word_body(a, vw, vev, true);
            mk_lam_many(a, &[(0, w16), (1, tev)], body)
        },
    )?;

    let mk_buggy_db_step_rhs = |a: &mut HolArena| {
        let trb = ty_rep_bitset(a);
        let tev = ty_seats_event(a);
        let w16 = ty_word16(a);
        let tobs = ty_seats_obs(a);
        let vb = a.mk_fvar(0, trb);
        let vev = a.mk_fvar(1, tev);
        let c_sw = a.mk_const0(C_BUGGY_DOUBLE_BOOK_STEP_WORD);
        let rw = mk_rep_rep_bitset(a, vb);
        let res = mk_app2(a, c_sw, rw, vev);
        let nw = mk_fst(a, w16, tobs, res);
        let obs = mk_snd(a, w16, tobs, res);
        let nb = mk_abs_rep_bitset(a, nw);
        let body = mk_pair(a, trb, tobs, nb, obs);
        mk_lam_many(a, &[(0, trb), (1, tev)], body)
    };
    h.buggy_double_book_step_def =
        admit_or_reuse_def_const(core, C_BUGGY_DOUBLE_BOOK_STEP, 0, register_seats_sigs, mk_buggy_db_step_rhs)?;
    h.buggy_double_book_step_unfold = admit_unfold_eq(
        core,
        C_BUGGY_DOUBLE_BOOK_STEP,
        0,
        h.buggy_double_book_step_def,
        |a| vec![ty_rep_bitset(a), ty_seats_event(a)],
        register_seats_sigs,
        mk_buggy_db_step_rhs,
    )?;

    h.buggy_migrate_word_def =
        admit_or_reuse_def_const(core, C_BUGGY_MIGRATE_WORD, 0, register_seats_sigs, |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let body = mk_migrate_ref_to_bitset_word_body(a, vw, true);
            mk_lam(a, 0, w16, body)
        })?;
    h.buggy_migrate_word_unfold = admit_unfold_eq(
        core,
        C_BUGGY_MIGRATE_WORD,
        0,
        h.buggy_migrate_word_def,
        |a| vec![ty_word16(a)],
        register_seats_sigs,
        |a| {
            let w16 = ty_word16(a);
            let vw = a.mk_fvar(0, w16);
            let body = mk_migrate_ref_to_bitset_word_body(a, vw, true);
            mk_lam(a, 0, w16, body)
        },
    )?;

    let mk_buggy_mig_rhs = |a: &mut HolArena| {
        let trr = ty_rep_ref(a);
        let vr = a.mk_fvar(0, trr);
        let c_mw = a.mk_const0(C_BUGGY_MIGRATE_WORD);
        let rw = mk_rep_rep_ref(a, vr);
        let out = a.mk_app(c_mw, rw);
        let body = mk_abs_rep_bitset(a, out);
        mk_lam(a, 0, trr, body)
    };
    h.buggy_migrate_def =
        admit_or_reuse_def_const(core, C_BUGGY_MIGRATE, 0, register_seats_sigs, mk_buggy_mig_rhs)?;
    h.buggy_migrate_unfold = admit_unfold_eq(
        core,
        C_BUGGY_MIGRATE,
        0,
        h.buggy_migrate_def,
        |a| vec![ty_rep_ref(a)],
        register_seats_sigs,
        mk_buggy_mig_rhs,
    )?;

    // Helper: refute `ALLOWED_TRACE seatsSpec [Reserve seat, Reserve seat] [(BOOKED, free), (BOOKED, free)]`
    let refute_double_booked_trace = |tp: &mut TheoryProof<'_>,
                                      red: &mut SeatsReducer<'_>,
                                      h: &SeatsHashes,
                                      seat_idx: u8,
                                      m_after: u8,
                                      m_free: u8,
                                      th_allowed: Step|
     -> Step {
        let tm = ty_seat_mask(tp.arena_mut());
        let tev = ty_seats_event(tp.arena_mut());
        let trep = ty_seats_reply(tp.arena_mut());
        let tobs = ty_seats_obs(tp.arena_mut());
        let tres = ty_pair(tp.arena_mut(), tm, tobs);
        let s_init = tp.arena_mut().mk_const0(C_SEATS_SPEC_INIT);
        let s_step = tp.arena_mut().mk_const0(C_SEATS_SPEC_STEP_REL);
        let c_spec = tp.arena_mut().mk_const0(C_SEATS_SPEC_STEP);
        let r_booked = tp.arena_mut().mk_const0(C_REPLY_BOOKED);
        let r_busy = tp.arena_mut().mk_const0(C_REPLY_BUSY);

        let ev = mk_event_lit(tp.arena_mut(), false, seat_idx);
        let nil_e = mk_nil(tp.arena_mut(), tev);
        let tr1 = mk_cons(tp.arena_mut(), tev, ev, nil_e);
        let tr2 = mk_cons(tp.arena_mut(), tev, ev, tr1);

        let mf = mk_mask_lit(tp.arena_mut(), m_free);
        let o_booked = mk_pair(tp.arena_mut(), trep, tm, r_booked, mf);
        let nil_o = mk_nil(tp.arena_mut(), tobs);
        let os1 = mk_cons(tp.arena_mut(), tobs, o_booked, nil_o);
        let os2 = mk_cons(tp.arena_mut(), tobs, o_booked, os1);

        let srel_unf_s = {
            let a = tp.arena_mut();
            let b = a.ty_bool();
            let v0 = a.mk_fvar(0, tm);
            let v1 = a.mk_fvar(1, tev);
            let v2 = a.mk_fvar(2, tm);
            let v3 = a.mk_fvar(3, tobs);
            let lhs = mk_app_many(a, s_step, &[v0, v1, v2, v3]);
            let sp = mk_app2(a, c_spec, v0, v1);
            let pr = mk_pair(a, tm, tobs, v2, v3);
            let rhs = a.mk_eq_typed(tres, sp, pr);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let sru_r = tp.ref_thm_concl(h.seats_spec_step_rel_unfold, srel_unf_s);

        let au = allowed_trace_unfold_step(tp, &h.sim, tm, tev, tobs, s_init, s_step, tr2, os2);
        let ex_end = tp.eq_mp(au, th_allowed);

        // Eliminate `∃s_end. SPEC_TRACE ... s_init [ev, ev] s_end [o_booked, o_booked]`
        let vs_end = tp.arena_mut().mk_fvar(40, tm);
        let h_tr0 = mk_spec_trace(tp.arena_mut(), tm, tev, tobs, s_step, s_init, tr2, vs_end, os2);
        let a_tr0 = tp.assume(h_tr0);
        let ex_s1 = spec_trace_cons_inv_step(tp, &h.sim, tm, tev, tobs, s_step, s_init, ev, tr1, vs_end, o_booked, os1, a_tr0);

        let vs1 = tp.arena_mut().mk_fvar(41, tm);
        let h_st1 = mk_app_many(tp.arena_mut(), s_step, &[s_init, ev, vs1, o_booked]);
        let h_tr1 = mk_spec_trace(tp.arena_mut(), tm, tev, tobs, s_step, vs1, tr1, vs_end, os1);
        let h_both1 = mk_c_and(tp.arena_mut(), h_st1, h_tr1);
        let a_both1 = tp.assume(h_both1);
        let step1_rel = tp.conj_l(&l, a_both1);
        let tr1_th = tp.conj_r(&l, a_both1);

        // Extract `vs1 = MASK(m_after)` from `step1_rel`
        let sru1 = tp.inst_term(sru_r, vec![(0, tm, s_init), (1, tev, ev), (2, tm, vs1), (3, tobs, o_booked)]);
        let eq1_raw = tp.eq_mp(sru1, step1_rel);
        let sp1_tm = mk_app2(tp.arena_mut(), c_spec, s_init, ev);
        let sp1_red = red.reduce(tp, sp1_tm); // = PAIR m_after o_booked
        let sp1_red_s = tp.sym(sp1_red);
        let peq1 = tp.trans(sp1_red_s, eq1_raw);
        let inj1 = tp.pair_inj_step(&l, tm, tobs, peq1);
        let eq_ma_vs1 = tp.conj_l(&l, inj1);
        let eq_vs1_ma = tp.sym(eq_ma_vs1);

        // Rewrite `vs1 -> m_after` in `tr1_th`
        let st_c = tp.arena_mut().mk_const(C_SPEC_TRACE, vec![tm, tev, tobs]);
        let st_ss = tp.arena_mut().mk_app(st_c, s_step);
        let r_tr1 = tp.refl(tr1);
        let r_end = tp.refl(vs_end);
        let r_os1 = tp.refl(os1);
        let tr1_rew = tp.app_many_eq(st_ss, &[eq_vs1_ma, r_tr1, r_end, r_os1]);
        let tr1_ma = tp.eq_mp(tr1_rew, tr1_th);

        let m_after_tm = mk_mask_lit(tp.arena_mut(), m_after);
        let ex_s2 = spec_trace_cons_inv_step(tp, &h.sim, tm, tev, tobs, s_step, m_after_tm, ev, nil_e, vs_end, o_booked, nil_o, tr1_ma);

        let vs2 = tp.arena_mut().mk_fvar(42, tm);
        let h_st2 = mk_app_many(tp.arena_mut(), s_step, &[m_after_tm, ev, vs2, o_booked]);
        let h_tr2 = mk_spec_trace(tp.arena_mut(), tm, tev, tobs, s_step, vs2, nil_e, vs_end, nil_o);
        let h_both2 = mk_c_and(tp.arena_mut(), h_st2, h_tr2);
        let a_both2 = tp.assume(h_both2);
        let step2_rel = tp.conj_l(&l, a_both2);

        let sru2 = tp.inst_term(sru_r, vec![(0, tm, m_after_tm), (1, tev, ev), (2, tm, vs2), (3, tobs, o_booked)]);
        let eq2_raw = tp.eq_mp(sru2, step2_rel);
        let sp2_tm = mk_app2(tp.arena_mut(), c_spec, m_after_tm, ev);
        let sp2_red = red.reduce(tp, sp2_tm); // = PAIR m_after (PAIR BUSY mf)
        let sp2_red_s = tp.sym(sp2_red);
        let peq2 = tp.trans(sp2_red_s, eq2_raw);
        let inj2 = tp.pair_inj_step(&l, tm, tobs, peq2);
        let obs_eq = tp.conj_r(&l, inj2);
        let inj_obs = tp.pair_inj_step(&l, trep, tm, obs_eq);
        let busy_eq_booked = tp.conj_l(&l, inj_obs);

        let neq_s = {
            let a = tp.arena_mut();
            let eq = a.mk_eq_typed(trep, r_busy, r_booked);
            mk_c_not(a, eq)
        };
        let neq_th = tp.ref_thm_concl(h.busy_neq_booked, neq_s);
        let fals2 = tp.not_elim(&l, neq_th, busy_eq_booked);
        let fals1 = tp.exists_elim(&l, ex_s2, 42, tm, fals2);
        let fals0 = tp.exists_elim(&l, ex_s1, 41, tm, fals1);
        tp.exists_elim(&l, ex_end, 40, tm, fals0)
    };

    // Helper: evaluate one concrete lifted step `i_step (ABS_REP w_in) ev = PAIR (ABS_REP w_out) obs_out`
    let eval_lifted_step = |tp: &mut TheoryProof<'_>,
                            red: &mut SeatsReducer<'_>,
                            h: &SeatsHashes,
                            is_ref: bool,
                            c_step_id: u32,
                            step_unf_h: Hash,
                            c_step_w_id: u32,
                            w_in_mask: u8,
                            ev_tm: TermId|
     -> (Step, TermId, TermId) {
        let (tr, c_enc_id, c_abs_rep_id, c_rep_rep_id) = if is_ref {
            (ty_rep_ref(tp.arena_mut()), C_ENCODE_REF_WORD, C_ABS_REP_REF, C_REP_REP_REF)
        } else {
            (ty_rep_bitset(tp.arena_mut()), C_ENCODE_BITSET_WORD, C_ABS_REP_BITSET, C_REP_REP_BITSET)
        };
        let tev = ty_seats_event(tp.arena_mut());
        let tobs = ty_seats_obs(tp.arena_mut());
        let w16 = ty_word16(tp.arena_mut());
        let tres = ty_pair(tp.arena_mut(), tr, tobs);

        let c_step = tp.arena_mut().mk_const0(c_step_id);
        let c_sw = tp.arena_mut().mk_const0(c_step_w_id);
        let c_enc = tp.arena_mut().mk_const0(c_enc_id);
        let c_abs_rep = tp.arena_mut().mk_const0(c_abs_rep_id);
        let c_rep_rep = tp.arena_mut().mk_const0(c_rep_rep_id);

        let step_unf_s = {
            let a = tp.arena_mut();
            let vr = a.mk_fvar(0, tr);
            let vev = a.mk_fvar(1, tev);
            let lhs = mk_app2(a, c_step, vr, vev);
            let rw = a.mk_app(c_rep_rep, vr);
            let res = mk_app2(a, c_sw, rw, vev);
            let nw = mk_fst(a, w16, tobs, res);
            let obs = mk_snd(a, w16, tobs, res);
            let nr = a.mk_app(c_abs_rep, nw);
            let rhs = mk_pair(a, tr, tobs, nr, obs);
            a.mk_eq_typed(tres, lhs, rhs)
        };

        let m_in = mk_mask_lit(tp.arena_mut(), w_in_mask);
        let w_in = tp.arena_mut().mk_app(c_enc, m_in);
        let r_in = tp.arena_mut().mk_app(c_abs_rep, w_in);
        let val_in = if is_ref {
            is_valid_rep_ref_encode_step(tp, h, m_in)
        } else {
            is_valid_rep_bitset_encode_step(tp, h, m_in)
        };
        let rep_eq_w = if is_ref {
            rep_rep_ref_abs_from_valid(tp, h, w_in, val_in)
        } else {
            rep_rep_bitset_abs_from_valid(tp, h, w_in, val_in)
        };

        let su_r = tp.ref_thm_concl(step_unf_h, step_unf_s);
        let su = tp.inst_term(su_r, vec![(0, tr, r_in), (1, tev, ev_tm)]);
        let r_ev = tp.refl(ev_tm);
        let sw_eq1 = tp.app2_eq(c_sw, rep_eq_w, r_ev);
        let sw_tm = mk_app2(tp.arena_mut(), c_sw, w_in, ev_tm);
        let sw_red = red.reduce(tp, sw_tm);
        let sw_tot = tp.trans(sw_eq1, sw_red);
        let (_, _, w_out_nf, obs_nf) = dest_pair_term(tp.arena(), eq_rhs(tp.arena(), sw_red)).expect("step_word pair");

        let fst_w_c = tp.arena_mut().mk_const(C_FST, vec![w16, tobs]);
        let snd_w_c = tp.arena_mut().mk_const(C_SND, vec![w16, tobs]);
        let f1 = tp.app_eq(fst_w_c, sw_tot);
        let f2 = tp.fst_pair_step(&l, w16, tobs, w_out_nf, obs_nf);
        let nw_eq = tp.trans(f1, f2);
        let s1 = tp.app_eq(snd_w_c, sw_tot);
        let s2 = tp.snd_pair_step(&l, w16, tobs, w_out_nf, obs_nf);
        let obs_eq = tp.trans(s1, s2);

        let nr_eq = tp.app_eq(c_abs_rep, nw_eq);
        let p_c = tp.arena_mut().mk_const(C_PAIR, vec![tr, tobs]);
        let pair_eq = tp.app2_eq(p_c, nr_eq, obs_eq);
        let full = tp.trans(su, pair_eq);
        let nr_tm = tp.arena_mut().mk_app(c_abs_rep, w_out_nf);
        (full, nr_tm, obs_nf)
    };

    // Lean #25: `buggy_double_booking_violates_trace_refinement`
    h.buggy_double_booking_violates_trace_refinement = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let w16 = ty_word16(&mut a);
        let lo = ty_list(&mut a, tobs);

        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let buggy_step = a.mk_const0(C_BUGGY_DOUBLE_BOOK_STEP);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_abs_rep = a.mk_const0(C_ABS_REP_BITSET);

        let ev0 = mk_event_lit(&mut a, false, 0);
        let nil_e = mk_nil(&mut a, tev);
        let tr1 = mk_cons(&mut a, tev, ev0, nil_e);
        let tr2 = mk_cons(&mut a, tev, ev0, tr1);

        let run_tm = mk_impl_run(&mut a, trb, tev, tobs, b_init, buggy_step, tr2);
        let obs_tm = mk_snd(&mut a, trb, lo, run_tm);
        let hyp = mk_allowed_trace(&mut a, tm, tev, tobs, s_init, s_step, tr2, obs_tm);

        let init_def_s = {
            let w0 = a.mk_app(c_enc, s_init);
            let ab0 = a.mk_app(c_abs_rep, w0);
            a.mk_eq_typed(trb, b_init, ab0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(&h);
        let a_hyp = tp.assume(hyp);

        // Compute `b_init = ABS_REP_BITSET (ENCODE_BITSET_WORD MASK_0)`
        let id_th = tp.ref_thm_concl(h.seats_bitset_init_def, init_def_s);
        let m0_eq = red.reduce(&mut tp, s_init);
        let enc_m0_eq = tp.app_eq(c_enc, m0_eq);
        let ab_m0_eq = tp.app_eq(c_abs_rep, enc_m0_eq);
        let b0_eq = tp.trans(id_th, ab_m0_eq); // b_init = ABS_REP_BITSET (ENCODE_BITSET_WORD MASK_0)
        let r0 = eq_rhs(tp.arena(), b0_eq);

        // Step 1: `buggy_step r0 (Res 0) = (r1_raw, o1)` where `w1_nf = ENCODE_BITSET_WORD MASK_1`
        let (st1, r1_raw, o1) = eval_lifted_step(
            &mut tp, &mut red, &h, false, C_BUGGY_DOUBLE_BOOK_STEP,
            h.buggy_double_book_step_unfold, C_BUGGY_DOUBLE_BOOK_STEP_WORD, 0, ev0,
        );
        // Relate `r1_raw = ABS_REP_BITSET (ENCODE_BITSET_WORD MASK_1)`
        let m1 = mk_mask_lit(tp.arena_mut(), 1);
        let enc_m1 = tp.arena_mut().mk_app(c_enc, m1);
        let r_enc_m1 = red.reduce(&mut tp, enc_m1);
        let r_enc_m1_s = tp.sym(r_enc_m1);
        let r1_to_enc = tp.app_eq(c_abs_rep, r_enc_m1_s); // r1_raw = ABS_REP_BITSET (ENCODE_BITSET_WORD MASK_1)
        let r1 = eq_rhs(tp.arena(), r1_to_enc);

        // Step 2: `buggy_step r1 (Res 0) = (r2_raw, o2)`
        let (st2, r2_raw, o2) = eval_lifted_step(
            &mut tp, &mut red, &h, false, C_BUGGY_DOUBLE_BOOK_STEP,
            h.buggy_double_book_step_unfold, C_BUGGY_DOUBLE_BOOK_STEP_WORD, 1, ev0,
        );

        // Reduce `SND (IMPL_RUN b_init buggy_step [Res 0, Res 0]) = [o1, o2]`
        let run_u = impl_run_unfold_step(&mut tp, &h.sim, trb, tev, tobs, b_init, buggy_step, tr2);
        let irf_c = tp.arena_mut().mk_const(crate::simulation::C_IMPL_RUN_FROM, vec![trb, tev, tobs]);
        let irf_bs = tp.arena_mut().mk_app(irf_c, buggy_step);
        let r_tr2 = tp.refl(tr2);
        let run_r0_eq = tp.app2_eq(irf_bs, b0_eq, r_tr2);
        let run_r0 = tp.trans(run_u, run_r0_eq);

        let c1 = impl_run_from_cons_step(&mut tp, &h.sim, trb, tev, tobs, buggy_step, r0, ev0, tr1);
        let fst_rb = tp.arena_mut().mk_const(C_FST, vec![trb, tobs]);
        let snd_rb = tp.arena_mut().mk_const(C_SND, vec![trb, tobs]);
        let a_fst1 = tp.app_eq(fst_rb, st1);
        let p_fst1 = tp.fst_pair_step(&l, trb, tobs, r1_raw, o1);
        let fst_st1 = tp.trans(a_fst1, p_fst1);
        let fst_st1_enc = tp.trans(fst_st1, r1_to_enc);
        let a_snd1 = tp.app_eq(snd_rb, st1);
        let p_snd1 = tp.snd_pair_step(&l, trb, tobs, r1_raw, o1);
        let snd_st1 = tp.trans(a_snd1, p_snd1);

        let c2 = impl_run_from_cons_step(&mut tp, &h.sim, trb, tev, tobs, buggy_step, r1, ev0, nil_e);
        let a_fst2 = tp.app_eq(fst_rb, st2);
        let p_fst2 = tp.fst_pair_step(&l, trb, tobs, r2_raw, o2);
        let fst_st2 = tp.trans(a_fst2, p_fst2);
        let a_snd2 = tp.app_eq(snd_rb, st2);
        let p_snd2 = tp.snd_pair_step(&l, trb, tobs, r2_raw, o2);
        let snd_st2 = tp.trans(a_snd2, p_snd2);
        let nil_step = impl_run_from_nil_step(&mut tp, &h.sim, trb, tev, tobs, buggy_step, r2_raw);

        let r_nil_e = tp.refl(nil_e);
        let tail2_a = tp.app2_eq(irf_bs, fst_st2, r_nil_e);
        let tail2 = tp.trans(tail2_a, nil_step);
        let nil_o = mk_nil(tp.arena_mut(), tobs);
        let snd_rl = tp.arena_mut().mk_const(C_SND, vec![trb, lo]);
        let fst_rl = tp.arena_mut().mk_const(C_FST, vec![trb, lo]);
        let a_t2s = tp.app_eq(snd_rl, tail2);
        let p_t2s = tp.snd_pair_step(&l, trb, lo, r2_raw, nil_o);
        let tail2_s = tp.trans(a_t2s, p_t2s);
        let a_t2f = tp.app_eq(fst_rl, tail2);
        let p_t2f = tp.fst_pair_step(&l, trb, lo, r2_raw, nil_o);
        let tail2_f = tp.trans(a_t2f, p_t2f);
        let cons_o = tp.arena_mut().mk_const(C_CONS, vec![tobs]);
        let os1_eq = tp.app2_eq(cons_o, snd_st2, tail2_s);
        let p_rl = tp.arena_mut().mk_const(C_PAIR, vec![trb, lo]);
        let r1_pair_eq = tp.app2_eq(p_rl, tail2_f, os1_eq);
        let run1_eq = tp.trans(c2, r1_pair_eq);

        let r_tr1 = tp.refl(tr1);
        let tail1_a = tp.app2_eq(irf_bs, fst_st1_enc, r_tr1);
        let tail1 = tp.trans(tail1_a, run1_eq);
        let os1_tm = mk_cons(tp.arena_mut(), tobs, o2, nil_o);
        let a_t1s = tp.app_eq(snd_rl, tail1);
        let p_t1s = tp.snd_pair_step(&l, trb, lo, r2_raw, os1_tm);
        let tail1_s = tp.trans(a_t1s, p_t1s);
        let a_t1f = tp.app_eq(fst_rl, tail1);
        let p_t1f = tp.fst_pair_step(&l, trb, lo, r2_raw, os1_tm);
        let tail1_f = tp.trans(a_t1f, p_t1f);
        let os2_eq = tp.app2_eq(cons_o, snd_st1, tail1_s);
        let r2_pair_eq = tp.app2_eq(p_rl, tail1_f, os2_eq);
        let run2_eq = tp.trans_chain(&[run_r0, c1, r2_pair_eq]);
        let os2_tm = mk_cons(tp.arena_mut(), tobs, o1, os1_tm);
        let a_obs = tp.app_eq(snd_rl, run2_eq);
        let p_obs = tp.snd_pair_step(&l, trb, lo, r2_raw, os2_tm);
        let obs_eq = tp.trans(a_obs, p_obs);

        let allow_c = tp.arena_mut().mk_const(crate::simulation::C_ALLOWED_TRACE, vec![tm, tev, tobs]);
        let allow_pref = mk_app3(tp.arena_mut(), allow_c, s_init, s_step, tr2);
        let allow_eq = tp.app_eq(allow_pref, obs_eq);
        let allow_nf = tp.eq_mp(allow_eq, a_hyp);
        let fals = refute_double_booked_trace(&mut tp, &mut red, &h, 0, 1, 14, allow_nf);
        let _ = tp.not_intro(&l, hyp, fals);
        let _ = w16;
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Lean #26: `buggy_double_booking_violates_refinement`
    h.buggy_double_booking_violates_refinement = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let lo = ty_list(&mut a, tobs);
        let abs_ty = a.ty_fun(trb, tm);

        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let buggy_step = a.mk_const0(C_BUGGY_DOUBLE_BOOK_STEP);

        let ev0 = mk_event_lit(&mut a, false, 0);
        let nil_e = mk_nil(&mut a, tev);
        let tr1 = mk_cons(&mut a, tev, ev0, nil_e);
        let tr2 = mk_cons(&mut a, tev, ev0, tr1);

        let vabs = a.mk_fvar(0, abs_ty);
        let fs_body = mk_forward_sim(&mut a, tm, trb, tev, tobs, s_init, s_step, b_init, buggy_step, vabs);
        let hyp = mk_c_exists(&mut a, 0, abs_ty, fs_body);

        let run_tm = mk_impl_run(&mut a, trb, tev, tobs, b_init, buggy_step, tr2);
        let obs_tm = mk_snd(&mut a, trb, lo, run_tm);
        let allow_tm = mk_allowed_trace(&mut a, tm, tev, tobs, s_init, s_step, tr2, obs_tm);
        let neq_s = mk_c_not(&mut a, allow_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_ex = tp.assume(hyp);
        let a_fs = tp.assume(fs_body);
        let all_tr = forward_sim_trace_refines_step(
            &mut tp, &h.sim, tm, trb, tev, tobs, s_init, s_step, b_init, buggy_step, vabs, a_fs,
        );
        let allow_th = tp.forall_elim(&l, all_tr, tr2);
        let not_allow = tp.ref_thm_concl(h.buggy_double_booking_violates_trace_refinement, neq_s);
        let fals_body = tp.not_elim(&l, not_allow, allow_th);
        let fals = tp.exists_elim(&l, a_ex, 0, abs_ty, fals_body);
        let _ = tp.not_intro(&l, hyp, fals);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Lean #27: `buggy_migration_violates_preservation`
    h.buggy_migration_violates_preservation = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let w16 = ty_word16(&mut a);
        let c_ar = a.mk_const0(C_ABS_REF);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_bm = a.mk_const0(C_BUGGY_MIGRATE);
        let c_bmw = a.mk_const0(C_BUGGY_MIGRATE_WORD);
        let c_enc_r = a.mk_const0(C_ENCODE_REF_WORD);
        let c_enc_b = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_aw_b = a.mk_const0(C_ABS_BITSET_WORD);

        let hyp = {
            let vr = a.mk_fvar(0, trr);
            let mr = a.mk_app(c_bm, vr);
            let abm = a.mk_app(c_ab, mr);
            let ar = a.mk_app(c_ar, vr);
            let eq = a.mk_eq_typed(tm, abm, ar);
            mk_c_forall(&mut a, 0, trr, eq)
        };
        let bm_unf_s = {
            let vr = a.mk_fvar(0, trr);
            let lhs = a.mk_app(c_bm, vr);
            let rw = mk_rep_rep_ref(&mut a, vr);
            let out = a.mk_app(c_bmw, rw);
            let rhs = mk_abs_rep_bitset(&mut a, out);
            a.mk_eq_typed(trb, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(&h);
        let a_all = tp.assume(hyp);

        let m8 = mk_mask_lit(tp.arena_mut(), 8);
        let m0 = mk_mask_lit(tp.arena_mut(), 0);
        let w_r8 = tp.arena_mut().mk_app(c_enc_r, m8);
        let r8 = mk_abs_rep_ref(tp.arena_mut(), w_r8);

        let eq_at_8 = tp.forall_elim(&l, a_all, r8); // ABS_BITSET (BUGGY_MIGRATE r8) = ABS_REF r8

        // RHS: `ABS_REF r8 = MASK_8`
        let val_r8 = is_valid_rep_ref_encode_step(&mut tp, &h, m8);
        let rep_r8 = rep_rep_ref_abs_from_valid(&mut tp, &h, w_r8, val_r8);
        let ar_u = abs_ref_unfold_step(&mut tp, &h, r8);
        let c_aw_r = tp.arena_mut().mk_const0(C_ABS_REF_WORD);
        let aw_r8 = tp.app_eq(c_aw_r, rep_r8);
        let aw_enc8 = abs_ref_word_encode_step(&mut tp, &h, m8);
        let ar_eq_m8 = tp.trans_chain(&[ar_u, aw_r8, aw_enc8]);

        // LHS: `ABS_BITSET (BUGGY_MIGRATE r8) = MASK_0`
        let bmu_r = tp.ref_thm_concl(h.buggy_migrate_unfold, bm_unf_s);
        let bmu = tp.inst_term(bmu_r, vec![(0, trr, r8)]);
        let bmw_eq1 = tp.app_eq(c_bmw, rep_r8);
        let bmw_tm = tp.arena_mut().mk_app(c_bmw, w_r8);
        let bmw_red = red.reduce(&mut tp, bmw_tm); // reduces to WORD16 Z4 Z4 Z4 Z4
        let w_b0 = tp.arena_mut().mk_app(c_enc_b, m0);
        let w_b0_red = red.reduce(&mut tp, w_b0);
        let w_b0_red_s = tp.sym(w_b0_red);
        let bmw_to_b0 = tp.trans_chain(&[bmw_eq1, bmw_red, w_b0_red_s]);
        let c_abs_rb = tp.arena_mut().mk_const0(C_ABS_REP_BITSET);
        let bm_r8_w = tp.app_eq(c_abs_rb, bmw_to_b0);
        let bm_r8_eq = tp.trans(bmu, bm_r8_w); // BUGGY_MIGRATE r8 = ABS_REP_BITSET (ENCODE_BITSET_WORD MASK_0)
        let bm_r8 = tp.arena_mut().mk_app(c_bm, r8);
        let ab_u = abs_bitset_unfold_step(&mut tp, &h, bm_r8);
        let c_rep_rb = tp.arena_mut().mk_const0(C_REP_REP_BITSET);
        let val_b0 = is_valid_rep_bitset_encode_step(&mut tp, &h, m0);
        let rep_b0 = rep_rep_bitset_abs_from_valid(&mut tp, &h, w_b0, val_b0);
        let rep_bm = tp.app_eq(c_rep_rb, bm_r8_eq);
        let rep_bm_b0 = tp.trans(rep_bm, rep_b0);
        let aw_b0 = tp.app_eq(c_aw_b, rep_bm_b0);
        let aw_enc0 = abs_bitset_word_encode_step(&mut tp, &h, m0);
        let ab_eq_m0 = tp.trans_chain(&[ab_u, aw_b0, aw_enc0]);

        // Combine `MASK_0 = MASK_8` -> extract bit 3 -> `FALSE = TRUE` -> `FALSE`!
        let ab_eq_m0_s = tp.sym(ab_eq_m0);
        let m0_eq_m8 = tp.trans_chain(&[ab_eq_m0_s, eq_at_8, ar_eq_m8]);
        let c_in = tp.arena_mut().mk_const0(C_SEAT_IN_MASK);
        let s3 = mk_seat_lit(tp.arena_mut(), 3);
        let r_s3 = tp.refl(s3);
        let in_eq = tp.app2_eq(c_in, m0_eq_m8, r_s3);
        let in_0 = mk_app2(tp.arena_mut(), c_in, m0, s3);
        let in_8 = mk_app2(tp.arena_mut(), c_in, m8, s3);
        let r_in0 = red.reduce(&mut tp, in_0); // = FALSE
        let r_in8 = red.reduce(&mut tp, in_8); // = TRUE
        let r_in0_s = tp.sym(r_in0);
        let f_eq_t = tp.trans_chain(&[r_in0_s, in_eq, r_in8]);
        let t_eq_f = tp.sym(f_eq_t);
        let tr = tp.truth(&l);
        let fals = tp.eq_mp(t_eq_f, tr);
        let _ = tp.not_intro(&l, hyp, fals);
        let _ = (b, w16);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Lean #28: `buggy_migration_violates_trace_refinement`
    h.buggy_migration_violates_trace_refinement = {
        let mut a = TheoryArena::new();
        register_seats_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trr = ty_rep_ref(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let lo = ty_list(&mut a, tobs);

        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let r_init = a.mk_const0(C_SEATS_REF_INIT);
        let r_step = a.mk_const0(C_SEATS_REF_STEP);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let c_bm = a.mk_const0(C_BUGGY_MIGRATE);
        let c_bmw = a.mk_const0(C_BUGGY_MIGRATE_WORD);
        let c_enc_r = a.mk_const0(C_ENCODE_REF_WORD);
        let c_enc_b = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_abs_rr = a.mk_const0(C_ABS_REP_REF);
        let c_abs_rb = a.mk_const0(C_ABS_REP_BITSET);

        let ev3 = mk_event_lit(&mut a, false, 3);
        let nil_e = mk_nil(&mut a, tev);
        let tr_s3 = mk_cons(&mut a, tev, ev3, nil_e);
        let tr_app = mk_append(&mut a, tev, tr_s3, tr_s3);
        let rwm = mk_run_with_migration(&mut a, trr, trb, tev, tobs, r_init, r_step, b_step, c_bm, tr_s3, tr_s3);
        let obs_tm = mk_snd(&mut a, trb, lo, rwm);
        let hyp = mk_allowed_trace(&mut a, tm, tev, tobs, s_init, s_step, tr_app, obs_tm);

        let r_init_def_s = {
            let w0 = a.mk_app(c_enc_r, s_init);
            let ab0 = a.mk_app(c_abs_rr, w0);
            a.mk_eq_typed(trr, r_init, ab0)
        };
        let bm_unf_s = {
            let vr = a.mk_fvar(0, trr);
            let lhs = a.mk_app(c_bm, vr);
            let rw = mk_rep_rep_ref(&mut a, vr);
            let out = a.mk_app(c_bmw, rw);
            let rhs = mk_abs_rep_bitset(&mut a, out);
            a.mk_eq_typed(trb, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let mut red = SeatsReducer::new(&h);
        let a_hyp = tp.assume(hyp);

        // 1. Reduce `APPEND [Res 3] [Res 3] = [Res 3, Res 3]`
        let ac1 = append_cons_step(&mut tp, &h.sim.nat_list, tev, ev3, nil_e, tr_s3);
        let an1 = append_nil_step(&mut tp, &h.sim.nat_list, tev, tr_s3);
        let cons_e = tp.arena_mut().mk_const(C_CONS, vec![tev]);
        let r_ev3 = tp.refl(ev3);
        let app_ev_c = tp.app2_eq(cons_e, r_ev3, an1);
        let app_ev_eq = tp.trans(ac1, app_ev_c);

        // 2. Evaluate prefix: `IMPL_RUN r_init r_step [Res 3] = (r8, [o_booked7])`
        let id_th = tp.ref_thm_concl(h.seats_ref_init_def, r_init_def_s);
        let m0_eq = red.reduce(&mut tp, s_init);
        let enc_m0_eq = tp.app_eq(c_enc_r, m0_eq);
        let ab_m0_eq = tp.app_eq(c_abs_rr, enc_m0_eq);
        let r0_eq = tp.trans(id_th, ab_m0_eq);
        let r0 = eq_rhs(tp.arena(), r0_eq);
        let (st_pref, r8_raw, o_pref) = eval_lifted_step(
            &mut tp, &mut red, &h, true, C_SEATS_REF_STEP,
            h.seats_ref_step_unfold, C_SEATS_REF_STEP_WORD, 0, ev3,
        );
        let m8 = mk_mask_lit(tp.arena_mut(), 8);
        let w_r8 = tp.arena_mut().mk_app(c_enc_r, m8);
        let r_wr8 = red.reduce(&mut tp, w_r8);
        let r_wr8_s = tp.sym(r_wr8);
        let r8_to_enc = tp.app_eq(c_abs_rr, r_wr8_s);
        let r8 = eq_rhs(tp.arena(), r8_to_enc);

        let run_u = impl_run_unfold_step(&mut tp, &h.sim, trr, tev, tobs, r_init, r_step, tr_s3);
        let irf_r = tp.arena_mut().mk_const(crate::simulation::C_IMPL_RUN_FROM, vec![trr, tev, tobs]);
        let irf_rs = tp.arena_mut().mk_app(irf_r, r_step);
        let r_trs3 = tp.refl(tr_s3);
        let pref_r0_eq = tp.app2_eq(irf_rs, r0_eq, r_trs3);
        let pref_r0 = tp.trans(run_u, pref_r0_eq);
        let c_p = impl_run_from_cons_step(&mut tp, &h.sim, trr, tev, tobs, r_step, r0, ev3, nil_e);
        let fst_ro = tp.arena_mut().mk_const(C_FST, vec![trr, tobs]);
        let snd_ro = tp.arena_mut().mk_const(C_SND, vec![trr, tobs]);
        let a_fsp = tp.app_eq(fst_ro, st_pref);
        let p_fsp = tp.fst_pair_step(&l, trr, tobs, r8_raw, o_pref);
        let fst_sp = tp.trans_chain(&[a_fsp, p_fsp, r8_to_enc]);
        let a_ssp = tp.app_eq(snd_ro, st_pref);
        let p_ssp = tp.snd_pair_step(&l, trr, tobs, r8_raw, o_pref);
        let snd_sp = tp.trans(a_ssp, p_ssp);
        let nil_p = impl_run_from_nil_step(&mut tp, &h.sim, trr, tev, tobs, r_step, r8);
        let r_nile = tp.refl(nil_e);
        let tail_p_a = tp.app2_eq(irf_rs, fst_sp, r_nile);
        let tail_p = tp.trans(tail_p_a, nil_p);
        let nil_o = mk_nil(tp.arena_mut(), tobs);
        let fst_rl_r = tp.arena_mut().mk_const(C_FST, vec![trr, lo]);
        let snd_rl_r = tp.arena_mut().mk_const(C_SND, vec![trr, lo]);
        let a_tpf = tp.app_eq(fst_rl_r, tail_p);
        let p_tpf = tp.fst_pair_step(&l, trr, lo, r8, nil_o);
        let tp_f = tp.trans(a_tpf, p_tpf);
        let a_tps = tp.app_eq(snd_rl_r, tail_p);
        let p_tps = tp.snd_pair_step(&l, trr, lo, r8, nil_o);
        let tp_s = tp.trans(a_tps, p_tps);
        let cons_o = tp.arena_mut().mk_const(C_CONS, vec![tobs]);
        let p_rl_r = tp.arena_mut().mk_const(C_PAIR, vec![trr, lo]);
        let pref_os_eq = tp.app2_eq(cons_o, snd_sp, tp_s);
        let pref_pr_eq = tp.app2_eq(p_rl_r, tp_f, pref_os_eq);
        let pref_eq = tp.trans_chain(&[pref_r0, c_p, pref_pr_eq]);
        let os_pref = mk_cons(tp.arena_mut(), tobs, o_pref, nil_o);
        let a_mr = tp.app_eq(fst_rl_r, pref_eq);
        let p_mr = tp.fst_pair_step(&l, trr, lo, r8, os_pref);
        let mid_r_eq = tp.trans(a_mr, p_mr);
        let a_mos = tp.app_eq(snd_rl_r, pref_eq);
        let p_mos = tp.snd_pair_step(&l, trr, lo, r8, os_pref);
        let mid_os_eq = tp.trans(a_mos, p_mos);

        // 3. Evaluate buggy migration: `BUGGY_MIGRATE r8 = b0`
        let bmu_r = tp.ref_thm_concl(h.buggy_migrate_unfold, bm_unf_s);
        let bmu = tp.inst_term(bmu_r, vec![(0, trr, r8)]);
        let val_r8 = is_valid_rep_ref_encode_step(&mut tp, &h, m8);
        let rep_r8 = rep_rep_ref_abs_from_valid(&mut tp, &h, w_r8, val_r8);
        let bmw_tm = tp.arena_mut().mk_app(c_bmw, w_r8);
        let bmw_red = red.reduce(&mut tp, bmw_tm);
        let m0 = mk_mask_lit(tp.arena_mut(), 0);
        let w_b0 = tp.arena_mut().mk_app(c_enc_b, m0);
        let bmw_rep = tp.app_eq(c_bmw, rep_r8);
        let w_b0_red = red.reduce(&mut tp, w_b0);
        let w_b0_red_s = tp.sym(w_b0_red);
        let bmw_to_b0 = tp.trans_chain(&[bmw_rep, bmw_red, w_b0_red_s]);
        let mig_w = tp.app_eq(c_abs_rb, bmw_to_b0);
        let mig_eq = tp.trans(bmu, mig_w);
        let b0 = eq_rhs(tp.arena(), mig_eq);
        let mig_mr = tp.app_eq(c_bm, mid_r_eq);
        let mig_mid_eq = tp.trans(mig_mr, mig_eq);

        // 4. Evaluate suffix from `b0` on `[Res 3]`: `IMPL_RUN_FROM b_step b0 [Res 3] = (b8_raw, [o_suf])`
        let (st_suf, b8_raw, o_suf) = eval_lifted_step(
            &mut tp, &mut red, &h, false, C_SEATS_BITSET_STEP,
            h.seats_bitset_step_unfold, C_SEATS_BITSET_STEP_WORD, 0, ev3,
        );
        let irf_b = tp.arena_mut().mk_const(crate::simulation::C_IMPL_RUN_FROM, vec![trb, tev, tobs]);
        let irf_bs = tp.arena_mut().mk_app(irf_b, b_step);
        let c_s = impl_run_from_cons_step(&mut tp, &h.sim, trb, tev, tobs, b_step, b0, ev3, nil_e);
        let fst_bo = tp.arena_mut().mk_const(C_FST, vec![trb, tobs]);
        let snd_bo = tp.arena_mut().mk_const(C_SND, vec![trb, tobs]);
        let a_fss = tp.app_eq(fst_bo, st_suf);
        let p_fss = tp.fst_pair_step(&l, trb, tobs, b8_raw, o_suf);
        let fst_ss = tp.trans(a_fss, p_fss);
        let a_sss = tp.app_eq(snd_bo, st_suf);
        let p_sss = tp.snd_pair_step(&l, trb, tobs, b8_raw, o_suf);
        let snd_ss = tp.trans(a_sss, p_sss);
        let nil_s = impl_run_from_nil_step(&mut tp, &h.sim, trb, tev, tobs, b_step, b8_raw);
        let r_nile2 = tp.refl(nil_e);
        let tail_s_a = tp.app2_eq(irf_bs, fst_ss, r_nile2);
        let tail_s = tp.trans(tail_s_a, nil_s);
        let fst_rl_b = tp.arena_mut().mk_const(C_FST, vec![trb, lo]);
        let snd_rl_b = tp.arena_mut().mk_const(C_SND, vec![trb, lo]);
        let a_tsf = tp.app_eq(fst_rl_b, tail_s);
        let p_tsf = tp.fst_pair_step(&l, trb, lo, b8_raw, nil_o);
        let ts_f = tp.trans(a_tsf, p_tsf);
        let a_tss = tp.app_eq(snd_rl_b, tail_s);
        let p_tss = tp.snd_pair_step(&l, trb, lo, b8_raw, nil_o);
        let ts_s = tp.trans(a_tss, p_tss);
        let p_rl_b = tp.arena_mut().mk_const(C_PAIR, vec![trb, lo]);
        let suf_os_eq = tp.app2_eq(cons_o, snd_ss, ts_s);
        let suf_pr_eq = tp.app2_eq(p_rl_b, ts_f, suf_os_eq);
        let suf_eq = tp.trans(c_s, suf_pr_eq);
        let os_suf = mk_cons(tp.arena_mut(), tobs, o_suf, nil_o);
        let r_trs3_2 = tp.refl(tr_s3);
        let tail_all_a = tp.app2_eq(irf_bs, mig_mid_eq, r_trs3_2);
        let tail_all_eq = tp.trans(tail_all_a, suf_eq);
        let a_tos = tp.app_eq(snd_rl_b, tail_all_eq);
        let p_tos = tp.snd_pair_step(&l, trb, lo, b8_raw, os_suf);
        let tail_os_eq = tp.trans(a_tos, p_tos);

        // 5. Unfold `RUN_WITH_MIGRATION` and append outputs `[o_pref] ++ [o_suf] = [o_pref, o_suf]`
        let rwm_u = run_with_migration_unfold_step(&mut tp, &h.sim, trr, trb, tev, tobs, r_init, r_step, b_step, c_bm, tr_s3, tr_s3);
        let mid_run = mk_impl_run(tp.arena_mut(), trr, tev, tobs, r_init, r_step, tr_s3);
        let mid_r = mk_fst(tp.arena_mut(), trr, lo, mid_run);
        let mid_os = mk_snd(tp.arena_mut(), trr, lo, mid_run);
        let mig_mid = tp.arena_mut().mk_app(c_bm, mid_r);
        let tl_run = mk_impl_run_from(tp.arena_mut(), trb, tev, tobs, b_step, mig_mid, tr_s3);
        let tl_r = mk_fst(tp.arena_mut(), trb, lo, tl_run);
        let tl_os = mk_snd(tp.arena_mut(), trb, lo, tl_run);
        let app_os = mk_append(tp.arena_mut(), tobs, mid_os, tl_os);
        let a_rwm = tp.app_eq(snd_rl_b, rwm_u);
        let p_rwm = tp.snd_pair_step(&l, trb, lo, tl_r, app_os);
        let rwm_snd = tp.trans(a_rwm, p_rwm);

        let app_o = tp.arena_mut().mk_const(crate::nat_list::C_APPEND, vec![tobs]);
        let app_sub = tp.app2_eq(app_o, mid_os_eq, tail_os_eq);
        let ac_o = append_cons_step(&mut tp, &h.sim.nat_list, tobs, o_pref, nil_o, os_suf);
        let an_o = append_nil_step(&mut tp, &h.sim.nat_list, tobs, os_suf);
        let r_opref = tp.refl(o_pref);
        let app_o_c = tp.app2_eq(cons_o, r_opref, an_o);
        let app_red = tp.trans(ac_o, app_o_c);
        let obs_eq = tp.trans_chain(&[rwm_snd, app_sub, app_red]);

        // Rewrite `ALLOWED_TRACE` to concrete `([Res 3, Res 3], [(BOOKED, 7), (BOOKED, 7)])` and refute!
        let allow_c = tp.arena_mut().mk_const(crate::simulation::C_ALLOWED_TRACE, vec![tm, tev, tobs]);
        let allow_ss = mk_app2(tp.arena_mut(), allow_c, s_init, s_step);
        let allow_eq = tp.app2_eq(allow_ss, app_ev_eq, obs_eq);
        let allow_nf = tp.eq_mp(allow_eq, a_hyp);
        let fals = refute_double_booked_trace(&mut tp, &mut red, &h, 3, 8, 7, allow_nf);
        let _ = tp.not_intro(&l, hyp, fals);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok(h)
}

// ============================================================================
// Narrow DetWasm Verification Proof Builders (Reusable for Negative Controls)
// ============================================================================

fn wasm_eval_step(
    tp: &mut TheoryProof<'_>,
    wasm_hash: Hash,
    input_bytes: Vec<u8>,
    fuel: u64,
    expected_outcome: VmOutcome,
) -> Step {
    let concl = {
        let a = tp.arena_mut();
        let out_ty = a.ty_outcome();
        let ev_c = a.mk_const0(CONST_EVAL_WASM);
        let h_lit = a.intern_term(TermKind::HashLit(wasm_hash));
        let b_lit = a.intern_bytes(&input_bytes);
        let f_lit = a.intern_term(TermKind::U64Lit(fuel));
        let o_lit = a.intern_term(TermKind::OutcomeLit(expected_outcome));
        let lhs = mk_app3(a, ev_c, h_lit, b_lit, f_lit);
        a.mk_eq_typed(out_ty, lhs, o_lit)
    };
    tp.wasm_eval(wasm_hash, input_bytes, fuel, concl)
}

/// Prove and admit the exhaustive 16-state DetWasm equivalence theorem for a
/// narrow migration module (`fwd = true` for `Rep_ref -> Rep_bitset`,
/// `fwd = false` for `Rep_bitset -> Rep_ref`).
///
/// Fails at `Core::admit` with `CoreError::Hol(HolError::TermMismatch)` if
/// the Wasm bytes deviate from the exact migration semantics on any of the 16 states.
pub fn prove_narrow_migrate_exact_16(
    core: &mut Core,
    h: &SeatsHashes,
    wasm_hash: Hash,
    fwd: bool,
    fuel: u64,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_seats_sigs(&mut a);
    let tm = ty_seat_mask(&mut a);
    let out_ty = a.ty_outcome();
    let ev_c = a.mk_const0(CONST_EVAL_WASM);
    let h_lit = a.intern_term(TermKind::HashLit(wasm_hash));
    let f_lit = a.intern_term(TermKind::U64Lit(fuel));
    let ev_h = a.mk_app(ev_c, h_lit);
    let (c_in_id, c_out_id) = if fwd {
        (C_REF_MASK_BYTES, C_BITSET_MASK_OUTCOME)
    } else {
        (C_BITSET_MASK_BYTES, C_REF_MASK_OUTCOME)
    };
    let c_in = a.mk_const0(c_in_id);
    let c_out = a.mk_const0(c_out_id);

    let mut tp = TheoryProof::new(&mut a);
    let mut red = SeatsReducer::new(h);
    let r_f = tp.refl(f_lit);
    let mut cases = [Step { id: 0, concl: TermId(0) }; 16];
    for (m, slot) in cases.iter_mut().enumerate() {
        let m_u8 = m as u8;
        let ml = mk_mask_lit(tp.arena_mut(), m_u8);
        let in_tm = tp.arena_mut().mk_app(c_in, ml);
        let out_tm = tp.arena_mut().mk_app(c_out, ml);
        let r_in = red.reduce(&mut tp, in_tm);
        let r_out = red.reduce(&mut tp, out_tm);

        let inp_word = if fwd { encode_ref_u32(m_u8) } else { encode_bitset_u32(m_u8) };
        let exp_word = if fwd { encode_bitset_u32(m_u8) } else { encode_ref_u32(m_u8) };
        let e1 = tp.app2_eq(ev_h, r_in, r_f);
        let e2 = wasm_eval_step(
            &mut tp,
            wasm_hash,
            inp_word.to_le_bytes().to_vec(),
            fuel,
            VmOutcome::Ok(Some(Val::I32(exp_word))),
        );
        let e3 = tp.sym(r_out);
        *slot = tp.trans_chain(&[e1, e2, e3]);
    }

    let vm = tp.arena_mut().mk_fvar(20, tm);
    let pred = {
        let a = tp.arena_mut();
        let inp = a.mk_app(c_in, vm);
        let lhs = mk_app2(a, ev_h, inp, f_lit);
        let rhs = a.mk_app(c_out, vm);
        let eq = a.mk_eq_typed(out_ty, lhs, rhs);
        mk_lam(a, 20, tm, eq)
    };
    let _ = apply_seat_mask_cases(&mut tp, h, pred, &cases);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

/// Prove and admit the exhaustive 128-case DetWasm equivalence theorem for a
/// narrow `Seats` transition module (`is_ref = false` for bitset, `is_ref = true` for reference).
///
/// Fails at `Core::admit` with `CoreError::Hol(HolError::TermMismatch)` if
/// the Wasm bytes deviate from `seatsSpecStep` on any of the `16 × 8 = 128` transitions.
pub fn prove_narrow_step_exact_128(
    core: &mut Core,
    h: &SeatsHashes,
    wasm_hash: Hash,
    is_ref: bool,
    fuel: u64,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_seats_sigs(&mut a);
    let tm = ty_seat_mask(&mut a);
    let tev = ty_seats_event(&mut a);
    let tobs = ty_seats_obs(&mut a);
    let out_ty = a.ty_outcome();
    let ev_c = a.mk_const0(CONST_EVAL_WASM);
    let h_lit = a.intern_term(TermKind::HashLit(wasm_hash));
    let f_lit = a.intern_term(TermKind::U64Lit(fuel));
    let ev_h = a.mk_app(ev_c, h_lit);
    let (c_in_id, c_out_id) = if is_ref {
        (C_PACK_REF_INPUT, C_PACK_REF_OUTPUT)
    } else {
        (C_PACK_BITSET_INPUT, C_PACK_BITSET_OUTPUT)
    };
    let c_in = a.mk_const0(c_in_id);
    let c_out = a.mk_const0(c_out_id);
    let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);

    let mut tp = TheoryProof::new(&mut a);
    let mut red = SeatsReducer::new(h);
    let r_f = tp.refl(f_lit);
    let vev = tp.arena_mut().mk_fvar(21, tev);

    let mut mask_cases = [Step { id: 0, concl: TermId(0) }; 16];
    for (m, m_slot) in mask_cases.iter_mut().enumerate() {
        let m_u8 = m as u8;
        let ml = mk_mask_lit(tp.arena_mut(), m_u8);
        let mut ev_cases = [Step { id: 0, concl: TermId(0) }; 8];
        for (idx, ev_slot) in ev_cases.iter_mut().enumerate() {
            let is_rel = idx >= 4;
            let seat = (idx as u8) & 3;
            let evl = mk_event_lit(tp.arena_mut(), is_rel, seat);
            let in_tm = mk_app2(tp.arena_mut(), c_in, ml, evl);
            let sp_tm = mk_app2(tp.arena_mut(), c_spec, ml, evl);
            let sp_m = mk_fst(tp.arena_mut(), tm, tobs, sp_tm);
            let sp_o = mk_snd(tp.arena_mut(), tm, tobs, sp_tm);
            let out_tm = mk_app2(tp.arena_mut(), c_out, sp_m, sp_o);

            let r_in = red.reduce(&mut tp, in_tm);
            let r_out = red.reduce(&mut tp, out_tm);

            let rep_in = if is_ref { encode_ref_u32(m_u8) } else { encode_bitset_u32(m_u8) };
            let inp_word = pack_seats_input_u32(rep_in, is_rel, seat);
            let (next_m, reply_tag, free_m) = seats_spec_step_rust(m_u8, is_rel, seat);
            let rep_out = if is_ref { encode_ref_u32(next_m) } else { encode_bitset_u32(next_m) };
            let exp_word = pack_seats_output_u32(rep_out, reply_tag, free_m);

            let e1 = tp.app2_eq(ev_h, r_in, r_f);
            let e2 = wasm_eval_step(
                &mut tp,
                wasm_hash,
                inp_word.to_le_bytes().to_vec(),
                fuel,
                VmOutcome::Ok(Some(Val::I32(exp_word))),
            );
            let e3 = tp.sym(r_out);
            *ev_slot = tp.trans_chain(&[e1, e2, e3]);
        }
        let pred_ev = {
            let a = tp.arena_mut();
            let inp = mk_app2(a, c_in, ml, vev);
            let lhs = mk_app2(a, ev_h, inp, f_lit);
            let sp = mk_app2(a, c_spec, ml, vev);
            let sp_m = mk_fst(a, tm, tobs, sp);
            let sp_o = mk_snd(a, tm, tobs, sp);
            let rhs = mk_app2(a, c_out, sp_m, sp_o);
            let eq = a.mk_eq_typed(out_ty, lhs, rhs);
            mk_lam(a, 21, tev, eq)
        };
        *m_slot = apply_seats_event_cases(&mut tp, h, pred_ev, &ev_cases);
    }

    let vm = tp.arena_mut().mk_fvar(20, tm);
    let pred_m = {
        let a = tp.arena_mut();
        let inp = mk_app2(a, c_in, vm, vev);
        let lhs = mk_app2(a, ev_h, inp, f_lit);
        let sp = mk_app2(a, c_spec, vm, vev);
        let sp_m = mk_fst(a, tm, tobs, sp);
        let sp_o = mk_snd(a, tm, tobs, sp);
        let rhs = mk_app2(a, c_out, sp_m, sp_o);
        let eq = a.mk_eq_typed(out_ty, lhs, rhs);
        let all_ev = mk_c_forall(a, 21, tev, eq);
        mk_lam(a, 20, tm, all_ev)
    };
    let _ = apply_seat_mask_cases(&mut tp, h, pred_m, &mask_cases);
    Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
}

// ============================================================================
// UniversalTraceRefinement Claim Verifier (Rejects FiniteDomain-Only Claims)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceRefinementCheckError {
    MissingTheorem(Hash),
    OpenHypotheses(Hash),
    ForbiddenAxioms { thm_hash: Hash, bad_mask: u32 },
    NotUniversallyQuantifiedOverTraces(String),
    MissingInductionDependency(String),
}

/// Verify that `offered_thm_hash` in `core` genuinely establishes a closed
/// `UniversalTraceRefinement` claim over arbitrary finite `List SeatsEvent`
/// traces (`∀tr: List SeatsEvent. ...`), rejecting finite 128-step
/// (`FiniteDomain`) theorems such as `seats_bitset_narrow_mod_exact_128` or
/// `seats_bitset_step_128`!
pub fn verify_universal_trace_refinement_claim(
    core: &Core,
    h: &SeatsHashes,
    offered_thm_hash: Hash,
) -> Result<(), TraceRefinementCheckError> {
    let entry = core
        .by_thm(&offered_thm_hash)
        .ok_or(TraceRefinementCheckError::MissingTheorem(offered_thm_hash))?;
    let thm = core
        .kernel()
        .get_thm(&offered_thm_hash)
        .ok_or(TraceRefinementCheckError::MissingTheorem(offered_thm_hash))?;
    if !thm.hyps.is_empty() {
        return Err(TraceRefinementCheckError::OpenHypotheses(offered_thm_hash));
    }
    let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad != 0 {
        return Err(TraceRefinementCheckError::ForbiddenAxioms {
            thm_hash: offered_thm_hash,
            bad_mask: bad,
        });
    }

    // Inspect conclusion: must start with `C_FORALL` quantifying over `TY_LIST(TY_SEATS_EVENT)`
    // (either single-trace `∀tr: List SeatsEvent. ...` or split-trace `∀tr1 tr2: List SeatsEvent. ...`).
    let arena = core.kernel().arena();
    let (head, args) = collect_spine(arena, thm.concl);
    let is_list_event_forall = match arena.terms.get(head) {
        Ok(TermKind::Const(cid, ty_args)) if *cid == crate::logic::C_FORALL && ty_args.len() == 1 && args.len() == 1 => {
            match arena.types.get(ty_args[0]) {
                Ok(TypeKind::App(ty_c, elem_args)) if *ty_c == crate::nat_list::TY_LIST && elem_args.len() == 1 => {
                    matches!(arena.types.get(elem_args[0]), Ok(TypeKind::App(e_c, e_args)) if *e_c == TY_SEATS_EVENT && e_args.is_empty())
                }
                _ => false,
            }
        }
        _ => false,
    };
    if !is_list_event_forall {
        return Err(TraceRefinementCheckError::NotUniversallyQuantifiedOverTraces(
            "offered theorem conclusion is not universally quantified over arbitrary `List SeatsEvent` traces (finite 128-step check alone cannot discharge UniversalTraceRefinement)".to_owned(),
        ));
    }

    // Must transitively depend on a generic trace-induction simulation/migration theorem.
    let trace_theorems = [
        h.sim.forward_simulation_trace_refines,
        h.sim.live_migration_trace_refines,
        h.sim.rel_forward_sim_obs_eq,
        h.sim.det_live_migration_obs_eq,
    ];
    if !trace_theorems.iter().any(|t| entry.used_thms.contains(t)) {
        return Err(TraceRefinementCheckError::MissingInductionDependency(
            "offered theorem does not derive from trace-induction simulation or live-migration theorems".to_owned(),
        ));
    }
    Ok(())
}

// ============================================================================
// Unit Tests (Positive, Negative 1/2/3, Premise Boundary, Replay from Genesis)
// ============================================================================

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::{Core, CoreError};
    use holw_core::hol::{AxiomSet, HolError};
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use super::{
        admit_seats_theory, buggy_double_booking_narrow_wasm,
        buggy_state_dropping_migrate_narrow_wasm, machine_refinement_inventory,
        prove_narrow_migrate_exact_16, prove_narrow_step_exact_128,
        verify_universal_trace_refinement_claim, PremiseLayer, SeatsPremiseBoundary,
        TraceRefinementCheckError, LEAN_DEFINITION_INVENTORY, SEATS_BITSET_FUEL,
        SEATS_MIGRATE_FUEL,
    };

    fn fresh_temp_cas(label: &str) -> PathBuf {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela-pr20-{label}-{}-{n}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn positive_seats_theory_admits_audits_boundary_and_replays_from_genesis() {
        let cas_dir = fresh_temp_cas("positive");
        let mut core = Core::open(&cas_dir).expect("open fresh CAS");
        let h1 = admit_seats_theory(&mut core).expect("admit full Seats theory");
        let h2 = admit_seats_theory(&mut core).expect("idempotent re-admission");
        assert_eq!(h1, h2);

        // 1. Verify zero non-foundational axioms across EVERY ledger entry.
        for entry in core.entries() {
            assert_eq!(
                entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
                0,
                "entry {} used forbidden axioms 0x{:x}",
                entry.entry_id,
                entry.used_axioms
            );
            let thm = core.kernel().get_thm(&entry.thm_hash).expect("thm present");
            assert!(thm.hyps.is_empty(), "entry {} has open hypotheses", entry.entry_id);
        }

        // 2. Verify all 28 exported Lean theorems are mapped and admitted.
        let inv = machine_refinement_inventory(&h1);
        assert_eq!(inv.len(), 28);
        assert_eq!(LEAN_DEFINITION_INVENTORY.len(), 49);
        for item in &inv {
            assert!(
                core.by_thm(&item.thm_hash).is_some(),
                "inventory item #{} ({}) missing in ledger",
                item.index,
                item.lean_name
            );
            let entry = core.by_thm(&item.thm_hash).unwrap();
            match item.premise_layer {
                PremiseLayer::MathematicalTheory => {
                    assert_eq!(
                        entry.used_axioms & AxiomSet::WASM_EVAL_REFL.0,
                        0,
                        "mathematical theorem {} must not depend on WasmEval",
                        item.lean_name
                    );
                }
                PremiseLayer::EmittedWasmBytes => {
                    assert_ne!(
                        entry.used_axioms & AxiomSet::WASM_EVAL_REFL.0,
                        0,
                        "DetWasm theorem {} must invoke WasmEval",
                        item.lean_name
                    );
                }
            }
        }

        // 3. Audit explicit premise boundary.
        let boundary = SeatsPremiseBoundary::audit(&core, &h1).expect("audit premise boundary");
        assert_eq!(boundary.mathematical_theorems.len(), 34);
        assert_eq!(boundary.wasm_byte_theorems.len(), 4);
        assert_eq!(boundary.union_used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

        // 4. Verify all universal trace refinement theorems pass the UniversalTraceRefinement check.
        for &thm in &[
            h1.seats_ref_trace_refines,
            h1.seats_bitset_trace_refines,
            h1.seats_ref_bitset_trace_obs_eq,
            h1.seats_live_migration_refines,
            h1.seats_live_migration_back_refines,
            h1.seats_live_migration_obs_eq,
            h1.seats_live_migration_back_obs_eq,
        ] {
            verify_universal_trace_refinement_claim(&core, &h1, thm)
                .expect("universal trace refinement theorem must pass");
        }

        // 5. Full replay from genesis on disk without Lean!
        let replayed = Core::replay(&cas_dir).expect("replay from genesis");
        assert_eq!(replayed.entries().len(), core.entries().len());
        for (a, b) in core.entries().iter().zip(replayed.entries().iter()) {
            assert_eq!(a.thm_hash, b.thm_hash);
            assert_eq!(a.proof_hash, b.proof_hash);
            assert_eq!(a.used_axioms, b.used_axioms);
        }

        let _ = std::fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn negative_1_rejects_double_booking_in_theory_and_wasm_verification() {
        let mut core = Core::in_memory();
        let h = admit_seats_theory(&mut core).expect("admit Seats theory");

        // Mathematical impossibility theorems are admitted closed theorems in Core.
        assert!(core.by_thm(&h.buggy_double_booking_violates_trace_refinement).is_some());
        assert!(core.by_thm(&h.buggy_double_booking_violates_refinement).is_some());

        // Attempting to verify the buggy double-booking Wasm bytes against the exact
        // 128-case `Seats` transition spec is rejected by the HOL-W kernel.
        let buggy_hash = core
            .put_wasm(&buggy_double_booking_narrow_wasm())
            .expect("put buggy wasm");
        let err = prove_narrow_step_exact_128(&mut core, &h, buggy_hash, false, SEATS_BITSET_FUEL)
            .expect_err("buggy double-booking wasm MUST be rejected by kernel");
        assert!(
            matches!(err, CoreError::Hol(HolError::TermMismatch)),
            "expected TermMismatch from kernel, got {err:?}"
        );
    }

    #[test]
    fn negative_2_rejects_state_dropping_migration_in_theory_and_wasm_verification() {
        let mut core = Core::in_memory();
        let h = admit_seats_theory(&mut core).expect("admit Seats theory");

        // Mathematical impossibility theorems are admitted closed theorems in Core.
        assert!(core.by_thm(&h.buggy_migration_violates_preservation).is_some());
        assert!(core.by_thm(&h.buggy_migration_violates_trace_refinement).is_some());

        // Attempting to verify the state-dropping migration Wasm bytes against the exact
        // 16-state migration spec is rejected by the HOL-W kernel.
        let buggy_mig_hash = core
            .put_wasm(&buggy_state_dropping_migrate_narrow_wasm())
            .expect("put buggy migrate wasm");
        let err = prove_narrow_migrate_exact_16(&mut core, &h, buggy_mig_hash, true, SEATS_MIGRATE_FUEL)
            .expect_err("buggy state-dropping migration MUST be rejected by kernel");
        assert!(
            matches!(err, CoreError::Hol(HolError::TermMismatch)),
            "expected TermMismatch from kernel, got {err:?}"
        );
    }

    #[test]
    fn negative_3_rejects_finite_128_step_checks_alone_for_universal_trace_refinement() {
        let mut core = Core::in_memory();
        let h = admit_seats_theory(&mut core).expect("admit Seats theory");

        // Neither the 128-case DetWasm finite check nor the 128-case mathematical step
        // lemma nor the 16-state migration check alone satisfies UniversalTraceRefinement.
        for finite_only in [
            h.seats_bitset_narrow_mod_exact_128,
            h.seats_ref_narrow_mod_exact_128,
            h.seats_bitset_step_128,
            h.seats_ref_step_128,
            h.seats_migrate_narrow_mod_exact_16,
        ] {
            let err = verify_universal_trace_refinement_claim(&core, &h, finite_only)
                .expect_err("finite step checks alone MUST NOT satisfy UniversalTraceRefinement");
            assert!(
                matches!(err, TraceRefinementCheckError::NotUniversallyQuantifiedOverTraces(_)),
                "expected NotUniversallyQuantifiedOverTraces, got {err:?}"
            );
        }
    }
}
