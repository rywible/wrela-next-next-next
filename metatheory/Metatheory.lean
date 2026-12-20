import Metatheory.DetWasmRefl
import Metatheory.EqCheckerSpec
import Metatheory.GodelSwitch
import Metatheory.HolCore
import Metatheory.MachineRefinement

namespace Metatheory

-- Re-export primary metatheory theorems at the package root so
-- `lake env leanchecker Metatheory` checks the entire metatheory end to end.

export Metatheory.DetWasmRefl (
  decode_deterministic
  fuel_monotonicity
  evalNarrowBytes_fuel_preserve
  out_of_fuel_zero
  evalNarrowBytes_fuel_bound
  evalNarrowBytes_outOfFuel_exact
  alu_identity_sound
  alu_step_eval_sound
  wasm_eval_reflection_sound
  decodeMemWasm_deterministic
  mem_fuel_monotonicity
  evalMemBytes_fuel_preserve
  mem_out_of_fuel_zero
  evalMemBytes_fuel_bound
  evalMemBytes_outOfFuel_exact
  decodeSimdWasm_deterministic
  simd_fuel_monotonicity
  evalSimdBytes_fuel_preserve
  simd_out_of_fuel_zero
  evalSimdBytes_fuel_bound
  evalSimdBytes_outOfFuel_exact
  v128_extract_splat
)

export Metatheory.EqCheckerSpec (
  eqCheckerCorrectAll_implies_soundAll
  narrow_le_u_lowering
  narrow_gt_u_lowering
  unbound_universal_spec_refuted
  sep_set_0_7_9_correct
  sep_set_1_7_12_correct
  sep_set_1_8_15_correct
  packSwar3_injective
  swar3Op_lane_sound
  swar3Eval_lane_sound
  swar3Eval_eq_iff_equiv
  rule_syntactic_eq_sound
  rule_involution_cancel_sound
  rule_commutative_abelian_sound
  rule_idempotent_mask_sound
  rule_early_exit_probe_sound
  rule_early_exit_probe_0_1_sound
  rule_early_exit_probe_sep079_iff
  swar3_fast_0_7_9_correct_all
  algebraic_swar3_correct_all
)

export Metatheory.GodelSwitch (
  checkSwitch_sound
  checkSwitch_reject_stale_snapshot
  checkSwitch_reject_stale_cursor
  checkSwitch_reject_stale_horizon
  checkSwitch_reject_patch_hash_mismatch
  checkSwitch_reject_forged_digest
  checkSwitch_reject_unverified_migration
  checkSwitch_reject_unsafe_patch
  checkSwitch_reject_tie_or_worse
  wrong_baseline_for_all_horizon
  wrong_baseline_counterexample
  wrong_baseline_tie_rejected
  positive_self_modification_accepted
  stale_snapshot_rejected
  stale_cursor_rejected
  stale_horizon_rejected
  forged_cert_rejected
  forged_bounds_cert_rejected
  unverified_migration_rejected
)

export Metatheory.HolCore (
  hol_core_sound
  no_false_derivable
  holInfinity_sound
  sig_hol_core_sound
  defConst_model_extension
  defConst_conservative
  defType_model_extension
  defType_conservative
  defStep_model_extension
  defExtension_model_extension
  defExtension_conservative
  stateful_hol_sound
  stateful_no_false_derivable
)

export Metatheory.MachineRefinement (
  forward_simulation_trace_refines
  forward_simulation_trace_refines_state
  live_migration_trace_refines
  live_migration_trace_refines_state
  underspec_choose_allows_distinct_refinements
  seats_ref_step_128
  seats_ref_forward_sim
  seats_ref_trace_refines
  seats_bitset_step_128
  seats_bitset_forward_sim
  seats_bitset_trace_refines
  seats_migrate_ref_to_bitset_16
  seats_migrate_preserves_abs
  seats_live_migration_refines
  seats_migrate_bitset_to_ref_16
  seats_migrate_back_preserves_abs
  seats_live_migration_back_refines
  seatsMigrateNarrowMod_exact_16
  seatsBitsetNarrowMod_exact_128
  buggy_double_booking_violates_trace_refinement
  buggy_double_booking_violates_refinement
  buggy_migration_violates_preservation
  buggy_migration_violates_trace_refinement
)

end Metatheory
