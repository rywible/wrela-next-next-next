import Metatheory.DetWasmRefl
import Metatheory.EqCheckerSpec
import Metatheory.HolCore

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

export Metatheory.HolCore (
  hol_core_sound
  no_false_derivable
)

end Metatheory
