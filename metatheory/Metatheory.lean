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
)

export Metatheory.HolCore (
  hol_core_sound
  no_false_derivable
)

end Metatheory
