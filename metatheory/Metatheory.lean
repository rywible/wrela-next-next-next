import Metatheory.DetWasmRefl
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

export Metatheory.HolCore (
  hol_core_sound
  no_false_derivable
)

end Metatheory
