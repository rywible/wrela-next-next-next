import Metatheory.DetWasmRefl
import Metatheory.EqCheckerSpec
import Metatheory.GodelSwitch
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
)

end Metatheory
