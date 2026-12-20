import Metatheory.DetWasmRefl

namespace Metatheory.MachineRefinement

open Metatheory.DetWasmRefl

-- ============================================================================
-- 1. General Abstract Machines, Underspecification, Trace Refinement & Migration
-- ============================================================================

/-- Abstract specification state machine with an invariant and a relational
    (possibly nondeterministic / underspecified, e.g. `choose`) transition step. -/
structure SpecMachine (S E O : Type) where
  init : S
  inv : S → Prop
  stepRel : S → E → S → O → Prop

/-- Concrete deterministic implementation state machine over representation `R`. -/
structure ImplMachine (R E O : Type) where
  init : R
  step : R → E → R × O

/-- Relational execution of a specification machine across an arbitrary finite event trace. -/
inductive SpecTrace {S E O : Type} (spec : SpecMachine S E O) :
    S → List E → S → List O → Prop where
  | nil (s : S) : SpecTrace spec s [] s []
  | cons {s s' s'' : S} {e : E} {o : O} {es : List E} {os : List O} :
      spec.stepRel s e s' o →
      SpecTrace spec s' es s'' os →
      SpecTrace spec s (e :: es) s'' (o :: os)

/-- An observable output trace is allowed by `spec` on input trace `tr` iff some
    valid specification execution from `spec.init` produces it. -/
def AllowedTrace {S E O : Type} (spec : SpecMachine S E O) (tr : List E) (outs : List O) : Prop :=
  ∃ sEnd, SpecTrace spec spec.init tr sEnd outs

/-- Concatenate two composable specification trace segments. -/
theorem SpecTrace.append {S E O : Type} {spec : SpecMachine S E O}
    {s0 s1 s2 : S} {tr1 tr2 : List E} {outs1 outs2 : List O}
    (h1 : SpecTrace spec s0 tr1 s1 outs1)
    (h2 : SpecTrace spec s1 tr2 s2 outs2) :
    SpecTrace spec s0 (tr1 ++ tr2) s2 (outs1 ++ outs2) := by
  induction h1 with
  | nil _ => exact h2
  | cons hStep _ ih =>
    exact SpecTrace.cons hStep (ih h2)

/-- If every single specification step preserves `spec.inv`, then every finite
    trace preserves `spec.inv`. -/
theorem SpecTrace.preserves_inv {S E O : Type} {spec : SpecMachine S E O}
    (hStepInv : ∀ s e s' o, spec.inv s → spec.stepRel s e s' o → spec.inv s')
    {s0 sEnd : S} {tr : List E} {outs : List O}
    (hTr : SpecTrace spec s0 tr sEnd outs)
    (hInit : spec.inv s0) :
    spec.inv sEnd := by
  induction hTr with
  | nil _ => exact hInit
  | cons hStep _ ih =>
    exact ih (hStepInv _ _ _ _ hInit hStep)

/-- Execute a concrete implementation machine from an arbitrary representation state `r`. -/
def ImplMachine.runFrom {R E O : Type} (impl : ImplMachine R E O) : R → List E → R × List O
  | r, [] => (r, [])
  | r, e :: es =>
    let stepRes := impl.step r e
    let restRes := impl.runFrom stepRes.1 es
    (restRes.1, stepRes.2 :: restRes.2)

/-- Execute a concrete implementation machine from its initial state. -/
def ImplMachine.run {R E O : Type} (impl : ImplMachine R E O) (tr : List E) : R × List O :=
  impl.runFrom impl.init tr

/-- Execute prefix trace `tr1` on `impl1`, migrate the live representation via
    `mig : R1 → R2` at the commit boundary, and continue suffix trace `tr2` on `impl2`. -/
def runWithMigration {R1 R2 E O : Type}
    (impl1 : ImplMachine R1 E O)
    (impl2 : ImplMachine R2 E O)
    (mig : R1 → R2)
    (tr1 tr2 : List E) : R2 × List O :=
  let mid := impl1.run tr1
  let tail := impl2.runFrom (mig mid.1) tr2
  (tail.1, mid.2 ++ tail.2)

/-- Forward simulation witnessing that `impl` refines `spec` under abstraction `abs : R → S`. -/
structure ForwardSimulation {S R E O : Type}
    (spec : SpecMachine S E O)
    (impl : ImplMachine R E O)
    (abs : R → S) : Prop where
  init_eq : abs impl.init = spec.init
  step_sim : ∀ (r : R) (e : E),
    spec.stepRel (abs r) e (abs (impl.step r e).1) (impl.step r e).2

/-- Inductive lemma: forward simulation lifts single-step correspondence to any
    finite trace starting from any representation state `r`. -/
theorem forward_simulation_runFrom {S R E O : Type}
    {spec : SpecMachine S E O}
    {impl : ImplMachine R E O}
    {abs : R → S}
    (sim : ForwardSimulation spec impl abs) :
    ∀ (tr : List E) (r : R),
      SpecTrace spec (abs r) tr (abs (impl.runFrom r tr).1) (impl.runFrom r tr).2
  | [], r => SpecTrace.nil (abs r)
  | e :: es, r => by
    simp only [ImplMachine.runFrom]
    exact SpecTrace.cons (sim.step_sim r e) (forward_simulation_runFrom sim es (impl.step r e).1)

/-- General forward-simulation trace-refinement induction theorem (with final state):
    for EVERY finite event trace `tr` of arbitrary length, `impl` reaches a final
    state whose abstraction matches a valid `spec` trace producing the exact same
    observable output sequence. -/
theorem forward_simulation_trace_refines_state {S R E O : Type}
    {spec : SpecMachine S E O}
    {impl : ImplMachine R E O}
    {abs : R → S}
    (sim : ForwardSimulation spec impl abs)
    (tr : List E) :
    SpecTrace spec spec.init tr (abs (impl.run tr).1) (impl.run tr).2 := by
  unfold ImplMachine.run
  rw [← sim.init_eq]
  exact forward_simulation_runFrom sim tr impl.init

/-- General forward-simulation trace-refinement induction theorem:
    every finite event trace `tr` executed on `impl` yields an observable output
    trace allowed by `spec`. -/
theorem forward_simulation_trace_refines {S R E O : Type}
    {spec : SpecMachine S E O}
    {impl : ImplMachine R E O}
    {abs : R → S}
    (sim : ForwardSimulation spec impl abs)
    (tr : List E) :
    AllowedTrace spec tr (impl.run tr).2 :=
  ⟨abs (impl.run tr).1, forward_simulation_trace_refines_state sim tr⟩

/-- General live-migration preservation theorem (with final state):
    given two verified implementations `impl1` (`abs1`) and `impl2` (`abs2`) of `spec`,
    and a live state migration `mig : R1 → R2` preserving abstraction (`∀ r, abs2 (mig r) = abs1 r`),
    switching from `impl1` to `impl2` at ANY commit boundary after prefix `tr1`
    preserves trace refinement for ALL suffix traces `tr2`. -/
theorem live_migration_trace_refines_state {S R1 R2 E O : Type}
    {spec : SpecMachine S E O}
    {impl1 : ImplMachine R1 E O}
    {impl2 : ImplMachine R2 E O}
    {abs1 : R1 → S}
    {abs2 : R2 → S}
    (mig : R1 → R2)
    (sim1 : ForwardSimulation spec impl1 abs1)
    (sim2 : ForwardSimulation spec impl2 abs2)
    (hmig : ∀ r : R1, abs2 (mig r) = abs1 r)
    (tr1 tr2 : List E) :
    SpecTrace spec spec.init (tr1 ++ tr2)
      (abs2 (runWithMigration impl1 impl2 mig tr1 tr2).1)
      (runWithMigration impl1 impl2 mig tr1 tr2).2 := by
  unfold runWithMigration
  have hPrefix := forward_simulation_trace_refines_state sim1 tr1
  have hSuffix := forward_simulation_runFrom sim2 tr2 (mig (impl1.run tr1).1)
  rw [hmig (impl1.run tr1).1] at hSuffix
  exact SpecTrace.append hPrefix hSuffix

/-- General live-migration preservation theorem:
    switching from `impl1` to `impl2` via an abstraction-preserving `mig` at any
    commit boundary always yields an observable output trace allowed by `spec`. -/
theorem live_migration_trace_refines {S R1 R2 E O : Type}
    {spec : SpecMachine S E O}
    {impl1 : ImplMachine R1 E O}
    {impl2 : ImplMachine R2 E O}
    {abs1 : R1 → S}
    {abs2 : R2 → S}
    (mig : R1 → R2)
    (sim1 : ForwardSimulation spec impl1 abs1)
    (sim2 : ForwardSimulation spec impl2 abs2)
    (hmig : ∀ r : R1, abs2 (mig r) = abs1 r)
    (tr1 tr2 : List E) :
    AllowedTrace spec (tr1 ++ tr2) (runWithMigration impl1 impl2 mig tr1 tr2).2 :=
  ⟨abs2 (runWithMigration impl1 impl2 mig tr1 tr2).1,
   live_migration_trace_refines_state mig sim1 sim2 hmig tr1 tr2⟩

-- ============================================================================
-- 2. Underspecification (`choose`) Illustration: Multiple Refinements of One Spec
-- ============================================================================

/-- Nondeterministic `choose` specification: on `Unit` event, pick any Boolean `b`. -/
def chooseBoolSpec : SpecMachine Unit Unit Bool := {
  init := ()
  inv := fun _ => True
  stepRel := fun _ _ _ _ => True
}

def alwaysFalseImpl : ImplMachine Unit Unit Bool := {
  init := ()
  step := fun _ _ => ((), false)
}

def alwaysTrueImpl : ImplMachine Unit Unit Bool := {
  init := ()
  step := fun _ _ => ((), true)
}

theorem underspec_choose_allows_distinct_refinements (tr : List Unit) :
    AllowedTrace chooseBoolSpec tr (alwaysFalseImpl.run tr).2 ∧
    AllowedTrace chooseBoolSpec tr (alwaysTrueImpl.run tr).2 := by
  have hFalse : ForwardSimulation chooseBoolSpec alwaysFalseImpl id := ⟨rfl, fun _ _ => trivial⟩
  have hTrue : ForwardSimulation chooseBoolSpec alwaysTrueImpl id := ⟨rfl, fun _ _ => trivial⟩
  exact ⟨forward_simulation_trace_refines hFalse tr, forward_simulation_trace_refines hTrue tr⟩

-- ============================================================================
-- 3. Concrete `Seats` Specification (`archive/machines/seats.wrela`)
-- ============================================================================

abbrev Seat := Fin 4
abbrev SeatMask := Fin 16

inductive SeatsEvent where
  | reserve (s : Seat)
  | release (s : Seat)
deriving DecidableEq, Repr, BEq

inductive SeatsReply where
  | booked
  | busy
  | released
deriving DecidableEq, Repr, BEq

/-- Observable output of a `Seats` transition: `(reply, free_view)`. -/
abbrev SeatsObs := SeatsReply × SeatMask

def SeatsReply.toTag : SeatsReply → UInt32
  | .booked => 0
  | .busy => 1
  | .released => 2

def seatInMask (mask : SeatMask) (s : Seat) : Bool :=
  ((mask.val >>> s.val) &&& 1) != 0

def maskSetBit (mask : SeatMask) (s : Seat) : SeatMask :=
  ⟨(mask.val ||| (1 <<< s.val)) % 16, Nat.mod_lt _ (by decide)⟩

def maskClearBit (mask : SeatMask) (s : Seat) : SeatMask :=
  ⟨(mask.val &&& (15 ^^^ (1 <<< s.val))) % 16, Nat.mod_lt _ (by decide)⟩

/-- View equation `view free = Seat.all - taken`. -/
def seatsFreeView (taken : SeatMask) : SeatMask :=
  ⟨(15 ^^^ taken.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- Canonical `Seats` single-step specification semantics. -/
def seatsSpecStep (taken : SeatMask) : SeatsEvent → SeatMask × SeatsObs
  | .reserve s =>
    if seatInMask taken s then
      (taken, (.busy, seatsFreeView taken))
    else
      let nextTaken := maskSetBit taken s
      (nextTaken, (.booked, seatsFreeView nextTaken))
  | .release s =>
    let nextTaken := maskClearBit taken s
    (nextTaken, (.released, seatsFreeView nextTaken))

/-- Abstract `SpecMachine` for `Seats` (`type Seat = 0..3`, `state taken: Set<Seat> = {}`). -/
def seatsSpec : SpecMachine SeatMask SeatsEvent SeatsObs := {
  init := ⟨0, by decide⟩
  inv := fun mask => mask.val < 16
  stepRel := fun s e s' o => seatsSpecStep s e = (s', o)
}

-- ============================================================================
-- 4. Representation Encodings & Concrete `Seats` Implementations (Ref vs Bitset)
-- ============================================================================

/-- Reference representation (`Rep_ref`): 16-bit 4-nibble unpacked slot array
    `slot0 | (slot1 << 4) | (slot2 << 8) | (slot3 << 12)`. -/
def encodeRefWord (m : SeatMask) : UInt32 :=
  let v := UInt32.ofNat m.val
  (v &&& (1 : UInt32))
    ||| (((v >>> (1 : UInt32)) &&& (1 : UInt32)) <<< (4 : UInt32))
    ||| (((v >>> (2 : UInt32)) &&& (1 : UInt32)) <<< (8 : UInt32))
    ||| (((v >>> (3 : UInt32)) &&& (1 : UInt32)) <<< (12 : UInt32))

def absRefWord (w : UInt32) : SeatMask :=
  let m : Nat :=
    (w.toNat &&& 1)
      ||| (((w.toNat >>> 4) &&& 1) <<< 1)
      ||| (((w.toNat >>> 8) &&& 1) <<< 2)
      ||| (((w.toNat >>> 12) &&& 1) <<< 3)
  ⟨m % 16, Nat.mod_lt _ (by decide)⟩

def isValidRepRef (w : UInt32) : Bool :=
  decide (encodeRefWord (absRefWord w) = w)

/-- Well-formed 4-nibble reference state (`16` canonical states). -/
abbrev RepRef := { w : UInt32 // isValidRepRef w = true }

def absRef (r : RepRef) : SeatMask := absRefWord r.val

theorem repRef_eq_encode (r : RepRef) : r.val = encodeRefWord (absRef r) :=
  (of_decide_eq_true r.property).symm

/-- Bitset representation (`Rep_bitset`): 4-bit mask `0..15`. -/
def encodeBitsetWord (m : SeatMask) : UInt32 := UInt32.ofNat m.val

def absBitsetWord (w : UInt32) : SeatMask :=
  ⟨(w.toNat &&& 15) % 16, Nat.mod_lt _ (by decide)⟩

def isValidRepBitset (w : UInt32) : Bool :=
  decide (w < (16 : UInt32))

/-- Well-formed 4-bit bitset state (`16` canonical states). -/
abbrev RepBitset := { w : UInt32 // isValidRepBitset w = true }

def absBitset (r : RepBitset) : SeatMask := absBitsetWord r.val

private theorem ui32_mod_lt16_eq (w : UInt32) (h : w < (16 : UInt32)) :
    UInt32.ofNat ((w.toNat &&& 15) % 16) = w := by
  have hlt : w.toNat < 16 := h
  have hval : (w.toNat &&& 15) % 16 = w.toNat := by
    revert hlt
    generalize w.toNat = n
    intro hlt
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | n + 16 => omega
  rw [hval]
  exact UInt32.ofNat_toNat

theorem repBitset_eq_encode (r : RepBitset) : r.val = encodeBitsetWord (absBitset r) := by
  unfold encodeBitsetWord absBitset absBitsetWord
  have hlt : r.val < (16 : UInt32) := of_decide_eq_true r.property
  exact (ui32_mod_lt16_eq r.val hlt).symm

-- Reference implementation step (explicit 4-slot scan matching `lower_seats_reference`).
private def refSlotAt (w : UInt32) (i : Nat) : UInt32 :=
  (w >>> UInt32.ofNat (i * 4)) &&& (1 : UInt32)

private def refScanTaken (w : UInt32) (seat : Nat) : Nat → Bool → Bool
  | 0, acc => acc
  | k + 1, acc =>
    let idx := 3 - k
    let acc' := if idx == seat && refSlotAt w idx != (0 : UInt32) then true else acc
    refScanTaken w seat k acc'

private def refRebuild (w : UInt32) (seat : Nat) (newBit : UInt32) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | k + 1, acc =>
    let idx := 3 - k
    let v := if idx == seat then newBit else refSlotAt w idx
    let acc' := acc ||| (v <<< UInt32.ofNat (idx * 4))
    refRebuild w seat newBit k acc'

private def refScanFree (w : UInt32) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let idx := 3 - k
    let acc' := if refSlotAt w idx == (0 : UInt32) then acc ||| (1 <<< idx) else acc
    refScanFree w k acc'

def seatsRefStepWord (w : UInt32) : SeatsEvent → UInt32 × SeatsObs
  | .reserve s =>
    if refScanTaken w s.val 4 false then
      let free := ⟨refScanFree w 4 0 % 16, Nat.mod_lt _ (by decide)⟩
      (w, (.busy, free))
    else
      let w' := refRebuild w s.val (1 : UInt32) 4 (0 : UInt32)
      let free := ⟨refScanFree w' 4 0 % 16, Nat.mod_lt _ (by decide)⟩
      (w', (.booked, free))
  | .release s =>
    let w' := refRebuild w s.val (0 : UInt32) 4 (0 : UInt32)
    let free := ⟨refScanFree w' 4 0 % 16, Nat.mod_lt _ (by decide)⟩
    (w', (.released, free))

-- Bitset implementation step (O(1) bit ops matching `lower_seats_bitset`).
def seatsBitsetStepWord (w : UInt32) : SeatsEvent → UInt32 × SeatsObs
  | .reserve s =>
    let taken := w &&& (15 : UInt32)
    let bit := (1 : UInt32) <<< UInt32.ofNat s.val
    if (taken &&& bit) != (0 : UInt32) then
      let free := ⟨((15 : UInt32) ^^^ taken).toNat % 16, Nat.mod_lt _ (by decide)⟩
      (taken, (.busy, free))
    else
      let nextTaken := taken ||| bit
      let free := ⟨((15 : UInt32) ^^^ nextTaken).toNat % 16, Nat.mod_lt _ (by decide)⟩
      (nextTaken, (.booked, free))
  | .release s =>
    let taken := w &&& (15 : UInt32)
    let bit := (1 : UInt32) <<< UInt32.ofNat s.val
    let nextTaken := taken &&& ((15 : UInt32) ^^^ bit)
    let free := ⟨((15 : UInt32) ^^^ nextTaken).toNat % 16, Nat.mod_lt _ (by decide)⟩
    (nextTaken, (.released, free))

-- Live state migration functions matching `lower_seats_migrate_*`.
def migrateRefToBitsetWord (r : UInt32) : UInt32 :=
  (r &&& (1 : UInt32))
    ||| (((r >>> (4 : UInt32)) &&& (1 : UInt32)) <<< (1 : UInt32))
    ||| (((r >>> (8 : UInt32)) &&& (1 : UInt32)) <<< (2 : UInt32))
    ||| (((r >>> (12 : UInt32)) &&& (1 : UInt32)) <<< (3 : UInt32))

def migrateBitsetToRefWord (b : UInt32) : UInt32 :=
  (b &&& (1 : UInt32))
    ||| (((b >>> (1 : UInt32)) &&& (1 : UInt32)) <<< (4 : UInt32))
    ||| (((b >>> (2 : UInt32)) &&& (1 : UInt32)) <<< (8 : UInt32))
    ||| (((b >>> (3 : UInt32)) &&& (1 : UInt32)) <<< (12 : UInt32))

-- ============================================================================
-- 5. Exhaustive 128-Case `Seats` Forward Simulation & 16-Case Migration Proofs
--    (Zero sorry, zero native_decide, zero bv_decide)
-- ============================================================================

private def allEvents : List SeatsEvent :=
  (List.finRange 4).map SeatsEvent.reserve ++ (List.finRange 4).map SeatsEvent.release

private theorem mem_allEvents (ev : SeatsEvent) : ev ∈ allEvents := by
  unfold allEvents
  cases ev with
  | reserve s =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
  | release s =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩

private def checkRefCase (m : SeatMask) (ev : SeatsEvent) : Bool :=
  let res := seatsRefStepWord (encodeRefWord m) ev
  isValidRepRef res.1 && decide (seatsSpecStep m ev = (absRefWord res.1, res.2))

private theorem checkRefCase_all_128 :
    ((List.finRange 16).all fun m => allEvents.all fun ev => checkRefCase m ev) = true := by
  decide

/-- Exhaustive 128-case verification of the reference `Seats` step (`16 states × 8 events`). -/
theorem seats_ref_step_128 (m : SeatMask) (ev : SeatsEvent) :
    let res := seatsRefStepWord (encodeRefWord m) ev
    isValidRepRef res.1 = true ∧ seatsSpecStep m ev = (absRefWord res.1, res.2) := by
  have hAll := List.all_eq_true.mp checkRefCase_all_128 m (List.mem_finRange m)
  have hCase := List.all_eq_true.mp hAll ev (mem_allEvents ev)
  unfold checkRefCase at hCase
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCase
  exact hCase

def seatsRefImpl : ImplMachine RepRef SeatsEvent SeatsObs := {
  init := ⟨0, by decide⟩
  step := fun r ev =>
    let res := seatsRefStepWord r.val ev
    have hValid : isValidRepRef res.1 = true := by
      have h := (seats_ref_step_128 (absRef r) ev).1
      simpa [res, ← repRef_eq_encode r] using h
    (⟨res.1, hValid⟩, res.2)
}

/-- Concrete 128-case forward simulation for the `Seats` reference plan. -/
theorem seats_ref_forward_sim : ForwardSimulation seatsSpec seatsRefImpl absRef where
  init_eq := by decide
  step_sim := fun r ev => by
    have h := (seats_ref_step_128 (absRef r) ev).2
    rw [← repRef_eq_encode r] at h
    exact h

/-- Trace refinement for the `Seats` reference plan over ALL finite event traces. -/
theorem seats_ref_trace_refines (tr : List SeatsEvent) :
    AllowedTrace seatsSpec tr (seatsRefImpl.run tr).2 :=
  forward_simulation_trace_refines seats_ref_forward_sim tr

private def checkBitsetCase (m : SeatMask) (ev : SeatsEvent) : Bool :=
  let res := seatsBitsetStepWord (encodeBitsetWord m) ev
  isValidRepBitset res.1 && decide (seatsSpecStep m ev = (absBitsetWord res.1, res.2))

private theorem checkBitsetCase_all_128 :
    ((List.finRange 16).all fun m => allEvents.all fun ev => checkBitsetCase m ev) = true := by
  decide

/-- Exhaustive 128-case verification of the bitset `Seats` step (`16 states × 8 events`). -/
theorem seats_bitset_step_128 (m : SeatMask) (ev : SeatsEvent) :
    let res := seatsBitsetStepWord (encodeBitsetWord m) ev
    isValidRepBitset res.1 = true ∧ seatsSpecStep m ev = (absBitsetWord res.1, res.2) := by
  have hAll := List.all_eq_true.mp checkBitsetCase_all_128 m (List.mem_finRange m)
  have hCase := List.all_eq_true.mp hAll ev (mem_allEvents ev)
  unfold checkBitsetCase at hCase
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCase
  exact hCase

def seatsBitsetImpl : ImplMachine RepBitset SeatsEvent SeatsObs := {
  init := ⟨0, by decide⟩
  step := fun r ev =>
    let res := seatsBitsetStepWord r.val ev
    have hValid : isValidRepBitset res.1 = true := by
      have h := (seats_bitset_step_128 (absBitset r) ev).1
      simpa [res, ← repBitset_eq_encode r] using h
    (⟨res.1, hValid⟩, res.2)
}

/-- Concrete 128-case forward simulation for the `Seats` bitset plan. -/
theorem seats_bitset_forward_sim : ForwardSimulation seatsSpec seatsBitsetImpl absBitset where
  init_eq := by decide
  step_sim := fun r ev => by
    have h := (seats_bitset_step_128 (absBitset r) ev).2
    rw [← repBitset_eq_encode r] at h
    exact h

/-- Trace refinement for the `Seats` bitset plan over ALL finite event traces. -/
theorem seats_bitset_trace_refines (tr : List SeatsEvent) :
    AllowedTrace seatsSpec tr (seatsBitsetImpl.run tr).2 :=
  forward_simulation_trace_refines seats_bitset_forward_sim tr

-- Exhaustive 16-case live migration proofs (`Rep_ref -> Rep_bitset` and `Rep_bitset -> Rep_ref`).

private def checkMigrateFwd (m : SeatMask) : Bool :=
  let out := migrateRefToBitsetWord (encodeRefWord m)
  isValidRepBitset out && decide (absBitsetWord out = m)

private theorem checkMigrateFwd_all_16 :
    ((List.finRange 16).all checkMigrateFwd) = true := by
  decide

theorem seats_migrate_ref_to_bitset_16 (m : SeatMask) :
    isValidRepBitset (migrateRefToBitsetWord (encodeRefWord m)) = true ∧
    absBitsetWord (migrateRefToBitsetWord (encodeRefWord m)) = m := by
  have h := List.all_eq_true.mp checkMigrateFwd_all_16 m (List.mem_finRange m)
  unfold checkMigrateFwd at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

def migrateRefToBitset (r : RepRef) : RepBitset :=
  ⟨migrateRefToBitsetWord r.val, by
    have h := (seats_migrate_ref_to_bitset_16 (absRef r)).1
    simpa [← repRef_eq_encode r] using h⟩

/-- Concrete 16-case abstraction preservation for `migrate : Rep_ref → Rep_bitset`. -/
theorem seats_migrate_preserves_abs (r : RepRef) :
    absBitset (migrateRefToBitset r) = absRef r := by
  have h := (seats_migrate_ref_to_bitset_16 (absRef r)).2
  simpa [migrateRefToBitset, absBitset, ← repRef_eq_encode r] using h

/-- Concrete `Seats` live-migration trace refinement theorem:
    switching from reference plan to bitset plan at ANY commit boundary preserves
    observable trace refinement for ALL prefix and suffix traces. -/
theorem seats_live_migration_refines (tr1 tr2 : List SeatsEvent) :
    AllowedTrace seatsSpec (tr1 ++ tr2)
      (runWithMigration seatsRefImpl seatsBitsetImpl migrateRefToBitset tr1 tr2).2 :=
  live_migration_trace_refines
    migrateRefToBitset
    seats_ref_forward_sim
    seats_bitset_forward_sim
    seats_migrate_preserves_abs
    tr1 tr2

private def checkMigrateBack (m : SeatMask) : Bool :=
  let out := migrateBitsetToRefWord (encodeBitsetWord m)
  isValidRepRef out && decide (absRefWord out = m)

private theorem checkMigrateBack_all_16 :
    ((List.finRange 16).all checkMigrateBack) = true := by
  decide

theorem seats_migrate_bitset_to_ref_16 (m : SeatMask) :
    isValidRepRef (migrateBitsetToRefWord (encodeBitsetWord m)) = true ∧
    absRefWord (migrateBitsetToRefWord (encodeBitsetWord m)) = m := by
  have h := List.all_eq_true.mp checkMigrateBack_all_16 m (List.mem_finRange m)
  unfold checkMigrateBack at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

def migrateBitsetToRef (b : RepBitset) : RepRef :=
  ⟨migrateBitsetToRefWord b.val, by
    have h := (seats_migrate_bitset_to_ref_16 (absBitset b)).1
    simpa [← repBitset_eq_encode b] using h⟩

theorem seats_migrate_back_preserves_abs (b : RepBitset) :
    absRef (migrateBitsetToRef b) = absBitset b := by
  have h := (seats_migrate_bitset_to_ref_16 (absBitset b)).2
  simpa [migrateBitsetToRef, absRef, ← repBitset_eq_encode b] using h

theorem seats_live_migration_back_refines (tr1 tr2 : List SeatsEvent) :
    AllowedTrace seatsSpec (tr1 ++ tr2)
      (runWithMigration seatsBitsetImpl seatsRefImpl migrateBitsetToRef tr1 tr2).2 :=
  live_migration_trace_refines
    migrateBitsetToRef
    seats_bitset_forward_sim
    seats_ref_forward_sim
    seats_migrate_back_preserves_abs
    tr1 tr2

-- ============================================================================
-- 6. Direct Narrow DetWasm Module Verification (`DetWasmRefl` bridge)
-- ============================================================================

private def leBytes32 (w : UInt32) : ByteArray :=
  ByteArray.mk #[
    (w &&& (0xff : UInt32)).toUInt8,
    ((w >>> (8 : UInt32)) &&& (0xff : UInt32)).toUInt8,
    ((w >>> (16 : UInt32)) &&& (0xff : UInt32)).toUInt8,
    ((w >>> (24 : UInt32)) &&& (0xff : UInt32)).toUInt8
  ]

def packSeatsInputWord (rep : UInt32) : SeatsEvent → UInt32
  | .reserve s => (rep &&& (0xffff : UInt32)) ||| (UInt32.ofNat s.val <<< (17 : UInt32))
  | .release s =>
    (rep &&& (0xffff : UInt32)) ||| ((1 : UInt32) <<< (16 : UInt32)) ||| (UInt32.ofNat s.val <<< (17 : UInt32))

def packSeatsOutputWord (nextRep : UInt32) (obs : SeatsObs) : UInt32 :=
  (nextRep &&& (0xffff : UInt32))
    ||| (obs.1.toTag <<< (16 : UInt32))
    ||| (UInt32.ofNat obs.2.val <<< (20 : UInt32))

/-- Exact narrow DetWasm module emitted by `wrela_lower::lower_seats_migrate_ref_to_bitset`. -/
def seatsMigrateNarrowMod : NarrowModule := {
  types := #[{ paramCount := 1, hasResult := true }]
  funcs := #[{
    typeIdx := 0
    paramCount := 1
    hasResult := true
    localCount := 0
    ops := #[
      .localGet 0, .i32Const 1, .alu .i32And,
      .localGet 0, .i32Const 4, .alu .i32ShrU, .i32Const 1, .alu .i32And, .i32Const 1, .alu .i32Shl, .alu .i32Or,
      .localGet 0, .i32Const 8, .alu .i32ShrU, .i32Const 1, .alu .i32And, .i32Const 2, .alu .i32Shl, .alu .i32Or,
      .localGet 0, .i32Const 12, .alu .i32ShrU, .i32Const 1, .alu .i32And, .i32Const 3, .alu .i32Shl, .alu .i32Or,
      .end_
    ]
  }]
  exports := #[{ name := "check", kind := .func, index := 0 }]
}

private theorem seatsMigrateNarrowMod_all_16_bool :
    ((List.finRange 16).all fun m =>
      decide ((evalNarrowBytes seatsMigrateNarrowMod (leBytes32 (encodeRefWord m)) 64).outcome =
        .ok (some (encodeBitsetWord m)))) = true := by
  decide

/-- Machine-checked DetWasm verification of `seatsMigrateNarrowMod` across all 16 states. -/
theorem seatsMigrateNarrowMod_exact_16 (m : SeatMask) :
    (evalNarrowBytes seatsMigrateNarrowMod (leBytes32 (encodeRefWord m)) 64).outcome =
      .ok (some (encodeBitsetWord m)) := by
  have h := List.all_eq_true.mp seatsMigrateNarrowMod_all_16_bool m (List.mem_finRange m)
  exact of_decide_eq_true h

/-- Exact narrow DetWasm module emitted by `wrela_lower::lower_seats_bitset`. -/
def seatsBitsetNarrowMod : NarrowModule := {
  types := #[{ paramCount := 1, hasResult := true }]
  funcs := #[{
    typeIdx := 0
    paramCount := 1
    hasResult := true
    localCount := 4
    ops := #[
      .localGet 0, .i32Const 15, .alu .i32And, .localSet 1,
      .i32Const 1, .localGet 0, .i32Const 17, .alu .i32ShrU, .i32Const 3, .alu .i32And, .alu .i32Shl, .localSet 2,
      .localGet 0, .i32Const 16, .alu .i32ShrU, .i32Const 1, .alu .i32And, .if_ (some 26) 43 false,
      .localGet 1, .i32Const 15, .localGet 2, .alu .i32Xor, .alu .i32And, .localSet 3,
      .i32Const 2, .localSet 4,
      .else_ 43,
      .localGet 1, .localGet 2, .alu .i32And, .if_ (some 35) 42 false,
      .localGet 1, .localSet 3, .i32Const 1, .localSet 4,
      .else_ 42,
      .localGet 1, .localGet 2, .alu .i32Or, .localSet 3, .i32Const 0, .localSet 4,
      .end_, .end_,
      .localGet 3, .localGet 4, .i32Const 16, .alu .i32Shl, .alu .i32Or,
      .i32Const 15, .localGet 3, .alu .i32Xor, .i32Const 20, .alu .i32Shl, .alu .i32Or,
      .end_
    ]
  }]
  exports := #[{ name := "check", kind := .func, index := 0 }]
}

private theorem seatsBitsetNarrowMod_all_128_bool :
    ((List.finRange 16).all fun m =>
      allEvents.all fun ev =>
        let specRes := seatsSpecStep m ev
        decide ((evalNarrowBytes seatsBitsetNarrowMod
          (leBytes32 (packSeatsInputWord (encodeBitsetWord m) ev)) 64).outcome =
          .ok (some (packSeatsOutputWord (encodeBitsetWord specRes.1) specRes.2)))) = true := by
  decide

/-- Machine-checked DetWasm verification of `seatsBitsetNarrowMod` across all 128 `(state, event)` pairs. -/
theorem seatsBitsetNarrowMod_exact_128 (m : SeatMask) (ev : SeatsEvent) :
    let specRes := seatsSpecStep m ev
    (evalNarrowBytes seatsBitsetNarrowMod
      (leBytes32 (packSeatsInputWord (encodeBitsetWord m) ev)) 64).outcome =
      .ok (some (packSeatsOutputWord (encodeBitsetWord specRes.1) specRes.2)) := by
  have h1 := List.all_eq_true.mp seatsBitsetNarrowMod_all_128_bool m (List.mem_finRange m)
  have h2 := List.all_eq_true.mp h1 ev (mem_allEvents ev)
  exact of_decide_eq_true h2

-- ============================================================================
-- 7. Negative Counterexample Theorems (Double-Booking & State-Dropping Migration)
-- ============================================================================

/-- Negative control: double-booking step that ignores `require s in free else Busy`. -/
def buggyDoubleBookingStepWord (w : UInt32) : SeatsEvent → UInt32 × SeatsObs
  | .reserve s =>
    let taken := w &&& (15 : UInt32)
    let bit := (1 : UInt32) <<< UInt32.ofNat s.val
    let nextTaken := taken ||| bit
    let free := ⟨((15 : UInt32) ^^^ nextTaken).toNat % 16, Nat.mod_lt _ (by decide)⟩
    (nextTaken, (.booked, free))
  | .release s =>
    let taken := w &&& (15 : UInt32)
    let bit := (1 : UInt32) <<< UInt32.ofNat s.val
    let nextTaken := taken &&& ((15 : UInt32) ^^^ bit)
    let free := ⟨((15 : UInt32) ^^^ nextTaken).toNat % 16, Nat.mod_lt _ (by decide)⟩
    (nextTaken, (.released, free))

private theorem buggyDoubleBooking_valid (m : SeatMask) (ev : SeatsEvent) :
    isValidRepBitset (buggyDoubleBookingStepWord (encodeBitsetWord m) ev).1 = true := by
  have hAll :
      ((List.finRange 16).all fun m' =>
        allEvents.all fun ev' =>
          isValidRepBitset (buggyDoubleBookingStepWord (encodeBitsetWord m') ev').1) = true := by
    decide
  have h1 := List.all_eq_true.mp hAll m (List.mem_finRange m)
  exact List.all_eq_true.mp h1 ev (mem_allEvents ev)

def buggyDoubleBookingImpl : ImplMachine RepBitset SeatsEvent SeatsObs := {
  init := ⟨0, by decide⟩
  step := fun r ev =>
    let res := buggyDoubleBookingStepWord r.val ev
    have hValid : isValidRepBitset res.1 = true := by
      have h := buggyDoubleBooking_valid (absBitset r) ev
      simpa [res, ← repBitset_eq_encode r] using h
    (⟨res.1, hValid⟩, res.2)
}

private def doubleReserveSeat0 : List SeatsEvent :=
  [.reserve ⟨0, by decide⟩, .reserve ⟨0, by decide⟩]

/-- Negative counterexample 1a: the double-booking implementation produces a disallowed
    trace (`[booked, booked]`) on `[reserve 0, reserve 0]`. -/
theorem buggy_double_booking_violates_trace_refinement :
    ¬ AllowedTrace seatsSpec doubleReserveSeat0 (buggyDoubleBookingImpl.run doubleReserveSeat0).2 := by
  have hRun : (buggyDoubleBookingImpl.run doubleReserveSeat0).2 =
      [(.booked, ⟨14, by decide⟩), (.booked, ⟨14, by decide⟩)] := by decide
  rw [hRun]
  rintro ⟨sEnd, hTr⟩
  cases hTr with
  | cons h1 hRest =>
    cases hRest with
    | cons h2 hNil =>
      have hStep1 : seatsSpecStep ⟨0, by decide⟩ (.reserve ⟨0, by decide⟩) =
          (⟨1, by decide⟩, (.booked, ⟨14, by decide⟩)) := by decide
      have hStep2 : seatsSpecStep ⟨1, by decide⟩ (.reserve ⟨0, by decide⟩) =
          (⟨1, by decide⟩, (.busy, ⟨14, by decide⟩)) := by decide
      unfold seatsSpec at h1 h2
      dsimp only at h1 h2
      rw [hStep1] at h1
      injection h1 with hs1 _
      subst hs1
      rw [hStep2] at h2
      injection h2 with _ ho2
      cases ho2

/-- Negative counterexample 1b: NO abstraction function `abs` can witness a forward
    simulation from `buggyDoubleBookingImpl` to `seatsSpec`. -/
theorem buggy_double_booking_violates_refinement :
    ¬ ∃ abs, ForwardSimulation seatsSpec buggyDoubleBookingImpl abs := by
  rintro ⟨abs, hSim⟩
  exact buggy_double_booking_violates_trace_refinement
    (forward_simulation_trace_refines hSim doubleReserveSeat0)

/-- Negative control: state-dropping migration that omits seat 3. -/
def buggyStateDroppingMigrateWord (r : UInt32) : UInt32 :=
  (r &&& (1 : UInt32))
    ||| (((r >>> (4 : UInt32)) &&& (1 : UInt32)) <<< (1 : UInt32))
    ||| (((r >>> (8 : UInt32)) &&& (1 : UInt32)) <<< (2 : UInt32))

private theorem buggyMigrate_valid (m : SeatMask) :
    isValidRepBitset (buggyStateDroppingMigrateWord (encodeRefWord m)) = true := by
  have hAll :
      ((List.finRange 16).all fun m' =>
        isValidRepBitset (buggyStateDroppingMigrateWord (encodeRefWord m'))) = true := by
    decide
  exact List.all_eq_true.mp hAll m (List.mem_finRange m)

def buggyStateDroppingMigrate (r : RepRef) : RepBitset :=
  ⟨buggyStateDroppingMigrateWord r.val, by
    have h := buggyMigrate_valid (absRef r)
    simpa [← repRef_eq_encode r] using h⟩

/-- Negative counterexample 2a: the state-dropping migration violates abstraction
    preservation at `taken = {3}` (`mask = 8`). -/
theorem buggy_migration_violates_preservation :
    ¬ (∀ r : RepRef, absBitset (buggyStateDroppingMigrate r) = absRef r) := by
  intro hAll
  let rSeat3 : RepRef := ⟨encodeRefWord ⟨8, by decide⟩, by decide⟩
  have hEq := hAll rSeat3
  have hNe : absBitset (buggyStateDroppingMigrate rSeat3) ≠ absRef rSeat3 := by decide
  exact hNe hEq

private def reserveSeat3 : List SeatsEvent := [.reserve ⟨3, by decide⟩]

/-- Negative counterexample 2b: migrating with `buggyStateDroppingMigrate` after
    `[reserve 3]` causes a live double-booking on suffix `[reserve 3]`, violating
    trace refinement. -/
theorem buggy_migration_violates_trace_refinement :
    ¬ AllowedTrace seatsSpec (reserveSeat3 ++ reserveSeat3)
      (runWithMigration seatsRefImpl seatsBitsetImpl buggyStateDroppingMigrate
        reserveSeat3 reserveSeat3).2 := by
  have hRun :
      (runWithMigration seatsRefImpl seatsBitsetImpl buggyStateDroppingMigrate
        reserveSeat3 reserveSeat3).2 =
      [(.booked, ⟨7, by decide⟩), (.booked, ⟨7, by decide⟩)] := by decide
  rw [hRun]
  rintro ⟨sEnd, hTr⟩
  cases hTr with
  | cons h1 hRest =>
    cases hRest with
    | cons h2 hNil =>
      have hStep1 : seatsSpecStep ⟨0, by decide⟩ (.reserve ⟨3, by decide⟩) =
          (⟨8, by decide⟩, (.booked, ⟨7, by decide⟩)) := by decide
      have hStep2 : seatsSpecStep ⟨8, by decide⟩ (.reserve ⟨3, by decide⟩) =
          (⟨8, by decide⟩, (.busy, ⟨7, by decide⟩)) := by decide
      unfold seatsSpec at h1 h2
      dsimp only at h1 h2
      rw [hStep1] at h1
      injection h1 with hs1 _
      subst hs1
      rw [hStep2] at h2
      injection h2 with _ ho2
      cases ho2

end Metatheory.MachineRefinement
