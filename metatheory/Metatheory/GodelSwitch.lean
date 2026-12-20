namespace Metatheory.GodelSwitch

/-!
# Bounded Self-Referential Gödel Switch Gate

Formalizes the continuation-comparing switch gate from `docs/wrela-architecture.md`
and PR-13 of `docs/wrela-roadmap.md`:

  `Authorize(D, s, p) := SafeMigrationAndBehavior(D, s, p)`
                       `∧ rolloutValue D s (.installNow p) > rolloutValue D s .continueCurrentPolicy`

  `checkSwitch D s p cert = .accept → Authorize D s p`

Key properties:
- Both arms start at the exact same snapshot `s` and pay the switch-check cost
  within the finite horizon budget `s.remainingFuel`.
- `continueCurrentPolicy` runs the current archive-hosted Levin/OOPS search
  policy's metered continuation (including pending probes, proof checking, and
  future switches) — **never** a frozen baseline.
- `Patch` supports both worker upgrades (with verified state migration) and
  self-modifications that upgrade the search policy's own enumeration order and
  Levin prior weights.
- Every rollout step consumes strictly positive fuel (`≥ 1`), so starting the
  structural step bound at `fuel` never truncates before fuel runs out (proved
  by `evalRolloutFuel_eq_of_ge` and `evalRollout_unfold`), while keeping the
  semantics directly kernel-reducible without `native_decide`.
-/

/-- An active worker module executing workload jobs. -/
structure Worker where
  workerId : Nat
  costPerJob : Nat
  stateSchema : Nat
  behaviorId : Nat
deriving DecidableEq, Repr, BEq

/-- An archive-hosted Levin/OOPS search policy with an upgradable enumeration
    order and prior weights over candidate IDs in the archive/catalog. -/
structure SearchPolicy where
  policyId : Nat
  order : List Nat
  priorWeights : List Nat
  stepCost : Nat
  searchBudgetCap : Nat
deriving DecidableEq, Repr, BEq

/-- A candidate replacement: either a worker upgrade (with state migration
    witness and optional successor search policy) or a self-modification
    upgrading the search policy's own enumeration order and Levin prior. -/
inductive PatchKind where
  | workerUpgrade (newWorker : Worker) (migrationId : Nat) (nextPolicy : Option SearchPolicy := none)
  | policySelfUpgrade (newPolicy : SearchPolicy)
deriving DecidableEq, Repr, BEq

/-- A candidate patch with explicit declared resource costs. -/
structure Patch where
  patchId : Nat
  kind : PatchKind
  installCost : Nat
  migrationCost : Nat
  proofCheckCost : Nat
deriving DecidableEq, Repr, BEq

/-- Complete decision-point snapshot `s`. -/
structure Snapshot where
  activeWorker : Worker
  activePolicy : SearchPolicy
  appStateHash : Nat
  searchCursor : Nat
  archiveEvidence : List Nat
  remainingFuel : Nat
deriving DecidableEq, Repr, BEq

/-- Fixed deployment model `D`: utility, metered verification/switch costs,
    observable safety contract, migration validator, and candidate catalog. -/
structure Deployment where
  deploymentId : Nat
  specBehaviorId : Nat
  jobReward : Nat
  switchCheckCost : Nat
  baseProofCheckCost : Nat
  validMigration : Nat → Nat → Nat → Bool
  catalog : Nat → Option Patch

/-- The two arms compared at a Gödel switch decision point. -/
inductive SwitchArm where
  | installNow (p : Patch)
  | continueCurrentPolicy
deriving DecidableEq, Repr, BEq

/-- Executable decision returned by `checkSwitch`. -/
inductive SwitchDecision where
  | accept
  | reject
deriving DecidableEq, Repr, BEq

/-- Snapshot-bound switch certificate presented to `checkSwitch`. -/
structure SwitchCert where
  expectedSnapshotId : Nat
  expectedCursor : Nat
  expectedHorizon : Nat
  patchHash : Nat
  migrationVerified : Bool
  provenInstallLowerBound : Nat
  provenContinueUpperBound : Nat
  certDigest : Nat
deriving DecidableEq, Repr, BEq

/-- Deterministic mixing function for structural snapshot/patch/certificate IDs. -/
def mixNat (acc x : Nat) : Nat :=
  (acc * 1315423911 + x + 17) % 18446744073709551557

def mixList (acc : Nat) : List Nat → Nat
  | [] => mixNat acc 0
  | x :: xs => mixList (mixNat acc (x + 1)) xs

def hashWorker (w : Worker) : Nat :=
  mixNat (mixNat (mixNat (mixNat 11 w.workerId) w.costPerJob) w.stateSchema) w.behaviorId

def hashPolicy (pol : SearchPolicy) : Nat :=
  let h0 := mixNat (mixNat (mixNat 23 pol.policyId) pol.stepCost) pol.searchBudgetCap
  let h1 := mixList h0 pol.order
  mixList h1 pol.priorWeights

def snapshotId (s : Snapshot) : Nat :=
  let h0 := mixNat 37 (hashWorker s.activeWorker)
  let h1 := mixNat h0 (hashPolicy s.activePolicy)
  let h2 := mixNat h1 s.appStateHash
  let h3 := mixNat h2 s.searchCursor
  let h4 := mixList h3 s.archiveEvidence
  mixNat h4 s.remainingFuel

def patchHash (p : Patch) : Nat :=
  let hKind := match p.kind with
    | .workerUpgrade w mig nextPol =>
      let hw := mixNat (mixNat 53 (hashWorker w)) mig
      match nextPol with
      | none => mixNat hw 0
      | some pol => mixNat hw (hashPolicy pol + 1)
    | .policySelfUpgrade pol =>
      mixNat 71 (hashPolicy pol)
  mixNat (mixNat (mixNat (mixNat hKind p.patchId) p.installCost) p.migrationCost) p.proofCheckCost

def computeCertDigest
    (D : Deployment)
    (s : Snapshot)
    (p : Patch)
    (migrationVerified : Bool)
    (installLB : Nat)
    (continueUB : Nat) : Nat :=
  let h0 := mixNat (mixNat 97 D.deploymentId) D.specBehaviorId
  let h1 := mixNat h0 (snapshotId s)
  let h2 := mixNat h1 s.searchCursor
  let h3 := mixNat h2 s.remainingFuel
  let h4 := mixNat h3 (patchHash p)
  let h5 := mixNat h4 (if migrationVerified then 1 else 0)
  let h6 := mixNat h5 installLB
  mixNat h6 continueUB

/-- Effective positive switch-check cost (always ≥ 1 for well-founded metering). -/
def Deployment.effSwitchCheckCost (D : Deployment) : Nat :=
  max 1 D.switchCheckCost

/-- Total upfront fuel cost to verify, migrate, and install a patch. -/
def patchApplyCost (p : Patch) : Nat :=
  p.proofCheckCost + p.migrationCost + p.installCost

/-- Well-formedness predicate for an archive-hosted Levin/OOPS search policy:
    positive step cost and one prior weight per candidate in `order`. -/
def PolicyWellFormed (pol : SearchPolicy) : Prop :=
  0 < pol.stepCost ∧ pol.priorWeights.length = pol.order.length

def policyWellFormedBool (pol : SearchPolicy) : Bool :=
  decide (0 < pol.stepCost) && (pol.priorWeights.length == pol.order.length)

theorem policyWellFormedBool_eq_true_iff (pol : SearchPolicy) :
    policyWellFormedBool pol = true ↔ PolicyWellFormed pol := by
  simp [policyWellFormedBool, PolicyWellFormed]

/-- Safety and verified-migration contract for applying `p` from snapshot `s`. -/
def SafeMigrationAndBehavior (D : Deployment) (s : Snapshot) (p : Patch) : Prop :=
  match p.kind with
  | .workerUpgrade newWorker migrationId nextPolicy =>
    newWorker.behaviorId = D.specBehaviorId ∧
    0 < newWorker.costPerJob ∧
    D.validMigration s.activeWorker.stateSchema newWorker.stateSchema migrationId = true ∧
    (∀ pol, nextPolicy = some pol → PolicyWellFormed pol)
  | .policySelfUpgrade newPolicy =>
    s.activeWorker.behaviorId = D.specBehaviorId ∧
    PolicyWellFormed newPolicy

def safePatchBool (D : Deployment) (w : Worker) (p : Patch) : Bool :=
  match p.kind with
  | .workerUpgrade newWorker migrationId nextPolicy =>
    (newWorker.behaviorId == D.specBehaviorId) &&
    decide (0 < newWorker.costPerJob) &&
    D.validMigration w.stateSchema newWorker.stateSchema migrationId &&
    match nextPolicy with
    | none => true
    | some pol => policyWellFormedBool pol
  | .policySelfUpgrade newPolicy =>
    (w.behaviorId == D.specBehaviorId) &&
    policyWellFormedBool newPolicy

theorem safePatchBool_eq_true_iff (D : Deployment) (s : Snapshot) (p : Patch) :
    safePatchBool D s.activeWorker p = true ↔ SafeMigrationAndBehavior D s p := by
  cases hk : p.kind with
  | workerUpgrade newWorker migrationId nextPolicy =>
    cases nextPolicy with
    | none =>
      simp [safePatchBool, SafeMigrationAndBehavior, hk, and_assoc]
    | some pol =>
      simp [safePatchBool, SafeMigrationAndBehavior, hk, policyWellFormedBool_eq_true_iff, and_assoc]
  | policySelfUpgrade newPolicy =>
    simp [safePatchBool, SafeMigrationAndBehavior, hk, policyWellFormedBool_eq_true_iff]

/-- Utility of running the current worker frozen (no further search) for `fuel`. -/
def frozenJobs (D : Deployment) (w : Worker) (fuel : Nat) : Nat :=
  let step := max 1 w.costPerJob
  (fuel / step) * D.jobReward

/-- State transition when installing patch `p` onto `(w, pol, cursor)`. -/
def applyPatchState (w : Worker) (pol : SearchPolicy) (cursor : Nat) (p : Patch) :
    Worker × SearchPolicy × Nat :=
  match p.kind with
  | .workerUpgrade newWorker _ nextPolicy =>
    match nextPolicy with
    | none => (newWorker, pol, cursor)
    | some newPol => (newWorker, newPol, 0)
  | .policySelfUpgrade newPol =>
    (w, newPol, 0)

/-- State transition on the full `Snapshot` after paying check + apply costs. -/
def applyPatchSnapshot (D : Deployment) (s : Snapshot) (p : Patch) : Snapshot :=
  let rem := s.remainingFuel - D.effSwitchCheckCost - patchApplyCost p
  let (w', pol', cursor') := applyPatchState s.activeWorker s.activePolicy s.searchCursor p
  let nextAppHash := match p.kind with
    | .workerUpgrade _ mig _ => mixNat s.appStateHash mig
    | .policySelfUpgrade _ => s.appStateHash
  {
    activeWorker := w'
    activePolicy := pol'
    appStateHash := nextAppHash
    searchCursor := cursor'
    archiveEvidence := p.patchId :: s.archiveEvidence
    remainingFuel := rem
  }

/--
Structurally-recursive metered continuation rollout with explicit step bound `steps`.
Every search probe consumes `max 1 pol.stepCost ≥ 1` fuel, and every nested
switch check consumes `D.effSwitchCheckCost ≥ 1` fuel.
-/
def evalRolloutFuel (D : Deployment) : Nat → Worker → SearchPolicy → Nat → Nat → Nat
  | 0, w, _, _, fuel => frozenJobs D w fuel
  | steps + 1, w, pol, cursor, fuel =>
    if cursor < pol.searchBudgetCap then
      match pol.order[cursor]? with
      | none => frozenJobs D w fuel
      | some candId =>
        let probeCost := max 1 pol.stepCost
        if probeCost ≤ fuel then
          let rem1 := fuel - probeCost
          match D.catalog candId with
          | none =>
            evalRolloutFuel D steps w pol (cursor + 1) rem1
          | some q =>
            let chkCost := D.effSwitchCheckCost
            if chkCost ≤ rem1 then
              let rem2 := rem1 - chkCost
              let contVal := evalRolloutFuel D steps w pol (cursor + 1) rem2
              let appCost := patchApplyCost q
              if safePatchBool D w q && decide (appCost ≤ rem2) then
                let st := applyPatchState w pol (cursor + 1) q
                let instVal := evalRolloutFuel D steps st.1 st.2.1 st.2.2 (rem2 - appCost)
                if instVal > contVal then instVal else contVal
              else
                contVal
            else
              frozenJobs D w rem1
        else
          frozenJobs D w fuel
    else
      frozenJobs D w fuel

/--
Step-bound invariance: because every recursive transition consumes at least 1
unit of fuel, any step bound `s ≥ fuel` produces the exact same rollout value.
-/
theorem evalRolloutFuel_eq_of_ge (D : Deployment) :
    ∀ (fuel s1 s2 : Nat) (w : Worker) (pol : SearchPolicy) (cursor : Nat),
      fuel ≤ s1 → fuel ≤ s2 →
      evalRolloutFuel D s1 w pol cursor fuel = evalRolloutFuel D s2 w pol cursor fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s1 s2 w pol cursor h1 h2
    cases fuel with
    | zero =>
      have hzero : ∀ s, evalRolloutFuel D s w pol cursor 0 = frozenJobs D w 0 := by
        intro s
        cases s with
        | zero => rfl
        | succ k =>
          simp only [evalRolloutFuel]
          split
          · cases pol.order[cursor]? with
            | none => rfl
            | some _ =>
              have hpos : ¬ (max 1 pol.stepCost ≤ 0) := by omega
              simp [hpos]
          · rfl
      rw [hzero s1, hzero s2]
    | succ f =>
      cases s1 with
      | zero => omega
      | succ k1 =>
        cases s2 with
        | zero => omega
        | succ k2 =>
          simp only [evalRolloutFuel]
          split
          · cases pol.order[cursor]? with
            | none => rfl
            | some candId =>
              dsimp only
              split
              · rename_i hProbe
                have hlt1 : f + 1 - max 1 pol.stepCost < f + 1 := by omega
                have hk1 : f + 1 - max 1 pol.stepCost ≤ k1 := by omega
                have hk2 : f + 1 - max 1 pol.stepCost ≤ k2 := by omega
                cases D.catalog candId with
                | none =>
                  exact ih _ hlt1 k1 k2 w pol (cursor + 1) hk1 hk2
                | some q =>
                  dsimp only
                  split
                  · rename_i hChk
                    have hlt2 : f + 1 - max 1 pol.stepCost - D.effSwitchCheckCost < f + 1 := by
                      dsimp only [Deployment.effSwitchCheckCost]; omega
                    have hk1' : f + 1 - max 1 pol.stepCost - D.effSwitchCheckCost ≤ k1 := by
                      dsimp only [Deployment.effSwitchCheckCost]; omega
                    have hk2' : f + 1 - max 1 pol.stepCost - D.effSwitchCheckCost ≤ k2 := by
                      dsimp only [Deployment.effSwitchCheckCost]; omega
                    have hCont := ih _ hlt2 k1 k2 w pol (cursor + 1) hk1' hk2'
                    rw [hCont]
                    split
                    · let st := applyPatchState w pol (cursor + 1) q
                      have hlt3 :
                          f + 1 - max 1 pol.stepCost - D.effSwitchCheckCost - patchApplyCost q < f + 1 := by
                        dsimp only [Deployment.effSwitchCheckCost]; omega
                      have hk1'' :
                          f + 1 - max 1 pol.stepCost - D.effSwitchCheckCost - patchApplyCost q ≤ k1 := by
                        dsimp only [Deployment.effSwitchCheckCost]; omega
                      have hk2'' :
                          f + 1 - max 1 pol.stepCost - D.effSwitchCheckCost - patchApplyCost q ≤ k2 := by
                        dsimp only [Deployment.effSwitchCheckCost]; omega
                      have hInst := ih _ hlt3 k1 k2 st.1 st.2.1 st.2.2 hk1'' hk2''
                      rw [hInst]
                    · rfl
                  · rfl
              · rfl
          · rfl

/-- Metered continuation rollout starting with step bound equal to `fuel`. -/
def evalRollout (D : Deployment) (w : Worker) (pol : SearchPolicy) (cursor : Nat) (fuel : Nat) : Nat :=
  evalRolloutFuel D fuel w pol cursor fuel

/-- Exact one-step unfolding equation for `evalRollout`. -/
theorem evalRollout_unfold (D : Deployment) (w : Worker) (pol : SearchPolicy) (cursor fuel : Nat) :
    evalRollout D w pol cursor fuel =
      if cursor < pol.searchBudgetCap then
        match pol.order[cursor]? with
        | none => frozenJobs D w fuel
        | some candId =>
          let probeCost := max 1 pol.stepCost
          if probeCost ≤ fuel then
            let rem1 := fuel - probeCost
            match D.catalog candId with
            | none => evalRollout D w pol (cursor + 1) rem1
            | some q =>
              let chkCost := D.effSwitchCheckCost
              if chkCost ≤ rem1 then
                let rem2 := rem1 - chkCost
                let contVal := evalRollout D w pol (cursor + 1) rem2
                let appCost := patchApplyCost q
                if safePatchBool D w q && decide (appCost ≤ rem2) then
                  let st := applyPatchState w pol (cursor + 1) q
                  let instVal := evalRollout D st.1 st.2.1 st.2.2 (rem2 - appCost)
                  if instVal > contVal then instVal else contVal
                else
                  contVal
              else
                frozenJobs D w rem1
          else
            frozenJobs D w fuel
      else
        frozenJobs D w fuel := by
  unfold evalRollout
  rw [evalRolloutFuel_eq_of_ge D fuel fuel (fuel + 1) w pol cursor (Nat.le_refl _) (Nat.le_succ _)]
  simp only [evalRolloutFuel]
  split
  · cases pol.order[cursor]? with
    | none => rfl
    | some candId =>
      dsimp only
      split
      · rename_i hProbe
        have hrem1 : fuel - max 1 pol.stepCost ≤ fuel := Nat.sub_le _ _
        cases D.catalog candId with
        | none =>
          exact evalRolloutFuel_eq_of_ge D _ fuel _ w pol (cursor + 1) hrem1 (Nat.le_refl _)
        | some q =>
          dsimp only
          split
          · rename_i hChk
            have hrem2 : fuel - max 1 pol.stepCost - D.effSwitchCheckCost ≤ fuel := by omega
            have hCont :=
              evalRolloutFuel_eq_of_ge D _ fuel _ w pol (cursor + 1) hrem2 (Nat.le_refl _)
            rw [hCont]
            split
            · let st := applyPatchState w pol (cursor + 1) q
              have hrem3 :
                  fuel - max 1 pol.stepCost - D.effSwitchCheckCost - patchApplyCost q ≤ fuel := by
                omega
              have hInst :=
                evalRolloutFuel_eq_of_ge D _ fuel _ st.1 st.2.1 st.2.2 hrem3 (Nat.le_refl _)
              rw [hInst]
            · rfl
          · rfl
      · rfl
  · rfl

/--
Metered finite-horizon rollout value comparing:
- `installNow p`: pays switch check + proof check + migration + install costs,
  switches to `p`, and continues under `p`'s own future search policy;
- `continueCurrentPolicy`: pays switch check cost, stays on the current worker
  and policy, and continues metered search/proof/switch rollout.
-/
def rolloutValue (D : Deployment) (s : Snapshot) (arm : SwitchArm) : Nat :=
  let chk := D.effSwitchCheckCost
  if chk ≤ s.remainingFuel then
    let afterCheck := s.remainingFuel - chk
    match arm with
    | .continueCurrentPolicy =>
      evalRollout D s.activeWorker s.activePolicy s.searchCursor afterCheck
    | .installNow p =>
      let appCost := patchApplyCost p
      if appCost ≤ afterCheck then
        let st := applyPatchState s.activeWorker s.activePolicy s.searchCursor p
        evalRollout D st.1 st.2.1 st.2.2 (afterCheck - appCost)
      else
        0
  else
    0

/-- Semantic switch authorization predicate `Authorize(D, s, p)`. -/
def Authorize (D : Deployment) (s : Snapshot) (p : Patch) : Prop :=
  SafeMigrationAndBehavior D s p ∧
  rolloutValue D s (.installNow p) > rolloutValue D s .continueCurrentPolicy

/--
Executable snapshot-bound Gödel switch gate.
Returns `.accept` only when:
1. Snapshot ID, search cursor, remaining horizon, and patch hash match `cert`.
2. Certificate binding digest matches `computeCertDigest`.
3. Migration is verified and `safePatchBool D s.activeWorker p` holds.
4. Proved lower bound on `installNow p` and upper bound on `continueCurrentPolicy`
   validate against `rolloutValue` and satisfy strict inequality (`UB < LB`).
Ties, stale fields, forged certs, or unverified migrations return `.reject`.
-/
def checkSwitch (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert) : SwitchDecision :=
  let snapOk := cert.expectedSnapshotId == snapshotId s
  let cursorOk := cert.expectedCursor == s.searchCursor
  let horizonOk := cert.expectedHorizon == s.remainingFuel
  let patchOk := cert.patchHash == patchHash p
  let digestOk :=
    cert.certDigest ==
      computeCertDigest D s p cert.migrationVerified
        cert.provenInstallLowerBound cert.provenContinueUpperBound
  let safetyOk := cert.migrationVerified && safePatchBool D s.activeWorker p
  let instVal := rolloutValue D s (.installNow p)
  let contVal := rolloutValue D s .continueCurrentPolicy
  let boundsOk :=
    decide (cert.provenInstallLowerBound ≤ instVal) &&
    decide (contVal ≤ cert.provenContinueUpperBound) &&
    decide (cert.provenContinueUpperBound < cert.provenInstallLowerBound)
  if snapOk && cursorOk && horizonOk && patchOk && digestOk && safetyOk && boundsOk then
    .accept
  else
    .reject

/-- Helper to construct a valid certificate for `(D, s, p)` given lower/upper bounds. -/
def mkSwitchCert
    (D : Deployment)
    (s : Snapshot)
    (p : Patch)
    (migrationVerified : Bool)
    (installLB : Nat)
    (continueUB : Nat) : SwitchCert :=
  {
    expectedSnapshotId := snapshotId s
    expectedCursor := s.searchCursor
    expectedHorizon := s.remainingFuel
    patchHash := patchHash p
    migrationVerified := migrationVerified
    provenInstallLowerBound := installLB
    provenContinueUpperBound := continueUB
    certDigest := computeCertDigest D s p migrationVerified installLB continueUB
  }

/-! ## Main Soundness & General Rejection Theorems -/

/--
**Main soundness theorem**: whenever the executable switch gate `checkSwitch`
accepts `(D, s, p, cert)`, the semantic authorization `Authorize D s p` holds.
-/
theorem checkSwitch_sound
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert) :
    checkSwitch D s p cert = .accept → Authorize D s p := by
  intro hAcc
  unfold checkSwitch at hAcc
  dsimp only at hAcc
  split at hAcc
  · rename_i hCond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ⟨_, hSafe⟩⟩, ⟨⟨hLB, hUB⟩, hStrict⟩⟩
    constructor
    · exact (safePatchBool_eq_true_iff D s p).mp hSafe
    · omega
  · cases hAcc

theorem checkSwitch_reject_stale_snapshot
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : cert.expectedSnapshotId ≠ snapshotId s) :
    checkSwitch D s p cert = .reject := by
  unfold checkSwitch
  have hbeq : (cert.expectedSnapshotId == snapshotId s) = false := beq_false_of_ne h
  simp [hbeq]

theorem checkSwitch_reject_stale_cursor
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : cert.expectedCursor ≠ s.searchCursor) :
    checkSwitch D s p cert = .reject := by
  unfold checkSwitch
  have hbeq : (cert.expectedCursor == s.searchCursor) = false := beq_false_of_ne h
  simp [hbeq]

theorem checkSwitch_reject_stale_horizon
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : cert.expectedHorizon ≠ s.remainingFuel) :
    checkSwitch D s p cert = .reject := by
  unfold checkSwitch
  have hbeq : (cert.expectedHorizon == s.remainingFuel) = false := beq_false_of_ne h
  simp [hbeq]

theorem checkSwitch_reject_patch_hash_mismatch
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : cert.patchHash ≠ patchHash p) :
    checkSwitch D s p cert = .reject := by
  unfold checkSwitch
  have hbeq : (cert.patchHash == patchHash p) = false := beq_false_of_ne h
  simp [hbeq]

theorem checkSwitch_reject_forged_digest
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : cert.certDigest ≠
      computeCertDigest D s p cert.migrationVerified
        cert.provenInstallLowerBound cert.provenContinueUpperBound) :
    checkSwitch D s p cert = .reject := by
  unfold checkSwitch
  have hbeq :
      (cert.certDigest ==
        computeCertDigest D s p cert.migrationVerified
          cert.provenInstallLowerBound cert.provenContinueUpperBound) = false :=
    beq_false_of_ne h
  simp [hbeq]

theorem checkSwitch_reject_unverified_migration
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : cert.migrationVerified = false) :
    checkSwitch D s p cert = .reject := by
  unfold checkSwitch
  simp [h]

theorem checkSwitch_reject_unsafe_patch
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : ¬ SafeMigrationAndBehavior D s p) :
    checkSwitch D s p cert = .reject := by
  cases hDec : checkSwitch D s p cert with
  | reject => rfl
  | accept =>
    exact False.elim (h (checkSwitch_sound D s p cert hDec).1)

theorem checkSwitch_reject_tie_or_worse
    (D : Deployment) (s : Snapshot) (p : Patch) (cert : SwitchCert)
    (h : rolloutValue D s (.installNow p) ≤ rolloutValue D s .continueCurrentPolicy) :
    checkSwitch D s p cert = .reject := by
  cases hDec : checkSwitch D s p cert with
  | reject => rfl
  | accept =>
    have hGt := (checkSwitch_sound D s p cert hDec).2
    omega

/-! ## Concrete Proved Examples -/

section WrongBaselineExample

def wbIncumbentWorker : Worker :=
  { workerId := 10, costPerJob := 10, stateSchema := 0, behaviorId := 1 }

def wbWorkerA : Worker :=
  { workerId := 11, costPerJob := 6, stateSchema := 0, behaviorId := 1 }

def wbWorkerB : Worker :=
  { workerId := 12, costPerJob := 4, stateSchema := 0, behaviorId := 1 }

def wbHaltPolicy : SearchPolicy :=
  { policyId := 0, order := [], priorWeights := [], stepCost := 1, searchBudgetCap := 0 }

def wbPendingBPolicy : SearchPolicy :=
  { policyId := 1, order := [2], priorWeights := [1], stepCost := 15, searchBudgetCap := 1 }

def wbPatchA : Patch :=
  {
    patchId := 1
    kind := .workerUpgrade wbWorkerA 0 (some wbHaltPolicy)
    installCost := 10
    migrationCost := 0
    proofCheckCost := 0
  }

def wbPatchB : Patch :=
  {
    patchId := 2
    kind := .workerUpgrade wbWorkerB 0 (some wbHaltPolicy)
    installCost := 4
    migrationCost := 0
    proofCheckCost := 0
  }

def wbDeployment : Deployment :=
  {
    deploymentId := 1
    specBehaviorId := 1
    jobReward := 1
    switchCheckCost := 1
    baseProofCheckCost := 0
    validMigration := fun oldS newS mig => oldS == newS && mig == 0
    catalog := fun id => if id == 2 then some wbPatchB else none
  }

def wbSnapshot (postCheckHorizon : Nat) : Snapshot :=
  {
    activeWorker := wbIncumbentWorker
    activePolicy := wbPendingBPolicy
    appStateHash := 100
    searchCursor := 0
    archiveEvidence := [10]
    remainingFuel := postCheckHorizon + 1
  }

private theorem wb_installA_value (h : Nat) (hh : 10 ≤ h) :
    rolloutValue wbDeployment (wbSnapshot h) (.installNow wbPatchA) = (h - 10) / 6 := by
  unfold rolloutValue
  dsimp only
  split
  · split
    · dsimp only [wbSnapshot, wbPatchA, applyPatchState]
      rw [show h + 1 - wbDeployment.effSwitchCheckCost - patchApplyCost
            { patchId := 1, kind := .workerUpgrade wbWorkerA 0 (some wbHaltPolicy),
              installCost := 10, migrationCost := 0, proofCheckCost := 0 } = h - 10 by
            dsimp only [wbDeployment, Deployment.effSwitchCheckCost, patchApplyCost]; omega]
      rw [evalRollout_unfold]
      simp [wbHaltPolicy, frozenJobs, wbWorkerA, wbDeployment]
    · rename_i hlt
      exfalso
      dsimp only [wbSnapshot, wbDeployment, Deployment.effSwitchCheckCost, patchApplyCost, wbPatchA] at hlt
      omega
  · rename_i hlt
    exfalso
    dsimp only [wbSnapshot, wbDeployment, Deployment.effSwitchCheckCost] at hlt
    omega

private theorem wb_continue_value (h : Nat) (hh : 20 ≤ h) :
    rolloutValue wbDeployment (wbSnapshot h) .continueCurrentPolicy =
      if (h - 20) / 4 > (h - 16) / 10 then (h - 20) / 4 else (h - 16) / 10 := by
  unfold rolloutValue
  dsimp only
  split
  · dsimp only [wbSnapshot]
    rw [show h + 1 - wbDeployment.effSwitchCheckCost = h by
          dsimp only [wbDeployment, Deployment.effSwitchCheckCost]; omega]
    rw [evalRollout_unfold]
    split
    · have hord : wbPendingBPolicy.order[0]? = some 2 := rfl
      rw [hord]
      dsimp only
      split
      · rw [show h - max 1 wbPendingBPolicy.stepCost = h - 15 by
              dsimp only [wbPendingBPolicy]; omega]
        have hcat : wbDeployment.catalog 2 = some wbPatchB := rfl
        rw [hcat]
        dsimp only
        split
        · rw [show h - 15 - wbDeployment.effSwitchCheckCost = h - 16 by
                dsimp only [wbDeployment, Deployment.effSwitchCheckCost]; omega]
          have hcont : evalRollout wbDeployment wbIncumbentWorker wbPendingBPolicy 1 (h - 16) = (h - 16) / 10 := by
            rw [evalRollout_unfold]
            simp [wbPendingBPolicy, frozenJobs, wbIncumbentWorker, wbDeployment]
          have hsafe : safePatchBool wbDeployment wbIncumbentWorker wbPatchB = true := rfl
          have happ : patchApplyCost wbPatchB = 4 := rfl
          have h4 : 4 ≤ h - 16 := by omega
          have hinst :
              evalRollout wbDeployment wbWorkerB wbHaltPolicy 0 (h - 16 - 4) = (h - 20) / 4 := by
            rw [evalRollout_unfold]
            have hsub20 : h - 16 - 4 = h - 20 := by omega
            simp [wbHaltPolicy, frozenJobs, wbWorkerB, wbDeployment, hsub20]
          split
          · have hinst' :
              evalRollout wbDeployment
                (applyPatchState wbIncumbentWorker wbPendingBPolicy (0 + 1) wbPatchB).1
                (applyPatchState wbIncumbentWorker wbPendingBPolicy (0 + 1) wbPatchB).2.1
                (applyPatchState wbIncumbentWorker wbPendingBPolicy (0 + 1) wbPatchB).2.2
                (h - 16 - patchApplyCost wbPatchB) = (h - 20) / 4 := hinst
            simp only [hcont, hinst']
          · rename_i hfail
            exfalso
            apply hfail
            simp [hsafe, happ, h4]
        · rename_i hlt
          exfalso
          dsimp only [wbDeployment, Deployment.effSwitchCheckCost] at hlt
          omega
      · rename_i hlt
        exfalso
        dsimp only [wbPendingBPolicy] at hlt
        omega
    · rename_i hlt
      exfalso
      dsimp only [wbPendingBPolicy] at hlt
      omega
  · rename_i hlt
    exfalso
    dsimp only [wbSnapshot, wbDeployment, Deployment.effSwitchCheckCost] at hlt
    omega

/--
Parametric generalization of `wrongBaseline` from `docs/wrela-architecture.md`:
for every post-check horizon `h ≥ 60`, candidate A strictly beats the frozen
baseline (`h / 10 < (h - 10) / 6`), yet strictly loses to continuing the
current search policy, so `checkSwitch` rejects A for every certificate.
-/
theorem wrong_baseline_for_all_horizon (h : Nat) (hh : 60 ≤ h) (cert : SwitchCert) :
    frozenJobs wbDeployment wbIncumbentWorker h <
      rolloutValue wbDeployment (wbSnapshot h) (.installNow wbPatchA) ∧
    rolloutValue wbDeployment (wbSnapshot h) (.installNow wbPatchA) <
      rolloutValue wbDeployment (wbSnapshot h) .continueCurrentPolicy ∧
    checkSwitch wbDeployment (wbSnapshot h) wbPatchA cert = .reject := by
  have hA := wb_installA_value h (by omega)
  have hC := wb_continue_value h (by omega)
  have hFrozen : frozenJobs wbDeployment wbIncumbentWorker h = h / 10 := by
    simp [frozenJobs, wbDeployment, wbIncumbentWorker]
  have hLt1 : h / 10 < (h - 10) / 6 := by omega
  have hLt2 : (h - 10) / 6 < (h - 20) / 4 := by omega
  have hLeMax : (h - 20) / 4 ≤ if (h - 20) / 4 > (h - 16) / 10 then (h - 20) / 4 else (h - 16) / 10 := by
    split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hFrozen, hA]; exact hLt1
  · rw [hA, hC]; exact Nat.lt_of_lt_of_le hLt2 hLeMax
  · apply checkSwitch_reject_tie_or_worse
    rw [hA, hC]
    omega

/--
Concrete `wrongBaseline` counterexample at post-check horizon `h = 100`:
frozen baseline completes 10 jobs, candidate A completes 15 jobs (beating the
frozen baseline!), yet continuing the current policy discovers B and completes
20 jobs, so `checkSwitch` rejects A for every certificate and `¬ Authorize`.
-/
theorem wrong_baseline_counterexample (cert : SwitchCert) :
    frozenJobs wbDeployment wbIncumbentWorker 100 = 10 ∧
    rolloutValue wbDeployment (wbSnapshot 100) (.installNow wbPatchA) = 15 ∧
    rolloutValue wbDeployment (wbSnapshot 100) .continueCurrentPolicy = 20 ∧
    checkSwitch wbDeployment (wbSnapshot 100) wbPatchA cert = .reject ∧
    ¬ Authorize wbDeployment (wbSnapshot 100) wbPatchA := by
  have hGen := wrong_baseline_for_all_horizon 100 (by decide) cert
  have hF : frozenJobs wbDeployment wbIncumbentWorker 100 = 10 := by decide
  have hA : rolloutValue wbDeployment (wbSnapshot 100) (.installNow wbPatchA) = 15 := by decide
  have hC : rolloutValue wbDeployment (wbSnapshot 100) .continueCurrentPolicy = 20 := by decide
  refine ⟨hF, hA, hC, hGen.2.2, ?_⟩
  intro hAuth
  have hGt := hAuth.2
  rw [hA, hC] at hGt
  omega

/-- At tie horizon `h = 40` (both arms complete 5 jobs), `checkSwitch` rejects. -/
theorem wrong_baseline_tie_rejected (cert : SwitchCert) :
    rolloutValue wbDeployment (wbSnapshot 40) (.installNow wbPatchA) = 5 ∧
    rolloutValue wbDeployment (wbSnapshot 40) .continueCurrentPolicy = 5 ∧
    checkSwitch wbDeployment (wbSnapshot 40) wbPatchA cert = .reject := by
  have hA : rolloutValue wbDeployment (wbSnapshot 40) (.installNow wbPatchA) = 5 := by decide
  have hC : rolloutValue wbDeployment (wbSnapshot 40) .continueCurrentPolicy = 5 := by decide
  refine ⟨hA, hC, ?_⟩
  apply checkSwitch_reject_tie_or_worse
  rw [hA, hC]
  omega

end WrongBaselineExample

section SelfModificationAndNegativeExamples

def smBaseWorker : Worker :=
  { workerId := 20, costPerJob := 10, stateSchema := 0, behaviorId := 2 }

def smSlowWorker : Worker :=
  { workerId := 21, costPerJob := 10, stateSchema := 0, behaviorId := 2 }

def smUnsafeWorker : Worker :=
  { workerId := 23, costPerJob := 1, stateSchema := 0, behaviorId := 99 }

def smFastWorker : Worker :=
  { workerId := 24, costPerJob := 2, stateSchema := 0, behaviorId := 2 }

def smFastMigratedWorker : Worker :=
  { workerId := 25, costPerJob := 2, stateSchema := 1, behaviorId := 2 }

def smHaltPolicy : SearchPolicy :=
  { policyId := 99, order := [], priorWeights := [], stepCost := 1, searchBudgetCap := 0 }

/-- Unprioritized flat Levin policy: probes dead-end/slow/unsafe candidates
    `[1, 2, 3]` before reaching the fast candidate `4`. -/
def smFlatLevinPolicy : SearchPolicy :=
  {
    policyId := 100
    order := [1, 2, 3, 4]
    priorWeights := [1, 1, 1, 1]
    stepCost := 10
    searchBudgetCap := 4
  }

/-- Archive-adapted OOPS/Levin policy: promotes candidate `4` to the front
    with higher Levin prior weight. -/
def smAdaptiveLevinPolicy : SearchPolicy :=
  {
    policyId := 101
    order := [4, 1, 2, 3]
    priorWeights := [8, 1, 1, 1]
    stepCost := 10
    searchBudgetCap := 4
  }

def smSlowPatch : Patch :=
  {
    patchId := 1
    kind := .workerUpgrade smSlowWorker 0 (some smHaltPolicy)
    installCost := 4
    migrationCost := 0
    proofCheckCost := 1
  }

def smUnsafePatch : Patch :=
  {
    patchId := 3
    kind := .workerUpgrade smUnsafeWorker 0 (some smHaltPolicy)
    installCost := 1
    migrationCost := 0
    proofCheckCost := 0
  }

def smFastWorkerPatch : Patch :=
  {
    patchId := 4
    kind := .workerUpgrade smFastWorker 0 (some smHaltPolicy)
    installCost := 6
    migrationCost := 0
    proofCheckCost := 2
  }

/-- Self-modification patch upgrading the active Levin/OOPS search policy's
    enumeration order and prior weights. -/
def smSelfUpgradePatch : Patch :=
  {
    patchId := 50
    kind := .policySelfUpgrade smAdaptiveLevinPolicy
    installCost := 3
    migrationCost := 0
    proofCheckCost := 2
  }

/-- Schema-changing worker upgrade carrying an invalid migration ID (999). -/
def smBadMigrationPatch : Patch :=
  {
    patchId := 51
    kind := .workerUpgrade smFastMigratedWorker 999 (some smHaltPolicy)
    installCost := 4
    migrationCost := 1
    proofCheckCost := 1
  }

def smDeployment : Deployment :=
  {
    deploymentId := 2
    specBehaviorId := 2
    jobReward := 1
    switchCheckCost := 1
    baseProofCheckCost := 1
    validMigration := fun oldS newS mig =>
      (oldS == newS && mig == 0) || (oldS == 0 && newS == 1 && mig == 42)
    catalog := fun id =>
      if id == 1 then some smSlowPatch
      else if id == 3 then some smUnsafePatch
      else if id == 4 then some smFastWorkerPatch
      else none
  }

def smSnapshot : Snapshot :=
  {
    activeWorker := smBaseWorker
    activePolicy := smFlatLevinPolicy
    appStateHash := 777
    searchCursor := 0
    archiveEvidence := [20, 100]
    remainingFuel := 101
  }

def smValidCert : SwitchCert :=
  mkSwitchCert smDeployment smSnapshot smSelfUpgradePatch true 38 24

/--
Positive self-modification theorem: upgrading the archive-hosted Levin/OOPS
search policy's enumeration order and prior weights yields 38 completed jobs
(after paying check, proof, and install costs) versus 24 jobs under
`continueCurrentPolicy`, so `checkSwitch` accepts and `Authorize` holds.
-/
theorem positive_self_modification_accepted :
    rolloutValue smDeployment smSnapshot (.installNow smSelfUpgradePatch) = 38 ∧
    rolloutValue smDeployment smSnapshot .continueCurrentPolicy = 24 ∧
    checkSwitch smDeployment smSnapshot smSelfUpgradePatch smValidCert = .accept ∧
    Authorize smDeployment smSnapshot smSelfUpgradePatch := by
  have hInst : rolloutValue smDeployment smSnapshot (.installNow smSelfUpgradePatch) = 38 := by
    decide
  have hCont : rolloutValue smDeployment smSnapshot .continueCurrentPolicy = 24 := by
    decide
  have hAcc : checkSwitch smDeployment smSnapshot smSelfUpgradePatch smValidCert = .accept := by
    decide
  exact ⟨hInst, hCont, hAcc, checkSwitch_sound _ _ _ _ hAcc⟩

/-- Negative theorem: stale snapshot (`appStateHash` changed) is rejected. -/
theorem stale_snapshot_rejected :
    let mutatedSnap := { smSnapshot with appStateHash := 778 }
    checkSwitch smDeployment mutatedSnap smSelfUpgradePatch smValidCert = .reject := by
  decide

/-- Negative theorem: stale search cursor (`searchCursor` advanced) is rejected. -/
theorem stale_cursor_rejected :
    let advancedSnap := { smSnapshot with searchCursor := 1 }
    checkSwitch smDeployment advancedSnap smSelfUpgradePatch smValidCert = .reject := by
  decide

/-- Negative theorem: stale remaining horizon (`remainingFuel` changed) is rejected. -/
theorem stale_horizon_rejected :
    let shrunkSnap := { smSnapshot with remainingFuel := 100 }
    checkSwitch smDeployment shrunkSnap smSelfUpgradePatch smValidCert = .reject := by
  decide

/-- Negative theorem: forged certificate (tampered `certDigest`) is rejected. -/
theorem forged_cert_rejected :
    let forgedCert := { smValidCert with certDigest := smValidCert.certDigest + 1 }
    checkSwitch smDeployment smSnapshot smSelfUpgradePatch forgedCert = .reject := by
  decide

/-- Negative theorem: certificate with inflated rollout bounds (even with a
    recomputed digest) is rejected by the gate's bound verification. -/
theorem forged_bounds_cert_rejected :
    let inflatedCert := mkSwitchCert smDeployment smSnapshot smSelfUpgradePatch true 999 0
    checkSwitch smDeployment smSnapshot smSelfUpgradePatch inflatedCert = .reject := by
  decide

/-- Negative theorem: unverified migration (`migrationVerified = false` OR
    schema-changing patch with invalid migration witness) is rejected. -/
theorem unverified_migration_rejected :
    let unverifiedFlagCert :=
      mkSwitchCert smDeployment smSnapshot smSelfUpgradePatch false 38 24
    let badMigCert :=
      mkSwitchCert smDeployment smSnapshot smBadMigrationPatch true 40 24
    checkSwitch smDeployment smSnapshot smSelfUpgradePatch unverifiedFlagCert = .reject ∧
    checkSwitch smDeployment smSnapshot smBadMigrationPatch badMigCert = .reject := by
  constructor <;> decide

end SelfModificationAndNegativeExamples

end Metatheory.GodelSwitch
