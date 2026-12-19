import Wrela.Kernel

namespace Wrela

-- This table is just a search hint. Consumers check the program against the
-- requested specification before using it, even if the hint matches exactly.
structure Proposal where
  code : Program
  outputs : Table
  deriving Inhabited

abbrev Search := Policy → Nat → Array Entry → Array Proposal

-- Breadth first from the identity and any archived prefixes. Each attempted
-- program costs one unit, including duplicates. Prefixes are parents, not hits.
def enumerate : Search := fun policy fuel seeds => Id.run do
  if fuel == 0 then return #[]
  let order := table policy.code
  let root := Proposal.mk [] (table [])
  let mut queue := #[root] ++ seeds.map fun entry => Proposal.mk entry.witness.code entry.spec
  for i in [0:fuel-1] do
    let parent := queue[i / 16]!
    let code := parent.code ++ [order.get (Fin.ofNat 16 i)]
    queue := queue.push ⟨code, table code⟩
  return #[root] ++ queue.extract (seeds.size + 1) queue.size

structure Hit (goal : Table) where
  result : Checked goal
  attempt : Nat

-- Prefer the shortest witness; with archive seeds, the shortest need not be first.
def solve (batch : Array Proposal) (goal : Table) : Option (Hit goal) := Id.run do
  let mut best : Option (Hit goal) := none
  for proposal in batch, i in [:batch.size] do
    if proposal.outputs != goal then continue
    if let some prev := best then
      if prev.result.code.length ≤ proposal.code.length then continue
    if let some proof := check goal proposal.code then
      best := some ⟨proof, i + 1⟩
  return best

structure Score where
  solved : Nat := 0
  positions : Nat := 0
  deriving BEq, Repr

def Score.better (a b : Score) : Bool :=
  a.solved > b.solved || (a.solved == b.solved && a.positions < b.positions)

def score (batch : Array Proposal) (goals : Array Table) : Score := Id.run do
  let mut s : Score := {}
  for goal in goals do
    if let some hit := solve batch goal then
      s := ⟨s.solved + 1, s.positions + hit.attempt⟩
  return s

structure Benchmark where
  search : Search
  training : Array Table
  fuel : Nat

-- No candidate inherits another's hits. The scorer owns the budget even if
-- a search implementation proposes more programs than requested.
def Benchmark.run (b : Benchmark) (p : Policy) : Array Proposal :=
  (b.search p b.fuel #[]).take b.fuel

def Benchmark.measure (b : Benchmark) (p : Policy) : Score :=
  score (b.run p) b.training

structure Upgrade (b : Benchmark) (current : Policy) where
  next : Policy
  strict : (b.measure next).better (b.measure current) = true

theorem Upgrade.no_regression {b : Benchmark} {p : Policy} (u : Upgrade b p) :
    (b.measure p).solved ≤ (b.measure u.next).solved := by
  have h := u.strict
  simp [Score.better] at h
  omega

-- The incumbent orders the enumeration of its potential successors. Restart
-- under the first strict improvement instead of continuing in the old order.
def improve (b : Benchmark) (current : Policy) (metaFuel : Nat) :
    Option (Upgrade b current) × Nat := Id.run do
  let incumbent := b.measure current
  let mut tried := 0
  for proposal in (b.search current metaFuel #[]).take metaFuel do
    if proposal.code == current.code then continue
    let some p := policy? proposal.code | continue
    tried := tried + 1
    if h : (b.measure p).better incumbent then return (some ⟨p, h⟩, tried)
  return (none, tried)

end Wrela
