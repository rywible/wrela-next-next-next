namespace Wrela

abbrev Word := Fin 16
abbrev Program := List Word
abbrev Table := Vector Word 16

-- Instructions and inputs inhabit the same finite domain. A program can
-- therefore compute either an answer or the order in which to try opcodes.
def isa : Vector (String × (Word → Word)) 16 := #v[
  ("inc",  fun x => x + 1),           ("dec",  fun x => x - 1),
  ("not",  fun x => x ^^^ 15),        ("neg",  fun x => 0 - x),
  ("xor1", fun x => x ^^^ 1),         ("xor8", fun x => x ^^^ 8),
  ("rol",  fun x => x <<< 1 ||| x >>> 3), ("ror", fun x => x >>> 1 ||| x <<< 3),
  ("dbl",  fun x => x + x),           ("shr",  fun x => x >>> 1),
  ("lo",   fun x => x &&& 3),         ("hi",   fun x => x &&& 12),
  ("odd",  fun x => x ||| 1),         ("even", fun x => x &&& 14),
  ("mul3", fun x => x * 3),           ("mul5", fun x => x * 5)]

def eval (p : Program) (x : Word) : Word :=
  p.foldl (fun y op => (isa.get op).2 y) x

def table (p : Program) : Table := Vector.ofFn (eval p)

structure Checked (spec : Table) where
  code : Program
  sound : ∀ x, eval code x = spec.get x

def check (spec : Table) (p : Program) : Option (Checked spec) :=
  if h : ∀ x, eval p x = spec.get x then some ⟨p, h⟩ else none

structure Entry where
  spec : Table
  witness : Checked spec

-- An ordering may change which prefix we visit, never delete an instruction.
structure Policy where
  code : Program
  covers : ∀ op : Word, ∃ slot : Word, eval code slot = op

def policy? (p : Program) : Option Policy :=
  if h : ∀ op : Word, ∃ slot : Word, eval p slot = op then some ⟨p, h⟩ else none

def baseline : Policy := ⟨[], fun op => ⟨op, rfl⟩⟩

theorem same_behavior {spec : Table} (a b : Checked spec) :
    ∀ x, eval a.code x = eval b.code x :=
  fun x => (a.sound x).trans (b.sound x).symm

theorem order_covers (p : Policy) (op : Word) :
    ∃ slot, (table p.code).get slot = op := by
  obtain ⟨slot, h⟩ := p.covers op
  exact ⟨slot, (Vector.getElem_ofFn slot.isLt).trans h⟩

end Wrela
