namespace Metatheory.WordPolynomial

/-- Polynomial *functions* on the wrapping i32 ring. No bound on the formal degree. -/
inductive IsPoly : (UInt32 → UInt32) → Prop where
  | input : IsPoly (fun x => x)
  | const (a : UInt32) : IsPoly (fun _ => a)
  | add {f g} : IsPoly f → IsPoly g → IsPoly (fun x => f x + g x)
  | sub {f g} : IsPoly f → IsPoly g → IsPoly (fun x => f x - g x)
  | mul {f g} : IsPoly f → IsPoly g → IsPoly (fun x => f x * g x)

/-- Division by a monic linear polynomial needs no inverses in the coefficient ring. -/
private theorem IsPoly.splitAt {f} (hf : IsPoly f) (a : UInt32) :
    ∃ g, IsPoly g ∧ ∀ x, f x = f a + (x - a) * g x := by
  induction hf with
  | input => exact ⟨_, .const 1, fun x => by grind⟩
  | const c => exact ⟨_, .const 0, fun x => by simp⟩
  | @add f g _ _ ihf ihg =>
    obtain ⟨p, hp, ep⟩ := ihf
    obtain ⟨q, hq, eq⟩ := ihg
    exact ⟨_, hp.add hq, fun x => by grind⟩
  | @sub f g _ _ ihf ihg =>
    obtain ⟨p, hp, ep⟩ := ihf
    obtain ⟨q, hq, eq⟩ := ihg
    exact ⟨_, hp.sub hq, fun x => by grind⟩
  | @mul f g _ hg ihf ihg =>
    obtain ⟨p, hp, ep⟩ := ihf
    obtain ⟨q, hq, eq⟩ := ihg
    refine ⟨_, (hp.mul hg).add ((IsPoly.const (f a)).mul hq), fun x => ?_⟩
    have := ep x
    have := eq x
    grind

/-- Falling factorial `(x)ₖ = x(x-1)…(x-k+1)`, evaluated in the word ring. -/
def falling : Nat → UInt32 → UInt32
  | 0, _ => 1
  | k + 1, x => falling k x * (x - UInt32.ofNat k)

private def fact : Nat → UInt32
  | 0 => 1
  | k + 1 => fact k * UInt32.ofNat (k + 1)

private theorem delta (k : Nat) (x : UInt32) :
    falling (k + 1) (x + 1) = falling (k + 1) x + falling k x * UInt32.ofNat (k + 1) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, ih]
    simp only [falling, UInt32.ofNat_add, show UInt32.ofNat 1 = 1 from rfl]
    grind

private theorem diagonal (k : Nat) : falling k (UInt32.ofNat k) = fact k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [UInt32.ofNat_add, show UInt32.ofNat 1 = 1 from rfl, delta, ih, falling, fact]
    simp

/-- `k!` divides every product of k consecutive words. Prove it by finite differences,
not by cancelling factors: even words are zero divisors. -/
private theorem multiple (k : Nat) (x : UInt32) : ∃ c, falling k x = fact k * c := by
  suffices ∀ n : Nat, ∃ c, falling k (UInt32.ofNat n) = fact k * c by
    simpa using this x.toNat
  induction k with
  | zero => exact fun _ => ⟨1, rfl⟩
  | succ k ih =>
    intro n
    induction n with
    | zero =>
      have hz : ∀ i, falling (i + 1) 0 = 0 := by
        intro i
        induction i with
        | zero => rfl
        | succ i hi => rw [falling, hi, UInt32.zero_mul]
      exact ⟨0, by rw [UInt32.mul_zero]; exact hz k⟩
    | succ n hn =>
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := ih n
      refine ⟨a + b, ?_⟩
      rw [UInt32.ofNat_add, show UInt32.ofNat 1 = 1 from rfl, delta, ha, hb, fact]
      grind

/-- The remainder need not be zero, but if `k!` kills it then every `(x)ₖ` does too. -/
private theorem advance {g q : UInt32 → UInt32} (k : Nat)
    (hz : fact k * g (UInt32.ofNat k) = 0)
    (hs : ∀ x, g x = g (UInt32.ofNat k) + (x - UInt32.ofNat k) * q x) (x : UInt32) :
    falling k x * g x = falling (k + 1) x * q x := by
  obtain ⟨c, hc⟩ := multiple k x
  rw [hs x, falling, hc]
  grind

/-- If f vanishes on the first k words, it agrees *as a function* with `(x)ₖ g(x)`.
At each step the constant remainder is annihilated everywhere, not necessarily zero. -/
private theorem factor {f} (hf : IsPoly f) (k : Nat)
    (hz : ∀ i < k, f (UInt32.ofNat i) = 0) :
    ∃ g, IsPoly g ∧ ∀ x, f x = falling k x * g x := by
  induction k with
  | zero => exact ⟨f, hf, by simp [falling]⟩
  | succ k ih =>
    obtain ⟨g, hg, eg⟩ := ih (fun i hi => hz i (by omega))
    have ha := hz k (by omega)
    rw [eg, diagonal] at ha
    obtain ⟨q, hq, eq⟩ := hg.splitAt (UInt32.ofNat k)
    exact ⟨q, hq, fun x => (eg x).trans (advance k ha eq x)⟩

/-- Exact separating set: 34! is zero modulo 2^32. Thus a polynomial difference
vanishing at 0..33 vanishes everywhere, including at inputs with the high bit set. -/
theorem eq_of_agree34 {f g} (hf : IsPoly f) (hg : IsPoly g)
    (h : ∀ i < 34, f (UInt32.ofNat i) = g (UInt32.ofNat i)) : f = g := by
  obtain ⟨q, _, eq⟩ := factor (hf.sub hg) 34 (fun i hi => by simp [h i hi])
  funext x
  obtain ⟨c, hc⟩ := multiple 34 x
  have e := eq x
  rw [hc, show fact 34 = 0 by decide, UInt32.zero_mul, UInt32.zero_mul] at e
  grind

/-- Removing the final probe is unsound even in this fragment: 33! still has a bit left. -/
theorem prefix33_insufficient :
    IsPoly (falling 33) ∧ (∀ i < 33, falling 33 (UInt32.ofNat i) = 0) ∧
    falling 33 33 = 0x80000000 := by
  have hp : ∀ k, IsPoly (falling k) := by
    intro k
    induction k with
    | zero => exact .const 1
    | succ k ih => exact ih.mul (.sub .input (.const (UInt32.ofNat k)))
  refine ⟨hp 33, ?_, by decide⟩
  have hz : ∀ k i : Nat, i < k → falling k (UInt32.ofNat i) = 0 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro i hi
      by_cases he : i = k
      · simp [falling, he]
      · rw [falling, ih i (by omega), UInt32.zero_mul]
  exact hz 33

/-- A monic degree-n presentation can be peeled at any successive choice of centers,
leaving the constant one after n steps. No claim of unique degree for word functions. -/
private def Monic : Nat → (UInt32 → UInt32) → Prop
  | 0, f => ∀ x, f x = 1
  | n + 1, f => ∀ a, ∃ g, Monic n g ∧ ∀ x, f x = f a + (x - a) * g x

private theorem Monic.extend {n f} (h : Monic n f) (r c : UInt32) :
    Monic (n + 1) (fun x => (x - r) * f x + c) := by
  induction n generalizing f c with
  | zero =>
    rw [Monic] at h
    exact fun a => ⟨fun _ => 1, fun _ => rfl, fun x => by simp only [h]; grind⟩
  | succ n ih =>
    intro a
    obtain ⟨g, hg, eg⟩ := h a
    refine ⟨_, ih hg (f a), fun x => ?_⟩
    have := eg x
    grind

private theorem monic_zero {n f} (h : Monic n f) (k : Nat)
    (hz : ∀ x, falling k x * f x = 0) : fact (k + n) = 0 := by
  induction n generalizing k f with
  | zero =>
    rw [Monic] at h
    simpa [diagonal, h] using hz (UInt32.ofNat k)
  | succ n ih =>
    obtain ⟨q, hq, eq⟩ := h (UInt32.ofNat k)
    have ha := hz (UInt32.ofNat k)
    rw [diagonal] at ha
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact ih hq (k + 1) (fun x => (advance k ha eq x).symm.trans (hz x))

/-- No choice of 33 probes suffices. The product of `(x - probe)` fools every probe
but cannot be identically zero: its leading coefficient is 1 and 33! is nonzero. -/
theorem fewer_than_34_insufficient (probes : List UInt32) (h : probes.length < 34) :
    ∃ f, IsPoly f ∧ (∀ x ∈ probes, f x = 0) ∧ ∃ y, f y ≠ 0 := by
  have product (xs : List UInt32) : ∃ f, IsPoly f ∧ Monic xs.length f ∧ ∀ x ∈ xs, f x = 0 := by
    induction xs with
    | nil => exact ⟨_, .const 1, fun _ => rfl, by simp⟩
    | cons r xs ih =>
      obtain ⟨f, hf, hm, hz⟩ := ih
      refine ⟨_, ((IsPoly.input.sub (.const r)).mul hf).add (.const 0), hm.extend r 0, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simp [hz x hx]
  obtain ⟨f, hf, hm, hz⟩ := product probes
  refine ⟨f, hf, hz, ?_⟩
  apply Classical.byContradiction
  intro hnz
  have he : ∀ y, f y = 0 := by simpa using hnz
  have heq := monic_zero hm 0 (by simp [falling, he])
  have hn : ∀ i : Fin 34, fact i.val ≠ 0 := by decide
  exact hn ⟨probes.length, h⟩ (by simpa using heq)

end Metatheory.WordPolynomial
