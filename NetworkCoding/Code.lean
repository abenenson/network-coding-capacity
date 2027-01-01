module

public import NetworkCoding.Network
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Joint decoding and finite counting

`local_iff_code_on` characterizes which global signals can be implemented with
correct decoding on a specified set. `Code.success_cut` bounds the size of that
set by recording one sink's observations and all undemanded coordinates.
`Code.length_le` is the resulting zero-error bound on block lengths.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Network

/-- A deterministic block code. Alphabet restrictions enter at the counting and
capacity theorems so that operational equations can be used at arbitrary types. -/
structure Code (N : Network) (A : Type) (k l : ℕ) where
  positive : 0 < l
  encode : N.Encoder A k l
  decode : (t : N.Sink) → (N.Incoming (N.sink t) → Word A l) → Word A k

variable {N : Network} {A : Type} {k l : ℕ}

namespace Code

variable (C : N.Code A k l)

/-- All edge words produced by the code. -/
abbrev signals := Encoder.signals C.encode

/-- The observed tuple of a single receiver. -/
def observe (t : N.Sink) (x : N.Input A k) := incoming (C.signals x) (N.sink t)

/-- Inputs for which every sink recovers its requested word simultaneously. -/
def successSet : Set (N.Input A k) :=
  {x | ∀ t, C.decode t (C.observe t x) = x (N.demand t)}

/-- The code succeeds on every input. -/
def ZeroError : Prop := ∀ x, x ∈ C.successSet

/-- Fraction of the independent uniform input tuples decoded jointly. -/
def successFraction [Finite A] : ℝ :=
  (Nat.card C.successSet : ℝ) / Nat.card (N.Input A k)

/-- Locality of the operational signals. -/
theorem local_signals [Nonempty A] : Local C.signals :=
  (local_iff_realizable _).2 ⟨C.encode, rfl⟩

/-- On successful inputs the observations determine the demanded message. -/
theorem demand_eq (t : N.Sink) {x y : N.Input A k} (hx : x ∈ C.successSet)
    (hy : y ∈ C.successSet) (h : C.observe t x = C.observe t y) :
    x (N.demand t) = y (N.demand t) :=
  (hx t).symm.trans ((congrArg (C.decode t) h).trans (hy t))

end Code

/-- On a chosen set of inputs, each demanded word factors through the sink's view. -/
def DecodableOn (f : N.Input A k → N.Signals A l) (S : Set (N.Input A k)) : Prop :=
  ∀ t, Function.FactorsThrough (fun x : S ↦ x.1 (N.demand t))
    (fun x : S ↦ incoming (f x.1) (N.sink t))

/-- Locality on all inputs and decodability on the specified inputs suffice.
Unused observations can be decoded arbitrarily, even when the set is empty. -/
theorem local_iff_code_on [Nonempty A] (hl : 0 < l)
    (f : N.Input A k → N.Signals A l) (S : Set (N.Input A k)) :
    Local f ∧ DecodableOn f S ↔ ∃ C : N.Code A k l, f = C.signals ∧ S ⊆ C.successSet := by
  constructor
  · rintro ⟨hf, hd⟩
    obtain ⟨E, rfl⟩ := (local_iff_realizable f).1 hf
    let D := fun t : N.Sink ↦ Function.extend
      (fun x : S ↦ incoming (E.signals x.1) (N.sink t))
      (fun x : S ↦ x.1 (N.demand t)) (fun _ ↦ Classical.arbitrary (Word A k))
    exact ⟨⟨hl, E, D⟩, rfl, fun x hx t ↦
      (hd t).extend_apply (fun _ ↦ Classical.arbitrary (Word A k)) ⟨x, hx⟩⟩
  · rintro ⟨C, rfl, h⟩
    exact ⟨C.local_signals, fun t x y ↦ C.demand_eq t (h x.2) (h y.2)⟩

namespace Code

variable (C : N.Code A k l) [Finite A]

/-- The success fraction is a probability. -/
theorem successFraction_mem [Nonempty A] : C.successFraction ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : (0 : ℝ) < Nat.card (N.Input A k) := by exact_mod_cast Nat.card_pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).2 ?_⟩
  exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : C.successSet → _)
    Subtype.val_injective

/-- Full uniform success and zero error agree for a finite nonempty alphabet. -/
theorem successFraction_eq_one_iff [Nonempty A] : C.successFraction = 1 ↔ C.ZeroError := by
  have hp : (0 : ℝ) < Nat.card (N.Input A k) := by exact_mod_cast Nat.card_pos
  rw [successFraction, div_eq_one_iff_eq hp.ne', Nat.cast_inj]
  constructor
  · intro h x
    have hb := (Nat.bijective_iff_injective_and_card (Subtype.val : C.successSet → _)).2
      ⟨Subtype.val_injective, h⟩
    obtain ⟨y, rfl⟩ := hb.2 x
    exact y.2
  · intro h
    rw [show C.successSet = Set.univ from Set.eq_univ_of_forall h, Nat.card_univ]

/-- Each successful input can be recovered from the sink observation and
the other source words. Swap in an arbitrary extra word at the demanded
coordinate to express this count without subtraction or division. -/
theorem success_cut (t : N.Sink) :
    Nat.card C.successSet * Nat.card A ^ k ≤
      Nat.card (N.Input A k) * Nat.card A ^ (l * Nat.card (N.Incoming (N.sink t))) := by
  classical
  let record : C.successSet × Word A k →
      N.Input A k × (N.Incoming (N.sink t) → Word A l) :=
    fun p ↦ (Function.update p.1.1 (N.demand t) p.2, C.observe t p.1.1)
  have hinj : Function.Injective record := by
    rintro ⟨x, w⟩ ⟨y, z⟩ h
    have hwords : Function.update x.1 (N.demand t) w =
        Function.update y.1 (N.demand t) z := congrArg Prod.fst h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i = N.demand t
      · subst i
        exact C.demand_eq t x.2 y.2 (congrArg Prod.snd h)
      · simpa [hi] using congrFun hwords i
    · simpa using congrFun hwords (N.demand t)
  simpa only [Nat.card_prod, Input, Word, Nat.card_fun, Nat.card_fin, pow_mul] using
    Nat.card_le_card_of_injective record hinj

/-- One demanded sink bounds the common message length, even when several
sinks request the same message or other sources have no requests. -/
theorem length_le [Nontrivial A] (h : C.ZeroError) (t : N.Sink) :
    k ≤ l * Nat.card (N.Incoming (N.sink t)) := by
  have hs : C.successSet = Set.univ := Set.eq_univ_of_forall h
  have hc := C.success_cut t
  rw [hs, Nat.card_univ] at hc
  exact (pow_le_pow_iff_right₀ (Finite.one_lt_card (α := A))).1
    (le_of_mul_le_mul_left hc Nat.card_pos)

end Code

end NetworkCoding.Network
