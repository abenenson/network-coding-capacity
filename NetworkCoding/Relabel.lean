module

public import NetworkCoding.Code

/-!
# Relabelling the alphabet

Transport a code by an equivalence of alphabets, symbol by symbol. The correspondence
preserves successful tuples, so it applies to both exact and approximate decoding.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Network

variable {N : Network} {A B : Type} {k l : ℕ}

/-- Apply a bijection to all letters in a tuple of blocks. -/
def relabelTuple (e : A ≃ B) (I : Type) (n : ℕ) :
    (I → Word A n) ≃ (I → Word B n) :=
  (Equiv.refl I).arrowCongr ((Equiv.refl (Fin n)).arrowCongr e)

namespace Code

variable (C : N.Code A k l) (e : A ≃ B)

/-- Conjugate every encoder and decoder by the symbol bijection. -/
def relabel : N.Code B k l where
  positive := C.positive
  encode a p := e ∘ C.encode a ((relabelTuple e _ _).symm p.1, (relabelTuple e _ _).symm p.2)
  decode t p := e ∘ C.decode t ((relabelTuple e _ _).symm p)

/-- Relabelling commutes with evaluation, including at intermediate vertices. -/
theorem relabel_signals (x : N.Input A k) :
    (C.relabel e).signals (relabelTuple e _ _ x) = relabelTuple e _ _ (C.signals x) := by
  symm
  apply Encoder.eq_signals
  intro a
  change e ∘ C.signals x a = e ∘ C.encode a
    ((relabelTuple e _ _).symm (relabelTuple e _ _ (view x (C.signals x) a.1.1).1),
     (relabelTuple e _ _).symm (relabelTuple e _ _ (view x (C.signals x) a.1.1).2))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact congrArg (e ∘ ·) (C.encode.solves x a)

/-- The successful tuples correspond exactly. -/
theorem mem_successSet_relabel (x : N.Input A k) :
    relabelTuple e _ _ x ∈ (C.relabel e).successSet ↔ x ∈ C.successSet := by
  apply forall_congr'
  intro t
  unfold observe
  rw [relabel_signals]
  change e ∘ C.decode t ((relabelTuple e _ _).symm (relabelTuple e _ _ (C.observe t x))) =
    e ∘ x (N.demand t) ↔ C.decode t (C.observe t x) = x (N.demand t)
  rw [Equiv.symm_apply_apply]
  exact e.injective.comp_left.eq_iff

/-- Alphabet bijections preserve the probability of joint success. -/
theorem successFraction_relabel [Finite A] [Finite B] :
    (C.relabel e).successFraction = C.successFraction := by
  have h : C.successSet ≃ (C.relabel e).successSet :=
    (relabelTuple e _ _).subtypeEquiv (fun x ↦ (C.mem_successSet_relabel e x).symm)
  rw [successFraction, successFraction, Nat.card_congr h,
    Nat.card_congr (relabelTuple e N.Source k)]

/-- Relabelling an exact code gives another exact code at the same lengths. -/
theorem ZeroError.relabel {C : N.Code A k l} (h : C.ZeroError) (e : A ≃ B) :
    (C.relabel e).ZeroError := by
  intro y
  obtain ⟨x, rfl⟩ := (relabelTuple e N.Source k).surjective y
  exact (C.mem_successSet_relabel e x).2 (h x)

end Code

end NetworkCoding.Network
