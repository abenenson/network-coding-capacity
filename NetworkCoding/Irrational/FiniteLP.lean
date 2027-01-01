module

public import NetworkCoding.FiniteLP
public import NetworkCoding.Irrational.GroupNetwork
public import NetworkCoding.Irrational.TwoPair

/-!
# Finite rational linear programs overshoot irrational capacity

`Network.capacity_lt_finiteLP` applies whenever every positive-message
zero-error code has its rate represented by the objective at a feasible
point. The variables may include arbitrary auxiliary coordinates. The two
applications use only the irrationality of the respective capacities.
-/

public section

namespace NetworkCoding

open FiniteLP

variable {n : ℕ} {ι : Type} [Finite ι]

/-- For a network of irrational common capacity, an objective range containing
all positive-message zero-error rates extends strictly above capacity.
The program need not be bounded. -/
theorem Network.capacity_lt_finiteLP (N : Network) (hi : Irrational N.capacity)
    (A : ι → Fin n → ℚ) (b : ι → ℚ) (q : Fin n → ℚ)
    (cover : ∀ (X : Type) [Finite X] [Nontrivial X] (k l : ℕ), 0 < k →
      ∀ C : N.Code X k l, C.ZeroError → ∃ x ∈ feasible A b, eval q x = C.rate) :
    ∃ x ∈ feasible A b, N.capacity < eval q x := by
  by_contra! h
  have hp := lt_of_le_of_ne N.capacity_nonneg hi.ne_zero.symm
  have hs : IsLUB (eval q '' feasible A b) N.capacity := by
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    · intro r hr
      -- A bound on positive-message rates need not explicitly cover rate zero.
      have hm : N.capacity ≤ max 0 r := by
        apply (N.capacity_le_iff _).mpr
        intro X _ _ k l C hc
        cases k with
        | zero => simp [Network.Code.rate]
        | succ k =>
          exact (hr (cover X _ l (Nat.succ_pos k) C hc)).trans (le_max_right _ _)
      exact (le_max_iff.mp hm).resolve_left hp.not_ge
  obtain ⟨_, x, hx, _⟩ := hs.nonempty
  obtain ⟨r, hr⟩ := exists_rat_isGreatest A b q ⟨x, hx⟩ hs.bddAbove
  exact hi ⟨r, hr.isLUB.unique hs⟩

/-- Every finite rational linear program representing the positive-message
zero-error rates of the broadcast network strictly overshoots its capacity. -/
theorem GroupNetwork.capacity_lt_finiteLP
    (A : ι → Fin n → ℚ) (b : ι → ℚ) (q : Fin n → ℚ)
    (cover : ∀ (X : Type) [Finite X] [Nontrivial X] (k l : ℕ), 0 < k →
      ∀ C : GroupNetwork.graph.Code X k l, C.ZeroError →
        ∃ x ∈ feasible A b, eval q x = C.rate) :
    ∃ x ∈ feasible A b, GroupNetwork.graph.capacity < eval q x :=
  GroupNetwork.graph.capacity_lt_finiteLP
    (GroupNetwork.capacity.symm ▸ GroupNetwork.target_irrational) A b q cover

/-- Every finite rational linear program representing the positive-message
zero-error rates of the two-pair network strictly overshoots its capacity. -/
theorem TwoPair.capacity_lt_finiteLP
    (A : ι → Fin n → ℚ) (b : ι → ℚ) (q : Fin n → ℚ)
    (cover : ∀ (X : Type) [Finite X] [Nontrivial X] (k l : ℕ), 0 < k →
      ∀ C : TwoPair.graph.Code X k l, C.ZeroError →
        ∃ x ∈ feasible A b, eval q x = C.rate) :
    ∃ x ∈ feasible A b, TwoPair.graph.capacity < eval q x :=
  TwoPair.graph.capacity_lt_finiteLP
    (TwoPair.capacity.symm ▸ TwoPair.target_irrational) A b q cover

end NetworkCoding
