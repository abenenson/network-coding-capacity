module

public import Mathlib.Algebra.BigOperators.Fin
public import NetworkCoding.Capacity
public import NetworkCoding.Irrational.TwoPair.Graph

@[expose] public section

/-! # A test for finite rational outer bounds

Specify each inequality and the objective by their coefficients.
Neither the elimination procedure nor its conclusion is imported.
-/

namespace NetworkCoding.Targets

def finiteLP (N : Network) : Prop :=
  ∀ (n : ℕ) (ι : Type) [Finite ι] (A : ι → Fin n → ℚ) (b : ι → ℚ) (q : Fin n → ℚ),
    (∀ (X : Type) [Finite X] [Nontrivial X] (k l : ℕ), 0 < k →
      ∀ C : N.Code X k l, C.ZeroError → ∃ x : Fin n → ℝ,
        (∀ i, (∑ j, (A i j : ℝ) * x j) ≤ (b i : ℝ)) ∧ (∑ j, (q j : ℝ) * x j) = C.rate) →
    ∃ x : Fin n → ℝ, (∀ i, (∑ j, (A i j : ℝ) * x j) ≤ (b i : ℝ)) ∧
      N.capacity < ∑ j, (q j : ℝ) * x j

end NetworkCoding.Targets
