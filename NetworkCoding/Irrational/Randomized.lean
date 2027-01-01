module

public import NetworkCoding.Irrational.TwoPair

/-!
# Joint success with finite randomness

A seed fixes all private and shared coins, which may be correlated with one another.
The seed is independent of the uniform input, so joint success is the weighted average
of the deterministic success fractions. `GroupNetwork.randomized_success_bound` and
`TwoPair.randomized_success_bound` apply the respective converses to each seed.
-/

public section

namespace NetworkCoding

open GroupNetwork (c)

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (mass : ∑ ω, p ω = 1)
include hp mass

private theorem average_le {f : Ω → ℝ} {B : ℝ} (h : ∀ ω, f ω ≤ B) :
    ∑ ω, p ω * f ω ≤ B := by
  calc
    ∑ ω, p ω * f ω ≤ ∑ ω, p ω * B :=
      Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (hp ω)
    _ = B := by rw [← Finset.sum_mul, mass, one_mul]

variable {A : Type} [Finite A] [Nontrivial A] {k l : ℕ}

namespace GroupNetwork

/-- Joint success on the broadcast network with a finite input-independent seed. -/
theorem randomized_success_bound (C : Ω → graph.Code A k l) :
    ∑ ω, p ω * (C ω).successFraction ≤ (Nat.card A : ℝ) ^ ((l : ℝ) - (27 - c) * k) :=
  average_le p hp mass fun ω ↦ success_bound (C ω)

end GroupNetwork

namespace TwoPair

/-- Joint success on the two-unicast network with a finite input-independent seed. -/
theorem randomized_success_bound (C : Ω → graph.Code A k l) :
    ∑ ω, p ω * (C ω).successFraction ≤ (Nat.card A : ℝ) ^ ((73 + c / 2) * l - 2 * k) :=
  average_le p hp mass fun ω ↦ success_bound (C ω)

end TwoPair

end NetworkCoding
