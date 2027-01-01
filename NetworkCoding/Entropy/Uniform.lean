module

public import NetworkCoding.Entropy.Conditioning

/-! Uniform laws on finite cells, with entropy in nats. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace NetworkCoding.Entropy

variable {W : Type*} [Fintype W]

/-- Real weights for the uniform distribution on a cell, zero off the cell. -/
def uniform (s : Finset W) (w : W) : ℝ := if w ∈ s then (s.card : ℝ)⁻¹ else 0

omit [Fintype W] in
theorem uniform_nonneg (s : Finset W) (w : W) : 0 ≤ uniform s w := by
  unfold uniform
  split <;> positivity

/-- A nonempty cell carries unit mass. -/
theorem mass_uniform {s : Finset W} (hs : s.Nonempty) : ∑ w, uniform s w = 1 := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [uniform, mul_inv_cancel₀ h]

/-- The entropy of a uniform input restricted to a nonempty cell. -/
theorem H_uniform {s : Finset W} (hs : s.Nonempty) :
    H (uniform s) = log (s.card : ℝ) := by
  rw [H_eq]
  have h (w : W) : uniform s w * log (uniform s w) =
      uniform s w * -log (s.card : ℝ) := by
    by_cases hw : w ∈ s <;> simp [uniform, hw, log_inv]
  simp only [h, ← sum_mul, mass_uniform hs, one_mul, neg_neg]

end NetworkCoding.Entropy
