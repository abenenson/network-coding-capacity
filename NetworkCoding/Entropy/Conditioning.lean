/-
Adapted from entropy-formula-1324 v1.0.0, EntropyFormula1324/ProjectedEntropy/Lengths.lean.
Copyright 2026 Adam Benenson. Apache License 2.0. Extracted only the Finite section,
changed the import and namespace, and generalized the type universes.
-/
module

public import NetworkCoding.Entropy.Maps
public import Mathlib.Algebra.BigOperators.Field

/-! Conditional laws on the fibers of a deterministic map. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace NetworkCoding.Entropy

section Finite
variable {A B : Type*} [Fintype A] [Fintype B]

def cells (f : A → B) (p : A → ℝ) (b : B) (a : A) := if f a = b then p a else 0

theorem cond_eq (f : A → B) (p : A → ℝ) :
    Entropy.cond (cells f p) = H p - H (push f p) := by
  unfold Entropy.cond Entropy.row
  rw [sum_sub_distrib]
  congr 1
  unfold H
  rw [sum_comm]
  simp [cells, apply_ite negMulLog]

def given (f : A → B) (p : A → ℝ) (b : B) (a : A) := cells f p b a / push f p b

omit [Fintype B] in
theorem given_nn (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (b : B) (a : A) :
    0 ≤ given f p b a := by
  apply div_nonneg _ (push_nonneg f hp b)
  unfold cells
  split
  · exact hp a
  · exact le_rfl

omit [Fintype B] in
theorem given_sum (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (b : B) :
    ∑ a, given f p b a ≤ 1 := by
  unfold given
  rw [← sum_div]
  exact div_le_one_of_le₀ le_rfl (push_nonneg f hp b)

omit [Fintype B] in
theorem given_pos (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {a : A} (ha : 0 < p a) :
    0 < given f p (f a) a := by
  simp only [given, cells, ite_true]
  exact div_pos ha (ha.trans_le (le_push f hp a))

theorem given_loss (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) :
    ∑ a, p a * -log (given f p (f a) a) = H p - H (push f p) := by
  rw [H_eq, H_eq, sum_push f p (fun b ↦ log (push f p b)), ← sum_neg_distrib,
    ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases (hp a).eq_or_lt with e | e
  · simp [← e]
  simp only [given, cells, ite_true, log_div e.ne' (e.trans_le (le_push f hp a)).ne']
  ring

theorem injective_sum (f : A → B) (hf : Function.Injective f) (g : B → ℝ)
    (hg : ∀ b, 0 ≤ g b) : ∑ a, g (f a) ≤ ∑ b, g b := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ ↦ hg b)

end Finite

end NetworkCoding.Entropy
