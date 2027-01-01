module

public import NetworkCoding.Entropy.Conditioning

/-! Gluing two finite laws along equal images. The shared value is determined by
either coordinate. Given that value the two coordinates are independent. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace NetworkCoding.Entropy

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  {p : A → ℝ} {q : B → ℝ} {f : A → C} {g : B → C}

/-- Sample the left side and then the right side conditional on the overlap.
Division by zero in `given` gives the zero row. -/
def glue (f : A → C) (g : B → C) (p : A → ℝ) (q : B → ℝ) (x : A × B) : ℝ :=
  p x.1 * given g q (f x.1) x.2

omit [Fintype A] [Fintype C] in
theorem glue_nonneg (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (x : A × B) :
    0 ≤ glue f g p q x := mul_nonneg (hp _) (given_nn _ hq _ _)

omit [Fintype A] [Fintype C] in
theorem glue_zero_row {a : A} (h : push g q (f a) = 0) (b : B) :
    glue f g p q (a, b) = 0 := by
  simp [glue, given, h]

omit [Fintype A] [Fintype C] in
theorem glue_agree {x : A × B} (h : 0 < glue f g p q x) : f x.1 = g x.2 := by
  by_contra hn
  simp [glue, given, cells, Ne.symm hn] at h

omit [Fintype C] in
theorem glue_swap (he : push f p = push g q) (a : A) (b : B) :
    glue f g p q (a, b) = glue g f q p (b, a) := by
  by_cases h : f a = g b
  · simp only [glue, given, cells, h, he, ite_true, ← mul_div_assoc, mul_comm]
  · simp [glue, given, cells, h, Ne.symm h]

omit [Fintype C] in
theorem sum_glue (hp : ∀ a, 0 ≤ p a) (he : push f p = push g q) (a : A) :
    ∑ b, glue f g p q (a, b) = p a := by
  rcases (hp a).eq_or_lt with ha | ha
  · simp [glue, ← ha]
  have h : 0 < push g q (f a) := he ▸ ha.trans_le (le_push f hp a)
  simp only [glue, given, ← mul_sum, ← sum_div]
  change p a * (push g q (f a) / push g q (f a)) = _
  rw [div_self h.ne', mul_one]

omit [Fintype C] in
theorem push_fst_glue (hp : ∀ a, 0 ≤ p a) (he : push f p = push g q) :
    push Prod.fst (glue f g p q) = p := by
  funext a
  simp [push, Fintype.sum_prod_type_right, sum_glue hp he]

omit [Fintype C] in
theorem push_snd_glue (hq : ∀ b, 0 ≤ q b) (he : push f p = push g q) :
    push Prod.snd (glue f g p q) = q := by
  funext b
  simp [push, Fintype.sum_prod_type, glue_swap he, sum_glue hq he.symm]

omit [Fintype C] in
theorem mass_glue (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) (he : push f p = push g q) :
    ∑ x, glue f g p q x = 1 := by
  rw [← mass_push Prod.fst, push_fst_glue hp he, hm]

omit [Fintype C] in
private theorem mul_given (hq : ∀ b, 0 ≤ q b) (c : C) (b : B) :
    push g q c * given g q c b = cells g q c b := by
  by_cases h : push g q c = 0
  · by_cases hb : g b = c
    · subst c
      have hz : q b = 0 := le_antisymm ((le_push g hq b).trans_eq h) (hq b)
      simp [h, cells, hz]
    · simp [h, cells, hb]
  exact mul_div_cancel₀ _ h

/-- Gluing adds the two entropies and counts the overlap only once. -/
theorem H_glue (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (he : push f p = push g q) :
    H (glue f g p q) = H p + H q - H (push f p) := by
  let r (a : A) (b : B) := glue f g p q (a, b)
  have h : cond r = cond (cells g q) := by
    simp only [cond, r, glue, row_scale]
    rw [← sum_push f p (fun c ↦ row (given g q c)), he]
    simp only [← row_scale, mul_given hq]
  rw [← show joint r = H (glue f g p q) from joint_eq r]
  rw [chain_rule, h, cond_eq, he, ← add_sub_assoc]
  simp only [r, sum_glue hp he]

end NetworkCoding.Entropy
