/-
Adapted from entropy-formula-1324 v1.0.0, EntropyFormula1324/Entropy/Maps.lean.
Copyright 2026 Adam Benenson. Apache License 2.0. Updated module syntax, namespace and import.
-/
module

public import NetworkCoding.Entropy.Finite

/-! Conditioning, finite mixtures and deterministic images. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace NetworkCoding.Entropy

variable {W V U : Type*} [Fintype W] [Fintype V] [Fintype U]

theorem cond_chain (r : W → V → U → ℝ) :
    cond (fun w (x : V × U) => r w x.1 x.2) =
      cond (fun w v => ∑ u, r w v u) + cond (fun x : W × V => r x.1 x.2) := by
  unfold cond
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  unfold row
  rw [← joint_eq (r w), Fintype.sum_prod_type, chain_rule]
  unfold cond row
  ring

theorem cond_drop {r : W → V → U → ℝ} (hr : ∀ w v u, 0 ≤ r w v u) :
    cond (fun x : W × V => r x.1 x.2) ≤ cond (fun w u => ∑ v, r w v u) := by
  unfold cond
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun w _ => sum_row_le (hr w)

theorem cond_subadditive {r : W → V → U → ℝ} (hr : ∀ w v u, 0 ≤ r w v u) :
    cond (fun w (x : V × U) => r w x.1 x.2) ≤
      cond (fun w v => ∑ u, r w v u) + cond (fun w u => ∑ v, r w v u) := by
  rw [cond_chain r]
  exact add_le_add le_rfl (cond_drop hr)

theorem row_mix {a : W → ℝ} {p : W → V → ℝ} (ha : ∀ w, 0 ≤ a w)
    (hp : ∀ w v, 0 ≤ p w v) :
    ∑ w, a w * row (p w) ≤ row (fun v => ∑ w, a w * p w v) := by
  simpa only [row_scale] using
    sum_row_le (r := fun w v => a w * p w v) (fun w v => mul_nonneg (ha w) (hp w v))

theorem H_mix {a : W → ℝ} {p : W → V → ℝ} (ha : ∀ w, 0 ≤ a w)
    (ha' : ∑ w, a w = 1) (hp : ∀ w v, 0 ≤ p w v) (hp' : ∀ w, ∑ v, p w v = 1) :
    ∑ w, a w * H (p w) ≤ H (fun v => ∑ w, a w * p w v) := by
  have hs : ∑ v, ∑ w, a w * p w v = 1 := by
    rw [sum_comm]
    simp only [← mul_sum, hp', mul_one, ha']
  simpa only [row, hp', hs, negMulLog_one, sub_zero] using row_mix ha hp

theorem cond_mix {a : W → ℝ} {p : W → V → U → ℝ} (ha : ∀ w, 0 ≤ a w)
    (hp : ∀ w v u, 0 ≤ p w v u) :
    ∑ w, a w * cond (p w) ≤ cond (fun v u => ∑ w, a w * p w v u) := by
  simp only [cond, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun v _ => row_mix ha (p := fun w => p w v) (fun w => hp w v)

/-- Law of a deterministic image. -/
def push (f : W → V) (p : W → ℝ) (v : V) : ℝ := ∑ w, if f w = v then p w else 0

omit [Fintype V] in
theorem push_nonneg (f : W → V) {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (v : V) :
    0 ≤ push f p v := by
  unfold push
  refine sum_nonneg fun w _ => ?_
  split
  · exact hp w
  exact le_rfl

theorem sum_push (f : W → V) (p : W → ℝ) (g : V → ℝ) :
    ∑ v, push f p v * g v = ∑ w, p w * g (f w) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem mass_push (f : W → V) (p : W → ℝ) : ∑ v, push f p v = ∑ w, p w := by
  simpa using sum_push f p (fun _ => 1)

omit [Fintype V] in
theorem le_push (f : W → V) {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (w : W) :
    p w ≤ push f p (f w) := by
  have hn (i : W) (_ : i ∈ univ) : 0 ≤ if f i = f w then p i else 0 := by
    split
    · exact hp i
    exact le_rfl
  simpa [push] using single_le_sum hn (mem_univ w)

theorem H_push_le (f : W → V) {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) :
    H (push f p) ≤ H p := by
  rw [H_eq, H_eq, neg_le_neg_iff, sum_push f p (fun v => log (push f p v))]
  refine sum_le_sum fun w _ => ?_
  rcases (hp w).eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log h (le_push f hp w)) h.le

/-- Recovery is required only at letters of positive probability. -/
theorem push_recover (f : W → V) (g : V → W) {p : W → ℝ} (hp : ∀ w, 0 ≤ p w)
    (h : ∀ w, 0 < p w → g (f w) = w) : push g (push f p) = p := by
  funext w
  calc
    _ = ∑ i, p i * (if g (f i) = w then 1 else 0) := by
      simpa [push, mul_ite] using sum_push f p (fun v => if g v = w then 1 else 0)
    _ = ∑ i, if i = w then p i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      simp [h i hi, mul_ite]
    _ = _ := by simp

theorem H_push_eq (f : W → V) (g : V → W) {p : W → ℝ} (hp : ∀ w, 0 ≤ p w)
    (h : ∀ w, 0 < p w → g (f w) = w) : H (push f p) = H p := by
  refine le_antisymm (H_push_le f hp) ?_
  simpa only [push_recover f g hp h] using H_push_le g (push_nonneg f hp)

end NetworkCoding.Entropy
