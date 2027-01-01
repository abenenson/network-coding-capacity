/-
Adapted from entropy-formula-1324 v1.0.0, EntropyFormula1324/Entropy/Finite.lean.
Copyright 2026 Adam Benenson. Apache License 2.0. Updated module syntax and namespace.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.BigOperators

/-! Finite Shannon entropy in nats. The first index of a conditional array
is the conditioning value. Rows can have zero mass. -/

@[expose] public section
noncomputable section
open Finset Real

namespace NetworkCoding.Entropy

variable {W V : Type*} [Fintype W] [Fintype V]

theorem log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rw [← Real.log_div hb.ne' ha.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]

/-- A row of the log-loss comparison. The correction terms sum to zero. -/
theorem loss_entry {r p q k C : ℝ} (hr : 0 ≤ r) (hp : r ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) (hc : 0 < C) (hd : r ≤ C * q * k) :
    r * (-log k) ≤ r * (log C - log p) + (p * q - r) := by
  rcases hr.eq_or_lt with h | h
  · have hn := mul_nonneg (hr.trans hp) hq
    rw [← h]
    simpa using hn
  have hq' : 0 < q := hq.lt_of_ne (by intro e; rw [← e, mul_zero, zero_mul] at hd; exact h.not_ge hd)
  have hk' : 0 < k := hk.lt_of_ne (by intro e; rw [← e, mul_zero] at hd; exact h.not_ge hd)
  have hp' := h.trans_le hp
  have hl := Real.log_le_log h hd
  rw [Real.log_mul (mul_pos hc hq').ne' hk'.ne', Real.log_mul hc.ne' hq'.ne'] at hl
  have ht := log_tangent h (mul_pos hp' hq')
  rw [Real.log_mul hp'.ne' hq'.ne'] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hl hr]

/-- Dominated log loss, with no stochasticity or strict positivity required of the kernel. -/
theorem dominated_log_loss (R K : W → V → ℝ) (q : V → ℝ) {C : ℝ} (hc : 0 < C)
    (hr : ∀ w v, 0 ≤ R w v) (hk : ∀ w v, 0 ≤ K w v) (hq : ∀ v, 0 ≤ q v)
    (hs : ∑ w, ∑ v, R w v = 1) (ht : ∑ v, q v = 1)
    (hd : ∀ w v, R w v ≤ C * q v * K w v) :
    ∑ w, ∑ v, R w v * (-log (K w v)) ≤
      log C - ∑ w, (∑ v, R w v) * log (∑ v, R w v) := by
  calc
    _ ≤ ∑ w, (∑ v, R w v) * (log C - log (∑ v, R w v)) := by
      apply sum_le_sum
      intro w _
      have he := sum_le_sum (s := univ) fun v _ =>
        loss_entry (hr w v) (single_le_sum (fun u _ => hr w u) (mem_univ v))
          (hq v) (hk w v) hc (hd w v)
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ht, mul_one,
        sub_self, add_zero] at he
      exact he
    _ = _ := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]

/-- Entropy of a finite probability vector, extended to arbitrary real arrays. -/
def H (p : W → ℝ) : ℝ := ∑ w, negMulLog (p w)

/-- Homogeneous entropy of a slice, i.e. mass times entropy after normalization. -/
def row (p : W → ℝ) : ℝ := H p - negMulLog (∑ w, p w)

def joint (r : W → V → ℝ) : ℝ := ∑ w, H (r w)

/-- Entropy of the second coordinate given the first. -/
def cond (r : W → V → ℝ) : ℝ := ∑ w, row (r w)

theorem H_eq (p : W → ℝ) : H p = -∑ w, p w * log (p w) := by
  simp only [H, negMulLog_eq_neg, sum_neg_distrib]

theorem row_eq (p : W → ℝ) :
    row p = ∑ w, p w * (log (∑ i, p i) - log (p w)) := by
  simp only [row, H_eq, negMulLog_eq_neg, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

theorem row_of_sum_one {p : W → ℝ} (h : ∑ w, p w = 1) : row p = H p := by
  simp [row, h]

theorem row_scale (a : ℝ) (p : W → ℝ) :
    row (fun w => a * p w) = a * row p := by
  simp only [row, H, ← mul_sum, negMulLog_mul, sum_add_distrib, ← sum_mul]
  ring

theorem row_normalize (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) :
    row p = (∑ w, p w) * H (fun w => p w / ∑ i, p i) := by
  by_cases h : ∑ i, p i = 0
  · have hz (w : W) : p w = 0 :=
      le_antisymm ((single_le_sum (fun i _ => hp i) (mem_univ w)).trans_eq h) (hp w)
    simp [row, H, hz]
  rw [← row_of_sum_one (p := fun w => p w / ∑ i, p i)
    (by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ h]), ← row_scale]
  simp only [mul_div_cancel₀ _ h]

theorem row_nonneg {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) : 0 ≤ row p := by
  rw [row_eq]
  refine sum_nonneg fun w _ => ?_
  rcases (hp w).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonneg h.le (sub_nonneg.mpr (Real.log_le_log h
    (single_le_sum (fun i _ => hp i) (mem_univ w))))

theorem H_nonneg {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) : 0 ≤ H p :=
  (row_of_sum_one hs) ▸ row_nonneg hp

theorem joint_eq (r : W → V → ℝ) : joint r = H (fun x : W × V => r x.1 x.2) := by
  simp only [joint, H, Fintype.sum_prod_type]

theorem chain_rule (r : W → V → ℝ) :
    joint r = H (fun w => ∑ v, r w v) + cond r := by
  simp only [joint, cond, row, H, sum_sub_distrib]
  ring

theorem cond_nonneg {r : W → V → ℝ} (hr : ∀ w v, 0 ≤ r w v) : 0 ≤ cond r :=
  sum_nonneg fun w _ => row_nonneg (hr w)

theorem continuous_H : Continuous (H (W := W)) := by
  unfold H
  fun_prop

theorem continuous_joint : Continuous (joint (W := W) (V := V)) := by
  unfold joint H
  fun_prop

theorem continuous_cond : Continuous (cond (W := W) (V := V)) := by
  unfold cond row H
  fun_prop

/-- Cross entropy bounds the homogeneous entropy even for deficient reference mass. -/
theorem row_le_cross {p q : W → ℝ} (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hs : ∑ w, q w ≤ 1) (hsupp : ∀ w, 0 < p w → 0 < q w) :
    row p ≤ ∑ w, p w * (-log (q w)) := by
  let m := ∑ i, p i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hp i
  rw [row_eq]
  calc
    _ ≤ ∑ w, (p w * (-log (q w)) + (m * q w - p w)) := by
      refine sum_le_sum fun w _ => ?_
      rcases (hp w).eq_or_lt with h | h
      · rw [← h]
        simpa using mul_nonneg hm (hq w)
      have hm' : 0 < m := h.trans_le (single_le_sum (fun i _ => hp i) (mem_univ w))
      have ht := log_tangent h (mul_pos hm' (hsupp w h))
      rw [Real.log_mul hm'.ne' (hsupp w h).ne'] at ht
      change p w * (log m - log (p w)) ≤ _
      linarith only [ht]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      exact add_le_of_nonpos_right (sub_nonpos.mpr (mul_le_of_le_one_right hm hs))

theorem H_le_cross {p q : W → ℝ} (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    (hq : ∀ w, 0 ≤ q w) (ht : ∑ w, q w ≤ 1) (hsupp : ∀ w, 0 < p w → 0 < q w) :
    H p ≤ ∑ w, p w * (-log (q w)) := by
  rw [← row_of_sum_one hs]
  exact row_le_cross hp hq ht hsupp

/-- A linear upper bound tight at the reference row. -/
theorem row_le_score {p t : W → ℝ} (hp : ∀ w, 0 ≤ p w) (ht : ∀ w, 0 ≤ t w)
    (hsupp : ∀ w, 0 < p w → 0 < t w) :
    row p ≤ ∑ w, p w * (log (∑ i, t i) - log (t w)) := by
  have hm : 0 ≤ ∑ i, t i := sum_nonneg fun i _ => ht i
  have hpos (w : W) (hw : 0 < p w) : 0 < ∑ i, t i :=
    (hsupp w hw).trans_le (single_le_sum (fun i _ => ht i) (mem_univ w))
  have hsum : ∑ w, t w / (∑ i, t i) ≤ 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rcases hm.eq_or_lt with h | h
    · simp [← h]
    exact (mul_inv_cancel₀ h.ne').le
  refine (row_le_cross hp (fun w => div_nonneg (ht w) hm) hsum
    (fun w hw => div_pos (hsupp w hw) (hpos w hw))).trans_eq ?_
  refine sum_congr rfl fun w _ => ?_
  rcases (hp w).eq_or_lt with h | h
  · simp [← h]
  rw [Real.log_div (hsupp w h).ne' (hpos w h).ne', neg_sub]

theorem H_le_log_card (s : Finset W) {p : W → ℝ}
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) (hsupp : ∀ w, 0 < p w → w ∈ s) :
    H p ≤ log s.card := by
  classical
  let t : W → ℝ := fun w => if w ∈ s then 1 else 0
  have ht (w : W) : 0 ≤ t w := by unfold t; split <;> simp
  have ht' (w : W) (hw : 0 < p w) : 0 < t w := by simp [t, hsupp w hw]
  have hlog (w : W) : log (t w) = 0 := by unfold t; split <;> simp
  have hsum : ∑ w, t w = (s.card : ℝ) := by simp [t]
  rw [← row_of_sum_one hs]
  simpa only [hsum, hlog, sub_zero, ← sum_mul, hs, one_mul] using row_le_score hp ht ht'

/-- Forgetting a label can only increase the sum of homogeneous entropies. -/
theorem sum_row_le {r : W → V → ℝ} (hr : ∀ w v, 0 ≤ r w v) :
    ∑ w, row (r w) ≤ row (fun v => ∑ w, r w v) := by
  let t := fun v => ∑ w, r w v
  have ht (v : V) : 0 ≤ t v := sum_nonneg fun w _ => hr w v
  have hs (w : W) (v : V) (h : 0 < r w v) : 0 < t v :=
    h.trans_le (single_le_sum (fun i _ => hr i v) (mem_univ w))
  refine (sum_le_sum (s := univ) fun w _ => row_le_score (hr w) ht (hs w)).trans_eq ?_
  rw [sum_comm, row_eq]
  simp only [← sum_mul, t]

theorem cond_le_H {r : W → V → ℝ} (hr : ∀ w v, 0 ≤ r w v)
    (hs : ∑ w, ∑ v, r w v = 1) : cond r ≤ H (fun v => ∑ w, r w v) := by
  rw [← row_of_sum_one (p := fun v => ∑ w, r w v) (sum_comm.trans hs)]
  exact sum_row_le hr

theorem H_concave {p q : W → ℝ} (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * H p + b * H q ≤ H (fun w => a * p w + b * q w) := by
  simp only [H, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  exact Real.concaveOn_negMulLog.2 (show p w ∈ Set.Ici (0 : ℝ) from hp w)
    (show q w ∈ Set.Ici (0 : ℝ) from hq w) ha hb hab

theorem cond_concave {p q : W → V → ℝ} (hp : ∀ w v, 0 ≤ p w v) (hq : ∀ w v, 0 ≤ q w v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * cond p + b * cond q ≤ cond (fun w v => a * p w v + b * q w v) := by
  simp only [cond, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  let r : Bool → V → ℝ := fun i v => if i then a * p w v else b * q w v
  have hr (i : Bool) (v : V) : 0 ≤ r i v := by
    unfold r
    split
    · exact mul_nonneg ha (hp w v)
    exact mul_nonneg hb (hq w v)
  simpa [Fintype.sum_bool, r, row_scale] using sum_row_le hr

end NetworkCoding.Entropy
