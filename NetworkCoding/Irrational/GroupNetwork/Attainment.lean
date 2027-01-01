module

public import NetworkCoding.Irrational.GroupNetwork.Strings
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.Basic

/-!
# Approaching the limiting rate

The Fibonacci conjugate bounds each pair's discrepancy by one. The weighted
total error is at most quadratic in the cutoff, whereas the number of
coordinates grows at least exponentially.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Real Filter Topology
open scoped goldenRatio

/-- The broadcast network’s common rate 1/(27 − c). -/
def target : ℝ := 1 / (27 - c)

theorem cost_pos : 0 < 27 - c := by rw [c_eq]; linarith [goldenRatio_lt_two]

theorem target_irrational : Irrational target := by
  have h := (goldenRatio_irrational.sub_natCast 1).div_natCast (m := 2) (by decide)
  have h' := (h.natCast_sub 27).inv
  simpa [target,c_eq,one_div] using h'

theorem size_pos (d : ℕ) : 0 < size d := lt_of_lt_of_le (by positivity) (size_growth d)

theorem discrepancy (d : ℕ) :
    |(total true d : ℝ) - φ * total false d| ≤ (d + 1 : ℝ)^2 := by
  unfold total
  rw [Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (d+1), (d+1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ← sub_mul, abs_mul]
      have h : |(mult true (d-n) : ℝ) - φ * mult false (d-n)| ≤ 1 := by
        simp only [mult,Bool.toNat_true,Bool.toNat_false,add_zero,
          fib_succ_sub_goldenRatio_mul_fib,abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
          ⟨neg_one_lt_goldenConj.le,by linarith [goldenConj_neg]⟩)
      refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
      rw [one_mul,abs_of_nonneg (by positivity)]
      exact_mod_cast (show n.val / 2 + 1 ≤ d+1 by omega)
    _ = _ := by simp [sq]; ring

theorem cutoff_limit :
    Tendsto (fun d => (total true d : ℝ) / size d) atTop (𝓝 c) := by
  have small : Tendsto (fun d : ℕ => (d + 1 : ℝ)^2 / 2^d) atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    convert ht.const_mul 2 using 1
    · ext d
      simp [pow_succ]
      ring
    · simp
  have herr : Tendsto (fun d => ((total true d : ℝ) - φ * total false d) / size d)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun d => ?_) small
    rw [Function.comp_apply, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ size d from Nat.cast_nonneg _)]
    exact div_le_div₀ (by positivity) (discrepancy d) (by positivity)
      (by exact_mod_cast size_growth d)
  have hlim := (herr.const_mul (2 - φ)).add_const c
  rw [mul_zero,zero_add] at hlim
  refine hlim.congr' (Eventually.of_forall fun d => ?_)
  have hs : (size d : ℝ) ≠ 0 := by exact_mod_cast (size_pos d).ne'
  rw [c_eq]
  field_simp
  unfold size
  push_cast
  linear_combination 4 * (total false d : ℝ) * goldenRatio_sq

def ratio (d : ℕ) : ℝ := (size d : ℝ) / (27 * size d - total true d : ℕ)

theorem ratio_limit : Tendsto ratio atTop (𝓝 target) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div
    (cutoff_limit.const_sub 27) cost_pos.ne'
  refine ht.congr' (Eventually.of_forall fun d => ?_)
  have hs : (size d : ℝ) ≠ 0 := by exact_mod_cast (size_pos d).ne'
  have h : total true d ≤ 27 * size d := by unfold size; omega
  unfold ratio
  rw [Pi.div_apply, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
  conv_lhs => rw [← mul_div_cancel_right₀ (27 : ℝ) hs, ← sub_div, one_div, inv_div]

/-- The same local matrices serve every additive alphabet. -/
theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ k l : ℕ, 0 < k ∧ target - ε < (k : ℝ) / l ∧
      ∃ D : Matrices k l, ∀ (G : Type) [AddCommGroup G], (D.code G).ZeroError := by
  obtain ⟨d,hd⟩ := (ratio_limit.eventually (lt_mem_nhds (sub_lt_self target hε))).exists
  exact ⟨_,_,size_pos d,hd,code_at d⟩

theorem integer_codes {ε : ℝ} (hε : 0 < ε) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ target - ε < (k : ℝ) / l ∧
      ∃ D : Matrices k l, (∀ a : ℕ, 2 ≤ a → (D.code (ZMod a)).ZeroError) ∧
        ∀ (K : Type) [Field K] [Finite K], (D.code K).ZeroError ∧ VectorLinear (D.code K) := by
  obtain ⟨k,l,hk,hr,D,hD⟩ := approximate hε
  exact ⟨k,l,hk,D.positive,hr,D,fun a _ => hD _,fun K _ _ => ⟨hD K,D.linear K⟩⟩

end NetworkCoding.GroupNetwork
