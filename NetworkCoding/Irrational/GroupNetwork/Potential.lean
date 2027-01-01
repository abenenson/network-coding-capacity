module

public import NetworkCoding.Irrational.GroupNetwork.Counting
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.LinearCombination

/-!
# The two path inequalities and the storage exponent

Subtracting an affine function of the depth absorbs the accumulated deficit.
The remainder would grow at least geometrically if positive, but is bounded
above by one word. All entropies here are in word units.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Real
open scoped goldenRatio

theorem c_eq : c = (φ - 1) / 2 := by unfold c goldenRatio; ring

/-- The initial conditions are exceptional. The inequalities apply from depth zero. -/
structure PathBounds (p ε : ℝ) (a b : ℕ → ℝ) : Prop where
  deficit : 0 ≤ ε
  startA : a 0 = 1 - p
  startB : b 0 = p
  lower : ∀ n, 0 ≤ a n
  upper : ∀ n, b n ≤ 1
  first : ∀ n, a (n+1) + b (n+1) ≤ a n + (n + 1 : ℝ) * ε
  second : ∀ n, b n ≤ a n + b (n+1) + (n + 1 : ℝ) * ε

variable {p ε H : ℝ} {a b : ℕ → ℝ}

private def rem (a b : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  b n - φ * a n - ((φ + 1) * n + (2 * φ + 1)) * ε

private theorem grow (h : PathBounds p ε a b) (n : ℕ) :
    (φ + 1) * rem a b ε n ≤ rem a b ε (n + 1) := by
  unfold rem
  push_cast
  have hp := goldenRatio_pos
  linear_combination φ * h.first n + (φ + 1) * h.second n +
    (-a n - (n : ℝ) * ε - 2 * ε) * goldenRatio_sq

theorem PathBounds.payload (h : PathBounds p ε a b) : p ≤ φ - 1 + φ * ε := by
  have hp := goldenRatio_pos
  have init : rem a b ε 0 ≤ 0 := by
    by_contra! hpos
    obtain ⟨n, hn⟩ := add_one_pow_unbounded_of_pos (1 / rem a b ε 0) hp
    have hg : (φ + 1) ^ n * rem a b ε 0 ≤ rem a b ε n := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (grow h n)
    have hu : rem a b ε n ≤ 1 := by
      unfold rem
      have := h.deficit
      exact (sub_le_self _ (by positivity)).trans
        ((sub_le_self _ (mul_nonneg hp.le (h.lower n))).trans (h.upper n))
    exact (not_lt_of_ge (hg.trans hu)) ((div_lt_iff₀ hpos).mp hn)
  simp only [rem, h.startA, h.startB, Nat.cast_zero, mul_zero, zero_add] at init
  apply le_of_mul_le_mul_left _ (show 0 < φ + 1 by positivity)
  linear_combination init - (1 + ε) * goldenRatio_sq

/-- H is total storage. The last hypothesis is the payoff inequality for
the two helpers sharing v and jointly recovering w. -/
theorem PathBounds.storage (h : PathBounds p ε a b)
    (payoff : 2 * (H - (8 - ε)) ≤ 2 + p) :
    H ≤ 9 + c - (1 - φ / 2) * ε := by
  rw [c_eq]
  linarith [h.payload]

theorem PathBounds.storage_le (h : PathBounds p ε a b)
    (payoff : 2 * (H - (8 - ε)) ≤ 2 + p) : H ≤ 9 + c :=
  (h.storage payoff).trans (sub_le_self _ (mul_nonneg (by linarith [goldenRatio_lt_two]) h.deficit))

end NetworkCoding.GroupNetwork
