module

public import NetworkCoding.Entropy.Conditioning

/-!
# Total correlation

A law on a dependent tuple may use different alphabets at each coordinate.
The entropy lost by local processing is bounded by the sum of the separate losses.
This gives monotonicity and, by erasing all coordinates, nonnegativity.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace NetworkCoding.Entropy

/-- Taking an image in two stages. -/
theorem push_comp {W V U : Type*} [Fintype W] [Fintype V] (f : W → V)
    (g : V → U) (p : W → ℝ) : push g (push f p) = push (g ∘ f) p := by
  funext u
  simpa [push, mul_ite] using sum_push f p (fun v ↦ if g v = u then 1 else 0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The law at a single coordinate. -/
def marginal (p : (∀ i, A i) → ℝ) (i : ι) := push (fun x ↦ x i) p

/-- Sum of the coordinate entropies minus the entropy of the entire tuple. -/
def totalCorrelation (p : (∀ i, A i) → ℝ) : ℝ := ∑ i, H (marginal p i) - H p

/-- The map on tuples induced by a family of deterministic local operations. -/
def localMap (f : ∀ i, A i → B i) (x : ∀ i, A i) : ∀ i, B i := fun i ↦ f i (x i)

variable {p : (∀ i, A i) → ℝ}

theorem marginal_localMap (p : (∀ i, A i) → ℝ) (f : ∀ i, A i → B i) (i : ι) :
    marginal (push (localMap f) p) i = push (f i) (marginal p i) := by
  rw [marginal, marginal, push_comp, push_comp]
  rfl

-- Test each row against the product of the one-coordinate conditional laws.
private theorem row_le_product (hp : ∀ x, 0 ≤ p x) (q : ∀ i, A i → ℝ)
    (hn : ∀ i a, 0 ≤ q i a) (hm : ∀ i, ∑ a, q i a ≤ 1)
    (hs : ∀ x, 0 < p x → ∀ i, 0 < q i (x i)) :
    row p ≤ ∑ x, p x * ∑ i, -log (q i (x i)) := by
  have hq : ∑ x : ∀ i, A i, ∏ i, q i (x i) ≤ 1 := by
    rw [← Fintype.prod_sum]
    exact prod_le_one₀ (fun i _ ↦ sum_nonneg fun a _ ↦ hn i a) (fun i _ ↦ hm i)
  refine (row_le_cross hp (fun x ↦ prod_nonneg fun i _ ↦ hn i (x i)) hq
    (fun x hx ↦ prod_pos fun i _ ↦ hs x hx i)).trans_eq ?_
  refine sum_congr rfl fun x _ ↦ ?_
  rcases (hp x).eq_or_lt with h | h
  · simp [← h]
  rw [Real.log_prod (fun i _ ↦ (hs x h i).ne'), sum_neg_distrib]

/-- Local functions cannot increase total correlation. This also holds for
unnormalized nonnegative weights. -/
theorem totalCorrelation_localMap_le (hp : ∀ x, 0 ≤ p x) (f : ∀ i, A i → B i) :
    totalCorrelation (push (localMap f) p) ≤ totalCorrelation p := by
  have hn (i : ι) : ∀ a, 0 ≤ marginal p i a := push_nonneg _ hp
  let q (y : ∀ i, B i) (i : ι) := given (f i) (marginal p i) (y i)
  have h (y : ∀ i, B i) : row (cells (localMap f) p y) ≤
      ∑ x, cells (localMap f) p y x * ∑ i, -log (q y i (x i)) := by
    apply row_le_product _ _ (fun i ↦ given_nn _ (hn i) _) (fun i ↦ given_sum _ (hn i) _)
    · intro x hx i
      unfold cells at hx
      split at hx
      · subst y
        apply given_pos (f i) (hn i)
        exact (lt_of_lt_of_le hx (le_push (fun x : ∀ i, A i ↦ x i) hp x))
      · exact False.elim (lt_irrefl _ hx)
    · intro x
      unfold cells
      split
      · exact hp x
      · exact le_rfl
  unfold totalCorrelation
  simp only [marginal_localMap]
  rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff, ← sum_sub_distrib, ← cond_eq]
  refine (sum_le_sum fun y _ ↦ h y).trans_eq ?_
  rw [sum_comm]
  simp only [cells, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← given_loss (f i) (hn i)]
  exact (sum_push (fun x : ∀ i, A i ↦ x i) p
    (fun a ↦ -log (given (f i) (marginal p i) (f i a) a))).symm

private theorem H_push_unique {V : Type*} [Fintype V] [Unique V] (hm : ∑ x, p x = 1)
    (g : (∀ i, A i) → V) : H (push g p) = 0 := by
  simp [H, push, Subsingleton.elim (g _) default, hm]

/-- Erasing all coordinates leaves a point mass. -/
theorem totalCorrelation_nonneg (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) :
    0 ≤ totalCorrelation p := by
  have h := totalCorrelation_localMap_le hp (B := fun _ ↦ Unit) (fun _ _ ↦ ())
  simpa only [totalCorrelation, marginal, push_comp, H_push_unique hm,
    sum_const_zero, sub_zero] using h

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Bundle coordinates in the fibers of any map, allowing empty fibers. -/
def groupBy (g : ι → κ) (x : ∀ i, A i) (j : κ) (i : {i // g i = j}) : A i := x i

/-- Grouping loses exactly the sum of the correlations internal to the groups. -/
theorem totalCorrelation_groupBy_add (hp : ∀ x, 0 ≤ p x) (g : ι → κ) :
    totalCorrelation (push (groupBy g) p) +
      ∑ j, totalCorrelation (marginal (push (groupBy g) p) j) = totalCorrelation p := by
  have hH : H (push (groupBy g) p) = H p :=
    H_push_eq _ (fun y i ↦ y (g i) ⟨i, rfl⟩) hp (fun _ _ ↦ rfl)
  have h (j : κ) (i : {i // g i = j}) :
      marginal (marginal (push (groupBy g) p) j) i = marginal p i.val := by
    simp only [marginal, push_comp]
    rfl
  simp only [totalCorrelation, h, hH, sum_sub_distrib]
  rw [Fintype.sum_fiberwise g (fun i ↦ H (marginal p i))]
  ring

/-- Bundling coordinates cannot increase total correlation. -/
theorem totalCorrelation_groupBy_le (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) (g : ι → κ) :
    totalCorrelation (push (groupBy g) p) ≤ totalCorrelation p := by
  rw [← totalCorrelation_groupBy_add hp g]
  refine le_add_of_nonneg_right (sum_nonneg fun j _ ↦ totalCorrelation_nonneg ?_ ?_)
  · exact push_nonneg _ (push_nonneg _ hp)
  · rw [marginal, mass_push, mass_push, hm]

end NetworkCoding.Entropy
