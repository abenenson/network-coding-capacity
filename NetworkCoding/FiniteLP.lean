module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Ring

/-!
# Rational maxima of finite linear programs

`FiniteLP.exists_rat_isGreatest` applies to real variables subject only to
finitely many rational weak linear inequalities. We keep the objective value
as a parameter and eliminate the variables one by one. The last system is a
list of bounds on that parameter, so a finite maximum is rational.
-/

noncomputable section

namespace NetworkCoding.FiniteLP

variable {n : ℕ} {ι : Type}

/-- Evaluate a rational linear form on real coordinates. -/
@[expose] public def eval (q : Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (q i : ℝ) * x i

/-- The simultaneous solution set, with no sign restrictions on the variables. -/
@[expose] public def feasible (A : ι → Fin n → ℚ) (b : ι → ℚ) : Set (Fin n → ℝ) :=
  {x | ∀ i, eval (A i) x ≤ (b i : ℝ)}

-- This includes one-sided systems and the empty system.
private theorem sandwich {L U : Type} [Finite L] [Finite U] (l : L → ℝ) (u : U → ℝ)
    (h : ∀ i j, l i ≤ u j) : ∃ y, (∀ i, l i ≤ y) ∧ ∀ j, y ≤ u j := by
  cases isEmpty_or_nonempty L
  · cases isEmpty_or_nonempty U
    · exact ⟨0, isEmptyElim, isEmptyElim⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min u
      exact ⟨u j, isEmptyElim, hj⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max l
    exact ⟨l i, hi, h i⟩

variable [Finite ι]

private theorem bounds (a d : ι → ℝ) :
    (∃ y : ℝ, ∀ i, a i * y ≤ d i) ↔
      (∀ i : {i // a i = 0}, 0 ≤ d i) ∧
      ∀ i : {i // a i < 0}, ∀ j : {j // 0 < a j}, d i / a i ≤ d j / a j := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun i => by simpa [i.property] using hy i,
      fun i j => ((div_le_iff_of_neg' i.property).mpr (hy i)).trans
        ((le_div_iff₀' j.property).mpr (hy j))⟩
  · rintro ⟨h₀, h⟩
    obtain ⟨y, hl, hu⟩ := sandwich (fun i : {i // a i < 0} => d i / a i)
      (fun i : {i // 0 < a i} => d i / a i) h
    refine ⟨y, fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · exact (div_le_iff_of_neg' hi).mp (hl ⟨i, hi⟩)
    · simpa [hi] using h₀ ⟨i, hi⟩
    · exact (le_div_iff₀' hi).mp (hu ⟨i, hi⟩)

-- Keep t separate from the coordinates still to be eliminated.
private structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  slope : ℚ
  rhs : ℚ

private def Row.slack (r : Row n) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  (r.rhs : ℝ) - r.slope * t - eval r.coeff x

private def projection (R : ι → Row n) : Set ℝ :=
  {t | ∃ x, ∀ i, 0 ≤ (R i).slack t x}

private def Row.tail (r : Row (n + 1)) : Row n :=
  ⟨fun i => r.coeff i.succ, r.slope, r.rhs⟩

private theorem Row.cons (r : Row (n + 1)) (t y : ℝ) (x : Fin n → ℝ) :
    0 ≤ r.slack t (Fin.cons y x) ↔ (r.coeff 0 : ℝ) * y ≤ r.tail.slack t x := by
  simp only [slack, tail, eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    zero_add, le_sub_iff_add_le]

-- Compare a lower bound from l with an upper bound from u.
private def compareRows (l u : Row (n + 1)) : Row n :=
  ⟨fun i => u.coeff i.succ / u.coeff 0 - l.coeff i.succ / l.coeff 0,
    u.slope / u.coeff 0 - l.slope / l.coeff 0,
    u.rhs / u.coeff 0 - l.rhs / l.coeff 0⟩

private theorem compareRows_slack (l u : Row (n + 1)) (t : ℝ) (x : Fin n → ℝ) :
    0 ≤ (compareRows l u).slack t x ↔
      l.tail.slack t x / l.coeff 0 ≤ u.tail.slack t x / u.coeff 0 := by
  rw [← sub_nonneg (b := l.tail.slack t x / l.coeff 0)]
  apply iff_of_eq
  congr 1
  simp only [Row.slack, compareRows, Row.tail, eval, Rat.cast_sub, Rat.cast_div,
    sub_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div, sub_div]
  ring

private theorem eliminate (R : ι → Row (n + 1)) :
    ∃ (J : Type) (_ : Finite J) (S : J → Row n), projection R = projection S := by
  let a (i : ι) : ℝ := (R i).coeff 0
  let Z := {i // a i = 0}
  let L := {i // a i < 0}
  let U := {i // 0 < a i}
  let S : Z ⊕ (L × U) → Row n := Sum.elim (fun i => (R i.val).tail)
    (fun p => compareRows (R p.1.val) (R p.2.val))
  refine ⟨_, inferInstance, S, ?_⟩
  ext t
  change (∃ x, ∀ i, 0 ≤ (R i).slack t x) ↔ ∃ x, ∀ j, 0 ≤ (S j).slack t x
  rw [Fin.exists_fin_succ_pi, exists_comm]
  apply exists_congr
  intro x
  simp only [Row.cons, bounds, Sum.forall, Prod.forall, S, Sum.elim_inl,
    Sum.elim_inr, compareRows_slack, L, U, Z, a]

-- In one dimension the least of the upper bounds works. If none exists,
-- every number above a feasible value is feasible.
private theorem interval_max (a b : ι → ℚ)
    (hne : {t : ℝ | ∀ i, (a i : ℝ) * t ≤ b i}.Nonempty)
    (hb : BddAbove {t : ℝ | ∀ i, (a i : ℝ) * t ≤ b i}) :
    ∃ q : ℚ, IsGreatest {t : ℝ | ∀ i, (a i : ℝ) * t ≤ b i} (q : ℝ) := by
  obtain ⟨t, ht⟩ := hne
  let U := {i // 0 < (a i : ℝ)}
  have lower (s : ℝ) (hs : t ≤ s) (i : ι) (hi : (a i : ℝ) ≤ 0) :
      (a i : ℝ) * s ≤ b i :=
    (mul_le_mul_of_nonpos_left hs hi).trans (ht i)
  have : Nonempty U := by
    by_contra h
    obtain ⟨c, hc⟩ := hb
    obtain ⟨s, hs⟩ := exists_gt (max t c)
    exact (max_lt_iff.mp hs).2.not_ge (hc (a := s) fun i =>
      lower s (max_lt_iff.mp hs).1.le i (le_of_not_gt fun hi => h ⟨⟨i, hi⟩⟩))
  obtain ⟨j, hj⟩ := Finite.exists_min (fun i : U => (b i : ℝ) / a i)
  refine ⟨b j / a j, ?_⟩
  rw [Rat.cast_div]
  constructor
  · intro i
    rcases lt_or_ge 0 (a i : ℝ) with hi | hi
    · exact (le_div_iff₀' hi).mp (hj ⟨i, hi⟩)
    · exact lower _ ((le_div_iff₀' j.property).mpr (ht j)) i hi
  · exact fun _ hs => (le_div_iff₀' j.property).mpr (hs j)

private theorem projection_max (R : ι → Row n)
    (hne : (projection R).Nonempty) (hb : BddAbove (projection R)) :
    ∃ q : ℚ, IsGreatest (projection R) (q : ℝ) := by
  induction n generalizing ι with
  | zero =>
    have he : projection R = {t : ℝ | ∀ i, ((R i).slope : ℝ) * t ≤ (R i).rhs} := by
      ext t
      simp [projection, Row.slack, eval, sub_nonneg]
    rw [he] at hne hb ⊢
    exact interval_max (fun i => (R i).slope) (fun i => (R i).rhs) hne hb
  | succ n ih =>
    obtain ⟨J, hJ, S, he⟩ := eliminate R
    rw [he] at hne hb ⊢
    exact ih S hne hb

/-- A nonempty finite rational linear program over real variables with
bounded objective has a rational maximum. Both index sets may be empty. -/
public theorem exists_rat_isGreatest (A : ι → Fin n → ℚ) (b : ι → ℚ) (q : Fin n → ℚ)
    (hne : (feasible A b).Nonempty) (hb : BddAbove (eval q '' feasible A b)) :
    ∃ r : ℚ, IsGreatest (eval q '' feasible A b) (r : ℝ) := by
  let R : ι ⊕ Bool → Row n := Sum.elim (fun i => ⟨A i, 0, b i⟩)
    (fun p => if p then ⟨q, -1, 0⟩ else ⟨fun i => -q i, 1, 0⟩)
  have he : eval q '' feasible A b = projection R := by
    ext t
    apply exists_congr
    intro x
    simp [feasible, R, Row.slack, eval, Sum.forall, Bool.forall_bool, sub_nonneg]
    intro _
    rw [eq_comm, le_antisymm_iff]
  have hn := hne.image (eval q)
  rw [he] at hn hb ⊢
  exact projection_max R hn hb

end NetworkCoding.FiniteLP
