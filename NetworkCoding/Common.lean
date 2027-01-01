module

public import NetworkCoding.Capacity
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integer local maps and rates on a network

`Matrices.code` interprets one family of integer rows over any additive abelian
group. Over fields the resulting code is vector-linear. All three rate sets
here require positive message lengths.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Common

open Network Filter Topology

variable (N : Network) {k l : ℕ}

abbrev Ports (k l : ℕ) (v : N.Vertex) :=
  (N.AtSource v × Fin k) ⊕ (N.Incoming v × Fin l)

instance (v : N.Vertex) : Finite (Ports N k l v) := by
  let _ := Fintype.ofFinite (N.AtSource v)
  let _ := Fintype.ofFinite (N.Incoming v)
  exact Finite.of_fintype _

abbrev Observations (l : ℕ) (r : N.Sink) :=
  N.Incoming (N.sink r) × Fin l

variable {N}

def ports {A : Type} {v : N.Vertex} (p : N.View A k l v) : Ports N k l v → A :=
  Sum.elim (fun i => p.1 i.1 i.2) (fun i => p.2 i.1 i.2)

def observations {A : Type} {r : N.Sink}
    (p : N.Incoming (N.sink r) → Word A l) (i : Observations N l r) : A :=
  p i.1 i.2

variable (N)

/-- The rows of the local integer matrices. No alphabet occurs in these data. -/
structure Matrices (k l : ℕ) where
  positive : 0 < l
  enc : (e : N.Edge) → Fin l → Ports N k l e.val.1 → ℤ
  dec : (r : N.Sink) → Fin k → Observations N l r → ℤ

variable {N}

variable {A : Type} [AddCommGroup A]

def evaluate {ι : Type} [Finite ι] (z : ι → ℤ) (p : ι → A) : A :=
  let _ := Fintype.ofFinite ι
  ∑ i, z i • p i

/-- On a ring this operation is exactly the dot product after casting
the integer entries, including reduction modulo a composite modulus. -/
theorem evaluate_ring {ι R : Type} [Finite ι] [Ring R] (z : ι → ℤ) (p : ι → R) :
    evaluate z p = let _ := Fintype.ofFinite ι
                   ∑ i, (z i : R) * p i := by
  simp only [evaluate, zsmul_eq_mul]

/-- Apply each row by integer scalar multiplication in the given alphabet. -/
def Matrices.code (D : Matrices N k l) (A : Type) [AddCommGroup A] : N.Code A k l where
  positive := D.positive
  encode e p i := evaluate (D.enc e i) (ports p)
  decode r p i := evaluate (D.dec r i) (observations p)

/-- A field-linear code has linear maps at every edge and every receiver. -/
def VectorLinear {K : Type} [Field K] (C : N.Code K k l) : Prop :=
  (∀ e, IsLinearMap K (C.encode e)) ∧ ∀ r, IsLinearMap K (C.decode r)

theorem Matrices.linear (D : Matrices N k l) (K : Type) [Field K] :
    VectorLinear (D.code K) := by
  constructor
  · intro e
    constructor
    · intro x y
      funext i
      simp only [Matrices.code, evaluate, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      rintro (j|j) _
      all_goals exact smul_add _ _ _
    · intro a x
      funext i
      simp only [Matrices.code, evaluate, Pi.smul_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      rintro (j|j) _
      all_goals exact smul_comm (_ : ℤ) a (_ : K)
  · intro r
    constructor
    · intro x y
      funext i
      simp only [Matrices.code, evaluate, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => smul_add _ _ _
    · intro a x
      funext i
      simp only [Matrices.code, evaluate, Pi.smul_apply]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm (_ : ℤ) a (_ : K)

variable (N)

/-- Exact rates with positive messages. -/
def exactRates (A : Type) : Set ℝ :=
  {r | ∃ k l : ℕ, 0 < k ∧ ∃ C : N.Code A k l, C.ZeroError ∧ C.rate = r}

/-- Limiting rates at fixed alphabet with joint success tending to one. -/
def reliable (A : Type) [Finite A] : Set ℝ :=
  {r | ∃ k l : ℕ → ℕ, (∀ n, 0 < k n) ∧ ∃ C : ∀ n, N.Code A (k n) (l n),
    Tendsto (fun n => (C n).successFraction) atTop (𝓝 1) ∧
    Tendsto (fun n => (C n).rate) atTop (𝓝 r)}

/-- Positive-length zero-error rates of field-linear codes. -/
def linearRates (K : Type) [Field K] : Set ℝ :=
  {r | ∃ k l : ℕ, 0 < k ∧ ∃ C : N.Code K k l, VectorLinear C ∧ C.ZeroError ∧ C.rate = r}

end NetworkCoding.Common
