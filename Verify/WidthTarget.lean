module

public import NetworkCoding.Irrational.Region.Construction
public import Verify.RegionTarget

@[expose] public section

/-! # Finite lengths on the two-pair network

Use the two-pair graph and matrix model without the asymmetric block.
Spell out both finite length questions before taking any closures.
-/

namespace NetworkCoding.Targets

noncomputable section

open NetworkCoding.TwoPair

def commonLengths (A : Type) (l : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ C : graph.Code A k l, C.ZeroError}

def width26 (A : Type) : Prop :=
  IsGreatest (commonLengths A 26) 951

def through122 (A : Type) : Prop :=
  ∀ l : ℕ, 0 < l → l ≤ 122 →
    IsGreatest (commonLengths A l) ⌊((583 + Real.sqrt 5) / 16) * (l : ℝ)⌋₊

def integerPolygon : Prop :=
  ∀ l m n : ℕ, 0 < l → l ≤ 122 →
    ((∃ D : Matrices (m+n) l, ∀ (G : Type) [AddCommGroup G],
       Region.Exact (m := m) (n := n) (D.code G) 0) ↔
      ((m : ℝ)/l, (n : ℝ)/l) ∈ ratePairs)

end
end NetworkCoding.Targets
