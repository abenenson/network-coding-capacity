module

public import NetworkCoding.Irrational.Region.Outer
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

/-! # Two independent message lengths

Read the operational sets from the block model, but spell out the six
inequalities without importing the region theorem or the packing argument.
-/

namespace NetworkCoding.Targets
noncomputable section

open NetworkCoding.TwoPair

def regionGain : ℝ := (Real.sqrt 5 - 1) / 4 / 2

def ratePairs : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 37 ∧ p.2 ≤ 37 ∧
    p.1 + p.2 ≤ 73 + regionGain ∧ 2 * p.1 + p.2 ≤ 110}

def regionExact (A : Type) : Prop :=
  closure (Region.exact A) = ratePairs

def regionReliable (A : Type) [Finite A] : Prop :=
  Region.reliable A = ratePairs

def regionLinear (K : Type) [Field K] : Prop :=
  closure (Region.linear K) = ratePairs

def regionSum (A : Type) : Prop :=
  IsGreatest ((fun p : ℝ × ℝ => p.1 + p.2) '' closure (Region.exact A))
    (73 + regionGain) ∧ Irrational (73 + regionGain)

def regionCorner (A : Type) : Prop :=
  (36 + regionGain, 37) ∈ (closure (Region.exact A)).extremePoints ℝ ∧
    Irrational (36 + regionGain)

end
end NetworkCoding.Targets
