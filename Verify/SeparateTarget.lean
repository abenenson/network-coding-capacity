module

public import Verify.RegionTarget
public import NetworkCoding.Irrational.Region.Separate

@[expose] public section

/-! # Two source interfaces for Theorem 4

Use the operational sets for separate lengths and the same six explicit
half-planes as the padded client. No target uses the library's polygon.
-/

namespace NetworkCoding.Targets

open NetworkCoding.TwoPair

def separateExact (A : Type) : Prop :=
  closure (Region.Separate.exact A) = ratePairs

def separateReliable (A : Type) [Finite A] : Prop :=
  Region.Separate.reliable A = ratePairs

def separateLinear (K : Type) [Field K] : Prop :=
  closure (Region.Separate.linear K) = ratePairs

def separateSum (A : Type) : Prop :=
  IsGreatest ((fun p : ℝ × ℝ => p.1 + p.2) '' closure (Region.Separate.exact A))
    (73 + regionGain) ∧ Irrational (73 + regionGain)

def separateCorner (A : Type) : Prop :=
  (36 + regionGain, 37) ∈ (closure (Region.Separate.exact A)).extremePoints ℝ ∧
    Irrational (36 + regionGain)

def separateStrict (A : Type) : Prop :=
  ∀ C : Region.Separate.Code A, C.ZeroError → C.rate.1 + C.rate.2 < 73 + regionGain

end NetworkCoding.Targets
