import NetworkCoding
import Verify.Targets
import Verify.PairTarget
import Verify.SeparateTarget
import Verify.ScalingTarget
import Verify.FiniteLPTarget
import Verify.WidthTarget
import Lean.Util.CollectAxioms

/-! # Applying the public interface and checking the library -/

section GroupChecks
open NetworkCoding.GroupNetwork

example : NetworkCoding.Targets.groupNetwork := group_network_capacity

example : NetworkCoding.Targets.groupClient := by
  obtain ⟨hv, he, hs, hi, ha, hl, hirr⟩ := group_network_capacity
  exact ⟨hv, he, card_label, card_request, distinct_requests, hs, hi,
    fun A _ _ => ⟨fixed_capacity A, (ha A).2⟩, hl, capacity, hirr⟩

/-- Even a binary code cannot attain the supremum over all finite alphabets. -/
example {k l : ℕ} (code : graph.Code Bool k l) (h : code.ZeroError) :
    code.rate < graph.capacity := by
  rw [capacity]
  exact nonattainment code h

example : Irrational graph.capacity := by
  rw [capacity]
  exact target_irrational

#print axioms NetworkCoding.GroupNetwork.group_network_capacity
#print axioms NetworkCoding.GroupNetwork.capacity

/-- The abstract cell test specializes to the request table of the example. -/
example {X : Type} (S : Set (Label → X)) :
    NetworkCoding.Broadcast.Cell side demand S ↔ Cell S := Iff.rfl

end GroupChecks

section PairChecks
open NetworkCoding.TwoPair

example : NetworkCoding.Targets.twoPair := two_pair_capacity

example : NetworkCoding.Targets.pairClient := by
  obtain ⟨hv, he, hs, hi, ha, hl, hirr, hw, h7⟩ := two_pair_capacity
  exact ⟨hv, he, rfl, hs, hi, fun A _ _ => ⟨fixed_capacity A, (ha A).2⟩,
    hl, capacity, hirr, hw, h7⟩

/-- At width seven the optimum is 256 bits per source. -/
example : IsGreatest (lengths Bool 7) 256 := width_seven Bool

#print axioms NetworkCoding.TwoPair.two_pair_capacity
#print axioms NetworkCoding.TwoPair.capacity
end PairChecks

section RegionChecks
open NetworkCoding.TwoPair

variable (A : Type) [Finite A] [Nontrivial A]

example : NetworkCoding.Targets.regionExact A := Region.exact_region A
example : NetworkCoding.Targets.regionReliable A := Region.reliable_region A
example (K : Type) [Field K] [Finite K] : NetworkCoding.Targets.regionLinear K := Region.linear_region K
example : NetworkCoding.Targets.regionSum A := Region.sum_optimum A
example : NetworkCoding.Targets.regionCorner A := Region.irrational_corner A

example (m n l : ℕ) : Region.Realizes m n l ↔
    ∃ D : NetworkCoding.Common.Matrices graph (m + n) l,
      ∀ (G : Type) [AddCommGroup G], Region.Exact (D.code G) 0 := Iff.rfl

example (K : Type) [Field K] (B : Region.Block K) :
    VectorLinear B.code ↔ NetworkCoding.Common.VectorLinear B.code := Iff.rfl

example (B : Region.Block A) (h : Region.Exact B.code B.z) :
    B.rate.1 + B.rate.2 < 73 + NetworkCoding.Targets.regionGain :=
  Region.finite_sum_strict B h

#print axioms NetworkCoding.TwoPair.Region.exact_region
#print axioms NetworkCoding.TwoPair.Region.reliable_region
#print axioms NetworkCoding.TwoPair.Region.linear_region
#print axioms NetworkCoding.TwoPair.Region.sum_optimum
#print axioms NetworkCoding.TwoPair.Region.irrational_corner
end RegionChecks

section ScalingChecks
open NetworkCoding

example : NetworkCoding.Targets.capacityRatio := Network.exists_capacity_ratio
example : NetworkCoding.Targets.capacityRat := Network.exists_capacity_rat
example : NetworkCoding.Targets.irrationalBetween := @Network.exists_irrational_capacity_between
example : NetworkCoding.Targets.affineCapacity := TwoPair.exists_affine_capacity

#print axioms NetworkCoding.Network.exists_capacity_ratio
#print axioms NetworkCoding.Network.exists_capacity_rat
#print axioms NetworkCoding.Network.exists_irrational_capacity_between
#print axioms NetworkCoding.TwoPair.exists_affine_capacity
end ScalingChecks

section SeparateChecks
open NetworkCoding NetworkCoding.TwoPair

variable {A : Type} [Finite A]

example (C : Region.Separate.Code A) (z : A)
    (u : Word A C.m) (v : Word A C.n) :
    Region.input z u v ∈ (C.extend z).code.successSet ↔ C.Success u v :=
  C.extend_success_iff z u v

example (B : Region.Block A) (u : Word A B.m) (v : Word A B.n)
    (h : Region.input B.z u v ∈ B.code.successSet) :
    (Region.Separate.restrict B).Success u v :=
  Region.Separate.restrict_success B u v h

example (C : Region.Separate.Code A) (z : A) :
    (C.extend z).rate = C.rate ∧ (C.extend z).prob = C.prob :=
  ⟨C.extend_rate z, C.extend_prob z⟩

example (B : Region.Block A) :
    (Region.Separate.restrict B).rate = B.rate ∧
    B.prob ≤ (Region.Separate.restrict B).prob :=
  ⟨Region.Separate.restrict_rate B, Region.Separate.restrict_prob B⟩

example (K : Type) [Field K] (C : Region.Separate.Code K) (h : C.VectorLinear) :
    Common.VectorLinear (C.extend 0).code := C.extend_linear h

example (K : Type) [Field K] (B : Region.Block K) (hz : B.z = 0)
    (h : Common.VectorLinear B.code) :
    (Region.Separate.restrict B).VectorLinear := Region.Separate.restrict_linear B hz h

example (X : Type) [Nonempty X] : Region.Separate.exact X = Region.exact X :=
  Region.Separate.exact_eq X

example [Nonempty A] : Region.Separate.reliable A = Region.reliable A :=
  Region.Separate.reliable_eq A

example (K : Type) [Field K] : Region.Separate.linear K = Region.linear K :=
  Region.Separate.linear_eq K

example (X : Type) [Finite X] [Nontrivial X] : NetworkCoding.Targets.separateExact X :=
  Region.Separate.exact_region X
example (X : Type) [Finite X] [Nontrivial X] : NetworkCoding.Targets.separateReliable X :=
  Region.Separate.reliable_region X
example (K : Type) [Field K] [Finite K] : NetworkCoding.Targets.separateLinear K :=
  Region.Separate.linear_region K
example (X : Type) [Finite X] [Nontrivial X] : NetworkCoding.Targets.separateSum X :=
  Region.Separate.sum_optimum X
example (X : Type) [Finite X] [Nontrivial X] : NetworkCoding.Targets.separateCorner X :=
  Region.Separate.irrational_corner X
example (X : Type) [Finite X] [Nontrivial X] : NetworkCoding.Targets.separateStrict X :=
  Region.Separate.finite_sum_strict (A := X)

#print axioms NetworkCoding.TwoPair.Region.Separate.exact_region
#print axioms NetworkCoding.TwoPair.Region.Separate.reliable_region
#print axioms NetworkCoding.TwoPair.Region.Separate.linear_region
#print axioms NetworkCoding.TwoPair.Region.Separate.sum_optimum
#print axioms NetworkCoding.TwoPair.Region.Separate.irrational_corner
#print axioms NetworkCoding.TwoPair.Region.Separate.finite_sum_strict
end SeparateChecks

section FiniteLPChecks
open NetworkCoding

example : NetworkCoding.Targets.finiteLP GroupNetwork.graph := @GroupNetwork.capacity_lt_finiteLP
example : NetworkCoding.Targets.finiteLP TwoPair.graph := @TwoPair.capacity_lt_finiteLP

#print axioms NetworkCoding.GroupNetwork.capacity_lt_finiteLP
#print axioms NetworkCoding.TwoPair.capacity_lt_finiteLP
end FiniteLPChecks

section WidthChecks
open NetworkCoding.TwoPair

example (A : Type) [Finite A] [Nontrivial A] :
    NetworkCoding.Targets.width26 A := width_twenty_six A

example (A : Type) [Finite A] [Nontrivial A] :
    NetworkCoding.Targets.through122 A :=
  fun l hl hu => width_floor_extended A (l := l) hl hu

example : NetworkCoding.Targets.integerPolygon :=
  fun l m n hl hu => Region.realizes_iff_polygon (l := l) (m := m) (n := n) hl hu

#print axioms NetworkCoding.TwoPair.Widths.thirteen
#print axioms NetworkCoding.TwoPair.Widths.attain_twenty_six
#print axioms NetworkCoding.TwoPair.width_twenty_six
#print axioms NetworkCoding.TwoPair.width_floor_extended
#print axioms NetworkCoding.TwoPair.Region.realizes_iff_polygon
end WidthChecks

open Lean Elab Command

-- Audit every declaration in the imported library, including generated constants.
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let check := fun (n : Name) => do
    unless (env.find? n).isSome do throwError "Missing declaration {n}"
    let dependencies ← collectAxioms n
    for ax in dependencies do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    return dependencies
  for mod in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleData.size] do
    if mod.getRoot != `NetworkCoding then continue
    for info in data.constants do
      if info.isAxiom then throwError "Unexpected postulate {info.name}"
      discard <| check info.name
      if (env.getModuleIdxFor? info.name).map (·.toNat) != some i then
        for dep in info.getUsedConstantsAsSet do
          discard <| check dep
