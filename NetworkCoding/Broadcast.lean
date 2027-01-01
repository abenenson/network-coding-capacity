module

public import NetworkCoding.Code
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting with side information

Each receiver names a set of coordinates it knows and one it wants.
On a cell, these known values determine its demand. The successful
inputs of any broadcast split into one such cell per broadcast value.
The word type and the broadcast type may be different.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Broadcast

variable {I R X Z : Type} (side : R → Finset I) (demand : R → I)

/-- The inputs are indistinguishable from the receiver's side information. -/
def Agree (r : R) (x y : I → X) : Prop := ∀ i ∈ side r, x i = y i

/-- Each receiver can recover its demand on this set from its side information. -/
def Cell (S : Set (I → X)) : Prop :=
  ∀ r : R, ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → Agree side r x y → x (demand r) = y (demand r)

variable (send : (I → X) → Z) (estimate : R → (I → X) → X)

/-- Agreement on the broadcast and the side values forces equal estimates. -/
def UsesSide : Prop :=
  ∀ r x y, send x = send y → Agree side r x y → estimate r x = estimate r y

def joint : Set (I → X) := {x | ∀ r, estimate r x = x (demand r)}

def fiber (z : Z) : Set (I → X) := {x | x ∈ joint demand estimate ∧ send x = z}

theorem fiber_cell (h : UsesSide side send estimate) (z : Z) :
    Cell side demand (fiber demand send estimate z) := by
  intro r x hx y hy agree
  exact (hx.1 r).symm.trans ((h r x y (hx.2.trans hy.2.symm) agree).trans (hy.1 r))

/-- Partition the successful inputs, allowing unused broadcast words. -/
def partition : joint demand estimate ≃ Σ z, ↥(fiber demand send estimate z) where
  toFun x := ⟨send x, x, x.property, rfl⟩
  invFun p := ⟨p.2, p.2.property.1⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨z, x, hx, rfl⟩; rfl

/-- A uniform bound on nonempty cells gives a bound on joint success. -/
theorem count_joint [Finite I] [Finite X] [Finite Z]
    (h : UsesSide side send estimate) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ S : Set (I → X), S.Nonempty → Cell side demand S → (Nat.card S : ℝ) ≤ b) :
    (Nat.card (joint demand estimate) : ℝ) ≤ (Nat.card Z : ℝ) * b := by
  classical
  let _ := Fintype.ofFinite Z
  rw [Nat.card_congr (partition demand send estimate), Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _z : Z, b := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : (fiber demand send estimate z).Nonempty
      · exact bound _ hz (fiber_cell side demand send estimate h z)
      · rw [Set.not_nonempty_iff_eq_empty.mp hz]
        simpa
    _ = _ := by simp [Nat.card_eq_fintype_card]

end NetworkCoding.Broadcast
