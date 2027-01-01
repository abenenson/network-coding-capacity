module

public import NetworkCoding.Irrational.GroupNetwork.Model

/-! # Counting systematic positions and compiling the integer matrices -/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork.Layout

open Label

variable {m : Counts} {k : ℕ} (L : Layout m k)

abbrev Info :=
  (Bool × Bool × Fin k) ⊕ (Bool × Bool × Fin k) ⊕ EB m ⊕ EA m ⊕ Fin L.half

def position : L.Info → Slot k
  | .inl (h,i,t) => (A h i,t)
  | .inr (.inl (h,i,t)) => (B h i,t)
  | .inr (.inr (.inl p)) => (w,L.slots (.inr p))
  | .inr (.inr (.inr (.inl p))) => (v,L.slots (.inl p))
  | .inr (.inr (.inr (.inr j))) => (v,L.slots (.inr (L.pieces (false,j))))

theorem position_inj : Function.Injective L.position := by
  rintro (⟨h,i,t⟩|⟨h,i,t⟩|p|p|j) (⟨g,r,u⟩|⟨g,r,u⟩|q|q|z) <;>
    simp [position, Prod.mk.injEq, and_assoc]

theorem systematic (p : Slot k) (hp : p ∈ Set.range L.position) :
    L.model (basisInput k) p.1 p.2 = basisInput k p.1 p.2 := by
  obtain ⟨⟨h,i,t⟩|⟨h,i,t⟩|p|p|j,rfl⟩ := hp <;> simp [position,model,mix,helper]

theorem info_count : Nat.card (Set.range L.position) = 9 * k + L.half := by
  have : Finite (EA m) := Finite.of_injective _ (L.loc false false).injective
  have : Finite (EB m) := Finite.of_injective _ (L.loc true false).injective
  have h := Nat.card_congr L.slots
  rw [Nat.card_sum,Nat.card_fin] at h
  rw [Nat.card_range_of_injective L.position_inj]
  unfold Info
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp]
  omega

/-- Width is exactly 27 times message length minus half the active even B positions. -/
theorem compile (hk : 0 < k) :
    ∃ D : Matrices k (27 * k - L.half),
      ∀ (G : Type) [AddCommGroup G], (D.code G).ZeroError := by
  have : Finite (EA m) := Finite.of_injective _ (L.loc false false).injective
  have : Finite (EB m) := Finite.of_injective _ (L.loc true false).injective
  have h := Nat.card_congr L.slots
  rw [Nat.card_sum,Nat.card_fin] at h
  have h' := Nat.card_congr L.pieces
  rw [Nat.card_prod,Nat.card_fin,show Nat.card Bool = 2 by simp] at h'
  refine matrices_of_systematic _ _ L.systematic (by omega) (by omega) (by rw [info_count]; omega) ?_
  intro G _ f
  have e : (fun i j => f (L.model (basisInput k) i j)) =
      L.model (fun i => f ∘ basisInput k i) := funext (L.model_map f (basisInput k))
  rw [e]
  exact L.model_rules _

end NetworkCoding.GroupNetwork.Layout
