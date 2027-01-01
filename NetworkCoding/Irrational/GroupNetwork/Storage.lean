module

public import NetworkCoding.Irrational.GroupNetwork.Boundary

/-!
# The storage inequality

Overlap the two collections (frames, Vᵢ) along (frames, v). Together they
determine every word. The remaining cost above (frames, v) is at most
the conditional entropy of w given the frames. Apply the path bound
and then specialize to the uniform distribution on a nonempty cell.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Label Entropy Real
open scoped Classical

namespace System

variable {X : Type} (D : System X) {x y : Label → X}

/-- The frames and the two payloads determine the entire assignment. -/
theorem complete (hx : x ∈ D.S) (hy : y ∈ D.S) (hf : frames x = frames y)
    (hw : x w = y w) (hv : x v = y v) : x = y := by
  have hs (h : Bool) : site x h = site y h := congrFun hf h
  have ha (h i : Bool) : x (A h i) = y (A h i) := congrFun (congrFun (hs h) false) i
  have hb (h i : Bool) : x (B h i) = y (B h i) := congrFun (congrFun (hs h) true) i
  funext d
  cases d with
  | A h i => exact ha h i
  | B h i => exact hb h i
  | P h i => exact (D.mask_eq hx hy h i (hs h)).1
  | M h i => exact (D.mask_eq hx hy h i (hs h)).2.1
  | N h i => exact (D.mask_eq hx hy h i (hs h)).2.2
  | DA h i =>
    exact D.cell (.diffA h i) hx hy (by simp [Agree,side,rule,ha])
  | DB h i =>
    exact D.cell (.diffB h i) hx hy (by simp [Agree,side,rule,hb])
  | T h => rw [← D.tm_eq hx h,← D.tm_eq hy h,hs h,hs (!h)]
  | w => exact hw
  | v => exact hv
  | I => exact D.cell .makeI hx hy (by simp [Agree,side,rule,hb,hw])
  | J => exact D.cell .makeJ hx hy (by simp [Agree,side,rule,ha,hw])
  | V i => exact D.cell (.makeV i) hx hy (by simp [Agree,side,rule,hw,hv])

namespace Based

variable [Fintype X] {D} {Q : InputLaw X} (b : D.Based Q)
include b

theorem common (i : Bool) :
    Q.Knows (pair frames (letter (V i))) (pair frames (letter v)) := by
  intro x y hx hy h
  obtain ⟨hf,hv⟩ := Prod.mk.inj h
  exact Prod.ext hf (D.cell (.fromV i) (b.supp _ hx) (b.supp _ hy)
    (by simpa [Agree,side,rule,letter] using hv))

theorem payoff :
    2 * (Q.E id - (8 - deficit Q)) ≤ 2 + payload Q := by
  have h₁ := Q.overlap _ _ _ id (b.common false) (b.common true) (by
    intro x y hx hy e₀ e₁
    have hv := (Prod.mk.inj (b.common false hx hy e₀)).2
    apply D.complete (b.supp _ hx) (b.supp _ hy) (Prod.mk.inj e₀).1 _ hv
    exact D.cell .bothV (b.supp _ hx) (b.supp _ hy) (by
      simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨(Prod.mk.inj e₀).2,(Prod.mk.inj e₁).2⟩))
  have h₂ := Q.recover (pair frames (letter v)) (letter w) frames id
    (fun _ _ _ _ e => (Prod.mk.inj e).1)
    (fun _ _ hx hy e hw => D.complete (b.supp _ hx) (b.supp _ hy)
      (Prod.mk.inj e).1 hw (Prod.mk.inj e).2)
  have hb (i : Bool) : Q.E (pair frames (letter (V i))) ≤ Q.E frames + 1 :=
    (Q.subadd _ _).trans (add_le_add_right (Q.word _ b.unit) _)
  unfold deficit payload
  linarith [hb true,hb false]

open scoped goldenRatio in
/-- The normalized storage bound retains the loss from the frame entropy deficit. -/
theorem entropy_bound_slack :
    Q.E id ≤ 9 + c - (1 - φ / 2) * deficit Q :=
  b.pathBounds.storage b.payoff

/-- The storage theorem for any finite law supported on a cell. -/
theorem entropy_bound : H Q.p ≤ (9 + c) * log (Fintype.card X) := by
  have h := b.pathBounds.storage_le b.payoff
  rw [Q.full id (fun _ _ _ _ e => e)] at h
  rw [← b.unit]
  exact (div_le_iff₀ Q.pos).mp h

end Based

end System

/-- A finite cell cannot exceed the storage exponent. -/
theorem cell_size {X : Type} [Finite X] [Nontrivial X] (S : Set (Label → X))
    (hne : S.Nonempty) (hc : Cell S) :
    (Nat.card S : ℝ) ≤ (Nat.card X : ℝ) ^ (9 + c) := by
  let _ := Fintype.ofFinite X
  have hx : (1 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.one_lt_card
  let D : System X := ⟨S,hne,hc⟩
  have hs : S.toFinset.Nonempty := by simpa
  let Q : InputLaw X := {
    p := uniform S.toFinset
    nn := uniform_nonneg _
    mass := mass_uniform hs
    unit := log (Fintype.card X)
    pos := log_pos hx }
  have b : D.Based Q := by
    refine ⟨rfl,?_⟩
    intro x hx
    change x ∈ S
    by_contra h
    simp [Q, uniform,h] at hx
  have h : H (uniform S.toFinset) ≤ (9 + c) * log (Fintype.card X) := b.entropy_bound
  rw [H_uniform hs] at h
  have ha := lt_trans zero_lt_one hx
  have hp : (0 : ℝ) < S.toFinset.card := by exact_mod_cast hs.card_pos
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Set.toFinset_card,
    ← log_le_log_iff hp (rpow_pos_of_pos ha _),log_rpow ha]
  exact h

/-- The length-zero case is included to match the rate API. -/
theorem storage (A : Type) [Finite A] [Nontrivial A] (k : ℕ) : StorageBound A k := by
  intro S hne hc
  cases k with
  | zero =>
    have h : Nat.card S = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,hne.to_subtype⟩
    rw [h]
    simp
  | succ n =>
    have h := cell_size S hne hc
    rw [show Nat.card (Word A (n+1)) = Nat.card A ^ (n+1) by
      rw [Word,Nat.card_fun,Nat.card_fin],Nat.cast_pow] at h
    rw [mul_comm (9 + c),rpow_natCast_mul (by positivity)]
    exact h

end NetworkCoding.GroupNetwork
