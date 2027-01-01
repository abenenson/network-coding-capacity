module

public import NetworkCoding.Irrational.TwoPair.Modes

/-!
# Fitting both messages into the available coordinates

Count the free coordinates for each source and assign slots for residual sums.
The resulting inequalities suffice to compile a storage pattern into a code.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

namespace Pattern.Plan

variable {L G H : Type} [Fintype L] [AddCommGroup G] [AddCommGroup H]

abbrev Room (s : Finset L) := (Free × L) ⊕ L ⊕ ↥(sᶜ)

theorem room_card (s : Finset L) :
    Fintype.card (Room s) = 37 * Fintype.card L - s.card := by
  have := card_le_univ s
  simp only [Room,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,counts.1,card_compl]
  omega

def putData {s : Finset L} (a : Bool) (m : Room s → G) : Track → L → G
  | .inl r, i => m (.inl (r,i))
  | .inr false, i => m (.inr (.inl i))
  | .inr true, i => if hi : i ∈ sᶜ then m (.inr (.inr ⟨i,hi⟩))
      else if a then m (.inr (.inl i)) else 0

theorem put_zero {s : Finset L} (a : Bool) (m : Room s → G) : putData a m = 0 ↔ m = 0 := by
  constructor
  · intro e
    funext u
    rcases u with ⟨r,i⟩|i|i
    · exact congrFun (congrFun e (.inl r)) i
    · exact congrFun (congrFun e p) i
    · simpa [q,putData,i.property] using congrFun (congrFun e q) i.val
  · rintro rfl
    funext r i
    rcases r with r|(_|_) <;> simp [putData]

variable {k : ℕ} {s : Finset L} (e : Fin k ↪ Room s)
def scatter (a : Bool) (m : Word G k) := putData a (Function.extend e m 0)

theorem scatter_zero (a : Bool) (m : Word G k) (f : G →+ H) :
    (fun i => f ∘ scatter e a m i) = 0 ↔ f ∘ m = 0 := by
  let z := Function.extend e m 0
  have he : (fun i => f ∘ scatter e a m i) = putData a (f ∘ z) := by
    funext r i
    rcases r with r|(_|_) <;> simp only [scatter,putData,Function.comp_apply,z]
    split
    · rfl
    · split <;> simp
  rw [he,put_zero]
  constructor
  · intro h
    funext i
    simpa [z,e.injective.extend_apply] using congrFun h (e i)
  · intro h
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hi
      simpa [z,e.injective.extend_apply] using congrFun h j
    · simp [z,Function.extend_apply' _ _ _ hi]

variable {P : Pattern L} (D : P.Plan)

theorem realize {l : ℕ} (hl : 0 < l) (hc : Fintype.card L = l)
    (ha : k + D.short.card ≤ 37*l) (hb : k + D.long.card ≤ 37*l) : Achieves k l := by
  let u := Fintype.equivOfCardEq (α := Fin l) (β := L) (by simp [hc])
  let a : Fin k ↪ Room D.short :=
    (Function.Embedding.nonempty_of_card_le (by rw [room_card,Fintype.card_fin,hc]; omega)).some
  let b : Fin k ↪ Room D.long :=
    (Function.Embedding.nonempty_of_card_le (by rw [room_card,Fintype.card_fin,hc]; omega)).some
  let x := scatter a true (basisInput k false)
  let y := scatter b false (basisInput k true)
  apply compile hl u (D.run x y)
  intro G _ f
  rw [natural,← scatter_zero a true,← scatter_zero b false]
  apply D.valid
  · intro i hi
    simp [q,p,x,scatter,putData,hi]
  · intro i hi
    simp [q,y,scatter,putData,hi]

end Pattern.Plan

open Pattern

/-- A parallel family of storage coordinates with b residual sums. -/
def Store (l b : ℕ) := ∃ (L : Type) (_ : Fintype L) (P : Pattern L),
  Fintype.card L = l ∧ P.residual.card = b

@[simp] theorem Pattern.mem_residual {L : Type} [Fintype L] (P : Pattern L) (i : L) :
    i ∈ P.residual ↔ P.tag i ≠ Label.I := by simp [Pattern.residual]

theorem Store.add {l b m d : ℕ} (h : Store l b) (g : Store m d) : Store (l+m) (b+d) := by
  obtain ⟨L,_,P,rfl,rfl⟩ := h
  obtain ⟨M,_,Q,rfl,rfl⟩ := g
  refine ⟨L ⊕ M,inferInstance,P.append Q,Fintype.card_sum,?_⟩
  have e : (P.append Q).residual = P.residual.disjSum Q.residual := by
    ext i
    cases i <;> simp [append]
  rw [e,card_disjSum]

theorem Store.padding (l : ℕ) : Store l l :=
  ⟨Fin l,inferInstance,emptyStrings _,Fintype.card_fin _,by simp [Pattern.residual,emptyStrings]⟩

theorem Store.strings {m : GroupNetwork.Counts} {t : ℕ} (D : GroupNetwork.Layout m t) :
    Store t (t-D.half) := by
  refine ⟨Fin t,inferInstance,Pattern.strings D,Fintype.card_fin _,?_⟩
  let pos := fun j => D.slots (.inr (D.pieces (false,j)))
  have e : (Pattern.strings D).residualᶜ = univ.image pos := by
    ext i
    obtain ⟨a|b,rfl⟩ := D.slots.surjective i
    · simp [Pattern.strings,loss,pos]
    · obtain ⟨⟨_|_,j⟩,rfl⟩ := D.pieces.surjective b <;> simp [Pattern.strings,loss,pos]
  have inj : Function.Injective pos := by intro i j h; simpa [pos] using h
  rw [← compl_compl (Pattern.strings D).residual,card_compl,e,card_image_of_injective _ inj,
    card_univ,Fintype.card_fin,Fintype.card_fin]

theorem Store.build {l b k : ℕ} (h : Store l b) (hl : 0 < l) (s t : ℕ)
    (fit : s+t ≤ l) (pay : t ≤ b) (load : b+l ≤ 2*(s+t))
    (ha : k+s ≤ 37*l) (hb : k+t ≤ 37*l) : Achieves k l := by
  obtain ⟨L,_,P,hL,hP⟩ := h
  obtain ⟨T,ht,et⟩ := exists_subset_card_eq (show t ≤ P.residual.card by omega)
  obtain ⟨S,hs,es⟩ := exists_subset_card_eq (show s ≤ Tᶜ.card by rw [card_compl]; omega)
  have hd : Disjoint S T := disjoint_left.mpr fun _ hi => mem_compl.mp (hs hi)
  have hc : Fintype.card (Load P S T) ≤ Fintype.card L := by
    simp only [Load,Fintype.card_sum,Fintype.card_coe,card_compl,card_union_of_disjoint hd,
      card_sdiff_of_subset ht]
    omega
  let D : P.Plan := ⟨S,T,hd,ht,(Function.Embedding.nonempty_of_card_le hc).some⟩
  exact D.realize hl hL (by change k+S.card ≤ _; omega) (by change k+T.card ≤ _; omega)

end NetworkCoding.TwoPair
