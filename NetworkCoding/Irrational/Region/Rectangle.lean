module

public import NetworkCoding.Irrational.Region.Weighted

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair.Region

open Finset Network Node
open scoped Classical

/-! # Independent source lengths

Use the first coordinates in an ambient word of length m+n. This represents
unrestricted unequal source and sink maps. At a source, compose its encoder
with prefix extraction, and at the corresponding sink append the fixed
symbol to the decoded word. Conversely a source may pad before encoding
and a sink may discard the suffix. The latter can only add successes.
No condition is imposed on a code outside this rectangle.
-/

variable {A : Type} {m n k l : ℕ}

def pad (k : ℕ) (z : A) (u : Word A m) : Word A k :=
  fun i => if h : i.val < m then u ⟨i.val,h⟩ else z

theorem pad_prefix (h : m ≤ k) (z : A) (u : Word A m) :
    pad k z u ∘ Fin.castLE h = u := by
  funext i
  simp [pad]

def input (z : A) (u : Word A m) (v : Word A n) : graph.Input A (m+n) :=
  fun b => cond b (pad (m+n) z v) (pad (m+n) z u)

def Exact (C : graph.Code A (m+n) l) (z : A) : Prop :=
  ∀ (u : Word A m) (v : Word A n), input z u v ∈ C.successSet

structure Block (A : Type) where
  m : ℕ
  n : ℕ
  l : ℕ
  z : A
  code : graph.Code A (m+n) l

namespace Block

variable (B : Block A)

def rate : ℝ × ℝ := ((B.m : ℝ) / B.l,(B.n : ℝ) / B.l)

def winners := {p : Word A B.m × Word A B.n // input B.z p.1 p.2 ∈ B.code.successSet}

instance [Finite A] : Finite B.winners := by unfold winners; infer_instance

def prob [Finite A] : ℝ :=
  (Nat.card B.winners : ℝ) / (Nat.card A : ℝ) ^ (B.m+B.n)

theorem prob_one [Finite A] [Nonempty A] (h : Exact B.code B.z) : B.prob = 1 := by
  have e : B.winners ≃ Word A B.m × Word A B.n :=
    ⟨Subtype.val,fun p => ⟨p,h _ _⟩,fun _ => rfl,fun _ => rfl⟩
  have ha : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  rw [prob,Nat.card_congr e,Nat.card_prod,Word,Nat.card_fun,Nat.card_fun,
    Nat.card_fin,Nat.card_fin,← pow_add,Nat.cast_pow,div_self (by positivity)]

private def embed (p : B.winners) : B.code.successSet :=
  ⟨input B.z p.val.1 p.val.2,p.property⟩

private theorem inj : Function.Injective B.embed := by
  intro a b e
  apply Subtype.ext
  apply Prod.ext
  · have he : pad (B.m+B.n) B.z a.val.1 = pad (B.m+B.n) B.z b.val.1 :=
      congrFun (congrArg Subtype.val e) false
    rw [← pad_prefix (Nat.le_add_right B.m B.n) B.z a.val.1, he,pad_prefix]
  · have he : pad (B.m+B.n) B.z a.val.2 = pad (B.m+B.n) B.z b.val.2 :=
      congrFun (congrArg Subtype.val e) true
    rw [← pad_prefix (Nat.le_add_left B.n B.m) B.z a.val.2, he,pad_prefix]

open Read
open GroupNetwork (c)

private theorem counts_rect [Finite A] [Nontrivial A] :
    let a := Nat.card A
    let K := a ^ B.l
    let S := Nat.card B.winners
    S ≤ a ^ B.n * K ^ 37 ∧ S ≤ a ^ B.m * K ^ 37 ∧
    (S : ℝ) ≤ (K : ℝ) ^ (73+c/2) ∧ S ^ 2 ≤ a ^ B.n * K ^ 110 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B.winners
  let _ := Fintype.ofFinite B.code.successSet
  have : NeZero B.l := ⟨B.code.positive.ne'⟩
  let s := univ.image B.embed
  have hc : s.card = Nat.card B.winners := by
    unfold s
    rw [card_image_of_injective _ B.inj,card_univ,Nat.card_eq_fintype_card]
  have hw (i : ℕ) : Fintype.card (Word A i) = Nat.card A ^ i := by
    rw [← Nat.card_eq_fintype_card,Word,Nat.card_fun,Nat.card_fin]
  have ht : Fintype.card (Track → Word A B.l) = (Nat.card A ^ B.l) ^ 37 := by
    rw [Fintype.card_fun,counts.2.1,hw]
  have hp : (s.image second).card ≤ Nat.card A ^ B.n := by
    unfold s
    rw [image_image,← hw]
    refine (card_le_card (t := univ.image (pad (B.m+B.n) B.z : Word A B.n → _)) ?_).trans
      (card_image_le.trans_eq card_univ)
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨a.val.2,mem_univ _,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · let f := fun p : B.winners => (p.val.2,W B.code (B.embed p))
    have hi : Function.Injective f := by
      intro p q e
      apply B.inj
      apply recoverA _ (Prod.mk.inj e).2
      exact congrArg (pad (B.m+B.n) B.z) (Prod.mk.inj e).1
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_prod,hw,ht,← Nat.card_eq_fintype_card] at h
    exact h
  · let f := fun p : B.winners => (p.val.1,Q B.code (B.embed p))
    have hi : Function.Injective f := by
      intro p q e
      apply B.inj
      apply Subtype.ext
      funext i
      change Bool at i
      cases i
      · exact congrArg (pad (B.m+B.n) B.z) (Prod.mk.inj e).1
      · exact recoverB (Prod.mk.inj e).2
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_prod,hw,ht,← Nat.card_eq_fintype_card] at h
    exact h
  · have h := Read.count B.code
    rw [hw] at h
    apply le_trans _ h
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_le_of_injective _ B.inj
  · have h := weighted_count s hp
    rw [hc,hw] at h
    exact h

/-- The last exponent controls the square of the success probability. -/
theorem finite_bounds [Finite A] [Nontrivial A] :
    let a := (Nat.card A : ℝ)
    B.prob ≤ a ^ (37*(B.l : ℝ)-B.m) ∧
    B.prob ≤ a ^ (37*(B.l : ℝ)-B.n) ∧
    B.prob ≤ a ^ ((73+c/2)*B.l-B.m-B.n) ∧
    B.prob ^ 2 ≤ a ^ (110*(B.l : ℝ)-2*B.m-B.n) := by
  let a := (Nat.card A : ℝ)
  have ha : 0 < a := by unfold a; exact_mod_cast Nat.card_pos
  obtain ⟨h₁,h₂,h₃,h₄⟩ := B.counts_rect
  have castBound (d t : ℕ) {x : ℕ}
      (h : x ≤ Nat.card A ^ d * (Nat.card A ^ B.l) ^ t) :
      (x : ℝ) ≤ a ^ ((d : ℝ) + B.l * (t : ℝ)) := by
    rw [Real.rpow_add ha,Real.rpow_natCast,Real.rpow_mul_natCast ha.le,Real.rpow_natCast]
    unfold a
    exact_mod_cast h
  have den : 0 < a ^ (B.m+B.n) := by positivity
  change (Nat.card B.winners : ℝ) ≤ ((Nat.card A ^ B.l : ℕ) : ℝ) ^ (73+c/2) at h₃
  rw [Nat.cast_pow,← Real.rpow_natCast_mul ha.le] at h₃
  unfold prob
  refine ⟨(div_le_div_of_nonneg_right (castBound _ _ h₁) den.le).trans_eq ?_,
    (div_le_div_of_nonneg_right (castBound _ _ h₂) den.le).trans_eq ?_,
    (div_le_div_of_nonneg_right h₃ den.le).trans_eq ?_,?_⟩
  · rw [← Real.rpow_natCast a (B.m+B.n),← Real.rpow_sub ha]
    congr 1
    push_cast
    ring
  · rw [← Real.rpow_natCast a (B.m+B.n),← Real.rpow_sub ha]
    congr 1
    push_cast
    ring
  · rw [← Real.rpow_natCast a (B.m+B.n),← Real.rpow_sub ha]
    congr 1
    push_cast
    ring
  · rw [div_pow,← Nat.cast_pow]
    refine (div_le_div_of_nonneg_right (castBound _ _ h₄) (sq_nonneg _)).trans_eq ?_
    rw [← pow_mul,← Real.rpow_natCast a ((B.m+B.n)*2),← Real.rpow_sub ha]
    congr 1
    push_cast
    ring

end Block

end NetworkCoding.TwoPair.Region
