module

public import NetworkCoding.Irrational.TwoPair

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair.Region

open Finset Network Node
open scoped Classical

/-! # A weighted count of successful pairs

Keep the actual projection on source B throughout. The two applications
of Cauchy–Schwarz are over the first mixer word and over B, respectively.
-/

private theorem refineCount {S I J : Type} [DecidableEq I] [DecidableEq J] (s : Finset S) (f : S → I) (g : S → J)
    (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) :
    (s.image f).card ≤ (s.image g).card := by
  let t := s.image fun a => (f a,g a)
  have hi : Set.InjOn Prod.snd (t : Set (I × J)) := by
    intro x hx y hy e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Prod.ext (h a ha b hb e) e
  have hc := (card_image_le (s := t) (f := Prod.fst)).trans_eq (card_image_of_injOn hi).symm
  simpa only [t,image_image,Function.comp_def] using hc

private theorem pairs {S I J : Type} [DecidableEq I] [DecidableEq J] (s : Finset S) (f : S → I) (g : S → J) :
    (∑ i ∈ s.image f, ((s.filter fun a => f a = i).image g).card) =
      (s.image fun a => (f a,g a)).card := by
  rw [card_eq_sum_card_image Prod.fst (s.image fun a => (f a,g a)),image_image]
  apply sum_congr rfl
  intro i _
  rw [← card_image_of_injective _ (show Function.Injective (Prod.mk i : J → I × J) from fun _ _ e => (Prod.mk.inj e).2)]
  simp only [image_image]
  congr 1
  ext ⟨x,y⟩
  simp [Function.comp_def]
  grind

variable {A : Type} [Nonempty A] {k l : ℕ} {C : graph.Code A k l}
open Read

def second (s : C.successSet) : Word A k := s.val true

omit [Nonempty A] in
theorem recoverB {s t : C.successSet} (e : Q C s = Q C t) : second s = second t := by
  apply C.demand_eq true s.property t.property
  funext u
  obtain ⟨d,hd⟩ := u
  change Node at d
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show d ∈ univ.image proc from hd)
  exact congrFun e j

private theorem sameY {s t : C.successSet} (e : second s = second t) (i : Track) :
    Y C i s = Y C i t := C.local_signals.source_eq (i := true) rfl e

theorem recoverA {s t : C.successSet} (e : second s = second t) (w : W C s = W C t) :
    s = t := by
  apply Subtype.ext
  funext i
  change Bool at i
  cases i
  · apply C.demand_eq false s.property t.property
    funext u
    obtain ⟨d,hd⟩ := u
    change Node at d
    change d ∈ univ.image y ∪ univ.image out at hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact split_eq hd (by simp) rfl (sameY e i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact split_eq hd (by simp) rfl (congrFun w i)
  · exact e

private theorem mixer {s t : C.successSet} (e : second s = second t)
    (u : U C s = U C t) (i : Track) (hs : ∀ z ∈ sides i, F C s z = F C t z) :
    W C s i = W C t i := by
  apply relay (by simp)
  intro d hd
  rcases mem_insert.mp hd with rfl|h
  · exact split_eq hd (by simp) rfl (sameY e i)
  rcases mem_union.mp h with h|h
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact wire_eq z (hs z hz) hd
  split at h <;> simp at h
  subst d
  exact split_eq hd (by simp) rfl u

private abbrev wp (s : C.successSet) := W C s (.inr false)
private abbrev wq (s : C.successSet) := W C s (.inr true)
private abbrev xp (s : C.successSet) := X C (.inr false) s
private abbrev pair (s : C.successSet) := (wp s,xp s)

variable [Fintype A]

private theorem productBound {S I J : Type} [DecidableEq I] [DecidableEq J] (s : Finset S) (f : S → I) (g : S → J) :
    (s.image fun x => (f x,g x)).card ≤ (s.image f).card * (s.image g).card := by
  rw [← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ ha⟩

set_option maxHeartbeats 800000 in
private theorem within (s : Finset C.successSet)
    (hb : ∀ a ∈ s, ∀ b ∈ s, second a = second b) :
    s.card ^ 2 ≤ Fintype.card (Word A l) ^ 72 * (s.image pair).card := by
  let K := Fintype.card (Word A l)
  let T := fun w => s.filter fun a => wp a = w
  let n := fun w => ((T w).image (U C)).card
  let m := fun w => ((T w).image xp).card
  have hn : ∑ w ∈ s.image wp, n w ≤ K := by
    unfold n T
    rw [pairs]
    refine (refineCount _ _ (U C) ?_).trans (card_le_univ _)
    intro a ha b hb' e
    exact Prod.ext (mixer (hb a ha b hb') e _ (by simp [sides])) e
  have hm : ∑ w ∈ s.image wp, m w = (s.image pair).card := pairs s wp xp
  have localBound (w : Word A l) : (T w).card ^ 2 ≤ n w * (K ^ 71 * m w) := by
    let r := fun a : C.successSet => fun i : Free => W C a (.inl i)
    have sub := fun a (ha : a ∈ T w) => (mem_filter.mp ha).1
    have inj : Set.InjOn (fun a => (wq a,r a)) (T w : Set C.successSet) := by
      intro a ha b hb' e
      apply recoverA (hb _ (sub a ha) _ (sub b hb'))
      funext i
      rcases i with i|(_|_)
      · exact congrFun (Prod.mk.inj e).2 i
      · exact (mem_filter.mp ha).2.trans (mem_filter.mp hb').2.symm
      · exact (Prod.mk.inj e).1
    have h₁ : (T w).card ≤ ((T w).image wq).card * K ^ 35 := by
      refine (card_image_of_injOn inj).symm.le.trans ((productBound _ wq r).trans
        (Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq ?_)))
      rw [Fintype.card_fun,counts.1]
    have h₂ : ((T w).image wq).card ≤ n w * m w := by
      refine (refineCount _ _ (fun a => (U C a,xp a)) ?_).trans (productBound _ _ _)
      intro a ha b hb' e
      apply mixer (hb _ (sub a ha) _ (sub b hb')) (Prod.mk.inj e).1
      intro z hz
      obtain rfl := mem_singleton.mp hz
      exact (Prod.mk.inj e).2
    calc
      _ ≤ (((T w).image wq).card * K ^ 35) ^ 2 := Nat.pow_le_pow_left h₁ _
      _ ≤ (K * K ^ 35) * ((n w * m w) * K ^ 35) := by
        rw [sq]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (card_le_univ _)) (Nat.mul_le_mul_right _ h₂)
      _ = _ := by ring
  rw [card_eq_sum_card_image wp s]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := n) (g := fun w => K ^ 71 * m w)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun w _ => localBound w)).trans ?_
  rw [← mul_sum,hm]
  exact (Nat.mul_le_mul_right _ hn).trans_eq (by unfold K; ring)

private theorem globalPairs (s : Finset C.successSet) :
    (s.image fun a => (second a,pair a)).card ≤ Fintype.card (Word A l) ^ 38 := by
  let r := fun a : C.successSet =>
    (pair a,Q C a (.inr true),fun i : Free => Q C a (.inl i))
  refine (refineCount _ _ r ?_).trans ((card_le_univ _).trans_eq ?_)
  · intro a _ b _ e
    obtain ⟨ep,eq⟩ := Prod.mk.inj e
    refine Prod.ext (recoverB ?_) ep
    funext i
    rcases i with i|(_|_)
    · exact congrFun (Prod.mk.inj eq).2 i
    · rw [← q_spec,← q_spec]
      exact congrArg (Read.q C _) ep
    · exact (Prod.mk.inj eq).1
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      show Fintype.card (Free → Word A l) = Fintype.card (Word A l) ^ Fintype.card Free from
        Fintype.card_fun,counts.1]
    ring

/-- Squared joint successes on any subset, charging only the actual B projection. -/
theorem weighted_count (s : Finset C.successSet) {N : ℕ} (h : (s.image second).card ≤ N) :
    s.card ^ 2 ≤ N * Fintype.card (Word A l) ^ 110 := by
  let K := Fintype.card (Word A l)
  let T := fun b => s.filter fun a => second a = b
  rw [card_eq_sum_card_image second s]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := fun _ => 1)
    (g := fun b => K ^ 72 * ((T b).image pair).card)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) ?_).trans ?_
  · intro b _
    rw [one_mul]
    exact within (T b) fun _ ha _ hd => (mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm
  · unfold T
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum,pairs]
    exact Nat.mul_le_mul h ((Nat.mul_le_mul_left _ (globalPairs s)).trans_eq (by unfold K; ring))

end NetworkCoding.TwoPair.Region
