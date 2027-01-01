module

public import NetworkCoding.Irrational.TwoPair.Pattern

/-!
# From stored words to signals on the circuit

Sum the shares of each word to recover its value. The request rules and the
other shares in a bundle then determine the requested input.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

open GroupNetwork.Label

namespace Pattern

variable {L G H : Type} [AddCommGroup G] [AddCommGroup H]
variable (P : Pattern L) (x : Track → L → G)

def raw (r : Request) : L → G :=
  if h : computed r = false then x (.inl ⟨r,h⟩) else 0

def total (j : Label) := ∑ r ∈ bundle j, raw x r

def value : Wire → L → G
  | .inl i => x i
  | .inr (.inl r) => P.cell (total x) (demand r) - total x (demand r)
  | .inr (.inr p) => total x (frame p.1 p.2)

theorem total_map (f : G →+ H) (j : Label) :
    f ∘ total x j = total (fun i => f ∘ x i) j := by
  funext i
  simp only [total,Function.comp_apply,Finset.sum_apply,map_sum]
  apply sum_congr rfl
  intro r _
  unfold raw
  split <;> simp

theorem value_map (f : G →+ H) (z : Wire) :
    f ∘ P.value x z = P.value (fun i => f ∘ x i) z := by
  rcases z with i|r|p
  · rfl
  · funext i
    have hc := P.natural f (total x) (demand r)
    simp only [total_map] at hc
    simp only [value,Function.comp_apply,Pi.sub_apply,map_sub]
    exact congrArg₂ (· - ·) (congrFun hc i) (congrFun (total_map x f _) i)
  · exact total_map _ _ _

theorem share_eq (r : Request) :
    P.value x (share r) = raw x r +
      if computed r then P.cell (total x) (demand r) - total x (demand r) else 0 := by
  cases e : computed r <;> simp [share,raw,e,value]

theorem structure_bundle : ∀ j, (plain j = true ∧
    (∀ r ∈ bundle j, computed r = false)) ∨
    ∃ r ∈ bundle j, computed r = true ∧ ∀ u ∈ bundle j, computed u = true → u = r := by
  decide +kernel

theorem total_zero (j : Label) (hs : ∀ r ∈ bundle j, P.value x (share r) = 0) :
    P.cell (total x) j = 0 := by
  rcases structure_bundle j with ⟨hp,h⟩|⟨r,hr,he,hu⟩
  · have e : total x j = 0 := sum_eq_zero fun r hr => by
      simpa [share_eq,h r hr] using hs r hr
    funext i
    simp [P.pass _ _ hp,e]
  · have e := sum_eq_zero hs
    simp only [share_eq,sum_add_distrib] at e
    rw [add_comm,sum_eq_single_of_mem r hr (fun u h neq => by
      simp [show ¬ computed u = true from fun he => neq (hu u h he)]),
      ite_eq_left he,(mem_filter.mp hr).2] at e
    change (_ - total x j) + total x j = 0 at e
    simpa using e

theorem available (r : Request) (hs : ∀ z ∈ args r, P.value x z = 0) :
    P.cell (total x) (demand r) = 0 := by
  apply P.rules
  intro j hj
  have h (z) (hz : z ∈ readWord j) : P.value x z = 0 :=
    hs z (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hz⟩))
  unfold readWord at h
  split at h
  · next p hp =>
      have hj' := (show ∀ j p, main j = some p → frame p.1 p.2 = j by decide +kernel) j p hp
      rw [← hj']
      have ht : total x (frame p.1 p.2) = 0 := h _ (mem_singleton_self _)
      funext i
      have he : plain (frame p.1 p.2) = true := by simp [frame]; split <;> rfl
      simp [P.pass _ _ he,ht]
  · exact P.total_zero x j (fun u hu => h _ (mem_image_of_mem _ hu))

theorem sibling (r u : Request) (hu : u ∈ (bundle (demand r)).erase r)
    (hs : ∀ z ∈ args r, P.value x z = 0) :
    P.value x (share u) = 0 :=
  hs _ (mem_union_left _ (mem_image_of_mem _ hu))

theorem gates (g : Gate) (hs : ∀ z ∈ inputs g, P.value x z = 0) :
    P.value x (.inr g) = 0 := by
  cases g with
  | inr p =>
    change total x (frame p.1 p.2) = 0
    apply sum_eq_zero
    intro r hr
    have he := hs _ (mem_image_of_mem share hr)
    unfold raw
    split
    · next e => simpa [share,e,value] using he
    · rfl
  | inl r =>
    have e : total x (demand r.val) = 0 := by
      apply sum_eq_zero
      intro u hu
      by_cases eq : u = r.val
      · subst u; simp [raw,r.property]
      have hz := P.sibling x r.val u (mem_erase.mpr ⟨eq,hu⟩) hs
      unfold raw
      split
      · next he => simpa [share,he,value] using hz
      · rfl
    change P.cell (total x) (demand r.val) - total x (demand r.val) = 0
    rw [P.available x _ hs,e,sub_zero]

theorem recover (r : Free) (hs : ∀ z ∈ args r.val, P.value x z = 0)
    (i : L) : x (.inl r) i =
      if P.tag i = demand r.val then total x (demand r.val) i else 0 := by
  have hc := P.available x _ hs
  have hb (u) (hu : u ∈ (bundle (demand r.val)).erase r.val) :=
    P.sibling x r.val u hu hs
  rcases structure_bundle (demand r.val) with ⟨hp,h⟩|⟨u,hu,he,uniq⟩
  · have e : total x (demand r.val) = x (.inl r) := by
      unfold total
      rw [sum_eq_single_of_mem r.val (by simp [bundle]) (fun u hu neq => by
        simpa [share_eq,h u hu] using hb u (mem_erase.mpr ⟨neq,hu⟩))]
      simp [raw,r.property]
    have a := P.pass (total x) _ hp i
    rw [hc,e] at a
    rw [e]
    split <;> simp_all
  · have ne : u ≠ r.val := by rintro rfl; simp [r.property] at he
    have hz := hb u (mem_erase.mpr ⟨ne,hu⟩)
    rw [share_eq,ite_eq_left he,(mem_filter.mp hu).2,hc] at hz
    have ht : total x (demand r.val) = 0 := by simpa [raw,he] using hz
    have hx : x (.inl r) = 0 := by
      unfold total at ht
      rw [sum_eq_single_of_mem r.val (by simp [bundle]) (fun a ha neq => by
        by_cases hh : computed a = true
        · simp [raw,hh]
        simpa [share_eq,hh] using hb a (mem_erase.mpr ⟨neq,ha⟩))] at ht
      simpa [raw,r.property] using ht
    simp [hx,ht]

end Pattern

end NetworkCoding.TwoPair
