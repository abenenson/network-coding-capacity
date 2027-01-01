module

public import NetworkCoding.Irrational.TwoPair.Run
public import NetworkCoding.Irrational.TwoPair.Lift

/-!
# Two exceptional modes

In a short slot both X words carry a, the two mixers use 0 and a, and the
first processor passes W through. In a long slot let d be the full sum of
the payload shares at that slot. Put z = X_q + d and send X_p + z through
the hub. The two mixers use X_p + z and z. Each affected ordinary mixer
uses X_r - z, which cancels its own share. The second processor passes W
through and the second Y word vanishes at this slot.

`ordinary` proves the cancellation with only the listed side wires.
`decodeA` and `decodeB` prove the two recovery identities for every
abelian group. The map lemma lets the integer compiler test these identities
in quotients of the free group of message rows.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

open GroupNetwork.Label

namespace Pattern

variable {L : Type} [Fintype L]

def residual (P : Pattern L) := univ.filter fun i => P.tag i ≠ I
abbrev Load (P : Pattern L) (s t : Finset L) :=
  ↥(sᶜ) ⊕ ↥((s ∪ t)ᶜ) ⊕ ↥(P.residual \ t)

/-- Short slots omit the second A symbol, long slots omit the second B symbol.
Each long slot uses the residual at precisely that same coordinate. -/
structure Plan (P : Pattern L) where
  short : Finset L
  long : Finset L
  apart : Disjoint short long
  paid : long ⊆ P.residual
  put : Load P short long ↪ L

end Pattern

namespace Pattern.Plan

variable {L G H : Type} [Fintype L] [AddCommGroup G] [AddCommGroup H]
  {P : Pattern L} (D : P.Plan) (x y : Track → L → G)

abbrev p : Track := .inr false
abbrev q : Track := .inr true

def shift (P : Pattern L) (x : Track → L → G) (i : L) :=
  x q i + total x (P.tag i) i

def first (i : L) : G :=
  if i ∈ D.long then x p i + shift P x i else x p i

def send : Load P D.short D.long → G
  | .inl i => D.first x i.val
  | .inr (.inl i) => x q i.val
  | .inr (.inr i) => total x (P.tag i.val) i.val

def hub := Function.extend D.put (D.send x) 0

def mix : Track → L → G
  | .inl r, i => if i ∈ D.long ∧ P.tag i = demand r.val then x (.inl r) i - shift P x i
      else x (.inl r) i
  | .inr false, i => if i ∈ D.short then 0 else D.first x i
  | .inr true, i => if i ∈ D.long then shift P x i else x q i

def skip : Track → Finset L
  | .inl _ => ∅
  | .inr false => D.short
  | .inr true => D.long

def run : Run L G where
  F := P.value x
  Y := y
  U := D.hub x
  Z := D.mix x
  Q r i := (D.mix x r i + y r i) - if i ∈ D.skip r then 0 else x r i

theorem natural (f : G →+ H) :
    (D.run x y).map f = D.run (fun r => f ∘ x r) (fun r => f ∘ y r) := by
  let a := fun r => f ∘ x r
  have ht (j i) : f (total x j i) = total a j i := congrFun (total_map x f j) i
  have hs (i) : f (shift P x i) = shift P a i := by simp [shift,ht,a]
  have hf (i) : f (D.first x i) = D.first a i := by unfold first; split <;> simp [hs,a]
  have hu : f ∘ D.hub x = D.hub a := by
    funext i
    by_cases h : ∃ z, D.put z = i
    · obtain ⟨z,rfl⟩ := h
      simp only [hub,Function.comp_apply,D.put.injective.extend_apply]
      rcases z with z|z|z
      · exact hf _
      · rfl
      · exact ht _ _
    · simp [hub,Function.extend_apply' _ _ _ h]
  have hm (r i) : f (D.mix x r i) = D.mix a r i := by
    rcases r with r|(_|_) <;> simp only [mix] <;> split <;> simp [hs,hf,a]
  have hq : ((D.run x y).map f).Q = (D.run a (fun r => f ∘ y r)).Q := by
    funext r i
    simp only [Run.map,run,Function.comp_apply,map_sub,map_add,hm]
    split <;> simp [a]
  change Run.mk _ _ _ _ _ = Run.mk _ _ _ _ _
  rw [Run.mk.injEq]
  exact ⟨funext (value_map P x f),rfl,hu,funext fun r => funext (hm r),hq⟩

theorem stored (e : D.hub x = 0) (z : Load P D.short D.long) : D.send x z = 0 :=
  (D.put.injective.extend_apply (D.send x) 0 z).symm.trans (congrFun e _)

theorem second (hs : ∀ i ∈ D.short, x q i = x p i) (hp : x p = 0) (e : D.hub x = 0) :
    D.mix x q = 0 := by
  funext i
  change (if i ∈ D.long then shift P x i else x q i) = 0
  by_cases hi : i ∈ D.short
  · rw [ite_eq_right (disjoint_left.mp D.apart hi),hs i hi,hp]; rfl
  split
  · next h =>
    have he : D.first x i = 0 := D.stored x e (.inl ⟨i,mem_compl.mpr hi⟩)
    simpa [first,h,hp] using he
  · next h =>
    exact D.stored x e (.inr (.inl ⟨i,mem_compl.mpr (by simp [hi,h])⟩))

theorem ordinary (r : Free) (h : ∀ z ∈ sides (.inl r), P.value x z = 0)
    (hu : usesHub (.inl r) → D.hub x = 0) : D.mix x (.inl r) = 0 := by
  funext i
  have e := P.recover x r (fun z hz => h z (mem_union_left _ hz)) i
  change (if i ∈ D.long ∧ P.tag i = demand r.val then _ else _) = (0 : G)
  by_cases he : P.tag i = demand r.val
  · by_cases hj : P.tag i = I
    · have hn := (show ∀ r : Free, demand r.val ≠ I by decide +kernel) r
      exact False.elim (hn (he.symm.trans hj))
    have pay : payload r.val = true := by
      rcases P.tags i with a|a|a <;> simp_all [payload]
    have hq : x q = 0 := h (.inl q) (mem_union_right _ (by simp [pay,q]))
    rw [ite_eq_left he] at e
    by_cases hl : i ∈ D.long
    · simp [hl,he,e,shift,hq]
    · have hd : total x (P.tag i) i = 0 := D.stored x (hu pay)
        (.inr (.inr ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,hl⟩⟩))
      rw [he] at hd
      simp [hl,e,hd]
  · simp [he,e]

theorem decodeA (hx : ∀ i ∈ D.short, x q i = x p i) (hz : ∀ r, D.mix x r = 0) : x = 0 := by
  have hq (i : L) : x q i = 0 := by
    have h := congrFun (hz q) i
    change (if i ∈ D.long then shift P x i else x q i) = 0 at h
    split at h
    · next _ =>
      have hr (r : Free) : x (.inl r) i = 0 := by
        simpa [mix,h] using congrFun (hz (.inl r)) i
      have ht : total x (P.tag i) i = 0 := by
        rw [total,Finset.sum_apply]
        apply sum_eq_zero
        intro r _
        unfold raw
        split
        · exact hr _
        · rfl
      simpa [shift,ht] using h
    · exact h
  have hshift (i : L) (e : i ∈ D.long) : shift P x i = 0 := by
    simpa [q,mix,e] using congrFun (hz q) i
  funext r i
  rcases r with r|(_|_)
  · by_cases h : i ∈ D.long
    · simpa [mix,h,hshift i h] using congrFun (hz (.inl r)) i
    · simpa [mix,h] using congrFun (hz (.inl r)) i
  · by_cases hs : i ∈ D.short
    · exact (hx i hs).symm.trans (hq i)
    by_cases h : i ∈ D.long
    · simpa [p,mix,hs,first,h,hshift i h] using congrFun (hz p) i
    · simpa [p,mix,hs,first,h] using congrFun (hz p) i
  · exact hq i

theorem decodeB (hy : ∀ i ∈ D.long, y q i = 0)
    (hz : ∀ r, (D.run x y).Q r = 0) : y = 0 := by
  have hs (i : L) (e : i ∈ D.long) : shift P x i = 0 := by
    have z := congrFun (hz q) i
    change (if i ∈ D.long then shift P x i else x q i) + y q i -
      (if i ∈ D.long then 0 else x q i) = 0 at z
    simpa [e,hy i e] using z
  funext r i
  have h := congrFun (hz r) i
  rcases r with r|(_|_)
  · by_cases e : i ∈ D.long
    · simpa [run,mix,skip,e,hs i e] using h
    · simpa [run,mix,skip,e] using h
  · by_cases e : i ∈ D.long
    · have a := disjoint_right.mp D.apart e
      simpa [run,mix,skip,first,e,a,hs i e,p] using h
    · by_cases a : i ∈ D.short <;> simpa [run,mix,skip,first,e,a,p] using h
  · by_cases e : i ∈ D.long
    · exact hy i e
    · simpa [run,mix,skip,e,q] using h

theorem valid (hx : ∀ i ∈ D.short, x q i = x p i)
    (hy : ∀ i ∈ D.long, y q i = 0) :
    (D.run x y).Valid (x = 0) (y = 0) := by
  constructor
  · intro e
    subst x
    refine ⟨?_,fun _ => rfl⟩
    have ht (j) : total (0 : Track → L → G) j = 0 := by
      apply sum_eq_zero
      intro r _
      unfold raw
      split <;> rfl
    change D.hub (0 : Track → L → G) = 0
    funext i
    by_cases h : ∃ z, D.put z = i
    · obtain ⟨z,rfl⟩ := h
      rw [hub,D.put.injective.extend_apply]
      rcases z with z|z|z <;> simp [send,first,shift,ht]
    · exact Function.extend_apply' _ _ _ h
  · rintro rfl i; rfl
  · exact P.gates x
  · rintro (r|(_|_)) h hu
    · exact D.ordinary x r h hu
    · funext i
      change (if i ∈ D.short then 0 else D.first x i) = 0
      split
      · rfl
      · next e => exact D.stored x (hu rfl) (.inl ⟨i,mem_compl.mpr e⟩)
    · exact D.second x hx (h (.inl p) (mem_singleton_self _)) (hu rfl)
  · intro r he hw
    change x r = 0 at he
    change D.mix x r + y r = 0 at hw
    funext i
    have e : D.mix x r i + y r i = 0 := congrFun hw i
    simp [run,e,he]
  · exact D.decodeA x hx
  · exact D.decodeB x y hy

end Pattern.Plan

end NetworkCoding.TwoPair
