module

public import NetworkCoding.Irrational.TwoPair.Storage
public import NetworkCoding.Irrational.TwoPair.Selection

/-!
# Reducing share assignments to storage cells

For a word j, use the union of its request lists. Charge a successful input
only when its own full tuple comes first in this union. This counts the
multiplicity of a fibre directly. Two charged inputs agreeing on a request
side must have the same tuple, since each tuple occurs in both unions.
Consequently their old words agree, including any separately computed main.

The coarse bound costs one degree factor per word. It applies unchanged to
coordinatewise powers, so the degree product disappears in `Sheet.bound`.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

/-- A wire records the single word entering its splitter. -/
structure Sheet {S X : Type} (F : S → Wire → X) : Prop where
  separate : ∀ s t, (∀ i, F s (.inl i) = F t (.inl i)) → s = t
  gate : ∀ g s t, (∀ z ∈ inputs g, F s z = F t z) → F s (.inr g) = F t (.inr g)
  track : ∀ i s t, (∀ z ∈ sides i, F s z = F t z) → F s (.inl i) = F t (.inl i)

def degree (j : Label) := (bundle j).card
def excess (j : Label) := degree j - 1
def overhead := ∏ j, degree j

theorem cost : ∑ j, excess j = 25 := by decide +kernel
theorem positive : 0 < overhead := by decide +kernel

namespace Sheet

open Storage

variable {S X : Type} {F : S → Wire → X} (h : Sheet F)
include h

theorem extra (s t : S) (i : Bool) : F s (.inl (.inr i)) = F t (.inl (.inr i)) := by
  have a := h.track (.inr false) s t (by simp [sides])
  cases i
  · exact a
  · exact h.track _ s t (by simpa [sides] using a)

theorem recover (r : Request) (s t : S)
    (hs : ∀ z ∈ args r, F s z = F t z) : F s (share r) = F t (share r) := by
  unfold share
  split
  · exact h.gate _ _ _ hs
  · apply h.track
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact hs z hz
    split at hz <;> simp at hz
    subst z
    exact h.extra _ _ _

theorem read_eq (j : Label) (s t : S)
    (hs : ∀ r ∈ bundle j, F s (share r) = F t (share r)) :
    ∀ z ∈ readWord j, F s z = F t z := by
  intro z hz
  unfold readWord at hz
  split at hz
  · next p hp =>
      have hj : frame p.1 p.2 = j := by
        revert hp
        exact (show ∀ j p, main j = some p → frame p.1 p.2 = j by decide +kernel) j p
      rw [mem_singleton] at hz
      subst z
      apply h.gate
      intro u hu
      change u ∈ (bundle (frame p.1 p.2)).image share at hu
      rw [hj] at hu
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
      exact hs r hr
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    exact hs r hr

omit h in
theorem packed [Fintype X] [Nontrivial X] (j : Label) :
    Nonempty ((↥(readWord j) → X) ↪ Ty X (Request → X) j) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_coe]
  have small : ∀ i, (readWord i).card ≤ 1 ∨
      (readWord i).card ≤ Fintype.card Request ∧
        (match i with | .DA .. | .DB .. | .w | .v => true | _ => false) = true := by
    decide +kernel
  have h1 := small j
  cases j <;> unfold Ty <;> simp only [Fintype.card_fun]
  all_goals first
    | exact (Nat.pow_le_pow_right Fintype.card_pos
        (show _ ≤ 1 from h1.resolve_right (fun a => Bool.false_ne_true a.2))).trans (pow_one _).le
    | apply Nat.pow_le_pow_right Fintype.card_pos
      exact h1.elim (fun a => a.trans Fintype.card_pos) And.left

variable [Fintype X] [Nontrivial X]

def word (F : S → Wire → X) (s : S) : Data X (Request → X) :=
  fun j => (packed (X := X) j).some (fun z => F s z.val)

omit h in
theorem word_eq (j : Label) (s t : S) :
    word F s j = word F t j ↔ ∀ z ∈ readWord j, F s z = F t z := by
  rw [word,word,(packed (X := X) j).some.injective.eq_iff]
  exact ⟨fun e z hz => congrFun e ⟨z,hz⟩,fun e => funext fun z => e _ z.property⟩

variable [Fintype S]

def tuple (F : S → Wire → X) (j : Label) (s : S) (r : Request) : X :=
  if r ∈ bundle j then F s (share r) else Classical.arbitrary X

def options (F : S → Wire → X) (r : Request) (s : S) :=
  (univ.filter fun t => Agree r (word F s) (word F t)).image (tuple F (demand r))

def lists (F : S → Wire → X) (j : Label) (s : S) :=
  (bundle j).biUnion fun r => options F r s

omit h in
theorem listed (r : Request) {s t : S} (e : Agree r (word F s) (word F t)) :
    tuple F (demand r) t ∈ lists F (demand r) s :=
  mem_biUnion.mpr ⟨r,by simp [bundle],mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩⟩

omit h in
theorem own (j : Label) (s : S) : tuple F j s ∈ lists F j s := by
  obtain ⟨r,hr⟩ := (show ∀ j, (bundle j).Nonempty by decide +kernel) j
  rw [← (mem_filter.mp hr).2]
  exact listed _ (fun _ _ => rfl)

theorem options_card (s : S) (r : Request) :
    (options F r s).card ≤ Fintype.card X ^ excess (demand r) := by
  let b := (bundle (demand r)).erase r
  let proj := fun x : Request → X => fun i : ↥b => x i.val
  have hinj : Set.InjOn proj (options F r s) := by
    intro x hx y hy e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have eq (i : Request) (hi : i ∈ b) : F u (share i) = F v (share i) := by
      simpa only [proj,tuple,ite_eq_left (mem_erase.mp hi).2] using congrFun e ⟨i,hi⟩
    funext i
    unfold tuple
    split
    · next hi =>
        by_cases he : i = r
        · subst i
          apply h.recover
          intro z hz
          rcases mem_union.mp hz with hz|hz
          · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
            exact eq i hi
          · obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
            exact (word_eq j u v).mp (((mem_filter.mp hu).2 j hj).symm.trans
              ((mem_filter.mp hv).2 j hj)) z hz
        · exact eq i (mem_erase.mpr ⟨he,hi⟩)
    · rfl
  rw [← card_image_of_injOn hinj]
  simpa only [Fintype.card_fun,Fintype.card_coe,b,card_erase_of_mem
    (show r ∈ bundle (demand r) by simp [bundle]),excess,degree] using
    card_le_univ ((options F r s).image proj)

theorem list_bound (s : S) (j : Label) :
    (lists F j s).card ≤ degree j * Fintype.card X ^ excess j := by
  refine card_biUnion_le.trans ?_
  have e : degree j * Fintype.card X ^ excess j =
      ∑ _ ∈ bundle j, Fintype.card X ^ excess j := by simp [degree]
  rw [e]
  apply sum_le_sum
  intro r hr
  rw [← (mem_filter.mp hr).2]
  exact h.options_card _ _

theorem with_factor : (Fintype.card S : ℝ) ≤ overhead * (Fintype.card X : ℝ) ^ (34 + c) := by
  let K : ℝ := Fintype.card X
  have hk : 0 < K := by unfold K; positivity
  have hh : (0 : ℝ) < overhead := by exact_mod_cast positive
  have bound := select_all (tuple F) (lists F) (fun _ _ => own _ _) univ (K ^ (9+c)) (by
    intro V _ ok
    by_cases he : V = ∅
    · subst V; simp; positivity
    have same (s) (hs : s ∈ V) (t) (ht : t ∈ V) (r : Request)
        (e : Agree r (word F s) (word F t)) :
        ∀ u ∈ bundle (demand r), F s (share u) = F t (share u) := by
      have eq := ok _ s hs t ht (listed r (fun i hi => (e i hi).symm)) (listed r e)
      intro u hu
      simpa only [tuple,ite_eq_left hu] using congrFun eq u
    have inj : Set.InjOn (word F) V := by
      intro s hs t ht e
      apply h.separate
      rintro (r|i)
      · simpa only [share_free] using same s hs t ht r.val
          (fun j _ => congrFun e j) r.val (by simp [bundle])
      · exact h.extra s t i
    have hc : Cell (X := X) (Aux := Request → X) (V.image (word F) : Set (Data X (Request → X))) := by
      intro r x hx y hy e
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      exact (word_eq _ _ _).mpr (h.read_eq _ _ _ (same s hs t ht r e))
    have sz := cell_size _ (show (↑(V.image (word F)) : Set (Data X (Request → X))).Nonempty from
      (nonempty_iff_ne_empty.mpr he).image _) hc
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Set.toFinset_card] at sz
    simpa only [Finset.toFinset_coe,card_image_of_injOn inj] using sz)
  have step (s : S) : (overhead * K ^ (25 : ℕ))⁻¹ ≤
      (∏ i, ((lists F i s).card : ℝ))⁻¹ := by
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le
    · exact prod_pos fun i _ => by exact_mod_cast card_pos.mpr ⟨_,own i s⟩
    have e := prod_le_prod (s := univ) (fun i _ => h.list_bound s i)
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,cost] at e
    unfold overhead K
    exact_mod_cast e
  have e := (sum_le_sum (s := univ) (fun s _ => step s)).trans bound
  rw [sum_const,card_univ,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at e
  change _ ≤ _ * K ^ _
  rw [show (34 : ℝ) + c = (9+c) + (25 : ℕ) by push_cast; ring,
    Real.rpow_add hk,Real.rpow_natCast]
  exact e.trans_eq (by ring)

theorem bound : (Fintype.card S : ℝ) ≤ (Fintype.card X : ℝ) ^ (34+c) := by
  by_contra! he
  have hk : (0 : ℝ) < Fintype.card X := by positivity
  have hp : (0 : ℝ) < (Fintype.card X : ℝ) ^ (34+c) := by positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (overhead : ℝ) ((one_lt_div hp).mpr he)
  have hn' : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact hn.not_ge (by exact_mod_cast positive)
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn')
  let P := fun (s : Fin n → S) z i => F (s i) z
  have H : Sheet P := by
    constructor
    · intro s t e
      exact funext fun i => h.separate _ _ fun j => congrFun (e j) i
    · intro g s t e
      exact funext fun i => h.gate g _ _ fun j hj => congrFun (e j hj) i
    · intro g s t e
      exact funext fun i => h.track g _ _ fun j hj => congrFun (e j hj) i
  have hh := H.with_factor
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,
    ← Real.rpow_natCast_mul hk.le, mul_comm (n : ℝ),Real.rpow_mul_natCast hk.le] at hh
  rw [div_pow,lt_div_iff₀ (pow_pos hp n)] at hn
  exact hn.not_ge hh

end Sheet

end NetworkCoding.TwoPair
