module

public import NetworkCoding.Irrational.GroupNetwork

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open Finset
open scoped Classical

/-! # A common order for overlapping lists

Select the first entry of a total order, settling every list containing it.
The average weight won at this step covers the charge of the settled lists.
Recursing on the untouched lists gives one order for the entire family.
Only the pairwise consequence for overlapping lists is needed downstream.
-/

variable {S T I : Type}

def Compatible (x : S → T) (N : S → Finset T) (s t : S) : Prop :=
  x s ∈ N t → x t ∈ N s → x s = x t

theorem select_one (x : S → T) (N : S → Finset T) (w : S → ℝ)
    (hn : ∀ s, x s ∈ N s) (hw : ∀ s, 0 ≤ w s) (U : Finset S) :
    ∃ V ⊆ U, (∀ s ∈ V, ∀ t ∈ V, Compatible x N s t) ∧
      ∑ s ∈ U, w s / (N s).card ≤ ∑ s ∈ V, w s := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : U = ∅
    · subst U
      exact ⟨∅,by simp⟩
    let a := fun s => w s / (N s).card
    let L := fun i => U.filter fun s => i ∈ N s
    let W := fun i => U.filter fun s => x s = i
    have hsum : ∑ i ∈ U.image x, ∑ s ∈ L i, a s ≤ ∑ i ∈ U.image x, ∑ s ∈ W i, w s := by
      unfold L W
      rw [sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem x hs)]
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro s _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have sub : ((U.image x).filter fun i => i ∈ N s) ⊆ N s :=
        fun i hi => (mem_filter.mp hi).2
      have hp : (0 : ℝ) < (N s).card := by exact_mod_cast card_pos.mpr ⟨_,hn s⟩
      unfold a
      rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (w s)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (hw s)
    obtain ⟨i,hi,hle⟩ : ∃ i ∈ U.image x, ∑ s ∈ L i, a s ≤ ∑ s ∈ W i, w s := by
      by_contra! h
      exact hsum.not_gt (sum_lt_sum_of_nonempty ((nonempty_iff_ne_empty.mpr he).image x) h)
    have strict : U \ L i ⊂ U := by
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hs)).2 (mem_filter.mpr ⟨hs,hn s⟩)⟩
    obtain ⟨V,hv,hc,hb⟩ := ih _ strict
    have outside (s) (hs : s ∈ V) : i ∉ N s := by
      obtain ⟨hu,hn'⟩ := mem_sdiff.mp (hv hs)
      exact fun h => hn' (mem_filter.mpr ⟨hu,h⟩)
    refine ⟨W i ∪ V,union_subset (filter_subset _ _) (hv.trans sdiff_subset),?_,?_⟩
    · intro s hs t ht
      rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp ht with ht|ht
      · exact fun _ _ => (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
      · exact fun e => False.elim (outside t ht ((mem_filter.mp hs).2 ▸ e))
      · exact fun _ e => False.elim (outside s hs ((mem_filter.mp ht).2 ▸ e))
      · exact hc _ hs _ ht
    · have hd : Disjoint (W i) V := disjoint_left.mpr fun s hs ht =>
        outside s ht ((mem_filter.mp hs).2 ▸ hn s)
      rw [sum_union hd]
      change ∑ s ∈ U, a s ≤ _
      rw [← sum_sdiff (show L i ⊆ U from filter_subset _ _),add_comm]
      exact add_le_add hle hb

theorem select_all [Fintype I] (x : I → S → T) (N : I → S → Finset T)
    (hn : ∀ i s, x i s ∈ N i s) (U : Finset S) (B : ℝ)
    (h : ∀ V ⊆ U, (∀ i, ∀ s ∈ V, ∀ t ∈ V, Compatible (x i) (N i) s t) →
      (V.card : ℝ) ≤ B) :
    ∑ s ∈ U, (∏ i, ((N i s).card : ℝ))⁻¹ ≤ B := by
  suffices ∀ J : Finset I, ∀ V ⊆ U,
      (∀ i ∉ J, ∀ s ∈ V, ∀ t ∈ V, Compatible (x i) (N i) s t) →
      ∑ s ∈ V, (∏ i ∈ J, ((N i s).card : ℝ))⁻¹ ≤ B from
    this univ U (Subset.refl _) (by simp)
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro V hv hc
    simpa using h V hv (fun i => hc i (notMem_empty i))
  | @insert i J hi ih =>
    intro V hv hc
    obtain ⟨W,hw,he,hs⟩ := select_one (x i) (N i)
      (fun s => (∏ j ∈ J, ((N j s).card : ℝ))⁻¹) (hn i) (by intros; positivity) V
    simp only [prod_insert hi,mul_inv_rev,← div_eq_mul_inv]
    refine hs.trans (ih W (hw.trans hv) ?_)
    intro j hj s h₁ t h₂
    by_cases e : j = i
    · subst j; exact he s h₁ t h₂
    exact hc j (by simp [e,hj]) s (hw h₁) t (hw h₂)

end NetworkCoding.TwoPair
