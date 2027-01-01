module

public import NetworkCoding.Irrational.Region.Density
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair.Region

open Finset Network Node
open scoped Classical

/-! # The two-rate region of the two-unicast network

* `Block.finite_bounds` controls all four upper facets on finite words.
* `dense` approximates every point by a universal integer construction.
* `exact_region`, `reliable_region` and `linear_region` identify the regions.
* `sum_optimum` and `irrational_corner` refer to the closed region.
-/

open GroupNetwork (c)

private theorem transport {G A : Type} {m n l : ℕ} {C : graph.Code G (m+n) l}
    {z : G} (h : Exact C z) (e : G ≃ A) : Exact (C.relabel e) (e z) := by
  intro u v
  have he : relabelTuple e graph.Source (m+n) (input z (e.symm ∘ u) (e.symm ∘ v)) =
      input (e z) u v := by
    funext i j
    change e (input z (e.symm ∘ u) (e.symm ∘ v) i j) = _
    change Bool at i
    cases i
    · change e (pad (m+n) z (e.symm ∘ u) j) = pad (m+n) (e z) u j
      unfold pad
      split <;> simp
    · change e (pad (m+n) z (e.symm ∘ v) j) = pad (m+n) (e z) v j
      unfold pad
      split <;> simp
  rw [← he]
  exact (C.mem_successSet_relabel e _).mpr (h _ _)

theorem integer_exact (A : Type) [Finite A] [Nontrivial A] : integerRates ⊆ exact A := by
  rintro p ⟨m,n,l,⟨D,h⟩,rfl⟩
  let _ : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let _ := Fintype.ofFinite A
  let e : ZMod (Nat.card A) ≃ A :=
    Fintype.equivOfCardEq (by rw [ZMod.card,Nat.card_eq_fintype_card])
  exact ⟨⟨m,n,l,e 0,(D.code _).relabel e⟩,transport (h _) e,rfl⟩

theorem integer_linear (K : Type) [Field K] : integerRates ⊆ linear K := by
  rintro p ⟨m,n,l,⟨D,h⟩,rfl⟩
  exact ⟨⟨m,n,l,0,D.code K⟩,rfl,D.linear K,h K,rfl⟩

theorem exact_region (A : Type) [Finite A] [Nontrivial A] :
    closure (exact A) = polygon :=
  Set.Subset.antisymm ((closure_exact_le A).trans (reliable_le A))
    (dense.trans (closure_mono (integer_exact A)))

theorem reliable_region (A : Type) [Finite A] [Nontrivial A] :
    reliable A = polygon :=
  Set.Subset.antisymm (reliable_le A) ((exact_region A).symm.subset.trans (closure_exact_le A))

theorem linear_region (K : Type) [Field K] [Finite K] :
    closure (linear K) = polygon := by
  refine Set.Subset.antisymm ?_ (dense.trans (closure_mono (integer_linear K)))
  rw [← exact_region K]
  apply closure_mono
  rintro p ⟨B,_,_,h,e⟩
  exact ⟨B,h,e⟩

private theorem corner_mem : (36+c/2,37) ∈ polygon := by
  have h : 0 ≤ c ∧ c ≤ 1 := by
    unfold c
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
  simp only [polygon,Set.mem_ofPred_eq]
  obtain ⟨_,_⟩ := h
  exact ⟨by linarith,by norm_num,by linarith,le_rfl,by linarith,by linarith⟩

theorem sum_irrational : Irrational (73+c/2) := by
  rintro ⟨r,hr⟩
  apply target_irrational
  refine ⟨r/2,?_⟩
  push_cast
  rw [hr,target_eq]
  ring

theorem sum_optimum (A : Type) [Finite A] [Nontrivial A] :
    IsGreatest ((fun p : ℝ × ℝ => p.1+p.2) '' closure (exact A)) (73+c/2) ∧
      Irrational (73+c/2) := by
  rw [exact_region]
  refine ⟨⟨⟨_,corner_mem,by dsimp; ring⟩,?_⟩,sum_irrational⟩
  rintro _ ⟨p,hp,rfl⟩
  exact hp.2.2.2.2.1

private theorem tight {x y a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (e : a+b = 1)
    (hx : x ≤ t) (hy : y ≤ t) (h : a*x+b*y = t) : x = t := by
  apply hx.eq_or_lt.resolve_right
  intro lt
  linarith [mul_lt_mul_of_pos_left lt ha,mul_le_mul_of_nonneg_left hy hb.le,
    congrArg (· * t) e]

theorem irrational_corner (A : Type) [Finite A] [Nontrivial A] :
    (36+c/2,37) ∈ (closure (exact A)).extremePoints ℝ ∧ Irrational (36+c/2) := by
  rw [exact_region,mem_extremePoints_iff_left]
  refine ⟨⟨corner_mem,?_⟩,?_⟩
  · rintro p hp q hq ⟨a,b,ha,hb,e,h⟩
    have h₁ : a*p.1+b*q.1 = 36+c/2 := congrArg Prod.fst h
    have h₂ : a*p.2+b*q.2 = 37 := congrArg Prod.snd h
    have hy := tight ha hb e hp.2.2.2.1 hq.2.2.2.1 h₂
    have hs := tight ha hb e hp.2.2.2.2.1 hq.2.2.2.2.1 (by linarith)
    exact Prod.ext (by dsimp; linarith) hy
  · rintro ⟨r,hr⟩
    apply sum_irrational
    refine ⟨r+37,?_⟩
    push_cast
    rw [hr]
    ring

theorem finite_sum_strict {A : Type} [Finite A] [Nontrivial A] (B : Block A)
    (h : Exact B.code B.z) : B.rate.1 + B.rate.2 < 73+c/2 := by
  have hp : B.rate ∈ polygon := (exact_region A) ▸
    (show B.rate ∈ closure (exact A) from subset_closure ⟨B,h,rfl⟩)
  apply lt_of_le_of_ne hp.2.2.2.2.1
  intro he
  apply sum_irrational
  exact ⟨(B.m : ℚ)/B.l + (B.n : ℚ)/B.l,by simpa [Block.rate] using he⟩

end NetworkCoding.TwoPair.Region
