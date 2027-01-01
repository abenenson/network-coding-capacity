module

public import NetworkCoding.Entropy.Gluing
public import NetworkCoding.Entropy.TotalCorrelation
public import Mathlib.Algebra.BigOperators.Fin

/-! Gluing along finite chains. Both the alphabets and overlap maps can
vary with the position, in particular alternating between two choices. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace NetworkCoding.Entropy

/-- A chain of laws with matching adjacent images has a joint law with all
the prescribed marginals. On its support each pair agrees on its overlap.
Its entropy counts each vertex once and subtracts each overlap once. -/
theorem exists_glue_chain {n : ℕ} {A : Fin (n + 1) → Type*} {C : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
    (p : ∀ i, A i → ℝ) (f : ∀ i : Fin n, A i.castSucc → C i)
    (g : ∀ i : Fin n, A i.succ → C i)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x = 1)
    (he : ∀ i, push (f i) (p i.castSucc) = push (g i) (p i.succ)) :
    ∃ r : (∀ i, A i) → ℝ, (∀ x, 0 ≤ r x) ∧ (∑ x, r x = 1) ∧
      (∀ i, marginal r i = p i) ∧
      (∀ x, 0 < r x → ∀ i, f i (x i.castSucc) = g i (x i.succ)) ∧
      H r = (∑ i, H (p i)) - ∑ i, H (push (f i) (p i.castSucc)) := by
  induction n with
  | zero =>
    let e := (Equiv.piUnique (α := Fin 1) A).symm
    refine ⟨push e (p 0), push_nonneg _ (hp 0), (mass_push _ _).trans (hm 0), ?_,
      fun _ _ i ↦ Fin.elim0 i, ?_⟩
    · intro i
      obtain rfl := @Subsingleton.elim (Fin 1) _ i 0
      exact push_recover e e.symm (hp 0) (fun a _ ↦ e.symm_apply_apply a)
    · rw [H_push_eq e e.symm (hp 0) (fun a _ ↦ e.symm_apply_apply a)]
      simp
  | succ n ih =>
    obtain ⟨q, hq, _, hproj, hagree, hent⟩ :=
      ih (A := fun i ↦ A i.succ) (C := fun i ↦ C i.succ)
        (fun i ↦ p i.succ) (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        (fun i ↦ hp i.succ) (fun i ↦ hm i.succ) (fun i ↦ he i.succ)
    let t : (∀ i : Fin (n + 1), A i.succ) → C 0 := fun y ↦ g 0 (y 0)
    let u : A 0 → C 0 := f 0
    have h : push u (p 0) = push t q := by
      change push (f 0) (p (Fin.castSucc 0)) = push (g 0 ∘ fun y ↦ y 0) q
      rw [he, ← push_comp, ← hproj 0]
      rfl
    let s := glue u t (p 0) q
    have hs : ∀ x, 0 ≤ s x := glue_nonneg (hp 0) hq
    have htail : push Prod.snd s = q := push_snd_glue hq h
    let e := Fin.consEquiv A
    refine ⟨push e s, push_nonneg _ hs, (mass_push _ _).trans (mass_glue (hp 0) (hm 0) h),
      ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        rw [marginal, push_comp]
        exact push_fst_glue (hp 0) h
      | succ i =>
        rw [marginal, push_comp, ← hproj i, marginal, ← htail, push_comp]
        congr 1
    · intro x hx
      obtain ⟨⟨a, y⟩, rfl⟩ := e.surjective x
      have hxy : 0 < s (a, y) := by simpa [push, e.injective.eq_iff] using hx
      have hy : 0 < q y := by
        rw [← htail]
        exact hxy.trans_le (le_push Prod.snd hs (a, y))
      intro i
      induction i using Fin.cases with
      | zero =>
        simpa [e, t, u] using (glue_agree (f := u) (g := t) hxy)
      | succ i =>
        change f i.succ (e (a, y) i.castSucc.succ) = _
        simpa [e] using hagree y hy i
    · rw [H_push_eq e e.symm hs (fun x _ ↦ e.symm_apply_apply x)]
      unfold s
      rw [H_glue (hp 0) hq h, hent, Fin.sum_univ_succ (fun i ↦ H (p i)),
        Fin.sum_univ_succ (fun i ↦ H (push (f i) (p i.castSucc)))]
      ring!

end NetworkCoding.Entropy
