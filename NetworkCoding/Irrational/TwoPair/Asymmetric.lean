module

public import NetworkCoding.Irrational.TwoPair
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A width-thirteen storage pattern

Only the first site needs to recover its initial A frame from the helpers.
Its first five coordinates fit alongside the eight free coordinates of w in J.
The rest are visible in P or recoverable from M using the five B coordinates
in I. The other site uses a shorter active prefix.

`Widths.thirteen` saves four residuals. Combining two copies before allocating
the short and long operations gives `width_twenty_six`.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

namespace Asymmetric

open GroupNetwork (Label demand)
open GroupNetwork.Label

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- The two sites have frames (a,b,h,i) and (j,k,o,p), respectively, in
A₀, B₀, A₁, B₁ order. W and Z supply the free entries of w and v. -/
def table (a b h i j k o p W Z : Fin 13 → G) : Label → Fin 13 → G
  | A false false => a
  | B false false => b
  | A false true => h
  | B false true => i
  | A true false => j
  | B true false => k
  | A true true => o
  | B true true => p
  | DA false false => ![a 5 - o 0, a 0, a 1, a 2, a 3, a 4, a 6, a 7, a 8, a 9, a 10, a 11, a 12]
  | DA false true => ![h 0, h 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | DA true false => ![j 0 - h 0, j 1 - h 1, j 2, j 3, j 4, j 5, j 6, j 7, j 8, j 9, j 10, j 11,
      j 12]
  | DA true true => ![o 0 - a 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | DB false false => ![b 8 - p 0, b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 9, b 10, b 11, b 12]
  | DB false true => ![i 0, i 1, i 2, k 0, k 1, k 2, 0, 0, 0, 0, 0, 0, 0]
  | DB true false => ![k 0 - i 0, k 1 - i 1, k 2 - i 2, k 3, k 4, k 5, k 6, k 7, k 8, k 9, k 10,
      k 11, k 12]
  | DB true true => ![p 0 - b 9, b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, 0, 0, 0]
  | P false false => ![h 0 - a 6, h 1 - b 9, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11,
      h 12]
  | P false true => ![a 0 - h 0, a 1 - h 1, a 2 - i 0, a 3 - i 1, a 4 - i 2, a 5, a 6, a 7, a 8,
      a 9, a 10, a 11, a 12]
  | P true false => o
  | P true true => ![j 0 - o 0, j 1 - p 0, j 2, j 3, j 4, j 5, j 6, j 7, j 8, j 9, j 10, j 11,
      j 12]
  | M false false => ![a 0 - b 0, a 1 - b 1, a 2 - b 2, a 3 - b 3, a 4 - b 4, a 5 - b 8, a 6 - b 9,
      a 7 - b 10, a 8 - b 11, a 9 - b 12, a 10, a 11, a 12]
  | M false true => ![h 0 - i 0, h 1 - i 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11,
      h 12]
  | M true false => ![j 0 - k 0, j 1 - k 1, j 2 - k 3, j 3 - k 4, j 4 - k 5, j 5 - k 6, j 6 - k 7,
      j 7 - k 8, j 8 - k 9, j 9 - k 10, j 10 - k 11, j 11 - k 12, j 12]
  | M true true => ![o 0 - p 0, o 1, o 2, o 3, o 4, o 5, o 6, o 7, o 8, o 9, o 10, o 11, o 12]
  | N false false => ![i 0 - b 5, i 1 - b 6, i 2 - b 7, i 3, i 4, i 5, i 6, i 7, i 8, i 9, i 10,
      i 11, i 12]
  | N false true => ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9 - i 2, b 10, b 11, b 12]
  | N true false => ![p 0 - k 2, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10, p 11, p 12]
  | N true true => k
  | T false => ![k 0 - b 5, k 1 - b 6, k 2 - b 7, k 3, k 4, k 5, k 6, k 7, k 8, k 9, k 10, k 11,
      k 12]
  | T true => ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8 - k 2, b 9, b 10, b 11, b 12]
  | w => ![W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7, 0, 0, 0, 0, 0]
  | v => ![Z 0, Z 1, Z 2, Z 3, 0, 0, 0, 0, Z 8, Z 9, Z 10, Z 11, Z 12]
  | I => ![W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7, b 8, b 9, b 10, b 11, b 12]
  | J => ![W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7, a 0, a 1, a 2, a 3, a 4]
  | V false => ![Z 0, Z 1, Z 2, Z 3, Z 8, Z 9, Z 10, Z 11, Z 12, W 0, W 1, W 2, W 3]
  | V true => ![Z 0, Z 1, Z 2, Z 3, Z 8, Z 9, Z 10, Z 11, Z 12, W 4, W 5, W 6, W 7]

/-- Place the two sets of residuals on disjoint coordinates. -/
def tag (t : Fin 13) : Label := if t.val < 4 then I else if t.val < 8 then v else w

/-- Read the eight frames and the two payload words. -/
def cell (x : Label → Fin 13 → G) : Label → Fin 13 → G :=
  table (x (A false false)) (x (B false false)) (x (A false true)) (x (B false true))
    (x (A true false)) (x (B true false)) (x (A true true)) (x (B true true)) (x w) (x v)

private theorem word_eq {X : Type} (x y : Fin 13 → X) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧ x 4 = y 4 ∧
      x 5 = y 5 ∧ x 6 = y 6 ∧ x 7 = y 7 ∧ x 8 = y 8 ∧ x 9 = y 9 ∧
      x 10 = y 10 ∧ x 11 = y 11 ∧ x 12 = y 12 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
    funext t
    fin_cases t
    exacts [a,b,c,d,e,f,g,h,i,j,k,l,m]

set_option maxHeartbeats 4000000 in
/-- Every coordinate commutes with additive homomorphisms. -/
theorem natural (f : G →+ H) (x : Label → Fin 13 → G) (j : Label) :
    f ∘ cell x j = cell (fun i => f ∘ x i) j := by
  cases j <;> (repeat' (rename_i h; cases h))
  all_goals simp [word_eq, cell, table, Matrix.cons_val]

-- Each vanishing mask identifies pairs of coordinates. After expanding the side
-- list, congruence closure checks that the demand follows from these equalities.
set_option maxHeartbeats 8000000 in
/-- Recovery for all requests, using the modified lists. -/
theorem rules (x : Label → Fin 13 → G) : Rules (cell x) := by
  intro r
  cases r <;> (repeat' (rename_i h; cases h))
  all_goals
    -- Resolve the side labels before expanding each word into thirteen coordinates.
    simp only [info, GroupNetwork.side, GroupNetwork.rule, demand, Bool.not_false,
      Bool.not_true, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    simp only [cell, table, word_eq, Matrix.cons_val, Pi.zero_apply, sub_eq_zero]
    grind only

/-- The asymmetric block satisfies the modified side information lists. -/
def pattern : Pattern (Fin 13) where
  tag := tag
  tags := by decide +kernel
  cell := cell
  natural := natural
  rules := rules
  pass x j hj t := by
    cases j <;> simp [plain] at hj
    all_goals (repeat' (rename_i h; cases h))
    all_goals fin_cases t <;> rfl

end Asymmetric

namespace Widths

/-- Five residuals from w and four from v. -/
theorem thirteen : Store 13 9 :=
  ⟨Fin 13, inferInstance, Asymmetric.pattern, Fintype.card_fin _, by decide +kernel⟩

/-- Two copies leave eighteen residual sums in total. -/
theorem twenty_six : Store 26 18 := thirteen.add thirteen

/-- Balance the two copies together to use eleven operations of each kind. -/
theorem attain_twenty_six : Achieves 951 26 :=
  twenty_six.build (by decide) 11 11 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A positive construction within one symbol of the real bound is optimal. -/
theorem greatest_of_achieves (A : Type) [Finite A] [Nontrivial A] {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (h : Achieves k l) (hu : target * l < k + 1) :
    IsGreatest (lengths A l) k := by
  constructor
  · obtain ⟨D,hD⟩ := h
    let _ : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    let _ := Fintype.ofFinite A
    let e : ZMod (Nat.card A) ≃ A :=
      Fintype.equivOfCardEq (by rw [ZMod.card,Nat.card_eq_fintype_card])
    exact ⟨hk,_,(hD _).relabel e⟩
  · rintro n ⟨_,C,hC⟩
    have hn : (n : ℝ) < target * l :=
      (div_lt_iff₀ (show (0 : ℝ) < l by exact_mod_cast hl)).mp (exact_lt C hC)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hn.trans hu)

end Widths

/-- At width 26 the largest common length is 951, including on a binary alphabet. -/
theorem width_twenty_six (A : Type) [Finite A] [Nontrivial A] :
    IsGreatest (lengths A 26) 951 := by
  apply Widths.greatest_of_achieves A (by decide) (by decide) Widths.attain_twenty_six
  norm_num [target]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

end NetworkCoding.TwoPair
