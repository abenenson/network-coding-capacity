module

public import NetworkCoding.Irrational.TwoPair.Asymmetric
public import NetworkCoding.Irrational.Region.Construction
public import NetworkCoding.Irrational.Region.Outer

/-!
# Exact integer lengths through width 122

A pair of extra symbols in the total budget costs thirteen coordinates.
One leftover symbol costs seven. Through width 122 the sum face of the
polygon guarantees enough coordinates for this construction.

* `width_floor_extended` gives the largest common length on each finite alphabet.
* `Region.realizes_iff_polygon` characterizes the unequal lengths at the given
  width, with a single choice of integer matrices for all additive groups.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (c)

variable {l m n j : ℕ}

namespace Widths

/-- Save two residuals per unit of gain, using at most one width-seven block. -/
theorem store_gain (fit : 13*j ≤ 2*l) : Store l (l-2*j) := by
  induction j using Nat.twoStepInduction generalizing l with
  | zero => simpa using Store.padding l
  | one =>
    have h := seven.add (Store.padding (l-7))
    rwa [show 7+(l-7) = l by omega, show 5+(l-7) = l-2*1 by omega] at h
  | more j ih _ =>
    have h := thirteen.add (ih (l := l-13) (by omega))
    rwa [show 13+(l-13) = l by omega,
      show 9+(l-13-2*j) = l-2*(j+2) by omega] at h

-- The strict rational upper bound implies 17*(13*j-2*l) < j.
-- Thus the only gain needing a separate parity check is 18.
private theorem gain_fits (hl : 0 < l) (hu : l ≤ 122)
    (hs : (m : ℝ) + n ≤ (73+c/2)*l) : 13*(m+n-73*l) ≤ 2*l := by
  have hc : c/2 < 17/110 := by
    unfold c
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
      sq_nonneg (Real.sqrt 5 - 123/55)]
  have hr : 110*((m : ℝ)+n) < 8047*l := by
    linarith [mul_lt_mul_of_pos_right hc (show (0 : ℝ) < l by exact_mod_cast hl)]
  have hi : 110*(m+n) < 8047*l := by exact_mod_cast hr
  by_cases h : m+n-73*l = 18 <;> omega

-- The weighted face leaves at least j short operations available. Take as
-- many long operations as the residuals and the second message allow.
private theorem allocation (hl : 0 < l) (hu : l ≤ 122)
    (hm : m ≤ 37*l) (hn : n ≤ 37*l)
    (hs : (m : ℝ) + n ≤ (73+c/2)*l) (hw : 2*m+n ≤ 110*l) :
    ∃ b s t : ℕ, Store l b ∧ s+t ≤ l ∧ t ≤ b ∧ b+l ≤ 2*(s+t) ∧
      m+s ≤ 37*l ∧ n+t ≤ 37*l := by
  let j := m+n-73*l
  have fit : 13*j ≤ 2*l := gain_fits hl hu hs
  let t := min (l-2*j) (37*l-n)
  refine ⟨_, l-j-t, t, store_gain fit, ?_⟩
  unfold t j at *
  omega

/-- The common floor is attained by integer matrices over all additive groups. -/
theorem attain_extended (hl : 0 < l) (hu : l ≤ 122) : Achieves ⌊target*l⌋₊ l := by
  let k := ⌊target*l⌋₊
  have hk : (k : ℝ) ≤ target*l := Nat.floor_le (by unfold target; positivity)
  have ht : 3*target ≤ 110 := by
    unfold target
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hw : 2*k+k ≤ 110*l := by
    have : 2*(k : ℝ)+k ≤ 110*l := by
      linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) l)]
    exact_mod_cast this
  have hs : (k : ℝ)+k ≤ (73+c/2)*l := by rw [target_eq] at hk; linarith
  have hm : k ≤ 37*l := by omega
  obtain ⟨_,s,t,H,a,b,d,e,f⟩ := allocation hl hu hm hm hs hw
  exact H.build hl s t a b d e f

end Widths

/-- The floor of capacity times width is exact through width 122. -/
theorem width_floor_extended (A : Type) [Finite A] [Nontrivial A]
    (hl : 0 < l) (hu : l ≤ 122) : IsGreatest (lengths A l) ⌊target*l⌋₊ := by
  refine Widths.greatest_of_achieves A ?_ hl (Widths.attain_extended hl hu)
    (Nat.lt_floor_add_one _)
  apply Nat.floor_pos.mpr
  have ht : 1 ≤ target := by unfold target; linarith [Real.sqrt_nonneg 5]
  exact one_le_mul_of_one_le_of_one_le ht (by exact_mod_cast hl)

namespace Region

/-- At each width from 1 through 122, every nonnegative integral pair of lengths
inside the polygon is realized at that width, and no pair outside is realized. -/
theorem realizes_iff_polygon (hl : 0 < l) (hu : l ≤ 122) :
    Realizes m n l ↔ ((m : ℝ)/l, (n : ℝ)/l) ∈ polygon := by
  constructor
  · rintro ⟨D,h⟩
    apply reliable_le (ZMod 2)
    apply closure_exact_le
    exact subset_closure ⟨⟨m,n,l,0,D.code _⟩,h _,rfl⟩
  · rintro ⟨_,_,hm,hn,hs,hw⟩
    have hL : (0 : ℝ) < l := by exact_mod_cast hl
    change (m : ℝ)/l + n/l ≤ 73+c/2 at hs
    change 2*((m : ℝ)/l) + n/l ≤ 110 at hw
    rw [← add_div, div_le_iff₀ hL] at hs
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hL] at hw
    have ha : m ≤ 37*l := by exact_mod_cast (div_le_iff₀ hL).mp hm
    have hb : n ≤ 37*l := by exact_mod_cast (div_le_iff₀ hL).mp hn
    have hc : 2*m+n ≤ 110*l := by exact_mod_cast hw
    obtain ⟨_,s,t,H,a,b,d,e,f⟩ := Widths.allocation hl hu ha hb hs hc
    exact pack H hl s t a b d e f

end Region

end NetworkCoding.TwoPair
