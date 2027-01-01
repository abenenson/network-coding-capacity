module

public import NetworkCoding.Irrational.Region.Construction
public import NetworkCoding.Irrational.Region.Outer

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair.Region

open Finset Network Node
open scoped Classical

/-! # Approximating the polygon by integer packings

One double copy of a layout of width t with t-u residuals saves u
operations compared with padding. Mix in as many double copies as
the first source permits. If fewer than the maximum fit, rounding
loses less than u symbols on the second source.
-/

open GroupNetwork (size total size_pos layout_exists cutoff_limit c)
open Filter Topology

private theorem copies {t d : ℕ} (h : Store t d) (r : ℕ) :
    Store (t*r) (d*r) := by
  induction r with
  | zero => simpa using Store.padding 0
  | succ r ih => rw [Nat.mul_succ,Nat.mul_succ]; exact ih.add h

private theorem allocate {m n l d j : ℕ} (h : Store l d) (hl : 0 < l)
    (hd : d+2*j = l) (hm : m+j ≤ 37*l) (hn : n ≤ 37*l) (hs : m+n ≤ 73*l+j) :
    Realizes m n l := by
  let b := min d (37*l-n)
  apply pack h hl (l-j-b) b <;> unfold b <;> omega

private theorem mix {t u q m n l : ℕ} (h : Store t (t-u)) (hu : u ≤ t)
    (hl : 0 < l) (e : l = 2*t*q)
    (hm : m ≤ 37*l) (hn : n ≤ 37*l)
    (hs : m+n ≤ 73*l+u*q) (hw : n = 0 ∨ 2*m+n+u ≤ 110*l) :
    Realizes m n l := by
  have build (r : ℕ) (hr : r ≤ q) (ha : m+u*r ≤ 37*l) (hb : m+n ≤ 73*l+u*r) :
      Realizes m n l := by
    have hle : (t+t)*r ≤ l := by rw [e,← two_mul]; exact Nat.mul_le_mul_left _ hr
    have g := (copies (h.add h) r).add (Store.padding (l-(t+t)*r))
    rw [Nat.add_sub_of_le hle] at g
    apply allocate g hl _ ha hn hb
    have he : ((t-u)+(t-u))*r + 2*(u*r) = (t+t)*r := by
      rw [← mul_assoc,← add_mul,show t-u+(t-u)+2*u = t+t by omega]
    omega
  by_cases fits : m+u*q ≤ 37*l
  · exact build q le_rfl fits hs
  have pos : 0 < u := by by_contra! h0; rw [Nat.eq_zero_of_le_zero h0,zero_mul] at fits; omega
  let r := (37*l-m) / u
  have hr : u*r ≤ 37*l-m := Nat.mul_div_le _ _
  have hq : r ≤ q := by
    by_contra! h'
    have := Nat.mul_le_mul_left u h'.le
    omega
  have ht := Nat.lt_mul_div_succ (37*l-m) pos
  change 37*l-m < u*(r+1) at ht
  rw [Nat.mul_succ] at ht
  exact build r hq (by omega) (by omega)

/-- Finite rate pairs with a single choice of integer matrices for every group. -/
def integerRates : Set (ℝ × ℝ) :=
  {p | ∃ m n l : ℕ, Realizes m n l ∧ ((m : ℝ)/l,(n : ℝ)/l) = p}

private theorem rounding {x y δ : ℝ} {t u q l : ℕ}
    (hp : (x,y) ∈ polygon) (hδ : 0 < δ)
    (h : Store t (t-u)) (hu : u ≤ t) (hl : 0 < l) (e : l = 2*t*q)
    (large : (u : ℝ)+1 < δ*l) (gain : (c/2-δ)*l ≤ (u : ℝ)*q) :
    ∃ p ∈ integerRates, dist (x,y) p < 2*δ := by
  obtain ⟨hx,hy,hx',hy',hs,hw⟩ := hp
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x ≤ 37 at hx'
  change y ≤ 37 at hy'
  change x+y ≤ 73+c/2 at hs
  change 2*x+y ≤ 110 at hw
  have hL : 0 < (l : ℝ) := by exact_mod_cast hl
  let m := ⌊x*l⌋₊
  let n := ⌊(y-δ)*l⌋₊
  have hm : (m : ℝ) ≤ x*l := Nat.floor_le (by positivity)
  have hm' : x*l < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have hn' : (y-δ)*l < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (n : ℝ) ≤ y*l := by
    unfold n
    exact (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (sub_le_self y hδ.le) hL.le))).trans (Nat.floor_le (by positivity))
  have ha : m ≤ 37*l := by exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right hx' hL.le)
  have hb : n ≤ 37*l := by exact_mod_cast hn.trans (mul_le_mul_of_nonneg_right hy' hL.le)
  refine ⟨_,⟨m,n,l,mix h hu hl e ha hb ?_ ?_,rfl⟩,?_⟩
  · by_cases z : y ≤ δ
    · have : n = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
      omega
    · have hn₂ : (n : ℝ) ≤ (y-δ)*l := Nat.floor_le (mul_nonneg (by linarith) hL.le)
      have hsum := mul_le_mul_of_nonneg_right hs hL.le
      exact_mod_cast (show (m : ℝ)+n ≤ 73*l+(u : ℝ)*q by linarith)
  · by_cases z : y ≤ δ
    · exact Or.inl (Nat.floor_eq_zero.mpr (by nlinarith))
    · have hn₂ : (n : ℝ) ≤ (y-δ)*l := Nat.floor_le (mul_nonneg (by linarith) hL.le)
      have hwt := mul_le_mul_of_nonneg_right hw hL.le
      right
      exact_mod_cast (show 2*(m : ℝ)+n+u ≤ 110*l by linarith)
  · have hd : 1 < δ*l := by linarith [Nat.cast_nonneg (α := ℝ) u]
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    constructor
    · rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hL).mpr hm)),sub_lt_comm,
        lt_div_iff₀ hL]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hL).mpr hn)),sub_lt_comm,
        lt_div_iff₀ hL]
      linarith

theorem dense : polygon ⊆ closure integerRates := by
  rintro ⟨x,y⟩ hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd⟩ := (cutoff_limit.eventually (lt_mem_nhds
    (show c-2*δ < c by linarith))).exists
  obtain ⟨D,e⟩ := layout_exists d
  have h := Store.strings D
  rw [e] at h
  let t := size d
  let u := total true d
  have ht : 0 < t := size_pos d
  have hu : u ≤ t := by unfold t u size; omega
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  change c-2*δ < (u : ℝ)/t at hd
  have hg := (lt_div_iff₀ ht').mp hd
  obtain ⟨q,hq⟩ := exists_nat_gt (((u : ℝ)+1)/(δ*(2*t)))
  have hq' := (div_lt_iff₀ (by positivity : 0 < δ*(2*t))).mp hq
  have pos : 0 < q := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,zero_mul] at hq'
    linarith [Nat.cast_nonneg (α := ℝ) u]
  rw [show ε = 2*δ by unfold δ; ring]
  apply rounding (q := q) (l := 2*t*q) hp hδ h hu (by positivity) rfl
  · push_cast
    linarith
  · push_cast
    linarith [mul_le_mul_of_nonneg_right hg.le (Nat.cast_nonneg (α := ℝ) q)]

end NetworkCoding.TwoPair.Region
