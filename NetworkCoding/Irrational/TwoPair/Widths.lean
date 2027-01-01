module

public import NetworkCoding.Irrational.TwoPair.Rates

/-!
# Exact lengths through width 25

Combine blocks of widths one, two and seven. For each of the first 25 widths
the resulting length equals the integer upper bound from the converse.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

open GroupNetwork (Counts Layout Pos odd EA EB mult)
open Network

namespace Widths

/-- The undoubled depth-one layout has three even A positions and four
even B positions. Its two residual families occupy three and two slots. -/
def small : Counts := fun s n => if n ≤ 1 then mult s (1-n) else 0

def enumEven (s : Bool) :
    Pos small s false ≃
      Σ n : Fin (1+1), Fin (small s n) × Fin (n.val / 2 + 1) where
  toFun p :=
    have h : p.n ≤ 1 := by
      by_contra! h
      have := p.u.isLt
      simp [small, not_le.mpr h] at this
    ⟨⟨p.n,Nat.lt_succ_of_le h⟩,p.u,⟨p.j / 2, by change p.j / 2 < p.n / 2 + 1; have := p.le; omega⟩⟩
  invFun p := ⟨p.1,p.2.1,2 * p.2.2.val,by omega,by simp [odd, Nat.mul_mod_right]⟩
  left_inv := by
    rintro ⟨n,u,j,h,hj⟩
    simp [odd] at hj
    simp
    omega
  right_inv := by
    rintro ⟨n,u,j⟩
    simp


theorem seven : Store 7 5 := by
  have matchings (n : ℕ) : small false (n+1) + small true (n+1) ≤ small false n ∧
      small false n + small true (n+1) = small true n := by
    rcases n with _|_|n
    · decide +kernel
    · decide +kernel
    · simp [small]
  have fin (s : Bool) : Finite (Pos small s false) := Finite.of_injective _ (enumEven s).injective
  let _ := Fintype.ofFinite (EA small)
  let _ := Fintype.ofFinite (EB small)
  have ha : Fintype.card (EA small) = 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr (enumEven false),Nat.card_eq_fintype_card]
    decide +kernel
  have hb : Fintype.card (EB small) = 4 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr (enumEven true),Nat.card_eq_fintype_card]
    decide +kernel
  let D : Layout small 7 := {
    slots := Fintype.equivOfCardEq (by simp [ha,hb])
    half := 2
    pieces := Fintype.equivOfCardEq (by simp [hb])
    inject := (Function.Embedding.nonempty_of_card_le (by rw [ha,hb]; decide)).some
    shorten := fun n => (Function.Embedding.nonempty_of_card_le
      (by simpa using (matchings n).1)).some
    splitB := fun n => Fintype.equivOfCardEq (by simpa using (matchings n).2) }
  exact Store.strings D

def Block (l k : ℕ) : Prop := ∃ b s t : ℕ, Store l b ∧ s+t ≤ l ∧ t ≤ b ∧
  b+l ≤ 2*(s+t) ∧ k+s ≤ 37*l ∧ k+t ≤ 37*l

theorem one : Block 1 36 := ⟨1,1,0,Store.padding 1,by decide⟩
theorem two : Block 2 73 := ⟨2,1,1,Store.padding 2,by decide⟩
theorem seven_block : Block 7 256 := ⟨5,3,3,seven,by decide⟩

theorem Block.add {l k m j : ℕ} (h : Block l k) (g : Block m j) : Block (l+m) (k+j) := by
  obtain ⟨b,s,t,H,_,_,_,_,_⟩ := h
  obtain ⟨d,u,v,G,_,_,_,_,_⟩ := g
  exact ⟨b+d,s+u,t+v,H.add G,by omega⟩

theorem Block.repeatBlock {l k : ℕ} (h : Block l k) (n : ℕ) : Block (n*l) (n*k) := by
  induction n with
  | zero => simp only [zero_mul]; exact ⟨0,0,0,Store.padding 0,by decide⟩
  | succ n ih => rw [Nat.succ_mul,Nat.succ_mul]; exact ih.add h

def length (l : ℕ) := l/7*256 + l%7/2*73 + l%7%2*36

theorem blocks (l : ℕ) : Block l (length l) := by
  have h := ((seven_block.repeatBlock (l/7)).add (two.repeatBlock (l%7/2))).add
    (one.repeatBlock (l%7%2))
  rw [show l/7*7 + l%7/2*2 + l%7%2*1 = l by omega] at h
  exact h

theorem floor_length {l : ℕ} (hl : l ≤ 25) : ⌊target * l⌋₊ = length l := by
  have table : ∀ i : Fin 26, 16000 * length i ≤ 585236 * i.val ∧
      585237 * i.val < 16000 * (length i + 1) := by decide +kernel
  have ⟨lo,hi⟩ := table ⟨l,by omega⟩
  have a : (16000 : ℝ) * length l ≤ 585236 * l := by exact_mod_cast lo
  have b : (585237 : ℝ) * l < 16000 * (length l + 1 : ℝ) := by exact_mod_cast hi
  have r : 2236 ≤ 1000 * Real.sqrt 5 ∧ 1000 * Real.sqrt 5 < 2237 := by
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
  apply Nat.floor_eq_iff (by unfold target; positivity) |>.mpr
  unfold target
  constructor
  · linarith [mul_le_mul_of_nonneg_right r.1 (Nat.cast_nonneg (α := ℝ) l)]
  · linarith [mul_le_mul_of_nonneg_right r.2.le (Nat.cast_nonneg (α := ℝ) l)]

theorem attain {l : ℕ} (hl : 0 < l) (hu : l ≤ 25) : Achieves ⌊target*l⌋₊ l := by
  rw [floor_length hu]
  obtain ⟨_,s,t,h,h₁,h₂,h₃,h₄,h₅⟩ := blocks l
  exact h.build hl s t h₁ h₂ h₃ h₄ h₅

end Widths

/-- Positive common message lengths attainable with zero error at width `l` over `A`. -/
def lengths (A : Type) (l : ℕ) := {k : ℕ | 0 < k ∧ ∃ C : graph.Code A k l, C.ZeroError}

theorem width_floor (A : Type) [Finite A] [Nontrivial A] {l : ℕ} (hl : 0 < l) (hu : l ≤ 25) :
    IsGreatest (lengths A l) ⌊target*l⌋₊ := by
  constructor
  · obtain ⟨D,hD⟩ := Widths.attain hl hu
    have hp : 0 < ⌊target*l⌋₊ := by rw [Widths.floor_length hu,Widths.length]; omega
    let _ : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    let _ := Fintype.ofFinite A
    let e : ZMod (Nat.card A) ≃ A :=
      Fintype.equivOfCardEq (by rw [ZMod.card,Nat.card_eq_fintype_card])
    exact ⟨hp,_,(hD _).relabel e⟩
  · rintro k ⟨_,C,h⟩
    exact Nat.le_floor ((div_lt_iff₀ (show (0 : ℝ) < l by exact_mod_cast hl)).mp (exact_lt C h)).le

theorem width_seven (A : Type) [Finite A] [Nontrivial A] : IsGreatest (lengths A 7) 256 := by
  have h := width_floor A (l := 7) (by decide) (by decide)
  rw [Widths.floor_length (by decide)] at h
  exact h

end NetworkCoding.TwoPair
