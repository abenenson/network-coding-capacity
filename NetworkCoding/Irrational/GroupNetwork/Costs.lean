module

public import NetworkCoding.Irrational.GroupNetwork.Decoding
public import NetworkCoding.Irrational.GroupNetwork.Exchange

/-! # The cost of a path in an admissible interval -/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Real

variable {X Ω : Type} [Fintype X] [Fintype Ω]

theorem Law.words {Y : Type} [Fintype Y] (P : Law Ω) (Z : Ω → Y)
    (hu : P.unit = log (Fintype.card X)) (q : ℕ)
    (hc : Fintype.card Y = Fintype.card X ^ q) : P.E Z ≤ q := by
  refine (P.cap Z).trans_eq ?_
  rw [hc, Nat.cast_pow, log_pow, ← hu, mul_div_cancel_right₀ _ P.pos.ne']

theorem Law.word (P : Law Ω) (Z : Ω → X) (hu : P.unit = log (Fintype.card X)) :
    P.E Z ≤ 1 := by simpa using P.words Z hu 1 (pow_one _).symm

theorem Law.block (P : Law Ω) {n : ℕ} (Z : Ω → Fin n → X)
    (hu : P.unit = log (Fintype.card X)) : P.E Z ≤ n :=
  P.words Z hu n (by simp)

theorem Law.site (P : Law Ω) (Z : Ω → Site X) (hu : P.unit = log (Fintype.card X)) :
    P.E Z ≤ 4 := by
  have h := P.words Z hu 4 (by simp [Site,← pow_mul])
  norm_num at h
  exact h

namespace System

variable (D : System X) (P : Law Ω) (Z : Ω → Tape X)

def pc (n : ℕ) (s : Bool) :=
  P.cost (head n s ∘ Z) (D.evidence n s ∘ Z)

structure Interval (n : ℕ) (ε : ℝ) : Prop where
  unit : P.unit = log (Fintype.card X)
  fits : ∀ x, 0 < P.p x → D.Fits n (Z x)
  lower : 4 * (n + 1 : ℝ) - n * ε ≤ P.E (book n ∘ Z)

variable {D P Z} {n : ℕ} {ε : ℝ} (w : D.Interval P Z (n+1) ε)

theorem pc_nn : 0 ≤ D.pc P Z n true := P.cost_nn _ _

include w

theorem Interval.pcost (s : Bool) : D.pc P Z (n+1) s ≤ 1 :=
  (P.cost_le _ _).trans (P.word _ w.unit)

theorem Interval.restP_le :
    P.E (D.restP n ∘ Z) ≤ 2 * (n : ℝ) + 4 := by
  have h := P.words (D.restP n ∘ Z) w.unit (n+1+(n+1+(1+1))) (by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,pow_one])
  push_cast at h
  linarith

theorem Interval.restM_le :
    P.E (D.restM n ∘ Z) ≤ 3 * (n : ℝ) + 7 := by
  have h := P.words (D.restM n ∘ Z) w.unit (n+1+(n+1+(n+1+(1+(1+(1+1)))))) (by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,pow_one])
  push_cast at h
  linarith

theorem Interval.path_knows (s : Bool) :
    P.Knows (path (n+1) s ∘ Z)
      (pair (head (n+1) s ∘ Z) (D.evidence (n+1) s ∘ Z)) :=
  fun _ _ hx hy e => Prod.ext (same_head e) ((w.fits _ hx).diff (w.fits _ hy) e)

theorem Interval.forward_price {price : ℝ}
    (dec : P.E (pair
      (pair (head (n+1) false ∘ Z) (D.evidence (n+1) false ∘ Z))
      (pair (pair (head (n+1) true ∘ Z) (D.evidence (n+1) true ∘ Z)) (D.restP n ∘ Z))) ≤
      P.E (pair (D.evidence (n+1) false ∘ Z) (pair (D.evidence (n+1) true ∘ Z)
        (D.restP n ∘ Z))) + price) :
    D.pc P Z (n+1) false + D.pc P Z (n+1) true ≤ price + (n + 1 : ℝ) * ε := by
  have h := P.two_sources (book (n+1) ∘ Z) _ _ _ _ _ _ (D.restP n ∘ Z)
    (price := price) (w.path_knows false) (w.path_knows true)
    (by
      intro x y hx hy ha hb
      exact regenerateP (w.fits _ hx) (w.fits _ hy) ha (Prod.mk.inj hb).1 (Prod.mk.inj hb).2)
    dec
  have h₁ := P.block (path (n+1) true ∘ Z) w.unit
  have h₂ := P.block (path (n+1) false ∘ Z) w.unit
  have hl := w.lower
  push_cast at h₁ h₂ hl
  unfold pc at *
  linarith [w.restP_le]

theorem Interval.forward :
    D.pc P Z (n+1) false + D.pc P Z (n+1) true ≤ D.pc P Z n false + (n + 1 : ℝ) * ε := by
  apply w.forward_price
  apply P.recover
  · intro x y hx hy e
    simp only [pair,Prod.mk.injEq] at e
    exact evidenceP (w.fits _ hx) (w.fits _ hy) e.1 e.2.1 e.2.2
  · intro x y hx hy e a
    simp only [pair,Prod.mk.injEq] at e ⊢
    have t := decodeP (w.fits _ hx) (w.fits _ hy) e.1 e.2.1 e.2.2 a
    exact ⟨⟨t.1,e.1⟩,⟨t.2,e.2.1⟩,e.2.2⟩

theorem Interval.backward :
    D.pc P Z n true ≤ D.pc P Z n false + D.pc P Z (n+1) true + (n + 1 : ℝ) * ε := by
  let B := pair (D.evidence n true ∘ Z) (D.restM n ∘ Z)
  let A := head n false ∘ Z
  let T := head (n+1) true ∘ Z
  have ev : P.Knows B (D.evidence n false ∘ Z) ∧
      P.Knows B (D.evidence (n+1) true ∘ Z) := by
    constructor <;> intro x y hx hy e <;>
      have t := evidenceM (w.fits _ hx) (w.fits _ hy) (Prod.mk.inj e).1 (Prod.mk.inj e).2
    · exact t.1
    · exact t.2
  have hA : P.E (pair B A) ≤ P.E B + D.pc P Z n false :=
    P.recover B _ _ _ ev.1 (fun _ _ _ _ a b => Prod.ext a b)
  have h := P.one_source (book (n+1) ∘ Z) (path n true ∘ Z) (head n true ∘ Z)
    (D.evidence n true ∘ Z) (D.restM n ∘ Z) (price := D.pc P Z n false + D.pc P Z (n+1) true)
    (by
      intro x y hx hy e
      have r : D.Fits n (Z x) := fun d hd => w.fits _ hx d (by omega)
      have t : D.Fits n (Z y) := fun d hd => w.fits _ hy d (by omega)
      exact Prod.ext (same_head e) (r.diff t e))
    (fun _ _ hx hy => regenerateM (w.fits _ hx) (w.fits _ hy))
    (by
      rw [← add_assoc]
      refine le_trans ?_ (add_le_add_left hA _)
      apply P.recover
      · exact fun _ _ hx hy e => ev.2 hx hy (Prod.mk.inj e).1
      · intro x y hx hy e hb
        simp only [pair,Prod.mk.injEq,B] at e ⊢
        exact ⟨⟨decodeM (w.fits _ hx) (w.fits _ hy) e.1.2 e.2 hb,e.1.1⟩,e.1.2⟩)
  have h₁ := P.block (path n true ∘ Z) w.unit
  have hl := w.lower
  push_cast at h₁ hl
  unfold pc at *
  linarith [w.restM_le]

end System

end NetworkCoding.GroupNetwork
