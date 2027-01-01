module

public import NetworkCoding.Irrational.GroupNetwork.Windows

/-! # A single sequence of costs with consistent suffixes -/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork.System

open Entropy Real
open scoped Classical

variable {X : Type} [Fintype X] {D : System X} {Q : InputLaw X}

def Based.windows (b : D.Based Q) : (n : ℕ) → D.Window Q (n+1)
  | 0 => b.start
  | n+1 => (extend b (b.windows n)).choose

def Based.price (b : D.Based Q) (n : ℕ) (s : Bool) :=
  D.pc (b.windows n).P (b.windows n).Z (n+1) s

private def fromBook (n : ℕ) (z : Pages X n) (d : ℕ) : Site X :=
  if h : d ≤ n then z ⟨d,Nat.lt_succ_of_le h⟩ else z 0

private theorem from_book_cost {Ω : Type} [Fintype Ω] (P : Law Ω) (Z : Ω → Tape X)
    (n : ℕ) (s : Bool) :
    D.pc P Z n s =
      H (push (pair (head n s ∘ fromBook n) (D.evidence n s ∘ fromBook n))
        (push (book n ∘ Z) P.p)) / P.unit -
      H (push (D.evidence n s ∘ fromBook n) (push (book n ∘ Z) P.p)) / P.unit := by
  have h : (D.evidence n s ∘ fromBook n) ∘ (book n ∘ Z) = D.evidence n s ∘ Z := by
    funext x d
    simp [evidence,fromBook,book,show d.val+1 ≤ n from d.isLt,d.isLt.le]
  have a : (head n s ∘ fromBook n) ∘ (book n ∘ Z) = head n s ∘ Z := by
    funext x
    simp [head,fromBook,book]
  rw [push_comp,push_comp,h]
  have e : pair (head n s ∘ fromBook n) (D.evidence n s ∘ fromBook n) ∘ (book n ∘ Z) =
      pair (head n s ∘ Z) (D.evidence n s ∘ Z) :=
    funext fun x => Prod.ext (congrFun a x) (congrFun h x)
  rw [e]
  rfl

theorem Based.suffix (b : D.Based Q) (n : ℕ) (s : Bool) :
    D.pc (b.windows (n+1)).P (b.windows (n+1)).Z (n+1) s = b.price n s := by
  have h : push (book (n+1) ∘ (b.windows (n+1)).Z) (b.windows (n+1)).P.p =
      push (book (n+1) ∘ (b.windows n).Z) (b.windows n).P.p := by
    rw [Based.windows]
    exact (extend b (b.windows n)).choose_spec
  unfold price
  rw [from_book_cost,from_book_cost,h,(b.windows (n+1)).ok.unit,(b.windows n).ok.unit]

theorem Based.first (b : D.Based Q) (n : ℕ) :
    b.price (n+1) false + b.price (n+1) true ≤
      b.price n false + ((n : ℝ) + 1 + 1) * deficit Q := by
  have h := (b.windows (n+1)).ok.forward
  rw [b.suffix,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem Based.second (b : D.Based Q) (n : ℕ) :
    b.price n true ≤ b.price n false + b.price (n+1) true + ((n : ℝ) + 1 + 1) * deficit Q := by
  have h := (b.windows (n+1)).ok.backward
  rw [b.suffix,b.suffix,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem Based.deficit_nn (b : D.Based Q) : 0 ≤ deficit Q := by
  have h := Q.words frames b.unit 8 (by simp [Site,← pow_mul])
  norm_num at h
  exact sub_nonneg.mpr h

end NetworkCoding.GroupNetwork.System
