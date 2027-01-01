module

public import NetworkCoding.Irrational.GroupNetwork.Recurrence

/-!
# The two-site boundary

At depth zero the auxiliary word w is present under the original law.
The first exchange spends J to supply both the target head and w.
The second uses I and charges J only for what I does not already reveal.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Label
open scoped Classical

variable {X : Type} [Fintype X]

def letter (i : Label) (x : Label → X) := x i

def payload (Q : InputLaw X) := Q.cost (letter w) frames

namespace System.Based

variable {D : System X} {Q : InputLaw X} (b : D.Based Q)
include b

theorem fromI : Q.Knows (letter I) (letter w) := by
  intro x y hx hy e
  exact D.cell .fromI (b.supp _ hx) (b.supp _ hy) (by simpa [Agree,side,rule,letter] using e)

theorem fromJ : Q.Knows (letter J) (letter w) := by
  intro x y hx hy e
  exact D.cell .fromJ (b.supp _ hx) (b.supp _ hy) (by simpa [Agree,side,rule,letter] using e)

theorem payload_le : payload Q ≤ 1 :=
  ((Q.cost_le _ _).trans (Q.mono b.fromI)).trans (Q.word _ b.unit)

theorem boundaryP :
    D.pc Q tape 1 false + D.pc Q tape 1 true ≤ 1 - payload Q + deficit Q := by
  have t := b.initial
  suffices h : D.pc Q tape 1 false + D.pc Q tape 1 true ≤
      1 - payload Q + ((0 : ℕ) + 1 : ℝ) * deficit Q by simpa using h
  apply t.forward_price
  let E := pair (D.evidence 1 false ∘ tape)
    (pair (D.evidence 1 true ∘ tape) (D.restP 0 ∘ tape))
  let U := pair (pair (head 1 false ∘ tape) (D.evidence 1 false ∘ tape))
    (pair (pair (head 1 true ∘ tape) (D.evidence 1 true ∘ tape)) (D.restP 0 ∘ tape))
  have h : Q.Joint E (letter J) (pair (letter w) U) := by
    intro x y hx hy e hj
    have hw := b.fromJ hx hy hj
    simp only [E,pair,Prod.mk.injEq] at e
    have hp := congrFun (Prod.mk.inj e.2.2).1 0
    change D.pm false true (site x false) = D.pm false true (site y false) at hp
    rw [D.pm_eq (b.supp x hx), D.pm_eq (b.supp y hy)] at hp
    have ha := D.cell .padP (b.supp x hx) (b.supp y hy) (by
      simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨hj,hp⟩)
    have hh := decodeP (t.fits _ hx) (t.fits _ hy) e.1 e.2.1 e.2.2 ha
    simp only [U,pair,Prod.mk.injEq]
    exact ⟨hw,⟨hh.1,e.1⟩,⟨hh.2,e.2.1⟩,e.2.2⟩
  have hu : Q.Knows frames U := by
    intro x y _ _ e
    have ht : tape x = tape y := funext fun n => congrFun e (odd n)
    simp only [U,pair,Function.comp_apply,ht]
  have lower := Q.conditioned (letter w) frames U hu
  have upper := Q.combine E (letter J) _ h
  change Q.E U ≤ Q.E E + (1 - payload Q)
  unfold payload
  unfold Law.cost at *
  linarith [Q.word (letter J) b.unit]

theorem boundaryM :
    payload Q ≤ 1 - payload Q + D.pc Q tape 1 true + deficit Q := by
  let R := D.restM 0 ∘ tape
  let Y : (Label → X) → X := head 0 true ∘ tape
  let B := pair Y R
  let C := pair R (letter I)
  let A := pair C (letter J)
  have t := b.initial
  have hrec : Q.Knows B frames := by
    intro x y hx hy e
    have he := regenerateM (t.fits _ hx) (t.fits _ hy)
      (by
        funext d
        have hd : d = 0 := by omega
        subst d
        exact (Prod.mk.inj e).1)
      (Prod.mk.inj e).2
    funext i
    cases i
    · exact congrFun he 0
    · exact congrFun he 1
  have hfr : Q.Knows frames B := by
    intro x y _ _ e
    have ht : tape x = tape y := funext fun n => congrFun e (odd n)
    simp only [B,Y,R,pair,Function.comp_apply,ht]
  have hB := Q.mono hrec
  have hw := Q.conditioned (letter w) frames B hfr
  have lower : 8 - deficit Q + payload Q ≤ Q.E (pair (letter w) B) := by
    unfold deficit payload
    unfold Law.cost at *
    linarith
  have hC : Q.E C ≤ 7 + 1 := by
    have hr : Q.E R ≤ 7 := by simpa using t.restM_le
    exact (Q.subadd R (letter I)).trans (add_le_add hr (Q.word _ b.unit))
  have hA : Q.E A + Q.E (letter w) ≤ Q.E C + Q.E (letter J) :=
    Q.overlap C (letter J) _ _ (fun _ _ hx hy e => b.fromI hx hy (Prod.mk.inj e).2)
      b.fromJ (fun _ _ _ _ e f => Prod.ext e f)
  have he : Q.Knows A (D.evidence 1 true ∘ tape) := by
    intro x y hx hy e
    have hr := (Prod.mk.inj (Prod.mk.inj e).1).1
    exact (evidenceM (t.fits _ hx) (t.fits _ hy) (Subsingleton.elim _ _) hr).2
  have hd : Q.Joint A (head 1 true ∘ tape) (pair (letter w) B) := by
    intro x y hx hy e hb
    simp only [A,C,pair,Prod.mk.injEq] at e
    have hm := (Prod.mk.inj e.1.1).1
    have hm' := congrFun hm 0
    change D.mm false false (site x false) = D.mm false false (site y false) at hm'
    rw [D.mm_eq (b.supp x hx),D.mm_eq (b.supp y hy)] at hm'
    have ha := D.cell .padM (b.supp x hx) (b.supp y hy) (by
      simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨e.2,e.1.2,hm'⟩)
    have hy0 := decodeM (t.fits _ hx) (t.fits _ hy) e.1.1 ha hb
    exact Prod.ext (b.fromI hx hy e.1.2) (Prod.ext hy0 e.1.1)
  have upper := Q.recover _ _ _ _ he hd
  have hwp : payload Q ≤ Q.E (letter w) := Q.cost_le _ _
  unfold pc
  linarith [Q.word (letter J) b.unit]

def sequence (b : D.Based Q) (s : Bool) : ℕ → ℝ
  | 0 => if s then payload Q else 1 - payload Q
  | n+1 => b.price n s

theorem pathBounds : PathBounds (payload Q) (deficit Q) (b.sequence false) (b.sequence true) where
  deficit := b.deficit_nn
  startA := rfl
  startB := rfl
  lower
    | 0 => sub_nonneg.mpr b.payload_le
    | _+1 => Law.cost_nn _ _ _
  upper
    | 0 => b.payload_le
    | n+1 => (b.windows n).ok.pcost true
  first := by
    rintro (_|n)
    · simp only [Nat.cast_zero,zero_add,one_mul]
      exact b.boundaryP
    · rw [Nat.cast_succ]
      exact b.first n
  second := by
    rintro (_|n)
    · simp only [Nat.cast_zero,zero_add,one_mul]
      exact b.boundaryM
    · rw [Nat.cast_succ]
      exact b.second n

end System.Based

end NetworkCoding.GroupNetwork
