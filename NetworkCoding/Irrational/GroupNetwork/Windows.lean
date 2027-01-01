module

public import NetworkCoding.Irrational.GroupNetwork.Costs

/-!
# Consistent finite intervals

Glue the law of the current frame book to a fresh two-site law along
the common site. The entire pair of samples is recoverable from the
extended book on the support. Suffixes retain their law exactly.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Entropy Real
open scoped Classical

variable {X Ω α β : Type} [Fintype X] [Fintype Ω]

theorem push_witness (f : Ω → α) {p : Ω → ℝ} {a : α} (h : 0 < push f p a) :
    ∃ x, 0 < p x ∧ f x = a := by
  by_contra! hh
  apply h.not_ge
  apply Finset.sum_nonpos
  intro x _
  split
  · next e => exact le_of_not_gt fun hp => hh x hp e
  · exact le_rfl

theorem Law.full [Fintype α] (P : Law Ω) (f : Ω → α)
    (h : P.Knows f id) : P.E f = H P.p / P.unit := by
  obtain ⟨g,hg⟩ := P.realize h
  rw [E,H_push_eq f g P.nn hg]

abbrev InputLaw (X : Type) [Fintype X] := Law (Label → X)

def deficit (Q : InputLaw X) := 8 - Q.E frames

def tape (x : Label → X) : Tape X := fun n => site x (odd n)

namespace System

variable (D : System X) (Q : InputLaw X)

structure Based : Prop where
  unit : Q.unit = log (Fintype.card X)
  supp : ∀ x, 0 < Q.p x → x ∈ D.S

structure Window (n : ℕ) where
  Ω : Type
  [ft : Fintype Ω]
  P : Law Ω
  Z : Ω → Tape X
  ok : D.Interval P Z n (deficit Q)
  top : push (fun x => Z x n) P.p = push (fun x => site x (odd n)) Q.p

attribute [instance] Window.ft

variable {D Q} {n : ℕ}

theorem Based.initial (b : D.Based Q) : D.Interval Q tape 1 (deficit Q) := by
  refine ⟨b.unit,?_,?_⟩
  · intro x hx d hd
    exact ⟨x,b.supp _ hx,rfl,by simp [tape]⟩
  · have h : Q.Knows (book 1 ∘ tape) frames := by
      intro x y _ _ e
      funext i
      cases i
      · exact congrFun e 0
      · exact congrFun e 1
    unfold deficit
    push_cast
    linarith [Q.mono h]

def Based.start (b : D.Based Q) : D.Window Q 1 where
  Ω := Label → X
  P := Q
  Z := tape
  ok := b.initial
  top := rfl

abbrev Pages (X : Type) (n : ℕ) := Fin (n+1) → Site X
abbrev Extension (X : Type) (n : ℕ) := Pages X n × (Bool → Site X)

def prepend (n : ℕ) (s : Extension X n) (d : ℕ) : Site X :=
  if hd : d ≤ n then s.1 ⟨d,Nat.lt_succ_of_le hd⟩ else s.2 (odd (n+1))

omit [Fintype X] in
theorem prefix_book (n : ℕ) (s : Extension X n) : book n (prepend n s) = s.1 := by
  funext d
  simp [book,prepend, Nat.le_of_lt_succ d.isLt]

def endSite (n : ℕ) (s : Pages X n) := s (Fin.last n)
def matchSite (n : ℕ) (s : Bool → Site X) := s (odd n)

omit [Fintype X] in
theorem prepend_recovers {s t : Extension X n}
    (hs : endSite n s.1 = matchSite n s.2)
    (ht : endSite n t.1 = matchSite n t.2)
    (he : book (n+1) (prepend n s) = book (n+1) (prepend n t)) : s = t := by
  have h₁ : s.1 = t.1 := by
    funext d
    simpa [book,prepend, Nat.le_of_lt_succ d.isLt] using congrFun he d.castSucc
  have h₂ : s.2 (odd n) = t.2 (odd n) := hs.symm.trans ((congrArg (endSite n) h₁).trans ht)
  have h₃ : s.2 (!odd n) = t.2 (!odd n) := by
    simpa [book,prepend] using congrFun he (Fin.last (n+1))
  apply Prod.ext h₁
  funext i
  cases e : odd n <;> rw [e] at h₂ h₃ <;> cases i <;> assumption

theorem extend (b : D.Based Q) (W : D.Window Q n) :
    ∃ V : D.Window Q (n+1), push (book n ∘ V.Z) V.P.p = push (book n ∘ W.Z) W.P.p := by
  let p := push (book n ∘ W.Z) W.P.p
  let q := push frames Q.p
  have hp := push_nonneg (book n ∘ W.Z) W.P.nn
  have hq := push_nonneg frames Q.nn
  have hm : ∑ a, p a = 1 := (mass_push _ _).trans W.P.mass
  have he : push (endSite n) p = push (matchSite n) q := by
    unfold p q
    rw [push_comp,push_comp]
    exact W.top
  let P : Law (Extension X n) := {
    p := glue (endSite n) (matchSite n) p q
    nn := glue_nonneg hp hq
    mass := mass_glue hp hm he
    unit := Q.unit
    pos := Q.pos }
  have left : push Prod.fst P.p = p := push_fst_glue hp he
  have right : push Prod.snd P.p = q := push_snd_glue hq he
  have agree (s : Extension X n) (hs : 0 < P.p s) :
      endSite n s.1 = matchSite n s.2 := glue_agree hs
  have ok : D.Interval P (prepend n) (n+1) (deficit Q) := by
    refine ⟨b.unit,?_,?_⟩
    · intro s hs d hd
      by_cases h : d < n
      · have hpos : 0 < p s.1 := left ▸ hs.trans_le (le_push Prod.fst P.nn s)
        obtain ⟨x,hx,hxx⟩ := push_witness _ hpos
        have h₁ : s.1 ⟨d+1,by omega⟩ = W.Z x (d+1) := congrFun hxx.symm _
        have h₂ : s.1 ⟨d,by omega⟩ = W.Z x d := congrFun hxx.symm _
        rw [prepend,prepend,dite_eq_left (show d+1 ≤ n by omega),dite_eq_left h.le,h₁,h₂]
        exact W.ok.fits x hx d h
      · have hpos : 0 < q s.2 := right ▸ hs.trans_le (le_push Prod.snd P.nn s)
        obtain ⟨x,hx,hxx⟩ := push_witness _ hpos
        have e : s.1 (Fin.last n) = site x (odd n) :=
          (agree s hs).trans (congrFun hxx.symm _)
        have g : s.2 (odd (n+1)) = site x (odd (n+1)) := congrFun hxx.symm _
        rw [show d = n by omega]
        refine ⟨x,b.supp x hx,by simp only [prepend, Nat.not_succ_le_self, ↓reduceDIte,g],?_⟩
        simpa [prepend,Fin.last] using e.symm
    · have hf : P.Knows (book (n+1) ∘ prepend n) id :=
        fun s t hs ht => prepend_recovers (agree s hs) (agree t ht)
      rw [P.full _ hf]
      change _ ≤ H (glue (endSite n) (matchSite n) p q) / Q.unit
      rw [H_glue hp hq he,sub_div,add_div]
      have hu : W.P.unit = Q.unit := W.ok.unit.trans b.unit.symm
      have hw : 4 * (n+1 : ℝ) - n * deficit Q ≤ H p / Q.unit := by
        rw [← hu]; exact W.ok.lower
      have hs : H (push (endSite n) p) / Q.unit ≤ 4 := by
        rw [he,show q = push frames Q.p from rfl,push_comp]
        exact Q.site _ b.unit
      have hq' : H q / Q.unit = 8 - deficit Q := by simp [deficit,Law.E,q]
      push_cast
      linarith
  have top : push (fun s => prepend n s (n+1)) P.p = push (fun x => site x (odd (n+1))) Q.p := by
    rw [show (fun s : Extension X n => prepend n s (n+1)) =
      matchSite (n+1) ∘ Prod.snd by ext; simp [prepend,matchSite]]
    rw [← push_comp,right,show q = push frames Q.p from rfl,push_comp]
    rfl
  refine ⟨⟨_,P,prepend n,ok,top⟩,?_⟩
  change push (book n ∘ prepend n) P.p = p
  rw [show (book n ∘ prepend n : Extension X n → _) = Prod.fst from funext (prefix_book n)]
  exact left

end System

end NetworkCoding.GroupNetwork
