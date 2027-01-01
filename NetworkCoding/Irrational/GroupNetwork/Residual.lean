module

public import NetworkCoding.Irrational.GroupNetwork.Integer
public import NetworkCoding.Irrational.GroupNetwork.Counting
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Realizing a residual broadcast

Sources copy their words into the first k coordinates. The encoder sends
the checks, and the hub copies them. All that remains is to prove that
a variation annihilating the checks obeys the zero form of each request.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Network Role

variable {k l : ℕ} {G : Type} [AddCommGroup G]

def ZeroRules (x : Label → Word G k) : Prop :=
  ∀ r, (∀ i ∈ side r, x i = 0) → x (demand r) = 0

def pad {X : Type} [Zero X] (l : ℕ) (x : Word X k) (j : Fin l) : X :=
  if h : j.val < k then x ⟨j.val, h⟩ else 0

theorem pad_read {X : Type} [Zero X] (h : k ≤ l) (x : Word X k) (j : Fin k) :
    pad l x (j.castLE h) = x j := by simp [pad]

def route (b : Word (Row k) l) (u : Role) : Word (Row k) l :=
  match u with
  | src i => pad l (basisInput k i)
  | _ => b

theorem test_route (hkl : k ≤ l) (b : Word (Row k) l)
    (hb : ∀ (G : Type) [AddCommGroup G] (f : Row k →+ G), (∀ j, f (b j) = 0) →
      ZeroRules (fun i j => f (basisInput k i j))) :
    LocalTest (fun e => route b e.val.1) := by
  intro G _ f
  constructor
  · rintro ⟨⟨u,v⟩, he⟩ hz j
    change link u v at he
    change f (route b u j) = 0
    cases u with
    | src i =>
      simp only [route, pad]
      split
      · exact hz (.inl (⟨i, rfl⟩, _))
      · exact map_zero _
    | encoder =>
      have hx (i : Label) (t : Fin k) : f (basisInput k i t) = 0 := by
        rw [← pad_read hkl (basisInput k i) t]
        exact hz (.inr (⟨src i, trivial⟩, _))
      change f (b j) = 0
      rw [pi_eq_sum_univ' (b j), map_sum]
      apply Finset.sum_eq_zero
      rintro ⟨i,t⟩ _
      rw [map_zsmul, show f (Pi.single (i,t) 1) = 0 from hx i t, smul_zero]
    | hub => exact hz (.inr (⟨encoder, trivial⟩, j))
    | dst r => exact (graph.noOutgoing r v he).elim
  · intro r hz j
    have hzero := hb G f (fun t => hz (⟨hub, trivial⟩, t))
    suffices hh : ∀ i ∈ side r, (fun t => f (basisInput k i t)) = 0 from
      congrFun (hzero r hh) j
    intro i hi
    funext t
    change f (basisInput k i t) = 0
    rw [← pad_read hkl (basisInput k i) t]
    exact hz (⟨src i, hi⟩, _)

/-- Convert checks indexed by an arbitrary finite type into an operational code. -/
theorem matrices_of_checks {ι : Type} [Finite ι] (b : ι → Row k)
    (hl : 0 < l) (hkl : k ≤ l) (hc : Nat.card ι = l)
    (hb : ∀ (G : Type) [AddCommGroup G] (f : Row k →+ G), (∀ j, f (b j) = 0) →
      ZeroRules (fun i j => f (basisInput k i j))) :
    ∃ D : Matrices k l, ∀ (G : Type) [AddCommGroup G], (D.code G).ZeroError := by
  let e := Finite.equivFinOfCardEq hc
  apply matrices_of_test hl _ (test_route hkl (b ∘ e.symm) ?_)
  intro G _ f hz
  exact hb G f fun j => by simpa using hz (e j)

abbrev Slot (k : ℕ) := Label × Fin k

/-- A systematic family copies the input basis on the information set.
All other coordinates transmit their discrepancy from the family. -/
theorem matrices_of_systematic (x : Label → Word (Row k) k) (info : Set (Slot k))
    (hs : ∀ p ∈ info, x p.1 p.2 = basisInput k p.1 p.2)
    (hl : 0 < l) (hkl : k ≤ l) (hc : Nat.card info + l = 36 * k)
    (hx : ∀ (G : Type) [AddCommGroup G] (f : Row k →+ G), ZeroRules (fun i j => f (x i j))) :
    ∃ D : Matrices k l, ∀ (G : Type) [AddCommGroup G], (D.code G).ZeroError := by
  classical
  let b : ↥(infoᶜ : Set (Slot k)) → Row k := fun p =>
    basisInput k p.val.1 p.val.2 - x p.val.1 p.val.2
  have hc' : Nat.card ↥(infoᶜ : Set (Slot k)) = l := by
    have eq := Nat.card_congr (Equiv.sumCompl (· ∈ info))
    rw [Nat.card_sum, Nat.card_prod, card_label, Nat.card_fin] at eq
    exact Nat.add_left_cancel (eq.trans hc.symm)
  apply matrices_of_checks b hl hkl hc'
  intro G _ f hz
  have he (i : Label) (j : Fin k) : f (basisInput k i j) = f (x i j) := by
    by_cases h : (i,j) ∈ info
    · exact congrArg f (hs (i,j) h).symm
    · exact sub_eq_zero.mp (by simpa [b] using hz ⟨(i,j), h⟩)
  simp_rw [he]
  exact hx G f

end NetworkCoding.GroupNetwork
