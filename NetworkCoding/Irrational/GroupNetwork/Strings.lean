module

public import NetworkCoding.Irrational.GroupNetwork.Systematic
public import NetworkCoding.Irrational.GroupNetwork.Potential

/-! # Fibonacci string counts and the two matchings -/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Nat

/-- Undoubled multiplicities at distance r from the cutoff. -/
def mult (s : Bool) (r : ℕ) := fib (2*r + 1 + s.toNat)

/-- Double every string so that the even B positions split in half. -/
def counts (d : ℕ) : Counts :=
  fun s n => if n ≤ d then 2 * mult s (d-n) else 0

def total (s : Bool) (d : ℕ) :=
  ∑ n : Fin (d+1), mult s (d-n.val) * (n.val / 2 + 1)

def size (d : ℕ) := 2 * (total false d + total true d)

theorem mult_le (r : ℕ) : mult false r ≤ mult true r := by
  exact fib_mono (by simp)

theorem mult_next (r : ℕ) :
    mult false (r+1) = mult false r + mult true r ∧
    mult true (r+1) = mult false (r+1) + mult true r := by
  unfold mult
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  rw [show 2*(r+1)+1 = 2*r+1+2 by omega]
  constructor
  · exact fib_add_two
  · rw [add_comm (fib (2*r+1+2))]
    exact fib_add_two

theorem matching_counts (d n : ℕ) :
    counts d false (n+1) + counts d true (n+1) ≤ counts d false n ∧
    counts d false n + counts d true (n+1) = counts d true n := by
  rcases lt_trichotomy n d with h|rfl|h
  · have ⟨h₁,h₂⟩ := mult_next (d-(n+1))
    rw [show d-(n+1)+1 = d-n by omega] at h₁ h₂
    simp only [counts, ite_eq_left h.le, ite_eq_left (show n+1 ≤ d from h)]
    omega
  · simp [counts,mult]
  · simp [counts, not_le.mpr h, show ¬ n+1 ≤ d by omega]

def enumEven (d : ℕ) (s : Bool) :
    Pos (counts d) s false ≃
      Σ n : Fin (d+1), Fin (counts d s n) × Fin (n.val / 2 + 1) where
  toFun p :=
    have h : p.n ≤ d := by
      by_contra! h
      have := p.u.isLt
      simp [counts, not_le.mpr h] at this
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

instance (d : ℕ) (s : Bool) : Finite (Pos (counts d) s false) :=
  Finite.of_injective _ (enumEven d s).injective

theorem even_card (d : ℕ) (s : Bool) :
    Nat.card (Pos (counts d) s false) = 2 * total s d := by
  rw [Nat.card_congr (enumEven d s), Nat.card_sigma, total, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, counts, ite_eq_left (by omega), mul_assoc]

theorem total_le (d : ℕ) : total false d ≤ total true d :=
  Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (mult_le _)

theorem layout_exists (d : ℕ) :
    ∃ L : Layout (counts d) (size d), L.half = total true d := by
  classical
  let _ := Fintype.ofFinite (EA (counts d))
  let _ := Fintype.ofFinite (EB (counts d))
  have ha : Fintype.card (EA (counts d)) = 2 * total false d :=
    (Nat.card_eq_fintype_card.symm.trans (even_card d false))
  have hb : Fintype.card (EB (counts d)) = 2 * total true d :=
    (Nat.card_eq_fintype_card.symm.trans (even_card d true))
  have hi : Nonempty (EA (counts d) ↪ EB (counts d)) :=
    Function.Embedding.nonempty_of_card_le (by rw [ha,hb]; exact Nat.mul_le_mul_left _ (total_le d))
  have hs (n : ℕ) : Nonempty ((Fin (counts d false (n+1)) ⊕ Fin (counts d true (n+1))) ↪
      Fin (counts d false n)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (matching_counts d n).1)
  exact ⟨{
    slots := Fintype.equivOfCardEq (by rw [Fintype.card_sum,ha,hb,Fintype.card_fin,size,mul_add])
    half := total true d
    pieces := Fintype.equivOfCardEq (by rw [Fintype.card_prod,hb]; simp)
    inject := hi.some
    shorten := fun n => (hs n).some
    splitB := fun n => Fintype.equivOfCardEq (by simpa using (matching_counts d n).2)
  }, rfl⟩

theorem growth (d : ℕ) : 2 ^ d ≤ mult false d := by
  induction d with
  | zero => simp [mult]
  | succ n ih =>
    rw [pow_succ,(mult_next n).1]
    have := mult_le n
    omega

theorem size_growth (d : ℕ) : 2 ^ d ≤ size d := by
  have h := Finset.single_le_sum (f := fun n : Fin (d+1) =>
    mult false (d-n.val) * (n.val / 2 + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have h' : mult false d ≤ total false d := by simpa [total] using h
  unfold size
  have := growth d
  omega

theorem code_at (d : ℕ) :
    ∃ D : Matrices (size d) (27 * size d - total true d),
      ∀ (G : Type) [AddCommGroup G], (D.code G).ZeroError := by
  obtain ⟨L,h⟩ := layout_exists d
  rw [← h]
  exact L.compile (lt_of_lt_of_le (by positivity) (size_growth d))

end NetworkCoding.GroupNetwork
