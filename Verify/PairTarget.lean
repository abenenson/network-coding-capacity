import NetworkCoding.Irrational.TwoPair.Rates

/-!
# Two unicast pairs

The rate definitions come from `NetworkCoding.Common`. This target does not import
the final two-pair theorem or the finite-width calculation.
-/

namespace NetworkCoding.Targets
section PairChecks
open NetworkCoding.TwoPair

noncomputable section

def pairRate : ℝ := (583 + Real.sqrt 5) / 16

def possible (A : Type) (l : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ C : graph.Code A k l, C.ZeroError}

/-- Positive message lengths, as in the paper. The code requires positive width. -/
def pairPositiveRates (A : Type) : Set ℝ :=
  {r | ∃ k l : ℕ, 0 < k ∧ ∃ C : graph.Code A k l, C.ZeroError ∧ C.rate = r}

/-- The nine clauses of the two-pair theorem, including both finite-width claims. -/
def twoPair : Prop :=
  Nat.card graph.Vertex = 240 ∧ Nat.card graph.Edge = 651 ∧
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : graph.Code A k l),
    C.successFraction ≤ (Nat.card A : ℝ) ^ ((73 + (Real.sqrt 5 - 1) / 4 / 2) * l - 2*k)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ pairRate - δ < (k : ℝ) / l ∧
    ∃ M : Matrices k l, (∀ a : ℕ, 2 ≤ a → (M.code (ZMod a)).ZeroError) ∧
      ∀ (K : Type) [Field K] [Finite K], (M.code K).ZeroError ∧ VectorLinear (M.code K)) ∧
  (∀ (A : Type) [Finite A] [Nontrivial A],
    sSup (pairPositiveRates A) = pairRate ∧ sSup (reliable A) = pairRate ∧
    ∀ k l : ℕ, ∀ C : graph.Code A k l, C.ZeroError → C.rate < pairRate) ∧
  (∀ (K : Type) [Field K] [Finite K], sSup (linearRates K) = pairRate) ∧
  Irrational pairRate ∧
  (∀ (A : Type) [Finite A] [Nontrivial A] (l : ℕ), 0 < l → l ≤ 25 →
    IsGreatest (possible A l) ⌊pairRate * l⌋₊) ∧
  (∀ (A : Type) [Finite A] [Nontrivial A], IsGreatest (possible A 7) 256)

/-- A client also checks the demands and the capacity API, which allows length zero. -/
def pairClient : Prop :=
  Nat.card graph.Vertex = 240 ∧ Nat.card graph.Edge = 651 ∧
  graph.demand = (id : Bool → Bool) ∧
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : graph.Code A k l),
    C.successFraction ≤ (Nat.card A : ℝ) ^ ((73 + (Real.sqrt 5 - 1) / 4 / 2) * l - 2*k)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ pairRate - δ < (k : ℝ) / l ∧
    ∃ M : Matrices k l, (∀ a : ℕ, 2 ≤ a → (M.code (ZMod a)).ZeroError) ∧
      ∀ (K : Type) [Field K] [Finite K], (M.code K).ZeroError ∧ VectorLinear (M.code K)) ∧
  (∀ (A : Type) [Finite A] [Nontrivial A],
    graph.fixedCapacity A = pairRate ∧ sSup (reliable A) = pairRate ∧
    ∀ k l : ℕ, ∀ C : graph.Code A k l, C.ZeroError → C.rate < pairRate) ∧
  (∀ (K : Type) [Field K] [Finite K], sSup (linearRates K) = pairRate) ∧
  graph.capacity = pairRate ∧ Irrational pairRate ∧
  (∀ (A : Type) [Finite A] [Nontrivial A] (l : ℕ), 0 < l → l ≤ 25 →
    IsGreatest (possible A l) ⌊pairRate * l⌋₊) ∧
  (∀ (A : Type) [Finite A] [Nontrivial A], IsGreatest (possible A 7) 256)

end
end PairChecks
end NetworkCoding.Targets
