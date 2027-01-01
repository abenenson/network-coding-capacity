import NetworkCoding.Irrational.GroupNetwork.Rates

/-!
# Statements to check

These propositions specify the paper's constants and quantifiers using the
network and code definitions. They do not import the assembled theorem.
-/

namespace NetworkCoding.Targets
section GroupChecks
open NetworkCoding.GroupNetwork

noncomputable section

def groupRate : ℝ := 1 / (27 - (Real.sqrt 5 - 1) / 4)

/-- Positive message lengths, as in the paper. The code requires positive width. -/
def groupPositiveRates (A : Type) : Set ℝ :=
  {r | ∃ k l : ℕ, 0 < k ∧ ∃ C : graph.Code A k l, C.ZeroError ∧ C.rate = r}

/-- The seven clauses of the broadcast theorem. -/
def groupNetwork : Prop :=
  Nat.card graph.Vertex = 99 ∧ Nat.card graph.Edge = 259 ∧
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : graph.Code A k l),
    C.successFraction ≤ (Nat.card A : ℝ) ^ ((l : ℝ) - (27 - (Real.sqrt 5 - 1) / 4) * k)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ groupRate - δ < (k : ℝ) / l ∧
    ∃ M : Matrices k l, (∀ a : ℕ, 2 ≤ a → (M.code (ZMod a)).ZeroError) ∧
      ∀ (K : Type) [Field K] [Finite K], (M.code K).ZeroError ∧ VectorLinear (M.code K)) ∧
  (∀ (A : Type) [Finite A] [Nontrivial A],
    sSup (groupPositiveRates A) = groupRate ∧ sSup (reliable A) = groupRate ∧
    ∀ k l : ℕ, ∀ C : graph.Code A k l, C.ZeroError → C.rate < groupRate) ∧
  (∀ (K : Type) [Field K] [Finite K], sSup (linearRates K) = groupRate) ∧
  Irrational groupRate

/-- A client also checks the requests and the capacity API, which allows length zero. -/
def groupClient : Prop :=
  Nat.card graph.Vertex = 99 ∧ Nat.card graph.Edge = 259 ∧
  Nat.card graph.Source = 36 ∧ Nat.card graph.Sink = 61 ∧
  Function.Injective rule ∧
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : graph.Code A k l),
    C.successFraction ≤ (Nat.card A : ℝ) ^ ((l : ℝ) - (27 - (Real.sqrt 5 - 1) / 4) * k)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ groupRate - δ < (k : ℝ) / l ∧
    ∃ M : Matrices k l, (∀ a : ℕ, 2 ≤ a → (M.code (ZMod a)).ZeroError) ∧
      ∀ (K : Type) [Field K] [Finite K], (M.code K).ZeroError ∧ VectorLinear (M.code K)) ∧
  (∀ (A : Type) [Finite A] [Nontrivial A],
    graph.fixedCapacity A = groupRate ∧ sSup (reliable A) = groupRate ∧
    ∀ k l : ℕ, ∀ C : graph.Code A k l, C.ZeroError → C.rate < groupRate) ∧
  (∀ (K : Type) [Field K] [Finite K], sSup (linearRates K) = groupRate) ∧
  graph.capacity = groupRate ∧ Irrational groupRate

end
end GroupChecks
end NetworkCoding.Targets
