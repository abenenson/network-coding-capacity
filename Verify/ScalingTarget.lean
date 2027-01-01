module

public import NetworkCoding.Capacity
public import NetworkCoding.Irrational.TwoPair.Graph

@[expose] public section

/-! # Common zero-error capacity

Use the graph and the capacity definition without importing any scaling
construction. The terminal counts apply only to the affine family.
-/

namespace NetworkCoding.Targets

open NetworkCoding

def capacityRatio : Prop :=
  ∀ (N : Network) (n m : ℕ), 0 < n → 0 < m →
    ∃ M : Network, M.capacity = ((n : ℝ) / m) * N.capacity

def capacityRat : Prop :=
  ∀ (N : Network) (q : ℚ), 0 < q →
    ∃ M : Network, M.capacity = q * N.capacity

def irrationalBetween : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a < b →
    ∃ M : Network, a < M.capacity ∧ M.capacity < b ∧ Irrational M.capacity

def affineCapacity : Prop :=
  ∀ (n m : ℕ), 0 < n →
    ∃ M : Network, Nat.card M.Source = 2 ∧ Nat.card M.Sink = 2 ∧
      Function.Bijective M.demand ∧ M.capacity = n * TwoPair.graph.capacity + m

end NetworkCoding.Targets
