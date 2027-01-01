module

public import NetworkCoding.Capacity

/-!
# Two boundary cases

A sink with no inputs forces capacity zero. Direct links from each demanded
source achieve rate one, including when different sinks request the same word.
If one of those sinks has just one incoming link, this determines capacity.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Network

variable (N : Network)

/-- A single isolated receiver suffices, regardless of the rest of the network. -/
theorem capacity_eq_zero_of_no_input (t : N.Sink) (h : ∀ u, ¬N.link u (N.sink t)) :
    N.capacity = 0 := by
  have : IsEmpty (N.Incoming (N.sink t)) := ⟨fun u ↦ h u.1 u.2⟩
  exact le_antisymm (by simpa using N.capacity_le t) N.capacity_nonneg

variable (A : Type) [Nonempty A]
    (direct : ∀ t, N.link (N.source (N.demand t)) (N.sink t))

open scoped Classical in
/-- Copy each source word onto all its outgoing links. Other links send a constant. -/
def directCode (direct : ∀ t, N.link (N.source (N.demand t)) (N.sink t)) : N.Code A 1 1 where
  positive := Nat.zero_lt_one
  encode e p :=
    if h : Nonempty (N.AtSource e.1.1) then p.1 h.some else fun _ ↦ Classical.arbitrary A
  decode t p := p ⟨N.source (N.demand t), direct t⟩

/-- The demanded source is the unique source at the tail of the selected link. -/
theorem directCode_zeroError : (N.directCode A direct).ZeroError := by
  classical
  intro x t
  let e : N.Edge := ⟨(N.source (N.demand t), N.sink t), direct t⟩
  have h : Nonempty (N.AtSource e.1.1) := ⟨⟨N.demand t, rfl⟩⟩
  change (N.directCode A direct).encode.signals x e = x (N.demand t)
  rw [Encoder.solves]
  change (if h : Nonempty (N.AtSource e.1.1) then x h.some.1
    else fun _ ↦ Classical.arbitrary A) = x (N.demand t)
  rw [dite_eq_left h]
  exact congrArg x (N.source.injective h.some.2)

/-- The direct-link construction meets the cut bound at a receiver of indegree one. -/
theorem capacity_eq_one_of_direct
    (direct : ∀ t, N.link (N.source (N.demand t)) (N.sink t))
    (t : N.Sink) (ht : Nat.card (N.Incoming (N.sink t)) = 1) : N.capacity = 1 := by
  apply le_antisymm
  · simpa [ht] using N.capacity_le t
  · simpa [Code.rate] using Code.rate_le_capacity (N.directCode_zeroError (Fin 2) direct)

end NetworkCoding.Network
