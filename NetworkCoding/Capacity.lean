module

public import NetworkCoding.Relabel
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Common zero-error capacity

`rates` contains the exact real ratios realized on a fixed finite alphabet.
`fixedCapacity` takes their supremum and `capacity` takes the supremum over
alphabet sizes starting at two. The two sets are nonempty and bounded above
by the indegree of each sink. `fixedCapacity_mem` includes arbitrary finite
nontrivial alphabets via relabelling. `capacity_le_iff_local` reduces a converse
to an inequality on global assignments satisfying local constraints.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Network

variable {N : Network} {A B : Type} {k l : ℕ}

/-- The common rate in source symbols per link symbol. -/
def Code.rate (_ : N.Code A k l) : ℝ := (k : ℝ) / l

/-- A single receiving terminal bounds the rate of every exact code. -/
theorem Code.rate_le [Finite A] [Nontrivial A] {C : N.Code A k l}
    (h : C.ZeroError) (t : N.Sink) : C.rate ≤ Nat.card (N.Incoming (N.sink t)) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast C.positive
  apply (div_le_iff₀' hl).2
  exact_mod_cast C.length_le h t

variable (N) (A : Type) [Finite A] [Nontrivial A]

/-- Achievable common rates at finite block lengths with joint zero error. -/
def rates (N : Network) (A : Type) [Finite A] [Nontrivial A] : Set ℝ :=
  {r | ∃ k l, ∃ C : N.Code A k l, C.ZeroError ∧ C.rate = r}

/-- Zero rate is achieved by sending a constant symbol and decoding empty words. -/
theorem zero_mem_rates : 0 ∈ N.rates A := by
  let C : N.Code A 0 1 :=
    ⟨Nat.zero_lt_one, fun _ _ _ ↦ Classical.arbitrary A, fun _ _ ↦ Fin.elim0⟩
  exact ⟨0, 1, C, fun _ _ ↦ Subsingleton.elim _ _, by simp [Code.rate]⟩

/-- The uniform upper bound is independent of the alphabet. -/
theorem mem_rates_le {r : ℝ} (h : r ∈ N.rates A) (t : N.Sink) :
    r ≤ Nat.card (N.Incoming (N.sink t)) := by
  obtain ⟨_, _, _, hc, rfl⟩ := h
  exact Code.rate_le hc t

/-- A network has at least one sink, hence an upper bound for all rates. -/
theorem rates_bddAbove : BddAbove (N.rates A) :=
  ⟨_, fun _ h ↦ N.mem_rates_le A h (Classical.arbitrary N.Sink)⟩

/-- The zero-error capacity with the alphabet fixed. -/
def fixedCapacity (N : Network) (A : Type) [Finite A] [Nontrivial A] : ℝ :=
  sSup (N.rates A)

/-- Least-upper-bound characterization, with no assumption of attainment. -/
theorem isLUB_fixedCapacity : IsLUB (N.rates A) (N.fixedCapacity A) :=
  isLUB_csSup ⟨0, N.zero_mem_rates A⟩ (N.rates_bddAbove A)

/-- Fixed-alphabet capacity is nonnegative. -/
theorem fixedCapacity_nonneg : 0 ≤ N.fixedCapacity A :=
  (N.isLUB_fixedCapacity A).1 (N.zero_mem_rates A)

/-- The demanded-sink bound extends to the supremum. -/
theorem fixedCapacity_le (t : N.Sink) :
    N.fixedCapacity A ≤ Nat.card (N.Incoming (N.sink t)) :=
  (N.isLUB_fixedCapacity A).2 fun _ h ↦ N.mem_rates_le A h t

/-- Only alphabet size matters to the achievable rates. -/
theorem rates_congr {A B : Type} [Finite A] [Nontrivial A] [Finite B] [Nontrivial B]
    (e : A ≃ B) : N.rates A = N.rates B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨k, l, C, h, rfl⟩
    exact ⟨k, l, C.relabel e, h.relabel e, rfl⟩
  · rintro _ ⟨k, l, C, h, rfl⟩
    exact ⟨k, l, C.relabel e.symm, h.relabel e.symm, rfl⟩

/-- The set of capacities over canonical alphabets of every size at least two. -/
def alphabetCapacities : Set ℝ :=
  Set.range fun n : ℕ ↦ N.fixedCapacity (Fin (n + 2))

/-- The canonical alphabets cover every finite nontrivial alphabet. -/
theorem fixedCapacity_mem : N.fixedCapacity A ∈ N.alphabetCapacities := by
  have h : 2 ≤ Nat.card A := Finite.one_lt_card
  let e : A ≃ Fin (Nat.card A - 2 + 2) := Finite.equivFinOfCardEq (Nat.sub_add_cancel h).symm
  exact ⟨Nat.card A - 2, congrArg sSup (N.rates_congr e.symm)⟩

/-- In particular, the binary alphabet contributes a capacity. -/
theorem alphabetCapacities_nonempty : N.alphabetCapacities.Nonempty :=
  ⟨_, N.fixedCapacity_mem (Fin 2)⟩

/-- The same sink bounds all fixed-alphabet capacities. -/
theorem mem_alphabetCapacities_le {r : ℝ} (h : r ∈ N.alphabetCapacities) (t : N.Sink) :
    r ≤ Nat.card (N.Incoming (N.sink t)) := by
  obtain ⟨n, rfl⟩ := h
  exact N.fixedCapacity_le (Fin (n + 2)) t

/-- The outer supremum is also bounded. -/
theorem alphabetCapacities_bddAbove : BddAbove N.alphabetCapacities :=
  ⟨_, fun _ h ↦ N.mem_alphabetCapacities_le h (Classical.arbitrary N.Sink)⟩

/-- Zero-error common capacity over all finite alphabets of size at least two. -/
def capacity : ℝ := sSup N.alphabetCapacities

/-- The operational least-upper-bound property over alphabets. -/
theorem isLUB_capacity : IsLUB N.alphabetCapacities N.capacity :=
  isLUB_csSup N.alphabetCapacities_nonempty N.alphabetCapacities_bddAbove

/-- Any fixed alphabet gives a lower bound. -/
theorem fixedCapacity_le_capacity : N.fixedCapacity A ≤ N.capacity :=
  N.isLUB_capacity.1 (N.fixedCapacity_mem A)

/-- Every exact code gives a lower bound, including over a finite field. -/
theorem Code.rate_le_capacity {N : Network} {A : Type} [Finite A] [Nontrivial A]
    {C : N.Code A k l} (h : C.ZeroError) : C.rate ≤ N.capacity :=
  le_trans ((N.isLUB_fixedCapacity A).1 ⟨k, l, C, h, rfl⟩) (N.fixedCapacity_le_capacity A)

/-- Zero rate is always feasible. -/
theorem capacity_nonneg : 0 ≤ N.capacity :=
  (N.fixedCapacity_nonneg (Fin 2)).trans (N.fixedCapacity_le_capacity (Fin 2))

/-- The common capacity cannot exceed any sink indegree. -/
theorem capacity_le (t : N.Sink) : N.capacity ≤ Nat.card (N.Incoming (N.sink t)) :=
  N.isLUB_capacity.2 fun _ h ↦ N.mem_alphabetCapacities_le h t

/-- To bound capacity it suffices to bound each exact code separately. -/
theorem capacity_le_iff (b : ℝ) :
    N.capacity ≤ b ↔ ∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ)
      (C : N.Code A k l), C.ZeroError → C.rate ≤ b := by
  constructor
  · exact fun h _ _ _ _ _ _ hc ↦ (Code.rate_le_capacity hc).trans h
  · intro h
    apply N.isLUB_capacity.2
    rintro _ ⟨n, rfl⟩
    apply (N.isLUB_fixedCapacity (Fin (n + 2))).2
    rintro _ ⟨k, l, C, hc, rfl⟩
    exact h _ k l C hc

/-- A converse may reason solely about words indexed by inputs and edges.
There is no need to construct functions on unreachable observations. -/
theorem capacity_le_iff_local (b : ℝ) :
    N.capacity ≤ b ↔ ∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ),
      0 < l → ∀ f : N.Input A k → N.Signals A l,
        Local f → DecodableOn f Set.univ → (k : ℝ) / l ≤ b := by
  rw [capacity_le_iff]
  constructor
  · intro h A _ _ k l hl f hf hd
    obtain ⟨C, _, hs⟩ := (local_iff_code_on hl f Set.univ).1 ⟨hf, hd⟩
    exact h A k l C fun x ↦ hs (Set.mem_univ x)
  · intro h A _ _ k l C hc
    have hs := (local_iff_code_on C.positive C.signals Set.univ).2
      ⟨C, rfl, fun x _ ↦ hc x⟩
    exact h A k l C.positive C.signals hs.1 hs.2

end NetworkCoding.Network
