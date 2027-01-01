module

public import NetworkCoding.Irrational.TwoPair.ExtendedWidths

/-!
# Networks with irrational capacity

The two existence theorems describe a broadcast network and a two-pair network
by their structure and performance. The witnesses are `GroupNetwork.graph` and
`TwoPair.graph`. Every code on a witness is subject to its joint success bound.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding

/-- The only internal vertices are an encoder and a relay joined by one edge.
Each receiver also has direct links from a set of other sources. -/
def Network.HasBroadcastEdge (N : Network) : Prop :=
  ∃ (e u : N.Vertex) (S : N.Sink → Set N.Source),
    -- The encoder and relay are distinct and neither is a terminal.
    e ≠ u ∧
    (∀ i, e ≠ N.source i ∧ u ≠ N.source i) ∧
    (∀ t, e ≠ N.sink t ∧ u ≠ N.sink t) ∧
    -- Every other vertex is a source or a sink.
    (∀ v, (∃ i, v = N.source i) ∨ v = e ∨ v = u ∨ ∃ t, v = N.sink t) ∧
    -- No receiver has its requested word as side information.
    (∀ t, N.demand t ∉ S t) ∧
    -- All sources feed the encoder, whose output alone feeds the relay.
    (∀ v, N.link v e ↔ ∃ i, v = N.source i) ∧
    (∀ v, N.link v u ↔ v = e) ∧
    -- The relay and the side sources are exactly the inputs at each receiver.
    (∀ v t, N.link v (N.sink t) ↔ v = u ∨ ∃ i ∈ S t, v = N.source i)

/-- Common conclusions for a capacity T and a joint success exponent in k and l. -/
def Network.CapacityProperties (N : Network) (T : ℝ) (exponent : ℕ → ℕ → ℝ) : Prop :=
  -- The displayed capacity is irrational.
  Irrational T ∧
  -- The bound on joint success holds for every code.
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : N.Code A k l),
    C.successFraction ≤ (Nat.card A : ℝ) ^ exponent k l) ∧
  -- On each alphabet the zero-error and limiting reliable suprema agree.
  (∀ (A : Type) [Finite A] [Nontrivial A],
    sSup (Common.exactRates N A) = T ∧ sSup (Common.reliable N A) = T ∧
    -- Allowing the empty message gives the same zero-error capacity.
    N.fixedCapacity A = T) ∧
  -- Over each finite field the vector-linear zero-error supremum is T.
  (∀ (K : Type) [Field K] [Finite K], sSup (Common.linearRates N K) = T) ∧
  -- Taking the supremum over alphabet sizes gives the same value.
  N.capacity = T ∧
  -- One choice of lengths and integer matrices works for every modulus and finite field.
  (∀ δ : ℝ, 0 < δ → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ T - δ < (k : ℝ) / l ∧
    ∃ D : Common.Matrices N k l, (∀ a : ℕ, 2 ≤ a → (D.code (ZMod a)).ZeroError) ∧
      ∀ (K : Type) [Field K] [Finite K], (D.code K).ZeroError ∧ Common.VectorLinear (D.code K)) ∧
  -- No finite zero-error code attains the capacity.
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : N.Code A k l),
    C.ZeroError → C.rate < T)

/-- Positive zero-error message lengths per source at a given edge width. -/
def Network.zeroErrorLengths (N : Network) (A : Type) (l : ℕ) : Set ℕ :=
  {k : ℕ | 0 < k ∧ ∃ C : N.Code A k l, C.ZeroError}

/-- A single broadcast edge suffices for irrational capacity. -/
theorem exists_broadcast_network :
    ∃ N : Network,
      let c := (Real.sqrt 5 - 1) / 4
      -- The broadcast network has 99 vertices and 259 unit edges.
      Nat.card N.Vertex = 99 ∧ Nat.card N.Edge = 259 ∧
      -- One broadcast edge serves 36 sources and 61 receivers.
      Nat.card N.Source = 36 ∧ Nat.card N.Sink = 61 ∧ N.HasBroadcastEdge ∧
      -- Capacity and joint success bound for the broadcast network.
      N.CapacityProperties (1 / (27 - c)) (fun k l => (l : ℝ) - (27 - c) * k) := by
  refine ⟨GroupNetwork.graph, GroupNetwork.card_vertex, GroupNetwork.card_edge,
    GroupNetwork.card_label, GroupNetwork.card_request, ?_, ?_⟩
  · refine ⟨GroupNetwork.Role.encoder, GroupNetwork.Role.hub,
      fun t => {i | i ∈ GroupNetwork.side t}, by nofun, ?_, ?_, ?_,
      GroupNetwork.demand_not_side, GroupNetwork.incoming_encoder, GroupNetwork.incoming_hub,
      GroupNetwork.incoming_sink⟩
    · exact fun _ => ⟨by nofun, by nofun⟩
    · exact fun _ => ⟨by nofun, by nofun⟩
    · intro v
      change GroupNetwork.Role at v
      cases v with
      | src i => exact .inl ⟨i, rfl⟩
      | encoder => exact .inr (.inl rfl)
      | hub => exact .inr (.inr (.inl rfl))
      | dst t => exact .inr (.inr (.inr ⟨t, rfl⟩))
  · exact ⟨GroupNetwork.target_irrational, fun _ _ _ _ _ C => GroupNetwork.success_bound C,
      fun A _ _ => ⟨GroupNetwork.exact_capacity A, GroupNetwork.reliable_capacity A,
        GroupNetwork.fixed_capacity A⟩,
      GroupNetwork.linear_capacity, GroupNetwork.capacity, fun _ h => GroupNetwork.integer_codes h,
      fun _ _ _ _ _ C => GroupNetwork.nonattainment C⟩

/-- Two unicast pairs suffice, with sharp finite lengths through width 122. -/
theorem exists_two_pair_network :
    ∃ N : Network,
      let c := (Real.sqrt 5 - 1) / 4
      let T := (583 + Real.sqrt 5) / 16
      -- The two-pair network has 240 vertices and 651 unit edges.
      Nat.card N.Vertex = 240 ∧ Nat.card N.Edge = 651 ∧
      -- Each of the two sinks requests a different source.
      Nat.card N.Source = 2 ∧ Nat.card N.Sink = 2 ∧ Function.Bijective N.demand ∧
      -- The two expressions for the capacity agree.
      T = 73 / 2 + c / 4 ∧
      -- Capacity and joint success bound for the two-pair network.
      N.CapacityProperties T (fun k l => (73 + c / 2) * l - 2 * k) ∧
      -- On every alphabet the floor gives the largest length through width 122.
      (∀ (A : Type) [Finite A] [Nontrivial A] (l : ℕ), 1 ≤ l → l ≤ 122 →
        IsGreatest (N.zeroErrorLengths A l) ⌊T * l⌋₊) ∧
      -- In particular the length is 256 at width seven and 951 at width 26.
      (∀ (A : Type) [Finite A] [Nontrivial A], IsGreatest (N.zeroErrorLengths A 7) 256) ∧
      (∀ (A : Type) [Finite A] [Nontrivial A], IsGreatest (N.zeroErrorLengths A 26) 951) := by
  have hc : Nat.card Bool = 2 := by simp
  refine ⟨TwoPair.graph, TwoPair.card_vertex, TwoPair.card_edge, hc, hc,
    Function.bijective_id, TwoPair.target_eq, ?_,
    fun A _ _ _ hl hu => TwoPair.width_floor_extended A hl hu,
    TwoPair.width_seven, TwoPair.width_twenty_six⟩
  exact ⟨TwoPair.target_irrational, fun _ _ _ _ _ C => TwoPair.success_bound C,
      fun A _ _ => ⟨TwoPair.exact_capacity A, TwoPair.reliable_capacity A,
        TwoPair.fixed_capacity A⟩,
      TwoPair.linear_capacity, TwoPair.capacity, fun _ h => TwoPair.integer_codes h,
      fun _ _ _ _ _ C => TwoPair.nonattainment C⟩

end NetworkCoding
