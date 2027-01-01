module

public import NetworkCoding.Scaling.Direct
public import NetworkCoding.Irrational.GroupNetwork
public import NetworkCoding.Irrational.TwoPair

/-!
# Scaling common zero-error capacity

`Network.exists_capacity_ratio` gives closure under every positive rational
multiplier. Applying it to the broadcast example gives irrational capacities
in every open interval of the positive half-line. For two unicast sessions,
`TwoPair.exists_affine_capacity` preserves the number of pairs.
-/

@[expose] public section

namespace NetworkCoding.Network

open Scaling

/-- Multiply every edge first, then split the terminals. This also covers
networks of capacity zero and networks with isolated vertices. -/
theorem exists_capacity_ratio (N : Network) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∃ M : Network, M.capacity = ((n : ℝ) / m) * N.capacity := by
  refine ⟨(Scaling.split (parallel N n).network m hm).network, ?_⟩
  rw [split_capacity, parallel_capacity N n hn, div_mul_eq_mul_div]

/-- Closure under positive rational scaling, stated with a rational scalar. -/
theorem exists_capacity_rat (N : Network) (q : ℚ) (hq : 0 < q) :
    ∃ M : Network, M.capacity = q * N.capacity := by
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  obtain ⟨M, hM⟩ := N.exists_capacity_ratio q.num.toNat q.den
    (by omega) q.den_pos
  refine ⟨M, ?_⟩
  rw [hM, Rat.cast_def, ← Int.cast_natCast, Int.toNat_of_nonneg hn.le]

/-- Irrational common capacities of simple finite unit DAGs are dense
in the positive reals. -/
theorem exists_irrational_capacity_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ M : Network, a < M.capacity ∧ M.capacity < b ∧ Irrational M.capacity := by
  let N := GroupNetwork.graph
  have hi : Irrational N.capacity := by
    rw [show N.capacity = GroupNetwork.target from GroupNetwork.capacity]
    exact GroupNetwork.target_irrational
  have hp : 0 < N.capacity := lt_of_le_of_ne N.capacity_nonneg hi.ne_zero.symm
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr hab)
  have hq : 0 < q := Rat.cast_pos.mp ((div_nonneg ha hp.le).trans_lt h₁)
  obtain ⟨M, hM⟩ := N.exists_capacity_rat q hq
  refine ⟨M, ?_⟩
  rw [hM]
  exact ⟨(div_lt_iff₀ hp).mp h₁, (lt_div_iff₀ hp).mp h₂, hi.ratCast_mul hq.ne'⟩

end NetworkCoding.Network

namespace NetworkCoding.TwoPair

open Scaling

/-- Multiply the two-pair network and give each pair an equal number of
additional direct lanes. The two source and sink types are still Boolean,
and the demand is still the identity. -/
theorem exists_affine_capacity (n m : ℕ) (hn : 0 < n) :
    ∃ M : Network, Nat.card M.Source = 2 ∧ Nat.card M.Sink = 2 ∧
      Function.Bijective M.demand ∧ M.capacity = n * graph.capacity + m := by
  let N := (parallel graph n).network
  have hb : Function.Bijective N.demand := Function.bijective_id
  have hc : Nat.card Bool = 2 := by simp
  refine ⟨(direct N m).network, hc, hc, hb, ?_⟩
  rw [direct_capacity N m hb, show N.capacity = n * graph.capacity from
    parallel_capacity graph n hn]

end NetworkCoding.TwoPair
