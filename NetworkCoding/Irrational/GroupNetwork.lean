module

public import NetworkCoding.Irrational.GroupNetwork.Rates
public import NetworkCoding.Irrational.GroupNetwork.Storage

/-!
# An irrational capacity on a finite group network

We adapt Chen’s chain comparison and anadim’s successful-set argument.

`group_network_capacity` gives the finite-block success bound, the
alphabet-independent integer construction and the capacity conclusions.
Here `c = (√5 - 1) / 4` and `target = 1 / (27 - c)`.

## Reading the proof

* The two columns of `rule` in the `Graph` module
  specify the side set and demand of each request. The graph uses one
  ordinary link from the encoder to the hub.
* `success_fiber_cell` and `success_count` reduce arbitrary local codes to
  cells. `System.Based.entropy_bound` is the distributional inequality.
  Its path comparisons are `System.Interval.forward` and
  `System.Interval.backward`. The two-site exceptions are
  `System.Based.boundaryP` and `System.Based.boundaryM`.
* `Layout.model_rules` verifies every request for the string construction.
  `Layout.compile` sends the residuals. `matrices_of_test` extracts common
  integer rows by quotienting by the locally available rows.
  `evaluate_ring` identifies their action with entrywise reduction.
* `code_at` and `ratio_limit` give the finite family and its limit.
  `gap` rules out larger limiting rates even with vanishing joint error.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

variable {A : Type} [Finite A] [Nontrivial A] {k l : ℕ}

/-- The converse allows arbitrary nonlinear local maps on a finite alphabet. -/
theorem success_bound (C : graph.Code A k l) :
    C.successFraction ≤ (Nat.card A : ℝ) ^ ((l : ℝ) - (27 - c) * k) :=
  successFraction_le_of_storage C (storage A k)

/-- Every finite exact block has strictly smaller rate. -/
theorem nonattainment (C : graph.Code A k l) (h : C.ZeroError) : C.rate < target :=
  exact_lt C (storage A k) h

/-- Restrict the common rate API to positive message length. Code widths
are already positive by definition. -/
abbrev exactRates (A : Type) : Set ℝ := Common.exactRates graph A

theorem exact_capacity (A : Type) [Finite A] [Nontrivial A] :
    sSup (exactRates A) = target := by
  have lower (r : ℝ) (hr : r < target) : ∃ t ∈ exactRates A, r < t := by
    obtain ⟨k,l,hk,C,h,h'⟩ := approach A hr
    exact ⟨_,⟨k,l,hk,C,h,rfl⟩,h'⟩
  obtain ⟨_,ht,_⟩ := lower _ (sub_one_lt target)
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_,ht⟩ _ lower
  rintro _ ⟨_,_,_,C,h,rfl⟩
  exact (nonattainment C h).le

theorem fixed_capacity (A : Type) [Finite A] [Nontrivial A] :
    graph.fixedCapacity A = target := fixed_eq (storage A)

theorem reliable_capacity (A : Type) [Finite A] [Nontrivial A] :
    sSup (reliable A) = target := reliable_eq (storage A)

theorem linear_capacity (K : Type) [Field K] [Finite K] :
    sSup (linearRates K) = target := linear_eq (storage K)

/-- Taking the supremum over the alphabet as well gives the same value. -/
theorem capacity : graph.capacity = target := by
  apply le_antisymm
  · exact (graph.capacity_le_iff _).mpr fun _ _ _ _ _ C h => (nonattainment C h).le
  · exact (fixed_capacity Bool).symm.le.trans (graph.fixedCapacity_le_capacity Bool)

/-- The group network theorem. The matrices are chosen before the modulus
or field. All success probabilities refer to joint decoding. -/
theorem group_network_capacity :
    Nat.card graph.Vertex = 99 ∧ Nat.card graph.Edge = 259 ∧
    (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : graph.Code A k l),
      C.successFraction ≤ (Nat.card A : ℝ) ^ ((l : ℝ) - (27 - c) * k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ target - ε < (k : ℝ) / l ∧
      ∃ D : Matrices k l, (∀ a : ℕ, 2 ≤ a → (D.code (ZMod a)).ZeroError) ∧
        ∀ (K : Type) [Field K] [Finite K], (D.code K).ZeroError ∧ VectorLinear (D.code K)) ∧
    (∀ (A : Type) [Finite A] [Nontrivial A],
      sSup (exactRates A) = target ∧ sSup (reliable A) = target ∧
      ∀ k l : ℕ, ∀ C : graph.Code A k l, C.ZeroError → C.rate < target) ∧
    (∀ (K : Type) [Field K] [Finite K], sSup (linearRates K) = target) ∧
    Irrational target :=
  ⟨card_vertex, card_edge, fun _ _ _ _ _ C => success_bound C,
    fun _ h => integer_codes h,
    fun A _ _ => ⟨exact_capacity A, reliable_capacity A, fun _ _ C => nonattainment C⟩,
    linear_capacity, target_irrational⟩

end NetworkCoding.GroupNetwork
