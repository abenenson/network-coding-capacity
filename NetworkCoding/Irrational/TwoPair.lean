module

public import NetworkCoding.Irrational.TwoPair.Widths

/-!
# Two unicast sessions with irrational common capacity

We adapt anadim’s two-session and share constructions and Chen’s chain comparison.

* `graph` is the simple DAG. Its vertices include one calculator per distinct
  input list and one splitter per gate. Its sinks demand separate sources.
* `success_bound` is the finite-block converse. `Read.sum_d` records all
  processor preimages and `Read.sum_inv` applies `Sheet.bound` within each
  hub and receiver class. The latter removes the list factor by tensor powers.
* `Pattern.Plan.valid` checks each mode. `compile` realizes the local maps by
  integer rows. `four_copies` balances the two sources at the asymptotic rate.
* `Widths.attain` uses blocks of widths one, two and seven. The base floor
  formula holds through width 25. See `TwoPair/ExtendedWidths.lean` for the proof through 122.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (c)

variable {A : Type} [Finite A] [Nontrivial A] {k l : ℕ}

/-- The changed sides, ordinary side links and extra side links. -/
theorem side_counts :
    (Finset.univ.filter fun r => info r ≠ GroupNetwork.side r).card = 14 ∧
    (∑ r : Free, (args r.val).card) = 197 ∧
    (∑ i, (sides i).card) = 197 + 6 := by
  decide +kernel

/-- Every finite exact block has strictly smaller rate. -/
theorem nonattainment (C : graph.Code A k l) (h : C.ZeroError) : C.rate < target :=
  exact_lt C h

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
    graph.fixedCapacity A = target := fixed_eq

theorem reliable_capacity (A : Type) [Finite A] [Nontrivial A] :
    sSup (reliable A) = target := reliable_eq

theorem linear_capacity (K : Type) [Field K] [Finite K] :
    sSup (linearRates K) = target := linear_eq

/-- Taking the supremum over the alphabet as well gives the same value. -/
theorem capacity : graph.capacity = target := by
  apply le_antisymm
  · exact (graph.capacity_le_iff _).mpr fun _ _ _ _ _ C h => (nonattainment C h).le
  · exact (fixed_capacity Bool).symm.le.trans (graph.fixedCapacity_le_capacity Bool)

/-- The two-pair theorem. The matrices are chosen before the modulus
or field. All success probabilities refer to joint decoding. -/
theorem two_pair_capacity :
    Nat.card graph.Vertex = 240 ∧ Nat.card graph.Edge = 651 ∧
    (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : graph.Code A k l),
      C.successFraction ≤ (Nat.card A : ℝ) ^ ((73 + c/2) * l - 2*k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ target - ε < (k : ℝ) / l ∧
      ∃ D : Matrices k l, (∀ a : ℕ, 2 ≤ a → (D.code (ZMod a)).ZeroError) ∧
        ∀ (K : Type) [Field K] [Finite K], (D.code K).ZeroError ∧ VectorLinear (D.code K)) ∧
    (∀ (A : Type) [Finite A] [Nontrivial A],
      sSup (exactRates A) = target ∧ sSup (reliable A) = target ∧
      ∀ k l : ℕ, ∀ C : graph.Code A k l, C.ZeroError → C.rate < target) ∧
    (∀ (K : Type) [Field K] [Finite K], sSup (linearRates K) = target) ∧
    Irrational target ∧
    (∀ (A : Type) [Finite A] [Nontrivial A] (l : ℕ), 0 < l → l ≤ 25 →
      IsGreatest (lengths A l) ⌊target*l⌋₊) ∧
    (∀ (A : Type) [Finite A] [Nontrivial A], IsGreatest (lengths A 7) 256) :=
  ⟨card_vertex, card_edge, fun _ _ _ _ _ C => success_bound C,
    fun _ h => integer_codes h,
    fun A _ _ => ⟨exact_capacity A, reliable_capacity A, fun _ _ C => nonattainment C⟩,
    linear_capacity, target_irrational, fun A _ _ _ => width_floor A, width_seven⟩

end NetworkCoding.TwoPair
