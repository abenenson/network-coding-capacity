module

public import NetworkCoding.Irrational.GroupNetwork.Attainment
public import NetworkCoding.Capacity

/-! # Fixed alphabets, field-linear codes and reliable sequences -/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Network Filter Topology

variable {A : Type} [Finite A] [Nontrivial A] {k l : ℕ}

omit [Finite A] [Nontrivial A] in
theorem no_rate_eq (C : graph.Code A k l) : C.rate ≠ target := by
  intro h
  apply target_irrational
  exact ⟨(k : ℚ) / l, by simpa [Code.rate] using h⟩

theorem approach (A : Type) [Finite A] [Nontrivial A] {r : ℝ} (hr : r < target) :
    ∃ k l : ℕ, 0 < k ∧ ∃ C : graph.Code A k l, C.ZeroError ∧ r < C.rate := by
  obtain ⟨k,l,hk,h,D,hD⟩ := approximate (sub_pos.mpr hr)
  let _ : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let _ := Fintype.ofFinite A
  let e : ZMod (Nat.card A) ≃ A :=
    Fintype.equivOfCardEq (by rw [ZMod.card,Nat.card_eq_fintype_card])
  rw [sub_sub_cancel] at h
  exact ⟨k,l,hk,_,(hD _).relabel e,h⟩

/-- A uniform gap above the limiting rate forces a uniform gap below full success. -/
theorem gap (C : graph.Code A k l) (bound : StorageBound A k)
    {r : ℝ} (hr : target < r) (h : r ≤ C.rate) :
    C.successFraction ≤ (Nat.card A : ℝ) ^ (1 - (27 - c) * r) := by
  have ha : (1 : ℝ) < Nat.card A := by exact_mod_cast Finite.one_lt_card
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast C.positive
  have h' := (le_div_iff₀ (show (0 : ℝ) < l by linarith)).mp h
  have hr' := (div_lt_iff₀' cost_pos).mp hr
  refine (successFraction_le_of_storage C bound).trans
    (Real.rpow_le_rpow_of_exponent_le ha.le ?_)
  nlinarith [mul_le_mul_of_nonneg_left h' cost_pos.le,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr'.le)]

theorem gap_lt_one (A : Type) [Finite A] [Nontrivial A] {r : ℝ} (hr : target < r) :
    (Nat.card A : ℝ) ^ (1 - (27 - c) * r) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast Finite.one_lt_card)
    (sub_neg.mpr ((div_lt_iff₀' cost_pos).mp hr))

theorem exact_lt (C : graph.Code A k l) (bound : StorageBound A k)
    (hz : C.ZeroError) : C.rate < target := by
  refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (no_rate_eq C)
  have h' := (gap C bound h le_rfl).trans_lt (gap_lt_one A h)
  rw [C.successFraction_eq_one_iff.mpr hz] at h'
  exact lt_irrefl _ h'

abbrev reliable (A : Type) [Finite A] : Set ℝ := Common.reliable graph A

abbrev linearRates (K : Type) [Field K] : Set ℝ := Common.linearRates graph K

theorem reliable_le (bound : ∀ n, StorageBound A n) {r : ℝ} (hr : r ∈ reliable A) :
    r ≤ target := by
  obtain ⟨k,l,_,C,hs,h⟩ := hr
  by_contra! hc
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  obtain ⟨n,hn,hn'⟩ := ((hs.eventually_const_lt (gap_lt_one A hb)).and
    (h.eventually_const_lt hb')).exists
  exact (gap (C n) (bound _) hb hn'.le).not_gt hn

private theorem sup_eq {S : Set ℝ} (upper : ∀ r ∈ S, r ≤ target)
    (lower : ∀ r < target, ∃ s ∈ S, r < s) : sSup S = target := by
  obtain ⟨_,hs,_⟩ := lower _ (sub_one_lt target)
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_,hs⟩ upper lower

theorem fixed_eq (bound : ∀ n, StorageBound A n) : graph.fixedCapacity A = target := by
  apply sup_eq
  · rintro _ ⟨k,l,C,h,rfl⟩
    exact (exact_lt C (bound _) h).le
  · intro r hr
    obtain ⟨k,l,_,C,h,h'⟩ := approach A hr
    exact ⟨_,⟨k,l,C,h,rfl⟩,h'⟩

theorem reliable_eq (bound : ∀ n, StorageBound A n) : sSup (reliable A) = target := by
  apply sup_eq (fun _ => reliable_le bound)
  intro r hr
  obtain ⟨k,l,hk,C,h,h'⟩ := approach A hr
  refine ⟨_,⟨fun _ => k,fun _ => l,fun _ => hk,fun _ => C,?_,tendsto_const_nhds⟩,h'⟩
  simpa only [C.successFraction_eq_one_iff.mpr h] using
    (tendsto_const_nhds (x := C.successFraction) (f := (atTop : Filter ℕ)))

theorem linear_eq {K : Type} [Field K] [Finite K] (bound : ∀ n, StorageBound K n) :
    sSup (linearRates K) = target := by
  apply sup_eq
  · rintro _ ⟨k,l,_,C,_,h,rfl⟩
    exact (exact_lt C (bound _) h).le
  · intro r hr
    obtain ⟨k,l,hk,h,D,hD⟩ := approximate (sub_pos.mpr hr)
    rw [sub_sub_cancel] at h
    exact ⟨_,⟨k,l,hk,D.code K,D.linear K,hD K,rfl⟩,h⟩

end NetworkCoding.GroupNetwork
