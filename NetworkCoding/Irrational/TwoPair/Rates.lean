module

public import NetworkCoding.Irrational.TwoPair.Converse
public import NetworkCoding.Irrational.TwoPair.Packing

/-!
# The limiting common rate

Four copies of a storage block balance the source lengths. Their rates tend to
the upper bound, which also bounds every sequence with joint success tending to one.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

open Network Filter Topology
open GroupNetwork (size total size_pos layout_exists cutoff_limit)

/-- The two-unicast network’s common rate (583 + √5)/16. -/
def target : ℝ := (583 + Real.sqrt 5)/16

theorem target_eq : target = 73/2 + c/4 := by unfold target c; ring

theorem target_irrational : Irrational target := by
  have h := (GroupNetwork.target_irrational)
  intro hr
  obtain ⟨q,hq⟩ := hr
  apply h
  refine ⟨1 / (27 - 4 * (q - 73/2)),?_⟩
  push_cast
  rw [hq,target_eq,GroupNetwork.target]
  ring_nf

/-- The four copies use b+t positions of each exceptional mode. -/
theorem four_copies {t b : ℕ} (h : Store t b) (ht : 0 < t) (hb : t ≤ 2*b) (hu : b ≤ t) :
    Achieves (147*t-b) (4*t) := by
  have g : Store (4*t) (4*b) := by
    rw [show 4*t = t+t+(t+t) by omega, show 4*b = b+b+(b+b) by omega]
    exact (h.add h).add (h.add h)
  apply g.build (by omega) (b+t) (b+t) <;> omega

theorem code_at (d : ℕ) : Achieves (146*size d + total true d) (4*size d) := by
  obtain ⟨D,e⟩ := layout_exists d
  have h := Store.strings D
  rw [e] at h
  have he : 2 * total true d ≤ size d := by unfold size; omega
  rw [show 146*size d + total true d = 147*size d - (size d - total true d) by omega]
  exact four_copies h (size_pos d) (by omega) (by omega)

def ratio (d : ℕ) := ((146*size d + total true d : ℕ) : ℝ) / (4*size d : ℕ)

theorem ratio_limit : Tendsto ratio atTop (𝓝 target) := by
  rw [target_eq]
  refine ((cutoff_limit.div_const 4).const_add (73/2)).congr' (Eventually.of_forall fun d => ?_)
  have hs : (size d : ℝ) ≠ 0 := by exact_mod_cast (size_pos d).ne'
  unfold ratio
  push_cast
  field_simp
  ring

theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ k l : ℕ, 0 < k ∧ target - ε < (k : ℝ) / l ∧ Achieves k l := by
  obtain ⟨d,hd⟩ := (ratio_limit.eventually (lt_mem_nhds (sub_lt_self target hε))).exists
  exact ⟨_,_,by have := size_pos d; exact Nat.add_pos_left (Nat.mul_pos (by decide) this) _,hd,code_at d⟩

theorem integer_codes {ε : ℝ} (hε : 0 < ε) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ target - ε < (k : ℝ) / l ∧
      ∃ D : Matrices k l, (∀ a : ℕ, 2 ≤ a → (D.code (ZMod a)).ZeroError) ∧
        ∀ (K : Type) [Field K] [Finite K], (D.code K).ZeroError ∧ VectorLinear (D.code K) := by
  obtain ⟨k,l,hk,hr,D,hD⟩ := approximate hε
  exact ⟨k,l,hk,D.positive,hr,D,fun a _ => hD _,fun K _ _ => ⟨hD K,D.linear K⟩⟩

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
theorem gap (C : graph.Code A k l)
    {r : ℝ} (hr : target < r) (h : r ≤ C.rate) :
    C.successFraction ≤ (Nat.card A : ℝ) ^ (2 * (target - r)) := by
  have ha : (1 : ℝ) < Nat.card A := by exact_mod_cast Finite.one_lt_card
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast C.positive
  have h' := (le_div_iff₀ (show (0 : ℝ) < l by linarith)).mp h
  refine (success_bound C).trans (Real.rpow_le_rpow_of_exponent_le ha.le ?_)
  have e : 73 + c/2 = 2*target := by rw [target_eq]; ring
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)]

theorem gap_lt_one (A : Type) [Finite A] [Nontrivial A] {r : ℝ} (hr : target < r) :
    (Nat.card A : ℝ) ^ (2 * (target - r)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast Finite.one_lt_card)
    (by linarith)

theorem exact_lt (C : graph.Code A k l)
    (hz : C.ZeroError) : C.rate < target := by
  refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (no_rate_eq C)
  have h' := (gap C h le_rfl).trans_lt (gap_lt_one A h)
  rw [C.successFraction_eq_one_iff.mpr hz] at h'
  exact lt_irrefl _ h'

abbrev reliable (A : Type) [Finite A] : Set ℝ := Common.reliable graph A

abbrev linearRates (K : Type) [Field K] : Set ℝ := Common.linearRates graph K

theorem reliable_le {r : ℝ} (hr : r ∈ reliable A) :
    r ≤ target := by
  obtain ⟨k,l,_,C,hs,h⟩ := hr
  by_contra! hc
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  obtain ⟨n,hn,hn'⟩ := ((hs.eventually_const_lt (gap_lt_one A hb)).and
    (h.eventually_const_lt hb')).exists
  exact (gap (C n) hb hn'.le).not_gt hn

private theorem sup_eq {S : Set ℝ} (upper : ∀ r ∈ S, r ≤ target)
    (lower : ∀ r < target, ∃ s ∈ S, r < s) : sSup S = target := by
  obtain ⟨_,hs,_⟩ := lower _ (sub_one_lt target)
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_,hs⟩ upper lower

theorem fixed_eq : graph.fixedCapacity A = target := by
  apply sup_eq
  · rintro _ ⟨k,l,C,h,rfl⟩
    exact (exact_lt C h).le
  · intro r hr
    obtain ⟨k,l,_,C,h,h'⟩ := approach A hr
    exact ⟨_,⟨k,l,C,h,rfl⟩,h'⟩

theorem reliable_eq : sSup (reliable A) = target := by
  apply sup_eq (fun _ => reliable_le)
  intro r hr
  obtain ⟨k,l,hk,C,h,h'⟩ := approach A hr
  refine ⟨_,⟨fun _ => k,fun _ => l,fun _ => hk,fun _ => C,?_,tendsto_const_nhds⟩,h'⟩
  simpa only [C.successFraction_eq_one_iff.mpr h] using
    (tendsto_const_nhds (x := C.successFraction) (f := (atTop : Filter ℕ)))

theorem linear_eq {K : Type} [Field K] [Finite K] :
    sSup (linearRates K) = target := by
  apply sup_eq
  · rintro _ ⟨k,l,_,C,_,h,rfl⟩
    exact (exact_lt C h).le
  · intro r hr
    obtain ⟨k,l,hk,h,D,hD⟩ := approximate (sub_pos.mpr hr)
    rw [sub_sub_cancel] at h
    exact ⟨_,⟨k,l,hk,D.code K,D.linear K,hD K,rfl⟩,h⟩



end NetworkCoding.TwoPair
