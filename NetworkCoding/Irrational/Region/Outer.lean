module

public import NetworkCoding.Irrational.Region.Rectangle
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair.Region

open Finset Network Node
open scoped Classical

open Filter Topology
open GroupNetwork (c)

/-- The six supporting half-planes, in source order false, true. -/
def polygon : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 37 ∧ p.2 ≤ 37 ∧
    p.1 + p.2 ≤ 73+c/2 ∧ 2*p.1 + p.2 ≤ 110}

def exact (A : Type) : Set (ℝ × ℝ) :=
  {p | ∃ B : Block A, Exact B.code B.z ∧ B.rate = p}

def linear (K : Type) [Field K] : Set (ℝ × ℝ) :=
  {p | ∃ B : Block K, B.z = 0 ∧ VectorLinear B.code ∧ Exact B.code B.z ∧ B.rate = p}

/-- Both rates converge and the joint error tends to zero. -/
def reliable (A : Type) [Finite A] : Set (ℝ × ℝ) :=
  {p | ∃ B : ℕ → Block A, Tendsto (fun i => (B i).prob) atTop (𝓝 1) ∧
    Tendsto (fun i => (B i).rate) atTop (𝓝 p)}

theorem closure_exact_le (A : Type) [Finite A] [Nontrivial A] :
    closure (exact A) ⊆ reliable A := by
  intro p hp
  obtain ⟨r,hr,ht⟩ := mem_closure_iff_seq_limit.mp hp
  change ∀ i, ∃ B : Block A, Exact B.code B.z ∧ B.rate = r i at hr
  choose B hb he using hr
  refine ⟨B,?_,?_⟩
  · simp only [fun i => (B i).prob_one (hb i)]
    exact tendsto_const_nhds
  · simpa only [he] using ht

private theorem limit_le {a r b : ℝ} (ha : 1 < a) {P R L : ℕ → ℝ}
    (hp : Tendsto P atTop (𝓝 1)) (hr : Tendsto R atTop (𝓝 r))
    (hl : ∀ i, 1 ≤ L i) (h : ∀ i, P i ≤ a ^ ((b-R i)*L i)) : r ≤ b := by
  by_contra! e
  obtain ⟨t,ht,ht'⟩ := exists_between e
  have he := Real.rpow_lt_one_of_one_lt_of_neg ha (sub_neg.mpr ht)
  obtain ⟨i,hi,hj⟩ := ((hp.eventually_const_lt he).and (hr.eventually_const_lt ht')).exists
  apply hi.not_ge
  refine (h i).trans (Real.rpow_le_rpow_of_exponent_le ha.le ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr (ht.trans hj).le) (sub_nonneg.mpr (hl i))]

theorem reliable_le (A : Type) [Finite A] [Nontrivial A] : reliable A ⊆ polygon := by
  rintro p ⟨B,hp,hr⟩
  have ha : 1 < (Nat.card A : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hl (i : ℕ) : 1 ≤ ((B i).l : ℝ) := by exact_mod_cast (B i).code.positive
  have h0 (i : ℕ) : ((B i).l : ℝ) ≠ 0 := by linarith [hl i]
  have hs : Tendsto (fun i => (B i).prob ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using hp.pow 2
  refine ⟨ge_of_tendsto hr.fst_nhds (.of_forall fun i => by simp only [Block.rate]; positivity),
    ge_of_tendsto hr.snd_nhds (.of_forall fun i => by simp only [Block.rate]; positivity),
    limit_le ha hp hr.fst_nhds hl ?_,limit_le ha hp hr.snd_nhds hl ?_,
    limit_le ha hp (hr.fst_nhds.add hr.snd_nhds) hl ?_,
    limit_le ha hs ((hr.fst_nhds.const_mul 2).add hr.snd_nhds) hl ?_⟩
  · intro i
    refine (B i).finite_bounds.1.trans_eq ?_
    congr 1
    simp only [Block.rate,sub_mul,div_mul_cancel₀ _ (h0 i)]
  · intro i
    refine (B i).finite_bounds.2.1.trans_eq ?_
    congr 1
    simp only [Block.rate,sub_mul,div_mul_cancel₀ _ (h0 i)]
  · intro i
    refine (B i).finite_bounds.2.2.1.trans_eq ?_
    congr 1
    simp only [Block.rate]
    field_simp [h0 i]
    ring
  · intro i
    refine (B i).finite_bounds.2.2.2.trans_eq ?_
    congr 1
    simp only [Block.rate]
    field_simp [h0 i]
    ring

end NetworkCoding.TwoPair.Region
