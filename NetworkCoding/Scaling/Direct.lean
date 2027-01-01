module

public import NetworkCoding.Scaling.Divide
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Adding direct paths to a unicast network

Each extra path joins the source to its own sink through a fresh relay.
To recover a code without the extra paths, restrict each source independently
to a large fibre of its direct transcript. The old observations then determine
the full new observations on the restricted product of message sets.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Scaling

open Network

variable (N : Network) (m : ℕ)

open scoped Classical in
/-- Move sources to level zero so every new source-to-sink path rises. -/
def tier (v : N.Vertex) : ℕ :=
  if ∃ i, N.source i = v then 0 else N.level v + 1

/-- Add `m` direct lanes to each demand. -/
def direct : Wiring where
  V := N.Vertex
  E := N.Edge ⊕ (N.Sink × Fin m)
  fe := by
    let _ := Fintype.ofFinite N.Edge
    let _ := Fintype.ofFinite N.Sink
    exact Finite.of_fintype _
  S := N.Source
  T := N.Sink
  tail := Sum.elim (fun e ↦ e.val.1) (fun p ↦ N.source (N.demand p.1))
  head := Sum.elim (fun e ↦ e.val.2) (fun p ↦ N.sink p.1)
  tier := tier N
  rises := by
    rintro (e | p)
    · have hh : ¬∃ i, N.source i = e.val.2 := by
        rintro ⟨i, hi⟩
        exact (original N).first i e hi.symm
      change tier N e.val.1 < tier N e.val.2
      rw [tier, tier, ite_eq_right hh]
      split
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (N.rises e.property)
    · change tier N (N.source (N.demand p.1)) < tier N (N.sink p.1)
      rw [tier, tier, ite_eq_left ⟨_, rfl⟩,
        ite_eq_right (not_exists.mpr fun i ↦ N.disjoint i p.1)]
      exact Nat.succ_pos _
  src := N.source
  dst := N.sink
  separate := N.disjoint
  first := by
    rintro i (e | p)
    · exact (original N).first i e
    · exact (N.disjoint i p.1).symm
  last := by
    rintro t (e | p)
    · exact (original N).last t e
    · exact N.disjoint _ t
  want := N.demand

variable {A : Type} [Finite A] [Nontrivial A] {k l : ℕ}

/-- Split off one word per direct lane. -/
private def pieces (A : Type) [Finite A] (k l : ℕ) :
    Word A (k + m * l) ≃ Word A k × (Fin m → Word A l) :=
  Classical.choice (Finite.card_eq.mp (by
    simp only [Word, Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_add, ← pow_mul,
      Nat.mul_comm l m]))

private theorem direct_forward {C : N.Code A k l} (hc : C.ZeroError) :
    ∃ D : (direct N m).network.Code A (k + m * l) l, D.ZeroError := by
  let P := pieces m A k l
  let part (x : N.Input A (k + m * l)) : N.Input A k := fun i ↦ (P (x i)).1
  let f (x : N.Input A (k + m * l)) : (N.Edge ⊕ (N.Sink × Fin m)) → Word A l :=
    Sum.elim (C.signals (part x)) (fun p ↦ (P (x (N.demand p.1))).2 p.2)
  have h := valid N hc
  apply (direct N m).realize C.positive (f := f)
  constructor
  · rintro (e | p) x y a b
    · exact h.send e (part x) (part y)
        (fun i hi ↦ congrArg Prod.fst (congrArg P (a i hi)))
        (fun d hd ↦ b (Sum.inl d) hd)
    · exact congrFun (congrArg Prod.snd (congrArg P (a (N.demand p.1) rfl))) p.2
  · intro t x y b
    apply P.injective
    exact Prod.ext (h.read t (part x) (part y) fun d hd ↦ b (Sum.inl d) hd)
      (funext fun j ↦ b (Sum.inr (t, j)) rfl)

/-- Fixing `m * l` symbols costs at most that many message coordinates. -/
private theorem restrict_fiber (hk : m * l ≤ k) (f : Word A k → Fin m → Word A l) :
    ∃ u : Word A (k - m * l) ↪ Word A k, ∀ x y, f (u x) = f (u y) := by
  classical
  let _ := Fintype.ofFinite A
  have hc : Fintype.card (Fin m → Word A l) * Fintype.card (Word A (k - m * l)) ≤
      Fintype.card (Word A k) := by
    simp only [← Nat.card_eq_fintype_card, Word, Nat.card_fun, Nat.card_fin, ← pow_mul,
      Nat.mul_comm l m, ← pow_add, Nat.add_sub_of_le hk, le_refl]
  obtain ⟨z, hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f hc
  let s := Finset.univ.filter fun x ↦ f x = z
  obtain ⟨g⟩ : Nonempty (Word A (k - m * l) ↪ ↥s) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact hz)
  have hg (x) : f (g x).val = z := (Finset.mem_filter.mp (g x).property).2
  exact ⟨g.trans (Function.Embedding.subtype _), fun x y ↦ (hg x).trans (hg y).symm⟩

private theorem direct_backward (hb : Function.Bijective N.demand) (hk : m * l ≤ k)
    {C : (direct N m).network.Code A k l} (hc : C.ZeroError) :
    ((k - m * l : ℕ) : ℝ) / l ≤ N.capacity := by
  let W := direct N m
  let f (x : N.Input A k) (d : N.Edge ⊕ (N.Sink × Fin m)) := C.signals x (W.start d)
  have h : W.Valid f := W.extract hc
  let tr (t : N.Sink) (w : Word A k) (j : Fin m) := f (fun _ ↦ w) (Sum.inr (t, j))
  choose u hu using fun t ↦ restrict_fiber m hk (tr t)
  let B := Equiv.ofBijective N.demand hb
  let lift (x : N.Input A (k - m * l)) : N.Input A k := fun i ↦ u (B.symm i) (x i)
  have fixed (t : N.Sink) (j : Fin m) (x y : N.Input A (k - m * l)) :
      f (lift x) (Sum.inr (t, j)) = f (lift y) (Sum.inr (t, j)) := by
    have own (z : N.Input A k) :
        f z (Sum.inr (t, j)) = tr t (z (B t)) j :=
      h.source_eq _ (B t) rfl z (fun _ ↦ z (B t)) rfl
    rw [own, own]
    simp only [lift, Equiv.symm_apply_apply]
    exact congrFun (hu t _ _) j
  let g : N.Input A (k - m * l) → N.Signals A l := fun x e ↦ f (lift x) (Sum.inl e)
  apply bound N C.positive (f := g)
  constructor
  · intro e x y a b
    apply h.send (Sum.inl e) (lift x) (lift y)
    · exact fun i hi ↦ congrArg (u (B.symm i)) (a i hi)
    · rintro (d | p) hd
      · exact b d hd
      · exact fixed p.1 p.2 x y
  · intro t x y b
    apply (u (B.symm (N.demand t))).injective
    apply h.read t (lift x) (lift y)
    rintro (d | p) hd
    · exact b d hd
    · exact fixed p.1 p.2 x y

/-- For bijective demands, direct lanes add exactly their number to capacity. -/
theorem direct_capacity (hb : Function.Bijective N.demand) :
    (direct N m).network.capacity = N.capacity + m := by
  apply le_antisymm
  · apply ((direct N m).network.capacity_le_iff _).mpr
    intro A _ _ k l C hc
    have hl : (0 : ℝ) < l := by exact_mod_cast C.positive
    by_cases hk : m * l ≤ k
    · have h := direct_backward N m hb hk hc
      rw [Nat.cast_sub hk, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hl.ne'] at h
      exact sub_le_iff_le_add.mp h
    · refine le_trans ?_ (le_add_of_nonneg_left N.capacity_nonneg)
      apply (div_le_iff₀ hl).mpr
      exact_mod_cast (le_of_not_ge hk)
  · apply le_sub_iff_add_le.mp
    apply (N.capacity_le_iff _).mpr
    intro A _ _ k l C hc
    obtain ⟨D, hd⟩ := direct_forward N m hc
    have h := Code.rate_le_capacity hd
    have hl : (0 : ℝ) < l := by exact_mod_cast C.positive
    rw [Code.rate, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hl.ne'] at h
    exact le_sub_iff_add_le.mpr h

end NetworkCoding.Scaling
