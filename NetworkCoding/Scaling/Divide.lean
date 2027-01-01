module

public import NetworkCoding.Scaling.Multiply

/-!
# Dividing capacity by splitting terminals

Each old terminal becomes an interior vertex. Each new terminal has one
lane per old vertex, enough to carry a message by the sink indegree bound.
The source and sink parts are matched by the same index.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Scaling

open Network

/-- A wire leaving a source depends only on that source's word. -/
theorem Wiring.Valid.source_eq {W : Wiring} {A : Type} {k l : ℕ}
    {f : (W.S → Word A k) → W.E → Word A l} (h : W.Valid f)
    (e : W.E) (i : W.S) (hi : W.src i = W.tail e) (x y : W.S → Word A k)
    (a : x i = y i) : f x e = f y e := by
  apply h.send
  · intro j hj
    rwa [W.src.injective (hj.trans hi.symm)]
  · exact fun d hd ↦ (W.first i d (hd.trans hi.symm)).elim

local instance finiteSum (X Y : Type) [Finite X] [Finite Y] : Finite (X ⊕ Y) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact Finite.of_fintype _

variable (N : Network) (m : ℕ)

abbrev Inputs := N.Source × Fin m
abbrev Outputs := N.Sink × Fin m

/-- Core wires, input lanes and output lanes. -/
abbrev Channels := N.Edge ⊕ (Inputs N m × N.Vertex) ⊕ (Outputs N m × N.Vertex)

/-- Attach separate terminals to the old graph without altering the core. -/
def split (hm : 0 < m) : Wiring where
  V := N.Vertex ⊕ Inputs N m ⊕ Outputs N m
  E := Channels N m
  S := Inputs N m
  T := Outputs N m
  ns := ⟨Classical.arbitrary N.Source, ⟨0, hm⟩⟩
  nt := ⟨Classical.arbitrary N.Sink, ⟨0, hm⟩⟩
  tail := Sum.elim (fun e ↦ Sum.inl e.val.1) (Sum.elim
    (fun p ↦ Sum.inr (Sum.inl p.1)) (fun p ↦ Sum.inl (N.sink p.1.1)))
  head := Sum.elim (fun e ↦ Sum.inl e.val.2) (Sum.elim
    (fun p ↦ Sum.inl (N.source p.1.1)) (fun p ↦ Sum.inr (Sum.inr p.1)))
  tier := Sum.elim (fun v ↦ N.level v + 1) (Sum.elim
    (fun _ ↦ 0) (fun t ↦ N.level (N.sink t.1) + 2))
  rises := by
    rintro (e | p | p)
    · exact Nat.succ_lt_succ (N.rises e.property)
    · exact Nat.succ_pos _
    · exact Nat.lt_succ_self _
  src := ⟨fun i ↦ Sum.inr (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  dst := ⟨fun t ↦ Sum.inr (Sum.inr t), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  separate := by intro i t h; cases h
  first := by rintro i (e | p | p) <;> intro h <;> cases h
  last := by rintro t (e | p | p) <;> intro h <;> cases h
  want t := (N.demand t.1, t.2)

variable {m} {A : Type} [Finite A] [Nontrivial A] {k l : ℕ}

/-- For each part, even one copy of the original width on all the lanes suffices. -/
private theorem room (hm : 0 < m) {C : N.Code A k l} (hc : C.ZeroError) :
    Nonempty (Word A k ↪ (N.Vertex → Word A (m * l))) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite N.Vertex
  apply Function.Embedding.nonempty_of_card_le
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  simp only [Word, Nat.card_fun, Nat.card_fin, ← pow_mul]
  apply Nat.pow_le_pow_right Nat.card_pos
  exact (C.length_le hc (Classical.arbitrary N.Sink)).trans
    (Nat.mul_le_mul (Nat.le_mul_of_pos_left l hm) (Finite.card_subtype_le _))

/-- Run one copy per part and forward the corresponding message at each end. -/
private theorem split_forward (hm : 0 < m) {C : N.Code A k l} (hc : C.ZeroError) :
    ∃ D : (split N m hm).network.Code A k (m * l), D.ZeroError := by
  obtain ⟨pack⟩ := room N hm hc
  let part (x : Inputs N m → Word A k) (j : Fin m) : N.Input A k := fun i ↦ x (i, j)
  let f (x : Inputs N m → Word A k) : Channels N m → Word A (m * l) :=
    Sum.elim (fun e ↦ (blocks A m l).symm (fun j ↦ C.signals (part x j) e))
      (Sum.elim (fun p ↦ pack (x p.1) p.2)
        (fun p ↦ pack (x (N.demand p.1.1, p.1.2)) p.2))
  have h := valid N hc
  apply (split N m hm).realize (Nat.mul_pos hm C.positive) (f := f)
  constructor
  · rintro (e | p | p) x y a b
    · apply congrArg (blocks A m l).symm
      funext j
      apply h.send e (part x j) (part y j)
      · intro i hi
        apply pack.injective
        exact funext fun v ↦ b (Sum.inr (Sum.inl ((i, j), v))) (congrArg Sum.inl hi)
      · exact fun d hd ↦ congrFun
          ((blocks A m l).symm.injective (b (Sum.inl d) (congrArg Sum.inl hd))) j
    · exact congrFun (congrArg pack (a p.1 rfl)) p.2
    · have hd := h.read p.1.1 (part x p.1.2) (part y p.1.2) fun d hd ↦
        congrFun ((blocks A m l).symm.injective
          (b (Sum.inl d) (congrArg Sum.inl hd))) p.1.2
      exact congrFun (congrArg pack hd) p.2
  · intro t x y b
    apply pack.injective
    exact funext fun v ↦ b (Sum.inr (Sum.inr (t, v))) rfl

/-- Group the independent inputs. Their entry signals can be computed at the
old source, and the old sink determines all its outgoing lanes. -/
private theorem split_backward (hm : 0 < m)
    {C : (split N m hm).network.Code A k l} (hc : C.ZeroError) :
    ((m * k : ℕ) : ℝ) / l ≤ N.capacity := by
  let W := split N m hm
  let parts (x : N.Input A (m * k)) (p : Inputs N m) := blocks A m k (x p.1) p.2
  let f (x : Inputs N m → Word A k) (d : Channels N m) := C.signals x (W.start d)
  have h : W.Valid f := W.extract hc
  let g : N.Input A (m * k) → N.Signals A l := fun x e ↦ f (parts x) (Sum.inl e)
  apply bound N C.positive (f := g)
  constructor
  · intro e x y a b
    apply h.send (Sum.inl e) (parts x) (parts y)
    · intro i hi
      contradiction
    · rintro (d | p | p) hd
      · exact b d (Sum.inl.inj hd)
      · apply h.source_eq _ p.1 rfl
        exact congrFun (congrArg (blocks A m k) (a p.1.1 (Sum.inl.inj hd))) p.1.2
      · contradiction
  · intro t x y b
    apply (blocks A m k).injective
    funext j
    apply h.read (t, j) (parts x) (parts y)
    rintro (e | p | ⟨u, v⟩) he
    · contradiction
    · contradiction
    · have hu : u = (t, j) := Sum.inr.inj (Sum.inr.inj he)
      subst u
      apply h.send
      · intro i hi
        contradiction
      · rintro (d | p | p) hd
        · exact b d (Sum.inl.inj hd)
        · exact (N.disjoint p.1.1 t (Sum.inl.inj hd)).elim
        · contradiction

/-- Splitting each terminal into `m` matched parts divides common capacity by `m`. -/
theorem split_capacity (hm : 0 < m) :
    (split N m hm).network.capacity = N.capacity / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply le_antisymm
  · apply ((split N m hm).network.capacity_le_iff _).mpr
    intro A _ _ k l C hc
    have hb := split_backward N hm hc
    rw [Nat.cast_mul, mul_div_assoc] at hb
    exact (le_div_iff₀' hm').mpr hb
  · apply (div_le_iff₀' hm').mpr
    apply (N.capacity_le_iff _).mpr
    intro A _ _ k l C hc
    obtain ⟨D, hd⟩ := split_forward N hm hc
    have hb := Code.rate_le_capacity hd
    rw [Code.rate, Nat.cast_mul, div_mul_eq_div_div_swap] at hb
    exact (div_le_iff₀' hm').mp hb

end NetworkCoding.Scaling
