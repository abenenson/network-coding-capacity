module

public import NetworkCoding.Scaling.Wiring

/-!
# Integer multiplication of network capacity

Replace every edge by a family of internally disjoint two-hop paths. A code
on the resulting network gives one wider code on the original network.
Conversely each lane can run an independent copy of an original code.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Scaling

open Network

/-- A block of length `n * k` holds `n` independent words of length `k`. -/
def blocks (A : Type) [Finite A] (n k : ℕ) :
    Word A (n * k) ≃ (Fin n → Word A k) :=
  Classical.choice (Finite.card_eq.mp (by
    simp only [Word, Nat.card_fun, Nat.card_fin, ← pow_mul, Nat.mul_comm]))

variable (N : Network) (n : ℕ)

/-- One relay for each choice of edge and lane. -/
def parallel : Wiring where
  V := N.Vertex
  E := N.Edge × Fin n
  S := N.Source
  T := N.Sink
  tail p := p.1.val.1
  head p := p.1.val.2
  tier := N.level
  rises p := N.rises p.1.property
  src := N.source
  dst := N.sink
  separate := N.disjoint
  first i p := (original N).first i p.1
  last t p := (original N).last t p.1
  want := N.demand

/-- Replacing each edge by `n` lanes multiplies the common capacity by `n`. -/
theorem parallel_capacity (hn : 0 < n) :
    (parallel N n).network.capacity = n * N.capacity := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_antisymm
  · apply ((parallel N n).network.capacity_le_iff _).mpr
    intro A _ _ k l C hc
    let f (x : N.Input A k) (e : N.Edge) (j : Fin n) :=
      C.signals x ((parallel N n).start (e, j))
    have h : (parallel N n).Valid (fun x p ↦ f x p.1 p.2) :=
      (parallel N n).extract hc
    let g : N.Input A k → N.Signals A (n * l) :=
      fun x e ↦ (blocks A n l).symm (f x e)
    have hg : (original N).Valid g := by
      constructor
      · intro e x y a b
        apply congrArg (blocks A n l).symm
        funext j
        exact h.send (e, j) x y a fun d hd ↦
          congrFun ((blocks A n l).symm.injective (b d.1 hd)) d.2
      · intro t x y b
        exact h.read t x y fun d hd ↦
          congrFun ((blocks A n l).symm.injective (b d.1 hd)) d.2
    have hb := bound N (Nat.mul_pos hn C.positive) hg
    rw [Nat.cast_mul, div_mul_eq_div_div_swap] at hb
    exact (div_le_iff₀' hn').mp hb
  · apply (le_div_iff₀' hn').mp
    apply (N.capacity_le_iff _).mpr
    intro A _ _ k l C hc
    let part (x : N.Input A (n * k)) (j : Fin n) : N.Input A k :=
      fun i ↦ blocks A n k (x i) j
    let f (x : N.Input A (n * k)) (p : N.Edge × Fin n) :=
      C.signals (part x p.2) p.1
    have h := valid N hc
    have hf : (parallel N n).Valid f := by
      constructor
      · rintro ⟨e, j⟩ x y a b
        apply h.send e (part x j) (part y j)
        · exact fun i hi ↦ congrFun (congrArg (blocks A n k) (a i hi)) j
        · exact fun d hd ↦ b (d, j) hd
      · intro t x y b
        apply (blocks A n k).injective
        funext j
        exact h.read t (part x j) (part y j) fun d hd ↦ b (d, j) hd
    obtain ⟨D, hd⟩ := (parallel N n).realize C.positive hf
    have hb := Code.rate_le_capacity hd
    rw [Code.rate, Nat.cast_mul, mul_div_assoc] at hb
    exact (le_div_iff₀' hn').mpr hb

end NetworkCoding.Scaling
