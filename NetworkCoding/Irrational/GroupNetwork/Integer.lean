module

public import NetworkCoding.Common
public import NetworkCoding.Irrational.GroupNetwork.Graph
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Integer local maps by a universal variation test

Test formal signals in a free abelian group. For each output, quotient by the
span of its local inputs. If the output vanishes there, it has an integer
expression in those inputs. The resulting matrices work simultaneously in
all additive abelian groups, even with torsion.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Network

variable {k l : ℕ}

abbrev Ports (k l : ℕ) (v : graph.Vertex) := Common.Ports graph k l v

abbrev Observations (l : ℕ) (r : graph.Sink) := Common.Observations graph l r

abbrev ports {A : Type} {v : graph.Vertex} (p : graph.View A k l v) : Ports k l v → A :=
  Common.ports p

abbrev observations {A : Type} {r : graph.Sink}
    (p : graph.Incoming (graph.sink r) → Word A l) (i : Observations l r) : A :=
  Common.observations p i

abbrev Matrices (k l : ℕ) := Common.Matrices graph k l

abbrev Matrices.mk (positive : 0 < l)
    (enc : (e : graph.Edge) → Fin l → Ports k l e.val.1 → ℤ)
    (dec : (r : graph.Sink) → Fin k → Observations l r → ℤ) : Matrices k l :=
  ⟨positive, enc, dec⟩

abbrev Matrices.positive (D : Matrices k l) := Common.Matrices.positive D
abbrev Matrices.enc (D : Matrices k l) := Common.Matrices.enc D
abbrev Matrices.dec (D : Matrices k l) := Common.Matrices.dec D

variable {A : Type} [AddCommGroup A]

abbrev evaluate {ι : Type} [Finite ι] (z : ι → ℤ) (p : ι → A) : A :=
  Common.evaluate z p

theorem evaluate_ring {ι R : Type} [Finite ι] [Ring R] (z : ι → ℤ) (p : ι → R) :
    evaluate z p = let _ := Fintype.ofFinite ι
                   ∑ i, (z i : R) * p i :=
  Common.evaluate_ring z p

abbrev Matrices.code (D : Matrices k l) (A : Type) [AddCommGroup A] : graph.Code A k l :=
  Common.Matrices.code D A

abbrev VectorLinear {K : Type} [Field K] (C : graph.Code K k l) : Prop :=
  Common.VectorLinear C

theorem Matrices.linear (D : Matrices k l) (K : Type) [Field K] :
    VectorLinear (D.code K) :=
  Common.Matrices.linear D K

/-- Integer factorization, using the quotient by the input rows themselves. -/
theorem row_exists {ι M : Type} [Finite ι] [AddCommGroup M] (v : ι → M) (x : M)
    (h : ∀ (G : Type) [AddCommGroup G] (f : M →+ G), (∀ i, f (v i) = 0) → f x = 0) :
    ∃ z : ι → ℤ, evaluate z v = x := by
  let _ := Fintype.ofFinite ι
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mp
  let S := Submodule.span ℤ (Set.range v)
  change x ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply h (M ⧸ S) S.mkQ.toAddMonoidHom
  intro i
  exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_range_self i))

abbrev Row (k : ℕ) := Label × Fin k → ℤ

def basisInput (k : ℕ) : graph.Input (Row k) k :=
  fun i j => Pi.single (i, j) 1

/-- The signal row on every link and the message row at every receiver
must vanish when the rows available there vanish. -/
def LocalTest (s : graph.Signals (Row k) l) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (f : Row k →+ G),
    (∀ e : graph.Edge, (∀ i, f (ports (view (basisInput k) s e.val.1) i) = 0) →
      ∀ j, f (s e j) = 0) ∧
    (∀ r : graph.Sink, (∀ i, f (observations (incoming s (graph.sink r)) i) = 0) →
      ∀ j, f (basisInput k (graph.demand r) j) = 0)

private theorem eval_map {M ι : Type} [AddCommGroup M] [Finite ι] (f : M →+ A)
    (z : ι → ℤ) (x : ι → M) (y : ι → A) (h : ∀ i, f (x i) = y i) :
    f (evaluate z x) = evaluate z y := by
  unfold evaluate Common.evaluate
  simp only [map_sum, map_zsmul, h]

/-- One choice of matrices serves all alphabets. In particular this includes
every residue ring and the additive group of every finite field. -/
theorem matrices_of_test (hl : 0 < l) (s : graph.Signals (Row k) l) (h : LocalTest s) :
    ∃ D : Matrices k l, ∀ (G : Type) [AddCommGroup G], (D.code G).ZeroError := by
  have he (e : graph.Edge) (j : Fin l) :=
    row_exists (ports (view (basisInput k) s e.val.1)) (s e j)
      fun G _ f hz => (h G f).1 e hz j
  have hd (r : graph.Sink) (j : Fin k) :=
    row_exists (observations (incoming s (graph.sink r))) (basisInput k (graph.demand r) j)
      fun G _ f hz => (h G f).2 r hz j
  choose enc henc using he
  choose dec hdec using hd
  let D : Matrices k l := ⟨hl, enc, dec⟩
  refine ⟨D, ?_⟩
  intro G _ x r
  let f : Row k →+ G :=
    (Fintype.linearCombination ℤ (fun i : Label × Fin k => x i.1 i.2)).toAddMonoidHom
  have hx (i : Label) (j : Fin k) : f (basisInput k i j) = x i j := by
    simp [f, basisInput, Fintype.linearCombination_apply_single]
  let t : graph.Signals G l := fun e j => f (s e j)
  have ht : t = (D.code G).signals x := by
    apply Encoder.eq_signals
    intro e
    funext j
    change f (s e j) = evaluate (enc e j) (ports (view x t e.val.1))
    rw [← henc e j]
    apply eval_map
    rintro (i|i)
    · exact hx _ _
    · rfl
  funext j
  change evaluate (dec r j) (observations (incoming ((D.code G).signals x) (graph.sink r))) =
    x (graph.demand r) j
  rw [← ht, ← hx (graph.demand r) j, ← hdec r j]
  exact (eval_map f _ _ _ fun _ => rfl).symm

end NetworkCoding.GroupNetwork
