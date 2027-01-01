module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Existence of finite networks with irrational capacity

A network fixes its graph and demands before any block lengths or alphabets
are chosen. Each edge transmits one word. A code succeeds if every sink
recovers its requested word. The two questions ask for a broadcast network
and a network with two unicast pairs.

The guarded statements at the end are the two proof obligations.
-/

@[expose] public section

/-! ## Words, networks and codes -/

namespace NetworkCoding

/-- A block of symbols in coordinate order, including the unique empty block. -/
abbrev Word (A : Type) (n : ℕ) := Fin n → A

/-- A simple acyclic network. Several sinks can ask for the same source.
The adjacency relation rules out parallel links and strict levels exclude loops. -/
structure Network where
  Vertex : Type
  Source : Type
  Sink : Type
  [finiteVertex : Finite Vertex]
  [finiteSource : Finite Source]
  [finiteSink : Finite Sink]
  [hasSource : Nonempty Source]
  [hasSink : Nonempty Sink]
  link : Vertex → Vertex → Prop
  level : Vertex → ℕ
  rises : ∀ {u v}, link u v → level u < level v
  source : Source ↪ Vertex
  sink : Sink ↪ Vertex
  disjoint : ∀ i t, source i ≠ sink t
  noIncoming : ∀ i u, ¬link u (source i)
  noOutgoing : ∀ t v, ¬link (sink t) v
  demand : Sink → Source

namespace Network

attribute [instance] finiteVertex finiteSource finiteSink hasSource hasSink

variable (N : Network)

/-- An edge is uniquely specified by its endpoints. -/
abbrev Edge := {p : N.Vertex × N.Vertex // N.link p.1 p.2}

/-- Incoming links indexed by their tails. -/
abbrev Incoming (v : N.Vertex) := {u // N.link u v}

/-- Source indices present at a vertex, at most one by injectivity. -/
abbrev AtSource (v : N.Vertex) := {i // N.source i = v}

/-- All input tuples are allowed, with one independent word per source. -/
abbrev Input (A : Type) (k : ℕ) := N.Source → Word A k

/-- One word per edge for a fixed input. -/
abbrev Signals (A : Type) (l : ℕ) := N.Edge → Word A l

/-- The complete argument of a local encoder at a vertex. -/
abbrev View (A : Type) (k l : ℕ) (v : N.Vertex) :=
  (N.AtSource v → Word A k) × (N.Incoming v → Word A l)

/-- Deterministic local functions, one per edge. -/
abbrev Encoder (A : Type) (k l : ℕ) :=
  (e : N.Edge) → N.View A k l e.1.1 → Word A l

variable {N} {A : Type} {k l : ℕ}

/-- Read the incoming words at a vertex. This is all a sink sees. -/
def incoming (s : N.Signals A l) (v : N.Vertex) (u : N.Incoming v) : Word A l :=
  s ⟨(u.1, v), u.2⟩

namespace Encoder

variable (E : N.Encoder A k l) (x : N.Input A k)

/-- Evaluate a link by recursion on the level of its tail. -/
noncomputable def signals (e : N.Edge) : Word A l :=
  E e (fun i ↦ x i.1, fun u ↦ signals ⟨(u.1, e.1.1), u.2⟩)
termination_by N.level e.1.1
decreasing_by exact N.rises u.2

end Encoder

end Network

end NetworkCoding

noncomputable section

namespace NetworkCoding.Network

/-- A deterministic block code. Alphabet restrictions enter at the counting and
capacity theorems so that operational equations can be used at arbitrary types. -/
structure Code (N : Network) (A : Type) (k l : ℕ) where
  positive : 0 < l
  encode : N.Encoder A k l
  decode : (t : N.Sink) → (N.Incoming (N.sink t) → Word A l) → Word A k

variable {N : Network} {A : Type} {k l : ℕ}

namespace Code

variable (C : N.Code A k l)

/-- All edge words produced by the code. -/
abbrev signals := Encoder.signals C.encode

/-- The observed tuple of a single receiver. -/
def observe (t : N.Sink) (x : N.Input A k) := incoming (C.signals x) (N.sink t)

/-- Inputs for which every sink recovers its requested word simultaneously. -/
def successSet : Set (N.Input A k) :=
  {x | ∀ t, C.decode t (C.observe t x) = x (N.demand t)}

/-- The code succeeds on every input. -/
def ZeroError : Prop := ∀ x, x ∈ C.successSet

/-- Fraction of the independent uniform input tuples decoded jointly. -/
def successFraction [Finite A] : ℝ :=
  (Nat.card C.successSet : ℝ) / Nat.card (N.Input A k)

end Code

end NetworkCoding.Network

namespace NetworkCoding.Network

variable {N : Network} {A B : Type} {k l : ℕ}

/-- The common rate in source symbols per link symbol. -/
def Code.rate (_ : N.Code A k l) : ℝ := (k : ℝ) / l

variable (N) (A : Type) [Finite A] [Nontrivial A]

/-- Achievable common rates at finite block lengths with joint zero error. -/
def rates (N : Network) (A : Type) [Finite A] [Nontrivial A] : Set ℝ :=
  {r | ∃ k l, ∃ C : N.Code A k l, C.ZeroError ∧ C.rate = r}

/-- The zero-error capacity with the alphabet fixed. -/
def fixedCapacity (N : Network) (A : Type) [Finite A] [Nontrivial A] : ℝ :=
  sSup (N.rates A)

/-- The set of capacities over canonical alphabets of every size at least two. -/
def alphabetCapacities : Set ℝ :=
  Set.range fun n : ℕ ↦ N.fixedCapacity (Fin (n + 2))

/-- Zero-error common capacity over all finite alphabets of size at least two. -/
def capacity : ℝ := sSup N.alphabetCapacities

end NetworkCoding.Network

/-! ## Integer matrices and suprema of rates -/

namespace NetworkCoding.Common

open Network Filter Topology

variable (N : Network) {k l : ℕ}

abbrev Ports (k l : ℕ) (v : N.Vertex) :=
  (N.AtSource v × Fin k) ⊕ (N.Incoming v × Fin l)

instance (v : N.Vertex) : Finite (Ports N k l v) := by
  let _ := Fintype.ofFinite (N.AtSource v)
  let _ := Fintype.ofFinite (N.Incoming v)
  exact Finite.of_fintype _

abbrev Observations (l : ℕ) (r : N.Sink) :=
  N.Incoming (N.sink r) × Fin l

variable {N}

def ports {A : Type} {v : N.Vertex} (p : N.View A k l v) : Ports N k l v → A :=
  Sum.elim (fun i => p.1 i.1 i.2) (fun i => p.2 i.1 i.2)

def observations {A : Type} {r : N.Sink}
    (p : N.Incoming (N.sink r) → Word A l) (i : Observations N l r) : A :=
  p i.1 i.2

variable (N)

/-- The rows of the local integer matrices. No alphabet occurs in these data. -/
structure Matrices (k l : ℕ) where
  positive : 0 < l
  enc : (e : N.Edge) → Fin l → Ports N k l e.val.1 → ℤ
  dec : (r : N.Sink) → Fin k → Observations N l r → ℤ

variable {N}

variable {A : Type} [AddCommGroup A]

def evaluate {ι : Type} [Finite ι] (z : ι → ℤ) (p : ι → A) : A :=
  let _ := Fintype.ofFinite ι
  ∑ i, z i • p i

/-- Apply each row by integer scalar multiplication in the given alphabet. -/
def Matrices.code (D : Matrices N k l) (A : Type) [AddCommGroup A] : N.Code A k l where
  positive := D.positive
  encode e p i := evaluate (D.enc e i) (ports p)
  decode r p i := evaluate (D.dec r i) (observations p)

/-- A field-linear code has linear maps at every edge and every receiver. -/
def VectorLinear {K : Type} [Field K] (C : N.Code K k l) : Prop :=
  (∀ e, IsLinearMap K (C.encode e)) ∧ ∀ r, IsLinearMap K (C.decode r)

variable (N)

/-- Exact rates with positive messages. -/
def exactRates (A : Type) : Set ℝ :=
  {r | ∃ k l : ℕ, 0 < k ∧ ∃ C : N.Code A k l, C.ZeroError ∧ C.rate = r}

/-- Limiting rates at fixed alphabet with joint success tending to one. -/
def reliable (A : Type) [Finite A] : Set ℝ :=
  {r | ∃ k l : ℕ → ℕ, (∀ n, 0 < k n) ∧ ∃ C : ∀ n, N.Code A (k n) (l n),
    Tendsto (fun n => (C n).successFraction) atTop (𝓝 1) ∧
    Tendsto (fun n => (C n).rate) atTop (𝓝 r)}

/-- Positive-length zero-error rates of field-linear codes. -/
def linearRates (K : Type) [Field K] : Set ℝ :=
  {r | ∃ k l : ℕ, 0 < k ∧ ∃ C : N.Code K k l, VectorLinear C ∧ C.ZeroError ∧ C.rate = r}

end NetworkCoding.Common

/-! ## Structure and capacity requirements -/

namespace NetworkCoding

/-- The only internal vertices are an encoder and a relay joined by one edge.
Each receiver also has direct links from a set of other sources. -/
def Network.HasBroadcastEdge (N : Network) : Prop :=
  ∃ (e u : N.Vertex) (S : N.Sink → Set N.Source),
    -- The encoder and relay are distinct and neither is a terminal.
    e ≠ u ∧
    (∀ i, e ≠ N.source i ∧ u ≠ N.source i) ∧
    (∀ t, e ≠ N.sink t ∧ u ≠ N.sink t) ∧
    -- Every other vertex is a source or a sink.
    (∀ v, (∃ i, v = N.source i) ∨ v = e ∨ v = u ∨ ∃ t, v = N.sink t) ∧
    -- No receiver has its requested word as side information.
    (∀ t, N.demand t ∉ S t) ∧
    -- All sources feed the encoder, whose output alone feeds the relay.
    (∀ v, N.link v e ↔ ∃ i, v = N.source i) ∧
    (∀ v, N.link v u ↔ v = e) ∧
    -- The relay and the side sources are exactly the inputs at each receiver.
    (∀ v t, N.link v (N.sink t) ↔ v = u ∨ ∃ i ∈ S t, v = N.source i)

/-- Common conclusions for a capacity T and a joint success exponent in k and l. -/
def Network.CapacityProperties (N : Network) (T : ℝ) (exponent : ℕ → ℕ → ℝ) : Prop :=
  -- The displayed capacity is irrational.
  Irrational T ∧
  -- The bound on joint success holds for every code.
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : N.Code A k l),
    C.successFraction ≤ (Nat.card A : ℝ) ^ exponent k l) ∧
  -- On each alphabet the zero-error and limiting reliable suprema agree.
  (∀ (A : Type) [Finite A] [Nontrivial A],
    sSup (Common.exactRates N A) = T ∧ sSup (Common.reliable N A) = T ∧
    -- Allowing the empty message gives the same zero-error capacity.
    N.fixedCapacity A = T) ∧
  -- Over each finite field the vector-linear zero-error supremum is T.
  (∀ (K : Type) [Field K] [Finite K], sSup (Common.linearRates N K) = T) ∧
  -- Taking the supremum over alphabet sizes gives the same value.
  N.capacity = T ∧
  -- One choice of lengths and integer matrices works for every modulus and finite field.
  (∀ δ : ℝ, 0 < δ → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ T - δ < (k : ℝ) / l ∧
    ∃ D : Common.Matrices N k l, (∀ a : ℕ, 2 ≤ a → (D.code (ZMod a)).ZeroError) ∧
      ∀ (K : Type) [Field K] [Finite K], (D.code K).ZeroError ∧ Common.VectorLinear (D.code K)) ∧
  -- No finite zero-error code attains the capacity.
  (∀ (A : Type) [Finite A] [Nontrivial A] (k l : ℕ) (C : N.Code A k l),
    C.ZeroError → C.rate < T)

/-- Positive zero-error message lengths per source at a given edge width. -/
def Network.zeroErrorLengths (N : Network) (A : Type) (l : ℕ) : Set ℕ :=
  {k : ℕ | 0 < k ∧ ∃ C : N.Code A k l, C.ZeroError}

/-! ## The two existence statements -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem exists_broadcast_network :
    ∃ N : Network,
      let c := (Real.sqrt 5 - 1) / 4
      -- The broadcast network has 99 vertices and 259 unit edges.
      Nat.card N.Vertex = 99 ∧ Nat.card N.Edge = 259 ∧
      -- One broadcast edge serves 36 sources and 61 receivers.
      Nat.card N.Source = 36 ∧ Nat.card N.Sink = 61 ∧ N.HasBroadcastEdge ∧
      -- Capacity and joint success bound for the broadcast network.
      N.CapacityProperties (1 / (27 - c)) (fun k l => (l : ℝ) - (27 - c) * k) := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem exists_two_pair_network :
    ∃ N : Network,
      let c := (Real.sqrt 5 - 1) / 4
      let T := (583 + Real.sqrt 5) / 16
      -- The two-pair network has 240 vertices and 651 unit edges.
      Nat.card N.Vertex = 240 ∧ Nat.card N.Edge = 651 ∧
      -- Each of the two sinks requests a different source.
      Nat.card N.Source = 2 ∧ Nat.card N.Sink = 2 ∧ Function.Bijective N.demand ∧
      -- The two expressions for the capacity agree.
      T = 73 / 2 + c / 4 ∧
      -- Capacity and joint success bound for the two-pair network.
      N.CapacityProperties T (fun k l => (73 + c / 2) * l - 2 * k) ∧
      -- On every alphabet the floor gives the largest length through width 122.
      (∀ (A : Type) [Finite A] [Nontrivial A] (l : ℕ), 1 ≤ l → l ≤ 122 →
        IsGreatest (N.zeroErrorLengths A l) ⌊T * l⌋₊) ∧
      -- In particular the length is 256 at width seven and 951 at width 26.
      (∀ (A : Type) [Finite A] [Nontrivial A], IsGreatest (N.zeroErrorLengths A 7) 256) ∧
      (∀ (A : Type) [Finite A] [Nontrivial A], IsGreatest (N.zeroErrorLengths A 26) 951) := by
  sorry

end NetworkCoding
