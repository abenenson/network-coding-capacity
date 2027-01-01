module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Local network codes

A network is a finite directed graph stratified by natural levels. Each edge has a
separate encoder. Its argument is a pair of tuples, the source words present at
its tail and the words arriving there. These are ordinary products of function
spaces, so linear maps over a field can also be used as encoders.

`Encoder.existsUnique_signals` gives the operational semantics for each input.
`local_iff_realizable` tests proposed global signals by comparing pairs of inputs,
without having to define encoders on unreachable local views.
-/

@[expose] public section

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

/-- Local information available at a vertex under a proposed assignment. -/
def view (x : N.Input A k) (s : N.Signals A l) (v : N.Vertex) : N.View A k l v :=
  (fun i ↦ x i.1, incoming s v)

/-- An assignment satisfies every local equation simultaneously. -/
def Solves (E : N.Encoder A k l) (x : N.Input A k) (s : N.Signals A l) : Prop :=
  ∀ e, s e = E e (view x s e.1.1)

namespace Encoder

variable (E : N.Encoder A k l) (x : N.Input A k)

/-- Evaluate a link by recursion on the level of its tail. -/
noncomputable def signals (e : N.Edge) : Word A l :=
  E e (fun i ↦ x i.1, fun u ↦ signals ⟨(u.1, e.1.1), u.2⟩)
termination_by N.level e.1.1
decreasing_by exact N.rises u.2

/-- The computed signals obey the local equations. -/
theorem solves : Solves E x (signals E x) := by
  intro e
  rw [signals]
  rfl

/-- Strict levels force any solution to agree with operational evaluation. -/
theorem eq_signals {s : N.Signals A l} (h : Solves E x s) : s = signals E x := by
  funext e
  induction e using (measure fun e : N.Edge ↦ N.level e.1.1).wf.induction with
  | h e ih =>
    rw [h e, solves E x e]
    apply congrArg (E e)
    refine Prod.ext rfl ?_
    funext u
    exact ih ⟨(u.1, e.1.1), u.2⟩ (N.rises u.2)

/-- Each input determines exactly one assignment to all edges. -/
theorem existsUnique_signals : ∃! s, Solves E x s :=
  ⟨signals E x, solves E x, fun _ ↦ eq_signals E x⟩

end Encoder

/-- Global signals are local if inputs with identical views at the tail of a link
give identical signals on that link. -/
def Local (f : N.Input A k → N.Signals A l) : Prop :=
  ∀ e, Function.FactorsThrough (fun x ↦ f x e) (fun x ↦ view x (f x) e.1.1)

/-- Locality is necessary and sufficient for simultaneous realization by total encoders. -/
theorem local_iff_realizable [Nonempty A] (f : N.Input A k → N.Signals A l) :
    Local f ↔ ∃ E : N.Encoder A k l, f = Encoder.signals E := by
  constructor
  · intro h
    let E : N.Encoder A k l := fun e ↦
      Function.extend (fun x ↦ view x (f x) e.1.1) (fun x ↦ f x e)
        (fun _ ↦ Classical.arbitrary (Word A l))
    exact ⟨E, funext fun x ↦ Encoder.eq_signals E x fun e ↦
      ((h e).extend_apply _ x).symm⟩
  · rintro ⟨E, rfl⟩ e x y he
    exact (E.solves x e).trans ((congrArg (E e) he).trans (E.solves y e).symm)

/-- A source can transmit only a function of its own word. -/
theorem Local.source_eq {f : N.Input A k → N.Signals A l} (h : Local f)
    {e : N.Edge} {i : N.Source} (hi : N.source i = e.1.1)
    {x y : N.Input A k} (hx : x i = y i) : f x e = f y e := by
  apply h e
  apply Prod.ext
  · funext j
    change x j.1 = y j.1
    rwa [N.source.injective (j.2.trans hi.symm)]
  · funext u
    exact (N.noIncoming i u.1 (hi.symm ▸ u.2)).elim

/-- Away from sources, only incoming words can affect an outgoing word. -/
theorem Local.relay_eq {f : N.Input A k → N.Signals A l} (h : Local f)
    {e : N.Edge} (he : ∀ i, N.source i ≠ e.1.1)
    {x y : N.Input A k} (hx : incoming (f x) e.1.1 = incoming (f y) e.1.1) :
    f x e = f y e := by
  apply h e
  refine Prod.ext ?_ hx
  funext i
  exact (he i.1 i.2).elim

end Network

end NetworkCoding
