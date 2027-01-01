module

public import NetworkCoding.Capacity
public import Mathlib.Data.Fintype.Sum

/-!
# Routing indexed wires through distinct relays

A wiring describes endpoints, allowing several wires between the same vertices.
`Wiring.network` inserts a fresh relay on each wire, yielding a simple network.
`Wiring.realize` and `Wiring.extract` let us work with one signal per wire.
For extraction take the first hop. Equality there forces equality on the second
hop even if the relay performs arbitrary processing.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.Scaling

open Network

/-- Instructions for connecting vertices with two-hop paths. -/
structure Wiring where
  V : Type
  E : Type
  S : Type
  T : Type
  [fv : Finite V]
  [fe : Finite E]
  [fs : Finite S]
  [ft : Finite T]
  [ns : Nonempty S]
  [nt : Nonempty T]
  tail : E → V
  head : E → V
  tier : V → ℕ
  rises : ∀ e, tier (tail e) < tier (head e)
  src : S ↪ V
  dst : T ↪ V
  separate : ∀ i t, src i ≠ dst t
  first : ∀ i e, head e ≠ src i
  last : ∀ t e, tail e ≠ dst t
  want : T → S

namespace Wiring

attribute [instance] fv fe fs ft ns nt

variable (W : Wiring) {A : Type} {k l : ℕ}

/-- Pairwise locality and recovery conditions for a signal on each wire. -/
structure Valid (f : (W.S → Word A k) → W.E → Word A l) : Prop where
  send : ∀ e x y, (∀ i, W.src i = W.tail e → x i = y i) →
    (∀ d, W.head d = W.tail e → f x d = f y d) → f x e = f y e
  read : ∀ t x y, (∀ d, W.head d = W.dst t → f x d = f y d) →
    x (W.want t) = y (W.want t)

/-- Each wire contributes exactly two links. -/
def link : W.V ⊕ W.E → W.V ⊕ W.E → Prop
  | Sum.inl v, Sum.inr e => W.tail e = v
  | Sum.inr e, Sum.inl v => W.head e = v
  | _, _ => False

/-- Realize the wiring as a simple unit DAG. -/
def network (W : Wiring) : Network where
  Vertex := W.V ⊕ W.E
  finiteVertex := by
    let _ := Fintype.ofFinite W.V
    let _ := Fintype.ofFinite W.E
    exact Finite.of_fintype _
  Source := W.S
  Sink := W.T
  link := W.link
  level := Sum.elim (fun v ↦ 2 * W.tier v) (fun e ↦ 2 * W.tier (W.tail e) + 1)
  rises := by
    rintro (v | e) (w | d) h
    · contradiction
    · change W.tail d = v at h
      subst v
      exact Nat.lt_succ_self _
    · change W.head e = w at h
      subst w
      change 2 * W.tier (W.tail e) + 1 < 2 * W.tier (W.head e)
      have := W.rises e
      omega
    · contradiction
  source := ⟨fun i ↦ Sum.inl (W.src i), fun _ _ h ↦ W.src.injective (Sum.inl.inj h)⟩
  sink := ⟨fun t ↦ Sum.inl (W.dst t), fun _ _ h ↦ W.dst.injective (Sum.inl.inj h)⟩
  disjoint i t h := W.separate i t (Sum.inl.inj h)
  noIncoming := by rintro i (v | e); exact id; exact W.first i e
  noOutgoing := by rintro t (v | e); exact id; exact W.last t e
  demand := W.want

/-- Edge entering the fresh relay. -/
def start (e : W.E) : W.network.Edge := ⟨(Sum.inl (W.tail e), Sum.inr e), rfl⟩

/-- Edge leaving the fresh relay. -/
def finish (e : W.E) : W.network.Edge := ⟨(Sum.inr e, Sum.inl (W.head e)), rfl⟩

private def copy (f : W.E → Word A l) : W.network.Signals A l
  | ⟨(Sum.inl _, Sum.inr e), _⟩ => f e
  | ⟨(Sum.inr e, Sum.inl _), _⟩ => f e
  | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim h
  | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim h

/-- Sending the same word on both hops implements any valid assignment. -/
theorem realize [Nonempty A] (hl : 0 < l)
    {f : (W.S → Word A k) → W.E → Word A l} (h : W.Valid f) :
    ∃ C : W.network.Code A k l, C.ZeroError := by
  let g : W.network.Input A k → W.network.Signals A l := fun x ↦ W.copy (f x)
  have seen (x y : W.network.Input A k) (v : W.V)
      (a : incoming (g x) (Sum.inl v) = incoming (g y) (Sum.inl v)) :
      ∀ d, W.head d = v → f x d = f y d := by
    rintro d rfl
    exact congrFun a ⟨Sum.inr d, rfl⟩
  suffices Local g ∧ DecodableOn g Set.univ by
    obtain ⟨C, _, hs⟩ := (local_iff_code_on hl g Set.univ).mp this
    exact ⟨C, fun x ↦ hs (Set.mem_univ x)⟩
  constructor
  · rintro ⟨⟨v | e, w | d⟩, he⟩ x y a
    · contradiction
    · change W.tail d = v at he
      subst v
      apply h.send d x y
      · intro i hi
        exact congrFun (congrArg Prod.fst a) ⟨i, congrArg Sum.inl hi⟩
      · exact seen x y _ (congrArg Prod.snd a)
    · exact congrFun (congrArg Prod.snd a) ⟨Sum.inl (W.tail e), rfl⟩
    · contradiction
  · exact fun t x y a ↦ h.read t x.val y.val (seen _ _ _ a)

/-- First-hop signals suffice to simulate the original second-hop observations. -/
theorem extract [Nonempty A] {C : W.network.Code A k l} (h : C.ZeroError) :
    W.Valid (fun x e ↦ C.signals x (W.start e)) := by
  have seen (x y : W.network.Input A k) (v : W.V)
      (a : ∀ d, W.head d = v → C.signals x (W.start d) = C.signals y (W.start d)) :
      incoming (C.signals x) (Sum.inl v) = incoming (C.signals y) (Sum.inl v) := by
    funext u
    rcases u with ⟨u | e, he⟩
    · contradiction
    · change W.head e = v at he
      subst v
      apply C.local_signals.relay_eq (e := W.finish e) (by intro i; simp [finish, network])
      funext j
      rcases j with ⟨w | d, hj⟩
      · change W.tail e = w at hj
        subst w
        exact a e rfl
      · contradiction
  constructor
  · intro e x y hs hi
    apply C.local_signals
    refine Prod.ext ?_ (seen x y _ hi)
    funext i
    exact hs i.val (Sum.inl.inj i.property)
  · exact fun t x y a ↦ C.demand_eq t (h x) (h y) (seen x y _ a)

end Wiring

variable (N : Network) {A : Type} {k l : ℕ}

/-- Regard the original edges as wires, retaining their endpoints. -/
def original : Wiring where
  V := N.Vertex
  E := N.Edge
  S := N.Source
  T := N.Sink
  tail e := e.val.1
  head e := e.val.2
  tier := N.level
  rises e := N.rises e.property
  src := N.source
  dst := N.sink
  separate := N.disjoint
  first i e h := N.noIncoming i e.val.1 (h ▸ e.property)
  last t e h := N.noOutgoing t e.val.2 (h ▸ e.property)
  want := N.demand

/-- The original network needs no subdivision to use the pairwise test. -/
theorem valid_iff (f : N.Input A k → N.Signals A l) :
    (original N).Valid f ↔ Local f ∧ DecodableOn f Set.univ := by
  constructor
  · intro h
    constructor
    · intro e x y a
      apply h.send e x y
      · exact fun i hi ↦ congrFun (congrArg Prod.fst a) ⟨i, hi⟩
      · rintro ⟨⟨u, v⟩, hd⟩ hv
        change v = e.val.1 at hv
        subst v
        exact congrFun (congrArg Prod.snd a) ⟨u, hd⟩
    · intro t x y a
      apply h.read t x.val y.val
      rintro ⟨⟨u, v⟩, hd⟩ hv
      change v = N.sink t at hv
      subst v
      exact congrFun a ⟨u, hd⟩
  · rintro ⟨hs, hr⟩
    constructor
    · intro e x y a b
      apply hs
      exact Prod.ext (funext fun i ↦ a i.val i.property)
        (funext fun u ↦ b ⟨(u.val, e.val.1), u.property⟩ rfl)
    · intro t x y a
      apply hr t (a := ⟨x, trivial⟩) (b := ⟨y, trivial⟩)
      exact funext fun u ↦ a ⟨(u.val, N.sink t), u.property⟩ rfl

theorem valid [Nonempty A] {C : N.Code A k l} (h : C.ZeroError) :
    (original N).Valid C.signals :=
  (valid_iff N _).mpr ((local_iff_code_on C.positive C.signals Set.univ).mpr
    ⟨C, rfl, fun x _ ↦ h x⟩)

theorem bound [Finite A] [Nontrivial A] (hl : 0 < l)
    {f : N.Input A k → N.Signals A l} (h : (original N).Valid f) :
    (k : ℝ) / l ≤ N.capacity := by
  obtain ⟨hs, hd⟩ := (valid_iff N f).mp h
  exact (N.capacity_le_iff_local _).mp le_rfl A k l hl f hs hd

end NetworkCoding.Scaling
