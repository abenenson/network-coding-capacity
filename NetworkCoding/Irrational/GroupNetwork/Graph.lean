module

public import NetworkCoding.Code
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.BigOperators

/-!
# The group network

A bit indexes the site and a second bit indexes the track within a site.
The tail of a side link is indexed by the label itself, so side information
has no ordering convention. The four link families are disjoint.
-/

@[expose] public section

namespace NetworkCoding.GroupNetwork

inductive Label
  | A (h i : Bool) | B (h i : Bool)
  | DA (h i : Bool) | DB (h i : Bool)
  | P (h i : Bool) | M (h i : Bool) | N (h i : Bool) | T (h : Bool)
  | w | v | I | J | V (i : Bool)
  deriving DecidableEq, Fintype, Inhabited

inductive Request
  | diffA (h i : Bool) | diffB (h i : Bool)
  | makeP (h i : Bool) | makeN (h i : Bool)
  | makeM (h i : Bool) | undoM (h i : Bool)
  | moveP (h i : Bool) | moveM (h i : Bool) | moveN (h i : Bool)
  | makeT (h : Bool) | undoT (h : Bool) | undoN (h : Bool)
  | headA (h : Bool) | headB (h : Bool)
  | extra (h : Bool) | lastB (h : Bool)
  | makeI | makeJ | fromI | fromJ | padP | padM
  | makeV (i : Bool) | bothV | fromV (i : Bool)
  deriving DecidableEq, Fintype, Inhabited

open Label

/-- Side information and requested word, in that order. -/
def rule : Request → Finset Label × Label
  | .diffA h i => ({A h i, A (!h) (!i)}, DA h i)
  | .diffB h i => ({B h i, B (!h) (!i)}, DB h i)
  | .makeP h i => ({A h i, B h i, A h (!i)}, P h i)
  | .makeN h i => ({B h i, B h (!i)}, N h i)
  | .makeM h i => ({P h (!i), A h (!i), B h (!i), B h i}, M h i)
  | .undoM h i => ({M h i, B h i}, A h i)
  | .moveP h i => ({P h i, P (!h) (!i), DA h i, DB h i}, DA h (!i))
  | .moveM h i => ({M h i, M (!h) (!i), DB h i}, DA h i)
  | .moveN h i => ({N h i, N (!h) (!i), DB h i}, DB h (!i))
  | .makeT h => ({N (!h) true, B (!h) true, B h false}, T h)
  | .undoT h => ({T h, B h false}, B (!h) false)
  | .undoN h => ({N h false, B h false}, B h true)
  | .headA h => ({P (!h) true, A (!h) false, DA h false, DB h false}, A h false)
  | .headB h => ({P (!h) true, A (!h) false, DA h false, DB h false}, B h false)
  | .extra h => ({T h, N h false}, DB (!h) false)
  | .lastB h => ({M h false, T h, A h false, B (!h) false}, B h false)
  | .makeI => ({w, B false false}, I)
  | .makeJ => ({w, A false false}, J)
  | .fromI => ({I}, w)
  | .fromJ => ({J}, w)
  | .padP => ({J, P false true}, A false false)
  | .padM => ({J, I, M false false}, A false false)
  | .makeV i => ({w, v}, V i)
  | .bothV => ({V false, V true}, w)
  | .fromV i => ({V i}, v)

def side (r : Request) := (rule r).1
def demand (r : Request) := (rule r).2

inductive Role
  | src (i : Label) | encoder | hub | dst (r : Request)
  deriving DecidableEq, Fintype

open Role

def link : Role → Role → Prop
  | src _, encoder | encoder, hub | hub, dst _ => True
  | src i, dst r => i ∈ side r
  | _, _ => False

def level : Role → ℕ
  | src _ => 0
  | encoder => 1
  | hub => 2
  | dst _ => 3

/-- The endpoint relation gives simplicity. Strictly increasing levels certify acyclicity. -/
def graph : Network where
  Vertex := Role
  Source := Label
  Sink := Request
  link := link
  level := level
  rises := by rintro (_|_|_|_) (_|_|_|_) <;> simp [link, level]
  source := ⟨src, fun _ _ => Role.src.inj⟩
  sink := ⟨dst, fun _ _ => Role.dst.inj⟩
  disjoint := by intros; simp
  noIncoming := by rintro _ (_|_|_|_) <;> simp [link]
  noOutgoing := by rintro _ (_|_|_|_) <;> simp [link]
  demand := demand

/-- No two distinct arcs have the same tail and head. -/
theorem simple {e f : graph.Edge} (ht : e.val.1 = f.val.1) (hh : e.val.2 = f.val.2) :
    e = f := Subtype.ext (Prod.ext ht hh)

/-- There is no nonempty directed walk back to its starting vertex. -/
theorem acyclic (u : graph.Vertex) : ¬ Relation.TransGen graph.link u u := by
  have rising {a b : graph.Vertex} (h : Relation.TransGen graph.link a b) :
      graph.level a < graph.level b := by
    induction h with
    | single e => exact graph.rises e
    | tail _ e ih => exact ih.trans (graph.rises e)
  exact fun h => lt_irrefl _ (rising h)

theorem incoming_encoder (u : Role) : link u encoder ↔ ∃ i, u = src i := by
  cases u <;> simp [link]

theorem incoming_hub (u : Role) : link u hub ↔ u = encoder := by
  cases u <;> simp [link]

theorem incoming_sink (u : Role) (r : Request) :
    link u (dst r) ↔ u = hub ∨ ∃ i ∈ side r, u = src i := by
  cases u <;> simp [link]

def central : graph.Edge := ⟨(encoder, hub), trivial⟩

theorem unique_central (e : graph.Edge) (h : e.val.2 = hub) : e = central := by
  obtain ⟨⟨u, v⟩, he⟩ := e
  change v = hub at h
  subst v
  exact Subtype.ext (Prod.ext ((incoming_hub u).mp he) rfl)

theorem card_label : Nat.card Label = 36 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem card_request : Nat.card Request = 61 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The count is also the number of distinct side-set and demand pairs. -/
theorem distinct_requests : Function.Injective rule := by
  have h : (Finset.univ.image rule).card = (Finset.univ : Finset Request).card := by
    decide +kernel
  exact fun _ _ => Finset.card_image_iff.mp h (Finset.mem_univ _) (Finset.mem_univ _)

/-- No request has its own answer as side information. -/
theorem demand_not_side : ∀ r, demand r ∉ side r := by decide +kernel

theorem card_vertex : Nat.card graph.Vertex = 99 := by
  change Nat.card Role = _
  rw [Nat.card_eq_fintype_card]
  decide +kernel

abbrev Incidence := Σ r : Request, ↥(side r)

theorem card_incidence : Nat.card Incidence = 161 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

/-- Count by the four link families without enumerating the square of the vertex set. -/
def edgeOf : Label ⊕ Unit ⊕ Request ⊕ Incidence → graph.Edge
  | .inl i => ⟨(src i, encoder), trivial⟩
  | .inr (.inl _) => central
  | .inr (.inr (.inl r)) => ⟨(hub, dst r), trivial⟩
  | .inr (.inr (.inr ⟨r, i⟩)) => ⟨(src i, dst r), i.property⟩

theorem edgeOf_bijective : Function.Bijective edgeOf := by
  constructor
  · rintro (i|_|r|⟨r,i⟩) (j|_|s|⟨s,j⟩) h <;>
      have h₁ := congrArg (fun e : graph.Edge => (e.val.1 : Role)) h <;>
      have h₂ := congrArg (fun e : graph.Edge => (e.val.2 : Role)) h <;>
      simp [edgeOf, central] at h₁ h₂ ⊢
    · exact src.inj h₁
    · exact dst.inj h₂
    · cases dst.inj h₂
      exact ⟨rfl, heq_of_eq (Subtype.ext (src.inj h₁))⟩
  · rintro ⟨⟨u, v⟩, h⟩
    change link u v at h
    cases u <;> cases v <;> simp only [link] at h
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inr (.inr ⟨_, ⟨_, h⟩⟩)), rfl⟩
    · exact ⟨.inr (.inl ()), rfl⟩
    · exact ⟨.inr (.inr (.inl _)), rfl⟩

theorem card_edge : Nat.card graph.Edge = 259 := by
  rw [← Nat.card_congr (Equiv.ofBijective edgeOf edgeOf_bijective)]
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, card_label, card_request, card_incidence]
  simp

end NetworkCoding.GroupNetwork
