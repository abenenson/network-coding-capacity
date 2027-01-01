module

public import NetworkCoding.Irrational.GroupNetwork

/-!
# The two-session graph

Each request supplies a list of side signals. Calculations with identical input
lists share a vertex, and the predecessor sets specify every edge of the graph.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork Label

/-- Fourteen changed side lists. Both T lists drop the local B₀. Demands are unchanged. -/
def info : Request → Finset Label
  | .makeP h _ | .makeN h _ => {A h false, A h true, B h false, B h true}
  | .makeT _ => {N false true, B false true, N true true, B true true}
  | .makeI | .makeJ | .makeV _ => {w,v,A false false,B false false}
  | r => side r

def bundle (j : Label) := Finset.univ.filter fun r => demand r = j

def frame (s h : Bool) := if s then B h false else A h false

def main : Label → Option (Bool × Bool)
  | .A h false => some (false,h)
  | .B h false => some (true,h)
  | _ => none

def computed : Request → Bool
  | .makeP .. | .makeM .. | .makeN .. | .makeT .. | .makeI | .makeJ | .makeV ..
  | .diffA .. | .diffB .. => true
  | _ => false

abbrev Free := {r : Request // computed r = false}
abbrev Made := {r : Request // computed r = true}
abbrev Track := Free ⊕ Bool
abbrev Gate := Made ⊕ (Bool × Bool)
abbrev Wire := Track ⊕ Gate

def share (r : Request) : Wire :=
  if h : computed r = true then .inr (.inl ⟨r,h⟩)
  else .inl (.inl ⟨r,Bool.eq_false_iff.mpr h⟩)

@[simp] theorem share_free (r : Free) : share r.val = .inl (.inl r) := by
  simp [share,r.property]

@[simp] theorem share_made (r : Made) : share r.val = .inr (.inl r) := by
  simp [share,r.property]

def readWord (j : Label) : Finset Wire :=
  match main j with
  | some p => {.inr (.inr p)}
  | none => (bundle j).image share

def args (r : Request) : Finset Wire :=
  ((bundle (demand r)).erase r).image share ∪ (info r).biUnion readWord

def inputs : Gate → Finset Wire
  | .inl r => args r.val
  | .inr p => (bundle (frame p.1 p.2)).image share

/-- Sharing is by literal equality of the entire set of incoming signals. -/
def plans := Finset.univ.image inputs
abbrev Calc := ↥plans
def plan (g : Gate) : Calc := ⟨inputs g,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def payload (r : Request) : Bool := decide (demand r = w ∨ demand r = v)

def usesHub : Track → Bool
  | .inl r => payload r.val
  | .inr _ => true

def sides : Track → Finset Wire
  | .inl r => args r.val ∪ if payload r.val then {.inl (.inr true)} else ∅
  | .inr false => ∅
  | .inr true => {.inl (.inr false)}

inductive Node
  | src (s : Bool) | dst (s : Bool) | hub
  | x (i : Track) | y (i : Track) | mix (i : Track) | out (i : Track) | proc (i : Track)
  | compute (p : Calc) | gate (g : Gate)
  deriving DecidableEq, Fintype

open Node

def place : Wire → Node := Sum.elim x gate

def pred : Node → Finset Node
  | src _ => ∅
  | dst false => Finset.univ.image y ∪ Finset.univ.image out
  | dst true => Finset.univ.image proc
  | hub | x _ => {src false}
  | y _ => {src true}
  | mix i => insert (y i) ((sides i).image place ∪ if usesHub i then {hub} else ∅)
  | out i => {mix i}
  | proc i => {out i,x i}
  | compute p => p.val.image place
  | gate g => {compute (plan g)}

def rank : Gate → ℕ
  | .inr _ => 3
  | .inl r => match r.val with
    | .makeM .. | .makeT .. => 7
    | _ => 5

def height : Wire → ℕ := Sum.elim (fun _ => 1) rank

def depth : Node → ℕ
  | src _ => 0
  | x _ | y _ | hub => 1
  | compute p => p.val.sup height + 1
  | gate g => rank g
  | mix _ => 8
  | out _ => 9
  | proc _ => 10
  | dst _ => 11

set_option maxHeartbeats 4000000

theorem calc_lt : ∀ g : Gate, (inputs g).sup height + 1 < rank g := by decide +kernel

theorem height_place (z : Wire) : depth (place z) = height z := by cases z <;> rfl

theorem rising {a b : Node} (h : a ∈ pred b) : depth a < depth b := by
  cases b with
  | compute p =>
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    rw [height_place]
    exact Nat.lt_succ_of_le (Finset.le_sup hz)
  | gate g =>
    cases Finset.mem_singleton.mp h
    exact calc_lt g
  | mix i =>
    simp only [pred, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h
    rcases h with rfl|⟨z,_,rfl⟩|h
    · simp [depth]
    · rw [height_place]
      exact (show ∀ t, height t < 8 by decide +kernel) z
    · split at h <;> simp at h
      subst a
      simp [depth]
  | dst s =>
    cases s <;> simp only [pred,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at h
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [depth]
    · obtain ⟨_,rfl⟩ := h
      simp [depth]
  | proc i =>
    simp [pred] at h
    rcases h with rfl|rfl <;> simp [depth]
  | src => simp [pred] at h
  | x | y | hub | out => simp [pred] at h; subst a; simp [depth]

def graph : Network where
  Vertex := Node
  Source := Bool
  Sink := Bool
  link a b := a ∈ pred b
  level := depth
  rises := rising
  source := ⟨src,fun _ _ => src.inj⟩
  sink := ⟨dst,fun _ _ => dst.inj⟩
  disjoint := by intros; simp
  noIncoming := by intro i u; exact Finset.notMem_empty u
  noOutgoing := by
    intro t b h
    have e := rising h
    have hn : depth b ≤ 11 := by
      cases b with
      | compute p =>
        obtain ⟨g,_,hg⟩ := Finset.mem_image.mp p.property
        change p.val.sup height + 1 ≤ 11
        rw [← hg]
        exact (calc_lt g).le.trans ((show ∀ g, rank g ≤ 11 by decide +kernel) g)
      | gate g => exact (show ∀ g, rank g ≤ 11 by decide +kernel) g
      | _ => simp [depth]
    exact (Nat.not_lt_of_ge hn) e
  demand := id

theorem simple {e f : graph.Edge} (ht : e.val.1 = f.val.1) (hh : e.val.2 = f.val.2) :
    e = f := Subtype.ext (Prod.ext ht hh)

theorem acyclic (u : graph.Vertex) : ¬ Relation.TransGen graph.link u u := by
  have rising' {a b : graph.Vertex} (h : Relation.TransGen graph.link a b) :
      graph.level a < graph.level b := by
    induction h with
    | single e => exact graph.rises e
    | tail _ e ih => exact ih.trans (graph.rises e)
  exact fun h => lt_irrefl _ (rising' h)

theorem counts : Fintype.card Free = 35 ∧ Fintype.card Track = 37 ∧
    Fintype.card Gate = 30 ∧ plans.card = 20 ∧
    (∑ p ∈ plans, p.card) = 77 ∧ (∑ i, (sides i).card) = 203 ∧
    (Finset.univ.filter fun i => usesHub i).card = 7 := by decide +kernel

theorem card_vertex : Nat.card graph.Vertex = 240 := by
  change Nat.card Node = _
  rw [Nat.card_eq_fintype_card]
  decide +kernel

def byHead : graph.Edge ≃ Σ b : Node, ↥(pred b) where
  toFun e := ⟨e.val.2, e.val.1, e.property⟩
  invFun e := ⟨(e.2.val,e.1),e.2.property⟩

theorem card_edge : Nat.card graph.Edge = 651 := by
  rw [Nat.card_congr byHead,Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  decide +kernel

end NetworkCoding.TwoPair
