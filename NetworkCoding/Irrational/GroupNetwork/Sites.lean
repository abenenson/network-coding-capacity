module

public import NetworkCoding.Irrational.GroupNetwork.Counting

/-!
# Local consequences of the request list

A site stores four frames. On an adjacent pair we may consult a cell
element realizing the pair. The masks P, M and N depend only on one site.
The mask T and the differences can depend on the ordered pair of sites.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Label
open scoped Classical

abbrev Site (X : Type) := Bool → Bool → X

variable {X : Type}

def site (x : Label → X) (h : Bool) : Site X := fun s i =>
  if s then x (B h i) else x (A h i)

def frames (x : Label → X) := site x

structure System (X : Type) where
  S : Set (Label → X)
  ne : S.Nonempty
  cell : Cell S

namespace System

variable (D : System X)

def Has (h : Bool) (a b : Site X) := ∃ x ∈ D.S, site x h = a ∧ site x (!h) = b

def choose (h : Bool) (a b : Site X) : Label → X :=
  if hh : D.Has h a b then hh.choose else D.ne.choose

theorem chosen {h a b} (hh : D.Has h a b) :
    D.choose h a b ∈ D.S ∧ site (D.choose h a b) h = a ∧ site (D.choose h a b) (!h) = b := by
  rw [choose,dite_eq_left hh]
  exact hh.choose_spec

theorem flip {h a b} (hh : D.Has h a b) : D.Has (!h) b a := by
  obtain ⟨x,hx,e,g⟩ := hh
  exact ⟨x,hx,g,by simpa using e⟩

def localAt (h : Bool) (a : Site X) : Label → X :=
  if hh : ∃ x ∈ D.S, site x h = a then hh.choose else D.ne.choose

theorem local_spec {x : Label → X} (hx : x ∈ D.S) (h : Bool) :
    D.localAt h (site x h) ∈ D.S ∧ site (D.localAt h (site x h)) h = site x h := by
  have hh : ∃ y ∈ D.S, site y h = site x h := ⟨x,hx,rfl⟩
  rw [localAt,dite_eq_left hh]
  exact hh.choose_spec

variable {x y : Label → X}

theorem mask_eq (hx : x ∈ D.S) (hy : y ∈ D.S) (h i : Bool) (e : site x h = site y h) :
    x (P h i) = y (P h i) ∧ x (M h i) = y (M h i) ∧ x (N h i) = y (N h i) := by
  have a (j) : x (A h j) = y (A h j) := congrFun (congrFun e false) j
  have b (j) : x (B h j) = y (B h j) := congrFun (congrFun e true) j
  have p (j) : x (P h j) = y (P h j) :=
    D.cell (.makeP h j) hx hy (by simp [Agree,side,rule,a,b])
  refine ⟨p i,D.cell (.makeM h i) hx hy ?_,D.cell (.makeN h i) hx hy ?_⟩ <;>
    simp [Agree,side,rule,p,a,b]

def pm (h i : Bool) (a : Site X) := D.localAt h a (P h i)
def mm (h i : Bool) (a : Site X) := D.localAt h a (M h i)
def nm (h i : Bool) (a : Site X) := D.localAt h a (N h i)
def df (h s i : Bool) (a b : Site X) := D.choose h a b (if s then DB h i else DA h i)
def tm (h : Bool) (a b : Site X) := D.choose h a b (T h)

theorem local_eq (hx : x ∈ D.S) (h i : Bool) :
    D.pm h i (site x h) = x (P h i) ∧ D.mm h i (site x h) = x (M h i) ∧
    D.nm h i (site x h) = x (N h i) :=
  D.mask_eq (D.local_spec hx h).1 hx h i (D.local_spec hx h).2

theorem df_eq (hx : x ∈ D.S) (h s i : Bool) :
    D.df h s i (site x h) (site x (!h)) = x (if s then DB h i else DA h i) := by
  have e := D.chosen (show D.Has h (site x h) (site x (!h)) from ⟨x,hx,rfl,rfl⟩)
  cases s
  · exact D.cell (.diffA h i) e.1 hx (by
      simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨congrFun (congrFun e.2.1 false) i,congrFun (congrFun e.2.2 false) (!i)⟩)
  · exact D.cell (.diffB h i) e.1 hx (by
      simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨congrFun (congrFun e.2.1 true) i,congrFun (congrFun e.2.2 true) (!i)⟩)

/-- An outgoing difference needs just the two path frames. -/
theorem diff_pair {h a b a' b'} (e : D.Has h a b) (e' : D.Has h a' b') (s i : Bool)
    (ha : a s i = a' s i) (hb : b s (!i) = b' s (!i)) :
    D.df h s i a b = D.df h s i a' b' := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  rw [D.df_eq hx,D.df_eq hy]
  cases s
  · exact D.cell (.diffA h i) hx hy (by
      simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨ha,hb⟩)
  · exact D.cell (.diffB h i) hx hy (by
      simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨ha,hb⟩)

theorem tm_eq (hx : x ∈ D.S) (h : Bool) :
    D.tm h (site x h) (site x (!h)) = x (T h) := by
  have e := D.chosen (show D.Has h (site x h) (site x (!h)) from ⟨x,hx,rfl,rfl⟩)
  exact D.cell (.makeT h) e.1 hx (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨(D.mask_eq e.1 hx (!h) true e.2.2).2.2,congrFun (congrFun e.2.2 true) true,
      congrFun (congrFun e.2.1 true) false⟩)

end System

end NetworkCoding.GroupNetwork
