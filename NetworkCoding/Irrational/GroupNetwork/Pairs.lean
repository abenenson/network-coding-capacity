module

public import NetworkCoding.Irrational.GroupNetwork.Sites

/-! # Restoring frames and transporting differences on adjacent sites -/

@[expose] public section

namespace NetworkCoding.GroupNetwork.System

open Label

variable {X : Type} (D : System X) {h : Bool} {a b a' b' : Site X}

section

variable {x : Label → X}

theorem pm_eq (hx : x ∈ D.S) (h i : Bool) :
    D.pm h i (site x h) = x (P h i) := (D.local_eq hx h i).1

theorem mm_eq (hx : x ∈ D.S) (h i : Bool) :
    D.mm h i (site x h) = x (M h i) := (D.local_eq hx h i).2.1

theorem nm_eq (hx : x ∈ D.S) (h i : Bool) :
    D.nm h i (site x h) = x (N h i) := (D.local_eq hx h i).2.2

theorem back_eq (hx : x ∈ D.S) (h : Bool) :
    D.df (!h) true false (site x (!h)) (site x h) = x (DB (!h) false) := by
  simpa using D.df_eq hx (!h) true false

end

variable (e : D.Has h a b) (e' : D.Has h a' b')
include e e'

theorem restoreM (i : Bool)
    (h0 : D.mm h i a = D.mm h i a')
    (h1 : a true i = a' true i) :
    a false i = a' false i := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.mm_eq hx, D.mm_eq hy] at h0
  exact D.cell (.undoM h i) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1⟩)

theorem restoreN
    (h0 : D.nm h false a = D.nm h false a')
    (h1 : a true false = a' true false) :
    a true true = a' true true := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.nm_eq hx, D.nm_eq hy] at h0
  exact D.cell (.undoN h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1⟩)

theorem restoreT
    (h0 : D.tm h a b = D.tm h a' b')
    (h1 : a true false = a' true false) :
    b true false = b' true false := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.tm_eq hx, D.tm_eq hy] at h0
  exact D.cell (.undoT h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1⟩)

theorem transportP (i : Bool)
    (h0 : D.pm h i a = D.pm h i a')
    (h1 : D.pm (!h) (!i) b = D.pm (!h) (!i) b')
    (h2 : D.df h false i a b = D.df h false i a' b')
    (h3 : D.df h true i a b = D.df h true i a' b') :
    D.df h false (!i) a b = D.df h false (!i) a' b' := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.pm_eq hx, D.pm_eq hy, D.df_eq hx, D.df_eq hy] at h0 h1 h2 h3 ⊢
  exact D.cell (.moveP h i) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2,h3⟩)

theorem transportM (i : Bool)
    (h0 : D.mm h i a = D.mm h i a')
    (h1 : D.mm (!h) (!i) b = D.mm (!h) (!i) b')
    (h2 : D.df h true i a b = D.df h true i a' b') :
    D.df h false i a b = D.df h false i a' b' := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.mm_eq hx, D.mm_eq hy, D.df_eq hx, D.df_eq hy] at h0 h1 h2 ⊢
  exact D.cell (.moveM h i) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2⟩)

theorem transportN (i : Bool)
    (h0 : D.nm h i a = D.nm h i a')
    (h1 : D.nm (!h) (!i) b = D.nm (!h) (!i) b')
    (h2 : D.df h true i a b = D.df h true i a' b') :
    D.df h true (!i) a b = D.df h true (!i) a' b' := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.nm_eq hx, D.nm_eq hy, D.df_eq hx, D.df_eq hy] at h0 h1 h2 ⊢
  exact D.cell (.moveN h i) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2⟩)

theorem topA
    (h0 : D.pm (!h) true b = D.pm (!h) true b')
    (h1 : b false false = b' false false)
    (h2 : D.df h false false a b = D.df h false false a' b')
    (h3 : D.df h true false a b = D.df h true false a' b') :
    a false false = a' false false := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.pm_eq hx, D.pm_eq hy, D.df_eq hx, D.df_eq hy] at h0 h2 h3
  exact D.cell (.headA h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2,h3⟩)

theorem topB
    (h0 : D.pm (!h) true b = D.pm (!h) true b')
    (h1 : b false false = b' false false)
    (h2 : D.df h false false a b = D.df h false false a' b')
    (h3 : D.df h true false a b = D.df h true false a' b') :
    a true false = a' true false := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.pm_eq hx, D.pm_eq hy, D.df_eq hx, D.df_eq hy] at h0 h2 h3
  exact D.cell (.headB h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2,h3⟩)

theorem firstDiff
    (h0 : D.tm h a b = D.tm h a' b')
    (h1 : D.nm h false a = D.nm h false a') :
    D.df (!h) true false b a = D.df (!h) true false b' a' := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.nm_eq hx, D.nm_eq hy, D.tm_eq hx, D.tm_eq hy, D.back_eq hx, D.back_eq hy] at h0 h1 ⊢
  exact D.cell (.extra h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1⟩)

theorem last
    (h0 : D.mm h false a = D.mm h false a')
    (h1 : D.tm h a b = D.tm h a' b')
    (h2 : a false false = a' false false)
    (h3 : b true false = b' true false) :
    a true false = a' true false := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.mm_eq hx, D.mm_eq hy, D.tm_eq hx, D.tm_eq hy] at h0 h1
  exact D.cell (.lastB h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2,h3⟩)

theorem restoreP (i : Bool)
    (h0 : D.pm h i a = D.pm h i a')
    (h1 : a false i = a' false i)
    (h2 : a true i = a' true i)
    (h3 : a true (!i) = a' true (!i)) :
    a false (!i) = a' false (!i) := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.pm_eq hx, D.pm_eq hy] at h0
  have hm := D.cell (.makeM h (!i)) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,Bool.not_not]
    exact ⟨h0,h1,h2,h3⟩)
  exact D.cell (.undoM h (!i)) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨hm,h3⟩)

theorem oddB
    (h0 : D.nm (!h) true b = D.nm (!h) true b')
    (h1 : b true true = b' true true)
    (h2 : a true false = a' true false) :
    b true false = b' true false := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.nm_eq hx, D.nm_eq hy] at h0
  have ht := D.cell (.makeT h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2⟩)
  exact D.cell (.undoT h) hx hy (by
    simp only [Agree,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨ht,h2⟩)

end NetworkCoding.GroupNetwork.System
