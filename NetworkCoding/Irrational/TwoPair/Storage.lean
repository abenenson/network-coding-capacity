module

public import NetworkCoding.Irrational.TwoPair.Graph

/-! # Storage with unrestricted differences and payloads

The two-site proof is specialized to a dependent alphabet. Only the frames,
masks and helpers have values in X. Differences and payloads may use an arbitrary finite type Aux, with no
cardinality relation to X.
-/

@[expose] public section

noncomputable section

open NetworkCoding.GroupNetwork (Label Request side rule demand Site Tape head path book
  track track_adj track_self same_head odd pair Law PathBounds c push_witness)

namespace NetworkCoding.TwoPair.Storage

open GroupNetwork.Label
open scoped Classical

def Ty (X Aux : Type) : Label → Type
  | DA .. | DB .. | w | v => Aux
  | _ => X

instance {X Aux : Type} [Fintype X] [Fintype Aux] (j : Label) : Fintype (Ty X Aux j) := by
  cases j <;> unfold Ty <;> infer_instance

abbrev Data (X Aux : Type) := (j : Label) → Ty X Aux j

def Agree {X Aux : Type} (r : Request) (x y : Data X Aux) : Prop :=
  ∀ i ∈ info r, x i = y i

def Cell {X Aux : Type} (S : Set (Data X Aux)) : Prop :=
  ∀ r : Request, ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → Agree r x y → x (demand r) = y (demand r)

variable {X Aux : Type}

def site (x : Data X Aux) (h : Bool) : Site X := fun s i =>
  if s then x (B h i) else x (A h i)

def frames (x : Data X Aux) := site x

structure System (X Aux : Type) where
  S : Set (Data X Aux)
  ne : S.Nonempty
  cell : Cell S

namespace System

variable (D : System X Aux)

def Has (h : Bool) (a b : Site X) := ∃ x ∈ D.S, site x h = a ∧ site x (!h) = b

def choose (h : Bool) (a b : Site X) : Data X Aux :=
  if hh : D.Has h a b then hh.choose else D.ne.choose

theorem chosen {h a b} (hh : D.Has h a b) :
    D.choose h a b ∈ D.S ∧ site (D.choose h a b) h = a ∧ site (D.choose h a b) (!h) = b := by
  rw [choose,dite_eq_left hh]
  exact hh.choose_spec

theorem flip {h a b} (hh : D.Has h a b) : D.Has (!h) b a := by
  obtain ⟨x,hx,e,g⟩ := hh
  exact ⟨x,hx,g,by simpa using e⟩

def localAt (h : Bool) (a : Site X) : Data X Aux :=
  if hh : ∃ x ∈ D.S, site x h = a then hh.choose else D.ne.choose

theorem local_spec {x : Data X Aux} (hx : x ∈ D.S) (h : Bool) :
    D.localAt h (site x h) ∈ D.S ∧ site (D.localAt h (site x h)) h = site x h := by
  have hh : ∃ y ∈ D.S, site y h = site x h := ⟨x,hx,rfl⟩
  rw [localAt,dite_eq_left hh]
  exact hh.choose_spec

variable {x y : Data X Aux}

theorem mask_eq (hx : x ∈ D.S) (hy : y ∈ D.S) (h i : Bool) (e : site x h = site y h) :
    x (P h i) = y (P h i) ∧ x (M h i) = y (M h i) ∧ x (N h i) = y (N h i) := by
  have a (j) : x (A h j) = y (A h j) := congrFun (congrFun e false) j
  have b (j) : x (B h j) = y (B h j) := congrFun (congrFun e true) j
  have p (j) : x (P h j) = y (P h j) :=
    D.cell (.makeP h j) hx hy (by simp [Agree,info,a,b])
  refine ⟨p i,D.cell (.makeM h i) hx hy ?_,D.cell (.makeN h i) hx hy ?_⟩ <;>
    simp [Agree,info,side,rule,p,a,b]

def pm (h i : Bool) (a : Site X) : X := D.localAt h a (P h i)
def mm (h i : Bool) (a : Site X) : X := D.localAt h a (M h i)
def nm (h i : Bool) (a : Site X) : X := D.localAt h a (N h i)
def df (h s i : Bool) (a b : Site X) : Aux :=
  if s then (D.choose h a b (DB h i) : Aux) else D.choose h a b (DA h i)
def tm (h : Bool) (a b : Site X) : X := D.choose h a b (T h)

theorem local_eq (hx : x ∈ D.S) (h i : Bool) :
    D.pm h i (site x h) = x (P h i) ∧ D.mm h i (site x h) = x (M h i) ∧
    D.nm h i (site x h) = x (N h i) :=
  D.mask_eq (D.local_spec hx h).1 hx h i (D.local_spec hx h).2

theorem df_eq (hx : x ∈ D.S) (h s i : Bool) :
    D.df h s i (site x h) (site x (!h)) = (if s then (x (DB h i) : Aux) else x (DA h i)) := by
  have e := D.chosen (show D.Has h (site x h) (site x (!h)) from ⟨x,hx,rfl,rfl⟩)
  cases s
  · exact D.cell (.diffA h i) e.1 hx (by
      simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨congrFun (congrFun e.2.1 false) i,congrFun (congrFun e.2.2 false) (!i)⟩)
  · exact D.cell (.diffB h i) e.1 hx (by
      simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
      simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨ha,hb⟩)
  · exact D.cell (.diffB h i) hx hy (by
      simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨ha,hb⟩)

theorem tm_eq (hx : x ∈ D.S) (h : Bool) :
    D.tm h (site x h) (site x (!h)) = x (T h) := by
  have e := D.chosen (show D.Has h (site x h) (site x (!h)) from ⟨x,hx,rfl,rfl⟩)
  have hs (i : Bool) : site (D.choose h (site x h) (site x (!h))) i = site x i := by
    cases h <;> cases i <;> first | exact e.2.1 | exact e.2.2
  exact D.cell (.makeT h) e.1 hx (by
    simp only [Agree,info,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨(D.mask_eq e.1 hx _ _ (hs false)).2.2,congrFun (congrFun (hs false) true) true,
      (D.mask_eq e.1 hx _ _ (hs true)).2.2,congrFun (congrFun (hs true) true) true⟩)

end System

end NetworkCoding.TwoPair.Storage

namespace NetworkCoding.TwoPair.Storage.System

open GroupNetwork.Label

variable {X Aux : Type} (D : System X Aux) {h : Bool} {a b a' b' : Site X}

section

variable {x : Data X Aux}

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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1⟩)

theorem restoreN
    (h0 : D.nm h false a = D.nm h false a')
    (h1 : a true false = a' true false) :
    a true true = a' true true := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.nm_eq hx, D.nm_eq hy] at h0
  exact D.cell (.undoN h) hx hy (by
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1⟩)

theorem restoreT
    (h0 : D.tm h a b = D.tm h a' b')
    (h1 : a true false = a' true false) :
    b true false = b' true false := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.tm_eq hx, D.tm_eq hy] at h0
  exact D.cell (.undoT h) hx hy (by
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨h0,h1,h2,h3⟩)

theorem firstDiff
    (h0 : D.tm h a b = D.tm h a' b')
    (h1 : D.nm h false a = D.nm h false a') :
    D.df (!h) true false b a = D.df (!h) true false b' a' := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.nm_eq hx, D.nm_eq hy, D.tm_eq hx, D.tm_eq hy, D.back_eq hx, D.back_eq hy] at h0 h1 ⊢
  exact D.cell (.extra h) hx hy (by
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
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
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,Bool.not_not]
    exact ⟨h0,h1,h2,h3⟩)
  exact D.cell (.undoM h (!i)) hx hy (by
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨hm,h3⟩)

theorem oddB (he : a = a')
    (h0 : D.nm (!h) true b = D.nm (!h) true b')
    (h1 : b true true = b' true true)
    (h2 : a true false = a' true false) :
    b true false = b' true false := by
  obtain ⟨x,hx,rfl,rfl⟩ := e
  obtain ⟨y,hy,rfl,rfl⟩ := e'
  simp only [D.nm_eq hx, D.nm_eq hy] at h0
  have h₃ := (D.mask_eq hx hy h true he).2.2
  have h₄ : x (B h true) = y (B h true) := congrFun (congrFun he true) true
  change x (B (!h) true) = y (B (!h) true) at h1
  have ht := D.cell (.makeT h) hx hy (by
    simp only [Agree,info,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    cases h
    · exact ⟨h₃,h₄,h0,h1⟩
    · exact ⟨h0,h1,h₃,h₄⟩)
  exact D.cell (.undoT h) hx hy (by
    simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨ht,h2⟩)

end NetworkCoding.TwoPair.Storage.System

namespace NetworkCoding.TwoPair.Storage

variable {X Aux : Type}

namespace System

variable (D : System X Aux)

def Fits (n : ℕ) (z : Tape X) : Prop :=
  ∀ d, d < n → D.Has (odd (d+1)) (z (d+1)) (z d)

def evidence (n : ℕ) (s : Bool) (z : Tape X) : Fin n → Aux :=
  fun d => D.df (odd (d.val+1)) s (track n (d.val+1)) (z (d.val+1)) (z d)

variable {D} {n : ℕ} {z z' : Tape X}

theorem Fits.back (hz : D.Fits (n+1) z) :
    D.Has (odd n) (z n) (z (n+1)) := by simpa using D.flip (hz n (by omega))

theorem Fits.localSite (hz : D.Fits (n+1) z) {d : ℕ} (hd : d ≤ n) :
    D.Has (odd d) (z d) (z (d+1)) := by simpa using D.flip (hz d (by omega))

theorem Fits.diff {s : Bool} (hz : D.Fits n z) (hz' : D.Fits n z')
    (e : path n s z = path n s z') : D.evidence n s z = D.evidence n s z' := by
  funext d
  apply D.diff_pair (hz d d.isLt) (hz' d d.isLt)
  · exact congrFun e ⟨d+1,by omega⟩
  · simpa [path] using congrFun e ⟨d,by omega⟩

variable (D)

/-- Masks, retained opposite B frames, and the two unused initial frames. -/
def restP (n : ℕ) (z : Tape X) :=
  ((fun d : Fin (n+1) => D.pm (odd d) (track (n+1) d) (z d)),
   (fun d : Fin (n+1) => z d true (track n d)), z (n+1) false true,z (n+1) true true)

/-- M and N masks, retained opposite A frames, backward T and three unused frames. -/
def restM (n : ℕ) (z : Tape X) :=
  ((fun d : Fin (n+1) => D.mm (odd d) (track n d) (z d)),
   (fun d : Fin (n+1) => D.nm (odd d) (track n d) (z d)),
   (fun d : Fin (n+1) => z d false (!track n d)),
   D.tm (odd n) (z n) (z (n+1)), z (n+1) false false,z (n+1) false true,z (n+1) true true)

variable {D} (hz : D.Fits (n+1) z) (hz' : D.Fits (n+1) z')
include hz hz'

theorem regenerateP (ha : path (n+1) false z = path (n+1) false z')
    (hb : path (n+1) true z = path (n+1) true z')
    (hr : D.restP n z = D.restP n z') : book (n+1) z = book (n+1) z' := by
  simp only [restP, Prod.mk.injEq] at hr
  funext d
  by_cases hd : d.val = n+1
  · have e := same_head ha
    have f := same_head hb
    unfold book
    rw [hd]
    funext s i
    cases s <;> cases i
    · exact e
    · exact hr.2.2.1
    · exact f
    · exact hr.2.2.2
  have h : d.val ≤ n := by omega
  have a : z d false (track (n+1) d) = z' d false (track (n+1) d) := congrFun ha d
  have b : z d true (track (n+1) d) = z' d true (track (n+1) d) := congrFun hb d
  have c : z d true (!track (n+1) d) = z' d true (!track (n+1) d) := by
    simpa using congrFun hr.2.1 ⟨d,Nat.lt_succ_of_le h⟩
  have g := D.restoreP (hz.localSite h) (hz'.localSite h) _
    (congrFun hr.1 ⟨d,Nat.lt_succ_of_le h⟩) a b c
  funext s i
  unfold book
  cases ht : track (n+1) d <;> rw [ht] at a b c g <;> cases s <;> cases i <;> assumption

theorem regenerateM (hb : path n true z = path n true z')
    (hr : D.restM n z = D.restM n z') : book (n+1) z = book (n+1) z' := by
  simp only [restM, Prod.mk.injEq] at hr
  obtain ⟨hm,hn,ha,ht,hu,hv,hw⟩ := hr
  have src (d : ℕ) (h : d ≤ n) : z d true (track n d) = z' d true (track n d) :=
    congrFun hb ⟨d,Nat.lt_succ_of_le h⟩
  funext d
  by_cases hd : d.val = n+1
  · have e := D.restoreT hz.back hz'.back ht (same_head hb)
    unfold book
    rw [hd]
    funext s i
    cases s <;> cases i <;> assumption
  have h : d.val ≤ n := by omega
  let t : Fin (n+1) := ⟨d,Nat.lt_succ_of_le h⟩
  have b := src d h
  have a := D.restoreM (hz.localSite h) (hz'.localSite h) _ (congrFun hm t) b
  have c : z d false (!track n d) = z' d false (!track n d) := congrFun ha t
  have f : z d true (!track n d) = z' d true (!track n d) := by
    have nn : D.nm (odd d) (track n d) (z d) = D.nm (odd d) (track n d) (z' d) := congrFun hn t
    cases hi : track n d <;> rw [hi] at nn b
    · exact D.restoreN (hz.localSite h) (hz'.localSite h) nn b
    · have hlt : d.val < n := by
        by_contra! he
        rw [show d.val = n by omega, track_self] at hi
        contradiction
      have prev := src (d+1) hlt
      rw [track_adj,hi] at prev
      let u : Fin (n+1) := ⟨d.val+1,by omega⟩
      have p : track n u = false := by simp [u,hi]
      have a₀ := D.restoreM (hz.localSite hlt) (hz'.localSite hlt) false
        (by exact (show D.mm (odd u) false (z u) = D.mm (odd u) false (z' u) by rw [← p]; exact congrFun hm u)) prev
      have b₁ := D.restoreN (hz.localSite hlt) (hz'.localSite hlt)
        (by exact (show D.nm (odd u) false (z u) = D.nm (odd u) false (z' u) by rw [← p]; exact congrFun hn u)) prev
      have a₁ : z u false true = z' u false true := by simpa only [p,Bool.not_false] using congrFun ha u
      have full : z (d.val+1) = z' (d.val+1) := by
        funext s i
        cases s <;> cases i <;> assumption
      apply D.oddB (hz d (by omega)) (hz' d (by omega)) full _ b prev
      simpa using nn
  funext s i
  unfold book
  cases hi : track n d <;> rw [hi] at a b c f <;> cases s <;> cases i <;> assumption

end System

end NetworkCoding.TwoPair.Storage

namespace NetworkCoding.TwoPair.Storage.System

variable {X Aux : Type} {D : System X Aux} {n : ℕ} {z z' : Tape X}
  (hz : D.Fits (n+1) z) (hz' : D.Fits (n+1) z')
include hz hz'

theorem evidenceP
    (ha : D.evidence (n+1) false z = D.evidence (n+1) false z')
    (hb : D.evidence (n+1) true z = D.evidence (n+1) true z')
    (hr : D.restP n z = D.restP n z') :
    D.evidence n false z = D.evidence n false z' := by
  have pm := (Prod.mk.inj hr).1
  funext d
  have e := D.transportP (hz d (by omega)) (hz' d (by omega)) (track (n+1) (d.val+1))
    (congrFun pm ⟨d.val+1,by omega⟩) (by simpa using congrFun pm d.castSucc)
    (congrFun ha d.castSucc) (congrFun hb d.castSucc)
  simpa [evidence] using e

theorem decodeP
    (ha : D.evidence (n+1) false z = D.evidence (n+1) false z')
    (hb : D.evidence (n+1) true z = D.evidence (n+1) true z')
    (hr : D.restP n z = D.restP n z') (ht : head n false z = head n false z') :
    head (n+1) false z = head (n+1) false z' ∧ head (n+1) true z = head (n+1) true z' := by
  have pm := congrFun (Prod.mk.inj hr).1 (Fin.last n)
  have da := congrFun ha (Fin.last n)
  have db := congrFun hb (Fin.last n)
  simp only [evidence,Fin.val_last,track_self] at da db
  have ep : D.pm (!odd (n+1)) true (z n) = D.pm (!odd (n+1)) true (z' n) := by simpa using pm
  exact ⟨D.topA (hz n (by omega)) (hz' n (by omega)) ep ht da db,
    D.topB (hz n (by omega)) (hz' n (by omega)) ep ht da db⟩

theorem evidenceM
    (hb : D.evidence n true z = D.evidence n true z')
    (hr : D.restM n z = D.restM n z') :
    D.evidence n false z = D.evidence n false z' ∧
    D.evidence (n+1) true z = D.evidence (n+1) true z' := by
  simp only [restM,Prod.mk.injEq] at hr
  obtain ⟨hm,hn,_,ht,_⟩ := hr
  constructor
  · funext d
    exact D.transportM (hz d (by omega)) (hz' d (by omega)) (track n (d.val+1))
      (congrFun hm ⟨d.val+1,by omega⟩) (by simpa using congrFun hm d.castSucc)
      (congrFun hb d)
  · funext d
    by_cases he : d.val = n
    · have e := D.firstDiff hz.back hz'.back ht (by simpa using congrFun hn (Fin.last n))
      simpa [evidence,he] using e
    have hd : d.val < n := by omega
    have e := D.transportN (hz d d.isLt) (hz' d d.isLt) (track n (d.val+1))
      (congrFun hn ⟨d.val+1,by omega⟩) (by simpa using congrFun hn d)
      (congrFun hb ⟨d,hd⟩)
    simpa [evidence] using e

theorem decodeM (hr : D.restM n z = D.restM n z') (ha : head n false z = head n false z')
    (hb : head (n+1) true z = head (n+1) true z') : head n true z = head n true z' := by
  simp only [restM,Prod.mk.injEq] at hr
  exact D.last hz.back hz'.back (by simpa using congrFun hr.1 (Fin.last n)) hr.2.2.2.1 ha hb

end NetworkCoding.TwoPair.Storage.System

namespace NetworkCoding.TwoPair.Storage

open Real

variable {X Aux Ω : Type} [Fintype X] [Fintype Aux] [Fintype Ω]

namespace System

variable (D : System X Aux) (P : Law Ω) (Z : Ω → Tape X)

def pc (n : ℕ) (s : Bool) :=
  P.cost (head n s ∘ Z) (D.evidence n s ∘ Z)

structure Interval (n : ℕ) (ε : ℝ) : Prop where
  unit : P.unit = log (Fintype.card X)
  fits : ∀ x, 0 < P.p x → D.Fits n (Z x)
  lower : 4 * (n + 1 : ℝ) - n * ε ≤ P.E (book n ∘ Z)

variable {D P Z} {n : ℕ} {ε : ℝ} (w : D.Interval P Z (n+1) ε)

theorem pc_nn : 0 ≤ D.pc P Z n true := P.cost_nn _ _

include w

theorem Interval.pcost (s : Bool) : D.pc P Z (n+1) s ≤ 1 :=
  (P.cost_le _ _).trans (P.word _ w.unit)

omit [Fintype Aux] in
theorem Interval.restP_le :
    P.E (D.restP n ∘ Z) ≤ 2 * (n : ℝ) + 4 := by
  have h := P.words (D.restP n ∘ Z) w.unit (n+1+(n+1+(1+1))) (by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,pow_one])
  push_cast at h
  linarith

omit [Fintype Aux] in
theorem Interval.restM_le :
    P.E (D.restM n ∘ Z) ≤ 3 * (n : ℝ) + 7 := by
  have h := P.words (D.restM n ∘ Z) w.unit (n+1+(n+1+(n+1+(1+(1+(1+1)))))) (by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,pow_one])
  push_cast at h
  linarith

omit [Fintype Aux] in
theorem Interval.path_knows (s : Bool) :
    P.Knows (path (n+1) s ∘ Z)
      (pair (head (n+1) s ∘ Z) (D.evidence (n+1) s ∘ Z)) :=
  fun _ _ hx hy e => Prod.ext (same_head e) ((w.fits _ hx).diff (w.fits _ hy) e)

theorem Interval.forward_price {price : ℝ}
    (dec : P.E (pair
      (pair (head (n+1) false ∘ Z) (D.evidence (n+1) false ∘ Z))
      (pair (pair (head (n+1) true ∘ Z) (D.evidence (n+1) true ∘ Z)) (D.restP n ∘ Z))) ≤
      P.E (pair (D.evidence (n+1) false ∘ Z) (pair (D.evidence (n+1) true ∘ Z)
        (D.restP n ∘ Z))) + price) :
    D.pc P Z (n+1) false + D.pc P Z (n+1) true ≤ price + (n + 1 : ℝ) * ε := by
  have h := P.two_sources (book (n+1) ∘ Z) _ _ _ _ _ _ (D.restP n ∘ Z)
    (price := price) (w.path_knows false) (w.path_knows true)
    (by
      intro x y hx hy ha hb
      exact regenerateP (w.fits _ hx) (w.fits _ hy) ha (Prod.mk.inj hb).1 (Prod.mk.inj hb).2)
    dec
  have h₁ := P.block (path (n+1) true ∘ Z) w.unit
  have h₂ := P.block (path (n+1) false ∘ Z) w.unit
  have hl := w.lower
  push_cast at h₁ h₂ hl
  unfold pc at *
  linarith [w.restP_le]

theorem Interval.forward :
    D.pc P Z (n+1) false + D.pc P Z (n+1) true ≤ D.pc P Z n false + (n + 1 : ℝ) * ε := by
  apply w.forward_price
  apply P.recover
  · intro x y hx hy e
    simp only [pair,Prod.mk.injEq] at e
    exact evidenceP (w.fits _ hx) (w.fits _ hy) e.1 e.2.1 e.2.2
  · intro x y hx hy e a
    simp only [pair,Prod.mk.injEq] at e ⊢
    have t := decodeP (w.fits _ hx) (w.fits _ hy) e.1 e.2.1 e.2.2 a
    exact ⟨⟨t.1,e.1⟩,⟨t.2,e.2.1⟩,e.2.2⟩

theorem Interval.backward :
    D.pc P Z n true ≤ D.pc P Z n false + D.pc P Z (n+1) true + (n + 1 : ℝ) * ε := by
  let B := pair (D.evidence n true ∘ Z) (D.restM n ∘ Z)
  let A := head n false ∘ Z
  let T := head (n+1) true ∘ Z
  have ev : P.Knows B (D.evidence n false ∘ Z) ∧
      P.Knows B (D.evidence (n+1) true ∘ Z) := by
    constructor <;> intro x y hx hy e <;>
      have t := evidenceM (w.fits _ hx) (w.fits _ hy) (Prod.mk.inj e).1 (Prod.mk.inj e).2
    · exact t.1
    · exact t.2
  have hA : P.E (pair B A) ≤ P.E B + D.pc P Z n false :=
    P.recover B _ _ _ ev.1 (fun _ _ _ _ a b => Prod.ext a b)
  have h := P.one_source (book (n+1) ∘ Z) (path n true ∘ Z) (head n true ∘ Z)
    (D.evidence n true ∘ Z) (D.restM n ∘ Z) (price := D.pc P Z n false + D.pc P Z (n+1) true)
    (by
      intro x y hx hy e
      have r : D.Fits n (Z x) := fun d hd => w.fits _ hx d (by omega)
      have t : D.Fits n (Z y) := fun d hd => w.fits _ hy d (by omega)
      exact Prod.ext (same_head e) (r.diff t e))
    (fun _ _ hx hy => regenerateM (w.fits _ hx) (w.fits _ hy))
    (by
      rw [← add_assoc]
      refine le_trans ?_ (add_le_add_left hA _)
      apply P.recover
      · exact fun _ _ hx hy e => ev.2 hx hy (Prod.mk.inj e).1
      · intro x y hx hy e hb
        simp only [pair,Prod.mk.injEq,B] at e ⊢
        exact ⟨⟨decodeM (w.fits _ hx) (w.fits _ hy) e.1.2 e.2 hb,e.1.1⟩,e.1.2⟩)
  have h₁ := P.block (path n true ∘ Z) w.unit
  have hl := w.lower
  push_cast at h₁ hl
  unfold pc at *
  linarith [w.restM_le]

end System

end NetworkCoding.TwoPair.Storage

namespace NetworkCoding.TwoPair.Storage

open Entropy Real
open scoped Classical

variable {X Aux Ω α β : Type} [Fintype X] [Fintype Aux] [Fintype Ω]

abbrev InputLaw (X Aux : Type) [Fintype X] [Fintype Aux] := Law (Data X Aux)

def deficit (Q : InputLaw X Aux) := 8 - Q.E frames

def tape (x : Data X Aux) : Tape X := fun n => site x (odd n)

namespace System

variable (D : System X Aux) (Q : InputLaw X Aux)

structure Based : Prop where
  unit : Q.unit = log (Fintype.card X)
  supp : ∀ x, 0 < Q.p x → x ∈ D.S

structure Window (n : ℕ) where
  Ω : Type
  [ft : Fintype Ω]
  P : Law Ω
  Z : Ω → Tape X
  ok : D.Interval P Z n (deficit Q)
  top : push (fun x => Z x n) P.p = push (fun x => site x (odd n)) Q.p

attribute [instance] Window.ft

variable {D Q} {n : ℕ}

theorem Based.initial (b : D.Based Q) : D.Interval Q tape 1 (deficit Q) := by
  refine ⟨b.unit,?_,?_⟩
  · intro x hx d hd
    exact ⟨x,b.supp _ hx,rfl,by simp [tape]⟩
  · have h : Q.Knows (book 1 ∘ (tape (Aux := Aux))) frames := by
      intro x y _ _ e
      funext i
      cases i
      · exact congrFun e 0
      · exact congrFun e 1
    unfold deficit
    push_cast
    linarith [Q.mono h]

def Based.start (b : D.Based Q) : D.Window Q 1 where
  Ω := Data X Aux
  P := Q
  Z := tape
  ok := b.initial
  top := rfl

abbrev Pages (X : Type) (n : ℕ) := Fin (n+1) → Site X
abbrev Extension (X : Type) (n : ℕ) := Pages X n × (Bool → Site X)

def prepend (n : ℕ) (s : Extension X n) (d : ℕ) : Site X :=
  if hd : d ≤ n then s.1 ⟨d,Nat.lt_succ_of_le hd⟩ else s.2 (odd (n+1))

omit [Fintype X] [Fintype Aux] in
theorem prefix_book (n : ℕ) (s : Extension X n) : book n (prepend n s) = s.1 := by
  funext d
  simp [book,prepend, Nat.le_of_lt_succ d.isLt]

def endSite (n : ℕ) (s : Pages X n) := s (Fin.last n)
def matchSite (n : ℕ) (s : Bool → Site X) := s (odd n)

omit [Fintype X] [Fintype Aux] in
theorem prepend_recovers {s t : Extension X n}
    (hs : endSite n s.1 = matchSite n s.2)
    (ht : endSite n t.1 = matchSite n t.2)
    (he : book (n+1) (prepend n s) = book (n+1) (prepend n t)) : s = t := by
  have h₁ : s.1 = t.1 := by
    funext d
    simpa [book,prepend, Nat.le_of_lt_succ d.isLt] using congrFun he d.castSucc
  have h₂ : s.2 (odd n) = t.2 (odd n) := hs.symm.trans ((congrArg (endSite n) h₁).trans ht)
  have h₃ : s.2 (!odd n) = t.2 (!odd n) := by
    simpa [book,prepend] using congrFun he (Fin.last (n+1))
  apply Prod.ext h₁
  funext i
  cases e : odd n <;> rw [e] at h₂ h₃ <;> cases i <;> assumption

theorem extend (b : D.Based Q) (W : D.Window Q n) :
    ∃ V : D.Window Q (n+1), push (book n ∘ V.Z) V.P.p = push (book n ∘ W.Z) W.P.p := by
  let p := push (book n ∘ W.Z) W.P.p
  let q := push frames Q.p
  have hp := push_nonneg (book n ∘ W.Z) W.P.nn
  have hq := push_nonneg frames Q.nn
  have hm : ∑ a, p a = 1 := (mass_push _ _).trans W.P.mass
  have he : push (endSite n) p = push (matchSite n) q := by
    unfold p q
    rw [push_comp,push_comp]
    exact W.top
  let P : Law (Extension X n) := {
    p := glue (endSite n) (matchSite n) p q
    nn := glue_nonneg hp hq
    mass := mass_glue hp hm he
    unit := Q.unit
    pos := Q.pos }
  have left : push Prod.fst P.p = p := push_fst_glue hp he
  have right : push Prod.snd P.p = q := push_snd_glue hq he
  have agree (s : Extension X n) (hs : 0 < P.p s) :
      endSite n s.1 = matchSite n s.2 := glue_agree hs
  have ok : D.Interval P (prepend n) (n+1) (deficit Q) := by
    refine ⟨b.unit,?_,?_⟩
    · intro s hs d hd
      by_cases h : d < n
      · have hpos : 0 < p s.1 := left ▸ hs.trans_le (le_push Prod.fst P.nn s)
        obtain ⟨x,hx,hxx⟩ := push_witness _ hpos
        have h₁ : s.1 ⟨d+1,by omega⟩ = W.Z x (d+1) := congrFun hxx.symm _
        have h₂ : s.1 ⟨d,by omega⟩ = W.Z x d := congrFun hxx.symm _
        rw [prepend,prepend,dite_eq_left (show d+1 ≤ n by omega),dite_eq_left h.le,h₁,h₂]
        exact W.ok.fits x hx d h
      · have hpos : 0 < q s.2 := right ▸ hs.trans_le (le_push Prod.snd P.nn s)
        obtain ⟨x,hx,hxx⟩ := push_witness _ hpos
        have e : s.1 (Fin.last n) = site x (odd n) :=
          (agree s hs).trans (congrFun hxx.symm _)
        have g : s.2 (odd (n+1)) = site x (odd (n+1)) := congrFun hxx.symm _
        rw [show d = n by omega]
        refine ⟨x,b.supp x hx,by simp only [prepend, Nat.not_succ_le_self, ↓reduceDIte,g],?_⟩
        simpa [prepend,Fin.last] using e.symm
    · have hf : P.Knows (book (n+1) ∘ prepend n) id :=
        fun s t hs ht => prepend_recovers (agree s hs) (agree t ht)
      rw [P.full _ hf]
      change _ ≤ H (glue (endSite n) (matchSite n) p q) / Q.unit
      rw [H_glue hp hq he,sub_div,add_div]
      have hu : W.P.unit = Q.unit := W.ok.unit.trans b.unit.symm
      have hw : 4 * (n+1 : ℝ) - n * deficit Q ≤ H p / Q.unit := by
        rw [← hu]; exact W.ok.lower
      have hs : H (push (endSite n) p) / Q.unit ≤ 4 := by
        rw [he,show q = push frames Q.p from rfl,push_comp]
        exact Q.site _ b.unit
      have hq' : H q / Q.unit = 8 - deficit Q := by simp [deficit,Law.E,q]
      push_cast
      linarith
  have top : push (fun s => prepend n s (n+1)) P.p = push (fun x => site x (odd (n+1))) Q.p := by
    rw [show (fun s : Extension X n => prepend n s (n+1)) =
      matchSite (n+1) ∘ Prod.snd by ext; simp [prepend,matchSite]]
    rw [← push_comp,right,show q = push frames Q.p from rfl,push_comp]
    rfl
  refine ⟨⟨_,P,prepend n,ok,top⟩,?_⟩
  change push (book n ∘ prepend n) P.p = p
  rw [show (book n ∘ prepend n : Extension X n → _) = Prod.fst from funext (prefix_book n)]
  exact left

end System

end NetworkCoding.TwoPair.Storage

namespace NetworkCoding.TwoPair.Storage.System

open Entropy Real
open scoped Classical

variable {X Aux : Type} [Fintype X] [Fintype Aux] {D : System X Aux} {Q : InputLaw X Aux}

def Based.windows (b : D.Based Q) : (n : ℕ) → D.Window Q (n+1)
  | 0 => b.start
  | n+1 => (extend b (b.windows n)).choose

def Based.price (b : D.Based Q) (n : ℕ) (s : Bool) :=
  D.pc (b.windows n).P (b.windows n).Z (n+1) s

private def fromBook (n : ℕ) (z : Pages X n) (d : ℕ) : Site X :=
  if h : d ≤ n then z ⟨d,Nat.lt_succ_of_le h⟩ else z 0

private theorem from_book_cost {Ω : Type} [Fintype Ω] (P : Law Ω) (Z : Ω → Tape X)
    (n : ℕ) (s : Bool) :
    D.pc P Z n s =
      H (push (pair (head n s ∘ fromBook n) (D.evidence n s ∘ fromBook n))
        (push (book n ∘ Z) P.p)) / P.unit -
      H (push (D.evidence n s ∘ fromBook n) (push (book n ∘ Z) P.p)) / P.unit := by
  have h : (D.evidence n s ∘ fromBook n) ∘ (book n ∘ Z) = D.evidence n s ∘ Z := by
    funext x d
    simp [evidence,fromBook,book,show d.val+1 ≤ n from d.isLt,d.isLt.le]
  have a : (head n s ∘ fromBook n) ∘ (book n ∘ Z) = head n s ∘ Z := by
    funext x
    simp [head,fromBook,book]
  rw [push_comp,push_comp,h]
  have e : pair (head n s ∘ fromBook n) (D.evidence n s ∘ fromBook n) ∘ (book n ∘ Z) =
      pair (head n s ∘ Z) (D.evidence n s ∘ Z) :=
    funext fun x => Prod.ext (congrFun a x) (congrFun h x)
  rw [e]
  rfl

theorem Based.suffix (b : D.Based Q) (n : ℕ) (s : Bool) :
    D.pc (b.windows (n+1)).P (b.windows (n+1)).Z (n+1) s = b.price n s := by
  have h : push (book (n+1) ∘ (b.windows (n+1)).Z) (b.windows (n+1)).P.p =
      push (book (n+1) ∘ (b.windows n).Z) (b.windows n).P.p := by
    rw [Based.windows]
    exact (extend b (b.windows n)).choose_spec
  unfold price
  rw [from_book_cost,from_book_cost,h,(b.windows (n+1)).ok.unit,(b.windows n).ok.unit]

theorem Based.first (b : D.Based Q) (n : ℕ) :
    b.price (n+1) false + b.price (n+1) true ≤
      b.price n false + ((n : ℝ) + 1 + 1) * deficit Q := by
  have h := (b.windows (n+1)).ok.forward
  rw [b.suffix,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem Based.second (b : D.Based Q) (n : ℕ) :
    b.price n true ≤ b.price n false + b.price (n+1) true + ((n : ℝ) + 1 + 1) * deficit Q := by
  have h := (b.windows (n+1)).ok.backward
  rw [b.suffix,b.suffix,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem Based.deficit_nn (b : D.Based Q) : 0 ≤ deficit Q := by
  have h := Q.words frames b.unit 8 (by simp [Site,← pow_mul])
  norm_num at h
  exact sub_nonneg.mpr h

end NetworkCoding.TwoPair.Storage.System

namespace NetworkCoding.TwoPair.Storage

open GroupNetwork.Label
open scoped Classical

variable {X Aux : Type} [Fintype X] [Fintype Aux]

def letter (i : Label) (x : Data X Aux) := x i

def payload (Q : InputLaw X Aux) := Q.cost (letter w) frames

namespace System.Based

variable {D : System X Aux} {Q : InputLaw X Aux} (b : D.Based Q)
include b

theorem fromI : Q.Knows (letter I) (letter w) := by
  intro x y hx hy e
  exact D.cell .fromI (b.supp _ hx) (b.supp _ hy) (by simpa [Agree,info,side,rule,letter] using e)

theorem fromJ : Q.Knows (letter J) (letter w) := by
  intro x y hx hy e
  exact D.cell .fromJ (b.supp _ hx) (b.supp _ hy) (by simpa [Agree,info,side,rule,letter] using e)

theorem payload_le : payload Q ≤ 1 :=
  ((Q.cost_le _ _).trans (Q.mono b.fromI)).trans (Q.word _ b.unit)

theorem boundaryP :
    D.pc Q tape 1 false + D.pc Q tape 1 true ≤ 1 - payload Q + deficit Q := by
  have t := b.initial
  suffices h : D.pc Q tape 1 false + D.pc Q tape 1 true ≤
      1 - payload Q + ((0 : ℕ) + 1 : ℝ) * deficit Q by simpa using h
  apply t.forward_price
  let E := pair (D.evidence 1 false ∘ (tape (Aux := Aux)))
    (pair (D.evidence 1 true ∘ (tape (Aux := Aux))) (D.restP 0 ∘ (tape (Aux := Aux))))
  let U := pair (pair (head 1 false ∘ (tape (Aux := Aux))) (D.evidence 1 false ∘ (tape (Aux := Aux))))
    (pair (pair (head 1 true ∘ (tape (Aux := Aux))) (D.evidence 1 true ∘ (tape (Aux := Aux)))) (D.restP 0 ∘ (tape (Aux := Aux))))
  have h : Q.Joint E (letter J) (pair (letter w) U) := by
    intro x y hx hy e hj
    have hw := b.fromJ hx hy hj
    simp only [E,pair,Prod.mk.injEq] at e
    have hp := congrFun (Prod.mk.inj e.2.2).1 0
    change D.pm false true (site x false) = D.pm false true (site y false) at hp
    rw [D.pm_eq (b.supp x hx), D.pm_eq (b.supp y hy)] at hp
    have ha := D.cell .padP (b.supp x hx) (b.supp y hy) (by
      simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨hj,hp⟩)
    have hh := decodeP (t.fits _ hx) (t.fits _ hy) e.1 e.2.1 e.2.2 ha
    simp only [U,pair,Prod.mk.injEq]
    exact ⟨hw,⟨hh.1,e.1⟩,⟨hh.2,e.2.1⟩,e.2.2⟩
  have hu : Q.Knows frames U := by
    intro x y _ _ e
    have ht : tape x = tape y := funext fun n => congrFun e (odd n)
    simp only [U,pair,Function.comp_apply,ht]
  have lower := Q.conditioned (letter w) frames U hu
  have upper := Q.combine E (letter J) _ h
  change Q.E U ≤ Q.E E + (1 - payload Q)
  unfold payload
  unfold Law.cost at *
  linarith [Q.word (letter J) b.unit]

theorem boundaryM :
    payload Q ≤ 1 - payload Q + D.pc Q tape 1 true + deficit Q := by
  let R := D.restM 0 ∘ (tape (Aux := Aux))
  let Y : (Data X Aux) → X := head 0 true ∘ (tape (Aux := Aux))
  let B := pair Y R
  let C := pair R (letter I)
  let A := pair C (letter J)
  have t := b.initial
  have hrec : Q.Knows B frames := by
    intro x y hx hy e
    have he := regenerateM (t.fits _ hx) (t.fits _ hy)
      (by
        funext d
        have hd : d = 0 := by omega
        subst d
        exact (Prod.mk.inj e).1)
      (Prod.mk.inj e).2
    funext i
    cases i
    · exact congrFun he 0
    · exact congrFun he 1
  have hfr : Q.Knows frames B := by
    intro x y _ _ e
    have ht : tape x = tape y := funext fun n => congrFun e (odd n)
    simp only [B,Y,R,pair,Function.comp_apply,ht]
  have hB := Q.mono hrec
  have hw := Q.conditioned (letter w) frames B hfr
  have lower : 8 - deficit Q + payload Q ≤ Q.E (pair (letter w) B) := by
    unfold deficit payload
    unfold Law.cost at *
    linarith
  have hC : Q.E C ≤ 7 + 1 := by
    have hr : Q.E R ≤ 7 := by simpa using t.restM_le
    exact (Q.subadd R (letter I)).trans (add_le_add hr (Q.word _ b.unit))
  have hA : Q.E A + Q.E (letter w) ≤ Q.E C + Q.E (letter J) :=
    Q.overlap C (letter J) _ _ (fun _ _ hx hy e => b.fromI hx hy (Prod.mk.inj e).2)
      b.fromJ (fun _ _ _ _ e f => Prod.ext e f)
  have he : Q.Knows A (D.evidence 1 true ∘ (tape (Aux := Aux))) := by
    intro x y hx hy e
    have hr := (Prod.mk.inj (Prod.mk.inj e).1).1
    exact (evidenceM (t.fits _ hx) (t.fits _ hy) (Subsingleton.elim _ _) hr).2
  have hd : Q.Joint A (head 1 true ∘ (tape (Aux := Aux))) (pair (letter w) B) := by
    intro x y hx hy e hb
    simp only [A,C,pair,Prod.mk.injEq] at e
    have hm := (Prod.mk.inj e.1.1).1
    have hm' := congrFun hm 0
    change D.mm false false (site x false) = D.mm false false (site y false) at hm'
    rw [D.mm_eq (b.supp x hx),D.mm_eq (b.supp y hy)] at hm'
    have ha := D.cell .padM (b.supp x hx) (b.supp y hy) (by
      simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨e.2,e.1.2,hm'⟩)
    have hy0 := decodeM (t.fits _ hx) (t.fits _ hy) e.1.1 ha hb
    exact Prod.ext (b.fromI hx hy e.1.2) (Prod.ext hy0 e.1.1)
  have upper := Q.recover _ _ _ _ he hd
  have hwp : payload Q ≤ Q.E (letter w) := Q.cost_le _ _
  unfold pc
  linarith [Q.word (letter J) b.unit]

def sequence (b : D.Based Q) (s : Bool) : ℕ → ℝ
  | 0 => if s then payload Q else 1 - payload Q
  | n+1 => b.price n s

theorem pathBounds : PathBounds (payload Q) (deficit Q) (b.sequence false) (b.sequence true) where
  deficit := b.deficit_nn
  startA := rfl
  startB := rfl
  lower
    | 0 => sub_nonneg.mpr b.payload_le
    | _+1 => Law.cost_nn _ _ _
  upper
    | 0 => b.payload_le
    | n+1 => (b.windows n).ok.pcost true
  first := by
    rintro (_|n)
    · simp only [Nat.cast_zero,zero_add,one_mul]
      exact b.boundaryP
    · rw [Nat.cast_succ]
      exact b.first n
  second := by
    rintro (_|n)
    · simp only [Nat.cast_zero,zero_add,one_mul]
      exact b.boundaryM
    · rw [Nat.cast_succ]
      exact b.second n

end System.Based

end NetworkCoding.TwoPair.Storage

namespace NetworkCoding.TwoPair.Storage

open GroupNetwork.Label Entropy Real
open scoped Classical

namespace System

variable {X Aux : Type} (D : System X Aux) {x y : Data X Aux}

/-- The frames and the two payloads determine the entire assignment. -/
theorem complete (hx : x ∈ D.S) (hy : y ∈ D.S) (hf : frames x = frames y)
    (hw : x w = y w) (hv : x v = y v) : x = y := by
  have hs (h : Bool) : site x h = site y h := congrFun hf h
  have ha (h i : Bool) : x (A h i) = y (A h i) := congrFun (congrFun (hs h) false) i
  have hb (h i : Bool) : x (B h i) = y (B h i) := congrFun (congrFun (hs h) true) i
  funext d
  cases d with
  | A h i => exact ha h i
  | B h i => exact hb h i
  | P h i => exact (D.mask_eq hx hy h i (hs h)).1
  | M h i => exact (D.mask_eq hx hy h i (hs h)).2.1
  | N h i => exact (D.mask_eq hx hy h i (hs h)).2.2
  | DA h i =>
    exact D.cell (.diffA h i) hx hy (by simp [Agree,info,side,rule,ha])
  | DB h i =>
    exact D.cell (.diffB h i) hx hy (by simp [Agree,info,side,rule,hb])
  | T h => rw [← D.tm_eq hx h,← D.tm_eq hy h,hs h,hs (!h)]
  | w => exact hw
  | v => exact hv
  | I => exact D.cell .makeI hx hy (by simp [Agree,info,ha,hb,hw,hv])
  | J => exact D.cell .makeJ hx hy (by simp [Agree,info,ha,hb,hw,hv])
  | V i => exact D.cell (.makeV i) hx hy (by simp [Agree,info,ha,hb,hw,hv])

namespace Based

variable [Fintype X] [Fintype Aux] {D} {Q : InputLaw X Aux} (b : D.Based Q)
include b

theorem common (i : Bool) :
    Q.Knows (pair frames (letter (V i))) (pair frames (letter v)) := by
  intro x y hx hy h
  obtain ⟨hf,hv⟩ := Prod.mk.inj h
  exact Prod.ext hf (D.cell (.fromV i) (b.supp _ hx) (b.supp _ hy)
    (by simpa [Agree,info,side,rule,letter] using hv))

theorem payoff :
    2 * (Q.E id - (8 - deficit Q)) ≤ 2 + payload Q := by
  have h₁ := Q.overlap _ _ _ id (b.common false) (b.common true) (by
    intro x y hx hy e₀ e₁
    have hv := (Prod.mk.inj (b.common false hx hy e₀)).2
    apply D.complete (b.supp _ hx) (b.supp _ hy) (Prod.mk.inj e₀).1 _ hv
    exact D.cell .bothV (b.supp _ hx) (b.supp _ hy) (by
      simp only [Agree,info,side,rule,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨(Prod.mk.inj e₀).2,(Prod.mk.inj e₁).2⟩))
  have h₂ := Q.recover (pair frames (letter v)) (letter w) frames id
    (fun _ _ _ _ e => (Prod.mk.inj e).1)
    (fun _ _ hx hy e hw => D.complete (b.supp _ hx) (b.supp _ hy)
      (Prod.mk.inj e).1 hw (Prod.mk.inj e).2)
  have hb (i : Bool) : Q.E (pair frames (letter (V i))) ≤ Q.E frames + 1 :=
    (Q.subadd _ _).trans (add_le_add_right (Q.word _ b.unit) _)
  unfold deficit payload
  linarith [hb true,hb false]

open scoped goldenRatio in
/-- The normalized storage bound retains the loss from the frame entropy deficit. -/
theorem entropy_bound_slack :
    Q.E id ≤ 9 + c - (1 - φ / 2) * deficit Q :=
  b.pathBounds.storage b.payoff

/-- The storage theorem for any finite law supported on a cell. -/
theorem entropy_bound : H Q.p ≤ (9 + c) * log (Fintype.card X) := by
  have h := b.pathBounds.storage_le b.payoff
  rw [Q.full id (fun _ _ _ _ e => e)] at h
  rw [← b.unit]
  exact (div_le_iff₀ Q.pos).mp h

end Based

end System

/-- A finite cell cannot exceed the storage exponent. -/
theorem cell_size {X Aux : Type} [Finite X] [Finite Aux] [Nontrivial X] (S : Set (Data X Aux))
    (hne : S.Nonempty) (hc : Cell S) :
    (Nat.card S : ℝ) ≤ (Nat.card X : ℝ) ^ (9 + c) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Aux
  have hx : (1 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.one_lt_card
  let D : System X Aux := ⟨S,hne,hc⟩
  have hs : S.toFinset.Nonempty := by simpa
  let Q : InputLaw X Aux := {
    p := uniform S.toFinset
    nn := uniform_nonneg _
    mass := mass_uniform hs
    unit := log (Fintype.card X)
    pos := log_pos hx }
  have b : D.Based Q := by
    refine ⟨rfl,?_⟩
    intro x hx
    change x ∈ S
    by_contra h
    simp [Q, uniform,h] at hx
  have h : H (uniform S.toFinset) ≤ (9 + c) * log (Fintype.card X) := b.entropy_bound
  rw [H_uniform hs] at h
  have ha := lt_trans zero_lt_one hx
  have hp : (0 : ℝ) < S.toFinset.card := by exact_mod_cast hs.card_pos
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Set.toFinset_card,
    ← log_le_log_iff hp (rpow_pos_of_pos ha _),log_rpow ha]
  exact h

end NetworkCoding.TwoPair.Storage
