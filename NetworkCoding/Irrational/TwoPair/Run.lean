module

public import NetworkCoding.Irrational.TwoPair.Integer

/-!
# From wire values to a network code

A run specifies the signals before copying them to outgoing edges. Locality and
recovery at the two sinks let us compile the signals into integer matrices.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

open Node Network

/-- Values before the splitter fan-outs. We use a common coordinate type L
for all links, with an explicit bijection to the link positions. -/
structure Run (L G : Type) where
  F : Wire → L → G
  Y : Track → L → G
  U : L → G
  Z : Track → L → G
  Q : Track → L → G

namespace Run

variable {L G H : Type} [AddCommGroup G] [AddCommGroup H]

def map (R : Run L G) (f : G →+ H) : Run L H :=
  ⟨fun i => f ∘ R.F i,fun i => f ∘ R.Y i,f ∘ R.U,fun i => f ∘ R.Z i,fun i => f ∘ R.Q i⟩

def W (R : Run L G) (i : Track) := R.Z i + R.Y i

structure Valid (R : Run L G) (a b : Prop) : Prop where
  sendA : a → R.U = 0 ∧ ∀ i, R.F (.inl i) = 0
  sendB : b → ∀ i, R.Y i = 0
  gates : ∀ g, (∀ z ∈ inputs g, R.F z = 0) → R.F (.inr g) = 0
  mixer : ∀ i, (∀ z ∈ sides i, R.F z = 0) → (usesHub i → R.U = 0) → R.Z i = 0
  last : ∀ i, R.F (.inl i) = 0 → R.W i = 0 → R.Q i = 0
  firstSink : (∀ i, R.Z i = 0) → a
  secondSink : (∀ i, R.Q i = 0) → b

def edge (R : Run L G) : Node → Node → L → G
  | src false, hub => R.U
  | src false, x i => R.F (.inl i)
  | src true, y i => R.Y i
  | x i, _ => R.F (.inl i)
  | y i, _ => R.Y i
  | hub, _ => R.U
  | compute _, gate g | gate g, _ => R.F (.inr g)
  | mix i, _ | out i, _ => R.W i
  | proc i, _ => R.Q i
  | _, _ => 0

theorem edge_place (R : Run L G) (z : Wire) (b : Node) :
    R.edge (place z) b = R.F z := by cases z <;> rfl

theorem edge_map (R : Run L G) (f : G →+ H) (a b : Node) :
    f ∘ R.edge a b = (R.map f).edge a b := by
  have h (i) : f ∘ R.W i = (R.map f).W i := by funext j; simp [W,map]
  cases a with
  | src i => cases i <;> cases b <;> simp [edge,map,Function.comp_def] <;> rfl
  | compute => cases b <;> simp [edge,map,Function.comp_def] <;> rfl
  | dst => simp [edge,Function.comp_def]; rfl
  | mix | out => exact h _
  | _ => rfl

variable {R : Run L G} {a b : Prop}

theorem Valid.localEdge (h : R.Valid a b) (u v : Node) (hv : u ∈ pred v)
    (ha : u = src false → a) (hb : u = src true → b)
    (hp : ∀ d ∈ pred u, R.edge d u = 0) : R.edge u v = 0 := by
  cases u with
  | src i =>
    cases i
    · have he := h.sendA (ha rfl)
      cases v <;> simp [edge,he.1,he.2]
    · have he := h.sendB (hb rfl)
      cases v <;> simp [edge,he]
  | dst i => exact False.elim (graph.noOutgoing i v hv)
  | x i => exact hp (src false) (by simp [pred])
  | y i => exact hp (src true) (by simp [pred])
  | hub => exact hp (src false) (by simp [pred])
  | gate g => exact hp (compute (plan g)) (by simp [pred])
  | out i => exact hp (mix i) (by simp [pred])
  | proc i =>
    exact h.last i (hp (x i) (by simp [pred])) (hp (out i) (by simp [pred]))
  | compute p =>
    cases v <;> try rfl
    case gate g =>
      have e : p = plan g := compute.inj (mem_singleton.mp hv)
      subst p
      apply h.gates
      intro z hz
      rw [← edge_place R z (compute (plan g))]
      exact hp _ (mem_image_of_mem _ hz)
  | mix i =>
    have hy : R.Y i = 0 := hp (y i) (by simp [pred])
    have hz : R.Z i = 0 := by
      apply h.mixer
      · intro z he
        rw [← edge_place R z (mix i)]
        exact hp _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ he)))
      · intro he
        exact hp hub (by simp [pred,he])
    simp [edge,W,hz,hy]

theorem Valid.sink (h : R.Valid a b) (i : Bool)
    (hp : ∀ d ∈ pred (dst i), R.edge d (dst i) = 0) : if i then b else a := by
  cases i
  · apply h.firstSink
    intro j
    have hy : R.Y j = 0 := hp _ (mem_union_left _ (mem_image_of_mem y (mem_univ j)))
    have hw : R.W j = 0 := hp _ (mem_union_right _ (mem_image_of_mem out (mem_univ j)))
    simpa [W,hy] using hw
  · exact h.secondSink (fun j => hp _ (mem_image_of_mem proc (mem_univ j)))

end Run

/-- One integer code sends `k` symbols per source at width `l` over every additive commutative group. -/
def Achieves (k l : ℕ) := ∃ D : Matrices k l, ∀ (G : Type) [AddCommGroup G], (D.code G).ZeroError

theorem compile {k l : ℕ} {L : Type} (hl : 0 < l) (e : Fin l ≃ L)
    (R : Run L (Row k))
    (h : ∀ (G : Type) [AddCommGroup G] (f : Row k →+ G),
      (R.map f).Valid (f ∘ basisInput k false = 0) (f ∘ basisInput k true = 0)) :
    Achieves k l := by
  let s : graph.Signals (Row k) l := fun d => R.edge d.val.1 d.val.2 ∘ e
  apply matrices_of_test hl s
  intro G _ f
  have see (v : Node) (hp : ∀ i : graph.Incoming v × Fin l,
      f (Network.incoming s v i.1 i.2) = 0) (d : Node) (hd : d ∈ pred v) :
      (R.map f).edge d v = 0 := by
    rw [← Run.edge_map]
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    exact hp (⟨d,hd⟩,j)
  constructor
  · rintro ⟨⟨u,v⟩,hv⟩ hp j
    have he := (h G f).localEdge u v hv
      (fun he => funext fun i => hp (.inl (⟨false,he.symm⟩,i)))
      (fun he => funext fun i => hp (.inl (⟨true,he.symm⟩,i)))
      (see u fun i => hp (.inr i))
    exact congrFun ((R.edge_map f u v).trans he) (e j)
  · intro i hp j
    have he := (h G f).sink i (see (dst i) hp)
    change Bool at i
    cases i <;> exact congrFun he j

end NetworkCoding.TwoPair
