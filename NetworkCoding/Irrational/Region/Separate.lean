module

public import NetworkCoding.Irrational.Region

/-!
# Separate source lengths on the two-unicast network

Each local map acts on words of their actual lengths. Evaluation recurses
on the graph levels. Extending the local maps preserves joint success
exactly on the padded rectangle. Restriction can recover additional pairs
because an incorrect suffix is discarded.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair.Region.Separate

open Network Filter Topology
open GroupNetwork (c)

variable {A : Type} {m n l : ℕ}

def len (m n : ℕ) (i : Bool) := cond i n m

def message (u : Word A m) (v : Word A n) : (i : Bool) → Word A (len m n i)
  | false => u
  | true => v

/-- Only source indices at the tail, together with the incoming edge words. -/
abbrev View (A : Type) (m n l : ℕ) (a : graph.Vertex) :=
  ((i : graph.AtSource a) → Word A (len m n i.val)) × (graph.Incoming a → Word A l)

structure Code (A : Type) where
  m : ℕ
  n : ℕ
  l : ℕ
  positive : 0 < l
  encode : (e : graph.Edge) → View A m n l e.val.1 → Word A l
  decode : (t : graph.Sink) → (graph.Incoming (graph.sink t) → Word A l) →
    Word A (len m n (graph.demand t))

namespace Code

variable (C : Code A)

def signals (u : Word A C.m) (v : Word A C.n) (e : graph.Edge) : Word A C.l :=
  C.encode e (fun i => message u v i.val, fun d => signals u v ⟨(d.val,e.val.1),d.property⟩)
termination_by graph.level e.val.1
decreasing_by exact graph.rises d.property

theorem solves (u : Word A C.m) (v : Word A C.n) (e : graph.Edge) :
    C.signals u v e = C.encode e
      (fun i => message u v i.val, incoming (C.signals u v) e.val.1) := by
  rw [signals]
  rfl

def Success (u : Word A C.m) (v : Word A C.n) : Prop :=
  ∀ t, C.decode t (incoming (C.signals u v) (graph.sink t)) = message u v (graph.demand t)

def ZeroError : Prop := ∀ u v, C.Success u v

def rate : ℝ × ℝ := ((C.m : ℝ)/C.l,(C.n : ℝ)/C.l)

abbrev winners := {p : Word A C.m × Word A C.n // C.Success p.1 p.2}

def prob [Finite A] : ℝ :=
  (Nat.card C.winners : ℝ) / (Nat.card A : ℝ) ^ (C.m+C.n)

theorem prob_le_one [Finite A] [Nonempty A] : C.prob ≤ 1 := by
  have ha : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have h := Nat.card_le_card_of_injective (Subtype.val : C.winners → _) Subtype.val_injective
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,← pow_add] at h
  apply (div_le_one (by positivity : 0 < (Nat.card A : ℝ) ^ (C.m+C.n))).mpr
  exact_mod_cast h

end Code

theorem fits (m n : ℕ) (i : Bool) : len m n i ≤ m+n := by
  cases i
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

def takeWord (m n : ℕ) (i : Bool) (w : Word A (m+n)) : Word A (len m n i) :=
  w ∘ Fin.castLE (fits m n i)

private theorem input_at (z : A) (u : Word A m) (v : Word A n) (i : Bool) :
    input z u v i = pad (m+n) z (message u v i) := by
  cases i <;> rfl

def takeView {a : graph.Vertex} (x : graph.View A (m+n) l a) : View A m n l a :=
  (fun i => takeWord m n i.val (x.1 i),x.2)

def fillView {a : graph.Vertex} (z : A) (x : View A m n l a) :
    graph.View A (m+n) l a :=
  (fun i => pad (m+n) z (x.1 i),x.2)

/-- Ignore the suffixes at the sources and restore them at the sinks. -/
def Code.extend (C : Code A) (z : A) : Region.Block A where
  m := C.m
  n := C.n
  l := C.l
  z := z
  code := {
    positive := C.positive
    encode := fun e => C.encode e ∘ takeView
    decode := fun t => pad (C.m+C.n) z ∘ C.decode t }

/-- Supply the fixed suffixes locally and keep only the requested prefixes. -/
def restrict (B : Region.Block A) : Code A where
  m := B.m
  n := B.n
  l := B.l
  positive := B.code.positive
  encode e := B.code.encode e ∘ fillView B.z
  decode t := takeWord B.m B.n (graph.demand t) ∘ B.code.decode t

namespace Code

variable (C : Code A) (z : A)

theorem extend_rate : (C.extend z).rate = C.rate := rfl

theorem extend_signals (u : Word A C.m) (v : Word A C.n) :
    (C.extend z).code.signals (input z u v) = C.signals u v := by
  symm
  apply Encoder.eq_signals
  intro e
  rw [C.solves]
  apply congrArg (C.encode e)
  refine Prod.ext ?_ rfl
  funext i
  change message u v i.val = takeWord C.m C.n i.val (input z u v i.val)
  erw [input_at z u v i.val]
  exact (pad_prefix (fits _ _ _) z _).symm

theorem extend_success_iff (u : Word A C.m) (v : Word A C.n) :
    input z u v ∈ (C.extend z).code.successSet ↔ C.Success u v := by
  apply forall_congr'
  intro t
  unfold Network.Code.observe
  erw [C.extend_signals z u v,input_at z u v (graph.demand t)]
  change pad (C.m+C.n) z (C.decode t _) = pad (C.m+C.n) z (message u v (graph.demand t)) ↔ _
  constructor
  · intro h
    have eq := congrArg (takeWord C.m C.n (graph.demand t)) h
    unfold takeWord at eq
    simp only [pad_prefix] at eq
    exact eq
  · exact fun h => congrArg (pad (C.m+C.n) z) h

theorem extend_exact_iff : Exact (C.extend z).code z ↔ C.ZeroError :=
  forall_congr' fun u => forall_congr' fun v => C.extend_success_iff z u v

theorem extend_prob [Finite A] : (C.extend z).prob = C.prob := by
  have e : (C.extend z).winners ≃ C.winners :=
    ⟨fun p => ⟨p.val,(C.extend_success_iff z _ _).mp p.property⟩,
     fun p => ⟨p.val,(C.extend_success_iff z _ _).mpr p.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Block.prob,Nat.card_congr e]
  rfl

end Code

variable (B : Region.Block A)

theorem restrict_rate : (restrict B).rate = B.rate := rfl

theorem restrict_signals (u : Word A B.m) (v : Word A B.n) :
    (restrict B).signals u v = B.code.signals (input B.z u v) := by
  apply Encoder.eq_signals
  intro e
  erw [(restrict B).solves u v e]
  apply congrArg (B.code.encode e)
  refine Prod.ext ?_ rfl
  funext i
  exact (input_at B.z u v i.val).symm

theorem restrict_success (u : Word A B.m) (v : Word A B.n)
    (h : input B.z u v ∈ B.code.successSet) : (restrict B).Success u v := by
  intro t
  rw [restrict_signals]
  change takeWord B.m B.n (graph.demand t) (B.code.decode t (B.code.observe t (input B.z u v))) = _
  rw [h t,input_at B.z u v (graph.demand t)]
  exact pad_prefix (fits _ _ _) _ _

theorem restrict_exact (h : Exact B.code B.z) : (restrict B).ZeroError :=
  fun u v => restrict_success B u v (h u v)

theorem restrict_prob [Finite A] : B.prob ≤ (restrict B).prob := by
  let f : B.winners → (restrict B).winners :=
    fun p => ⟨p.val,restrict_success B _ _ p.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (Subtype.val : (restrict B).winners → _) h)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hi))
    (by positivity : (0 : ℝ) ≤ (Nat.card A : ℝ) ^ (B.m+B.n))

section Linearity

variable {K : Type} [Field K]

/-- Every edge and both sinks are additive and homogeneous over the field. -/
def Code.VectorLinear (C : Code K) : Prop :=
  (∀ e, IsLinearMap K (C.encode e)) ∧ ∀ t, IsLinearMap K (C.decode t)

private theorem compose {X Y Z : Type} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    [Module K X] [Module K Y] [Module K Z] {f : Y → Z} {g : X → Y}
    (hf : IsLinearMap K f) (hg : IsLinearMap K g) : IsLinearMap K (f ∘ g) :=
  ((IsLinearMap.mk' f hf).comp (IsLinearMap.mk' g hg)).isLinear

private theorem pad_linear (m k : ℕ) :
    IsLinearMap K (pad k 0 : Word K m → Word K k) := by
  constructor
  · intro x y
    funext i
    simp only [pad,Pi.add_apply]
    split <;> simp
  · intro a x
    funext i
    simp only [pad,Pi.smul_apply]
    split <;> simp

private theorem fill_linear (a : graph.Vertex) (m n l : ℕ) :
    IsLinearMap K (fillView 0 : View K m n l a → graph.View K (m+n) l a) := by
  constructor
  · intro x y
    refine Prod.ext ?_ rfl
    funext i
    exact (pad_linear _ _).map_add (x.1 i) (y.1 i)
  · intro c x
    refine Prod.ext ?_ rfl
    funext i
    exact (pad_linear _ _).map_smul c (x.1 i)

theorem Code.extend_linear (C : Code K) (h : C.VectorLinear) :
    Common.VectorLinear (C.extend 0).code := by
  constructor
  · intro e
    have he := compose (h.1 e)
      (show IsLinearMap K (takeView : graph.View K (C.m+C.n) C.l e.val.1 →
        View K C.m C.n C.l e.val.1) from ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
    exact he
  · intro t
    have ht := compose (pad_linear _ (C.m+C.n)) (h.2 t)
    exact ht

theorem restrict_linear (D : Region.Block K) (hz : D.z = 0)
    (h : Common.VectorLinear D.code) : (restrict D).VectorLinear := by
  obtain ⟨m,n,l,z,E⟩ := D
  change z = 0 at hz
  subst z
  constructor
  · intro e
    have he := compose (h.1 e) (fill_linear e.val.1 m n l)
    exact he
  · intro t
    have ht := compose (show IsLinearMap K (takeWord m n (graph.demand t) (A := K)) from
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩) (h.2 t)
    exact ht

end Linearity

/-! ## Operational rates and the two-unicast region -/

def exact (A : Type) : Set (ℝ × ℝ) :=
  {p | ∃ C : Code A, C.ZeroError ∧ C.rate = p}

def reliable (A : Type) [Finite A] : Set (ℝ × ℝ) :=
  {p | ∃ C : ℕ → Code A, Tendsto (fun i => (C i).prob) atTop (𝓝 1) ∧
    Tendsto (fun i => (C i).rate) atTop (𝓝 p)}

def linear (K : Type) [Field K] : Set (ℝ × ℝ) :=
  {p | ∃ C : Code K, C.VectorLinear ∧ C.ZeroError ∧ C.rate = p}

/-- Equality already holds for the finite zero-error pairs. -/
theorem exact_eq (A : Type) [Nonempty A] : exact A = Region.exact A := by
  let z := Classical.arbitrary A
  apply Set.Subset.antisymm
  · rintro p ⟨C,h,rfl⟩
    exact ⟨C.extend z,(C.extend_exact_iff z).mpr h,C.extend_rate z⟩
  · rintro p ⟨D,h,rfl⟩
    exact ⟨restrict D,restrict_exact D h,restrict_rate D⟩

theorem reliable_eq (A : Type) [Finite A] [Nonempty A] :
    reliable A = Region.reliable A := by
  let z := Classical.arbitrary A
  apply Set.Subset.antisymm
  · rintro p ⟨C,hp,hr⟩
    refine ⟨fun i => (C i).extend z,?_,hr⟩
    simp only [Code.extend_prob]
    exact hp
  · rintro p ⟨D,hp,hr⟩
    refine ⟨fun i => restrict (D i),?_,hr⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hp tendsto_const_nhds
      (fun i => restrict_prob (D i)) (fun i => (restrict (D i)).prob_le_one)

theorem linear_eq (K : Type) [Field K] : linear K = Region.linear K := by
  apply Set.Subset.antisymm
  · rintro p ⟨C,hl,h,rfl⟩
    exact ⟨C.extend 0,rfl,C.extend_linear hl,(C.extend_exact_iff 0).mpr h,C.extend_rate 0⟩
  · rintro p ⟨D,hz,hl,h,rfl⟩
    exact ⟨restrict D,restrict_linear D hz hl,restrict_exact D h,restrict_rate D⟩

theorem exact_region (A : Type) [Finite A] [Nontrivial A] :
    closure (exact A) = polygon := by
  rw [exact_eq,Region.exact_region]

theorem reliable_region (A : Type) [Finite A] [Nontrivial A] :
    reliable A = polygon := by
  rw [reliable_eq,Region.reliable_region]

theorem linear_region (K : Type) [Field K] [Finite K] :
    closure (linear K) = polygon := by
  rw [linear_eq,Region.linear_region]

theorem sum_optimum (A : Type) [Finite A] [Nontrivial A] :
    IsGreatest ((fun p : ℝ × ℝ => p.1+p.2) '' closure (exact A)) (73+c/2) ∧
      Irrational (73+c/2) := by
  rw [exact_eq]
  exact Region.sum_optimum A

theorem irrational_corner (A : Type) [Finite A] [Nontrivial A] :
    (36+c/2,37) ∈ (closure (exact A)).extremePoints ℝ ∧ Irrational (36+c/2) := by
  rw [exact_eq]
  exact Region.irrational_corner A

theorem finite_sum_strict [Finite A] [Nontrivial A] (C : Code A) (h : C.ZeroError) :
    C.rate.1 + C.rate.2 < 73+c/2 := by
  let z := Classical.arbitrary A
  exact Region.finite_sum_strict (C.extend z) ((C.extend_exact_iff z).mpr h)

end NetworkCoding.TwoPair.Region.Separate
