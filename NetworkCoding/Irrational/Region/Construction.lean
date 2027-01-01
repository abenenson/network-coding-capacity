module

public import NetworkCoding.Irrational.Region.Rectangle

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair.Region

open Finset Network Node
open scoped Classical

/-! # Separate source budgets in the integer construction

The free rows outside the two prefixes are zero. The local variation
test therefore asks the sinks to recover only the independent symbols.
-/

open GroupNetwork (evaluate row_exists)

variable {m n l : ℕ}

def Realizes (m n l : ℕ) : Prop :=
  ∃ D : Matrices (m+n) l, ∀ (G : Type) [AddCommGroup G], Exact (D.code G) 0

private def aRow (m n : ℕ) : Word (Row (m+n)) m :=
  basisInput (m+n) false ∘ Fin.castLE (Nat.le_add_right m n)

private def bRow (m n : ℕ) : Word (Row (m+n)) n :=
  basisInput (m+n) true ∘ Fin.castLE (Nat.le_add_left n m)

private def rows (m n : ℕ) := input 0 (aRow m n) (bRow m n)

private theorem pad_zero {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) {k : ℕ} (u : Word G m) (h : m ≤ k) :
    f ∘ pad k 0 u = 0 ↔ f ∘ u = 0 := by
  constructor
  · intro e
    rw [← pad_prefix h 0 u,← Function.comp_assoc,e]
    rfl
  · intro e
    funext i
    simp only [Function.comp_apply,pad]
    split
    · exact congrFun e _
    · exact map_zero f

private def Test (m n : ℕ) (s : graph.Signals (Row (m+n)) l) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (f : Row (m+n) →+ G),
    (∀ e : graph.Edge, (∀ i, f (ports (view (rows m n) s e.val.1) i) = 0) →
      ∀ j, f (s e j) = 0) ∧
    (∀ r : graph.Sink, (∀ i, f (observations (incoming s (graph.sink r)) i) = 0) →
      ∀ j, f (rows m n (graph.demand r) j) = 0)

private theorem eval_map {A : Type} [AddCommGroup A] {M ι : Type} [AddCommGroup M] [Finite ι] (f : M →+ A)
    (z : ι → ℤ) (x : ι → M) (y : ι → A) (h : ∀ i, f (x i) = y i) :
    f (evaluate z x) = evaluate z y := by
  unfold evaluate Common.evaluate
  simp only [map_sum, map_zsmul, h]

/-- One choice of matrices serves all alphabets. In particular this includes
every residue ring and the additive group of every finite field. -/
private theorem matrices (hl : 0 < l) (s : graph.Signals (Row (m+n)) l) (h : Test m n s) :
    Realizes m n l := by
  have he (e : graph.Edge) (j : Fin l) :=
    row_exists (ports (view (rows m n) s e.val.1)) (s e j)
      fun G _ f hz => (h G f).1 e hz j
  have hd (r : graph.Sink) (j : Fin (m+n)) :=
    row_exists (observations (incoming s (graph.sink r))) (rows m n (graph.demand r) j)
      fun G _ f hz => (h G f).2 r hz j
  choose enc henc using he
  choose dec hdec using hd
  let D : Matrices (m+n) l := ⟨hl, enc, dec⟩
  refine ⟨D, ?_⟩
  intro G _ u v r
  let x := input 0 u v
  let f : Row (m+n) →+ G :=
    (Fintype.linearCombination ℤ (fun i : Bool × Fin (m+n) => x i.1 i.2)).toAddMonoidHom
  have hx (i : Bool) (j : Fin (m+n)) : f (rows m n i j) = x i j := by
    have hb (b : Bool) (j : Fin (m+n)) : f (basisInput (m+n) b j) = x b j := by
      simp [f, basisInput, Fintype.linearCombination_apply_single]
    cases i
    · change f (pad (m+n) 0 (aRow m n) j) = pad (m+n) 0 u j
      unfold pad
      split
      · rw [aRow,Function.comp_apply,hb]
        rename_i hj
        simp [x,input,pad,hj]
      · exact map_zero f
    change f (pad (m+n) 0 (bRow m n) j) = pad (m+n) 0 v j
    unfold pad
    split
    · rw [bRow,Function.comp_apply,hb]
      rename_i hj
      simp [x,input,pad,hj]
    · exact map_zero f
  let t : graph.Signals G l := fun e j => f (s e j)
  have ht : t = (D.code G).signals x := by
    apply Encoder.eq_signals
    intro e
    funext j
    change f (s e j) = evaluate (enc e j) (ports (view x t e.val.1))
    rw [← henc e j]
    apply eval_map
    rintro (i|i)
    · exact hx _ _
    · rfl
  funext j
  change evaluate (dec r j) (observations (incoming ((D.code G).signals x) (graph.sink r))) =
    x (graph.demand r) j
  rw [← ht, ← hx (graph.demand r) j, ← hdec r j]
  exact (eval_map f _ _ _ fun _ => rfl).symm

private theorem compileRect {L : Type} (hl : 0 < l) (e : Fin l ≃ L)
    (R : Run L (Row (m+n)))
    (h : ∀ (G : Type) [AddCommGroup G] (f : Row (m+n) →+ G),
      (R.map f).Valid (f ∘ rows m n false = 0) (f ∘ rows m n true = 0)) :
    Realizes m n l := by
  let s : graph.Signals (Row (m+n)) l := fun d => R.edge d.val.1 d.val.2 ∘ e
  apply matrices hl s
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

open Pattern Pattern.Plan

private theorem realize {L : Type} [Fintype L] {P : Pattern L} (D : P.Plan)
     (hl : 0 < l) (hc : Fintype.card L = l)
    (ha : m + D.short.card ≤ 37*l) (hb : n + D.long.card ≤ 37*l) : Realizes m n l := by
  let u := Fintype.equivOfCardEq (α := Fin l) (β := L) (by simp [hc])
  let a : Fin m ↪ Room D.short :=
    (Function.Embedding.nonempty_of_card_le (by rw [room_card,Fintype.card_fin,hc]; omega)).some
  let b : Fin n ↪ Room D.long :=
    (Function.Embedding.nonempty_of_card_le (by rw [room_card,Fintype.card_fin,hc]; omega)).some
  let x := scatter a true (aRow m n)
  let y := scatter b false (bRow m n)
  apply compileRect hl u (D.run x y)
  intro G _ f
  change ((D.run x y).map f).Valid (f ∘ pad (m+n) 0 (aRow m n) = 0) (f ∘ pad (m+n) 0 (bRow m n) = 0)
  rw [pad_zero f _ (Nat.le_add_right m n),pad_zero f _ (Nat.le_add_left n m),
    Pattern.Plan.natural,← scatter_zero a true,← scatter_zero b false]
  apply D.valid
  · intro i hi
    simp [q,p,x,scatter,putData,hi]
  · intro i hi
    simp [q,y,scatter,putData,hi]

theorem pack {b : ℕ} (h : Store l b) (hl : 0 < l) (s t : ℕ)
    (fit : s+t ≤ l) (pay : t ≤ b) (load : b+l ≤ 2*(s+t))
    (ha : m+s ≤ 37*l) (hb : n+t ≤ 37*l) : Realizes m n l := by
  obtain ⟨L,_,P,hL,hP⟩ := h
  obtain ⟨T,ht,et⟩ := exists_subset_card_eq (show t ≤ P.residual.card by omega)
  obtain ⟨S,hs,es⟩ := exists_subset_card_eq (show s ≤ Tᶜ.card by rw [card_compl]; omega)
  have hd : Disjoint S T := disjoint_left.mpr fun _ hi => mem_compl.mp (hs hi)
  have hc : Fintype.card (Load P S T) ≤ Fintype.card L := by
    simp only [Load,Fintype.card_sum,Fintype.card_coe,card_compl,card_union_of_disjoint hd,
      card_sdiff_of_subset ht]
    omega
  let D : P.Plan := ⟨S,T,hd,ht,(Function.Embedding.nonempty_of_card_le hc).some⟩
  exact realize D hl hL (by change m+S.card ≤ _; omega) (by change n+T.card ≤ _; omega)

end NetworkCoding.TwoPair.Region
