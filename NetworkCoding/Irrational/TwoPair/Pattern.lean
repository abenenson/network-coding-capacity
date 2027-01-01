module

public import NetworkCoding.Irrational.TwoPair.Graph

/-!
# Storage patterns for the modified requests

A pattern records the stored values and the residual sums to send. Concatenation
combines patterns on disjoint sets of coordinates, including padding positions.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

open GroupNetwork.Label

def plain : Label → Bool
  | A .. | B .. | w | v => true
  | _ => false

def Rules {L G : Type} [Zero G] (x : Label → L → G) : Prop :=
  ∀ r, (∀ j ∈ info r, x j = 0) → x (demand r) = 0

/-- The tag is the residual sum to be sent at a slot, or I for no residual. -/
structure Pattern (L : Type) where
  tag : L → Label
  tags : ∀ i, tag i = w ∨ tag i = v ∨ tag i = I
  cell : ∀ {G : Type} [AddCommGroup G], (Label → L → G) → Label → L → G
  natural : ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) x j, f ∘ cell x j = cell (fun i => f ∘ x i) j
  rules : ∀ {G : Type} [AddCommGroup G] (x : Label → L → G), Rules (cell x)
  pass : ∀ {G : Type} [AddCommGroup G] (x : Label → L → G) j, plain j →
    ∀ i, cell x j i = if tag i = j then 0 else x j i

namespace Pattern

variable {L M G : Type} [AddCommGroup G]

def append (P : Pattern L) (Q : Pattern M) : Pattern (L ⊕ M) where
  tag := Sum.elim P.tag Q.tag
  tags := by rintro (i|i); exact P.tags i; exact Q.tags i
  cell x j := Sum.elim (P.cell (fun i => x i ∘ Sum.inl) j) (Q.cell (fun i => x i ∘ Sum.inr) j)
  natural f x j := by
    funext a
    cases a with
    | inl i => exact congrFun (P.natural f (fun j => x j ∘ Sum.inl) j) i
    | inr i => exact congrFun (Q.natural f (fun j => x j ∘ Sum.inr) j) i
  rules x r h := by
    funext a
    cases a with
    | inl i => exact congrFun (P.rules (fun j => x j ∘ Sum.inl) r
        (fun j hj => funext fun t => congrFun (h j hj) (.inl t))) i
    | inr i => exact congrFun (Q.rules (fun j => x j ∘ Sum.inr) r
        (fun j hj => funext fun t => congrFun (h j hj) (.inr t))) i
  pass x j hj := by
    rintro (i|i)
    · exact P.pass (fun j => x j ∘ Sum.inl) j hj i
    · exact Q.pass (fun j => x j ∘ Sum.inr) j hj i

def padding (x : Label → L → G) : Label → L → G
  | A h i => x (A h i)
  | B h i => x (B h i)
  | DA h false => x (A h false)
  | DB h false => x (B h false)
  | DA _ true | DB _ true | w => 0
  | P h i => x (A h (!i))
  | Label.M h false => x (A h false) - x (B h false)
  | Label.M h true => x (A h true)
  | N h i => x (B h (!i))
  | T h => x (B (!h) false)
  | v | V _ => x v
  | I => x (B false false)
  | J => x (A false false)

def emptyStrings (L : Type) : Pattern L where
  tag _ := w
  tags _ := .inl rfl
  cell := padding
  natural f x j := by
    funext t
    cases j <;> (rename_i h i; cases i) <;> simp [padding]
  rules x r := by
    cases r <;> (rename_i h i; cases i)
    all_goals simp [info,GroupNetwork.side,GroupNetwork.rule,demand,padding]
    all_goals intros; simp_all
  pass x j hj i := by cases j <;> simp_all [plain,padding]

open GroupNetwork (Layout Counts)

variable {m : Counts} {t : ℕ} (D : Layout m t)

def loss (i : Fin t) : Label :=
  match D.slots.symm i with
  | .inl _ => w
  | .inr p => if (D.pieces.symm p).1 then v else I

theorem amended (x : Label → Fin t → G) : Rules (D.model x) := by
  intro r h
  by_cases he : GroupNetwork.side r ⊆ info r
  · exact D.model_rules x r (fun j hj => h j (he hj))
  have ht : ∀ r, GroupNetwork.side r ⊆ info r ∨ ∃ i, r = .makeT i := by decide +kernel
  obtain ⟨i,rfl⟩ := (ht r).resolve_left he
  simp only [info,forall_mem_insert,mem_singleton,forall_eq,Layout.model,Bool.not_true] at h
  obtain ⟨n₀,b₀,n₁,b₁⟩ := h
  simp [b₀] at n₀
  simp [b₁] at n₁
  cases i <;> simp [demand,GroupNetwork.rule,Layout.model,n₀,n₁]

def strings : Pattern (Fin t) where
  tag := loss D
  tags i := by unfold loss; split <;> simp
  cell := D.model
  natural := D.model_map
  rules := amended D
  pass x j hj i := by
    cases j <;> simp [plain] at hj
    all_goals
      obtain ⟨a|b,rfl⟩ := D.slots.surjective i
      · simp [Layout.model,Layout.mix,Layout.helper,loss]
      · cases e : (D.pieces.symm b).1 <;> simp [Layout.model,Layout.mix,Layout.helper,loss,e]

end Pattern

end NetworkCoding.TwoPair
