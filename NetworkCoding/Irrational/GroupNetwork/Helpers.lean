module

public import NetworkCoding.Irrational.GroupNetwork.Transport

/-! # Splitting the payoff and recovering padding -/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork.Layout

variable {m : Counts} {k : ℕ} (L : Layout m k)
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def mix (x w : Word G k) (t : Fin k) : G :=
  match L.slots.symm t with
  | .inl _ => x t
  | .inr _ => w t

def helper (i : Bool) (v w : Word G k) (t : Fin k) : G :=
  match L.slots.symm t with
  | .inl _ => v t
  | .inr p =>
    if (L.pieces.symm p).1 then w (L.slots (.inr (L.pieces (i,(L.pieces.symm p).2))))
    else v t

theorem mix_map (f : G →+ H) (x w : Word G k) :
    f ∘ L.mix x w = L.mix (f ∘ x) (f ∘ w) := by
  funext t
  simp only [Function.comp_apply, mix]
  split <;> rfl

theorem helper_map (f : G →+ H) (i : Bool) (v w : Word G k) :
    f ∘ L.helper i v w = L.helper i (f ∘ v) (f ∘ w) := by
  funext t
  simp only [Function.comp_apply, helper]
  split
  · rfl
  · split <;> rfl

theorem mix_iff {x w : Word G k} : L.mix x w = 0 ↔
    (∀ p, x (L.slots (.inl p)) = 0) ∧ (∀ p, w (L.slots (.inr p)) = 0) := by
  constructor
  · intro h
    constructor <;> intro p
    · simpa [mix] using congrFun h (L.slots (.inl p))
    · simpa [mix] using congrFun h (L.slots (.inr p))
  · rintro ⟨hx,hw⟩
    apply L.extSlots <;> simp [mix,hx,hw]

theorem helper_iff {i : Bool} {v w : Word G k} : L.helper i v w = 0 ↔
    ((∀ p, v (L.slots (.inl p)) = 0) ∧
     (∀ j, v (L.slots (.inr (L.pieces (false,j)))) = 0)) ∧
    (∀ j, w (L.slots (.inr (L.pieces (i,j)))) = 0) := by
  constructor
  · intro h
    refine ⟨⟨fun p => ?_, fun j => ?_⟩, fun j => ?_⟩
    · simpa [helper] using congrFun h (L.slots (.inl p))
    · simpa [helper] using congrFun h (L.slots (.inr (L.pieces (false,j))))
    · simpa [helper] using congrFun h (L.slots (.inr (L.pieces (true,j))))
  · rintro ⟨⟨hl,hr⟩,hw⟩
    apply L.extSlots
    · simp [helper,hl]
    · intro p
      obtain ⟨⟨b,j⟩,rfl⟩ := L.pieces.surjective p
      cases b <;> simp [helper,hr,hw]

theorem padP {x a b w : Word G k} (h : L.mix x w = 0)
    (hp : x - L.predP true a b = 0) : x = 0 := by
  apply L.extSlots (L.mix_iff.mp h).1
  intro p
  rw [sub_eq_zero.mp hp, predP]
  exact L.fill_off _ _ (L.offA p)

theorem padM {x b w : Word G k} (h : L.mix x w = 0) (hi : L.mix b w = 0)
    (hm : x - L.predM false b = 0) : x = 0 := by
  apply L.extSlots (L.mix_iff.mp h).1
  intro p
  rw [sub_eq_zero.mp hm, predM, fill_off _ _ _ (L.offA _),
    L.carry_zero (L.mix_iff.mp hi).1]
  rfl

end NetworkCoding.GroupNetwork.Layout
