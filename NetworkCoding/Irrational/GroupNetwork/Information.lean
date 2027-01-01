module

public import NetworkCoding.Entropy.Library
public import NetworkCoding.Irrational.GroupNetwork.Potential

/-!
# Entropy inequalities for observations on a finite sample space

A comparison only needs to hold on the support. The common observation
inequality charges overlapping information just once. It follows by
scoring the observed pair against the law glued over its common image.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Entropy Real Finset
open scoped Classical

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nn : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1
  unit : ℝ
  pos : 0 < unit

def pair {Ω α β : Type} (X : Ω → α) (Y : Ω → β) (x : Ω) := (X x,Y x)

namespace Law

variable {Ω α β γ δ : Type} [Fintype Ω] (P : Law Ω)

def Knows (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ ⦃x y⦄, 0 < P.p x → 0 < P.p y → X x = X y → Y x = Y y

def Joint (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ ⦃x y⦄, 0 < P.p x → 0 < P.p y → X x = X y → Y x = Y y → Z x = Z y

theorem realize {X : Ω → α} {Y : Ω → β} (h : P.Knows X Y) :
    ∃ f : α → β, ∀ x, 0 < P.p x → f (X x) = Y x := by
  obtain ⟨a⟩ : Nonempty Ω := by
    by_contra! h
    have := P.mass
    simp at this
  let f : α → β := fun t =>
    if he : ∃ x, 0 < P.p x ∧ X x = t then Y he.choose else Y a
  refine ⟨f, fun x hx => ?_⟩
  have he : ∃ y, 0 < P.p y ∧ X y = X x := ⟨x,hx,rfl⟩
  rw [show f (X x) = Y he.choose by simp [f, he]]
  exact h he.choose_spec.1 hx he.choose_spec.2

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def E (X : Ω → α) : ℝ := H (push X P.p) / P.unit

omit [Fintype β] in
theorem image_eq (X : Ω → α) (Y : Ω → β) (f : α → β)
    (h : ∀ x, 0 < P.p x → f (X x) = Y x) : push f (push X P.p) = push Y P.p := by
  rw [push_comp]
  funext b
  unfold push
  refine sum_congr rfl fun x _ => ?_
  rcases (P.nn x).eq_or_lt with hx|hx
  · simp [← hx]
  · simp [h x hx]

theorem mono {X : Ω → α} {Y : Ω → β} (h : P.Knows X Y) : P.E Y ≤ P.E X := by
  obtain ⟨f,hf⟩ := P.realize h
  unfold E
  rw [← P.image_eq X Y f hf]
  exact div_le_div_of_nonneg_right (H_push_le f (push_nonneg X P.nn)) P.pos.le

theorem cap (X : Ω → α) : P.E X ≤ log (Fintype.card α) / P.unit := by
  apply div_le_div_of_nonneg_right _ P.pos.le
  simpa using H_le_log_card univ (push_nonneg X P.nn) ((mass_push X P.p).trans P.mass)
    (fun _ _ => mem_univ _)

theorem nnE (X : Ω → α) : 0 ≤ P.E X :=
  div_nonneg (H_nonneg (push_nonneg X P.nn) ((mass_push X P.p).trans P.mass)) P.pos.le

private theorem join_bound (X : Ω → α) (Y : Ω → β) (W : Ω → γ)
    (hx : P.Knows X W) (hy : P.Knows Y W) :
    H (push (pair X Y) P.p) + H (push W P.p) ≤ H (push X P.p) + H (push Y P.p) := by
  obtain ⟨f,hf⟩ := P.realize hx
  obtain ⟨g,hg⟩ := P.realize hy
  have hfx := P.image_eq X W f hf
  have hgy := P.image_eq Y W g hg
  let q := glue f g (push X P.p) (push Y P.p)
  have hq : ∑ z, q z = 1 :=
    mass_glue (push_nonneg X P.nn) ((mass_push X P.p).trans P.mass) (hfx.trans hgy.symm)
  have val (x) (hx : 0 < P.p x) :
      q (pair X Y x) = push X P.p (X x) * (push Y P.p (Y x) / push W P.p (W x)) := by
    simp [q, pair, glue, given, cells, hgy, hf x hx, hg x hx]
  have pos {U : Type} (T : Ω → U) (x) (hx : 0 < P.p x) :=
    hx.trans_le (le_push T P.nn x)
  have hs (z) (hz : 0 < push (pair X Y) P.p z) : 0 < q z := by
    have hex : ∃ x, 0 < (if pair X Y x = z then P.p x else 0) := by
      by_contra! he
      apply hz.not_ge
      apply Finset.sum_nonpos
      intro x _
      split
      · next e => simpa [e] using he x
      · exact le_rfl
    obtain ⟨x,hh⟩ := hex
    split at hh
    next he =>
      subst z
      rw [val x hh]
      exact mul_pos (pos X x hh) (div_pos (pos Y x hh) (pos W x hh))
    next => exact (lt_irrefl _ hh).elim
  have b := H_le_cross (push_nonneg (pair X Y) P.nn)
    ((mass_push _ P.p).trans P.mass)
    (glue_nonneg (push_nonneg X P.nn) (push_nonneg Y P.nn)) hq.le hs
  rw [sum_push (pair X Y) P.p (fun z => -log (q z))] at b
  refine (add_le_add_left b _).trans_eq ?_
  rw [H_eq, H_eq, H_eq, sum_push W P.p (fun w => log (push W P.p w)),
    sum_push X P.p (fun t => log (push X P.p t)),
    sum_push Y P.p (fun t => log (push Y P.p t))]
  simp only [← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases (P.nn x).eq_or_lt with hx|hx
  · simp [← hx]
  rw [val x hx, log_mul (pos X x hx).ne' (div_pos (pos Y x hx) (pos W x hx)).ne',
    log_div (pos Y x hx).ne' (pos W x hx).ne']
  ring

/-- A shared observation W reduces the cost of recovering Z from X,Y. -/
theorem overlap (X : Ω → α) (Y : Ω → β) (W : Ω → γ) (Z : Ω → δ)
    (hx : P.Knows X W) (hy : P.Knows Y W) (hz : P.Joint X Y Z) :
    P.E Z + P.E W ≤ P.E X + P.E Y := by
  have h : P.Knows (pair X Y) Z := fun _ _ a b e =>
    hz a b (congrArg Prod.fst e) (congrArg Prod.snd e)
  refine (add_le_add_left (P.mono h) _).trans ?_
  unfold E
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (P.join_bound X Y W hx hy) P.pos.le

theorem combine (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : P.Joint X Y Z) : P.E Z ≤ P.E X + P.E Y := by
  have t := P.overlap X Y (fun _ => ()) Z (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h
  exact (le_add_of_nonneg_right (P.nnE _)).trans t

theorem subadd (X : Ω → α) (Y : Ω → β) : P.E (pair X Y) ≤ P.E X + P.E Y :=
  P.combine X Y _ fun _ _ _ _ h g => Prod.ext h g

end Law

end NetworkCoding.GroupNetwork
