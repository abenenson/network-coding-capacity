module

public import NetworkCoding.Broadcast
public import NetworkCoding.Irrational.GroupNetwork.Graph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting successful inputs via storage cells

A cell is specified entirely by pairwise implications. In particular, the
empty set is a cell. A fixed broadcast turns joint success into these
implications, even when the broadcast and all side links use nonlinear maps.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

open Role Network

variable {A : Type} {k l : ℕ}

/-- Side values agree on precisely the required coordinates. -/
def Agree {X : Type} (r : Request) (x y : Label → X) : Prop :=
  ∀ i ∈ side r, x i = y i

theorem agree_iff {X : Type} (r : Request) (x y : Label → X) :
    Agree r x y ↔ Broadcast.Agree side r x y := Iff.rfl

/-- Each requested value is determined on the set by its side values. -/
def Cell {X : Type} (S : Set (Label → X)) : Prop :=
  ∀ r : Request, ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → Agree r x y → x (demand r) = y (demand r)

-- Keep the local name in the premises so clients can simplify with `[Agree]`.
theorem cell_iff {X : Type} (S : Set (Label → X)) :
    Cell S ↔ Broadcast.Cell side demand S := Iff.rfl

section Estimates

variable (send : graph.Input A k → Word A l)
  (estimate : Request → graph.Input A k → Word A k)

/-- Extensional dependence allows arbitrary processing of individual side links. -/
def UsesSide : Prop :=
  Broadcast.UsesSide side send estimate

def joint : Set (graph.Input A k) := Broadcast.joint demand estimate

def fiber (z : Word A l) : Set (graph.Input A k) :=
  Broadcast.fiber demand send estimate z

theorem fiber_cell (h : UsesSide send estimate) (z : Word A l) :
    Cell (fiber send estimate z) :=
  (cell_iff _).mpr (Broadcast.fiber_cell side demand send estimate h z)

/-- Each successful input has exactly one broadcast, including when some
broadcast values are unused. -/
def partition : joint estimate ≃ Σ z, ↥(fiber send estimate z) :=
  Broadcast.partition demand send estimate

/-- A real upper bound on nonempty cells suffices without any rounding. -/
theorem count_joint [Finite A] (h : UsesSide send estimate) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ S : Set (Label → Word A k), S.Nonempty → Cell S → (Nat.card S : ℝ) ≤ b) :
    (Nat.card (joint estimate) : ℝ) ≤ (Nat.card A : ℝ) ^ l * b := by
  have hc := Broadcast.count_joint side demand send estimate h hb bound
  rw [show Nat.card (Word A l) = Nat.card A ^ l by
    rw [Word, Nat.card_fun, Nat.card_fin], Nat.cast_pow] at hc
  exact hc

end Estimates

variable (C : graph.Code A k l)

def broadcast (x : graph.Input A k) : Word A l := C.signals x central

def output (r : Request) (x : graph.Input A k) : Word A k := C.decode r (C.observe r x)

/-- The hub sees only the encoder word, and a side link can use only its own source. -/
theorem output_usesSide [Nonempty A] : UsesSide (broadcast C) (output C) := by
  intro r x y hb hs
  apply congrArg (C.decode r)
  funext u
  obtain ⟨u, hu⟩ := u
  rcases (incoming_sink u r).mp hu with rfl | ⟨i, hi, rfl⟩
  · apply C.local_signals.relay_eq (fun i => by change src i ≠ hub; simp)
    funext a
    obtain ⟨a, ha⟩ := a
    cases (incoming_hub a).mp ha
    exact hb
  · exact C.local_signals.source_eq (i := i) rfl (hs i hi)

theorem success_fiber_cell [Nonempty A] (z : Word A l) :
    Cell {x : graph.Input A k | x ∈ C.successSet ∧ broadcast C x = z} :=
  fiber_cell _ _ (output_usesSide C) z

theorem success_count [Finite A] [Nonempty A] {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ S : Set (Label → Word A k), S.Nonempty → Cell S → (Nat.card S : ℝ) ≤ b) :
    (Nat.card C.successSet : ℝ) ≤ (Nat.card A : ℝ) ^ l * b :=
  count_joint _ _ (output_usesSide C) hb bound

theorem input_card [Finite A] :
    Nat.card (graph.Input A k) = Nat.card A ^ (36 * k) := by
  change Nat.card (Label → Fin k → A) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, card_label, ← pow_mul, Nat.mul_comm]

/-- The storage gain (√5 − 1)/4 that enters both capacity formulas. -/
def c : ℝ := (Real.sqrt 5 - 1) / 4

/-- The storage theorem needed for message length k and alphabet A. -/
def StorageBound (A : Type) (k : ℕ) : Prop :=
  ∀ S : Set (Label → Word A k), S.Nonempty → Cell S →
    (Nat.card S : ℝ) ≤ (Nat.card A : ℝ) ^ ((9 + c) * k)

/-- Operational converse conditional only on the storage inequality. -/
theorem successFraction_le_of_storage [Finite A] [Nontrivial A] (bound : StorageBound A k) :
    C.successFraction ≤ (Nat.card A : ℝ) ^ ((l : ℝ) - (27 - c) * k) := by
  have ha : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  rw [Code.successFraction, input_card, Nat.cast_pow]
  refine (div_le_div_of_nonneg_right
    (success_count C (Real.rpow_nonneg ha.le _) bound) (pow_nonneg ha.le _)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (Nat.card A : ℝ) (36 * k),
    ← Real.rpow_add ha, ← Real.rpow_sub ha]
  congr 1
  push_cast
  ring

end NetworkCoding.GroupNetwork
