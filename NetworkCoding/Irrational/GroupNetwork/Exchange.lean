module

public import NetworkCoding.Irrational.GroupNetwork.Information

/-!
# Charging the joint deficit once

Replace a path by its local image while retaining all the other data.
The loss is at most the path's own entropy loss. Apply this twice for
the two-source comparison and once for the one-source comparison.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

namespace Law

variable {Ω α β γ δ ι κ μ ν : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype δ] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (P : Law Ω)

def cost (head : Ω → α) (ev : Ω → β) := P.E (pair head ev) - P.E ev

theorem cost_nn (X : Ω → α) (Y : Ω → β) : 0 ≤ P.cost X Y :=
  sub_nonneg.mpr (P.mono fun _ _ _ _ h => congrArg Prod.snd h)

theorem cost_le (X : Ω → α) (Y : Ω → β) : P.cost X Y ≤ P.E X :=
  sub_le_iff_le_add.mpr (P.subadd X Y)

/-- Z is recovered from base data B and an extra head X, whose evidence
Y is already known. Only the conditional cost is needed. -/
theorem recover (B : Ω → α) (X : Ω → β) (Y : Ω → γ) (Z : Ω → δ)
    (ev : P.Knows B Y) (out : P.Joint B X Z) : P.E Z ≤ P.E B + P.cost X Y := by
  have h := P.overlap B (pair X Y) Y Z ev
    (fun _ _ _ _ h => congrArg Prod.snd h)
    (fun _ _ a b h g => out a b h (congrArg Prod.fst g))
  unfold cost
  linarith

theorem conditioned (X : Ω → α) (B : Ω → β) (Z : Ω → γ)
    (h : P.Knows B Z) : P.cost X B ≤ P.cost X Z := by
  have t := P.recover B X Z (pair X B) h fun _ _ _ _ a b => Prod.ext b a
  unfold cost at *
  linarith

theorem replaceOne (F : Ω → α) (A : Ω → β) (U : Ω → γ) (R : Ω → δ)
    (hu : P.Knows A U) (hf : P.Joint A R F) :
    P.E F + P.E U ≤ P.E A + P.E (pair U R) :=
  P.overlap A (pair U R) U F hu (fun _ _ _ _ e => congrArg Prod.fst e)
    fun _ _ a b e f => hf a b e (congrArg Prod.snd f)

/-- Two source paths, one target. R includes all the masks and the
unused coordinates. The target evidence is free given the source
evidences and R. -/
theorem two_sources (F : Ω → α) (A : Ω → β) (B : Ω → γ)
    (X : Ω → δ) (Y : Ω → ι) (U : Ω → κ) (V : Ω → μ) (R : Ω → ν)
    {price : ℝ}
    (ha : P.Knows A (pair X U)) (hb : P.Knows B (pair Y V))
    (hf : P.Joint A (pair B R) F)
    (dec : P.E (pair (pair X U) (pair (pair Y V) R)) ≤
      P.E (pair U (pair V R)) + price) :
    P.cost X U + P.cost Y V ≤ price + (P.E A + P.E B + P.E R - P.E F) := by
  let a := pair X U
  let b := pair Y V
  have h₁ := P.replaceOne F A a (pair B R) ha hf
  have h₂ := P.overlap B (pair a (pair b R)) b (pair a (pair B R)) hb
    (fun _ _ _ _ h => congrArg Prod.fst (congrArg Prod.snd h))
    (by
      intro x y _ _ h g
      simp only [pair, Prod.mk.injEq] at g ⊢
      exact ⟨g.1,h,g.2.2⟩)
  unfold cost
  dsimp [a,b] at h₁ h₂
  linarith [P.subadd U (pair V R),P.subadd V R]

/-- One source path, two target heads. -/
theorem one_source (F : Ω → α) (B : Ω → β) (Y : Ω → γ) (V : Ω → δ) (R : Ω → ι)
    {price : ℝ} (hb : P.Knows B (pair Y V)) (hf : P.Joint B R F)
    (dec : P.E (pair (pair Y V) R) ≤ P.E (pair V R) + price) :
    P.cost Y V ≤ price + (P.E B + P.E R - P.E F) := by
  have h := P.replaceOne F B _ R hb hf
  unfold cost
  linarith [P.subadd V R]

end Law

end NetworkCoding.GroupNetwork
