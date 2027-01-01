module

public import NetworkCoding.Irrational.GroupNetwork.Helpers

/-! # An integral storage model for all the individual requests -/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork.Layout

open Label

variable {m : Counts} {k : ℕ} (L : Layout m k)
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Parameters are indexed by their systematic positions. Unused parameters
are ignored. The two sites use independent copies of all frames. -/
def model (x : Label → Word G k) : Label → Word G k
  | A h i => x (A h i)
  | B h i => x (B h i)
  | DA h i => L.diff false i (x (A h i)) (x (A (!h) (!i)))
  | DB h i => L.diff true i (x (B h i)) (x (B (!h) (!i)))
  | P h i => x (A h (!i)) - L.predP i (x (A h i)) (x (B h i))
  | M h i => x (A h i) - L.predM i (x (B h i))
  | N h i => x (B h (!i)) - L.predN i (x (B h i))
  | T h => x (B (!h) false) - L.predT (x (B h false))
  | w => L.mix 0 (x w)
  | v => L.helper false (x v) 0
  | I => L.mix (x (B false false)) (x w)
  | J => L.mix (x (A false false)) (x w)
  | V i => L.helper i (x v) (x w)

theorem model_map (f : G →+ H) (x : Label → Word G k) (d : Label) :
    f ∘ L.model x d = L.model (fun i => f ∘ x i) d := by
  have sub (a b : Word G k) : f ∘ (a - b) = f ∘ a - f ∘ b := by
    funext j; simp
  cases d <;> simp [model, sub, diff_map, predP_map, predM_map, predN_map, predT_map,
    mix_map, helper_map]

theorem model_rules (x : Label → Word G k) : ZeroRules (L.model x) := by
  intro r
  cases r <;> simp only [side, demand, rule, Finset.forall_mem_insert,
    Finset.mem_singleton, forall_eq, model, Bool.not_not, Bool.not_true, Bool.not_false]
  case diffA | diffB | makeP | makeN =>
    rintro ⟨h,h'⟩
    simp_all
  case makeM =>
    rintro ⟨hp,ha,hb,hb'⟩
    simp [ha,hb] at hp
    simp [hp,hb']
  case undoM | undoT | undoN =>
    rintro ⟨h,h'⟩
    simpa [h'] using h
  case moveP =>
    rintro ⟨hp,hp',ha,hb⟩
    rw [sub_eq_zero.mp hp, sub_eq_zero.mp hp', diff_iff]
    exact L.moveP (L.diff_iff.mp ha) (L.diff_iff.mp hb)
  case moveM =>
    rintro ⟨hm,hm',hb⟩
    rw [sub_eq_zero.mp hm, sub_eq_zero.mp hm', diff_iff]
    exact L.moveM (L.diff_iff.mp hb)
  case moveN =>
    rintro ⟨hn,hn',hb⟩
    rw [sub_eq_zero.mp hn, sub_eq_zero.mp hn', diff_iff]
    exact L.moveN (L.diff_iff.mp hb)
  case makeT =>
    rintro ⟨hn,hb,hb'⟩
    simp [hb] at hn
    simp [hb',hn]
  case headA | headB =>
    rintro ⟨hp,h,ha,hb⟩
    simp [h] at hp
    have he := L.heads (L.diff_iff.mp ha) (L.diff_iff.mp hb) hp
    first | exact he.1 | exact he.2
  case extra =>
    rintro ⟨ht,hn⟩
    rw [sub_eq_zero.mp ht, sub_eq_zero.mp hn, diff_iff]
    exact L.extra _
  case lastB =>
    rintro ⟨hm,ht,ha,hb⟩
    simp [ha] at hm
    simp [hb] at ht
    exact L.lastHead hm ht
  case makeI | makeJ =>
    rintro ⟨hw,h⟩
    rwa [h]
  case fromI | fromJ =>
    exact fun h => L.mix_iff.mpr ⟨fun _ => rfl,(L.mix_iff.mp h).2⟩
  case padP => exact fun h => L.padP h.1 h.2
  case padM => exact fun h => L.padM h.1 h.2.1 h.2.2
  case makeV =>
    rintro ⟨hw,hv⟩
    exact L.helper_iff.mpr ⟨(L.helper_iff.mp hv).1, fun _ => (L.mix_iff.mp hw).2 _⟩
  case bothV =>
    rintro ⟨h₀,h₁⟩
    refine L.mix_iff.mpr ⟨fun _ => rfl,fun p => ?_⟩
    obtain ⟨⟨_|_,j⟩,rfl⟩ := L.pieces.surjective p
    · exact (L.helper_iff.mp h₀).2 j
    · exact (L.helper_iff.mp h₁).2 j
  case fromV => exact fun h => L.helper_iff.mpr ⟨(L.helper_iff.mp h).1,fun _ => rfl⟩

end NetworkCoding.GroupNetwork.Layout
