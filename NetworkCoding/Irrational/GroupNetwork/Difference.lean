module

public import NetworkCoding.Irrational.GroupNetwork.Layout

/-!
# Differences and zero variations

On active coordinates a zero difference propagates a variation forward
one place and kills terminals. Even inputs also lose their padding.
Only a B difference forces the next roots to vanish.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork.Layout

variable {m : Counts} {k : ℕ} (L : Layout m k)
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def Spare (s i : Bool) (t : Fin k) : Prop := ¬∃ p, L.loc s i p = t

theorem read_fill {s i : Bool} (v : Pos m s i → G) (z : Word G k)
    (n : ℕ) (u : Fin (m s n)) (j : ℕ) (hj : j ≤ n) (hp : odd j = i) :
    L.read s i (L.fill s i v z) n u j = v ⟨n,u,j,hj,hp⟩ := by
  rw [read, dite_eq_left ⟨hj,hp⟩, fill_at]

theorem read_past {s i : Bool} (x : Word G k) (n : ℕ) (u : Fin (m s n)) (j : ℕ)
    (h : n < j) : L.read s i x n u j = 0 := by simp [read, not_le.mpr h]

theorem zero_of_read {s i : Bool} (x : Word G k)
    (h : ∀ n u j, j ≤ n → odd j = i → L.read s i x n u j = 0)
    (hz : ∀ t, L.Spare s i t → x t = 0) : x = 0 := by
  funext t
  by_cases ht : ∃ p, L.loc s i p = t
  · obtain ⟨p,rfl⟩ := ht
    rw [← L.read_pos x p]
    exact h _ _ _ p.le p.parity
  · exact hz _ ht

def rootWord (y : Word G k) : Word G k :=
  L.fill true false (fun p => if p.j = 0 then L.read true false y p.n p.u 0 else 0)

def diff (s i : Bool) (x y : Word G k) : Word G k :=
  L.fill s i (fun p => x (L.loc s i p) - L.read s (!i) y p.n p.u (p.j+1))
    (if i then if s then L.rootWord y else 0 else x)

structure Step (s i : Bool) (x y : Word G k) : Prop where
  next : ∀ n u j, odd j = i → L.read s i x n u j = L.read s (!i) y n u (j+1)
  pad : i = false → ∀ t, L.Spare s i t → x t = 0
  root : s = true → i = true → ∀ n u, L.read true false y n u 0 = 0

theorem diff_iff {s i : Bool} {x y : Word G k} :
    L.diff s i x y = 0 ↔ L.Step s i x y := by
  constructor
  · intro h
    constructor
    · intro n u j hp
      by_cases hj : j ≤ n
      · let p : Pos m s i := ⟨n,u,j,hj,hp⟩
        have e := congrFun h (L.loc s i p)
        rw [diff, fill_at] at e
        exact (L.read_pos x p).trans (sub_eq_zero.mp e)
      · rw [read_past _ _ _ _ _ (by omega), read_past _ _ _ _ _ (by omega)]
    · rintro rfl t ht
      have e := congrFun h t
      rw [diff, fill_off _ _ _ ht] at e
      exact e
    · rintro rfl rfl n u
      let p : EB m := ⟨n,u,0,Nat.zero_le _,rfl⟩
      have e := congrFun h (L.loc true false p)
      rw [diff, fill_off _ _ _ (show L.Spare true true (L.loc true false p) from L.offOdd true p)] at e
      change L.rootWord y (L.loc true false p) = 0 at e
      rw [rootWord, fill_at] at e
      exact e
  · intro h
    funext t
    by_cases ht : ∃ p, L.loc s i p = t
    · obtain ⟨p,rfl⟩ := ht
      rw [diff, fill_at, ← L.read_pos x p, h.next _ _ _ p.parity, sub_self]
      rfl
    rw [diff, fill_off _ _ _ ht]
    cases i
    · exact h.pad rfl t ht
    cases s
    · rfl
    change L.rootWord y t = 0
    by_cases hr : ∃ p, L.loc true false p = t
    · obtain ⟨p,rfl⟩ := hr
      rw [rootWord, fill_at]
      simp [h.root rfl rfl]
    · exact L.fill_off _ 0 hr

@[simp] theorem diff_zero (s i : Bool) : L.diff s i (0 : Word G k) 0 = 0 := by
  rw [diff_iff]
  constructor <;> intros <;> simp

@[simp] theorem map_zero_word (f : G →+ H) : f ∘ (0 : Word G k) = 0 := by
  ext; simp

theorem diff_map (f : G →+ H) (s i : Bool) (x y : Word G k) :
    f ∘ L.diff s i x y = L.diff s i (f ∘ x) (f ∘ y) := by
  cases i <;> cases s <;>
    simp [diff, rootWord, fill_map] <;>
    simp [Function.comp_def, read_map, apply_ite]

end NetworkCoding.GroupNetwork.Layout
