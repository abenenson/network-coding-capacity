module

public import NetworkCoding.Irrational.GroupNetwork.Residual

/-!
# Coordinates on strings

Strings in the two families have multiplicities m false n and m true n.
The first matching shortens a nontrivial string by one. The second
partitions B strings according to whether they feed M or N.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

abbrev Counts := Bool → ℕ → ℕ

def odd (j : ℕ) : Bool := decide (j % 2 = 1)

@[simp] theorem odd_zero : odd 0 = false := rfl

@[simp] theorem odd_succ (j : ℕ) : odd (j+1) = !odd j := by
  unfold odd
  by_cases h : j % 2 = 1 <;> simp [h] <;> omega

/-- A position at depth j of a string of length n. -/
structure Pos (m : Counts) (s i : Bool) where
  n : ℕ
  u : Fin (m s n)
  j : ℕ
  le : j ≤ n
  parity : odd j = i

abbrev EA (m : Counts) := Pos m false false
abbrev EB (m : Counts) := Pos m true false

structure Layout (m : Counts) (k : ℕ) where
  slots : EA m ⊕ EB m ≃ Fin k
  half : ℕ
  pieces : Bool × Fin half ≃ EB m
  inject : EA m ↪ EB m
  shorten : ∀ n, (Fin (m false (n+1)) ⊕ Fin (m true (n+1))) ↪ Fin (m false n)
  splitB : ∀ n, (Fin (m false n) ⊕ Fin (m true (n+1))) ≃ Fin (m true n)

namespace Layout

variable {m : Counts} {k : ℕ} (L : Layout m k)

def shortenOne (s : Bool) (n : ℕ) : Fin (m s (n+1)) ↪ Fin (m false n) :=
  match s with
  | false => Function.Embedding.inl.trans (L.shorten n)
  | true => Function.Embedding.inr.trans (L.shorten n)

/-- Odd positions fit on the A side by shortening both length and depth. -/
def prior {s : Bool} : Pos m s true → EA m
  | ⟨0, _, j, h, p⟩ => by simp [Nat.eq_zero_of_le_zero h] at p
  | ⟨_+1, _, 0, _, p⟩ => by simp at p
  | ⟨n+1, u, j+1, h, p⟩ =>
    ⟨n, L.shortenOne s n u, j, Nat.le_of_succ_le_succ h, by simpa using p⟩

theorem prior_inj {s : Bool} : Function.Injective (L.prior (s := s)) := by
  rintro ⟨_|n,u,_|j,h,p⟩ ⟨_|n',u',_|j',h',p'⟩ <;> simp at p p'
  all_goals try omega
  simp only [prior, Pos.mk.injEq]
  rintro ⟨rfl, he, rfl⟩
  cases (L.shortenOne s n).injective (eq_of_heq he)
  simp

def loc : ∀ s i, Pos m s i ↪ Fin k
  | false, false => Function.Embedding.inl.trans L.slots.toEmbedding
  | true, false => Function.Embedding.inr.trans L.slots.toEmbedding
  | s, true => (⟨L.prior, L.prior_inj⟩ : Pos m s true ↪ EA m).trans
      (Function.Embedding.inl.trans L.slots.toEmbedding)

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

open Classical in
/-- Read a coordinate, returning zero past the terminal position. -/
def read (s i : Bool) (x : Word G k) (n : ℕ) (u : Fin (m s n)) (j : ℕ) : G :=
  if h : j ≤ n ∧ odd j = i then x (L.loc s i ⟨n,u,j,h.1,h.2⟩) else 0

theorem read_pos {s i : Bool} (x : Word G k) (p : Pos m s i) :
    L.read s i x p.n p.u p.j = x (L.loc s i p) := by
  simp [read, p.le, p.parity]

@[simp] theorem read_zero (s i : Bool) (n : ℕ) (u : Fin (m s n)) (j : ℕ) :
    L.read s i (0 : Word G k) n u j = 0 := by simp [read]

theorem read_map (f : G →+ H) (s i : Bool) (x : Word G k) (n : ℕ) (u : Fin (m s n)) (j : ℕ) :
    f (L.read s i x n u j) = L.read s i (f ∘ x) n u j := by
  unfold read
  split <;> simp

/-- Assemble the active coordinates with a fallback for padding. -/
def fill (s i : Bool) (v : Pos m s i → G) (z : Word G k := 0) : Word G k :=
  Function.extend (L.loc s i) v z

theorem fill_at {s i : Bool} (v : Pos m s i → G) (z : Word G k) (p : Pos m s i) :
    L.fill s i v z (L.loc s i p) = v p := (L.loc s i).injective.extend_apply _ _ _

theorem fill_off {s i : Bool} (v : Pos m s i → G) (z : Word G k) {t : Fin k}
    (ht : ¬∃ p, L.loc s i p = t) : L.fill s i v z t = z t :=
  Function.extend_apply' _ _ _ ht

theorem fill_map (f : G →+ H) {s i : Bool} (v : Pos m s i → G) (z : Word G k) :
    f ∘ L.fill s i v z = L.fill s i (f ∘ v) (f ∘ z) := by
  funext t
  by_cases ht : ∃ p, L.loc s i p = t
  · obtain ⟨p,rfl⟩ := ht
    simp [fill_at]
  · simp [fill_off _ _ _ ht]

theorem offA (p : EB m) : ¬∃ q, L.loc false false q = L.slots (.inr p) := by
  rintro ⟨q,h⟩
  cases L.slots.injective (show L.slots (.inl q) = _ from h)

theorem offB (p : EA m) : ¬∃ q, L.loc true false q = L.slots (.inl p) := by
  rintro ⟨q,h⟩
  cases L.slots.injective (show L.slots (.inr q) = _ from h)

theorem offOdd (s : Bool) (p : EB m) : ¬∃ q, L.loc s true q = L.slots (.inr p) := by
  rintro ⟨q,h⟩
  cases s <;> exact L.offA p ⟨L.prior q,h⟩

omit [AddCommGroup G] in
theorem extSlots {x y : Word G k}
    (ha : ∀ p, x (L.slots (.inl p)) = y (L.slots (.inl p)))
    (hb : ∀ p, x (L.slots (.inr p)) = y (L.slots (.inr p))) : x = y := by
  funext t
  obtain ⟨p|p,rfl⟩ := L.slots.surjective t
  · exact ha p
  · exact hb p

end Layout

end NetworkCoding.GroupNetwork
