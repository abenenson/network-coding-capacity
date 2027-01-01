module

public import NetworkCoding.Irrational.GroupNetwork.Difference

/-!
# The four mask predictions

Each mask subtracts a prediction from its target. P shortens strings, M
keeps depths, N lengthens strings and shifts depth, and T lengthens
strings without shifting depth. M also carries the even B padding.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork.Layout

variable {m : Counts} {k : ℕ} (L : Layout m k)
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def pull (i : Bool) (a b : Word G k) (n : ℕ) (u : Fin (m false n)) (j : ℕ) : G :=
  Function.extend (L.shorten n)
    (Sum.elim (fun t => L.read false i a (n+1) t (j+1))
      (fun t => L.read true i b (n+1) t (j+1))) 0 u

def predP (i : Bool) (a b : Word G k) :=
  L.fill false (!i) (fun p => L.pull i a b p.n p.u p.j)

def padSlot : EA m ↪ Fin k := L.inject.trans (L.loc true false)

def carry (x : Word G k) : Word G k :=
  Function.extend L.padSlot (fun p => x (L.slots (.inl p))) 0

def predM (i : Bool) (b : Word G k) :=
  L.fill false i (fun p => L.read true i b p.n (L.splitB p.n (.inl p.u)) p.j)
    (if i then 0 else L.carry b)

def up (i : Bool) (b : Word G k) : ∀ n, Fin (m true n) → ℕ → G
  | 0, _, _ => 0
  | _+1, _, 0 => 0
  | n+1, u, j+1 => L.read true i b n (L.splitB n (.inr u)) j

def across (b : Word G k) : ∀ n, Fin (m true n) → ℕ → G
  | 0, _, _ => 0
  | n+1, u, j => L.read true false b n (L.splitB n (.inr u)) j

def predN (i : Bool) (b : Word G k) :=
  L.fill true (!i) (fun p => L.up i b p.n p.u p.j)

def predT (b : Word G k) :=
  L.fill true false (fun p => L.across b p.n p.u p.j)

private theorem map_extend {α β : Type} (f : G →+ H) (e : α ↪ β) (v : α → G) (t : β) :
    f (Function.extend e v 0 t) = Function.extend e (f ∘ v) 0 t := by
  by_cases h : ∃ p, e p = t
  · obtain ⟨p,rfl⟩ := h
    simp [e.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ h]

theorem pull_map (f : G →+ H) (i : Bool) (a b : Word G k) (n u j) :
    f (L.pull i a b n u j) = L.pull i (f ∘ a) (f ∘ b) n u j := by
  unfold pull
  rw [map_extend]
  congr 1
  funext t
  cases t <;> simp [read_map]

theorem predP_map (f : G →+ H) (i : Bool) (a b : Word G k) :
    f ∘ L.predP i a b = L.predP i (f ∘ a) (f ∘ b) := by
  rw [predP, fill_map, map_zero_word, predP]
  simp [Function.comp_def, pull_map]

theorem carry_map (f : G →+ H) (b : Word G k) : f ∘ L.carry b = L.carry (f ∘ b) := by
  funext t
  exact map_extend f _ _ _

theorem predM_map (f : G →+ H) (i : Bool) (b : Word G k) :
    f ∘ L.predM i b = L.predM i (f ∘ b) := by
  cases i <;> simp [predM, fill_map, carry_map] <;> simp [Function.comp_def, read_map]

theorem predN_map (f : G →+ H) (i : Bool) (b : Word G k) :
    f ∘ L.predN i b = L.predN i (f ∘ b) := by
  have hu (n u j) : f (L.up i b n u j) = L.up i (f ∘ b) n u j := by
    cases n <;> cases j <;> simp [up, read_map]
  rw [predN, fill_map, map_zero_word, predN]
  simp [Function.comp_def, hu]

theorem predT_map (f : G →+ H) (b : Word G k) :
    f ∘ L.predT b = L.predT (f ∘ b) := by
  have hu (n u j) : f (L.across b n u j) = L.across (f ∘ b) n u j := by
    cases n <;> simp [across, read_map]
  rw [predT, fill_map, map_zero_word, predT]
  simp [Function.comp_def, hu]

@[simp] theorem predP_zero (i : Bool) : L.predP i (0 : Word G k) 0 = 0 := by
  exact (L.predP_map (0 : G →+ G) i 0 0).symm

@[simp] theorem predM_zero (i : Bool) : L.predM i (0 : Word G k) = 0 := by
  exact (L.predM_map (0 : G →+ G) i 0).symm

@[simp] theorem predN_zero (i : Bool) : L.predN i (0 : Word G k) = 0 := by
  exact (L.predN_map (0 : G →+ G) i 0).symm

@[simp] theorem predT_zero : L.predT (0 : Word G k) = 0 := by
  exact (L.predT_map (0 : G →+ G) 0).symm

theorem carry_at (b : Word G k) (p : EA m) :
    L.carry b (L.slots (.inr (L.inject p))) = b (L.slots (.inl p)) :=
  L.padSlot.injective.extend_apply _ _ _

theorem carry_zero {b : Word G k} (h : ∀ p, b (L.slots (.inl p)) = 0) :
    L.carry b = 0 := by
  funext t
  by_cases ht : ∃ p, L.padSlot p = t
  · obtain ⟨p,rfl⟩ := ht
    rw [carry, L.padSlot.injective.extend_apply]
    exact h p
  · exact Function.extend_apply' _ _ _ ht

end NetworkCoding.GroupNetwork.Layout
