module

public import NetworkCoding.Irrational.GroupNetwork.Masks

/-! # Transport and recovery at the heads of paths -/

@[expose] public section

namespace NetworkCoding.GroupNetwork.Layout

variable {m : Counts} {k : ℕ} (L : Layout m k)
variable {G : Type} [AddCommGroup G] {i : Bool} {a b a' b' : Word G k}

theorem readP (i : Bool) (a b : Word G k) (n u j) (hp : odd j = !i) :
    L.read false (!i) (L.predP i a b) n u j = L.pull i a b n u j := by
  by_cases hj : j ≤ n
  · exact L.read_fill _ _ n u j hj hp
  rw [read_past _ _ _ _ _ (by omega), pull]
  by_cases h : ∃ t, L.shorten n t = u
  · obtain ⟨t|t,rfl⟩ := h <;> rw [(L.shorten n).injective.extend_apply] <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> exact (L.read_past _ _ _ _ (by omega)).symm
  · simp [Function.extend_apply' _ _ _ h]

theorem readM (i : Bool) (b : Word G k) (n u j) (hp : odd j = i) :
    L.read false i (L.predM i b) n u j = L.read true i b n (L.splitB n (.inl u)) j := by
  by_cases hj : j ≤ n
  · exact L.read_fill _ _ n u j hj hp
  rw [read_past _ _ _ _ _ (by omega), read_past _ _ _ _ _ (by omega)]

theorem readN (i : Bool) (b : Word G k) (n u j) (hp : odd j = !i) :
    L.read true (!i) (L.predN i b) n u j = L.up i b n u j := by
  by_cases hj : j ≤ n
  · exact L.read_fill _ _ n u j hj hp
  rw [read_past _ _ _ _ _ (by omega)]
  cases n <;> cases j <;> simp [up]
  exact (L.read_past _ _ _ _ (by omega)).symm

theorem readT (b : Word G k) (n u j) (hp : odd j = false) :
    L.read true false (L.predT b) n u j = L.across b n u j := by
  by_cases hj : j ≤ n
  · exact L.read_fill _ _ n u j hj hp
  rw [read_past _ _ _ _ _ (by omega)]
  cases n <;> simp [across]
  exact (L.read_past _ _ _ _ (by omega)).symm

theorem moveP (ha : L.Step false i a a') (hb : L.Step true i b b') :
    L.Step false (!i) (L.predP i a b) (L.predP (!i) a' b') := by
  constructor
  · intro n u j hp
    rw [readP _ _ _ _ _ _ _ hp, readP _ _ _ _ _ _ _ (by simp [hp])]
    unfold pull
    by_cases h : ∃ t, L.shorten n t = u
    · obtain ⟨t|t,rfl⟩ := h <;> simp only [(L.shorten n).injective.extend_apply,
        Sum.elim_inl, Sum.elim_inr]
      · exact ha.next _ _ _ (by simp [hp])
      · exact hb.next _ _ _ (by simp [hp])
    · simp [Function.extend_apply' _ _ _ h]
  · intro _ t ht
    exact L.fill_off _ _ ht
  · simp

theorem moveM (hb : L.Step true i b b') :
    L.Step false i (L.predM i b) (L.predM (!i) b') := by
  constructor
  · intro n u j hp
    rw [readM _ _ _ _ _ _ hp, readM _ _ _ _ _ _ (by simp [hp])]
    exact hb.next _ _ _ hp
  · rintro rfl t ht
    rw [predM, fill_off _ _ _ ht, carry_zero _ (fun p => hb.pad rfl _ (L.offB p))]
    rfl
  · simp

theorem moveN (hb : L.Step true i b b') :
    L.Step true (!i) (L.predN i b) (L.predN (!i) b') := by
  constructor
  · intro n u j hp
    rw [readN _ _ _ _ _ _ hp, readN _ _ _ _ _ _ (by simp [hp])]
    cases n with
    | zero => rfl
    | succ n =>
      cases j with
      | zero =>
        simp at hp
        subst i
        exact (hb.root rfl rfl _ _).symm
      | succ j => exact hb.next _ _ j (by simpa using hp)
  · intro _ t ht
    exact L.fill_off _ _ ht
  · intro _ hi n u
    simp at hi
    subst i
    refine (L.readN true b' n u 0 rfl).trans ?_
    cases n <;> rfl

theorem extra (b : Word G k) :
    L.Step true false (L.predT b) (L.predN false b) := by
  constructor
  · intro n u j hp
    rw [readT _ _ _ _ _ hp, readN _ _ _ _ _ _ (by simp [hp])]
    cases n <;> rfl
  · intro _ t ht
    exact L.fill_off _ _ ht
  · simp

theorem heads (ha : L.Step false false a a') (hb : L.Step true false b b')
    (hp : L.predP true a' b' = 0) : a = 0 ∧ b = 0 := by
  have e (n u j) (hj : odd j = false) : L.pull true a' b' n u j = 0 := by
    rw [← readP _ _ _ _ _ _ _ hj, hp, read_zero]
  constructor
  · apply L.zero_of_read a _ (ha.pad rfl)
    intro n u j hj h
    rw [ha.next _ _ _ h]
    by_cases hn : j < n
    · cases n with
      | zero => omega
      | succ n =>
        have he := e n (L.shorten n (.inl u)) j h
        rw [pull, (L.shorten n).injective.extend_apply] at he
        exact he
    · exact L.read_past _ _ _ _ (by omega)
  · apply L.zero_of_read b _ (hb.pad rfl)
    intro n u j hj h
    rw [hb.next _ _ _ h]
    by_cases hn : j < n
    · cases n with
      | zero => omega
      | succ n =>
        have he := e n (L.shorten n (.inr u)) j h
        rw [pull, (L.shorten n).injective.extend_apply] at he
        exact he
    · exact L.read_past _ _ _ _ (by omega)

theorem lastHead (hm : L.predM false b = 0) (ht : L.predT b = 0) : b = 0 := by
  apply L.extSlots
  · intro p
    have h := congrFun hm (L.slots (.inr (L.inject p)))
    rw [predM, fill_off _ _ _ (L.offA _)] at h
    exact (L.carry_at b p).symm.trans h
  · intro p
    change b (L.loc true false p) = 0
    rw [← L.read_pos b p]
    obtain ⟨n,u,j,_,hp⟩ := p
    change L.read true false b n u j = 0
    obtain ⟨u|u,rfl⟩ := (L.splitB n).surjective u
    · rw [← readM _ _ _ _ _ _ hp, hm, read_zero]
    · have h := L.readT b (n+1) u j hp
      rw [ht, read_zero] at h
      exact h.symm

end NetworkCoding.GroupNetwork.Layout
