module

public import NetworkCoding.Irrational.TwoPair.Shares

/-!
# Counting successful pairs

Fix a successful input pair and count compatible processor inputs. The bounds
on the sum of these counts and on the sum of their reciprocals give the success exponent.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoPair

open GroupNetwork (Label Request demand c)
open Finset
open scoped Classical

open Node Network

variable {A : Type} [Nonempty A] {k l : ℕ} (C : graph.Code A k l)

namespace Read

def sig (s : C.successSet) (a b : Node) (h : a ∈ pred b) :=
  C.signals s.val ⟨(a,b),h⟩

def U (s : C.successSet) := sig C s (src false) hub (by simp [pred])
def X (i : Track) (s : C.successSet) := sig C s (src false) (x i) (by simp [pred])
def Y (i : Track) (s : C.successSet) := sig C s (src true) (y i) (by simp [pred])
def W (s : C.successSet) (i : Track) := sig C s (mix i) (out i) (by simp [pred])
def Q (s : C.successSet) (i : Track) :=
  sig C s (proc i) (dst true) (mem_image_of_mem _ (mem_univ _))
def F (s : C.successSet) : Wire → Word A l
  | .inl i => X C i s
  | .inr g => sig C s (compute (plan g)) (gate g) (by simp [pred])

variable {C} {s t : C.successSet}

theorem relay {a b : Node} {h : a ∈ pred b} (ha : ∀ i, src i ≠ a)
    (e : ∀ d (hd : d ∈ pred a), sig C s d a hd = sig C t d a hd) :
    sig C s a b h = sig C t a b h :=
  C.local_signals.relay_eq (e := ⟨(a,b),h⟩) ha (funext fun d => e _ d.property)

theorem split_eq {a b d : Node} (h : a ∈ pred b) {hd : d ∈ pred a}
    (ha : ∀ i, src i ≠ a) (hp : pred a = {d})
    (e : sig C s d a hd = sig C t d a hd) : sig C s a b h = sig C t a b h := by
  apply relay ha
  intro u hu
  obtain rfl := mem_singleton.mp (hp ▸ hu : u ∈ ({d} : Finset Node))
  exact e

theorem wire_eq (z : Wire) (e : F C s z = F C t z) {b : Node} (h : place z ∈ pred b) :
    sig C s (place z) b h = sig C t (place z) b h := by
  cases z with
  | inl i => exact split_eq h (by simp [place]) rfl (show X C i s = X C i t from e)
  | inr g =>
    unfold F at e
    exact split_eq h (by simp [place]) rfl e

theorem gate_eq (g : Gate) (e : ∀ z ∈ inputs g, F C s z = F C t z) :
    F C s (.inr g) = F C t (.inr g) := by
  apply relay (by simp)
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  exact wire_eq _ (e _ hz) _

theorem y_eq (e : Q C s = Q C t) (i : Track) : Y C i s = Y C i t := by
  apply C.local_signals.source_eq (i := true) rfl
  apply C.demand_eq true s.property t.property
  funext u
  obtain ⟨d,hd⟩ := u
  change Node at d
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show d ∈ univ.image proc from hd)
  exact congrFun e j

theorem identify (hw : W C s = W C t) (hq : Q C s = Q C t) : s = t := by
  apply Subtype.ext
  funext i
  change Bool at i
  cases i
  · apply C.demand_eq false s.property t.property
    funext u
    obtain ⟨d,hd⟩ := u
    change Node at d
    change d ∈ univ.image y ∪ univ.image out at hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact split_eq hd (by simp) rfl (y_eq hq i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact split_eq hd (by simp) rfl (congrFun hw i)
  · apply C.demand_eq true s.property t.property
    funext u
    obtain ⟨d,hd⟩ := u
    change Node at d
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show d ∈ univ.image proc from hd)
    exact congrFun hq j

def key (C : graph.Code A k l) (s : C.successSet) := (U C s,Q C s)

theorem w_eq (e : key C s = key C t) (i : Track)
    (hs : ∀ z ∈ sides i, F C s z = F C t z) : W C s i = W C t i := by
  apply relay (by simp)
  intro d hd
  rcases mem_insert.mp hd with rfl|h
  · exact split_eq hd (by simp) rfl (y_eq (Prod.mk.inj e).2 i)
  rcases mem_union.mp h with h|h
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact wire_eq z (hs z hz) hd
  split at h <;> simp at h
  subst d
  exact split_eq hd (by simp) rfl (show U C s = U C t from (Prod.mk.inj e).1)

theorem separate (e : key C s = key C t) (h : ∀ i, X C i s = X C i t) : s = t := by
  have all (z : Wire) : F C s z = F C t z := by
    induction z using WellFounded.induction (measure height).wf with
    | h z ih =>
      cases z with
      | inl i => exact h i
      | inr g =>
        apply gate_eq
        intro u hu
        apply ih u
        exact lt_trans (Nat.lt_succ_of_le (Finset.le_sup hu)) (calc_lt g)
  exact identify (funext fun i => w_eq e i fun z _ => all z) (Prod.mk.inj e).2

variable (C)

/-- Evaluate both splitter recodings and the processor on arbitrary
incoming words, even when no source messages produce the pair. The first
components of the three views have empty domain. -/
def q (i : Track) (z : Word A l × Word A l) : Word A l :=
  C.encode ⟨(proc i,dst true),mem_image_of_mem proc (mem_univ i)⟩
    (fun _ => Classical.arbitrary _, fun d =>
      C.encode ⟨(d.val,proc i),d.property⟩
        (fun _ => Classical.arbitrary _, fun _ => if (d.val : Node) = out i then z.1 else z.2))

theorem q_spec (i : Track) (s : C.successSet) : q C i (W C s i,X C i s) = Q C s i := by
  refine Eq.trans ?_ (C.encode.solves s.val
    ⟨(proc i,dst true),mem_image_of_mem proc (mem_univ i)⟩).symm
  apply congrArg (C.encode _)
  apply Prod.ext
  · funext a
    have e : src a.val = proc i := a.property
    contradiction
  funext d
  refine Eq.trans ?_ (C.encode.solves s.val ⟨(d.val,proc i),d.property⟩).symm
  apply congrArg (C.encode _)
  obtain ⟨d,hd⟩ := d
  change Node at d
  change d ∈ ({out i,x i} : Finset Node) at hd
  rcases mem_insert.mp hd with rfl|h
  · apply Prod.ext
    · funext a
      have e : src a.val = out i := a.property
      contradiction
    funext u
    obtain ⟨u,hu⟩ := u
    change Node at u
    obtain rfl := mem_singleton.mp (show u ∈ ({mix i} : Finset Node) from hu)
    exact ite_eq_left rfl
  · obtain rfl := mem_singleton.mp h
    apply Prod.ext
    · funext a
      have e : src a.val = x i := a.property
      contradiction
    funext u
    obtain ⟨u,hu⟩ := u
    change Node at u
    obtain rfl := mem_singleton.mp (show u ∈ ({src false} : Finset Node) from hu)
    exact ite_eq_right (show x i ≠ out i by simp)

variable [Fintype A]

/-- Off the successful set a missing preimage can be filled arbitrarily.
On successes `hit` proves the default branch is never taken. -/
def choices (i : Track) (a b : Word A l) :=
  let T := univ.filter fun z => q C i (a,z) = b
  if T.Nonempty then T else {Classical.arbitrary (Word A l)}

def pre (i : Track) (s : C.successSet) :=
  univ.filter fun z => q C i (W C s i,z) = Q C s i

theorem hit (i : Track) (s : C.successSet) : X C i s ∈ pre C i s := by simp [pre,q_spec]

theorem choices_eq (i : Track) (s : C.successSet) :
    choices C i (W C s i) (Q C s i) = pre C i s := by
  exact ite_eq_left (show (pre C i s).Nonempty from ⟨_,hit C i s⟩)

def D (s : C.successSet) : ℝ := ∏ i, ((pre C i s).card : ℝ)

theorem d_pos (s : C.successSet) : 0 < D C s :=
  prod_pos fun i _ => by exact_mod_cast card_pos.mpr ⟨_,hit C i s⟩

variable [Fintype C.successSet]

theorem multiplicity {S T I : Type} [Fintype S] [Fintype T] [Fintype I]
    (P : I → S → Finset T) (f : S → I → T)
    (det : ∀ s t, f s = f t → (∀ i, ∃ z ∈ P i s, z ∈ P i t) → s = t) :
    (∑ s, ∏ i, ((P i s).card : ℝ)) ≤ (Fintype.card T : ℝ) ^ (Fintype.card I + Fintype.card I) := by
  let recd : (Σ s : S, (i : I) → ↥(P i s)) →
      (I → T) × (I → T) := fun p => (f p.1,fun i => (p.2 i).val)
  have inj : Function.Injective recd := by
    rintro ⟨s,a⟩ ⟨t,b⟩ e
    obtain ⟨hw,hx⟩ := Prod.mk.inj e
    have eq := det s t hw (fun i => ⟨_,(a i).property,by
      rw [show (a i).val = (b i).val from congrFun hx i]; exact (b i).property⟩)
    cases eq
    exact congrArg (Sigma.mk s) (funext fun i => Subtype.ext (congrFun hx i))
  have hc := Fintype.card_le_of_injective recd inj
  rw [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,← pow_add] at hc
  simp only [Fintype.card_pi,Fintype.card_coe] at hc
  exact_mod_cast hc

theorem sum_d : ∑ s, D C s ≤ (Fintype.card (Word A l) : ℝ) ^ (74 : ℕ) := by
  have hc := multiplicity (pre C) (W C) (by
    intro s t hw ex
    apply identify hw
    funext i
    obtain ⟨z,hs,ht⟩ := ex i
    rw [← (mem_filter.mp hs).2,← (mem_filter.mp ht).2,hw])
  rw [counts.2.1] at hc
  exact hc

theorem sum_inv [Nontrivial (Word A l)] :
    ∑ s, (D C s)⁻¹ ≤ (Fintype.card (Word A l) : ℝ) ^ (38+34+c) := by
  let K : ℝ := Fintype.card (Word A l)
  have hp : 0 < K := by unfold K; positivity
  rw [← sum_fiberwise univ (key C)]
  refine (sum_le_sum (g := fun _ => K ^ (34+c)) ?_).trans_eq ?_
  · intro u _
    have hit' (i : Track) (s : C.successSet) :
        X C i s ∈ choices C i (W C s i) (Q C s i) := by rw [choices_eq]; exact hit C i s
    simp only [D,← choices_eq]
    apply select_all (X C) (fun i s => choices C i (W C s i) (Q C s i)) hit'
    intro V hv ok
    have eq (s t : ↥V) : key C s.val = key C t.val :=
      (mem_filter.mp (hv s.property)).2.trans (mem_filter.mp (hv t.property)).2.symm
    have H : Sheet (fun s : ↥V => F C s.val) := by
      constructor
      · exact fun s t h => Subtype.ext (separate (eq s t) h)
      · exact fun g _ _ => gate_eq g
      · intro i s t h
        have ew := w_eq (eq s t) i h
        have eq' := congrFun (Prod.mk.inj (eq s t)).2 i
        apply ok i _ s.property _ t.property
        · simp only [choices_eq,pre,mem_filter,mem_univ,true_and,← ew,← eq',q_spec]
        · simp only [choices_eq,pre,mem_filter,mem_univ,true_and,ew,eq',q_spec]
    simpa only [Fintype.card_coe] using H.bound
  · rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,show Fintype.card (Track → Word A l) = Fintype.card (Word A l) ^ Fintype.card Track from Fintype.card_fun,counts.2.1,
      Nat.cast_mul,Nat.cast_pow]
    change K * K ^ (37 : ℕ) * K ^ (34+c) = K ^ _
    rw [← pow_succ',
      ← Real.rpow_natCast,← Real.rpow_add hp]
    congr 1
    push_cast
    ring


theorem count [Nontrivial (Word A l)] :
    (Fintype.card C.successSet : ℝ) ≤ (Fintype.card (Word A l) : ℝ) ^ (73+c/2) := by
  let K : ℝ := Fintype.card (Word A l)
  have hp : 0 < K := by unfold K; positivity
  by_cases he : Nonempty C.successSet
  · have hd := sum_pos (s := (univ : Finset C.successSet)) (fun s _ => d_pos C s) univ_nonempty
    have cs := sq_sum_div_le_sum_sq_div univ (fun _ => (1 : ℝ)) (fun s _ => d_pos C s)
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow,one_div] at cs
    have h := (div_le_iff₀ hd).mp (cs.trans (sum_inv C))
    have g := h.trans (mul_le_mul_of_nonneg_left (sum_d C) (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    change _ ≤ (K ^ (73+c/2))^2
    refine g.trans_eq ?_
    change K ^ (38+34+c) * K ^ (74 : ℕ) = _
    rw [← Real.rpow_natCast K 74,← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  · have := not_nonempty_iff.mp he
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity

end Read

theorem success_bound [Finite A] [Nontrivial A] :
    C.successFraction ≤ (Nat.card A : ℝ) ^ ((73+c/2)*l - 2*k) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite C.successSet
  have : NeZero l := ⟨C.positive.ne'⟩
  have h := Read.count C
  have hp : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have e : Nat.card (graph.Input A k) = Nat.card A ^ (k*2) := by
    change Nat.card (Bool → Fin k → A) = _
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,← pow_mul]; simp
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Word,Nat.card_fun,Nat.card_fin,
    Nat.cast_pow,← Real.rpow_natCast_mul hp.le] at h
  rw [Code.successFraction,e,Nat.cast_pow]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_sub hp]
  congr 1
  push_cast
  ring


end NetworkCoding.TwoPair
