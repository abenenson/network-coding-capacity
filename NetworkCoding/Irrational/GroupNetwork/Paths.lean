module

public import NetworkCoding.Irrational.GroupNetwork.Pairs
public import NetworkCoding.Irrational.GroupNetwork.Layout

/-!
# Alternating paths

Site d is d steps before the final site. A length-n path starts at
site n and ends at site zero. Its evidence at index d is the outgoing
difference from site d+1.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.GroupNetwork

abbrev Tape (X : Type) := ℕ → Site X

def track (n d : ℕ) : Bool := odd n ^^ odd d

@[simp] theorem track_self (n : ℕ) : track n n = false := by simp [track]
@[simp] theorem track_long (n d : ℕ) : track (n+1) d = !track n d := by
  simp [track]
@[simp] theorem track_adj (n d : ℕ) : track n (d+1) = !track n d := by
  simp [track]

variable {X : Type}

def book (n : ℕ) (z : Tape X) : Fin (n+1) → Site X := fun d => z d

def path (n : ℕ) (s : Bool) (z : Tape X) : Fin (n+1) → X :=
  fun d => z d s (track n d)

def head (n : ℕ) (s : Bool) (z : Tape X) := z n s false

theorem same_head {n : ℕ} {s : Bool} {z z' : Tape X} (e : path n s z = path n s z') :
    head n s z = head n s z' := by
  simpa [head,path] using congrFun e (Fin.last n)

namespace System

variable (D : System X)

def Fits (n : ℕ) (z : Tape X) : Prop :=
  ∀ d, d < n → D.Has (odd (d+1)) (z (d+1)) (z d)

def evidence (n : ℕ) (s : Bool) (z : Tape X) : Fin n → X :=
  fun d => D.df (odd (d.val+1)) s (track n (d.val+1)) (z (d.val+1)) (z d)

variable {D} {n : ℕ} {z z' : Tape X}

theorem Fits.back (hz : D.Fits (n+1) z) :
    D.Has (odd n) (z n) (z (n+1)) := by simpa using D.flip (hz n (by omega))

theorem Fits.localSite (hz : D.Fits (n+1) z) {d : ℕ} (hd : d ≤ n) :
    D.Has (odd d) (z d) (z (d+1)) := by simpa using D.flip (hz d (by omega))

theorem Fits.diff {s : Bool} (hz : D.Fits n z) (hz' : D.Fits n z')
    (e : path n s z = path n s z') : D.evidence n s z = D.evidence n s z' := by
  funext d
  apply D.diff_pair (hz d d.isLt) (hz' d d.isLt)
  · exact congrFun e ⟨d+1,by omega⟩
  · simpa [path] using congrFun e ⟨d,by omega⟩

variable (D)

/-- Masks, retained opposite B frames, and the two unused initial frames. -/
def restP (n : ℕ) (z : Tape X) :=
  ((fun d : Fin (n+1) => D.pm (odd d) (track (n+1) d) (z d)),
   (fun d : Fin (n+1) => z d true (track n d)), z (n+1) false true,z (n+1) true true)

/-- M and N masks, retained opposite A frames, backward T and three unused frames. -/
def restM (n : ℕ) (z : Tape X) :=
  ((fun d : Fin (n+1) => D.mm (odd d) (track n d) (z d)),
   (fun d : Fin (n+1) => D.nm (odd d) (track n d) (z d)),
   (fun d : Fin (n+1) => z d false (!track n d)),
   D.tm (odd n) (z n) (z (n+1)), z (n+1) false false,z (n+1) false true,z (n+1) true true)

variable {D} (hz : D.Fits (n+1) z) (hz' : D.Fits (n+1) z')
include hz hz'

theorem regenerateP (ha : path (n+1) false z = path (n+1) false z')
    (hb : path (n+1) true z = path (n+1) true z')
    (hr : D.restP n z = D.restP n z') : book (n+1) z = book (n+1) z' := by
  simp only [restP, Prod.mk.injEq] at hr
  funext d
  by_cases hd : d.val = n+1
  · have e := same_head ha
    have f := same_head hb
    unfold book
    rw [hd]
    funext s i
    cases s <;> cases i
    · exact e
    · exact hr.2.2.1
    · exact f
    · exact hr.2.2.2
  have h : d.val ≤ n := by omega
  have a : z d false (track (n+1) d) = z' d false (track (n+1) d) := congrFun ha d
  have b : z d true (track (n+1) d) = z' d true (track (n+1) d) := congrFun hb d
  have c : z d true (!track (n+1) d) = z' d true (!track (n+1) d) := by
    simpa using congrFun hr.2.1 ⟨d,Nat.lt_succ_of_le h⟩
  have g := D.restoreP (hz.localSite h) (hz'.localSite h) _
    (congrFun hr.1 ⟨d,Nat.lt_succ_of_le h⟩) a b c
  funext s i
  unfold book
  cases ht : track (n+1) d <;> rw [ht] at a b c g <;> cases s <;> cases i <;> assumption

theorem regenerateM (hb : path n true z = path n true z')
    (hr : D.restM n z = D.restM n z') : book (n+1) z = book (n+1) z' := by
  simp only [restM, Prod.mk.injEq] at hr
  obtain ⟨hm,hn,ha,ht,hu,hv,hw⟩ := hr
  have src (d : ℕ) (h : d ≤ n) : z d true (track n d) = z' d true (track n d) :=
    congrFun hb ⟨d,Nat.lt_succ_of_le h⟩
  funext d
  by_cases hd : d.val = n+1
  · have e := D.restoreT hz.back hz'.back ht (same_head hb)
    unfold book
    rw [hd]
    funext s i
    cases s <;> cases i <;> assumption
  have h : d.val ≤ n := by omega
  let t : Fin (n+1) := ⟨d,Nat.lt_succ_of_le h⟩
  have b := src d h
  have a := D.restoreM (hz.localSite h) (hz'.localSite h) _ (congrFun hm t) b
  have c : z d false (!track n d) = z' d false (!track n d) := congrFun ha t
  have f : z d true (!track n d) = z' d true (!track n d) := by
    have nn : D.nm (odd d) (track n d) (z d) = D.nm (odd d) (track n d) (z' d) := congrFun hn t
    cases hi : track n d <;> rw [hi] at nn b
    · exact D.restoreN (hz.localSite h) (hz'.localSite h) nn b
    · have hlt : d.val < n := by
        by_contra! he
        rw [show d.val = n by omega, track_self] at hi
        contradiction
      have prev := src (d+1) hlt
      rw [track_adj,hi] at prev
      apply D.oddB (hz d (by omega)) (hz' d (by omega)) _ b prev
      simpa using nn
  funext s i
  unfold book
  cases hi : track n d <;> rw [hi] at a b c f <;> cases s <;> cases i <;> assumption

end System

end NetworkCoding.GroupNetwork
