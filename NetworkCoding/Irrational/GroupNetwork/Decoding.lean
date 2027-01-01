module

public import NetworkCoding.Irrational.GroupNetwork.Paths

/-! # Propagating evidence and recovering the source heads -/

@[expose] public section

namespace NetworkCoding.GroupNetwork.System

variable {X : Type} {D : System X} {n : ℕ} {z z' : Tape X}
  (hz : D.Fits (n+1) z) (hz' : D.Fits (n+1) z')
include hz hz'

theorem evidenceP
    (ha : D.evidence (n+1) false z = D.evidence (n+1) false z')
    (hb : D.evidence (n+1) true z = D.evidence (n+1) true z')
    (hr : D.restP n z = D.restP n z') :
    D.evidence n false z = D.evidence n false z' := by
  have pm := (Prod.mk.inj hr).1
  funext d
  have e := D.transportP (hz d (by omega)) (hz' d (by omega)) (track (n+1) (d.val+1))
    (congrFun pm ⟨d.val+1,by omega⟩) (by simpa using congrFun pm d.castSucc)
    (congrFun ha d.castSucc) (congrFun hb d.castSucc)
  simpa [evidence] using e

theorem decodeP
    (ha : D.evidence (n+1) false z = D.evidence (n+1) false z')
    (hb : D.evidence (n+1) true z = D.evidence (n+1) true z')
    (hr : D.restP n z = D.restP n z') (ht : head n false z = head n false z') :
    head (n+1) false z = head (n+1) false z' ∧ head (n+1) true z = head (n+1) true z' := by
  have pm := congrFun (Prod.mk.inj hr).1 (Fin.last n)
  have da := congrFun ha (Fin.last n)
  have db := congrFun hb (Fin.last n)
  simp only [evidence,Fin.val_last,track_self] at da db
  have ep : D.pm (!odd (n+1)) true (z n) = D.pm (!odd (n+1)) true (z' n) := by simpa using pm
  exact ⟨D.topA (hz n (by omega)) (hz' n (by omega)) ep ht da db,
    D.topB (hz n (by omega)) (hz' n (by omega)) ep ht da db⟩

theorem evidenceM
    (hb : D.evidence n true z = D.evidence n true z')
    (hr : D.restM n z = D.restM n z') :
    D.evidence n false z = D.evidence n false z' ∧
    D.evidence (n+1) true z = D.evidence (n+1) true z' := by
  simp only [restM,Prod.mk.injEq] at hr
  obtain ⟨hm,hn,_,ht,_⟩ := hr
  constructor
  · funext d
    exact D.transportM (hz d (by omega)) (hz' d (by omega)) (track n (d.val+1))
      (congrFun hm ⟨d.val+1,by omega⟩) (by simpa using congrFun hm d.castSucc)
      (congrFun hb d)
  · funext d
    by_cases he : d.val = n
    · have e := D.firstDiff hz.back hz'.back ht (by simpa using congrFun hn (Fin.last n))
      simpa [evidence,he] using e
    have hd : d.val < n := by omega
    have e := D.transportN (hz d d.isLt) (hz' d d.isLt) (track n (d.val+1))
      (congrFun hn ⟨d.val+1,by omega⟩) (by simpa using congrFun hn d)
      (congrFun hb ⟨d,hd⟩)
    simpa [evidence] using e

theorem decodeM (hr : D.restM n z = D.restM n z') (ha : head n false z = head n false z')
    (hb : head (n+1) true z = head (n+1) true z') : head n true z = head n true z' := by
  simp only [restM,Prod.mk.injEq] at hr
  exact D.last hz.back hz'.back (by simpa using congrFun hr.1 (Fin.last n)) hr.2.2.2.1 ha hb

end NetworkCoding.GroupNetwork.System
