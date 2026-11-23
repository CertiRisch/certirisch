import Risch.G5.Defs
import Risch.GC.Div.G4a

/-!
# ADR 0054 route (b): G5's certificate checks without the support check

`checkK5` and `discRank5` read the extended support through `checkSupp` (inside `checkPrin` for
`checkK5`), which needs a Round-2 certificate. Route (b) (ADR 0054 amendment E, item 5) restates the
certificate-level lemmas on `SuppFacts` of the extended support. These are the two checks without
that conjunct: every other conjunct is verbatim, and `checkK5Rest` uses GC's `checkPrinRest`
(`checkPrin = checkSupp && checkPrinRest`, `checkPrin_eq`). The equations below relate them to the
signed-off checks.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

/-- `checkK5` without the extended support's `checkSupp` (route (b)): `checkPrin` replaced by
`checkPrinRest`; every other conjunct verbatim. -/
def checkK5Rest (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPt w).1
    let yA := (ratPt w).2
    let d := degE s' c.E
    checkRepOld inp.C inp.B inp.Bi inp.s c.rep &&
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p xA yA s' c.E &&
    1 ≤ d && notDA c.E c.A &&
    checkPrinRest inp.C inp.B inp.mc s' (scaleM c.m (extD inp.D c.ext)) (xMults c.E c.A d) c.pc &&
    leftInvP c.p c.L (taylorM inp.C.n f xA yA d.toNat) d.toNat

/-- `discRank5` without its `checkSupp` conjunct (route (b)); every other conjunct verbatim. -/
def discRank5Rest (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degE s' c.E
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p (ratPt w).1 (ratPt w).2 s' c.E && 1 ≤ d && notDA c.E c.A &&
    leftInvP c.p c.L (taylorM inp.C.n f (ratPt w).1 (ratPt w).2 d.toNat) d.toNat

theorem checkK5_eq_rest (inp : TorInput5) (c : KCert5) :
    checkK5 inp c = (checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) &&
      checkK5Rest inp c) := by
  unfold checkK5 checkK5Rest
  cases superF inp.C with
  | none => simp
  | some f =>
    simp only [checkPrin, checkPrinRest]
    cases checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) <;> simp

theorem discRank5_eq_rest (inp : TorInput5) (c : KCert5) :
    discRank5 inp c = (checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) &&
      discRank5Rest inp c) := by
  unfold discRank5 discRank5Rest
  cases superF inp.C with
  | none => simp
  | some f => simp only [Bool.and_assoc]

/-- `checkK5_discRank` without the support check (route (b)). -/
theorem checkK5Rest_discRank (inp : TorInput5) (c : KCert5) (h : checkK5Rest inp c = true) :
    discRank5Rest inp c = true := by
  unfold checkK5Rest at h
  unfold discRank5Rest
  cases hf : superF inp.C with
  | none => simp [hf] at h
  | some f =>
    simp only [hf, checkPrinRest, Bool.and_eq_true] at h ⊢
    tauto

end Risch.G5
