import Risch.G5.K.Run
import Risch.GC.K.G4a

/-!
# K0-3: G5's certificate checks without the support check over `K` (G5 `RouteBDefs`, generic)

`main`'s route (b) (ADR 0054 amendment E, item 5): `checkK5Rest`, `discRank5Rest` are `checkK5`,
`discRank5` without the extended support's `checkSupp`. Over `K` they are D.2's `checkK5K`,
`discRank5K` without that conjunct: every other conjunct verbatim, the service read at `c.p`
(`D.atPrime`) as in D.2. Proof-internal; the equations relate them to D.2's checks.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

/-- `checkK5K` without the extended support's `checkSuppK` (route (b)): `checkPrinK` replaced by
`checkPrinRest`; every other conjunct verbatim. -/
def checkK5RestK (inp : TorInput5K K W) (c : KCert5K K W) : Bool :=
  match Risch.GC.K.superF inp.C, D.atPrime c.p inp.C.n with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPtK w).1
    let yA := (ratPtK w).2
    let d := degEK s' c.E
    checkRepOldK S inp.C inp.B inp.Bi inp.s c.rep &&
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    Risch.GC.K.checkMults s' c.E && discAllK R xA yA s' c.E &&
    1 ≤ d && G5.notDA c.E c.A &&
    Risch.GC.K.checkPrinRest inp.C inp.B inp.mc s' (G5.scaleM c.m (extDK inp.D c.ext))
      (G5.xMults c.E c.A d) c.pc &&
    leftInvPK R c.L (taylorMK inp.C.n f xA yA d.toNat) d.toNat

/-- `discRank5K` without its `checkSuppK` conjunct (route (b)); every other conjunct verbatim. -/
def discRank5RestK (inp : TorInput5K K W) (c : KCert5K K W) : Bool :=
  match Risch.GC.K.superF inp.C, D.atPrime c.p inp.C.n with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degEK s' c.E
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    Risch.GC.K.checkMults s' c.E && discAllK R (ratPtK w).1 (ratPtK w).2 s' c.E && 1 ≤ d &&
    G5.notDA c.E c.A &&
    leftInvPK R c.L (taylorMK inp.C.n f (ratPtK w).1 (ratPtK w).2 d.toNat) d.toNat

theorem checkK5K_eq_restK (inp : TorInput5K K W) (c : KCert5K K W) :
    checkK5K S D inp c = (checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) && checkK5RestK S D inp c) := by
  unfold checkK5K checkK5RestK
  cases Risch.GC.K.superF inp.C with
  | none => simp
  | some f =>
    cases D.atPrime c.p inp.C.n with
    | none => simp
    | some R =>
      simp only [checkPrinK, Risch.GC.K.checkPrinRest]
      cases checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci
        (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) <;> simp

theorem discRank5K_eq_restK (inp : TorInput5K K W) (c : KCert5K K W) :
    discRank5K S D inp c = (checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) && discRank5RestK D inp c) := by
  unfold discRank5K discRank5RestK
  cases Risch.GC.K.superF inp.C with
  | none => simp
  | some f =>
    cases D.atPrime c.p inp.C.n with
    | none => simp
    | some R => simp only [Bool.and_assoc]

variable {S} in
/-- `checkK5_discRankK` without the support check (route (b)). -/
theorem checkK5RestK_discRankK (inp : TorInput5K K W) (c : KCert5K K W)
    (h : checkK5RestK S D inp c = true) : discRank5RestK D inp c = true := by
  unfold checkK5RestK at h
  unfold discRank5RestK
  cases hf : Risch.GC.K.superF inp.C with
  | none => simp [hf] at h
  | some f =>
    cases hR : D.atPrime c.p inp.C.n with
    | none => simp [hf, hR] at h
    | some R =>
      simp only [hf, hR, Risch.GC.K.checkPrinRest, Bool.and_eq_true] at h ⊢
      tauto

end Risch.G5.K
