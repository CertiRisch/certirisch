import Risch.Spec.Tower.P11bRefines
import Risch.Rational.LogDeriv

/-! # ADR 0036 M5: the corpus subset in `Test/` (one entry per `runUW` route)

The compiled runner `Scripts/SpecCorpus.lean` (`scripts/run_speccorpus.py`, no lock) compares the
specification path with `risch` on all of `corpus/explog.json`. Here, one entry per route, by
`#guard`: the specification's verdict (E5f's computable copy of `specAnswer p11bLevel`, equal by
`rfl`) equals `risch`'s, it is not `unknown`, and both `integral` certificates pass
`checkTowerIntegral`; the perturbed implementation (top `int` at an exp step answered `no`) changes
the P11a verdict, so the comparison can fail.
- **P10** (log tower): `S-prim-log`, `∫ log x` on `ℚ(x)(log x)`;
- **P11a** (log below exp): `X-expx-1x`, `∫ (1 + x)·eˣ` on `ℚ(x)(eˣ)`;
- **P11b** (a log step over an exp step): `H-log-over-exp`, `∫ eˣ·log(1 + eˣ)/(1 + eˣ)` on
  `ℚ(x)(eˣ)(log(1 + eˣ))`. -/

namespace Risch.S1.TM5

open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev t2 : Lvl 2 := LvlK.t 1
abbrev B := Tower.base

theorem x0_ne : x0 ≠ 0 := by decide
abbrev Tlog : Tower 1 := B.snoc (.log x0 x0_ne)
abbrev Texp : Tower 1 := B.snoc (.exp x0)
/-- `ℚ(x)(eˣ)(log(1 + eˣ))` (`1 + eˣ ≠ 0` decided at run time, as the corpus runner's `build` does;
the `#guard` below checks the log branch was taken). -/
def Tlx : Tower 2 :=
  if h : (1 + t1 : Lvl 1) = 0 then Texp.snoc (.exp 0) else Texp.snoc (.log (1 + t1) h)
#guard (match Tlx with | .snoc _ (.log _ _) => true | _ => false)

def specA {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{0} T).Q Unit :=
  report (libOracle T) (spec p11bImpl.{0} T f)

theorem specA_eq {n : ℕ} (T : Tower n) (f : Lvl n) :
    specA T f = specAnswer p11bLevel.{0}.toLevelImpl T f := rfl

/-- The perturbed implementation (as `Scripts/SpecCorpus.lean`'s). -/
def pertImpl : {n : ℕ} → (T : Tower n) → Impl (CompBelow.{0} T) (levelClass.{0} T)
  | _, .snoc T' (.exp b) => fun q => match q with
    | .int _ => .ret .no
    | q => implComp p11bImpl.{0} (T'.snoc (.exp b)) q
  | _, T => implComp p11bImpl.{0} T

def pertA {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{0} T).Q Unit :=
  report (libOracle T) (match checkTower T with
    | .relation w => .ret (.invalid w)
    | _ => flatten (pertImpl T) (.ask (LQ.int f) fun o => match o with
        | some (some c) => .ret (.pos c)
        | some none => .ret .neg
        | none => .ret .neg))

def ak {n : ℕ} {T : Tower n} {f : Lvl n} : Answer (TowerIntegralCert T f) (TowerRelation T)
    (Comp.{0} T).Q Unit → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower" | .refused _ => "refused"

def rk {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral" | .notElementary => "notElementary" | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def certOk {n : ℕ} {T : Tower n} {f : Lvl n} : Answer (TowerIntegralCert T f) (TowerRelation T)
    (Comp.{0} T).Q Unit → Bool
  | .integral c => checkTowerIntegral T f c
  | _ => true

def rCertOk {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → Bool
  | .integral c _ => checkTowerIntegral T f c
  | _ => true

def route {n : ℕ} (T : Tower n) : String :=
  if T.isLogB then "P10" else if T.isLogBelowExpB then "P11a" else "P11b"

-- P10: `S-prim-log`
abbrev fP10 : Lvl 1 := t1
#guard route Tlog == "P10"
#guard ak (specA Tlog fP10) == "integral"
#guard ak (specA Tlog fP10) == rk (risch Tlog fP10)
#guard certOk (specA Tlog fP10) && rCertOk (risch Tlog fP10)

-- P11a: `X-expx-1x`
abbrev fP11a : Lvl 1 := t1 + t1 * LvlK.up x0
#guard route Texp == "P11a"
#guard ak (specA Texp fP11a) == "integral"
#guard ak (specA Texp fP11a) == rk (risch Texp fP11a)
#guard certOk (specA Texp fP11a) && rCertOk (risch Texp fP11a)
-- the perturbation changes this verdict (the comparison can fail)
#guard ak (pertA Texp fP11a) == "notElementary"
#guard ak (pertA Texp fP11a) != rk (risch Texp fP11a)

-- P11b: `H-log-over-exp`
abbrev fP11b : Lvl 2 := LvlK.up t1 * t2 / (1 + LvlK.up t1)
#guard route Tlx == "P11b"
#guard ak (specA Tlx fP11b) == "integral"
#guard ak (specA Tlx fP11b) == rk (risch Tlx fP11b)
#guard certOk (specA Tlx fP11b) && rCertOk (risch Tlx fP11b)

end Risch.S1.TM5
