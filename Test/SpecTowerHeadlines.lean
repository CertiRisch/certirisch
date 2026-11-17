import Risch.Spec.Tower.Headlines
import Risch.Rational.LogDeriv

/-! # ADR 0036 M4: the headlines instantiated (S23–S26)

S23 (`risch_verdict_eq_spec`) and S26 (`specAnswer_ne_unknown`) at `p11bLevel` on small towers
(`ℚ(x)(eˣ)`, `ℚ(x)(log x)`, `ℚ(x)(eˣ)(log x)`), with the verdicts they equate computed (`#guard`s on
a test-local copy of `specAnswer`, equal to it by `rfl`), both kinds of verdict occurring; S24 at an
arbitrary `LevelImpl`; and the case behind ADR 0036 §14.12 (Probe26): at `ℚ(x)(eˣ)(log x)` the step
tree for `int (eˣ·log x)` asks `li`, then `int` one level down, whose implementation says `.no`, so
the lifted strategy is `none` there (the path is not decisive and `step_decides` says nothing). -/

namespace Risch.S1.TH

open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev t2 : Lvl 2 := LvlK.t 1
abbrev B := Tower.base

theorem x0_ne : x0 ≠ 0 := by decide
theorem ux_ne : Lvl.up x0 ≠ (0 : Lvl 1) := (map_ne_zero _).mpr x0_ne

abbrev Texp : Tower 1 := B.snoc (.exp x0)
abbrev Tlog : Tower 1 := B.snoc (.log x0 x0_ne)
abbrev Tel : Tower 2 := Texp.snoc (.log (Lvl.up x0) ux_ne)

/-- E5f's test-local copy of `specAnswer p11bLevel` (computable; equal by `rfl`). -/
def specA {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{0} T).Q Unit :=
  report (libOracle T) (spec p11bImpl.{0} T f)

theorem specA_eq {n : ℕ} (T : Tower n) (f : Lvl n) :
    specA T f = specAnswer p11bLevel.{0}.toLevelImpl T f := rfl

def isUnknown {n : ℕ} {T : Tower n} {f : Lvl n} :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{0} T).Q Unit → Bool
  | .unknown _ => true
  | _ => false

/-! ## S23: the verdicts agree (computed), both kinds occurring -/

-- `∫ x·eˣ` (integral) and `∫ eˣ/x` (Ei: not elementary) at `ℚ(x)(eˣ)`
#guard verdictA (specA Texp (u x0 * t1)) == some true
#guard verdictA (specA Texp (u x0 * t1)) == verdictR (risch Texp (u x0 * t1))
#guard verdictA (specA Texp (u (1 / x0) * t1)) == some false
#guard verdictA (specA Texp (u (1 / x0) * t1)) == verdictR (risch Texp (u (1 / x0) * t1))
-- `∫ log x` (integral) and `∫ 1/log x` (li: not elementary) at `ℚ(x)(log x)`
#guard verdictA (specA Tlog (LvlK.t 0)) == some true
#guard verdictA (specA Tlog (LvlK.t 0)) == verdictR (risch Tlog (LvlK.t 0))
#guard verdictA (specA Tlog (1 / LvlK.t 0)) == some false
#guard verdictA (specA Tlog (1 / LvlK.t 0)) == verdictR (risch Tlog (1 / LvlK.t 0))
-- `∫ log x` at `ℚ(x)(eˣ)(log x)` (a log step over an exp step)
#guard verdictA (specA Tel t2) == verdictR (risch Tel t2)
#guard verdictA (specA Tel (LvlK.up t1 * t2)) == verdictR (risch Tel (LvlK.up t1 * t2))

-- S23, instantiated
example : verdictR (risch Texp (u x0 * t1)) =
    verdictA (specAnswer p11bLevel.{0}.toLevelImpl Texp (u x0 * t1)) :=
  risch_verdict_eq_spec Texp (u x0 * t1)
example : verdictR (risch Tel (LvlK.up t1 * t2)) =
    verdictA (specAnswer p11bLevel.{0}.toLevelImpl Tel (LvlK.up t1 * t2)) :=
  risch_verdict_eq_spec Tel (LvlK.up t1 * t2)

/-! ## S26: never `unknown` (computed, and instantiated) -/

#guard !isUnknown (specA Texp (u (1 / x0) * t1))
#guard !isUnknown (specA Tlog (1 / LvlK.t 0))
#guard !isUnknown (specA Tel (LvlK.up t1 * t2))
example (qs) : specAnswer p11bLevel.{0}.toLevelImpl Tel (LvlK.up t1 * t2) ≠ .unknown qs :=
  specAnswer_ne_unknown Tel (LvlK.up t1 * t2) qs

/-! ## S24 at an arbitrary `LevelImpl` -/

example (L : LevelImpl.{0}) {C L' : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L']
    [Differential L'] [Algebra C L'] (R : Real (towerLev Texp) C L') :=
  specAnswer_sound L Texp (u x0 * t1) R

/-! ## The case behind §14.12 (Probe26): a lower `.no` makes the lifted path not decisive -/

def σ2 : Strategy (CompBelow.{0} Tel) := stratOf (oracleBelow Tel)
def lift2 : Strategy (levelClass.{0} Texp) := lift (implComp p11bImpl.{0} Texp) σ2
def nm1 : LQ 1 → String
  | .li .. => "li" | .rde .. => "rde" | .int .. => "int" | .pld .. => "pld" | .prde .. => "prde"
  | .ld .. => "ld" | .rdeE .. => "rdeE" | .dv .. => "dv"
def impl1 (q : LQ 1) : String := match (implComp p11bImpl.{0} Texp q).eval σ2.left with
  | .ans _ => "ans" | .no => "no" | .open_ => "open"
/-- (question, its composed implementation's outcome, is the lift `none`) along the step's path. -/
def probe2 (f : Lvl 2) : List (String × String × Bool) :=
  ((p11bImpl.{0}.step Texp (.log (Lvl.up x0) ux_ne) (LQ.int f)).path lift2).map
    fun q => (nm1 q, impl1 q, (lift2 q).isNone)

-- `int (eˣ·log x)`: `li`, then `int` one level down; that `int` is `.no`, so the lift is `none`
#guard probe2 (LvlK.up t1 * t2) == [("li", "ans", false), ("int", "no", true)]
-- `int (log x)`: the path is decisive
#guard (probe2 t2).all fun p => !p.2.2

end Risch.S1.TH
