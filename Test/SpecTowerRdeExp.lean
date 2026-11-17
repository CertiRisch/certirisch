import Risch.Spec.Tower.RdeExp
import Risch.Rational.LogDeriv

/-! # ADR 0036 M3 tests: P11a's exp-level RDE trees (amendment C)

Each tree on an honest input at `ℚ(x)(eˣ)`, under the library's answers as a strategy (`σlib`,
with amendment C's `rdeE`/`dv` answered by `rdeELib`/`dvLib`): it evaluates to P11a's library run
(`rdeXWith combFam`, `derivXWith combFam`, `runUWith combFam`) and asks the body's questions in the
body's order. Near-honest negative controls (CLAUDE.md items 9b, 12): a forged lower answer next
to the honest one, rejected by the checker, that changes the tree's result; a mutant tree asking a
shifted question, which differs from the library. -/

namespace Risch.S1.TR

open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev B := Tower.base
abbrev Texp : Tower 1 := B.snoc (.exp x0)

/-- The library's answers at a level as a strategy (amendment C's classes, the leaf, `int`). -/
def σlib {n : ℕ} (T : Tower n) : Strategy (levelClass.{0} T) := fun q => match q with
  | .rdeE β γ => (rdeELib T β γ).map some
  | .dv γ => (dvLib T γ).map some
  | .pld η α => some (combFam T η α)
  | .int a => match runUW combFam T a with
    | .int v logs roots => some (some ⟨v, logs, roots⟩)
    | _ => none
  | _ => none

/-- `σ` with one question answered differently. -/
def σwith {n : ℕ} {T : Tower n} (σ : Strategy (levelClass.{0} T)) (q : LQ n)
    (a : (levelClass.{0} T).A q) : Strategy (levelClass.{0} T) := fun (q' : LQ n) =>
  if h : q' = q then h ▸ some a else σ q'

def rk {n : ℕ} {T : Tower n} : RdeOutX T → String × Option (Lvl n)
  | .sol y => ("sol", some y) | .no => ("no", none) | .undecided _ => ("und", none)
  | .err => ("err", none)
def ak {n : ℕ} {Q : Type} : Ans3 (Lvl n) Q → String × Option (Lvl n)
  | .some v => ("sol", some v) | .none => ("no", none) | .undecided _ => ("und", none)
def rv {n : ℕ} {T : Tower n} : RunResU T → String × Option (Lvl n)
  | .int v _ _ => ("int", some v) | .no => ("no", none) | .undecided _ => ("und", none)
  | .internalError => ("err", none) | .notYetImplemented => ("nyi", none)
def nm {n : ℕ} (q : LQ n) : String := match q with
  | .rdeE .. => "rdeE" | .dv .. => "dv" | .pld .. => "pld" | .int .. => "int" | _ => "other"

/-! ## `rdeExp`: `y′ + y = x·eˣ`, `y = (x/2 − 1/4)·eˣ`

The cancellation stage asks the leaf at `β = 1` (`1 = 1·η₀`: `yes 1 1`), then `intExpX` asks
`rdeE 2 x` one level down (`y′ + 2y = x`, `y = x/2 − 1/4`). -/

def rT (f g : Lvl 1) := rdeExpProg B x0 (pldT.{0} B) (rdeET.{0} B) (dvT.{0} B) f g
abbrev ge : Lvl 1 := u x0 * t1

#guard rk ((rT 1 ge).eval (σlib B)) == rk (rdeXWith combFam Texp 1 ge)
#guard (rk (rdeXWith combFam Texp 1 ge)).1 == "sol"
#guard ((rT 1 ge).path (σlib B)).map nm == ["pld", "rdeE"]
-- a `no` (`y′ + y = eˣ/x`: `Ei`), and the leaf-free case `y′ = x·eˣ` (`b = 0`: `cancelExpZeroX`)
#guard rk ((rT 1 (u (1 / x0) * t1)).eval (σlib B)) == rk (rdeXWith combFam Texp 1 (u (1 / x0) * t1))
#guard rk ((rT 0 ge).eval (σlib B)) == rk (rdeXWith combFam Texp 0 ge)
#guard (rk ((rT 0 ge).eval (σlib B))).1 == "sol"
#guard ((rT 0 ge).path (σlib B)).map nm == ["rdeE"]

-- **negative control**: the lower RDE answered `y = x/2` (honest `x/2 − 1/4`): the checker
-- rejects it, and the tree's answer changes (the body's substitution check fails)
abbrev qE : LQ 0 := .rdeE 2 x0
#guard rdeELib B 2 x0 == some (.sol (x0 / 2 - 1 / 4))
#guard !LChk B qE (some (.sol (x0 / 2)))
#guard rk ((rT 1 ge).eval (σwith (σlib B) qE (some (.sol (x0 / 2))))) != rk (rdeXWith combFam Texp 1 ge)
-- a correct answer: accepted, and the tree's answer is the library's
#guard LChk B qE (some (.sol (x0 / 2 - 1 / 4)))
-- a forged `no`: rejected, and the tree's answer changes
#guard !LChk B qE (some .no)
#guard rk ((rT 1 ge).eval (σwith (σlib B) qE (some .no))) != rk (rdeXWith combFam Texp 1 ge)
-- a passed-through `rdeE` claims nothing: the tree is `undecided`, not `no`
#guard (rk ((rT 1 ge).eval (σwith (σlib B) qE none))).1 == "und"

/-! ## `derivExp`: `(eˣ)′ = eˣ`; `eˣ/x` is not a derivative (`Ei`); `x·eˣ = ((x − 1)·eˣ)′` -/

def dT (γ : Lvl 1) := derivExpProg B x0 (rdeET.{0} B) (dvT.{0} B) γ

#guard ak ((dT t1).eval (σlib B)) == ak (derivXWith combFam Texp t1)
#guard (ak ((dT t1).eval (σlib B))).1 == "sol"
#guard ak ((dT (u (1 / x0) * t1)).eval (σlib B)) == ak (derivXWith combFam Texp (u (1 / x0) * t1))
#guard (ak ((dT (u (1 / x0) * t1)).eval (σlib B))).1 == "no"
#guard ak ((dT ge).eval (σlib B)) == ak (derivXWith combFam Texp ge)
#guard ((dT ge).path (σlib B)).map nm == ["rdeE", "dv"]
-- negative control: `x′ + x = x` answered `y = 1` is rejected, and changes the answer
#guard !LChk B (.rdeE 1 x0) (some (.sol 1))
#guard ak ((dT ge).eval (σwith (σlib B) (.rdeE 1 x0) (some (.sol 1)))) != ak (derivXWith combFam Texp ge)

/-! ## The run's exp step (`stepExpUWith`): `∫ x·eˣ = (x − 1)·eˣ` asks `rdeE 1 x`, then `int 0` -/

def sT (f : Lvl 1) := stepExpRProg B x0 (fun {_} => askRdeET.{0} B x0) (fun {_} => askIntT B) f

#guard rv ((sT ge).eval (σlib B)) == rv (runUWith combFam Texp ge)
#guard (rv (runUWith combFam Texp ge)).1 == "int"
#guard ((sT ge).path (σlib B)).map nm == ["rdeE", "int"]
-- `∫ eˣ/x` (`Ei`): no, as the library
#guard rv ((sT (u (1 / x0) * t1)).eval (σlib B)) == rv (runUWith combFam Texp (u (1 / x0) * t1))
-- mutant: the RDE asked at exponent `i + 1` differs from the library
def sMut (f : Lvl 1) := stepExpRProg B x0
  (fun {_} i g' k => askRdeET.{0} B x0 (i + 1) g' k) (fun {_} => askIntT B) f
#guard rv ((sMut ge).eval (σlib B)) != rv (runUWith combFam Texp ge)

/-! ## The question-free leaves -/

#guard (match rdeELeaf B 1 (x0 + 1) with | .ans (some (.sol y)) => y == x0 | _ => false)
#guard (match dvLeaf B (1 / x0) with | .ans (some .no) => true | _ => false)
#guard (match dvLeaf Texp t1 with | .ans (some (.sol v)) => v == t1 | _ => false)

end Risch.S1.TR
