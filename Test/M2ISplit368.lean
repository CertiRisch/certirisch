import Risch.M2I.Run

/-! # ADR 0018 (signed off 2026-11-11): Appendix B's split log part of R-log-368 (review L-1; one
guard per file, about 3 min)

The producer prints each log part **combined** (Rubi's `ArcTanh` as one log). Written split over
irreducible factors (v1's corpus table), the logs of `e + G` carry a `κ = 2` relation among three
logs (`log(cos x)`, `log(θ + i)`, `log(θ − i)`), the builder reports, and the run refuses. The
expressions are the review's (`~/scratch/review-adr18/lean/Probe/C1.lean`, `C3.lean`), where the
v1 run answered `report logConst` (253.7 s, 268.0 s). -/

namespace Risch.M2I.Tests
open Risch Risch.M2I

-- the shared definitions of `Test/M2IChecks.lean` (Appendix B), repeated: test files compile alone
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

abbrev Ki := QF (-1)
/-- `i` and rational constants of `ℚ(i)`. -/
def iK : Ki := ⟨0, 1⟩
def qK (q : ℚ) : Ki := ⟨q, 0⟩

/-! ## Expressions over `ℚ(i)` (the trig front end's output shape) -/

abbrev E := ExprK Ki
def X : E := .x
def c (k : Ki) : E := .cst k
def I : E := .cst iK
def q (r : ℚ) : E := .cst (qK r)
def sub (a b : E) : E := .add a (.neg b)
def dv (a b : E) : E := .mul a (.inv b)
/-- `θ = e^{ix}`, `θ⁻¹ = e^{−ix}`. -/
def θ : E := .exp (.mul I X)
def θi : E := .exp (.neg (.mul I X))
/-- `sin x = (θ − θ⁻¹)/(2i)`, `cos x = (θ + θ⁻¹)/2`. -/
def sinE : E := dv (sub θ θi) (.mul (q 2) I)
def cosE : E := dv (.add θ θi) (q 2)

def kind {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K] {e G : ExprK K} :
    IntResultK e G → String
  | .integral .. => "integral"
  | .refused m => s!"refused: {m}"

def run (e G : E) : String := kind (integrateK e G)

/-- v2: the generated builder and checker on one expression (not the run, which has no report exit
since v2): `rep`, or the checked report's kind. Keeps the κ rule (E3, CK) under test for F1. -/
def bkind (e : E) : String :=
  match buildK e with
  | .rep _ => "rep"
  | .report w => match checkReportK e w with
    | .ok o => s!"report {repr o.kind}"
    | .error m => s!"report rejected: {m}"
  | .failed m => s!"failed: {m}"


def one : E := q 1
-- R-log-368: `∫ log(sin x)·sin³x = −⅔·ArcTanh(cos x) + ⅔cos x − cos³x/9 − cos x·log(sin x)
-- + ⅓cos³x·log(sin x)`, log part split
def e368 : E := .mul (.log sinE) (.zpow sinE 3)
def rest368 : E := .add (.mul (q (2/3)) cosE) (.add (.mul (q (-1/9)) (.zpow cosE 3))
  (.add (.neg (.mul cosE (.log sinE))) (.mul (q (1/3)) (.mul (.zpow cosE 3) (.log sinE)))))
def G368b : E :=
  .add (.add (.mul (q (-2/3)) (.log (.add θ one))) (.mul (q (2/3)) (.log (sub θ one)))) rest368
#guard run e368 G368b == "refused: the certificate does not build: a report on e + G"

end Risch.M2I.Tests
