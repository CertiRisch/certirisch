/-!
# ADR 0070 U1: the covering theorems, by route and verdict (untrusted text, checked names)

Each answer the tool prints names the theorem that covers it (the main one) and the other readings proved for it
("also proved"). The names are checked against the library by `Test/Adr70Theorems.lean` (every name must exist; a
forged name must not), so the table cannot cite a theorem that is not there. Which readings **apply** to a given
answer, and their conditions, are U2's.
-/

namespace Risch.Tool

/-- A reading of an answer: what it claims, and the theorem that proves it. -/
structure Reading where
  reading : String
  thm : String
  file : String
  claim : String
  /-- Whether the reading applies to this answer, and on what (filled per answer, U2). -/
  applies : Bool := true
  cond : String := ""
  deriving Repr, Inhabited

def rExprInt : Reading :=
  ⟨"realization", "Risch.Build.integrateExpr_sound", "Risch/Build/EndToEnd.lean",
   "the antiderivative is elementary in every exp/log structure in which the integrand is defined", true, ""⟩
def rExprNE : Reading :=
  ⟨"realization", "Risch.Build.integrateExpr_sound", "Risch/Build/EndToEnd.lean",
   "no elementary antiderivative exists, even with new constants, in any exp/log structure in which the integrand is defined", true, ""⟩
def rExprReport : Reading :=
  ⟨"realization", "Risch.Build.integrateExpr_sound", "Risch/Build/EndToEnd.lean",
   "the checked report holds (what it says is stated with the refusal)", true, ""⟩
def rCross : Reading :=
  ⟨"interval", "Risch.Analytic.A6c.realForm_cross_unconditional", "Risch/Analytic/Cross.lean",
   "on each open interval where the integrand's conditions hold, one continuous real antiderivative, equal to the real form off a closed discrete set", true, ""⟩
def rCrossInt : Reading :=
  ⟨"definite", "Risch.Analytic.A6c.realForm_cross_integral", "Risch/Analytic/Cross.lean",
   "the definite integral over [a, b] inside such an interval is the real form at b minus at a, off the excluded set", true, ""⟩
def rNEOn : Reading :=
  ⟨"interval", "Risch.Analytic.AC1.integrateExpr_notElementary_on", "Risch/Analytic/Coverage.lean",
   "no function elementary on a real interval containing a point where the integrand is defined is an antiderivative there", true, ""⟩
def rNEReal : Reading :=
  ⟨"germ", "Risch.Analytic.integrateExpr_notElementary_real", "Risch/Analytic/ComplexReal.lean",
   "at every real point where the integrand is defined, no elementary germ is an antiderivative", true, ""⟩

/-- The main theorem and the other readings, for `integrateExpr`'s verdicts. -/
def readingsExpr : String → Option (Reading × List Reading)
  | "integral" => some (rExprInt, [rCross, rCrossInt])
  | "notElementary" => some (rExprNE, [rNEOn, rNEReal])
  | "refused" => some (rExprReport, [])
  | _ => none

/-- Every theorem name the tool can print (for the name check). -/
def allTheoremNames : List String :=
  [rExprInt, rExprNE, rExprReport, rCross, rCrossInt, rNEOn, rNEReal].map (·.thm) |>.eraseDups

end Risch.Tool
