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
   "the derivative of the answer, in the form with log u, is the integrand: an identity of expressions in x, exp and log, valid in every setting where the derivative, exp and log obey their usual rules (an exp/log structure), at every point where the integrand is defined", true, ""⟩
/-- U6: routed answers (ADR 0070 §14.5): each route's germ reading on `routeExpr6`'s answer, and the not-elementary
reading on an interval. -/
def rRouteG0 : Reading :=
  ⟨"germ", "Risch.Analytic.AC2.g0_germ6", "Risch/Analytic/Coverage2b.lean",
   "near each point where the integrand is defined, the answer (the certificate's form in the coordinate t, with t written in x and y) has the integrand as its derivative, for the principal branch of the root", true, ""⟩
def rRouteG0K : Reading :=
  ⟨"germ", "Risch.Analytic.AC2.g0k_germ6", "Risch/Analytic/Coverage2b.lean",
   "near each point where the integrand is defined, the answer (the certificate over Q(sqrt d) in the coordinate t, with t written in x and y) has the integrand as its derivative; the printed formula is its real part", true, ""⟩
def rRouteHyp : Reading :=
  ⟨"germ", "Risch.Analytic.A5b.hyp_germ6", "Risch/Analytic/HypGerm6.lean",
   "near each point where the input's logarithms (the square root's branch included) are analytic and its conditions hold, the answer (the even part's integral, w·y and the log terms) has the integrand as its derivative", true, ""⟩
def rRouteHyp0 : Reading :=
  ⟨"germ", "Risch.Analytic.A5b.hyp_germ6_base", "Risch/Analytic/HypGerm6.lean",
   "near each point where the input's logarithms (the square root's branch included) are analytic and its conditions hold, the answer (the even part's integral, w·y and the log terms) has the integrand as its derivative", true, ""⟩
def rRouteHypB : Reading :=
  ⟨"germ", "Risch.Analytic.A5b.hypB_germ6", "Risch/Analytic/HypGerm6.lean",
   "near each point where the input's logarithms (the square root's branch included) are analytic and its conditions hold, the answer (the even part's integral, w·y and the log terms) has the integrand as its derivative", true, ""⟩
def rRouteHypB0 : Reading :=
  ⟨"germ", "Risch.Analytic.A5b.hypB_germ6_base", "Risch/Analytic/HypGerm6.lean",
   "near each point where the input's logarithms (the square root's branch included) are analytic and its conditions hold, the answer (the even part's integral, w·y and the log terms) has the integrand as its derivative", true, ""⟩
def rRouteHypK : Reading :=
  ⟨"germ", "Risch.Analytic.A5b.hypK_germ6", "Risch/Analytic/HypGerm6.lean",
   "near each point where the input's logarithms (the square root's branch included) are analytic and its conditions hold, the answer (the even part's integral, w·y and the log terms) has the integrand as its derivative; the printed formula is its real part", true, ""⟩
def rRouteHypK0 : Reading :=
  ⟨"germ", "Risch.Analytic.A5b.hypK_germ6_base", "Risch/Analytic/HypGerm6.lean",
   "near each point where the input's logarithms (the square root's branch included) are analytic and its conditions hold, the answer (the even part's integral, w·y and the log terms) has the integrand as its derivative; the printed formula is its real part", true, ""⟩
def rRouteSub : Reading :=
  ⟨"germ", "Risch.Analytic.AC2.sub_germ6", "Risch/Analytic/Coverage2b.lean",
   "near each point where the integrand is defined, the answer (through the substitution and the coordinate t) has the integrand as its derivative", true, ""⟩
def rRouteSq : Reading :=
  ⟨"germ", "Risch.Analytic.AC2.sq_germ6", "Risch/Analytic/Coverage2b.lean",
   "near each point where the integrand is defined, the answer (component by component over the square roots) has the integrand as its derivative", true, ""⟩
def rRouteNE : Reading :=
  ⟨"interval", "Risch.Analytic.AC1.routeExpr6_notElementary_on", "Risch/Analytic/Coverage.lean",
   "no function elementary on a real interval containing a point where the integrand is defined is an antiderivative there", true, ""⟩

/-- U5: the parametric run's answers (ADR 0070 §8.2, D6; `runE` is `integrateE` with the `dyn` run parameters). -/
def rParamInt : Reading :=
  ⟨"symbolic", "Risch.S2b.integrateE_sound", "Risch/S2b/IntegrateESound.lean",
   "the derivative of the answer is the integrand, with the symbolic constants treated as symbols: in every setting where they take values with no polynomial relation over ℚ (such as a = π), as an identity of expressions in x, exp and log", true, ""⟩
/-- ADR 0073's reading of a parametric `integral` answer whose exclusion witness `checkDAll` accepts (the wiring, the
lead's plan of 2026-12-19). -/
def rLocReal : Reading :=
  ⟨"real", "Risch.Loc.loc_real", "Risch/Loc/Real.lean",
   "for every real value of the constants outside the zeros of the listed factors (checked: Risch.Loc.checkDAll_sound), on any open interval where the integrand is analytic, the answer's real form differs from a real antiderivative of the integrand by a locally constant function off a discrete set; such values and intervals exist (Risch.Loc.loc_real_nonvacuous_of_check); values on the listed zeros are not covered by this proof", true, ""⟩
def rParamNE : Reading :=
  ⟨"symbolic", "Risch.S2b.integrateE_sound", "Risch/S2b/IntegrateESound.lean",
   "no elementary antiderivative exists with the symbolic constants treated as symbols (values with no polynomial relation over ℚ, such as a = π); particular values can differ", true, ""⟩
def rExprNE : Reading :=
  ⟨"realization", "Risch.Build.integrateExpr_sound", "Risch/Build/EndToEnd.lean",
   "no antiderivative built from x, constants (any complex numbers, not only fractions: also e.g. √2, log 3 or i), + − × ÷, algebraic functions (roots and any other root of a polynomial equation), exp and log (so also sin, cos, tan and their inverses) exists, in any setting where the derivative, exp and log obey their usual rules (an exp/log structure)", true, ""⟩
def rExprReport : Reading :=
  ⟨"realization", "Risch.Build.integrateExpr_sound", "Risch/Build/EndToEnd.lean",
   "the reason given for not answering is itself proved (for example, that the integrand is undefined everywhere)", true, ""⟩
def rCross : Reading :=
  ⟨"interval", "Risch.Analytic.A6c.realForm_cross_unconditional", "Risch/Analytic/Cross.lean",
   "on each open interval where the integrand's conditions hold, one real antiderivative on the whole interval, equal to the printed formula (with log|u|) at every point where that formula is defined", true, ""⟩
/-- `rCross` when the display rewrites the certificate's form (the lead, 2026-12-23): the theorem is about the proved
form under --details, not the printed formula. -/
def rCrossRw : Reading :=
  ⟨"interval", "Risch.Analytic.A6c.realForm_cross_unconditional", "Risch/Analytic/Cross.lean",
   "on each open interval where the integrand's conditions hold, one real antiderivative on the whole interval, equal to the proved form under --details (with log|u|) at every point where that form is defined", true, ""⟩
def rCrossInt : Reading :=
  ⟨"definite", "Risch.Analytic.A6c.realForm_cross_integral", "Risch/Analytic/Cross.lean",
   "the definite integral over [a, b] inside such an interval is the formula at b minus the formula at a (at points where the formula is defined)", true, ""⟩
def rNEOn : Reading :=
  ⟨"interval", "Risch.Analytic.AC1.integrateExpr_notElementary_on", "Risch/Analytic/Coverage.lean",
   "no function elementary on a real interval containing a point where the integrand is defined is an antiderivative there", true, ""⟩
def rNEReal : Reading :=
  ⟨"germ", "Risch.Analytic.integrateExpr_notElementary_real", "Risch/Analytic/ComplexReal.lean",
   "at every real point where the integrand is defined, no elementary germ is an antiderivative", true, ""⟩

/-- The whole-line real form read off a checked Rioboo certificate (ADR 0069 R2-Q; U3). -/
def rLineQ : Reading :=
  ⟨"whole line", "Risch.Analytic.A6r.integrateExpr_lineQ", "Risch/Analytic/RiobooCheckQ.lean",
   "the printed formula (logarithms and arctangents of polynomials, read off the checked certificate) is an antiderivative of the integrand on the whole real line, and every definite integral is its difference", true, ""⟩

/-- U4: the trig route's readings. -/
def rTrigFloor : Reading :=
  ⟨"whole line (trig)", "Risch.Analytic.A6r.trig_floor", "Risch/Analytic/FloorForm.lean",
   "with t = tan(qx/2), the printed formula H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋ is an antiderivative of the integrand on the whole real line (its value at the points where tan(qx/2) is undefined is its limit), and P is the integral over one period", true, ""⟩
def rTrigFloorChecked : Reading :=
  ⟨"whole line (trig, checked)", "Risch.Analytic.A6r.trig_floor_checked", "Risch/Analytic/RiobooTrigQ.lean",
   "with H the real form read off the accepted whole-line certificate (the printed one), H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋ is an antiderivative of the integrand on the whole real line, every definite integral is its difference, and P = π·Σ Im α·Σ oddSign is the integral over one period", true, ""⟩
/-- `rTrigFloor` and `rTrigFloorChecked` when the display rewrites H(tan(qx/2)) (sin/cos, the arctangent collapse; the
lead, 2026-12-23): the theorem is about the proved form under --details, not the printed formula. -/
def rTrigFloorRw : Reading :=
  ⟨"whole line (trig)", "Risch.Analytic.A6r.trig_floor", "Risch/Analytic/FloorForm.lean",
   "with t = tan(qx/2), the proved form under --details, H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋, is an antiderivative of the integrand on the whole real line (its value at the points where tan(qx/2) is undefined is its limit), and P is the integral over one period", true, ""⟩
def rTrigFloorCheckedRw : Reading :=
  ⟨"whole line (trig, checked)", "Risch.Analytic.A6r.trig_floor_checked", "Risch/Analytic/RiobooTrigQ.lean",
   "with H the real form read off the accepted whole-line certificate (the proved form under --details), H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋ is an antiderivative of the integrand on the whole real line, every definite integral is its difference, and P = π·Σ Im α·Σ oddSign is the integral over one period", true, ""⟩
def rTrigCross : Reading :=
  ⟨"each interval (trig, existence)", "Risch.Analytic.A6d.trig_cross_of_hyps", "Risch/Analytic/TrigCross.lean",
   "on each open interval, an antiderivative of the integrand exists that agrees with the route's real form off the excluded points; the printed formula itself is checked numerically, not proved", true, ""⟩
def rTrigNE : Reading :=
  ⟨"not elementary (trig)", "Risch.Trig.routeTrig3_notElementary", "Risch/Trig/Run3.lean",
   "the integrand (sin and cos written with e^{iqx}) has no elementary antiderivative, with any constants", true, ""⟩
def rRoute6 : Reading :=
  ⟨"elementary (routed)", "Risch.GCRoute.routeExpr6_sound", "Risch/GCRoute/Sound.lean",
   "the routed answer holds in every realization of the input (an elementary antiderivative exists)", true, ""⟩
/-- The trig stopgap (the lead, 2026-12-23; removed by ADR 0074 §17 step A1): the shown formula read back into a tree
that prints exactly as shown, checked by ADR 0074's `checkT` or ADR 0076's `checkQ` (`Tool/TrigProved.lean`). -/
def rDispT : Reading :=
  ⟨"as printed (trig check)", "Risch.Display.checkT_antiderivOn", "Risch/Display/Core.lean",
   "the formula as printed (the tree read back from it prints exactly as shown) has the integrand as its derivative at every point where the formula and the integrand are defined", true, ""⟩
def rDispQ : Reading :=
  ⟨"as printed (tower check)", "Risch.Display.checkQ_antiderivOn", "Risch/Display/Tower.lean",
   "the formula as printed (the tree read back from it prints exactly as shown) has the integrand as its derivative at every point where the formula and the integrand are defined", true, ""⟩
def rTrigInt : Reading :=
  ⟨"elementary (trig)", "Risch.Trig.routeTrig3_integral", "Risch/Trig/Run3.lean",
   "the trig route's answer in t = tan(qx/2) holds as an identity of differential fields", true, ""⟩

/-- The main theorem and the other readings, for `integrateExpr`'s verdicts. -/
def readingsExpr : String → Option (Reading × List Reading)
  | "integral" => some (rExprInt, [rCross, rCrossInt])
  | "notElementary" => some (rExprNE, [rNEOn, rNEReal])
  | "refused" => some (rExprReport, [])
  | _ => none

/-- ADR 0078: the one display checker, through its bundle (`Proved.byA`): the formula shown, read back, has the
integrand as its derivative for all values of the parameters, wherever both are defined. -/
def rAtoms : Reading :=
  ⟨"as printed (one checker)", "Risch.Display.Atoms.checkA_sound", "Risch/Display/AtomsSound.lean",
   "the formula as shown (the tree read back from its finished Unicode and ASCII texts on the screen) has the integrand as its derivative, for all values of the parameters, at every point where the formula and the integrand are defined; both are defined near the evidence's point", true, ""⟩

/-- `checkArcIv` (analytic's arc-interval, signed 2026-12-24): the arcsin/arccos formula on its whole interval. -/
def rArcIv : Reading :=
  ⟨"as printed (arcsin/arccos interval)", "Risch.Display.Atoms.checkArcIv_sound", "Risch/Display/ArcInterval.lean",
   "on the whole of the open interval, which is not empty, the integrand and the formula as shown (the trees read back from the screen) are defined, and the formula has the integrand as its derivative", true, ""⟩

def rCurve : Reading :=
  ⟨"as printed (typed curve, the point)", "Risch.Tool.Proved.byC_branch", "Tool/CurvePoint.lean",
   "the curve, the integrand and the formula as shown (read back from the screen) pass checkC, and a rational point of the curve passes branchAt: on an open interval around that point there is a continuous real branch y(x) through it, on which every condition of the formula and of the integrand holds throughout, and along it the formula has the integrand as its derivative (so the set in the sentence is not empty)", true, ""⟩

def rCurveAll : Reading :=
  ⟨"as printed (typed curve, every branch)", "Risch.Tool.Proved.byC_sound", "Tool/Proved.lean",
   "the curve, the integrand and the formula as shown (read back from the screen) pass checkC: along every continuous real branch y(x) of the curve, on each open interval where the curve's derivative in y is nonzero and the integrand and the formula are defined, the formula has the integrand as its derivative", true, ""⟩

def rFloor : Reading :=
  ⟨"as printed (floor check)", "Risch.Display.Atoms.checkFloor_sound", "Risch/Display/FloorLine.lean",
   "the integrand is defined at every real point, and the formula as shown (the tree read back from its texts), with its limit taken where it is undefined, is an antiderivative of the integrand on the whole real line", true, ""⟩

/-- Every theorem name the tool can print (for the name check). -/
def allTheoremNames : List String :=
  -- U5's parametric readings (missing here until U6) and U6's routed ones
  [rFloor, rExprInt, rExprNE, rExprReport, rCross, rCrossInt, rNEOn, rNEReal, rLineQ, rTrigFloor, rTrigFloorChecked, rTrigCross, rTrigNE, rTrigInt,
   rParamInt, rParamNE, rRouteG0, rRouteG0K, rRouteSub, rRouteSq, rRouteNE,
   rRoute6, rRouteHyp, rRouteHyp0, rRouteHypB, rRouteHypB0, rRouteHypK, rRouteHypK0, rAtoms, rCurve, rCurveAll].map (·.thm) |>.eraseDups

end Risch.Tool
