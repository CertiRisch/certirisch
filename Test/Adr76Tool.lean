import Tool.Run

/-!
# ADR 0076 Q4: the ℚ(i) route in the tool (§9)

- **Readings:** each names a theorem of the library (`example := @name`).
- **The converter** (`Tool/ToDExpr.lean`): `ofSrc` on the tool's parser output, and `toText` read back by the parser
  (the round trip), on inputs and on displays.
- **Where the route runs (§9.1):** only where the trig route has no answer. Inputs `routeTrig3` answers keep its
  route, display and wording, including one answered through its producers (checklist item 11); exp/log inputs never
  reach it. The full before/after comparison over T0's sets and the parity set is
  `notes/research/analytic-model/adr68/qi/q4/conserv.py` (too slow for a test file; its result is in ADR 0076 §10).
- **The wording rule (§8, §9.2)** on the tool's own outcomes: the interval forms only with `AdmQ`, the germ forms
  otherwise; the six inadmissible S1 integral entries get the germ wording; controls for the other three.
- **The display (§9.3):** `checkT` or DispCheck, said which; the fallback when neither applies; a refusal's text.
-/

open Risch Risch.Tool Risch.Printed

namespace Risch.Tool.TestAdr76Tool

/-! ## Readings -/

example := @Risch.Analytic.QI.runQ_real_on
example := @Risch.Analytic.QI.runQ_real_nonvacuous
example := @Risch.Analytic.QI.runQ_integral_germ
example := @Risch.Analytic.QI.runQ_notElementary_on
example := @Risch.Analytic.QI.runQ_notElementary_germ
#guard [QIRoute.rQIRE.thm, QIRoute.rQINV.thm, QIRoute.rQII.thm, QIRoute.rQINE.thm, QIRoute.rQINEg.thm] ==
  ["Risch.Analytic.QI.runQ_real_on", "Risch.Analytic.QI.runQ_real_nonvacuous", "Risch.Analytic.QI.runQ_integral_germ",
   "Risch.Analytic.QI.runQ_notElementary_on", "Risch.Analytic.QI.runQ_notElementary_germ"]

/-! ## The converter -/

def conv (s : String) : Option DExpr := (parseD s).toOption.bind fun (src, _) => ToDExpr.ofSrc "x" src
def key? (d : Option DExpr) : String := (d.map RealForm.D.key).getD "none"

#guard key? (conv "exp(x)*sin(x)") == key? (some (.mul (.exp .x) (.sin .x)))
#guard key? (conv "x^(1/2)") == key? (some (.rpow .x (1 / 2)))
#guard key? (conv "e^(2*x)") == key? (some (.exp (.mul (.rat 2) .x)))
#guard key? (conv "1/(5 + 3*cos(x))") == key? (some (.mul (.rat 1) (.inv (.add (.rat 5) (.mul (.rat 3) (.cos .x))))))
-- what DExpr cannot say, or the tool does not take here: refused
#guard (conv "y*sin(x)").isNone
#guard (conv "cbrt(x)").isNone
#guard (conv "x^x").isNone
-- the round trip: the printer's ASCII (`Print.toAscii`, which replaced `ToDExpr.toText`) is read back to the same formula, up to Q3a's normal form (`(1/4)*x` is read as
-- `1·4⁻¹·x`)
def nf (d : Option DExpr) : String := key? (d.map RealForm.D.simp)
def rt (d : DExpr) : Bool := nf (conv (Print.toAscii "x" d)) == nf (some d)
-- control: a different formula does not pass
#guard nf (conv (Print.toAscii "x" (.sin .x))) != nf (some (.cos .x))
#guard rt (.add (.mul (.rat (1 / 4)) .x) (.mul (.rat (-1 / 2)) (.arctan (.mul (.sin .x) (.inv (.add (.rat 3) (.cos .x)))))))
#guard rt (.mul (.rat (-1 / 2)) (.log (.add (.rat 1) (.cos (.mul (.rat 2) .x)))))
#guard rt (.mul (.exp .x) (.add (.sin .x) (.neg (.cos .x))))
#guard rt (.zpow (.sin .x) (-2))

/-! ## Where the route runs -/

def o (s : String) := run s

-- answered by the trig route today: unchanged (route, verdict, display); 1/(5 + 3 cos x) goes through its producers
#guard (o "1/(5+3*cos(x))").route == "routeTrig3" && (o "1/(5+3*cos(x))").verdict == "integral"
#guard (o "sin(x)^2").route == "routeTrig3"
#guard (o "tan(x)").route == "routeTrig3"
-- exp/log inputs never reach it
#guard (o "x*exp(x)").route != "runQ"
#guard (o "exp(x^2)").route != "runQ" && (o "exp(x^2)").verdict == "notElementary"
#guard (o "log(x)/x").route != "runQ"
-- outside InQI: the trig route's own outcome is kept
#guard (o "sin(x)^x").route != "runQ"

/-! ## The wording rule -/

-- an interval claim: with a formula shown, the sentence speaks of it too (ADR 0076 §17)
def bothDefined : String := "n every open interval where the integrand and the formula shown are both defined."
def interval (s : String) : Bool := let h := (o s).holds; h.startsWith "On every" || h.endsWith bothDefined
def germ (s : String) : Bool := ((o s).holds.splitOn "No interval is claimed").length > 1 ||
  ((o s).holds.splitOn "no interval is claimed").length > 1

-- integral, AdmQ: the interval reading (QI-RE), with QI-NV and QI-I beside it
#guard (o "x*exp(x)*sin(x)").verdict == "integral" && (o "x*exp(x)*sin(x)").route == "runQ"
#guard interval "x*exp(x)*sin(x)"
-- (rule 14, the final claim (the lead, 2026-12-24): the route's theorem among the readings)
#guard ((o "x*exp(x)*sin(x)").main.toList ++ (o "x*exp(x)*sin(x)").also).any (·.thm == "Risch.Analytic.QI.runQ_real_on")
-- notElementary, AdmQ: the interval form (QI-NE) and §1's text
#guard (o "exp(x)*sin(x^2)").verdict == "notElementary" && interval "exp(x)*sin(x^2)"
#guard ((o "exp(x)*sin(x^2)").main.map (·.thm)) == some "Risch.Analytic.QI.runQ_notElementary_on"
#guard (o "exp(sin(x))").notes.any (·.startsWith "No elementary formula has this derivative: proved")
-- notElementary, not AdmQ but admissible at an anchor (ADR 0076 §15: x·log x at c = 1): the interval form for x > 0
-- (before §15: the germ form only, QI-NEg)
#guard let r := o "sin(x*log(x))"; r.verdict == "notElementary" && r.holds.startsWith "On every" &&
  r.holds.endsWith "for x > 0." && (r.main.map (·.thm)) == some "Risch.Analytic.QI.runQ_notElementary_on_at"
-- integral: the six S1 entries option (a) left germ-only (ADR 0076 §7) get the interval reading at their anchor
-- (§15; before: the germ wording, QI-I only)
def six : List String :=
  ["cos(log(3*x + 6))", "1/(x*(sin(log(x)) + 1))", "sin(log(x))^2*cos(log(x))^2/x",
   "-x^10*(5*x^4*log(x) + x^4)*sin(x^5*log(x)) + 10*x^9*cos(x^5*log(x))", "sin(log(x))^2/x",
   "log(x)*sin(x*log(x)) + sin(x*log(x))"]
-- (rule 14, the lead's decision for Preview.4, 2026-12-24: the route's own interval (its segCheck witness) no longer gives
-- template 1; checkA proves five as printed, on each interval where both are defined; cos(log(3x + 6)) has no claim;
-- was "For x > …, … both defined" with runQ_real_on for all six)
def bothText : String :=
  "Proved in Lean, exactly as shown, on each interval where the integrand and the formula shown are both defined; C may differ on each (see --details)."
#guard six.all fun s => let r := o s; r.route == "runQ" &&
  r.toResult.holds == some (if s == "cos(log(3*x + 6))" then
    "This formula is not proved. It was checked numerically at sample points." else bothText)

/-! ## The display -/

-- proved as printed by Q3b's `checkQ` (two generators: checkT does not cover it); before Q3b: checked numerically
#guard (o "exp(x)*sin(x)").display.isSome
#guard (o "exp(x)*sin(x)").notes == [QIRoute.noteCheckT]
#guard (o "exp(x)*sin(x)").checked
#guard (o "x*sin(x)").checked && (o "x*sin(x)").notes == [QIRoute.noteCheckT]
-- the six option-(a) left inadmissible: with the anchor in `checkQ` (ADR 0076 §15.4) every one with a display is
-- proved as printed (before §15: "checked numerically"); an input with no anchor keeps the numeric check
-- (rule 14, the final claim (the lead, 2026-12-24): "exactly as shown" (checked) or the route's theorem without it
-- (`stated`), where the shown text reads back to another tree than the route's and ADR 0078's checker does not take it)
#guard (six.filter fun s => (o s).display.isSome).all fun s => let r := o s; r.checked || r.claim.kind == .stated
-- (ADR 0078's final claim, rule 14: was `!checked`; the one checker proves the shown formula as printed)
#guard let r := o "exp(3*x)*arctan(exp(x))"; r.checked && r.main.map (·.thm) == some rAtoms.thm
-- one status line: main's `proofLines` lists the route's notes, so no generic line is added
#guard (((o "exp(x)*sin(x)").toResult "cli").toText.splitOn "Proved").length == 2
-- the sentence names the formula's own condition (§17; before: "… where the integrand is defined.")
#guard (o "x*sin(x)").holds == "On every open interval where the integrand and the formula shown are both defined."
-- checkT through the route (not reachable through the tool, where routeTrig3 answers these first): checked
-- the proved form is under --details
#guard (o "exp(x)*sin(x)").provedForm.isSome
-- rebasing (ADR 0076 §14, the lattice producer): answered and proved as printed (before §14: notAnswered, expRoot);
-- nested exponentials still need rebasing the producer cannot give: the builder's typed report, worded
#guard let r := o "exp(x)*sin(x/2)*sin(x/3)"; r.route == "runQ" && r.verdict == "integral" && r.checked
#guard let r := o "sin(exp(x/2))*exp(x/3)"; r.verdict == "notAnswered" &&
  (r.plainReason.getD "").startsWith "The exponentials in the input would need"

-- root sums (Q3a, 2026-12-22): runQ keeps log parts as root sums; those whose roots are all simple and in ℚ(i) are
-- shown as log terms (here through the route itself: the tool answers these inputs by routeTrig3)
def q (s : String) : Option QIRoute.Out := (parseD s).toOption.bind fun (src, _) => QIRoute.route? src "x"
#guard ((q "1/(5+3*cos(x))").map (·.checkedBy)) == some "checkT"
#guard ((q "1/(5+3*cos(x))").map (·.checked)) == some true
#guard ((q "1/(5+3*cos(x))").map (·.notes)) == some [QIRoute.noteCheckT]
-- with logarithms: the same sentence (§17; before: "… and the logarithms' arguments are nonzero.")
#guard ((q "1/(5+3*cos(x))").map (·.holds)) == some (QIRoute.holdsShown none)
#guard ((q "tan(x)").map (·.checkedBy)) == some "checkT"
-- which checker accepted, through the route: checkQ where checkT's encoding does not reach (x outside trig)
#guard ((q "x*sin(x)").map (·.checkedBy)) == some "checkQ"
#guard ((q "exp(x)*sin(x)").map (·.checkedBy)) == some "checkQ"
-- roots outside ℚ(i) (−2 ± √3): plan B's; proved, not printed in real form
#guard ((q "1/(2+cos(x))").map (·.verdict)) == some "unsupported"
#guard ((q "1/(2+cos(x))").bind (·.reason)) == some "runQ: integral, not printed in real form"

end Risch.Tool.TestAdr76Tool
