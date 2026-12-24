import Tool.Run

/-!
# ADR 0070 U4b (§14.5): special-function names on not-elementary answers

The four approved shapes get a name-only note (`Tool/Special.lean`). The formulas behind the names are checked
numerically, each with a wrong-formula control, by `scripts/check_special_names.py` (same inputs as below).
**Negative controls:** not-elementary integrands outside the four shapes get no note, and an elementary one
never does.
-/

open Risch.Tool

namespace Risch.Tool.TestU4b

def r (s : String) : Outcome := run s

/-- The special-function note of an input, if any. -/
def note (s : String) : Option String :=
  (r s).notes.find? fun n => n.startsWith "Its antiderivative is usually written with"

def named (s name : String) : Bool := note s == some (Explain.special name)

-- the four shapes (the script's inputs)
#guard named "exp(-x^2)" "the error function erf"
#guard named "exp(x^2)" "the imaginary error function erfi"
#guard named "x^2*exp(x^2)" "the imaginary error function erfi"
#guard named "exp(x^3)" "the incomplete gamma function"
#guard named "x*exp(-2*x^3)" "the incomplete gamma function"
#guard named "x^2*exp(x^4)" "the incomplete gamma function"
#guard named "exp(x)/x" "the exponential integral Ei"
#guard named "exp(2*x+1)/(x-3)" "the exponential integral Ei"
#guard named "1/log(x)" "the logarithmic integral li"
#guard named "exp(exp(x))" "the exponential integral Ei, taken at e^x"
-- the same shape written differently: constant factors, e^ syntax, a negated linear factor
#guard named "3*e^(x^2)" "the imaginary error function erfi"
#guard named "2/log(x)" "the logarithmic integral li"
#guard named "exp(-x)/(3*x+1)" "the exponential integral Ei"
-- the note comes after the claim, the definition and the proof line, and every one is notElementary
#guard (r "exp(x^2)").notes == [Explain.notElemShort, Explain.elemDef, Explain.provedShort,
  Explain.special "the imaginary error function erfi"]
#guard ["exp(-x^2)", "exp(x^3)", "exp(x)/x", "1/log(x)", "exp(exp(x))"].all (fun s => (r s).verdict == "notElementary")
-- negative controls: not elementary, but outside the four shapes: no note
#guard (r "exp(x^2)/x").verdict == "notElementary" && note "exp(x^2)/x" == none
#guard (r "exp(x)/(x^2+1)").verdict == "notElementary" && note "exp(x)/(x^2+1)" == none
#guard (r "1/log(x+1)").verdict == "notElementary" && note "1/log(x+1)" == none
#guard (r "exp(x)*log(x)").verdict == "notElementary" && note "exp(x)*log(x)" == none
#guard (r "exp(x)/x^2").verdict == "notElementary" && note "exp(x)/x^2" == none
-- negative control: an elementary integrand of the same look gets no note
#guard (r "x*exp(x^2)").verdict == "integral" && note "x*exp(x^2)" == none
-- the matcher alone: wrong shapes are refused
#guard Special.name? (.exp (.zpow .x 2)) == some "the imaginary error function erfi"
#guard Special.name? (.exp .x) == none
#guard Special.name? (.mul (.exp (.zpow .x 2)) (.inv .x)) == none
#guard Special.name? (.inv (.log (.add .x (.rat 1)))) == none

/-! ## Back in sin and cos (the lead, 2026-12-16): interval and whole-line answers, each checked by DispCheck -/

def disp (s : String) : Option String := (r s).display

-- the lead's targets
#guard disp "tan(x)" == some "−log|cos(x)|"
#guard disp "sec(x)^2" == some "tan(x)"
#guard disp "1/sin(x)" == some "log|tan(x/2)|"
#guard disp "1/(1+sin(x))" == some "tan(x) − sec(x)"
-- more of the same shapes
#guard disp "cot(x)" == some "log|sin(x)|"
#guard disp "csc(x)^2" == some "−cot(x)"
#guard disp "cos(x)/sin(x)^2" == some "−csc(x)"
#guard disp "sin(x)/cos(x)^2" == some "sec(x)"
#guard disp "1/(1-sin(x))" == some "tan(x) + sec(x)"
#guard disp "sin(x)/cos(x)^3" == some "(1/2)·tan(x)²"
#guard disp "tan(2*x)" == some "−(1/2)·log|cos(2x)|"
#guard disp "tan(x/3)" == some "−3·log|cos(x/3)|"
-- every one is still an interval answer; since the trig stopgap (rule 14, ADR 0070 §28.31: was existence proved, the
-- printed formula checked numerically, `Explain.existsChecked`) proved as printed by checkT or checkQ
#guard ["tan(x)", "sec(x)^2", "1/(1+sin(x))", "cot(x)", "csc(x)^2"].all fun s =>
  (r s).verdict == "integral" && (r s).checked && (r s).main.map (·.thm) == some rAtoms.thm &&
    (r s).toText.contains "Proved in Lean, exactly as shown"
-- whole line: the proved tan form under --details and in JSON, and the rewrite's proof line (rule 14, ADR 0070 §28.30:
-- was "rewrites it algebraically", `Explain.provedCompact`; the lead, 2026-12-23: "the formula shown is that form
-- rewritten, checked numerically at sample points", `QIRoute.noteNumeric`).
-- UR (ADR 0070 §27.6, rule 14): this was `sin(x)/(1+cos(x))`, which is undefined at x = (2k+1)π, so it is no longer
-- a whole-line answer; `sin(x)/(2+cos(x))`, defined everywhere, carries these checks now.
#guard disp "sin(x)/(2+cos(x))" == some "−log(2 + cos(x))"
#guard (r "sin(x)/(2+cos(x))").provedForm == some "log(tan(x/2)^2 + 1) - log(tan(x/2)^2 + 3)"
-- (since the trig stopgap: proved as printed, with the interval answers' sentence, as 2 + cos(x) > 0 is not yet proved
-- everywhere; rule 14, ADR 0070 §28.31)
-- (ADR 0078's final claim, rule 14: the one checker, not the trig stopgap)
#guard (r "sin(x)/(2+cos(x))").main.map (·.thm) == some rAtoms.thm
#guard !((r "sin(x)/(2+cos(x))").notes.contains Explain.provedShort)
#guard ((r "sin(x)/(2+cos(x))").toJson.getObjValD "antiderivative").getObjValD "checked_form" ==
  Lean.Json.str "log(tan(x/2)^2 + 1) - log(tan(x/2)^2 + 3)"
#guard ((r "sin(x)/(2+cos(x))").toDetails).contains "proved form"
-- UR, rule 14: `sin(x)/(1+cos(x))` and `1/(1+cos(x))` are interval answers now (displays unchanged): existence
-- proved on each interval, the formula checked numerically; no proved form, no "Proved in Lean"
#guard disp "sin(x)/(1+cos(x))" == some "−log(1 + cos(x))"
#guard disp "cos(x)/(2+sin(x))" == some "log(2 + sin(x))"
#guard disp "1/(1+cos(x))" == some "tan(x/2)"
-- (since the trig stopgap, rule 14: proved as printed, was `Explain.existsChecked`)
#guard ["sin(x)/(1+cos(x))", "1/(1+cos(x))"].all fun s =>
  (r s).provedForm == none && (r s).checked && (r s).main.map (·.thm) == some rAtoms.thm &&
    (r s).toText.contains "Proved in Lean, exactly as shown"
-- not rewritten with a ⌊…⌋ term or arctan (root sums): unchanged from U4
#guard disp "1/(2+cos(x))" ==
  some "(2/sqrt(3))*arctan(tan(x/2)/sqrt(3)) + (2π/sqrt(3))·⌊(x + π)/(2π)⌋"
-- (rule 14, the final claim (the lead, 2026-12-24): "in the library's own form", that form under --details, not the
-- shown text again; was none)
-- (rule 14, the final claim (the lead, 2026-12-24): proved as printed by analytic's floor check (`Proved.byF`); was "in the library's own form")
#guard let o := r "1/(2+cos(x))"; o.claim.kind.isShown && o.checked && !o.claim.libraryForm

/-! ## Negative controls: a wrong rewrite would be refused by the check that guards it (rule 9) -/

def dc (d f : String) : Bool := match parse f with
  | .ok src => DispCheck.check d src "x"
  | .error _ => false

-- the honest rewrites pass
#guard dc "tan(x) − sec(x)" "1/(1+sin(x))"
#guard dc "−csc(x)" "cos(x)/sin(x)^2"
#guard dc "(1/2)·tan(x)²" "sin(x)/cos(x)^3"
-- near misses fail: the wrong sign of sec, tan + sec for 1/(1+sin), cot for −cot, a half-angle slip, log|sin| for cot's
-- −log|cos| (tan), 2+sin with the wrong coefficient
#guard !dc "tan(x) + sec(x)" "1/(1+sin(x))"
#guard !dc "cot(x)" "csc(x)^2"
#guard !dc "−csc(x/2)" "cos(x)/sin(x)^2"
#guard !dc "log|sin(x)|" "tan(x)"
#guard !dc "log(1 + 2·sin(x))" "cos(x)/(2+sin(x))"
#guard !dc "tan(x)²" "sin(x)/cos(x)^3"

-- the whole-line trig branch (the lead, 2026-12-21): a sin/cos form is shown only with no jump at a pole of tan(qx/2).
-- Negative control: a forged display with the right derivative (sin x plus a step) and a jump at each odd multiple of
-- π, not longer than the proved form, passes the derivative check but not the choice, so the proved form is shown.
def srcOf (s : String) : Option Src := (parse s).toOption
def tformSin : String := "2*tan(x/2)/(1 + tan(x/2)^2)"
def forged : String := "sin(x)+floor(x/(2*pi)+1/2)"
#guard forged.length ≤ tformSin.length
#guard (srcOf "cos(x)").any fun s => DispCheck.check forged s "x" && !(DispCheck.jumps forged s "x" 1).isEmpty
#guard (srcOf "cos(x)").any fun s => !DispCheck.wholeLineOk forged tformSin s "x" 1
-- positive control: the honest sin/cos form is chosen; and cos(x)/(2 + sin(x)) still prints log(2 + sin x)
#guard (srcOf "cos(x)").any fun s => DispCheck.wholeLineOk "sin(x)" tformSin s "x" 1
#guard (r "cos(x)/(2+sin(x))").display == some "log(2 + sin(x))"

end Risch.Tool.TestU4b
