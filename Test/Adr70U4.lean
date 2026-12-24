import Tool.Run

/-!
# ADR 0070 U4: trigonometric input

`sin`, `cos`, `tan`, `cot`, `sec`, `csc` of `q·x` go through the library's trig route (`routeTrig3`, no producers).
An answer on a rational `e_t` whose real form holds on all of `ℝ` is printed as `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`
and cites `trig_floor_checked` (`trig_floor` when there are no root sums); `c·arctan(tan(qx/2)) + c·π·⌊…⌋` is written `c·qx/2`, and a rational part over a power of
`1 + t²` is written back in `sin`/`cos` of multiples of `qx` (checked numerically).

**Controls:** a wrong back-substitution fails its numerical check; a denominator that is not a power of `1 + t²` is
not rewritten; inputs outside the route's scope are refused with the scope sentence.

**Real singularities** (the lead, 2026-12-16): `H(tan(qx/2))` with "Holds on each interval …", the status line
`Explain.existsChecked`, `checked = false`, main theorem `trig_cross_of_hyps` (existence), never "Proved in Lean".
The printed formula passes `DispCheck.check` (a numerical derivative of the printed text against the integrand);
its controls below include near-honest forgeries (a wrong sign, a factor, a small added term, a formula defined
nowhere, an unparseable text).
-/

open Risch Risch.Tool Risch.Build

namespace Risch.Tool.TestU4

def r (s : String) : Outcome := run s

-- the lead's U4 target: the A6d-1b form with P = 2π/√3
#guard (r "1/(2+cos(x))").display ==
  some "(2/sqrt(3))*arctan(tan(x/2)/sqrt(3)) + (2π/sqrt(3))·⌊(x + π)/(2π)⌋"
-- old pin (a8dc1416): `trig_floor`; with a certificate the main theorem is R2-Q's `trig_floor_checked` (the lead,
-- 2026-12-16, ADR 0070 §14.3)
-- (rule 14, the final claim (the lead, 2026-12-24): proved as printed by analytic's floor check (`Proved.byF`); the floor reading
-- first, the route's theorem beside it; was the route's theorem first)
#guard (r "1/(2+cos(x))").main.map (·.thm) == some "Risch.Display.Atoms.checkFloor_sound"
#guard ((r "1/(2+cos(x))").also.map (·.thm)).contains "Risch.Analytic.A6r.trig_floor_checked"
-- (rule 14, the final claim (the lead, 2026-12-24): the trig route's whole-line formula exists only as text, so its
-- sentence is template 2 ("in another form"); was `checked`/re-checked by the route's own claim)
-- (rule 14, the final claim (the lead, 2026-12-24): proved as printed by analytic's floor check (`Proved.byF`); was `!checked`)
#guard (r "1/(2+cos(x))").checked
#guard (r "1/(2+cos(x))").verdict == "integral"
-- textbook forms
#guard (r "sin(x)^2").display == some "x/2 − (1/4)·sin(2x)"
#guard (r "sin(x)*cos(x)").display == some "−(1/4)·cos(2x)"
#guard (r "cos(x)").display == some "sin(x)"
#guard (r "cos(x)^4").display == some "3x/8 + (1/4)·sin(2x) + (1/32)·sin(4x)"
#guard (r "1/(5+3*sin(2*x))").display ==
  some "(1/4)*arctan((5*tan(x) + 3)/4) + (π/4)·⌊(2x + π)/(2π)⌋"
-- no ⌊…⌋ in the formula: no ⌊…⌋ note
#guard !((r "sin(x)^2").notes.any (·.contains "⌊"))
#guard (r "1/(2+cos(x))").notes.any (·.contains "⌊")
-- refusals: outside the scope
-- ADR 0076 Q4 (rule 14): `x*sin(x)` was refused here and is answered now (route `runQ`); `sqrt(x)*sin(x)` stands in
#guard (r "sqrt(x)*sin(x)").verdict == "notAnswered" && (r "sqrt(x)*sin(x)").kind == "unsupported"
-- real singularities: old answer (a8dc1416) notAnswered, "whole real line"; now the interval form (the lead,
-- 2026-12-16; ADR 0070 §14.3)
#guard (r "tan(x)").verdict == "integral"
-- U4b (2026-12-17): back in sin and cos; the U4 display was "log(tan(x/2)^2 + 1) - log|tan(x/2)^2 - 1|"
#guard (r "tan(x)").display == some "−log|cos(x)|"
-- since the trig stopgap (rule 14, ADR 0070 §28.31): proved as printed by the trig check, with trig_cross_of_hyps
-- under "also proved" (was: unchecked, main theorem trig_cross_of_hyps)
#guard (r "tan(x)").checked
-- (ADR 0078's final claim, rule 14: the one checker proves this formula as printed; its reading is now the main one,
-- the route's moves to `also`)
#guard (r "tan(x)").main.map (·.thm) == some rAtoms.thm
#guard (r "tan(x)").also.any (·.thm == "Risch.Analytic.A6d.trig_cross_of_hyps")
-- U4b: tan(x/2) left the display, so the holds line no longer names it; 1/sin(x) keeps log|tan(x/2)| and the clause
#guard (r "tan(x)").holds == "Holds on each interval where the integrand and the formula are defined (C may differ on each)."
#guard (r "1/sin(x)").holds.startsWith "Holds on each interval where tan(x/2)"
-- (was `Explain.existsChecked`, "… checked numerically"; rule 14, ADR 0070 §28.31; since ADR 0078's final claim the
-- one checker, not the trig stopgap: its note is under --details)
#guard (r "tan(x)").detailNotes.any (·.startsWith "proved as printed: ADR 0078's checker")
-- (ADR 0077 B2, rule 14: was "Proved as printed: …"; template 1)
#guard ((r "tan(x)").toText).contains "Proved in Lean, exactly as shown, on each interval where the integrand and the formula shown are"
-- JSON: a trig answer has its antiderivative (found by textbook_benchmark.py, 2026-12-16: the key was missing)
#guard ((r "tan(x)").toJson.getObjValD "antiderivative").getObjValD "text" == Lean.Json.str "−log|cos(x)|"
-- (rule 14, ADR 0070 §28.31: was `false`; proved as printed by the trig stopgap)
#guard ((r "tan(x)").toJson.getObjValD "antiderivative").getObjValD "rechecked" == Lean.Json.bool true
-- (rule 14, the final claim (the lead, 2026-12-24): proved as printed by analytic's floor check (`Proved.byF`); was `false`)
#guard ((r "1/(2+cos(x))").toJson.getObjValD "antiderivative").getObjValD "rechecked" == Lean.Json.bool true
-- --format=ascii: an input-syntax form when there is one, read back to the same integrand class; none with |…|,
-- arctan or ⌊…⌋ (found by the benchmark, 2026-12-16: every trig answer was refused in this format)
#guard (r "sin(x)^2").asciiForm == some "x/2 - (1/4)*sin(2x)"
-- it is input syntax: it parses. Integrating it was refused (x outside sin, outside U4's scope); since ADR 0076 Q4
-- (rule 14: old notAnswered, new integral) the ℚ(i) route answers it
#guard (Risch.Tool.parse (((r "sin(x)^2").asciiForm).getD "")).toOption.isSome
#guard (r (((r "sin(x)^2").asciiForm).getD "")).verdict == "integral"
#guard (r (((r "sin(x)^2").asciiForm).getD "")).route == "runQ"
#guard (r "tan(x)").asciiForm == none
#guard (r "1/(2+cos(x))").asciiForm == none
-- control: a refusal has none
#guard (r "sqrt(x)*sin(x)").toJson.getObjValD "antiderivative" == Lean.Json.null
-- the same function written otherwise gets the same answer
#guard (r "sin(x)/cos(x)").display == (r "tan(x)").display
-- (rule 14, ADR 0070 §28.31: each was `!checked`; proved as printed by the trig stopgap)
#guard (r "1/(1+sin(x))").verdict == "integral" && (r "1/(1+sin(x))").checked
#guard (r "1/sin(x)").verdict == "integral" && (r "1/sin(x)").checked
#guard (r "sec(x)^2").verdict == "integral" && (r "sec(x)^2").checked
#guard (((r "sec(x)^2").toText).contains "Proved in Lean, exactly as shown")
-- honest control: a non-trig input is unchanged by the trig path
#guard (r "1/(x^2+1)").display == some "arctan(x)"

-- the back-substitution: N/D at t = tan y against the trig polynomial
open TrigBack in
def one : Poly ℚ := CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X ^ 2
-- 2t/(1+t²) = sin 2y
#guard match TrigBack.back (CompPoly.CPolynomial.C 2 * CompPoly.CPolynomial.X) one with
  | some f => f.const == 0 && f.terms == [(1, 0, 1)]
  | none => false
-- control: a denominator t² + 3 is not rewritten
#guard (TrigBack.back 1 (CompPoly.CPolynomial.C 3 + CompPoly.CPolynomial.X ^ 2)).isNone
-- control: the check rejects a wrong rewrite (sign flipped)
#guard TrigBack.check (.mul (.mul (.rat 2) .x) (.inv (.add (.rat 1) (.zpow .x 2)))) ⟨0, [(1, 0, 1)]⟩
#guard !TrigBack.check (.mul (.mul (.rat 2) .x) (.inv (.add (.rat 1) (.zpow .x 2)))) ⟨0, [(1, 0, -1)]⟩

-- DispCheck: the numerical check of a printed formula
def dc (disp f : String) : Bool := match parse f with
  | .ok src => DispCheck.check disp src "x"
  | .error _ => false
-- honest: the printed forms, and textbook forms of the same antiderivatives
#guard dc "log(tan(x/2)² + 1) − log|tan(x/2)² − 1|" "tan(x)"
#guard dc "−log|cos(x)|" "tan(x)"
#guard dc "log|tan(x/2)|" "1/sin(x)"
#guard dc "tan(x)" "sec(x)^2"
#guard dc "(2/√3)·arctan(tan(x/2)/√3)" "1/(2+cos(x))"
-- controls: a wrong sign, a wrong factor, a small added term, a formula defined nowhere, an unparseable text, the
-- right formula against another integrand
#guard !dc "log|cos(x)|" "tan(x)"
#guard !dc "−2·log|cos(x)|" "tan(x)"
#guard !dc "−log|cos(x)| + sin(x)/1000" "tan(x)"
#guard !dc "log(−1 − x²)" "tan(x)"
#guard !dc "−log|cos(x" "tan(x)"
#guard !dc "−log|cos(x)|" "cot(x)"

end Risch.Tool.TestU4
