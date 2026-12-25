import Tool.Repl

/-!
# ADR 0070 §23: LaTeX input detected, with its plain equivalent

LaTeX input is refused with a specific message (step 1; the lead, 2026-12-16). Where the plain equivalent can be
derived, the message gives it, and that text parses to the same expression as the hand-written plain form (the
round trip against the plain syntax).

**Negative controls:** a subscript and an unknown command give no equivalent; plain input is never taken for LaTeX.
-/

open Risch.Tool

namespace Risch.Tool.TestLatex

def same (latex plain : String) : Bool :=
  match Latex.toPlain latex with
  | some p => (read p).toOption.map (·.expr) == (read plain).toOption.map (·.expr) && (read plain).toOption.isSome
  | none => false

#guard same "\\frac{x^2}{1+x^2}" "x^2/(1 + x^2)"
#guard same "\\int x e^{x} \\,dx" "x*e^x dx"
#guard same "\\frac{1}{x \\ln x}" "1/(x*log(x))"
#guard same "\\left(x+1\\right)^{3} \\cdot \\exp(x)" "(x + 1)^3*exp(x)"
#guard same "\\int \\frac{1}{x^{2}-1} \\mathrm{d}x" "1/(x^2 - 1)"
#guard same "\\dfrac{\\exp(x)}{1+\\exp(x)}" "exp(x)/(1 + exp(x))"
#guard same "\\sqrt{x}" "sqrt(x)"
#guard same "\\sinh{x}" "sinh(x)"
-- the refusal: one verdict, the kind, and the suggestion in the message
#guard (run "\\frac{x^2}{1+x^2}").verdict = "notAnswered"
#guard ((run "\\frac{x^2}{1+x^2}").plainReason.getD "").endsWith "x^2/(1+x^2)"
-- no parentheses around atomic parts (the lead, 2026-12-16)
#guard Latex.toPlain "\\frac{1}{x^4+1}" == some "1/(x^4+1)"
#guard Latex.toPlain "x^{3}" == some "x^3"
#guard Latex.toPlain "\\frac{\\exp(x)}{x}" == some "exp(x)/x"
-- a product written without `*` is bracketed, and a factor after a fraction brackets the fraction (the lead, 2026-12-25:
-- `\frac{1}{2x}` was offered as `1/2x`, which the tool reads as (1/2)·x)
#guard Latex.toPlain "\\frac{1}{2x}" == some "1/(2x)"
#guard same "\\frac{1}{2x}" "1/(2*x)"
#guard Latex.toPlain "\\frac{1}{2}x" == some "(1/2)x"
#guard same "\\frac{1}{2}x" "(1/2)*x"
#guard same "x^{2x}" "x^(2*x)"
#guard same "\\frac{3}{4x^2}" "3/(4*x^2)"
#guard same "\\frac{1}{xy}" "1/(x*y)" || (read "1/(xy)").toOption.isNone
-- the final review 6's other rows
#guard same "e^{2x}" "e^(2*x)"
#guard Latex.toPlain "\\sqrt[4]{2x}" == some "(2x)^(1/4)" && same "\\sqrt[4]{2x}" "(2*x)^(1/4)"
-- (`read` is the exp/log reader; a trigonometric text is compared through the run's "Read as" line)
#guard Latex.toPlain "\\frac{1}{x}\\sin{x}" == some "(1/x)sin(x)" &&
  (run "(1/x)sin(x)").readAs == (run "(1/x)*sin(x)").readAs && (run "(1/x)sin(x)").readAs.isSome
-- the wrong reading is a different integrand (the control is not vacuous)
#guard (read "1/2x").toOption.map (·.expr) != (read "1/(2*x)").toOption.map (·.expr)
-- controls: atomic parts and a trailing differential stay unbracketed
#guard Latex.toPlain "\\frac{1}{x}" == some "1/x"
#guard Latex.toPlain "\\frac{1}{x} dx" == some "1/x dx"
#guard Latex.toPlain "\\frac{1}{2}+x" == some "1/2+x"
#guard Latex.toPlain "\\frac{1}{\\pi}" == some "1/pi"
-- the REPL offers the plain form (asked on a terminal only)
#guard (Repl.step {} "\\frac{1}{x^2-1}").2.offer == some "1/(x^2-1)"
#guard (Repl.step {} "x^2").2.offer == none
-- controls
#guard (Latex.toPlain "x_1^2 + \\frac{1}{x}").isNone
#guard (Latex.toPlain "\\sum{x}").isNone
#guard !Latex.looksLike "x^2/(1 + x^2)"
#guard (run "x^2/(1 + x^2)").verdict = "integral"

end Risch.Tool.TestLatex
