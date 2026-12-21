import Tool.Run

/-!
# ADR 0065 §29.17: C7a's answers with sums over the roots of `μ` (step 2 of the printing plan; the lead, 2026-12-20)

A block whose `μ` has degree 3 or more is printed as `Σ_{P(α) = 0} (C(α))*log(U(α))` (`C7aRootSum.sumText`) and shown
only after `C7aRootSum.check`, which reads the printed text back (`P` and `C` exactly, `U` as a source tree) and
compares the derivative, summed over the complex roots of `P`, with the integrand.
- **Printed:** Rubi 1.2.1.2:1106 and 1.1.2.3:247 (`μ` of degree 3), from the lead's FriCAS list (the Preview.3
  showcase: integrals FriCAS 1.3.11 does not compute).
- **The check on hand-written sums:** `∫ 1/(x³ − 2) dx = Σ_{α³ = 2} α/6·log(x − α)` (`1/(3α²) = α/6` there), alone and
  after an explicit part.
- **Negative controls (rules 9, 9b):** a wrong coefficient; a wrong polynomial; a wrong argument (`x + α`); a wrong
  explicit part; text after the sum; a sum whose polynomial is a constant; a display with no sum. Each is near the
  honest one and changes the derivative (or the shape), so each fails for its own reason.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestC7aRootSum

def srcOf (s : String) : Src := ((parse s).toOption).getD (.num "0")

def chk (disp integrand : String) : Bool := C7aRootSum.check disp (srcOf integrand) "x"

-- the hand-written sum and its controls
#guard chk "Σ_{α^3 - 2 = 0} ((1/6)*α)*log(x - α)" "1/(x^3 - 2)"
#guard chk "x^2 + Σ_{α^3 - 2 = 0} ((1/6)*α)*log(x - α)" "2*x + 1/(x^3 - 2)"
#guard !chk "Σ_{α^3 - 2 = 0} ((1/5)*α)*log(x - α)" "1/(x^3 - 2)"
#guard !chk "Σ_{α^3 - 3 = 0} ((1/6)*α)*log(x - α)" "1/(x^3 - 2)"
#guard !chk "Σ_{α^3 - 2 = 0} ((1/6)*α)*log(x + α)" "1/(x^3 - 2)"
#guard !chk "x^3 + Σ_{α^3 - 2 = 0} ((1/6)*α)*log(x - α)" "2*x + 1/(x^3 - 2)"
#guard !chk "Σ_{α^3 - 2 = 0} ((1/6)*α)*log(x - α) + x" "1/(x^3 - 2) + 1"
#guard !chk "Σ_{2 = 0} ((1/6)*α)*log(x - α)" "1/(x^3 - 2)"
#guard !chk "(1/2)*log(x^2 + 1)" "x/(x^2 + 1)"
-- the shape read back
#guard (C7aRootSum.sumsOf "x + Σ_{α^3 - 2 = 0} ((1/6)*α)*log(x - α)").map (·.2.length) == some 1
#guard (C7aRootSum.sumsOf "Σ_{α^3 - 2 = 0} (α)*log(x - α) + Σ_{α^2 + 1 = 0} (α)*log(x - α)").map (·.2.length) == some 2

def disp (s : String) : Option String := (run s).display

-- printed (degree 3), and the line under the sum
#guard disp "1/((3*x + 2)*(27*x^2 + 4)^(1/3))" == some
  "Σ_{432*α^3 - 1 = 0} ((1/3)*α)*log((108*α^2*x - 72*α^2 + (27*x^2 + 4)^(1/3))/((2/3) + x))"
#guard (let o := run "(3 - x)/((1 - x^2)^(1/3)*(x^2 + 3))"
  o.verdict == "integral" && (o.display.getD "").startsWith "Σ_{4*α^3 - 1 = 0} ((1/3)*α)*log(" &&
  o.notes.any (·.startsWith "Σ runs over the 3 roots α of 4α³ − 1 = 0 (1 real and 2 complex"))

end Risch.Tool.TestC7aRootSum
