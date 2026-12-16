import Tool.Run

/-!
# ADR 0070 U3c: the numerical self-check of rewritten displays

A display rewritten from the certificate (real pairs with `√d`, complex pairs with arctangents, compact `Σ` beside
them) is checked numerically before it is shown; on failure the tool shows the compact form.

**Negative controls:** a display with a flipped sign, a wrong arctangent coefficient, or a `Σ` over the wrong
polynomial fails the check; the correct ones pass (honest controls).
-/

open Risch Risch.Tool Risch.Build Risch.Tool.SelfCheck

namespace Risch.Tool.TestSelfCheck

def ex (s : String) : Expr := match read s with | .ok l => l.expr | .error _ => .x
def inside (_ : Float) : Bool := true
def notNear (p : Float) (x : Float) : Bool := Float.abs (x - p) > 0.05

-- ∫ 1/(x²+1) = arctan x
#guard check (ex "1/(x^2+1)") { terms := .rat 0, absArgs := [], atans := [(false, none, .x)] } inside
#guard !check (ex "1/(x^2+1)") { terms := .rat 0, absArgs := [], atans := [(true, none, .x)] } inside
#guard !check (ex "1/(x^2+1)") { terms := .rat 0, absArgs := [], atans := [(false, some (.rat 2), .x)] } inside
-- ∫ 1/(x³+1) on x > −1: (1/3)log|x+1| − (1/6)log(x²−x+1) + (1/√3)arctan((2x−1)/√3)
def s3 : Expr := .exp (.mul (.rat (1/2)) (.log (.rat 3)))
def g3 : Expr := ex "(1/3)*log(x + 1) - (1/6)*log(x^2 - x + 1)"
def d3 (neg : Bool) : Disp :=
  { terms := g3, absArgs := [ex "x + 1"], atans := [(neg, some (.inv s3), .mul (ex "2*x - 1") (.inv s3))] }
#guard check (ex "1/(x^3+1)") (d3 false) (notNear (-1))
#guard !check (ex "1/(x^3+1)") (d3 true) (notNear (-1))
-- a compact sum: ∫ 1/(x²+1) = Σ_{4α²+1=0} α·log(x + 2α) (derivative Σ α/(x + 2α))
#guard check (ex "1/(x^2+1)") { terms := .rat 0, absArgs := [], atans := [], sums := [([1, 0, 4], [.x, .rat 2])] } inside
#guard !check (ex "1/(x^2+1)") { terms := .rat 0, absArgs := [], atans := [], sums := [([1, 0, 5], [.x, .rat 2])] } inside
-- the tool's own displays pass (no fallback note)
#guard ["1/(x^3+1)", "1/(x^2-2)", "1/(x^5+x+1)", "(1-x^2+x^3)/(1+x+x^2+x^3)", "1/(x^4-1)"].all fun s =>
  !((run s).notes.any fun n => (n.splitOn "numerical check").length > 1)

end Risch.Tool.TestSelfCheck
