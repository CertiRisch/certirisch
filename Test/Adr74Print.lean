import Tool.Print
import Tool.ToDExpr
import Tool.Display

/-!
# ADR 0074 §17 step 0: the one printer (`Tool/Print.lean`)

**Unchanged output.** The printer's Unicode is exactly what `Display.uniMath` made of its ASCII, on every tree built
here: hand-built trees for each rule (signs, `2x`, superscripts, rational powers, parentheses) and the trees
`ToDExpr.ofSrc` reads from 120 inputs of the rescan's comparison set (`~/scratch/rescan/inputs.txt`, seed 7). Its ASCII
is what `ToDExpr.toText` printed (the same layout, moved), read back by the parser (`Test/Adr76Tool.lean`'s round trip).

**LaTeX and JSON** (§17.1, §17.2): snapshots, and the `dform/1` keys.

**Controls:** a Unicode text that differs from `uniMath`'s (a `·` for `2x`, a `^2` not raised) is told apart; trees that
differ by a sign or a parenthesis print differently in every output.
-/

open Risch.Printed Risch.Tool

namespace Risch.Tool.TestPrint

def same (d : DExpr) : Bool := Print.toUni "x" d == Display.uniMath (Print.toAscii "x" d)
def treeOf (s : String) : Option DExpr := (parseD s).toOption.bind fun (src, _) => ToDExpr.ofSrc "x" src

/-! ## Each rule, by hand -/

def hand : List DExpr :=
  [.x, .rat 3, .rat (-3), .rat (2 / 3), .rat (-2 / 3), .pi,
   .mul (.rat 2) .x, .mul (.rat 3) (.zpow .x 2), .mul (.rat 2) (.exp .x), .mul (.rat (1 / 2)) (.log .x),
   .mul (.rat (-1)) (.sin .x), .mul .x (.sin .x), .mul (.zpow .x 2) .x, .mul (.rat 2) (.mul .x (.cos .x)),
   .add .x (.mul (.rat (-1)) (.sin .x)), .add .x (.mul (.rat (-2)) (.sin .x)), .add .x (.neg (.cos .x)),
   .add (.rat 1) (.zpow .x 2), .mul .x (.inv (.add (.rat 1) (.zpow .x 2))), .inv (.sin .x),
   .zpow (.sin .x) (-2), .zpow .x 12, .zpow (.add .x (.rat 1)) 3, .rpow .x (1 / 2), .rpow .x (-1 / 2), .rpow .x 3,
   .rpow .x (-3), .abs .x, .log (.abs (.cos .x)), .arctan (.mul (.rat (1 / 2)) .x), .param 0, .mul (.param 0) .x,
   .exp (.mul (.rat (5 / 6)) .x), .floor .x, .sinh .x, .sech .x, .arcsin .x,
   .mul (.add .x (.rat 1)) (.add .x (.rat (-1)))]
#guard hand.all same

/-! ## Trees read from the comparison set -/

def sample : List String :=
  ["(((((sin((2)*x))^(-1)) + (1/(sin((2)*x)))))^(0))",
  "(1/(cot((3)*x)))",
  "(-cos(x) + sec(x))^(-7/2)",
  "((-((-1))) + (sin((3)*x) + sin((3)*x)))",
  "(((tan((2)*x))^(2)) + (-(tan((2)*x))))",
  "(1/((sec((1/2)*x) * csc((1/2)*x))))",
  "((((1) * sin((2)*x)) * (1/(tan((3)*x)))) * (1/((1/(tan((3)*x))))))",
  "(1/((csc((3)*x) * cot((3)*x))))",
  "(1 - log(x))/x^2",
  "(-(tan((3)*x)))",
  "(-cos(x)^2 - 1)^(3/2)",
  "x^2*exp(x)/2",
  "(-(cot((3)*x)))",
  "cot((3)*x)",
  "(-((1/((1/(tan((2)*x)))))))",
  "(-((sin((1/2)*x) + tan((1/3)*x))))",
  "(((1/(cos((3)*x))))^(1))",
  "x^3*(2 - 7*exp(x^4))^5",
  "(((((sec((3)*x) + cos((2)*x)))^(2)))^(-1))",
  "exp(x)/(exp(2*x) + 3*exp(x) + 2)",
  "x/log(x)",
  "tan((1/2)*x)",
  "(((-(tan((2)*x))))^(0))",
  "(1/((-(sin((1/3)*x)))))",
  "1/(x^2+4)",
  "((csc((2)*x) + sec((3)*x)) * (1/(cos((3)*x))))",
  "cbrt(x+1)/x",
  "(((0) + sec((2)*x)) * (sin((2)*x) * csc((2)*x)))",
  "((2) * (((-2) + sin((2)*x)) + (sec((2)*x) * sin((2)*x))))",
  "(-((1/(((tan((3)*x))^(-1))))))",
  "((-(csc((1/3)*x))) * (cos((1/2)*x) + tan((1/3)*x)))",
  "((cot((2)*x) * csc((2)*x)) * ((csc((3)*x))^(-1)))",
  "x*sin(x)",
  "(-((-(((2) + csc((2)*x))))))",
  "(-((1/(cot((2)*x)))))",
  "((2) * tan((2)*x))",
  "((cot((3)*x) + cot((2)*x)) * (1/((1))))",
  "x*log(2 - 3*x^2)",
  "(1/((sec((2)*x) * sec((2)*x))))",
  "((cos((1/3)*x) * cot((1/2)*x)) + (-((-1))))",
  "(cot((2)*x) * (-((2))))",
  "(((-(csc((1/2)*x))))^(0))",
  "(((-(cot((3)*x))))^(-1))",
  "(sin((1/2)*x) * (sec((1/3)*x) * cot((1/3)*x)))",
  "((((1))^(1)) * (sin((3)*x) + (2)))",
  "((((cot((2)*x))^(0)))^(1))",
  "(((-(cos((3)*x))) * (-((0)))) + (-((1/((2))))))",
  "1/(exp(x) + 2 + exp(-x))",
  "((sin((2)*x) * (0)) + (cot((3)*x) * tan((3)*x)))",
  "((((-2))^(2)) * (sec((1/2)*x) * csc((1/3)*x)))",
  "((cot((1/3)*x) * csc((1/3)*x)) * (sin((1/3)*x) * csc((1/3)*x)))",
  "1/(x*(x+a))",
  "x^2*exp(a*x)",
  "(-(((-1) + csc((2)*x))))",
  "exp(x)/(1 - exp(2*x))",
  "((sin((1/3)*x) * (2)) * ((csc((1/3)*x))^(2)))",
  "cosh(x)^2",
  "(-((((0) * (-1)) * (csc((3)*x) + sin((3)*x)))))",
  "((((-2) * cos((3)*x)))^(2))",
  "(-((tan((2)*x) * cos((2)*x))))",
  "((-((csc((3)*x) + cos((2)*x)))) + (((0) * cos((3)*x)) + (1/((-2)))))",
  "(1/((cos((3)*x) * tan((2)*x))))",
  "(((((2) * tan((3)*x)) * (1/(cot((3)*x)))))^(2))",
  "(((sec((2)*x))^(2)) * (csc((2)*x) * csc((2)*x)))",
  "x/(x^4+1)",
  "(((((csc((3)*x))^(2)))^(1)) * cot((2)*x))",
  "((1/((csc((2)*x) + (0)))) * (-(tan((3)*x))))",
  "((-(((sin((2)*x))^(2)))) + sec((2)*x))",
  "((-(csc((3)*x))) * (-(cot((2)*x))))",
  "x^n*exp(x)",
  "((-(cot((3)*x))) + (cot((2)*x) * tan((2)*x)))",
  "(sec(x) - cos(x))^(5/2)",
  "(1/(((cot((2)*x) * tan((2)*x)) * (sin((2)*x) * cos((2)*x)))))",
  "((((0))^(2)) * (cot((2)*x) + cot((3)*x)))",
  "(-(((1/(cos((2)*x))) + cot((2)*x))))",
  "x^3*exp(8 - 2*x)",
  "((cot((3)*x))^(2))",
  "((cos((1/3)*x) + tan((1/2)*x)) * ((-1) * cos((1/3)*x)))",
  "((-((sec((2)*x) + tan((3)*x)))) + (1/(((cot((3)*x))^(0)))))",
  "(((csc((1/2)*x) + cot((1/3)*x)))^(-1))",
  "((sin((2)*x) * tan((2)*x)) + ((tan((3)*x))^(-1)))",
  "1/(x*(log(x) + 1)^3)",
  "((-((1/(csc((3)*x))))) + (((cot((3)*x))^(2)) * (1/((-2)))))",
  "log(coth(x))",
  "((-(sin((3)*x))) * ((cot((3)*x))^(0)))",
  "1/(sin(x)^6 + 1)",
  "exp(2*x)/(1+exp(x))",
  "(((sec((2)*x) * (1)) * (csc((2)*x) * (1))) + (1/((1/((-2))))))",
  "((csc((2)*x) * (1)) + cot((2)*x))",
  "(tan((2)*x) * (1/((sec((2)*x) * cot((2)*x)))))",
  "(cos(x)^2*sin(x))/((sin(x)^2 - sin(2*x))*sin(2*x)^(5/2))",
  "(((1/(cos((2)*x))) + sec((2)*x)) + ((sec((3)*x))^(-1)))",
  "(cos((1/3)*x) * (sec((1/2)*x) * sec((1/3)*x)))",
  "((sec((2)*x) * sec((2)*x)) + cos((2)*x))",
  "(-((csc((2)*x) * (sec((3)*x) * cos((3)*x)))))",
  "exp(x)*cos(3*x + 4)",
  "(-((-(sin((1/3)*x)))))",
  "exp(x)/(exp(2*x)+1)",
  "((1/(tan((2)*x))) * (sec((3)*x) + sec((2)*x)))",
  "(1/(((csc((3)*x))^(2))))",
  "((tan((3)*x) * csc((2)*x)) * csc((2)*x))",
  "((sec((1/2)*x) * sec((1/2)*x)) * (1/(cos((1/2)*x))))",
  "(exp(3*x) + exp(2*x) + exp(x))*exp(-4*x)",
  "(sec(x) - cos(x))^(1/2)",
  "(-((1/(cos((1/2)*x)))))",
  "((-(cot((1/2)*x))) + (sec((1/3)*x) * csc((1/2)*x)))",
  "(1/((cot((1/2)*x) + sec((1/3)*x))))",
  "((((cot((2)*x))^(-1)))^(2))",
  "((((-2) * tan((1/2)*x)))^(1))",
  "(((sin((2)*x) + (1)))^(0))",
  "(exp(2*x) + exp(-2*x))/(exp(2*x) - exp(-2*x))",
  "(-((sec((3)*x) * sin((3)*x))))",
  "(-(((tan((3)*x) * (-1)) + (sec((2)*x) * (-2)))))",
  "((sin((2)*x) * csc((3)*x)) * (1/(((tan((2)*x))^(1)))))",
  "(((cos((1/2)*x))^(0)) * (((-1))^(-1)))",
  "(csc((2)*x) * (1/(((cos((3)*x))^(2)))))",
  "((tan((2)*x) + tan((3)*x)) * (cot((3)*x) * cot((3)*x)))",
  "(((cos((3)*x) * csc((3)*x)))^(0))",
  "x/(exp(x) + 1)",
  "(cos((3)*x) * ((-((-2))) + (cos((3)*x) * cot((2)*x))))"]
def sampleTrees : List DExpr := sample.filterMap treeOf
-- most inputs are read (the rest are what `DExpr` or this converter does not take)
#guard sampleTrees.length ≥ 80
#guard sampleTrees.all same

/-! ## Snapshots -/

#guard Print.toAscii "x" (.add .x (.mul (.rat (-2)) (.sin .x))) == "x - 2*sin(x)"
#guard Print.toUni "x" (.add .x (.mul (.rat (-2)) (.sin .x))) == "x − 2·sin(x)"
#guard Print.toUni "x" (.mul (.rat 3) (.zpow .x 2)) == "3x²"
#guard Print.toUni "x" (.zpow (.sin .x) (-2)) == "sin(x)⁻²"
#guard Print.toUni "t" (.mul (.rat (1 / 2)) (.log (.abs .x))) == "(1/2)·log|t|"
#guard Print.toLatex "x" (.mul .x (.inv (.add (.rat 1) (.zpow .x 2)))) == "\\frac{x}{1 + {x}^{2}}"
#guard Print.toLatex "x" (.mul (.rat (1 / 2)) (.log (.abs .x))) == "\\frac{1}{2} \\cdot \\log\\left|x\\right|"
#guard Print.toLatex "x" (.mul (.rat 3) (.zpow .x 2)) == "3{x}^{2}"
#guard Print.toLatex "x" (.sech .x) == "\\operatorname{sech}\\left(x\\right)"
#guard Print.toLatex "x" (.floor .x) == "\\left\\lfloor x \\right\\rfloor"

/-! ## JSON `dform/1` -/

def j : Lean.Json := Print.formJson "x" ⟨.add .x (.sin .x), []⟩ .provedAsPrinted "every real x" "Risch.Trig.routeTrig3_sound"
#guard (j.getObjValD "schema") == Lean.Json.str "dform/1"
#guard ((j.getObjValD "main").getObjValD "op") == Lean.Json.str "add"
#guard ((j.getObjValD "shown").getObjValD "unicode") == Lean.Json.str "x + sin(x)"
#guard (j.getObjValD "label") == Lean.Json.str "proved-as-printed"
#guard (Print.exprJson (.rat (2 / 3))).getObjValD "den" == Lean.Json.num 3

/-! ## Controls -/

-- a Unicode text that is not uniMath's is told apart
#guard Display.uniMath "2*x" != "2·x" && Display.uniMath "x^2" != "x^2"
-- a sign, a parenthesis and an exponent change every output
#guard Print.toAscii "x" (.add .x (.neg .x)) != Print.toAscii "x" (.add .x .x)
#guard Print.toUni "x" (.zpow (.add .x (.rat 1)) 2) != Print.toUni "x" (.add .x (.zpow (.rat 1) 2))
#guard Print.toLatex "x" (.zpow .x 2) != Print.toLatex "x" (.zpow .x 3)
#guard Print.exprJson (.neg .x) != Print.exprJson .x

end Risch.Tool.TestPrint
