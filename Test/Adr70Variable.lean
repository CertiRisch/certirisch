import Tool.Run

/-!
# ADR 0070 amendment 5: the variable of integration, symbolic constants and reserved constants

One guard per case of the rule:
* a trailing `dVAR` token names the variable;
* otherwise `x` if present, else the single free letter, else the tool asks (never guesses);
* other letters are symbolic constants, stated in "Read as";
* `e`, `i`, `pi` are reserved constants, explained in "Read as" when used, with a friendly message when named as
  the variable;
* only a trailing `dVAR` token is a differential.

**Negative controls** (rule 9):
- a chooser that guesses (the first letter) answers `a*t^2`, where the rule asks: the guards below distinguish
  the two;
- a loose differential test (any token `d…`) reads `x*dx + 1` as having a differential, where the rule does not.
-/

open Risch.Tool

namespace Risch.Tool.TestVariable

def r (s : String) : Outcome := run s
def clauses (s : String) : String := (r s).readAs.getD ""
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

-- a trailing differential names the variable; answers are printed in it
#guard (r "x^2 dx").var = "x"
#guard (r "x^2 dx").display = some "(1/3)*x^3"
#guard (r "t^2 dt").var = "t"
#guard (r "t^2 dt").display = some "(1/3)*t^3"
#guard has (r "t^2 dt").toText "∫ t^2 dt = (1/3)*t^3 + C"
#guard has (clauses "t^2 dt") "integrating with respect to t"
-- other letters are constants, stated in Read as (answered from U5; refused in plain words until then)
#guard has (clauses "∫ a*x^2 dx") "a is a constant"
#guard (r "∫ a*x^2 dx").verdict = "unsupported"
#guard has (clauses "a*x^2") "a is a constant"
#guard !(has (clauses "a*x^2") "integrating with respect to")
-- the single free letter
#guard (r "t^2").var = "t"
#guard (r "t^2").verdict = "integral"
#guard (r "θ^3").display = some "(1/4)*θ^4"
-- several letters, no x, no differential: ask
#guard (r "a*t^2").verdict = "needsInput"
#guard (r "a*t^2").display = none
#guard has ((r "a*t^2").plainReason.getD "") "which is the variable of integration"
#guard has ((r "a*t^2").plainReason.getD "") "'a*t^2 dt'"
#guard has (clauses "a*t^2 dt") "integrating with respect to t"
#guard has (clauses "a*t^2 dt") "a is a constant"
-- only a trailing dVAR token is a differential
#guard has (clauses "d*x") "d is a constant"
#guard has (clauses "x d x") "d is a constant"
#guard has (clauses "x*dx + 1") "dx is a constant"
#guard differential? #[.ident "x", .op '*', .ident "dx", .op '+', .num "1"] = none
#guard differential? #[.ident "x", .ident "dx"] = some "x"
#guard differential? #[.ident "dx"] = none          -- a lone `dx` is the integrand, not a differential
-- reserved constants: explained in context, only when used
#guard has (clauses "e^t dt") "e is Euler's number"
#guard has (clauses "i*x") "i is the imaginary unit"
#guard has (clauses "pi*x") "pi is π = 3.14159"
#guard !(has (clauses "x^2 dx") "Euler")
#guard !(has (clauses "e^t dt") "imaginary")
#guard (r "e^t dt").display = some "exp(t)"
-- ... and a friendly message when named as the variable
#guard (r "x^2 de").verdict = "needsInput"
#guard (r "x^2 de").plainReason = some (Explain.reservedVar "e")
#guard (r "x^2 di").plainReason = some (Explain.reservedVar "i")
#guard (r "pi^2 dpi").plainReason = some (Explain.reservedVar "pi")
#guard (r "x dlog").plainReason = some (Explain.fnVar "log")
-- only reserved letters, or none: in x
#guard (r "e^2").var = "x"
#guard (r "5").display = some "5*x"
-- a name written like a call is a product, explained
#guard (r "foo(x)").notes.contains (Explain.notAFunction "foo")

-- negative control 1: a chooser that guesses would answer where the rule asks
def guess (ns : List String) : String := ns.headD "x"
#guard guess ["a", "t"] = "a"
#guard (chooseVar none ["a", "t"]).toOption = none
-- negative control 2: a loose differential test (any `d…` token) misreads `x*dx + 1`
def loose (toks : Array Tok) : Option String :=
  toks.toList.findSome? fun t => match t with
    | .ident n => if n.startsWith "d" && n.length ≥ 2 then some (String.ofList (n.toList.drop 1)) else none
    | _ => none
#guard loose #[.ident "x", .op '*', .ident "dx", .op '+', .num "1"] = some "x"

end Risch.Tool.TestVariable
