import Tool.QIRoute
open Risch Risch.Tool Risch.Printed Risch.Analytic.QI Risch.M2I Risch.Tool.RealForm Risch.Tool.QIRoute
def gensText (s : String) : String :=
  match parseD s with
  | .error _ => "parse error"
  | .ok (src, _) => match ToDExpr.ofSrc "x" src with
    | none => "no DExpr"
    | some e => match runQ PE ιI noRebase e with
      | .ran _ _ o _ (.integral c _) =>
        let g := genNames "x" _ o.T
        let r := match ofTower conjKI o.T c.v c.logs c.roots with
          | .ok _ => "ofTower ok" | .error e => s!"ofTower: {reprStr e}"
        s!"gens {g}; {r}"
      | .ran _ _ _ _ _ => "notElementary"
      | .refused _ => "refused"
def show1 (s : String) : IO Unit := do
  match (parseD s).toOption.bind fun (src, _) => route? src "x" with
  | none => IO.println s!"{s}: route? none"
  | some o => IO.println s!"{s}: {o.verdict} | display {o.display.getD "-"} | by {o.checkedBy} | holds {o.holds} | {o.plainReason.getD ""} || {gensText s}"
#eval show1 "log(1+x^2)*arctan(x)"
#eval show1 "arctan(x)*log(1+x^2)"
#eval show1 "arctan(x)*arctan(2*x)"
#eval show1 "arctan(x)"
#eval show1 "x*arctan(x)"
#eval show1 "exp(3*x)*arctan(exp(x))"
#eval show1 "arctan(x+1)"
#eval show1 "arctan(x)/(1+x^2)"
#eval show1 "arctan(x)^2/(1+x^2)"
#eval show1 "sin(4*arctan(x))"
#eval show1 "cos(arctan(x))"
#eval show1 "sin(arctan(x))"
#eval show1 "exp(arctan(x))"
#eval show1 "arctan(1)*x"
#eval show1 "(arctan(x) - x*arctan(x))/(1 - x + x^2 - x^3)"
#eval show1 "exp(x)*(log(1 + x^2) - 2*(1 + x)*arctan(x))"
#eval show1 "atan(x)"
