import Tool.QIRoute
open Risch Risch.Tool Risch.Printed Risch.Analytic.QI Risch.M2I Risch.Tool.RealForm Risch.Tool.QIRoute
def gensK (s : String) : String :=
  match parseD s with
  | .error _ => "parse error"
  | .ok (src, _) => match ToDExpr.ofSrc "x" src with
    | none => "no DExpr"
    | some e => match lowerQ ιI e with
      | none => "no lowering"
      | some k => match buildK k with
        | .rep rc => match repOfK k rc with
          | .ok o => s!"gens {genNames "x" _ o.T}"
          | .error _ => "rep error"
        | _ => "build report"
#eval IO.println (gensK "log(1+x^2)*arctan(x)")
#eval IO.println (gensK "arctan(x)*log(1+x^2)")
#eval IO.println (gensK "arctan(x)*arctan(2*x)")
