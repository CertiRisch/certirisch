import Scripts.ExpCorpus
import Tool.Run
open Lean Risch.Tool ExpCorpus

def ins : List (String × String) :=
  [("T-q01", "sqrt(1-x^2)"), ("T-q02", "1/sqrt(x^2+1)"), ("T-q03", "x*sqrt(x+1)"), ("T-q04", "1/sqrt(1-x^2)"),
   ("T-q05", "x/sqrt(x^2+1)"), ("T-q06", "sqrt(x)/sqrt(1-x)"), ("T-q07", "1/(x*sqrt(x^2-1))"), ("T-q08", "sqrt(x^2+1)"),
   ("T-q09", "1/sqrt(x^2-1)"), ("T-q10", "x*sqrt(1-x^2)"), ("T-q11", "1/(x^2*sqrt(1+x^2))"), ("T-q12", "sqrt(x)/(1+x)"),
   ("T-q13", "x^2/sqrt(1-x^2)"), ("T-q14", "1/(1+sqrt(x))")]

#eval show IO Unit from do
  for (id, s) in ins do
    match read s with
    | .error m => IO.println (Json.mkObj [("id", id), ("error", m)]).compress
    | .ok l =>
      let e := l.expr
      let r := Risch.Build.integrateExpr e
      let xy : Json := match Risch.Route.toXY e with
        | none => Json.null
        | some q => Json.mkObj [("kind", routeKindJson q.kind), ("n", (q.n : Nat)),
            ("a", Json.str (showLvl 0 q.a)),
            ("steps", Json.arr (q.src.steps.map fun st => Json.arr #[
              Json.str (match st.kind with | .log => "log" | .exp => "exp"), xyJson st.arg]).toArray),
            ("f", xyJson q.src.f)]
      let xyk : Json := match Risch.Route.toXY e, Risch.Route.toXYk e with
        | none, some q => Json.mkObj [("P", Json.arr (q.P.map fun a => Json.str (showLvl 0 a)).toArray),
            ("src", xykJson q.src)]
        | _, _ => Json.null
      IO.println (Json.mkObj [("id", id), ("routable", Json.bool (Risch.Route.routable r)), ("xy", xy), ("xyk", xyk),
        ("expr_lean", Json.str (exprLean e))]).compress
