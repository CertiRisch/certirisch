import Tool.Run

/-!
# ADR 0070 U6: no `exp(log(exp(x)))` in a routed answer (the lead, 2026-12-20; Preview.2)

`∫ exp(2x)·exp(3x) dx` printed `(1/5)·exp(log(exp(x)))⁵`. `integrateExpr`'s builder takes `exp(2x)` as the base and
reads `exp(3x)` as `exp(2x)^(3/2)`, a radical, so since U6 its routable report goes to `routeExpr6`, whose substitution
route (G0.Sub) answers with `θ₀ = exp(x)` and the trivial curve `y¹ = θ₀`. The display wrote `y` as the principal
`n`-th root `exp((1/n)·log θ₀)` with no case for `n = 1` (`Routed.rootE`). Now `rootE 1 a = a`.

Each expected antiderivative was checked by hand: `∫ e^{5x} = e^{5x}/5`; `∫ e^{3x} + e^{2x} = e^{3x}/3 + e^{2x}/2`;
with `u = eˣ`, `∫ e^{3x}/(1 + e^{2x}) dx = ∫ u²/(1 + u²) du = u − arctan u`; `∫ e^{10x} = e^{10x}/10`.

The answers keep the routed status ("holds on each interval…, checked numerically"); answering these directly through
`integrateExpr` (a gcd base in the builder) is a separate proposal for Preview.3.
-/

open Risch.Tool

namespace Risch.Tool.TestExpLogDisplay

def res (s : String) : Result := (run s).toResult "cli"
def anti (s : String) : Option String := (res s).antiderivative.map (·.text)

/-- A displayed form with `exp(log(…))`, or with `log(exp(u))` where the `exp(u)` is the whole argument of the log
(so `log(exp(x) + 1)` is not flagged). -/
def badLogExp (s : String) : Bool :=
  (s.splitOn "exp(log(").length > 1 || (s.splitOn "exp(1*log(").length > 1 ||
  ((s.splitOn "log(exp(").drop 1).any fun rest => Id.run do
    -- `rest` starts just inside `exp(`: find the `)` that closes it, then look at the next character
    let mut depth := 1
    let mut closedAt : Option Nat := none
    let cs := rest.toList
    for h : i in [0:cs.length] do
      if closedAt.isNone then
        let c := cs[i]
        if c == '(' then depth := depth + 1
        else if c == ')' then
          depth := depth - 1
          if depth == 0 then closedAt := some i
    match closedAt with
    | some i => return cs[i + 1]? == some ')'
    | none => return false

-- the detector: the old display and a bare log(exp(u)) are flagged; honest uses of log(exp(x) + 1) are not
#guard badLogExp "(1/5)*exp(log(exp(x)))^5"
#guard badLogExp "(1/5)*(1*exp(1*log(exp(1*x))))^5"
#guard badLogExp "x + log(exp(2*x))"
#guard badLogExp "log(exp((x + 1)*2))"
#guard !badLogExp "log(exp(x) + 1)"
#guard !badLogExp "x - log(exp(x) + 1)"
#guard !badLogExp "log(exp(x)^2 + 1) - x"
#guard !badLogExp "(1/5)*exp(x)^5"

-- the four inputs: routed, answered, and printed without exp(log(…))
#guard (res "exp(2*x)*exp(3*x)").verdict == "integral" && (res "exp(2*x)*exp(3*x)").route == "routeExpr6"
#guard anti "exp(2*x)*exp(3*x)" == some "(1/5)*exp(x)^5"
#guard anti "exp(2*x)+exp(3*x)" == some "(1/3)*exp(x)^3 + (1/2)*exp(x)^2"
#guard anti "exp(3*x)/(1+exp(2*x))" == some "exp(x) - arctan(exp(x))"
#guard anti "exp(4*x)*exp(6*x)" == some "(1/10)*exp(2*x)^5"
#guard (res "exp(4*x)*exp(6*x)").headline.rhs == "(1/10)*exp(2*x)^5 + C"

-- every printed field (text, checked form, headline, ASCII form) of these and a few neighbours
def fields (s : String) : List String :=
  let r := res s
  (r.antiderivative.map (·.text)).toList ++ (r.antiderivative.bind (·.checked_form)).toList ++ [r.headline.rhs] ++
    r.ascii_form.toList
#guard ["exp(2*x)*exp(3*x)", "exp(2*x)+exp(3*x)", "exp(3*x)/(1+exp(2*x))", "exp(4*x)*exp(6*x)", "exp(2*x)*exp(5*x)",
  "exp(2*x)*exp(3*x)*exp(x)"].all fun s => (fields s).length ≥ 2 && !(fields s).any badLogExp

-- unchanged neighbours: integrateExpr's answers (not routed) and an honest log(exp(x) + 1)
#guard anti "exp(2*x)*exp(4*x)" == some "(1/6)*exp(2*x)^3" && (res "exp(2*x)*exp(4*x)").route == "integrateExpr"
#guard anti "exp(x)/(1+exp(x))" == some "log(exp(x) + 1)"

end Risch.Tool.TestExpLogDisplay
