import Tool.Run

/-!
# ADR 0070 U6 (§14.5–14.6): radical input through the routes, in the tool

`integrateExpr`'s routable report (`rootOverLog`, `expPair`) goes to `routeExpr6` with the Lean producers `g0`, `sub`,
`sq` (§14.6); the routed answer is printed back in `x` (`Tool/Routed.lean`) and shown only if DispCheck and the round
trip accept it. Status (§14.5, item 5): "An antiderivative is proved in Lean to exist near each point where the integrand
is defined …; this formula is checked numerically", citing the route's germ reading; `notElementary` answers cite
`routeExpr6_notElementary_on`.

Pinned: the textbook benchmark's radical row (T-q01–T-q14) all `integral` with the routed status line and reading; a
`sub` route answer; a routed `notElementary` (corpus R-log-524); an elliptic radicand stays refused (the Hyp family's
producers are not wired yet); conservativity: inputs `integrateExpr` answers keep its route.
-/

open Risch.Tool

namespace Risch.Tool.TestU6

def r (s : String) : Outcome := run s
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

def rowQ : List String :=
  ["sqrt(1-x^2)", "1/sqrt(x^2+1)", "x*sqrt(x+1)", "1/sqrt(1-x^2)", "x/sqrt(x^2+1)", "sqrt(x)/sqrt(1-x)",
   "1/(x*sqrt(x^2-1))", "sqrt(x^2+1)", "1/sqrt(x^2-1)", "x*sqrt(1-x^2)", "1/(x^2*sqrt(1+x^2))", "sqrt(x)/(1+x)",
   "x^2/sqrt(1-x^2)", "1/(1+sqrt(x))"]

-- (ADR 0078's final claim, rule 14: proved as printed by the one checker (`checked`, main reading `rAtoms`); the
-- route's reading is under `also`; was `!checked` with the route's reading first)
-- (all 14 since ADR 0078's producer reads a root written `exp((1/2)*log(u))`; `1/(x^2*sqrt(1+x^2))` was `!checked`)
#guard rowQ.all fun s => (r s).verdict == "integral" && (r s).route == "routeExpr6" &&
  (r s).notes.contains Explain.routedChecked &&
  (r s).checked && (r s).main.map (·.thm) == some rAtoms.thm
#guard rowQ.all fun s => ((r s).main.toList ++ (r s).also).any fun a => a.thm ∈ [rRouteG0.thm, rRouteSub.thm, rRouteSq.thm]
-- T-q06 is the sq route's; the others the g0 route's
#guard (r "sqrt(x)/sqrt(1-x)").also.any (·.thm == rRouteSq.thm)
#guard (r "sqrt(1-x^2)").also.any (·.thm == rRouteG0.thm)
#guard (r "x*sqrt(x+1)").display == some "(2/5)*sqrt(x + 1)^5 - (2/3)*sqrt(x + 1)^3"
-- the sub route (θ₀ = exp(x))
-- (rule 14, ADR 0078: the one checker's reading first, the route's under `also`; was the route's first)
#guard (let o := r "sqrt(exp(x)+1)"
  o.verdict == "integral" && o.main.map (·.thm) == some rAtoms.thm && o.also.any (·.thm == rRouteSub.thm))
-- a routed notElementary (corpus R-log-524)
#guard (r "log(sqrt(x) - x + 1)/x").verdict == "notElementary" &&
  ((r "log(sqrt(x) - x + 1)/x").main.map (·.thm)) == some rRouteNE.thm
-- an elliptic radicand: refused until the Hyp family was wired (§14.11, rule 14: `notAnswered` → `notElementary`, not
-- a flip), now stage 2a's inconsistency vector, cited with the routed notElementary reading
#guard (r "1/sqrt(x^3+1)").verdict == "notElementary" &&
  ((r "1/sqrt(x^3+1)").main.map (·.thm)) == some rRouteNE.thm
-- a radical still refused: with an exponential (no routed producer answers it)
#guard (r "exp(x)*sqrt(x^3+1)").verdict == "notAnswered"
-- §13.1 (U6 item 7), changed by ADR 0065 C7a (milestone B; rule 14 record in ADR 0065 §29): the milestone-3 refusal
-- is now C7a's answer. Old: notAnswered with the milestone-3 text; new: the class run proves an antiderivative (its
-- display needs a sum over the roots of a cubic: proved, not printed), with §29.5's sentence.
-- (one evaluation: milestone 3 takes about 10 s compiled on this input, much longer interpreted)
-- Changed again by ADR 0065 §29.17 (printing step 2; rule 14 record there): old: notAnswered, proved, not printed
-- (`C7a.notPrinted`); new: integral, printed with a sum over the roots of 108α³ − 1 (not a flip).
#guard (let o := r "x^6/((1-x^3)^(2/3)*(1+x^3))"
  o.verdict == "integral" && o.route == "runC7a" &&
  o.display == some "-(1/2)*x*(1 - x^3)^(1/3) + Σ_{108*α^3 - 1 = 0} ((1/6)*α)*log((3*α^2 + 6*α^2*x^3 + 3*α^2*x^6 + 3*α*(x*(1 - x^3)^(1/3)) - 3*α*(x^4*(1 - x^3)^(1/3)) + x^2*((1 - x^3)^(1/3))^2)/(1 + 2*x^3 + x^6))")
-- old: notAnswered (milestone 3, "genus 4"); new: notElementary by milestone 3 through C7a (not a flip)
#guard (r "1/(x^5+1)^(1/3)").verdict == "notElementary" && (r "1/(x^5+1)^(1/3)").route == "runC7a"
-- negative control: the same shape on a genus-0 curve does not claim milestone 3 (the route proves an antiderivative
-- there; a cube root has no textbook display yet, so it is "proved, not printed": §14.12)
#guard (r "x^6/((1-x)^(2/3)*(1+x))").plainReason == some Explain.routedNotShown
-- the honest outcome for a routed answer whose integrand has no real value (§14.12)
#guard (r "x^5*sqrt(-4*x^2 - 9)").plainReason == some Explain.routedNotReal
#guard ((r "x^5*sqrt(-4*x^2 - 9)").main.map (·.thm)) == some rRoute6.thm
-- The order (the lead, 2026-12-21): a routed answer (with the tool's producers) is reported before C7a's class runs
-- are tried, never discarded for them. Each input below is one C7a's class also takes (`form3?`'s scope check, the
-- `probe` form, which stops before the run), so moving C7a ahead of the routed answer would change its route.
def c7aTakes (s : String) : Bool :=
  match analyze s (userInput := true), parse s with
  | .ok inp, .ok src => (C7a.form3? src inp.lowered.expr inp.var true).isSome
  | _, _ => false
def bothTake : List String :=
  ["1/(x*sqrt(x^4+1))", "(x+1)^(1/3)/x", "1/sqrt(x^3+1)", "x^6/((1-x)^(2/3)*(1+x))"]
#guard bothTake.all c7aTakes
-- negative control: the class check is not always true (a rational integrand is not a curve input)
#guard !c7aTakes "1/(x^2+1)"
-- printed routed answers (a square root, a cube root), a routed notElementary, and a proved-but-not-printed one
#guard (r "1/(x*sqrt(x^4+1))").verdict == "integral" && (r "1/(x*sqrt(x^4+1))").route == "routeExpr6"
#guard (r "(x+1)^(1/3)/x").verdict == "integral" && (r "(x+1)^(1/3)/x").route == "routeExpr6"
#guard (r "1/sqrt(x^3+1)").verdict == "notElementary" && (r "1/sqrt(x^3+1)").route == "routeExpr6"
#guard (r "x^6/((1-x)^(2/3)*(1+x))").plainReason == some Explain.routedNotShown &&
  (r "x^6/((1-x)^(2/3)*(1+x))").route != "runC7a"
-- RD2's canonical conjugate with a rational norm, and the factored rational log (§14.12)
#guard (r "1/(x*sqrt(x^4+1))").display == some "log|x| - (1/2)*log(1 + sqrt(x^4 + 1))"
-- a genus ≥ 1 curve that fails milestone 3's scope check (T₁·T₂², class K2): changed by ADR 0065 C7a (rule 14 record
-- in §29). Before C7a: notAnswered, the absent general-curve routes; C7a: notAnswered, C7a's genus ≥ 1 refusal (every
-- class run refused it); since C7a's switch to class C's run (§29.15; `integrateMCc`, removed in ADR 0065 §28.59): notElementary, decided by class C's genus ≥ 1
-- run (refused → notElementary: not a flip; rule 14 record in §29.15)
#guard (r "1/((x^3+1)*(x^2+1)^2)^(1/3)").verdict == "notElementary" && (r "1/((x^3+1)*(x^2+1)^2)^(1/3)").route == "runC7a"
-- outside class C (y² = −x² splits over ℂ): still refused, with the scope text
#guard (r "1/(-x^2)^(1/2)").plainReason == some C7a.scopeRefusal
-- old: notAnswered (milestone 3, "a quadratic … an elliptic curve"); new: notElementary through C7a (not a flip; rule 14
-- record in ADR 0065 §29)
#guard (r "1/(x^2+1)^(1/3)").verdict == "notElementary" && (r "1/(x^2+1)^(1/3)").route == "runC7a"
-- and a radical with an exponential (not purely algebraic) never claims it
#guard (r "exp(x)*sqrt(x^3+1)").plainReason.map (·.startsWith "The integrand contains") == some true
-- §14.5 item 9: the trig route with the producers; a radical of a trig expression is read as `exp(c·log u)` and routed
#guard (r "sqrt(sin(x))").verdict == "notElementary" && ((r "sqrt(sin(x))").main.map (·.thm)) == some rTrigNE.thm
#guard (r "1/sqrt(1+sin(x)^2)").verdict == "notElementary"
-- a routed trig `integral` stays "proved, not printed yet" (no per-route printer for it in this version)
#guard (r "sqrt(1+cos(x))").kind == "unsupported" && ((r "sqrt(1+cos(x))").main.map (·.thm)) == some rTrigInt.thm
-- conservativity: the trig route's earlier answers keep their print
#guard (r "tan(x)").display == some "−log|cos(x)|"
#guard (r "sec(x)").display == some "log|sec(x) + tan(x)|"
-- conservativity (checklist 11): integrateExpr's answers keep their route
#guard ["x*exp(x)", "1/(x^2-1)", "exp(x^2)", "log(x)/x"].all fun s => (r s).route == "integrateExpr"

end Risch.Tool.TestU6
