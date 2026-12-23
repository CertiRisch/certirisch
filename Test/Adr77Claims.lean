import Tool.Run

/-!
# ADR 0077 B1: claims beside today's text

For inputs from every route, the claim `Outcome.claimOf` reads from the outcome's typed fields, the status line it
generates (`Claim.statusLine`), and the status line the result prints today. B1 changes no output; the differences
listed by `mismatches` are B2's rule-14 list (two wordings of one claim today).
-/

open Risch.Tool

namespace Risch.Tool.TestClaims

/-- Today's status lines (the result's `notes` that state a proof status; `toResult`'s `proofLines` and the routes'). -/
def statusLines : List String :=
  [Explain.provedShort, Explain.provedCompact, Explain.proved, Explain.existsChecked, Explain.provedChecked,
   Explain.provedNotRechecked, C7a.dispChecked, C7a.sumsChecked, C7a.branchChecked, Explain.separateChecked,
   QIRoute.noteCheckT, QIRoute.noteNumeric, Explain.routedChecked]

def printed (o : Outcome) : Option String :=
  if o.verdict != "integral" && o.verdict != "notElementary" then
    if (o.reason.getD "").contains "integral, not printed" then o.plainReason else none
  else (o.toResult.notes.find? statusLines.contains)

def inputs : List String :=
  ["x*exp(x)", "1/(x^2 - 1)", "x/(x^2+2*x+5)", "1/(x^4+1)", "exp(x^2)", "log(x)/x", "1/(1+x^2)",
   "1/(2+cos(x))", "tan(x)", "sin(x)^2", "exp(x)*sin(x)", "x*sin(x)", "arctan(x)", "arctan(x+1)", "sin(x)/x",
   "sqrt(1 - x^2)", "x/sqrt(x^4 + 10*x^2 - 96*x - 71)", "1/sqrt(1 - x^4)", "y where y^5 + y = x",
   "1/(3*y^2 + 1) where y^3 + y = x^3 + 1", "a*x^2", "exp(a*x)", "cbrt(x)", "x^x", "sqrt(x)*sin(x)"]

def row (s : String) : String × Option String × Option String :=
  let o := run s
  (s, (o.claimOf).statusLine, printed o)

/-- B1's report: the inputs whose generated status line differs from today's. -/
def mismatches : List (String × Option String × Option String) :=
  (inputs.map row).filter fun (_, g, p) => g != p

#eval mismatches.map fun (s, g, p) => s!"{s}: generated {g.getD "—"} | printed {p.getD "—"}"
-- the claims are total and agree with the verdicts
#guard inputs.all fun s => let o := run s
  match o.claimOf.verdict with
  | .notElementary => o.verdict == "notElementary"
  | .refusal => o.verdict != "integral" && o.verdict != "notElementary"
  | .integral => o.verdict == "integral" || (o.reason.getD "").contains "integral, not printed"

end Risch.Tool.TestClaims
