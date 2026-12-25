import Tool.Run

/-!
# ADR 0073's wording in the tool (the wiring; the lead's plan, 2026-12-19)

On U5's 32 parametric inputs: every `integral` answer (27) gets ADR 0073's claim ("Proved for all parameter values …",
the factors in the user's letters); the 5 `notElementary` answers keep their text; pins for `1/(x^2 + a^2)` (`a ≠ 0`),
`1/(a*x^2 + b*x + c)` and an answer with no exclusion; no output contains "fail" or "except".

**Negative control** (rule 9): a forged witness (`D[0] := 1`, which `checkDAll` refuses) gives no claim (`locNoteOf`
is `none`), so the former wording stays; the honest witness on the same answer gives the claim.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestU5Loc

def u5 : List String :=
  ["x^n", "x^n*exp(x)", "x^n*log(x)", "x^n*(1+x)", "exp(a*x)", "x*exp(a*x)", "x^2*exp(a*x)", "x^n*exp(b*x)",
   "exp(a*x)*exp(b*x)", "exp(a*x)/(1+exp(a*x))", "exp(x)/(exp(x)+a)", "exp(a*x^2)", "x*exp(a*x^2)", "exp(a*x)/x",
   "1/(x^2+a^2)", "1/(x^2+a)", "1/(x^2-a^2)", "x/(x^2+a)", "1/(x*(x+a))", "1/(x+a)^2", "a/(x^2+1)", "1/(a*x+b)",
   "(a*x+b)/(x^2+c)", "1/(a*x^2+b*x+c)", "(a*x+b)^n", "log(a*x)", "x*log(a*x)", "log(x+a)", "x^2*log(a*x+b)",
   "1/(x*log(a*x))", "log(x)/(x+a)", "log(a*x)/x"]

def res (s : String) : Result := (run s).toResult
-- (ADR 0077 B2, rule 14: template 1 with ADR 0073's factors; was the note "Proved for all parameter values …")
-- (rule 14, the final claim: template 1 where the one checker proves the shown formula, else template 2 with
-- `loc_real`'s discrete-set exception; both name the values: "for all values of …")
def claimed (s : String) : Bool := let h := (res s).holds.getD ""
  h.startsWith "Proved in Lean" && (h.splitOn "for all values of").length > 1
def everything (s : String) : String :=
  let r := res s
  r.toText .unicode ++ r.toDetails .unicode ++ (Lean.ToJson.toJson r).compress

-- 27 integral answers carry the claim, 5 notElementary answers do not
#guard (u5.filter fun s => (res s).verdict == "integral").length == 27
-- (rule 14, the lead's decision for Preview.4, 2026-12-24: the three sums over roots have no claim; was: every integral
-- answer claimed, these three with the Loc route's template 2)
def unclaimed : List String := ["1/(x^2+a)", "(a*x+b)/(x^2+c)", "1/(a*x^2+b*x+c)"]
#guard u5.all fun s => (res s).verdict != "integral" || (if unclaimed.contains s then (res s).holds == some "This formula is not proved. It was checked numerically at sample points." else claimed s)
#guard u5.all fun s => (res s).verdict != "notElementary" || !claimed s
-- pins
#guard ((res "1/(x^2+a^2)").holds.getD "").startsWith "Proved in Lean, exactly as shown, for all values of a with a ≠ 0, "
-- (rule 14, the lead, 2026-12-24: checkA_sound holds for all values of the parameters, the interval clause says where; was
-- "for all values of a for which both are defined")
#guard ((res "x/(x^2+a)").holds.getD "").startsWith "Proved in Lean, exactly as shown, for all values of a, "
-- (rule 14: was "Proved in Lean for all values of … with a ≠ 0 and … away from a discrete set of points")
#guard (res "1/(a*x^2+b*x+c)").holds == some "This formula is not proved. It was checked numerically at sample points."
-- the main reading is ADR 0073's, the symbolic one is "also proved"
-- (the final claim: the one checker's reading is the main one where it proves the shown formula)
#guard (res "exp(a*x)").readings.any fun r => r.«theorem» == "Risch.Loc.loc_real"
#guard (res "exp(a*x)").readings.any fun r => !r.main && r.«theorem» == "Risch.S2b.integrateE_sound"
-- never "fail" or "except" in what the tool prints for an integral answer (ADR 0073: values on the listed zeros are
-- "not covered by this proof", never failures); the notElementary answers' standard sentence "proved, not a failed
-- search" predates this wiring and is not ADR 0073's claim
#guard u5.all fun s => (res s).verdict != "integral" ||
  (let t := everything s; (t.splitOn "fail").length == 1 && (t.splitOn "except").length == 1)

-- the negative control: a forged witness gives no claim, the honest one does
def eExp : Risch.M2I.ExprK (Risch.FF.FQ 0) := .exp (.mul (.cst (Risch.FF.FQ.fvar 0 0)) .x)
def notes (forge : Bool) : Option (Option String) :=
  match Risch.S2b.runE (Risch.TB.towerBuilderFQ 0) (fun x => Risch.FF.repCanon x) true eExp with
  | .viaP _ o _ (.integral c _) =>
    let w := Risch.Loc.Prod.produce o.T o.top c
    let w := if forge then (⟨w.D.set 0 Risch.FF.FQpair.pone, w.tbl⟩ : Risch.Loc.DWit 0) else w
    some (locNoteOf w o.T o.top c #["a"] ["a"])
  | _ => none
#guard (notes false).map (·.isSome) == some true
#guard notes true == some none

end Risch.Tool.TestU5Loc
