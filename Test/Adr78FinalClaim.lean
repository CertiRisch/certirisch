import Tool.Run

/-!
# ADR 0078: the final claim (the seam `finalClaim`)

The lead (2026-12-24): the one checker is called in one place, after every route, just before the claim is set. If it
accepts, the claim becomes template 1; if it refuses or finds nothing, today's claim stays; it never changes a formula
or a verdict. `finalClaim` takes the evidence source as an argument, so this file can feed it hand-made evidence; the
tool passes only the producer (`Atoms.Prod.certify`, in `proofPass`).

Cases on `√(1 − x²)` (today: existence near each point, template 3), whose display and ASCII form are different texts
(`sqrt(1 - x^2)` and `exp((1/2)*log(1 - x^2))`), each checked as the tree it reads as:
1. **honest:** the producer's evidence: template 1, "exactly as shown"; formula, ASCII form and verdict unchanged;
2. **no evidence:** unchanged (the same outcome);
3. **swapped evidence** (`x·exp(x)`'s, honest for that pair): refused, unchanged;
4. **a wrong formula** (the display tree plus `x/1000`) with the producer's evidence for it: refused, unchanged;
5. **already template 1** (`x·exp(x)`, certified): unchanged even with valid evidence;
6. **not an integral answer** (`exp(x²)`, notElementary): unchanged.
Plus `proofPass` on the same inputs, and the read-back's refusals (an ambiguous `√x⁷`, `∛`).
-/

open Risch.Tool Risch.Printed

namespace Risch.Tool.TestAdr78FinalClaim

def pieces (s : String) : Outcome × Option (List DExpr) × Option (List DExpr) × List String :=
  let o := run s (proofPass := false)
  match parseD o.input with
  | .ok (src, _) =>
    let ps := srcParams o.var src
    (o, FinalClaim.readBack o.var ps (o.display.getD "") o.asciiForm, FinalClaim.integrandTrees o.var ps src o.readAs, ps)
  | .error _ => (o, none, none, [])

def unchanged (a b : Outcome) : Bool :=
  a.display == b.display && a.asciiForm == b.asciiForm && a.verdict == b.verdict && a.claim.kind == b.claim.kind &&
    a.theoremForm == b.theoremForm

def prod : DExpr → DExpr → Option Risch.Display.Atoms.Evidence := Risch.Display.Atoms.Prod.certify

-- the subject: today's claim is template 3; the ASCII form is the formula shown (`sameAscii`), so one tree
#guard (pieces "sqrt(1-x^2)").1.claim.kind == .existsOnly
#guard ((pieces "sqrt(1-x^2)").2.1.map (·.length)) == some 1

-- 1. honest
#guard (let (o, d, fs, ps) := pieces "sqrt(1-x^2)"; let o' := finalClaim o d fs prod ps
  o'.claim.kind == .shownProved && o'.display == o.display && o'.asciiForm == o.asciiForm && o'.verdict == o.verdict &&
    o'.theoremForm == o.display)
-- 2. no evidence
#guard (let (o, d, fs, ps) := pieces "sqrt(1-x^2)"; unchanged (finalClaim o d fs (fun _ _ => none) ps) o)
-- 3. evidence for another pair, swapped in
#guard (let (o, d, fs, ps) := pieces "sqrt(1-x^2)"
  let (_, d2, fs2, _) := pieces "x*exp(x)"
  let ev : DExpr → DExpr → Option Risch.Display.Atoms.Evidence := fun _ _ => match d2, fs2 with
    | some (t2 :: _), some (f2 :: _) => prod t2 f2
    | _, _ => none
  (match d2, fs2 with | some (t2 :: _), some (f2 :: _) => (prod t2 f2).isSome | _, _ => false) &&
    unchanged (finalClaim o d fs ev ps) o)
-- 4. a wrong formula: the shown tree plus x/1000, with whatever the producer finds for it
#guard (let (o, d, fs, ps) := pieces "sqrt(1-x^2)"
  let bad := d.map (·.map fun t => DExpr.add t (.mul .x (.rat (1/1000))))
  unchanged (finalClaim o bad fs prod ps) o)
-- 5. a route's proposal (`routeProved`, no route sets template 1 itself): confirmed by the read-back alone, with no
-- evidence; formula and verdict unchanged
#guard (let (o, d, fs, ps) := pieces "x*exp(x)"; let o' := finalClaim o d fs (fun _ _ => none) ps
  o.claim.kind == .routeProved && o'.claim.kind.isShown && o'.display == o.display && o'.verdict == o.verdict)
-- 6. not an integral answer
#guard (let (o, d, fs, ps) := pieces "exp(x^2)"; o.verdict == "notElementary" && unchanged (finalClaim o d fs prod ps) o)

-- `proofPass` (what the tool runs) on the same inputs
#guard (proofPass (run "sqrt(1-x^2)" (proofPass := false))).claim.kind == .shownProved
#guard (let o := run "exp(x^2)" (proofPass := false); unchanged (proofPass o) o)

-- the read-back: the display's two readings must agree (`√x⁷` reads as `√(x⁷)` directly), and `∛` is not read
#guard (FinalClaim.readBack "x" [] "(2/7)·√x⁷" none).isNone
#guard (FinalClaim.readBack "x" [] "(2/7)·(√x)⁷" none).isSome
#guard (FinalClaim.readBack "x" [] "(3/4)·∛x⁴" none).isNone

-- the signed odd-root sentence (ADR 0078 §14 item 3): after a template-1 claim with an odd root of something that can
-- be negative; none for an even root or a visibly positive base (controls)
#guard (run "x^(1/3)").facts.contains "x^(1/3) is taken for x > 0."
#guard (run "x^(-2/3)").facts.contains "x^(1/3) is taken for x > 0."
#guard !(run "sqrt(1-x^2)").facts.any (·.endsWith "is taken for x > 0.")
#guard (FinalClaim.oddRootFacts "x" [] [.rpow (.exp .x) (1/3)]).isEmpty
#guard (FinalClaim.oddRootFacts "x" [] [.rpow (.add (.zpow .x 2) (.rat 1)) (1/3)]).isEmpty
#guard FinalClaim.oddRootFacts "x" [] [.rpow (.add .x (.rat 1)) (2/3)] == ["(x + 1)^(1/3) is taken for x + 1 > 0."]
-- "for every real x" (both proved defined everywhere): one interval, so no "C may differ on each"
#guard (let t := (run "cos(x)^3").toResult.toText
  (t.splitOn "Proved in Lean, exactly as shown, for every real x (see --details).").length > 1 && (t.splitOn "may differ").length == 1)
-- --details agrees with the claim: "re-checked yes" for the one checker
#guard (((run "x^(1/3)").toResult.toDetails).splitOn "re-checked     yes").length > 1

-- the tree comparison for a route's sentence (`FinalClaim.sameTree`): equal up to grouping, constants and roots
-- written as powers; never up to order or a different function (controls)
open Risch.Printed in
#guard FinalClaim.sameTree (.mul (.rat (-1/2)) .x) (.mul (.mul (.neg (.rat 1)) (.inv (.rat 2))) .x)
open Risch.Printed in
#guard FinalClaim.sameTree (.mul (.mul (.rat (2/3)) (.exp (.mul (.rat (1/2)) (.log (.rat 3))))) .x)
  (.mul (.mul (.rat 2) (.inv (.rpow (.rat 3) (1/2)))) .x)
open Risch.Printed in
#guard FinalClaim.sameTree (.mul (.rat (1/2)) (.mul .x (.log .x))) (.mul (.mul (.rat (1/2)) .x) (.log .x))
open Risch.Printed in
#guard FinalClaim.sameTree .y .y
open Risch.Printed in
#guard !FinalClaim.sameTree (.add .x (.log .x)) (.add (.log .x) .x)
open Risch.Printed in
#guard !FinalClaim.sameTree (.log .x) (.log (.abs .x))
open Risch.Printed in
#guard !FinalClaim.sameTree (.mul (.rat 2) .x) (.mul (.rat 3) .x)
-- a route keeps its sentence only with one shown tree equal to its tree
open Risch.Printed in
#guard FinalClaim.routeQualifies .routeProved (some (.log (.abs .x))) (some [.log (.abs .x)])
open Risch.Printed in
#guard !FinalClaim.routeQualifies .routeProved (some (.log (.abs .x))) (some [.log (.abs .x), .log .x])
open Risch.Printed in
#guard !FinalClaim.routeQualifies .otherForm (some (.log (.abs .x))) (some [.log (.abs .x)])
-- a condition on numbers alone is never printed (analytic's `x^2+a`: "3 ≠ 0")
#guard (((run "x^2+a").toResult.toText).splitOn "≠ 0").length == 1
-- the ASCII form is the formula shown in plain letters (`log|u|` as `log(abs(u))`)
#guard (run "1/(x^2-1)").asciiForm == some "(1/2)*log(abs(x - 1)) - (1/2)*log(abs(x + 1))"
-- a typed curve keeps its route's sentence when the text shown reads back to checkC's tree
#guard (run "y where y^5 + y = x").claim.kind.isShown

end Risch.Tool.TestAdr78FinalClaim
