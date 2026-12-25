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
-- 5. a route's proposal (`routeProved`) with no evidence: not template 1 (rule 14: before the lead's decision for
-- Preview.4, 2026-12-24, the read-back alone confirmed it; now only checkA, checkFloor and checkArcIv prove a formula as
-- printed); formula and verdict unchanged
#guard (let (o, d, fs, ps) := pieces "x*exp(x)"; let o' := finalClaim o d fs (fun _ _ => none) ps
  o.claim.kind == .routeProved && !o'.claim.kind.isShown && o'.display == o.display && o'.verdict == o.verdict)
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

-- a route's sentence needs its formula strictly equal to the tree shown (`Atoms.sameY`); where it holds carries over
-- with `Atoms.looseSame` (the same function up to grouping, constants and order of factors), never for ⌊·⌋ (the lead)
open Risch.Printed in
#guard !FinalClaim.routeQualifies .routeProved (some (.mul (.mul (.rat (1/2)) .x) (.log .x)))
  (some [.mul (.rat (1/2)) (.mul .x (.log .x))])
open Risch.Printed in
#guard FinalClaim.routeSetCarries .routeProved (some (.mul (.mul (.rat (1/2)) .x) (.log .x)))
  (some [.mul (.rat (1/2)) (.mul .x (.log .x))]) "(1/2)*x*log(x)"
open Risch.Printed in
#guard !FinalClaim.routeSetCarries .routeProved (some (.floor .x)) (some [.floor .x]) "⌊x⌋"
open Risch.Printed in
#guard !FinalClaim.routeSetCarries .routeProved (some (.log .x)) (some [.log (.abs .x)]) "log|x|"
open Risch.Printed in
#guard FinalClaim.routeQualifies .routeProved (some .y) (some [.y])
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
-- a typed curve: no claim (rule 14: before the lead's decision for Preview.4, checkC's own theorem kept "exactly as
-- shown"; checkC is not one of the three checks)
#guard (run "y where y^5 + y = x").claim.kind == .noClaim

/-! ## Floors, powers, every real x, the limit (the lead, 2026-12-24) -/

-- ⌊…⌋ answers: analytic's floor check (`Proved.byF`) proves the formula shown, with its limits: template 1, with the
-- route's whole-line sentence and the floor reading first
#guard let o := run "1/(2+cos(x))"; o.claim.kind.isShown && o.checked && o.main.map (·.thm) == some rFloor.thm &&
  o.toText.contains "Proved in Lean, exactly as shown, for every real x, taking the formula's limit where tan(x/2) is"
-- negative control: the shown tree of 1/(2+cos(x)) is refused by the floor check against 1/(3+cos(x))'s integrand
#guard match pieces "1/(2+cos(x))", pieces "1/(3+cos(x))" with
  | (_, some [t], _, _), (_, _, some [f], _) =>
    match Risch.Display.Atoms.Floor.certify t f with
    | some e => !Proved.byF t f e
    | none => true
  | _, _ => false
-- and the honest pair is accepted (the control is not vacuous)
#guard match pieces "1/(2+cos(x))" with
  | (_, some [t], some [f], _) => (Risch.Display.Atoms.Floor.certify t f).any (Proved.byF t f ·)
  | _ => false

-- every real x from `condLine` (x² + 4 has no real zero): was "on each interval" with `definedEverywhere`
#guard let o := run "1/(x^2+4)"; o.claim.kind.isShown && o.claim.where_ == .everywhere
#guard FinalClaim.lineDefined (.inv (.add (.zpow .x 2) (.rat 4)))
-- negative control: x² − 4 has real zeros
#guard !FinalClaim.lineDefined (.inv (.add (.zpow .x 2) (.rat (-4))))

-- the one rule for powers, shared by both readers
#guard (match powRead (some 2) with | .int 2 => true | _ => false)
#guard (match powRead (some (1/2)) with | .rat _ => true | _ => false)
#guard (match powRead none with | .expLog => true | _ => false)
-- the read-back reads u^v with a non-literal exponent as exp(v·log u); the routes' reader (no flag) still refuses it
#guard (match parse "x^x" with
  | .ok s => (ToDExpr.ofSrcP "x" none [] true s).any (Risch.Display.Atoms.sameY (.exp (.mul .x (.log .x))) ·) &&
      (ToDExpr.ofSrc "x" s).isNone
  | .error _ => false)
-- x^x: proved exactly as shown, with the sentence "x^x is taken for x > 0."
#guard let o := run "exp(x*log(x))*(1+log(x))"; o.claim.kind.isShown && o.facts.contains "x^x is taken for x > 0."
#guard let o := run "x^n*log(x)"; o.claim.kind.isShown && o.facts.contains "x^n is taken for x > 0."
-- also when only the integrand has the power, whatever the claim (x^n: template 2 today)
#guard (run "x^n").facts.contains "x^n is taken for x > 0."
-- negative control: no power sentence where every exponent is a literal
#guard (run "x^2*log(x)").facts.all fun f => !f.endsWith "is taken for x > 0." || f.contains "^(1/"

-- a route whose theorem is about log u never qualifies for a shown log|u| (analytic, 2026-12-24: the main route's tree
-- is read with log u, `integrateC_hasDerivAt_all`), nor carries its set; the honest pair does
#guard !FinalClaim.routeQualifies .routeProved (some (.log .x)) (some [.log (.abs .x)])
#guard !FinalClaim.routeSetCarries .routeProved (some (.log .x)) (some [.log (.abs .x)]) "log|x|"
#guard FinalClaim.routeQualifies .routeProved (some (.log (.abs .x))) (some [.log (.abs .x)])

end Risch.Tool.TestAdr78FinalClaim
