import Tool.Run

/-!
# No set in a "proved" sentence from unproved code (the lead, 2026-12-24)

The reviewer's finding: `Conditions.realZeros` dropped an irrational real zero within 1/100000 of a rational one, so a
"proved" set could contain a pole (`x² = 2·10⁻¹²` beside `x = 0`). analytic's findings: `Where.inside` compared an
irrational root's approximate midpoint with a logarithm's exact end (`c = 1348776323/1070524477`, about `3·10⁻¹⁹` above
`∛2`), and `formulaGaps` took an irrational zero as excluded when an excluded point lay within 1/10000.

The fix: the real zeros are the rational ones (the library's proved finder) and the roots of what is left after
dividing each rational root out with its multiplicity, located by the library's isolation (`Risch.Sturm.isolate`,
`isolate_spec`); comparisons with exact ends go through the cells (`RealRoots.rootAbove`); and a route's set worded by
the tool's conditions code (`Claim.setUnproved`) never reaches a "proved" sentence: the final claim replaces it by what
a proved test gives (`condLine`), or "where the integrand and the formula shown (the proved form) are both defined".
Negative controls (rule 9): the old tolerance rule on the same inputs, and the fallback pass on a flagged claim.
-/

open Risch Risch.Tool Risch.Printed

namespace Risch.Tool.TestProvedSets

/-- `c₂·x² + c₁·x + c₀ …` from coefficients, lowest first. -/
def poly (cs : List ℚ) : Poly ℚ :=
  ((List.range cs.length).map fun i => CompPoly.CPolynomial.C (cs.getD i 0) * CompPoly.CPolynomial.X ^ i).sum

-- x·(x² − 2·10⁻¹²): 0 and ±√2·10⁻⁶, closer to 0 than the old 1/100000
def p12 : Poly ℚ := poly [0, -2 / 10^12, 0, 1]
#guard (realZeros p12).1 == [0]
#guard (realZeros p12).2.length == 2
#guard match (realZeros p12).2 with | [a, b] => a < 0 && 0 < b | _ => false
-- negative control: the old rule (an irrational root kept only farther than 1/100000 from a rational one) loses both
#guard ((RealRoots.realRoots p12).filter fun r => [(0 : ℚ)].all fun q => |q - r| > 1 / 100000).length == 0
-- closer than any fixed tolerance, and closer than the approximations' 10⁻¹⁵: ±√2·10⁻²⁰
def p40 : Poly ℚ := poly [0, -2 / 10^40, 0, 1]
#guard (realZeros p40).1 == [0] && (realZeros p40).2.length == 2
#guard match (realZeros p40).2 with | [a, b] => a < 0 && 0 < b | _ => false
-- a double rational root divided out with its multiplicity: x²·(x² − 2·10⁻¹²)
def p2 : Poly ℚ := poly [0, 0, -2 / 10^12, 0, 1]
#guard (realZeros p2).1 == [0] && (realZeros p2).2.length == 2
-- honest controls: x² − 2 (two irrational roots), (x − 1)(x² − 2), x² + 1 (none)
#guard (realZeros (poly [-2, 0, 1])).2.length == 2 && (realZeros (poly [-2, 0, 1])).1 == []
#guard (realZeros (poly [2, -2, -1, 1])).1 == [1] && (realZeros (poly [2, -2, -1, 1])).2.length == 2
#guard (realZeros (poly [1, 0, 1])) == ([], [])

-- the counts are the library's isolation: x² + 1 none, x² − 2 two, (x − 1)²(x² + 1) one
#guard RealRoots.countReal (poly [1, 0, 1]) == 0
#guard RealRoots.countReal (poly [-2, 0, 1]) == 2
#guard RealRoots.countReal (poly [1, -2, 2, -2, 1]) == 1
#guard RealRoots.countOpen (poly [-2, 0, 1]) 0 2 == 1 && RealRoots.countOpen (poly [-2, 0, 1]) (-2) 2 == 2

-- four decimals are the root's own: √2 = 1.41421356…
#guard (RealRoots.realRoots (poly [-2, 0, 1])).map RealRoots.approx == ["-1.4142…", "1.4142…"]

-- the exact comparison with an end: x³ − 2 has its root ∛2 just below c (c³ > 2), so the root is not above c, and it is
-- above c − 10⁻¹⁵ (below ∛2)
def c : ℚ := 1348776323 / 1070524477
#guard c ^ 3 > 2 && (c - 1 / 10^15) ^ 3 < 2
#guard match RealRoots.realRootCells (poly [-2, 0, 0, 1]) with
  | [(_, l, u)] => !RealRoots.rootAbove (poly [-2, 0, 0, 1]) l u c &&
      RealRoots.rootAbove (poly [-2, 0, 0, 1]) l u (c - 1 / 10^15)
  | _ => false

-- end to end: analytic's false sentences no longer name a set from the conditions code
def provedSet (s : String) : Bool :=
  let o := run s
  !o.claim.setUnproved && match o.claim.where_ with
    | .intervals _ | .conditions _ => false
    | .clause t => !t.startsWith "for x ≠"
    | _ => true
#guard provedSet "-2*log(1348776323/1070524477-x)/(1348776323/1070524477-x)-3*x^2/(x^3-2)^2"
#guard provedSet "log(1348776323/1070524477-x)+1/(x^3-2)"
#guard provedSet "x^x*(1+log(x))-(4*x^3-2/10^18)/(x^4-2*x/10^18)^2"
#guard provedSet "-(4*x^3-2/10^18)/(x^4-2*x/10^18)^2"
-- the exact names stay where a proved test gives them: every real x for 1/(x² + 1), the theorem's own condition for
-- arcsin (until a proof links it to −1 < x < 1)
#guard (run "1/(x^2+1)").claim.where_ == .everywhere
#guard (run "arcsin(x)").claim.where_ == .definedBoth (some "−1 < x < 1") true

-- **the reviewer's direct attack** (REVIEW-FINAL.md): a route handing over "for every real x" for 1/x² (its formula −1/x
-- correct, its set false) is refused: the final check's own proved tests decide the set
def attack : Outcome :=
  let o := run "1/x^2" (proofPass := false)
  { o with claim := { kind := .routeProved, where_ := .everywhere }, routeTrusted := true,
           routeTree := FinalClaim.readOne "x" [] (DispCheck.prep (o.display.getD "")),
           routeIntegrand := FinalClaim.readOne "x" [] "1/x^2" }
#guard (proofPass attack).claim.where_ != .everywhere
#guard (proofPass attack).claim.kind == .shownProved
-- honest control: the same proposal for 1/(x² + 1) with its own formula keeps "for every real x"
def honest : Outcome :=
  let o := run "1/(x^2+1)" (proofPass := false)
  { o with claim := { kind := .routeProved, where_ := .everywhere }, routeTrusted := true,
           routeTree := FinalClaim.readOne "x" [] (DispCheck.prep (o.display.getD "")),
           routeIntegrand := FinalClaim.readOne "x" [] "1/(x^2+1)" }
#guard (proofPass honest).claim.where_ == .everywhere
-- a route's integrand that is not the one shown (lowered, defined on fewer points): no set from its theorem
-- (analytic's review: |x + 1000| is not (1/2)x² + 1000x's derivative for x < −1000)
#guard (run "sqrt((x+1000)^2^1)").claim.where_ != .integrandDefined
#guard (run "sqrt((x+1000)^2^1)").claim.kind != .shownProved
-- an empty "both defined" set (the proved form has log(c − x) and log(x − c)): only the existence
#guard (run "log(1348776323/1070524477-x)+1/(x^3-2)").claim.kind == .existsOnly
#guard (run "arccos(2*x+1)").claim.where_ == .definedBoth (some "−1 < x < 0") true

-- the fallback pass: a flagged set is replaced (by the proved form's set), an unflagged one is kept
def flaggedClaim : Claims.Claim :=
  { kind := .otherForm, where_ := .intervals ["x > 0"], setUnproved := true,
    quals := ["taking the formula's limit at x = 1, where it is undefined"] }
def flagged : Outcome :=
  let rt := FinalClaim.readOne "x" [] "-1/x"
  let ri := FinalClaim.readOne "x" [] "1/x^2"
  { input := "1/x^2", verdict := "integral", claim := flaggedClaim, routeTree := rt, routeIntegrand := ri }
-- with no proved form to check a point on: only the existence
def noForm : Outcome := { input := "1/x^2", verdict := "integral", claim := flaggedClaim }
#guard (unprovedSetPass noForm).claim.kind == .existsOnly
#guard (unprovedSetPass flagged).claim.where_ == .definedProved
#guard (unprovedSetPass flagged).claim.quals.isEmpty && !(unprovedSetPass flagged).claim.setUnproved
-- negative control: the same claim unflagged is left alone
def unflagged : Outcome := { input := "1/x^2", verdict := "integral", claim := { flaggedClaim with setUnproved := false } }
#guard (unprovedSetPass unflagged).claim.where_ == .intervals ["x > 0"]

end Risch.Tool.TestProvedSets
