import Tool.Routed
import Tool.Claims
import Tool.CurveProved
import Tool.Prod.G0
import Tool.RoundTrip
import Tool.Theorems
import Risch.C7a.AC4
import Risch.C7a.Run
import Risch.Analytic.SepWitProd
import Tool.RealRoots
import Tool.C7aPrint
import Tool.C7aRootSum
import Tool.CbrtDisplay

/-!
# ADR 0065 C7a, milestone B: the tool's front end for one radical (form 3) and typed curves (forms 1–2)

Signed off by the lead, 2026-12-19 (the milestone B proposal, with three conditions). An input that the routes do not
answer goes to `runC7a` (milestone 3, then 4, then class C's run, at every genus since §29.15; since route R's switch the
field-generic `integrateMCcQ`, ADR 0065 §28.58):
- **form 3** through `toXY`, `inpOf3` and `checkSrc3`;
- **forms 1–2** through `rOfXY` and `monicModel`.
The run's answer is read back by the signed transfer theorems (`runC7a_reads`, `runC7a_germ`; `monic_reads`,
`rOfXY_value`).

**What is printed** (condition 1): the verdict sentence of ADR 0065 §29.5 and the germ reading. Where AC-4's
`ac4GapsOf` gives `none`, also "The interval reading is unavailable for this input." Otherwise, since AC-4's P3 merged
(402158d; the lead, 2026-12-19), one line per computed gap (`gapLines3`, `gapLines12`), each under the hypotheses of the
theorem it cites, checked here: P3-3 `real_reading_form3` and P3-3N `notElementary_form3` (form 3, the radicand
positive at the gap's sample), P3-12 `real_reading_form12` (forms 1–2, `integral`: the leading coefficient nonzero on
the gap, a real root at the sample). "y is not real on (a, b)" where there is none (ADR 0068 §17.5, F13).

**The reducible refusal** (condition 2) prints a factorization only after multiplying it back exactly.

Untrusted display code: a printed antiderivative passes `DispCheck` and the round trip before it is shown; otherwise
the answer is "proved, not printed". This file does not import `Tool.Run` (which imports it): it returns an `Out` that
`runCoreD` maps into its `Outcome`.
-/

namespace Risch.Tool.C7a

open Risch Risch.Build Risch.Tool Risch.Route Risch.C7a Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.GCRoute Risch.G0 CompPoly

/-- What C7a gives the tool (mapped into `Outcome` by `runCoreD`). `verdict` is `integral`, `notElementary`,
`unsupported` (proved, not printed) or `refused`. -/
structure Out where
  verdict : String
  display : Option String := none
  /-- The exact text a numeric check of this run accepted (`printChecked`, `printWithSums`, the branch check): the display
  it chose after that check (`Outcome.numChecked`). -/
  numChecked : Option String := none
  /-- ADR 0077 B2: the claim (`Outcome.claim`) and the facts printed after its lines -/
  claim : Claims.Claim := {}
  facts : List String := []
  /-- the formula the theorem is about, when it is not `answer` (a typed curve's formula proved as printed by `checkC`) -/
  theoremForm : Option String := none
  /-- the tree the route's theorem is about, for a `routeProved` claim (`checkC`'s, read back with `y`) -/
  routeTree : Option Risch.Printed.DExpr := none
  answer : Option String := none
  asciiForm : Option String := none
  notes : List String := []
  plainReason : Option String := none
  reason : Option String := none
  main : Option Reading := none
  also : List Reading := []
  holds : String := ""
  /-- Lines shown only under `--details` (the lead, 2026-12-21: the full interval statements, the "for y any root of …"
  sentence, "The interval reading is unavailable"). -/
  detailNotes : List String := []
  /-- Where the display comes from (the lead, 2026-12-21): `proved` (the proved form itself), `rewrite` (a rewrite of
  it, checked numerically), `separate` (a separately found formula, checked numerically); `""` when nothing is shown. -/
  displayFrom : String := ""
deriving Inhabited

/-! ## The readings (names checked by `Test/Adr65C7aTool.lean`) -/

def rC7aReads : Reading :=
  ⟨"realization", "Risch.C7a.runC7a_reads", "Risch/C7a/Reads.lean",
   "the answer reads about the integrand: in every differential field with x′ = 1 where the integrand is defined, an integral answer gives an elementary antiderivative, and a notElementary answer means none exists, new constants allowed", true, ""⟩
def rC7aGerm : Reading :=
  ⟨"germ", "Risch.C7a.runC7a_germ", "Risch/C7a/Run.lean",
   "near each point where the integrand is defined, on an analytic branch of the curve, the answer holds for that branch", true, ""⟩
def rC7aRoot : Reading :=
  ⟨"principal root", "Risch.C7a.toXY_g0_root", "Risch/C7a/AC4.lean",
   "the radical's root in the reading is exp((1/n)·log a), the principal root where the logarithm is the principal one", true, ""⟩
def rC7aMonic : Reading :=
  ⟨"realization (typed curve)", "Risch.C7a.monic_reads", "Risch/C7a/Monic.lean",
   "a realization of F(x, y) = 0 is one of the monic model with Y = a(x)·y, whose integrand is r(x, y)", true, ""⟩
def rC7aValue : Reading :=
  ⟨"pointwise integrand", "Risch.C7a.rOfXY_value", "Risch/C7a/AC4.lean",
   "at every point where F(x, y) = 0, r is defined and the denominator is nonzero, the run's integrand equals r(x, y)", true, ""⟩

def rP3Form3 : Reading :=
  ⟨"interval (form 3)", "Risch.Analytic.AC4.P3.real_reading_form3", "Risch/Analytic/Coverage4c.lean",
   "on each computed interval where the radicand is positive, y is the principal root (real there); the integrand has a real antiderivative F on the interval, and F minus the answer's real form (log|u|, continuous arguments) is constant except where the answer is undefined, where it can change only by a sum of integer multiples of 2π·Im c", true,
   "the radicand is positive at the interval's sample point"⟩
def rP3NE : Reading :=
  ⟨"interval (form 3)", "Risch.Analytic.AC4.P3.notElementary_form3", "Risch/Analytic/Coverage4c.lean",
   "on each computed interval where the radicand is positive, with y the principal root (real there), no function elementary on the interval is an antiderivative of the integrand", true,
   "the radicand is positive at the interval's sample point"⟩
def rP3Form12 : Reading :=
  ⟨"interval (typed curve)", "Risch.Analytic.AC4.P3.real_reading_form12", "Risch/Analytic/Coverage4c.lean",
   "on each computed interval where the curve's leading coefficient does not vanish, through each real root of F at the interval's sample point, a continuous real branch y of F = 0, along which the integrand r(x, y) has a real antiderivative F, and F minus the answer's real form is constant except where the answer is undefined, where it can change only by a sum of integer multiples of 2π·Im c", true,
   "the leading coefficient of F in y is nonzero on the interval, and F(sample, y) = 0 has a real root"⟩

/-! ## The sentences (ADR 0065 §29.5) -/

def intSentence (curve root : String) : String :=
  s!"Proved in Lean, for y any root of {curve}, in particular the principal root {root}: near each point where the " ++
  "integrand and the formula are defined, the formula's derivative is the integrand (--details for the theorem)."
def neSentence (curve root : String) : String :=
  s!"No elementary formula has this derivative, for y any root of {curve}, in particular the principal root {root}: " ++
  "proved in Lean, not a failed search (--details for the theorem)."
def intSentenceF (curve : String) : String :=
  s!"Proved in Lean, for y any root of {curve}: near each point where the integrand and the formula are defined, the " ++
  "formula's derivative is the integrand (--details for the theorem)."
def neSentenceF (curve : String) : String :=
  s!"No elementary formula has this derivative, for y any root of {curve}: proved in Lean, not a failed search " ++
  "(--details for the theorem)."
/-- The text for an `outOfScope` refusal. Since C7a's switch to class C's run (ADR 0065 §29.15; the field-generic
`integrateMCcQ` since route R's switch, §28.58) the run refuses
only inputs outside class C (`runC7a_refused_SC`), at every genus: the tool's inputs have a nonzero denominator and a
valid curve, so the curve is not a single curve over `ℂ`. Before the switch this was a genus refusal. -/
def scopeRefusal : String :=
  "This curve is not a single curve over the complex numbers (its polynomial factors over ℂ, as " ++
  "y² + x² = (y + ix)(y − ix) does), and the library decides integrals on a single curve; give one factor's curve " ++
  "instead."
def otherRefusal : String :=
  "The library's runs for algebraic integrands refused this input."
def notPrinted : String :=
  "An elementary antiderivative is proved (see the reading), but this version cannot print it yet: it needs a sum " ++
  "over the roots of a polynomial, or the printed form did not pass the numeric check and the round trip."
def intervalUnavailable : String := "The interval reading is unavailable for this input."
/-- A `RootOf` input's integral is not printed (its formula would need `y` named): the hint to write it with `where`. -/
def rootOfNotPrinted : String :=
  "An elementary antiderivative is proved (see the reading), but this version prints it only for input written " ++
  "r where F = 0, with y named: try that form."

/-- **The per-run budget** (the lead, 2026-12-19, option (a)): with `probe`, the front end stops just before
`runC7a` and returns this marker; the CLI's child then runs the class runs in a grandchild under the budget. -/
def pending : Out := { verdict := "pending", reason := some "runC7a: pending (run under the budget)" }

/-- A polynomial in `x` (`PQ`) at a rational point. -/
def evalPQ (p : PQ) (t : ℚ) : ℚ := ((List.range (p.natDegree + 1)).map fun j => p.coeff j * t ^ j).sum

/-! ## The per-gap lines (ADR 0068 AC-4 P3; untrusted display around the signed theorems) -/

open Risch.Analytic.AC4 Risch.Sturm in
/-- A gap's end: a rational root exactly, an irrational one to four decimals (`RealRoots.approx`, as the tool's
excluded points). -/
def endText (E : PQ) : Cell → String
  | .pt r => Display.uniMath (if r.den = 1 then toString r.num else s!"{r.num}/{r.den}")
  | .ivl l u =>
    let r := ((RealRoots.realRoots E).find? fun r => l < r && r < u).getD ((l + u) / 2)
    -- a rational root inside an open cell (Sturm isolation does not always land on it): exactly, when one with a small
    -- denominator is a root of `E` in the cell (`E` has one root there, so it is that root)
    let exact := (List.range 12).findSome? fun k =>
      let d : ℚ := (k + 1 : ℕ)
      let q : ℚ := ((r * d + 1 / 2).floor : ℚ) / d
      if l < q && q < u && RealRoots.evalQ E q = 0 then some q else none
    match exact with
    | some q => Display.uniMath (if q.den = 1 then toString q.num else s!"{q.num}/{q.den}")
    | none => Display.uniMath (RealRoots.approx r)

open Risch.Analytic.AC4 in
/-- A gap as text: `(a, b)`, with `−∞` and `∞` for its open ends. -/
def gapText (E : PQ) (g : Gap) : String :=
  s!"({match g.lo with | none => "−∞" | some c => endText E c}, {match g.hi with | none => "∞" | some c => endText E c})"

/-- `true` when every log coefficient `c(ρ)` is real (each block's `μ` has only real roots, or its `c`s are constant
in `z`): then `realJumpLattice` is `0`, and the answer's real form is the antiderivative up to one constant. -/
def realCoeffs (a : AlgAntider2) : Bool :=
  a.blocks.all fun b => RealRoots.countReal b.1 == b.1.natDegree || b.2.all (·.1.natDegree == 0)

/-- **The `integral` line** on a gap (P3-3 or P3-12). `pre`: where and along which `y`. -/
def gapIntSentence (pre : String) (oneConst : Bool) : String :=
  if oneConst then
    s!"{pre}: proved in Lean that the answer, read with real logarithms log|u|, is an antiderivative of the " ++
    "integrand there, up to one constant, away from the points where the answer is undefined."
  else
    s!"{pre}: proved in Lean that the answer, read with real logarithms log|u| and continuous arguments, is an " ++
    "antiderivative of the integrand there, up to a constant that can change only where the answer is undefined, " ++
    "and then only by a sum of integer multiples of 2π·Im c (c the logarithms' coefficients)."

/-- **The `notElementary` line** on a gap (P3-3N). -/
def gapNeSentence (pre : String) : String :=
  s!"{pre}: no function elementary on that interval has the integrand as its derivative there (proved in Lean)."

/-- **No real branch** on a gap (ADR 0068 §17.5: a fact, not a gap in the proof). -/
def notRealSentence (gap : String) : String := s!"y is not real on {gap}."

/-- **Form 3's lines** (P3-3, P3-3N): on a gap where `a` is positive at the sample, the reading; where it is negative,
`y` (the principal root) is not real. `oneConst`: `some b` for `integral` (`b`: `realCoeffs`), `none` for
`notElementary`. -/
def gapLines3 (inp : AlgInput) (p : XYProblem) (root : String) (oneConst : Option Bool) : List String :=
  match Risch.Analytic.AC4.ac4GapsOf inp with
  | none => [intervalUnavailable]
  | some (E, gs) => gs.filterMap fun g =>
    let t := g.sample
    let aq := evalPQ p.a.1.num t / evalPQ p.a.1.den t
    let gt := gapText E g
    if aq > 0 then
      let pre := s!"On {gt}, where y = {root} is real"
      some (match oneConst with | some b => gapIntSentence pre b | none => gapNeSentence pre)
    else if aq < 0 then some (notRealSentence gt)
    else none

/-- The number of distinct real roots of `p` in the open interval `(a, b)` (`0` for a constant): the library's isolation
(`RealRoots.countOpen`, `Risch.Sturm.isolateIcc_spec`). -/
def rootsOpen (p : PQ) (a b : ℚ) : ℕ :=
  if p.natDegree = 0 || b ≤ a then 0 else RealRoots.countOpen p a b

open Risch.Analytic.AC4 Risch.Sturm in
/-- P3-12's `a_F ≠ 0` on the gap, checked. Let `(L, U)` be an open rational interval containing the gap: the end
cells' outer bounds (a point cell's point), or past `a_F`'s root bound for an open end. `E` has exactly one root in
each end cell, and it is not in the gap; so when every root of `a_F` in `(L, U)` is a root of `γ = gcd(a_F, E)` in an
end cell (the counts agree), `a_F` has no root in the gap. Otherwise `false` (no line is claimed). -/
def lcNonzeroOn (aF E : PQ) (g : Gap) : Bool :=
  if aF.natDegree = 0 then aF.coeff 0 != 0 else
  let B := RealRoots.rootBound aF + 1
  let U := match g.hi with | none => B | some (.pt r) => r | some (.ivl _ u) => u
  let L := match g.lo with | none => min (-B) (U - 1) | some (.pt r) => r | some (.ivl l _) => l
  if U ≤ L then false else
  let γ := (CompPoly.CPolynomial.normXgcd aF E).1
  let inCell : Option Cell → ℕ
    | some (.ivl l u) => rootsOpen γ l u
    | _ => 0
  rootsOpen aF L U == inCell g.lo + inCell g.hi

/-- `F(t, ·)`, a polynomial in `y`. -/
def fibreAt (F : List PQ) (t : ℚ) : PQ :=
  ((List.range F.length).map fun i => CompPoly.CPolynomial.C (evalPQ (F.getD i 0) t) * CompPoly.CPolynomial.X ^ i).sum

/-- **Forms 1–2's lines** (P3-12, `integral`): on a gap where `a_F ≠ 0`, the number of real branches through the
sample (Sturm), and the reading along each; none: `y` is not real there. -/
def gapLines12 (inp : AlgInput) (F : List PQ) (aF : PQ) (curve : String) (oneConst : Bool) : List String :=
  match Risch.Analytic.AC4.ac4GapsOf inp with
  | none => [intervalUnavailable]
  | some (E, gs) => gs.map fun g =>
    let gt := gapText E g
    if !lcNonzeroOn aF E g then
      s!"On {gt}: no interval reading (the leading coefficient of {curve} in y vanishes there)."
    else
      let k := RealRoots.countReal (fibreAt F g.sample)
      if k = 0 then notRealSentence gt
      else
        let pre := if k = 1 then s!"On {gt}, along the real branch y of {curve}"
          else s!"On {gt}, along each of the {k} real branches y of {curve}"
        gapIntSentence pre oneConst

/-! ## The short notes (the lead, 2026-12-21)

The normal output states each fact once: what is proved and where (intervals with the same statement merged), that the
constant may differ on each interval, and that the shown form was checked numerically. The full statements above
(`gapLines3`, `gapLines12`, the sentences with "for y any root of …") are kept under `--details`. No claim is stronger:
each short sentence is implied by the full lines it replaces. -/

/-- `A`, `A and B`, `A, B and C`. -/
def andList (xs : List String) : String :=
  match xs.reverse with
  | [] => ""
  | [a] => a
  | z :: ys => ", ".intercalate ys.reverse ++ " and " ++ z

/-- The proved interval statement, short: `where` names the intervals (and the branches, for a typed curve). Implied by
`gapIntSentence` on each of them (the lattice statement, `2π·Im c`, stays under `--details`). -/
def intShort (where_ : String) (oneConst : Bool) (hasLogs : Bool := true) : String :=
  -- with no logarithm in the proved form, "read with real logarithms" says nothing (the lead, 2026-12-21)
  if !hasLogs then
    s!"Proved in Lean: {where_}, the proved form is an antiderivative of the integrand wherever it is defined (C " ++
    "may differ on each interval)."
  else
  s!"Proved in Lean: {where_}, the proved form, read with real logarithms log|u|" ++
  (if oneConst then "" else " and continuous arguments") ++
  ", is an antiderivative of the integrand away from the points where it is undefined (C may differ on each " ++
  (if oneConst then "interval)." else "interval and across those points).")

/-- The proved statement near each point, short (no interval statement available, or none on a real interval). -/
def germShort (roots : String := "the root") : String :=
  s!"Proved in Lean near each point where both sides are defined, for any choice of {roots} (C may differ on each " ++
  "interval)."

/-- The not-elementary statement, short (the lead, 2026-12-21): the headline already says no elementary formula
exists; this says it is proved and, where the interval statements are computed, that it holds on each interval
separately (P3-3N: no function elementary on that interval has the integrand as its derivative). The interval part is
dropped when it is the whole line `(−∞, ∞)`. -/
def neShort (intervals : List String) : String :=
  if intervals.isEmpty || intervals == ["(−∞, ∞)"] then
    "Proved in Lean, not a failed search (--details for the theorem)."
  else s!"Proved in Lean, not a failed search, including on {andList intervals} separately (--details for the " ++
    "theorem)."

/-- Form 3's gaps, split: where the root is real (positive radicand at the sample) and where it is not. `none`: no
computed gaps. -/
def gaps3 (inp : AlgInput) (p : XYProblem) : Option (List String × List String) := do
  let (E, gs) ← Risch.Analytic.AC4.ac4GapsOf inp
  let sgn (g : Risch.Analytic.AC4.Gap) : ℚ := evalPQ p.a.1.num g.sample / evalPQ p.a.1.den g.sample
  pure ((gs.filter (sgn · > 0)).map (gapText E), (gs.filter (sgn · < 0)).map (gapText E))

/-- A gap as an inequality in the variable (ADR 0077 B2: "x < −0.6789…", "−1 < x < 1", "x > 4.1483…"). -/
def gapIneq (E : PQ) (v : String) (g : Risch.Analytic.AC4.Gap) : String :=
  match g.lo, g.hi with
  | none, none => s!"every real {v}"
  | none, some c => s!"{v} < {endText E c}"
  | some c, none => s!"{v} > {endText E c}"
  | some a, some b => s!"{endText E a} < {v} < {endText E b}"

/-- The gaps where the radicand is positive and where it is negative, as inequalities. -/
def gapsIneq3 (inp : AlgInput) (p : XYProblem) (v : String) : Option (List String × List String) := do
  let (E, gs) ← Risch.Analytic.AC4.ac4GapsOf inp
  let sgn (g : Risch.Analytic.AC4.Gap) : ℚ := evalPQ p.a.1.num g.sample / evalPQ p.a.1.den g.sample
  pure ((gs.filter (sgn · > 0)).map (gapIneq E v), (gs.filter (sgn · < 0)).map (gapIneq E v))

/-- **ADR 0077 B2: form 3's claim** (template 2): on each gap where the radicand is positive, as inequalities
(P3-3's per-gap reading), the conditions kept: away from the points where that form is undefined, with its logarithms
read as log|u| only when it has logarithms; with no gaps computed, near each point where both sides are defined, for any
choice of the root (the germ reading). -/
def claim3 (inp : AlgInput) (p : XYProblem) (v : String) (oneConst : Bool) (hasLogs : Bool) : Claims.Claim :=
  match gapsIneq3 inp p v with
  | some (R@(_ :: _), _) =>
    { kind := .otherForm, where_ := .clause ("on " ++ andList R), perInterval := true,
      -- the gaps are the proved ones (AC-4's cells); an irrational end is printed to four decimals, and the sentence says
      -- so (the lead, 2026-12-24)
      quals := (if R.any (fun r => r.contains '…') then ["the ends given to four decimal places"] else []) ++
        (if hasLogs then ["reading its logarithms as log|u|" ++ (if oneConst then "" else " with continuous arguments")]
          else []) ++ ["away from the points where that form is undefined"] ++
        (if oneConst then [] else ["and across those points"]),
      formMayBeUndefined := true }
  | _ => { kind := .otherForm, where_ := .clause "near each point where both sides are defined", perInterval := true,
           quals := ["for any choice of the root"] }

/-- A typed curve's claim when `checkC` does not prove the formula as printed: what its germ theorem gives (near each
point where both sides are defined, for any root `y` of the curve), not "along each real branch" (that needs D-YS;
the lead, 2026-12-23). -/
def claimTypedGerm (curve : String) : Claims.Claim :=
  { kind := .otherForm, where_ := .clause "near each point where both sides are defined", perInterval := true,
    quals := [s!"for any root y of {curve}"] }

/-- Form 3's short integral notes: the main sentence, and the not-real line. -/
def short3 (inp : AlgInput) (p : XYProblem) (root : String) (oneConst : Bool) (hasLogs : Bool := true) :
    String × List String :=
  match gaps3 inp p with
  | none => (germShort, [])
  | some (R, N) =>
    ((if R.isEmpty then germShort else intShort s!"on {andList R}" oneConst hasLogs),
     if N.isEmpty then [] else [s!"{root} is not real on {andList N}."])

/-- Forms 1–2's gaps, split: with a reading (real branches), with no real branch, with no reading (the leading
coefficient vanishes). `none`: no computed gaps. -/
def gaps12 (inp : AlgInput) (F : List PQ) (aF : PQ) : Option (List String × List String × List String) := do
  let (E, gs) ← Risch.Analytic.AC4.ac4GapsOf inp
  let lc := gs.filter (!lcNonzeroOn aF E ·)
  let ok := gs.filter (lcNonzeroOn aF E ·)
  let real := ok.filter fun g => RealRoots.countReal (fibreAt F g.sample) > 0
  let none_ := ok.filter fun g => RealRoots.countReal (fibreAt F g.sample) = 0
  pure (real.map (gapText E), none_.map (gapText E), lc.map (gapText E))

/-- Forms 1–2's short integral notes. -/
def short12 (inp : AlgInput) (F : List PQ) (aF : PQ) (curve : String) (oneConst : Bool) (hasLogs : Bool := true) :
    String × List String :=
  match gaps12 inp F aF with
  | none => (germShort "the branch y of the curve", [])
  | some (R, N, L) =>
    ((if R.isEmpty then germShort "the branch y of the curve" else
        intShort s!"on {andList R}, along each real branch y of {curve}" oneConst hasLogs),
     (if N.isEmpty then [] else [s!"{curve} has no real branch on {andList N}."]) ++
     (if L.isEmpty then [] else
       [s!"No interval reading on {andList L} (the leading coefficient of {curve} in y vanishes there)."]))

/-! ## Rational roots -/

/-- The `d`-th root of a natural number, if it is one. -/
def natRoot? (m d : ℕ) : Option ℕ := Id.run do
  if m = 0 then return some 0
  let r0 := (Float.ofNat m ^ (1 / Float.ofNat d)).round.toUInt64.toNat
  for r in [r0 - 1, r0, r0 + 1] do
    if r ^ d = m then return some r
  return none

/-- The `d`-th root of a rational, if it is one. -/
def ratRoot? (q : ℚ) (d : ℕ) : Option ℚ := do
  let s : ℤ := if q < 0 then (if d % 2 = 1 then -1 else 0) else 1
  if s = 0 then none
  let n ← natRoot? q.num.natAbs d
  let m ← natRoot? q.den d
  pure ((s * n : ℤ) / (m : ℚ))

/-! ## Printing an answer back in `x` -/

/-- A polynomial in `z` at a rational `z = ρ`. -/
def cvalQ (ρ : ℚ) (c : PQ) : ℚ := ((List.range (c.natDegree + 1)).map fun j => c.coeff j * ρ ^ j).sum

/-- A polynomial in `x` with coefficients in `ℚ[z]`, at `z = ρ`, as a level-0 element. -/
def kxQ (ρ : ℚ) (p : List PQ) : Lvl 0 :=
  Frac.ofP (((List.range p.length).map fun j => CPolynomial.C (cvalQ ρ (p.getD j 0)) * CPolynomial.X ^ j).sum)

/-- An `AElt` at `z = ρ`, with the curve's `y` written as the expression `yE` (`w = Q·y` for form 3). -/
def aeltE (ρ : ℚ) (e : AElt) (yE : Expr) : Expr :=
  let den := kxQ ρ e.den
  sumE (e.num.zipIdx.filterMap fun (ci, i) =>
    match exprCoef (toExpr 0 #[] (kxQ ρ ci / den)) with
    | some (neg, a) => some (neg, if i = 0 then a else .mul a (if i = 1 then yE else .zpow yE i))
    | none => none)

/-- `c(z)` reduced modulo a monic quadratic `μ = z² + b·z + c₀`: `(r₀, r₁)` with `c ≡ r₀ + r₁·z`. -/
def redQuad (b c0 : ℚ) (p : PQ) : ℚ × ℚ := Id.run do
  let mut cs : Array ℚ := ((List.range (p.natDegree + 1)).map p.coeff).toArray
  for k' in [0:cs.size] do
    let k := cs.size - 1 - k'
    if k ≥ 2 then
      let a := cs[k]!
      cs := cs.set! k 0
      cs := cs.set! (k - 1) (cs[k - 1]! - a * b)
      cs := cs.set! (k - 2) (cs[k - 2]! - a * c0)
  return (cs.getD 0 0, cs.getD 1 0)

/-- `Σ_i (Σ_j cᵢⱼ·xʲ)·yⁱ` as an expression (`yE` the curve's `y` in `x`). -/
def polyXY (rows : List (List ℚ)) (yE : Expr) : Expr :=
  sumE (rows.zipIdx.filterMap fun (r, i) =>
    let c : Lvl 0 := Frac.ofP ((List.range r.length).map fun j => CPolynomial.C (r.getD j 0) * CPolynomial.X ^ j).sum
    match exprCoef (toExpr 0 #[] c) with
    | some (neg, a) => some (neg, if i = 0 then a else .mul a (if i = 1 then yE else .zpow yE i))
    | none => none)

/-- An `AElt`'s numerator and denominator reduced modulo `μ` (quadratic): `(N₀, N₁, D₀, D₁)` with `N ≡ N₀ + N₁·z`. -/
def splitAElt (b c0 : ℚ) (e : AElt) (yE : Expr) : Expr × Expr × Expr × Expr :=
  let part (k : ℕ) (rows : List (List PQ)) : List (List ℚ) :=
    rows.map fun r => r.map fun c => let (r0, r1) := redQuad b c0 c; if k = 0 then r0 else r1
  (polyXY (part 0 e.num) yE, polyXY (part 1 e.num) yE, polyXY (part 0 [e.den]) yE, polyXY (part 1 [e.den]) yE)

/-- `√q` as an expression (`q > 0` rational): `.rat` when `q` is a square, else `(k/b)·√m` with `m` squarefree
(`q = a/b`, `a·b = k²·m`). -/
def sqrtQ (q : ℚ) : Expr :=
  match ratRoot? q 2 with
  | some r => .rat r
  | none =>
    let (k, m) := RootSums.sqfDecomp (q.num.natAbs * q.den)
    .mul (.rat ((k : ℚ) / q.den)) (Routed.rootE 2 (.rat m))

/-- `q·e`, with rational factors folded (`q·(k·r) = (q·k)·r`, `q·(−e) = (−q)·e`): display only (§29.16). -/
def smulE (q : ℚ) : Expr → Expr
  | .rat k => .rat (q * k)
  | .neg e => smulE (-q) e
  | .mul (.rat k) e => smulE (q * k) e
  | e => if q = 1 then e else .mul (.rat q) e

/-- Constants folded bottom-up (`a·b` for rationals, `1·e`, `e + 0`, signs moved onto rational factors): display only;
the printed form is still checked numerically (§29.16). -/
partial def tidy : Expr → Expr
  | .add a b =>
    match tidy a, tidy b with
    | .rat 0, e => e
    | e, .rat 0 => e
    | .rat p, .rat q => .rat (p + q)
    -- a negative addend printed as a subtraction
    | e, .rat q => if q < 0 then .add e (.neg (.rat (-q))) else .add e (.rat q)
    | e, .mul (.rat q) f => if q < 0 then .add e (.neg (if q = -1 then f else .mul (.rat (-q)) f)) else .add e (.mul (.rat q) f)
    | e, f => .add e f
  | .mul a b =>
    match tidy a, tidy b with
    | .rat p, .rat q => .rat (p * q)
    | .rat 1, e => e
    | e, .rat 1 => e
    | .rat p, .neg e => tidy (.mul (.rat (-p)) e)
    | .neg e, .rat p => tidy (.mul (.rat (-p)) e)
    | .rat p, .mul (.rat q) e => tidy (.mul (.rat (p * q)) e)
    | e, .rat p => if p = 0 then .rat 0 else .mul (.rat p) e
    | .rat 0, _ => .rat 0
    | e, f => .mul e f
  | .neg a =>
    match tidy a with
    | .rat q => .rat (-q)
    | .neg e => e
    | .mul (.rat q) e => .mul (.rat (-q)) e
    | e => .neg e
  | .zpow a k => match tidy a with | .rat q => .rat (q ^ k) | e => .zpow e k
  | .inv a => match tidy a with | .rat q => .rat q⁻¹ | e => .inv e
  | .log a => .log (tidy a)
  | .exp a => .exp (tidy a)
  | e => e

/-- `tidy` throughout an `InT`. -/
def tidyInT (it : Routed.InT) : Routed.InT :=
  { terms := it.terms.map fun (n, e) => (n, tidy e), logArgs := it.logArgs.map tidy,
    atans := it.atans.map fun a => { a with coef := a.coef.map tidy, arg := tidy a.arg } }

/-- The answer as an `InT`: `v` at `z = 0`, and each block over the roots of `μ`:
- `μ` linear: `c(ρ)·log u(ρ)` with `ρ` rational;
- `μ` quadratic with complex roots `p ± i·s`: the pair in real form, `Re c·log|N|² − 2·Im c·arctan(Im N/Re N)` for the
  numerator `N` of `u`, minus the same for its denominator;
- `μ` quadratic with real roots `p ± s`: the two logs, with `√` in the coefficients.
`none` for `μ` of degree 3 or more (a sum over roots), unless `skipHigh`: then those blocks are left out
(`printWithSums` prints them, ADR 0065 §29.17). -/
def answerInT (a : AlgAntider2) (yE : Expr) (skipHigh : Bool := false) : Option Routed.InT := do
  let v := aeltE 0 a.v yE
  let mut terms : List (Bool × Expr) := if v = .rat 0 then [] else [(false, v)]
  let mut logArgs : List Expr := []
  let mut atans : List RootSums.Atan := []
  for (μ, cus) in a.blocks do
    if μ.natDegree = 1 then
      let ρ := -(μ.coeff 0) / μ.coeff 1
      for (c, u) in cus do
        let cq := cvalQ ρ c
        if cq ≠ 0 then
          let uE := aeltE ρ u yE
          terms := terms ++ [(decide (cq < 0), .mul (.rat |cq|) (.log uE))]
          logArgs := logArgs ++ [uE]
    else if μ.natDegree = 2 then
      let lc := μ.coeff 2
      let b := μ.coeff 1 / lc
      let c0 := μ.coeff 0 / lc
      let p := -b / 2
      let disc := b * b - 4 * c0
      for (c, u) in cus do
        let (cr0, cr1) := redQuad b c0 c
        let (N0, N1, D0, D1) := splitAElt b c0 u yE
        if disc < 0 then
          let t := -disc / 4          -- s², s = √t
          let sE := sqrtQ t
          let reC := cr0 + cr1 * p
          for (sg, X0, X1) in [(false, N0, N1), (true, D0, D1)] do
            let A : Expr := if p = 0 || X1 = .rat 0 then X0 else
              .add X0 (match X1 with | .rat q => .rat (p * q) | _ => .mul (.rat p) X1)
            if X1 = .rat 0 then
              -- `N(ρ) = A` real: `2·Re c·log|A|`, no arctangent
              if reC ≠ 0 && A ≠ .rat 0 && A ≠ .rat 1 then
                terms := terms ++ [(decide (reC < 0) != sg, .mul (.rat (2 * |reC|)) (.log A))]
                logArgs := logArgs ++ [A]
            else
              let B : Expr := .mul X1 sE
              let norm : Expr := .add (.zpow A 2) (.mul (.rat t) (.zpow X1 2))
              if reC ≠ 0 then
                terms := terms ++ [(decide (reC < 0) != sg, .mul (.rat |reC|) (.log norm))]
                logArgs := logArgs ++ [norm]
              if cr1 ≠ 0 then
                -- `arg N = 2·arctan(B/(|N| + A))`, continuous off the negative real axis
                let coefE : Expr := match sE with
                  | .mul (.rat r) rest => .mul (.rat (4 * |cr1| * r)) rest
                  | .rat r => .rat (4 * |cr1| * r)
                  | e => .mul (.rat (4 * |cr1|)) e
                atans := atans ++ [{ neg := decide (cr1 > 0) != sg, coef := some coefE,
                                      arg := .mul B (.inv (.add (Routed.rootE 2 norm) A)) }]
        else
          let sE := sqrtQ (disc / 4)
          -- zero parts left out (§29.16): `0·…` terms, `+ 0`, and `log 1`
          let lin (a : Expr) (b : Expr) (r : Expr) : Expr :=
            let br : Expr := match b with | .rat q => smulE q r | _ => .mul b r
            if b = .rat 0 then a else if a = .rat 0 then br else .add a br
          if cr0 ≠ 0 || cr1 ≠ 0 then
            -- a part that does not depend on the root (`N₁ = 0` or `D₁ = 0`) gets one term, its coefficient the
            -- trace `c(r₁) + c(r₂) = 2·c₀ + 2p·c₁`
            let tr := 2 * cr0 + 2 * p * cr1
            for (sg, X0, X1) in [(false, N0, N1), (true, D0, D1)] do
              if X1 = .rat 0 && X0 ≠ .rat 1 && X0 ≠ .rat 0 && tr ≠ 0 then
                terms := terms ++ [(decide (tr < 0) != sg, .mul (.rat |tr|) (.log X0))]
                logArgs := logArgs ++ [X0]
            for r in (if p = 0 then [sE, Expr.neg sE] else [Expr.add (.rat p) sE, Expr.add (.rat p) (.neg sE)]) do
              let cE : Expr := lin (.rat cr0) (.rat cr1) r
              for (sg, X0, X1) in [(false, N0, N1), (true, D0, D1)] do
                if X1 ≠ .rat 0 then
                  let XE := lin X0 X1 r
                  terms := terms ++ [(sg, .mul cE (.log XE))]
                  logArgs := logArgs ++ [XE]
    else if !skipHigh then none
  pure { terms := terms, logArgs := logArgs, atans := atans }

/-- The printed answer, checked: the display passes `DispCheck` against the input and the round trip. -/
def printChecked (a : AlgAntider2) (yE : Expr) (src : Src) (v : String) : Option (String × String × String) := do
  let it ← answerInT a yE
  let (shown, exact, ascii) := Routed.render it .x v
  let pts : List Float := SelfCheck.candidates ++ [-0.93, -0.71, -0.42, -0.17, 0.08, 0.21, 0.46, 0.58, 0.69, 0.94, 1.12,
    1.73, -1.07, -1.21, -1.36, -1.53, -1.84, 1.07, 1.21, 1.36, 1.53, 1.84]
  let ok (t : String) : Bool := DispCheck.check t src v pts && RoundTrip.displayOk t exact v pts && RoundTrip.unicodeOk t
  -- an input with `∛`: the answer rewritten with `∛` first (§28.18), else as printed
  match CbrtDisplay.rewriteAnswer shown src v with
  | some t => if ok t then pure (t, exact, ascii) else if ok shown then pure (shown, exact, ascii) else none
  | none => if ok shown then pure (shown, exact, ascii) else none

/-- The line on an answer whose printed formula passed `DispCheck` against the input (`printChecked`, or a `∛` rewrite
checked by `CbrtDisplay.rewriteAnswer`), and only there (the lead, 2026-12-21). -/
def dispChecked : String :=
  "The formula is shown in a simplified form, which was checked numerically (--details for the proved form)."

/-- The same for an answer printed with sums over roots (checked by `C7aRootSum.check`, not `DispCheck`). -/
def sumsChecked : String :=
  "The formula is shown in a simplified form with sums over roots, which was checked numerically (--details for " ++
  "the proved form)."

/-- The same for a typed curve's answer (checked along each real branch, `C7aPrint.branchCheck` or
`C7aRootSum.checkXY`). -/
def branchChecked : String :=
  "The formula is shown in a simplified form, which was checked numerically along each real branch (--details for " ++
  "the proved form)."

/-- The line under a printed sum over the roots of `P` (degree `d`, `r` real roots). -/
def sumLine (d r : ℕ) (P : String) : String :=
  let howMany := if r = d then s!"all {d} real" else if r = 0 then s!"all {d} complex, in conjugate pairs"
    else s!"{r} real and {d - r} complex, in conjugate pairs"
  s!"Σ runs over the {d} roots α of {Display.uniMath P} = 0 ({howMany}); together the terms are real."

/-- **Step 2 (ADR 0065 §29.17): an answer with sums over roots.** The blocks with `μ` of degree 3 or more printed as
`Σ_{P(α) = 0} (C(α))*log(U(α))` (`C7aRootSum.sumText`) after the explicit part (`answerInT` with `skipHigh`). The
display passes `C7aRootSum.check` (the printed text read back, the sums over the complex roots of `P`) in both forms,
and the explicit part passes the round trip. `none` when no block needs a sum. -/
def printWithSums (a : AlgAntider2) (yE : Expr) (src : Src) (v : String) :
    Option (String × String × String × List (ℕ × ℕ × String)) := do
  let high := a.blocks.filter fun b => b.1.natDegree ≥ 3
  if high.isEmpty then none
  let it ← answerInT a yE (skipHigh := true)
  let (s0, e0, _) := Routed.render it .x v
  -- a term whose coefficient is `0` modulo `μ` contributes nothing (§29.17: no `(0)*log(…)`)
  let sums := high.flatMap fun (μ, cus) => cus.filterMap fun (c, u) =>
    if C7aRootSum.modMu μ c = 0 then none else some (C7aRootSum.sumText μ c u.num u.den yE v)
  if sums.isEmpty then none
  let join (base : String) (xs : List String) : String :=
    " + ".intercalate ((if base = "0" then [] else [base]) ++ xs)
  let shown := join s0 (sums.map (·.1))
  let exact := join e0 (sums.map (·.2))
  let pts : List Float := SelfCheck.candidates ++ [-0.93, -0.71, -0.42, -0.17, 0.08, 0.21, 0.46, 0.58, 0.69, 0.94, 1.12,
    1.73, -1.07, -1.21, -1.36, -1.53, -1.84, 1.07, 1.21, 1.36, 1.53, 1.84]
  if !(C7aRootSum.check shown src v pts && C7aRootSum.check exact src v pts) then none
  if s0 ≠ "0" && !(RoundTrip.displayOk s0 e0 v pts && RoundTrip.unicodeOk s0) then none
  let info := high.map fun (μ, _) =>
    (μ.natDegree, RealRoots.countReal μ, polyText ratCoef "α" (intPoly μ) v)
  pure (shown, exact, exact, info)

/-! ## The reducible refusal (condition 2: the factorization is multiplied back exactly) -/

/-- `p = b^d` in `ℚ[x]`, from `p`'s factorization over `ℚ`: every multiplicity divisible by `d` and the leading
coefficient a `d`-th power. -/
def polyRoot? (p : PQ) (d : ℕ) : Option PQ := do
  let fs := Risch.AlgC.factorQ p
  if fs.any (fun (_, m) => m % d ≠ 0) then none
  let monic := fs.foldl (fun acc (f, m) => acc * (f * CPolynomial.C (f.leadingCoeff)⁻¹) ^ (m / d)) 1
  let c ← ratRoot? p.leadingCoeff d
  pure (CPolynomial.C c * monic)

/-- **A factorization of `yⁿ − a`** (`a = P/Q`, `n = d·k`, `a = b^d`): `(y^k − b)·Σ_{j<d} y^{k(d−1−j)}·b^j`, returned as
the two factors (lists over `ℚ(x)` in `y`) only when their product is `yⁿ − a` exactly. -/
def factorRad? (n : ℕ) (a : Lvl 0) : Option (ℕ × ℕ × Lvl 0 × WP × WP) := do
  let P := a.1.num
  let Q := a.1.den
  let d ← (Nat.primeFactorsList n).eraseDups.find? fun d => (polyRoot? P d).isSome && (polyRoot? Q d).isSome
  let bP ← polyRoot? P d
  let bQ ← polyRoot? Q d
  let b : Lvl 0 := Frac.ofP bP / Frac.ofP bQ
  let k := n / d
  let f1 : WP := (List.range (k + 1)).map fun i => if i = 0 then -b else if i = k then 1 else 0
  let f2 : WP := (List.range (k * (d - 1) + 1)).map fun i =>
    if i % k = 0 then b ^ (d - 1 - i / k) else 0
  let target : WP := (List.range (n + 1)).map fun i => if i = 0 then -a else if i = n then 1 else 0
  let prod := wMul f1 f2
  if (List.range (max prod.length target.length)).all fun i => wGet prod i == wGet target i then
    pure (d, k, b, f1, f2)
  else none

/-- A polynomial in `y` over `ℚ(x)`, printed (`y` the curve's variable name). -/
def wpText (u : WP) (v : String) : String :=
  let terms : List String := (u.zipIdx.filterMap fun (c, i) =>
    if c = 0 then none else
    let cT := Display.uniMath (printFamiliar (toExpr 0 #[] c) v)
    let yT := if i = 0 then "" else if i = 1 then "y" else Display.uniMath s!"y^{i}"
    some (if i = 0 then cT else if c = 1 then yT else s!"({cT})·{yT}")).reverse
  match terms with
  | [] => "0"
  | t :: ts => ts.foldl (fun acc u => if u.startsWith "−" then acc ++ " − " ++ (u.drop 1).toString else acc ++ " + " ++ u) t

/-- The reducible refusal's sentence, with its checked factorization. -/
def reducibleText (n : ℕ) (a : Lvl 0) (v : String) : Option String := do
  let (d, k, b, f1, f2) ← factorRad? n a
  let aT := Display.uniMath (printFamiliar (toExpr 0 #[] a) v)
  let bT := Display.uniMath (printFamiliar (toExpr 0 #[] b) v)
  let curve := s!"{Display.uniMath s!"y^{n}"} = {aT}"
  if d = 2 && k = 1 then
    pure s!"{curve} factors (y = ±{bT}), so it is not a single curve; simplify the radical first."
  else
    pure s!"{curve} factors, {Display.uniMath s!"y^{n}"} − ({aT}) = ({wpText f1 v})·({wpText f2 v}), so it is not a single curve; simplify the radical first."

/-! ## Form 3 -/

/-- **Form 3: one radical.** `none` when C7a does not apply (no `g0` problem, or the source check fails). -/
def form3? (src : Src) (e : Expr) (v : String) (probe : Bool := false) : Option Out := do
  let p ← toXY e
  if p.kind != .g0 || p.n < 2 then none
  let inp ← inpOf3 p
  if !checkSrc3 p inp then none
  let aE := toExpr 0 #[] p.a
  -- a `∛u` input: the run's radicand is `u²`; name it with the user's `∛(u)` (the lead, 2026-12-21: never the
  -- internal curve), only when `a = u²` holds exactly, as an identity of rational functions (`a = P/Q`, `u = U/V`:
  -- `P·V² = U²·Q`)
  let cbrtU : Option String := match (CbrtDisplay.cbrtArgs src).map srcText |>.eraseDups with
    | [uS] => do
      let uSrc ← (parseRaw uS).toOption
      let uE ← (lowerIn v uSrc).toOption
      let (un, ud) ← ratFn uE.expr
      if p.n == 3 && ud != 0 && decide (p.a.1.num * (ud * ud) = (un * un) * p.a.1.den) then
        some (Display.uniMath uS) else none
    | _ => none
  let curve := match cbrtU with
    | some u => s!"y³ = ({u})²"
    | none => s!"{Display.uniMath s!"y^{p.n}"} = {Display.uniMath (printFamiliar aE v)}"
  let root := match cbrtU with
    | some u => s!"∛({u})²"
    | none => Display.uniMath (printFamiliar (Routed.rootE p.n aE) v)
  -- the run's `y` is `w = Q·y`
  let wE : Expr := .mul (toExpr 0 #[] (Frac.ofP p.a.1.den)) (Routed.rootE p.n aE)
  if probe then return pending
  match runC7a inp with
  | .integral a =>
    -- the short notes (the lead, 2026-12-21); the full statements under --details
    let (mainS, extra) := short3 inp p root (realCoeffs a) (!a.blocks.isEmpty)
    let full := [intSentence curve root] ++ gapLines3 inp p root (some (realCoeffs a))
    -- ADR 0077 B2: the claim, and the not-real line only where no interval is listed
    let cl := claim3 inp p v (realCoeffs a) (!a.blocks.isEmpty)
    let fx : List String := match cl.where_ with | .clause t => if t.startsWith "on " then [] else extra | _ => extra
    let clShown (shown : String) : Claims.Claim :=
      let qs := cl.quals.filter fun q => !(q.startsWith "reading its logarithms") || (shown.splitOn "log").length > 1
      { cl with numChecked := true, quals := qs }
    let clSums (info : List (ℕ × ℕ × String)) : Claims.Claim :=
      let note := " ".intercalate (info.map (fun (d, r, P) => sumLine d r P))
      { cl with numChecked := true, sumNote := some note }
    match printChecked a wE src v with
    | some (shown, exact, ascii) =>
      some { verdict := "integral", display := some shown, numChecked := some shown, answer := some exact, asciiForm := some ascii,
             holds := mainS, notes := extra ++ [dispChecked], detailNotes := full, displayFrom := "rewrite",
             -- "reading its logarithms as log|u|" only when the formula shown has logarithms (the lead, example 16)
             claim := clShown shown,
             facts := fx,
             main := some rC7aGerm, also := [rC7aReads, rC7aRoot, rP3Form3] }
    | none =>
    match printWithSums a wE src v with
    | some (shown, exact, ascii, info) =>
      some { verdict := "integral", display := some shown, numChecked := some shown, answer := some exact, asciiForm := some ascii,
             holds := mainS, notes := extra ++ info.map (fun (d, r, P) => sumLine d r P) ++ [sumsChecked],
             claim := clSums info, facts := fx,
             detailNotes := full, displayFrom := "rewrite", main := some rC7aGerm, also := [rC7aReads, rC7aRoot, rP3Form3] }
    | none =>
      some { verdict := "unsupported", plainReason := some notPrinted,
             reason := some "runC7a: integral, not printed (a root sum, or no printed form passed DispCheck and the round trip)",
             -- ADR 0077 B2: a sum over roots that cannot be printed yet (case 3), else a formula that failed a check
             -- (case 4: DispCheck or the round trip); the existence with form 3's own set
             claim := { kind := (if !a.blocks.isEmpty then .notPrinted else .checkFailed "numerical or reading back"),
                        where_ := cl.where_, quals := cl.quals.filter (· != "away from the points where that form is undefined"),
                        perInterval := cl.perInterval },
             facts := fx,
             holds := mainS, notes := mainS :: extra, main := some rC7aGerm, also := [rC7aReads, rC7aRoot, rP3Form3],
             -- the run's own proved answer, for --details (a display found otherwise says it is a different form)
             detailNotes := ((answerInT a wE).map fun it =>
               s!"the run's proved answer (not printed): {(Routed.render it .x v).2.1}").toList ++ full }
  | .notElementary =>
    let (R, N) := (gaps3 inp p).getD ([], [])
    let (Ri, _) := (gapsIneq3 inp p v).getD ([], [])
    some { verdict := "notElementary",
           -- ADR 0077 B2: template 4, each interval where the integrand is real covered separately
           -- (`notElementary_form3`, per gap where the radicand is positive); the not-real line only when none is listed
           claim := { kind := .notElem, realOn := Ri },
           facts := if Ri.isEmpty && !N.isEmpty then [s!"{root} is not real on {andList N}."] else [],
           notes := [neShort R] ++ (if N.isEmpty then [] else [s!"{root} is not real on {andList N}."]),
           detailNotes := [neSentence curve root] ++ gapLines3 inp p root none,
           main := some rC7aReads, also := [rC7aGerm, rC7aRoot, rP3NE] }
  | .refused w =>
    let why := match reducibleText p.n p.a v with
      | some t => t
      | none => if w == .outOfScope then scopeRefusal else otherRefusal
    some { verdict := "refused", plainReason := some why, reason := some s!"runC7a: refused ({repr w})" }

/-! ## Forms 1–2: `r where F = 0`, and `RootOf(F)` -/

/-- A decimal or integer literal as a rational. -/
def numQ? (t : String) : Option ℚ :=
  match t.splitOn "." with
  | [a] => a.toNat?.map (fun n => (n : ℚ))
  | [a, b] => do
    let ia ← (if a.isEmpty then some 0 else a.toNat?)
    let ib ← b.toNat?
    pure ((ia : ℚ) + (ib : ℚ) / (10 : ℚ) ^ b.length)
  | _ => none

/-- The user's expression in `x` and `y` (`RootOf(…)` read as `y`) as an `XYExpr`; `none` on anything else. -/
partial def toXYE (rootOf : Bool) : Src → Option XYExpr
  | .num t => (numQ? t).map .rat
  | .ident "x" => some .x
  | .ident "y" => some .y
  | .ident _ => none
  | .add a b => do pure (.add (← toXYE rootOf a) (← toXYE rootOf b))
  | .sub a b => do pure (.add (← toXYE rootOf a) (.neg (← toXYE rootOf b)))
  | .mul a b => do pure (.mul (← toXYE rootOf a) (← toXYE rootOf b))
  | .div a b => do pure (.mul (← toXYE rootOf a) (.inv (← toXYE rootOf b)))
  | .neg a => do pure (.neg (← toXYE rootOf a))
  | .paren a => toXYE rootOf a
  | .pow a k => do
    let base ← toXYE rootOf a
    let ke ← toXYE false k
    match ke with
    | .rat q => if q.den = 1 then (if q ≥ 0 then pure (.pow base q.num.toNat) else pure (.inv (.pow base (-q).num.toNat)))
                else none
    | .neg (.rat q) => if q.den = 1 && q ≥ 0 then pure (.inv (.pow base q.num.toNat)) else none
    | _ => none
  | .call "RootOf" _ => if rootOf then some .y else none
  | _ => none

/-- The `RootOf(F)` argument, if the expression has one (all occurrences must be the same text). -/
partial def rootOfArg : Src → Option Src
  | .call "RootOf" a => some a
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => (rootOfArg a).orElse fun _ => rootOfArg b
  | .neg a | .paren a | .app _ a | .call _ a => rootOfArg a
  | _ => none

/-- `F` as a polynomial in `y` over `ℚ[x]` (its numerator: a nonzero denominator in `x` does not change the curve). -/
def curveOfXY? (f : XYExpr) : Option (List PQ) := do
  let (A, B) ← fracXY f
  if B.length ≠ 1 || B.getD 0 0 = 0 then none
  pure A



/-- The rational roots of `Σ Fᵢ(x₀)·yⁱ` (its linear factors over `ℚ`). -/
def ratRootsAt (F : List PQ) (t : ℚ) : List ℚ :=
  let f : PQ := ((List.range F.length).map fun i => CPolynomial.C (evalPQ (F.getD i 0) t) * CPolynomial.X ^ i).sum
  if f = 0 then [] else
  (Risch.AlgC.factorQ f).filterMap fun (q, _) =>
    if q.natDegree = 1 then some (-(q.coeff 0) / q.coeff 1) else none

/-- **A linear factor `y − b(x)` of `F`** (`b` of degree ≤ 1, from the rational roots at `x = 2, 3`), with the quotient
`Q`, returned only when `(y − b)·Q = F` exactly (condition 2). -/
def linFactor? (F : List PQ) : Option (PQ × List PQ) := do
  let R2 := ratRootsAt F 2
  let R3 := ratRootsAt F 3
  let cands : List PQ := R2.flatMap fun r2 => R3.map fun r3 =>
    CPolynomial.C (r2 - 2 * (r3 - r2)) + CPolynomial.C (r3 - r2) * CPolynomial.X
  cands.firstM fun b => do
    let n := F.length - 1
    -- synthetic division by `y − b`: `q_{k−1} = F_k + b·q_k`
    let qs : List PQ := ((List.range n).reverse.foldl (fun (acc : List PQ × PQ) k =>
        let q := F.getD (k + 1) 0 + b * acc.2
        (q :: acc.1, q)) ([], 0)).1
    let prod := ladd (lmul [-b, 1] qs) []
    if (List.range (max prod.length F.length)).all fun i => prod.getD i 0 == F.getD i 0 then pure (b, qs) else none

/-- `Σ cᵢ·yⁱ` with `cᵢ ∈ ℚ[x]`, printed. -/
def pyText (u : List PQ) (v : String) : String :=
  let terms : List String := (u.zipIdx.filterMap fun (c, i) =>
    if c = 0 then none else
    let cT := Display.uniMath (printFamiliar (toExpr 0 #[] (Frac.ofP c)) v)
    let yT := if i = 0 then "" else if i = 1 then "y" else Display.uniMath s!"y^{i}"
    some (if i = 0 then cT else if c = 1 then yT else s!"({cT})·{yT}")).reverse
  match terms with
  | [] => "0"
  | t :: ts => ts.foldl (fun acc u => if u.startsWith "−" then acc ++ " − " ++ (u.drop 1).toString else acc ++ " + " ++ u) t

/-- `F(x, y) = 0` printed for the sentences. -/
def curveText (Fsrc : String) : String := s!"{Display.uniMath Fsrc} = 0"

/-- The placeholder the typed printer renders for the curve's `y` (a constant the run never produces), and its text. -/
def yTok : Expr := .exp (.rat 7919)
def yTokText : String := "exp(7919)"

/-- `F`'s coefficients in `y` at a double `x`. -/
def fibF (F : List PQ) (x : Float) : List Float :=
  F.map fun c => ((List.range (c.natDegree + 1)).map fun j =>
    (Float.ofInt (c.coeff j).num / Float.ofNat (c.coeff j).den) * x ^ (Float.ofNat j)).sum

/-- A row `Σ_j r_j(z)·xʲ` times `p(x)`. -/
def rowMul (row : List PQ) (p : PQ) : List PQ :=
  if row.isEmpty then [] else
  (List.range (row.length + p.natDegree)).map fun k =>
    ((List.range (k + 1)).map fun j => row.getD j 0 * CompPoly.CPolynomial.C (p.coeff (k - j))).sum

/-- An element in the run's `Y = a·y`, rewritten in `y`: the coefficient of `Yⁱ` times `aⁱ` (exact). -/
def scaleAElt (aF : PQ) (e : AElt) : AElt :=
  { e with num := e.num.zipIdx.map fun (r, i) => rowMul r (aF ^ i) }

/-- An answer in `Y = a·y`, rewritten in `y`, `v` and every logarithm's argument. -/
def scaleAnt (aF : PQ) (a : AlgAntider2) : AlgAntider2 :=
  { v := scaleAElt aF a.v, blocks := a.blocks.map fun (μ, cus) => (μ, cus.map fun (c, u) => (c, scaleAElt aF u)) }

/-- **A typed curve's answer, printed and checked** (ADR 0065 §29.16, step 1): `answerInT` with the run's `Y = a_F·y`,
rendered with `y` as a placeholder that is then written `y`; printed only if it passes the branch check
(`C7aPrint.branchCheck`: along each real branch, Sturm-isolated), the round trip in `x` and `y` and the Unicode check.
`μ` of degree 3 or more: `none` (a sum over roots: `printTypedWithSums`). -/
def printTyped (a : AlgAntider2) (aF : PQ) (F : List PQ) (rSrc : Src) : Option (String × String × String) := do
  let it := tidyInT (← answerInT (scaleAnt aF a) yTok)
  let (shown, exact, ascii) := Routed.render it .x "x"
  let sub (t : String) : String := t.replace yTokText "y"
  let (shown, exact, ascii) := (sub shown, sub exact, sub ascii)
  -- a placeholder left anywhere (rendered some other way): not printed
  if (shown.splitOn "7919").length > 1 || (exact.splitOn "7919").length > 1 then none
  if C7aPrint.branchCheck shown rSrc (fibreAt F) (fibF F) && C7aPrint.displayOkXY shown exact (fibreAt F) (fibF F) &&
      RoundTrip.unicodeOk shown then
    pure (shown, exact, ascii)
  else none

/-- **A typed curve's answer with sums over roots** (ADR 0065 §29.17, the lead, 2026-12-21): the blocks with `μ` of
degree 3 or more printed as `Σ_{P(α) = 0} (C(α))*log(U(α))` in `x` and `y` after the explicit part (`answerInT` with
`skipHigh`, in the run's `Y = a_F·y` rewritten in `y`). Printed only if both forms pass `C7aRootSum.checkXY` (along each
real branch, the sums over the complex roots of `P`), and the explicit part passes the round trip in `x` and `y` and
the Unicode check. `none` when no block needs a sum. -/
def printTypedWithSums (a : AlgAntider2) (aF : PQ) (F : List PQ) (rSrc : Src) :
    Option (String × String × String × List (ℕ × ℕ × String)) := do
  let a := scaleAnt aF a
  let high := a.blocks.filter fun b => b.1.natDegree ≥ 3
  if high.isEmpty then none
  let it := tidyInT (← answerInT a yTok (skipHigh := true))
  let sub (t : String) : String := t.replace yTokText "y"
  let (s0, e0, _) := Routed.render it .x "x"
  let (s0, e0) := (sub s0, sub e0)
  let sums := high.flatMap fun (μ, cus) => cus.filterMap fun (c, u) =>
    if C7aRootSum.modMu μ c = 0 then none else
    let (sh, ex) := C7aRootSum.sumText μ c u.num u.den yTok "x"
    some (sub sh, sub ex)
  if sums.isEmpty then none
  let join (base : String) (xs : List String) : String :=
    " + ".intercalate ((if base = "0" then [] else [base]) ++ xs)
  let shown := join s0 (sums.map (·.1))
  let exact := join e0 (sums.map (·.2))
  -- a placeholder left anywhere (rendered some other way): not printed
  if (shown.splitOn "7919").length > 1 || (exact.splitOn "7919").length > 1 then none
  if !(C7aRootSum.checkXY shown rSrc (fibreAt F) (fibF F) && C7aRootSum.checkXY exact rSrc (fibreAt F) (fibF F)) then
    none
  if s0 ≠ "0" && !(C7aPrint.displayOkXY s0 e0 (fibreAt F) (fibF F) && RoundTrip.unicodeOk s0) then none
  let info := high.map fun (μ, _) =>
    (μ.natDegree, RealRoots.countReal μ, polyText ratCoef "α" (intPoly μ) "x")
  pure (shown, exact, exact, info)

/-- A typed curve's input split at its one " where ": `(r, F)`, with one comma before " where " dropped (`r, where F`,
as the "Read as" line prints it; the lead, 2026-12-20). `none` unless " where " occurs exactly once. Every reader of
the form (this file's `typedOutcome?`, `Run.whereSplit`) splits through it, so they agree. -/
def whereParts? (s : String) : Option (String × String) :=
  match s.splitOn " where " with
  | [r, f] =>
    let sp (c : Char) : Bool := c == ' '
    let l := r.toList.reverse.dropWhile sp
    let l := match l with | ',' :: t => t.dropWhile sp | _ => l
    some (String.ofList l.reverse, f)
  | _ => none

/-- A `where` input that `whereParts?` cannot split, or whose curve is not one equation (the lead, 2026-12-22): its
plain reason, so that no `where` input falls through to the usual run's "unexpected character '='". `none` when the
input has no "where" (any case), or has the shape `r where L = R` with something before "where". -/
def whereShapeReason? (s : String) : Option String :=
  let nW := (s.toLower.splitOn "where").length - 1
  if nW == 0 then none
  else if nW > 1 then some "Write \"where\" once: r where F(x, y) = 0, with one equation."
  else if s.trimAscii.toString.toLower.startsWith "where" then
    some "Nothing before \"where\": write the integrand first, as r where F(x, y) = 0."
  else match whereParts? s with
    | none => some ("Write a typed curve as r where F(x, y) = 0, with \"where\" in lower case and a space on each " ++
        "side of it.")
    | some (r, f) =>
      let nEq := (f.splitOn "=").length - 1
      if r.trimAscii.isEmpty then some "Nothing before \"where\": write the integrand first, as r where F(x, y) = 0."
      else if nEq == 0 then some "After \"where\", write the curve as an equation in x and y, such as y^2 = x."
      else if nEq > 1 then some "After \"where\", write one equation in x and y, with one \"=\", such as y^2 = x."
      else none

/-- The first function applied in a typed integrand's text (`exp(`, `log(`, `sin(`, …), if any: the reason a typed
integrand with one is refused names it (the lead, 2026-12-22). Longer names come first (`arctan` before `tan`). -/
def typedFunction? (r : String) : Option String :=
  ["arcsin", "arccos", "arctanh", "arctan", "asin", "acos", "atanh", "atan", "sinh", "cosh", "tanh", "exp", "log", "ln", "sin", "cos",
   "tan", "sec", "csc", "cot"].find? fun n => (r.splitOn (n ++ "(")).length > 1

/-! ## Typed curves with exp and log in `r`, genus 0 (the lead, 2026-12-22; ADR 0070 §28.27): ADR 0009's G0-Q

`r where F = 0` with `exp`/`log` in `r` and `F` of the form `c·yⁿ − b(x)` (`n ≥ 1`; `n = 1`: `y` rational in `x`) is
ADR 0009's problem: the curve `yⁿ = a`, `a = b/c ∈ ℚ(x)`, the source `r` with one exp or log step per distinct
`exp(u)`/`log(u)`. `Tool.Prod.g0` (untrusted) offers a parametrization; `rischG0With` checks it (`checkParam`,
`checkSrc`) and runs v1 over `ℚ(t)`. G3 (`rischG0_sound`) reads the answer in every realization, `y` any root of the
curve. **The translation `(r, F) ↦ G0Input` is unproved** (ADR 0070 §29's list, with the lowering): tested on every
typed input of the parity set. -/

/-- The reading of a typed-curve answer through G0-Q (G3, every producer, every realization of the curve). -/
def rG0Typed : Reading :=
  ⟨"realization", "Risch.G0.rischG0_sound", "Risch/G0/Answer.lean",
   "the answer reads about the integrand in x and y: in every differential field with x′ = 1, for every root y of the curve and exp/log generators as in the integrand, an integral answer equals the certificate's form (the printed formula's proved form), and a notElementary answer means no elementary antiderivative exists, new constants allowed", true, ""⟩

/-- The typed integrand as G0-Q's source: `x`, `y`, numbers, `+ − · /`, integer powers, and `exp`/`log` of such
expressions, each distinct one a step (inner steps first, so a step's argument uses earlier generators only).
`failure` on anything else (roots, trig, other functions). -/
partial def tyXY : Src → OptionT (StateM (Array SrcStep)) XYExpr
  | .num t => match numQ? t with | some q => pure (.rat q) | none => failure
  | .ident "x" => pure .x
  | .ident "y" => pure .y
  | .ident _ => failure
  | .add a b => return .add (← tyXY a) (← tyXY b)
  | .sub a b => return .add (← tyXY a) (.neg (← tyXY b))
  | .mul a b => return .mul (← tyXY a) (← tyXY b)
  | .div a b => return .mul (← tyXY a) (.inv (← tyXY b))
  | .neg a => return .neg (← tyXY a)
  | .paren a => tyXY a
  | .pow a k => do
    let base ← tyXY a
    match toXYE false k with
    | some (.rat q) =>
      if q.den = 1 then (if q ≥ 0 then pure (.pow base q.num.toNat) else pure (.inv (.pow base (-q).num.toNat)))
      else failure
    | some (.neg (.rat q)) => if q.den = 1 && q ≥ 0 then pure (.inv (.pow base q.num.toNat)) else failure
    | _ => failure
  | .app f a => do
    let kind : StepKind ← match f with
      | "exp" => pure .exp
      | "log" | "ln" => pure .log
      | _ => failure
    let arg ← tyXY a
    let key := toString (repr arg)
    let steps ← get
    match steps.toList.zipIdx.find? (fun (st, _) => st.kind == kind && toString (repr st.arg) == key) with
    | some (_, i) => pure (.gen i)
    | none => do set (steps.push ⟨kind, arg⟩); pure (.gen steps.size)
  | .call "RootOf" _ => pure .y
  | _ => failure

/-- `(source, n, a)` for `r` with exp/log over `F = Σ Fᵢ·yⁱ` of the form `c·yⁿ − b` (every middle coefficient zero),
`a = b/c`; `none` if `r` is not in `tyXY`'s language or `F` is not of this form. -/
def g0Typed? (rSrc : Src) (F : List PQ) : Option (Source × ℕ × Lvl 0) := do
  let (fx?, steps) := ((tyXY rSrc).run).run #[]
  let fx ← fx?
  let F := (F.reverse.dropWhile (· == 0)).reverse
  let n := F.length - 1
  if n == 0 then none
  if (F.drop 1).dropLast.any (· != 0) then none
  let a : Lvl 0 := -(Prod.ofP (F.getD 0 0)) / Prod.ofP (F.getD n 0)
  pure (⟨steps.toList, fx⟩, n, a)

/-- The genus of `yⁿ = a` (`a ∈ ℚ(x)`) by Riemann–Hurwitz over `ℚ̄`: `2g − 2 = −2n + Σ_P (n − gcd(n, v_P(a)))`, the
places `P` over each irreducible factor of `a` (its degree many) and `∞`. `none` when the formula gives no genus (a
reducible curve). -/
def radGenus (n : ℕ) (a : Lvl 0) : Option ℕ := do
  let num := Prod.numP a
  let den := Prod.denP a
  let fin := (factorQ num).map (fun (p, e) => p.natDegree * (n - Nat.gcd n e)) ++
    (factorQ den).map (fun (p, e) => p.natDegree * (n - Nat.gcd n e))
  let vInf : ℕ := (Int.natAbs ((den.natDegree : ℤ) - (num.natDegree : ℤ)))
  let total : ℕ := fin.sum + (n - Nat.gcd n vInf)
  if total + 2 < 2 * n || (total + 2 - 2 * n) % 2 == 1 then none
  pure ((total + 2 - 2 * n) / 2)

/-- **A typed curve with exp/log in `r`** (genus 0 through G0-Q). `none` when `r` is not in `tyXY`'s language (the
caller then gives its function refusal); otherwise an answer or a plain refusal. -/
def typedG0Outcome? (rSrc : Src) (F : List PQ) (curve : String) : Option Out := do
  let (src, n, a) ← match g0Typed? rSrc F with
    | some v => some v
    | none =>
      if ((tyXY rSrc).run.run #[]).1.isNone then none else
      some (Source.mk [] .x, 0, 0)
  if n == 0 then
    return { verdict := "refused", reason := some "typed curve with exp/log: curve shape",
             plainReason := some (s!"With exp or log before \"where\", the curve must be yⁿ = a(x) (y alone in one " ++
               s!"power, or y given by x) for now; {curve} is not of that form.") }
  if n ≥ 2 then
    match radGenus n a with
    | some g =>
      if g ≥ 1 then
        return { verdict := "refused", reason := some s!"typed curve with exp/log: genus {g}",
                 plainReason := some (s!"{curve} has genus {g}: exp and log together with \"where\" are taken only " ++
                   "on curves of genus 0 for now.") }
    | none =>
      return { verdict := "refused", reason := some "typed curve with exp/log: reducible curve",
               plainReason := some s!"{curve} is not a single curve (it factors): give one factor's curve instead." }
  let p : XYProblem := ⟨.g0, n, a, src⟩
  let some (st, c) := Prod.g0 p
    | return { verdict := "refused", reason := some "typed curve with exp/log: no parametrization offered",
               plainReason := some (s!"{curve} has genus 0, but this version found no rational parametrization of " ++
                 "it (for a conic, a point with rational coordinates).") }
  let inp := p.toG0 st
  match rischG0With (fun _ => some c) inp with
  | .refused why =>
    return { verdict := "refused", reason := some s!"rischG0 (typed curve): refused ({repr why})",
             plainReason := some otherRefusal }
  | .answer c' _ _ r =>
    match r with
    | .notElementary =>
      return { verdict := "notElementary", notes := [neShort []], claim := { kind := .notElem }, detailNotes := [neSentenceF curve],
               main := some rG0Typed }
    | .integral cert _ =>
      let printed : Option (String × String × String) := do
        let it := tidyInT (← Routed.inT inp.T (gOf inp c') cert)
        let (shown, exact, ascii) := Routed.render it (Routed.coordE st.coord .x yTok) "x"
        let sub (t : String) : String := t.replace yTokText "y"
        let (shown, exact, ascii) := (sub shown, sub exact, sub ascii)
        if (shown.splitOn "7919").length > 1 || (exact.splitOn "7919").length > 1 then none
        if C7aPrint.branchCheck shown rSrc (fibreAt F) (fibF F) && C7aPrint.displayOkXY shown exact (fibreAt F) (fibF F) &&
            RoundTrip.unicodeOk shown then some (shown, exact, ascii) else none
      match printed with
      | some (shown, exact, ascii) =>
        return { verdict := "integral", display := some shown, numChecked := some shown, answer := some exact, asciiForm := some ascii,
                 holds := s!"Holds near each point where the integrand and the formula are defined, for y any root of {curve} (C may differ on each interval).",
                 notes := [branchChecked], detailNotes := [intSentenceF curve],
                 -- ADR 0077 B2: template 2 with the germ theorem's set (the branch check ran on this exact text)
                 claim := { kind := .otherForm, where_ := .clause "near each point where the integrand and the formula are defined",
                            perInterval := true, quals := [s!"for y any root of {curve}"], numChecked := true },
                 displayFrom := "rewrite", main := some rG0Typed }
      | none =>
        return { verdict := "unsupported", plainReason := some notPrinted,
                 reason := some "rischG0 (typed curve): integral, not printed (no printed form passed the branch check and the round trip)",
                 claim := { kind := .checkFailed "numerical along each real branch, or reading back",
                            where_ := .clause "near each point where the integrand is defined", perInterval := true,
                            quals := [s!"for y any root of {curve}"] },
                 detailNotes := [intSentenceF curve, "the formula found failed the numerical check along each real " ++
                   "branch, or reading it back in"], main := some rG0Typed }
    | _ =>
      return { verdict := "refused", reason := some "rischG0 (typed curve): no verdict", plainReason := some otherRefusal }

/-- **Forms 1–2**: `r where F = 0` (or `r where L = R`, read as `L − R = 0`), or `r` with `RootOf(F)` standing for
`y`. `none` when the input is neither (the usual run then reads it). -/
def typedOutcome? (s : String) (probe : Bool := false) : Option Out := do
  -- a `where` input of another shape gets its reason here (the lead, 2026-12-22)
  if let some m := whereShapeReason? s then
    return { verdict := "refused", plainReason := some m, reason := some "typed curve: not read" }
  let (rS, FS) ← match whereParts? s with
    | some (r, f) =>
      match f.splitOn "=" with
      | [l, rhs] => some (r, if rhs.replace " " "" = "0" then l else s!"({l}) - ({rhs})")
      | _ => none
    | _ =>
      if (s.splitOn "RootOf(").length < 2 then none else
      match parseRaw s with
      | .ok src => (rootOfArg src).map fun a => (s, toString (repr a))
      | .error _ => none
  -- the `where` form is only this reader's: an input it cannot read gets the reason here, in the input's terms (not
  -- the usual run's "unexpected character '='"; the lead, 2026-12-21)
  let isW := (whereParts? s).isSome
  let refuseW (m : String) : Option Out :=
    if isW then some { verdict := "refused", plainReason := some m, reason := some "typed curve: not read" } else none
  let some rSrc := (parseRaw rS).toOption
    | refuseW s!"I could not read {rS.trimAscii.toString} (the part before \"where\")."
  let some r := toXYE true rSrc
    | -- exp/log in `r`: G0-Q on a genus-0 curve `yⁿ = a(x)` (§28.27); anything else keeps its refusal
      match (do
          let (_, f) ← whereParts? s
          let F ← (parseRaw FS).toOption.bind (toXYE false) |>.bind curveOfXY?
          typedG0Outcome? rSrc F (Display.uniMath f.trimAscii.toString)) with
      | some o => some o
      | none => refuseW (match typedFunction? rS with
        | some f => s!"Functions like {f} aren't supported together with \"where\" yet: before \"where\", use only " ++
            "x, y, numbers, + − · / and integer powers."
        | none => "In r where F = 0, r must be built from x, y and numbers with + − · / and integer " ++
            "powers (no √, ∛, exp or log there): name such a root y instead.")
  let some fSrc := (match whereParts? s with
    | some _ => (parseRaw FS).toOption
    | _ => (parseRaw s).toOption.bind rootOfArg)
    | refuseW s!"I could not read the curve {FS.trimAscii.toString}."
  let some fE := toXYE false fSrc
    | refuseW "The curve after \"where\" must be a polynomial equation in x and y."
  let some F := curveOfXY? fE
    | refuseW "The curve after \"where\" must be a polynomial equation in x and y, with y in it."
  let curve := match whereParts? s with
    | some (_, f) => Display.uniMath f
    | _ => curveText (srcText fSrc)
  let some (rNum, rDen) := rOfXY F r
    | some { verdict := "refused", plainReason := some s!"The integrand could not be written over {curve} (a denominator vanishes on the curve, or the curve is not a polynomial in y).",
             reason := some "rOfXY: none" }
  let some (inp, aF) := monicModel F rNum rDen
    | some { verdict := "refused", plainReason := some s!"{curve} is not a curve the runs take (y must appear with degree 2 or more).",
             reason := some "monicModel: none" }
  let interval := if (Risch.Analytic.AC4.ac4GapsOf inp).isNone then [intervalUnavailable] else []
  if probe then return pending
  match runC7a inp with
  | .integral a =>
    let isWhere := (whereParts? s).isSome
    let printed : Option (String × String × String × List (ℕ × ℕ × String)) := if !isWhere then none else
      match printTyped a aF F rSrc with
      | some (shown, exact, ascii) => some (shown, exact, ascii, [])
      | none => printTypedWithSums a aF F rSrc
    let (mainS, extra) := short12 inp F aF curve (realCoeffs a) (!a.blocks.isEmpty)
    let full := [intSentenceF curve] ++ gapLines12 inp F aF curve (realCoeffs a)
    match printed with
    | some (shown, exact, ascii, info) =>
      -- ADR 0077 B2 (the lead, example 19): the formula proved as printed along each real branch by `checkC` (D-YS),
      -- when the check's denominators (the witnesses' and the leading coefficient's) have no real zero, so its only
      -- conditions are the ones the sentence names; otherwise what the germ theorem gives
      -- `Proved.byC` (in `provedY`) checks the denominators itself
      let provedT : Option Risch.Printed.DExpr := if !info.isEmpty then none else
        match CurveProved.provedY shown rSrc F with
        | .ok (t, _, _) => some t
        | .error _ => none
      let curveProved : Bool := provedT.isSome
      let branchQual := "on each interval where its ∂/∂y is nonzero and the integrand and the formula shown are defined"
      let sumsTxt := " ".intercalate (info.map (fun (d, r, P) => sumLine d r P))
      let germC := claimTypedGerm curve
      let typedClaim : Claims.Claim :=
        if curveProved then
          { kind := .routeProved, where_ := .clause s!"along each real branch y of {curve}", perInterval := true,
            quals := [branchQual] }
        else
          { germC with numChecked := true, sumNote := if info.isEmpty then none else some sumsTxt }
      some { verdict := "integral", display := some shown, numChecked := some shown, answer := some exact, asciiForm := some ascii,
             claim := typedClaim,
             theoremForm := if curveProved then some shown else none,
             routeTree := provedT,
             detailNotes := (if curveProved then ["the curve checker checkC with its denominators nonzero everywhere " ++
               "(Risch.Tool.Proved.byC_sound) accepts the tree read back from the formula shown"] else []) ++ full,
             holds := mainS, notes := extra ++ info.map (fun (d, r, P) => sumLine d r P) ++ [branchChecked],
             displayFrom := "rewrite", main := some rC7aGerm,
             also := [rC7aReads, rC7aMonic, rC7aValue, rP3Form12] }
    | none =>
      some { verdict := "unsupported", plainReason := some (if isWhere then notPrinted else rootOfNotPrinted),
             reason := some ("runC7a (typed curve): integral, not printed (" ++ (if isWhere then
               "a root sum, or no printed form passed the branch check and the round trip)" else "a RootOf input)")),
             claim := { (claimTypedGerm curve) with
                        kind := (if !isWhere || !a.blocks.isEmpty then .notPrinted
                          else .checkFailed "numerical along each real branch, or reading back") },
             holds := mainS, notes := mainS :: extra, detailNotes := full, main := some rC7aGerm,
             also := [rC7aReads, rC7aMonic, rC7aValue, rP3Form12] }
  | .notElementary =>
    some { verdict := "notElementary", notes := [neShort []], claim := { kind := .notElem }, detailNotes := [neSentenceF curve] ++ interval,
           main := some rC7aReads, also := [rC7aGerm, rC7aMonic, rC7aValue] }
  | .refused w =>
    let why := match linFactor? F with
      | some (b, Q) =>
        let lin := pyText [-b, 1] "x"
        s!"{curve} factors, {pyText F "x"} = ({lin})·({pyText Q "x"}), so it is not a single curve; give one factor's curve instead."
      | none => if w == .outOfScope then scopeRefusal else otherRefusal
    some { verdict := "refused", plainReason := some why, reason := some s!"runC7a (typed curve): refused ({repr w})" }

end Risch.Tool.C7a
