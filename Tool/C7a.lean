import Tool.Routed
import Tool.RoundTrip
import Tool.Theorems
import Risch.C7a.AC4
import Risch.C7a.Run
import Risch.Analytic.SepWitProd

/-!
# ADR 0065 C7a, milestone B: the tool's front end for one radical (form 3) and typed curves (forms 1–2)

Signed off by the lead, 2026-12-19 (the milestone B proposal, with three conditions). An input that the routes do not
answer goes to `runC7a` (milestone 3, then 4, then the genus-0 run):
- **form 3** through `toXY`, `inpOf3` and `checkSrc3`;
- **forms 1–2** through `rOfXY` and `monicModel`.
The run's answer is read back by the signed transfer theorems (`runC7a_reads`, `runC7a_germ`; `monic_reads`,
`rOfXY_value`).

**What is printed** (condition 1): the verdict sentence of ADR 0065 §29.5 and the germ reading. Where AC-4's
`ac4GapsOf` gives `none`, also "The interval reading is unavailable for this input." No per-gap lines until AC-4's P3
ties the model's branch to the user's `y`.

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
  answer : Option String := none
  asciiForm : Option String := none
  notes : List String := []
  plainReason : Option String := none
  reason : Option String := none
  main : Option Reading := none
  also : List Reading := []
  holds : String := ""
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

/-! ## The sentences (ADR 0065 §29.5) -/

def intSentence (curve root : String) : String :=
  s!"Proved in Lean, for y any root of {curve}, in particular the principal root {root}: near each point where the " ++
  "integrand and the formula are defined, the formula's derivative is the integrand (--details for the theorem)."
def neSentence (curve root : String) : String :=
  s!"No elementary formula has this derivative, for y any root of {curve}, in particular the principal root {root}: " ++
  "proved in Lean, not a failed search."
def intSentenceF (curve : String) : String :=
  s!"Proved in Lean, for y any root of {curve}: near each point where the integrand and the formula are defined, the " ++
  "formula's derivative is the integrand (--details for the theorem)."
def neSentenceF (curve : String) : String :=
  s!"No elementary formula has this derivative, for y any root of {curve}: proved in Lean, not a failed search."
def genusRefusal : String :=
  "Not answered yet: this curve has genus 1 or more, and outside the classes decided so far (yⁿ = p(x) and smooth " ++
  "plane curves) such curves come in a later version."
def otherRefusal : String :=
  "Not answered: the library's runs for algebraic integrands refused this input."
def notPrinted : String :=
  "An elementary antiderivative is proved (see the reading), but this version cannot print it yet: it needs a sum " ++
  "over the roots of a polynomial, or the printed form did not pass the numeric check and the round trip."
def intervalUnavailable : String := "The interval reading is unavailable for this input."

/-- **The per-run budget** (the lead, 2026-12-19, option (a)): with `probe`, the front end stops just before
`runC7a` and returns this marker; the CLI's child then runs the class runs in a grandchild under the budget. -/
def pending : Out := { verdict := "pending", reason := some "runC7a: pending (run under the budget)" }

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

/-- The answer as an `InT`: `v` at `z = 0`, and each block over the roots of `μ`:
- `μ` linear: `c(ρ)·log u(ρ)` with `ρ` rational;
- `μ` quadratic with complex roots `p ± i·s`: the pair in real form, `Re c·log|N|² − 2·Im c·arctan(Im N/Re N)` for the
  numerator `N` of `u`, minus the same for its denominator;
- `μ` quadratic with real roots `p ± s`: the two logs, with `√` in the coefficients.
`none` for `μ` of degree 3 or more (a sum over roots, not printed yet). -/
def answerInT (a : AlgAntider2) (yE : Expr) : Option Routed.InT := do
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
            let A : Expr := if p = 0 || X1 = .rat 0 then X0 else .add X0 (.mul (.rat p) X1)
            if X1 = .rat 0 then
              -- `N(ρ) = A` real: `2·Re c·log|A|`, no arctangent
              if reC ≠ 0 && A ≠ .rat 0 then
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
          for r in [Expr.add (.rat p) sE, Expr.add (.rat p) (.neg sE)] do
            let cE : Expr := .add (.rat cr0) (.mul (.rat cr1) r)
            let NE : Expr := .add N0 (.mul N1 r)
            let DE : Expr := .add D0 (.mul D1 r)
            terms := terms ++ [(false, .mul cE (.log NE)), (true, .mul cE (.log DE))]
            logArgs := logArgs ++ [NE, DE]
    else none
  pure { terms := terms, logArgs := logArgs, atans := atans }

/-- The printed answer, checked: the display passes `DispCheck` against the input and the round trip. -/
def printChecked (a : AlgAntider2) (yE : Expr) (src : Src) (v : String) : Option (String × String × String) := do
  let it ← answerInT a yE
  let (shown, exact, ascii) := Routed.render it .x v
  let pts : List Float := SelfCheck.candidates ++ [-0.93, -0.71, -0.42, -0.17, 0.08, 0.21, 0.46, 0.58, 0.69, 0.94, 1.12,
    1.73, -1.07, -1.21, -1.36, -1.53, -1.84, 1.07, 1.21, 1.36, 1.53, 1.84]
  if DispCheck.check shown src v pts && RoundTrip.displayOk shown exact v pts && RoundTrip.unicodeOk shown then
    pure (shown, exact, ascii)
  else none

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
    pure s!"Not answered: {curve} factors (y = ±{bT}), so it is not a single curve; simplify the radical first."
  else
    pure s!"Not answered: {curve} factors, {Display.uniMath s!"y^{n}"} − ({aT}) = ({wpText f1 v})·({wpText f2 v}), so it is not a single curve; simplify the radical first."

/-! ## Form 3 -/

/-- **Form 3: one radical.** `none` when C7a does not apply (no `g0` problem, or the source check fails). -/
def form3? (src : Src) (e : Expr) (v : String) (probe : Bool := false) : Option Out := do
  let p ← toXY e
  if p.kind != .g0 || p.n < 2 then none
  let inp ← inpOf3 p
  if !checkSrc3 p inp then none
  let aE := toExpr 0 #[] p.a
  let curve := s!"{Display.uniMath s!"y^{p.n}"} = {Display.uniMath (printFamiliar aE v)}"
  let root := Display.uniMath (printFamiliar (Routed.rootE p.n aE) v)
  let interval := if (Risch.Analytic.AC4.ac4GapsOf inp).isNone then [intervalUnavailable] else []
  -- the run's `y` is `w = Q·y`
  let wE : Expr := .mul (toExpr 0 #[] (Frac.ofP p.a.1.den)) (Routed.rootE p.n aE)
  if probe then return pending
  match runC7a inp with
  | .integral a =>
    match printChecked a wE src v with
    | some (shown, exact, ascii) =>
      some { verdict := "integral", display := some shown, answer := some exact, asciiForm := some ascii,
             notes := [intSentence curve root] ++ interval, main := some rC7aGerm, also := [rC7aReads, rC7aRoot],
             holds := "Holds near each point where the integrand and the formula are defined (C may differ on each interval)." }
    | none =>
      some { verdict := "unsupported", plainReason := some notPrinted,
             reason := some "runC7a: integral, not printed (a root sum, or no printed form passed DispCheck and the round trip)",
             notes := [intSentence curve root] ++ interval, main := some rC7aGerm, also := [rC7aReads, rC7aRoot] }
  | .notElementary =>
    some { verdict := "notElementary", notes := [neSentence curve root] ++ interval,
           main := some rC7aReads, also := [rC7aGerm, rC7aRoot] }
  | .refused w =>
    let why := match reducibleText p.n p.a v with
      | some t => t
      | none => if Risch.GC.C6c.genusMC inp ≥ 1 then genusRefusal else otherRefusal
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


/-- A polynomial in `x` (`PQ`) at a rational point. -/
def evalPQ (p : PQ) (t : ℚ) : ℚ := ((List.range (p.natDegree + 1)).map fun j => p.coeff j * t ^ j).sum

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

/-- **Forms 1–2**: `r where F = 0` (or `r where L = R`, read as `L − R = 0`), or `r` with `RootOf(F)` standing for
`y`. `none` when the input is neither (the usual run then reads it). -/
def typedOutcome? (s : String) (probe : Bool := false) : Option Out := do
  let (rS, FS) ← match s.splitOn " where " with
    | [r, f] =>
      match f.splitOn "=" with
      | [l, rhs] => some (r, if rhs.replace " " "" = "0" then l else s!"({l}) - ({rhs})")
      | _ => none
    | _ =>
      if (s.splitOn "RootOf(").length < 2 then none else
      match parseRaw s with
      | .ok src => (rootOfArg src).map fun a => (s, toString (repr a))
      | .error _ => none
  let rSrc ← (parseRaw rS).toOption
  let r ← toXYE true rSrc
  let fSrc ← match s.splitOn " where " with
    | [_, _] => (parseRaw FS).toOption
    | _ => (parseRaw s).toOption.bind rootOfArg
  let fE ← toXYE false fSrc
  let F ← curveOfXY? fE
  let curve := match s.splitOn " where " with
    | [_, f] => Display.uniMath f
    | _ => curveText (srcText fSrc)
  let some (rNum, rDen) := rOfXY F r
    | some { verdict := "refused", plainReason := some s!"Not answered: the integrand could not be written over {curve} (a denominator vanishes on the curve, or the curve is not a polynomial in y).",
             reason := some "rOfXY: none" }
  let some (inp, _) := monicModel F rNum rDen
    | some { verdict := "refused", plainReason := some s!"Not answered: {curve} is not a curve the runs take (y must appear with degree 2 or more).",
             reason := some "monicModel: none" }
  let interval := if (Risch.Analytic.AC4.ac4GapsOf inp).isNone then [intervalUnavailable] else []
  if probe then return pending
  match runC7a inp with
  | .integral _ =>
    some { verdict := "unsupported", plainReason := some notPrinted,
           reason := some "runC7a (typed curve): integral, not printed (the display check for a typed curve is not built yet)",
           notes := [intSentenceF curve] ++ interval, main := some rC7aGerm, also := [rC7aReads, rC7aMonic, rC7aValue] }
  | .notElementary =>
    some { verdict := "notElementary", notes := [neSentenceF curve] ++ interval, main := some rC7aReads,
           also := [rC7aGerm, rC7aMonic, rC7aValue] }
  | .refused w =>
    let why := match linFactor? F with
      | some (b, Q) =>
        let lin := pyText [-b, 1] "x"
        s!"Not answered: {curve} factors, {pyText F "x"} = ({lin})·({pyText Q "x"}), so it is not a single curve; give one factor's curve instead."
      | none => if Risch.GC.C6c.genusMC inp ≥ 1 then genusRefusal else otherRefusal
    some { verdict := "refused", plainReason := some why, reason := some s!"runC7a (typed curve): refused ({repr w})" }

end Risch.Tool.C7a
