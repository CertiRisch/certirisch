import Tool.Answer
import Tool.Theorems
import Tool.Explain
import Tool.Conditions
import Tool.Display
import Tool.RootSums
import Tool.Hyperbolic
import Tool.Latex
import Tool.Rioboo
import Tool.SelfCheck
import Tool.QuarticSplit
import Tool.Trig
import Tool.TrigBack
import Tool.DispCheck
import Tool.LocWit
import Tool.Special
import Tool.TrigSinCos
import Tool.BuildInfo
import Tool.Result
import Tool.Param
import Tool.QIRoute
import Tool.ArcRoute
import Tool.TrigProved
import Tool.FloorProd
import Tool.FinalClaim
import Tool.RoundTrip
import Tool.Routed
import Tool.C7a
import Tool.CurvePoint
import Risch.Display.NegPow
import Tool.C7b
import Tool.RadDisplay
import Tool.Prod.Sq
import Tool.Prod.G0K
import Tool.Prod.HypK
import Tool.CbrtDisplay
import Risch.GCRoute.Defs
import Lean.Data.Json
import Tool.Claims

/-!
# ADR 0070 U1: one run, in two levels of output (untrusted)

`run s` reads `s`, dispatches (U1: `integrateExpr` only; trig, parameters and radicals are refused in plain words,
with the stage that adds them under `--details`), and returns an `Outcome`.

Two levels (ADR 0070 §9): the **default** text is for someone who has never thought about these issues (a
plain verdict, `log|u|`, "+ C", one explanation line per non-obvious feature, `Explain`); `--details` adds the expert
view (route, the covering theorem and the other readings, the checked form and the closure check, the
certificate); `--json` has everything. The verdict is the library's run; the words around it are this file's.
-/

namespace Risch.Tool

open Risch Risch.Build
open Lean (Json ToJson)

/-- The engine's `Expr` as a printed-formula tree, with |·| on each logarithm whose argument is not always positive
(where `printReal` puts it): the formula integrateExpr's re-check is about, written as the display writes it, for the
final check's read-back comparison (the lead's rule 3). -/
partial def exprToDAbs (absArgs : List Expr) : Expr → Risch.Printed.DExpr
  | .x => .x
  | .rat q => .rat q
  | .add a b => .add (exprToDAbs absArgs a) (exprToDAbs absArgs b)
  | .mul a b => .mul (exprToDAbs absArgs a) (exprToDAbs absArgs b)
  | .neg a => .neg (exprToDAbs absArgs a)
  | .inv a => .inv (exprToDAbs absArgs a)
  | .zpow a k => .zpow (exprToDAbs absArgs a) k
  | .exp a => .exp (exprToDAbs absArgs a)
  -- |·| exactly on the logarithms `printReal` bars (its `absArgs`)
  | .log a => if absArgs.contains a then .log (.abs (exprToDAbs absArgs a)) else .log (exprToDAbs absArgs a)

/-- Replace the variable by a tree (`x ↦ tan(qx/2)` for the trig route's real form in `t`). -/
partial def substX (by_ : Risch.Printed.DExpr) : Risch.Printed.DExpr → Risch.Printed.DExpr
  | .x => by_
  | .add a b => .add (substX by_ a) (substX by_ b)
  | .mul a b => .mul (substX by_ a) (substX by_ b)
  | .neg a => .neg (substX by_ a) | .inv a => .inv (substX by_ a) | .exp a => .exp (substX by_ a)
  | .log a => .log (substX by_ a) | .abs a => .abs (substX by_ a) | .arctan a => .arctan (substX by_ a)
  | .zpow a k => .zpow (substX by_ a) k | .rpow a q => .rpow (substX by_ a) q
  | e => e

/-- What the tool reports for one input. -/
structure Outcome where
  input : String
  /-- The familiar form of what the run received (`printFamiliar`), and the exact form (`printExpr`, which the
  parser reads back). -/
  readAs : Option String := none
  /-- The "Read as" clauses (the variable, the symbolic and reserved constants), printed after the formula. -/
  readNotes : List String := []
  exact : Option String := none
  /-- Where the answer holds, in words (U2). -/
  holds : String := ""
  /-- The variable hint (the variable was chosen by the rule and other letters occur). -/
  varHint : Option String := none
  /-- The variable of integration, and the integrand printed in it (for the `∫ … dv` line). -/
  var : String := "x"
  integrand : Option String := none
  obligations : List String := []
  route : String := "none"
  /-- `integral`, `notElementary`, or `notAnswered` (UT-1, E: one refusal category). -/
  verdict : String
  /-- Why there is no verdict: `refused` (the run's checked report or an internal failure), `unsupported` (input
  this version does not take), `needsInput` (the tool asks), `parseError`; empty with a verdict. -/
  kind : String := ""
  /-- The default form: real logarithms `log|u|`, `+ C` added when printed. -/
  display : Option String := none
  /-- U4b: the proved form, when the display is a checked algebraic rewrite of it (trig answers back in sin and
  cos); `--details` and JSON's `checked_form` show it. -/
  provedForm : Option String := none
  /-- The checked form (the certificate's `log u`), as `integrateC` reads it. -/
  answer : Option String := none
  checked : Bool := false
  /-- The antiderivative as the run built it, and its parser-readable form in the user's variable (`:as ascii`;
  `none` when the answer has root sums, which the parser cannot read). -/
  answerExpr : Option Expr := none
  asciiForm : Option String := none
  /-- The ASCII form is the display's own text (`asciiOf`, ADR 0076 §13), not the checked form's. -/
  asciiFromDisplay : Bool := false
  sample : Option ℚ := none
  certificate : Json := Json.null
  /-- The plain-language explanation lines (default output). -/
  notes : List String := []
  /-- The reason, in plain words (default output) and in technical words (`--details`). -/
  plainReason : Option String := none
  reason : Option String := none
  main : Option Reading := none
  also : List Reading := []
  caveats : List String := []
  /-- Lines shown only under `--details` ("note"): the full statements behind a short note (the lead, 2026-12-21). -/
  detailNotes : List String := []
  /-- Where the display comes from: `proved`, `rewrite` (checked numerically), `separate` (a separately found formula,
  checked numerically); `""` unset. The wording is enforced from it in `toResult` (the lead, 2026-12-21). -/
  displayFrom : String := ""
  /-- **The theorem's own formula, as printed** (the lead, 2026-12-23): the text of the formula the main theorem (or the
  checker whose theorem backs the status line) is about, printed from the proved object itself, never from a rewrite
  of it; `none` when no formula is proved (existence only). Set where the route has that object. A status line that
  calls the shown formula proved needs the display to be exactly this text (`Outcome.claimsOk`). -/
  theoremForm : Option String := none
  /-- **The text a numeric check accepted in this run** (the lead, 2026-12-23): the exact display a check of this run
  compared with the integrand at one sample point or more (the final check, `finalCheck`; or, where that check does not
  apply, the route's own check of that text). A status line saying the formula was checked numerically needs the
  display to be exactly this text (`Outcome.claimsOk`). -/
  numChecked : Option String := none
  /-- **The trig stopgap's mark** (the lead, 2026-12-23; ADR 0074 §17 step A1 removes it): `some true` for a whole-line
  rewrite, `some false` for an interval answer without ⌊…⌋, where `stopgapPass` may prove the shown formula as printed;
  with the integrand's parse it reads (`sgSrc`). -/
  sgKind : Option Bool := none
  sgSrc : Option Src := none
  /-- **ADR 0077 B2: the answer's claim**, set by the route where it decides its text; when set, `toResult` prints
  `claim.lines` and `facts`, and no route's own status sentence or "Holds" line. -/
  claim : Claims.Claim := {}
  /-- Facts needed to use the formula, printed after the claim's lines (the limit note, "At a = 0: x", erfi). -/
  facts : List String := []
  /-- UR: the time limit, in seconds, of a `timeLimit` answer (the suggestion's wording depends on the front end). -/
  limitSecs : Nat := 0
  /-- A parametric `notElementary` answer: the constants it treats as symbols (the headline's qualifier). -/
  symbolic : List String := []
  /-- every formula printed inside a sentence (conditions, "is taken for …", "At n = …"), with the tree it was printed
  from; `sentencesOk` reads each back (the lead, 2026-12-24) -/
  sentenceForms : List FinalClaim.SentForm := []
  /-- the integrand as shown ("Read as", the ∫ … dx line) read back, in every output form, to a tree the claim covers
  (`none`: not checked; the reviewer's finding, 2026-12-24) -/
  integrandShownOk : Option Bool := none
  /-- the integrand the route's theorem is about, as a tree (the integrateExpr route: the lowered integrand, whose
  conditions its theorems assume; analytic's review, 2026-12-24: `sqrt((x+1000)^2^1)` is lowered to
  `exp((1/2)·log(exp(2·log(x + 1000))))`, defined on fewer points than the typed integrand) -/
  routeIntegrand : Option Risch.Printed.DExpr := none
  /-- the answer on the ∫ line, as printed (Unicode and ASCII, any line layout), read back to the shown tree (`none`: not
  checked) -/
  answerShownOk : Option Bool := none
  /-- the integrand read back from the finished text on the screen, when every reading agrees and it is the integrand as
  typed: the only integrand the checks use (the lead's rule, 2026-12-24) -/
  screenIntegrand : Option Risch.Printed.DExpr := none
  /-- the route's set as a witness the final check re-checks (`QIRoute.SetWit`; the final review, 2026-12-24) -/
  setWit : Option QIRoute.SetWit := none

instance : Inhabited Outcome := ⟨{ input := "", verdict := "" }⟩

/-- "Read as": the input as typed (`parseRaw`, before constant radicands are evaluated), else `src`. -/
def readText (s : String) (src : Src) : String :=
  match parseRaw s with
  | .ok r => readSrcText r
  | .error _ => readSrcText src

/-- A root in the builder's encoding `exp(q·log u)` with `q` not an integer: its radicand `u` (`∛u` is
`u·exp((−1/3)·log(u²))`, radicand `u²`). -/
def rootBase? : Expr → Option Expr
  | .exp (.mul (.rat q) (.log u)) => if q.den ≠ 1 then some u else none
  | _ => none

/-- Which shape of root input a `rootOverLog` refusal is, for its text (C7b, the lead, 2026-12-21): a root inside a
root, roots together with exp or log (outside the roots' own encoding), several distinct radicands, or one. -/
def rootCase (e : Expr) : Explain.RootCase :=
  let subs := e.subterms
  let bases := subs.filterMap rootBase?
  if bases.any (fun u => u.subterms.any fun a => (rootBase? a).isSome) then .nested
  else if subs.any (fun a => match a with
      | .exp b => match b with
        | .mul (.rat _) (.log _) => false
        | _ => true
      | .log u => !(bases.contains u)
      | _ => false) then .mixed
  else if bases.eraseDups.length ≥ 2 then .several
  else .single

/-- The part of the input behind a report, found in the integrand (UT-1, E: refusals phrased in terms of the
input). -/
def culprit (k : ReportKind) (e : Expr) (v : String) : Option String :=
  let subs := e.subterms
  -- the real cube root's internal factor `(u²)^(−1/3)` (`Syntax.cbrtE`) is named as typed: `∛u` (§28.17)
  let show_ (a : Expr) := match a with
    | .exp (.mul (.rat q) (.log (.zpow u 2))) =>
      if q = -1 / 3 && subs.contains (cbrtE u) then Display.uniMath s!"cbrt({printFamiliar u v})"
      else Display.uniMath (printFamiliar a v)
    | _ => Display.uniMath (printFamiliar a v)
  let find (p : Expr → Bool) := (subs.find? p).map show_
  let fracPow (a : Expr) : Bool := match a with
    | .exp (.mul (.rat q) (.log _)) => q.den ≠ 1
    | _ => false
  match k with
  | .logConst =>
    (find fun a => match a with | .exp (.mul _ (.log (.rat _))) => true | _ => false) <|>
    (find fun a => match a with | .log (.rat _) => true | _ => false)
  | .expConst => find fun a => match a with | .exp (.rat q) => q ≠ 0 | _ => false
  | .rootOverLog =>
    -- a nested root is named by its outer root (`√(x + √x)`, not `√x`); when a `∛` is inside it, whose internal form
    -- `x·(x²)^(−1/3)` would show, the `∛` is named as typed instead: "∛x inside another root"
    let cbrtIn (u : Expr) := u.subterms.find? fun b => match b with
      | .exp (.mul (.rat q) (.log (.zpow w 2))) => q = -1 / 3 && u.subterms.contains (cbrtE w)
      | _ => false
    match subs.find? (fun a => (rootBase? a).any fun u => u.subterms.any fun b => (rootBase? b).isSome) with
    | some a => match (rootBase? a).bind cbrtIn with
      | some b => some (show_ b ++ " inside another root")
      | none => some (show_ a)
    | none => find fracPow
  | .expPair => (find fun a => match a with | .exp (.mul (.rat q) (.log (.exp _))) => q.den ≠ 1 | _ => false)
  | .logPair => find fun a => match a with | .log b => b.subterms.any fracPow | _ => false
  | .undefined =>
    -- a root typed by the user (`√(x − x)`, read internally as `exp(½·log(x − x))`) is named as typed, never by its
    -- internal `log` (the lead, 2026-12-19)
    (find fun a => match a with
      | .exp (.mul (.rat q) (.log b)) => q.den ≠ 1 && (ratFn b).any (·.1 == 0)
      | _ => false) <|>
    find fun a => match a with
      | .inv b => (ratFn b).any (·.1 == 0)
      | .zpow b k => k < 0 && (ratFn b).any (·.1 == 0)
      | .log b => (ratFn b).any (·.1 == 0)
      | _ => false

/-- A report's kind: plain words, and the technical ones (meaning `ReportOut.Holds`). -/
def reportWords (k : ReportKind) (part : Option String) (rc : Explain.RootCase := .single) : String × String :=
  match k with
  | .undefined => (Explain.undefined part, "report undefined: an inverse, negative power or log has argument 0")
  | .logConst => (Explain.logConst part, "report logConst: a new constant log κ, κ ∈ ℚ (outside this route)")
  | .expConst => (Explain.expConst part, "report expConst: a new constant e^q, q ∈ ℚ (outside this route)")
  | .rootOverLog => (Explain.radical rc part, "report rootOverLog: roots need the algebraic integrator, which this version does not call")
  | .expPair => (Explain.expRelation part, "report expPair: exponentials with commensurable exponents")
  | .logPair => (Explain.logRelation part, "report logPair: logarithms related through roots")

def towerJson : {n : ℕ} → Tower n → Array Expr → List Json
  | 0, .base, _ => []
  | n + 1, .snoc T s, g => towerJson T g ++ [Json.mkObj [("t", Json.str s!"t{n + 1}"),
      ("is", Json.str (printExpr (g[n]?.getD .x))),
      ("kind", Json.str (match s with | .exp _ => "exp" | .log _ _ => "log"))]]

/-- The plain message for input the tool does not support yet. -/
def unsupportedPlain (input : String) : Unsupported → String
  | .trig f => Explain.trig f
  | .param n => Explain.param n
  | .needVar ls => Explain.needVar input ls
  | .reservedVar n => Explain.reservedVar n
  | .constRoot k t => Explain.constRoot k (Display.uniMath t)
  | .fnVar n => Explain.fnVar n
  | .imag => Explain.imag
  | .pi => Explain.pi
  | .notFunction n a => Explain.notAFunction n a
  | .notYetInput n => Explain.notYetInput n
  | .unknownName n => Explain.unknownName n
  | .latex t => Latex.message t
  | .other m => m

/-- The "Read as" clauses: the variable (when it is not `x`), the symbolic constants, the reserved constants used. -/
def readClauses (v : String) (params reserved : List String) : List String :=
  (if v = "x" then [] else [s!"integrating with respect to {v}"]) ++
  params.map (· ++ " is a constant") ++ reserved.map Explain.reservedClause

def withClauses (txt : String) (cl : List String) : String :=
  if cl.isEmpty then txt else s!"{txt}   ({"; ".intercalate cl})"

/-- The real points where `u` is zero or undefined, if they can be found (rational functions of the variable,
`log`, `exp`, products and quotients): the rational ones exactly, and the irrational ones approximately. -/
partial def zerosPoles (u : Expr) : Option (List ℚ × List ℚ) :=
  if alwaysPos u || alwaysPos (.neg u) then some ([], []) else
  match u with
  | .exp _ => some ([], [])
  | .mul a b => do
    let (r1, i1) ← zerosPoles a; let (r2, i2) ← zerosPoles b; pure (r1 ++ r2, i1 ++ i2)
  | .inv a => zerosPoles a
  | .neg a => zerosPoles a
  | .zpow a _ => zerosPoles a
  | .log w => do
    -- zero where `w = 1`, undefined where `w` is zero or undefined
    let (p, q) ← ratFn w
    let (r1, i1) := realZeros (p - q)
    let (r2, i2) ← zerosPoles w
    pure (r1 ++ r2, i1 ++ i2)
  | _ => do
    let (p, q) ← ratFn u
    let (r1, i1) := realZeros p
    let (r2, i2) := realZeros q
    pure (r1 ++ r2, i1 ++ i2)

/-- Points of the domain where the printed formula is undefined: the zeros and poles of its `log|u|` arguments that
the integrand does not exclude already (UT-1, A4). `none` when one cannot be located. -/
def formulaGaps (w : Where) (args : List Expr) : Option (List ℚ) := do
  let mut pts : List ℚ := []
  for u in args do
    let (rs, irr) ← zerosPoles u
    -- an irrational one cannot be named exactly: `none` (the generic note), with no approximate comparison (the lead,
    -- 2026-12-24: the earlier test took it as excluded when an excluded point lay within 1/10000)
    if !irr.isEmpty then none
    pts := pts ++ rs.filter fun t => w.inside t && !w.points.contains t
  pure (pts.dedup.mergeSort (· ≤ ·))

/-- A printed formula read back in the variable `v`. -/
def readIn (t v : String) : Option Expr :=
  match analyze s!"{t} d{v}" with
  | .ok i => some i.lowered.expr
  | .error _ => none

/-- The `integral` outcome. -/
def integralOutcome (base : Outcome) (v : String) (e : Expr) {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) :
    Outcome :=
  -- the integrand its existence theorem is about, in the library's proved reading (`DExpr.ofExpr`; `definedAt_ofExpr_iff`:
  -- defined exactly where `e`'s conditions hold, `val_ofExpr`: the same values)
  let base := { base with routeIntegrand := some (Risch.Printed.DExpr.ofExpr e) }
  let g := gensOf T
  -- the compact sums printed in the user's variable (they read x for every variable; the lead, 2026-12-20)
  let ex := c.roots.map (fun rs => RootSums.expand g rs v)
  -- U3b: an irreducible quartic factor split over ℚ(√d) and written out (self-checked below)
  let splitRes := (ex.flatMap (·.compact)).map fun cc =>
    match cc.degree, cc.sPolys with
    | 4, some sp => (cc, QuarticSplit.split cc.rexact sp)
    | _, _ => (cc, none)
  let quarticT := splitRes.flatMap fun (_, r) => (r.getD []).map QuarticSplit.pairTerms
  let extra0 := ex.flatMap (·.terms) ++ quarticT.flatMap (·.1)
  let compact0 := splitRes.filterMap fun (cc, r) => if r.isSome then none else some cc
  let atans0 := ex.flatMap (·.atans) ++ quarticT.flatMap (·.2)
  let G0 := sumE (antiTerms T f c ++ extra0.map fun t => (t.neg, t.term))
  let absArgs0 := (c.logs.map (fun (cu : ℚ × Lvl n) => toExpr n g cu.2) ++
    (extra0.filter (!·.positive)).map (fun (t : RootSums.Term) => t.arg)).filter fun u => !alwaysPos u
  -- U3c: a rewritten display not covered by a certificate is checked numerically; on failure, the compact form
  let rewritten := !extra0.isEmpty || !atans0.isEmpty
  let dispF : SelfCheck.Disp :=
    { terms := G0, absArgs := absArgs0, atans := atans0.map fun t => (t.neg, t.coef, t.arg),
      sums := compact0.map fun cc => (cc.rcoeffs, cc.scoeffs) }
  let selfOk := !rewritten || SelfCheck.check e dispF (SelfCheck.insideOf (whereOf e v))
  let compact := if selfOk then compact0 else
    -- fall back to the certificate's own root sums
    c.roots.map fun rs =>
      let cc : RootSums.Compact :=
        { text := rootSumText g rs v, poly := polyText ratCoef (boundFor v) (intPoly rs.R), degree := rs.R.natDegree,
          real := RealRoots.countReal rs.R }
      cc
  let extra := if selfOk then extra0 else []
  let G := if selfOk then G0 else antiderivative T f c
  let txt := printExpr G
  -- a logarithm whose argument is positive everywhere needs no |·| (UT-1 polish)
  let allArgs : List Expr := c.logs.map (fun (cu : ℚ × Lvl n) => toExpr n g cu.2) ++
    (extra.filter (!·.positive)).map (fun (t : RootSums.Term) => t.arg)
  let absArgs := allArgs.filter fun u => !alwaysPos u
  -- where each |·| matters: the zeros of its argument, through the rational function behind it (the norm for a
  -- pair of conjugate real roots)
  let absZeroArgs : List Expr := (c.logs.map (fun (cu : ℚ × Lvl n) => toExpr n g cu.2) ++
    (extra.filter (!·.positive)).map (fun (t : RootSums.Term) => t.gapArg)).filter fun u => !alwaysPos u
  let gapArgs := c.logs.map (fun (_, u) => toExpr n g u) ++ (extra.filter (!·.positive)).map (·.gapArg)
  let shown0 := printReal absArgs G v
  let atans := if selfOk then atans0 else []
  -- an answer with arctan or a compact sum is not an `Expr`: not read back, so not re-checked
  let exprOnly := compact.isEmpty && atans.isEmpty
  let x₀ := if exprOnly then closure e txt else none
  let atanText (disp : Bool) (t : RootSums.Atan) : String :=
    let arg := if disp then printFamiliar t.arg v else pr (fun _ => false) t.arg 0 false v
    match t.coef with
    | none => s!"arctan({arg})"
    | some c => s!"{pr (fun _ => false) c 2 disp v}*arctan({arg})"
  let rsTexts := compact.map (·.text)
  let join0 (disp : Bool) (a : String) : String := Id.run do
    let mut out := if G = .rat 0 then "" else a
    for t in atans do
      let tx := atanText disp t
      out := if out = "" then (if t.neg then "-" ++ tx else tx) else out ++ (if t.neg then " - " else " + ") ++ tx
    for r in rsTexts do
      out := if out = "" then r else out ++ " + " ++ r
    return if out = "" then "0" else out
  let hasBareLog := (gensOf T).any fun t => match t with | .log _ => true | _ => false
  let w := whereOf e v
  let gaps := formulaGaps w gapArgs
  let gapTxt : Option String := match gaps with
    | some [] => none
    | some ps => some (", ".intercalate (ps.map ratStrPlain))
    | none => some "the zeros of the logarithms' arguments"
  let condTxt := if w.sentence v = "" then "every real " ++ v else (w.sentence v).drop 10 |>.dropEnd 1 |>.toString
  let gapCond := match gapTxt with
    | none => "the formula is defined at every point of such an interval"
    | some t => s!"except at {v} = {t}, where the formula is undefined and the antiderivative continues across"
  -- the tight lines (the lead, 2026-12-16)
  let um := Display.uniMath
  let absZeros : Option (List ℚ × List ℚ) := absZeroArgs.foldlM (fun (acc : List ℚ × List ℚ) u => do
    let (r, i) ← zerosPoles u; pure (acc.1 ++ r, acc.2 ++ i)) ([], [])
  let absLine : List String := if absArgs.isEmpty then [] else
    match absZeros with
    | some (rs, irr) =>
      let rs := rs.filter w.inside
      let irr := irr.filter w.inside
      let pts := ((rs.dedup.map fun r => (r, ratStrPlain r)) ++ (irr.map fun r => (r, RealRoots.approx r))).mergeSort
        (fun a b => a.1 ≤ b.1)
      let pts := pts.map (um ·.2)
      if pts.isEmpty then [Explain.absGeneric] else [Explain.absAt v pts.eraseDups]
    | none => [Explain.absGeneric]
  let notes : List String :=
    absLine ++
    -- only when the printed answer really has both kinds of log (Sonnet read, A2)
    (if hasBareLog && !absArgs.isEmpty && (shown0.splitOn "log(").length > 1 then [Explain.bareLogs] else []) ++
    compact.map (fun c => Explain.rootSumLine c.degree c.real (um c.poly) (boundFor v)) ++
    (if base.obligations.isEmpty then [] else [Explain.validWhere (base.obligations.map um)]) ++
    (match gaps with | some (_ :: _) => [Explain.gapsAt v ((gaps.getD []).map (um ∘ ratStrPlain))] | _ => []) ++
    (match gaps with
      | none => ["The formula may be undefined at isolated points where a logarithm's argument is 0; take the limit there."]
      | _ => []) ++
    (if selfOk then [] else ["The written-out form failed the tool's own numerical check, so the compact form is shown."]) ++
    [if x₀.isSome then Explain.provedShort else Explain.provedCompact]
  let caveats : List String :=
    (if exprOnly then [] else
      ["the display is rewritten from the certificate's form (arctangents, roots written out); the rewriting is not checked again"]) ++
    (if exprOnly && x₀.isNone then
      ["integrateC did not accept the printed antiderivative: display only"] else []) ++
    (if absArgs.isEmpty then [] else
      ["log|u| is the real form (realForm_cross_unconditional); the checked form uses log u"])
  -- cosh/sinh (§20.1): only for a hyperbolic integrand, and kept only if the rewritten text passes the closure check
  let hyp := ["sinh(", "cosh(", "tanh(", "coth(", "sech(", "csch("].any fun f =>
    ((base.integrand.getD "").splitOn f).length > 1
  let hypText : Option String := if hyp && exprOnly && absArgs.isEmpty then Hyperbolic.rewrite G v else none
  let hypChecked : Option (String × ℚ) := hypText.bind fun t => (closure e (if v = "x" then t else t)).map (t, ·)
  -- the |…| notes and "logs without |…|" go under --details (the lead, 2026-12-23)
  let detailFacts : List String := absLine ++
    (if hasBareLog && !absArgs.isEmpty && (shown0.splitOn "log(").length > 1 then [Explain.bareLogs] else [])
  -- U3: a rational integrand defined on the whole line with root sums: the display from a certificate the
  -- library's checker accepts (`integrateExpr_lineQ`), so the printed arctangent form is proved
  let certified := Rioboo.certify e c v (w.sentence v = "")
  match certified with
  | some cert =>
    let baseE := antiderivative T f c
    let baseArgs := (c.logs.map fun (cu : ℚ × Lvl n) => toExpr n g cu.2).filter fun u => !alwaysPos u
    let baseS := if baseE = .rat 0 then "" else printReal baseArgs baseE v
    let shown := cert.rootText.foldl (fun acc (neg, t) =>
      if acc = "" then (if neg then "-" ++ t else t) else acc ++ (if neg then " - " else " + ") ++ t) baseS
    -- the same form as a tree, term by term as `shown` writes it (the final check's comparison, the lead's rule 3)
    let termD : Option Expr × String × Expr → Risch.Printed.DExpr := fun (c, k, a) =>
      let fn : Risch.Printed.DExpr := match k with
        | "atan" => .arctan (exprToDAbs [] a)
        | "logabs" => .log (.abs (exprToDAbs [] a))
        | _ => .log (exprToDAbs [] a)
      match c with | some c => .mul (exprToDAbs [] c) fn | none => fn
    let shownD : Option Risch.Printed.DExpr := cert.rootParts.foldl (fun acc (neg, c, k, a) =>
      let t := termD (c, k, a)
      match acc with
      | none => some (if neg then .neg t else t)
      | some s => some (.add s (if neg then .neg t else t))) (if baseE = .rat 0 then none else some (exprToDAbs baseArgs baseE))
    { base with
      verdict := "integral", display := some (if shown = "" then "0" else shown),
      -- the certificate's theorem (`integrateExpr_lineQ`) is about this printed arctangent form
      theoremForm := some (if shown = "" then "0" else shown),
      -- a zero non-log part is dropped (the lead, 2026-12-18: not "0 + Σ…")
      answer := some (let rs := " + ".intercalate (c.roots.map (rootSumText g · v))
        let bT := pr (fun _ => false) baseE 0 false v
        if c.roots.isEmpty then bT else if baseE = .rat 0 then rs else bT ++ " + " ++ rs),
      checked := true, sample := none, answerExpr := some G, asciiForm := none,
      notes := [Explain.provedShort], holds := w.line v, main := some { rLineQ with thm := cert.theorem_ },
      -- a route's proposal about the certificate's form (`shownD`, built from the same pieces as the text)
      claim := { kind := .routeProved }, detailNotes := detailFacts,
      also := [rExprInt, { rCross with cond := s!"{condTxt}; {gapCond}" }],
      caveats := [s!"the display is the real form read off a {cert.how}"],
      certificate := Json.mkObj [("tower", Json.arr (towerJson T g).toArray),
        ("non_log_part", Json.str (printExpr (toExpr n g c.v))),
        ("log_terms", Json.arr (c.logs.map fun (q, u) =>
          Json.arr #[Json.str (toString q), Json.str (printExpr (toExpr n g u))]).toArray),
        ("root_sum_terms", Json.arr ((c.roots.map (rootSumText g)).map Json.str).toArray),
        ("display_check", Json.str cert.how)] }
  | none =>
  match hypChecked with
  | some (t, x₁) =>
    { base with
      verdict := "integral", display := some t, answer := some t, checked := true, sample := some x₁,
      -- the rewritten text itself was read back and re-checked (`closure`): the theorem is about it
      theoremForm := some t,
      -- the expression re-checked is the rewritten text's own (`:as ascii` reads back to it)
      answerExpr := some ((readIn t v).getD G), asciiForm := some t, notes := [Explain.provedShort], holds := w.line v,
      -- a route's proposal: the theorem is about the text `t`, read back (`closure`); its tree as the tool reads it
      claim := { kind := .routeProved }, detailNotes := detailFacts,
      -- the expression the re-check (`closure`) proved: `t` read back by the engine's reader
      main := some rExprInt,
      also := [{ rCross with cond := s!"{condTxt}; {gapCond}" },
               { rCrossInt with cond := "for a, b in such an interval (values of definite integrals: a later version)" }],
      caveats := ["the display writes the certificate's exponentials as cosh and sinh; the printed text was read back and re-checked"],
      certificate := Json.mkObj [("tower", Json.arr (towerJson T g).toArray),
        ("non_log_part", Json.str (printExpr (toExpr n g c.v))),
        ("log_terms", Json.arr (c.logs.map fun (q, u) =>
          Json.arr #[Json.str (toString q), Json.str (printExpr (toExpr n g u))]).toArray),
        ("root_sum_terms", Json.arr ((c.roots.map (rootSumText g)).map Json.str).toArray)] }
  | none =>
  let answerT : String := if exprOnly then join0 false (pr (fun _ => false) G 0 false v) else
      let base := pr (fun _ => false) (antiderivative T f c) 0 false v
      let rs := c.roots.map (rootSumText g · v)
      if rs.isEmpty then base else (if antiderivative T f c = .rat 0 then "" else base ++ " + ") ++ " + ".intercalate rs
  { base with
    verdict := "integral"
    display := some (join0 true shown0)
    -- re-checked (`x₀`): the printed formula's own tree `G` (read back from `txt`) is what `integrateC` proved, shown
    -- with log|u| (`realForm_cross_unconditional`); otherwise the theorem is about the certificate's form (`answer`)
    theoremForm := some (if x₀.isSome then join0 true shown0 else answerT)
    -- ADR 0077 B2: the re-checked printed formula is the theorem's (template 1); otherwise the form shown rewrites the
    -- certificate's form (template 2). A display with sums over roots is exempt from the final check: say what was done
    -- a route's proposal when re-checked; the re-checked text is `txt` (no |·|), so the final check decides
    -- the expression the re-check (`closure`) proved: `txt` read back by the engine's reader, with log u as in `txt`
    -- (`integrateC_hasDerivAt_all` is about that tree, where u > 0; a displayed log|u| is not that tree, so it goes to
    -- ADR 0078's checker; analytic, 2026-12-24)
    claim := if x₀.isSome then { kind := .routeProved } else
      { kind := .otherForm,
        sumNote := if compact.isEmpty then none else
          some (" ".intercalate (compact.map fun c => Explain.rootSumLine c.degree c.real (um c.poly) (boundFor v))),
        otherwise := if compact.isEmpty then none
          else if rewritten && selfOk then some "Its written-out terms were evaluated numerically and checked at sample points."
          else some "The form shown was not checked numerically." }
    detailNotes := detailFacts
    facts := if selfOk then [] else ["The written-out form failed the tool's own numerical check, so the compact form is shown."]
    -- the checked form is the certificate's own (UT-2: the rewritten display was shown under "checked form")
    -- in the user's variable (`txt`, in x, stays the closure check's input: it is read back in x)
    answer := some answerT
    checked := x₀.isSome
    sample := x₀
    answerExpr := some G
    asciiForm := if exprOnly then some (pr (fun _ => false) G 0 false v) else none
    notes := notes
    holds := w.line v
    main := some rExprInt
    -- the interval reading is about the printed formula only when that is the re-checked tree's printing
    also := [{ (if x₀.isSome then rCross else rCrossRw) with cond := s!"{condTxt}; {gapCond}" },
             { rCrossInt with cond := "for a, b in such an interval (values of definite integrals: a later version)" }]
    caveats := caveats
    certificate := Json.mkObj [("tower", Json.arr (towerJson T g).toArray),
      ("non_log_part", Json.str (printExpr (toExpr n g c.v))),
      ("log_terms", Json.arr (c.logs.map fun (q, u) =>
        Json.arr #[Json.str (toString q), Json.str (printExpr (toExpr n g u))]).toArray),
      ("root_sum_terms", Json.arr ((c.roots.map (rootSumText g)).map Json.str).toArray)] }

/-- `w` written for the placeholder variable `ŧ` in a printed formula: `2ŧ` becomes `2·tan(x/2)`. -/
def substVar (txt w : String) : String := Id.run do
  let mut out := ""
  let mut prev : Char := ' '
  for c in txt.toList do
    if c == 'ŧ' then
      out := out ++ (if prev.isDigit || prev == ')' then "·" else "") ++ w
    else out := out.push c
    prev := c
  return out

/-- `r·v` written as in textbooks: `x`, `2x`, `x/2`, `3x/2`, `−x/2`. -/
def linText (r : ℚ) (v : String) : String :=
  let a := r.num.natAbs
  let core := (if a == 1 then v else s!"{a}{v}") ++ (if r.den == 1 then "" else s!"/{r.den}")
  if r < 0 then "−" ++ core else core

/-- `c·π` as text, `c` printed by `qdExpr` (`2/√3` → `2π/√3`, `3/4` → `3π/4`, `1` → `π`). -/
def piText (cs0 : String) : String :=
  let cs := if cs0.startsWith "(" && cs0.endsWith ")" then ((cs0.drop 1).dropEnd 1).toString else cs0
  match cs.splitOn "/" with
  | [n] => if n == "1" then "π" else if n.any (· == '√') then s!"{n}·π" else s!"{n}π"
  | [n, d] =>
    let num := if n == "1" then "π" else if n.any (· == '√') then s!"{n}·π" else s!"{n}π"
    s!"({num}/{d})"
  | _ => s!"({cs})·π"

/-- U4: a trig answer's text in input syntax, when it has one: the ASCII form parses back, and it uses only
functions the input accepts (no `floor`, `|…|` or root sums; `arctan` is input since ADR 0076 §13). -/
def trigAscii (d : String) : Option String :=
  let a := Display.asciiText d
  if ["floor", "|", "Σ", "sum"].any (fun w => (a.splitOn w).length > 1) then none
  else match Risch.Tool.parse a with
    | .ok _ => some a
    | .error _ => none

/-- **A display's text in input syntax** (`--format=ascii`, `:as ascii`), when it has one: its ASCII text, if that uses
only what the input syntax reads (no `floor`, `|…|`, root sums or `RootOf`; `arctan` is input since ADR 0076 §13),
parses back, and agrees with the display at the round-trip sample points (`RoundTrip.displayOk`, at least three
defined). Untrusted text; the round trip is its check. -/
def asciiOf (d : String) (v : String) : Option String :=
  let a := Display.asciiText d
  if ["floor", "|", "Σ", "sum", "RootOf"].any (fun w => (a.splitOn w).length > 1) then none
  else match Risch.Tool.parse a with
    | .ok _ => if RoundTrip.displayOk d a v then some a else none
    | .error _ => none

/-- **UR (ADR 0070 §27.5 item 1).** `true` only if the trig integrand `e` is **defined** at `x₀ = π/q`, where
`tan(qx/2)` is undefined: every `nonzero` condition `a` of `e` (an inverse's or a negative power's base) has the normal
form `[(0, c)]`, `c ∈ ℚ(i)(u)` with `u = e^{iqx}`, and `c`'s reduced numerator is nonzero at `u = e^{iπ} = −1`.
`trig_floor` assumes exactly this (`KHypsK`'s `hnz`) at every real point. The points `x = (2k+1)π/q` all have
`u = −1`, so one point covers them; the other real points are `e_t`'s, covered by "every real t". A bounded but
undefined integrand (a removable singularity, `sin(x)^2/(1+cos(x))` at `π`) fails, as it must: `trig_floor` does
not apply there. Exact; conservative (`false` with a radicand or when a normal form is missing); untrusted: it only
decides whether the tool may claim the whole line and cite `trig_floor`. -/
def definedAtPoles (q : ℚ) (e : Risch.M2I.ExprK Risch.Trig.QI) : Bool :=
  (Risch.Trig.radicandK e).isNone &&
    e.conditions.all fun
      | .nonzero a =>
        match Risch.Trig.nf q (.cst 1) a with
        | some [(0, c)] => ((show Risch.Frac Risch.Trig.QI from c).1.num.eval (-1)) != 0
        | _ => false
      | _ => true

/-- The routed run's producers: the Lean ports `g0`, `sub`, `sq` (§14.6), `g0k` and the Hyp family `hyp`, `hypB`,
`hypK` (§14.7, §14.9–14.10); G0-F/GC (U6b) give no offer yet. -/
def routedProducers : Route.Producers × Route.Producers2 :=
  (⟨Prod.g0, Prod.sub, Prod.hyp⟩, ⟨Prod.g0k, Prod.hypB, Prod.hypK, Prod.sq⟩)

/-- ADR 0076 Q4: the ℚ(i) transcendental route's answer as an outcome (route `runQ`; `Tool/QIRoute.lean`). -/
def qiOutcome (base : Outcome) (o : QIRoute.Out) : Outcome :=
  { base with verdict := o.verdict, route := "runQ", display := o.display, provedForm := o.provedForm,
              notes := o.notes, plainReason := o.plainReason, reason := o.reason, main := o.main, also := o.also,
              holds := if o.holds = "" then base.holds else o.holds, detailNotes := o.detailNotes,
              displayFrom := o.displayFrom, checked := o.checked,
              -- `checkT`/`checkQ` passed: their theorem is about the printed tree; otherwise the proved form
              theoremForm := if o.checked then o.display else o.provedForm,
              claim := o.claim, facts := o.facts,
              sentenceForms := base.sentenceForms ++ o.sentenceForms, setWit := o.setWit }

/-- The integrand as typed has a trigonometric divisor (`sec`, `csc`, `tan`, `cot`, or an inverse or negative power of
`sin`/`cos`): it may be undefined at isolated points, also where the lowering simplified a part away (`u⁰`, `u/u`). -/
partial def typedTrigDivisor : Src → Bool
  | .app f a => ["sec", "csc", "tan", "cot"].contains f || typedTrigDivisor a
  | .div a b => isTrig b || typedTrigDivisor a || typedTrigDivisor b
  | .pow a b => (isTrig a && (match b with | .neg _ => true | .num "0" => true | _ => false)) ||
      typedTrigDivisor a || typedTrigDivisor b
  | .add a b | .sub a b | .mul a b => typedTrigDivisor a || typedTrigDivisor b
  | .neg a | .paren a | .call _ a => typedTrigDivisor a
  | _ => false
where
  isTrig : Src → Bool
    | .app f _ => ["sin", "cos", "tan", "cot", "sec", "csc"].contains f
    | .paren a => isTrig a
    | .pow a _ => isTrig a
    | .mul a b => isTrig a || isTrig b
    | _ => false

/-- **U4: a trigonometric input** through the library's trig route (`routeTrig3`; since U6 with the Lean producers). The answer on a
rational `e_t` whose real form is certified on the whole line is printed as `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`
(`trig_floor`). -/
def trigOutcome (s : String) (src : Src) (v : String) (params reserved : List String) : Outcome :=
  let base : Outcome :=
    { input := s
      readAs := some (readText s src)
      readNotes := readClauses v params reserved
      route := "routeTrig3"
      verdict := ""
      var := v
      integrand := some (readSrcText src) }
  let scope := Explain.trigScope v
  if !params.isEmpty then
    { base with
      verdict := "unsupported"
      plainReason := some (Explain.trigParams s)
      reason := some "trig with parameters" } else
  -- ADR 0076 §16: an input with arcsin or arccos is `ArcRoute`'s (answered there, or its scope sentence)
  match ArcRoute.route? src v with
  | some q => qiOutcome base q
  | none =>
  match Trig.lowerK v src with
  | .error u =>
    -- ADR 0076 Q4: where the trig route has no answer, the ℚ(i) route (`QIRoute.route?`; `none` keeps this outcome)
    match QIRoute.route? src v with
    | some q => qiOutcome base q
    | none =>
    { base with
      verdict := "unsupported"
      plainReason := some (unsupportedPlain s u)
      reason := some u.msg }
  | .ok e =>
  -- U6 (§14.5 item 9): the route's producers are the radical routes' Lean producers (`routedProducers`); its readings
  -- (`routeTrig3_notElementary`, `routeTrig3_integral`) hold for any producers
  match Risch.Trig.routeTrig3 routedProducers.1 routedProducers.2 e with
  | .noRoute =>
    -- ADR 0076 Q4: as at `lowerK`'s error above
    match QIRoute.route? src v with
    | some q => qiOutcome base q
    | none =>
    { base with
      verdict := "unsupported"
      plainReason := some scope
      reason := some "toTrig: no trig problem" }
  | .routed p _ r =>
    match r.verdict with
    | some false =>
      { base with
        verdict := "notElementary"
        notes := [Explain.notElemShort, Explain.elemDef, Explain.provedShort]
        claim := { kind := .notElem }, detailNotes := [Explain.elemDef]
        main := some rTrigNE }
    | none =>
      { base with
        verdict := "refused"
        plainReason := some Explain.internal
        reason := some "the trig route gave no verdict" }
    | some true =>
      let notShown : Outcome :=
        { base with
          verdict := "unsupported"
          plainReason := some ("This integral has an elementary antiderivative (proved in Lean), but this version " ++
            "cannot print it yet.")
          reason := some "trig: answer shape not printed"
          main := some rTrigInt }
      match r with
      | .base (.base (.direct (.ran _ o _ (.integral c _)))) =>
        if o.n != 0 || p.q ≤ 0 then notShown else
        let tOut := integralOutcome { base with var := "ŧ" } "ŧ" p.et o.T o.top c
        -- UR (the lead, 2026-12-17; ADR 0070 §27.5 item 1): `trig_floor` assumes the x-integrand defined at every
        -- real point. "Every real t" misses `x = (2k+1)π/q`, where `t = tan(qx/2) = −i(u−1)/(u+1)` is infinite
        -- (`u = −1`): `definedAtPoles` checks those points exactly.
        -- the real form is continuous on ℝ: certified on the whole line, or with no root sums at all and holding
        -- for every real t, and the integrand defined where tan(qx/2) is undefined
        let whole := definedAtPoles p.q e && ((tOut.main.map (·.thm)) == some rLineQ.thm ||
          (c.roots.isEmpty && tOut.holds == "Holds for every real ŧ."))
        let perO : Option (ℚ × Rioboo.QD) := if c.roots.isEmpty then some (1, (0, 0)) else Rioboo.periodOverPi p.et c
        let half := linText (p.q / 2) v
        let tanT := s!"tan({half})"
        let qx := linText p.q v
        match tOut.display with
        | none => notShown
        | some H0 =>
          if H0.any (· == 'Σ') then notShown else
          -- the rational part back in sin and cos of multiples of qx, when its denominator is a power of 1 + t²
          -- (checked numerically; otherwise it stays in tan(qx/2))
          let Vx := toExpr o.n (gensOf o.T) c.v
          let Vtxt := printReal [] Vx "ŧ"
          let H : String := match ratFn Vx with
            | some (N, D) =>
              match TrigBack.back N D with
              | some f =>
                if Vtxt == "0" || !H0.startsWith Vtxt || !TrigBack.check Vx f then H0 else
                let rest := (H0.drop Vtxt.length).toString.trimAscii.toString
                let trigT := TrigBack.text f (fun r => linText r v) p.q
                if f.terms.isEmpty then (if rest.startsWith "+ " then (rest.drop 2).toString else rest)
                else if rest == "" then trigT else trigT ++ " " ++ rest
              | none => H0
            | none => H0
          let d := (perO.map (·.1)).getD 1
          let per0 := (perO.map (·.2)).getD (0, 0)
          -- `c·arctan(t)` written `c·(q/2)·x`: exact with the ⌊…⌋ term on the whole line
          -- (`arctan(tan y) + π·⌊(2y + π)/(2π)⌋ = y` where `cos y ≠ 0`); on each interval they differ by a constant
          let (H, per) := match Rioboo.rationalAtanT p.et c with
            | some (cq, txt) =>
              -- the term `txt` ("+ c*arctan(ŧ)" or "- c*arctan(ŧ)") is removed exactly, also when it is H's first
              -- term (no sign before it); if it is not found, nothing is collapsed (the lead, 2026-12-22: the term
              -- was kept while the linear term was added, so ∫ (−cos 3x)⁰ dx printed x + (2/3)·arctan(tan(3x/2)))
              let core := (txt.drop 2).toString
              let neg := txt.startsWith "- "
              let found : Option String :=
                if (H.splitOn txt).length > 1 then some (H.replace txt "").trimAscii.toString
                else if !neg && H.startsWith core then some (H.drop core.length).toString.trimAscii.toString
                else if neg && H.startsWith ("-" ++ core) then some (H.drop (core.length + 1)).toString.trimAscii.toString
                else if neg && H.startsWith ("−" ++ core) then some (H.drop (core.length + 1)).toString.trimAscii.toString
                else none
              if found.isNone then (H, per0) else
              if per0.2 == 0 || !whole then
                let rest := found.getD ""
                let rest := if rest.startsWith "+ " then (rest.drop 2).toString else rest
                let lin := cq * p.q / 2
                let lin1 := linText |lin| v
                -- the linear term first, as in textbooks
                let first := if lin < 0 then "−" ++ lin1 else lin1
                let restS := if rest == "" then "" else
                  if rest.startsWith "−" then " − " ++ (rest.drop 1).toString
                  else if rest.startsWith "- " || rest.startsWith "+ " then " " ++ rest else " + " ++ rest
                (first ++ restS, (per0.1 - cq, per0.2))
              else (H, per0)
            | none => (H, per0)
          -- U4b: back in sin and cos of qx (half-angle identities); shown only if DispCheck accepts it
          -- U4c: with one root term `c·arctan(t)` and nothing else, that term is `(c·q/2)·x` on each interval (a
          -- constant apart), so the rest is rewritten and the linear term joins it: positive first, negative last
          -- U4c (the lead, 2026-12-17): the root sums' only terms are `c·arctan(t)`, `t = tan(θ)`, `θ = qx/2` (read
          -- exactly from their expansion); with `arctan(tan θ) = θ − π·⌊θ/π + 1/2⌋` each is `c·θ − c·π·⌊(qx + π)/(2π)⌋`.
          -- `cq` is the sum of their coefficients.
          let atanOnly : Option ℚ :=
            if c.roots.isEmpty then some 0 else
            let ex := c.roots.map (RootSums.expand (gensOf o.T))
            if ex.any (fun x => !x.terms.isEmpty || !x.compact.isEmpty) then none else
            (ex.flatMap (·.atans)).foldlM (fun acc a =>
              match a.arg, a.coef with
              | .x, none => some (acc + (if a.neg then -1 else 1))
              | .x, some (.rat k) => some (acc + (if a.neg then -k else k))
              | _, _ => none) 0
          let restO : Option String :=
            let g := gensOf o.T
            let logs := c.logs.filterMap fun (a, u) => (ratFn (toExpr o.n g u)).map fun (N, D) => (a, N, D)
            if logs.length != c.logs.length then none else
            (ratFn Vx).bind fun V => TrigSinCos.rewrite (fun r => linText r v) p.q tanT V logs
          let withLin (lin : ℚ) : Option String :=
            if lin == 0 then restO else
            let linT := linText |lin| v
            match restO with
            | none => none
            | some r =>
              if lin > 0 then some (linT ++ (if r.startsWith "−" then " − " ++ (r.drop 1).toString else " + " ++ r))
              else some (r ++ " − " ++ linT)
          -- the sin/cos form with the linear term `cq·θ`, and the same with its floor correction (exactly the proved
          -- form's value); which one is shown is decided by the jump check
          let sc : Option String := atanOnly.bind fun cq => withLin (cq * p.q / 2)
          let scFloor : Option String := atanOnly.bind fun cq =>
            if cq == 0 then none else
            (withLin (cq * p.q / 2)).bind fun s0 =>
              (Rioboo.qdExpr 1 (-cq, 0)).map fun (neg, ce) =>
                s0 ++ (if neg then " − " else " + ") ++ piText (printFamiliar ce v) ++ s!"·⌊({qx} + π)/(2π)⌋"
          if whole then
            if perO.isNone then notShown else
            let perTextOf (pr : Rioboo.QD) : Option String :=
              if pr == (0, 0) then none else
              match Rioboo.qdExpr d pr with
              | some (neg, ce) =>
                some ((if neg then "− " else "+ ") ++ piText (printFamiliar ce v) ++ s!"·⌊({qx} + π)/(2π)⌋")
              | none => none
            let perTxt : Option String := perTextOf per
            -- the formula the theorem is about (the lead, 2026-12-23): `trig_floor`'s (or R2Q-T's)
            -- H(tan(qx/2)) + P·⌊…⌋ with the route's own printed real form `H0` and period `per0`, before the sin/cos
            -- rewrite (`TrigBack`, checked numerically) and the arctangent collapse
            let thmText := substVar H0 tanT ++ ((perTextOf per0).map (" " ++ ·)).getD ""
            -- U4b: with no ⌊…⌋ term, the sin/cos form when DispCheck accepts it; the proved tan form under --details
            let tform := substVar H tanT
            let shown : Option String := if perTxt.isSome then none else
              match sc with
              | some s' =>
                if DispCheck.wholeLineOk s' tform src v p.q then some s' else none
              | none => none
            let dtext := shown.getD tform ++ (perTxt.map (" " ++ ·)).getD ""
            -- a display that is not the theorem's formula is worded as that form rewritten, checked numerically,
            -- with the theorem's formula under --details
            let rewritten := dtext != thmText
            let floorR : Reading := if c.roots.isEmpty then (if rewritten then rTrigFloorRw else rTrigFloor)
              else (if rewritten then rTrigFloorCheckedRw else rTrigFloorChecked)
            -- the stopgap runs after the run, when time allows (`stopgapPass`); here it is only marked
            let asPrinted : Option TrigProved.By := none
            { base with
              verdict := "integral"
              display := some dtext
              sgKind := if rewritten || perTxt.isSome then some true else none
              sgSrc := some src
              asciiForm := trigAscii dtext
              provedForm := if rewritten then some thmText else none
              theoremForm := some (if asPrinted.isSome then dtext else thmText)
              displayFrom := if rewritten && asPrinted.isNone then "rewrite" else ""
              checked := true
              holds := s!"Holds for every real {v}."
              -- the ⌊…⌋ note only when the printed formula has that term (none after a collapse to a linear term)
              notes := (if perTxt.isSome then [s!"Where tan({half}) is undefined (cos({half}) = 0), the formula's " ++
                  "value is its limit; the ⌊…⌋ term keeps it continuous."]
                else if dtext.contains tanT then
                  [s!"Where tan({half}) is undefined (cos({half}) = 0), the formula's value is its limit."]
                else []) ++
                [if asPrinted.isSome then QIRoute.noteCheckT else if rewritten then QIRoute.noteNumeric
                  else Explain.provedShort]
              -- ADR 0077 B2: the theorem's own form (template 1; with tan(qx/2) or ⌊…⌋ its limit is taken where
              -- tan(qx/2) is undefined: the lead's sentence for example 6), or a rewrite of it (template 2; "The form
              -- shown holds wherever it is defined" unless it is proved defined everywhere)
              -- the sentence is based on the input as typed (the lead, 2026-12-23): an integrand with a trigonometric
              -- divisor (sec, csc, tan, cot, 1/sin, 1/cos …) may be undefined at points the lowering simplified away
              -- (u⁰, u/u), so "every real x" becomes "on each interval where the integrand is defined" there
              claim := let cautious := typedTrigDivisor src
                if !rewritten then
                  let lim := perTxt.isSome || dtext.contains tanT
                  { kind := .routeProved, where_ := if cautious then .integrandDefined else .everywhere, limitTaken := lim,
                    quals := if lim then [s!"taking the formula's limit where tan({half}) is undefined"] else [] }
                else { kind := .otherForm, where_ := if cautious then .integrandDefined else .everywhere,
                       formMayBeUndefined := !TrigProved.shownDefinedEverywhere v dtext }
              -- with a certificate, R2Q-T (its H is the printed real form); with no root sums, A6d-1b's trig_floor;
              -- a rewrite cites their variants (the proved form under --details); proved as printed: the checker's
              -- theorem first
              main := some (match asPrinted with
                | some .viaT => rDispT
                | some (.viaQ _) => rDispQ
                | none => floorR)
              also := (if asPrinted.isSome then [floorR] else []) ++ [rTrigInt] }
          else
            -- real singularities (the lead, 2026-12-16): the formula on each interval, checked numerically; an
            -- antiderivative is proved to exist on each interval (A6d-C); never "Proved in Lean" for the formula
            let disp0 := substVar H tanT
            -- the sin/cos form without the floor term if it does not jump; else with it, if that does not jump
            let ok (s' : String) : Bool := DispCheck.check s' src v && (DispCheck.jumps s' src v p.q).isEmpty
            let disp := match sc, scFloor with
              | some s', _ =>
                if s'.length ≤ disp0.length && ok s' then s' else
                match scFloor with
                | some sf => if ok sf then sf else
                  if s'.length ≤ disp0.length && DispCheck.check s' src v then s' else disp0
                | none => if s'.length ≤ disp0.length && DispCheck.check s' src v then s' else disp0
              | none, _ => disp0
            if !DispCheck.check disp src v then
              { notShown with plainReason := some ("This integral has an elementary antiderivative (proved in Lean), " ++
                "but this version could not check a printed form of it.") }
            else
            -- U4c (the lead, 2026-12-17): a formula that jumps where tan(qx/2) is undefined but the integrand is
            -- continuous is not an antiderivative across that point. Add the ⌊…⌋ term when it removes every jump
            -- (checked numerically, like the formula), else say where the formula jumps.
            let (disp, jumpy) : String × Bool :=
              if (DispCheck.jumps disp src v p.q).isEmpty then (disp, false) else
              let fl : Option String :=
                if per == (0, 0) then none else
                match Rioboo.qdExpr d per with
                | some (neg, ce) =>
                  some ((if neg then "− " else "+ ") ++ piText (printFamiliar ce v) ++ s!"·⌊({qx} + π)/(2π)⌋")
                | none => none
              match fl with
              | some f =>
                let d2 := disp ++ " " ++ f
                if DispCheck.check d2 src v && (DispCheck.jumps d2 src v p.q).isEmpty then (d2, false) else (disp, true)
              | none => (disp, true)
            -- the stopgap runs after the run, when time allows (`stopgapPass`); here it is only marked
            let asPrinted : Option TrigProved.By := none
            { base with
              sgKind := if disp.contains "⌊" then none else some false
              sgSrc := some src
              verdict := "integral"
              display := some disp
              asciiForm := trigAscii disp
              checked := asPrinted.isSome
              theoremForm := if asPrinted.isSome then some disp else none
              -- with tan(qx/2) gone from the display (U4b), the points where it is undefined no longer split intervals
              holds := (if disp.contains "⌊" then "Holds on each interval where the integrand is defined (C may differ " ++
                  s!"on each); where tan({half}) is undefined, the formula's value is its limit."
                else if disp.contains tanT then s!"Holds on each interval where tan({half}), the integrand and the " ++
                  "formula are defined (C may differ on each)."
                else "Holds on each interval where the integrand and the formula are defined (C may differ on each).")
              notes := (if disp.any (· == '|') then ["The |…| keeps each logarithm real where its argument is negative."]
                  else []) ++
                (if jumpy then [s!"This formula jumps where cos({half}) = 0, although the integrand is continuous " ++
                  "there: it is an antiderivative only between those points (C changes across each)."]
                else if disp.contains "⌊" then ["The ⌊…⌋ term keeps the formula continuous where tan(" ++ half ++
                  ") is undefined."]
                else []) ++
                [if asPrinted.isSome then QIRoute.noteCheckT else Explain.existsChecked]
              -- ADR 0077 B2: template 3, on each interval where tan(qx/2) (when the formula has it) and the integrand
              -- are defined; the jump and limit notes stay as facts (the |…| note goes under --details)
              claim := { kind := .existsOnly,
                         perInterval := true,
                         where_ := if disp.contains tanT && !disp.contains "⌊" then
                             .clause s!"on each interval where tan({half}) and the integrand are defined"
                           else .integrandDefined }
              facts := (if jumpy then [s!"This formula jumps where cos({half}) = 0, although the integrand is continuous " ++
                  "there: it is an antiderivative only between those points (C changes across each)."]
                else if disp.contains "⌊" then [s!"Where tan({half}) is undefined, the formula's value is its limit; " ++
                  "the ⌊…⌋ term keeps it continuous."]
                else [])
              detailNotes := if disp.any (· == '|') then [Explain.absGeneric] else []
              main := some (match asPrinted with
                | some .viaT => rDispT
                | some (.viaQ _) => rDispQ
                | none => rTrigCross)
              also := (if asPrinted.isSome then [rTrigCross] else []) ++ [rTrigInt] }
      | _ => notShown

/-! ## U5: symbolic constants (ADR 0070 §8.2) -/

/-- The two sample sets (D7): the benchmark's values, and a negative one (the lead: sign-dependent answers are checked
at a negative value too). Names the design lists get their values; any other parameter gets one by position. -/
def paramSamples (ps : List String) : List (List (String × ℚ)) :=
  let pos : List (String × ℚ) := [("a", 7/5), ("b", 3/2), ("c", 5/2), ("n", 5/3)]
  let neg : List (String × ℚ) := [("a", -3/4), ("b", -2/3), ("c", -5/3), ("n", -1/3)]
  let pick (tbl : List (String × ℚ)) (fallback : ℕ → ℚ) : List (String × ℚ) :=
    ps.zipIdx.map fun (n, i) => (n, (tbl.lookup n).getD (fallback i))
  [pick pos (fun i => (7 + 2 * i : ℚ) / 5), pick neg (fun i => -(3 + 2 * i : ℚ) / 4)]

/-- **D5: the excluded values**, from the parametric coefficients' denominators. A denominator in one parameter: its
rational roots (`a = 0`), re-run as special answers, and a factor without a rational root as an equation
(`a^2 - 2 = 0`); a denominator in several parameters: the equation (`a + b = 0`), not re-run. -/
def paramExcluded (ps : List String) (dens : List Risch.FF.SP) : List String × List (String × ℚ) := Id.run do
  let ns := ps.toArray
  let mut texts : List String := []
  let mut vals : List (String × ℚ) := []
  for d in dens do
    let vars := ((Param.spMonos d).flatMap fun (_, m) => m.map (·.1)).eraseDups
    match vars with
    | [] => pure ()
    | [i] =>
      let name := ns[i]?.getD s!"c{i}"
      let p := Param.spPoly1 d
      let roots := Risch.Poly.fastRationalRoots p
      for q in roots do
        if !vals.contains (name, q) then
          vals := vals ++ [(name, q)]
          texts := texts ++ [s!"{name} = {ratStrPlain q}"]
      let rest := Risch.Poly.deflateRoots p roots
      if rest.natDegree > 0 then
        let t := polyText ratCoef name rest ++ " = 0"
        if !texts.contains t then texts := texts ++ [t]
    | _ =>
      match Param.spMonos d with
      | [(_, m)] =>
        -- one monomial in several parameters (`4ab`): zero exactly when one of them is; each is re-run at 0
        for i in (m.map (·.1)).mergeSort (· ≤ ·) do
          let name := ns[i]?.getD s!"c{i}"
          if !vals.contains (name, 0) then
            vals := vals ++ [(name, 0)]
            texts := texts ++ [s!"{name} = 0"]
      | ms =>
        -- the equation, its integer content divided out
        let g := ms.foldl (fun acc (c, _) => Int.gcd acc c) 0
        let t := Param.monosText ns ((Param.sortedMonos d).map fun (c, mon) => (c / (max g 1 : ℕ), mon)) ++ " = 0"
        if !texts.contains t then texts := texts ++ [t]
  return (texts, vals)

/-- `A² + B²` (an arctan pair's log argument, `P² + Q²`), as the printer's tree has it. -/
def isSumSq : Expr → Bool
  | .add (.mul a b) (.mul c d) => a == b && c == d
  | .add (.zpow _ 2) (.zpow _ 2) => true
  | _ => false

/-- ADR 0073's excluded factors (each `≠ 0` in the claim), when `checkDAll` accepts the witness. -/
def locFactorsOf {k n : ℕ} (w : Risch.Loc.DWit k) (T : TowerK (Risch.FF.FQ k) n) (top : LvlK (Risch.FF.FQ k) n)
    (c : Risch.S2.TowerIntegralCertK T top) (ns : Param.ParamNames) : Option (List String) :=
  if Risch.Loc.checkDAll w T top c then some ((Risch.Loc.Print.conditionFactors w.D).map (Param.spText ns)) else none

/-- **ADR 0073's status line** for a parametric `integral` answer: the claim with the exclusion factors (re-checked
by `conditionFactors`, in the user's letters) if `checkDAll` accepts the witness `w`, else `none` (the former wording
stays). The witness is untrusted; only the check decides. -/
def locNoteOf {k n : ℕ} (w : Risch.Loc.DWit k) (T : TowerK (Risch.FF.FQ k) n) (top : LvlK (Risch.FF.FQ k) n)
    (c : Risch.S2.TowerIntegralCertK T top) (ns : Param.ParamNames) (ps : List String) : Option String :=
  if Risch.Loc.checkDAll w T top c then
    some (Explain.locClaim ps ((Risch.Loc.Print.conditionFactors w.D).map (Param.spText ns)))
  else none

/-- **U5: a parametric input** (ADR 0070 §8.2: D1 lowering, D3 printing, D5 excluded values and special answers, D6
readings, D7 numerical checks; D4 root sums later). `sub` runs a substituted input (the special answers), at
`depth + 1`; special answers stop at depth 2. -/
def paramOutcome (sub : String → Outcome) (depth : ℕ) (s : String) (src : Src) (v : String)
    (ps reserved : List String) (byRule : Bool := false) : Outcome :=
  let k := ps.length - 1
  let ns : Param.ParamNames := ps.toArray
  let base : Outcome :=
    { input := s, readAs := some (readText s src), readNotes := readClauses v ps reserved, route := "runE",
      verdict := "", var := v, integrand := some (readSrcText src),
      varHint := if byRule then some (Explain.varHint v ps) else none }
  let notShown (why : String) : Outcome :=
    { base with
      verdict := "unsupported"
      plainReason := some Explain.paramNotPrinted
      reason := some why
      main := some rParamInt }
  -- a special answer's text: the formula, "not elementary", or "not answered"
  let specialText (o : Outcome) : String :=
    match o.verdict with
    | "integral" => Display.uniMath (o.display.getD "0")
    | "notElementary" => "not elementary"
    | _ => "not answered"
  match (Param.lowerP (k := k) v ps src : Except Unsupported (Param.LoweredP k)) with
  | .error (.trig _) =>
    -- D1: trig input with parameters stays refused, with the trig route's sentence
    { base with
      verdict := "unsupported"
      reason := some "trig with parameters"
      plainReason := some (Explain.trigParams s) }
  | .error u => { base with verdict := "unsupported", reason := some u.msg, plainReason := some (unsupportedPlain s u) }
  | .ok l =>
    let e := Param.normalize l.expr
    let (oblE, oblSt) := (l.obligations.mapM (Param.exprOfK ns)).run {}
    let (eE, eSt) := (Param.exprOfK ns e).run {}
    let base := { base with
      obligations := oblE.map fun o => Param.unmark oblSt.texts (printFamiliar o v)
      -- in the user's variable (a parameter may be named x; the lead, 2026-12-20)
      exact := some (Param.unmark eSt.texts (pr (fun _ => false) eE 0 false v)) }
    let fromResult {n : ℕ} (T : TowerK (Risch.FF.FQ k) n) (top : LvlK (Risch.FF.FQ k) n)
        (r : Risch.S2.RischResultK T top) (loc : Bool := false) : Outcome :=
      match r with
      | .integral c _ =>
        -- ADR 0073 (the wiring): the exclusion witness from the untrusted producer, used only if `checkDAll` accepts
        -- it (`checkDAll_sound`); otherwise the former wording stays word for word
        let locW := Risch.Loc.Prod.produce T top c
        let locNote : Option String := if loc then locNoteOf locW T top c ns ps else none
        let locFs : Option (List String) := if loc then locFactorsOf locW T top c ns else none
        -- D4, degree 1: a root sum whose `R` splits over `FQ k` (`rootsFQ`, each root verified) is the logs
        -- `α·log S(α)`; one that doesn't split is not printed yet (degree 2 with arctan, and the sum-over-roots form
        -- with its sign note, come next)
        let evalAt (S : Poly (LvlK (Risch.FF.FQ k) n)) (α : Risch.FF.FQ k) : LvlK (Risch.FF.FQ k) n :=
          (List.range (S.natDegree + 1)).foldr (fun i acc => acc * LvlK.cst n α + S.coeff i) 0
        let rootsOf (g : Poly (Risch.FF.FQ k)) := Risch.Roots.rootsFQ (fun x => Risch.FF.repCanon x) g
        let cstL (a : Risch.FF.FQ k) : LvlK (Risch.FF.FQ k) n := LvlK.cst n a
        -- per root sum: its logs `(coefficient, argument)` and arctans `(coefficient, argument)`, or `none`
        let expand (rs : Risch.S2.RootSumC (Risch.FF.FQ k) (LvlK (Risch.FF.FQ k) n)) :
            Option (List (Risch.FF.FQ k × LvlK (Risch.FF.FQ k) n) × List (Risch.FF.FQ k × LvlK (Risch.FF.FQ k) n)) :=
          let rts := rootsOf rs.R
          if rts.length == rs.R.natDegree then some (rts.map fun α => (α, evalAt rs.S α), [])
          else if rs.R.natDegree == 2 && rts.isEmpty then
            -- D4, degree 2 (decision 3, restricted): roots `p ± iβ` with `β ∈ FQ k`, and `S(p + iβ) = P + iQ` with `Q`
            -- constant in x: `p·log(P² + Q²) + 2β·arctan(P/Q)`; otherwise not this form
            let a2 := rs.R.coeff 2
            let b := rs.R.coeff 1 / a2
            let c0 := rs.R.coeff 0 / a2
            let pr0 := -b / 2
            let Δ := b * b / 4 - c0
            match rootsOf (CompPoly.CPolynomial.X ^ 2 + CompPoly.CPolynomial.C Δ) with
            | β :: _ =>
              let (P, Q) := (List.range (rs.S.natDegree + 1)).foldr (fun i (acc : LvlK (Risch.FF.FQ k) n × LvlK (Risch.FF.FQ k) n) =>
                (acc.1 * cstL pr0 - acc.2 * cstL β + rs.S.coeff i, acc.1 * cstL β + acc.2 * cstL pr0)) (0, 0)
              if Q ≠ 0 && T.D Q = 0 then
                some ((if pr0 = 0 then [] else [(pr0, P * P + Q * Q)]), [(2 * β, P / Q)])
              else none
            | [] => none
          else none
        let expanded := c.roots.map expand
        let rootLogs := expanded.flatMap fun e => (e.map (·.1)).getD []
        let rootAtans := expanded.flatMap fun e => (e.map (·.2)).getD []
        -- D4: the others are written as sums over the roots, with a note on what their explicit form depends on
        let compactRs := (c.roots.zip expanded).filterMap fun (rs, e) => if e.isNone then some rs else none
        let alphaAtom : Expr := .exp (.rat ((3000000 : ℚ) / 999983))
        -- an arctan term enters the formula as a placeholder atom `exp(2000000+j/999983)` (no answer contains it), so
        -- U1's printer lays out its coefficient; the placeholder is replaced by `arctan(…)` afterwards
        let atanAtom (j : ℕ) : Expr := .exp (.rat (((2000000 + j : ℕ) : ℚ) / 999983))
        let ((G, args, atanArgs, sums), st) := (do
            let g ← Param.gensOfM ns T
            let vE ← Param.toExprM ns n g c.v
            let mut terms : List (Bool × Expr) := (exprCoef vE).toList
            let mut args : List Expr := []
            for (q, u) in c.logs ++ rootLogs do
              let uE ← Param.toExprM ns n g u
              if let some (ng, a) ← Param.coefM ns q then
                terms := terms ++ [(ng, monoE a 1 (.log uE))]
                args := args ++ [uE]
            let mut atanArgs : List Expr := []
            for (q0, w0) in rootAtans do
              -- arctan is odd: a leading minus in the argument goes to the coefficient (`arctan(x + a)`)
              let wE0 ← Param.toExprM ns n g w0
              let flip := (printFamiliar wE0 v).startsWith "-"
              let (q, w) := if flip then (-q0, -w0) else (q0, w0)
              let wE ← Param.toExprM ns n g w
              if let some (ng, a) ← Param.coefM ns q then
                terms := terms ++ [(ng, monoE a 1 (atanAtom atanArgs.length))]
                atanArgs := atanArgs ++ [wE]
            -- the sums over the roots: `R` in α, `S(α)` with α as a placeholder atom, and `S`'s coefficients in x
            let mut sums : List (Expr × Expr × List Expr) := []
            for rs in compactRs do
              let RE ← Param.polyEM (Param.coefM ns) .x rs.R
              let SE ← Param.polyEM (fun c => do return exprCoef (← Param.toExprM ns n g c)) alphaAtom rs.S
              let sCo ← (List.range (rs.S.natDegree + 1)).mapM fun i => Param.toExprM ns n g (rs.S.coeff i)
              sums := sums ++ [(RE, SE, sCo)]
            let G ← Param.mergeXPow ns (sumE terms)
            return (G, args, atanArgs, sums) : Param.MarkM (Expr × List Expr × List Expr × List (Expr × Expr × List Expr))).run {}
        let withAtans (txt : String) (argText : Expr → String) : String := Id.run do
          let mut out := txt
          for (w, j) in atanArgs.zipIdx do
            out := out.replace s!"exp({2000000 + j}/999983)" s!"arctan({argText w})"
          return out
        -- a log argument needs |…| unless it is positive whatever the parameters are (the arctan pair's `P² + Q²` is a
        -- sum of squares: its log has no |…|)
        let sq : List Expr := rootLogs.filterMap fun _ => none
        let _ := sq
        let absArgs := args.filter fun u => !(isSumSq u) && (Param.hasMarker u || !alwaysPos u)
        -- the bound letter: never a name of the input (`Display.boundU`; the reviewer, 2026-12-25)
        let bL := Display.boundU (ns.toList ++ [v])
        let sumText (RE SE : Expr) (pf : Expr → String → String) : String :=
          let rT := Param.unmark st.texts (pf RE bL)
          let sT := (Param.unmark st.texts (pf SE v)).replace "exp(3000000/999983)" bL
          "Σ_{" ++ rT ++ " = 0} " ++ bL ++ "*log(" ++ sT ++ ")"
        let joinSums (base0 : String) (pf : Expr → String → String) : String :=
          sums.foldl (fun acc (RE, SE, _) =>
            let t := sumText RE SE pf
            if acc = "" || acc = "0" then t else acc ++ " + " ++ t) base0
        let explicitShown := Param.unmark st.texts (withAtans (printReal absArgs G v) (printFamiliar · v))
        let shown := joinSums explicitShown (fun e w => printFamiliar e w)
        -- the exact form in the user's variable: printed in `x`, it disagreed with the display for any other variable,
        -- and the fallback below showed it unchecked (Preview.1's `∫ t^a dt = …log(x)…`; the lead, 2026-12-20)
        let prV (e : Expr) : String := pr (fun _ => false) e 0 false v
        -- (a sum's polynomial in α, its log argument in the variable: `joinSums` passes the name)
        let exact := joinSums (Param.unmark st.texts (withAtans (prV G) prV)) (fun e w => pr (fun _ => false) e 0 false w)
        let ascii := Param.unmark st.texts (withAtans (pr (fun _ => false) G 0 false v) (pr (fun _ => false) · 0 false v))
        let (exclTexts0, exclVals0) := paramExcluded ps st.dens
        -- the integrand's own undefined values: reported, not re-run (the lead's control)
        let undef : List (String × ℚ) := (Param.undefVals e).map fun (i, q) => (ns[i]?.getD s!"c{i}", q)
        let exclVals := exclVals0.filter (!undef.contains ·)
        let exclTexts := exclTexts0 ++ ((undef.map fun (a, q) => s!"{a} = {ratStrPlain q}").filter (!exclTexts0.contains ·))
        let undefNote : List String := undef.map fun (a, q) => Explain.paramUndefined a (ratStrPlain q)
        -- D7: the printed formula against the integrand, at both sample sets. With sums over the roots: the explicit
        -- part's central difference plus `Σ α·Log(S(α, x+h)/S(α, x−h))/(2h)` over `R`'s numerical roots at the sample
        -- (the derivative needs no branch choice), against the integrand
        let toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
        let checkSums (vals : List (String × ℚ)) : Bool := Id.run do
          let va : Array ℚ := (ps.map fun n => (vals.lookup n).getD 0).toArray
          let parseE (t : String) : Option Src := (parse (DispCheck.prep t)).toOption
          let some fS := some (Param.substSrc vals src) | return false
          let some eS := parseE (Param.substText vals (if explicitShown = "" then "0" else explicitShown)) | return false
          let mut data : List (Array Param.CF × List Src) := []
          for ((_, _, sCo), rs) in sums.zip compactRs do
            let rc := (List.range (rs.R.natDegree + 1)).map fun i => (Param.fqEval va (rs.R.coeff i)).map toF
            if rc.any Option.isNone then return false
            let roots := Param.rootsCF (rc.map (·.getD 0)).toArray
            let sSrc := sCo.map fun e => parseE (Param.substText vals (Param.unmark st.texts (pr (fun _ => false) e 0 false v)))
            if sSrc.any Option.isNone then return false
            data := data ++ [(roots.map fun z => z, sSrc.map (·.getD (.num "0")))]
          let h : Float := 1e-5
          let mut good := 0
          for x in [-2.7, -1.6, -0.55, 0.35, 0.8, 1.45, 2.3, 3.1] do
            let some fx := DispCheck.evalSrc v fS x | continue
            if !fx.isFinite || fx.abs > 1e4 then continue
            let some e1 := DispCheck.evalSrc v eS (x + h) | continue
            let some e0 := DispCheck.evalSrc v eS (x - h) | continue
            let mut d := (e1 - e0) / (2 * h)
            let mut ok := true
            for (roots, sSrc) in data do
              let s1 := sSrc.map fun t => DispCheck.evalSrc v t (x + h)
              let s0 := sSrc.map fun t => DispCheck.evalSrc v t (x - h)
              if s1.any Option.isNone || s0.any Option.isNone then ok := false; break
              for α in roots do
                let ev (cs : List (Option Float)) : Param.CF :=
                  cs.reverse.foldl (fun acc c => Param.CF.add (Param.CF.mul acc α) (Param.CF.ofF (c.getD 0))) (Param.CF.ofF 0)
                let r := Param.CF.div (ev s1) (ev s0)
                let term := Param.CF.mul α (Param.CF.log r)
                d := d + term.re / (2 * h)
            if !ok || !d.isFinite then continue
            if (d - fx).abs > 1e-4 * (1 + fx.abs) then return false
            good := good + 1
          return good ≥ 3
        let checked := (paramSamples ps).all fun vals =>
          if sums.isEmpty then DispCheck.check (Param.substText vals shown) (Param.substSrc vals src) v
          else checkSums vals
        -- the sign note (decision 2): a quadratic's explicit form depends on the sign of `Δ = b²/4 − c`
        let signNote : List String := if sums.isEmpty then [] else
          match compactRs with
          | rs :: _ =>
            if rs.R.natDegree == 2 then
              let a2 := rs.R.coeff 2
              let b := rs.R.coeff 1 / a2
              let Δ := b * b / 4 - rs.R.coeff 0 / a2
              -- `Δ = q·cᵢ^{±1}` reads as the sign of `cᵢ`
              let (dn, dd) := Param.fqND Δ
              let monos := Param.spMonos dn ++ Param.spMonos dd
              let oddVars := (((monos.flatMap (·.2)).filter (·.2 % 2 == 1)).map (·.1)).mergeSort (· ≤ ·)
              match monos, oddVars.eraseDups with
              | [(c1, _), (c2, _)], is@(_ :: _) =>
                -- `Δ = q·(a·b…)^{±1}` (even powers aside) reads as the sign of `a·b…`
                let nm := "·".intercalate (is.map fun i => ns[i]?.getD s!"c{i}")
                if c1 * c2 > 0 then [Explain.paramSignNote nm s!"{nm} > 0" s!"{nm} < 0"]
                else [Explain.paramSignNote nm s!"{nm} < 0" s!"{nm} > 0"]
              | _, _ =>
                let t := Param.fqText ns Δ
                [Explain.paramSignNote t s!"{t} > 0" s!"{t} < 0"]
            else [Explain.paramRootSum]
          | [] => []
        if !checked then notShown s!"the printed form {shown} failed the numerical check at a sample value" else
        -- §24.3 for parametric answers: the display against the exact form at both samples, and the Unicode display
        -- read back; otherwise the exact form is shown
        let rtOk := sums.isEmpty → ((paramSamples ps).all (fun vals =>
            RoundTrip.displayOk (Param.substText vals shown) (Param.substText vals exact) v) && RoundTrip.unicodeOk shown)
        -- a fallback is shown only if it passes the numerical check itself (the lead, 2026-12-20: a formula shown
        -- under "checked numerically" must have passed that check); otherwise proved, not printed
        -- the fallback written as a display (`1/(…)`, not `inv(…)`; the lead, 2026-12-20), shown if it passes the
        -- numerical check itself; else the exact form if that passes; else proved, not printed
        let prD (e : Expr) : String := pr (fun _ => false) e 0 true v
        let exactD := Param.unmark st.texts (withAtans (prD G) prD)
        let passes (t : String) : Bool := sums.isEmpty && (paramSamples ps).all fun vals =>
          DispCheck.check (Param.substText vals t) (Param.substSrc vals src) v
        let fallback : Option String := if passes exactD then some exactD else if passes exact then some exact else none
        if !(decide rtOk) && fallback.isNone then
          notShown "the display failed the round trip and the exact form failed the numerical check" else
        let shown := if decide rtOk then shown else fallback.getD exact
        let specials : List String := if depth ≥ 2 then [] else
          exclVals.map fun (a, q) =>
            Explain.atValue a (ratStrPlain q) (specialText (sub (srcText (Param.substSrc [(a, q)] src))))
        let specialForms : List FinalClaim.SentForm := if depth ≥ 2 then [] else
          exclVals.map fun (_, q) => (Explain.atNum (ratStrPlain q), .rat q)
        let condForms : List FinalClaim.SentForm := match locFs with
          | some fs => fs.filterMap fun f => (FinalClaim.readOne v ps f).map (FinalClaim.neForm v ps)
          | none => []
        { base with
          verdict := "integral"
          display := some shown
          answer := some exact
          -- `shown`, its fallbacks and `exact` are all printings of the proved tree `G`
          -- template 2: the theorem's form is the certificate's, its exact text (`answer`, under --details as the checked
          -- form); the final check may still prove the shown text as printed (it then sets the shown text)
          theoremForm := some exact
          -- checked at the sample values (`checked`, or the fallback's `passes`); `finalCheck` exempts `runE`
          numChecked := some shown
          asciiForm := some ascii
          holds := "Holds on each interval where the integrand and the formula are defined (C may differ on each)."
          notes := (if absArgs.isEmpty then [] else [Explain.absGeneric]) ++ signNote ++
            [locNote.getD (Explain.paramInt ps exclTexts)] ++ undefNote ++ specials
          -- template 2 (the lead, 2026-12-24): the route's theorem is about the certificate's form, not about the
          -- text shown read back; with ADR 0073's excluded factors, `loc_real`'s reading: for every real value of the
          -- constants off those zeros, on each interval where the integrand is defined, the real form is an
          -- antiderivative away from a discrete set of points; else the constants treated as symbols
          -- (`integrateE_sound`). The final check may still prove the shown formula as printed (template 1).
          claim := { kind := .otherForm, perInterval := true, numChecked := true,
                     where_ := .clause ((match locFs with
                       | some [] => s!"for all values of {Explain.nameList ps}, "
                       | some fs => s!"for all values of {Explain.nameList ps} with {" and ".intercalate (fs.map fun f =>
                           -- a linear factor in one parameter as `n ≠ −1` (`FinalClaim.neText`)
                           match FinalClaim.readOne v ps f with
                           | some d => FinalClaim.neText v ps d
                           | none => f ++ " ≠ 0")}, "
                       | none => s!"for {Explain.nameList ps} treated as {Explain.asSymbols ps} (values with no polynomial " ++
                           "relation over ℚ), ") ++ "on each interval where the integrand is defined"),
                     quals := if locFs.isSome then ["away from a discrete set of points"] else [] }
          facts := signNote ++ undefNote ++ specials.map (· ++ ".")
          sentenceForms := specialForms ++ condForms
          detailNotes := if absArgs.isEmpty then [] else [Explain.absGeneric]
          main := some (if locNote.isSome then rLocReal else rParamInt)
          also := if locNote.isSome then [rParamInt] else [] }
      | .notElementary =>
        -- §8.1: the small values tried, listed where the answer is elementary
        let tried : List ℚ := [-3, -2, -1, 0, 1, 2, 3, 4, 5, -1/2, 1/2]
        let specials : List String := if depth ≥ 2 then [] else
          match ps with
          | [a] => tried.filterMap fun q =>
              let o := sub (srcText (Param.substSrc [(a, q)] src))
              if o.verdict == "integral" then some (Explain.atValue a (ratStrPlain q) (specialText o)) else none
          | _ => []
        { base with
          verdict := "notElementary"
          symbolic := ps
          notes := [Explain.notElemShort, Explain.elemDef, Explain.paramNE ps] ++ specials
          -- ADR 0077 B2: template 4 with the theorem's own reading (the symbolic field ℚ(…)); "every transcendental n"
          -- would need ℚ(n) ≅ ℚ(t) for each transcendental t, not stated in Lean (brought to the lead)
          claim := { kind := .notElem,
                     generic := some (if ps.length == 1 then
                         s!"{Explain.nameList ps} treated as a symbol (a value with no polynomial relation over ℚ, such as {ps.headD "a"} = π)"
                       else s!"{Explain.nameList ps} treated as symbols (values with no polynomial relation between them over ℚ)") }
          facts := if specials.isEmpty then [] else
            ["Other values can differ: " ++ "; ".intercalate (specials.map fun t =>
              ((t.replace "At " "at ").replace ": " ", ")) ++ "."]
          detailNotes := [Explain.elemDef]
          main := some rParamNE }
      | .unknown => { base with verdict := "refused", plainReason := some Explain.internal, reason := some "runE: unknown" }
      | .invalidTower _ =>
        { base with
          verdict := "refused"
          plainReason := some Explain.internal
          reason := some "runE: invalid tower" }
    match Risch.S2b.runE (Risch.TB.towerBuilderFQ k) (fun x => Risch.FF.repCanon x) true e with
    | .viaP _ o _ r => fromResult o.T o.top r (loc := true)
    | .ranAbs _ _ _ T₀ top₀ _ r => fromResult T₀ top₀ r
    | .ranGen .. | .ranAbsW .. | .ranGenW .. | .ranRel .. => notShown "runE: an answer shape with new constants (D6)"
    | .refused w =>
      { base with
        verdict := "refused"
        plainReason := some Explain.internal
        reason := some s!"runE refused: {match w with
          | .builder (.outOfScope m) => s!"out of scope ({m})"
          | .builder .undefined => "undefined"
          | .builder .rootOverLog => "rootOverLog"
          | .builder (.internal m) => s!"internal ({m})"
          | .unchecked m => s!"unchecked ({m})"
          | .notFree => "notFree"
          | .undecided => "undecided"}" }

/-! ## U6: radical input through the routes (ADR 0070 §14.5–14.6) -/

/-- **U6: a radical input** (`integrateExpr`'s routable report): `routeExpr6`'s answer, printed back in `x`
(`Tool/Routed.lean`), with the route's germ reading. `none` when the routes give no answer, or the answer can't be
printed, or its printed form fails DispCheck or the round trip (the caller keeps the report's refusal). -/
def radicalOutcome (base : Outcome) (src : Src) (e : Expr) (v : String) : Option Outcome :=
  let (pr, pr2) := routedProducers
  let r := GCRoute.routeExpr6 pr pr2 (fun _ => none) (fun _ => none) e
  let ne (rd : Reading) : Option Outcome :=
    some { base with
      verdict := "notElementary", route := "routeExpr6"
      notes := [Explain.notElemShort, Explain.elemDef, Explain.provedShort]
      claim := { kind := .notElem, where_ := .clause "on every interval containing a point where the integrand is defined" }
      detailNotes := [Explain.elemDef]
      -- only the not-elementary theorem: the route's antiderivative reading `rd` speaks of an answer, and there is none
      -- (analytic's review, 2026-12-24)
      main := some rRouteNE, also := [] }
  let integral (parts : List (String × String × String)) (rd : Reading) : Option Outcome :=
    let join (f : String × String × String → String) : String :=
      let ts := (parts.map f).filter (· != "0")
      if ts.isEmpty then "0" else " + ".intercalate ts
    let shown := join (·.1)
    let exact := join (·.2.1)
    let ascii := join (·.2.2)
    -- the printed form against the input, and its round trip, before it is shown
    -- radicals often live on short intervals ((0, 1), (−1, 1)): denser points than the shared list, so at least three
    -- fall inside the domain
    -- and a few more in 1 < |x| < 2, so radicands positive only for |x| > 1 also get three points under the size cap
    let pts : List Float := SelfCheck.candidates ++ [-0.93, -0.71, -0.42, -0.17, 0.08, 0.21, 0.46, 0.58, 0.69, 0.94, 1.12, 1.73,
      -1.07, -1.21, -1.36, -1.53, -1.84, 1.07, 1.21, 1.36, 1.53, 1.84]
    if !(DispCheck.check shown src v pts && RoundTrip.displayOk shown exact v pts && RoundTrip.unicodeOk shown) then
      none else
    some { base with
      verdict := "integral", route := "routeExpr6", display := some shown, answer := some exact,
      -- `shown` and `exact` print the same pieces (`RadDisplay.render`); the germ readings call `shown` the answer's
      -- real part
      theoremForm := some shown,
      asciiForm := some ascii, checked := false
      holds := "Holds on each interval where the integrand and the formula are defined (C may differ on each)."
      notes := (if (shown.splitOn "log|").length > 1 then [Explain.absGeneric] else []) ++ [Explain.routedChecked]
      -- ADR 0077 B2: template 3, near each point where the integrand is defined (the germ theorems); the display passed
      -- DispCheck on exactly this text above (rule (d)). The interval theorems (lead's (B)) come with their conditions
      claim := { kind := .existsOnly, where_ := .nearPoints none, numChecked := true }
      detailNotes := if (shown.splitOn "log|").length > 1 then [Explain.absGeneric] else []
      main := some rd, also := [] }
  -- a Hyp-family answer printed from its pieces (`y = √P`, `d` for HypK's field)
  let hypShow (P : Lvl 0) (pc : Option RadDisplay.Pieces) (rd : Reading) (d : ℚ := 0) : Option Outcome :=
    (pc.bind RadDisplay.withinBudget).bind fun pc =>
      integral [RadDisplay.render { d := d, a := P } .x (Routed.rootE 2 (toExpr 0 #[] P)) pc v] rd
  match r with
  | .base (.base (.base (.base (.base (.g0 p _ _ s (.answer c _ _ res)))))) =>
    match res with
    | .integral ic _ =>
      let y := Routed.rootE p.n (toExpr 0 #[] p.a)
      -- §14.9: the textbook shape (RadDisplay, square roots), else the plain substitution; either is shown only if
      -- it passes DispCheck and the round trip
      let shaped : Option Outcome := if p.n != 2 then none else
        let C : RadDisplay.Ctx := { a := p.a }
        ((RadDisplay.piecesQ C (RadDisplay.coordE C s.coord) (p.toG0 s).T _ ic).bind RadDisplay.withinBudget).bind fun pc =>
          integral [RadDisplay.render C .x y pc v] rRouteG0
      shaped.orElse fun _ =>
      (Routed.inT (p.toG0 s).T _ ic).bind fun a =>
        integral [Routed.render a (Routed.coordE s.coord .x y) v] rRouteG0
    | .notElementary => ne rRouteG0
    | _ => none
  | .base (.base (.base (.base (.base (.sub p k _ _ s (.answer c _ _ res)))))) =>
    let θ0 : Expr := match k with
      | .exp q => .exp (.mul (.rat q) .x)
      | .log => .log .x
    match res with
    | .integral ic _ =>
      let y := Routed.rootE p.n (Routed.substX θ0 (toExpr 0 #[] p.a))
      let shaped : Option Outcome := if p.n != 2 then none else
        let C : RadDisplay.Ctx := { a := p.a }
        ((RadDisplay.piecesQ C (RadDisplay.coordE C s.coord) (p.toSub k s).T _ ic).bind RadDisplay.withinBudget).bind fun pc =>
          integral [RadDisplay.render C θ0 y pc v] rRouteSub
      shaped.orElse fun _ =>
      (Routed.inT (p.toSub k s).T _ ic).bind fun a =>
        integral [Routed.render a (Routed.coordE s.coord θ0 y) v] rRouteSub
    | .notElementary => ne rRouteSub
    | _ => none
  -- the Hyp family (§14.10): stage 2a and HypB/HypK, on `toXY`'s problem (`…0` readings) or the normalized one
  | .base (.base (.base (.base (.base (.hyp p _ _ _ s r))))) =>
    let P := (p.toHyp s).P
    match r.fullCert with
    | some f => hypShow P (RadDisplay.piecesHyp { a := P } f.base f.odd []) rRouteHyp0
    | none => match r with | .notElementary .. => ne rRouteNE | _ => none
  | .base (.base (.base (.hyp p _ _ _ s r))) =>
    let P := (p.toHyp s).P
    match r.fullCert with
    | some f => hypShow P (RadDisplay.piecesHyp { a := P } f.base f.odd []) rRouteHyp
    | none => match r with | .notElementary .. => ne rRouteNE | _ => none
  | .base (.base (.base (.base (.hypB p _ _ _ s r)))) =>
    let P := (p.toHyp s).P
    match r.fullCert with
    | some f => hypShow P (RadDisplay.piecesHyp { a := P } f.base f.w f.logs) rRouteHypB0
    | none => match r with
      | .notElementaryLog .. | .stage2a (.notElementary ..) => ne rRouteNE
      | _ => none
  | .base (.base (.base (.hypB p _ _ _ s r))) =>
    let P := (p.toHyp s).P
    match r.fullCert with
    | some f => hypShow P (RadDisplay.piecesHyp { a := P } f.base f.w f.logs) rRouteHypB
    | none => match r with
      | .notElementaryLog .. | .stage2a (.notElementary ..) => ne rRouteNE
      | _ => none
  | .base (.base (.base (.base (.hypK p _ _ _ s o r)))) =>
    let P := (p.toHyp s).P
    match r.fullCert with
    | some f => hypShow P (RadDisplay.piecesHypK (d := o.d) { d := o.d, a := P } f.base f.w f.logs) rRouteHypK0 o.d
    | none => match r with
      | .base (.notElementaryLog ..) | .base (.stage2a (.notElementary ..)) => ne rRouteNE
      | _ => none
  | .base (.base (.base (.hypK p _ _ _ s o r))) =>
    let P := (p.toHyp s).P
    match r.fullCert with
    | some f => hypShow P (RadDisplay.piecesHypK (d := o.d) { d := o.d, a := P } f.base f.w f.logs) rRouteHypK o.d
    | none => match r with
      | .base (.notElementaryLog ..) | .base (.stage2a (.notElementary ..)) => ne rRouteNE
      | _ => none
  | .base (.base (.base (.base (.g0k p _ _ o res)))) =>
    match res with
    | .integral _ _ _ ic _ =>
      -- G0K (§14.7, §14.9): over ℚ(√d), printed in real form (RadDisplay, RD5)
      let C : RadDisplay.Ctx := { d := o.d, a := p.a }
      let y := Routed.rootE 2 (toExpr 0 #[] p.a)
      (RadDisplay.coordEK C o.s.coord).bind fun tE =>
        ((RadDisplay.piecesK C tE ic).bind RadDisplay.withinBudget).bind fun pc =>
          integral [RadDisplay.render C .x y pc v] rRouteG0K
    | .refused _ => none
  | .base (.base (.base (.base (.sq p _ _ res)))) =>
    match res with
    | .integral cert _ =>
      -- y_S = ∏_{i ∈ S} √Pᵢ (the generators' product, not √R_S: they differ in sign where a factor is negative)
      let yS (n : ℕ) : Expr :=
        (List.range p.P.length).foldl (fun acc i =>
          if n.testBit i then (if acc = .rat 1 then Routed.rootE 2 (toExpr 0 #[] (p.P.getD i 1))
            else .mul acc (Routed.rootE 2 (toExpr 0 #[] (p.P.getD i 1)))) else acc) (.rat 1)
      let aS (n : ℕ) : Lvl 0 :=
        (List.range p.P.length).foldl (fun acc i => if n.testBit i then acc * p.P.getD i 1 else acc) 1
      -- §14.9: the textbook shape per component, else the plain substitution
      let shaped : Option (List (String × String × String)) := cert.comps.zipIdx.mapM fun (cc, n) =>
        match cc with
        | .zero => some ("0", "0", "0")
        | .rat v0 logs roots =>
          let C : RadDisplay.Ctx := { a := 1 }
          (RadDisplay.piecesQ C (RadDisplay.E.c Prod.T0) Tower.base 0
            (⟨v0, logs, roots⟩ : TowerIntegralCert Tower.base 0)).map fun pc => RadDisplay.render C .x .x pc v
        | .g0 _ _ coord v0 logs roots =>
          let C : RadDisplay.Ctx := { a := aS n }
          (RadDisplay.piecesQ C (RadDisplay.coordE C coord) Tower.base 0
            (⟨v0, logs, roots⟩ : TowerIntegralCert Tower.base 0)).map fun pc => RadDisplay.render C .x (yS n) pc v
        | .log .. => none
      (shaped.bind fun ps => integral ps rRouteSq).orElse fun _ =>
      let parts : Option (List (String × String × String)) := cert.comps.zipIdx.mapM fun (cc, n) =>
        match cc with
        | .zero => some ("0", "0", "0")
        | .rat v0 logs roots =>
          (Routed.inT Tower.base 0 (⟨v0, logs, roots⟩ : TowerIntegralCert Tower.base 0)).map fun a =>
            Routed.render a .x v
        | .g0 _ _ coord v0 logs roots =>
          (Routed.inT Tower.base 0 (⟨v0, logs, roots⟩ : TowerIntegralCert Tower.base 0)).map fun a =>
            Routed.render a (Routed.coordE coord .x (yS n)) v
        | .log .. => none
      parts.bind fun ps => integral ps rRouteSq
    | .notElementary .. => ne rRouteSq
    | .refused _ => none
  | _ => none

/-- An `XYExpr` with a tower generator (`exp`/`log` beside the radical). -/
def xyHasGen : Risch.G0.XYExpr → Bool
  | .gen _ => true
  | .add a b | .mul a b => xyHasGen a || xyHasGen b
  | .neg a | .inv a | .pow a _ => xyHasGen a
  | _ => false

/-- **§13.1 (U6): the milestone-3 refusal.** For a purely algebraic integrand in one radical `yⁿ = a` (`toXY`'s
problem, no generator), the curve `y'ⁿ = p·qⁿ⁻¹` (`a = p/q`, `y' = q·y`) through milestone 3's computable scope
check `kumIn` (ADR 0060's M3-D3d; untrusted use, for this message only). In scope: the lead's text, with the root, the
radicand, the curve's kind (genus `kumGenus`) and the curve `yⁿ = a` filled in. -/
def m3Refusal? (e : Expr) (v : String) : Option String := do
  let p : Route.XYProblem ← Route.toXY e
  if p.kind != .g0 || p.n < 2 || xyHasGen p.src.f then none
  let num := Prod.numP p.a
  let den := Prod.denP p.a
  let C := Risch.AlgC.M3.supC p.n (num * den ^ (p.n - 1))
  if !Risch.AlgC.M3.kumIn C then none
  let (C', _) ← Risch.AlgC.M3.normC C
  let S ← Risch.G5.superF C'
  let g := Risch.AlgC.M3.kumGenus p.n S.natDegree
  let rootName := match p.n with
    | 2 => "square root" | 3 => "cube root" | 4 => "fourth root" | 5 => "fifth root" | k => s!"{k}th root"
  let radicandKind :=
    if den.natDegree = 0 then
      match num.natDegree with
      | 1 => "a linear polynomial" | 2 => "a quadratic" | 3 => "a cubic" | 4 => "a quartic" | 5 => "a quintic"
      | d => s!"a polynomial of degree {d}"
    else "a rational function"
  let curveKind := if g = 1 then "an elliptic curve" else s!"a curve of genus {g}"
  let sup := Display.uniMath s!"y^{p.n}"
  let curve := s!"{sup} = {Display.uniMath (printFamiliar (toExpr 0 #[] p.a) v)}"
  pure (Explain.milestone3 rootName radicandKind curveKind curve)

/-- **§14.5 item 8 (U6): the absent routes.** For a purely algebraic radical integrand that the routes did not
answer, `routeExpr6`'s GC trigger (`gcTrigger` on `routeExpr5`'s answer) means the integral goes on to the general
curves' routes, G0-F (where `toG0F` reads it) and GC (GI5b), whose producers this version does not have (U6b). -/
def absentRoute? (e : Expr) : Option String := do
  let p : Route.XYProblem ← Route.toXY e
  if xyHasGen p.src.f then none
  let (pr, pr2) := routedProducers
  if !GCRoute.gcTrigger (G0F.Route.routeExpr5 pr pr2 (fun _ => none) e) then none
  pure Explain.absentRoute

/-- ADR 0065 C7a: C7a's answer as an outcome (route `runC7a`; untrusted text around the signed readings). -/
def c7aOutcome (base : Outcome) (o : C7a.Out) : Outcome :=
  { base with verdict := o.verdict, route := "runC7a", display := o.display, answer := o.answer,
              asciiForm := o.asciiForm, notes := o.notes, plainReason := o.plainReason, reason := o.reason,
              main := o.main, also := o.also, holds := if o.holds = "" then base.holds else o.holds,
              detailNotes := o.detailNotes, displayFrom := o.displayFrom,
              -- C7a's and C7b's readings are about the proved form (`answer`)
              theoremForm := o.theoremForm <|> o.answer, numChecked := o.numChecked, claim := o.claim, facts := o.facts,
}

/-! ## ADR 0077 step A: one parse, then an explicit ordered list of routes

The lead's plan (2026-12-22, approved): the input is parsed once (`Parsed`); parse failures and inputs this version
does not take are decided before any route (`notRead?`; they are not routes); then the routes are tried in a fixed,
explicit order (`coreRoutes`; after `integrateExpr`'s routable reports, `fallbackRoutes`), each with one interface
(`Route`: a name, an `accepts` test, a `run` that answers or declines). The order is the one the nested matches had,
so no output changes (checked on the comparison set before the gate). Typed claims (step B) and display trees (ADR
0074 §17) join the interface later. -/

/-- What one parse of the input gives every route: the input, the run's flags, the raw parse (`parseRawD`, once)
and what follows from it (`parseD`'s fold, `analyze`'s reading), and the nested run for U5's special answers. -/
structure Parsed where
  input : String
  depth : ℕ
  probe : Bool
  /-- the input as typed (`parseRawD`) -/
  raw : Except String (Src × Option String)
  /-- `parseD`: the raw parse with constant radicands folded -/
  folded : Except String (Src × Option String)
  analyzed : Except (Option Partial × (Unsupported ⊕ String)) Input
  /-- the run itself, one level down (U5's special answers nest; `paramOutcome`) -/
  sub : String → Outcome

namespace Parsed
/-- The input as typed, for "Read as" (`parseRaw`). -/
def rawSrc (p : Parsed) : Except String Src := (·.1) <$> p.raw
/-- `parse`. -/
def src (p : Parsed) : Except String Src := (·.1) <$> p.folded
end Parsed

/-- A route (ADR 0077 step A): `accepts` says whether it takes the input at all; `run` then answers (`some`) or
declines (`none`), and the next route is tried. -/
structure Route (α : Type) where
  name : String
  accepts : α → Bool
  run : α → Option Outcome

/-- The first route, in order, that accepts and answers. -/
def firstRoute {α : Type} (rs : List (Route α)) (a : α) : Option Outcome :=
  rs.findSome? fun r => if r.accepts a then r.run a else none

/-- **Not routes** (the lead): an input that does not parse, and an input this version does not take or must ask
about, decided from `analyze`'s reading before any route. Trigonometric input and input with parameters go on to the
routes (`none`). -/
def notRead? (p : Parsed) : Option Outcome :=
  let s := p.input
  match p.analyzed with
  | .error (_, .inr m) =>
    if m.startsWith "absolute values" then
      some { input := s
             verdict := "unsupported"
             reason := some m
             plainReason := some (Explain.notYetInput "abs") }
    else
    some { input := s
           verdict := "parseError"
           reason := some m
           plainReason := some s!"I could not read that: {m}." }
  | .error (_, .inl (.trig _)) => none
  | .error (some _, .inl (.param _)) => none
  | .error (pa, .inl u) =>
    let ra : Option (String × List String) := match pa, p.rawSrc with
      | some pa, .ok src => some (readSrcText src, readClauses (pa.var.getD "x") pa.params pa.reserved)
      | _, _ => none
    let asks := match u with
      | .needVar _ | .reservedVar _ | .fnVar _ | .notFunction _ _ | .unknownName _ => true
      | _ => false
    let vh : Option String := match pa with
      | some pa => if pa.byRule && !pa.params.isEmpty then some (Explain.varHint (pa.var.getD "x") pa.params) else none
      | none => none
    let ra := match u with | .unknownName _ => none | _ => ra
    some { input := s
           readAs := ra.map (·.1)
           readNotes := (ra.map (·.2)).getD []
           varHint := vh
           verdict := if asks then "needsInput" else "unsupported"
           reason := some u.msg
           plainReason := some (unsupportedPlain s u)
           notes := [] }
  | .ok _ => none

/-- What `integrateExpr`'s routable report (`rootOverLog`, `expPair`) gives the routes after it. -/
structure Reported where
  p : Parsed
  src : Src
  e : Expr
  v : String
  base : Outcome
  refused : Outcome

/-- **The routes after a routable report**, in order (U6, ADR 0065 C7a/C7b, then the refusal texts). The last one
always answers: the report's own refusal. -/
def fallbackRoutes : List (Route Reported) :=
  [ -- U6: the routed radical runs (`routeExpr6`)
    ⟨"routeExpr6", fun _ => true, fun r => radicalOutcome r.base r.src r.e r.v⟩,
    -- the route proved an antiderivative but nothing printable passed the checks: say so (§14.12), before any
    -- refusal text (which would wrongly suggest the input is out of reach)
    ⟨"routeExpr6-notShown", fun _ => true, fun r =>
      let (pr, pr2) := routedProducers
      if (GCRoute.routeExpr6 pr pr2 (fun _ => none) (fun _ => none) r.e).verdict == some true then
        let real := SelfCheck.candidates.any fun t => (DispCheck.evalSrc r.v r.src t).isSome
        some { r.base with
          verdict := "unsupported"
          plainReason := some (if real then Explain.routedNotShown else Explain.routedNotReal)
          reason := some "routeExpr6: integral, not printed (no printed form passed DispCheck and the round trip)"
          main := some rRoute6 }
      else none⟩,
    -- ADR 0065 C7a (milestone B): the class runs through the signed transfer theorem, before the refusals
    ⟨"runC7a", fun _ => true, fun r => (C7a.form3? r.src r.e r.v r.p.probe).map (c7aOutcome r.base)⟩,
    -- ADR 0065 C7b: several radicals that merge into one (GC's wiring spec), before the refusals
    ⟨"runC7b", fun _ => true, fun r => (C7b.outcome? r.src r.e r.v r.p.probe).map fun o =>
      { c7aOutcome r.base o with route := "runC7b" }⟩,
    ⟨"m3Refusal", fun _ => true, fun r => (m3Refusal? r.e r.v).map fun m =>
      let why := "milestone 3 (ADR 0060) decides this curve's integrals; typed input reaches them with C7 (ADR 0065)"
      { r.refused with plainReason := some m, reason := some why }⟩,
    ⟨"absentRoute", fun _ => true, fun r => (absentRoute? r.e).map fun m =>
      { r.refused with plainReason := some m,
                       reason := some "routeExpr6's G0-F/GC routes: no producer in this version (U6b)" }⟩,
    ⟨"report", fun _ => true, fun r => some r.refused⟩ ]

/-- **The integrateExpr route** (U1): the library's run on the lowered input; a routable report goes on to
`fallbackRoutes`. -/
def integrateExprRoute (p : Parsed) (inp : Input) : Outcome :=
  let s := p.input
  let srcOr (e : Expr) (v : String) : String :=
    -- "Read as" shows the input as parsed (implicit products and `**` made explicit), not its internal form
    -- (UT-1, D15); the internal form is under `--details` ("parsed as")
    match p.rawSrc with
    | .ok src => readSrcText src
    | .error _ => printFamiliar e v
  let l := inp.lowered
  let v := inp.var
  let e := l.expr
  let obl := l.obligations.map (printFamiliar · v)
  let base : Outcome :=
    { input := s, readAs := some (srcOr e v), readNotes := readClauses v inp.params inp.reserved,
      exact := some (printExpr e), obligations := obl, route := "integrateExpr", verdict := "",
      var := v, integrand := some (srcOr e v),
      varHint := if inp.byRule && !inp.params.isEmpty then some (Explain.varHint v inp.params) else none }
  match integrateExpr e with
  | .ran _ o _ r =>
    match r with
    | .integral c _ => integralOutcome base v e o.T o.top c
    | .notElementary =>
      { base with
        verdict := "notElementary"
        notes := [Explain.notElemShort, Explain.elemDef, Explain.provedShort] ++
          ((Special.name? e).map Explain.special).toList
        claim := { kind := .notElem }, facts := ((Special.name? e).map Explain.special).toList
        detailNotes := [Explain.elemDef]
        main := some rExprNE
        also := [rNEOn, rNEReal]
        certificate := Json.mkObj [("tower", Json.arr (towerJson o.T (gensOf o.T)).toArray)] }
    | .invalidTower _ =>
      { base with
        verdict := "refused"
        plainReason := some Explain.internal
        reason := some "invalidTower: the computed tower is irregular" }
    | .unknown _ =>
      { base with
        verdict := "refused"
        plainReason := some Explain.internal
        reason := some "unknown (not expected on this route: risch_ne_unknown)" }
  | .report _ o _ =>
    let (pw, t) := reportWords o.kind (culprit o.kind e v) (rootCase e)
    let refused : Outcome :=
      { base with verdict := "refused", plainReason := some pw, reason := some t, main := some rExprReport }
    -- U6: a routable report (`rootOverLog`, `expPair`) goes to the routes after it; the refusal stays when they don't
    -- answer
    if o.kind == .rootOverLog || o.kind == .expPair then
      match p.src with
      | .ok src => (firstRoute fallbackRoutes ⟨p, src, e, v, base, refused⟩).getD refused
      | .error _ => refused
    else refused
  | .failed m =>
    { base with
      verdict := "refused"
      plainReason := some Explain.internal
      reason := some s!"failed: {m}" }

/-- **The routes**, in order, after `notRead?` (ADR 0077 step A). -/
def coreRoutes : List (Route Parsed) :=
  [ -- U4: trigonometric input (`routeTrig3`, then the ℚ(i) route `runQ`, inside `trigOutcome`)
    ⟨"trig", fun p => match p.analyzed with | .error (_, .inl (.trig _)) => true | _ => false, fun p =>
      match p.analyzed, p.folded with
      | .error (some pa, _), .ok (src, _) => some (trigOutcome p.input src (pa.var.getD "x") pa.params pa.reserved)
      | _, _ => some { input := p.input, verdict := "parseError", plainReason := some "I could not read that." }⟩,
    -- U5: input with symbolic constants (`runE`, ADR 0073's localization), inside `paramOutcome`
    ⟨"param", fun p => match p.analyzed with | .error (some _, .inl (.param _)) => true | _ => false, fun p =>
      match p.analyzed, p.folded with
      | .error (some pa, _), .ok (src, _) =>
        some (paramOutcome p.sub p.depth p.input src (pa.var.getD "x") pa.params pa.reserved pa.byRule)
      | _, .error m => some { input := p.input, verdict := "parseError", reason := some m,
                              plainReason := some s!"I could not read that: {m}." }
      | _, _ => none⟩,
    -- U1: everything the library's expression run takes (`integrateExpr`), with its routable reports' routes
    ⟨"integrateExpr", fun p => p.analyzed matches .ok _, fun p =>
      match p.analyzed with
      | .ok inp => some (integrateExprRoute p inp)
      | _ => none⟩ ]

/-- The run, before the refusals are folded into one verdict (`depth`: U5's special answers nest). `probe`: the per-run
budget's marker (see `run`); nested runs (the special answers) are not probed, so they stay under the overall time
limit. One parse (`parseRawD`), then `notRead?`, then the first route that answers (ADR 0077 step A). -/
partial def runCoreD (depth : ℕ) (s : String) (probe : Bool := false) : Outcome :=
  let raw := parseRawD s
  let folded : Except String (Src × Option String) := do let (a, d) ← raw; pure (foldConst a, d)
  let p : Parsed := ⟨s, depth, probe, raw, folded, analyzeFrom s folded (userInput := true), runCoreD (depth + 1)⟩
  match notRead? p with
  | some o => o
  | none => (firstRoute coreRoutes p).getD
      { input := s, verdict := "refused", plainReason := some Explain.internal, reason := some "no route took the input" }

/-- **The run** (U1: `integrateExpr`). Every way of not answering is the one verdict `notAnswered` (UT-1, E),
with its `kind`. -/
def runCore (s : String) (probe : Bool := false) : Outcome := runCoreD 0 s probe

/-- **§24.3: the round trip**, on every answer and every echo. The exact form of a U1 answer must read back to the
same tree, its display must agree with it numerically and read back from Unicode to the same tree; otherwise the exact
form is shown, with a note (never an unchecked display). An echo that does not read back is recorded. -/
def roundTrip (o : Outcome) : Outcome :=
  let o := if RoundTrip.echoOk o.input then o else
    { o with caveats := o.caveats ++ ["internal check: the echo of the input did not read back to the same input"] }
  match o.verdict, o.answerExpr, o.display with
  | "integral", some G, some d =>
    -- the answers whose display is printed from an `Expr` (U1's, without arctangents or sums over roots)
    if o.route == "integrateExpr" && o.asciiForm.isSome then
      -- the exact form in the input's variable (the display is in it too)
      let ex := pr (fun _ => false) G 0 false o.var
      if RoundTrip.exactOk printExpr G && (d == "0" || (RoundTrip.displayOk d ex o.var && RoundTrip.unicodeOk d)) then o
      else
      -- the exact form written as a display (`1/(…)`, not `inv(…)`; the lead, 2026-12-20) if it passes the same
      -- checks the failed display did; else the exact form itself
      let exD := pr (fun _ => false) G 0 true o.var
      let shownFb := if RoundTrip.displayOk exD ex o.var && RoundTrip.unicodeOk exD then exD else ex
      { o with display := some shownFb, notes := o.notes ++ [Explain.roundTripFailed],
                    -- the exact form (or its display writing) is a printing of the proved tree `G`
                    theoremForm := if o.theoremForm == o.display then some shownFb else o.theoremForm,
                    caveats := o.caveats ++ ["internal check: the display did not pass the round trip"] }
    else o
  | _, _, _ => o

/-- The words of a text: maximal runs of ASCII letters (`2x` gives `x`; `α`, `π`, `√` are not words). -/
def asciiWords (s : String) : List String :=
  let (ws, w) := s.toList.foldl (fun (acc : List String × String) c =>
    if c.isAlpha && c.toNat < 128 then (acc.1, acc.2.push c)
    else if acc.2 = "" then acc else (acc.1 ++ [acc.2], "")) ([], "")
  if w = "" then ws else ws ++ [w]

/-- The names a printed formula may use besides the input's own words. -/
def printedNames : List String :=
  ["exp", "log", "sin", "cos", "tan", "cot", "sec", "csc", "arctan", "arcsin", "arccos", "arccot", "arcsec", "arccsc",
   "sinh", "cosh", "tanh", "coth", "sech", "csch", "arsinh", "arcosh", "artanh", "sqrt", "cbrt", "inv", "abs", "e", "i", "pi"]

/-- A printed field's words that are neither the input's, the integration variable `v`, nor `printedNames`
(the variable may be absent from the input: `∫ 5 dx = 5x`). -/
def strangers (input field : String) (v : String := "x") : List String :=
  let ok := v :: asciiWords input
  ((asciiWords field).filter fun w => !ok.contains w && !printedNames.contains w).eraseDups

/-- **The symbol guard** (the lead, 2026-12-20; after Preview.1's `∫ t^a dt = …log(x)…`): a safety net on every
route. If an answer's display, ASCII form or checked form names a symbol that is not in the input (a free `x` when the
variable is `t`, say) or a function name, the answer is proved, not printed: nothing is shown that could be in the
wrong variable. -/
def symbolGuard (o : Outcome) : Outcome :=
  if o.verdict != "integral" then o else
  let bad := ([o.display, o.asciiForm, o.answer].filterMap id).flatMap (strangers o.input · o.var) |>.eraseDups
  if bad.isEmpty then o else
  { o with verdict := "unsupported", display := none, answer := none, asciiForm := none, notes := [], holds := "",
           plainReason := some Explain.routedNotShown,
           reason := some s!"symbol guard: a printed field names {", ".intercalate bad}, not in the input" }

/-- The "Read as" clause for an input with `arctanh`: its definition, with its real domain. -/
def arctanhClause : String := "arctanh(u) is (1/2)·(log(1 + u) − log(1 − u)), for −1 < u < 1"

/-- The "Read as" clause for an input with `∛` (`cbrt`): the real cube root, not the principal `^(1/3)`. -/
def cbrtClause : String := "∛ is the real cube root: ∛(−8) = −2"

/-- The final check's sample points: the shared ones, and denser ones in (−2, 2) for formulas defined on short
intervals (as `C7a.printChecked`). -/
def finalPts : List Float := SelfCheck.candidates ++ [-0.93, -0.71, -0.42, -0.17, 0.08, 0.21, 0.46, 0.58, 0.69, 0.94, 1.12,
  1.73, -1.07, -1.21, -1.36, -1.53, -1.84, 1.07, 1.21, 1.36, 1.53, 1.84]

/-- **The final check** (the lead, 2026-12-22): every printed formula is checked in the exact form shown, its derivative
against the "Read as" integrand at sample points (`DispCheck.counts`), after every rewriting step. A disagreeing point:
the formula is not printed ("proved, not printed"), whatever the route. Exempt, because the check cannot read them and
their own printers check them numerically: sums over roots (`Σ`), typed curves (`y`, `RootOf`), symbolic constants.
Why: ∫ (−cos 3x)⁰ dx printed x + (2/3)·arctan(tan(3x/2)) (derivative 2), produced after the route's checks. -/
def finalCheck (s : String) (o : Outcome) : Outcome :=
  if o.verdict != "integral" then o else
  match o.display with
  | none => o
  | some d =>
    if d.any (· == 'Σ') || (C7a.whereParts? s).isSome || (s.splitOn "RootOf").length > 1 || !o.symbolic.isEmpty ||
        o.route == "runE" then o else
    match (parseD s).toOption with
    | none => o
    | some (src, _) =>
      let (good, bad) := DispCheck.counts d src o.var finalPts
      if bad == 0 then (if good > 0 then { o with numChecked := some d, claim := { o.claim with numChecked := true } }
        else o) else
      { o with verdict := "unsupported", display := none, answer := none, asciiForm := none, provedForm := none,
               plainReason := some Explain.routedNotShown, notes := [],
               -- ADR 0077 B2: case 4, the existence with the route's own set; --details says which check
               -- no formula is shown any more: a set about "the formula shown" speaks of the proved form
               claim := { kind := .checkFailed "numerical" },
               facts := [],
               detailNotes := o.detailNotes ++ [s!"the formula found failed the final numerical check: its derivative " ++
                 s!"differs from the integrand at {bad} sample point(s)"],
               reason := some s!"{o.route}: integral, not printed (the formula shown failed the final check: its derivative differs from the integrand at {bad} sample point(s))" }

/-- **The top-level routes** (ADR 0077 step A), in order: typed curves first (`r where F = 0`, `RootOf(F)`: ADR 0065
C7a's class runs, and typed genus-0 curves with exp/log through G0-Q, typed-g0), then the core run with its round
trip. -/
def topRoutes : List (Route (String × Bool)) :=
  [ ⟨"typed", fun _ => true, fun (s, probe) =>
      (C7a.typedOutcome? s probe).map (c7aOutcome { input := s, verdict := "", readAs := some s })⟩,
    ⟨"core", fun _ => true, fun (s, probe) => some (roundTrip (runCore s probe))⟩ ]

/-- **The trig stopgap** (the lead, 2026-12-23; ADR 0074 §17 step A1 removes it), after the run: a marked trig answer's
shown formula read back and proved as printed by `checkT`, else `checkQ` (`TrigProved.provedTree`: exact reprint in both
styles). Both theorems assume the display's and the integrand's conditions, so on the whole line "every real x" stays
only when both are proved defined everywhere (`Risch.Analytic.ArcG0.definedEverywhere_sound`); otherwise the sentence is the
interval answers' ("on each interval where the integrand and the formula are defined"). It changes the status line (`QIRoute.noteCheckT`) and puts the checker's
theorem first; the formula, the "Holds" line and the verdict are unchanged. The front ends with a time limit run it only
when the run left enough time (`Main.budgetedRun`, the web pages), so it never costs an answer: otherwise the answer
keeps today's wording. -/
def stopgapPass (o : Outcome) : Outcome :=
  match o.verdict, o.sgKind, o.sgSrc, o.display with
  | "integral", some whole, some src, some d =>
    match TrigProved.provedTree o.var d src with
    | .ok (t, b) =>
      -- "every real x" only with a proof that the formula and the integrand are defined at every real point
      -- (`Risch.Analytic.ArcG0.definedEverywhere_sound`); otherwise the interval answers' sentence (the lead, 2026-12-23)
      let everyX := (ToDExpr.ofSrc o.var src).any fun f =>
        FinalClaim.lineDefined t && FinalClaim.lineDefined f
      let up : Outcome :=
        { o with notes := o.notes.map (fun n => if n == QIRoute.noteNumeric || n == Explain.existsChecked then
                   QIRoute.noteCheckT else n),
                 -- a route's proposal about the tree `t` it checked (read back from the shown text); the final check
                 -- keeps it only if `t` is the shown text's own tree (no folding)
                 claim := { kind := .routeProved,
                            where_ := if whole && everyX then .everywhere else .definedBoth none false },
                 detailNotes := o.detailNotes ++
                   ["the trig stopgap's checker (checkT or checkQ) accepts the tree read back from the formula shown"],
                 main := some (match b with | .viaT => rDispT | .viaQ _ => rDispQ),
                 also := o.main.toList ++ o.also, checked := true, theoremForm := some d, displayFrom := "" }
      if !whole then up
      else if everyX then
        { up with detailNotes := up.detailNotes ++ [s!"every real {o.var}: the formula and the integrand are defined " ++
            "at every real point (Risch.Display.Atoms.condLine_sound)"] }
      else
        { up with holds := "Holds on each interval where the integrand and the formula are defined (C may differ on each)." }
    | .error _ => o
  | _, _, _, _ => o

/-- The parameters of an input: every name in it other than the variable, `e` and `π`, in order of first appearance
(the tool reads other letters as constants). -/
partial def srcParams (v : String) : Src → List String
  | .ident s => if s == v || s == "e" || s == "pi" || s == "π" then [] else [s]
  | .num _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => (srcParams v a ++ srcParams v b).eraseDups
  | .neg a | .paren a | .app _ a | .call _ a => srcParams v a

/-- A typed curve's equation through the input's printer (the lead, 2026-12-24): `y^5+y=x` as `y^5 + y = x` (shown
`y⁵ + y = x`); as typed when a side does not parse. -/
def curveText (f : String) : String :=
  match f.splitOn "=" with
  | [l, r] => match parseRaw l.trimAscii.toString, parseRaw r.trimAscii.toString with
    | .ok a, .ok b => s!"{readSrcText a} = {readSrcText b}"
    | _, _ => f
  | _ => f

/-- A typed curve's input `r where F` (or `r, where F`) split at its " where " (as C7a's parser reads it, `C7a.whereParts?`):
`(r, some F)`; anything else `(s, none)`. -/
def whereSplit (s : String) : String × Option String :=
  match C7a.whereParts? s with
  | some (r, f) => (r, some (curveText f))
  | none => (s, none)

/-- `r where F` written `r, where F` (the "Read as" line; the lead, 2026-12-20). -/
def whereComma (s : String) : String :=
  match whereSplit s with
  | (r, some f) => s!"{r}, where {f}"
  | (r, none) => r

/-- **The integration constant's name** (the lead, 2026-12-21): `C`, unless the input uses `C` (as the variable, a
parameter or any symbol); then the first of `C₁`, `C₂`, … whose Unicode and ASCII spellings (`C₁`, `C1`) are both
absent from the input. -/
def constName (input : String) : String := Id.run do
  let isName (c : Char) : Bool := c.isAlphanum || c == '_' || ('₀' ≤ c && c ≤ '₉')
  -- the input's names: maximal runs of name characters
  let (ts, cur) := input.toList.foldl (fun (acc : List String × String) c =>
    if isName c then (acc.1, acc.2.push c) else if acc.2.isEmpty then acc else (acc.2 :: acc.1, "")) ([], "")
  let toks : List String := if cur.isEmpty then ts else cur :: ts
  if !toks.contains "C" then return "C"
  for k in [1:1000] do
    let sub := String.map (fun d => Char.ofNat (d.toNat - '0'.toNat + '₀'.toNat)) (toString k)
    if !toks.contains ("C" ++ sub) && !toks.contains ("C" ++ toString k) then return "C" ++ sub
  return "C"

/-- The reason of a refusal by `whereDiff` (the headline then shows the input as typed, `headlineLhs`). -/
def whereDiffReason : String := "the integrand as typed (∫, differential, RootOf)"

/-- **The ∫ line's left side**, as `toResult` prints it before styling: `∫ integrand dx` (a typed curve's clause apart). -/
def headlineLhs (o : Outcome) : String :=
  -- a refusal by `whereDiff` (a differential, `∫`, `RootOf`): the integrand as typed, with `∫` and `dx` only where it
  -- has none (analytic, 2026-12-25: a refused `y dy where …` was headed `∫ y dy dx`, and the reader drops every `∫`)
  if o.reason == some whereDiffReason then
    let part := (whereSplit o.input.trimAscii.toString).1.trimAscii.toString
    let hasD := match lex part with | .ok toks => (differential? toks).isSome | .error _ => false
    s!"{if part.startsWith "∫" then "" else "∫ "}{part}{if hasD then "" else s!" d{o.var}"}"
  else
  -- a refused input too through the input's printer (an exponent that is a power in brackets), not as typed (analytic,
  -- 2026-12-24: `x^2^64` was shown `x²^64`)
  let integ := o.integrand.getD (match parseD o.input with
    | .ok (src, _) => if (o.input.splitOn " where ").length > 1 then o.input else readSrcText src
    | .error _ => o.input)
  s!"∫ {(whereSplit integ).1} d{o.var}"

/-- **The ∫ line's right side** for an `integral` answer, as `toResult` prints it before styling: `formula + C`. -/
def headlineRhs (o : Outcome) : String :=
  let cN := constName o.input
  (match o.display with
    | some "0" | none => cN
    | some d => s!"{d} + {cN}") ++ (((whereSplit (o.integrand.getD o.input)).2.map (s!", where {·}")).getD "")

/-- **Ambiguous printed texts** (the final review 3, 2026-12-24): every formula the answer prints (the integrand as the
"Read as" line and the ∫ line show it, the answer, the formulas inside its sentences), in the Unicode display, read by
the tool's reader as printed and as the other common convention groups it (`Display.otherConvention`: `2^−1x` as
`2^(−1x)`, `1/2x` as `1/(2x)`); those whose two readings differ. -/
def Outcome.ambiguousTexts (o : Outcome) (ps : List String) : List String :=
  -- the integrand exactly as the ∫ line shows it (`headlineLhs`, which prints a refused input through the input's printer)
  let lhs := headlineLhs o
  let integ := ((lhs.drop 2).toString.dropEnd (s!" d{o.var}").length).toString
  let texts := ([some integ, o.readAs.map whereComma, o.display].filterMap id).map (Display.math .unicode) ++
    o.sentenceForms.map (·.1)
  texts.eraseDups.filter fun t =>
    let t' := Display.otherConvention t
    t' != t && match FinalClaim.readOne o.var ps (DispCheck.prep t), FinalClaim.readOne o.var ps (DispCheck.prep t') with
      | some a, some b => !FinalClaim.strictTree a b
      | some _, none => true
      | _, _ => false

/-- Rational sample points for the non-emptiness check (exact; small numbers both sides of 0). -/
def samplePts : List ℚ :=
  [1, 1/2, 2, 1/3, -1, -1/2, 3, -2, 1/10, -1/10, 5, 10, -3, -10, 3/2, 100, -100, 1/100, 0, 3/4, 5/6, 9/10, 7/3, -7/3,
   1/7, -1/7, 13/5, -13/5]

/-- **The final claim** (the lead's decision for Preview.4, 2026-12-24): "Proved in Lean, exactly as shown" only from one
of four checks, each run on the formula `d` and the integrand `fs` read back from the finished text on the screen
(checkC by `curveCheck`, passed in as `curveOk`),
with the set from its own theorem: `checkArcIv` (`QIRoute.SetWit.check`; `checkArcIv_sound`: the whole interval
`p < x < q`), `checkFloor` (`Proved.byF`; the whole line, the formula's limit taken where it is undefined), `checkA`
(`Proved.byA` with the producer's evidence; on each interval where both are defined, or every real `x` /
"where the integrand is defined" when `condLine` proves the trees defined everywhere). Otherwise the outcome is returned
unchanged and `weakerPass` decides its sentence. It never changes a formula or a verdict. -/
def finalClaim (o : Outcome) (d : Option (List Risch.Printed.DExpr)) (fs : Option (List Risch.Printed.DExpr))
    (ev : Risch.Printed.DExpr → Risch.Printed.DExpr → Option Risch.Display.Atoms.Evidence) (ps : List String := [])
    (curveOk : Bool := false) : Outcome :=
  match o.verdict, o.display with
  | "integral", some disp =>
    -- (0) checkC, the fourth checker (the lead, 2026-12-24): `curveCheck` read the curve, the integrand and the formula
    -- back from the screen and ran `Proved.byC` with a rational point passing `branchAt` (`Proved.byC_branch`); its
    -- proposal is the lead's sentence
    if curveOk && o.claim.kind == .routeProved then { o with claim := FinalClaim.promote o.claim } else
    -- the lead's decision for Preview.4 (2026-12-24): only checkA, checkFloor and checkArcIv give "exactly as shown", on
    -- the integrand and the formula read back from the finished text on the screen (`fs`, `d`), with the set from their
    -- theorems; every other answer gets the weaker sentence of `weakerPass`
    -- (1) checkArcIv, run by this check on the screen trees (`QIRoute.SetWit.check`; `checkArcIv_sound`: on the whole
    -- non-empty interval `p < x < q`)
    let arcOk : Bool := match o.setWit, d, fs with
      | some sw, some [t], some l => sw.check t l
      | _, _, _ => false
    if arcOk then
      { o with claim := FinalClaim.promote { o.claim with where_ := (o.setWit.map (·.where_ o.var)).getD .unstated,
                                                          quals := [], limitTaken := false },
               theoremForm := some disp, checked := true, main := some rArcIv, also := o.main.toList ++ o.also,
               detailNotes := o.detailNotes ++ ["proved as printed: checkArcIv accepts the formula and the integrand read " ++
                 "back from the screen on the whole interval (Risch.Display.Atoms.checkArcIv_sound)"] }
    else
    -- (1′) a formula with ⌊·⌋: analytic's floor check on every shown tree against every integrand tree (`Proved.byF`,
    -- `byF_sound`: the integrand is defined at every real point and the shown formula, with limits filled in where it
    -- is undefined, is an antiderivative on the whole line), so the whole-line sentence with "taking the formula's
    -- limit" is template 1
    if disp.contains '⌊' && o.claim.kind == .routeProved && o.claim.where_ == .everywhere && ps.isEmpty &&
        (match d, fs with
         | some ts, some fs => !ts.isEmpty && !fs.isEmpty && ts.all fun t => fs.all fun f =>
             match Risch.Display.Atoms.Floor.certify t f with
             | some e => Proved.byF t f e
             | none => false
         | _, _ => false) then
      { o with claim := { FinalClaim.promote o.claim with libraryForm := false }, theoremForm := some disp,
               checked := true, main := some rFloor, also := o.main.toList ++ o.also,
               detailNotes := o.detailNotes ++ ["proved as printed: analytic's floor check accepts this formula against " ++
                 "the integrand (Risch.Tool.Proved.byF_sound, from Risch.Display.Atoms.checkFloor_sound: the integrand is defined at every real point, and the " ++
                 "formula shown, with its limit taken where it is undefined, is an antiderivative on the whole line)"] }
    else
    -- (2) ADR 0078's checker on every shown tree against every integrand tree
    match d, fs with
    | some t, some fs =>
      if FinalClaim.accepts t fs ev then
        -- "for every real x" when both are proved defined everywhere (`condLine_sound`): `byA_sound` gives
        -- the derivative wherever both are defined, which is then every real point
        let everyX := ps.isEmpty && (t ++ fs).all FinalClaim.lineDefined
        -- where it holds: the route's set when its formula is `looseSame` as the tree shown (no ⌊·⌋), else the
        -- checker's own
        -- the set only from checkA's theorem (and condLine's), never a route's (the lead's decision, 2026-12-24)
        let cl := FinalClaim.claimFor o.var ps t fs
        let note := "proved as printed: ADR 0078's checker accepts this formula against " ++
          (if fs.length > 1 then "the integrand as typed and as read" else "the integrand") ++
          " (Risch.Display.Atoms.checkA_sound, through Risch.Tool.Proved.byA: for all values of the parameters, " ++
          "wherever both are defined)"
        let every := s!"every real {o.var}: the formula and the integrand are defined at every real point " ++
          "(Risch.Display.Atoms.condLine_sound)"
        -- the formula shown defined at every real point (`condLine_sound`): "both defined" is "the integrand
        -- is defined"
        let formulaEvery := ps.isEmpty && t.all FinalClaim.lineDefined
        { o with claim := if everyX then { cl with where_ := .everywhere, perInterval := false }
                          else if formulaEvery then { cl with where_ := .integrandDefined } else cl,
                 theoremForm := some disp, checked := true,
                 detailNotes := o.detailNotes ++ [note] ++ (if everyX then [every] else []),
                 -- the signed wording (ADR 0078 §14 item 3)
                 facts := o.facts ++ FinalClaim.oddRootFacts o.var ps (t ++ fs),
                 sentenceForms := o.sentenceForms ++ FinalClaim.oddRootForms o.var ps (t ++ fs) ++
                   FinalClaim.paramCondForms o.var ps t fs,
                 main := some rAtoms, also := o.main.toList ++ o.also }
      else o
    | _, _ => o
  | _, _ => o

/-- A curve's equation `l = r` as the curve polynomial `F = l − r` (`C7a.toXYE`, `C7a.curveOfXY?`), from a finished text. -/
def curveOfText (t : String) : Option (List Risch.GC.PQ) :=
  match (DispCheck.prep t).splitOn "=" with
  | [l, r] => (parseRaw s!"({l}) - ({r})").toOption.bind (C7a.toXYE false) |>.bind C7a.curveOfXY?
  | _ => none

/-- A sum of terms `(coefficient, power)` in the variable `v`, as input text (`5*y^4 + 1`), highest power first; each
coefficient printed by `coef`. -/
def termsSrc {α : Type} (coef : α → Option ℚ) (inner : α → String) (v : String) (ts : List (α × ℕ)) : String :=
  let one (a : α) (k : ℕ) : String :=
    let pw := if k == 0 then "" else if k == 1 then v else s!"{v}^{k}"
    match coef a with
    | some c =>
      let ct := s!"{c.num.natAbs}" ++ (if c.den == 1 then "" else s!"/{c.den}")
      let body := if k == 0 then ct else if c.num.natAbs == 1 && c.den == 1 then pw
        else if c.den == 1 then s!"{ct}*{pw}" else s!"({ct})*{pw}"
      (if c < 0 then "-" else "") ++ body
    | none => if k == 0 then inner a else s!"({inner a})*{pw}"
  match ts with
  | [] => "0"
  | (a, k) :: rest => rest.foldl (fun acc (b, m) =>
      let t := one b m
      if t.startsWith "-" then s!"{acc} - {(t.drop 1).toString}" else s!"{acc} + {t}") (one a k)

/-- A polynomial in `x`, as input text. -/
def pqSrc (p : Risch.GC.PQ) : String :=
  let ts := ((List.range (p.natDegree + 1)).reverse.filter fun j => p.coeff j != 0).map fun j => (p.coeff j, j)
  termsSrc some (fun _ => "") "x" ts

/-- **The curve's derivative in `y`**, `∂F/∂y = Σ i·Fᵢ(x)·yⁱ⁻¹` (`5y⁴ + 1`), through the input's printer, with the sign that
makes its leading coefficient positive (the condition is `≠ 0`). -/
def fyText (F : List Risch.GC.PQ) : Option String :=
  let n := F.length
  let terms : List (Risch.GC.PQ × ℕ) := (List.range n).filterMap fun (j : ℕ) =>
    if j == 0 then none else
    let c : Risch.GC.PQ := CompPoly.CPolynomial.C ((j : ℕ) : ℚ) * F.getD j (0 : Risch.GC.PQ)
    if c == 0 then none else some (c, j - 1)
  match terms.getLast? with
  | none => none
  | some (lc, _) =>
    let sg : ℚ := if lc.coeff lc.natDegree < 0 then -1 else 1
    let ts := (terms.map fun (c, k) => (CompPoly.CPolynomial.C sg * c, k)).reverse
    let src := termsSrc (fun (p : Risch.GC.PQ) => if p.natDegree == 0 then some (p.coeff 0) else none) pqSrc "y" ts
    (parseRaw src).toOption.map readSrcText

/-- **checkC, the fourth checker** (the lead, 2026-12-24): a typed curve's formula is "Proved in Lean, exactly as shown"
only when the curve, the integrand and the formula read back from the finished text on the screen (the "Read as" line and
both sides of the ∫ line, in Unicode and ASCII, each on its own) pass `Proved.byC` (with witnesses computed here from the
screen's curve), and a rational point found here passes `branchAt` (`Proved.byC_branch`: an open interval around it with a
continuous real branch, so the set is not empty). The sentence is the lead's text; otherwise "This formula is not proved".
Returns the outcome with the claim proposed (`routeProved`, the lead's sentence) and whether checkC and the point
passed; `finalClaim` (its step 0) is the one that sets template 1. -/
def curveCheck (o : Outcome) (disp : String) : Outcome × Bool :=
  let styled (t : String) : List String :=
    let u := Display.math .unicode t
    [u, Display.asciiText u (Display.usedNames o.input), Display.math .ascii t]
  let splitW (t : String) : Option (String × String) := match t.splitOn ", where " with
    | [a, b] => some (a, b)
    | _ => none
  let strip (pre suf t : String) : Option String :=
    match [pre, Display.asciiText pre (Display.usedNames o.input)].find? (t.startsWith ·) with
    | some p => let r := (t.drop p.length).toString; if r.endsWith suf then some (r.dropEnd suf.length).toString else none
    | none => none
  let cN := constName o.input
  let lhs := headlineLhs o
  let rhs := headlineRhs o
  let readY (t : String) : Option Risch.Printed.DExpr :=
    if t.isEmpty then none else FinalClaim.readOne o.var [] (DispCheck.prep t) (some "y")
  -- the integrand: the "Read as" line's part before ", where", and the ∫ line's left side
  let raTexts := (o.readAs.map whereComma).toList.flatMap styled
  let iTexts := (raTexts.map fun t => ((splitW t).map (·.1)).getD "") ++
    (styled lhs).map fun t => (strip "∫ " s!" d{o.var}" t).getD ""
  -- the answer and the curve: the ∫ line's right side, `formula + C, where curve`
  let rTexts := styled rhs
  let aTexts := rTexts.map fun t => ((splitW t).bind fun (a, _) => strip "" s!" + {cN}" a).getD ""
  let cTexts := (raTexts ++ rTexts).map fun t => ((splitW t).map (·.2)).getD ""
  let same (l : List (Option Risch.Printed.DExpr)) : Option Risch.Printed.DExpr := match l with
    | some r :: rest => if rest.all (·.any (FinalClaim.strictTree r ·)) then some r else none
    | _ => none
  let fTree := same (iTexts.map readY)
  let dTree := same (aTexts.map readY)
  let curves := cTexts.map curveOfText
  let F? : Option (List Risch.GC.PQ) := match curves with
    | some F :: rest => if rest.all (· == some F) then some F else none
    | _ => none
  let squash (t : String) : String := String.ofList (t.toList.filter fun c => !c.isWhitespace)
  let layoutOk := [100, 72, 40].all fun w =>
    let m := Display.math .unicode
    squash (String.join (Display.formulaLines (m lhs) (m rhs) w)) == squash (s!"{m lhs} = {m rhs}")
  let notShown : Outcome × Bool := ({ o with detailNotes := o.detailNotes ++ ["not proved as printed: the finished text (the \"Read as\" " ++
    "line, or the integrand, the answer or the curve on the ∫ line, in Unicode or ASCII) does not read back to one curve, " ++
    "one integrand and one formula, or checkC (Risch.Tool.Proved.byC) or the branch point (branchAt) did not accept them"] }, false)
  match F?, fTree, dTree with
  | some F, some f, some t =>
    if !layoutOk || disp.isEmpty then notShown else
    let C := CurveProved.curveOf F
    match CurveProved.invMod C (Risch.Display.Curve.reduce C C.Fy) with
    | none => notShown
    | some W =>
      let wit := CurveProved.witsFor C [t, f]
      let pts : List ℚ := samplePts ++ ((List.range 21).map fun i => ((i : ℤ) - 10 : ℚ))
      let pt := pts.findSome? fun x₀ =>
        (C7a.ratRootsAt F x₀).find? (fun y₀ => Risch.Display.Curve.branchAt C x₀ y₀ t f) |>.map (x₀, ·)
      match Proved.byC ⟨t, []⟩ f C W wit, pt, fyText F, cTexts.head? with
      | true, some (x₀, y₀), some fy, some _ =>
        let curveTxt := ((whereSplit (o.integrand.getD o.input)).2).getD ""
        let wh := s!"for every continuous real y({o.var}) with {curveTxt}, on each interval where {fy} ≠ 0 " ++
          "and the integrand and the formula shown are defined"
        let cl : Claims.Claim :=
          { o.claim with kind := .routeProved, quals := [], bases := [], limitTaken := false, perInterval := false,
                         numChecked := false, otherwise := none, where_ := .clause wh }
        let note := "proved as printed: checkC accepts the curve, the integrand and the formula read back from the " ++
          s!"screen, and the curve has the rational point ({o.var}, y) = ({Print.ratText x₀}, {Print.ratText y₀}) with a " ++
          "real branch through it on which every condition holds (Risch.Tool.Proved.byC_sound for every branch, " ++
          "Risch.Tool.Proved.byC_branch for the point)"
        let oc : Outcome :=
          { o with claim := cl, theoremForm := some disp, checked := true, main := some rCurve, also := [rCurveAll],
                   integrandShownOk := some true, answerShownOk := some true, detailNotes := o.detailNotes ++ [note] }
        (oc, true)
      | _, _, _, _ => notShown
  | _, _, _ => notShown

/-- **The proof pass, after every route** (the lead, 2026-12-24): the final claim, the only place template 1 is set,
on every integral answer with a formula. With `atoms := false` (when too little time is left) only the read-back
comparison with the route's own theorem runs. The trig stopgap runs only for a formula with `⌊·⌋`. -/
def proofPass0 (o : Outcome) (atoms : Bool := true) : Outcome :=
  -- the trig stopgap first, for a formula with ⌊·⌋ (its proposal is decided below like every route's)
  let o := if atoms && (o.display.getD "").contains '⌊' then stopgapPass o else o
  let ev : Risch.Printed.DExpr → Risch.Printed.DExpr → Option Risch.Display.Atoms.Evidence :=
    if atoms then Risch.Display.Atoms.Prod.certify else fun _ _ => none
  -- a typed curve (`… where F = 0`; not a plain integrand for the parser): read back with `y`; the one checker does
  -- not take `y` (no integrand trees)
  match o.verdict, o.display with
  | "integral", some disp =>
    if (C7a.whereParts? o.input).isSome then
      let (oc, ok) := curveCheck o disp
      if ok then finalClaim oc none none ev (curveOk := true) else oc
    else plain o disp ev
  | v, _ =>
    if v != "notElementary" && !(match o.claim.kind with | .checkFailed _ => true | _ => false) then
      finalClaim o none none ev else
    -- the power sentences ("x^n is taken for x > 0."): a not-elementary theorem, and the existence of a withdrawn
    -- formula, read the input's powers the same way
    let o' := finalClaim o none none ev
    match parseD o.input with
    | .ok (src, _) =>
      if !o.input.contains '^' then o' else
      let ps := srcParams o.var src
      let fsAll := (FinalClaim.integrandTrees o.var ps src o.readAs).getD []
      let pf := (FinalClaim.powFacts o.var ps [] fsAll).filter (!o'.facts.contains ·)
      if pf.isEmpty then o' else
      { o' with facts := o'.facts ++ pf, sentenceForms := o'.sentenceForms ++ FinalClaim.powForms o.var ps [] fsAll }
    | .error _ => o'
where
  plain (o : Outcome) (disp : String)
      (ev : Risch.Printed.DExpr → Risch.Printed.DExpr → Option Risch.Display.Atoms.Evidence) : Outcome :=
  match parseD o.input with
  | .ok (src, _) =>
    let ps := srcParams o.var src
    let d := FinalClaim.readBack o.var ps disp o.asciiForm
    -- the integrand's trees (as typed, and as read): for the power sentences, which say how the input's powers are read
    let fsAll := FinalClaim.integrandTrees o.var ps src o.readAs
    -- **the finished text** (the lead, 2026-12-24, after the final review): the "Read as" formula and both sides of the
    -- ∫ line exactly as `Result.toText` sends them to the terminal and the web page (`Display.math`: the Unicode display,
    -- superscripts and all; the ASCII style, `Display.asciiText` of it), read back: the integrand to a tree the claim
    -- covers (as typed, or as read), the answer to the shown tree; and the line layout changes only spaces. If any of it
    -- fails, no "exactly as shown".
    let styled (t : String) : List String :=
      let u := Display.math .unicode t
      [u, Display.asciiText u (Display.usedNames o.input), Display.math .ascii t]
    let strip (pre suf t : String) : Option String :=
      let pres := [pre, Display.asciiText pre (Display.usedNames o.input)]
      match pres.find? (t.startsWith ·) with
      | some p => let r := (t.drop p.length).toString; if r.endsWith suf then some (r.dropEnd suf.length).toString else none
      | none => none
    let lhs := headlineLhs o
    let rhs := headlineRhs o
    let cN := constName o.input
    let iTexts : List String := ((o.readAs.map whereComma).toList.flatMap styled) ++
      ((styled lhs).map fun t => (strip "∫ " s!" d{o.var}" t).getD "")
    -- each finished text read back on its own (the final review 2: never against a list that contains it): all must give
    -- one tree, the screen's, and that tree must be the integrand as typed (the tree integrated); it is then the only
    -- integrand any check uses (the lead's rule, 2026-12-24: the theorem's integrand is the tree read back from the screen)
    let readings := iTexts.map fun t => if t.isEmpty then none else FinalClaim.readOne o.var ps (DispCheck.prep t)
    let typed : Option Risch.Printed.DExpr := (ToDExpr.ofSrcP o.var none ps true src).map LitFold.litFold
    let screenT : Option Risch.Printed.DExpr := match readings with
      | some r :: rest => if rest.all (·.any (FinalClaim.strictTree r ·)) then some r else none
      | _ => none
    -- the screen tree is checked, and so is the integrand as typed when the "Read as" line rewrites it (`(sec 2x)^(-1)` is
    -- shown `1/sec(2x)`): every check must accept both, so the claim is about the integrand on the screen
    let integrandOk := screenT.isSome && typed.isSome
    let fs : Option (List Risch.Printed.DExpr) := if !integrandOk then none else
      match screenT, typed with
      | some r, some ty => some (if FinalClaim.strictTree ty r then [r] else [r, ty])
      | _, _ => none
    -- a zero answer is printed as the constant alone ("= C"): its formula is 0
    let aTexts : List String := if disp == "0" then ["0"] else (styled rhs).map fun t => (strip "" s!" + {cN}" t).getD ""
    let answerOk := match d with
      | some [t0] => aTexts.all fun t => !t.isEmpty &&
          (FinalClaim.readOne o.var ps (DispCheck.prep t)).any (FinalClaim.strictTree t0 ·)
      | _ => false
    let squash (t : String) : String := String.ofList (t.toList.filter fun c => !c.isWhitespace)
    let layoutOk := [100, 72, 40].all fun w =>
      let m := Display.math .unicode
      squash (String.join (Display.formulaLines (m lhs) (m rhs) w)) == squash (s!"{m lhs} = {m rhs}")
    let shownOk := integrandOk && answerOk && layoutOk
    let o := if shownOk then o else
      { o with detailNotes := o.detailNotes ++ ["not proved as printed: the finished text (the \"Read as\" line, the " ++
                 "integrand or the answer on the ∫ line, as printed in Unicode or ASCII) does not read back to the trees " ++
                 "the check proved"] }
    -- no limit on constants: the limit of 2026-12-24 morning (10⁶, then 10¹²) was for the old `sqfDecomp`'s cost, not
    -- the checker's (analytic: `accepts` 0.1–0.2 s up to 10²⁴ on 1/(3x² + c))
    let o' := finalClaim { o with screenIntegrand := screenT.filter fun _ => integrandOk } (if shownOk then d else none) fs ev ps
    -- "x^n is taken for x > 0." for each power with a non-literal exponent, in the formula shown or only in the
    -- integrand (the lead, 2026-12-24), whatever the claim
    -- also for a not-elementary answer, whose theorem reads the powers the same way (analytic's review, 2026-12-24)
    let pf := if (o'.verdict == "integral" || o'.verdict == "notElementary") && (disp.contains '^' || o.input.contains '^') then
      (FinalClaim.powFacts o.var ps (d.getD []) (fsAll.getD [])).filter (!o'.facts.contains ·) else []
    let pform := if pf.isEmpty then [] else FinalClaim.powForms o.var ps (d.getD []) (fsAll.getD [])
    let aOk := answerOk && layoutOk
    { o' with facts := o'.facts ++ pf, sentenceForms := o'.sentenceForms ++ pform, integrandShownOk := some integrandOk, answerShownOk := some aOk }
  | .error _ => finalClaim o none none ev

/-- A route's numerical check of exactly the formula shown, by its note (C7a's display, root-sum and branch checks, the
ℚ(i) route's, a separately found formula's, the existence route's). -/
def Outcome.routeCheckedShown (o : Outcome) : Bool :=
  o.notes.any fun n => [C7a.dispChecked, C7a.sumsChecked, C7a.branchChecked, QIRoute.noteNumeric,
    Explain.existsChecked, Explain.separateChecked].contains n

/-- **The weaker sentence** (the lead's decision for Preview.4, 2026-12-24): an answer that checkA, checkFloor or
checkArcIv did not prove as printed states only what its theorem supports for the integrand as typed. The integrateExpr
route: `Risch.Analytic.A6c.realForm_cross_unconditional` gives an antiderivative on each open interval where its
integrand's conditions hold; that integrand (`DExpr.ofExpr`, defined exactly where those conditions hold,
`definedAt_ofExpr_iff`) must be the integrand on the screen, and a point where it is defined must be found
(`Atoms.pointAt_sound`): "An elementary antiderivative is proved in Lean to exist on each interval where the integrand is
defined." Every other answer: no claim (and no theorem named under --details). -/
def weakerPass (o : Outcome) : Outcome :=
  let failed := match o.claim.kind with | .checkFailed _ => true | _ => false
  if !((o.verdict == "integral" && !o.claim.kind.isShown) || failed) then o else
  let screen : Option Risch.Printed.DExpr := o.screenIntegrand <|> (if failed then
    (match parseD o.input with
     | .ok (src, _) => (ToDExpr.ofSrcP o.var none (srcParams o.var src) true src).map LitFold.litFold
     | .error _ => none) else none)
  let ok := match o.routeIntegrand, screen with
    | some r, some t => FinalClaim.strictTree (LitFold.litFold r) t &&
        samplePts.any fun x₀ => Risch.Display.Atoms.pointAt x₀ [] t t
    | _, _ => false
  if ok then
    { o with claim := { kind := (if failed then o.claim.kind else .existsOnly), where_ := .integrandDefined,
                        perInterval := true, numChecked := o.claim.numChecked },
             detailNotes := o.detailNotes ++ ["proved to exist: Risch.Analytic.A6c.realForm_cross_unconditional (one " ++
               "antiderivative on each open interval where the integrand's conditions hold); the integrand it is about " ++
               "is the integrand on the screen (Risch.Printed.definedAt_ofExpr_iff)"] }
  else
    -- checked numerically: the claim's own check, the display check of this run on exactly the shown text, or a route's
    -- numerical check of the shown formula (along each real branch for a typed curve)
    let numOk := o.claim.numChecked || o.numChecked.isSome || o.routeCheckedShown
    { o with claim := { kind := .noClaim, numChecked := numOk,
                        otherwise := if failed then some ("A formula was found, but it failed one of the tool's checks, so " ++
                            "it isn't shown. No proof in Lean is claimed for it.")
                          else if o.display.isNone then some "No proof in Lean is claimed for this answer." else none },
             main := none, also := [],
             detailNotes := o.detailNotes ++ ["no proof is claimed: only checkA, checkFloor and checkArcIv prove a formula " ++
               "as printed in this version, and no theorem here is shown to be about the integrand as typed"] }

/-- **The powers' conditions in the proved sentence** (the final review, 2026-12-24): each line "u^v is taken for B > 0."
(the power sentences and the odd roots') becomes the condition `B > 0` at the head of the proved sentence's set, and the
line goes; a sentence that proves nothing ("This formula is not proved") keeps the line. -/
def basesPass (o : Outcome) : Outcome :=
  let proved := o.claim.kind.isShown || match o.claim.kind with
    | .existsOnly | .notElem | .checkFailed _ => true
    | _ => false
  if !proved then o else
  let base? (f : String) : Option String :=
    match f.splitOn " is taken for " with
    | [_, b] => if b.endsWith " > 0." then some ((b.dropEnd " > 0.".length).toString ++ " > 0") else none
    | _ => none
  let bs := o.facts.filterMap base?
  if bs.isEmpty then o else
  { o with claim := { o.claim with bases := (o.claim.bases ++ bs).eraseDups },
           facts := o.facts.filter fun f => (base? f).isNone }

/-- **The integrand on the screen, read back** (the lead, 2026-12-25): the "Read as" line and the ∫ line's left side,
in Unicode and ASCII, each read back on its own, must give one tree, equal to the integrand the answer's theorem is
about (`routeIntegrand` when the route recorded it, else the input as typed), as the same tree or as the same function
(`looseSameNeg`: `looseSame` after `negPow` on both sides); for a typed curve (`r where F = 0`), read with `y` and compared strictly, and the curve on the screen must
be the typed one. -/
def integrandShownMatches (o : Outcome) : Bool :=
  let styled (t : String) : List String :=
    let u := Display.math .unicode t
    [u, Display.asciiText u (Display.usedNames o.input), Display.math .ascii t]
  let strip (pre suf t : String) : Option String :=
    match [pre, Display.asciiText pre (Display.usedNames o.input)].find? (t.startsWith ·) with
    | some p => let r := (t.drop p.length).toString; if r.endsWith suf then some (r.dropEnd suf.length).toString else none
    | none => none
  let same (l : List (Option Risch.Printed.DExpr)) : Option Risch.Printed.DExpr := match l with
    | some r :: rest => if rest.all (·.any (FinalClaim.strictTree r ·)) then some r else none
    | _ => none
  let raTexts := (o.readAs.map whereComma).toList.flatMap styled
  let lhsTexts := (styled (headlineLhs o)).map fun t => (strip "∫ " s!" d{o.var}" t).getD ""
  match whereSplit o.input with
  | (r, some f) =>
    -- a typed curve: the integrand before ", where", the curve after it, on both lines
    let splitW (t : String) : Option (String × String) := match t.splitOn ", where " with
      | [a, b] => some (a, b)
      | _ => none
    let iTexts := (raTexts.map fun t => ((splitW t).map (·.1)).getD "") ++ lhsTexts
    let readY (t : String) : Option Risch.Printed.DExpr :=
      if t.isEmpty then none else FinalClaim.readOne o.var [] (DispCheck.prep t) (some "y")
    let typed := (parseD r).toOption.bind fun (src, d) =>
      if d.isSome then none else (ToDExpr.ofSrcP o.var (some "y") [] true src).map LitFold.litFold
    -- the curve on the "Read as" line, and the curve clause the headline prints (from `integrand`), both the typed one
    let curveOk := match curveOfText f with
      | some F => raTexts.all (fun t => ((splitW t).bind fun (_, c) => curveOfText c) == some F) &&
          ((whereSplit (o.integrand.getD o.input)).2.bind curveOfText) == some F
      | none => false
    -- the ∫ line's left side has no curve (it is on the right side): only its integrand is read
    curveOk && match same (iTexts.map readY), typed with
      | some t, some ty => FinalClaim.strictTree ty t
      | _, _ => false
  | (_, none) =>
    match parseD o.input with
    | .ok (src, _) =>
      let ps := srcParams o.var src
      let iTexts := raTexts ++ lhsTexts
      let readings := iTexts.map fun t => if t.isEmpty then none else FinalClaim.readOne o.var ps (DispCheck.prep t)
      let target : Option Risch.Printed.DExpr := match o.routeIntegrand with
        | some r => some (LitFold.litFold r)
        | none => (ToDExpr.ofSrcP o.var none ps true src).map LitFold.litFold
      -- the same tree, or the same function (`Risch.Display.Atoms.looseSameNeg_sound`, from `looseSame_sound` and
      -- `negPow_agree`: defined at the same points and equal there): the "Read as" form writes `tan(x)^-1` as `1/tan(x)`
      -- an integrand no tree represents (a real cube root `∛`, the known gap; the lead, 2026-12-25): each text on the
      -- screen is read by the tool's own input reader, as if typed (`parseD`, then `lowerIn`, the lowering the engine
      -- runs on an input), and must give exactly the internal integrand (`Expr` and obligations) the input gives. Two
      -- texts made by one printing step are never compared.
      let lowSame : Bool := match parseD o.input with
        | .ok (src0, _) => match lowerIn o.var src0 with
          | .ok l0 => !iTexts.isEmpty && iTexts.all fun t => !t.isEmpty &&
              match parseD (DispCheck.prep t) with
              | .ok (s2, none) => match lowerIn o.var s2 with
                | .ok l => decide (l.expr = l0.expr) && decide (l.obligations = l0.obligations)
                | .error _ => false
              | _ => false
          | .error _ => false
        | .error _ => false
      -- a `RootOf(F)` input (ADR 0065 C7a): each text read by C7a's own input reader (`C7a.toXYE`, `C7a.rootOfArg`,
      -- `C7a.curveOfXY?`), as if typed, must give the input's integrand (compared by its derived `Repr`, every
      -- constructor and field) and the input's curve polynomial
      let rootRead (txt : String) : Option (String × List Risch.GC.PQ) := do
        let src ← (parseRaw txt).toOption
        let r ← C7a.toXYE true src
        let fS ← C7a.rootOfArg src
        let F ← (C7a.toXYE false fS).bind C7a.curveOfXY?
        pure (toString (repr r), F)
      let rootSame : Bool := (o.input.splitOn "RootOf").length > 1 &&
        match rootRead o.input with
        | some r0 => !iTexts.isEmpty && iTexts.all fun t => !t.isEmpty && rootRead (DispCheck.prep t) == some r0
        | none => false
      match same readings, target with
      | some t, some ty => FinalClaim.strictTree ty t || Risch.Display.Atoms.looseSameNeg ty t
      | _, _ => lowSame || rootSame
    | .error _ => false

/-- **"Not elementary" and "proved to exist" only about the integrand on the screen** (the lead, 2026-12-25, after the
final review 4: `cos(x)/x/cos(x)^-1` was shown `∫ cos(x)/x/1/cos(x) dx` under "cannot be written as an elementary
formula. Proved in Lean"). A not-elementary answer, or one that claims only existence (its formula not shown, or not
printed), keeps its claim only when `integrandShownMatches`; otherwise it is not answered, and says why. -/
def integrandGate (o : Outcome) : Outcome :=
  -- an answer the result will word "has an elementary antiderivative, but this version can't print it yet. Proved in
  -- Lean" (`Result`'s claim for a non-answer: the same test as there)
  let notPrintedLater : Bool := o.claim.kind == .unset && o.verdict != "integral" && o.verdict != "notElementary" &&
    o.kind != "timeLimit" && o.kind != "parseError" &&
    ((o.reason.getD "").contains "integral, not printed" || o.plainReason == some Explain.routedNotShown ||
      o.plainReason == some C7a.notPrinted || o.plainReason == some Explain.paramNotPrinted)
  let existence : Bool := notPrintedLater || match o.claim.kind with
    | .existsOnly | .checkFailed _ | .notPrinted => true
    | _ => false
  if !(o.verdict == "notElementary" || existence) then o else
  if integrandShownMatches o then o else
  { o with verdict := "notAnswered", kind := "refused", display := none, answer := none, asciiForm := none,
           provedForm := none, theoremForm := none, claim := {}, main := none, also := [], notes := [], facts := [],
           holds := "", sentenceForms := [],
           plainReason := some ("The integrand could not be printed so that it reads back as exactly the integrand " ++
             "the proof is about, so no result is claimed for it."),
           reason := some s!"{o.route}: {o.verdict}, not shown (the integrand on the screen does not read back to the theorem's integrand)",
           detailNotes := o.detailNotes ++ ["no claim: the integrand on the screen (the \"Read as\" line and the ∫ " ++
             "line, Unicode and ASCII) does not read back to the integrand the theorem is about"] }

/-- **The proof pass**: `proofPass0` (the final claim), then `weakerPass` (the weaker sentence or none), then the powers'
conditions put into the sentence (`basesPass`), then `integrandGate` (not-elementary and existence claims only about the
integrand on the screen). -/
def proofPass (o : Outcome) (atoms : Bool := true) : Outcome :=
  integrandGate (basesPass (weakerPass (proofPass0 o atoms)))

/-- **The stopgap under a time limit** (the lead, 2026-12-23: it must never cost an answer): `stopgapPass` only if the
run, started at `startMs` (`IO.monoMsNow`), took at most 3/4 of the limit (45 s of the default 60, as C7a's budget);
otherwise the answer keeps today's wording. The largest cost measured for the check was +5 s (ADR 0070 §28.31). -/
def stopgapWithin (limitSecs startMs : Nat) (o : Outcome) : IO Outcome := do
  let now ← IO.monoMsNow
  return if now - startMs ≤ limitSecs * 750 then proofPass o else o

/-- **The ASCII form is the formula shown** (the lead, 2026-12-24): when an answer's ASCII form does not read back to
exactly the display's tree (integrateExpr's exact form has `log(u)` where the display has `log|u|`), it is replaced by
the display's own text in plain letters (`DispCheck.prep`: `log(abs(u))`, `sqrt(…)`); if that does not read back either,
the answer has no ASCII form. -/
def sameAscii (o : Outcome) : Outcome :=
  match o.verdict, o.display, o.asciiForm with
  | "integral", some d, some a =>
    let yv := if (C7a.whereParts? o.input).isSome then some "y" else none
    let ps := match parseD o.input with | .ok (src, _) => srcParams o.var src | .error _ => []
    -- a display that does not read back at all (`x^x`, a parameter exponent): nothing to compare with; the route's
    -- ASCII form stays (its claim is then never template 1, which needs the read-back)
    if (FinalClaim.readBack o.var ps d none yv).isNone then o else
    match FinalClaim.readBack o.var ps d (some a) yv with
    | some [_] => o
    | _ =>
      let p := DispCheck.prep d
      match FinalClaim.readBack o.var ps d (some p) yv with
      | some [_] => { o with asciiForm := some p }
      | _ => { o with asciiForm := none }
  | _, _, _ => o

/-- The run. With `probe` (ADR 0065 C7a's per-run budget, `Tool/Main.lean`), an input that would go to the class runs
stops just before them, with verdict `pending`. With `proofPass := false` the trig stopgap is left to the caller
(`stopgapPass`, under its time check). -/
def runAfterDiff (s : String) (probe : Bool := false) (proofPass : Bool := true) : Outcome :=
  let o := (firstRoute topRoutes (s, probe)).getD (roundTrip (runCore s probe))
  let o := symbolGuard o
  -- an answer to a `∛` input printed with `∛` (§28.18), checked on both signs of the radicand, else unchanged: the
  -- run's own printed formula rewritten; failing that, the principal twin's formula read on the real branch (display
  -- only; it also prints an answer the run proved but could not print, as for `1/(x·∛(x³ + 1))`)
  let cb := s.contains '∛' || (s.splitOn "cbrt").length > 1
  let notPrinted := o.verdict == "unsupported" && (o.reason.getD "").contains "integral, not printed"
  let o := if cb && (o.verdict == "integral" || notPrinted) then
      match (parseD s).toOption with
      | none => o
      | some (src, _) =>
        match o.display.bind fun d => CbrtDisplay.rewriteAnswer d src o.var with
        | some d' =>
          let df := if o.displayFrom == "separate" then "separate" else "rewrite"
          -- ADR 0077 B2: the run's own formula rewritten with ∛ (checked numerically on both signs on this text): the
          -- shown formula is no longer the theorem's (template 1 → 2); the set is the claim's own
          let cl := match o.claim.kind with
            | .routeProved => { o.claim with kind := .otherForm, numChecked := true, limitTaken := false }
            | .otherForm | .existsOnly => { o.claim with numChecked := true }
            | _ => o.claim
          { o with display := some d', provedForm := (o.provedForm <|> o.display), displayFrom := df, claim := cl }
        | none =>
          let o2 := runCore (srcText (CbrtDisplay.toPrincipal src)) probe
          match o2.verdict, o2.display with
          | "integral", some d2 =>
            match CbrtDisplay.rewriteAnswer d2 src o.var (principal := true) with
            | some d' =>
              -- the principal twin's formula is found separately (template 3), also beside a run's own answer
              if o.verdict == "integral" then
                let cl2 : Claims.Claim :=
                  { kind := .existsOnly, numChecked := true, where_ := o.claim.where_, perInterval := o.claim.perInterval,
}
                { o with display := some d', provedForm := o.provedForm <|> o.display, claim := cl2 }
              -- the rewritten display passed `DispCheck` against the input (`rewriteAnswer`): say so
              -- the principal twin's formula is not the run's answer or a rewrite of it (the lead, 2026-12-21):
              -- only the existence is proved; the formula was checked numerically against the input
              -- (`rewriteAnswer`); the run's own proved answer is under --details, said to be a different form
              else { o with verdict := "integral", display := some d', plainReason := none, reason := none,
                            displayFrom := "separate", holds := Explain.existsProved,
                            notes := [Explain.separateChecked],
                            claim := { kind := .existsOnly, numChecked := true, perInterval := o.claim.perInterval,
                                       where_ := if o.claim.where_ == .unstated then .nearPoints none else o.claim.where_ },
                            detailNotes := ("the formula shown is a different form: found for the integrand " ++
                              "written with the principal root (^(1/3)), and checked numerically against this " ++
                              "integrand; it is not the run's proved answer") :: o.detailNotes }
            | none => o
          | _, _ => o
    else o
  -- `∛` is read as the real cube root, unlike `^(1/3)` (the lead, 2026-12-21): the "Read as" line says so
  let o := if o.readAs.isSome && (s.contains '∛' || (s.splitOn "cbrt").length > 1) && !o.readNotes.contains cbrtClause
    then { o with readNotes := o.readNotes ++ [cbrtClause] } else o
  -- arctanh is read by its definition (`arctanhDef`): the "Read as" line keeps the name and gives the definition
  -- (and so does the `∫ … dx` line)
  let o := match (parseRaw s).toOption with
    | some raw => if o.readAs.isSome && usesApp "arctanh" raw && !o.readNotes.contains arctanhClause then
        { o with readNotes := o.readNotes ++ [arctanhClause], integrand := o.integrand.map fun _ => readSrcText raw } else o
    | none => o
  let o := finalCheck s o
  -- ADR 0076 §13: arctan is input, so an answer whose display was withheld from ASCII only for its arctan has an ASCII
  -- form now (the display's own text, read back and compared by `asciiOf`); typed curves and symbolic constants keep
  -- theirs
  let o := if o.verdict == "integral" && o.asciiForm.isNone && (C7a.whereParts? s).isNone && o.symbolic.isEmpty then
      let a := o.display.bind (asciiOf · o.var)
      { o with asciiForm := a, asciiFromDisplay := a.isSome } else o
  let o := sameAscii o
  let o := if proofPass then Risch.Tool.proofPass o else o
  if ["refused", "unsupported", "needsInput", "parseError"].contains o.verdict then
    { o with kind := o.verdict, verdict := "notAnswered" }
  else o


/-- The `RootOf(…)` arguments in a source tree, in order. -/
partial def rootOfArgs : Src → List Src
  | .call "RootOf" a => [a]
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => rootOfArgs a ++ rootOfArgs b
  | .neg a | .paren a | .app _ a | .call _ a => rootOfArgs a
  | _ => []

/-- A source tree with every `RootOf(…)` replaced by `1` (to see what is outside them). -/
partial def dropRootOf : Src → Src
  | .call "RootOf" _ => .num "1"
  | .add a b => .add (dropRootOf a) (dropRootOf b) | .sub a b => .sub (dropRootOf a) (dropRootOf b)
  | .mul a b => .mul (dropRootOf a) (dropRootOf b) | .div a b => .div (dropRootOf a) (dropRootOf b)
  | .pow a b => .pow (dropRootOf a) (dropRootOf b)
  | .neg a => .neg (dropRootOf a) | .paren a => .paren (dropRootOf a)
  | .app f a => .app f (dropRootOf a) | .call f a => .call f (dropRootOf a)
  | s => s

/-- **A typed curve's integrand, before every route** (the lead, 2026-12-25, after the final review 4 and analytic's
review of 25feb4790). The curve's integration variable is `x` (`y` is a function of `x` on the curve). For `r where F`
(the part `r`) and for an input with `RootOf(…)` (the whole input): a leading `∫` is taken off (it was printed twice);
a trailing `dx` is read as `dx` and printed once; any other trailing differential, a second `dx`, or a stray one
elsewhere is refused with a sentence. For `RootOf(…)` inputs also: two different `RootOf(…)` (C7a reads only the
first, as one `y`) and a `y` outside every `RootOf(…)` (read as the root) are refused. Other inputs are unchanged (their
differential is the parser's). -/
def whereDiff (s : String) : Except String String :=
  let stray (ts : Array Tok) : Option String := ts.toList.findSome? fun t => match t with
    | .ident n => if n.length == 2 && n.startsWith "d" && (n.toList[1]!).isAlpha then some n else none
    | _ => none
  let strayMsg (n : String) (eg : String) : String :=
    s!"'{n}' looks like a differential: write it once, at the very end of the integrand (as in '{eg}'), or, for a " ++
      s!"product, write {"*".intercalate (n.toList.map Char.toString)}."
  let dropInt (t : String) : String :=
    let t := t.trimAscii.toString
    if t.startsWith "∫" then (t.drop 1).toString.trimAscii.toString else t
  -- the integrand part `r` without its trailing `dx`, or the refusal
  let diffPart (r : String) (what eg : String) : Except String String :=
    match lex r with
    | .error _ => .ok r
    | .ok toks =>
      match differential? toks with
      | none => match stray toks with
        | some n => .error (strayMsg n eg)
        | none => .ok r
      | some v =>
        if v != "x" then
          .error (s!"{what}; integrating with respect to {v} (d{v}) is not supported. Write the integrand without " ++
            s!"d{v}, or end it with dx.")
        else
          let r' := ((r.trimAscii.toString).dropEnd 2).toString.trimAscii.toString
          match lex r' with
          | .ok t2 =>
            if (differential? t2).isSome then
              .error s!"Write the differential once, at the end of the integrand (as in '{eg}')."
            else match stray t2 with
              | some n => .error (strayMsg n eg)
              | none => .ok r'
          | .error _ => .ok r'
  -- `∫` at most once, at the very start (analytic, 2026-12-25: the lexer skips every `∫`, so `∫ ∫ x^2` was answered as
  -- the single integral of x², and `∫ ∫ y where …` printed `∫ ∫ y dx`)
  let ints := (s.toList.filter (· == '∫')).length
  if ints > 1 || (ints == 1 && !(s.trimAscii.toString.startsWith "∫")) then
    .error ("Write ∫ at most once, at the start (as in '∫ x^2 dx'): repeated integrals, and ∫ anywhere else in the " ++
      "input, are not read by this version.")
  -- `Σ` is notation (a sum over roots), never a name (the lead, 2026-12-25)
  else if (match lex s with
      | .ok toks => toks.any fun t => match t with | .ident n => n.contains 'Σ' | _ => false
      | .error _ => false) then
    .error "Σ can't be used as a name, and sums can't be typed yet; write the terms out or choose another letter."
  else
  match C7a.whereParts? s with
  | some (r, f) => do
    -- the curve has no differential (the reviewer's final review 6: `y where y^3+y-x dy = 0` was answered as if `dy`
    -- were not there)
    -- (the lexer does not take `=`: each side is read for names)
    match lex (f.replace "=" "+") with
    | .ok ft => match stray ft with
      | some n => throw (s!"The curve after \"where\" is an equation in x and y, with no differential: remove " ++
          s!"'{n}' there (as in 'y where y^5 + y = x').")
      | none => pure ()
    | .error _ => pure ()
    let r' ← diffPart (dropInt r)
      "In \"r where F = 0\", y is a function of x and the integral is taken with respect to x" "y dx where y^5 + y = x"
    -- nothing taken off: the input as typed (its comma, and a second comma `whereParts?` would drop, stay)
    if r' == r then pure s else
    -- something taken off: the comma before " where ", if typed, stays
    let comma := match s.splitOn " where " with
      | r0 :: _ => (r0.toList.reverse.dropWhile (· == ' ')).head? == some ','
      | [] => false
    pure (if comma then s!"{r'}, where {f}" else s!"{r'} where {f}")
  | none =>
    if (s.splitOn "RootOf").length < 2 then .ok s else do
    let s' ← diffPart (dropInt s) "With RootOf(…), the integral is taken with respect to x" "RootOf(y^3 - x - 1) dx"
    match parseRaw s' with
    | .error _ => pure s'
    | .ok src =>
      let args := (rootOfArgs src).map srcText |>.eraseDups
      if args.length > 1 then
        throw (s!"This version reads one RootOf(…) per integrand, and here there are different ones " ++
          s!"({", ".intercalate (args.map (s!"RootOf({·})"))}). Several algebraic functions in one integrand are not " ++
          "supported yet.")
      if (names (dropRootOf src)).contains "y" then
        throw ("Outside RootOf(…), y is not the root: write the root as RootOf(…) each time, or name it y with " ++
          "'r where F = 0' (as in 'y^2 where y^3 = x + 1').")
      pure s'

/-- **The run** on an input: a typed curve's integrand first (`whereDiff`), then `runAfterDiff`. -/
def run (s : String) (probe : Bool := false) (proofPass : Bool := true) : Outcome :=
  match whereDiff s with
  | .ok s' => runAfterDiff s' probe proofPass
  | .error m => { input := s, verdict := "notAnswered", kind := "refused", plainReason := some m,
                  reason := some whereDiffReason }

/-- **UR: the time limit** (the lead, 2026-12-17; ADR 0070 §27.5 item 2): the answer when the run did not finish
within `secs` seconds. The run is in a child process (`Tool/Main.lean`), since a pure computation cannot be
interrupted. Its kind is `timeLimit`. -/
def timeLimitOutcome (s : String) (secs : Nat) : Outcome :=
  { input := s
    verdict := "notAnswered"
    kind := "timeLimit"
    plainReason := some s!"The run did not finish within {secs} s."
    limitSecs := secs
    reason := some s!"time limit ({secs} s)" }

/-- **ADR 0065 C7a's per-run budget** (the lead, 2026-12-19, option (a)): the answer when the class runs were tried
on the input and did not finish within `budget` seconds (the child's budget, 3/4 of the time limit `secs`). Its kind is
`timeLimit`, so the hint to raise `--time-limit` applies (the budget scales with it). -/
def c7aTimeOutcome (s : String) (secs budget : Nat) : Outcome :=
  { input := s
    verdict := "notAnswered"
    kind := "timeLimit"
    route := "runC7a"
    plainReason := some (s!"This integral was tried: CertiRisch's runs for algebraic integrands take this input, but " ++
      s!"they did not finish within {budget} s.")
    limitSecs := secs
    reason := some s!"runC7a: time budget ({budget} s of the {secs} s limit)" }

/-- The kind of a refusal, in the JSON's words. -/
def kindWords : String → String
  | "timeLimit" => "time limit"
  | "parseError" => "could not read the input"
  | "needsInput" => "needs more input"
  | "unsupported" => "not supported by this version"
  | "refused" => "not answered by this version"
  | k => k

/-! ## Rendering -/

def readingJson (r : Reading) (main : Bool) : Json :=
  Json.mkObj [("reading", Json.str r.reading), ("theorem", Json.str r.thm), ("file", Json.str r.file),
    ("claim", Json.str r.claim), ("applies", Json.bool r.applies), ("conditions", Json.str r.cond),
    ("main", Json.bool main)]

def optStr (k : String) (v : Option String) : List (String × Json) :=
  match v with | some s => [(k, Json.str s)] | none => []

/-! ## UR: the structured result (ADR 0070 §27) -/

/-- The outcome as shown (UR): the status lines and the "Holds" line exactly as `toResult` prints them (its two
render-time checks: an `integral` answer states where it holds, every answer states its proof status; the
integration constant's name; the wording that follows the display's origin). `claimsOk` reads these. -/
def Outcome.shownOutcome (o : Outcome) : Outcome :=
  -- every answer states where it holds and its proof status (the lead, 2026-12-16); the builders always do (the holds
  -- audit, §27.4: 0 of 231 answers needed it), and these keep it so
  let proofLines := [Explain.provedShort, Explain.provedCompact, Explain.proved, Explain.existsChecked,
    C7a.dispChecked, C7a.sumsChecked, C7a.branchChecked, Explain.separateChecked, QIRoute.noteCheckT, QIRoute.noteNumeric]
  let o := if o.verdict == "integral" && o.holds == "" then { o with holds := s!"Holds for every real {o.var}." } else o
  -- (U5's parametric answers state their status in their own line, decision 5)
  -- (C7a's notElementary sentences carry "(--details for the theorem)" themselves; the lead, 2026-12-20: one line)
  let o := if (o.verdict == "integral" || o.verdict == "notElementary") && o.route != "runE" && o.route != "routeExpr6" &&
      o.claim.kind != .noClaim &&
      !((o.route == "runC7a" || o.route == "runC7b") && o.verdict == "notElementary") && !o.notes.any proofLines.contains then
    { o with notes := o.notes ++ [if o.verdict == "integral" && !o.checked then Explain.provedCompact else Explain.provedShort] }
    else o
  -- the integration constant never clashes with a symbol of the input (the lead, 2026-12-21)
  let cN := constName o.input
  let fixC (t : String) : String := if cN == "C" then t else t.replace "C may differ" s!"{cN} may differ"
  let o := { o with holds := fixC o.holds, notes := o.notes.map fixC }
  -- the wording follows the display's origin (the lead, 2026-12-21): a separately found formula never carries a
  -- "proved in the form shown" or rewrite line; a rewrite whose proved form is not there is worded as separate
  let rewriteLines := [Explain.provedCompact, C7a.dispChecked, C7a.sumsChecked, C7a.branchChecked, Explain.provedShort]
  let o := if o.verdict == "integral" && (o.displayFrom == "separate" ||
      (o.displayFrom == "rewrite" && o.answer.isNone && o.provedForm.isNone)) then
    { o with displayFrom := "separate", holds := Explain.existsProved,
             notes := (o.notes.filter (!rewriteLines.contains ·)).filter (· != Explain.separateChecked) ++
               [Explain.separateChecked] }
    else o
  o

/-- A status line that points to the proved form under `--details` (the formula shown is not claimed proved itself). -/
def formLine (l : String) : Bool :=
  (l.splitOn "form shown by --details").length > 1 || (l.splitOn "--details for the proved form").length > 1 ||
    (l.splitOn "form shown under --details").length > 1 || (l.splitOn "the proved form").length > 1

/-- A status line that calls the formula shown proved, as printed. -/
def asPrintedLine (l : String) : Bool :=
  !formLine l && (l == Explain.provedShort || l == Explain.proved || l == Explain.provedChecked ||
    l == QIRoute.noteCheckT || l.startsWith "Proved for all parameter values" || l.startsWith "Proved in Lean for ")

/-- A status line that says how a formula that is not the theorem's own was obtained: a rewrite of the proved form,
a separately found formula, or only the existence proved (each with its check). -/
def rewriteLine (l : String) : Bool :=
  formLine l || [Explain.existsChecked, Explain.existsProved, Explain.separateChecked, Explain.routedChecked,
    Explain.provedCompact, Explain.provedNotRechecked, QIRoute.noteNumeric, C7a.dispChecked, C7a.sumsChecked,
    C7a.branchChecked].contains l

/-- **The display claims** (the lead, 2026-12-21; both directions and every route, 2026-12-23), read on the lines as
shown (`shownOutcome`), for an `integral` answer with a formula:
(a) a line calling the formula shown proved (`asPrintedLine`) stands only next to the theorem's own formula: the
    display is exactly `theoremForm`;
(b) a line pointing to the proved form under `--details` (`formLine`) has that form there (`answer` or
    `provedForm`), and it is the theorem's own formula;
(c) conversely, a formula that is not the theorem's own carries a line saying how it was obtained (`rewriteLine`);
(d) a line saying the formula was checked numerically stands only where a check of this run accepted exactly the text
    shown (`numChecked`);
(e) a theorem line (main or also) about "the printed formula" stands only next to the theorem's formula.
`web/parity/compare.py check` checks (b)'s first half over the parity inputs. -/
def Outcome.claimsOk (o : Outcome) : Bool :=
  -- ADR 0077 B2: a claimed outcome is checked on its typed claim, not on prose: template 1 needs the display to be the
  -- theorem's formula; template 2 needs the theorem's formula under --details; "checked numerically" (templates 2 and
  -- 3) needs a check of this run on exactly the shown text (rule (d))
  if o.claim.kind != .unset then
    let numOk := !o.claim.numChecked || (o.numChecked.isSome && o.numChecked == o.display)
    let k := o.claim.kind
    match o.verdict with
    | "integral" =>
      if k.isShown then o.display.isSome && o.theoremForm == o.display
      else match k with
        | .stated => o.display.isSome && (o.theoremForm.map Display.asciiText) == (o.display.map Display.asciiText)
        | .otherForm => numOk && (o.answer.isSome || o.provedForm.isSome) &&
            (o.theoremForm == o.answer || o.theoremForm == o.provedForm)
        -- a route's proposal (before `finalClaim`): its theorem's formula is the shown one, or under --details
        | .routeProved => numOk && (o.theoremForm == o.display ||
            ((o.answer.isSome || o.provedForm.isSome) && (o.theoremForm == o.answer || o.theoremForm == o.provedForm)))
        | .existsOnly => numOk
        -- no claim: "checked numerically" only with a check of this run on exactly the shown text, or a route's
        | .noClaim => !o.claim.numChecked || (o.numChecked.isSome && o.numChecked == o.display) || o.routeCheckedShown
        | _ => false
    | "notElementary" => k == .notElem
    | _ => !(k.isShown || k == .otherForm || k == .routeProved || k == .stated || k == .existsOnly || k == .notElem)
  else
  let o := o.shownOutcome
  match o.verdict, o.display with
  | "integral", some d =>
    let lines := o.holds :: o.notes
    let a := !lines.any asPrintedLine || o.theoremForm == some d
    let b := !lines.any formLine ||
      ((o.answer.isSome || o.provedForm.isSome) && (o.theoremForm == o.answer || o.theoremForm == o.provedForm))
    let c := o.theoremForm == some d || lines.any rewriteLine
    -- (d) "checked numerically" only where a check of this run accepted exactly the text shown
    let numLine (l : String) : Bool := (l.splitOn "hecked numerically").length > 1
    let dd := !lines.any numLine || o.numChecked == some d
    -- (e) a theorem line about "the printed formula" (or "the printed one", "as printed") only next to that theorem's
    -- formula; a line saying the printed formula is not proved is not such a claim
    let aboutPrinted (r : Reading) : Bool := (r.claim.splitOn "printed").length > 1 && (r.claim.splitOn "not proved").length == 1
    let e := !((o.main.toList ++ o.also).any aboutPrinted) || o.theoremForm == some d
    a && b && c && dd && e
  | _, _ => true

/-- **The sentences' formulas read back** (the lead, 2026-12-24): every formula printed inside a sentence reads back, as
the final claim reads the shown text, to exactly the tree it was printed from (`ps`: the input's parameter names). -/
def formReadsBack (v : String) (ps : List String) (f : FinalClaim.SentForm) : Bool :=
  (FinalClaim.readOne v ps (DispCheck.prep f.1)).any fun r =>
    Risch.Display.Atoms.sameY (FinalClaim.negOne f.2) (FinalClaim.negOne r)

/-- (`formReadsBack`: exactly that tree, modulo `−u = (−1)·u` on both sides, `FinalClaim.negOne`.) -/
def Outcome.sentencesOk (o : Outcome) (ps : List String) : Bool :=
  o.sentenceForms.all (formReadsBack o.var ps)

/-- **ADR 0077 B2: a refusal's short reason** (the lead, 2026-12-23): name the part of the input that stopped the run
where the tool can see it (a product of a trigonometric factor with a root or another factor this version cannot combine
with it: "It can't yet combine √x with sin(x)."); a short given reason; otherwise a short general one. The list of
what is supported is in help. -/
def shortReason (o : Outcome) : String :=
  let isTrig (t : String) : Bool := ["sin(", "cos(", "tan(", "cot(", "sec(", "csc("].any fun f => (t.splitOn f).length > 1
  let rec factors : Src → List Src
    | .mul a b => factors a ++ factors b
    | .paren a => factors a
    | e => [e]
  let named : Option String := match parse o.input with
    | .ok src =>
      let fs := (factors src).map fun f => Display.uniMath (readSrcText f)
      let (tr, other) := fs.partition isTrig
      match tr, other with
      | t :: _, x :: _ => if o.route == "routeTrig3" then some s!"It can't yet combine {x} with {t}." else none
      | _, _ => none
    | .error _ => none
  let r := o.plainReason.getD ""
  -- a scope list (what this version handles) goes to help, not into the refusal (the lead, 2026-12-23)
  let isScope := r.startsWith "Trigonometric input in this version" || r.startsWith "This version integrates"
  match named with
  | some t => t
  | none =>
    if r.isEmpty || isScope then "It can't yet integrate this kind of input."
    else if r == Explain.internal then "The integrator could not process this expression."
    -- otherwise the run's own reason, which names the part that stopped it (e.g. a root of a number)
    else r

/-- **UR: every content decision, in one place.** The wording the old renderers composed (the headline, "Not
answered.", the refusal's examples, the re-checked sentence, the theorem lines, the `--details` / `:details` names)
and the two checks they made at render time (an `integral` answer states where it holds; an answer states its proof
status) are decided here. `front` is the front end the wording is for (`cli` or `repl`): only the command names
differ. -/
def Outcome.toResult (o : Outcome) (front : String := "cli") : Result :=
  let repl := front == "repl"
  -- the web pages (front "web"): examples as inputs the page shows as buttons, no shell commands; no --time-limit hint
  let web := front == "web"
  let cmd (s : String) : String := if repl then s.replace "--details" ":details" else s
  let o := o.shownOutcome
  let cN := constName o.input
  let integrand := o.integrand.getD o.input
  -- a typed curve (`r where F`, ADR 0065 C7a): the clause after `dx` (the lead, 2026-12-20): "∫ y/x dx, where
  -- y² = x³ − x, is not an elementary function."; an integral's clause after the formula
  let (_, whereC) := whereSplit integrand
  let lhs := headlineLhs o
  let f := Claims.Front.ofString front
  -- ADR 0077 B2: the claim; for an answer no route has claimed (a non-answer), the kind from its typed fields
  let o := if o.claim.kind != .unset || o.verdict == "integral" || o.verdict == "notElementary" then o else
    let germ := (o.main.map (·.reading)) == some "germ"
    let c : Claims.Claim :=
      if o.kind == "timeLimit" then { kind := .timeLimit "" }
      else if o.kind == "parseError" then { kind := .parseError (o.plainReason.getD "") }
      else if (o.reason.getD "").contains "integral, not printed" || o.plainReason == some Explain.routedNotShown ||
          o.plainReason == some C7a.notPrinted then
        { kind := .notPrinted, where_ := if germ then .nearPoints none else .unstated }
      else if o.plainReason == some Explain.paramNotPrinted then
        { kind := .notPrinted, where_ := .clause "for the constants treated as symbols" }
      else if o.kind == "refused" || o.kind == "unsupported" then { kind := .refusal (shortReason o) }
      else {}
    { o with claim := c }
  let ck := o.claim.kind
  let headline : Headline := match ck with
    | .notElem =>
      { kind := "notElementary", lhs := lhs ++ (whereC.map (s!", where {·},")).getD "",
        suffix := " cannot be written as an elementary formula."
        qualifier := if o.symbolic.isEmpty then none else some "generic"
        qualifier_text := if o.symbolic.isEmpty then none else some s!"For a generic {Explain.nameList o.symbolic}" }
    | .notPrinted =>
      let sfx := " has an elementary antiderivative, but this version can't print it yet."
      { kind := "statement", lhs := lhs, suffix := sfx }
    | .checkFailed _ =>
      let sfx := " has an elementary antiderivative, but the formula found failed one of the tool's checks, so it isn't shown."
      { kind := "statement", lhs := lhs, suffix := sfx }
    -- a formula withdrawn after the numerical check, with no claim (the lead's decision for Preview.4): the reason, and no
    -- existence claimed; an integral answer with no claim keeps its formula line
    | .noClaim =>
      if o.verdict == "integral" then { kind := "formula", lhs := lhs, rhs := headlineRhs o }
      else { kind := "statement", lhs := lhs, suffix := ": not answered by this version." }
    | .refusal _ => { kind := "statement", lhs := lhs, suffix := ": not answered by this version." }
    | .timeLimit _ => { kind := "statement", lhs := lhs, suffix := s!": not answered within {o.limitSecs} s." }
    | .parseError m => { kind := "sentence", sentence := m }
    | _ =>
    match o.verdict, o.kind with
    | "integral", _ =>
      { kind := "formula", lhs := lhs, rhs := headlineRhs o }
    | "notElementary", _ =>
      { kind := "notElementary", lhs := lhs ++ (whereC.map (s!", where {·},")).getD "",
        suffix := " is not an elementary function."
        qualifier := if o.symbolic.isEmpty then none else some "symbolic"
        qualifier_text := if o.symbolic.isEmpty then none else some s!"For symbolic {Explain.nameList o.symbolic}" }
    | _, "timeLimit" => { kind := "sentence", sentence := "Not answered (time limit)." }
    | _, _ => { kind := "sentence", sentence := "Not answered." }
  let examples := if repl then Explain.examplesRepl else Explain.examples
  -- C7a's budget (the lead, 2026-12-20): no specific --time-limit is promised, since the class runs can need more than
  -- 5× (1/((1 − x²)^(1/3)·(x² + 3)): about 290 s, past the 225 s budget of --time-limit 300)
  let limitHint := if o.kind != "timeLimit" || web then "" else
    if o.route == "runC7a" || o.route == "runC7b" then
      if repl then " These runs can take several minutes: start certirisch with a longer --time-limit to give them more room."
      else " These runs can take several minutes; a longer --time-limit gives them more room."
    else if repl then s!" Some integrals take longer: start certirisch with --time-limit {o.limitSecs * 5}."
    else s!" Some integrals take longer: try --time-limit {o.limitSecs * 5}."
  -- ADR 0077 B2: a claim's lines replace the route's status sentences and "Holds" line; the time limit's advice is
  -- the front end's (the hint above, without its leading space; none on the page)
  let claimed := ck != .unset
  -- the formula layout prints `holds` above the notes; the others print only the notes
  let withFormula := o.verdict == "integral" && o.display.isSome
  let claim := match ck with
    | .timeLimit _ => { o.claim with kind := .timeLimit (limitHint.trimAscii.toString) }
    | _ => o.claim
  -- Unicode minus signs in the sentences (`uniMath` keeps the command-line options ASCII)
  let claimLines : List String := (claim.lines f o.var cN).map fun l =>
    Display.uniMath l.trimAscii.toString
  let refusal : Option Refusal := if o.verdict == "integral" || o.verdict == "notElementary" then none else
    let showEx := !(["needsInput", "timeLimit"].contains o.kind)
    some { message := if claimed then "" else cmd (o.plainReason.getD "") ++ limitHint,
           examples := if showEx && !web then examples else ""
           inputs := if showEx && web then some Explain.exampleInputs else none
           inputs_label := if showEx && web then some Explain.examplesWebLabel else none }
  let anti : Option ResultAnti := match o.answer with
    | some a =>
      some { text := o.display.getD a
             checked_form := some a
             rechecked := o.checked
             witness_point := o.sample.map toString }
    | none => match o.verdict, o.display with
      | "integral", some d => some { text := d, checked_form := o.provedForm, rechecked := o.checked }
      | _, _ => none
  let rdg (r : Reading) (main : Bool) : ResultReading :=
    { reading := r.reading, «theorem» := r.thm, file := r.file, claim := r.claim, applies := r.applies,
      conditions := r.cond, main := main }
  let dl (k v : String) : DetailLine := { label := k, value := v }
  let opt (k : String) (v : Option String) : List DetailLine := match v with | some s => [dl k s] | none => []
  let details : List DetailLine :=
    opt "parsed as" o.exact ++ [dl "route" o.route] ++
    [dl "verdict" (if o.kind = "" then o.verdict else s!"{o.verdict} ({kindWords o.kind})")] ++
    opt "reason" o.reason ++ opt "checked form" o.answer ++ opt "proved form" o.provedForm ++
    (if o.answer.isSome then [dl "re-checked" (match o.checked, o.sample with
      | true, some q => "yes: the printed formula (with log u) was read back, and Risch.Const.integrateC proved " ++
          s!"that its derivative is the integrand; it also confirmed that the formula's conditions hold near {o.var} = {q} " ++
          "(a witness that they can be met, not a numerical test)"
      | true, none =>
        if o.main.map (·.thm) == some rAtoms.thm then
          "yes: the printed formula, read back, was checked by ADR 0078's checker (Risch.Display.Atoms.checkA_sound), " ++
          "with a point where it and the integrand are defined"
        else if o.main.map (·.thm) == some rCurve.thm then
          "yes: the curve, the integrand and the formula, read back from the screen, were checked by checkC, with a " ++
          "rational point of the curve and a real branch through it (Risch.Tool.Proved.byC_sound for every branch, " ++
          "Risch.Tool.Proved.byC_branch for the point)"
        else "no: the printed formula was not checked again (the theorem covers the form under certificate)"
      | _, _ => "no: the printed formula was not checked again (the theorem covers the form under certificate)")] else []) ++
    (match o.main with
      | some r => [dl "theorem" s!"{r.thm} ({r.file}): {r.claim}{if r.cond = "" then "" else s!"; {r.cond}"}"]
      | none => []) ++
    (if o.also.isEmpty then [] else [dl "also proved" ("; ".intercalate (o.also.map fun r => s!"{r.reading}: {r.thm}"))]) ++
    o.also.map (fun r => dl s!"  {r.reading}" s!"{r.claim}{if r.cond = "" then "" else s!"; {r.cond}"}") ++
    o.detailNotes.map (dl "note") ++
    o.caveats.map (dl "caveat") ++
    (if o.certificate.isNull then [] else [dl "certificate" o.certificate.compress])
  { tool := s!"certirisch {BuildInfo.version}", front := front, input := o.input,
    read_as := o.readAs.map (fun a => withClauses (whereComma a) o.readNotes), read_formula := o.readAs.map whereComma,
    read_clauses := o.readNotes,
    parsed := o.exact, «variable» := o.var, variable_hint := o.varHint, integrand := o.integrand,
    -- a claimed answer: its first line is the `holds` (JSON consumers read it there), the rest are notes
    holds := if claimed then (if withFormula then claimLines.head? else none)
      else if o.holds = "" then none else some (cmd o.holds),
    assumed_positive := o.obligations.map fun a => s!"{a} > 0",
    route := o.route, verdict := o.verdict, reason_kind := if o.kind = "" then none else some (kindWords o.kind),
    kind := o.kind, headline := headline, antiderivative := anti, ascii_form := o.asciiForm,
    -- the ASCII form is the formula shown in plain letters (`sameAscii`; the lead, 2026-12-24), so the old note
    -- ("log(u) is the form the checker reads") no longer applies
    ascii_note := none,
    certificate := o.certificate, reason := o.reason, explanation := o.plainReason.map (cmd · ++ limitHint), refusal := refusal,
    notes := if claimed then (if withFormula then claimLines.drop 1 else claimLines) ++ o.facts.map cmd
      else o.notes.map cmd, readings := (o.main.map (rdg · true)).toList ++ o.also.map (rdg · false),
    caveats := o.caveats, details := details }

/-- The JSON (schema 3): the structured result. -/
def Outcome.toJson (o : Outcome) (front : String := "cli") : Json := ToJson.toJson (o.toResult front)

/-- The default text: the structured result, laid out. -/
def Outcome.toText (o : Outcome) (st : Display.Style := .unicode) (repl : Bool := false) (dim : Bool := false)
    (width : Nat := 100) : String :=
  (o.toResult (if repl then "repl" else "cli")).toText st dim width

/-- The expert text: the structured result, laid out. -/
def Outcome.toDetails (o : Outcome) (st : Display.Style := .unicode) (repl : Bool := false) : String :=
  (o.toResult (if repl then "repl" else "cli")).toDetails st

end Risch.Tool
