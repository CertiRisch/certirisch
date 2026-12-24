import Tool.RealForm
import Tool.Claims
import Tool.Proved
import Tool.ToDExpr
import Tool.Print
import Tool.DispCheck
import Tool.FinalClaim
import Tool.Theorems
import Risch.Analytic.QI.RealNV
import Risch.Analytic.QI.SegCheck
import Risch.Display.ArcInterval
import Risch.AlgC.F2.Defs
import Risch.Display.Tower

/-!
# ADR 0076 Q4: the ℚ(i) transcendental route in the tool (untrusted wiring of the signed readings)

Spec: ADR 0076 §9. The route runs only where the trig route has no answer (`trigOutcome`'s two `unsupported` exits;
the call is the only change to `Tool/Run.lean`), and only on inputs in `InQI` with a trigonometric function. The
verdict is `runQ`'s; what is said follows the lead's wording rule (§8, the test helper `claimQ`):
- **notElementary:** the interval form (QI-NE) only when `AdmQ e`; otherwise only QI-NEg's germ form.
- **integral:** the interval reading (QI-RE, non-vacuous by QI-NV) only when `AdmQ e`; otherwise only QI-I's germ form.

The display is Q3a's `RealForm.ofTower` (a `DForm`), checked by ADR 0074's `checkT` where its encoding covers it,
otherwise by DispCheck at sample points, and the output says which. When there is no checked real display, the
answer stays `integral`, worded as proved but not printed in real form, and the proved complex form is shown under
`--details`.
-/

namespace Risch.Tool.QIRoute

open Risch Risch.Printed Risch.Analytic.QI Risch.Tool Risch.Tool.RealForm Risch.NumField Risch.M2I Risch.S2

/-- `ℚ(i) = NF Pi`: conjugation `a + b·i ↦ a − b·i`, and the real and imaginary parts. -/
def conjKI : ConjK KI where
  conj z := let p := z.toCPoly; NF.ofRat (p.coeff 0) + NF.ofRat (-(p.coeff 1)) * ιI
  iota := ιI
  reIm z := let p := z.toCPoly; some (p.coeff 0, p.coeff 1)
  roots R :=
    -- all factors simple and linear (`factorNF`, F2-D6): the roots `−q₀/q₁`
    let fs := AlgC.F2.factorNF (P := Pi) R
    if !fs.isEmpty && fs.all (fun qe => qe.2 == 1 && qe.1.natDegree == 1) then
      some (fs.map fun qe => -(qe.1.coeff 0) / qe.1.coeff 1)
    else none

/-- A trigonometric function occurs. -/
def hasTrig : DExpr → Bool
  | .sin _ | .cos _ | .tan _ | .cot _ | .sec _ | .csc _ | .arctan _ => true
  | .add a b | .mul a b => hasTrig a || hasTrig b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a => hasTrig a
  | _ => false

/-! ## The readings (names checked by `Test/Adr76Tool.lean`) -/

def rQIRE : Reading :=
  ⟨"interval reading", "Risch.Analytic.QI.runQ_real_on", "Risch/Analytic/QI/Route.lean",
   "on an open interval where the integrand is defined and every logarithm's argument is nonzero, the real form (with continuous arguments) is an antiderivative of the integrand", true, ""⟩
def rQINV : Reading :=
  ⟨"non-vacuity", "Risch.Analytic.QI.runQ_real_nonvacuous", "Risch/Analytic/QI/RealNV.lean",
   "next to every point where the integrand is defined there is an interval on which the interval reading's conditions hold", true, ""⟩
def rQII : Reading :=
  ⟨"germ", "Risch.Analytic.QI.runQ_integral_germ", "Risch/Analytic/QI/Route.lean",
   "near each real point where the integrand is defined, the certificate gives an elementary antiderivative there", true, ""⟩
def rQINE : Reading :=
  ⟨"not elementary (interval)", "Risch.Analytic.QI.runQ_notElementary_on", "Risch/Analytic/QI/Adm.lean",
   "on any set containing a point where the integrand is defined, no function elementary there is an antiderivative, with any constants (complex ones included)", true, ""⟩
def rQINVat : Reading :=
  ⟨"non-vacuity", "Risch.Analytic.QI.runQ_real_nonvacuous_at", "Risch/Analytic/QI/RealNV.lean",
   "next to every point of the named interval where the integrand is defined there is an interval on which the interval reading's conditions hold", true, ""⟩
def rQINEat : Reading :=
  ⟨"not elementary (interval)", "Risch.Analytic.QI.runQ_notElementary_on_at", "Risch/Analytic/QI/Adm.lean",
   "on any set containing a point of the named interval where the integrand is defined, no function elementary there is an antiderivative, with any constants (complex ones included)", true, ""⟩
def rQINEg : Reading :=
  ⟨"not elementary (germ)", "Risch.Analytic.QI.runQ_notElementary_germ", "Risch/Analytic/QI/Route.lean",
   "near each point where the integrand is defined, no elementary function has the integrand as its derivative", true, ""⟩

/-! ## The route's answer (mapped to the tool's `Outcome` by `Run.lean`) -/

/-- **A route's set as a witness the final check re-checks** (the final review, 2026-12-24: a route's set is never taken on
its word): the data of a proved check, which the final check runs again on the tree it reads back from the shown text and
on the integrand's trees. -/
inductive SetWit where
  /-- ArcRoute: `checkArcIv α β cos e P w p q` (`Risch.Display.Atoms.checkArcIv_sound`: on the whole non-empty interval
  `(p, q)`, both defined and the derivative right) -/
  | arcIv (α β : ℚ) (cos : Bool) (w : Risch.Display.CheckQW) (p q : ℚ)
  /-- the ℚ(i) route: the interval `(lo, hi)` around the anchor `c`, checked by `segCheck` when `seg`
  (`Risch.Analytic.QI.segCheck_sound`); with `both`, the formula and the integrand defined on all of it (`defOn_sound`) -/
  | qi (c : ℚ) (lo hi : Option ℚ) (seg both : Bool)

structure Out where
  verdict : String
  display : Option String := none
  provedForm : Option String := none
  notes : List String := []
  /-- ADR 0077 B2: the claim (`Outcome.claim`) and the facts printed after its lines -/
  claim : Claims.Claim := {}
  facts : List String := []
  /-- the tree the route's theorem is about, for a `routeProved` claim (the final check compares it with the text shown,
  read back) -/
  routeTree : Option Risch.Printed.DExpr := none
  /-- the formulas inside its sentences, each with the tree it was printed from (`Outcome.sentenceForms`) -/
  sentenceForms : List FinalClaim.SentForm := []
  /-- the route's set as a witness the final check re-checks (`SetWit`) -/
  setWit : Option SetWit := none
  /-- the integrand its theorem is about, as a tree (`Outcome.routeIntegrand`) -/
  routeIntegrand : Option Risch.Printed.DExpr := none
  plainReason : Option String := none
  reason : Option String := none
  main : Option Reading := none
  also : List Reading := []
  holds : String := ""
  detailNotes : List String := []
  /-- `rewrite` when a checked real display is shown (a rewrite of the proved form), else `""`. -/
  displayFrom : String := ""
  /-- How the display was checked: `checkT` (exact, ADR 0074), `checkQ` (exact, ADR 0076 Q3b) or `numeric`
  (DispCheck); `""` with no display. -/
  checkedBy : String := ""
  /-- The display passed `checkT` or `checkQ` (JSON's `rechecked`). -/
  checked : Bool := false
  deriving Inhabited

/-- The status line when the display passed ADR 0074's `checkT` or ADR 0076's `checkQ` (main's `proofLines` lists it: one status line). -/
def noteCheckT : String :=
  "Proved as printed: the library's checker confirms that this formula's derivative is the integrand (--details for the theorem)."
/-- The status line when only DispCheck ran (main's `proofLines` lists it). -/
def noteNumeric : String :=
  "Proved in Lean in the form shown by --details; the formula shown is that form rewritten, checked numerically at sample points."

/-- The sentence on how the proof writes sin x (under `--details`; ADR 0076 §1, the notElementary text). -/
def howProved : String := "The proof writes sin x as (e^{ix} − e^{−ix})/(2i) and works over ℚ(i) (ADR 0076)."

/-- Q3b's witness producer (untrusted): the builder's certificate for the difference in each order (the candidates;
each caller keeps one its bundled check accepts: `Proved.byQ`, or analytic's `checkArc`). Soundness does not depend on
it (Q3b-S holds for every witness). -/
def wQ (d : Risch.Printed.DForm) (fD : Risch.Printed.DExpr) (c : ℚ := 0) : List Risch.Display.CheckQW :=
  let one (b : Bool) : Option Risch.Display.CheckQW :=
    match Risch.Analytic.QI.lowerQ ιI (Risch.Display.diffQ d fD b) with
    | some k => match buildK k with | .rep rc => some ⟨b, rc, c⟩ | _ => none
    | none => none
  [true, false].filterMap one

/-! ## The anchor (ADR 0076 §15, §17; untrusted search: `AdmQAt` checks the anchor, `segCheck` the interval) -/

/-- Where a listed argument's own definedness can change: each `inv`, negative power and `log` inside it, with its
linear argument `(p, q)` and whether it is a log (which needs a positive sign); `none` if one is not linear. -/
partial def breaks : DExpr → Option (List (ℚ × ℚ × Bool))
  | .x | .rat _ => some []
  | .add a b | .mul a b => do pure ((← breaks a) ++ (← breaks b))
  | .neg a | .exp a | .sin a | .cos a | .arctan a => breaks a
  | .inv a => do let l ← linD a; pure (⟨l.1, l.2, false⟩ :: (← breaks a))
  | .zpow a k => do if k ≥ 0 then breaks a else let l ← linD a; pure (⟨l.1, l.2, false⟩ :: (← breaks a))
  | .log a => do let l ← linD a; pure (⟨l.1, l.2, true⟩ :: (← breaks a))
  | _ => none

/-- A proposed interval around `c` on which every listed argument is defined (untrusted; `segCheck` decides): bounds `none`
for ±∞; `none` when `c` itself is excluded or a break is not linear. -/
def componentAt (args : List DExpr) (c : ℚ) : Option (Option ℚ × Option ℚ) := do
  let bs := (← args.mapM breaks).flatten
  for (p, q, isLog) in bs do
    let v := p * c + q
    guard (if isLog then decide (0 < v) else v != 0)
  let pts := bs.filterMap fun (p, q, _) => if p != 0 then some (-q / p) else none
  let lo := (pts.filter (· < c)).foldl (fun m x => some (match m with | some y => max x y | none => x)) none
  let hi := (pts.filter (c < ·)).foldl (fun m x => some (match m with | some y => min x y | none => x)) none
  pure (lo, hi)

/-- Candidate anchors: the zeros of the arguments' linear parts and the points where they are `1` (a log's argument),
then `1` and `−1`. -/
partial def linParts : DExpr → List (ℚ × ℚ)
  | e => match linD e with
    | some l => [l]
    | none => match e with
      | .add a b | .mul a b => linParts a ++ linParts b
      | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
      | .arctan a => linParts a
      | _ => []

/-- **The anchor and its interval.** `c = 0` with the whole line on `AdmQ` inputs (today's claims); otherwise the
first candidate passing `AdmQAt c` with an interval that `segCheck` accepts: the bounds returned, and printed, are
the ones it accepted (`segCheck_sound`: `SegOK c s e` at every point `s` between them). -/
def anchorFor (e : DExpr) : Option (ℚ × Option ℚ × Option ℚ) :=
  if AdmQ e then some (0, none, none) else
  let cands := ((linParts e).flatMap fun (p, q) => if p != 0 then [-q / p, (1 - q) / p] else []) ++ [1, -1]
  cands.findSome? fun c =>
    if AdmQAt c e then
      (componentAt (segArgs e) c).bind fun (lo, hi) => if segCheck c lo hi e then some (c, lo, hi) else none
    else none

/-- A bound in words (`−2`, not `(−2)`). -/
def boundText (q : ℚ) : String := if q < 0 then s!"−{Print.ratText (-q)}" else Print.ratText q

/-- The interval in words (`none` for the whole line). -/
def intervalText (v : String) : Option ℚ → Option ℚ → Option String
  | none, none => none
  | some a, none => some s!"{v} > {boundText a}"
  | none, some b => some s!"{v} < {boundText b}"
  | some a, some b => some s!"{boundText a} < {v} < {boundText b}"

/-- **The witness re-checked** on the shown tree `t` and the integrand's trees `fs` (all of them). -/
def SetWit.check (sw : SetWit) (t : DExpr) (fs : List DExpr) : Bool :=
  !fs.isEmpty && match sw with
  | .arcIv α β cos w p q => fs.all fun e => Risch.Display.Atoms.checkArcIv α β cos e t w p q
  | .qi c lo hi seg both => (!seg || fs.all (Risch.Analytic.QI.segCheck c lo hi)) &&
      (!both || (Risch.Analytic.QI.defOn lo hi t && fs.all (Risch.Analytic.QI.defOn lo hi)))

/-- **The set a re-checked witness proves**, worded from its own data: `for p < x < q` (the whole interval); the ℚ(i)
route's bound (with `both`: the whole bound; else each interval in it where both are defined), or the whole line. -/
def SetWit.where_ (sw : SetWit) (v : String) : Claims.Where :=
  match sw with
  | .arcIv _ _ _ _ p q => .definedBoth (intervalText v (some p) (some q)) true
  | .qi _ lo hi _ both => match intervalText v lo hi with
    | none => if both then .everywhere else .definedBoth none false
    | some b => .definedBoth (some b) both

/-- **Where a shown antiderivative holds** (the lead, 2026-12-23; ADR 0076 §17): the condition of D-S3T and Q3b-S, which
ask the formula's own conditions as well as the integrand's (`arctan(eˣ/x)` breaks at `0`, where its derivative does
not). -/
def holdsShown : Option String → String
  | none => "On every open interval where the integrand and the formula shown are both defined."
  | some t => s!"For {t}, on every open interval where the integrand and the formula shown are both defined."

/-! ## The proved form, as text (under `--details` only) -/

/-- A constant `a + b·i`. -/
def kText (z : KI) : String :=
  let p := z.toCPoly
  let (a, b) := (p.coeff 0, p.coeff 1)
  let bi := if b == 1 then "i" else if b == -1 then "(-i)" else s!"{Print.ratText b}*i"
  if b == 0 then Print.ratText a
  else if a == 0 then bi else s!"({Print.ratText a} + {bi})"

/-- An element of level `n` with the generators named `gs` (`exp(…)`, `log(…)`). -/
partial def lvlText (v : String) (gs : Array String) : (n : ℕ) → LvlK KI n → String
  | 0, f => frac (polyText (RealForm.num0 f) (kText) v) (polyText (RealForm.den0 f) kText v)
  | n + 1, f =>
    let g := gs.getD n "t"
    frac (polyText (RealForm.numS f) (lvlText v gs n) g) (polyText (RealForm.denS f) (lvlText v gs n) g)
where
  /-- `Σ cₖ·tᵏ`, zero terms dropped, `1·` and `^1` not written. -/
  polyText {L : Type} (cs : List L) (pc : L → String) (t : String) : String :=
    let ts := (cs.zipIdx).filterMap fun (c, k) =>
      let a := pc c
      if a == "0" then none
      else if k == 0 then some a
      else
        let p := if k == 1 then t else s!"{t}^{k}"
        some (if a == "1" then p else s!"{a}*{p}")
    if ts.isEmpty then "0" else " + ".intercalate ts
  /-- `n/d`, without `/1`; parenthesized when compound. -/
  frac (n d : String) : String :=
    let par := fun (t : String) => if t.contains ' ' then s!"({t})" else t
    if d == "1" then n else s!"{par n}/{par d}"

/-- The generators' names, bottom up. -/
def genNames (v : String) : (n : ℕ) → TowerK KI n → Array String
  | 0, .base => #[]
  | n + 1, .snoc T s =>
    let gs := genNames v n T
    match s with
    | .exp b => gs.push s!"exp({lvlText v gs n b})"
    | .log u _ => gs.push s!"log({lvlText v gs n u})"

/-- `v + Σ c·log u (+ root sums)` over ℚ(i). -/
def provedText (v : String) {n : ℕ} (T : TowerK KI n) {f : LvlK KI n} (c : TowerIntegralCertK T f) : String :=
  let gs := genNames v n T
  let logs := c.logs.map fun (a, u) => s!" + {kText a}*log({lvlText v gs n u})"
  let roots := if c.roots.isEmpty then "" else s!" + {c.roots.length} sum(s) over the roots of polynomials"
  lvlText v gs n c.v ++ String.join logs ++ roots

/-! ## The route -/

/-- A builder report, in plain words. -/
def reportText : ReportK KI → String
  | .undefined => "The integrand is undefined (it divides by an expression that is identically zero)."
  | .expConst .. => "The answer would need a new constant e^c (c a number), which this route does not take yet."
  | .logConst .. => "The answer would need a new constant log c (c a number), which this route does not take yet."
  | .expRoot .. => "The exponentials in the input would need a common root (for example e^(x/2) and e^(x/3)), " ++
      "which this version does not rewrite yet."
  | .logRoot .. => "The logarithms in the input would need a common root, which this version does not rewrite yet."

/-- `arctan` inside `sin`, `cos`, …: `sin(arctan x) = x/√(1 + x²)`, a square root. -/
def arctanInTrig : DExpr → Bool
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => hasArctan a || arctanInTrig a
  | .add a b | .mul a b => arctanInTrig a || arctanInTrig b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .arctan a => arctanInTrig a
  | _ => false
where
  hasArctan : DExpr → Bool
    | .arctan _ => true
    | .add a b | .mul a b => hasArctan a || hasArctan b
    | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => hasArctan a
    | _ => false

/-- No `x` in the expression (a number). -/
def noX : DExpr → Bool
  | .x => false
  | .add a b | .mul a b => noX a && noX b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a | .arcsin a | .arccos a => noX a
  -- the curve variable depends on x (y is a root of F(x, y) = 0)
  | .y => false
  | _ => true

/-- `arctan` of a number other than `0` (`arctan 1 = π/4`): a new constant. -/
def arctanConst : DExpr → Bool
  | .arctan a => (noX a && val0 a != some 0) || arctanConst a
  | .add a b | .mul a b => arctanConst a || arctanConst b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => arctanConst a
  | _ => false

/-- The builder's report, worded; for `arctan` inputs the reason is named (ADR 0076 §13, the lead's texts). -/
def reportTextFor (e : DExpr) (r : ReportK KI) : String :=
  match r with
  | .expRoot .. =>
    if arctanInTrig e then
      "arctan inside sin or cos gives a square root here (cos(arctan x) = 1/√(1 + x²)), which this route does not take yet."
    else reportText r
  | .logConst .. =>
    if arctanConst e then
      "arctan of a number (arctan(1) = π/4) is a constant this route does not take yet, as for π."
    else reportText r
  | _ => reportText r

/-- The empty rebasing producer: inputs that need rebasing get the builder's typed `expRoot` report (every signed
statement holds for any producer). -/
def noRebase : ExprK KI → RebaseW KI := fun _ => ⟨[], []⟩

/-! ## The rebasing producer (the lead, 2026-12-23; untrusted, validated by QI-D3's check) -/

/-- The value of a closed constant expression (the parser writes `x/2` as `x·2⁻¹`). -/
partial def constK : ExprK KI → Option KI
  | .cst c => some c
  | .add a b => do pure ((← constK a) + (← constK b))
  | .mul a b => do pure ((← constK a) * (← constK b))
  | .neg a => do pure (-(← constK a))
  | .inv a => do let c ← constK a; if c == 0 then none else pure c⁻¹
  | .zpow a k => do let c ← constK a; if c == 0 && k < 0 then none else pure (c ^ k)
  | _ => none

/-- A product as its constant factor times the list of its non-constant factors. -/
partial def splitC (e : ExprK KI) : KI × List (ExprK KI) :=
  match constK e with
  | some c => (c, [])
  | none => match e with
    | .mul a b => let (c1, f1) := splitC a; let (c2, f2) := splitC b; (c1 * c2, f1 ++ f2)
    | .neg a => let (c, f) := splitC a; (-c, f)
    | e => (1, [e])

/-- An exponent as a ℚ(i)-linear form `Σ cₜ·t` over its non-constant parts `t` (products of non-constant factors);
the constant term under the key `[]`. -/
partial def linForm : ExprK KI → List (List (ExprK KI) × KI)
  | .add a b => linForm a ++ linForm b
  | .neg a => (linForm a).map fun (t, c) => (t, -c)
  | e => let (c, fs) := splitC e; [(fs, c)]

/-- The coordinates `(re, im)` of a constant of `ℚ(i)`. -/
def reIm (z : KI) : ℚ × ℚ := let p := z.toCPoly; (p.coeff 0, p.coeff 1)

/-- The distinct `exp` arguments of `k`. -/
def expArgs (k : ExprK KI) : List (ExprK KI) :=
  (k.subterms.filterMap fun t => match t with | .exp a => some a | _ => none).eraseDups

/-- **Hermite normal form with its transform.** Row operations on the integer matrix `A` (one row per argument),
tracking `U` (with `B = U·A`) and `V = U⁻¹` (so `A = V·B`). Returns the rank `r`, `U`, `V`; the first `r` rows of
`B` are the lattice basis. Small sizes only (one row per exponential of the input). -/
partial def hnf (A : Array (Array ℤ)) : ℕ × Array (Array ℤ) × Array (Array ℤ) := Id.run do
  let n := A.size
  let d := if n == 0 then 0 else A[0]!.size
  let mut B := A
  let mut U : Array (Array ℤ) := (Array.range n).map fun i => (Array.range n).map fun j => if i == j then 1 else 0
  let mut V := U
  let mut r := 0
  for c in [0:d] do
    if r ≥ n then break
    -- repeatedly bring the smallest nonzero |entry| of column c (rows r..) to row r and reduce the others by it
    let mut go := true
    while go do
      let mut best : Option ℕ := none
      for i in [r:n] do
        if (B[i]!)[c]! != 0 then
          match best with
          | none => best := some i
          | some b => if ((B[i]!)[c]!).natAbs < ((B[b]!)[c]!).natAbs then best := some i
      match best with
      | none => go := false
      | some b =>
        if b != r then
          B := B.swapIfInBounds b r; U := U.swapIfInBounds b r
          V := V.map fun row => row.swapIfInBounds b r
        let piv := (B[r]!)[c]!
        let mut done := true
        for i in [r+1:n] do
          let q := (B[i]!)[c]! / piv
          if q != 0 then
            B := B.set! i ((B[i]!).zipWith (fun x y => x - q * y) (B[r]!))
            U := U.set! i ((U[i]!).zipWith (fun x y => x - q * y) (U[r]!))
            -- R_i ← R_i − q·R_r on (B, U) is C_r ← C_r + q·C_i on V
            V := V.map fun row => row.set! r (row[r]! + q * row[i]!)
          if (B[i]!)[c]! != 0 then done := false
        if done then go := false
    if (List.range (n - r)).any (fun k => (B[r + k]!)[c]! != 0) then r := r + 1
  return (r, U, V)

/-- **The producer.** The arguments' coordinates over `{t, ιt}` for every non-constant part `t` (and the constant
term), scaled to integers; the Hermite basis of their ℤ-lattice; each basis vector `bₖ = Σⱼ Uₖⱼ·aⱼ` and each argument
`aⱼ = Σₖ Vⱼₖ·bₖ`. A witness only when some basis vector is not `±` an argument (otherwise the builder takes its bases
among the input's exponentials). Untrusted: QI-D3's check validates each identity in the built tower. -/
def latticeRebase (k : ExprK KI) : RebaseW KI :=
  let as := expArgs k
  if as.length < 2 then ⟨[], []⟩ else
  let forms := as.map linForm
  let keys : List (List (ExprK KI)) := (forms.flatMap (·.map (·.1))).eraseDups
  let vecQ : List (List ℚ) := forms.map fun f => keys.flatMap fun t =>
    let c := (f.filter (·.1 == t)).foldl (fun s (_, c) => s + c) 0
    let (re, im) := reIm c
    [re, im]
  let L : ℕ := vecQ.foldl (fun l v => v.foldl (fun l q => Nat.lcm l q.den) l) 1
  let A : Array (Array ℤ) := (vecQ.map fun v => (v.map fun q => (q * (L : ℚ)).num).toArray).toArray
  let (r, U, V) := hnf A
  if r == as.length then ⟨[], []⟩ else  -- ℚ-independent: no relation, nothing to rebase
  -- the basis rows of B = U·A
  let Brow := fun (k : ℕ) => (A[0]!.mapIdx fun c _ => (List.range as.length).foldl (fun s j => s + (U[k]!)[j]! * (A[j]!)[c]!) 0)
  let isArg := fun (v : Array ℤ) => A.any fun a => a == v || a == v.map (- ·)
  if (List.range r).all (fun k => isArg (Brow k)) then ⟨[], []⟩ else
  ⟨(as.zipIdx).map (fun (a, j) => (a, (List.range r).map fun k => (V[j]!)[k]!)),
   (List.range r).map fun k => (List.range as.length).map fun j => (U[k]!)[j]!⟩

/-- **The route.** `none` when it does not apply (not a `DExpr`, outside `InQI`, or no trigonometric function):
the caller keeps its own outcome. -/
def route? (src : Src) (v : String) : Option Out := do
  let e ← ToDExpr.ofSrc v src
  if !InQI e || !hasTrig e then none
  let anc := anchorFor e
  let adm := anc.isSome
  let at0 := AdmQ e
  let iv := anc.bind fun (_, lo, hi) => intervalText v lo hi
  let sfx := match iv with | some t => ", for " ++ t | none => ""
  match runQ PE ιI latticeRebase e with
  | .refused .notInFragment => none
  | .refused .buildFailed =>
    pure { verdict := "refused", plainReason := some "Internal error: the builder failed (it should not; ADR 0076 QI-T).",
           reason := some "runQ: buildFailed" }
  | .refused (.report r) =>
    pure { verdict := "refused", plainReason := some (reportTextFor e r), reason := some "runQ: the builder's report" }
  | .ran _ _ _ _ .notElementary =>
    if adm then
      pure { verdict := "notElementary", main := some (if at0 then rQINE else rQINEat), also := [rQINEg],
             notes := ["No elementary formula has this derivative: proved, not a failed search. This includes " ++
               "formulas with sin, cos, tan, their inverses and complex constants such as i."],
             holds := s!"On every interval containing a point where the integrand is defined{sfx}.",
             claim := { kind := .notElem, where_ := .clause ((iv.map (s!"for {·}, ")).getD "" ++
               "on every interval containing a point where the integrand is defined") },
             detailNotes := [howProved, "This includes formulas with sin, cos, tan, their inverses and complex " ++
               "constants such as i."] }
    else
      pure { verdict := "notElementary", main := some rQINEg,
             notes := ["Near each point where it is defined, no elementary function has this derivative: proved, " ++
               "not a failed search."],
             holds := "Near each point where the integrand is defined (no interval is claimed for this input).",
             claim := { kind := .notElem, where_ := .nearPoints none },
             detailNotes := [howProved] }
  | .ran _ _ _ _ .unknown | .ran _ _ _ _ (.invalidTower _) =>
    pure { verdict := "refused", plainReason := some "Internal error: the run gave no verdict (it should not; QI-T).",
           reason := some "runQ: unknown or invalidTower" }
  | .ran _ _ o _ (.integral c _) =>
    let proved := provedText v o.T c
    let (main, also, holds) :=
      -- the logarithms' clause only when the answer has logarithms (x·sin x has none)
      let hasLogs := !c.logs.isEmpty || !c.roots.isEmpty
      if adm then (rQIRE, [if at0 then rQINV else rQINVat, rQII],
        if hasLogs then s!"On every open interval where the integrand is defined and the logarithms' arguments are nonzero{sfx}."
        else s!"On every open interval where the integrand is defined{sfx}.")
      else (rQII, [],
        "Near each point where the integrand is defined: an elementary antiderivative exists there. " ++
        "No interval is claimed for this input.")
    let base : Out := { verdict := "integral", main := some main, also := also, holds := holds,
                        provedForm := some proved, detailNotes := [howProved] }
    let qOk : Risch.Printed.DForm → Bool := fun d => match anc with
      | some (c, lo, hi) => (wQ d e c).any fun w => Proved.byQ d e w lo hi
      | none => false
    let dTree : Option Risch.Printed.DForm := (ofTower conjKI o.T c.v c.logs c.roots).toOption
    let disp : Option (String × String) :=
      match dTree with
      | none => none
      | some d =>
        let txt := Print.toAscii v d.main
        if Proved.byT d e then some (txt, "checkT")
        -- checkQ at the input's anchor, proved as printed only when the difference passes `segCheck` on the same interval
        else if qOk d then some (txt, "checkQ")
        else if DispCheck.check txt src v then some (txt, "numeric")
        else none
    -- ADR 0077 B2: the set of a formula proved as printed: just the bound (or every real x) where `defOn` (proved,
    -- `defOn_sound`) shows the formula and the integrand defined on the whole of it; otherwise "where both are defined"
    let (lo, hi) : Option ℚ × Option ℚ := match anc with | some (_, lo, hi) => (lo, hi) | none => (none, none)
    -- the lead (2026-12-24): what is checked is what is shown: the printed text read back as the final claim reads it,
    -- checked by the route's own checker (checkT, or checkQ at the anchor); then that tree is the route's
    let shownT : Option Risch.Printed.DExpr := dTree.bind fun d =>
      if d.sums.isEmpty then FinalClaim.readOne v [] (DispCheck.prep (Print.toAscii v d.main)) else none
    let shownOk : Bool := shownT.any fun t => Proved.byT ⟨t, []⟩ e || qOk ⟨t, []⟩
    let bothDefined : Bool :=
      if shownOk then shownT.any fun t => Risch.Analytic.QI.defOn lo hi t && Risch.Analytic.QI.defOn lo hi e
      else dTree.any fun d => Risch.Analytic.QI.defOn lo hi d.main && Risch.Analytic.QI.defOn lo hi e
    let shownSet : Claims.Where :=
      if iv.isNone && bothDefined then .everywhere else .definedBoth iv bothDefined
    -- the proved form's own set (template 2)
    let provedSet : Claims.Where := if adm then
        .clause ((iv.map (s!"for {·}, ")).getD "" ++ "on each interval where the integrand is defined" ++
          (if !c.logs.isEmpty || !c.roots.isEmpty then " and the logarithms' arguments are nonzero" else ""))
      else .nearPoints none
    -- a formula is shown: the sentence speaks of it (the proved form's own, `holds` above, is kept when none is)
    let base := if adm && disp.isSome then { base with holds := holdsShown iv } else base
    match disp with
    | some (txt, "checkT") | some (txt, "checkQ") =>
      pure { base with display := some txt, displayFrom := "rewrite", checkedBy := (disp.map (·.2)).getD "",
                       checked := true,
                       notes := [noteCheckT],
                       -- a route's proposal about `dTree`; the final check decides
                       claim := { kind := .routeProved, where_ := shownSet },
                       -- the set's data, re-checked by the final check (the anchor's interval, `segCheck` unless the
                       -- anchor is `AdmQ`'s; `defOn` for "both defined on all of it")
                       setWit := if shownOk then anc.map fun (c, lo', hi') => .qi c lo' hi' (!at0) bothDefined else none,
                       routeIntegrand := some e,
                       routeTree := if shownOk then shownT else dTree.map (·.main),
                       detailNotes := base.detailNotes ++ [if shownOk then "the route's checker (checkT or checkQ) " ++
                         "accepts the formula shown, read back from its text" else "the route's checker (checkT or " ++
                         "checkQ) accepts the tree it printed; whether that is the formula shown is the final check's"] }
    | some (txt, _) =>
      pure { base with display := some txt, displayFrom := "rewrite", checkedBy := "numeric", notes := [noteNumeric],
                       -- DispCheck accepted exactly this text in this run (rule (d))
                       claim := { kind := .otherForm, where_ := provedSet, numChecked := true,
                                  formMayBeUndefined := true } }
    | none =>
      let pr := "This integral has an elementary antiderivative (proved in Lean), but this version " ++
        "cannot print it in real form yet. The proved form, over ℚ(i), is under --details."
      pure { base with verdict := "unsupported", reason := some "runQ: integral, not printed in real form",
                       plainReason := some pr }

end Risch.Tool.QIRoute
