import Tool.QIRoute
import Risch.Analytic.QI.ArcAffine
import Risch.Display.ArcInterval

/-!
# ADR 0076 §16: integrands with arcsin(αx + β) or arccos(αx + β) (untrusted wiring)

The integrand becomes one in `s` (`gOf`), the ℚ(i) route's `runQ` answers there, and the answer is written back in `x`.
That writing is untrusted: the formula printed, `P`, is itself checked (`checkQ` on `fwd P`), and `affine_printed_on`
gives it on `|αx + β| < 1`. Nothing is shown without that check; `notElementary` is `affine_notElementary_on`.
-/

namespace Risch.Tool.ArcRoute

open Risch Risch.Printed Risch.Analytic.QI Risch.Analytic.ArcG0 Risch.M2I Risch.Tool Risch.Tool.RealForm Risch.Tool.QIRoute

/-- The arguments of arcsin (`false`) and arccos (`true`). -/
def arcs : DExpr → List (Bool × DExpr)
  | .arcsin a => (false, a) :: arcs a
  | .arccos a => (true, a) :: arcs a
  | .add a b | .mul a b => arcs a ++ arcs b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a | .abs a | .floor a | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a => arcs a
  | _ => []

/-- One function, one argument `αx + β`, `α ≠ 0`: `(α, β, arccos?)`. -/
def pick (l : List (Bool × DExpr)) : Option (ℚ × ℚ × Bool) :=
  match l with
  | (k, a) :: rest => do
    let (α, β) ← linD a
    if α == 0 || !rest.all (fun (k', b) => k' == k && linD b == some (α, β)) then none else some (α, β, k)
  | [] => none

/-! ## Back to `x` -/

/-- A quotient of polynomials in `x`. -/
def ratD (f : RatFn ℚ) : DExpr :=
  let p (c : CompPoly.CPolynomial ℚ) := polyD .x ((coeffsOf c).map .rat)
  D.div (p f.num) (p f.den)

/-- `e(z)` in `ℚ(x)[y]/(y² − q)`: `e` as one reduced fraction, then Horner's rule, reduced at every step. (`composeQY`
reduces nothing, and its fractions grow: `x·arccos x` took 62 s there. Untrusted: `checkArc` checks the formula.) -/
def composeN (q : RatFn ℚ) (e : DExpr) (z : QY) : Option QY := do
  let red (u : QY) : QY := ⟨u.a.normalize, u.b.normalize⟩
  let f := (← evalR sVar 0 e).normalize
  let z := red z
  let at' (p : CompPoly.CPolynomial ℚ) : QY := (coeffsOf p).foldr (init := ⟨0, 0⟩) fun c u =>
    let v := mulQY q z u
    red ⟨v.a + RatFn.ofPoly (CompPoly.CPolynomial.C c), v.b⟩
  pure (red (mulQY q (at' f.num) (red (← invQY q (at' f.den)))))

/-- `a(x) + b(x)·√(1 − u²)` for a rational expression in `s`; `b·√` as `b(1 − u²)/√` when that is simpler. -/
def ratBack (q : RatFn ℚ) (root : DExpr) (z₀ : QY) (e : DExpr) : Option DExpr := do
  let z ← composeN q e z₀
  let (a, b, b') := (z.a.normalize, z.b.normalize, (z.b * q).normalize)
  let t := if b'.den.natDegree < b.den.natDegree then D.div (ratD b') root else D.mul (ratD b) root
  pure (D.add (ratD a) t)

/-- `s ↦ σ(x)`, with `arctan s ↦ arcsin(u)/2` (or arccos); rational parts through `ratBack`, like terms collected. -/
partial def back (rb : DExpr → Option DExpr) (arc : DExpr) : DExpr → Option DExpr := fun e =>
  let go := back rb arc
  if (evalR sVar 0 e).isSome then rb e else
  match e with
  | .exp a => .exp <$> go a | .log a => .log <$> go a | .sin a => .sin <$> go a | .cos a => .cos <$> go a
  | .tan a => .tan <$> go a | .cot a => .cot <$> go a | .sec a => .sec <$> go a | .csc a => .csc <$> go a
  | .abs a => go a   -- the logarithm's sign: `fixLogs`
  | .arctan a => if sameV a .x then some (.mul (.rat (1 / 2)) arc) else .arctan <$> go a
  | .zpow a k => (.zpow · k) <$> go a
  | .inv a => .inv <$> go a
  | .add _ _ | .mul _ _ | .neg _ => do
    let ts := (D.terms e).map fun (c, fs) =>
      let (r, o) := fs.partition fun f => (evalR sVar 0 f).isSome
      (D.key (D.prodOf 1 o), D.prodOf c r, o)
    let keys := (ts.map (·.1)).eraseDups
    let parts ← keys.mapM fun k => do
      let mine := ts.filter (·.1 == k)
      let r ← rb (D.sum (mine.map (·.2.1)))
      let o ← ((mine.map (·.2.2)).headD []).mapM go
      pure (o.foldl D.mul r)
    pure (D.sum parts)
  | _ => none

/-- `(c·m)ᵏ = cᵏ·mᵏ`. -/
partial def powC : DExpr → DExpr
  | .add a b => .add (powC a) (powC b) | .mul a b => .mul (powC a) (powC b) | .neg a => .neg (powC a)
  | .inv a => .inv (powC a) | .log a => .log (powC a) | .exp a => .exp (powC a)
  | .zpow a k => let (c, fs) := D.factorize (powC a)
    if c == 0 || fs.isEmpty then .zpow a k else D.mul (.rat (c ^ k)) (.zpow (D.prodOf 1 fs) k)
  | e => e

/-- The antiderivative's normal form, without its constant term. -/
def tidy (d : DExpr) : DExpr := D.sumOf ((D.terms (D.simpTop (powC d))).filter fun (_, fs) => !fs.isEmpty)

/-- Points of the interval `(p, q)`, off the rationals a formula breaks at. -/
def samples (p q : ℚ) : List Float :=
  let f (r : ℚ) := Float.ofInt r.num / Float.ofNat r.den
  (List.range 40).map fun i => f p + (f q - f p) * (i.toFloat + 0.4142135) / 40

/-- `log a` where `a > 0` at every sample, `log(−a)` where `a < 0`, `(1/2)·log(a²)` where the sign changes. -/
partial def fixLogs (ts : List Float) : DExpr → DExpr
  | .add a b => .add (fixLogs ts a) (fixLogs ts b) | .mul a b => .mul (fixLogs ts a) (fixLogs ts b)
  | .neg a => .neg (fixLogs ts a) | .inv a => .inv (fixLogs ts a) | .exp a => .exp (fixLogs ts a)
  | .zpow a k => .zpow (fixLogs ts a) k
  | .log a =>
    let ys := ts.filterMap (evalF · a)
    if ys.all (· > 0) then .log a else if ys.all (· < 0) then .log (D.neg a) else .mul (.rat (1 / 2)) (.log (.zpow a 2))
  | e => e

/-- The logarithms' arguments (`evalF` reads `log a` as `log |a|`). -/
def logArgs : DExpr → List DExpr
  | .log a => a :: logArgs a
  | .add a b | .mul a b => logArgs a ++ logArgs b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a | .arcsin a | .arccos a => logArgs a
  | _ => []

/-- `a` is defined at every sample where `e` is, and at one at least (the review's A2: `log(x − 2)` on `(−1, 1)` passes
`checkArc`, and claims nothing). -/
def definedWith (ts : List Float) (e a : DExpr) : Bool :=
  let ok (d : DExpr) (t : Float) := (evalF t d).any (·.isFinite) && (logArgs d).all fun l => (evalF t l).any (· > 0)
  let us := ts.filter (ok e)
  !us.isEmpty && us.all (ok a)

/-! ## The sentences -/

/-- What the route covers (shown whenever an input with arcsin or arccos has no answer). -/
def scope (v : String) : String :=
  s!"This version integrates arcsin(u) and arccos(u) where u = a·{v} + b, with fractions a ≠ 0 and b: one such u in the " ++
  s!"whole integrand, and not arcsin and arccos together. They can be combined with {v}, powers of √(1 − u²), exp, log, " ++
  "sin, cos, tan, … and arctan, but not every such integral is answered yet. Nothing is claimed about this integral."

def rPrinted : Reading :=
  ⟨"interval reading", "Risch.Analytic.ArcG0.affine_printed_on", "Risch/Analytic/QI/ArcAffine.lean",
   "the formula shown is an antiderivative of the integrand at every point with −1 < a·x + b < 1 where both are defined", true, ""⟩
def rNE : Reading :=
  ⟨"not elementary (interval)", "Risch.Analytic.ArcG0.affine_notElementary_on", "Risch/Analytic/QI/ArcAffine.lean",
   "on any set containing a point with −1 < a·x + b < 1 where the integrand is defined, no function elementary there is an antiderivative near that point, with any constants (complex ones included)", true, ""⟩

/-- How the proof goes (under `--details`). -/
def how : String :=
  "The proof substitutes a rational parametrization of y² = 1 − u², which turns arcsin and arccos into arctan, and " ++
  "works over ℚ(i) (ADR 0076 §16)."

def none' (v : String) (why : String) : Out :=
  { verdict := "unsupported", plainReason := some (scope v), reason := some why }

/-- **The route:** `none` when the input has no arcsin or arccos. -/
def route? (src : Src) (v : String) : Option Out := do
  let e ← ToDExpr.ofSrc v src
  let l := arcs e
  if l.isEmpty then none else
  match pick l with
  | none => pure (none' v "arcsin/arccos: not one linear argument")
  | some (α, β, k) =>
    let (u, w) := (uAff α β, wAff α β k)
    let g := gOf u w e
    if !Plain e || !InQI g then pure (none' v "arcsin/arccos: outside the fragment") else
    let (p, q) := ((-1 - β) / α, (1 - β) / α)
    -- the set in the claims: the theorem's own condition `|αx + β| < 1` (`affine_printed_on`,
    -- `affine_notElementary_on`), printed from α and β, until a proof links it to the interval `p < x < q` (the lead,
    -- 2026-12-24: no set in a "proved" sentence from unproved code; analytic's proof to come)
    let affD : DExpr := if β = 0 then .mul (.rat α) .x else .add (.mul (.rat α) .x) (.rat β)
    let affT := FinalClaim.printP v [] (FinalClaim.negBack affD)
    let iv : Option String := some s!"|{affT}| < 1"
    let ivForms : List FinalClaim.SentForm := [(affT, FinalClaim.dropUnit affD)]
    let ts := samples (min p q) (max p q)
    let (pl, ph) := (min p q, max p q)
    let neOk := Risch.Display.Atoms.arcEnds α β pl ph
    let neIv : Option String := if neOk then intervalText v (some pl) (some ph) else iv
    match runQ PE ιI latticeRebase g with
    | .ran _ _ _ _ .notElementary =>
      if !checkArcNE α β k e 0 then pure (none' v "arcsin/arccos: not elementary in s, not admissible") else
      pure { verdict := "notElementary", main := some rNE,
             notes := ["No elementary formula has this derivative: proved, not a failed search. This includes " ++
               "formulas with sin, cos, tan, their inverses and complex constants such as i."],
             holds := s!"For {iv.getD ""}, on every interval containing a point where the integrand is defined.",
             -- the interval `p < x < q` when `arcEnds` (proved, `arcEnds_sound`: `|αx + β| < 1` on all of it, the
             -- hypothesis of `affine_notElementary_on`) accepts it; else the theorem's own condition
             claim := { kind := .notElem, where_ := .clause (s!"for {neIv.getD ""}, on every interval " ++
               "containing a point where the integrand is defined") },
             sentenceForms := if neOk then [] else ivForms,
             detailNotes := [how, "This includes formulas with sin, cos, tan, their inverses and complex constants such as i."] }
    | .ran _ _ o _ (.integral c _) =>
      let P? : Option (DExpr × DExpr) := do
        let d ← (ofTower conjKI o.T c.v c.logs c.roots).toOption
        if !d.sums.isEmpty then none else
        let ux ← evalR sVar 0 u
        let q : RatFn ℚ := (1 - ux * ux).normalize
        let z₀ ← evalQY q w.S
        let root := DExpr.rpow (ratD q) (1 / 2)
        let ud := ratD ux.normalize
        let P ← back (ratBack q root z₀) (if k then .arccos ud else .arcsin ud) d.main
        let P := fixLogs ts (tidy P)
        if !definedWith ts e P then none else
        let D : DForm := ⟨fwd u w P, []⟩
        if (wQ D g).any fun wq => checkArc α β k e P wq then some (P, root) else none
      match P? with
      | some (P, root) =>
        let rt := match root with | .rpow a _ => s!"sqrt({Print.toAscii v a})" | _ => ""
        let txt := (Print.toAscii v P).replace (Print.toAscii v root) rt   -- `√(1 − u²)`, the only root there is
        -- the lead (2026-12-24): what is checked is what is shown: the text read back as the final claim reads it, checked
        -- by `checkArc` with the route's own data; then that tree is the route's
        let shownP : Option DExpr := FinalClaim.readOne v [] (DispCheck.prep txt)
        let shownOk : Bool := shownP.any fun Q => (wQ ⟨fwd u w Q, []⟩ g).any fun wq => checkArc α β k e Q wq
        let ivWit : Option QIRoute.SetWit := shownP.bind fun Q =>
          ((wQ ⟨fwd u w Q, []⟩ g).find? fun wq => Risch.Display.Atoms.checkArcIv α β k e Q wq pl ph).map
            fun wq => .arcIv α β k wq pl ph
        pure { verdict := "integral", display := some txt, displayFrom := "proved", checkedBy := "checkQ",
               checked := true, notes := [noteCheckT], main := some rPrinted, holds := holdsShown iv,
               -- ADR 0077 B2: template 1 with `affine_printed_on`'s set (the bound, where both are defined)
               -- a route's proposal about `P`; the final check decides
               -- with `checkArcIv` (proved, `checkArcIv_sound`) on the shown tree: the whole interval `p < x < q`, as a
               -- witness the final check re-checks; else the theorem's own condition `|αx + β| < 1`
               claim := { kind := .routeProved, where_ := match ivWit with
                            | some sw => sw.where_ v
                            | none => .definedBoth iv false },
               setWit := ivWit, sentenceForms := if ivWit.isSome then [] else ivForms, routeIntegrand := some e,
               routeTree := if shownOk then shownP else some P,
               detailNotes := [how, if shownOk then "the route's checker (checkArc) accepts the formula shown, read " ++
                 "back from its text" else "the route's checker (checkArc) accepts the tree it printed; whether that " ++
                 "is the formula shown is the final check's"] }
      | none => pure (none' v "arcsin/arccos: elementary in s, no checked formula in x")
    | _ => pure (none' v "arcsin/arccos: the run gave no answer")

end Risch.Tool.ArcRoute
