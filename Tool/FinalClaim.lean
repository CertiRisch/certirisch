import Tool.AtomsProd
import Tool.ToDExpr
import Tool.Claims
import Tool.DispCheck
import Tool.Print

/-!
# ADR 0078: the final claim (the one checker, after every route; the lead, 2026-12-24)

One place, after every route and every display pass, just before the claim is printed: the formula shown and the
integrand are read back, and if `Proved.byA` accepts the producer's evidence the claim becomes template 1, "Proved in
Lean, exactly as shown, …". If it refuses, or the producer finds nothing within its budget, the outcome is left as it
was. It never changes a formula or a verdict (`Run.finalClaim`, `Test/Adr78FinalClaim.lean`).

**The read-back** (the lead's rule 2 at ADR 0078's signature): "exactly as shown" only if the text shown, read back,
gives the very tree that was checked, from every style it is shown in: the ASCII form, the Unicode text turned to ASCII,
and the Unicode text parsed directly. No constant folding (the tree checked is the parser's). `∛` and `∜` are not read
(the real cube root is not the real power `1/3`). The integrand is checked as typed and, when it differs, as its
"Read as" line reads (`(sin x)^(-1)` is shown `1/sin(x)`); both must pass.

**The sentence** (ADR 0078 §9, §14): template 1, "on each interval where the integrand and the formula shown are both
defined", which is A-S1's first half word for word. With parameters: "for all values of a with a ≠ 0" when there are
conditions on the parameters alone (those of `domC` with no `x`), else "for all values of a for which both are defined".
-/

namespace Risch.Tool.FinalClaim

open Risch.Printed Risch.Display

/-- Syntactic equality of trees (ADR 0078's `same`). -/
def sameTree (a b : DExpr) : Bool := Atoms.same a b

/-- A tree mentions `x`. -/
partial def hasX : DExpr → Bool
  | .x => true
  | .param _ | .rat _ | .pi | .y | .algRoot _ _ => false
  | .add a b | .mul a b => hasX a || hasX b
  | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .sinh a | .cosh a
  | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a | .arccos a | .abs a | .floor a => hasX a
  | .zpow a _ | .rpow a _ => hasX a

/-- A text read with the parameters `ps` (and `yv` read as the curve variable `y`, for typed curves). -/
def readOne (v : String) (ps : List String) (s : String) (yv : Option String := none) : Option DExpr :=
  match parse s with
  | .ok src => ToDExpr.ofSrcP v yv ps src
  | .error _ => none

/-- **The read-back:** the trees of the texts shown. The display's two readings (its Unicode text turned to ASCII,
and read directly) must give one tree: if they differ (`√x⁷`, read as `√(x⁷)` directly) the display is not claimed.
The ASCII form (`--format=ascii`) is another text when the tool prints the exact form there
(`exp((1/2)*log(1 - x^2))` beside `√(1 − x²)`): its tree is returned too, and each tree is checked on its own
(`accepts`), so every text shown is claimed only for the tree it reads as. `none` if a text does not read, or has
`∛`/`cbrt` or `∜`. -/
def readBack (v : String) (ps : List String) (disp : String) (ascii : Option String) (yv : Option String := none) :
    Option (List DExpr) := do
  let cbrtLike (t : String) : Bool := t.contains '∛' || t.contains '∜' || (t.splitOn "cbrt").length > 1
  if cbrtLike disp || ascii.any cbrtLike then none
  let t ← readOne v ps (DispCheck.prep disp) yv
  let t' ← readOne v ps (DispCheck.bars disp) yv
  if !sameTree t t' then none
  match ascii with
  | none => pure [t]
  | some a =>
    let ta ← readOne v ps (DispCheck.bars a) yv
    pure (if sameTree t ta then [t] else [t, ta])

/-- The integrand's trees: as typed and, when it differs, as its "Read as" line reads. `none` if either does not read. -/
def integrandTrees (v : String) (ps : List String) (src : Src) (readAs : Option String) : Option (List DExpr) := do
  let typed ← ToDExpr.ofSrcP v none ps src
  match readAs with
  | none => pure [typed]
  | some r =>
    let shown ← readOne v ps (DispCheck.prep r)
    pure (if sameTree shown typed then [typed] else [typed, shown])

/-- **The decision:** every shown tree against every integrand tree, each pair accepted with its evidence
(`Proved.byA`, ADR 0078's A-S1 through `byA_sound`). The evidence comes from `ev` (the producer,
`Atoms.Prod.certify`, in the tool; a hand-made one only in `Test/`): it only proposes, `byA` decides. -/
def accepts (ds fs : List DExpr) (ev : DExpr → DExpr → Option Atoms.Evidence) : Bool :=
  !ds.isEmpty && !fs.isEmpty && ds.all fun d => fs.all fun f => match ev d f with
    | some e => Proved.byA ⟨d, []⟩ f e
    | none => false

/-- A tree printed with the parameters' names (`Print` writes parameter `i` as `p{i}`). -/
def printP (v : String) (ps : List String) (e : DExpr) : String := Id.run do
  let mut s := Print.toUni v e
  for i in (List.range ps.length).reverse do
    s := s.replace s!"p{i}" (ps.getD i s!"p{i}")
  return s

/-- The conditions on the parameters alone, as text ("a ≠ 0"): `domC` of both trees, those with no `x`. -/
def paramConds (v : String) (ps : List String) (ds fs : List DExpr) : List String :=
  let cs := (ds ++ fs).foldl (fun acc f => acc ++ Atoms.domC f) []
  let txt : Cond → Option String
    | .ne0 a => if hasX a then none else some s!"{printP v ps a} ≠ 0"
    | .pos a => if hasX a then none else some s!"{printP v ps a} > 0"
    | _ => none
  (cs.filterMap txt).eraseDups

/-- A base that cannot be negative as written: a positive number, `exp`, `|u|`, an even integer power, and sums and
products of these (`x² + 1`). -/
partial def visiblyNonneg : DExpr → Bool
  | .rat q => q > 0
  | .pi | .exp _ | .abs _ => true
  | .zpow _ k => k % 2 == 0
  | .add a b | .mul a b => visiblyNonneg a && visiblyNonneg b
  | _ => false

/-- The odd roots `u^(p/q)` (`q` odd, `q > 1`) of a base that can be negative, as (base, q), without repeats. -/
partial def oddRoots : DExpr → List (DExpr × ℕ)
  | .rpow a q => (if q.den % 2 == 1 && q.den > 1 && !visiblyNonneg a then [(a, q.den)] else []) ++ oddRoots a
  | .add a b | .mul a b => oddRoots a ++ oddRoots b
  | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .sinh a | .cosh a
  | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a | .arccos a | .abs a | .floor a | .zpow a _ => oddRoots a
  | _ => []

/-- **The odd-root sentences** (the lead's signature of ADR 0078, §14 item 3): for each odd root of something that can
be negative, in the formula shown or the integrand, "x^(1/3) is taken for x > 0." (the real power is defined only for a
positive base; the real cube root `∛` is not read). -/
def oddRootFacts (v : String) (ps : List String) (ts : List DExpr) : List String :=
  let rs := ts.foldl (fun acc t => acc ++ oddRoots t) []
  let txt : DExpr × ℕ → String := fun (a, q) =>
    let b := printP v ps a
    let atomic := b.all fun c => c.isAlphanum || c == '_'
    s!"{if atomic then b else s!"({b})"}^(1/{q}) is taken for {b} > 0."
  (rs.map txt).eraseDups

/-- **The claim** for an accepted pair: template 1 on each interval where both are defined, with the parameters'
clause. -/
def claimFor (v : String) (ps : List String) (ds fs : List DExpr) : Claims.Claim :=
  let where_ := "on each interval where the integrand and the formula shown are both defined"
  let names := match ps with
    | [] => ""
    | [a] => a
    | _ => ", ".intercalate ps.dropLast ++ " and " ++ ps.getLastD ""
  let pre : String := if ps.isEmpty then "" else
    match paramConds v ps ds fs with
    | [] => s!"for all values of {names} for which both are defined, "
    | cs => s!"for all values of {names} with {" and ".intercalate cs}, "
  { kind := .shownProved, where_ := .clause (pre ++ where_), perInterval := true }

/-- **A route keeps its own sentence** (the lead's rule 3, 2026-12-24) only if the texts shown read back to one tree
(`readBack` gives exactly one) and that tree is exactly the formula the route's theorem is about (`routeTree`). The
points its sentence names are the route's theorem's (each route's claim states them). -/
def routeQualifies (k : Claims.Kind) (routeTree : Option DExpr) (shown : Option (List DExpr)) : Bool :=
  k == .routeProved && match routeTree, shown with
    | some r, some [t] => sameTree r t
    | _, _ => false

/-- **Template 1**, the only place it is set (`Test/OnlyFinalClaim.lean` fails if any other file under `Tool/` names it):
a route's claim kept, its kind made template 1. -/
def promote (c : Claims.Claim) : Claims.Claim := { c with kind := .shownProved }

/-- A route's proposal the final check could not confirm: template 2 with the route's set and conditions (the
theorem's formula is printed under --details as the proved form). -/
def demote (c : Claims.Claim) : Claims.Claim :=
  if c.kind == .routeProved then { c with kind := .otherForm, limitTaken := false } else c

end Risch.Tool.FinalClaim
