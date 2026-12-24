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

/-- The value of a subtree built from numbers alone (`rat`, `+`, `×`, `−`, `⁻¹` of a nonzero, integer powers), or
`none`: the same number however it is written (`(-1)/2`, `-1/2`). -/
partial def numVal : DExpr → Option ℚ
  | .rat q => some q
  | .neg a => (numVal a).map (- ·)
  | .add a b => do pure ((← numVal a) + (← numVal b))
  | .mul a b => do pure ((← numVal a) * (← numVal b))
  | .inv a => do let q ← numVal a; if q == 0 then none else pure q⁻¹
  | .zpow a k => do let q ← numVal a; if q == 0 && k < 0 then none else pure (q ^ k)
  | _ => none

/-- `n = k²·m` with `m` squarefree (trial division; the constants here are small). -/
def sqfree (n : ℕ) : ℕ × ℕ := Id.run do
  let mut k := 1
  let mut m := n
  let mut p := 2
  while p * p ≤ m do
    if m % (p * p) == 0 then k := k * p; m := m / (p * p) else p := p + 1
  return (k, m)

/-- An exact constant `q·√m` (`m` squarefree): rationals and square roots of positive rationals, written as `u^(1/2)`
or `exp((1/2)·log u)`, under `×`, `⁻¹`, `−` and integer powers; `none` for anything else. -/
partial def monoVal (e : DExpr) : Option (ℚ × ℕ) :=
  let norm (q : ℚ) (n : ℕ) : ℚ × ℕ := let (k, m) := sqfree n; (q * k, m)
  let sqrtQ (r : ℚ) : Option (ℚ × ℕ) :=
    if r ≤ 0 then none else some (norm (1 / (r.den : ℚ)) (r.num.toNat * r.den))
  match numVal e with
  | some q => some (q, 1)
  | none =>
    match e with
    | .rpow a q => if q == 1/2 then (numVal a).bind sqrtQ else none
    | .exp (.mul c (.log a)) => if numVal c == some (1/2) then (numVal a).bind sqrtQ else none
    | .mul a b => do let (p, m) ← monoVal a; let (q, n) ← monoVal b; pure (norm (p * q) (m * n))
    | .neg a => (monoVal a).map fun (q, m) => (-q, m)
    | .inv a => do let (q, m) ← monoVal a; if q == 0 then none else pure (1 / (q * m), m)
    | _ => none

/-- A sum flattened into its terms (grouping of `+` dropped). -/
partial def addParts : DExpr → List DExpr
  | .add a b => addParts a ++ addParts b
  | e => [e]

/-- A product flattened into its numeric coefficient and its other factors in order (grouping of `×` dropped;
`neg` and number-only factors go into the coefficient). -/
partial def mulParts (e : DExpr) : (ℚ × ℕ) × List DExpr :=
  let norm (q : ℚ) (n : ℕ) : ℚ × ℕ := let (k, m) := sqfree n; (q * k, m)
  match monoVal e with
  | some c => (c, [])
  | none =>
    match e with
    | .mul a b => let ((p, m), fa) := mulParts a; let ((q, n), fb) := mulParts b; (norm (p * q) (m * n), fa ++ fb)
    | .neg a => let ((p, m), fa) := mulParts a; ((-p, m), fa)
    | e => ((1, 1), [e])

/-- **The tool's tree comparison** (syntactic; ADR 0078's signed `same` is not used here, since it never equates `y`
with `y`): the same tree up to the grouping of `+` and `×` and the writing of constants: sums compared term by term,
products by their constant coefficient and their other factors in order, a constant (rationals and square roots of
positive rationals: `2/√3` and `(2/3)·√3`) by its exact value, a root `u^q` and `exp(q·log u)` as one, `y` equal to
`y`. Order is not changed (no commutativity). `algRoot` is never equal. -/
partial def sameTree (a b : DExpr) : Bool :=
  match monoVal a, monoVal b with
  | some p, some q => p == q
  | some _, none | none, some _ => false
  | none, none =>
    let isAdd : DExpr → Bool := fun | .add _ _ => true | _ => false
    let isMul : DExpr → Bool := fun | .mul _ _ => true | .neg _ => true | _ => false
    if isAdd a || isAdd b then
      let ta := addParts a; let tb := addParts b
      ta.length == tb.length && (ta.zip tb).all fun (u, w) => sameTree u w
    else if isMul a || isMul b then
      let (p, fa) := mulParts a; let (q, fb) := mulParts b
      p == q && fa.length == fb.length && (fa.zip fb).all fun (u, w) => sameTree u w
    else
    match a, b with
    | .x, .x | .pi, .pi | .y, .y => true
    -- a root written as a power, `u^q`, and as `exp(q·log u)` (how the engine writes it; both defined exactly for
    -- `u > 0`)
    | .rpow a1 q, .exp e1 | .exp e1, .rpow a1 q =>
      match e1 with
      | .mul c (.log u) => numVal c == some q && sameTree a1 u
      | _ => false
    | .param i, .param j => i == j
    | .inv a1, .inv b1 | .exp a1, .exp b1 | .log a1, .log b1 | .abs a1, .abs b1
    | .sin a1, .sin b1 | .cos a1, .cos b1 | .tan a1, .tan b1 | .cot a1, .cot b1 | .sec a1, .sec b1
    | .csc a1, .csc b1 | .sinh a1, .sinh b1 | .cosh a1, .cosh b1 | .tanh a1, .tanh b1 | .coth a1, .coth b1
    | .sech a1, .sech b1 | .csch a1, .csch b1 | .arctan a1, .arctan b1 | .arcsin a1, .arcsin b1
    | .arccos a1, .arccos b1 | .floor a1, .floor b1 => sameTree a1 b1
    | .zpow a1 k, .zpow b1 j => k == j && sameTree a1 b1
    | .rpow a1 q, .rpow b1 r => q == r && sameTree a1 b1
    | _, _ => false

/-- A tree mentions a parameter. -/
partial def hasParam : DExpr → Bool
  | .param _ => true
  | .x | .rat _ | .pi | .y | .algRoot _ _ => false
  | .add a b | .mul a b => hasParam a || hasParam b
  | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .sinh a | .cosh a
  | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a | .arccos a | .abs a | .floor a => hasParam a
  | .zpow a _ | .rpow a _ => hasParam a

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

/-- A product without its constant coefficient, when that coefficient is a nonzero rational (positive, for `pos`). -/
def core (a : DExpr) (pos : Bool) : DExpr :=
  match mulParts a with
  | ((q, 1), f :: fs) => if q != 0 && (!pos || q > 0) then fs.foldl DExpr.mul f else a
  | _ => a

/-- The conditions on the parameters alone, as text ("a ≠ 0"): `domC` of both trees, those with no `x`. -/
def paramConds (v : String) (ps : List String) (ds fs : List DExpr) : List String :=
  let cs := (ds ++ fs).foldl (fun acc f => acc ++ Atoms.domC f) []
  let txt : Cond → Option String
    -- on the parameters alone: no `x`, and at least one parameter (a condition on numbers alone, `3 ≠ 0`, is none);
    -- a nonzero constant factor is left out (`2a ≠ 0` is `a ≠ 0`; for `> 0` only a positive one)
    | .ne0 a => if hasX a || !hasParam a then none else some s!"{printP v ps (core a false)} ≠ 0"
    | .pos a => if hasX a || !hasParam a then none else some s!"{printP v ps (core a true)} > 0"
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
