import Risch.Display.Loose
import Tool.AtomsProd
import Tool.LitFold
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

/-- An exact constant `q·√n` (`n ≥ 1`, not reduced): rationals and square roots of positive rationals, written as
`u^(1/2)` or `exp((1/2)·log u)`, under `×`, `⁻¹` and `−`; `none` for anything else. No factoring: two such constants are
compared by sign and by `q²·n` (`monoEq`). -/
partial def monoVal (e : DExpr) : Option (ℚ × ℕ) :=
  let sqrtQ (r : ℚ) : Option (ℚ × ℕ) :=
    if r ≤ 0 then none else some (1 / (r.den : ℚ), r.num.toNat * r.den)
  match numVal e with
  | some q => some (q, 1)
  | none =>
    match e with
    | .rpow a q => if q == 1/2 then (numVal a).bind sqrtQ else none
    | .exp (.mul c (.log a)) => if numVal c == some (1/2) then (numVal a).bind sqrtQ else none
    | .mul a b => do let (p, m) ← monoVal a; let (q, n) ← monoVal b; pure (p * q, m * n)
    | .neg a => (monoVal a).map fun (q, m) => (-q, m)
    | .inv a => do let (q, m) ← monoVal a; if q == 0 then none else pure (1 / (q * m), m)
    | _ => none

/-- `p·√m = q·√n`: the same sign and `p²·m = q²·n`. -/
def monoEq (a b : ℚ × ℕ) : Bool :=
  (a.1 > 0) == (b.1 > 0) && (a.1 == 0) == (b.1 == 0) && a.1 * a.1 * a.2 == b.1 * b.1 * b.2

/-- A product flattened into its numeric coefficient and its other factors in order (grouping of `×` dropped;
`neg` and number-only factors go into the coefficient). -/
partial def mulParts (e : DExpr) : (ℚ × ℕ) × List DExpr :=
  match monoVal e with
  | some c => (c, [])
  | none =>
    match e with
    | .mul a b => let ((p, m), fa) := mulParts a; let ((q, n), fb) := mulParts b; ((p * q, m * n), fa ++ fb)
    | .neg a => let ((p, m), fa) := mulParts a; ((-p, m), fa)
    | e => ((1, 1), [e])

/-- **Strict tree equality** for the read-back and a route's formula: analytic's signed `Atoms.sameY` (`sameY_eq`:
equal trees; `y` equal to `y`). -/
def strictTree (a b : DExpr) : Bool := Atoms.sameY a b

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
  -- literals folded (`LitFold.litFold`, `litFold_sound`: same definedness and value): `(1/2)` reads as 1/2
  | .ok src => (ToDExpr.ofSrcP v yv ps true src).map LitFold.litFold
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
  if !strictTree t t' then none
  match ascii with
  | none => pure [t]
  | some a =>
    let ta ← readOne v ps (DispCheck.bars a) yv
    pure (if strictTree t ta then [t] else [t, ta])

/-- The integrand's trees: as typed and, when it differs, as its "Read as" line reads. `none` if either does not read. -/
def integrandTrees (v : String) (ps : List String) (src : Src) (readAs : Option String) : Option (List DExpr) := do
  let typed ← (ToDExpr.ofSrcP v none ps true src).map LitFold.litFold
  match readAs with
  | none => pure [typed]
  | some r =>
    let shown ← readOne v ps (DispCheck.prep r)
    pure (if strictTree shown typed then [typed] else [typed, shown])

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
  -- each parameter between markers, so that a name never runs into a neighbouring letter ("a·n", not "an"; the
  -- sentence round trip, `Outcome.sentencesOk`, found it on 2026-12-24)
  for i in (List.range ps.length).reverse do
    s := s.replace s!"p{i}" ("\x01" ++ ps.getD i s!"p{i}" ++ "\x02")
  let cs := s.toList
  let mut out : List Char := []
  for k in [0:cs.length] do
    let c := cs[k]!
    let prev := if k == 0 then ' ' else cs[k-1]!
    let next := cs.getD (k+1) ' '
    if c == '\x01' then
      -- a letter, a closing marker or a closing bracket before the name: a product
      if prev.isAlpha || prev == '\x02' || prev == ')' then out := out ++ ['·']
    else if c == '\x02' then
      if next.isAlpha || next == '(' then out := out ++ ['·']
    else out := out ++ [c]
  return String.mk out

/-- A product without its constant coefficient, when that coefficient is a nonzero rational (positive, for `pos`). -/
def core (a : DExpr) (pos : Bool) : DExpr :=
  let c := match mulParts a with
    | ((q, 1), f :: fs) => if q != 0 && (!pos || q > 0) then fs.foldl DExpr.mul f else a
    | _ => a
  -- `uᵏ ≠ 0` (k ≥ 1) is `u ≠ 0`
  match c with
  | .zpow u k => if !pos && k ≥ 1 then u else c
  | _ => c

/-- `a` as `c·p + b` in one parameter `p` (`c`, `b` rational), if it is that. -/
partial def linParam : DExpr → Option (Option ℕ × ℚ × ℚ)
  | .param i => some (some i, 1, 0)
  | .rat q => some (none, 0, q)
  | .neg a => do let (i, c, b) ← linParam a; pure (i, -c, -b)
  | .add a b => do
    let (i, c, d) ← linParam a; let (j, e, f) ← linParam b
    match i, j with
    | some i, some j => if i == j then pure (some i, c + e, d + f) else none
    | some i, none | none, some i => pure (some i, c + e, d + f)
    | none, none => pure (none, 0, d + f)
  | .mul a b => do
    let (i, c, d) ← linParam a; let (j, e, f) ← linParam b
    match i, j with
    | none, k => pure (k, d * e, d * f)
    | k, none => pure (k, c * f, d * f)
    | some _, some _ => none
  | _ => none

/-- **A formula inside a sentence**: its text and the tree it was printed from. Every such text must read back (with
`readOne`) to that tree (`Outcome.sentencesOk`, the lead, 2026-12-24, after two slips of the sentence printer). -/
abbrev SentForm := String × DExpr

/-- A rational number as a sentence writes it (`−1`, `1/2`). -/
def numText (r : ℚ) : String :=
  (if r < 0 then "−" else "") ++ (if r.den = 1 then toString r.num.natAbs else s!"{r.num.natAbs}/{r.den}")

/-- **"≠ 0" on the parameters, in plain words** (the lead, 2026-12-24): a linear condition in one parameter `c·n + b ≠ 0`
as `n ≠ −b/c`; anything else as `… ≠ 0`. -/
def neText (v : String) (ps : List String) (a : DExpr) : String :=
  match linParam a with
  | some (some i, c, b) =>
    if c == 0 then s!"{printP v ps a} ≠ 0" else
    s!"{ps.getD i s!"p{i}"} ≠ {numText (-b / c)}"
  | _ => s!"{printP v ps a} ≠ 0"

/-- `neText`'s formula: the excluded value (`−b/c`, a number) or the expression. -/
def neForm (v : String) (ps : List String) (a : DExpr) : SentForm :=
  match linParam a with
  | some (some _, c, b) => if c == 0 then (printP v ps a, a) else (numText (-b / c), .rat (-b / c))
  | _ => (printP v ps a, a)

/-- The conditions on the parameters alone, as text ("a ≠ 0"): `domC` of both trees, those with no `x`. -/
def paramCondForms (v : String) (ps : List String) (ds fs : List DExpr) : List SentForm :=
  ((ds ++ fs).foldl (fun acc f => acc ++ Atoms.domC f) []).filterMap fun
    | .ne0 a => if hasX a || !hasParam a then none else some (neForm v ps (core a false))
    | .pos a => if hasX a || !hasParam a then none else some (printP v ps (core a true), core a true)
    | _ => none

def paramConds (v : String) (ps : List String) (ds fs : List DExpr) : List String :=
  let cs := (ds ++ fs).foldl (fun acc f => acc ++ Atoms.domC f) []
  let txt : Cond → Option String
    -- on the parameters alone: no `x`, and at least one parameter (a condition on numbers alone, `3 ≠ 0`, is none);
    -- a nonzero constant factor is left out (`2a ≠ 0` is `a ≠ 0`; for `> 0` only a positive one)
    | .ne0 a => if hasX a || !hasParam a then none else some (neText v ps (core a false))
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
def oddRootForms (v : String) (ps : List String) (ts : List DExpr) : List SentForm :=
  (ts.foldl (fun acc t => acc ++ oddRoots t) []).map fun (a, _) => (printP v ps a, a)

def oddRootFacts (v : String) (ps : List String) (ts : List DExpr) : List String :=
  let rs := ts.foldl (fun acc t => acc ++ oddRoots t) []
  let txt : DExpr × ℕ → String := fun (a, q) =>
    let b := printP v ps a
    let atomic := b.all fun c => c.isAlphanum || c == '_'
    s!"{if atomic then b else s!"({b})"}^(1/{q}) is taken for {b} > 0."
  (rs.map txt).eraseDups

/-- The powers `u^v` read as `exp(v·log u)` (`Syntax.powRead`'s `expLog`: a non-literal exponent), as (base, exponent),
of a base that can be negative or zero. -/
partial def expLogs : DExpr → List (DExpr × DExpr)
  | .exp (.mul b (.log a)) =>
    (match b with | .rat _ => [] | _ => if visiblyNonneg a then [] else [(a, b)]) ++ expLogs a ++ expLogs b
  | .add a b | .mul a b => expLogs a ++ expLogs b
  | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .sinh a | .cosh a
  | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a | .arccos a | .abs a | .floor a | .zpow a _
  | .rpow a _ => expLogs a
  | _ => []

/-- For printing a sentence only: negative literals back as subtractions and negations (`a + (−1)` as `a − 1`,
`(−2)·x` as `−2x`), so the text reads as the display does. -/
partial def negBack : DExpr → DExpr
  | .add a (.rat q) => if q < 0 then .add (negBack a) (.neg (.rat (-q))) else .add (negBack a) (.rat q)
  | .add a (.mul (.rat q) u) =>
    if q < 0 then .add (negBack a) (.neg (negBack (.mul (.rat (-q)) u))) else .add (negBack a) (negBack (.mul (.rat q) u))
  | .add a b => .add (negBack a) (negBack b)
  | .mul (.rat q) u =>
    if q == 1 then negBack u else if q == -1 then .neg (negBack u)
    else if q < 0 then .neg (.mul (.rat (-q)) (negBack u)) else .mul (.rat q) (negBack u)
  | .mul a b => .mul (negBack a) (negBack b)
  | .rat q => if q < 0 then .neg (.rat (-q)) else .rat q
  | .neg a => .neg (negBack a) | .inv a => .inv (negBack a)
  | e => e

/-- The powers the sentences speak of, one per base, from the integrand first, then the formula shown (a power with a
non-literal exponent is read as `exp(v·log u)`, as the input reader does; for `u > 0` that is the power). -/
def powPairs (shown integrands : List DExpr) : List (DExpr × DExpr) :=
  let ps' := (integrands.take 1 ++ shown.take 1).foldl (fun acc t => acc ++ expLogs t) []
  ps'.foldl (fun acc (a, b) => if acc.any (Atoms.sameY ·.1 a) then acc else acc ++ [(a, b)]) []

/-- A power and its base as the sentence prints them: parentheses unless a plain name or a plain number (`x^n`,
`x^(2x)`). -/
def powText (v : String) (ps : List String) (a b : DExpr) : String × String :=
  let par (s : String) : String :=
    if !s.isEmpty && (s.all (fun c => c.isAlpha || c == '_') || s.all Char.isDigit) then s else s!"({s})"
  let base := printP v ps (negBack a)
  (s!"{par base}^{par (printP v ps (negBack b))}", base)

/-- Literal unit factors removed (`1·u` and `u·1` as `u`): the tree `negBack` prints, so a sentence's formula is
compared with what was printed (same value; the corpus's `((1))*((x)^(-1))`). -/
partial def dropUnit : DExpr → DExpr
  | .mul (.rat q) u => if q == 1 then dropUnit u else .mul (.rat q) (dropUnit u)
  | .mul u (.rat q) => if q == 1 then dropUnit u else .mul (dropUnit u) (.rat q)
  | .mul a b => .mul (dropUnit a) (dropUnit b)
  | .add a b => .add (dropUnit a) (dropUnit b)
  | .neg a => .neg (dropUnit a) | .inv a => .inv (dropUnit a)
  | e => e

/-- `−u` as `(−1)·u`, everywhere: the reader writes "a − u" as `a + −u` when `u` has no literal factor and as
`a + (−c)·u` when it has one, so a sentence's formula is compared modulo this (same value). -/
partial def negOne : DExpr → DExpr
  | .neg a => .mul (.rat (-1)) (negOne a)
  | .mul a b => .mul (negOne a) (negOne b)
  | .add a b => .add (negOne a) (negOne b)
  | .inv a => .inv (negOne a) | .exp a => .exp (negOne a) | .log a => .log (negOne a)
  | .zpow a k => .zpow (negOne a) k | .rpow a q => .rpow (negOne a) q
  | e => e

/-- The power sentences' formulas: the power (read back as `exp(v·log u)`) and its base, as printed (`dropUnit`). -/
def powForms (v : String) (ps : List String) (shown integrands : List DExpr) : List SentForm :=
  (powPairs shown integrands).foldl (fun acc (a, b) =>
    let (pw, base) := powText v ps a b
    acc ++ [(pw, .exp (.mul (dropUnit b) (.log (dropUnit a)))), (base, dropUnit a)]) []

/-- **The power sentences** (the lead, 2026-12-24): one per base, from the integrand first (as typed: "x^n"), then from
the formula shown, so the sentence appears also when only one of them has the power. -/
def powFacts (v : String) (ps : List String) (shown integrands : List DExpr) : List String :=
  (powPairs shown integrands).map fun (a, b) =>
    let (pw, base) := powText v ps a b
    s!"{pw} is taken for {base} > 0."

/-- **"Defined at every real point"**, proved: every condition of the tree settled by `condLine` (analytic's
`Risch.Display.Atoms.condLine_sound`, which includes `definedEverywhere`'s conditions and settles rational functions of
`x` by root isolation). -/
def lineDefined (d : DExpr) : Bool := (Risch.Display.defCond d).all Atoms.condLine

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
    -- `byA_sound` holds for all values of the parameters, wherever both are defined: the interval clause says where
    | [] => s!"for all values of {names}, "
    | cs => s!"for all values of {names} with {" and ".intercalate cs}, "
  { kind := .shownProved, where_ := .clause (pre ++ where_), perInterval := true }

/-- **A route keeps its own sentence** (the lead's rule 2, 2026-12-24) only if the texts shown read back to one tree and
that tree is strictly the formula the route's theorem is about (`Atoms.sameY`), with literals folded on both sides as the
reader folds them (`LitFold.litFold_sound`: the folded tree is defined at the same points and has the same value). -/
def routeQualifies (k : Claims.Kind) (routeTree : Option DExpr) (shown : Option (List DExpr)) (trusted : Bool := true) :
    Bool :=
  trusted && k == .routeProved && match routeTree, shown with
    | some r, some [t] => Atoms.sameY (LitFold.litFold r) t
    | _, _ => false

/-- **Where a route's claim holds carries over** (the lead's rule 3): the route's formula and the shown tree are
`Atoms.looseSame` (`looseSame_sound`: defined at the same points and equal there), and the formula has no `⌊·⌋` (whose
claim speaks of points where it is undefined). Never used for "exactly as shown". -/
def routeSetCarries (k : Claims.Kind) (routeTree : Option DExpr) (shown : Option (List DExpr)) (disp : String)
    (trusted : Bool := true) : Bool :=
  trusted && k == .routeProved && !disp.contains '⌊' && match routeTree, shown with
    | some r, some [t] => Atoms.looseSame (LitFold.litFold r) t
    | _, _ => false

/-- **Template 1**, the only place it is set (`Test/OnlyFinalClaim.lean` fails if any other file under `Tool/` names it):
a route's claim kept, its kind made template 1. -/
def promote (c : Claims.Claim) : Claims.Claim := { c with kind := .shownProved }

/-- A route's proposal the final check could not confirm: template 2 with the route's set and conditions (the
theorem's formula is printed under --details as the proved form). -/
def demote (c : Claims.Claim) (sameText : Bool := false) : Claims.Claim :=
  if c.kind != .routeProved then c
  -- the route's formula reads the same as the text shown: no "in another form" (the lead, 2026-12-24)
  else if sameText then { c with kind := .stated, limitTaken := false }
  else { c with kind := .otherForm, limitTaken := false }


end Risch.Tool.FinalClaim
