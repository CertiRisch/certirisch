import Tool.C7a
import Risch.C7b.Producer
import Risch.C7b.Bridge
import Risch.C7b.Front

/-!
# ADR 0065 C7b: several radicals that merge into one, in the tool (untrusted display; GC's wiring spec, 2026-12-21)

An integrand with two or more radicals in `x` (radicands in `ℚ(x)`, not nested, not constant; `∛u` as the tool lowers
it, `u·(u²)^(−1/3)`) whose product structure merges into one radical `w`, `w^m = T`: `Risch.C7b.runC7bFull` (`toXYm`,
the producer `prodM`, the trusted check `checkSrcM`, then `integrateMC`). The signed transfer theorem
`Risch.C7b.integrateMC_readsM` (S7) gives the answer's reading for the input.

- **Where:** after C7a's form 3 (which `toXY` limits to one radicand) and before the milestone-3 refusal (`Tool/Run.lean`).
  `routeExpr6` stays first: its answers do not change.
- **Printing:** the answer is in `(x, w)`; `w` is printed as `q·∏ rᵢ^eᵢ` in the input's own radicals (`√b`, `b^(k/n)`,
  `(∛u)^e`), never as `T^(1/m)`. The substitution is exact for every choice of the roots (S4), so no sign is needed.
  The printed form passes C7a's checks (DispCheck, the round trip) before it is shown.
- **Budget:** the probe (`probe := true`) stops after the trusted check, as C7a's `pending` path (`Tool/Main.lean`).
-/

namespace Risch.Tool.C7b

open Risch Risch.Build Risch.Tool Risch.Tool.C7a Risch.C7b

def rC7bReads : Reading :=
  ⟨"realization (several radicals)", "Risch.C7b.integrateMC_readsM", "Risch/C7b/Bridge.lean",
   "the radicals merge into one radical w = q·∏ rᵢ^eᵢ with w^m = T; for any choice of each root, an integral answer gives an elementary antiderivative of the integrand, and a notElementary answer means none exists", true, ""⟩
def rC7bCube : Reading :=
  ⟨"real cube root", "Risch.C7b.cube_real", "Risch/C7b/Front.lean",
   "∛u is the real cube root: u·(u²)^(−1/3), a root of t³ = u for every real u ≠ 0", true, ""⟩

/-- The reading sentences and the refusal (GC's wiring spec §4; the refusal without its own "Not answered:", which the
headline says, as for C7a's, ADR 0070 §28.18). -/
def intSentenceB : String :=
  "Proved in Lean, for any choice of each root (in particular the principal roots; ∛ is the real cube root): near " ++
  "each point where the integrand and the formula are defined, the formula's derivative is the integrand " ++
  "(--details for the theorem)."
def neSentenceB : String :=
  "No elementary formula has this derivative, for any choice of each root (in particular the principal roots; ∛ is " ++
  "the real cube root): proved in Lean, not a failed search (--details for the theorem)."
def dependentRefusal : String :=
  "These roots are dependent (for example √x and √(4x) = ±2√x); simplify the integrand to independent roots first."

/-- `rᵢ^e` in the input's own radical: `bᵢ^(e/nᵢ)` (reduced; `√b`, `b^(k/n)`, an integer power when it divides), or
`(∛uᵢ)^e` for a cube root (the tool's lowering of `∛`). -/
def radPow (b : Expr) (n : ℕ) (cube : Bool) (e : ℕ) : Expr :=
  if e = 0 then .rat 1
  else if cube then (if e = 1 then cbrtE b else .zpow (cbrtE b) e)
  else
    let c : ℚ := (e : ℚ) / n
    if c.den = 1 then (if c.num = 1 then b else .zpow b c.num) else .exp (.mul (.rat c) (.log b))

/-- `w = q·∏ rᵢ^eᵢ` as an expression in `x` (GC's wiring spec §3). -/
def wExpr (p : XYMProblem) (ex : List ℕ) : Expr :=
  let q : Expr := toExpr 0 #[] (Frac.ofP (qM p ex))
  let rs := (List.zip (List.zip p.bases (List.zip p.n p.cube)) ex).filterMap fun ((b, n, c), e) =>
    if e = 0 then none else some (radPow b n c e)
  rs.foldl (fun acc r => .mul acc r) q

/-- **C7b's answer as C7a's `Out`**, or `none` when the input is not C7b's (fewer than two radicals, nested or
constant ones, no merge, or the producer's witness failing the trusted check). With `probe`, `pending` once the
trusted check passes (the run itself goes under the budget). -/
def outcome? (src : Src) (e : Expr) (v : String) (probe : Bool := false) : Option Out := do
  let p ← toXYm e
  let (ex, inp) ← prodM p
  if !checkSrcM p ex inp then none
  if probe then return pending
  let (p, ex, ⟨_, r⟩) ← runC7bFull e
  let wE := wExpr p ex
  let T : Expr := toExpr 0 #[] (Frac.ofP (curveTM p ex))
  let merge := s!"w = {printFamiliar wE v}, w^{mergeM p.n ex} = {printFamiliar T v}"
  let also := if p.cube.any id then [rC7bCube] else []
  match r with
  | .integral a =>
    match printChecked a wE src v with
    | some (shown, exact, ascii) =>
      some { verdict := "integral", display := some shown, numChecked := some shown, answer := some exact, asciiForm := some ascii,
             -- the short notes (the lead, 2026-12-21); the full sentence and the interval line under --details
             holds := C7a.germShort "the roots", notes := [C7a.dispChecked], displayFrom := "rewrite",
             -- ADR 0077 B2: template 2, near each point where both sides are defined, for any choice of the roots
             claim := { kind := .otherForm, where_ := .clause "near each point where both sides are defined",
                        perInterval := true, quals := ["for any choice of the roots"], numChecked := true },
             detailNotes := [intSentenceB, intervalUnavailable], main := some rC7bReads, also := also,
             reason := some s!"runC7b: integral ({merge})" }
    | none =>
      some { verdict := "unsupported", plainReason := some notPrinted,
             reason := some s!"runC7b: integral, not printed (a root sum, or no printed form passed DispCheck and the round trip; {merge})",
             claim := { kind := .notPrinted, where_ := .clause "near each point where both sides are defined",
                        perInterval := true, quals := ["for any choice of the roots"] },
             notes := [intSentenceB], main := some rC7bReads, also := also }
  | .notElementary =>
    some { verdict := "notElementary", notes := [C7a.neShort []], claim := { kind := .notElem }, detailNotes := [neSentenceB, intervalUnavailable],
           main := some rC7bReads, also := also,
           reason := some s!"runC7b: notElementary ({merge})" }
  | .refused w =>
    some { verdict := "refused", plainReason := some dependentRefusal,
           reason := some s!"runC7b: refused ({repr w}; dependent radicals; {merge})" }

end Risch.Tool.C7b
