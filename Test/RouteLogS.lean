import Risch

/-!
# ADR 0014, R3: `logS`, the routed corpus files' log step (lead, 2026-11-10)

The routed corpus files (`scripts/run_route_corpus.py`) write a stored tower's log steps as
`logS u`, which decides `u = 0` when the file runs, instead of `.log u (by decide +kernel)`. The
proof term was the cost: elaborating the extra top step's proof ran over 200000 heartbeats and
8.9 GB on R-exp-1047. `logS` gives `.log u h` for `u ≠ 0`, and `.log 1` for `u = 0`, which
changes the stored part. Stored parts are untrusted: the routed statements (K5–K8) hold for every
stored part, so this changes which stored part is checked, never what an answer means. These
guards show that the zero branch is refused on a constructed case (R-exp-345's honest stored part
with its top log argument replaced by `0`), so it gives the report back, and that on a nonzero
argument `logS` keeps the honest step.
-/

namespace Risch.Route.LogSTests

open Risch Risch.Run Risch.Build Risch.G0 Risch.Route

abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
def th (k j : ℕ) : Lvl k := (G0.genAt k j).getD 0
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)

/-- As in the generated files. -/
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h

def stepArg {n : ℕ} : Step n → Option (Lvl n)
  | .log u _ => some u
  | .exp _ => none

-- the zero branch is `log 1`; a nonzero argument is kept
#guard stepArg (logS (0 : Lvl 1)) == some 1
#guard stepArg (logS (qq 1 1 * tl 1 ^ 2)) == some (qq 1 1 * tl 1 ^ 2)

/-- R-exp-345, `exp(√(3x + 5))`, as `toXY`'s input. -/
def e : Expr := (Expr.exp (Expr.exp (Expr.mul (Expr.rat ((1 : ℚ) / 2))
  (Expr.log (Expr.add (Expr.mul (Expr.rat ((3 : ℚ) / 1)) Expr.x) (Expr.rat ((5 : ℚ) / 1)))))))

/-- The producer's stored part, with the top log argument `u` (honest: `t²`). -/
def stored (u : Lvl 1) : G0Stored :=
  ⟨[qq 0 0, qq 0 1], 2, (Tower.base.snoc (.exp (qq 0 1 * tl 0))).snoc (logS u), qq 2 1 * th 2 0⟩

def cert : ParamCert := ⟨qq 0 (1/3) * tl 0 ^ 2 + qq 0 (-5/3), qq 0 1 * tl 0⟩

def pr (u : Lvl 1) : Producers := ⟨fun _ => some (stored u, cert), fun _ => none, fun _ => none⟩

def isRefused {i : G0Input} : G0Result i → Bool
  | .refused _ => true
  | _ => false

def isIntegral {i : G0Input} : G0Result i → Bool
  | .answer _ _ _ (.integral ..) => true
  | _ => false

def isReport {e : Expr} : Routed e → Bool
  | .direct (.report ..) => true
  | _ => false

def isG0Integral {e : Expr} : Routed e → Bool
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ..)) => true
  | _ => false

def raw (u : Lvl 1) : Option Bool :=
  (toXY e).map fun p => isRefused (rischG0With (fun _ => some cert) (p.toG0 (stored u)))

-- the zero branch: G0 refuses (a refusal, not an answer) and the run gives ADR 0008's report back
#guard raw 0 == some true
#guard isReport (routeExpr (pr 0) e)
-- honest control: the nonzero argument through `logS` is answered `integral`
#guard (toXY e).map (fun p => isIntegral (rischG0With (fun _ => some cert) (p.toG0 (stored (qq 1 1 * tl 1 ^ 2))))) == some true
#guard isG0Integral (routeExpr (pr (qq 1 1 * tl 1 ^ 2)) e)

end Risch.Route.LogSTests
