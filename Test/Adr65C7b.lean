import Risch.C7b.Producer

/-!
# ADR 0065 C7b: probes of the front end, the check and the run (checklist items 2, 3, 5, 6, 8, 11; rules 9, 9b)

The signed draft v1.1's 56 probes (`~/scratch/adr65/c7b/d1/stmt/Tests.v1.1.lean`, unchanged), run against the
library (`Risch/C7b/`), then item 6's re-run: the hand-supplied witnesses replaced by the producer's (`prodM`), each
passing `checkSrcM`, and the pipeline `runC7b`.
-/

set_option autoImplicit false

namespace Risch.C7b.Probe
open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 CompPoly Risch.C7b

/-- A polynomial in `x` from its coefficients. -/
def pq (l : List ℚ) : PQ := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
/-- `b^c` as the tool writes it: `exp(c·log b)`. -/
def rad (c : ℚ) (b : Expr) : Expr := .exp (.mul (.rat c) (.log b))
def xp (q : ℚ) : Expr := .add .x (.rat q)
def tag {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => if a.v.num.all (·.all (· == 0)) && a.blocks.isEmpty then "integral 0" else "integral"
  | .notElementary => "notElementary"
  | .refused _ => "refused"
def shape (e : Expr) : Option (List Expr × List ℕ) := (toXYm e).map fun p => (p.bases, p.n)
def chk (e : Expr) (ex : List ℕ) (inp : AlgInput) : Option Bool := (toXYm e).map fun p => checkSrcM p ex inp
def curveOfM (e : Expr) (ex : List ℕ) : Option Curve := (toXYm e).map fun p => curveM p ex

/-! ## Honest inputs (item 3) and the run (item 5) -/

/-- `√x·√(x+1)`: `w = r₀r₁`, `w² = x² + x`. -/
def e1 : Expr := .mul (rad (1/2) .x) (rad (1/2) (xp 1))
def C1 : Curve := ⟨2, [pq [0, -1, -1], 0]⟩
def i1 : AlgInput := ⟨C1, [0, 1], 1⟩
#guard shape e1 == some ([.x, xp 1], [2, 2])
#guard (curveOfM e1 [1, 1]).map (fun C => (C.n, C.low)) == some (C1.n, C1.low)
#guard chk e1 [1, 1] i1 == some true
#guard tag (Risch.GC.C6c7.integrateMC i1) == "integral"

/-- The empty integrand `0·√x·√(x+1)`: accepted, and the run answers `integral 0` (the §28.40 prediction, tested). -/
def e0 : Expr := .mul (.rat 0) e1
def i0 : AlgInput := ⟨C1, [0, 0], 1⟩
#guard chk e0 [1, 1] i0 == some true
#guard tag (Risch.GC.C6c7.integrateMC i0) == "integral 0"

/-! ## Grouping (S1) and item 2 -/

/-- `√x·∛x·√(x+1)`: one radical for base `x`, index 6; integrand `r₀⁵r₁`, `e = (5, 1)`, `m = 6`, `T = x⁵(x+1)³`. -/
def e2 : Expr := .mul (.mul (rad (1/2) .x) (rad (1/3) .x)) (rad (1/2) (xp 1))
#guard shape e2 == some ([.x, xp 1], [6, 2])
#guard mergeM [6, 2] [5, 1] == 6
#guard chk e2 [5, 1] ⟨⟨6, [pq [0, 0, 0, 0, 0, -1, -3, -3, -1], 0, 0, 0, 0, 0]⟩, [0, 1, 0, 0, 0, 0], 1⟩ == some true

/-- Repeated identical radicals `√x·√x·√(x+1)`: one radical per base; integrand `x·r₁`, `e = (0, 1)`. -/
def e3 : Expr := .mul (.mul (rad (1/2) .x) (rad (1/2) .x)) (rad (1/2) (xp 1))
#guard shape e3 == some ([.x, xp 1], [2, 2])
#guard chk e3 [0, 1] ⟨⟨2, [pq [-1, -1], 0]⟩, [0, pq [0, 1]], 1⟩ == some true

/-- A radical node with exponent 0, `exp(0·log x)·√(x+1)·√(x+2)`: not a radical (`x` is no radicand); it reads 1. -/
def e4 : Expr := .mul (.mul (rad 0 .x) (rad (1/2) (xp 1))) (rad (1/2) (xp 2))
#guard shape e4 == some ([xp 1, xp 2], [2, 2])
#guard chk e4 [1, 1] ⟨⟨2, [pq [-2, -3, -1], 0]⟩, [0, 1], 1⟩ == some true

/-- Radicands differing by a constant factor, `√x·√(4x)`: two radicals; `T = 4x²` (dependent): accepted by the check,
refused by the run (S3: not in `SC`). -/
def e5 : Expr := .mul (rad (1/2) .x) (rad (1/2) (.mul (.rat 4) .x))
def i5 : AlgInput := ⟨⟨2, [pq [0, 0, -4], 0]⟩, [0, 1], 1⟩
#guard shape e5 == some ([.x, .mul (.rat 4) .x], [2, 2])
#guard chk e5 [1, 1] i5 == some true
#guard tag (Risch.GC.C6c7.integrateMC i5) == "refused"
/-- `√x + √(4x)` with the branch-dependent merge `√(4x) = 2√x` (`e = (1, 0)`, integrand `3w`): rejected (it is not
an identity in `A`). -/
def e6 : Expr := .add (rad (1/2) .x) (rad (1/2) (.mul (.rat 4) .x))
#guard chk e6 [1, 0] ⟨⟨2, [pq [0, -1], 0]⟩, [0, 3], 1⟩ == some false
/-- A hidden constant, `√(4x²+2)·√(6x²+3)`: `T = 12(2x²+1)²`; the run refuses. -/
def e7 : Expr := .mul (rad (1/2) (.add (.mul (.rat 4) (.zpow .x 2)) (.rat 2)))
  (rad (1/2) (.add (.mul (.rat 6) (.zpow .x 2)) (.rat 3)))
def i7 : AlgInput := ⟨⟨2, [pq [-6, 0, -24, 0, -24], 0]⟩, [0, 1], 1⟩
#guard chk e7 [1, 1] i7 == some true
#guard tag (Risch.GC.C6c7.integrateMC i7) == "refused"

/-! ## Scope: nothing outside the first cut gets a problem -/

#guard shape (rad (1/2) .x) == none                                                  -- one radical (C7a's)
#guard shape (.mul (rad (1/2) (.rat 3)) e1) == none                                  -- a constant radical
#guard shape (.mul (rad (1/2) (.add (.rat 1) (rad (1/2) .x))) (rad (1/2) (xp 1))) == none  -- nested

/-! ## Forgeries (item 8; rule 9b): each fails `checkSrcM` -/

-- a forged exponent, with the curve recomputed for it (`e = (1, 0)`: `w = √x`; the integrand is not `w`)
#guard chk e1 [1, 0] ⟨⟨2, [pq [0, -1], 0]⟩, [0, 1], 1⟩ == some false
-- a forged exponent with the honest curve
#guard chk e1 [1, 0] i1 == some false
-- an exponent out of range (`eᵢ ≥ nᵢ`)
#guard chk e1 [3, 1] i1 == some false
-- a wrong `m` (the curve `w⁴ = T²`)
#guard chk e1 [1, 1] ⟨⟨4, [pq [0, 0, 1, 2, 1], 0, 0, 0]⟩, [0, 1, 0, 0], 1⟩ == some false
-- the source identity off by a sign
#guard chk e1 [1, 1] ⟨C1, [0, -1], 1⟩ == some false
-- a scaled numerator, a moved power, a trailing zero, a zero denominator
#guard chk e1 [1, 1] ⟨C1, [0, 2], 1⟩ == some false
#guard chk e1 [1, 1] ⟨C1, [1, 0], 1⟩ == some false
#guard chk e1 [1, 1] ⟨C1, [0, 1, 0], 1⟩ == some false
#guard chk e1 [1, 1] ⟨C1, [0, 0], 0⟩ == some false
-- `e = 0` (`m = 1`)
#guard chk e1 [0, 0] ⟨⟨1, [pq [-1]]⟩, [1], 1⟩ == some false
-- too few exponents
#guard chk e1 [1] i1 == some false

/-! ## Item 11: conservativity of the routing -/

/-- C7a's form-3 example `x⁶·∛(1−x³)/((1−x³)(1+x³))`: one radical. -/
def e13 : Expr :=
  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))
    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3))))
-- C7a's route answers it through its producer `inpOf3`; `toXYm` gives no problem, so C7b leaves that answer intact
#guard ((toXY e13).bind Risch.C7a.inpOf3).isSome && (toXYm e13).isNone
-- the existing router refuses two radicals (`toXY` none), so C7b answers only where nothing answered before
#guard (toXY e1).isNone && (toXYm e1).isSome
#guard (toXY e5).isNone && (toXY e7).isNone

/-! ## Targeted guards (from the first mutation run: M1, M3, M4, M6, M7, M10, M17) -/

/-- A radicand with a denominator, `√(1/x)·√(x+1)`: `q = x`, `w = x·r₀r₁`, `w² = x² + x`, integrand `w/x`. -/
def e8 : Expr := .mul (rad (1/2) (.inv .x)) (rad (1/2) (xp 1))
#guard chk e8 [1, 1] ⟨C1, [0, 1], pq [0, 1]⟩ == some true                         -- honest (M17: `q` matters)
-- M1: `e = (3, 1)` with `e₀ ≥ n₀`: the formula for `T` would give `w² = x + 1` (false: `w² = (x+1)/x`)
#guard chk e8 [3, 1] ⟨⟨2, [pq [-1, -1], 0]⟩, [0, 1], 1⟩ == some false
-- M3: the honest coefficients with degree 3
#guard chk e1 [1, 1] ⟨⟨3, C1.low⟩, [0, 1], 1⟩ == some false
-- M6: the curve's `T` scaled
#guard chk e1 [1, 1] ⟨⟨2, [pq [0, -2, -2], 0]⟩, [0, 1], 1⟩ == some false
/-- M4: an index with `gcd(nᵢ, eᵢ) > 1`: `√x·√(x+1) + 0·∛x` has bases `[x, x+1]`, `n = [6, 2]`; `e = (3, 1)`, `m = 2`. -/
def e9 : Expr := .add e1 (.mul (.rat 0) (rad (1/3) .x))
#guard shape e9 == some ([.x, xp 1], [6, 2])
#guard chk e9 [3, 1] i1 == some true
/-- M7: an integrand free of the radicals, `1 + 0·√x·√(x+1)`, with `e = (0, 0)` (`m = 1`, `w = 1`): rejected
(rational integrands are not C7b's). -/
def e10 : Expr := .add (.rat 1) e0
#guard chk e10 [0, 0] ⟨⟨1, [pq [-1]]⟩, [1], 1⟩ == some false
/-- M10: `√x + 0·√(x+1)` with `e = (1, 0)` honest, and the short list `[1]` (non-canonical) rejected. -/
def e11 : Expr := .add (rad (1/2) .x) (.mul (.rat 0) (rad (1/2) (xp 1)))
#guard chk e11 [1, 0] ⟨⟨2, [pq [0, -1], 0]⟩, [0, 1], 1⟩ == some true
#guard chk e11 [1] ⟨⟨2, [pq [0, -1], 0]⟩, [0, 1], 1⟩ == some false

/-! ## Real cube roots (main's lowering `∛u = u·(u²)^(−1/3)`, `cbrtE`) -/

def kinds (e : Expr) : Option (List Expr × List Bool × List ℕ) := (toXYm e).map fun p => (p.bases, p.cube, p.n)

/-- `∛x·√x`: two radicals with base `x` (plain index 2, cube index 3), not refused as dependent; `e = (1, 1)`,
`m = 6`, `T = x⁵`, integrand `w`. -/
def ec1 : Expr := .mul (cbrtE .x) (rad (1/2) .x)
#guard kinds ec1 == some ([.x, .x], [false, true], [2, 3])
def ic1 : AlgInput := ⟨⟨6, [pq [0, 0, 0, 0, 0, -1], 0, 0, 0, 0, 0]⟩, [0, 1, 0, 0, 0, 0], 1⟩
#guard chk ec1 [1, 1] ic1 == some true
#guard tag (Risch.GC.C6c7.integrateMC ic1) == "integral"
/-- `∛x·√(x+1)`: `T = (x+1)³x²`. -/
def ec2 : Expr := .mul (cbrtE .x) (rad (1/2) (xp 1))
#guard kinds ec2 == some ([xp 1, .x], [false, true], [2, 3])
#guard chk ec2 [1, 1] ⟨⟨6, [pq [0, 0, -1, -3, -3, -1], 0, 0, 0, 0, 0]⟩, [0, 1, 0, 0, 0, 0], 1⟩ == some true
/-- `∛(x−1)·∛(x+1)`: two cube radicals, `m = 3`, `T = x² − 1`. -/
def ec3 : Expr := .mul (cbrtE (xp (-1))) (cbrtE (xp 1))
#guard kinds ec3 == some ([xp (-1), xp 1], [true, true], [3, 3])
#guard chk ec3 [1, 1] ⟨⟨3, [pq [1, 0, -1], 0, 0]⟩, [0, 1, 0], 1⟩ == some true
-- a forged exponent on the cube radical (`e = (1, 2)`): rejected
#guard chk ec3 [1, 2] ⟨⟨3, [pq [1, 0, -1], 0, 0]⟩, [0, 1, 0], 1⟩ == some false
/-- Negative control: `x·(x²)^(−1/3)` written by hand is the same `Expr` as the lowering, so the same treatment. -/
def hand : Expr := .mul .x (.exp (.mul (.rat (-1 / 3)) (.log (.zpow .x 2))))
#guard hand == cbrtE .x
#guard kinds (.mul hand (rad (1/2) .x)) == kinds ec1
-- a documented different treatment: `(x²)^(−1/3)` without the factor `x` is a plain radical of base `x²`
-- (index 3), not a cube radical
#guard kinds (.mul (rad (-1/3) (.zpow .x 2)) (rad (1/2) .x)) == some ([.zpow .x 2, .x], [false, false], [3, 2])

/-! ## Item 6: the producer's witnesses in place of the hand-supplied ones -/

/-- The producer's exponents, and whether its input passes the check. -/
def prodChk (e : Expr) : Option (List ℕ × Bool) :=
  (toXYm e).bind fun p => (prodM p).map fun (ex, inp) => (ex, checkSrcM p ex inp)
def runTag (e : Expr) : String := match runC7b e with
  | none => "none"
  | some ⟨_, r⟩ => tag r
#guard prodChk e1 == some ([1, 1], true)
#guard runTag e1 == "integral"
#guard prodChk e0 == some ([1, 0], true)
#guard runTag e0 == "integral 0"
#guard (prodChk e2).map (·.2) == some true
#guard prodChk e3 == some ([0, 1], true)
#guard prodChk e4 == some ([1, 1], true)
#guard prodChk e8 == some ([1, 1], true)
#guard runTag e8 == "integral"
#guard prodChk ec1 == some ([1, 1], true)
#guard runTag ec1 == "integral"
#guard (prodChk ec2).map (·.2) == some true
#guard (prodChk ec3).map (·.2) == some true
-- dependent radicals: the producer's input passes the check and the run refuses
#guard prodChk e5 == some ([1, 1], true)
#guard runTag e5 == "refused"
#guard runTag e7 == "refused"
-- not mergeable: no input (`√x + √(4x)`, `√x + √(x+1)`)
#guard runTag e6 == "none"
#guard runTag (.add (rad (1/2) .x) (rad (1/2) (xp 1))) == "none"

end Risch.C7b.Probe
