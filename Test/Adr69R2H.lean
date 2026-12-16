import Risch.Analytic.RiobooProduceH

/-!
# ADR 0069 stage R2-H: tests (honest inputs, controls, the six forgeries of §23.5)

Honest inputs accepted (the untrusted producer's certificates, checked):
* `1/(x² − 1)` on `(1, ∞)` and on `(−∞, −1)` (a pole at each rational endpoint: `m = 1`);
* `1/((x − 1)(x² + 1))` on `(1, ∞)` (a root sum, roots in `ℚ(i)`, with the half-line).

Controls: `1/(x² − 1)` on `(0, ∞)` (contains the pole `1`) and `1/(x² − 2)` (real roots outside `ℚ`, R2-K's) are
refused.

The six forgeries (§23.5, R2-H's rows), each near an honest witness and refused by the named check:
F1 an endpoint at a pole with `m = 0`; F2 `c = 0` in `σ₀` (and F2′, a negative weight in `σ₀`, found by the mutation
run) (a witness whose identity holds for `(x − 2)²`, which
vanishes inside `(1, ∞)`); F3 a negative weight in `σ₁` (identity holds for `s² − s + 1/8`, negative inside); F4 the
side flipped; F5 `logArg` by a witness for `−p`; F6 the endpoint itself (`J` open).
-/

open Risch Risch.Build Risch.Analytic Risch.Analytic.A6r Risch.Interval

namespace Risch.Analytic.A6r.TestsR2H

abbrev Q := Poly ℚ
def X' : Q := CompPoly.CPolynomial.X
def c' (q : ℚ) : Q := CompPoly.CPolynomial.C q

def prodQH (e : Expr) (b : ℚ) (up : Bool) : Option RiobooCertQH :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkedQH e c b up
  | _ => none

def chkQH (e : Expr) (cert : RiobooCertQH) : Bool :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkRiobooQH e c cert
  | _ => false

/-! ## Honest inputs -/

def e2 : Expr := .inv (.add (.zpow .x 2) (.rat (-1)))
def e3 : Expr := .inv (.mul (.add .x (.rat (-1))) (.add (.zpow .x 2) (.rat 1)))
def eNeg2 : Expr := .inv (.add (.zpow .x 2) (.rat (-2)))

#guard (prodQH e2 1 true).isSome
#guard (prodQH e2 (-1) false).isSome
#guard (prodQH e3 1 true).isSome

-- the producer's certificate passes the checker again (`checkedQH` already checked it)
#guard match prodQH e2 1 true with | some cert => chkQH e2 cert | none => false

/-! ## Controls -/

-- `(0, ∞)` contains the pole `1`: no witness exists (the producer finds none, and nothing is accepted)
#guard (prodQH e2 0 true).isNone
-- real roots outside `ℚ` (R2-K's case)
#guard (prodQH eNeg2 2 true).isNone

/-! ## The six forgeries (§23.5) -/

/-- The honest witness for `x − 1` on `(1, ∞)`: `x − 1 = s¹·(1)`. -/
def wLin : PosWH := ⟨1, ⟨1, []⟩, []⟩
#guard checkPosH (X' - c' 1) 1 true wLin

-- F1: the endpoint is a pole and `m = 0` is claimed: `p(1) = 0` but `σ₀(0) = c > 0`
#guard !checkPosH (X' - c' 1) 1 true ⟨0, ⟨1, []⟩, [(1, 1)]⟩
#guard !checkPosH (X' - c' 1) 1 true { wLin with m := 0 }

-- F2: `(x − 2)² = (s − 1)²` on `(1, ∞)` (zero at `x = 2`): the identity holds with `c = 0`, `σ₀ = 1·(s − 1)²`
def wF2 : PosWH := ⟨0, ⟨0, [(1, X' - c' 1)]⟩, []⟩
#guard decide (shiftP ((X' - c' 2) * (X' - c' 2)) 1 true =
  X' ^ wF2.m * (c' wF2.w0.c + wsos wF2.w0.sq + X' * wsos wF2.w1))
#guard !checkPosH ((X' - c' 2) * (X' - c' 2)) 1 true wF2

-- F2′: a negative weight in `σ₀`: `1 − (x − 1)² = 1 + (−1)·s²` on `(1, ∞)` (negative for `x > 2`); the identity holds
def pF2' : Q := c' 1 - (X' - c' 1) * (X' - c' 1)
def wF2' : PosWH := ⟨0, ⟨1, [(-1, X')]⟩, []⟩
#guard decide (shiftP pF2' 1 true = X' ^ wF2'.m * (c' wF2'.w0.c + wsos wF2'.w0.sq + X' * wsos wF2'.w1))
#guard !checkPosH pF2' 1 true wF2'

-- F3: `s² − s + 1/8` (negative near `s = 1/2`): `σ₀ = 1/8 + s²`, `σ₁ = −1`; the identity holds
def pF3 : Q := (X' - c' 1) * (X' - c' 1) - (X' - c' 1) + c' (1/8)
def wF3 : PosWH := ⟨0, ⟨1/8, [(1, X')]⟩, [(-1, 1)]⟩
#guard decide (shiftP pF3 1 true = X' ^ wF3.m * (c' wF3.w0.c + wsos wF3.w0.sq + X' * wsos wF3.w1))
#guard !checkPosH pF3 1 true wF3

-- F4: the side flipped: `wLin` claimed on `(−∞, 1)`, where `x − 1 < 0`
#guard !checkPosH (X' - c' 1) 1 false wLin

-- F5: `logArg (−(x + 1))` on `(1, ∞)` by a witness for `x + 1` (`neg`): refused (`logArg` takes `p` itself)
def wPlus : PosWH := ⟨0, ⟨2, []⟩, [(1, 1)]⟩
#guard checkPosH (X' + c' 1) 1 true wPlus
#guard checkNzH (-(X' + c' 1)) 1 true ⟨true, wPlus⟩
#guard !checkCondH (.logArg (.neg (.add .x (.rat 1)))) 1 true ⟨true, wPlus⟩

-- F6: the endpoint is not in `J` (an open half-line), so a pole there is never claimed
theorem endpoint_not_mem : ((1 : ℚ) : ℝ) ∉ halfLine 1 true := by simp [halfLine]

/-- The soundness lemma on the honest witness: `x − 1 > 0` on `(1, ∞)`. -/
theorem lin_pos (t : ℝ) (ht : 1 < t) : 0 < evalR (X' - c' 1) t :=
  checkPosH_sound (b := 1) (up := true) (w := wLin) (by decide +kernel) (by simpa [halfLine] using ht)

end Risch.Analytic.A6r.TestsR2H
