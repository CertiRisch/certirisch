import Risch.GC.C6a.TaylorEq
import Risch.GC.R2Decide

/-!
# ADR 0065 C6a-2: probes (checklist items 2–3; signed off with the draft, probes v2 `8db5be61…`, §26.9)

`Ce : y² = x³ + 1` over ℚ (genus 1), at `A = (2, 3)`: probes 6–10 of the signed-off `Probes.lean`.
- (6) the witness `y_A` is checked: `3` passes; `−3` (also on the curve at `x = 2`) and `1` fail.
- (7) `genericA` passes at `(2, 3)` and fails at `(−1, 0)` (`F_y = 2y = 0`), a point that passes `checkPtAK`.
- (8) `d = 0`: every row is empty; one row (genus 1).
- (9) the branch: `F(2 + s, Y) ≡ 0` to 5 terms.
- (10) the value `[[1/6, −1/9]]`, computed by hand.

`withCe` is `false` unless `absIrrDecide` accepts `Ce`, so no guard (negated checks included) passes vacuously.
-/

namespace C6a2Probes

open CompPoly Polynomial Risch Risch.GC Risch.GC.K Risch.GC.C5b.OverK Risch.GC.R2 Risch.GC.C6a
open Risch.AlgC.M4.P2 (csC xsK branchK sBivK)

def Ce : Curve ℚ := ⟨2, [-(CPolynomial.X ^ 3 + 1), 0]⟩
def withCe (f : OrderBasis ℚ → MaxCert ℚ → List ℤ → Bool) : Bool := match absIrrDecide Ce with
  | .accept B mc _ _ δ => f B mc δ
  | _ => false
#guard withCe fun _ mc _ => checkPtAK Ce.n mc 2 [1, 3]
-- (6) `y_A` checked: `3` passes, `−3` (also on the curve at `x = 2`) is caught by `d₁·a₁ = Σ n₁ᵣ y_Aʳ`.
#guard withCe fun B _ _ => checkYA Ce B 2 [1, 3] 3
#guard withCe fun B _ _ => !checkYA Ce B 2 [1, 3] (-3)
#guard withCe fun B _ _ => !checkYA Ce B 2 [1, 3] 1
-- (7) genericity: passes at `(2, 3)`; fails at `(−1, 0)` (`F_y = 2y = 0`), a point that passes `checkPtAK`.
#guard withCe fun B mc _ => genericA Ce B mc 2 3
#guard withCe fun _ mc _ => checkPtAK Ce.n mc (-1) [1, 0]
#guard withCe fun B mc _ => !genericA Ce B mc (-1) 0
-- (8) `d = 0`: every row is empty; one row (genus 1).
#guard withCe fun B mc δ => (taylorCKc Ce B mc 2 3 δ 0).all (·.isEmpty)
#guard withCe fun B mc δ => (taylorCKc Ce B mc 2 3 δ 0).length == 1
-- (9) the branch: `F(2 + s, Y) ≡ 0` to 5 terms.
#guard sBivK 5 (csC Ce) (xsK 2) (branchK 5 (csC Ce) 2 3 6) == [0, 0, 0, 0, 0]
-- (10) the value: `ι_A(w₁*) = 1/(2y)` (`dx/y`'s coefficient, up to the basis' scaling): `1/6` at `A`, and its
-- `s`-coefficient `d/ds (1/(2Y)) = −Y′/(2Y²)` with `Y′ = 3x²/(2y) = 2`: `−1/9`.
#guard withCe fun B mc δ => taylorCKc Ce B mc 2 3 δ 2 == [[1/6, -1/9]]

/-! ## (A78) Retroactive item 8 (ADR 0065 §28.27): guards that reach each conjunct of `checkYA` and `genericA` and the
non-diagonal and non-unit parts of `taylorCKc` (rule 9b: each forgery fails exactly one conjunct) -/

-- `checkYA` without `F(x_A, y_A) = 0`: `y_A = 4` at `x = 2` with `a = [1, 4]` meets the basis relations but is off
-- the curve (`16 ≠ 9`).
#guard withCe fun B _ _ => !checkYA Ce B 2 [1, 4] 4
-- `genericA` off the curve, one conjunct failing: at `(2, 0)` only `F_y = 0` (`D(2) ≠ 0`, `d = 1`); at `(−1, 1)` only
-- `D(−1) = 0` (`F_y = 2`).
#guard withCe fun B mc _ => !genericA Ce B mc 2 0
#guard withCe fun _ mc _ => (discBK Ce.n mc).eval 2 != 0
#guard withCe fun B mc _ => !genericA Ce B mc (-1) 1
#guard withCe fun _ mc _ => (discBK Ce.n mc).eval (-1) == 0

/-- The node `y² = x²(x³ + 1)`: C1's basis is `{1, y/x}` (a denominator `x`), genus 1. -/
def Cn : Curve ℚ := ⟨2, [-(CPolynomial.X ^ 2 * (CPolynomial.X ^ 3 + 1)), 0]⟩
def withCn (f : OrderBasis ℚ → MaxCert ℚ → List ℤ → Bool) : Bool := match absIrrDecide Cn with
  | .accept B mc _ _ δ => f B mc δ
  | _ => false
#guard withCn fun B _ _ => B.den == [1, CPolynomial.X]
-- `checkYA` reads the denominator: at `A = (2, 6)`, `w₁ = y/x = 3`; `a = [1, 6]` (no division by `d₁(2) = 2`) fails.
#guard withCn fun B _ _ => checkYA Cn B 2 [1, 3] 6
#guard withCn fun B _ _ => !checkYA Cn B 2 [1, 6] 6
-- `genericA` at `(0, 1)` (off the curve): `F_y = 2`, `D(0) = 4 ≠ 0`, only `d₁(0) = 0`; it passes at `(2, 6)`.
#guard withCn fun B mc _ => !genericA Cn B mc 0 1
#guard withCn fun _ mc _ => (discBK Cn.n mc).eval 0 != 0
#guard withCn fun B mc _ => genericA Cn B mc 2 6
-- the value with a basis denominator: `w₁* = w₁/(2(x³ + 1)) = x/(2y)`; at `(2, 6)` it is `1/6`, and its derivative
-- `1/(2y) − x·y′/(2y²)` with `y′ = √(x³+1) + 3x³/(2√(x³+1)) = 7` is `1/12 − 7/36 = −1/9` (by hand).
#guard withCn fun B mc δ => taylorCKc Cn B mc 2 6 δ 2 == [[1/6, -1/9]]

/-- `y² + xy = x⁵ + 1` (genus 2): the trace matrix `[[2, −x], [−x, x² + 2(x⁵ + 1)]]` is not diagonal. -/
def Ch : Curve ℚ := ⟨2, [-(CPolynomial.X ^ 5 + 1), CPolynomial.X]⟩
def withCh (f : OrderBasis ℚ → MaxCert ℚ → List ℤ → Bool) : Bool := match absIrrDecide Ch with
  | .accept B mc _ _ δ => f B mc δ
  | _ => false
#guard withCh fun _ mc _ => ((trMK mc 2).getD 0 []).getD 1 0 == -CPolynomial.X
#guard withCh fun B mc _ => genericA Ch B mc 0 1 && checkYA Ch B 0 [1, 1] 1
-- by hand: `w₁* = (x + 2y)/D = 1/F_y` (`D = (2y + x)²`); at `A = (0, 1)`, `Y = 1 − s/2 + s²/8 + …`, so
-- `F_y = 2Y + s = 2 + s²/4 + …` and `1/F_y = 1/2 + 0·s + …`; the rows `x^a·w₁*`, `a = 0, 1`: `[1/2, 0]`, `[0, 1/2]`
-- (the adjugate's off-diagonal sign and the factor `x^a` both matter here).
#guard withCh fun B mc δ => taylorCKc Ch B mc 0 1 δ 2 == [[1/2, 0], [0, 1/2]]

end C6a2Probes
