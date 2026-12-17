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

end C6a2Probes
