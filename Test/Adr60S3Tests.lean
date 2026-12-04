import Risch.AlgC.M3.ResRational3
import Risch.AlgC.M3.ResDivSpec3
import Risch.AlgC.F2.Deliver

/-!
# ADR 0060 stage S3: guards on `R∞` (M3-D6–D6c), `resZero3` (M3-D7), `resRational3` (M3-D7b)

Appendix B's guards verbatim (values confirmed numerically, `~/scratch/adr60/num/nv2.gp`): `Z² − 1`
(`∫ x dx/√(x⁴+1)`), `Z² − 1/8` (a place of degree 2), `Z² − 4` (`e = 2`), `Z² − 1` (the exponent `m/g`),
`Z³ + 1` (`g = 3`, the sign), and the controls (`e ∤ i`: none at `∞`; `superM1`: `Z`). The residue-free
test with the places at infinity rejects `inpX` where milestone 1's accepts it; the rational test
rejects `inpR` where milestone 1's accepts it. Added at S3: `charpolyU` on `ℚ[u]/(uᵍ − c)` directly
(an honest control and a perturbed list), and `infCoef`'s degenerate inputs (`num = 0`, `jz < 0`).
-/

namespace Risch.AlgC.M3.T60S3

open Risch.AlgC.F2 CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.AlgC.M3

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

def inpX : AlgInput := ⟨sup 2 (q [1, 0, 0, 0, 1]), [0, q [0, 1]], q [1, 0, 0, 0, 1]⟩
def inpR : AlgInput := ⟨sup 2 (q [1, 0, 0, 0, 2]), [0, q [0, 1]], q [1]⟩

/-! ## M3-D6c `rInf` (Appendix B) -/
#guard rInf (upper (red inpX)) == q [-1, 0, 1]                              -- Z² − 1
#guard rInf (upper (red inpR)) == q [-1/8, 0, 1]                            -- x·y on y² = 2x⁴+1: ±1/(2√2)
#guard rInf (upper (red ⟨sup 4 (q [1, 0, 1]), [0, 0, q [1], 0], q [1, 0, 1]⟩)) == q [-4, 0, 1]   -- e = 2: ±2
#guard rInf (upper (red ⟨sup 4 (q [1, 0, 1]), [0, q [1], 0, q [1]], q [1, 0, 1]⟩)) == q [0, 0, 1]  -- e ∤ i: none
#guard rInf (upper (red ⟨sup 2 (q [1, 0, 0, 1]), [0, q [0, 1]], q [1, 0, 0, 1]⟩)) == q [0, 1]     -- superM1: Z
#guard rInf (upper (red ⟨sup 4 (q [1, 1, 1]), [0, 0, q [0, 1], 0], q [3, 0, 1]⟩)) == q [-1, 0, 1] -- the exponent m/g
#guard rInf (upper (red ⟨sup 3 (q [2, 0, 0, 1]), [0, q [1], 0], q [1, 0, 1]⟩)) == q [1, 0, 0, 1]  -- g = 3: Z³ + 1

/-! ## M3-D7, M3-D7b -/
#guard resZero inpX                     -- milestone 1's test reads it as residue-free …
#guard !resZero3 inpX                   -- … the places at infinity do not
#guard resRational inpR
#guard !resRational3 inpR               -- residues ±1/(2√2) at ∞
#guard resRational3 inpX                -- residues ±1: rational (honest control)
#guard resZero3 ⟨sup 2 (q [1, 0, 0, 0, 1]), [0, q [1]], q [1]⟩       -- y on y² = x⁴ + 1: no residue (control)

/-! ## Added at S3 -/
-- `charpolyU` on `ℚ[u]/(u² − 2)`: β = u has charpoly Z² − 2; β = 1 + u has Z² − 2Z − 1
#guard charpolyU 2 2 [0, 1] == q [-2, 0, 1]
#guard charpolyU 2 2 [1, 1] == q [-1, -2, 1]
#guard charpolyU 2 2 [1, 1] != q [-2, 0, 1]                       -- perturbed list: not the same polynomial
-- g = 3, β = u on ℚ[u]/(u³ − 5): Z³ − 5
#guard charpolyU 3 5 [0, 1, 0] == q [-5, 0, 0, 1]
-- `infCoef`'s degenerate inputs: `num = 0`, and `jz < 0` (deg den large)
#guard infCoef 2 (q [1, 0, 0, 0, 1]) 0 (q [1]) 1 == 0
#guard infCoef 2 (q [1, 0, 0, 0, 1]) (q [1]) (q [0, 0, 0, 0, 0, 0, 1]) 1 == 0

/-! ## M3-D14 `resDivOf3` (S3, second half): the residue divisor with the places at infinity -/
def inpH : AlgInput := ⟨sup 2 (q [1, 0, 0, 0, 1]), [0, q [0, 1/2]], q [1, 0, 0, 0, 1]⟩
def inpF : AlgInput := ⟨sup 2 (q [1, 0, 0, 0, 1]), [0, q [1]], q [0, 1]⟩
-- `x dx/√(x⁴+1)`: residues ∓1 at the places of `Y ∓ 1` over `∞`, none finite
#guard (resDivOf3 factorSystemNF inpX).2.2.inf == [-1, 1]
#guard (resDivOf3 factorSystemNF inpX).1 == 1
#guard checkSuppP3 inpX.C (resDivOf3 factorSystemNF inpX).2.1
#guard degW (resDivOf3 factorSystemNF inpX).2.1 (resDivOf3 factorSystemNF inpX).2.2 == 0
-- negative control: milestone 1's producer lists one place at `∞` with multiplicity 0
#guard (resDivOf factorSystemNF inpX).2.2.inf == [0]
-- the common denominator reads the residues at infinity (±1/2): `m = 2`
#guard (resDivOf3 factorSystemNF inpH).1 == 2
#guard (resDivOf3 factorSystemNF inpH).2.2.inf == [-1, 1]
#guard degW (resDivOf3 factorSystemNF inpH).2.1 (resDivOf3 factorSystemNF inpH).2.2 == 0
-- `y/x`: finite residues ±1 over `x = 0`, none at `∞` (control)
#guard (resDivOf3 factorSystemNF inpF).2.2.fin == [[1, -1], [0]]
#guard (resDivOf3 factorSystemNF inpF).2.2.inf == [0, 0]
-- off `S₁` (`inpR`, residues ±1/(2√2)): the reading is not a residue (`resRational3` rejects it)
#guard (resDivOf3 factorSystemNF inpR).2.2.inf == [0]

end Risch.AlgC.M3.T60S3
