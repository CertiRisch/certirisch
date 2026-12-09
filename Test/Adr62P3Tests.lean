import Risch.AlgC.M4.P3.HermP

/-!
# ADR 0062 P3: honest and negative controls for `derivP` and `hermP`

On the Fermat cubic `y³ + x³ − 1`, the non-vacuity cubic `y³ = x³ − 19x²/3 − 19x/3 + 1`, and `y³ + xy + x³ − 1`
(`F_2 ≠ 0`): `derivP` passes `checkDeriv` (P3-S1's claim), and `hermP` passes `checkHerm` (P3-S2's claim) on
integrands with poles of order 2–3 at unramified points (`x = 0`) and at ramified ones (`x = 1` on the Fermat cubic,
where `F_y = 0`). Negative controls: perturbed matrices, `h`, `r` and Bézout pairs are refused.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC.M4.P3

namespace Risch.AlgC.M4.P3.Tests

def C3 : Curve := ⟨3, [pXK ^ 3 - 1, 0, 0]⟩
def C0 : Curve := ⟨3, [ofList [-1, 19 / 3, 19 / 3, -1], 0, 0]⟩
def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩

/-! ### `derivP` -/

-- Fermat: `y′ = −x²y/(1 − x³)`, `E = 27(x³ − 1)`, `M = diag(0, 27x², 54x²)`
#guard (derivP C3).E == pC 27 * pXK ^ 3 - pC 27
#guard checkDeriv C3 (powB 3) (derivP C3)
#guard checkDeriv C0 (powB 3) (derivP C0)
#guard checkDeriv C5 (powB 3) (derivP C5)
-- negative: a perturbed matrix, a zero `E`
#guard !checkDeriv C3 (powB 3) ⟨(derivP C3).E, [[0, 0, 0], [0, pC 27 * pXK ^ 2 + 1, 0], [0, 0, pC 54 * pXK ^ 2]]⟩
#guard !checkDeriv C3 (powB 3) ⟨0, (derivP C3).M⟩

/-! ### `hermP` -/

def g1 : BElt := ⟨[0, 1, 0], pXK ^ 2⟩
def g2 : BElt := ⟨[1, 0, 1], pXK ^ 3⟩
def g3 : BElt := ⟨[0, 0, 1], (pXK - 1) ^ 2⟩
def g4 : BElt := ⟨[0, pXK, 0], (pXK ^ 3 - 1) ^ 2⟩
def g5 : BElt := ⟨[pXK, 1, 0], 1⟩

#guard checkHerm C3 (powB 3) (derivP C3) g1 (hermP C3 g1)
#guard checkHerm C3 (powB 3) (derivP C3) g2 (hermP C3 g2)
#guard checkHerm C3 (powB 3) (derivP C3) g3 (hermP C3 g3)
#guard checkHerm C3 (powB 3) (derivP C3) g4 (hermP C3 g4)
#guard checkHerm C3 (powB 3) (derivP C3) g5 (hermP C3 g5)
#guard checkHerm C0 (powB 3) (derivP C0) g1 (hermP C0 g1)
#guard checkHerm C0 (powB 3) (derivP C0) g4 (hermP C0 g4)
#guard checkHerm C5 (powB 3) (derivP C5) g2 (hermP C5 g2)
#guard checkHerm C5 (powB 3) (derivP C5) g3 (hermP C5 g3)
-- `∫ y/x² = −y/x + ∫ xy/(x³ − 1)` on the Fermat cubic: `h = −y/x`, `r = xy/(x³ − 1)`
#guard (hermP C3 g1).r.d == pXK ^ 4 - pXK
-- negative: perturbed `h`, `r`, Bézout pair
#guard !checkHerm C3 (powB 3) (derivP C3) g1 { hermP C3 g1 with h := ⟨[0, 1, 0], pXK⟩ }
#guard !checkHerm C3 (powB 3) (derivP C3) g1 { hermP C3 g1 with r := ⟨[0, pXK, 0], pXK ^ 4 - pXK⟩ }
#guard !checkHerm C3 (powB 3) (derivP C3) g1 { hermP C3 g1 with s := 0, t := 0 }
-- a non-squarefree remainder denominator is refused (no Bézout pair exists)
#guard !checkHerm C3 (powB 3) (derivP C3) g1 ⟨⟨[], 1⟩, g1, 1, 0⟩

end Risch.AlgC.M4.P3.Tests
