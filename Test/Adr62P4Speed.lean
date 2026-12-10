import Risch.AlgC.M4.P5.Run

/-!
# ADR 0062 §2.26.2 (signed off 2026-12-10): `detGE` and the `csimp` lemma `rFinAt = rFinAtQ`

- `detGE`'s own guards are in `Test/Adr62DetGE.lean` (importing nothing downstream of it, for the mutation harness).
- `resGE` against `resL`'s outer resultant on a small pair.
- **The end-to-end path test** the performance item lacked (§2.25.6): `∫ y′` on `y³ + xy + x³ − 1`
  (`E = 27x⁶ − 50x³ + 27`, outer Sylvester size 24). Before the `csimp`, one value of `rFinAt` took more than 900 s;
  with it the whole file takes about 12 s. **Negative control:** `1/x` on the same curve is not residue-free.
- A run-time comparison of `rFinAt` with `rFinAtQ` would be vacuous (the compiler replaces one by the other), so
  `detGE` is compared with Laplace directly in `Test/Adr62DetGE.lean`.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4
  Risch.AlgC.M4.P5

namespace Risch.AlgC.M4.P4.SpeedTests

/-! ### `resGE` against `resL`'s outer resultant -/

-- `Res(x² − 1, x − 2) = 3` at the natural sizes `(2, 1)`
def pA : PQ := pXK ^ 2 - 1
def pB : PQ := pXK - 2
#guard resGE pA.coeff pB.coeff 2 1 == 3
#guard resGE pA.coeff pB.coeff 2 1 == (resL (coeffL pA) (coeffL pB) 2 1).coeff 0

/-! ### End to end on `y³ + xy + x³ − 1` -/

def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩
-- `y′ = (−6x(x³ + 1) + x²(27x³ − 25)·y − 9(x³ + 1)·y²)/E` (sympy, `Test/Adr62P5Tests.lean`'s `colP` guard)
def iY5 : AlgInput :=
  ⟨C5, [-6 * pXK - 6 * pXK ^ 4, 27 * pXK ^ 5 - 25 * pXK ^ 2, -9 - 9 * pXK ^ 3], 27 * pXK ^ 6 - 50 * pXK ^ 3 + 27⟩
#guard (hermP iY5.C (gP iY5)).r.d.natDegree == 6
#guard resFinP iY5 == pXK ^ 18
#guard resZeroP iY5
#guard match integrateM40 iY5 with
  | .integral a => a.blocks.isEmpty
  | _ => false
-- negative control: `1/x` has nonzero residues
def iInv5 : AlgInput := ⟨C5, [1], pXK⟩
#guard !resZeroP iInv5

end Risch.AlgC.M4.P4.SpeedTests
