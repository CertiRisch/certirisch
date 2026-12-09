import Risch.AlgC.M4.P2.Check
import Risch.K0.G5Compat

/-!
# ADR 0062 P2: honest and negative controls for the check's computable pieces

Over `ℚ`, on the Fermat cubic `F = y³ + x³ − 1` (class P: smooth projective, `F_3(1, Y) = Y³ + 1` squarefree) at
`A = (0, 1)` (`F_y(A) = 3`), at the service prime `p = 5`. Each piece has an honest control (it passes, with the
expected value) and negative controls (perturbed and degenerate witnesses are refused), checklist items 2 and 3.
-/

open Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4.P2 CompPoly

namespace Risch.AlgC.M4.P2.Tests

/-- `F = y³ + x³ − 1`. -/
def C3 : Curve ℚ := ⟨3, [pXK ^ 3 - 1, 0, 0]⟩
/-- `y² = x³ + 1`'s monic-in-`y` cubic is not class P shape: `y³ + x⁴` has a monomial of degree 4 > 3. -/
def C4 : Curve ℚ := ⟨3, [pXK ^ 4, 0, 0]⟩
/-- `F = y³ + xy + x³ − 1`: `F_2(1, Y) = Y ≠ 0`. -/
def C5 : Curve ℚ := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩
/-- `n = 2`: refused by the shape test. -/
def C2 : Curve ℚ := ⟨2, [pXK ^ 2 - 1, 0]⟩

/-! ### I1: the shape -/

#guard shapeK C3
#guard !shapeK C4
#guard !shapeK C2

/-! ### I7: characteristic polynomials on `K[t]/(μ)` -/

-- `μ = t² − 2`: `t ↦ T² − 2`, `1 + t ↦ T² − 2T − 1`, `3 ↦ (T − 3)²`
#guard charPolyK (pXK ^ 2 - pCK 2 : Poly ℚ) pXK == pXK ^ 2 - pCK 2
#guard charPolyK (pXK ^ 2 - pCK 2 : Poly ℚ) (1 + pXK) == pXK ^ 2 - pCK 2 * pXK - 1
#guard charPolyK (pXK ^ 2 - pCK 2 : Poly ℚ) (pCK 3) == (pXK - pCK 3) ^ 2
-- a wrong value is not produced
#guard !(charPolyK (pXK ^ 2 - pCK 2 : Poly ℚ) pXK == pXK ^ 2 + pCK 2)
-- `μ = t³ − t − 1` (irreducible over ℚ): `t² ↦ T³ − 2T² + T − 1`
#guard charPolyK (pXK ^ 3 - pXK - 1 : Poly ℚ) (pXK ^ 2) == pXK ^ 3 - pCK 2 * pXK ^ 2 + pXK - 1

/-! ### H2, H4, H6: the Bézout and smoothness certificates -/

#guard topK C3 == pXK ^ 3 + 1
#guard subTopK C3 == 0
-- H2: `1·(Y³ + 1) + (−Y/3)·3Y² = 1`
#guard bezK (topK C3) (1, -pCK (1 / 3) * pXK)
#guard !bezK (topK C3) (0, 0)
#guard !bezK (topK C3) (1, pCK (1 / 3) * pXK)
-- H4 affine: `−F + (x/3)·F_x + (y/3)·F_y = 1`
#guard affK C3 ([-1], [pCK (1 / 3) * pXK], [0, pCK (1 / 3)])
#guard !affK C3 ([0], [0], [0])
#guard !affK C3 ([-1], [pCK (1 / 3) * pXK], [0, pCK (1 / 2)])
-- H4 at infinity: `1·F_3 + (−Y/3)·F_3′ + 0·F_2 = 1`
#guard infK C3 (1, -pCK (1 / 3) * pXK, 0)
#guard !infK C3 (0, 0, 0)
-- with `F_2 ≠ 0`, the third term counts: `1·F_3 − (Y/3)·F_3′ + 1·F_2 = 1 + Y`
#guard subTopK C5 == pXK
#guard infK C5 (1, -pCK (1 / 3) * pXK, 0)
#guard !infK C5 (1, -pCK (1 / 3) * pXK, 1)
-- H6 at `x_A = 0`: `F(0, Y) = Y³ − 1`, `−1·(Y³ − 1) + (Y/3)·3Y² = 1`
#guard fibK C3 0 == pXK ^ 3 - 1
#guard bezK (fibK C3 0) (-1, pCK (1 / 3) * pXK)
#guard !bezK (fibK C3 0) (1, pCK (1 / 3) * pXK)
-- a repeated fibre: `y³ + x³ − 1` at a point where `F(x, Y)` would need `1 − x³ = 0` with `Y³` alone:
-- at `x = 1`, `F(1, Y) = Y³` is not separable, and no cofactors pass
#guard fibK C3 1 == pXK ^ 3
#guard !bezK (fibK C3 1) (1, 0)

/-! ### A on C, H10 -/

#guard evalK (csC C3) 0 1 == 0
#guard evalK (csD (csC C3)) 0 1 == 3
#guard evalK (csC C3) 0 2 == 7
#guard pUnitK (Risch.K0.G5C.Rp 5) (evalK (csD (csC C3)) 0 1)
-- at `p = 3`, `F_y(A) = 3 ≡ 0`: H10 fails
#guard !pUnitK (Risch.K0.G5C.Rp 3) (evalK (csD (csC C3)) 0 1)

/-! ### I10: the branch and the Taylor matrix -/

-- `Y(s) = (1 − s³)^{1/3} = 1 − s³/3 + …`
#guard branchK 5 (csC C3) 0 1 3 == [1, 0, 0, -1 / 3, 0]
-- `g = 1`, `h = 1`: `1/F_y(x_A + s, Y) = 1/(3Y²) = 1/3 + 2s³/9 + …`
#guard taylorPK C3 0 1 1 == [[1 / 3]]
#guard taylorPK C3 0 1 4 == [[1 / 3, 0, 0, 2 / 9]]
-- H9 at `d = 1`, `p = 5`: `L = [[3]]`
#guard leftInvPK (Risch.K0.G5C.Rp 5) [[3]] (taylorPK C3 0 1 1) 1
#guard !leftInvPK (Risch.K0.G5C.Rp 5) [[2]] (taylorPK C3 0 1 1) 1
#guard !leftInvPK (Risch.K0.G5C.Rp 5) [] (taylorPK C3 0 1 1) 1

/-! ### I8: check (i) -/

-- `u = (T − 1)² + 5T` is `≡ (T − 1)² (mod 5)`; `+ T` is not; `/5` is not integral
#guard checkIK (Risch.K0.G5C.Rp 5) ((pXK - 1) ^ 2 + pCK 5 * pXK) 1 2
#guard !checkIK (Risch.K0.G5C.Rp 5) ((pXK - 1) ^ 2 + pXK) 1 2
#guard !checkIK (Risch.K0.G5C.Rp 5) ((pXK - 1) ^ 2 + pCK (1 / 5) * pXK) 1 2
#guard !checkIK (Risch.K0.G5C.Rp 5) ((pXK - 1) ^ 2) 1 3
-- a non-integral `a`: `u = (T − 1/5)²` is not integral (the integrality test is not implied)
#guard !checkIK (Risch.K0.G5C.Rp 5) ((pXK - pCK (1 / 5)) ^ 2) (1 / 5) 2

/-! ### I7: the norms of a witnessed divisor (the arithmetic only: witnesses are not checked here) -/

/-- A place witness with `μ = t − a`, `α = x_A`, `ys = [y_A]`. -/
def ratW (a xA yA : ℚ) : PlaceWK ℚ Unit :=
  { πIrr := (), μ := pXK - pCK a, μIrr := (), α := pCK xA, e := 1, c := 1, cinv := 1, ys := [pCK yA], M := 1,
    z0 := 0, dinv := 1, unif := [], resgen := [] }

/-- A degree-2 place witness: `μ = t² − 2`, `α = t`, `ys = [1 + t]`. -/
def quadW : PlaceWK ℚ Unit :=
  { πIrr := (), μ := pXK ^ 2 - pCK 2, μIrr := (), α := pXK, e := 1, c := 1, cinv := 1, ys := [1 + pXK], M := 1,
    z0 := 0, dinv := 1, unif := [], resgen := [] }

def sA : WSuppK ℚ Unit := ⟨[⟨pXK, [ratW 0 0 1], []⟩, ⟨pXK ^ 2 - pCK 2, [quadW], []⟩], ⟨pXK, [], []⟩⟩

-- `E = 2·A`: both norms are pure powers, so H8 refuses it
#guard normXK sA ⟨[[2], [0]], []⟩ == pXK ^ 2
#guard normYK sA ⟨[[2], [0]], []⟩ == (pXK - 1) ^ 2
-- `E = A + Q` (`Q` of degree 2): `u_x = T·(T² − 2)`, `u_y = (T − 1)·(T² − 2T − 1)`
#guard normXK sA ⟨[[1], [1]], []⟩ == pXK * (pXK ^ 2 - pCK 2)
#guard normYK sA ⟨[[1], [1]], []⟩ == (pXK - 1) * (pXK ^ 2 - pCK 2 * pXK - 1)
-- the base point: listed, `deg μ = 1`, `e = 1`
#guard basePK sA (0, 0)
#guard !basePK sA (1, 0)
#guard !basePK sA (0, 1)
#guard !basePK sA (2, 0)
#guard !basePK (⟨[⟨pXK, [{ ratW 0 0 1 with e := 2 }], []⟩], ⟨pXK, [], []⟩⟩ : WSuppK ℚ Unit) (0, 0)
-- degree from the witnesses
#guard degEK sA ⟨[[1], [1]], []⟩ == 3

end Risch.AlgC.M4.P2.Tests
