import Risch.AlgC.M2.RB.RemDefs
import Risch.GK.GCInt.Defs
import Risch.GK.Run.PowerSums

/-!
# ADR 0065 GK group 4 (over a field `K`): M2-D18's helpers (`ZQ`, `zqOf`, `trQ`, `zMat`, `zInv`, `bReduce`)

Ported from `Risch/AlgC/M2/RB/RemDefs.lean` (ADR 0065 §28.49, route R): the definitions class C's run uses —
`ZQ`, `pCHom`, `zLift`, `zqOf`, `dxZ`, `yConst`, `trQ`, `zMat`, `zInv`, `bZero`, `bReduce` — with a constant field
`K` for `ℚ`; same bodies (`trQ` reads the generic power sums `Risch.GK.Run.powerSumsC`). M2's own `remBlocks`
(on `superM1` curves) is not in the run's closure and is not ported. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M2

open Risch Risch.GC Risch.GK.GCInt CompPoly

variable {K : Type} [Field K] [DecidableEq K]

variable (K) in
/-- Polynomials in `z` with coefficients in `K[x]`. -/
abbrev ZQ := CPolynomial (Poly K)

/-- `K → K[x]`, the constants, as a ring map. -/
def pCHom : K →+* Poly K where
  toFun := pCK
  map_one' := CPolynomial.toPoly_injective (by simp [pCK, CPolynomial.C_toPoly, CPolynomial.toPoly_one])
  map_mul' a b := CPolynomial.toPoly_injective (by simp [pCK, CPolynomial.C_toPoly, CPolynomial.toPoly_mul])
  map_zero' := CPolynomial.toPoly_injective (by simp [pCK, CPolynomial.C_toPoly, CPolynomial.toPoly_zero])
  map_add' a b := CPolynomial.toPoly_injective (by simp [pCK, CPolynomial.C_toPoly, CPolynomial.toPoly_add])

/-- `c ∈ K[z]` as an element of `K[x][z]` (constant in `x`). -/
def zLift (c : Poly K) : ZQ K := CPolynomial.mapRingHom pCHom c

/-- A polynomial in `x` with `K[z]`-coefficients (an `AElt` row, index the power of `x`) in `K[x][z]`. -/
def zqOf (a : List (Poly K)) : ZQ K :=
  ((List.range a.length).map fun j => zLift (a.getD j 0) * CPolynomial.C ((CPolynomial.X : Poly K) ^ j)).sum

/-- The `x`-derivative, coefficientwise in `z`. -/
def dxZ (a : ZQ K) : ZQ K :=
  ((List.range (a.natDegree + 1)).map fun i =>
    CPolynomial.C (CPolynomial.derivative (a.coeff i)) * CPolynomial.X ^ i).sum

/-- A denominator (`y⁰` only) as coordinates. -/
def yConst (n : ℕ) (D : ZQ K) : Fin n → ZQ K := fun r => if r.1 = 0 then D else 0

/-- The trace over `K[z]/(μ)` of `a`, coefficientwise in `x`: `Σ_{i<d} pᵢ·(a mod μ)ᵢ`. -/
def trQ (μ : Poly K) (a : ZQ K) : Poly K :=
  let r := a.modByMonic (zLift μ)
  let ps := Risch.GK.Run.powerSumsC μ
  ((List.range μ.natDegree).map fun i => pCK (ps.getD i 0) * r.coeff i).sum

/-- The `z`-norm matrix: multiplication by `N` on `K[x][z]/(μ)`, basis `1, …, z^{d−1}`. -/
def zMat (μ : Poly K) (N : ZQ K) : Matrix (Fin μ.natDegree) (Fin μ.natDegree) (Poly K) :=
  fun i j => ((CPolynomial.X ^ (j : ℕ) * N).modByMonic (zLift μ)).coeff i

/-- `S` with `S·N ≡ det (zMat μ N) (mod μ)`: the first column of the adjugate. -/
def zInv (μ : Poly K) (N : ZQ K) (hd : 0 < μ.natDegree) : ZQ K :=
  ∑ i : Fin μ.natDegree, CPolynomial.C ((zMat μ N).adjugate i ⟨0, hd⟩) * CPolynomial.X ^ (i : ℕ)

/-- The zero element of `powB` (coordinates `0`, denominator `1`). -/
def bZero (n : ℕ) : BElt K := ⟨(List.range n).map fun _ => 0, 1⟩

/-- **The remainder's common factor cancelled** (T11 at B4, fix 3): `g` the normalized gcd of the
denominator and the coordinates; when `g` is monic, nonconstant and divides each of them (checked by
`modByMonic`), every one is divided by it; otherwise `e` unchanged. -/
def bReduce (e : BElt K) : BElt K :=
  let g := e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d
  if 0 < g.natDegree && g.monic && (e.d.modByMonic g == 0) && e.c.all (fun c => c.modByMonic g == 0) then
    ⟨e.c.map (·.divByMonic g), e.d.divByMonic g⟩
  else e

end Risch.GK.M2
