import Risch.AlgC.M4.P6.SupportP
import Risch.GK.M1.FibreDefs

/-!
# ADR 0065 GK group 3 (over a field `K`): M4's fibre over a linear `π` (and at infinity)

Ported from `Risch/AlgC/M4/P6/SupportP.lean` (ADR 0065 §28.49, route R): the linear branch of M4's fibre producer,
with a constant field `K` for `ℚ` and any `F : FactorSystem K` for `factorQ` (the run passes `ClassCBase.fs`); same
bodies otherwise. The fibre at infinity is `fibreQP` on `C.atInf` over `π = t`, as in the ℚ file. The branch over a
`π` of degree `≥ 2` (`fibreNFP`, `placeNFP`, `fibreP`, `supportP`) awaits the lead's decision on factoring over
`K[z]/(π)` (D-K1) and is not ported. The ℚ file is unchanged. Its original description follows.

- **`deg π = 1`** (`π = x − a`): the monic irreducible factors `g` of `F(a, Y)` over `ℚ` with their multiplicities `e`
  (`factorQ`); a linear `g` has `μ = π`, `x(0) = z`, `y(0) = −g₀`, residue generator `x`; any other `g` has `μ = g`,
  `x(0) = a`, `y(0) = z`, residue generator `y` (`fibreQP`);
- **at infinity**: `fibreQP` on `C.atInf` over `π = t` (`F*(0, w) = F_n(1, w)`, separable, so every `e = 1`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open CompPoly Risch Risch.GC
open Risch.AlgC.M4.P6 (placeP)
open Risch.AlgC (IrrCertSystem FactorSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

/-- `F(a, Y)` over `K`, `a ∈ K`. -/
def fibAtQ (C : Curve K) (a : K) : Poly K :=
  ((List.range (C.n + 1)).map fun i => pCK ((Risch.GC.K.coefA C i).eval a) * pXK ^ i).sum

/-- The uniformizer's coordinates: `π(x)` when `e = 1`, else the factor's. -/
def unifP (n e : ℕ) (π : Poly K) (g : List (Poly K)) : List (Poly K) :=
  if e = 1 then π :: List.replicate (n - 1) 0 else g

/-- **The place of a factor `(g, e)` of `F(a, Y)`** over `π = x − a`. -/
def placeQP (S : IrrCertSystem K W) (C : Curve K) (π : Poly K) (N : ℕ) (ge : Poly K × ℕ) :
    Risch.GC.K.PlaceWK K W :=
  if ge.1.natDegree ≤ 1 then
    placeP S C π π pXK (pCK (-ge.1.coeff 0)) ge.2 N (unifP C.n ge.2 π (Risch.GK.M1.coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 0 then pXK else 0)
  else
    placeP S C π ge.1 (pCK (-π.coeff 0)) pXK ge.2 N (unifP C.n ge.2 π (Risch.GK.M1.coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 1 then 1 else 0)

/-- **The fibre over `π = x − a`** (and, on `C.atInf` with `π = t`, the fibre at infinity): `F`'s factors of
`F(a, Y)`. -/
def fibreQP (F : FactorSystem K) (S : IrrCertSystem K W) (C : Curve K) (π : Poly K) (N : ℕ) :
    Risch.GC.K.FibreWK K W :=
  let gs := F.factor (fibAtQ C (-π.coeff 0))
  ⟨π, gs.map (placeQP S C π N), Risch.GK.M1.sepsOf (gs.map fun ge => Risch.GK.M1.coordsQ C.n ge.1)⟩

end Risch.GK.M4.P6
