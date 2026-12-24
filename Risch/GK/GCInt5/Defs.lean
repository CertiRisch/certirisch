import Risch.GK.GCInt.Defs
import Risch.GC.Generic

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0035 GI5-D1, the residue readings

Ported from `Risch/GCInt5/Defs.lean` (ADR 0065 §28.49, route R): only the definitions class C's old ℚ run `integrateMCc` (removed in ADR 0065 §28.59)
and its completeness proof use — `resFinAt`, `cPowNeg`, `resInfAt` (GI5-D1) and `bsub` (GI5-D2) — with a constant
field `K` for `ℚ`, the place witnesses `PlaceWK K W` and the generic `PlaceWK.elemSeries`, `infCoords` and `powBK`.
Same bodies. The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

open Polynomial CompPoly

namespace Risch.GK.GCInt

open Risch.GC.K
open Risch.GC hiding infCoords

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-! ## GI5-D1: residues read at listed places -/

/-- **GI5-D1.** The residue of `r dx` at a listed **finite** place (`x = α + c·tᵉ`), read from the
quotient series `q`. With `φ(r) = num/den`, `o = ord_t den` and `den = tᵒ·D̃` (`D̃(0) ≠ 0`), the
residue is `e·c·[t^{o−e}](num/D̃)`; `q` is checked by `q·D̃ ≡ num` below `o − e + 1 ≤ |ys|`.
`some 0` when `o < e` (no pole of `r dx`); `none` if a check fails. -/
def resFinAt (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : PlaceWK K W) (q : List (Poly K)) : Option (Poly K) :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let Kz : ℤ := (o : ℤ) - w.e
  let dsh := den.drop o
  if !(decide (o < T)) then none
  else if Kz < 0 then some 0
  else if decide (Kz < N) && (List.range (Kz.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q dsh) j - lget num j) == 0)
    then some (nred w.μ (pCK (w.e : K) * w.c * lget q Kz.toNat))
    else none

/-- `c^{-1-S}` in `K(θ)`, from `c` and its checked inverse `cinv`. -/
def cPowNeg (w : PlaceWK K W) (S : ℤ) : Poly K :=
  if 0 ≤ -1 - S then w.c ^ (-1 - S).toNat else w.cinv ^ (1 + S).toNat

/-- **GI5-D1.** The residue of `r dx` at a listed place **over `∞`** (`t = 1/x = c·sᵉ`), read
from `q` as in ADR 0032's `checkResInfAt`, with its value: `−e·c⁻¹·c^{−S}·[s^{e+eS}](A/Q̃)`. -/
def resInfAt (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : PlaceWK K W) (q : List (Poly K)) :
    Option (Poly K) :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powBK C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let Kz : ℤ := w.e + w.e * S
  if Kz < 0 then some 0
  else if decide (Kz < N) && (List.range (Kz.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q den) j - lget num j) == 0)
    then some (nred w.μ (pCK (-(w.e : K)) * cPowNeg w S * lget q Kz.toNat))
    else none

/-! ## GI5-D2 -/

/-- `g − a·e` in the basis (cross-multiplied denominators). -/
def bsub (n : ℕ) (g e : BElt K) (a : K) : BElt K :=
  ⟨(List.range n).map fun k => lget g.c k * e.d - pCK a * lget e.c k * g.d, g.d * e.d⟩

end Risch.GK.GCInt
