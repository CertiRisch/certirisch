import Risch.NumField.Complete
import Risch.GC.ChainProd
import Risch.GC.Div.Defs

/-!
# ADR 0033, N3: the place check with `checkIrrZ` (ADR 0025 Amendment 2)

* **The path test** (G1 → G2 → G3) on `x⁴ + y⁴ = 1`, ADR 0029's T8 curve: `checkMax`; the fibre at
  infinity (one place, residue field `ℚ(ζ₈)`, certified by a `ZCert` in `μZ`); `checkL` certifies
  `L(P∞)` with `ℓ = 3 = g`. Refused without the `ZCert`, and with the dimension inflated. Data:
  `py/quart29.py` (ADR 0033's scratch producer: ADR 0029's producer plus the `ZCert`).
* **Reach:** `x⁴ + y⁴ = 1` at infinity, ADR 0025's two gap fibres over `x = 0`, and the Picard
  curve's fibre over `x⁴ + 1` pass; each is refused without its `ZCert`(s).
-/


/-! ADR 0033 trial: G1 → G2 → G3 on x⁴ + y⁴ = 1 (ADR 0029's T8 curve), D = P∞ (degree 4, ℚ(ζ₈)), the canonical class: ℓ = g = 3. Data: py/quart29.py (ADR 0029's producer + a ZCert). -/
namespace Risch.GC.Path33
open Risch.GC
open CompPoly

def C_quart : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩

def B_quart : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_quart : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], p := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(-256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (256 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4

def Bi_quart : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_quart : MaxCert := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-256 : ℚ)], al' := ofList [(1/256 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4

def PW_quart_qinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-1463/65536 : ℚ)], dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FWi_quart : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_quart_qinf], []⟩

def S_quart : WSupp := ⟨[], FWi_quart⟩

def S_quart_nofib : WSupp := ⟨[], FWi_quart⟩

def M_q_Pinf : Mults := ⟨[], [(1 : ℤ)]⟩
def LC_q_Pinf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [], hexp := [], gexp := [], L := [], Linf := [] }

-- ell = 3  d = [1, 0, -1, -2]
def LCL_q_Pinf : LCert := { LC_q_Pinf with L := [], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
-- (copied from Test/Adr29Checks.lean)
def ellOf (lc : LCert) : ℕ := (lc.d.map fun dj => (dj + 1).toNat).sum

-- G1: the maximal orders (finite, and at infinity)
#guard checkMax C_quart B_quart MC_quart
-- G2: the fibre at infinity (one place, residue field ℚ(ζ₈), certified by the ZCert)
#guard checkFibre C_quart.atInf Bi_quart FWi_quart
#guard (FWi_quart.places.head!).μZ.isSome
-- G3: L(P∞) has dimension 3 = g
#guard checkL C_quart B_quart MC_quart Bi_quart MCi_quart S_quart_nofib M_q_Pinf LCL_q_Pinf
#guard ellOf LCL_q_Pinf == 3
-- control: without the ZCert the place is refused, so is L(P∞) (main's behaviour, T8)
#guard !checkFibre C_quart.atInf Bi_quart ⟨FWi_quart.π, FWi_quart.places.map ({ · with μZ := none }), FWi_quart.sep⟩
#guard !checkL C_quart B_quart MC_quart Bi_quart MCi_quart
  ⟨[], ⟨FWi_quart.π, FWi_quart.places.map ({ · with μZ := none }), FWi_quart.sep⟩⟩ M_q_Pinf LCL_q_Pinf
-- control: the claimed dimension cannot be raised (d₀ + 1, as the "extra" forgery of ADR 0029)
#guard !checkL C_quart B_quart MC_quart Bi_quart MCi_quart S_quart_nofib M_q_Pinf
  { LCL_q_Pinf with d := LCL_q_Pinf.d.set 0 (LCL_q_Pinf.d.getD 0 0 + 1) }
end Risch.GC.Path33


/-! ## Reach: the four gap fibres (ADR 0033 Appendix B's TestsN3, against the amended `PlaceW`; `main`'s
behaviour is `{ w with μZ := none, πZ := none }`; adapted by the ADR 0033 review, verbatim). -/
namespace Risch.GC.Reach33

open Risch.GC CompPoly

def C_quart : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩
/-- the power basis of the curve at infinity (`w⁴ + 1 − t⁴` is smooth over `t = 0`) -/
def Bi_quart : OrderBasis := ⟨[[ofList [1], 0, 0, 0], [0, ofList [1], 0, 0], [0, 0, ofList [1], 0],
  [0, 0, 0, ofList [1]]], [ofList [1], ofList [1], ofList [1], ofList [1]]⟩

def PW_quartInf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)]], M := 9, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FWi_quart : FibreW := ⟨pX, [PW_quartInf], []⟩

#guard C_quart.atInf.low == [ofList [1, 0, 0, 0, -1], 0, 0, 0]
-- the path test: the fibre at infinity passes the amended check (one place, e·f = 1·4 = n)
#guard checkFibre C_quart.atInf Bi_quart FWi_quart
#guard checkPlace C_quart.atInf Bi_quart pX PW_quartInf
-- control: main's check refuses it (the T8 gap, reproduced): no Rabin certificate for z⁴ + 1
#guard !checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μZ := none, πZ := none }], []⟩
#guard !checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μZ := none }], []⟩
-- forgeries on the new field: a genuine certificate for another polynomial (z⁴ + z + 2), the
-- default (empty) certificate, and the honest-shaped certificate offered for a reducible μ
#guard !checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μZ := some ⟨1, [⟨3, [[2, 1, 0, 0, 1]], [[([0, 1, 0, 1], [2, 2, 2])]]⟩], 0, []⟩ }], []⟩
#guard !checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μZ := some default }], []⟩
#guard !checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with μ := ofList [4, 0, 0, 0, 1], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 3, [[2, 25, 1], [2, 2, 1]]⟩ }], []⟩
-- the πZ field: π = t is linear (degree 1 passes both checks); a ZCert for π is accepted too
#guard checkFibre C_quart.atInf Bi_quart ⟨pX, [{ PW_quartInf with πZ := some default }], []⟩

/-! ## Reach (checklist item 9): ADR 0025's two gap fibres, through the amended `checkFibre`

ADR 0025 ("The irreducibility certificate's reach", v2 review M-2): `y⁴ + xy + 1` over `x = 0` (one
place, residue field `ℚ(ζ₈)`) and `y⁴ − 16y² + 4 + xy` over `x = 0` (`ℚ(√3, √5)`; no Rabin prime
below 3000). Witnesses from `py/gap_fibres.py`. -/

def C_v4a : Curve := ⟨4, [ofList [1], ofList [0, 1], 0, 0]⟩
def C_v4b : Curve := ⟨4, [ofList [4], ofList [0, 1], ofList [-16], 0]⟩

def PW_v4a : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (1/4 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/32 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-7/2048 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (1/512 : ℚ)]], M := 6, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-39/65536 : ℚ)], dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def PW_v4b : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(4 : ℚ), (0 : ℚ), (-16 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1/30 : ℚ), (0 : ℚ), (-1/240 : ℚ)], ofList [(0 : ℚ), (1/450 : ℚ), (0 : ℚ), (-17/115200 : ℚ)], ofList [(1/108000 : ℚ), (0 : ℚ), (-1/864000 : ℚ)], ofList [(0 : ℚ), (-1531/1327104000 : ℚ), (0 : ℚ), (23/331776000 : ℚ)], ofList [(97/12441600000 : ℚ), (0 : ℚ), (-97/99532800000 : ℚ)]], M := 6, z0 := ofList [(0 : ℚ), (60287/15925248000000 : ℚ), (0 : ℚ), (-62269/254803968000000 : ℚ)], dinv := ofList [(0 : ℚ), (-31/240 : ℚ), (0 : ℚ), (1/120 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨7, [[1, 0, 1], [4, 0, 1]], [[([0, 4], [1])], [([0, 1], [2])]]⟩], 3, [[302, 0, 1], [25, 0, 1]]⟩ }


#guard checkFibre C_v4a Bi_quart ⟨pX, [PW_v4a], []⟩
#guard checkFibre C_v4b Bi_quart ⟨pX, [PW_v4b], []⟩
-- main refuses both (the reach gap)
#guard !checkFibre C_v4a Bi_quart ⟨pX, [{ PW_v4a with μZ := none, πZ := none }], []⟩
#guard !checkFibre C_v4b Bi_quart ⟨pX, [{ PW_v4b with μZ := none, πZ := none }], []⟩

/-! ## Reach: the Picard curve y³ = x⁴ + 1 over π = x⁴ + 1 (ADR 0032 draft v1 records it refused:
`x⁴ + 1` has no single-prime certificate). One place, `e = 3`, residue field `ℚ(ζ₈)`; `πZ` and `μZ`
certify `x⁴ + 1` and `z⁴ + 1`. `C_pic`, `B_pic` copied from `Test/Adr29Checks.lean`; the witness from
`py/pic_fibre.py`. -/

def C_pic' : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩
def B_pic' : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def PW_picPi : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1536 : ℚ)], (0 : PQ), (0 : PQ)], M := 15, z0 := ofList [(1/18432 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩, μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

#guard checkFibre C_pic' B_pic' ⟨ofList [1, 0, 0, 0, 1], [PW_picPi], []⟩
-- main refuses it; and without πZ (μZ alone) the amended check refuses too
#guard !checkFibre C_pic' B_pic' ⟨ofList [1, 0, 0, 0, 1], [{ PW_picPi with μZ := none, πZ := none }], []⟩
#guard !checkFibre C_pic' B_pic' ⟨ofList [1, 0, 0, 0, 1], [{ PW_picPi with πZ := none }], []⟩

end Risch.GC.Reach33
