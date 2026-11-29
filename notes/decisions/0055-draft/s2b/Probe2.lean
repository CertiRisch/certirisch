import Risch.TB.Builder
/-! Machine check (ADR 0055 stage 2b): `decompLv`'s pieces of the two log arguments, over `ℚ`. -/
namespace Risch.TB.Probe2
open Risch Risch.TB CompPoly
abbrev K := ℚ
def x1 : LvlK K 1 := LvlK.x 1
def t : LvlK K 1 := LvlK.t 0
def c1 (q : ℚ) : LvlK K 1 := LvlK.cst 1 q
/-- a level-0 element `num/den` as coefficient lists (ascending powers of `x`). -/
def s0 (v : LvlK K 0) : String :=
  let f : Frac K := v
  s!"({(List.range (f.1.num.natDegree + 1)).map f.1.num.coeff})/({(List.range (f.1.den.natDegree + 1)).map f.1.den.coeff})"
def sPiece : Piece K × ℤ → String
  | (⟨0, p⟩, e) => s!"level 0, exponent {e}, coeffs in x {(List.range ((show Poly K from p).natDegree + 1)).map (show Poly K from p).coeff}"
  | (⟨1, p⟩, e) => s!"level 1, exponent {e}, coeffs in t {(List.range ((show Poly (LvlK K 0) from p).natDegree + 1)).map fun i => s0 ((show Poly (LvlK K 0) from p).coeff i)}"
  | (⟨_, _⟩, e) => s!"higher level, exponent {e}"
-- a = ((x − 1)·t + 1)²,  t = eˣ
def a₁ : LvlK K 1 := ((x1 - c1 1) * t + c1 1) ^ 2
-- a = ((t − 1)/x)²
def a₂ : LvlK K 1 := ((t - c1 1) / x1) ^ 2
#eval ((decompLv 1 a₁).1.map sPiece, s!"constant {(decompLv 1 a₁).2}")
#eval ((decompLv 1 a₂).1.map sPiece, s!"constant {(decompLv 1 a₂).2}")
-- a = (x·(x + 1))²: two level-0 pieces, each a separate witness generator
def x0 : LvlK K 0 := LvlK.x 0
def a₃ : LvlK K 0 := (x0 * (x0 + LvlK.cst 0 1)) ^ 2
#eval ((decompLv 0 a₃).1.map sPiece, s!"constant {(decompLv 0 a₃).2}")
end Risch.TB.Probe2
