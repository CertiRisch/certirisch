import Risch.AlgC.M4.P6.SupportP
import Risch.AlgC.M4.P6.PrinKerP
import Risch.AlgC.M4.P6.PrinColP
import Risch.K0.CompatPl

/-!
# ADR 0062 P6-D10 `prinOfP` with `precPP` (body checks, §2.27.30)

On `y³ = x³ + 1` with `supportP`'s fibres:
- `div x = P₁ + P₂ − Q₁ − Q₂` (`P₁ = (0, 1)`, `P₂` over `x = 0` of degree 2; `Q₁`, `Q₂` at infinity) is principal:
  `prinOfP` answers `u = [x, 0, 0]`;
- `div y = R₁ + R₂ − Q₁ − Q₂` (`R₁`, `R₂` the totally ramified places over `x + 1` and over `x² − x + 1`, `e = 3`; `y` is a
  uniformizer there) is principal: `prinOfP` answers `u = [0, 1, 0]`;
- the zero divisor gives a constant.

`div x³` (the bound's `−min m_∞`) and `div (1/x)` (`δ = x`) are principal; at precision 12, so are `(y − 1)²/x³`,
`(y² + y + 1)/x⁶` and `x³/(y − 1)`; `precPP` fails at precision 1 for `div x³`. With unequal multiplicities at infinity, `div (y − x) = 2Q₁ − Q₂` and
`div (y² + xy + x²) = Q₂ − 2Q₁` are principal; `2Q₂ − Q₁` (degree 3) is not.

Negative controls (not principal: the curve has genus 1, so `P − Q` is principal only for `P = Q`): `P₁ − Q₁` and
`R₁ − Q₁` give `none`; and a divisor of nonzero degree gives `none`; `−P₁` has a kernel vector (the constants) that the self-check rejects;
`precPP` fails when a place at infinity has `e = 2`. `precPP` holds on each input.
-/

open Risch.GC Risch.GC.K Risch.AlgC.M4.P6 CompPoly

namespace Adr62P6PrinOfP

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def CF : Curve ℚ := ⟨3, [oz [-1, 0, 0, -1], 0, 0]⟩
abbrev S := Risch.GC.K.irrQZ
abbrev Wt := Risch.GC.IrrCert × Option Risch.NumField.ZCert

def sX : WSuppK ℚ Wt := ⟨[fibreQP S CF (oz [0, 1]) 6], fibreQP S CF.atInf pX 6⟩
def sY : WSuppK ℚ Wt :=
  ⟨[fibreQP S CF (oz [1, 1]) 8, fibreNFP Risch.AlgC.F2.factorSystemNF S CF (oz [1, -1, 1]) 8], fibreQP S CF.atInf pX 8⟩

def mX : Mults := ⟨[[1, 1]], [-1, -1]⟩
def mY : Mults := ⟨[[1], [1]], [-1, -1]⟩
def m0 : Mults := ⟨[[0, 0]], [0, 0]⟩
def mBadX : Mults := ⟨[[1, 0]], [-1, 0]⟩
def mBadY : Mults := ⟨[[1], [0]], [-1, 0]⟩
def mDeg : Mults := ⟨[[1, 0]], [0, 0]⟩

#guard precPP CF sX mX && precPP CF sY mY && precPP CF sX m0 && precPP CF sX mBadX && precPP CF sY mBadY
#guard (prinOfP CF sX mX).map (·.u) == some [oz [0, 1], 0, 0]
#guard (prinOfP CF sY mY).map (·.u) == some [0, 1, 0]
#guard (prinOfP CF sX m0).isSome
-- `div x³`: the bound needs `−min m_∞` (`M = 3`); `div (1/x)`: `δ = x`, the rows at infinity read `M − deg δ + m_w`
#guard (prinOfP CF sX ⟨[[3, 3]], [-3, -3]⟩).map (·.u) == some [oz [0, 0, 0, 1], 0, 0]
#guard precPP CF sX ⟨[[-1, -1]], [1, 1]⟩
#guard (prinOfP CF sX ⟨[[-1, -1]], [1, 1]⟩).map (·.u) == some [1, 0, 0]

-- at precision 12: `(y − 1)²/x³` (`δ = x³`; its inverse `(y² + y + 1)²/x³` needs the bound of `−m`), `(y² + y + 1)/x⁶`,
-- and `x³/(y − 1)` (`= y² + y + 1`, with `δ = 1` for `m` and `δ' = x³`)
def sX12 : WSuppK ℚ Wt := ⟨[fibreQP S CF (oz [0, 1]) 12], fibreQP S CF.atInf pX 12⟩
#guard precPP CF sX12 ⟨[[3, -3]], [1, 1]⟩ && precPP CF sX12 ⟨[[-6, -3]], [4, 4]⟩ && precPP CF sX12 ⟨[[-3, 3]], [-1, -1]⟩
#guard (prinOfP CF sX12 ⟨[[3, -3]], [1, 1]⟩).map (·.u) == some [1, oz [-2], 1]
#guard (prinOfP CF sX12 ⟨[[-6, -3]], [4, 4]⟩).map (·.u) == some [1, 1, 1]
#guard (prinOfP CF sX12 ⟨[[-3, 3]], [-1, -1]⟩).isSome
-- `precPP` needs the finite clause: precision 1 is too low for `div x³` over `x = 0`
def sX1 : WSuppK ℚ Wt := ⟨[fibreQP S CF (oz [0, 1]) 1], fibreQP S CF.atInf pX 12⟩
#guard !precPP CF sX1 ⟨[[3, 3]], [-3, -3]⟩

-- unequal multiplicities at infinity (the conditions at infinity are active, with `y`-terms: the reflection by `M − k`):
-- `div (y − x) = 2Q₁ − Q₂` and `div (y² + xy + x²) = Q₂ − 2Q₁`
#guard (prinOfP CF sX ⟨[[0, 0]], [2, -1]⟩).map (·.u) == some [oz [0, -1], 1, 0]
#guard (prinOfP CF sX ⟨[[0, 0]], [-2, 1]⟩).map (·.u) == some [oz [0, 0, 1], oz [0, 1], 1]
#guard (prinOfP CF sX ⟨[[0, 0]], [-1, 2]⟩).isNone

-- negative controls
-- `−P₁`: `L(P₁) = K` gives a kernel vector, and the self-check rejects it
#guard (prinOfP CF sX ⟨[[-1, 0]], [0, 0]⟩).isNone
-- `precPP` needs `e = 1` at infinity
#guard !precPP CF { sX with inf := { sX.inf with places := sX.inf.places.map fun w => { w with e := 2 } } } mX
#guard (prinOfP CF sX mBadX).isNone
#guard (prinOfP CF sY mBadY).isNone
#guard (prinOfP CF sX mDeg).isNone

end Adr62P6PrinOfP
