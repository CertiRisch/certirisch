import Risch.AlgC.M4.P6.OrdRedP
import Risch.K0.G5Compat

/-!
# ADR 0062 P6-D8: `ordRedP`'s search, numerically

On the Fermat cubic `x³ + y³ = 1` mod 7 (`F = y³ + x³ − 1`, `F* = w³ + 1 − t³`), the flexes `P₁ = (0, 1)`
(`F_y ≠ 0`, `e = 1`) and `P₂ = (1, 0)` (`F_y = 0`, `F_x ≠ 0`, `e = 3`) give `D = P₁ − P₂` of order 3: `3P₁ − 3P₂` is the
divisor of the ratio of the two tangent lines, and `D` is not principal (genus 1, distinct points). The two places
at infinity (`w = −1` and `w² − w + 1 = 0`) carry multiplicity 0.
* the search returns 3; `N·D` is solvable exactly at `N = 3, 6` among `1..6`;
* `3D` has order 1;
* negative controls: a degree-1 divisor has no order (`none`); `2D` has order 3 too (gcd), not 2 or 1.

`ordRedP` itself (the search from `N = 1`, the monic reduced lists) on `y³ = x³ + 1` over `ℚ` at `p = 7`: `P₁ = (0, 1)` and
`P₂ = (−1, 0)` (`e = 3`), the places at infinity `Q₁` (degree 1) and `Q₂` (degree 2). `P₁ − P₂`, `P₁ − Q₁` and
`2P₁ − Q₂` have order 3 (the last two use `N · min m_∞` in the bound); `3P₁ − 3P₂` has order 1.
-/

open CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M4.P6

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def F7 : List (PF 7) := [CPolynomial.X ^ 3 - 1, 0, 0, 1]
def Fs7 : List (PF 7) := [1 - CPolynomial.X ^ 3, 0, 0, 1]

def wP1 : PlaceW := { (default : PlaceW) with μ := CPolynomial.X, α := 0, e := 1, ys := [1] }
def wP2 : PlaceW := { (default : PlaceW) with μ := CPolynomial.X, α := 1, e := 3, ys := [0] }
def wI1 : PlaceW := { (default : PlaceW) with μ := CPolynomial.X + 1, α := 0, e := 1, ys := [CPolynomial.X] }
def wI2 : PlaceW :=
  { (default : PlaceW) with μ := CPolynomial.X ^ 2 - CPolynomial.X + 1, α := 0, e := 1, ys := [CPolynomial.X] }

def sF : WSupp :=
  ⟨[⟨CPolynomial.X, [wP1], []⟩, ⟨CPolynomial.X - 1, [wP2], []⟩], ⟨CPolynomial.X, [wI1, wI2], []⟩⟩

def mD : Mults := ⟨[[1], [-1]], [0, 0]⟩
def m3D : Mults := ⟨[[3], [-3]], [0, 0]⟩
def m2D : Mults := ⟨[[2], [-2]], [0, 0]⟩
def mDeg1 : Mults := ⟨[[1], [0]], [0, 0]⟩

#guard ordSearchP 7 3 F7 Fs7 sF mD 1 6 = some 3
#guard solvableNP 7 3 F7 Fs7 sF mD 1 = false
#guard solvableNP 7 3 F7 Fs7 sF mD 2 = false
#guard ordSearchP 7 3 F7 Fs7 sF m3D 1 6 = some 1
-- negative controls
#guard ordSearchP 7 3 F7 Fs7 sF mDeg1 1 6 = none
#guard ordSearchP 7 3 F7 Fs7 sF m2D 1 6 = some 3
#guard ((List.range 6).map fun N => solvableNP 7 3 F7 Fs7 sF mD (N + 1)) = [false, false, true, false, false, true]

namespace OverQ
open Risch.GC.K
def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def CF : Curve ℚ := ⟨3, [oz [-1, 0, 0, -1], 0, 0]⟩
def wP (μ α y : List ℤ) (e : ℕ) : PlaceWK ℚ Unit :=
  { (default : PlaceWK ℚ Unit) with μ := oz μ, α := oz α, e := e, ys := [oz y] }
def sQ : WSuppK ℚ Unit :=
  ⟨[⟨oz [0, 1], [wP [0, 1] [] [1] 1], []⟩, ⟨oz [1, 1], [wP [0, 1] [-1] [] 3], []⟩],
    ⟨oz [0, 1], [wP [-1, 1] [] [0, 1] 1, wP [1, 1, 1] [] [0, 1] 1], []⟩⟩
#guard ordRedP (Risch.K0.G5C.Rp 7) CF sQ ⟨[[1], [-1]], [0, 0]⟩ 12 = some 3
#guard ordRedP (Risch.K0.G5C.Rp 7) CF sQ ⟨[[3], [-3]], [0, 0]⟩ 12 = some 1
#guard ordRedP (Risch.K0.G5C.Rp 7) CF sQ ⟨[[1], [0]], [-1, 0]⟩ 12 = some 3
#guard ordRedP (Risch.K0.G5C.Rp 7) CF sQ ⟨[[2], [0]], [0, -1]⟩ 12 = some 3
end OverQ
