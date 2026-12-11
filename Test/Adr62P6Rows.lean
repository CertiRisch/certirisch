import Risch.AlgC.M4.P6.OrdRows

/-!
# ADR 0062 P6-D8: the rows' Hensel branches, numerically

On the Fermat cubic `F = y³ + x³ + 1` mod 7:
* at `(0, −1)` (`F_y ≠ 0`, `e = 1`) the y-branch is `Y = −(1 + t³)^{1/3} = −1 − t³/3 + t⁶/9 − …`, i.e.
  `[6, 0, 0, 2, 0, 0, 4]` mod 7;
* at `(−1, 0)` (`F_y = 0`, ramified) the x-branch is `X = −(1 + t³)^{1/3}`, the same list;
* the residual `F(X(t), Y(t))` vanishes to 7 terms at both;
* negative controls: a `y₀` off the curve leaves a nonzero residual; a place whose `e` is mislabelled (`e = 1` at
  the ramified point) has no inverse of `F_y`, and its branch is not a root.
-/

open CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M4.P6

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def Fb : List (PF 7) := [CPolynomial.X ^ 3 + 1, 0, 0, 1]
def wU : PlaceW := { (default : PlaceW) with μ := CPolynomial.X, α := 0, e := 1, ys := [-1] }
def wR : PlaceW := { (default : PlaceW) with μ := CPolynomial.X + 1, α := -1, e := 3, ys := [0] }
def wBad : PlaceW := { (default : PlaceW) with μ := CPolynomial.X, α := 0, e := 1, ys := [1] }
def wMis : PlaceW := { (default : PlaceW) with μ := CPolynomial.X + 1, α := -1, e := 1, ys := [0] }

def c0 (l : List (PF 7)) : List (ZMod 7) := l.map fun r => CPolynomial.coeff r 0
def resid (w : PlaceW) : List (ZMod 7) :=
  let XY := branchP 7 7 Fb w; c0 (oEvalF 7 7 (oRedP 7 w.μ) Fb XY.1 XY.2)

#guard c0 (branchP 7 7 Fb wU).2 = [6, 0, 0, 2, 0, 0, 4]
#guard c0 (branchP 7 7 Fb wR).1 = [6, 0, 0, 2, 0, 0, 4]
#guard resid wU = [0, 0, 0, 0, 0, 0, 0]
#guard resid wR = [0, 0, 0, 0, 0, 0, 0]
-- negative controls
#guard resid wBad ≠ [0, 0, 0, 0, 0, 0, 0]
#guard resid wMis ≠ [0, 0, 0, 0, 0, 0, 0]
