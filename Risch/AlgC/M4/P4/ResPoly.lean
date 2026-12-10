import Risch.AlgC.M4.P4.InfSer
import Risch.AlgC.M1.ResZero
import Risch.Fac.Defs

/-!
# ADR 0062 P4-D2, P4-D4, P4-D5 (decision 3′): the residue polynomials by resultants, and the routing tests

- `sylL`: Mathlib's `Polynomial.sylvester` as a list matrix; `resL` its `mdet`.
- **P4-D2** `resFinP`: `R_fin(Z) = Res_x(V, Res_y(F, Z − a))`, `a = G·t mod V` (`hermP`'s remainder `G/V` on `gP`, its
  Bézout pair `s·V + t·V′ = 1`), interpolated in `Z` through its values at `0, …, D − 1` (`D = n·deg V`, monic).
- **P4-D4** `resInfP`: `R_∞(Z) = Res_Y(topF, Z − ρ)` (`ρ = rhoP`), interpolated the same way (`D = n`).
- **P4-D5** `resZeroP`, `resRatP`.
-/

namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M4.P3

/-- Mathlib's `sylvester f g m n` as a list matrix: column `j < m` holds `g` shifted by `j`, column `m + j₁` holds `f`
shifted by `j₁`. -/
def sylL (f g : List PQ) (m n : ℕ) : Mat :=
  (List.range (m + n)).map fun i => (List.range (m + n)).map fun j =>
    if j < m then (if j ≤ i ∧ i ≤ j + n then lget g (i - j) else 0)
    else (if j - m ≤ i ∧ i ≤ j - m + m then lget f (i - (j - m)) else 0)

/-- `Res(f, g)` with sizes `m`, `n`. -/
def resL (f g : List PQ) (m n : ℕ) : PQ := mdet (sylL f g m n) (m + n)

/-- A polynomial's coefficients as constants. -/
def coeffL (p : PQ) : List PQ := (List.range (p.natDegree + 1)).map fun j => pC (p.coeff j)

/-- `a = G·t mod V`, by coordinates. -/
def aCoords (n : ℕ) (r : BElt) (t : PQ) : List PQ := (List.range n).map fun k => (lget r.c k * t) % r.d

/-- `z − a(x, y)` as a list in `y` over `ℚ[x]`. -/
def zMinus (n : ℕ) (a : List PQ) (z : ℚ) : List PQ :=
  (List.range n).map fun k => (if k = 0 then pC z else 0) - lget a k

/-- `R_fin(z) = Res_x(V, Res_y(F, z − a))` at a rational `z`. -/
def rFinAt (C : Curve) (V : PQ) (a : List PQ) (z : ℚ) : ℚ :=
  let N := resL (fList C) (zMinus C.n a z) C.n (C.n - 1)
  (resL (coeffL V) (coeffL N) V.natDegree N.natDegree).coeff 0

/-- A monic polynomial of degree `D` through its values at `0, …, D − 1`. -/
def interpMonic (D : ℕ) (val : ℚ → ℚ) : PQ :=
  pX ^ D + CPolynomial.CLagrange.interpolate (Finset.range D) (fun i : ℕ => (i : ℚ))
    (fun i => val (i : ℚ) - (i : ℚ) ^ D)

/-- **P4-D2 (decision 3′).** The finite residue polynomial. -/
def resFinP (inp : AlgInput) : PQ :=
  let hw := hermP inp.C (gP inp)
  let V := hw.r.d
  let a := aCoords inp.C.n hw.r hw.t
  interpMonic (inp.C.n * V.natDegree) (rFinAt inp.C V a)

/-- **P4-D4 (decision 3′).** The residue polynomial at infinity. -/
def resInfP (inp : AlgInput) : PQ :=
  let ρ := rhoP inp.C (hermP inp.C (gP inp)).r
  interpMonic inp.C.n fun z =>
    (resL (coeffL (topB inp.C)) (coeffL (pC z - ρ)) inp.C.n (inp.C.n - 1)).coeff 0

/-- **P4-D5.** Residue-free: both polynomials are monomials. -/
def resZeroP (inp : AlgInput) : Bool := Risch.AlgC.M1.isMonoZ (resFinP inp) && Risch.AlgC.M1.isMonoZ (resInfP inp)

/-- **P4-D5.** Rational residues: every irreducible factor of both polynomials is linear. -/
def resRatP (inp : AlgInput) : Bool :=
  (factorQ (resFinP inp)).all (fun fe => fe.1.natDegree == 1) &&
    (factorQ (resInfP inp)).all fun fe => fe.1.natDegree == 1

end Risch.AlgC.M4.P4
