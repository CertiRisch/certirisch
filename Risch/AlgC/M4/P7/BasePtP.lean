import Risch.AlgC.M4.P7.PrimeExtP
import Risch.AlgC.M4.P7.WronskiExists
import Risch.Fac.ZCertComplete

/-!
# ADR 0062 P7-D4 (D): base points (`basePtP`, `xAP`; §2.28.22, signed off §2.28.23)

- `basePtP C`: a rational point `(x₀, y₀)`, `x₀` among the first five `zOrder` values and `Y − y₀` a factor of
  `F(x₀, Y)`, passing `ptTestQ` (H6 over `ℚ`, on `C`, `F_y ≠ 0`, `det M_g ≠ 0`), as `basePt3`.
- `xAP C`: the least `x₀` in `zOrder` passing `nonWeierP`, with the factor `φ = baseFactorP C x₀` (linear if there is
  one); when `deg φ ≥ 2` the point is `(x₀, Y)` over `NF(φ)` (`extTestP`). Termination is P7-S3
  (`xAP_exists`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2 Risch.NumField
  Risch.AlgC

/-- `F(x₀, Y)` is separable over `ℚ` (a Bézout pair of the fibre and its derivative). -/
def fibSepQ (C : Curve ℚ) (x₀ : ℚ) : Bool :=
  (Risch.Run.gcdWit (fibK C x₀) (CPolynomial.derivative (fibK C x₀))).g == 1

/-- The base-point test at a rational point: H6, on `C`, `F_y ≠ 0`, `det M_g ≠ 0`. -/
def ptTestQ (C : Curve ℚ) (x₀ y₀ : ℚ) : Bool :=
  fibSepQ C x₀ && evalK (csC C) x₀ y₀ == 0 && evalK (csD (csC C)) x₀ y₀ != 0 &&
    detK (taylorPK C x₀ y₀ ((C.n - 1) * (C.n - 2) / 2)) != 0

/-- **P7-D4 `basePtP`.** A rational base point among the first five `zOrder` abscissas, as `basePt3`. -/
def basePtP (C : Curve ℚ) : Option (ℚ × ℚ) :=
  ((List.range 5).map fun k => ((zOrder k : ℤ) : ℚ)).findSome? fun x₀ =>
    ((factorQ (fibK C x₀)).map (·.1)).findSome? fun φ =>
      if φ.natDegree = 1 ∧ ptTestQ C x₀ (-φ.coeff 0) = true then some (x₀, -φ.coeff 0) else none

/-- The chosen factor of `F(x₀, Y)`: linear if there is one, else the first. -/
def baseFactorP (C : Curve ℚ) (x₀ : ℚ) : PQ :=
  match ((factorQ (fibK C x₀)).map (·.1)).find? (fun φ => φ.natDegree == 1) with
  | some φ => φ
  | none => ((factorQ (fibK C x₀)).map (·.1)).headD 1

/-- The base-point test at `(x₀, Y)` over `NF(φ)`: `F_y ≠ 0`, `det M_g ≠ 0`. -/
def extTestP (C : Curve ℚ) (x₀ : ℚ) (φ : PQ) : Bool :=
  if h : 2 ≤ φ.natDegree ∧ checkIrrZ φ (zcertOf φ) = true then
    haveI := fact_irreducible_of_checkIrrZ φ h.1 (zcertOf φ) h.2
    evalK (csD (csC (curveK (nfParams φ h.1) C))) (x₀ : NF (nfParams φ h.1)) NF.gen != 0 &&
      detK (taylorPK (curveK (nfParams φ h.1) C) (x₀ : NF (nfParams φ h.1)) NF.gen
        ((C.n - 1) * (C.n - 2) / 2)) != 0
  else false

/-- The test at an abscissa `x₀`. -/
def nonWeierP (C : Curve ℚ) (x₀ : ℚ) : Bool :=
  fibSepQ C x₀ &&
    if (baseFactorP C x₀).natDegree = 1 then ptTestQ C x₀ (-(baseFactorP C x₀).coeff 0)
    else extTestP C x₀ (baseFactorP C x₀)

/-- **P7-D4 `xAP`.** The least abscissa in `zOrder` passing `nonWeierP`, with its factor. -/
def xAP (C : Curve ℚ) (hex : ∃ k, nonWeierP C ((zOrder k : ℤ) : ℚ) = true) : ℤ × PQ :=
  (zOrder (Nat.find hex), baseFactorP C ((zOrder (Nat.find hex) : ℤ) : ℚ))

end Risch.AlgC.M4.P7
