import Risch

/-!
# ADR 0060 §11as: the precision search `precS3` (`exactAt3`, `exactAt3_sound`)

* `exactAt3_sound`, `dInf_precS3` (the lemmas).
* On `y² = x⁴ + 1` (`∫ x/√(x⁴+1)`, the guard input) and `y³ = x³ + 1`: `precS3 = max (infN3, 1) < P₁`, the readings
  at `precS3` are all present, and `dInf` at `precS3` equals `dInf` at `P₁`.
* **One step short fails** (the lead's negative control): at each place at infinity, with the witness's `ys` cut to
  the read index `k + 1` the reading is present (and equal to the full reading), and cut to `k` it is absent:
  the exactness test fails one coefficient short. (On every corpus entry and every input tried, all readings are
  already present at `infN3`, the floor of `fibreInfAt3`; so the control cuts the witness itself.)
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M3

namespace Adr60S6aPrec

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def inpX : AlgInput := ⟨sup 2 (q [1, 0, 0, 0, 1]), [0, q [0, 1]], q [1, 0, 0, 0, 1]⟩
def inpY : AlgInput := ⟨sup 3 (q [1, 0, 0, 1]), [0, 0, q [0, 1]], q [1, 0, 0, 1]⟩

def P1 (J : AlgInput) : ℕ := precR J.C (hermOf J.C (gOf J)).r

/-- The reading at the place `w` with `ys` cut to `j` coefficients. -/
def readCut (J : AlgInput) (w : PlaceW) (j : ℕ) : Option ℤ :=
  ordInf J.C (powB J.C.n) (hermOf J.C (gOf J)).r.d { w with ys := w.ys.take j } (hermOf J.C (gOf J)).r.c

/-- At every place of `fibreInfAt3 C (precS3 J)`: the full reading is present; the least cut with a reading, `j`,
gives the same value, and the cut `j − 1` gives none (with `j ≥ 1`). -/
def oneShort (J : AlgInput) : Bool :=
  (fibreInfAt3 J.C (precS3 J)).places.all fun w =>
    match readCut J w w.ys.length, (List.range (w.ys.length + 1)).find? (fun j => (readCut J w j).isSome) with
    | some d, some j => 1 ≤ j && readCut J w j == some d && (readCut J w (j - 1)).isNone
    | _, _ => false

#guard precS3 (red inpX) == max (infN3 (infData3 (red inpX).C)) 1
#guard precS3 (red inpX) < P1 (red inpX)
#guard exactAt3 (red inpX) (precS3 (red inpX))
#guard dInf (red inpX).C (gcert0At (red inpX) (precS3 (red inpX))) ==
  dInf (red inpX).C (gcert0At (red inpX) (P1 (red inpX)))
#guard oneShort (red inpX)

#guard precS3 (red inpY) < P1 (red inpY)
#guard exactAt3 (red inpY) (precS3 (red inpY))
#guard dInf (red inpY).C (gcert0At (red inpY) (precS3 (red inpY))) ==
  dInf (red inpY).C (gcert0At (red inpY) (P1 (red inpY)))
#guard oneShort (red inpY)

example (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true) (hd : inp.den ≠ 0) :
    dInf inp.C (gcert0At inp (precS3 inp)) = dInf inp.C (gcert0At inp (precR inp.C (hermOf inp.C (gOf inp)).r)) :=
  dInf_precS3 inp hS hd

end Adr60S6aPrec
