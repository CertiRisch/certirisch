import Risch.AlgC.M1.FibreOf
import Risch.G5.Pad

/-!
# ADR 0054 amendment D: the precision hypothesis and scaled multiplicities (M1-S11's definitions)

`precP C s mD`: at a listed finite place, `N′ ≥ max(d + e·A + 1, e·A + e)` (`A` the fibre's clearing
exponent; `ordFin`'s `k < N′` and `finBand`'s `ok`, `oD = 0` for `powB`); at infinity
`e·E·(n − 1) < N′`, independent of `D` (review M-1). `Mults.smul` scales multiplicities (G5's
`scaleM`); the run calls `prinOf` on `Mults.smul N mD`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5

/-- The clearing exponent at a fibre with multiplicities `ds`: `max(0, max_w ⌈−d_w/e_w⌉)`. -/
def clearExp (fw : FibreW) (ds : List ℤ) : ℕ :=
  ((fw.places.zip ds).map fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0

/-- **M1-D13p (finite places):** `N′ ≥ max(d + e·A + 1, e·A + e)` (`oD = 0` for `powB`; N-1). -/
def precPFin (s : WSupp) (mD : Mults) : Bool :=
  (s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((clearExp fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        clearExp fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)

/-- **At infinity:** `e·E·(n − 1) < N′`, independent of `D`: `ordInf` reads `k = n·K − M ≤ e·E·(n − 1)`
for every nonzero `u` (review M-1). -/
def precPInf (C : Curve) (s : WSupp) : Bool :=
  s.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) < w.ys.length)

/-- **M1-D13p. The precision hypothesis for `checkPrinP`.** -/
def precP (C : Curve) (s : WSupp) (mD : Mults) : Bool := precPFin s mD && precPInf C s

/-- **Scaled multiplicities** (`N•mD`; G5's `scaleM`). -/
def Mults.smul (k : ℤ) (m : Mults) : Mults := Risch.G5.scaleM k m

theorem wdivFun_smul (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (k : ℤ) (m : Mults) :
    wdivFun C s (Mults.smul k m) = k • wdivFun C s m := by
  funext P
  rw [Mults.smul, wdivFun_scaleM, Pi.smul_apply, smul_eq_mul]

theorem checkMults_smul {s : WSupp} {m : Mults} (k : ℤ) (h : checkMults s m = true) :
    checkMults s (Mults.smul k m) = true :=
  checkMults_scaleM k h

end Risch.AlgC.M1
