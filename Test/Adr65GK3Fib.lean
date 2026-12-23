import Risch.GK.C2.FibreProdNF
import Risch.K0.CompatPl

/-!
# ADR 0065 GK group 3: the generic fibre producer over a `π` of degree `≥ 2` (body checks)

`Risch.GK.M4.P6.fibreNFP` reads `K[x]/(π)` through the checked presentation `presOf π` (D-K1 amendment A) and the
residue field of each place through the `NF M` instance's presentation; every fibre below passes `checkFibreK`.

- over `ℚ`, on `y³ = x³ + 1` (as `Test/Adr62P6SupportP.lean`): over `x² − x + 1` one ramified place (`e = 3`,
  `deg μ = 2`); over `x² − 2` one unramified place with residue degree 3 (`deg μ = 6`);
- over `K = ℚ(√2)`, on `y² = x³ + 1`: over `x² − 3` and over `x² + 1` one place each with `deg μ = 4` (`[K : ℚ] = 2`).

Negative controls: a place relabelled `e = 2`, a place dropped, and a place's `μ` replaced by `π` are rejected.
-/

open Risch.GC Risch.GC.K CompPoly Risch Risch.NumField Risch.AlgCK

namespace Adr65GK3Fib

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def CF : Curve ℚ := ⟨3, [oz [-1, 0, 0, -1], 0, 0]⟩
abbrev S := Risch.GC.K.irrQZ
abbrev FQ := ClassCBase.fs (K₀ := ℚ)

def fQ1 := Risch.GK.M4.P6.fibreNFP FQ Risch.AlgC.F2.factorSystemNF S CF (oz [1, -1, 1]) 3
def fQ2 := Risch.GK.M4.P6.fibreNFP FQ Risch.AlgC.F2.factorSystemNF S CF (oz [-2, 0, 1]) 3
#guard fQ1.places.map (fun w => (w.e, w.μ.natDegree)) == [(3, 2)]
#guard checkFibreK S CF (powBK 3) fQ1
#guard fQ2.places.map (fun w => (w.e, w.μ.natDegree)) == [(1, 6)]
#guard checkFibreK S CF (powBK 3) fQ2
#guard checkFibreK S CF (powBK 3) (Risch.GK.M4.P6.fibreP FQ Risch.AlgC.F2.factorSystemNF S CF (oz [-2, 0, 1]) 3)
#guard checkFibreK S CF (powBK 3) (Risch.GK.M4.P6.fibreP FQ Risch.AlgC.F2.factorSystemNF S CF (oz [1, 1]) 3)
-- negative controls
#guard !checkFibreK S CF (powBK 3) { fQ1 with places := fQ1.places.map fun w => { w with e := 2 } }
#guard !checkFibreK S CF (powBK 3) { fQ2 with places := [] }
#guard !checkFibreK S CF (powBK 3) { fQ2 with places := fQ2.places.map fun w => { w with μ := oz [-2, 0, 1] } }

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2
def pK (l : List K2) : Poly K2 := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
abbrev FK := ClassCBase.fs (K₀ := K2)
abbrev SK := FK.toIrrCert
def CK : Curve K2 := ⟨2, [pK [-1, 0, 0, -1], 0]⟩
def fK3 := Risch.GK.M4.P6.fibreNFP FK Risch.AlgC.F2.factorSystemNF SK CK (pK [-3, 0, 1]) 3
def fK1 := Risch.GK.M4.P6.fibreNFP FK Risch.AlgC.F2.factorSystemNF SK CK (pK [1, 0, 1]) 3
#guard fK3.places.map (fun w => (w.e, w.μ.natDegree)) == [(1, 4)]
#guard checkFibreK SK CK (powBK 2) fK3
#guard fK1.places.map (fun w => (w.e, w.μ.natDegree)) == [(1, 4)]
#guard checkFibreK SK CK (powBK 2) fK1
-- negative controls
#guard !checkFibreK SK CK (powBK 2) { fK3 with places := fK3.places.map fun w => { w with e := 2 } }
#guard !checkFibreK SK CK (powBK 2) { fK1 with places := [] }

end Adr65GK3Fib
