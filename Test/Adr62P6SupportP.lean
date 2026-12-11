import Risch.AlgC.M4.P6.SupportP
import Risch.K0.CompatPl

/-!
# ADR 0062 P6-D3 `supportP`: its fibres pass the checker (body checks, §2.27.27)

The cubic `y³ = x³ + 1` over `ℚ`: the fibre over `x + 1` has one totally ramified place (`e = 3`, `F_y = 0`,
`F_x ≠ 0`); over `x` and `x + 2` the places are unramified; over `x² − x + 1` (`ℚ(α)`, F2's factorization) one ramified
place (`e = 3`); at infinity two unramified places (`w − 1`, `w² + w + 1`).

`fibreP` and `supportP` itself (on `∫ dx / (x(x + 1)(x² − x + 1))`, `V = x⁴ + x`): every fibre passes `checkFibreK`
(`checkSuppK` is not used: its Round-2 `checkMax` is replaced on P by `normal_main`, decision 1).

Precision `N = 1`; `deg π = 2` routed to the `ℚ(α)` fibre (over `x² − 2`, where the degree-1 fibre fails); the fibre at
infinity is `C.atInf`'s (on `y³ = x³ + 2`, where `C`'s fibre over `x = 0` fails).

Negative controls: the ramified fibre with its place relabelled `e = 1`, with a coefficient of `y(t)` perturbed, and with
the place dropped, are rejected.
-/

open Risch.GC Risch.GC.K Risch.AlgC.M4.P6 CompPoly

namespace Adr62P6SupportP

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def CF : Curve ℚ := ⟨3, [oz [-1, 0, 0, -1], 0, 0]⟩
abbrev S := Risch.GC.K.irrQZ

def ramF : FibreWK ℚ (Risch.GC.IrrCert × Option Risch.NumField.ZCert) := fibreQP S CF (oz [1, 1]) 3

#guard ramF.places.map (·.e) == [3]
#guard checkFibreK S CF (powBK 3) ramF
#guard checkFibreK S CF (powBK 3) (fibreQP S CF (oz [0, 1]) 3)
#guard checkFibreK S CF (powBK 3) (fibreQP S CF (oz [2, 1]) 3)
#guard (fibreNFP Risch.AlgC.F2.factorSystemNF S CF (oz [1, -1, 1]) 3).places.map (·.e) == [3]
#guard checkFibreK S CF (powBK 3) (fibreNFP Risch.AlgC.F2.factorSystemNF S CF (oz [1, -1, 1]) 3)
#guard checkFibreK S CF.atInf (powBK 3) (fibreQP S CF.atInf pX 3)
#guard (fibreQP S CF.atInf pX 3).places.map (·.e) == [1, 1]

-- `fibreP` routes by `deg π`; `supportP` on `∫ dx / (x (x + 1) (x² − x + 1))` has the fibres over `V`'s factors
#guard checkFibreK S CF (powBK 3) (fibreP Risch.AlgC.F2.factorSystemNF S CF (oz [1, -1, 1]) 3)
#guard checkFibreK S CF (powBK 3) (fibreP Risch.AlgC.F2.factorSystemNF S CF (oz [1, 1]) 3)
def inp : Risch.AlgC.AlgInput := ⟨CF, [1, 0, 0], oz [0, 1, 0, 0, 1]⟩
def sInp := supportP Risch.AlgC.F2.factorSystemNF S inp 3
#guard sInp.fins.map (·.π) == [oz [0, 1], oz [1, 1], oz [1, -1, 1]]
#guard sInp.fins.all (checkFibreK S CF (powBK 3)) && checkFibreK S CF.atInf (powBK 3) sInp.inf && sInp.inf.π == pX

-- precision `N = 1` (`precP` raises it to `e + 1`)
#guard checkFibreK S CF (powBK 3) (fibreQP S CF (oz [0, 1]) 1) && checkFibreK S CF (powBK 3) (fibreQP S CF (oz [1, 1]) 1)
-- `deg π = 2` goes to the `ℚ(α)` fibre: over `x² − 2` (not a factor of `x³ + 1`), the degree-1 fibre is wrong
#guard checkFibreK S CF (powBK 3) (fibreP Risch.AlgC.F2.factorSystemNF S CF (oz [-2, 0, 1]) 3)
#guard !checkFibreK S CF (powBK 3) (fibreQP S CF (oz [-2, 0, 1]) 3)
-- the fibre at infinity is on `C.atInf`: on `y³ = x³ + 2` it differs from `C`'s fibre over `x = 0`
def CF2 : Curve ℚ := ⟨3, [oz [-2, 0, 0, -1], 0, 0]⟩
def inp2 : Risch.AlgC.AlgInput := ⟨CF2, [1, 0, 0], oz [0, 1]⟩
#guard checkFibreK S CF2.atInf (powBK 3) (supportP Risch.AlgC.F2.factorSystemNF S inp2 3).inf
#guard !checkFibreK S CF2.atInf (powBK 3) (fibreQP S CF2 pX 3)

-- negative controls
#guard !checkFibreK S CF (powBK 3) { ramF with places := ramF.places.map fun w => { w with e := 1 } }
#guard !checkFibreK S CF (powBK 3)
  { ramF with places := ramF.places.map fun w => { w with ys := w.ys.set 2 (w.ys.getD 2 0 + 1) } }
#guard !checkFibreK S CF (powBK 3) { ramF with places := [] }

end Adr62P6SupportP
