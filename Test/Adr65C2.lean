import Risch.GC.C2.SupportC2
import Risch.K0.CompatPl

/-!
# ADR 0065 C2 (amendment A): the place producer, run and checked

`supportC2` (C1's bases on `C` and `C.atInf`; `fibreC2` at every factor of the discriminant and at infinity) on the cusp
`y² = x³`: its output passes the real `checkSuppK`, with the place `(e, f) = (2, 1)` at `x = 0` and at infinity.
`fibreC2` at the tacnode `y⁴ + y² − x⁴`'s singular fibre `x = 0` (three places `(1,1), (1,1), (1,2)`, separators) passes
`checkFibreK`. The θ search returns a θ that passes `thetaOK`.

Negative controls (rule 9): the cusp's support with the place relabelled `e = 1`, with a `y`-coefficient perturbed, with
the finite place dropped, and the tacnode fibre with a separator replaced by `0`, are rejected; on the cusp, `θ = x·b₀`
(index divisible by `x`) fails `thetaOK`.
-/

open Risch.GC Risch.GC.K Risch.GC.C2 CompPoly

namespace Adr65C2

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
abbrev S := Risch.GC.K.irrQZ
abbrev F := Risch.AlgC.F2.factorSystemNF

def Ccusp : Curve := ⟨2, [oz [0, 0, 0, -1], 0]⟩
def Ctac : Curve := ⟨4, [oz [0, 0, 0, 0, -1], 0, 1, 0]⟩

abbrev Wt := Risch.GC.IrrCert × Option Risch.NumField.ZCert

/-- `checkSuppK` on a support with its first finite fibre modified. -/
def checkMod' (C : Curve) (g : FibreWK ℚ Wt → FibreWK ℚ Wt) : Bool :=
  match supportC2 F S C with
  | some (B, mc, Bi, mci, s) => checkSuppK S C B mc Bi mci ⟨s.fins.modifyHead g, s.inf⟩
  | none => false

def checkMod (C : Curve) (g : FibreWK ℚ Wt → FibreWK ℚ Wt) : Bool := checkMod' C g

def suppOK (C : Curve) : Bool := checkMod C id

def placesOf (C : Curve) : List (ℕ × ℕ) :=
  match supportC2 F S C with
  | some (_, _, _, _, s) => (s.fins.flatMap (·.places) ++ s.inf.places).map fun w => (w.e, w.μ.natDegree)
  | none => []

#guard suppOK Ccusp
#guard placesOf Ccusp == [(2, 1), (2, 1)]
-- controls: wrong `e`, a perturbed `y`-coefficient, a dropped place
#guard !checkMod Ccusp fun fw => { fw with places := fw.places.map fun w => { w with e := 1 } }
#guard !checkMod Ccusp fun fw => { fw with places := fw.places.map fun w => { w with ys := w.ys.modify 3 (· + 1) } }
#guard !checkMod Ccusp fun fw => { fw with places := [] }

-- the tacnode's singular fibre over `x`
def tacFib : Option (Bool × List (ℕ × ℕ) × Bool) :=
  match Risch.GC.R2.finite Ctac with
  | some (B, mc) =>
    let fw := fibreC2 F S Ctac B mc (oz [0, 1])
    some (checkFibreK S Ctac B fw, fw.places.map (fun w => (w.e, w.μ.natDegree)),
      checkFibreK S Ctac B { fw with sep := fw.sep.map fun _ => [] })
  | none => none

#guard tacFib == some (true, [(1, 1), (1, 1), (1, 2)], false)

-- the θ search, and a θ with index divisible by `x`
#guard match Risch.GC.R2.finite Ccusp with
  | some (_, mc) => match thetaAt Ccusp.n mc (oz [0, 1]) with
    | some u => thetaOK Ccusp.n mc (oz [0, 1]) u && !thetaOK Ccusp.n mc (oz [0, 1]) (u.map (· * oz [0, 1]))
    | none => false
  | none => false

end Adr65C2
