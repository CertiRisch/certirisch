import Risch.GC.C2.SupportC2

/-! ADR 0065 amendment D (known-debt 45): C2's place producer speed.

* **G5** (fast CompPoly division, `@[csimp]`): `/` and `%` by a non-monic divisor and by `0`, against values worked
  out by hand (CompPoly's `%` is `lc(q)⁻¹` times the remainder), and the division identity.
* **G1** (precision from the fibre's largest `e`): the tacnode's fibre over `x` carries `1·(12 + 2) + 3 = 17`
  coefficients per place (it carried `4·14 + 3 = 59`), and passes `checkFibreK`; its controls still reject.
* **G1b** (`fibreC2_eq_F`): the same fibre, through the compiled `fibreC2F`.
* **G3** (`alphaCand`): on `y² = x` over `π = x² + 1`, `F(α, Y) = Y² − α` is irreducible over `ℚ(i)`, so `resNF` takes
  the degree-2 branch; the subresultant candidate exists and equals the gcd route's `α`. Control: the check rejects
  `α + 1`. -/

namespace Adr65AmendDTests

open CompPoly Risch Risch.GC Risch.GC.K Risch.GC.C2 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.F2 Risch.NumField

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def oq (cs : List ℚ) : CPolynomial ℚ := Risch.GC.ofList cs
abbrev S := Risch.GC.K.irrQZ
abbrev F := Risch.AlgC.F2.factorSystemNF

/-! ## G5 -/

-- `(x³ + 2x + 1) = (2x + 1)·(x²/2 − x/4 + 9/8) − 1/8`; CompPoly's `%` is `(1/2)·(−1/8) = −1/16`
#guard oz [1, 2, 0, 1] / oz [1, 2] == oq [9/8, -1/4, 1/2]
#guard oz [1, 2, 0, 1] % oz [1, 2] == oq [-1/16]
#guard let a := oz [1, 2, 0, 1]; let b := oz [1, 2]
  (a / b) * b + CPolynomial.C b.leadingCoeff * (a % b) == a
-- monic divisor: the ordinary remainder
#guard oz [1, 2, 0, 1] % oz [1, 1] == oz [-2]
-- by zero (CompPoly's conventions: `p / 0 = 0`, `p % 0 = 0`)
#guard oz [1, 2, 0, 1] / (0 : CPolynomial ℚ) == 0 && oz [1, 2, 0, 1] % (0 : CPolynomial ℚ) == 0
-- a smaller degree: quotient `0`, remainder `lc⁻¹·p`
#guard oz [1, 2] / oz [0, 0, 3] == 0 && oz [1, 2] % oz [0, 0, 3] == oq [1/3, 2/3]

/-! ## G1, G1b -/

def Ctac : Curve := ⟨4, [oz [0, 0, 0, 0, -1], 0, 1, 0]⟩

def tacFib : Option (Bool × List (ℕ × ℕ × ℕ) × Bool × Bool) :=
  match Risch.GC.R2.finite Ctac with
  | some (B, mc) =>
    let fw := fibreC2 F S Ctac B mc (oz [0, 1])
    some (checkFibreK S Ctac B fw, fw.places.map (fun w => (w.e, w.μ.natDegree, w.ys.length)),
      checkFibreK S Ctac B { fw with sep := fw.sep.map fun _ => [] },
      checkFibreK S Ctac B { fw with places := fw.places.map fun w => { w with ys := w.ys.modify 3 (· + 1) } })
  | none => none

#guard tacFib == some (true, [(1, 1, 17), (1, 1, 17), (1, 2, 17)], false, false)

/-! ## G3 -/

/-- On `y² = x` over `π = x² + 1`: every degree ≥ 2 factor of `F(α, Y)` over `ℚ(α)` gets a candidate equal to the
gcd route's `α`, at least one such factor exists, and the check rejects `α + 1`. -/
def g3 : Bool × Bool × Bool :=
  let C : Curve := ⟨2, [oz [0, -1], 0]⟩
  let π := oz [1, 0, 1]
  if h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true then
    haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
    let gs := (F (nfParams π h.1)).factor (Risch.AlgC.M4.P6.fibAtNF (P := nfParams π h.1) C)
    let res := gs.filterMap fun ge =>
      if ge.1.natDegree ≥ 2 then
        let s := findShift ge.1 (shiftBound ge.1)
        let μ := normQ (shiftNF (s : ℚ) ge.1)
        if h2 : 2 ≤ μ.natDegree ∧ checkIrrZ μ (zcertOf μ) = true then
          haveI := fact_irreducible_of_checkIrrZ μ h2.1 (zcertOf μ) h2.2
          let cs := (List.range (ge.1.natDegree + 1)).map fun k => (ge.1.coeff k).toCPoly
          let A := alphaGcd (nfParams μ h2.1) π s cs
          some (alphaCand (nfParams μ h2.1) π s cs == some A,
            (liftQ (P := nfParams μ h2.1) π).eval (A + 1) != 0)
        else some (false, false)
      else none
    (!res.isEmpty, res.all (·.1), res.all (·.2))
  else (false, false, false)

#guard g3 == (true, true, true)

end Adr65AmendDTests
