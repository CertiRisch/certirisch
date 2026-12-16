import Risch.AlgC.M1.FibreDefs

/-! ADR 0065 amendment D, **G3** (`alphaCand`): on `y² = x` over `π = x² + 1`, `F(α, Y) = Y² − α` is irreducible over
  `ℚ(i)`, so `resNF` takes the degree-2 branch; the subresultant candidate exists and equals the gcd route's `α`.
  Controls: the check rejects `α + 1`; forged `π′ = x² + 4` and forged `cs` make `alphaCand` refuse, and `alphaIn` falls
  back to `alphaGcd`.
 Imports only the module under test and modules upstream of it, so that it can serve as a body of the
  mutation spec `notes/decisions/0065D-mutants-G3.json` (harness rule 10). -/

namespace Adr65AmendDG3Tests

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.F2 Risch.NumField

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
abbrev F := Risch.AlgC.F2.factorSystemNF

/-- `F(α, Y)` over `ℚ(α) = NF P` (`Risch.AlgC.M4.P6.fibAtNF`, downstream of `FibreDefs`, restated). -/
def fibAtNF' {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (C : Curve) : Poly (NF P) :=
  ((List.range (C.n + 1)).map fun i => CPolynomial.C (NF.ofCPoly (Risch.GC.K.coefA C i)) * CPolynomial.X ^ i).sum

/-! ## G3 -/

/-- On `y² = x` over `π = x² + 1`: every degree ≥ 2 factor of `F(α, Y)` over `ℚ(α)` gets a candidate equal to the
gcd route's `α`, at least one such factor exists, and the check rejects `α + 1`. -/
def g3 : Bool × Bool × Bool :=
  let C : Curve := ⟨2, [oz [0, -1], 0]⟩
  let π := oz [1, 0, 1]
  if h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true then
    haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
    let gs := (F (nfParams π h.1)).factor (fibAtNF' (P := nfParams π h.1) C)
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

/-- Forgeries (rule 9b) on the same factor: with `π′ = x² + 4` the subresultant candidate is a root of `g^X(θ − sX)`
but not of `π′`, so `alphaCand` refuses it and `alphaIn` falls back to `alphaGcd`; with `X²` added to `cs₀`
the candidate satisfies neither condition and is refused. -/
def g3forged : Bool × Bool × Bool :=
  let C : Curve := ⟨2, [oz [0, -1], 0]⟩
  let π := oz [1, 0, 1]
  let π' := oz [4, 0, 1]
  if h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true then
    haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
    let gs := (F (nfParams π h.1)).factor (fibAtNF' (P := nfParams π h.1) C)
    let res := gs.filterMap fun ge =>
      if ge.1.natDegree ≥ 2 then
        let s := findShift ge.1 (shiftBound ge.1)
        let μ := normQ (shiftNF (s : ℚ) ge.1)
        if h2 : 2 ≤ μ.natDegree ∧ checkIrrZ μ (zcertOf μ) = true then
          haveI := fact_irreducible_of_checkIrrZ μ h2.1 (zcertOf μ) h2.2
          let cs := (List.range (ge.1.natDegree + 1)).map fun k => (ge.1.coeff k).toCPoly
          some ((alphaCand (nfParams μ h2.1) π' s cs).isNone,
            alphaIn (nfParams μ h2.1) π' s cs == alphaGcd (nfParams μ h2.1) π' s cs,
            (alphaCand (nfParams μ h2.1) π s (cs.modify 0 (· + oz [0, 0, 1]))).isNone)
        else some (false, false, false)
      else none
    (res.all (·.1) && !res.isEmpty, res.all (·.2.1), res.all (·.2.2))
  else (false, false, false)

#guard g3forged == (true, true, true)

end Adr65AmendDG3Tests
