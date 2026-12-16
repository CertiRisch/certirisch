import Risch.GC.C2.FibreProd
import Risch.GC.R2Prod
import Risch.K0.CompatPl

/-! ADR 0065 amendment D, **G1** (precision from the fibre's largest `e`): the tacnode's fibre over `x` carries
  `1·(12 + 2) + 3 = 17` coefficients per place (it carried `4·14 + 3 = 59`), and passes `checkFibreK`; its controls
  still reject. **G1b** (`fibreC2_eq_F`): the same fibre, through the compiled `fibreC2F`.
 Imports only the module under test and modules upstream of it, so that it can serve as a body of the
  mutation spec `notes/decisions/0065D-mutants-G1.json` (harness rule 10). -/

namespace Adr65AmendDG1Tests

open CompPoly Risch Risch.GC Risch.GC.K Risch.GC.C2 Risch.AlgC

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
abbrev S := Risch.GC.K.irrQZ
abbrev F := Risch.AlgC.F2.factorSystemNF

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

end Adr65AmendDG1Tests
