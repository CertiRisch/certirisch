import Risch.GC.C2.FibreProd
import Risch.GC.R2Prod
import Risch.K0.CompatPl

/-! ADR 0065 amendment D, **G1** (precision from the fibre's largest `e`): the tacnode's fibre over `x` carries
  `1·(12 + 2) + 3 = 17` coefficients per place (it carried `4·14 + 3 = 59`), and passes `checkFibreK`; its controls
  still reject. `emaxOf` and the precision on ramified and unramified fibres, over linear and number-field `π`.
  **G1b** (`fibreC2_eq_F`): these fibres run through the compiled `fibreC2F`.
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

/-- `emaxOf` (read directly: compiled code runs `fibreC2F`, which never calls it), `k = precK` (amendment F:
`v_π(normFyE) + v_π(denExcept)`, by degrees over `π = x`), `checkFibreK`, and each place's `(e, deg μ, #ys)`;
`#ys = NC = e_max·k + 3`. -/
def info (C : Curve) (π : CPolynomial ℚ) :
    Option (Option ℕ × ℕ × Bool × List (ℕ × ℕ × ℕ)) :=
  match Risch.GC.R2.finite C with
  | some (B, mc) =>
    let fw := fibreC2 F S C B mc π
    some ((thetaAt C.n mc π).map fun u => emaxOf F (thetaCurve C.n mc u) π,
      precK C B mc π, checkFibreK S C B fw,
      fw.places.map fun (w : PlaceWK ℚ _) => (w.e, w.μ.natDegree, w.ys.length))
  | none => none

/-- `y² = x³`; `y² = x`; `y² = x² + 1`. -/
def cusp : Curve := ⟨2, [oz [0, 0, 0, -1], 0]⟩
def sqx : Curve := ⟨2, [oz [0, -1], 0]⟩
def rq : Curve := ⟨2, [oz [-1, 0, -1], 0]⟩

-- linear `π`, ramified: `e_max = 2`, `NC = 2·4 + 3 = 11`
#guard info cusp (oz [0, 1]) == some (some 2, 4, true, [(2, 1, 11)])
-- number-field `π = x² + 1`, ramified: `e_max = 2`, `NC = 2·1 + 3 = 5` (amendment F: `k = v_π(normFyE) + v_π(D) = 1`;
-- by degrees it was `k = 2`, `NC = 7`)
#guard info rq (oz [1, 0, 1]) == some (some 2, 1, true, [(2, 2, 5)])
-- number-field `π = x² + 1`, unramified: `e_max = 1`, `NC = 1·0 + 3 = 3` (amendment F: `k = 0`; by degrees it was
-- `k = 1`, `NC = 4`)
#guard info sqx (oz [1, 0, 1]) == some (some 1, 0, true, [(1, 4, 3)])

end Adr65AmendDG1Tests
