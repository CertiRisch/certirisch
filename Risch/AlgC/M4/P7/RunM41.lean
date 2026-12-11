import Risch.AlgC.M4.P7.RunP
import Risch.AlgC.M4.P4.S23
import Risch.AlgC.M3.CompleteM3

/-!
# ADR 0062 P7-D8 `S41`, P7-D9 `integrateM41` (§2.28.3); P7-S10 is in `CompleteM41.lean`

`S₄¹ = S₃ ∨ (ClassP ∧ den ≠ 0 ∧ RationalResidues)`: a partial-gate scope, not milestone 4's claim. The run:
class P residue-free first (P5's `residueFreeP`), then class P with rational residues (`ratBranchP`), else
milestone 3's run.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4

/-- **P7-D8. A partial-gate scope** (not milestone 4's claim): milestone 3's scope, or class P with rational
residues. -/
def S41 (inp : AlgInput) : Prop := Risch.AlgC.M3.S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0 ∧ RationalResidues inp)

theorem guard2_iff (inp : AlgInput) :
    (classPB inp.C && inp.den != 0 && P4.resRatP inp) = true ↔
      ClassP inp.C ∧ inp.den ≠ 0 ∧ RationalResidues inp := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, classPB_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, (P4.resRatP_iff inp h1 h2).1 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, (P4.resRatP_iff inp h1 h2).2 h3⟩

/-- **P7-D9. The partial-gate run.** -/
def integrateM41 (inp : AlgInput) : AlgResult2 inp :=
  if classPB inp.C && inp.den != 0 && P4.resZeroP inp then P5.residueFreeP inp
  else if h : (classPB inp.C && inp.den != 0 && P4.resRatP inp) = true then
    ratBranchP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp ((guard2_iff inp).1 h).1
  else Risch.AlgC.M3.integrateM3 inp


end Risch.AlgC.M4.P7
