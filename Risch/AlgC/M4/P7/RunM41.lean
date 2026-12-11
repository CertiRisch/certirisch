import Risch.AlgC.M4.P7.RatBranchSound

/-!
# ADR 0062 P7-D8 `S41`, P7-D9 `integrateM41`, P7-S10 `completeOn_M41` (§2.28.3)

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

/-- **P7-S10 `completeOn_M41`.** -/
theorem completeOn_M41 : CompleteOn2 S41 integrateM41 where
  sound inp Ck L _ _ _ _ _ _ _ R := by
    unfold integrateM41
    split_ifs with h1 h2
    · obtain ⟨hC, hd, hrf⟩ := (P5.guard_iff inp).1 h1
      exact P5.residueFreeP_holds R hC hd hrf
    · obtain ⟨hC, hd, -⟩ := (guard2_iff inp).1 h2
      simp only [Bool.and_eq_true] at h2
      exact ratBranchP_holds _ _ inp _ hd h2.2 R
    · exact Risch.AlgC.M3.completeOn_M3.sound inp Ck L R
  total inp hv hS why := by
    unfold integrateM41
    split_ifs with h1 h2
    · exact P5.residueFreeP_ne_refused inp why
    · obtain ⟨-, hd, hrat⟩ := (guard2_iff inp).1 h2
      exact ratBranchP_ne_refused _ _ inp _ hd hrat why
    · rcases hS with hS | hP
      · exact Risch.AlgC.M3.completeOn_M3.total inp hv hS why
      · exact absurd ((guard2_iff inp).2 hP) h2
  refused_of_invalid inp hv := by
    unfold integrateM41
    split_ifs with h1 h2
    · obtain ⟨hC, hd, -⟩ := (P5.guard_iff inp).1 h1
      exact absurd (P5.valid_of_classP hC hd) hv
    · obtain ⟨hC, hd, -⟩ := (guard2_iff inp).1 h2
      exact absurd (P5.valid_of_classP hC hd) hv
    · exact Risch.AlgC.M3.completeOn_M3.refused_of_invalid inp hv
  refused_meaning inp why hr := by
    unfold integrateM41 at hr
    split_ifs at hr with h1 h2
    · exact absurd hr (P5.residueFreeP_ne_refused inp why)
    · obtain ⟨-, hd, hrat⟩ := (guard2_iff inp).1 h2
      exact absurd hr (ratBranchP_ne_refused _ _ inp _ hd hrat why)
    · have hm := Risch.AlgC.M3.completeOn_M3.refused_meaning inp why hr
      cases why with
      | outOfScope =>
        rintro (hS | hP)
        · exact hm hS
        · exact h2 ((guard2_iff inp).2 hP)
      | _ => exact hm

end Risch.AlgC.M4.P7
