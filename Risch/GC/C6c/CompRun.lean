import Risch.GC.C6c.RunARef
import Risch.GC.C6c.CompDeg

/-!
# ADR 0065 C6c-2, toward S12 `integral_of_genus0_MC0`: the residue-free branch

Under `SC`, at genus `0`, on an input whose Hermite remainder is residue-free in C4's readings (`resZeroC`), the run
answers `integral` (S3 `residueFreeC_complete` with `CG5C`). The rational and `Kᵢ` branches are not covered: their
remainder after the log blocks must again be residue-free in C4's readings (see the report).
-/

set_option autoImplicit false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

/-- `SC` and genus `0` give the run's accepted, checked certificate at genus `0`. -/
lemma accept_of_SC {inp : AlgInput} (hS : SC inp) (hg : genusMC inp = 0) :
    ∃ B mc Bi mci δ, R2.absIrrDecide inp.C = .accept B mc Bi mci δ ∧ AC.checkAccept inp.C B mc Bi mci δ = true ∧
      C5c.genusC δ = 0 := by
  obtain ⟨hn, hl⟩ := shape_of_SC hS
  obtain ⟨B, mc, Bi, mci, δ, hacc, hck⟩ := R2.absIrrDecide_complete hn hl hS.2
  refine ⟨B, mc, Bi, mci, δ, hacc, hck, ?_⟩
  unfold genusMC at hg
  rwa [hacc] at hg

/-- The run on `SC` at genus `0`, past its guards: the branch on the remainder's residues. -/
lemma integrateMC0_eq_branch {inp : AlgInput} (hS : SC inp) {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
    {mci : MaxCert} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hck : AC.checkAccept inp.C B mc Bi mci δ = true) (hg0 : C5c.genusC δ = 0) :
    integrateMC0 inp =
      if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0 inp B mc Bi δ
      else rbBranchC0 inp B mc Bi δ := by
  have hv : inp.C.Valid = true := hS.1.1
  unfold integrateMC0
  rw [if_neg (by rw [hv]; decide), if_neg hS.1.2.2, hacc]
  simp only [hck, hg0, Bool.true_and, beq_self_eq_true, if_true]

/-- **S12 on the residue-free branch**: under `SC`, at genus `0`, with CG-5 on the curve, an input whose remainder is
residue-free (`resZeroC` on the run's certificate) gets `integral`. -/
theorem integral_of_genus0_MC0_resZero (inp : AlgInput) (hS : SC inp) (hg : genusMC inp = 0)
    (h5 : CG5C inp.C hS.1.2.1)
    (hz : ∀ B mc Bi mci δ, R2.absIrrDecide inp.C = .accept B mc Bi mci δ →
      C4.resZeroC inp.C B mc (remC inp B mc) = true) :
    ∃ a, integrateMC0 inp = .integral a := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨hS.1.2.1⟩
  obtain ⟨hn, hl⟩ := shape_of_SC hS
  obtain ⟨B, mc, Bi, mci, δ, hacc, hck, hg0⟩ := accept_of_SC hS hg
  have hz0 := hz B mc Bi mci δ hacc
  rw [integrateMC0_eq_branch hS hacc hck hg0, if_pos hz0]
  exact (residueFreeC_complete inp hck hn hl hS.1.2.2).2 (h5 B mc Bi mci δ hacc (gC inp B mc) hS.1.2.2 hz0)

end Risch.GC.C6c
