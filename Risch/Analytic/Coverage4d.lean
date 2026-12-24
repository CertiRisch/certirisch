import Risch.Analytic.Coverage4b
import Risch.GC.C6c7.Main

/-!
# ADR 0068 AC-4 (§17.14): the interval readings for class C's run `integrateMC`

AC-4's instances (AC4-M, AC4-RM; `Coverage4.lean`, `Coverage4b.lean`) cover C7a's three runs (milestone 3, milestone 4,
`integrateMC0`). These cover ADR 0065 C6c-7's run `integrateMC` (milestone 3, then milestone 4, then class C's run:
`integrateMC0` at genus `0`, `integrateMC1` at genus `≥ 1` until route R's switch, the field-generic `integrateMCcQ` since;
the old run was removed in ADR 0065 §28.59), through its headline `completeOn_MC`, whose soundness
covers every branch of the run, genus `≥ 1` included:

* **AC4-MC `interval_gap_MC`:** an `integral` answer, through every root at a gap's sample: a branch continued along
  the gap, a complex antiderivative, jumps in `algJumpLattice` (AC4-G's `interval_gap`).
* **AC4-MCN `notElementary_gap_MC`:** a `notElementary` answer: along every branch on a gap, no function elementary on
  the gap is an antiderivative (AC4-N's `notElementary_gap`).
* **AC4-MCR `real_interval_gap_MC`:** an `integral` answer, through every real root at the sample: a real branch with
  AC4-RF's real reading and jumps in `realJumpLattice`.
-/

open Polynomial Filter Topology
open scoped Differential

namespace Risch.Analytic.AC4

open Risch Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.AlgC Risch.GC Risch.AlgC.M2
open Risch.GCInt
open CompPoly

/-- `integrateMC`'s answers hold in every realization (C6c-7-T `completeOn_MC`). -/
theorem integrateMC_holds (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (Risch.GC.C6c7.integrateMC inp).Holds R :=
  Risch.GC.C6c7.completeOn_MC.sound inp Ck L R

/-- **AC4-MC.** -/
theorem interval_gap_MC {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨Y, hY, hYs, -, F, hF, hℓ⟩ :=
    interval_gap hv a (fun Ck L _ _ _ _ _ _ _ R => h ▸ integrateMC_holds inp Ck L R) hw hg hc
  exact ⟨Y, hY, hYs, F, hF, fun ℓ hl => (hℓ ℓ hl).2⟩

/-- **AC4-MCN.** -/
theorem notElementary_gap_MC {inp : AlgInput} (h : Risch.GC.C6c7.integrateMC inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z :=
  notElementary_gap (fun Ck L _ _ _ _ _ _ _ R => h ▸ integrateMC_holds inp Ck L R) hw hg hY

/-- **AC4-MCR.** -/
theorem real_interval_gap_MC {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t ∧ (gFn inp Y t).im = 0) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  obtain ⟨ho, hcn, hs, hsep, -⟩ := ac4Gaps_gap hw hg
  obtain ⟨Y, hY, hYs, hre⟩ := real_branch_exists inp hv ho hcn hsep hs hc
  obtain ⟨him, F, hF, hθ⟩ :=
    real_interval_gap a (fun Ck L _ _ _ _ _ _ _ R => h ▸ integrateMC_holds inp Ck L R) hw hg hY hre
  exact ⟨Y, hY, hYs, hre, F, fun t ht => ⟨hF t ht, him t ht⟩, fun θ h => (hθ θ h).2⟩

end Risch.Analytic.AC4
