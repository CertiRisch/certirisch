import Risch.Analytic.Coverage4d
import Risch.Analytic.SepWitProd

/-!
# ADR 0068 AC-4 §17.14: interval readings for `integrateMC` (genus ≥ 1 through class C's run; `integrateMC1` until removed in ADR 0065 §28.59)

The curve `y³ − y − x² = 0` (C6c-7's probe `Cb`): genus 1, not milestone 2's class (not superelliptic), not K1, not
class P. Milestones 3 and 4 refuse it (`#guard`), so `integrateMC`'s answers come from class C's run (`integrateMC1` until route R's switch):
- `y′ = (8x + 18x³·y − 12x·y²)/(27x⁴ − 4)` (`Ib1`): `integral`;
- `dx/(3y² − 1)` (`Ib2`), a differential of the first kind: `notElementary`.
The producer's gaps (`ac4GapsOf`) are computed; the fibre `y³ − y − t²` has real roots at every sample.
-/

open Risch Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.AlgC Risch.AlgC.M2 Risch.GC
  Risch.Analytic.AC4 CompPoly
  Polynomial Filter Topology

namespace Risch.Analytic.AC4.MCTests

def X : PQ := CPolynomial.X
/-- `y³ − y − x² = 0`. -/
def Cb : Curve := ⟨3, [-(X ^ 2), -1, 0]⟩
def Ib1 : AlgInput := ⟨Cb, [8 * X, 18 * X ^ 3, -12 * X], 27 * X ^ 4 - 4⟩
def Ib2 : AlgInput := ⟨Cb, [4, 9 * X ^ 2, -6], 27 * X ^ 4 - 4⟩

def kind {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0 | .notElementary => 1 | .refused _ => 2

def gapSamples (inp : AlgInput) : Option (List ℚ) := (ac4GapsOf inp).map fun p => p.2.map (·.sample)

-- milestones 3 and 4 refuse: the answers are class C's run's
#guard kind (Risch.AlgC.M3.integrateM3 Ib1) == 2 && kind (Risch.AlgC.M4.P8.integrateM4 Ib1) == 2
#guard kind (Risch.AlgC.M3.integrateM3 Ib2) == 2 && kind (Risch.AlgC.M4.P8.integrateM4 Ib2) == 2
#guard kind (Risch.GC.C6c7.integrateMC Ib1) == 0
#guard kind (Risch.GC.C6c7.integrateMC Ib2) == 1
-- genus 1, so class C's run takes its genus-≥-1 branch (not `integrateMC0`, which refuses here)
#guard Risch.GC.C6c.genusMC Ib1 == 1
#guard kind (Risch.GC.C6c.integrateMC0 Ib1) == 2
-- the producer's gaps (split at the zeros of 27x⁴ − 4)
#guard gapSamples Ib1 = some [-62 / 27, 0, 62 / 27]
#guard gapSamples Ib2 = some [-62 / 27, 0, 62 / 27]
-- honest control: a genus-0 input keeps `integrateMC0`'s answer (C7a's run, AC4-M's readings)
def Cy : Curve := ⟨2, [-X, 0]⟩
def I1 : AlgInput := ⟨Cy, [1], X ^ 2 + 1⟩
#guard kind (Risch.GC.C6c7.integrateMC I1) == 0 && kind (Risch.GC.C6c.integrateMC0 I1) == 0

theorem Ib1_valid : Ib1.C.Valid = true := by decide

/-- **Path (AC4-MCR):** `y′` on `y³ = y + x²`, genus 1, answered by class C's run at genus ≥ 1: through each real root at each
gap's sample, a real branch with a real antiderivative of the integrand on the whole gap. -/
theorem path_mcr (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {w : SepWit} {E : PQ}
    {gs : List Gap} (hw : ac4Gaps Ib1 w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) :
    ∃ Y : ℂ → ℂ, Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, ∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t).re t := by
  obtain ⟨Y, -, hYs, hre, F, hF, -⟩ := real_interval_gap_MC Ib1_valid a h hw hg hc
  exact ⟨Y, hYs, hre, F, fun t ht => (hF t ht).1⟩

/-- **Path (AC4-MC):** the complex reading, through any root at the sample. -/
theorem path_mc (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {w : SepWit} {E : PQ}
    {gs : List Gap} (hw : ac4Gaps Ib1 w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℂ}
    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong Ib1.C (g.set E) Y ∧ ∃ F : ℝ → ℂ, ∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t) t := by
  obtain ⟨Y, hY, -, F, hF, -⟩ := interval_gap_MC Ib1_valid a h hw hg hc
  exact ⟨Y, hY, F, hF⟩

/-- **Path (AC4-MCN):** `dx/(3y² − 1)` on the same curve, a differential of the first kind: along every branch on
each gap, no elementary antiderivative. -/
theorem path_mcn (h : Risch.GC.C6c7.integrateMC Ib2 = .notElementary) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps Ib2 w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong Ib2.C (g.set E) Y) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn Ib2 Y z :=
  notElementary_gap_MC h hw hg hY

end Risch.Analytic.AC4.MCTests

#print axioms Risch.Analytic.AC4.interval_gap_MC
#print axioms Risch.Analytic.AC4.notElementary_gap_MC
#print axioms Risch.Analytic.AC4.real_interval_gap_MC
#print axioms Risch.Analytic.AC4.MCTests.path_mcr
#print axioms Risch.Analytic.AC4.MCTests.path_mc
#print axioms Risch.Analytic.AC4.MCTests.path_mcn
