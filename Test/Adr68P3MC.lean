import Risch.Analytic.Coverage4c
import Risch.Analytic.SepWitProd

/-!
# ADR 0068 AC-4 P3 at genus ≥ 1 (§17.15, option A): P3's signed readings cover the tool's genus-1 answers

The tool calls `runC7a`, which since C7a's switch (248385607) is `integrateMC` by definition (`runC7a_eq_integrateMC`).
So P3's signed statements on `runC7a` (`real_reading_form12`, `notElementary_form12`, and form 3's) read every answer
the tool gives, class C's genus ≥ 1 answers (`integrateMC1`'s until removed in ADR 0065 §28.59) included; P3-MC's statements on `integrateMC` are superseded and not
built. Path tests on the genus-1 curve `y³ − y = x²` (`2x/(3y² − 1)`: `integral`; `1/(3y² − 1)`: `notElementary`),
and the agreement of `runC7a` with `integrateMC` on P3's form-3 entries.
-/

open Polynomial Filter Topology
open scoped Differential

namespace Risch.Analytic.AC4.P3.MCTests

open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.G0 Risch.GCRoute
  CompPoly Risch.Analytic.AC4.P3

def pq (l : List ℚ) : PQ := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum

def tag {inp : AlgInput} : AlgResult2 inp → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"

/-- `y³ − y − x²` (C6c-7's probe curve `Cb`, genus 1). -/
def Fcb : List PQ := [pq [0, 0, -1], pq [-1], 0, 1]
/-- `3y² − 1`. -/
def d3 : XYExpr := .add (.mul (.rat 3) (.pow .y 2)) (.rat (-1))
/-- `y′ = 2x/(3y² − 1)`: its antiderivative is `y`. -/
def rI : XYExpr := .mul (.mul (.rat 2) .x) (.inv d3)
/-- `1/(3y² − 1)`: a differential of the first kind. -/
def rN : XYExpr := .inv d3

def infoMC (F : List PQ) (r : XYExpr) : Option (String × String × String × String × PQ × List ℚ) := do
  let (rN, rD) ← rOfXY F r
  let (inp, aF) ← monicModel F rN rD
  let (_, gs) ← ac4GapsOf inp
  pure (tag (Risch.GC.C6c7.integrateMC inp), tag (runC7a inp), tag (Risch.AlgC.M3.integrateM3 inp),
    tag (Risch.AlgC.M4.P8.integrateM4 inp), aF, gs.map (·.sample))

-- Since C7a's switch (248385607, ADR 0065 §29.15) `runC7a` is `integrateMC` by definition (`runC7a_eq_integrateMC`),
-- so the run the tool calls answers both; milestones 3 and 4 still refuse both (genus 1: class C's run's answers).
-- Rule 14 (ADR 0068 §17.15): `runC7a` on these inputs went from `refused` to `integral` / `notElementary`.
#guard infoMC Fcb rI == some ("integral", "integral", "refused", "refused", 1, [-62 / 27, 0, 62 / 27])
#guard infoMC Fcb rN == some ("notElementary", "notElementary", "refused", "refused", 1, [-62 / 27, 0, 62 / 27])

/-! ### Agreement on P3's form-3 entries (`e13`, `1/√(x³ − x)`) -/

def e13 : Expr :=
  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))
    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3))))
/-- `1/√(x³ − x)`. -/
def eE1 : Expr := .exp (.mul (.rat (-1 / 2)) (.log (.add (.zpow .x 3) (.neg .x))))

/-- The run the tool calls and `integrateMC` on a form-3 input. -/
def cmpRun (e : Expr) : Option (String × String) := do
  let p ← toXY e
  let inp ← inpOf3 p
  pure (tag (runC7a inp), tag (Risch.GC.C6c7.integrateMC inp))

#guard cmpRun e13 == some ("integral", "integral")
#guard cmpRun eE1 == some ("notElementary", "notElementary")

theorem evalXY_Fcb (t c : ℝ) : evalXY Fcb t c = c ^ 3 - c - t ^ 2 := by
  simp [evalXY, Fcb, pq, toR, List.range_succ, List.getD]
  ring

/-- **Path (P3-12 at genus 1):** `2x/(3y² − 1)` on `y³ − y = x²` (monic, `a_F = 1`), answered `integral` by `runC7a`
(through class C's run at genus ≥ 1): through each real root at each gap's sample, a continuous real `y` on the gap with
`y³ − y = t²`, the branch is
`y` itself, and a real antiderivative of the integrand along it, wherever the integrand is defined. -/
theorem path_cb_runC7a {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcb rI = some (rNum, rDen)) {inp : AlgInput}
    {aF : PQ} (hm : monicModel Fcb rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : runC7a inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : evalXY Fcb ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 3 - y t = t ^ 2) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧
      ∃ Fn : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt Fn (gFn inp Y t).re t) ∧
        ∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) rI → (gFn inp Y t).re = 2 * t * (3 * y t ^ 2 - 1)⁻¹ := by
  have haF : aF = 1 := by
    have := (monicModel_spec hm).2.1
    rw [this]; rfl
  subst haF
  have h1 : ∀ t : ℝ, (toR (1 : PQ)).eval t = 1 := fun t => by simp [toR]
  obtain ⟨y, -, hys, hyF, Y, hY, hYa, Fn, hFn, hv, -⟩ :=
    real_reading_form12 hr hm a ha hw hg (fun t _ => by rw [h1]; exact one_ne_zero) hc
  refine ⟨y, hys, fun t ht => ?_, Y, hY, fun t ht => by rw [hYa t ht, h1, one_mul], Fn, hFn, fun t ht hd => ?_⟩
  · have := hyF t ht
    rw [evalXY_Fcb] at this
    linarith
  · rw [hv t ht hd]
    simp [rI, d3, XYExpr.eval]
    left; ring

/-- **Path (P3-12N at genus 1):** `1/(3y² − 1)` on the same curve (a differential of the first kind), answered
`notElementary` by `runC7a` (through class C's run at genus ≥ 1): along the real branch through each real root at each gap's
sample, no function
elementary on the gap is an antiderivative. -/
theorem path_cbN_runC7a {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcb rN = some (rNum, rDen)) {inp : AlgInput}
    {aF : PQ} (hm : monicModel Fcb rNum rDen = some (inp, aF))
    (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : evalXY Fcb ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 3 - y t = t ^ 2) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by
  have haF : aF = 1 := by
    have := (monicModel_spec hm).2.1
    rw [this]; rfl
  subst haF
  have h1 : ∀ t : ℝ, (toR (1 : PQ)).eval t = 1 := fun t => by simp [toR]
  obtain ⟨y, -, hys, hyF, Y, hY, hYa, -, hne⟩ :=
    notElementary_form12 hr hm ha hw hg (fun t _ => by rw [h1]; exact one_ne_zero) hc
  refine ⟨y, hys, fun t ht => ?_, Y, hY, fun t ht => by rw [hYa t ht, h1, one_mul], hne⟩
  have := hyF t ht
  rw [evalXY_Fcb] at this
  linarith

end Risch.Analytic.AC4.P3.MCTests

#print axioms Risch.Analytic.AC4.P3.MCTests.path_cb_runC7a
#print axioms Risch.Analytic.AC4.P3.MCTests.path_cbN_runC7a
