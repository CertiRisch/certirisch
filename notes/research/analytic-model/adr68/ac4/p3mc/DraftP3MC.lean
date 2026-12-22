import Risch.Analytic.Coverage4c
import Risch.Analytic.Coverage4d
import Risch.Analytic.SepWitProd

/-!
# ADR 0068 AC-4 P3-MC (draft): the user's readings for `integrateMC`'s answers

P3's four statements (`Coverage4c.lean`: P3-3, P3-3N, P3-12, P3-12N) with C6c-7's run `integrateMC` in place of
C7a's `runC7a`. Their hypotheses on the user's input (`toXY`, `inpOf3`, `checkSrc3`; `rOfXY`, `monicModel`) and
their conclusions are P3's, unchanged; only the run differs, and its soundness is `integrateMC_holds`
(C6c-7-T `completeOn_MC`), which covers genus `≥ 1` through `integrateMC1`.
-/

open Polynomial Filter Topology
open scoped Differential

namespace Risch.Analytic.AC4.P3

open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.G0 Risch.GCRoute
  CompPoly

/-- **P3-MC3 (form 3, `integral`).** -/
theorem real_reading_form3_MC {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (a : AlgAntider2)
    (ha : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    (∀ t ∈ g.set E, 0 < aAt p t) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  obtain ⟨-, hn, hC⟩ := form3_facts hi hs
  obtain ⟨hapos, Y, hY, hre, hYeq⟩ := form3_branch hn hC hw hg hpos
  obtain ⟨-, F, hF, hθ⟩ :=
    real_interval_gap a (fun Ck L _ _ _ _ _ _ _ R => ha ▸ integrateMC_holds inp Ck L R) hw hg hY hre
  exact ⟨hapos, Y, hY, hYeq, F, hF, form3_value hp hi hs hw hg hapos hYeq, fun θ hθ' => (hθ θ hθ').2⟩

/-- **P3-MC3N (form 3, `notElementary`).** -/
theorem notElementary_form3_MC {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true)
    (ha : Risch.GC.C6c7.integrateMC inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
      ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  obtain ⟨-, hn, hC⟩ := form3_facts hi hs
  obtain ⟨hapos, Y, hY, -, hYeq⟩ := form3_branch hn hC hw hg hpos
  exact ⟨Y, hY, hYeq, form3_value hp hi hs hw hg hapos hYeq,
    notElementary_gap (fun Ck L _ _ _ _ _ _ _ R => ha ▸ integrateMC_holds inp Ck L R) hw hg hY⟩

/-- **P3-MC12 (forms 1–2, `integral`).** -/
theorem real_reading_form12_MC {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : Risch.GC.C6c7.integrateMC inp = .integral a) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ}
    (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      ∃ Fn : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt Fn (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (Fn t₂ - realAlgFn a Y θ t₂) - (Fn t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  obtain ⟨y, hyc, hys, hyF, Y, hY, hre, hYa, hv⟩ := form12_branch hr hm hw hg haF hc
  obtain ⟨-, Fn, hFn, hθ⟩ :=
    real_interval_gap a (fun Ck L _ _ _ _ _ _ _ R => ha ▸ integrateMC_holds inp Ck L R) hw hg hY hre
  exact ⟨y, hyc, hys, hyF, Y, hY, hYa, Fn, hFn, hv, fun θ hθ' => (hθ θ hθ').2⟩

/-- **P3-MC12N (forms 1–2, `notElementary`).** -/
theorem notElementary_form12_MC {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF))
    (ha : Risch.GC.C6c7.integrateMC inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ} (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧
        ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by
  obtain ⟨y, hyc, hys, hyF, Y, hY, -, hYa, hv⟩ := form12_branch hr hm hw hg haF hc
  exact ⟨y, hyc, hys, hyF, Y, hY, hYa, hv,
    notElementary_gap (fun Ck L _ _ _ _ _ _ _ R => ha ▸ integrateMC_holds inp Ck L R) hw hg hY⟩

end Risch.Analytic.AC4.P3

/-! ## Tests (draft) -/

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

-- `integrateMC` answers both; C7a's run and milestones 3 and 4 refuse both (genus 1: `integrateMC1`'s answers)
#guard infoMC Fcb rI == some ("integral", "refused", "refused", "refused", 1, [-62 / 27, 0, 62 / 27])
#guard infoMC Fcb rN == some ("notElementary", "refused", "refused", "refused", 1, [-62 / 27, 0, 62 / 27])

theorem evalXY_Fcb (t c : ℝ) : evalXY Fcb t c = c ^ 3 - c - t ^ 2 := by
  simp [evalXY, Fcb, pq, toR, List.range_succ, List.getD]
  ring

/-- **Path (P3-MC12):** `2x/(3y² − 1)` on `y³ − y = x²` (monic, `a_F = 1`), answered `integral` by `integrateMC`
only: through each real root at each gap's sample, a continuous real `y` on the gap with `y³ − y = t²`, the branch is
`y` itself, and a real antiderivative of the integrand along it, wherever the integrand is defined. -/
theorem path_cb {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcb rI = some (rNum, rDen)) {inp : AlgInput}
    {aF : PQ} (hm : monicModel Fcb rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : Risch.GC.C6c7.integrateMC inp = .integral a)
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
    real_reading_form12_MC hr hm a ha hw hg (fun t _ => by rw [h1]; exact one_ne_zero) hc
  refine ⟨y, hys, fun t ht => ?_, Y, hY, fun t ht => by rw [hYa t ht, h1, one_mul], Fn, hFn, fun t ht hd => ?_⟩
  · have := hyF t ht
    rw [evalXY_Fcb] at this
    linarith
  · rw [hv t ht hd]
    simp [rI, d3, XYExpr.eval]
    left; ring

/-- **Path (P3-MC12N):** `1/(3y² − 1)` on the same curve (a differential of the first kind), answered
`notElementary` by `integrateMC` only: along the real branch through each real root at each gap's sample, no function
elementary on the gap is an antiderivative. -/
theorem path_cbN {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcb rN = some (rNum, rDen)) {inp : AlgInput}
    {aF : PQ} (hm : monicModel Fcb rNum rDen = some (inp, aF))
    (ha : Risch.GC.C6c7.integrateMC inp = .notElementary)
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
    notElementary_form12_MC hr hm ha hw hg (fun t _ => by rw [h1]; exact one_ne_zero) hc
  refine ⟨y, hys, fun t ht => ?_, Y, hY, fun t ht => by rw [hYa t ht, h1, one_mul], hne⟩
  have := hyF t ht
  rw [evalXY_Fcb] at this
  linarith

end Risch.Analytic.AC4.P3.MCTests

#print axioms Risch.Analytic.AC4.P3.real_reading_form3_MC
#print axioms Risch.Analytic.AC4.P3.notElementary_form3_MC
#print axioms Risch.Analytic.AC4.P3.real_reading_form12_MC
#print axioms Risch.Analytic.AC4.P3.notElementary_form12_MC
#print axioms Risch.Analytic.AC4.P3.MCTests.path_cb
#print axioms Risch.Analytic.AC4.P3.MCTests.path_cbN
