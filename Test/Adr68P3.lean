import Risch.Analytic.Coverage4c
import Risch.Analytic.SepWitProd

/-!
# ADR 0068 AC-4 P3: sanity tests and path tests (§17.9)

- **Form 3, `integral`:** `e13 = x⁶·(1 − x³)^(1/3)/((1 − x³)(1 + x³))` (C7a's form-3 entry) flows through `toXY`,
  `inpOf3`, `checkSrc3`, `runC7a` (`integral`) and the producer's gaps; three gaps, split at `x = ±1`. `a = 1 − x³` is
  positive at the samples `−3` and `0` (P3-3 applies there) and negative at `3` (`x > 1`, where `p < 0`: form 3 covers
  only `p > 0`, the lead's decision, §17.1 (1)).
- **Form 3, `notElementary`:** `1/√(x³ − x)`: four gaps; `a = x³ − x > 0` at the samples `−3/8` and `5/2` (P3-3N).
- **Forms 1–2:** `x·y` on `y³ = x + 1` (monic, `a_F = 1`, so P3-12's `a_F ≠ 0` is discharged); `y/x` on `x·y² = 1`
  (non-monic, `a_F = x`): the gaps are `(−∞, 0)` and `(0, ∞)` (`0` is a root of `E`), and only the second has a real
  `y` at its sample (`y² = 1/2` at `2`, `y² = −1/2` at `−2`).
- **Sanity (D-P3f, `realExpLog`):** `evalXY` reads `y³ − x − 1` as written; the real structure's `exp`/`log` are
  Mathlib's.
-/

open Risch Risch.G0 Risch.Build Risch.Route Risch.C7a Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.Analytic
  Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.Analytic.AC4.P3 Risch.Interval
  Risch.Sturm CompPoly Polynomial Filter Topology

namespace Risch.Analytic.AC4.P3.Tests

def pq (l : List ℚ) : PQ := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum

def tag {inp : AlgInput} : AlgResult2 inp → String
  | .integral _ => "integral"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

/-! ## Form 3 -/

def e13 : Expr :=
  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))
    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3))))
/-- `1/√(x³ − x)`. -/
def eE1 : Expr := .exp (.mul (.rat (-1 / 2)) (.log (.add (.zpow .x 3) (.neg .x))))

/-- The form-3 pipeline with the producer's gaps: the run's tag, and each gap's sample with `a` there. -/
def info3 (e : Expr) : Option (String × List (ℚ × ℚ)) := do
  let p ← toXY e
  let inp ← inpOf3 p
  if !checkSrc3 p inp then none
  let (_, gs) ← ac4GapsOf inp
  pure (tag (runC7a inp), gs.map fun g => (g.sample, p.a.1.num.eval g.sample / p.a.1.den.eval g.sample))

#guard info3 e13 = some ("integral", [(-3, 28), (0, 1), (3, -26)])
#guard info3 eE1 = some ("notElementary", [(-5 / 2, -105 / 8), (-3 / 8, 165 / 512), (3 / 8, -165 / 512),
  (5 / 2, 105 / 8)])

/-- **Path (P3-3):** `e13` on a computed gap where `a > 0` at the sample: the branch is `Q·a^(1/n)`, the integrand is
`e13`'s real value wherever `e13` is defined, and a real antiderivative exists on the whole gap. -/
theorem path_e13 {p : XYProblem} (hp : toXY e13 = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) (a : AlgAntider2) (ha : runC7a inp = .integral a) {E : PQ} {gs : List Gap}
    (hw : ac4GapsOf inp = some (E, gs)) {g : Gap} (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e13).DefinedAt (fun _ => 0) t →
        (gFn inp Y t).re = realValAt t e13) ∧
      ∃ F : ℝ → ℝ, ∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t := by
  obtain ⟨w, hw'⟩ : ∃ w, ac4Gaps inp w = some (E, gs) := by
    unfold ac4GapsOf at hw
    cases hsw : sepWitOf inp.C with
    | none => simp [hsw] at hw
    | some w => rw [hsw] at hw; exact ⟨w, hw⟩
  obtain ⟨-, Y, -, hY, F, hF, hv, -⟩ := real_reading_form3 hp hi hs a ha hw' hg hpos
  exact ⟨Y, hY, hv, F, hF⟩

/-- **Path (P3-3N):** `1/√(x³ − x)` on a computed gap where `a > 0` at the sample. -/
theorem path_eE1 {p : XYProblem} (hp : toXY eE1 = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) (ha : runC7a inp = .notElementary) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr eE1).DefinedAt (fun _ => 0) t →
        (gFn inp Y t).re = realValAt t eE1) ∧
      ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  obtain ⟨Y, -, -, hv, hne⟩ := notElementary_form3 hp hi hs ha hw hg hpos
  exact ⟨Y, hv, hne⟩

/-! ## Forms 1–2 -/

/-- `y³ − x − 1`. -/
def Fcub : List PQ := [pq [-1, -1], 0, 0, 1]
/-- `x·y² − 1` (non-monic: `a_F = x`). -/
def Fnm : List PQ := [pq [-1], 0, pq [0, 1]]

def info12 (F : List PQ) (r : XYExpr) : Option (String × PQ × List ℚ × Bool) := do
  let (rN, rD) ← rOfXY F r
  let (inp, aF) ← monicModel F rN rD
  let (E, gs) ← ac4GapsOf inp
  pure (tag (runC7a inp), aF, gs.map (·.sample), E.eval 0 == 0)

#guard info12 Fcub (.mul .x .y) = some ("integral", 1, [-3, 3], false)
#guard info12 Fnm (.mul .y (.inv .x)) = some ("integral", pq [0, 1], [-2, 2], true)

-- D-P3f reads `F` as written
example (t c : ℝ) : evalXY Fcub t c = c ^ 3 - t - 1 := by
  simp [evalXY, Fcub, pq, toR, List.range_succ, List.getD]
  ring

-- the real structure is Mathlib's `exp`/`log`
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.E (1 / 2 * realExpLog.Lg 4)) = 2 := by
  show Real.exp (1 / 2 * Real.log 4) = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  rw [show 1 / 2 * (2 * Real.log 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]

/-- **Path (P3-12, monic):** `x·y` on `y³ = x + 1`: `a_F = 1`, so the branch is `y` itself; through each real root
at each gap's sample, the integrand is `x·y` along it. -/
theorem path_cub {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcub (.mul .x .y) = some (rNum, rDen)) {inp : AlgInput}
    {aF : PQ} (hm : monicModel Fcub rNum rDen = some (inp, aF)) (a : AlgAntider2) (ha : runC7a inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : evalXY Fcub ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 3 = t + 1) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧
      ∀ t ∈ g.set E, (gFn inp Y t).re = t * y t := by
  have haF : aF = 1 := by
    have := (monicModel_spec hm).2.1
    rw [this]; rfl
  subst haF
  have h1 : ∀ t : ℝ, (toR (1 : PQ)).eval t = 1 := fun t => by simp [toR]
  obtain ⟨y, -, hys, hyF, Y, hY, hYa, -, -, hv, -⟩ :=
    real_reading_form12 hr hm a ha hw hg (fun t _ => by rw [h1]; exact one_ne_zero) hc
  refine ⟨y, hys, fun t ht => ?_, Y, hY, fun t ht => by rw [hYa t ht, h1, one_mul], fun t ht => ?_⟩
  · have := hyF t ht
    rw [show evalXY Fcub t (y t) = y t ^ 3 - t - 1 by
      simp [evalXY, Fcub, pq, toR, List.range_succ, List.getD]; ring] at this
    linarith
  · rw [hv t ht ⟨trivial, trivial⟩]; rfl

/-- **Path (P3-12, non-monic):** `y/x` on `x·y² = 1` (`a_F = x`, `Y = x·y`), on a gap avoiding `0`, through a real
root at the sample. -/
theorem path_nm {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fnm (.mul .y (.inv .x)) = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel Fnm rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : runC7a inp = .integral a) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) (h0 : ∀ t ∈ g.set E, t ≠ 0) {c : ℝ} (hc : evalXY Fnm ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = ((t * y t : ℝ) : ℂ)) ∧
      ∀ t ∈ g.set E, (gFn inp Y t).re = y t / t := by
  have haF : aF = pq [0, 1] := by
    have := (monicModel_spec hm).2.1
    rw [this]; rfl
  subst haF
  have hx : ∀ t : ℝ, (toR (pq [0, 1])).eval t = t := fun t => by simp [toR, pq, List.range_succ]
  obtain ⟨y, -, hys, -, Y, hY, hYa, -, -, hv, -⟩ :=
    real_reading_form12 hr hm a ha hw hg (fun t ht => by rw [hx]; exact h0 t ht) hc
  refine ⟨y, hys, Y, hY, fun t ht => by rw [hYa t ht, hx], fun t ht => ?_⟩
  rw [hv t ht ⟨trivial, trivial, h0 t ht⟩]
  show y t * t⁻¹ = y t / t
  rw [div_eq_mul_inv]

/-! ## Forms 1–2, `notElementary` (P3-12N) -/

/-- `y² − x³ + x` (monic, genus 1). -/
def Fell : List PQ := [pq [0, 1, 0, -1], 0, 1]
/-- `x·y² − x⁴ + 1` (non-monic: `a_F = x`; `Y = x·y` lies on `Y² = x⁵ − x`). -/
def Fnm3 : List PQ := [pq [1, 0, 0, 0, -1], 0, pq [0, 1]]
/-- `x·y² − x³ − 1`, where C7a answers `integral` for `1/y` (`(2/3)·asinh(x^(3/2))`) and `notElementary` for `y/x`. -/
def Fnm2 : List PQ := [pq [-1, 0, 0, -1], 0, pq [0, 1]]

#guard info12 Fell (.inv .y) = some ("notElementary", 1, [-5 / 2, -3 / 8, 3 / 8, 5 / 2], true)
#guard info12 Fnm3 (.inv .y) = some ("notElementary", pq [0, 1], [-5 / 2, -3 / 8, 3 / 8, 5 / 2], true)
-- honest controls: the same curve shape answered both ways; P3-12N's `ha` holds only for `y/x`
#guard info12 Fnm2 (.inv .y) = some ("integral", pq [0, 1], [-5 / 2, -3 / 8, 1], true)
#guard info12 Fnm2 (.mul .y (.inv .x)) = some ("notElementary", pq [0, 1], [-2, -1 / 2, 1], true)

/-- **Path (P3-12N, monic):** `1/y` on `y² = x³ − x`: through each real root at each gap's sample, the integrand is
`1/y` along the branch, and no function elementary on the gap is an antiderivative. -/
theorem path_ell {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fell (.inv .y) = some (rNum, rDen)) {inp : AlgInput}
    {aF : PQ} (hm : monicModel Fell rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : evalXY Fell ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 2 = t ^ 3 - t) ∧
    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧
      (∀ t ∈ g.set E, y t ≠ 0 → (gFn inp Y t).re = (y t)⁻¹) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by
  have haF : aF = 1 := by
    have := (monicModel_spec hm).2.1
    rw [this]; rfl
  subst haF
  have h1 : ∀ t : ℝ, (toR (1 : PQ)).eval t = 1 := fun t => by simp [toR]
  obtain ⟨y, -, hys, hyF, Y, -, hYa, hv, hne⟩ :=
    notElementary_form12 hr hm ha hw hg (fun t _ => by rw [h1]; exact one_ne_zero) hc
  refine ⟨y, hys, fun t ht => ?_, Y, fun t ht => by rw [hYa t ht, h1, one_mul], fun t ht h0 => ?_, hne⟩
  · have := hyF t ht
    rw [show evalXY Fell t (y t) = y t ^ 2 - t ^ 3 + t by
      simp [evalXY, Fell, pq, toR, List.range_succ, List.getD]; ring] at this
    linarith
  · rw [hv t ht ⟨trivial, h0⟩]; rfl

/-- **Path (P3-12N, non-monic):** `1/y` on `x·y² = x⁴ − 1` (`a_F = x`, `Y = x·y`), on a gap avoiding `0`. -/
theorem path_nm3 {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fnm3 (.inv .y) = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel Fnm3 rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) (h0 : ∀ t ∈ g.set E, t ≠ 0) {c : ℝ} (hc : evalXY Fnm3 ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧
    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, Y t = ((t * y t : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, y t ≠ 0 → (gFn inp Y t).re = (y t)⁻¹) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by
  have haF : aF = pq [0, 1] := by
    have := (monicModel_spec hm).2.1
    rw [this]; rfl
  subst haF
  have hx : ∀ t : ℝ, (toR (pq [0, 1])).eval t = t := fun t => by simp [toR, pq, List.range_succ]
  obtain ⟨y, -, hys, -, Y, -, hYa, hv, hne⟩ :=
    notElementary_form12 hr hm ha hw hg (fun t ht => by rw [hx]; exact h0 t ht) hc
  refine ⟨y, hys, Y, fun t ht => by rw [hYa t ht, hx], fun t ht hy => ?_, hne⟩
  rw [hv t ht ⟨trivial, hy⟩]; rfl

end Risch.Analytic.AC4.P3.Tests

#print axioms Risch.Analytic.AC4.P3.real_reading_form3
#print axioms Risch.Analytic.AC4.P3.notElementary_form3
#print axioms Risch.Analytic.AC4.P3.real_reading_form12
#print axioms Risch.Analytic.AC4.P3.notElementary_form12
#print axioms Risch.Analytic.AC4.P3.Tests.path_e13
#print axioms Risch.Analytic.AC4.P3.Tests.path_eE1
#print axioms Risch.Analytic.AC4.P3.Tests.path_cub
#print axioms Risch.Analytic.AC4.P3.Tests.path_nm
#print axioms Risch.Analytic.AC4.P3.Tests.path_ell
#print axioms Risch.Analytic.AC4.P3.Tests.path_nm3
