import Risch.C7a.AC4
import Risch.C7a.Run
import Risch.Analytic.Coverage4b
import Risch.Printed.Semantics

/-!
# ADR 0068 AC-4 P3: the interval readings read back to the user's `y` through C7a's forms (draft, not yet frozen)

Drafted against `main` + the `c7a` branch (C7a's lemmas (a)–(c), `toXY_g0_root`, `rOfXY_value`, frozen sha 140a28a4…).
Frozen for sign-off when `c7a` merges.

- **Form 3** (`p(x)^(k/n)`, `p > 0`, the tool's input reading): on a computed gap of `inpOf3 p` where `a = p.a > 0` at the
  sample, `a > 0` on the whole gap and AC-4's branch is `Y = Q·a^(1/n)` (`Q` the reduced denominator of `a`): the user's
  principal root scaled. The integrand there is the user's expression's real value wherever it is defined (F1's
  `DefinedAt`), and AC4-RF's real reading holds.
- **Forms 1–2** (`r(x, y) where F(x, y) = 0`, `RootOf`): on a gap avoiding the zeros of `a_F` (the leading coefficient),
  through a real root `c` of `F(sample, ·)`, a real branch `y` of `F` with `Y = a_F·y` AC-4's branch, and the value of
  `r(x, y)` as the integrand wherever `r` is defined (`XYDef`).
-/

noncomputable section

namespace Risch.Analytic.AC4.P3

open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.G0
open Polynomial Filter Topology

/-- **D-P3a.** `a = p.a` at a real point: `P(t)/Q(t)`. -/
def aAt (p : XYProblem) (t : ℝ) : ℝ := (toR p.a.1.num).eval t / (toR p.a.1.den).eval t

/-- **D-P3q.** `Q`, the reduced denominator of `a`, at a real point. -/
def qAt (p : XYProblem) (t : ℝ) : ℝ := (toR p.a.1.den).eval t

/-- **D-P3f.** A list of polynomials in `x` (coefficients in `y`) at a real point and a real `y`. -/
def evalXY (F : List PQ) (t c : ℝ) : ℝ := ((List.range F.length).map fun i => (toR (F.getD i 0)).eval t * c ^ i).sum

/-- **P3-3 (form 3).** -/
theorem real_reading_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (a : AlgAntider2) (ha : runC7a inp = .integral a)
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
  sorry

/-- **P3-3N (form 3, `notElementary`).** -/
theorem notElementary_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
      ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  sorry

/-- **P3-12 (forms 1–2).** -/
theorem real_reading_form12 {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : runC7a inp = .integral a) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ}
    (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      ∃ Fn : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt Fn (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (Fn t₂ - realAlgFn a Y θ t₂) - (Fn t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  sorry

end Risch.Analytic.AC4.P3
