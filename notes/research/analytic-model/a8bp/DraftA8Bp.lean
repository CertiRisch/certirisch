import Risch.Analytic.BranchSuper
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# ADR 0067 stage A8-B′ draft v1 (for sign-off): branches on plane curves

Definitions for sign-off: D-FB `fibreC` (the fibre polynomial `f(z, ·)` over `ℂ`), D-BA `BranchAlong` (a branch
continued along an open set of real points).

Statements for sign-off:
* **A8-B′-P** `branch_of_simple_root`: at `z₀`, through each simple root `c` of `f(z₀, ·)`, an analytic function `Y`
  with `Y z₀ = c` and `f(z, Y z) = 0` near `z₀`; its germ is a branch (D-Br).
* **A8-B′-Pn** `branches_of_separable`: if `f(z₀, ·)` is separable, there are exactly `n` branches at `z₀`, pairwise
  distinct, one through each root, and every branch is one of them.
* **A8-B′-R** `realization_of_separable`: a realization (`AlgReal`) at every such point.
* **A8-B′-J** `branch_along`: on an open interval `J` of real points where every fibre is separable, through each root
  `c` of `f(t₀, ·)` (`t₀ ∈ J`), one function analytic at every point of `J`, with `Y t₀ = c` and `f(z, Y z) = 0` near
  every point of `J`.

Proofs are `sorry` in this draft (the plan is in ADR 0067 §20.9). The two Mathlib facts the plan rests on are checked
in `Probe1.lean`, `Probe2.lean` (§20.8).
-/

open Polynomial Filter Topology
open scoped Differential ContDiff

noncomputable section

namespace Risch.Analytic.A8

open Risch Risch.Analytic Risch.AlgC Risch.GC

/-- **D-FB (for sign-off).** The fibre polynomial `f(z, ·) ∈ ℂ[y]`: the curve's polynomial with `x ↦ z`. Monic of degree
`C.n` (the curve is monic in `y`). -/
def fibreC (C : Curve) (z : ℂ) : ℂ[X] :=
  C.toPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z)

/-- **D-BA (for sign-off).** `Y` is a branch of `y` continued along the real set `J`: analytic at every point of `J`,
and `f(z, Y z) = 0` near every point of `J`. -/
def BranchAlong (C : Curve) (J : Set ℝ) (Y : ℂ → ℂ) : Prop :=
  ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), (fibreC C z).eval (Y z) = 0

variable (z₀ : ℂ)

/-- The germ of an analytic solution is a branch (the bridge from `fibreC` to D-Br's `curveEval`). -/
theorem curveBranch_of_eventually {inp : AlgInput} {Y : ℂ → ℂ} (hY : AnalyticAt ℂ Y z₀)
    (h : ∀ᶠ z in 𝓝 z₀, (fibreC inp.C z).eval (Y z) = 0) :
    CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) := by
  sorry

/-- **A8-B′-P.** Through a simple root of the fibre, an analytic branch (the implicit function at order `ω`). -/
theorem branch_of_simple_root (inp : AlgInput) {c : ℂ} (hc : (fibreC inp.C z₀).IsRoot c)
    (hs : (derivative (fibreC inp.C z₀)).eval c ≠ 0) :
    ∃ Y : ℂ → ℂ, ∃ hY : AnalyticAt ℂ Y z₀, Y z₀ = c ∧
      (∀ᶠ z in 𝓝 z₀, (fibreC inp.C z).eval (Y z) = 0) ∧ CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) := by
  sorry

/-- **A8-B′-Pn.** If the fibre at `z₀` is separable, there are exactly `n` branches at `z₀`: pairwise distinct, and every
branch is one of them. -/
theorem branches_of_separable (inp : AlgInput) (hv : inp.C.Valid = true) (hsep : (fibreC inp.C z₀).Separable) :
    ∃ Ys : Fin inp.C.n → M z₀, Function.Injective Ys ∧ (∀ i, CurveBranch z₀ inp (Ys i)) ∧
      ∀ W : M z₀, CurveBranch z₀ inp W → ∃ i, W = Ys i := by
  sorry

/-- **A8-B′-R.** A realization of the curve in the germ field at every point with a separable fibre. -/
theorem realization_of_separable (inp : AlgInput) (hv : inp.C.Valid = true) (hsep : (fibreC inp.C z₀).Separable) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) := by
  sorry

/-- **A8-B′-J.** Along an open interval of real points with separable fibres, a branch through each root continues. -/
theorem branch_along (inp : AlgInput) (hv : inp.C.Valid = true) (J : Set ℝ) (hJo : IsOpen J)
    (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℂ}
    (hc : (fibreC inp.C t₀).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c := by
  sorry

/-- Each point of a continued branch carries a branch germ (D-Br). -/
theorem curveBranch_of_along {inp : AlgInput} {J : Set ℝ} {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y) {t : ℝ}
    (ht : t ∈ J) : CurveBranch (t : ℂ) inp (mk (t : ℂ) Y (hY t ht).1.meromorphicAt) :=
  curveBranch_of_eventually (t : ℂ) (hY t ht).1 (hY t ht).2

end Risch.Analytic.A8

/-! ## Sanity tests and controls (draft) -/

namespace Risch.Analytic.A8.Tests

open Risch Risch.Analytic Risch.Analytic.A8 Risch.AlgC Risch.GC Polynomial

/-- `y³ − 3y + x = 0` (`Δ = 27(4 − x²)`): separable fibres on `(−2, 2)`. -/
def Ccub : Curve := ⟨3, [CompPoly.CPolynomial.X, -3, 0]⟩

theorem fibreC_Ccub (z : ℂ) : fibreC Ccub z = Polynomial.X ^ 3 - 3 * Polynomial.X + Polynomial.C z := by
  sorry

theorem Ccub_sep {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2) : (fibreC Ccub t).Separable := by
  sorry

/-- Control: at `x = 2` the fibre `y³ − 3y + 2 = (y − 1)²(y + 2)` is not separable. -/
theorem Ccub_not_sep : ¬ (fibreC Ccub 2).Separable := by
  sorry

end Risch.Analytic.A8.Tests
