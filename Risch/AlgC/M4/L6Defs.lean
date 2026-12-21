import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Risch.Lint.DroppedHyp

/-!
# ADR 0062: Lemma 6′ (statements signed off provisionally, 2026-12-08, as internal statements; proofs in progress)

Lemma 6′ (§2.2, the tube norm at a moving centre). Setting: `F ∈ ℤ_p[x][y]` monic in `y`, smooth over `ℂ_p`;
`R_j ∈ ℤ_p⟦t⟧[y]` the Hensel factors of `F(x_A + t, y)` (Lemma 5's conclusion, taken as hypotheses here);
`N_j(a) = Res_y(R_j, a(x_A + t, y))`. For `t₀ ∈ ℂ_p` with `‖t₀‖ < 1`, the points of the curve over
`x = x_A + t₀` in tube `j` are `(x_A + t₀, η)` for the roots `η` of `R_j(t₀, ·)`.

**Point by point** (the lead, 2026-12-08): the order of a function at a point `P` is read through a local
parametrization of the curve at `P` (`ParAt`: it starts at `P`, lies on the curve, has nonzero velocity), and the
statements are per point:
* S3: the re-centred `R_j` splits into one local factor per point, and each factor's norm has `u`-order `ord_P(a)`;
* S4: the multiplicity of `η` as a root of `R_j(t₀, ·)` is `e_P`, the order of `X(v) − x₀`;
* S5: `ord_{t₀} N_j(a) = Σ_P ord_P(a)` over the points of tube `j` over `t₀`;
* S7, S8: a parametrization exists at every point, and `ord_P` does not depend on which one is used.

Definitions M4-D1 to M4-D9; statements M4-L6′-S1 to S8. No definition uses `Classical.choice` beyond Mathlib's.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- **M4-D1.** `ℤ_p → ℂ_p`. -/
noncomputable abbrev jz : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

/-- **M4-D2.** A bivariate polynomial `a(x, y) = Σ_k a_k(x)·yᵏ` over `ℤ_p`: the outer variable is `y`. -/
abbrev Biv (p : ℕ) [Fact p.Prime] := Polynomial (Polynomial ℤ_[p])

/-- **M4-D3.** `a(x_A + t, y)`, with coefficients in `ℤ_p⟦t⟧`. -/
noncomputable def shiftT (xA : ℤ_[p]) (a : Biv p) : (PowerSeries ℤ_[p])[X] :=
  a.map (coeToPowerSeries.ringHom.comp (compRingHom (X + C xA)))

/-- **M4-D3′.** `a(x₀ + u, y)` over `ℂ_p`, with coefficients in `ℂ_p⟦u⟧`. -/
noncomputable def shiftC (x₀ : ℂ_[p]) (a : Biv p) : (PowerSeries ℂ_[p])[X] :=
  a.map (coeToPowerSeries.ringHom.comp ((compRingHom (X + C x₀)).comp (mapRingHom jz)))

/-- **M4-D4.** The tube norm `N_R(a) = Res_y(R, a(x_A + t, y))` (Mathlib's `resultant`, default degrees). -/
noncomputable def tubeNorm (R : (PowerSeries ℤ_[p])[X]) (xA : ℤ_[p]) (a : Biv p) : PowerSeries ℤ_[p] :=
  resultant R (shiftT xA a)

/-- **M4-D5.** Re-centring at `t₀`: the coefficient of `uᵏ` in `f(t₀ + u)` is `Σₙ aₙ·C(n, k)·t₀ⁿ⁻ᵏ`. -/
noncomputable def recentre (t₀ : ℂ_[p]) (f : PowerSeries ℤ_[p]) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun k => ∑' n, jz (PowerSeries.coeff n f) * (n.choose k : ℂ_[p]) * t₀ ^ (n - k)

/-- **M4-D6.** The order of `f` at `t₀`: the `u`-adic order of `f(t₀ + u)`. -/
noncomputable def orderAt (t₀ : ℂ_[p]) (f : PowerSeries ℤ_[p]) : ℕ∞ := (recentre t₀ f).order

/-- **M4-D7.** A polynomial over `ℤ_p⟦t⟧`, re-centred at `t₀` coefficientwise, and its value at `t = t₀`. -/
noncomputable def recentreP (t₀ : ℂ_[p]) (R : (PowerSeries ℤ_[p])[X]) : (PowerSeries ℂ_[p])[X] :=
  ∑ i ∈ R.support, monomial i (recentre t₀ (R.coeff i))

/-- **M4-D7′.** `R(t₀, ·) ∈ ℂ_p[y]`. -/
noncomputable def evalP (t₀ : ℂ_[p]) (R : (PowerSeries ℤ_[p])[X]) : ℂ_[p][X] :=
  ∑ i ∈ R.support, monomial i (PowerSeries.constantCoeff (recentre t₀ (R.coeff i)))

/-- **M4-D8.** `a(X(v), Y(v))` for power series `X, Y` over `ℂ_p`; and `a(x₀, η)`. -/
noncomputable def evalSer (a : Biv p) (Xs Ys : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p] :=
  (a.map (eval₂RingHom (PowerSeries.C.comp jz) Xs)).eval Ys

/-- **M4-D8′.** -/
noncomputable def evalPt (a : Biv p) (x₀ η : ℂ_[p]) : ℂ_[p] :=
  (a.map (eval₂RingHom jz x₀)).eval η

/-- **M4-D9.** A local parametrization of the curve `F = 0` at `(x₀, η)`: it starts there, lies on the curve,
and has nonzero velocity. At a smooth point it is a local parameter's inverse, so `ord_P(a)` is the `v`-order of
`a(X(v), Y(v))` (S8: independent of the choice). -/
def ParAt (F : Biv p) (x₀ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) : Prop :=
  PowerSeries.constantCoeff Xs = x₀ ∧ PowerSeries.constantCoeff Ys = η ∧ evalSer F Xs Ys = 0 ∧
    (PowerSeries.coeff 1 Xs ≠ 0 ∨ PowerSeries.coeff 1 Ys ≠ 0)

/-- **M4-D10′.** `∂a/∂x`, coefficientwise in `y`. -/
noncomputable def derivX (a : Biv p) : Biv p := ∑ i ∈ a.support, monomial i (derivative (a.coeff i))

/-- **M4-D10.** The affine curve `F = 0` is smooth over `ℂ_p` (from H4, §2.1). `derivX F` is `∂F/∂x`,
`derivative F` is `∂F/∂y`. -/
def SmoothCp (F : Biv p) : Prop :=
  ∀ x₀ η : ℂ_[p], evalPt F x₀ η = 0 →
    evalPt (derivX F) x₀ η ≠ 0 ∨ evalPt (derivative F) x₀ η ≠ 0

/-- **M4-D11.** Reduction of `R ∈ ℤ_p⟦t⟧[y]` mod `(p, t)`, into `𝔽_p[y]`. -/
noncomputable def redPT (R : (PowerSeries ℤ_[p])[X]) : (ZMod p)[X] :=
  R.map (PadicInt.toZMod.comp PowerSeries.constantCoeff)

end Risch.AlgC.M4
