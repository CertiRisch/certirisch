import Risch.Analytic.Elementary
import Risch.Build.Embed
import Risch.Tower.RegularIff
import Risch.Rational.LogDeriv

/-!
# ADR 0037 A1: NV2 and NV1 (the Gaussian), in hypothesis form

* **NV2** `gaussian_germ_realization`: at every `z₀ ∈ ℂ`, `x ↦ z`, `t ↦ e^{−z²}` is a differential
  ring hom from `ℚ(x)(e^{−x²})` (`Tg37`) into the germ field. Proved by ADR 0008's S3:
  `Build.exists_base` (the base), then `Build.extend_step` (the transcendence of `e^{−z²}` over
  `ℚ(z)`, and the lift commuting with `Tg37.D`), given `isRegular_Tg37`.
* **NV1** `gaussian_germ_not_elementary`: given `hg : risch Tg37 (Lvl.t 0) = .notElementary`, no
  elementary germ is an antiderivative of `e^{−z²}`, at any `z₀`. The hypothesis is discharged by
  the kernel-proved `gaussian_risch` in `Test/Kernel/ExitExamples.lean` (`Tg37 = Tg` by `rfl`);
  NV1 stays here in hypothesis form so that the mutation harness compiles it without a kernel run
  (re-review M-1, the lead 2026-11-17).

The regularity lemmas are copied from `Test/Kernel/ExitExamples.lean` (a test file, which the
library cannot import).
-/

open Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic

open Risch

/-! ## `ℚ(x)(e^{−x²})` is regular (copied from `Test/Kernel/ExitExamples.lean`) -/

namespace GaussReg

theorem hD0 (w : Lvl 0) : Frac.toRF (Tower.base.D w) = (Frac.toRF w)′ := by
  have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
      (Frac.toRF w) := Frac.toRF_derivation _ w
  rw [Frac.tpRF_C, map_one] at h1
  refine h1.trans ?_
  rw [← monomialDerivation_apply, monomialDerivation_one]
  rfl

theorem toRF_mul0 (a b : Lvl 0) : Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b := Frac.toRF_mul a b
theorem toRF_div0 (a b : Lvl 0) : Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b := Frac.toRF_div a b
theorem toRF_neg0 (a : Lvl 0) : Frac.toRF (-a) = -Frac.toRF a := Frac.toRF_neg a
theorem toRF_pow0 (a : Lvl 0) (k : ℕ) : Frac.toRF (a ^ k) = Frac.toRF a ^ k := Frac.toRF_npow a k
theorem toRF_int0 (n : ℤ) : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n

/-- A nonzero polynomial of `ℚ(x)` is not `n·Dv/v`. -/
theorem not_isLogDerivRadical_poly (b : Lvl 0) (r : Polynomial ℚ) (hr : r ≠ 0)
    (hb : Frac.toRF (Tower.base.D b) = algebraMap (Polynomial ℚ) (RatFunc ℚ) r) :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ IsLogDerivRadical (Tower.base.D b) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) hr
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have h' : Frac.toRF ((n : Lvl 0) * Tower.base.D b) = Frac.toRF (Tower.base.D v / v) :=
    congrArg Frac.toRF h
  rw [toRF_mul0, toRF_int0, hb, toRF_div0, hD0] at h'
  exact h'

theorem toRF_x : Frac.toRF (Lvl.x 0) = RatFunc.X := by erw [Frac.toRF_X]

/-- `D(−x²) = −2x`. -/
theorem D_neg_x2 : Frac.toRF (Tower.base.D (-(Lvl.x 0) ^ 2)) =
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (-2) * Polynomial.X) := by
  rw [hD0, toRF_neg0, toRF_pow0, toRF_x]
  rw [Derivation.map_neg, Derivation.leibniz_pow, deriv_X]
  simp only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, smul_eq_mul, nsmul_eq_mul]
  rw [map_neg, map_ofNat]
  norm_num

end GaussReg

/-! ## NV2 and NV1 (review M-1; re-review M-1). At the build: in `Risch/Analytic/`, NV1 in
hypothesis form (`hg`), so the mutation harness compiles it without a kernel run. Only
`gaussian_germ_not_elementary z₀ gaussian_risch` goes in `Test/Kernel/ExitExamples.lean`, beside
`gaussian_risch` (`Tg37 = Tg` by `rfl`). -/

/-- The Gaussian tower `ℚ(x)(e^{−x²})` (`Test/Kernel/ExitExamples.lean`'s `Tg`). -/
def Tg37 : Tower 1 := Tower.base.snoc (.exp (-(Lvl.x 0) ^ 2))

/-- The germ of `e^{−z²}`. -/
def gaussG (z₀ : ℂ) : M z₀ :=
  mk z₀ (fun z => Complex.exp (-z ^ 2))
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-z ^ 2)) z₀).meromorphicAt

/-- `ℚ(x)(e^{−x²})` is regular (`isRegular_Tg` in `Test/Kernel/ExitExamples.lean`). -/
theorem isRegular_Tg37 : IsRegularTower Tg37 :=
  IsRegularTower.base.snoc_exp
    (GaussReg.not_isLogDerivRadical_poly _ _ (mul_ne_zero (by norm_num) Polynomial.X_ne_zero)
      GaussReg.D_neg_x2)

theorem gaussG_ne_zero (z₀ : ℂ) : gaussG z₀ ≠ 0 :=
  mk_ne_zero z₀ (by fun_prop) (Complex.exp_ne_zero _)

/-- `(e^{−z²})′ = (−z²)′·e^{−z²}`. -/
theorem gaussG_deriv (z₀ : ℂ) : (gaussG z₀)′ = (-(X z₀) ^ 2)′ * gaussG z₀ := by
  have hX2 : -(X z₀) ^ 2 = mk z₀ (fun z => -z ^ 2) (by fun_prop : AnalyticAt ℂ
      (fun z : ℂ => -z ^ 2) z₀).meromorphicAt := by
    rw [X, mk_pow, mk_neg]; rfl
  rw [hX2, gaussG, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
  refine Filter.Eventually.of_forall fun z => ?_
  have h1 : HasDerivAt (fun z : ℂ => -z ^ 2) (-(2 * z)) z := by
    have := (hasDerivAt_pow 2 z).neg
    convert this using 1
    simp
  rw [Pi.mul_apply, (h1.cexp).deriv, h1.deriv]
  ring

/-- **NV2 (the Gaussian tower's germ realization).** At every `z₀ ∈ ℂ`, `x ↦ z`, `t ↦ e^{−z²}`
is a differential ring hom from `ℚ(x)(t)` into the germ field. *Plan (re-review L-3):*
* *the base:* `Build.exists_base (X z₀) (X_deriv z₀)` gives `φ₀ : Lvl 0 →+* M z₀`, `x ↦ X`,
  commuting with `Tower.base.D` (`X` transcendental over `ℚ` is proved inside it);
* *the transcendence of `gaussG` over `ℚ(z)`:* as `NLM.Core.theta_transcendental` (`θ′ = qθ`,
  `q ∈ ℚ`), by `s3_exp_core`, with `β = φ₀(−2x)` in place of `q`, refuted by regularity as in
  `isRegular_Tg` (`not_isLogDerivRadical_poly`);
* *the lift:* `NLM.Core.exists_lift1` lifts a transcendental `y` with `y′ = tp(y)` to
  `ψ : Lvl 1 →+* M z₀` commuting with `Frac.derivation tp`. The remaining link: `Tg37.D` on
  `Lvl 1` is `Frac.derivation tp` for `tp = C(D(−x²))·X`. ADR 0008's S3 `Build.extend_step`
  packages the transcendence and the lift for `Tower.snoc` and concludes with `(T.snoc s).D`
  itself, given `IsRegularTower Tg37` (a copy of `isRegular_Tg`) and `StepLaw` (`gaussG ≠ 0`,
  `gaussG′ = φ₀(D(−x²))·gaussG`), so the build takes that route.* -/
theorem gaussian_germ_realization (z₀ : ℂ) :
    ∃ ρ : Lvl 1 →+* M z₀, (∀ a, ρ (Tg37.D a) = (ρ a)′) ∧ ρ (Lvl.t 0) = gaussG z₀ := by
  obtain ⟨φ, hφ, hx⟩ := Build.exists_base (X z₀) (X_deriv z₀)
  obtain ⟨ψ, hψD, -, hψt⟩ := Build.extend_step Tower.base (.exp (-(Lvl.x 0) ^ 2)) isRegular_Tg37
    φ hφ (gaussG z₀) ⟨gaussG_ne_zero z₀, by rw [hφ, map_neg, map_pow, hx, gaussG_deriv]⟩
  exact ⟨ψ, hψD, hψt⟩

/-- **NV1 (D2 is not vacuous; the first analytic non-elementarity theorem).** At every
`z₀ ∈ ℂ`, no elementary germ is an antiderivative of `e^{−z²}`. *At the build:*
`risch_notElementary_germ Tg (Lvl.t 0) gaussian_risch ρ hρ` with NV2's `ρ`. -/
theorem gaussian_germ_not_elementary (z₀ : ℂ) (hg : risch Tg37 (Lvl.t 0) = .notElementary) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = gaussG z₀ := by
  obtain ⟨ρ, hρ, ht⟩ := gaussian_germ_realization z₀
  rw [← ht]
  exact risch_notElementary_germ Tg37 (Lvl.t 0) hg ρ hρ

end Risch.Analytic
