import Risch.Analytic.Elementary
import Risch.DifferentialAlgebra.MonomialExt
import Risch.Monomial.Constants
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order

/-!
# ADR 0055 stage 2b-i (repair 1): `M(z₀)(ℓ)` with `ℓ′ = 1/(z − z₀)`

(Moved from `notes/decisions/0055-draft/s2b/LogExt.lean` for ADR 0063 step 2, unchanged.)

TB-S8's realization of a builder state needs a primitive of `φ(u)′/φ(u)` for every witness
generator `θ_u`. In the germ field `M z₀` there is none when `φ(u)` vanishes or has a pole at `z₀`
(ADR 0055, "Stage 2b: the plan's realization step fails at split pieces"). Repair 1 (the lead,
2026-11-28): realize into `L₁ = M(z₀)(ℓ)`, the primitive model with `ℓ′ = 1/(z − z₀)`
(`MonomialExt`).

* `not_deriv_eq_inv_sub`: `1/(z − z₀)` is not a derivative in `M z₀` (the circle integral of a
  derivative is `0`, that of `1/(z − z₀)` is `2πi`);
* `L1_constants`: so `L₁` has no new constants (Bronstein Thm 5.1.1,
  `modelNoNewConstants_of_primitive`), and its constants are `ℂ` (`constants`);
* `exists_log_L1`: every nonzero germ `f` has a logarithmic primitive in `L₁`: `f = (z − z₀)ᵐ·h`
  with `h` analytic and nonzero at `z₀`, and `m·ℓ + H` with `H′ = h′/h` (`exists_primitive_germ`).
-/

open Filter Topology Complex Polynomial
open scoped Differential

noncomputable section

namespace Risch.TB.LogExt

open Risch Risch.Analytic

variable (z₀ : ℂ)

/-- `z − z₀` as a germ. -/
def subG : M z₀ := mk z₀ (fun z => z - z₀) ((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀))

/-- `1/(z − z₀)` as a germ. -/
def invSubG : M z₀ :=
  mk z₀ (fun z => (z - z₀)⁻¹) ((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)).inv

theorem subG_mul_invSubG : subG z₀ * invSubG z₀ = 1 := by
  rw [subG, invSubG, mk_mul, mk_one, mk_eq_mk]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ z₀)
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hz)

theorem invSubG_eq : invSubG z₀ = (subG z₀)⁻¹ :=
  (eq_inv_of_mul_eq_one_right (subG_mul_invSubG z₀))

/-- **`1/(z − z₀)` is not a derivative of a meromorphic germ** (the residue argument, by circle
integrals). -/
theorem not_deriv_eq_inv_sub (g : M z₀) : g′ ≠ invSubG z₀ := by
  intro hg
  obtain ⟨g, hgm⟩ := g
  induction g using Germ.inductionOn with
  | h f =>
  have hf : MeromorphicAt f z₀ := hgm
  have he : deriv f =ᶠ[𝓝[≠] z₀] fun z => (z - z₀)⁻¹ := by
    have : (mk z₀ f hf)′ = invSubG z₀ := hg
    rw [deriv_mk, invSubG, mk_eq_mk] at this
    exact this
  have hev := (hf.eventually_analyticAt.and he)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set R := ε / 2 with hR
  have hR0 : 0 < R := by positivity
  have hsph : ∀ z ∈ Metric.sphere z₀ R, AnalyticAt ℂ f z ∧ deriv f z = (z - z₀)⁻¹ := by
    intro z hz
    have hzd : dist z z₀ = R := hz
    refine hball z ?_ ?_
    · show dist z z₀ < ε
      rw [hzd]; linarith
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h, dist_self] at hzd
      linarith
  have h0 : (∮ z in C(z₀, R), deriv f z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR0.le fun z hz =>
      (hsph z hz).1.differentiableAt.hasDerivAt.hasDerivWithinAt
  have h1 : (∮ z in C(z₀, R), deriv f z) = ∮ z in C(z₀, R), (z - z₀)⁻¹ :=
    circleIntegral.integral_congr hR0.le fun z hz => (hsph z hz).2
  rw [h1, circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hR0)] at h0
  have : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
  exact this h0

/-- **`L₁ = M(z₀)(ℓ)`, `ℓ′ = 1/(z − z₀)`.** -/
abbrev L1 : Type := MonomialExt (M z₀) (C (invSubG z₀))

/-- `ℓ`. -/
def ell : L1 z₀ := MonomialExt.t

theorem ell_deriv : (ell z₀)′ = algebraMap (M z₀) (L1 z₀) (invSubG z₀) := by
  rw [ell, MonomialExt.deriv_t, aeval_C]

/-- **`L₁` has no new constants**, so its constants are `ℂ`. -/
theorem L1_constants (y : L1 z₀) (hy : y′ = 0) : y ∈ Set.range (algebraMap ℂ (L1 z₀)) := by
  have hnc : ModelNoNewConstants (C (invSubG z₀)) :=
    modelNoNewConstants_of_primitive (invSubG z₀) (fun v hv => not_deriv_eq_inv_sub z₀ v hv)
  obtain ⟨m, rfl⟩ := hnc y hy
  have hm : m′ = 0 := by
    have hy' : (algebraMap (M z₀) (L1 z₀) m)′ = 0 := hy
    rw [DifferentialAlgebra.deriv_algebraMap] at hy'
    exact (algebraMap (M z₀) (L1 z₀)).injective (by rw [hy', map_zero])
  obtain ⟨c, rfl⟩ := constants z₀ m hm
  exact ⟨c, (IsScalarTower.algebraMap_apply ℂ (M z₀) (L1 z₀) c).symm⟩

theorem L1_const (c : ℂ) : (algebraMap ℂ (L1 z₀) c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ (M z₀) (L1 z₀), DifferentialAlgebra.deriv_algebraMap, const_deriv,
    map_zero]


/-! ## Logs of nonzero germs in `L₁` -/

theorem logDeriv_zpow' {R : Type*} [Field R] [Differential R] (a : R) (ha : a ≠ 0) (n : ℤ) :
    Differential.logDeriv (a ^ n) = n * Differential.logDeriv a := by
  cases n with
  | ofNat k => simp [Differential.logDeriv_pow]
  | negSucc k =>
    rw [zpow_negSucc, inv_eq_one_div, Differential.logDeriv_div 1 (a ^ (k + 1)) one_ne_zero (pow_ne_zero _ ha),
      Differential.logDeriv_one, Differential.logDeriv_pow]
    push_cast; ring

theorem subG_ne_zero : subG z₀ ≠ 0 := fun h => by
  have := subG_mul_invSubG z₀
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem logDeriv_subG : Differential.logDeriv (subG z₀) = invSubG z₀ := by
  have h1 : (subG z₀)′ = 1 := by
    rw [subG, deriv_mk, mk_one, mk_eq_mk]
    filter_upwards with z
    rw [deriv_sub_const, deriv_id'']
  rw [Differential.logDeriv, h1, one_div, invSubG_eq]

theorem subG_zpow (n : ℤ) :
    subG z₀ ^ n = mk z₀ (fun z => (z - z₀) ^ n)
      (((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)).zpow n) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    rw [subG, mk_pow, mk_eq_mk]
    filter_upwards with z
    simp
  | negSucc k =>
    rw [zpow_negSucc]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [subG, mk_pow, mk_mul, mk_one, mk_eq_mk]
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ z₀)
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hz))]

/-- **Every nonzero germ has a logarithmic primitive in `L₁`.** -/
theorem exists_log_L1 (f : M z₀) (hf : f ≠ 0) :
    ∃ y : L1 z₀, y′ = algebraMap (M z₀) (L1 z₀) (Differential.logDeriv f) := by
  obtain ⟨g, hgm⟩ := f
  induction g using Germ.inductionOn with
  | h g =>
  have hg : MeromorphicAt g z₀ := hgm
  have hf' : mk z₀ g hg ≠ 0 := hf
  have hne : meromorphicOrderAt g z₀ ≠ ⊤ := by
    intro htop
    apply hf'
    rw [meromorphicOrderAt_eq_top_iff] at htop
    exact (mk_eq_mk z₀ hg (MeromorphicAt.const 0 z₀)).mpr htop
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨h, ha, h0, heq⟩ := (meromorphicOrderAt_eq_int_iff hg).mp hn.symm
  have hH : mk z₀ h ha.meromorphicAt ≠ 0 := mk_ne_zero z₀ ha h0
  have hfac : mk z₀ g hg = subG z₀ ^ n * mk z₀ h ha.meromorphicAt := by
    rw [subG_zpow, mk_mul, mk_eq_mk]
    filter_upwards [heq] with z hz
    rw [hz, smul_eq_mul]
    rfl
  -- `h′/h` is analytic at `z₀`, so it has a primitive germ
  have hq : AnalyticAt ℂ (fun z => deriv h z / h z) z₀ := ha.deriv.div ha h0
  obtain ⟨P, hP⟩ := exists_primitive_germ z₀ hq
  have hLH : Differential.logDeriv (mk z₀ h ha.meromorphicAt) = mk z₀ _ hq.meromorphicAt := by
    rw [Differential.logDeriv, deriv_mk, div_eq_mul_inv, mk_inv z₀ ha h0, mk_mul,
      mk_eq_mk]
    filter_upwards with z
    rfl
  refine ⟨(n : L1 z₀) * ell z₀ + algebraMap (M z₀) (L1 z₀) P, ?_⟩
  show _ = algebraMap (M z₀) (L1 z₀) (Differential.logDeriv (mk z₀ g hg))
  rw [hfac, Differential.logDeriv_mul _ _ (zpow_ne_zero _ (subG_ne_zero z₀)) hH,
    logDeriv_zpow' _ (subG_ne_zero z₀), logDeriv_subG, hLH, ← hP]
  have h1 : ((n : L1 z₀) * ell z₀)′ = (n : L1 z₀) * (ell z₀)′ := by
    rw [Derivation.leibniz, Derivation.map_intCast]; simp
  rw [Derivation.map_add, h1, ell_deriv, DifferentialAlgebra.deriv_algebraMap, map_add, map_mul,
    map_intCast]

end Risch.TB.LogExt
