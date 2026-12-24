import Risch.GC.C2.ThetaSmooth
import Risch.GK.M4.P6.FibQAuxP
import Risch.Algebraic.Generic.AlgC.M4.P6.BranchH
import Risch.Algebraic.Generic.GC.C2.Conductor
import Risch.Algebraic.Generic.GC.C2.Dedekind
import Risch.Algebraic.Generic.GC.C2.ThetaSmooth

/-!
# ADR 0065 GK group 3 (over a field `K`): the θ-model is smooth over `π` (A-S6, specialized)

Ported from `Risch/GC/C2/ThetaSmooth.lean` (ADR 0065 §28.49, route R), with a constant field `K` for `ℚ`; same
proofs, into the generic `LocSmooth` (`Risch.GK.M4.P6`). Reused generic twins: `exists_mult_decomp`,
`deriv_decomp_eval`, and C2's θ-model (`thetaCurve`, `thetaOK`, `dedekind_unif`, `conductor_sup_eq_top`, already over
any field). The ℚ file is unchanged. Its original description follows.

**`thetaCurve_locSmooth`**: if `thetaOK` holds at `π`, the θ-model satisfies M4's `LocSmooth` at `π`: at a point
`(a₀, b₀)` over a root of `π` where `Φ` and `Φ_Y` vanish, `Φ_x(a₀, b₀) = π′(a₀)·F₁(a₀, b₀) ≠ 0`, with `F₁` from
`Φ = gᵉh + πF₁` and `F₁(θ) ∉ P` by `dedekind_unif`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C2

open Risch.GC Risch.GC.K CompPoly Polynomial Risch.GC.C2
open Risch.AlgC.M4.P6 (Fμ gH)
open Risch.GK.M4.P6 (LocSmooth)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Eval

variable {L : Type*} [Field L] [Algebra K L]

/-- Evaluating `Q(x, Y)` at `(a₀, b₀)` two ways. -/
lemma eval_eval_map (a₀ b₀ : L) (Q : K[X][X]) :
    ((Q.map (mapRingHom (algebraMap K L))).eval (Polynomial.C b₀)).eval a₀ =
      (Q.map (Polynomial.aeval a₀).toRingHom).eval b₀ := by
  have h : (Polynomial.evalRingHom a₀).comp ((Polynomial.evalRingHom (Polynomial.C b₀)).comp
      (Polynomial.mapRingHom (mapRingHom (algebraMap K L)))) =
      (Polynomial.evalRingHom b₀).comp (Polynomial.mapRingHom (Polynomial.aeval a₀).toRingHom) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, coe_evalRingHom, eval_C]
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]; rfl
    · simp
  exact congrArg (fun f => f Q) h

end Eval

section Smooth

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- A polynomial over `K[X]` that vanishes mod `π` is `π` times a polynomial. -/
lemma exists_C_mul_of_map_eq_zero {π : K[X]} {Q : K[X][X]}
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = 0) : ∃ F₁ : K[X][X], Q = Polynomial.C π * F₁ := by
  have : Polynomial.C π ∣ Q := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, hQ,
      Polynomial.coeff_zero]
  obtain ⟨F₁, hF⟩ := this
  exact ⟨F₁, hF⟩

/-- **The θ-model is smooth over `π`** (M4's `LocSmooth`), when `thetaOK` holds. -/
theorem thetaCurve_locSmooth (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    {π : (Poly K)} (hπm : (tp π).Monic) (hπi : Irreducible (tp π)) (u : List (Poly K)) (hok : thetaOK C.n mc π u = true) :
    LocSmooth (thetaCurve C.n mc u) π := by
  classical
  intro μ hμ a₀ b₀ hπa h0 hy
  have := hμ
  set D := thetaCurve C.n mc u
  set θ := Risch.GC.K.zOC hmax u
  set p : Ideal K[X] := Ideal.span {tp π}
  have hpm : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπi
  have hp0 : p ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hπi.ne_zero
  have hdet := (thetaOK_iff hmax hspan hπm u).1 hok
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0'
    apply hdet
    rw [← toPoly_thetaDet hmax hspan, h0', CPolynomial.toPoly_zero]
    exact p.zero_mem
  have hΦ : D.toPoly = minpoly K[X] θ := thetaCurve_toPoly hmax hspan u hd
  have hθi : IsIntegral K[X] θ := Algebra.IsIntegral.isIntegral θ
  -- the residue field `k = K[x]/(π)` and `σ : k → L`, `x ↦ a₀`
  let := Ideal.Quotient.field p
  set σ : (K[X] ⧸ p) →+* Risch.GC.K.Kμ μ := Ideal.Quotient.lift p (Polynomial.aeval a₀).toRingHom (fun r hr => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hπa, mul_zero])
  letI : Algebra (K[X] ⧸ p) (Risch.GC.K.Kμ μ) := σ.toAlgebra
  have hσ : ∀ r : K[X], σ (Ideal.Quotient.mk p r) = Polynomial.aeval a₀ r := fun r => rfl
  set Φb := D.toPoly.map (Ideal.Quotient.mk p)
  -- `F(a₀, ·) = σ(Φ̄)`
  have hring : (evalRingHom a₀).comp (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ))) =
      σ.comp (Ideal.Quotient.mk p) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [hσ]
    · simp [hσ]
  have hFa : (Fμ D μ).map (evalRingHom a₀) = Φb.map σ := by
    rw [Fμ, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun f => Polynomial.map f D.toPoly) hring
  have hb0 : Polynomial.aeval b₀ Φb = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    show Polynomial.eval b₀ (Φb.map σ) = 0
    rw [← hFa]; exact h0
  have hb1 : Polynomial.aeval b₀ (derivative Φb) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    show Polynomial.eval b₀ ((derivative Φb).map σ) = 0
    rw [← Polynomial.derivative_map, ← hFa]; exact hy
  -- `b₀`'s minimal polynomial over `k`
  have : CharZero (K[X] ⧸ p) := charZero_of_injective_algebraMap (algebraMap K (K[X] ⧸ p)).injective
  have hΦbm : Φb.Monic := by
    rw [show Φb = D.toPoly.map (Ideal.Quotient.mk p) from rfl, hΦ]; exact (minpoly.monic hθi).map _
  have hbi : IsIntegral (K[X] ⧸ p) b₀ := ⟨Φb, hΦbm, hb0⟩
  have hgirr : Irreducible (minpoly (K[X] ⧸ p) b₀) := minpoly.irreducible hbi
  have hgm : (minpoly (K[X] ⧸ p) b₀).Monic := minpoly.monic hbi
  obtain ⟨e, hb, he2, hhb, hcop⟩ := exists_mult_decomp hΦbm.ne_zero hgirr hgm hgirr.separable
    (minpoly.dvd _ _ hb0) (minpoly.dvd _ _ hb1)
  set gb := minpoly (K[X] ⧸ p) b₀
  -- lifts and `F₁`
  obtain ⟨g, hg⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective gb
  obtain ⟨h, hh⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective hb
  obtain ⟨F₁, hF₁⟩ := exists_C_mul_of_map_eq_zero (π := tp π) (Q := D.toPoly - g ^ e * h) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, hg, hh, ← hhb]
    exact sub_self _)
  have hdec : minpoly K[X] θ = g ^ e * h + Polynomial.C (tp π) * F₁ := by
    rw [← hΦ, ← hF₁]; ring
  have hx := conductor_sup_eq_top (bOC hmax hspan) θ p hdet
  obtain ⟨-, hFP⟩ := dedekind_unif p hp0 hx hθi (tp π) rfl g h F₁ e he2 (by rw [hg]; exact hgm)
    (by rw [hg]; exact hgirr) (by rw [hg, hh]; exact hcop) hdec
  -- `F₁(a₀, b₀) ≠ 0`
  have hσring : (Polynomial.aeval a₀).toRingHom = σ.comp (Ideal.Quotient.mk p) := RingHom.ext fun r => (hσ r).symm
  have hEv : ∀ Q : K[X][X], ((Q.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))).eval
      (Polynomial.C b₀)).eval a₀ = Polynomial.aeval b₀ (Q.map (Ideal.Quotient.mk p)) := by
    intro Q
    rw [eval_eval_map, hσring, ← Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rfl
  have hF1 : Polynomial.aeval b₀ (F₁.map (Ideal.Quotient.mk p)) ≠ 0 := by
    intro h0'
    obtain ⟨T, hT⟩ := minpoly.dvd _ _ h0'
    obtain ⟨T', hT'⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective T
    obtain ⟨W, hW⟩ := exists_C_mul_of_map_eq_zero (π := tp π) (Q := F₁ - g * T') (by
      rw [Polynomial.map_sub, Polynomial.map_mul, hg, hT', hT, sub_self])
    apply hFP
    have : Polynomial.aeval θ F₁ = Polynomial.aeval θ g * Polynomial.aeval θ T' +
        algebraMap K[X] _ (tp π) * Polynomial.aeval θ W := by
      have := congrArg (Polynomial.aeval θ) hW
      rw [map_sub, map_mul, map_mul, Polynomial.aeval_C] at this
      rw [← this]; ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))) ?_
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ?_))
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  -- `Φ_x(a₀, b₀) = π′(a₀)·F₁(a₀, b₀)`
  set E : K[X][X] →+* (Risch.GC.K.Kμ μ)[X] :=
    (Polynomial.evalRingHom (Polynomial.C b₀)).comp (Polynomial.mapRingHom (mapRingHom (algebraMap K _)))
  have hEe : ∀ Q, E Q = (Q.map (mapRingHom (algebraMap K (Risch.GC.K.Kμ μ)))).eval (Polynomial.C b₀) :=
    fun Q => rfl
  have hgH : gH (Fμ D μ) b₀ 0 = E D.toPoly := by
    rw [gH, hasseDeriv_zero, LinearMap.id_apply, hEe]
  have hg0 : (E g).eval a₀ = 0 := by
    rw [hEe, hEv, hg]; exact minpoly.aeval _ _
  have hπ0 : (E (Polynomial.C (tp π))).eval a₀ = 0 := by
    rw [hEe, Polynomial.map_C, eval_C, coe_mapRingHom, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hπa
  have hπ1 : (derivative (E (Polynomial.C (tp π)))).eval a₀ ≠ 0 := by
    rw [hEe, Polynomial.map_C, eval_C, coe_mapRingHom, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hπi.separable.aeval_derivative_ne_zero hπa
  have hF0 : (E F₁).eval a₀ ≠ 0 := by rw [hEe, hEv]; exact hF1
  have hD : D.toPoly = g ^ e * h + Polynomial.C (tp π) * F₁ := by rw [hΦ, hdec]
  rw [hgH, hD, map_add, map_mul, map_pow, map_mul, deriv_decomp_eval _ _ _ _ e he2 a₀ hg0 hπ0]
  exact mul_ne_zero hπ1 hF0

end Smooth

end Risch.GK.C2
