import Risch.GC.C2.ThetaModel
import Risch.AlgC.M4.P6.FibQAuxP

/-!
# ADR 0065 C2, amendment A: the θ-model is smooth over `π` (A-S6, specialized)

**`thetaCurve_locSmooth`**: if `thetaOK` holds at `π`, the θ-model satisfies M4's `LocSmooth` at `π`: at a point
`(a₀, b₀)` over a root of `π` where `Φ` and `Φ_Y` vanish, `Φ_x(a₀, b₀) = π′(a₀)·F₁(a₀, b₀) ≠ 0`, with `F₁` from
`Φ = gᵉh + πF₁` and `F₁(θ) ∉ P` by `dedekind_unif`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial Risch.AlgC.M4.P6

local notation "tp" => CPolynomial.toPoly

section Eval

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- Evaluating `Q(x, Y)` at `(a₀, b₀)` two ways. -/
lemma eval_eval_map (a₀ b₀ : L) (Q : ℚ[X][X]) :
    ((Q.map (mapRingHom (algebraMap ℚ L))).eval (Polynomial.C b₀)).eval a₀ =
      (Q.map (Polynomial.aeval a₀).toRingHom).eval b₀ := by
  have h : (Polynomial.evalRingHom a₀).comp ((Polynomial.evalRingHom (Polynomial.C b₀)).comp
      (Polynomial.mapRingHom (mapRingHom (algebraMap ℚ L)))) =
      (Polynomial.evalRingHom b₀).comp (Polynomial.mapRingHom (Polynomial.aeval a₀).toRingHom) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, coe_evalRingHom, eval_C]
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]; rfl
    · simp
  exact congrArg (fun f => f Q) h

end Eval

section Gen

/-- A double factor: `Φ = gᵉ·h` with `e ≥ 2` and `g` coprime to `h`, for a separable irreducible `g` dividing `Φ` and
`Φ′`. -/
lemma exists_mult_decomp {k : Type*} [Field k] {Φ g : k[X]} (hΦ0 : Φ ≠ 0) (hgirr : Irreducible g) (hgm : g.Monic)
    (hgsep : g.Separable) (hgd : g ∣ Φ) (hgd' : g ∣ derivative Φ) :
    ∃ (e : ℕ) (h : k[X]), 2 ≤ e ∧ Φ = g ^ e * h ∧ IsCoprime g h := by
  have hg2 : g ^ 2 ∣ Φ := by
    obtain ⟨q, hq⟩ := hgd
    have hd' : g ∣ derivative g * q := by
      have h2 : derivative Φ = derivative g * q + g * derivative q := by rw [hq, derivative_mul]
      rw [h2] at hgd'
      exact (dvd_add_left (dvd_mul_right _ _)).1 hgd'
    have hp : Prime g := hgirr.prime
    rcases hp.dvd_or_dvd hd' with h | h
    · exact absurd (IsCoprime.isUnit_of_dvd' ((Polynomial.separable_def g).1 hgsep) dvd_rfl h) hgirr.not_isUnit
    · obtain ⟨q', rfl⟩ := h
      exact ⟨q', by rw [hq, pow_two, mul_assoc]⟩
  have hfin : FiniteMultiplicity g Φ :=
    Polynomial.finiteMultiplicity_of_degree_pos_of_monic (Polynomial.degree_pos_of_irreducible hgirr) hgm hΦ0
  obtain ⟨h, hh, hnot⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, h, hfin.le_multiplicity_of_pow_dvd hg2, hh, (Irreducible.coprime_iff_not_dvd hgirr).2 hnot⟩

/-- The derivative of `Gᵉ·H + P·F` at a common root `a` of `G` and `P`, `e ≥ 2`. -/
lemma deriv_decomp_eval {L : Type*} [Field L] (G H P F : L[X]) (e : ℕ) (he : 2 ≤ e) (a : L)
    (hG : G.eval a = 0) (hP : P.eval a = 0) :
    (derivative (G ^ e * H + P * F)).eval a = (derivative P).eval a * F.eval a := by
  rw [derivative_add, derivative_mul, derivative_pow, derivative_mul, eval_add, eval_add, eval_add, eval_mul,
    eval_mul, eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, eval_mul, hG, hP,
    zero_pow (by omega : e - 1 ≠ 0), zero_pow (by omega : e ≠ 0)]
  ring

end Gen

section Smooth

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B : OrderBasis ℚ} {mc : MaxCert ℚ}

/-- A polynomial over `ℚ[X]` that vanishes mod `π` is `π` times a polynomial. -/
lemma exists_C_mul_of_map_eq_zero {π : ℚ[X]} {Q : ℚ[X][X]}
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = 0) : ∃ F₁ : ℚ[X][X], Q = Polynomial.C π * F₁ := by
  have : Polynomial.C π ∣ Q := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, hQ,
      Polynomial.coeff_zero]
  obtain ⟨F₁, hF⟩ := this
  exact ⟨F₁, hF⟩

/-- **The θ-model is smooth over `π`** (M4's `LocSmooth`), when `thetaOK` holds. -/
theorem thetaCurve_locSmooth (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    {π : PQ} (hπm : (tp π).Monic) (hπi : Irreducible (tp π)) (u : List PQ) (hok : thetaOK C.n mc π u = true) :
    LocSmooth (thetaCurve C.n mc u) π := by
  classical
  intro μ hμ a₀ b₀ hπa h0 hy
  have := hμ
  set D := thetaCurve C.n mc u
  set θ := Risch.GC.K.zOC hmax u
  set p : Ideal ℚ[X] := Ideal.span {tp π}
  have hpm : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπi
  have hp0 : p ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hπi.ne_zero
  have hdet := (thetaOK_iff hmax hspan hπm u).1 hok
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0'
    apply hdet
    rw [← toPoly_thetaDet hmax hspan, h0', CPolynomial.toPoly_zero]
    exact p.zero_mem
  have hΦ : D.toPoly = minpoly ℚ[X] θ := thetaCurve_toPoly hmax hspan u hd
  have hθi : IsIntegral ℚ[X] θ := Algebra.IsIntegral.isIntegral θ
  -- the residue field `k = ℚ[x]/(π)` and `σ : k → L`, `x ↦ a₀`
  let := Ideal.Quotient.field p
  set σ : (ℚ[X] ⧸ p) →+* Risch.GC.K.Kμ μ := Ideal.Quotient.lift p (Polynomial.aeval a₀).toRingHom (fun r hr => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hπa, mul_zero])
  letI : Algebra (ℚ[X] ⧸ p) (Risch.GC.K.Kμ μ) := σ.toAlgebra
  have hσ : ∀ r : ℚ[X], σ (Ideal.Quotient.mk p r) = Polynomial.aeval a₀ r := fun r => rfl
  set Φb := D.toPoly.map (Ideal.Quotient.mk p)
  -- `F(a₀, ·) = σ(Φ̄)`
  have hring : (evalRingHom a₀).comp (mapRingHom (algebraMap ℚ (Risch.GC.K.Kμ μ))) =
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
  have : CharZero (ℚ[X] ⧸ p) := charZero_of_injective_algebraMap (algebraMap ℚ (ℚ[X] ⧸ p)).injective
  have hΦbm : Φb.Monic := by
    rw [show Φb = D.toPoly.map (Ideal.Quotient.mk p) from rfl, hΦ]; exact (minpoly.monic hθi).map _
  have hbi : IsIntegral (ℚ[X] ⧸ p) b₀ := ⟨Φb, hΦbm, hb0⟩
  have hgirr : Irreducible (minpoly (ℚ[X] ⧸ p) b₀) := minpoly.irreducible hbi
  have hgm : (minpoly (ℚ[X] ⧸ p) b₀).Monic := minpoly.monic hbi
  obtain ⟨e, hb, he2, hhb, hcop⟩ := exists_mult_decomp hΦbm.ne_zero hgirr hgm hgirr.separable
    (minpoly.dvd _ _ hb0) (minpoly.dvd _ _ hb1)
  set gb := minpoly (ℚ[X] ⧸ p) b₀
  -- lifts and `F₁`
  obtain ⟨g, hg⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective gb
  obtain ⟨h, hh⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective hb
  obtain ⟨F₁, hF₁⟩ := exists_C_mul_of_map_eq_zero (π := tp π) (Q := D.toPoly - g ^ e * h) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, hg, hh, ← hhb]
    exact sub_self _)
  have hdec : minpoly ℚ[X] θ = g ^ e * h + Polynomial.C (tp π) * F₁ := by
    rw [← hΦ, ← hF₁]; ring
  have hx := conductor_sup_eq_top (bOC hmax hspan) θ p hdet
  obtain ⟨-, hFP⟩ := dedekind_unif p hp0 hx hθi (tp π) rfl g h F₁ e he2 (by rw [hg]; exact hgm)
    (by rw [hg]; exact hgirr) (by rw [hg, hh]; exact hcop) hdec
  -- `F₁(a₀, b₀) ≠ 0`
  have hσring : (Polynomial.aeval a₀).toRingHom = σ.comp (Ideal.Quotient.mk p) := RingHom.ext fun r => (hσ r).symm
  have hEv : ∀ Q : ℚ[X][X], ((Q.map (mapRingHom (algebraMap ℚ (Risch.GC.K.Kμ μ)))).eval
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
        algebraMap ℚ[X] _ (tp π) * Polynomial.aeval θ W := by
      have := congrArg (Polynomial.aeval θ) hW
      rw [map_sub, map_mul, map_mul, Polynomial.aeval_C] at this
      rw [← this]; ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))) ?_
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ?_))
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  -- `Φ_x(a₀, b₀) = π′(a₀)·F₁(a₀, b₀)`
  set E : ℚ[X][X] →+* (Risch.GC.K.Kμ μ)[X] :=
    (Polynomial.evalRingHom (Polynomial.C b₀)).comp (Polynomial.mapRingHom (mapRingHom (algebraMap ℚ _)))
  have hEe : ∀ Q, E Q = (Q.map (mapRingHom (algebraMap ℚ (Risch.GC.K.Kμ μ)))).eval (Polynomial.C b₀) :=
    fun Q => rfl
  have hgH : gH (Fμ D μ) b₀ 0 = E D.toPoly := by
    rw [gH, hasseDeriv_zero, LinearMap.id_apply, hEe]; rfl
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

end Risch.GC.C2
