import Risch.G5.Points

/-!
# ADR 0038 P4, part 6: a place through a point with `y ≠ 0` is unramified

If `σ : ℚ(θ) → L` (characteristic `0`) sends `ys₀` to `η ≠ 0`, then `e_w = 1` (`e_eq_one`): modulo
`tᵉ` the specialized expansion is constant on `OC` (`x ≡ σα`, and `y ≡ η` because `y` is the `n`-th
root of `f(σα + c tᵉ) ≡ f(σα)` with unit constant term `η`); but the uniformizer has order exactly `1`.
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

include hε in
/-- **Unramified at a point with `y ≠ 0`.** -/
theorem e_eq_one (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : checkMaxAt C B mc = true)
    (pc : PlaceCheck C B π w) (hys : 0 < w.ys.length) {L : Type*} [Field L] [CharZero L]
    (σ : Kμ w.μ →+* L) (hη : σ (ev w.μ (lget w.ys 0)) ≠ 0) : w.e = 1 := by
  have he1 : 1 ≤ w.e := pc.e_pos
  by_contra hne
  have he2 : 2 ≤ w.e := by omega
  set k := w.e
  set I : Ideal (PowerSeries L) := Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}
  -- `Ψ`: specialize and truncate mod `tᵏ`
  let Ψ : PowerSeries (Kμ w.μ) →+* (PowerSeries L ⧸ I) := (Ideal.Quotient.mk I).comp (PowerSeries.map σ)
  let const : OC C →+* (PowerSeries L ⧸ I) :=
    ((Ideal.Quotient.mk I).comp PowerSeries.C).comp (σ.comp (resW hε))
  have hΨx : Ψ (xPS w) = Ideal.Quotient.mk I (PowerSeries.C (σ (ev w.μ w.α))) := by
    show Ideal.Quotient.mk I (PowerSeries.map σ (xPS w)) = _
    rw [Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.2 ⟨PowerSeries.C (σ (ev w.μ w.c)), ?_⟩
    simp only [xPS, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    ring
  -- both ring homs `OC → L⟦t⟧/(tᵏ)` agree on `x` and `y`
  have hpolyQ : ∀ a : ℚ[X], Ψ (rhoW w a) = const (algebraMap ℚ[X] (OC C) a) := by
    intro a
    have h1 : Ψ.comp (rhoW w) = ((Ideal.Quotient.mk I).comp PowerSeries.C).comp
        ((σ.comp (resW hε)).comp (algebraMap ℚ[X] (OC C))) := by
      refine Polynomial.ringHom_ext (fun q => ?_) ?_
      · simp only [RingHom.comp_apply, rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        show Ideal.Quotient.mk I (PowerSeries.map σ (algebraMap ℚ (PowerSeries (Kμ w.μ)) q)) =
          Ideal.Quotient.mk I (PowerSeries.C (σ (resW hε (algebraMap ℚ[X] (OC C) (Polynomial.C q)))))
        rw [resW_algebraMap hε he1, PowerSeries.algebraMap_apply, PowerSeries.map_C, ev2, eval₂_C]
        rfl
      · simp only [RingHom.comp_apply, rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        rw [hΨx]
        show _ = Ideal.Quotient.mk I (PowerSeries.C (σ (resW hε (algebraMap ℚ[X] (OC C) X))))
        rw [resW_algebraMap hε he1, ev2, eval₂_X]
    exact RingHom.congr_fun h1 a
  have hn0 : ((C.n : ℕ) : L) ≠ 0 := by
    have := two_le_n_of_superF hf; exact_mod_cast (show C.n ≠ 0 by omega)
  have hkey : Ψ.comp (sigmaW hε) = const := by
    set e := ocEquiv C f hf gw hgw
    have h2 : (Ψ.comp (sigmaW hε)).comp e.toRingHom = const.comp e.toRingHom := by
      refine AdjoinRoot.ringHom_ext ?_ ?_
      · refine RingHom.ext fun a => ?_
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        have h1 : e (AdjoinRoot.of _ a) = algebraMap ℚ[X] (OC C) a := ocHom_of C _
        rw [h1, sigmaW, sigma_algebraMap]
        exact hpolyQ a
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        have h1 : e (AdjoinRoot.root _) = yOC C := ocHom_root C
        rw [h1]
        -- `y`: an `n`-th root with the right constant term
        have hyn : yOC C ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
          apply Subtype.ext
          have h := aeval_yF_toPoly C
          rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
          push_cast
          exact h
        refine eq_of_pow_eq_trunc k (by omega) C.n hn0 _ _ ?_ ?_ ?_
        · rw [← map_pow, ← map_pow, hyn, sigmaW, sigma_algebraMap, hpolyQ, ← map_pow, hyn]
        · show PowerSeries.constantCoeff (PowerSeries.map σ (sigmaW hε (yOC C))) =
            PowerSeries.constantCoeff (PowerSeries.C (σ (resW hε (yOC C))))
          rw [PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
          rfl
        · show PowerSeries.constantCoeff (PowerSeries.map σ (sigmaW hε (yOC C))) ≠ 0
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            coeff_sigma_yOC hε 0 hys]
          exact hη
    ext z
    obtain ⟨a, rfl⟩ := e.surjective z
    exact RingHom.congr_fun h2 a
  -- the uniformizer has specialized order exactly `1`, but it is `≡ 0 (mod tᵏ)`
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  set u := zOC hmax w.unif
  have hres0 : resW hε u = 0 := by
    show PowerSeries.constantCoeff (sigmaW hε u) = 0
    rwa [← PowerSeries.X_dvd_iff]
  have hc1 : PowerSeries.coeff 1 (sigmaW hε u) ≠ 0 := by
    intro h1
    apply hu2
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rcases i with _ | _ | i
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.X_dvd_iff.1 hu1
    · exact h1
    · omega
  have hzero := RingHom.congr_fun hkey u
  simp only [RingHom.comp_apply, const, hres0, map_zero, Ψ] at hzero
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hzero
  have := hzero 1 (by omega)
  rw [PowerSeries.coeff_map] at this
  exact hc1 (σ.injective (by rw [this, map_zero]))

end Risch.G5
