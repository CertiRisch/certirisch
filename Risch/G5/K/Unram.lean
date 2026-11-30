import Risch.G5.K.Points
import Risch.G5.Base.RootSep

/-!
# K0-3: ADR 0038 P4, part 6 (step 3) over `K`: a place through a point with `y ≠ 0` is unramified

If `σ : K(θ) → L` (characteristic `0`) sends `ys₀` to `η ≠ 0`, then `e_w = 1` (`e_eq_oneK`; class O,
exempted, D-10/D-11: `σ` any map out of the residue field, injective as a field hom; no `K`-agreement:
both sides of each comparison go through the one `σ`). `main`'s `RootSep` (`eq_of_pow_eq_trunc`, any
field) is reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial IsDedekindDomain CompPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {π : Poly K} {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)}
  (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)

include hε in
/-- **Unramified at a point with `y ≠ 0`.** -/
theorem e_eq_oneK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : Risch.GC.K.BasisFacts C B mc)
    (pc : Risch.GC.K.PlaceCheck (S := S) C B π w) (hys : 0 < w.ys.length) {L : Type*} [Field L] [CharZero L]
    (σ : Risch.GC.K.Kμ w.μ →+* L) (hη : σ (Risch.GC.K.ev w.μ (lget w.ys 0)) ≠ 0) : w.e = 1 := by
  have he1 : 1 ≤ w.e := pc.e_pos
  by_contra hne
  have he2 : 2 ≤ w.e := by omega
  set k := w.e
  set I : Ideal (PowerSeries L) := Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}
  -- `Ψ`: specialize and truncate mod `tᵏ`
  let Ψ : PowerSeries (Risch.GC.K.Kμ w.μ) →+* (PowerSeries L ⧸ I) := (Ideal.Quotient.mk I).comp (PowerSeries.map σ)
  let const : Risch.GC.K.OC C →+* (PowerSeries L ⧸ I) :=
    ((Ideal.Quotient.mk I).comp PowerSeries.C).comp (σ.comp (Risch.GC.K.resW hε))
  have hΨx : Ψ (Risch.GC.K.xPS w) = Ideal.Quotient.mk I (PowerSeries.C (σ (Risch.GC.K.ev w.μ w.α))) := by
    show Ideal.Quotient.mk I (PowerSeries.map σ (Risch.GC.K.xPS w)) = _
    rw [Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.2 ⟨PowerSeries.C (σ (Risch.GC.K.ev w.μ w.c)), ?_⟩
    simp only [Risch.GC.K.xPS, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    ring
  -- both ring homs `Risch.GC.K.OC → L⟦t⟧/(tᵏ)` agree on `x` and `y`
  have hpolyQ : ∀ a : K[X], Ψ (Risch.GC.K.rhoW w a) = const (algebraMap K[X] (Risch.GC.K.OC C) a) := by
    intro a
    have h1 : Ψ.comp (Risch.GC.K.rhoW w) = ((Ideal.Quotient.mk I).comp PowerSeries.C).comp
        ((σ.comp (Risch.GC.K.resW hε)).comp (algebraMap K[X] (Risch.GC.K.OC C))) := by
      refine Polynomial.ringHom_ext (fun q => ?_) ?_
      · simp only [RingHom.comp_apply, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        show Ideal.Quotient.mk I (PowerSeries.map σ (algebraMap K (PowerSeries (Risch.GC.K.Kμ w.μ)) q)) =
          Ideal.Quotient.mk I (PowerSeries.C (σ (Risch.GC.K.resW hε (algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C q)))))
        rw [resW_algebraMapK hε he1, PowerSeries.algebraMap_apply, PowerSeries.map_C, Risch.GC.K.ev2, eval₂_C]
      · simp only [RingHom.comp_apply, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        rw [hΨx]
        show _ = Ideal.Quotient.mk I (PowerSeries.C (σ (Risch.GC.K.resW hε (algebraMap K[X] (Risch.GC.K.OC C) X))))
        rw [resW_algebraMapK hε he1, Risch.GC.K.ev2, eval₂_X]
    exact RingHom.congr_fun h1 a
  have hn0 : ((C.n : ℕ) : L) ≠ 0 := by
    have := two_le_n_of_superFK hf; exact_mod_cast (show C.n ≠ 0 by omega)
  have hkey : Ψ.comp (Risch.GC.K.sigmaW hε) = const := by
    set e := ocEquivK C f hf gw hgw
    have h2 : (Ψ.comp (Risch.GC.K.sigmaW hε)).comp e.toRingHom = const.comp e.toRingHom := by
      refine AdjoinRoot.ringHom_ext ?_ ?_
      · refine RingHom.ext fun a => ?_
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        have h1 : e (AdjoinRoot.of _ a) = algebraMap K[X] (Risch.GC.K.OC C) a := ocHom_ofK C _
        rw [h1, Risch.GC.K.sigmaW, Risch.GC.K.sigma_algebraMap]
        exact hpolyQ a
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        have h1 : e (AdjoinRoot.root _) = Risch.GC.K.yOC C := ocHom_rootK C
        rw [h1]
        -- `y`: an `n`-th root with the right constant term
        have hyn : Risch.GC.K.yOC C ^ C.n = algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly f) := by
          apply Subtype.ext
          have h := aeval_yF_toPolyK C
          rw [toPoly_of_superFK C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
          push_cast
          exact h
        refine G5.eq_of_pow_eq_trunc k (by omega) C.n hn0 _ _ ?_ ?_ ?_
        · rw [← map_pow, ← map_pow, hyn, Risch.GC.K.sigmaW, Risch.GC.K.sigma_algebraMap, hpolyQ, ← map_pow, hyn]
        · show PowerSeries.constantCoeff (PowerSeries.map σ (Risch.GC.K.sigmaW hε (Risch.GC.K.yOC C))) =
            PowerSeries.constantCoeff (PowerSeries.C (σ (Risch.GC.K.resW hε (Risch.GC.K.yOC C))))
          rw [PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
          rfl
        · show PowerSeries.constantCoeff (PowerSeries.map σ (Risch.GC.K.sigmaW hε (Risch.GC.K.yOC C))) ≠ 0
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            Risch.GC.K.coeff_sigma_yOC hε 0 hys]
          exact hη
    ext z
    obtain ⟨a, rfl⟩ := e.surjective z
    exact RingHom.congr_fun h2 a
  -- the uniformizer has specialized order exactly `1`, but it is `≡ 0 (mod tᵏ)`
  obtain ⟨hu1, hu2⟩ := Risch.GC.K.unif_facts hε hmax pc
  set u := Risch.GC.K.zOC hmax w.unif
  have hres0 : Risch.GC.K.resW hε u = 0 := by
    show PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε u) = 0
    rwa [← PowerSeries.X_dvd_iff]
  have hc1 : PowerSeries.coeff 1 (Risch.GC.K.sigmaW hε u) ≠ 0 := by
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

end Risch.G5.K
