import Risch.G5.K.Sister
import Risch.G5.K.BasePt

/-!
# K0-3: ADR 0038 P4, part 8 (step 3) over `K`: the sheets `r ≠ 0`

On the branch `u·Y₀` (`uⁿ = 1`, `u ≠ 1`) the point over `σ₀ x_A` is `(σ₀ x_A, u·σ₀ y_A)`, which lies
on a place `v ≠ v_A` of `A`'s fibre (`exists_place_of_point_ofσ`). If `ord_v z ≥ k` at every place
over `x_A` other than `A`, then `z`'s expansion on `u·Y₀` vanishes to order `k` (`sheet_vanish_ofσ`,
by P3b, `order_on_branchσ`). Class σ (kind 1): `main`'s text with `algebraMap ℚ ℚ_p` replaced by
`σ₀ : K →+* ℚ_p`, for every `σ₀`. `main`'s `sheet_vanish` (the `checkMax` form) is not reached by
scope (a) and is not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial IsDedekindDomain CompPoly

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

variable {p : ℕ} [Fact p.Prime]

/-- **A sheet `r ≠ 0`.** -/
theorem sheet_vanish_ofσ (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis K) (mc : MaxCert K)
    (hB : Risch.GC.K.BasisFacts C B mc) (fw : FibreWK K W) (hfw : checkFibreK S C B fw = true)
    (xA yA : K) (hπ : CPolynomial.toPoly fw.π = X - Polynomial.C xA)
    (iA : Fin fw.places.length) (hdA : (fw.places.get iA).μ.natDegree = 1)
    (hratA : ratPtK (fw.places.get iA) = (xA, yA)) (vA : HeightOneSpectrum (Risch.GC.K.OC C))
    (hvA : Risch.GC.K.PlaceIs C (fw.places.get iA) vA.asIdeal) (σ₀ : K →+* ℚ_[p])
    (hyA : ‖σ₀ yA‖ = 1)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA)
    (u : ℚ_[p]) (hun : u ^ C.n = 1) (hu1 : u ≠ 1)
    (b : Fin C.n → Polynomial K) (z : FF C) (hz : InRK C z b) (k : ℕ)
    (hk : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), v ≠ vA →
      algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal →
      Risch.GC.K.Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∀ i < k, PowerSeries.coeff i (sheetExpσ σ₀ xA (PowerSeries.C u * Y₀) b) = 0 := by
  have hmax := hB
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by have := two_le_n_of_superFK hf; omega)] at hun; exact zero_ne_one hun
  set η : ℚ_[p] := u * σ₀ yA
  have hyA0 : σ₀ yA ≠ 0 := by intro h; rw [h, norm_zero] at hyA; exact zero_ne_one hyA
  have hη0 : η ≠ 0 := mul_ne_zero hu0 hyA0
  have hη1 : ‖η‖ = 1 := by
    have hu : ‖u‖ = 1 := by
      have := congrArg norm hun
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
        (by have := two_le_n_of_superFK hf; omega)).1 this
    rw [norm_mul, hu, hyA, one_mul]
  -- `ηⁿ = f(x_A)`
  have hfy : σ₀ yA ^ C.n = (CPolynomial.toPoly f).eval₂ σ₀ (σ₀ xA) := by
    have h := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, hY0, shiftQpσ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      qpPolyσ, eval_map] at h
    exact h
  have hηn : η ^ C.n = (CPolynomial.toPoly f).eval₂ σ₀ (σ₀ xA) := by
    rw [mul_pow, hun, one_mul, hfy]
  obtain ⟨i, v, z₀, hPl, he, hμ, hα, hys, hker⟩ :=
    exists_place_of_point_ofσ C f hf gw hgw B mc hB fw hfw xA hπ σ₀ η hη0 hηn
  -- `v ≠ v_A`: at `A`, `y = y_A`
  have hvne : v ≠ vA := by
    rintro rfl
    have hii : i = iA := by
      by_contra hne
      exact Risch.GC.K.placeIs_inj hmax fw hfw hne hPl hvA
    subst hii
    -- `μ = X − r`, so `z₀ = σ₀ r` and `ys₀(z₀) = σ₀ y_A`
    have pc : Risch.GC.K.PlaceCheck S C B fw.π (fw.places.get i) :=
      Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ i))
    have hμ' := mu_eq_of_deg_oneK (Risch.GC.K.monic_of_lc pc.μlc) hdA
    rw [qpPolyσ, hμ'] at hμ
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hμ
    have hyr : σ₀ (ratPtK (fw.places.get i)).2 = η := by
      rw [← hys, hμ, qpPolyσ, eval_map, show ((ratPtK (fw.places.get i)).2) =
        (CPolynomial.toPoly (lget (fw.places.get i).ys 0)).eval
          (-((fw.places.get i).μ.coeff 0) / (fw.places.get i).μ.coeff 1) by
          rw [← CPolynomial.eval_toPoly]; rfl]
      rw [eval₂_hom]
    rw [hratA] at hyr
    apply hu1
    have : u * σ₀ yA = 1 * σ₀ yA := by rw [one_mul]; exact hyr.symm
    exact mul_right_cancel₀ hyA0 this
  -- `x − x_A ∈ v`
  have hxv : algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
    rw [← hker, RingHom.mem_ker, evPtσ_algebraMap]
    simp
  have hval := hk v hvne hxv
  -- P3b on the branch `u·Y₀`
  have hYu : (PowerSeries.C u * Y₀) ^ C.n = shiftQpσ σ₀ f xA := by
    rw [mul_pow, ← map_pow, hun, map_one, one_mul, hY]
  have hYu0 : PowerSeries.constantCoeff (PowerSeries.C u * Y₀) = η := by
    rw [map_mul, PowerSeries.constantCoeff_C, hY0]
  exact (order_on_branchσ σ₀ C f hf v (fw.places.get i) hPl he xA η z₀ hη1 hμ hα hys
    (PowerSeries.C u * Y₀) hYu hYu0 b z hz k).1 hval

end Risch.G5.K
