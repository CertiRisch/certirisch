import Risch.G5.Sister

/-!
# ADR 0038 P4, part 8: the sheets `r ≠ 0`

On the branch `u·Y₀` (`uⁿ = 1`, `u ≠ 1`) the point over `x_A` is `(x_A, u·y_A)`, which lies on a place
`v ≠ v_A` of `A`'s fibre (`exists_place_of_point`). If `ord_v z ≥ k` at every place over `x_A` other
than `A`, then `z`'s expansion on `u·Y₀` vanishes to order `k` (`sheet_vanish`, by P3b).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

variable {p : ℕ} [Fact p.Prime]

/-- **A sheet `r ≠ 0`.** -/
theorem sheet_vanish_of (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis) (mc : MaxCert)
    (hB : BasisFacts C B mc) (fw : FibreW) (hfw : checkFibre C B fw = true) (xA yA : ℚ)
    (hπ : CPolynomial.toPoly fw.π = X - Polynomial.C xA)
    (iA : Fin fw.places.length) (hdA : (fw.places.get iA).μ.natDegree = 1)
    (hratA : ratPt (fw.places.get iA) = (xA, yA)) (vA : HeightOneSpectrum (OC C))
    (hvA : PlaceIs C (fw.places.get iA) vA.asIdeal) (hyA : ‖((yA : ℚ) : ℚ_[p])‖ = 1)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (u : ℚ_[p]) (hun : u ^ C.n = 1) (hu1 : u ≠ 1)
    (b : Fin C.n → Polynomial ℚ) (z : FF C) (hz : InR C z b) (k : ℕ)
    (hk : ∀ v : HeightOneSpectrum (OC C), v ≠ vA →
      algebraMap ℚ[X] (OC C) (X - Polynomial.C xA) ∈ v.asIdeal →
      Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∀ i < k, PowerSeries.coeff i (sheetExp xA (PowerSeries.C u * Y₀) b) = 0 := by
  have hmax := hB
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [zero_pow (by have := two_le_n_of_superF hf; omega)] at hun; exact zero_ne_one hun
  set η : ℚ_[p] := u * (yA : ℚ_[p])
  have hyA0 : ((yA : ℚ) : ℚ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at hyA; exact zero_ne_one hyA
  have hη0 : η ≠ 0 := mul_ne_zero hu0 hyA0
  have hη1 : ‖η‖ = 1 := by
    have hu : ‖u‖ = 1 := by
      have := congrArg norm hun
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := two_le_n_of_superF hf; omega)).1 this
    rw [norm_mul, hu, hyA, one_mul]
  -- `ηⁿ = f(x_A)`
  have hfy : ((yA : ℚ) : ℚ_[p]) ^ C.n = aeval ((xA : ℚ) : ℚ_[p]) (CPolynomial.toPoly f) := by
    have h := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, hY0, shiftQp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      qpPoly, eval_map] at h
    rw [h, aeval_def]
  have hηn : η ^ C.n = aeval ((xA : ℚ) : ℚ_[p]) (CPolynomial.toPoly f) := by
    rw [mul_pow, hun, one_mul, hfy]
  obtain ⟨i, v, z₀, hPl, he, hμ, hα, hys, hker⟩ :=
    exists_place_of_point_of C f hf gw hgw B mc hB fw hfw xA hπ η hη0 hηn
  -- `v ≠ v_A`: at `A`, `y = y_A`
  have hvne : v ≠ vA := by
    rintro rfl
    have hii : i = iA := by
      by_contra hne
      exact placeIs_inj hmax fw hfw hne hPl hvA
    subst hii
    -- `μ = X − r`, so `z₀ = r` and `ys₀(z₀) = y_A`
    have pc : PlaceCheck C B fw.π (fw.places.get i) :=
      placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ i))
    have hμ' := mu_eq_of_deg_one (monic_of_checkIrrQZ pc.μIrr) hdA
    rw [qpPoly, hμ'] at hμ
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hμ
    have hyr : ((ratPt (fw.places.get i)).2 : ℚ_[p]) = η := by
      rw [← hys, hμ, qpPoly, eval_map, show ((ratPt (fw.places.get i)).2) =
        (CPolynomial.toPoly (lget (fw.places.get i).ys 0)).eval
          (-((fw.places.get i).μ.coeff 0) / (fw.places.get i).μ.coeff 1) by
          rw [← CPolynomial.eval_toPoly]; rfl]
      rw [eval₂_hom, eq_ratCast]
    rw [hratA] at hyr
    apply hu1
    have : u * (yA : ℚ_[p]) = 1 * (yA : ℚ_[p]) := by rw [one_mul]; exact hyr.symm
    exact mul_right_cancel₀ hyA0 this
  -- `x − x_A ∈ v`
  have hxv : algebraMap ℚ[X] (OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
    rw [← hker, RingHom.mem_ker, evPt_algebraMap]
    simp [eq_ratCast]
  have hval := hk v hvne hxv
  -- P3b on the branch `u·Y₀`
  have hYu : (PowerSeries.C u * Y₀) ^ C.n = shiftQp p f xA := by
    rw [mul_pow, ← map_pow, hun, map_one, one_mul, hY]
  have hYu0 : PowerSeries.constantCoeff (PowerSeries.C u * Y₀) = η := by
    rw [map_mul, PowerSeries.constantCoeff_C, hY0]
  exact (order_on_branch C f hf v (fw.places.get i) hPl he xA η z₀ hη1 hμ hα hys
    (PowerSeries.C u * Y₀) hYu hYu0 b z hz k).1 hval

theorem sheet_vanish (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (fw : FibreW) (hfw : checkFibre C B fw = true) (xA yA : ℚ)
    (hπ : CPolynomial.toPoly fw.π = X - Polynomial.C xA)
    (iA : Fin fw.places.length) (hdA : (fw.places.get iA).μ.natDegree = 1)
    (hratA : ratPt (fw.places.get iA) = (xA, yA)) (vA : HeightOneSpectrum (OC C))
    (hvA : PlaceIs C (fw.places.get iA) vA.asIdeal) (hyA : ‖((yA : ℚ) : ℚ_[p])‖ = 1)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (u : ℚ_[p]) (hun : u ^ C.n = 1) (hu1 : u ≠ 1)
    (b : Fin C.n → Polynomial ℚ) (z : FF C) (hz : InR C z b) (k : ℕ)
    (hk : ∀ v : HeightOneSpectrum (OC C), v ≠ vA →
      algebraMap ℚ[X] (OC C) (X - Polynomial.C xA) ∈ v.asIdeal →
      Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∀ i < k, PowerSeries.coeff i (sheetExp xA (PowerSeries.C u * Y₀) b) = 0 := by
  classical
  exact sheet_vanish_of (p := p) (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (f := f) (hf := hf) (gw := gw) (hgw := hgw) (B := B) (mc := mc) (fw := fw) (hfw := hfw) (xA := xA) (yA := yA) (hπ := hπ) (iA := iA) (hdA := hdA) (hratA := hratA) (vA := vA) (hvA := hvA) (hyA := hyA) (Y₀ := Y₀) (hY := hY) (hY0 := hY0) (u := u) (hun := hun) (hu1 := hu1) (b := b) (z := z) (hz := hz) (k := k) (hk := hk)

end Risch.G5
