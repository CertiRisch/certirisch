import Risch.AlgC.M4.P6.PlaceMainP
import Risch.G5.K.PlaceWit

/-!
# ADR 0065 C2, P3′'s core: `checkPlaceK` passes on a witness built from true series

**`checkPlaceK_of_series`**: through any basis `B`, a place witness passes `checkPlaceK` when
* its certificates check, `π` and `μ` are monic, `e ≥ 1`, `α` is a root of `π` and `c·cinv ≡ 1`;
* `ys` are the first `N` coefficients of a root `Y` of `F(x(t), ·)` with `F_y(x(t), Y) = t^s·υ`, `υ(0) ≠ 0`,
  `N ≥ s + 1`, `M = N + s`, `z0 = Y_N`, `dinv = υ(0)⁻¹` (`ram_hensel` with `e := s + 1`, then `hensel_conj_of`);
* the uniformizer's true numerator series is `Zu·D` (`D` the denominator series) with `Zu` of order exactly `1`,
  the residue generator's is `Zr·D` with `Zr(0) = z`, and `ord D + 1 < N`.
The readings are `approx_elem_num`/`approx_elem_den` and `sord_eq_of_coeff`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Polynomial Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4.P6 CompPoly
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

/-- The true numerator series of the element with coordinates `u` (with `y`'s series `Y`). -/
noncomputable def numT (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) (Y : PowerSeries (Risch.GC.K.Kμ w.μ))
    (u : List (Poly K)) : PowerSeries (Risch.GC.K.Kμ w.μ) :=
  ∑ i ∈ Finset.range C.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget (numPolyL B C.n u) i)) * Y ^ i

/-- The true denominator series. -/
noncomputable def denT (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) : PowerSeries (Risch.GC.K.Kμ w.μ) :=
  Polynomial.aeval (Risch.GC.K.xPS w) (tp (denExcept B C.n C.n))

/-- **P3′'s core.** -/
theorem checkPlaceK_of_series (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (π : Poly K)
    (w : PlaceWK K W) [hμi : Fact (Irreducible (tp w.μ))]
    (hπm : π.leadingCoeff = 1) (hμm : w.μ.leadingCoeff = 1) (hcπ : S.check π w.πIrr = true)
    (hcμ : S.check w.μ w.μIrr = true) (he : 1 ≤ w.e) (hπα : Polynomial.aeval (Risch.GC.K.ev w.μ w.α) (tp π) = 0)
    (hcu : nred w.μ (w.c * w.cinv) = 1)
    (Y : PowerSeries (Risch.GC.K.Kμ w.μ)) (hY : ∀ k < w.ys.length, Risch.GC.K.ev w.μ (lget w.ys k) = PowerSeries.coeff k Y)
    (s : ℕ) (υ : PowerSeries (Risch.GC.K.Kμ w.μ))
    (hF : Risch.AlgC.M4.evalSerL (Fμ C w.μ) (Risch.GC.K.xPS w) Y = 0)
    (hFy : Risch.AlgC.M4.evalSerL (derivative (Fμ C w.μ)) (Risch.GC.K.xPS w) Y = PowerSeries.X ^ s * υ)
    (hυ : PowerSeries.constantCoeff υ ≠ 0) (hM : w.M = w.ys.length + s) (hsN : s + 1 ≤ w.ys.length)
    (hz0 : Risch.GC.K.ev w.μ w.z0 = PowerSeries.coeff w.ys.length Y)
    (hdinv : Risch.GC.K.ev w.μ w.dinv * PowerSeries.constantCoeff υ = 1)
    (Zu Zr : PowerSeries (Risch.GC.K.Kμ w.μ)) (hnu : numT C B w Y w.unif = Zu * denT C B w)
    (hZu0 : PowerSeries.coeff 0 Zu = 0) (hZu1 : PowerSeries.coeff 1 Zu ≠ 0)
    (hnr : numT C B w Y w.resgen = Zr * denT C B w) (hZr : PowerSeries.constantCoeff Zr = AdjoinRoot.root (tp w.μ))
    (od : ℕ) (hd0 : ∀ j < od, PowerSeries.coeff j (denT C B w) = 0)
    (hd1 : PowerSeries.coeff od (denT C B w) ≠ 0) (hodN : od + 1 < w.ys.length) :
    checkPlaceK S C B π w = true := by
  classical
  have hμm' : (tp w.μ).Monic := Risch.GC.K.monic_of_lc hμm
  have hdeg : 0 < (tp w.μ).natDegree := hμi.out.natDegree_pos
  have : CharZero (Risch.GC.K.Kμ w.μ) := charZero_of_injective_algebraMap (algebraMap K _).injective
  set N := w.ys.length with hN
  set T := max (w.M + 1) (N + 1) with hT
  have hTe : T = N + s + 1 := by rw [hT, hM]; omega
  -- `Risch.GC.K.yPS = trunc N Y`
  have hyPS : Risch.GC.K.yPS w = (PowerSeries.trunc N Y : PowerSeries (Risch.GC.K.Kμ w.μ)) := by
    ext k
    rw [Risch.GC.K.yPS, PowerSeries.coeff_mk, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · exact hY k hk
    · rw [Risch.GC.K.lget_eq_zero (by omega), map_zero]
  -- the Hensel conjuncts
  obtain ⟨Ft, hFt, hFt0, hFt1⟩ := ram_hensel (Fμ C w.μ) (Risch.GC.K.xPS w) Y υ (s + 1) N (by omega) (by omega) hF
    (by rw [Nat.add_sub_cancel]; exact hFy) hυ
  have htail : PowerSeries.constantCoeff (PowerSeries.mk fun k => PowerSeries.coeff (k + N) Y) =
      PowerSeries.coeff N Y := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
  have hfPS : Risch.GC.K.fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * Ft := by
    rw [fPS_eq_comp, hyPS, map_aeval_eq, hM, show N + s = N + (s + 1) - 1 by omega]
    exact hFt
  have hhen := hensel_conj_of (C := C) (w := w) hμm' hdeg Ft hfPS
    (by rw [hz0, ← htail, ← cc_evalP, hFt0, map_zero])
    (by rw [hz0, ← htail, hFt1, mul_comm]; exact hdinv) T (by rw [hT]; omega)
  -- `π(α) = 0`
  have hαr : nred w.μ (sevalQ w.μ 1 π [w.α]).head! = 0 := by
    have hx1 : Risch.GC.K.Approx w.μ 1 [w.α] (PowerSeries.C (Risch.GC.K.ev w.μ w.α)) := by
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm' le_rfl π hx1 0 one_pos
    rw [← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', h, PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_aeval,
      PowerSeries.constantCoeff_C]
    exact hπα
  -- the element readings
  have hNT : N ≤ T := by rw [hTe]; omega
  have hden : ∀ v, sord w.μ T (w.elemSeries C B T v).2 = od := fun v =>
    sord_eq_of_coeff hμm' (Risch.GC.K.approx_elem_den hμm' T v) hd0 hd1 (by rw [hTe]; omega) (by rw [hTe]; omega)
  have hnum : ∀ v, Risch.GC.K.Approx w.μ N (w.elemSeries C B T v).1 (numT C B w Y v) := fun v =>
    Risch.GC.K.approx_elem_num hμm' hNT hY v
  have hU : sord w.μ T (w.elemSeries C B T w.unif).2 + 1 < N ∧
      sord w.μ T (w.elemSeries C B T w.unif).1 = sord w.μ T (w.elemSeries C B T w.unif).2 + 1 := by
    rw [hden]
    refine ⟨hodN, ?_⟩
    refine sord_eq_of_coeff hμm' (hnum w.unif) (fun j hj => ?_) ?_ hodN (by rw [hTe]; omega)
    · rw [hnu, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rcases Nat.eq_zero_or_pos ij.1 with h0 | h0
      · rw [h0, hZu0, zero_mul]
      · rw [hd0 ij.2 (by omega), mul_zero]
    · rw [hnu, PowerSeries.coeff_mul, Finset.sum_eq_single (1, od)]
      · exact mul_ne_zero hZu1 hd1
      · intro ij hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rcases Nat.lt_or_ge ij.2 od with h1 | h1
        · rw [hd0 _ h1, mul_zero]
        · have : ij.1 = 0 := by
            by_contra h2
            exact hne (Prod.ext (by omega) (by omega))
          rw [this, hZu0, zero_mul]
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) h
  have hR : (sord w.μ T (w.elemSeries C B T w.resgen).2 < N ∧
      sord w.μ T (w.elemSeries C B T w.resgen).1 ≥ sord w.μ T (w.elemSeries C B T w.resgen).2) ∧
      nred w.μ (lget (w.elemSeries C B T w.resgen).1 (sord w.μ T (w.elemSeries C B T w.resgen).2) -
        pXK * lget (w.elemSeries C B T w.resgen).2 (sord w.μ T (w.elemSeries C B T w.resgen).2)) = 0 := by
    rw [hden]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · refine le_sord_of_coeff hμm' (hnum w.resgen) (fun j hj => ?_) (by omega) (by rw [hTe]; omega)
      rw [hnr, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [hd0 ij.2 (by omega), mul_zero]
    · rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', map_sub, map_mul, hnum w.resgen od (by omega),
        Risch.GC.K.approx_elem_den hμm' T w.resgen od (by rw [hTe]; omega), hnr, PowerSeries.coeff_mul,
        Finset.sum_eq_single (0, od)]
      · have hpX : Risch.GC.K.ev w.μ pXK = AdjoinRoot.root (tp w.μ) := by
          rw [Risch.GC.K.ev_apply, pXK, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
        rw [hpX, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZr, denT, sub_self]
      · intro ij hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rcases Nat.lt_or_ge ij.2 od with h1 | h1
        · rw [hd0 _ h1, mul_zero]
        · exact absurd (Prod.ext (by omega) (by omega)) hne
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) h
  simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπm, hμm⟩, hcπ⟩, hcμ⟩, he⟩, hαr⟩, hcu⟩, by rw [hM]; omega⟩, hhen⟩, hU⟩, hR⟩

end Risch.GC.C2
