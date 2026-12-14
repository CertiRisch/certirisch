import Risch.GC.C2.PlaceTrCheck

/-!
# ADR 0065 C2, P4′: separator readings

For a witness `w` read through a basis `B` with `numT … u = Z·D` (the true numerator of the element with coordinates `u`
is its value `Z` times the denominator `D`) and `ord D + 1 < N`:
* **`sepIn_of_series`**: if `Z(0) = 0`, `checkFibreK`'s "in `Pᵢ`" readings hold;
* **`sepOut_of_series`**: if `Z(0) ≠ 0`, its "not in `Pⱼ`" readings hold.
On a power basis (denominator `1`) the converse readings give `Z(0)` (`thetaSepIn`, `thetaSepOut`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

section Readings

variable {C : Curve K} {B : OrderBasis K} (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))]
  (hμ : (tp w.μ).Monic) (Y : PowerSeries (Risch.GC.K.Kμ w.μ))
  (hY : ∀ k < w.ys.length, Risch.GC.K.ev w.μ (lget w.ys k) = PowerSeries.coeff k Y)
  (od : ℕ) (hd0 : ∀ j < od, PowerSeries.coeff j (denT C B w) = 0) (hd1 : PowerSeries.coeff od (denT C B w) ≠ 0)
  (hodN : od + 1 < w.ys.length)
include hμ hY hd0 hd1 hodN

lemma den_sord_eq (u : List (Poly K)) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 = od :=
  Risch.G5.K.sord_eq_of_coeff hμ (Risch.GC.K.approx_elem_den hμ _ u) hd0 hd1 (by omega) (by omega)

/-- **"In `Pᵢ`".** -/
lemma sepIn_of_series (u : List (Poly K)) (Z : PowerSeries (Risch.GC.K.Kμ w.μ))
    (hnu : numT C B w Y u = Z * denT C B w) (hZ : PowerSeries.constantCoeff Z = 0) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 + 1 <
        w.ys.length ∧
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 <
        sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 := by
  rw [den_sord_eq w hμ Y hY od hd0 hd1 hodN u]
  refine ⟨hodN, ?_⟩
  have hnum := Risch.GC.K.approx_elem_num (C := C) (B := B) (w := w) hμ (T := max (w.M + 1) (w.ys.length + 1))
    (by omega) hY u
  refine Nat.lt_of_succ_le (Risch.G5.K.le_sord_of_coeff hμ hnum (fun j hj => ?_) (by omega) (by omega))
  change PowerSeries.coeff j (numT C B w Y u) = 0
  rw [hnu, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rcases Nat.eq_zero_or_pos ij.1 with h0 | h0
  · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ, zero_mul]
  · rw [hd0 ij.2 (by omega), mul_zero]

/-- **"Not in `Pⱼ`".** -/
lemma sepOut_of_series (u : List (Poly K)) (Z : PowerSeries (Risch.GC.K.Kμ w.μ))
    (hnu : numT C B w Y u = Z * denT C B w) (hZ : PowerSeries.constantCoeff Z ≠ 0) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 <
        w.ys.length ∧
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 =
        sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  rw [den_sord_eq w hμ Y hY od hd0 hd1 hodN u]
  refine ⟨by omega, ?_⟩
  have hnum := Risch.GC.K.approx_elem_num (C := C) (B := B) (w := w) hμ (T := max (w.M + 1) (w.ys.length + 1))
    (by omega) hY u
  refine Risch.G5.K.sord_eq_of_coeff hμ hnum (fun j hj => ?_) ?_ (by omega) (by omega)
  · change PowerSeries.coeff j (numT C B w Y u) = 0
    rw [hnu, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [hd0 ij.2 (by omega), mul_zero]
  · change PowerSeries.coeff od (numT C B w Y u) ≠ 0
    rw [hnu, PowerSeries.coeff_mul, Finset.sum_eq_single (0, od)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact mul_ne_zero hZ hd1
    · intro ij hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rcases Nat.lt_or_ge ij.2 od with h1 | h1
      · rw [hd0 _ h1, mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) hne
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) h

end Readings

section Theta

variable (D : Curve K) (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))]
  (hμ : (tp w.μ).Monic) (Y : PowerSeries (Risch.GC.K.Kμ w.μ))
  (hY : ∀ k < w.ys.length, PowerSeries.coeff k Y = Risch.GC.K.ev w.μ (lget w.ys k))
include hμ hY

lemma theta_num_approx (u : List (Poly K)) :
    Risch.GC.K.Approx w.μ w.ys.length (w.elemSeries D (powBK D.n) (max (w.M + 1) (w.ys.length + 1)) u).1
      (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget u i)) * Y ^ i) := by
  have hY' : ∀ k < w.ys.length, Risch.GC.K.ev w.μ (lget w.ys k) = PowerSeries.coeff k Y := fun k hk => (hY k hk).symm
  have h1 := Risch.GC.K.approx_elem_num (C := D) (B := powBK D.n) (w := w) hμ
    (T := max (w.M + 1) (w.ys.length + 1)) (by omega) hY' u
  have hsum : (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w)
      (tp (lget (numPolyL (powBK D.n) D.n u) i)) * Y ^ i) =
      ∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget u i)) * Y ^ i :=
    Finset.sum_congr rfl fun i hi => by rw [Risch.GC.K.lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]
  rw [← hsum]
  exact h1

omit hY in
lemma theta_den_sord (u : List (Poly K)) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries D (powBK D.n) (max (w.M + 1) (w.ys.length + 1)) u).2 = 0 := by
  have hd := Risch.GC.K.approx_elem_den (C := D) (B := powBK D.n) (w := w) hμ (max (w.M + 1) (w.ys.length + 1)) u
  rw [Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one] at hd
  exact Risch.G5.K.sord_eq_of_coeff hμ hd (fun j hj => absurd hj (Nat.not_lt_zero _))
    (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]; exact one_ne_zero) (by omega) (by omega)

lemma thetaSepIn (u : List (Poly K)) (hN : 1 ≤ w.ys.length)
    (h : 0 < sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries D (powBK D.n) (max (w.M + 1) (w.ys.length + 1)) u).1) :
    PowerSeries.constantCoeff (∑ i ∈ Finset.range D.n,
      Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget u i)) * Y ^ i) = 0 := by
  obtain ⟨hs0, -⟩ := Risch.GC.K.sord_approx hμ (T := max (w.M + 1) (w.ys.length + 1)) (theta_num_approx D w hμ Y hY u)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hs0 0 h (by omega)

lemma thetaSepOut (u : List (Poly K)) (hN : 1 ≤ w.ys.length)
    (h : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries D (powBK D.n) (max (w.M + 1) (w.ys.length + 1)) u).1 = 0) :
    PowerSeries.constantCoeff (∑ i ∈ Finset.range D.n,
      Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget u i)) * Y ^ i) ≠ 0 := by
  obtain ⟨-, hso⟩ := Risch.GC.K.sord_approx hμ (T := max (w.M + 1) (w.ys.length + 1)) (theta_num_approx D w hμ Y hY u)
  rw [h] at hso
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hso (by omega) (by omega)

end Theta

section Fibre

/-- **The transported fibre.** -/
def fibreTr (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (u : List (Poly K))
    (fw : Risch.GC.K.FibreWK K W) (NC : ℕ) : Risch.GC.K.FibreWK K W :=
  ⟨fw.π, fw.places.map (placeTr C B mc u · NC), fw.sep.map (toB C.n mc u)⟩

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
variable (S : Risch.AlgC.IrrCertSystem K W)

/-- **P4′: the transported fibre passes `checkFibreK`.** -/
theorem checkFibreK_fibreTr (hB : checkMax C B mc = true) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) {π : Poly K} (hπm : (tp π).Monic) (hπi : Irreducible (tp π))
    (u : List (Poly K)) (hok : thetaOK C.n mc π u = true) (fw : Risch.GC.K.FibreWK K W) (hπ : fw.π = π)
    (hθ : have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨by
        have hd : thetaDet C.n mc u ≠ 0 := by
          intro h0; have := (thetaOK_iff hmax hspan hπm u).1 hok
          rw [← toPoly_thetaDet hmax hspan, h0, CPolynomial.toPoly_zero] at this; exact this (Ideal.zero_mem _)
        exact thetaCurve_irreducible hmax hspan u hd⟩
      Risch.GC.K.checkFibreK S (thetaCurve C.n mc u) (powBK C.n) fw = true)
    (NC : ℕ) (hNθ : ∀ w ∈ fw.places, NC + 1 ≤ w.ys.length)
    (hNC : ∀ w ∈ fw.places, w.e * ((tp (normFyE C B mc)).natDegree + (tp (denExcept B C.n C.n)).natDegree) + 3 ≤ NC) :
    Risch.GC.K.checkFibreK S C B (fibreTr C B mc u fw NC) = true := by
  classical
  subst hπ
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0; have := (thetaOK_iff hmax hspan hπm u).1 hok
    rw [← toPoly_thetaDet hmax hspan, h0, CPolynomial.toPoly_zero] at this; exact this (Ideal.zero_mem _)
  have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
  have hθ' : Risch.GC.K.checkFibreK S (thetaCurve C.n mc u) (powBK C.n) fw = true := hθ
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    gt_iff_lt] at hθ'
  obtain ⟨⟨⟨hA, hSum⟩, hLen⟩, hD⟩ := hθ'
  -- each θ-place's facts
  have hfact : ∀ w ∈ fw.places, Fact (Irreducible (tp w.μ)) ∧ (tp w.μ).Monic := by
    intro w hw
    have h := (hA w hw).1
    simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hμlc⟩, _⟩, hcμ⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
    exact ⟨⟨S.sound _ _ hcμ⟩, Risch.GC.K.monic_of_lc hμlc⟩
  simp only [Risch.GC.K.checkFibreK, fibreTr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    gt_iff_lt, List.length_map]
  refine ⟨⟨⟨fun w' hw' => ?_, ?_⟩, hLen⟩, fun x hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨hf, -⟩ := hfact w hw
    exact ⟨placeTr_check S hB hmax hspan hπm hπi u hok w (hA w hw).1 NC (hNθ w hw) (hNC w hw), (hA w hw).2⟩
  · rw [List.map_map]; exact hSum
  · change x ∈ (Risch.GC.K.fibrePairs fw.places.length).zip (fw.sep.map (toB C.n mc u)) at hx
    change ∀ x ∈ (Risch.GC.K.fibrePairs fw.places.length).zip fw.sep, _ at hD
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    rw [List.length_zip, List.length_map] at hk
    have hkp : k < (Risch.GC.K.fibrePairs fw.places.length).length := lt_of_lt_of_le hk (min_le_left _ _)
    have hks : k < fw.sep.length := lt_of_lt_of_le hk (min_le_right _ _)
    set pr := (Risch.GC.K.fibrePairs fw.places.length)[k]
    have hxe : x = (pr, toB C.n mc u (fw.sep[k]'hks)) := by
      rw [← hxk, List.getElem_zip, List.getElem_map]
    obtain ⟨hij, hjr⟩ := Risch.GC.K.mem_fibrePairs (List.getElem_mem hkp)
    have hxθ : (pr, fw.sep[k]'hks) ∈ (Risch.GC.K.fibrePairs fw.places.length).zip fw.sep := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by rw [List.length_zip]; exact lt_min hkp hks, by rw [List.getElem_zip]⟩
    have hθc := hD _ hxθ
    subst hxe
    set i := pr.1
    set j := pr.2
    set wi := fw.places[i]'(by omega)
    set wj := fw.places[j]'hjr
    set sp := fw.sep[k]'hks
    have hgi : (fw.places.map (placeTr C B mc u · NC)).getD i default = placeTr C B mc u wi NC := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map]
    have hgj : (fw.places.map (placeTr C B mc u · NC)).getD j default = placeTr C B mc u wj NC := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map]
    have hgiθ : fw.places.getD i default = wi := by rw [List.getD_eq_getElem _ _ (by omega)]
    have hgjθ : fw.places.getD j default = wj := by rw [List.getD_eq_getElem _ _ hjr]
    simp only [hgi, hgj, decide_eq_true_eq, Bool.and_eq_true]
    simp only [hgiθ, hgjθ, decide_eq_true_eq, Bool.and_eq_true] at hθc
    have hwi : wi ∈ fw.places := List.getElem_mem _
    have hwj : wj ∈ fw.places := List.getElem_mem _
    obtain ⟨hfi, hmi⟩ := hfact wi hwi
    obtain ⟨hfj, hmj⟩ := hfact wj hwj
    obtain ⟨Yi, YCi, odi, hYi, hYCi, hnumi, hd0i, hd1i, hodNi⟩ :=
      placeTr_data S hB hmax hspan hπm hπi u hok wi (hA wi hwi).1 NC (hNθ wi hwi) (hNC wi hwi)
    obtain ⟨Yj, YCj, odj, hYj, hYCj, hnumj, hd0j, hd1j, hodNj⟩ :=
      placeTr_data S hB hmax hspan hπm hπi u hok wj (hA wj hwj).1 NC (hNθ wj hwj) (hNC wj hwj)
    obtain ⟨⟨⟨-, hin⟩, -⟩, hout⟩ := hθc
    have hdi : sord wi.μ (max (wi.M + 1) (wi.ys.length + 1)) (Risch.GC.K.PlaceWK.elemSeries (thetaCurve C.n mc u)
        (powBK C.n) wi (max (wi.M + 1) (wi.ys.length + 1)) sp).2 = 0 := theta_den_sord (thetaCurve C.n mc u) wi hmi sp
    have hdj : sord wj.μ (max (wj.M + 1) (wj.ys.length + 1)) (Risch.GC.K.PlaceWK.elemSeries (thetaCurve C.n mc u)
        (powBK C.n) wj (max (wj.M + 1) (wj.ys.length + 1)) sp).2 = 0 := theta_den_sord (thetaCurve C.n mc u) wj hmj sp
    rw [hdi] at hin
    rw [hdj] at hout
    have hZi := thetaSepIn (thetaCurve C.n mc u) wi hmi Yi hYi sp (by have := hNθ wi hwi; omega) hin
    have : Fact (Irreducible (tp (placeTr C B mc u wi NC).μ)) := hfi
    have : Fact (Irreducible (tp (placeTr C B mc u wj NC).μ)) := hfj
    have hZj := thetaSepOut (thetaCurve C.n mc u) wj hmj Yj hYj sp (by have := hNθ wj hwj; omega) hout
    have hI := sepIn_of_series (placeTr C B mc u wi NC) hmi YCi hYCi odi hd0i hd1i hodNi (toB C.n mc u sp) _
        (hnumi sp) hZi
    have hO := sepOut_of_series (placeTr C B mc u wj NC) hmj YCj hYCj odj hd0j hd1j hodNj (toB C.n mc u sp) _
        (hnumj sp) hZj
    exact ⟨⟨hI, hO.1⟩, hO.2⟩

end Fibre

end Risch.GC.C2
