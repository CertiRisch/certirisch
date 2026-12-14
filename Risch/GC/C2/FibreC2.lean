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

end Risch.GC.C2
