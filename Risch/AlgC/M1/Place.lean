import Risch.AlgC.M1.RootSer

/-!
# ADR 0054 stage M1c: the Hensel factorization of a place of `yⁿ = T`

On a curve `yⁿ = T` (`superF C = some T`), `f(x(t), Y_N + t^N Z) = (Y_N + t^N Z)ⁿ − T(x(t))`
(`fPS_super`). If `Y = tʳ·S` is a root (`Yⁿ = T(x(t))`) and `Y = Y_N + t^N R`, then
`fPS = t^{(n−1)r + N}·P` with `P mod t = n·S(0)ⁿ⁻¹·(Z − R(0))` (`fPS_fac_gen`): P3's
`fPS_infW_fac`, for any witness, both for unramified (`r = 0`) and ramified (`r = 1`) places.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- **`f(x(t), Y_N + t^N Z) = (Y_N + t^N Z)ⁿ − T(x(t))`** on `yⁿ = T`. -/
lemma fPS_super {C : Curve} {T : PQ} (hT : superF C = some T) (w : PlaceW) :
    fPS C w = yZ w ^ C.n - Polynomial.C (Polynomial.aeval (xPS w) (tp T)) := by
  obtain ⟨hV, hdrop, hTe⟩ := superF_valid hT
  have hlen : C.low.length = C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hlowi : ∀ i, 1 ≤ i → i < C.n → C.low.getD i 0 = 0 := by
    intro i hi1 hin
    have hm : C.low[i]'(by omega) ∈ C.low.drop 1 := by
      rw [List.mem_iff_getElem]; exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa using (List.all_eq_true.1 hdrop) _ hm
  rw [fPS, Risch.GC.list_sum_range, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega)]
  have hmid : ∑ i ∈ Finset.Ico 1 C.n, Polynomial.C (Polynomial.aeval (xPS w)
      (tp (coefA C i))) * yZ w ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    rw [coefA, if_neg (by omega), hlowi i h1 h2, CPolynomial.toPoly_zero, map_zero, map_zero, zero_mul]
  rw [hmid, coefA, coefA, if_neg (by omega), if_pos rfl, show C.low.getD 0 0 = -T by rw [hTe, neg_neg],
    CPolynomial.toPoly_neg, CPolynomial.toPoly_one, map_one, map_neg, map_neg, pow_zero, mul_one,
    map_one, one_mul]
  ring

/-- **The factorization** `fPS = t^{(n−1)r + N}·P`, `P mod t = n·S(0)ⁿ⁻¹·(Z − R(0))`. -/
lemma fPS_fac_gen {C : Curve} {T : PQ} (hT : superF C = some T) (w : PlaceW) (r : ℕ)
    (hrN' : r < w.ys.length) (Sk R : PowerSeries (Kμ w.μ))
    (hY : (PowerSeries.X ^ r * Sk) ^ C.n = Polynomial.aeval (xPS w) (tp T))
    (hW : PowerSeries.X ^ r * Sk = yPS w + PowerSeries.X ^ w.ys.length * R) :
    ∃ P : (PowerSeries (Kμ w.μ))[X], fPS C w =
        Polynomial.C (PowerSeries.X ^ ((C.n - 1) * r + w.ys.length)) * P ∧
      P.map PowerSeries.constantCoeff = Polynomial.C ((C.n : Kμ w.μ) * PowerSeries.constantCoeff Sk ^ (C.n - 1)) *
        (Polynomial.X - Polynomial.C (PowerSeries.constantCoeff R)) := by
  have hrN : r ≤ w.ys.length := hrN'.le
  set N := w.ys.length
  set Y : (PowerSeries (Kμ w.μ))[X] := Polynomial.X - Polynomial.C R with hYd
  set A : (PowerSeries (Kμ w.μ))[X] := Polynomial.C (PowerSeries.X ^ r * Sk)
  set E : (PowerSeries (Kμ w.μ))[X] := Polynomial.C Sk + Polynomial.C (PowerSeries.X ^ (N - r)) * Y
  have hyZ : yZ w = A + Polynomial.C (PowerSeries.X ^ N) * Y := by
    rw [yZ, hYd, show A = Polynomial.C (PowerSeries.X ^ r * Sk) from rfl, hW]
    simp only [map_add, map_mul]
    ring
  have hAB : A + Polynomial.C (PowerSeries.X ^ N) * Y = Polynomial.C (PowerSeries.X ^ r) * E := by
    have : (PowerSeries.X : PowerSeries (Kμ w.μ)) ^ N = PowerSeries.X ^ r * PowerSeries.X ^ (N - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrN]
    rw [show A = Polynomial.C (PowerSeries.X ^ r * Sk) from rfl, this]
    simp only [E, map_mul, map_add]
    ring
  have hA : A = Polynomial.C (PowerSeries.X ^ r) * Polynomial.C Sk := by
    rw [show A = Polynomial.C (PowerSeries.X ^ r * Sk) from rfl, ← map_mul]
  set Q' : (PowerSeries (Kμ w.μ))[X] := ∑ i ∈ Finset.range C.n, E ^ i * Polynomial.C Sk ^ (C.n - 1 - i)
  refine ⟨Q' * Y, ?_, ?_⟩
  · rw [fPS_super hT, ← hY, hyZ]
    have hgeom := geom_sum₂_mul (A + Polynomial.C (PowerSeries.X ^ N) * Y) A C.n
    rw [show Polynomial.C ((PowerSeries.X ^ r * Sk) ^ C.n) = A ^ C.n by rw [map_pow], ← hgeom,
      add_sub_cancel_left]
    have hterm : ∀ i ∈ Finset.range C.n, (A + Polynomial.C (PowerSeries.X ^ N) * Y) ^ i *
        A ^ (C.n - 1 - i) = Polynomial.C (PowerSeries.X ^ (r * (C.n - 1))) *
          (E ^ i * Polynomial.C Sk ^ (C.n - 1 - i)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [hAB, hA, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul]
      have : r * (C.n - 1) = r * i + r * (C.n - 1 - i) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [this, pow_add, map_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, pow_add, map_mul, mul_comm (C.n - 1) r]
    ring
  · have hX0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries (Kμ w.μ)) ^ (N - r)) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    have hE : E.map PowerSeries.constantCoeff = Polynomial.C (PowerSeries.constantCoeff Sk) := by
      simp only [E, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hX0, map_zero,
        zero_mul, add_zero]
    rw [Polynomial.map_mul, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_pow, hE, Polynomial.map_C]
    rw [hYd, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hsum : ∑ i ∈ Finset.range C.n, Polynomial.C (PowerSeries.constantCoeff Sk) ^ i *
        Polynomial.C (PowerSeries.constantCoeff Sk) ^ (C.n - 1 - i) =
        Polynomial.C ((C.n : Kμ w.μ) * PowerSeries.constantCoeff Sk ^ (C.n - 1)) := by
      rw [Finset.sum_congr rfl fun i hi => by
        rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.1 hi; omega)]]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, map_natCast, ← map_pow]
    rw [hsum]

end Risch.AlgC.M1
