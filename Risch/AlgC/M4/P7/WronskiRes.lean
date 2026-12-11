import Risch.AlgC.M4.P7.WronskiTaylor
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# ADR 0062 P7 (B, P7-S3 step 3): along a branch, `Φ(P) = 0` iff `F ∣ P`

For `F` monic and irreducible in `K[x][y]` (`K` a field):
* `Res_y(F, P) = 0 → F ∣ P` (`dvd_of_resultant_eq_zero`): over `K(x)`, `F` is irreducible (Gauss), so a common
  factor is `F` itself; monic division descends to `K[x]`;
* along A's branch `Φ`, `Φ(P) = 0 → Res_y(F, P) = 0` (`resultant_eq_zero_of_Φ`): `F·p + P·q = Res` (Mathlib's
  Bézout form of the resultant) and `r(x_A + s) = 0` forces `r = 0` (`eval₂_shift_eq_zero`);
* so `Φ(P) = 0 ↔ F ∣ P` (`Φ_eq_zero_iff`); in particular `Φ(H) = 0` with `deg_y H < n` gives `H = 0`.
-/

open Polynomial Risch.GC

namespace Risch.AlgC.M4.P7

open Risch.AlgC.M4

section Res

variable {K : Type} [Field K]

theorem eval₂_shift_eq_zero (r : K[X]) (a : K)
    (h : r.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X) = 0) : r = 0 := by
  have hring : (eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X) : K[X] →+* PowerSeries K) =
      (Polynomial.coeToPowerSeries.ringHom (R := K)).comp (Polynomial.compRingHom (X + C a)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [Polynomial.coeToPowerSeries.ringHom]
    · simp [Polynomial.coeToPowerSeries.ringHom, add_comm]
  have h' := congrArg (fun φ : K[X] →+* PowerSeries K => φ r) hring
  simp only [coe_eval₂RingHom, RingHom.comp_apply] at h'
  rw [h] at h'
  have h2 : (r.comp (X + C a) : PowerSeries K) = 0 := by
    simpa [Polynomial.coeToPowerSeries.ringHom] using h'.symm
  rw [Polynomial.coe_eq_zero_iff, ← taylor_apply, taylor_eq_zero] at h2
  exact h2

/-- **`Res_y(F, P) = 0 → F ∣ P`** for `F` monic irreducible. -/
theorem dvd_of_resultant_eq_zero (F P : K[X][X]) (hFm : F.Monic) (hF : Irreducible F)
    (h : resultant F P = 0) : F ∣ P := by
  classical
  by_cases hP : P = 0
  · rw [hP]; exact dvd_zero _
  set ι := algebraMap K[X] (RatFunc K) with hι
  have hinj : Function.Injective ι := IsFractionRing.injective K[X] (RatFunc K)
  have hres : resultant (F.map ι) (P.map ι) = 0 := by
    have := resultant_map_map (f := F) (g := P) (m := F.natDegree) (n := P.natDegree) ι
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at *
    rw [this, show resultant F P F.natDegree P.natDegree = resultant F P from rfl, h, map_zero]
  rw [resultant_eq_zero_iff] at hres
  have hirr : Irreducible (F.map ι) := (hFm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).1 hF
  have hdvd : F.map ι ∣ P.map ι := by
    by_contra hnd
    exact hres.2 ((hirr.coprime_iff_not_dvd).2 hnd)
  exact (hFm.isPrimitive.dvd_iff_fraction_map_dvd_fraction_map (RatFunc K)).2 hdvd

end Res

section Branch

variable {K : Type} [Field K]

variable (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
  (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0)

local notation "Φ" => evalHomL (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA)

include hA hfy

theorem Φ_F : Φ C.toPoly = 0 := by rw [← evalSerL_eq]; exact (branchA_spec C xA yA hA hfy).1

theorem resultant_eq_zero_of_Φ (P : K[X][X]) (hn : C.toPoly.natDegree ≠ 0) (hP : Φ P = 0) :
    resultant C.toPoly P = 0 := by
  obtain ⟨p, q, -, -, he⟩ := exists_mul_add_mul_eq_C_resultant C.toPoly P le_rfl le_rfl (Or.inl hn)
  have h := congrArg Φ he
  rw [map_add, map_mul, map_mul, Φ_F C xA yA hA hfy, hP, zero_mul, zero_mul, add_zero] at h
  refine eval₂_shift_eq_zero _ xA ?_
  rw [← h.symm.trans rfl]
  simp [evalHomL]

/-- **`Φ(P) = 0 ↔ F ∣ P`** for `F` irreducible (of positive degree in `y`). -/
theorem Φ_eq_zero_iff (hF : Irreducible C.toPoly) (hn : C.toPoly.natDegree ≠ 0) (P : K[X][X]) :
    Φ P = 0 ↔ C.toPoly ∣ P := by
  constructor
  · intro hP
    exact dvd_of_resultant_eq_zero _ _ (Risch.GC.K.toPoly_monic C) hF (resultant_eq_zero_of_Φ C xA yA hA hfy P hn hP)
  · rintro ⟨Q, rfl⟩
    rw [map_mul, Φ_F C xA yA hA hfy, zero_mul]

/-- `Φ(H) = 0` with `deg_y H < deg_y F` gives `H = 0`. -/
theorem eq_zero_of_Φ (hF : Irreducible C.toPoly) (hn : C.toPoly.natDegree ≠ 0) (H : K[X][X])
    (hH : H.natDegree < C.toPoly.natDegree) (h0 : Φ H = 0) : H = 0 := by
  by_contra hne
  have := Polynomial.natDegree_le_of_dvd ((Φ_eq_zero_iff C xA yA hA hfy hF hn H).1 h0) hne
  omega

end Branch

end Risch.AlgC.M4.P7
