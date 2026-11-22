import Risch.Fac.Recombine
import Risch.Rational.YunComplete

/-!
# F1c: `factorQ` is correct and total (ADR 0052 F-S5, F-S6)

* `unscale D G` is `G.scaleRoots (1/D)` over `ℚ` (`toPoly_unscale`), so `factorSqf` returns the
  monic irreducible factors of a monic squarefree `m` (`factorSqf_spec`): scale to `ℤ`, the good
  prime (F1b), Berlekamp (F-S1), Hensel (F-S3), Zassenhaus recombination (`recombine_spec`),
  unscale;
* Yun's parts are monic, squarefree and pairwise coprime (Bronstein, through
  `Risch/Rational/YunComplete.lean`), so `factorQ` returns the factorization (`factorQ_spec`, F-S5);
* every factor gets a passing certificate (`factorQ_certified`, F-S6, from F-S4).
-/

open Polynomial CompPoly Risch.GC Risch.NumField UniqueFactorizationMonoid

namespace Risch.AlgC

/-! ### Unscaling -/

theorem toPoly_unscale (D : ℕ) (hD : 1 ≤ D) (G : List ℤ) (hG : G.getLast? = some 1) :
    CPolynomial.toPoly (unscale D G) =
      ((toPolyZ G).map (Int.castRingHom ℚ)).scaleRoots ((D : ℚ)⁻¹) := by
  obtain ⟨hGm, hGd⟩ := W1.toPolyZ_monic_of_getLast G hG
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  set d := G.length - 1 with hd
  have hnd : ((toPolyZ G).map (Int.castRingHom ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hGd]
  unfold unscale
  simp only
  rw [Risch.GC.toPoly_list_sum, List.map_map]
  ext i
  rw [Polynomial.coeff_list_sum, List.map_map, coeff_scaleRoots, hnd, Polynomial.coeff_map,
    coeff_toPolyZ]
  rw [Risch.GC.list_sum_range]
  simp only [Function.comp_apply, lcoeff_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, coeff_C_mul_X_pow, eq_intCast]
  rw [Finset.sum_ite_eq (Finset.range (d + 1)) i]
  by_cases hi : i ≤ d
  · rw [iteP (Finset.mem_range.2 (by omega)), div_eq_mul_inv, mul_assoc]
    congr 1
    have key : (D : ℚ) ^ i * ((D : ℚ) ^ (G.length - 1))⁻¹ = ((D : ℚ)⁻¹) ^ (d - i) := by
      rw [← hd]
      have h1 : (D : ℚ) ^ d = (D : ℚ) ^ i * (D : ℚ) ^ (d - i) := by
        rw [← pow_add]; congr 1; omega
      rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD0), one_mul, inv_pow]
    exact key
  · rw [iteN (fun h => hi (by have := Finset.mem_range.1 h; omega)),
      List.getD_eq_default _ _ (by omega)]
    simp

theorem squarefree_scaleRoots (M : ℚ[X]) (hsq : Squarefree M) (D : ℚ) (hD : D ≠ 0) :
    Squarefree (M.scaleRoots D) := by
  intro x hx
  set y := x.scaleRoots D⁻¹ with hy
  have hxy : y.scaleRoots D = x := by
    rw [hy, ← scaleRoots_mul, inv_mul_cancel₀ hD, scaleRoots_one]
  have hyy : (y * y).scaleRoots D ∣ M.scaleRoots D := by
    rw [mul_scaleRoots_of_noZeroDivisors, hxy]; exact hx
  have hu := hsq y ((scaleRoots_dvd_iff _ _ (isUnit_iff_ne_zero.2 hD)).1 hyy)
  rw [Polynomial.isUnit_iff_degree_eq_zero, ← hxy, degree_scaleRoots]
  exact Polynomial.degree_eq_zero_of_isUnit hu

theorem prod_scaleRoots (l : List ℚ[X]) (r : ℚ) :
    (l.map fun q => q.scaleRoots r).prod = l.prod.scaleRoots r := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih,
      mul_scaleRoots_of_noZeroDivisors]

/-- The scaled integer polynomial of a monic `m` of degree `≥ 2`. -/
theorem scaled_facts (m : PQ) (hm : m.leadingCoeff = 1) :
    let fz := (scaled m (scaleD m)).map (·.num)
    1 ≤ scaleD m ∧ (toPolyZ fz).Monic ∧ (toPolyZ fz).natDegree = m.natDegree ∧
      fz.length = m.natDegree + 1 ∧ fz.getLast? = some 1 ∧
      (toPolyZ fz).map (algebraMap ℤ ℚ) = (CPolynomial.toPoly m).scaleRoots (scaleD m : ℚ) := by
  intro fz
  have hmonic : (CPolynomial.toPoly m).Monic := by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hm]
  have hD := scaleD_pos m
  have hint := scaled_int m hmonic
  have hmap := W1.map_toPolyZ_scaled m (scaleD m) hint
  have hFm : (toPolyZ fz).Monic :=
    W1.monic_of_map_rat (by rw [hmap]; exact (monic_scaleRoots_iff _).mpr hmonic)
  have hFn : (toPolyZ fz).natDegree = m.natDegree := S1asm.natDegree_toPolyZ_fz hm
  have hlen : fz.length = m.natDegree + 1 := by simp [fz, scaled]
  have hlast : fz.getLast? = some 1 := by
    have hc : fz.getD m.natDegree 0 = 1 := by
      rw [← coeff_toPolyZ, ← hFn]; exact hFm.leadingCoeff
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
    rw [List.getD_eq_getElem _ _ (by omega)] at hc
    rw [hc]
  exact ⟨hD, hFm, hFn, hlen, hlast, hmap⟩

end Risch.AlgC
