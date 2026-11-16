import Risch.NumField.FieldDefs
import Risch.NumField.Irreducible
import Risch.TowerK.Check

/-!
# General number fields: the field structure of `NF P` (ADR 0033, N2: E4, S2a, S2b, S2g)

* **E4** `NF.instField` under `Fact (Irreducible P.poly)`: `⁻¹` is `NF.inv` (CompPoly's `normXgcd`);
  `ratCast := NF.ofRat` and `qsmul := NF.qsmul`, coordinatewise and gcd-free (review M-3); and
  `NF.charZero`, so `Algebra ℚ (NF P)` is Mathlib's `DivisionRing.toRatAlgebra` (one structure).
* **S2a** `fact_irreducible_of_checkIrrZ`; **S2b** `eq_inv_of_checkInv` (without `Fact`, v2 L-1);
  `NF.isAlgebraic`; **S2g** `NF.constCoords`.
Proofs transport through `NF.equivAdjoinRoot` (CompPoly's `Ext.ringEquivQuot`).
-/

namespace Risch.NumField

open CompPoly CompPoly.Extension Risch.GC Polynomial

variable {P : ExtensionParams ℚ}

/-! ## Bridges to `AdjoinRoot P.poly` -/

theorem toPoly_pC (a : ℚ) : CPolynomial.toPoly (pC a) = C a := CPolynomial.C_toPoly a
theorem toPoly_pX : CPolynomial.toPoly pX = (X : ℚ[X]) := CPolynomial.X_toPoly

theorem toPoly_toCPoly (x : NF P) :
    CPolynomial.toPoly x.toCPoly = ∑ i : Fin P.d, C (x.coord i) * X ^ (i : ℕ) := by
  rw [NF.toCPoly, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, toPoly_pC,
    toPoly_pX, i.isLt, ↓reduceDIte]

theorem toPoly_modulusC : CPolynomial.toPoly (modulusC P) = P.poly := by
  rw [modulusC, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, toPoly_pX,
    Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range, ExtensionParams.poly,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, toPoly_pC,
    toPoly_pX, ExtensionParams.lowerCoeffNat_coe]

theorem modulusC_leadingCoeff : (modulusC P).leadingCoeff = 1 := by
  rw [CPolynomial.leadingCoeff_toPoly, toPoly_modulusC]; exact P.monic_poly

theorem toPoly_mod_modulusC (a : PQ) :
    CPolynomial.toPoly (a % modulusC P) = CPolynomial.toPoly a % P.poly := by
  show CPolynomial.toPoly (a.mod (modulusC P)) = _
  rw [CPolynomial.mod_toPoly_eq_smul_mod, modulusC_leadingCoeff, inv_one, one_smul,
    toPoly_modulusC]

theorem equivAdjoinRoot_apply (x : NF P) :
    NF.equivAdjoinRoot P x = AdjoinRoot.mk P.poly (CPolynomial.toPoly x.toCPoly) := by
  rw [toPoly_toCPoly]
  exact Ext.toQuot_eq_mk (P := P) x

theorem equivAdjoinRoot_ofCoord (c : Fin P.d → ℚ) :
    NF.equivAdjoinRoot P (NF.ofCoord c) =
      AdjoinRoot.mk P.poly (∑ i : Fin P.d, C (c i) * X ^ (i : ℕ)) := by
  show Ext.toQuot (Ext.ofFn c : Ext P) = _
  rw [Ext.toQuot_eq_mk]
  simp only [Ext.coeff_ofFn]

theorem mk_mod (p q : ℚ[X]) : AdjoinRoot.mk q (p % q) = AdjoinRoot.mk q p := by
  rw [AdjoinRoot.mk_eq_mk]
  refine ⟨-(p / q), ?_⟩
  have := EuclideanDomain.div_add_mod p q
  linear_combination this

theorem equivAdjoinRoot_ofCPoly (a : PQ) :
    NF.equivAdjoinRoot P (NF.ofCPoly a) = AdjoinRoot.mk P.poly (CPolynomial.toPoly a) := by
  rw [NF.ofCPoly, equivAdjoinRoot_ofCoord]
  set r := CPolynomial.toPoly a % P.poly with hr
  have hdeg : r.natDegree < P.d := by
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0, natDegree_zero]; exact P.d_pos
    · refine (natDegree_lt_iff_degree_lt h0).mpr ?_
      rw [← P.degree_poly]
      exact EuclideanDomain.mod_lt _ (P.monic_poly.ne_zero)
  have hsum : (∑ i : Fin P.d, C ((a % modulusC P).coeff (i : ℕ)) * X ^ (i : ℕ)) = r := by
    rw [as_sum_range_C_mul_X_pow' r hdeg, ← Fin.sum_univ_eq_sum_range
      (fun i => C (r.coeff i) * X ^ i) P.d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr, ← toPoly_mod_modulusC, CPolynomial.toPoly_coeff]
  rw [hsum, hr, mk_mod]

theorem equivAdjoinRoot_ofRat (q : ℚ) :
    NF.equivAdjoinRoot P (NF.ofRat q) = algebraMap ℚ (AdjoinRoot P.poly) q :=
  Ext.toQuot_ofBase (P := P) q

theorem equivAdjoinRoot_qsmul (q : ℚ) (x : NF P) :
    NF.equivAdjoinRoot P (NF.qsmul q x) =
      algebraMap ℚ (AdjoinRoot P.poly) q * NF.equivAdjoinRoot P x :=
  Ext.toQuot_smul (P := P) q x

theorem qsmul_eq_ofRat_mul (q : ℚ) (x : NF P) : NF.qsmul q x = NF.ofRat q * x := by
  apply (NF.equivAdjoinRoot P).injective
  rw [map_mul, equivAdjoinRoot_qsmul, equivAdjoinRoot_ofRat]

/-! ## The inverse -/

/-- When `normXgcd`'s gcd is `1`, `NF.inv x` is an inverse of `x`. -/
theorem mul_inv_of_gcd_one {x : NF P}
    (h : (CPolynomial.normXgcd x.toCPoly (modulusC P)).1 = 1) : x * NF.inv x = 1 := by
  have hinv : NF.inv x = NF.ofCPoly (CPolynomial.normXgcd x.toCPoly (modulusC P)).2.1 := by
    simp only [NF.inv, h, beq_self_eq_true, ↓reduceIte]
  rw [hinv]
  apply (NF.equivAdjoinRoot P).injective
  have hb := CPolynomial.normXgcd_bezout x.toCPoly (modulusC P) 0
  set r := CPolynomial.normXgcd x.toCPoly (modulusC P) 0 with hr
  obtain ⟨g, s, t⟩ := r
  simp only [CPolynomial.Bezout] at hb
  change (g, s, t).1 = 1 at h
  simp only at h
  subst h
  rw [map_mul, map_one, equivAdjoinRoot_apply, equivAdjoinRoot_ofCPoly, ← map_mul,
    ← map_one (AdjoinRoot.mk P.poly), AdjoinRoot.mk_eq_mk]
  have hb' := congrArg CPolynomial.toPoly hb
  rw [CPolynomial.toPoly_one, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_mul, toPoly_modulusC] at hb'
  exact ⟨-CPolynomial.toPoly t, by linear_combination -hb'⟩

/-- Coprime to the modulus: `normXgcd`'s gcd is `1`. -/
theorem gcd_one_of_isCoprime {x : NF P}
    (h : IsCoprime (CPolynomial.toPoly x.toCPoly) P.poly) :
    (CPolynomial.normXgcd x.toCPoly (modulusC P)).1 = 1 := by
  rw [← CPolynomial.toPoly_inj, CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one,
    toPoly_modulusC, normalize_eq_one]
  obtain ⟨a, b, hab⟩ := h
  refine isUnit_of_dvd_one ?_
  rw [← hab]
  exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)

theorem isCoprime_of_mul_eq_one {x y : NF P} (h : x * y = 1) :
    IsCoprime (CPolynomial.toPoly x.toCPoly) P.poly := by
  have h' := congrArg (NF.equivAdjoinRoot P) h
  rw [map_mul, map_one, equivAdjoinRoot_apply, equivAdjoinRoot_apply, ← map_mul,
    ← map_one (AdjoinRoot.mk P.poly), AdjoinRoot.mk_eq_mk] at h'
  obtain ⟨c, hc⟩ := h'
  exact ⟨CPolynomial.toPoly y.toCPoly, -c, by linear_combination hc⟩

/-- **S2b.** -/
theorem eq_inv_of_checkInv {x y : NF P} (h : checkInv x y = true) :
    y = x⁻¹ := by
  have hxy : x * y = 1 := by simpa [checkInv] using h
  have hx : x * NF.inv x = 1 := mul_inv_of_gcd_one (gcd_one_of_isCoprime (isCoprime_of_mul_eq_one hxy))
  rw [inv_eq_NFinv]
  calc y = y * (x * NF.inv x) := by rw [hx, mul_one]
    _ = (x * y) * NF.inv x := by ring
    _ = NF.inv x := by rw [hxy, one_mul]

theorem NF.mul_inv_cancel' [Fact (Irreducible P.poly)] {x : NF P} (hx : x ≠ 0) :
    x * NF.inv x = 1 := by
  refine mul_inv_of_gcd_one (gcd_one_of_isCoprime ?_)
  refine ((Irreducible.coprime_iff_not_dvd (Fact.out : Irreducible P.poly)).mpr ?_).symm
  intro hd
  apply hx
  apply (NF.equivAdjoinRoot P).injective
  rw [map_zero, equivAdjoinRoot_apply, AdjoinRoot.mk_eq_zero]
  exact hd

theorem NF.inv_zero' : NF.inv (0 : NF P) = 0 := by
  by_cases h : (CPolynomial.normXgcd (0 : NF P).toCPoly (modulusC P)).1 = 1
  · have := mul_inv_of_gcd_one h
    rw [zero_mul] at this
    exact absurd this zero_ne_one
  · simp only [NF.inv]
    split_ifs with h'
    · exact absurd (beq_iff_eq.mp h') h
    · rfl

end Risch.NumField
