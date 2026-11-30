import Risch.AlgC.F2.Defs
import Risch.AlgC.M1.ResPolyDef

/-!
# ADR 0056 stage F2a: the norm is computed (F2-S1)

`normQ b` (interpolated values `res_x(m, b(x, c))`) is Mathlib's resultant in `x` of `m(x)` and
`b(x, z)` (`bivar b`): at each `z = c` the resultant commutes with evaluation (`resultant_map_map`),
the second degree argument may be padded since `m` is monic (`resultant_add_right_deg`), and the
`z`-degree is at most `d·deg b` (`natDegree_resultant_le`), so `d·deg b + 1` points determine it.
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- `b(x, c)` as a polynomial in `x`. -/
lemma map_eval_bivar (b : Poly (NF P)) (c : ℚ) :
    (bivar b).map (Polynomial.evalRingHom c) = tp (atZ b c) := by
  rw [bivar, atZ, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_sum, Function.comp_apply, CPolynomial.toPoly_mul, toPoly_pC, toPoly_toCPoly,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← mul_assoc, ← Polynomial.C_mul, mul_comm (c ^ k)]

lemma natDegree_atZ_le (b : Poly (NF P)) (c : ℚ) : (tp (atZ b c)).natDegree ≤ (bivar b).natDegree := by
  rw [← map_eval_bivar]; exact Polynomial.natDegree_map_le

/-- **The values.** `normAt b c` is the resultant in `x` at `z = c`. -/
lemma normAt_eq (b : Poly (NF P)) (c : ℚ) :
    normAt b c = (Polynomial.resultant (P.poly.map Polynomial.C) (bivar b)).eval c := by
  rw [normAt, Risch.Poly.toPoly_resultant, toPoly_modulusC, ← Polynomial.coe_evalRingHom,
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, ← Polynomial.resultant_map_map,
    Polynomial.map_map, map_eval_bivar]
  rw [show (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id ℚ from by ext; simp,
    Polynomial.map_id]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_atZ_le b c)
  rw [hk, Polynomial.resultant_add_right_deg _ _ _ _ k le_rfl, P.monic_poly.coeff_natDegree, one_pow, one_mul]

lemma natDegree_coeff_bivar_le (b : Poly (NF P)) (j : ℕ) : ((bivar b).coeff j).natDegree ≤ b.natDegree := by
  rw [bivar, Polynomial.finset_sum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  rw [Polynomial.finset_sum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · simp

/-- **The `z`-degree.** -/
lemma natDegree_resultant_bivar_le (b : Poly (NF P)) :
    (Polynomial.resultant (P.poly.map Polynomial.C) (bivar b)).natDegree ≤ P.d * b.natDegree := by
  have h := Risch.AlgC.M1.natDegree_resultant_le (P.poly.map Polynomial.C) (bivar b)
    (P.poly.map Polynomial.C).natDegree (bivar b).natDegree 0 b.natDegree
    (fun i => by rw [Polynomial.coeff_map, Polynomial.natDegree_C]) (natDegree_coeff_bivar_le b)
  refine h.trans (le_of_eq ?_)
  rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, P.natDegree_poly, mul_zero, add_zero]

/-- **F2-S1 (the norm is computed; GCL p. 379).** `normQ b` is the resultant in `x` of `m(x)` and
`b(x, z)`. -/
theorem toPoly_normQ (b : Poly (NF P)) :
    tp (normQ b) = Polynomial.resultant (P.poly.map Polynomial.C) (bivar b) := by
  rw [normQ, CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  symm
  have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) ↑(Finset.range (P.d * b.natDegree + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ fun j _ => (normAt_eq b j).symm
  rw [Finset.card_range]
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  exact_mod_cast Nat.lt_succ_of_le (natDegree_resultant_bivar_le b)

end Risch.AlgC.F2
