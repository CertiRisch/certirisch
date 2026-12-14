import Risch.GC.C4b.Defs
import Risch.AlgC.M4.P5.LinIff

/-!
# ADR 0065 C4b-S1: a solution of the system is an antiderivative

* `col_identity_C`: `E·V·(xⁱ b_j)′ = Σ_l col_{(i,j)}[l]·b_l` for any `checkDeriv`-passing `(E, M)` (P5's `col_identity`
  in `FF C`);
* `deriv_algPart`: `E·V·(Σ_t c_t xⁱᵗ b_jᵗ)′ = Σ_l (Σ_t c_t col_t[l])·b_l`;
* **`sysC_sound`** (C4b-S1).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C3 Risch.GC.C4
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC4bs (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- **The column identity** for one monomial. -/
theorem col_identity_C {D : DerivW} (hD : checkDeriv C B D = true) (V : PQ) {i j : ℕ} (hj : j < C.n) :
    ιA (tp D.E) * ιA (tp V) * (ιA (X ^ i) * Risch.GC.K.bE C B j)′ =
      ∑ l ∈ Finset.range C.n, ιA (tp (lget (Risch.AlgC.M4.P5.colP C.n V D (i, j)) l)) * Risch.GC.K.bE C B l := by
  have hcol : ∀ l ∈ Finset.range C.n, ιA (tp (lget (Risch.AlgC.M4.P5.colP C.n V D (i, j)) l)) =
      ιA (tp V) * ((i : FF C) * ιA X ^ (i - 1) * ιA (tp D.E) * (if l = j then 1 else 0) +
        ιA X ^ i * ιA (tp (mget D.M j l))) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [Risch.AlgC.M4.P5.colP, lget, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
      List.getElem_range]
    simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, pC, pX, CPolynomial.C_toPoly,
      CPolynomial.X_toPoly, map_mul, map_add, map_pow, apply_ite (fun p : PQ => ιA (tp p)), CPolynomial.toPoly_one,
      CPolynomial.toPoly_zero, map_one, map_zero]
    rw [show (algebraMap ℚ[X] (FF C)) (Polynomial.C (i : ℚ)) = (i : FF C) by
      rw [Polynomial.C_eq_natCast, map_natCast]]
  rw [Finset.sum_congr rfl fun l hl => by rw [hcol l hl]]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range, if_pos hj]
  have hxi : (ιA X ^ i)′ = (i : FF C) * ιA X ^ (i - 1) := by
    rw [Derivation.leibniz_pow, deriv_ιA, Polynomial.derivative_X, map_one, smul_eq_mul, nsmul_eq_mul, mul_one]
  rw [map_pow, Derivation.leibniz, hxi, smul_eq_mul, smul_eq_mul]
  have hd : ιA (tp D.E) * (Risch.GC.K.bE C B j)′ =
      ∑ k ∈ Finset.range C.n, ιA (tp (mget D.M j k)) * Risch.GC.K.bE C B k := deriv_bE hD hj
  have hsum : ∑ l ∈ Finset.range C.n, ιA (tp V) * (ιA X ^ i * ιA (tp (mget D.M j l))) * Risch.GC.K.bE C B l =
      ιA (tp V) * ιA X ^ i * ∑ l ∈ Finset.range C.n, ιA (tp (mget D.M j l)) * Risch.GC.K.bE C B l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, ← hd]
  ring

end Risch.GC.C4b
