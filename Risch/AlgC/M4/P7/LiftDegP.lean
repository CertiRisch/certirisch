import Risch.AlgC.M4.P7.LiftDivP
import Risch.AlgC.M4.P6.DegZero
import Risch.AlgC.M4.P6.ResNZ

/-!
# ADR 0062 P7 (A2, step 5): coordinates, and `deg X_𝕂 ≥ 0` when `L(X) ≠ 0`

`exists_coords_clear`: every `z ∈ FF C` has `q·z = Σ bₖ yᵏ` with `q ≠ 0` and `bₖ` polynomials (clear the denominators
of `z`'s coordinates over `K(x)`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

theorem exists_coords_clear (hC : ClassPShape C) (z : FF C) :
    ∃ (q : K[X]) (b : Fin C.n → K[X]), q ≠ 0 ∧ InRK C (algebraMap K[X] (FF C) q * z) b := by
  classical
  have hlen : C.low.length = C.n := hC.2.1
  have hm : C.toPolyK.Monic := (Risch.GC.K.toPoly_monic C).map _
  have hdeg : C.toPolyK.natDegree = C.n := Risch.GC.K.natDegree_toPolyK C hlen
  have hn : 1 ≤ C.n := by have := hC.1; omega
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
  set P' := P %ₘ C.toPolyK with hP'
  have hPP : AdjoinRoot.mk C.toPolyK P = AdjoinRoot.mk C.toPolyK P' := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨P /ₘ C.toPolyK, ?_⟩
    have := modByMonic_add_div P C.toPolyK
    rw [hP']
    linear_combination this.symm
  have hP'deg : P'.natDegree < C.n := by
    rw [← hdeg]; exact natDegree_modByMonic_lt _ hm (fun h => by rw [h, natDegree_one] at hdeg; omega)
  set c : Fin C.n → RatFunc K := fun k => P'.coeff k with hc
  set q : K[X] := ∏ k, (c k).denom with hq
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => RatFunc.denom_ne_zero _
  set b : Fin C.n → K[X] := fun k => (c k).num * ∏ j ∈ Finset.univ.erase k, (c j).denom with hb
  have hkey : ∀ k, algebraMap K[X] (RatFunc K) (b k) = algebraMap K[X] (RatFunc K) q * c k := fun k => by
    have hd : ∀ j, algebraMap K[X] (RatFunc K) (c j).denom ≠ 0 := fun j =>
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (RatFunc.denom_ne_zero _)
    rw [hb, hq, map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j =>
      algebraMap K[X] (RatFunc K) (c j).denom) (Finset.mem_univ k)]
    have hck : algebraMap K[X] (RatFunc K) (c k).num = c k * algebraMap K[X] (RatFunc K) (c k).denom :=
      (div_eq_iff (hd k)).1 (RatFunc.num_div_denom (c k))
    rw [hck]
    ring
  refine ⟨q, b, hq0, ?_⟩
  rw [InRK, hPP, ← AdjoinRoot.aeval_eq, aeval_eq_sum_range' hP'deg, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => algebraMap K[X] (FF C) q * P'.coeff i • AdjoinRoot.root C.toPolyK ^ i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), ← mul_assoc, ← map_mul,
    ← hkey]
  rfl

section Int

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- Finitely many elements become `σ`-integral after multiplying by a power of `p`. -/
theorem exists_pow_int (S : Finset K) : ∃ N : ℕ, ∀ a ∈ S, ‖σ ((p : K) ^ N * a)‖ ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨N, hN⟩ := ih
    have hp : ‖((p : ℚ_[p]))‖ < 1 := Padic.norm_p_lt_one
    have hp0 : 0 < ‖((p : ℚ_[p]))‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖((p : ℚ_[p]))‖ ^ M * ‖σ a‖ ≤ 1 := by
      by_cases ha0 : ‖σ a‖ = 0
      · exact ⟨0, by rw [ha0, mul_zero]; exact zero_le_one⟩
      · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0))) hp
        refine ⟨M, ?_⟩
        have hpos : 0 < ‖σ a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
        have := mul_lt_mul_of_pos_right hM hpos
        rw [inv_mul_cancel₀ (ne_of_gt hpos)] at this
        exact this.le
    refine ⟨max N M, fun b hb => ?_⟩
    have hle : ∀ (N' : ℕ) (c : K), N' ≤ max N M → ‖((p : ℚ_[p]))‖ ^ N' * ‖σ c‖ ≤ 1 →
        ‖σ ((p : K) ^ max N M * c)‖ ≤ 1 := fun N' c hN' h => by
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hp.le hN')
        (norm_nonneg _)) h
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hle M b (le_max_right _ _) hM
    · have := hN b hb
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow] at this
      exact hle N b (le_max_left _ _) this

/-- **Coordinates with `σ`-integral coefficients.** -/
theorem exists_coords_int (hC : ClassPShape C) (z : FF C) :
    ∃ (q : K[X]) (b : Fin C.n → K[X]), q ≠ 0 ∧ InRK C (algebraMap K[X] (FF C) q * z) b ∧
      (∀ j, ‖σ (q.coeff j)‖ ≤ 1) ∧ ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1 := by
  classical
  obtain ⟨q, b, hq0, hb⟩ := exists_coords_clear C hC z
  set S : Finset K := (Finset.univ.biUnion fun k => (b k).support.image (b k).coeff) ∪ q.support.image q.coeff
  obtain ⟨N, hN⟩ := exists_pow_int σ S
  set c : K := (p : K) ^ N
  have hc0 : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨Polynomial.C c * q, fun k => Polynomial.C c * b k, mul_ne_zero (Polynomial.C_ne_zero.2 hc0) hq0, ?_,
    fun j => ?_, fun k j => ?_⟩
  · unfold InRK at hb ⊢
    rw [map_mul, mul_assoc, hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, ← mul_assoc]
    congr 2
  · rw [coeff_C_mul]
    by_cases hj : j ∈ q.support
    · exact hN _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hj, rfl⟩))
    · rw [Polynomial.notMem_support_iff.1 hj, mul_zero, map_zero, norm_zero]; exact zero_le_one
  · rw [coeff_C_mul]
    by_cases hj : j ∈ (b k).support
    · exact hN _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩))
    · rw [Polynomial.notMem_support_iff.1 hj, mul_zero, map_zero, norm_zero]; exact zero_le_one

end Int

end Risch.AlgC.M4.P7
