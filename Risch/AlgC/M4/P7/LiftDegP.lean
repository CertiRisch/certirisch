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

end Risch.AlgC.M4.P7
