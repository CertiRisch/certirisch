import Risch.AlgC.M4.P6.RamWit
import Risch.AlgC.M4.P6.ResField

/-!
# ADR 0062 P6 (§2.27, A): a checked witness at a ramified place of P (assembly)

Milestone 3's `exists_checked_of_resMapK` (G5/K/PlaceWit, unramified, Kummer) at a ramified place of class P, from
`ram_branch` (the normalized branch), `ram_hensel` (the Hensel data, `M = N + e − 1`), `unif_order` (the
uniformizer) and `ringHom_ext_OC_P` (the residue map).

This file: the bridge from `evalSerL` of the curve over the residue field to the `coefA` sums of `Risch.GC.K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `F(x, y)` over a `K`-algebra field, as `Σ aᵢ(x)·yⁱ` with `Risch.GC.K.coefA`. -/
lemma evalSerL_toPoly_map (C : Curve K) {L : Type} [Field L] [Algebra K L] (x y : PowerSeries L) :
    evalSerL (C.toPoly.map (mapRingHom (algebraMap K L))) x y =
      ∑ i ∈ Finset.range (C.n + 1), Polynomial.aeval x (CPolynomial.toPoly (coefA C i)) * y ^ i := by
  rw [← Risch.G5.K.sum_coefA C, Polynomial.map_sum]
  simp only [evalSerL, Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, coe_mapRingHom, coe_eval₂RingHom, Polynomial.eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_def]
  congr 2
  ext c : 1
  rw [RingHom.comp_apply, PowerSeries.algebraMap_apply]

end Risch.AlgC.M4.P6
