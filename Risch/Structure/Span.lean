import Risch.Structure.Check
import Risch.P11b.Spec.BaseTotal

/-!
# ℚ-span membership in `Lvl k`: the facts behind S4 and S5 (ADR 0006, D2)

* `coeffRows_comb_eq_zero_iff`: a `K`-combination `Σ cⱼ·vⱼ` of fractions over `K` vanishes iff
  every coefficient row of the family is orthogonal to `c`. The rows are the coefficients of `xᵉ`
  in `E·vⱼ` over the common denominator `E` (`coeffRows`), and `coeffRows_sum` rebuilds each `vⱼ`
  from them.
* `combQ_snoc`: `combQ` of a family with one more member.
-/

namespace Risch

open Polynomial Risch.Run Risch.Exp Risch.P11b
open CompPoly (CPolynomial)

section Generic

variable {K : Type} [Field K] [DecidableEq K]

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- **A combination of fractions vanishes iff every coefficient row is orthogonal to it.** -/
theorem coeffRows_comb_eq_zero_iff {N : ℕ} (v : Fin N → Frac K) (c : Fin N → K) :
    ∑ j, Frac.C (c j) * v j = 0 ↔
      ∀ row ∈ (coeffRows fun j => (v j).1).2, ∑ j, c j * row j = 0 := by
  set E := lcmL fun j => (v j).1.den with hEdef
  set nums : Fin N → Poly K := fun j => (v j).1.num * CPolynomial.divR E (v j).1.den with hnums
  set n := maxDeg nums + 1 with hn
  set h : ℕ → Fin N → K := fun e j => (nums j).coeff e with hh
  have hE : (coeffRows fun j => (v j).1).1 ≠ 0 := lcmL_ne_zero _
  have hrows : (coeffRows fun j => (v j).1).2 = (List.range n).map h := rfl
  -- rebuild each `vⱼ` from the rows
  have hsum : ∑ j, Frac.C (c j) * v j =
      ∑ l : Fin (coeffRows fun j => (v j).1).2.length,
        Frac.mk ⟨CPolynomial.X ^ (l : ℕ), (coeffRows fun j => (v j).1).1, hE⟩ *
          Frac.C (∑ j, c j * (coeffRows fun j => (v j).1).2.get l j) := by
    conv_lhs => arg 2; ext j; rw [← coeffRows_sum v hE j]
    simp only [Finset.mul_sum, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- in `RatFunc K`: `Σₑ sₑ·xᵉ / E`
  have hE' : ι (CPolynomial.toPoly (coeffRows fun j => (v j).1).1) ≠ 0 :=
    RatFunc.algebraMap_ne_zero ((CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr hE)
  have htoRF : Frac.toRF (∑ j, Frac.C (c j) * v j) =
      ι (∑ e ∈ Finset.range n, Polynomial.C (∑ j, c j * h e j) * X ^ e) /
        ι (CPolynomial.toPoly (coeffRows fun j => (v j).1).1) := by
    rw [hsum, ← Frac.toRFHom_apply, map_sum]
    simp only [Frac.toRFHom_apply, Frac.toRF_mul, Frac.toRF_mk, Frac.toRF_C, RatFn.toRatFunc_def]
    rw [show (coeffRows fun j => (v j).1).2 = (List.range n).map h from hrows]
    rw [sum_get_map_range n h (fun e row => ι (CPolynomial.toPoly (CPolynomial.X ^ e)) /
      ι (CPolynomial.toPoly (coeffRows fun j => (v j).1).1) * RatFunc.C (∑ j, c j * row j))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    ring
  constructor
  · intro h0 row hrow
    rw [hrows, List.mem_map] at hrow
    obtain ⟨e, he, rfl⟩ := hrow
    have hP : ∑ e ∈ Finset.range n, Polynomial.C (∑ j, c j * h e j) * X ^ e = 0 := by
      have := htoRF
      rw [h0, Frac.toRF_zero, eq_comm, div_eq_zero_iff, or_iff_left hE',
        map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
      exact this
    have hc := congrArg (fun p => p.coeff e) hP
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
      at hc
    rw [Finset.sum_eq_single e (fun b _ hb => ite_eq_right (Ne.symm hb))
      (fun hne => absurd (List.mem_range.mp he) (by simpa using hne)), ite_eq_left rfl] at hc
    exact hc
  · intro hall
    apply Frac.toRF_injective
    rw [htoRF, Frac.toRF_zero]
    have : ∑ e ∈ Finset.range n, Polynomial.C (∑ j, c j * h e j) * X ^ e = 0 :=
      Finset.sum_eq_zero fun e he => by
        rw [hall (h e) (by rw [hrows]; exact List.mem_map_of_mem (List.mem_range.mpr
          (Finset.mem_range.mp he))), map_zero, zero_mul]
    rw [this, map_zero, zero_div]

end Generic

/-- `combQ` of a family with one more member. -/
theorem combQ_snoc {k m : ℕ} (r : Fin m → ℚ) (c : ℚ) (g : Fin m → Lvl k) (f : Lvl k) :
    combQ (Fin.snoc r c : Fin (m + 1) → ℚ) (Fin.snoc g f : Fin (m + 1) → Lvl k) =
      combQ r g + (c : Lvl k) * f := by
  unfold combQ
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Risch
