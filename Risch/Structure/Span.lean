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

/-- Rational coefficients are constants: `D(Σ rⱼgⱼ) = Σ rⱼ·Dgⱼ`. -/
theorem D_combQ {n m : ℕ} (T : Tower n) (r : Fin m → ℚ) (g : Fin m → Lvl n) :
    T.D (combQ r g) = combQ r (fun i => T.D (g i)) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  unfold combQ
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show T.D ((r j : ℚ) : Lvl n) = 0 from Run.deriv_ratCast (L := Lvl n) _, mul_zero, add_zero]

/-- `combQ` is linear in the coefficients: negation. -/
theorem combQ_neg {n m : ℕ} (r : Fin m → ℚ) (g : Fin m → Lvl n) :
    combQ (-r) g = -combQ r g := by
  unfold combQ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, Rat.cast_neg, neg_mul]

/-- Every denominator divides the common denominator. -/
theorem dvd_denL {m : ℕ} (r : Fin m → ℚ) (j : Fin m) : (r j).den ∣ denL r := by
  unfold denL
  have key : ∀ l : List (Fin m), j ∈ l →
      (r j).den ∣ l.foldr (fun j acc => Nat.lcm (r j).den acc) 1 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons i l ih =>
      rcases List.mem_cons.mp hl with rfl | h
      · exact Nat.dvd_lcm_left _ _
      · exact (ih h).trans (Nat.dvd_lcm_right _ _)
  exact key _ (List.mem_finRange j)

/-- With `N` the common denominator, `N·rⱼ` is an integer, namely its numerator. -/
theorem denL_mul_num {m : ℕ} (r : Fin m → ℚ) (j : Fin m) :
    ((((denL r : ℚ) * r j).num : ℤ) : ℚ) = (denL r : ℚ) * r j := by
  obtain ⟨k, hk⟩ := dvd_denL r j
  have h1 : (denL r : ℚ) * r j = (((k : ℤ) * (r j).num : ℤ) : ℚ) := by
    rw [hk, Nat.cast_mul, mul_comm ((r j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    push_cast
    ring
  rw [h1, Rat.num_intCast]

/-- `D(xᵐ)/xᵐ = m·Dx/x` for an integer power. -/
theorem D_zpow_div {K : Type*} [Field K] (D : Derivation ℤ K K) (x : K) (m : ℤ) (hx : x ≠ 0) :
    D (x ^ m) / x ^ m = (m : K) * (D x / x) := by
  rw [Derivation.leibniz_zpow, zpow_sub_one₀ hx, zsmul_eq_mul, smul_eq_mul]
  field_simp

/-- The radical `∏ ρⱼ^{eⱼ}` is nonzero, and its logarithmic derivative is `Σ eⱼ·ρⱼ′/ρⱼ`. -/
theorem logDeriv_radProd {n m : ℕ} (T : Tower n) (e : Fin m → ℤ) (ρ : Fin m → Lvl n)
    (hρ : ∀ i, ρ i ≠ 0) :
    radProd e ρ ≠ 0 ∧ T.D (radProd e ρ) / radProd e ρ = ∑ i, (e i : Lvl n) * (T.D (ρ i) / ρ i) := by
  unfold radProd
  have key : ∀ s : Finset (Fin m), (∏ j ∈ s, ρ j ^ e j) ≠ 0 ∧
      T.D (∏ j ∈ s, ρ j ^ e j) / (∏ j ∈ s, ρ j ^ e j) =
        ∑ i ∈ s, (e i : Lvl n) * (T.D (ρ i) / ρ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨h0, h1⟩ := ih
      have hp : ρ a ^ e a ≠ 0 := zpow_ne_zero _ (hρ a)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine ⟨mul_ne_zero hp h0, ?_⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← h1, ← D_zpow_div T.D _ _ (hρ a)]
      field_simp
      ring
  exact key Finset.univ

end Risch
