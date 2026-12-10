import Risch.AlgC.M4.P6.Model
import Risch.AlgC.M4.P6.RiemHelp

/-!
# ADR 0062 P6-S2 (§2.27): the plane form of milestone 3's infinity specification, for P's datum

`InfDatum.SpecP n F D`: M3-S13 with the plane curve equation `F(X, Y) = 0` (coefficient vectors through
`evalBr`) in place of `Yⁿ = F(X)`. **One change of shape:** item 6 asks `z = YᵃX⁻ᵇ` to have order `≥ 0`
(not `= 0`) with value `u`, because on P a root `u = 0` of `F_n(1, ·)` is allowed (`F` without an `xⁿ` term), and
there `z = y/x` vanishes.

**`specP_infDatumP`**: P's datum (`a = b = e = 1`, `R = F_n(1, ·)`, `br u = (s⁻¹, s⁻¹·U)`) satisfies it when
`F_n(1, ·)` is separable of degree `n`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

/-- **P6-S2's definition.** The plane infinity specification. -/
def InfDatum.SpecP {K : Type*} [Field K] (n : ℕ) (F : K[X][X]) (D : InfDatum K) : Prop :=
  0 < D.e ∧ D.R.Separable ∧ D.e * D.R.natDegree = n ∧
  ∀ u : K, D.R.IsRoot u →
    evalBr (fun j : Fin (n + 1) => F.coeff j) (D.br u) = 0 ∧
    (D.br u).1.orderTop = ((-(D.e : ℤ) : ℤ) : WithTop ℤ) ∧
    0 ≤ ((D.br u).2 ^ D.a * ((D.br u).1 ^ D.b)⁻¹).orderTop ∧
    ((D.br u).2 ^ D.a * ((D.br u).1 ^ D.b)⁻¹).coeff 0 = u ∧
    ∃ α β : ℕ, ((D.br u).2 ^ α * ((D.br u).1 ^ β)⁻¹).orderTop = 1

section Proof

variable {E : Type} [Field E]

lemma vStar_Fst (n : ℕ) (F : E[X][X]) (U : PowerSeries E) :
    vStar n (fun j : Fin (n + 1) => F.coeff j) U = evalSerL (Fst n F) (PowerSeries.C 0 + PowerSeries.X) U := by
  rw [vStar, evalSerL, Fst, Polynomial.map_sum, Polynomial.eval_finsetSum,
    ← Fin.sum_univ_eq_sum_range (fun j => ((monomial j (reflect (n - j) (F.coeff j))).map
      (eval₂RingHom PowerSeries.C (PowerSeries.C 0 + PowerSeries.X))).eval U) (n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_monomial, eval_monomial, map_zero, zero_add, coe_eval₂RingHom]

/-- **P6-S2.** P's infinity datum satisfies the plane specification. -/
theorem specP_infDatumP (n : ℕ) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hmon : F.coeff n = 1) (hsep : (topF n F).Separable) : InfDatum.SpecP n F (infDatumP n F) := by
  refine ⟨Nat.one_pos, hsep, by show 1 * (topF n F).natDegree = n; rw [one_mul]; exact topF_natDegree n F hmon,
    fun u hu => ?_⟩
  have hs : (derivative (topF n F)).eval u ≠ 0 :=
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id E) hsep hu
  obtain ⟨hroot, hcc⟩ := brInf_spec n F u hu hs
  have hM : ∀ k : Fin (n + 1), (F.coeff k).natDegree + k ≤ n := fun k => by
    have := Risch.AlgC.M4.natDegree_coeff_le n F hsh k
    have hk := k.2
    omega
  refine ⟨?_, ?_, ?_, ?_, 0, 1, ?_⟩
  · show evalBr _ (sInv, sInv * HahnSeries.ofPowerSeries ℤ E (brInf n F u)) = 0
    rw [evalBr_inf n _ hM, vStar_Fst, ← shiftX_eval, hroot.eq_zero, map_zero, mul_zero]
  · show (sInv : LaurentSeries E).orderTop = _
    rw [sInv, HahnSeries.orderTop_single one_ne_zero]; rfl
  · show 0 ≤ ((sInv * HahnSeries.ofPowerSeries ℤ E (brInf n F u)) ^ 1 * (sInv ^ 1)⁻¹).orderTop
    rw [pow_one, pow_one, mul_comm sInv, mul_assoc, mul_inv_cancel₀ (by
      rw [sInv]; exact HahnSeries.single_ne_zero one_ne_zero), mul_one, orderTop_ofPS_ofENat']
    exact ofENat_nonneg _
  · show ((sInv * HahnSeries.ofPowerSeries ℤ E (brInf n F u)) ^ 1 * (sInv ^ 1)⁻¹).coeff 0 = u
    rw [pow_one, pow_one, mul_comm sInv, mul_assoc, mul_inv_cancel₀ (by
      rw [sInv]; exact HahnSeries.single_ne_zero one_ne_zero), mul_one,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hcc]
  · show ((sInv * HahnSeries.ofPowerSeries ℤ E (brInf n F u)) ^ 0 * (sInv ^ 1)⁻¹).orderTop = 1
    rw [pow_zero, one_mul, pow_one, show (sInv : LaurentSeries E)⁻¹ = sL from
      inv_eq_of_mul_eq_one_right sInv_mul_sL, sL, HahnSeries.orderTop_single one_ne_zero]
    rfl

end Proof

end Risch.AlgC.M4.P6
