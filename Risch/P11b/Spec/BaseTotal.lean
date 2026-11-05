import Risch.P11b.Spec.ParamTotal
import Risch.P11b.Spec.BaseLevel

/-!
# P11b: the base level answers (S2 at `ℚ(x)`)

* `coeffRows_sum`: the coefficient rows rebuild each fraction:
  `Σₗ (xˡ/E)·(rowₗ)ⱼ = vⱼ` (so `baseParamX`'s final check passes).
* `baseParamX_isSome`, `baseParamW_isSome`: the base level answers, with checked answers.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- A sum over the positions of `(List.range n).map h` is a sum over `range n`. -/
theorem sum_get_map_range {M : Type*} [AddCommMonoid M] {α : Type*} (n : ℕ) (h : ℕ → α)
    (G : ℕ → α → M) :
    ∑ l : Fin ((List.range n).map h).length, G l (((List.range n).map h).get l) =
      ∑ e ∈ Finset.range n, G e (h e) := by
  have hlen : ((List.range n).map h).length = n := by simp
  rw [← Fin.sum_univ_eq_sum_range (fun e => G e (h e))]
  exact Fintype.sum_equiv (finCongr hlen) _ _ (fun l => by simp [List.get_eq_getElem])

section CoeffRows

variable {K : Type} [Field K] [DecidableEq K]

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- **The coefficient rows rebuild the fractions.** -/
theorem coeffRows_sum {N : ℕ} (v : Fin N → Frac K) (hE : (coeffRows fun j => (v j).1).1 ≠ 0)
    (j : Fin N) :
    ∑ l : Fin (coeffRows fun j => (v j).1).2.length,
      Frac.mk ⟨CPolynomial.X ^ (l : ℕ), (coeffRows fun j => (v j).1).1, hE⟩ *
        Frac.C ((coeffRows fun j => (v j).1).2.get l j) = v j := by
  set E := lcmL fun j => (v j).1.den with hEdef
  set nums : Fin N → Poly K := fun j => (v j).1.num * CPolynomial.divR E (v j).1.den with hnums
  have hE0 : E ≠ 0 := lcmL_ne_zero _
  apply Frac.toRF_injective
  rw [← Frac.toRFHom_apply, map_sum]
  simp only [Frac.toRFHom_apply, Frac.toRF_mul, Frac.toRF_mk, Frac.toRF_C, RatFn.toRatFunc_def]
  change ∑ l : Fin ((List.range (maxDeg nums + 1)).map (fun e j => (nums j).coeff e)).length,
      ι (CPolynomial.toPoly (CPolynomial.X ^ (l : ℕ))) / ι (CPolynomial.toPoly E) *
        RatFunc.C (((List.range (maxDeg nums + 1)).map (fun e j => (nums j).coeff e)).get l j) = _
  rw [sum_get_map_range (maxDeg nums + 1) (fun e j => (nums j).coeff e)
    (fun e row => ι (CPolynomial.toPoly (CPolynomial.X ^ e)) / ι (CPolynomial.toPoly E) *
      RatFunc.C (row j))]
  have hdeg : (CPolynomial.toPoly (nums j)).natDegree < maxDeg nums + 1 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (nums i).natDegree) (Finset.mem_univ j))
  have hsum : ∑ e ∈ Finset.range (maxDeg nums + 1),
      ι (CPolynomial.toPoly (CPolynomial.X ^ e)) / ι (CPolynomial.toPoly E) *
        RatFunc.C ((nums j).coeff e) = ι (CPolynomial.toPoly (nums j)) / ι (CPolynomial.toPoly E) := by
    conv_rhs => rw [Polynomial.as_sum_range' _ _ hdeg]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, ← C_mul_X_pow_eq_monomial,
      map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← CompPoly.CPolynomial.coeff_toPoly]
    ring
  rw [hsum]
  have hdvd : E = (v j).1.den * CompPoly.CPolynomial.divR E (v j).1.den :=
    eq_mul_divR_of_dvd (den_dvd_lcmL (fun j => (v j).1) j)
  have hq0 : CompPoly.CPolynomial.divR E (v j).1.den ≠ 0 := fun h0 => hE0 (by
    rw [hdvd, h0, mul_zero])
  have hι : ι (CPolynomial.toPoly (CompPoly.CPolynomial.divR E (v j).1.den)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero ((CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr hq0)
  have hd : ι (CPolynomial.toPoly (v j).1.den) ≠ 0 :=
    RatFunc.algebraMap_ne_zero ((CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr
      (v j).1.den_ne_zero)
  show _ = (v j).1.toRatFunc
  rw [RatFn.toRatFunc_def, hnums]
  have hEp : CPolynomial.toPoly E = CPolynomial.toPoly (v j).1.den *
      CPolynomial.toPoly (CompPoly.CPolynomial.divR E (v j).1.den) := by
    rw [← CompPoly.CPolynomial.toPoly_mul, ← hdvd]
  rw [hEp]
  dsimp only
  rw [CompPoly.CPolynomial.toPoly_mul, map_mul, map_mul]
  field_simp

end CoeffRows

set_option maxHeartbeats 1600000 in
/-- **The base level answers** (`baseParamX`, any `f`), with a checked answer. -/
theorem baseParamX_isSome {m : ℕ} (f : Frac ℚ) (g : Fin m → Frac ℚ) :
    letI : Differential ℚ := ⟨0⟩
    letI : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩
    ∃ a, baseParamX f g = some a ∧ ansCheckX f g a = true := by
  let _ : Differential ℚ := ⟨0⟩
  let _ : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  have hh := monicP_ne_zero (pm_hExecG (RingHom.id ℚ) f.1.den (lcmL fun i => (g i).1.den)
    f.1.den_ne_zero (lcmL_ne_zero _)).1
  unfold baseParamX
  dsimp only
  rw [dif_neg hh]
  split_ifs with hE hchk
  · exact absurd hE (lcmL_ne_zero _)
  · exact ⟨_, rfl, hchk⟩
  · exfalso
    apply hchk
    rw [ansCheckX_iff]
    refine ⟨fun l j => ?_, fun j => ?_⟩
    · show Frac.derivation _ (Frac.C _) = 0
      rw [Frac.derivation_C]
      show Frac.C ((0 : Derivation ℤ ℚ ℚ) _) = 0
      rw [Derivation.zero_apply, map_zero]
    · exact coeffRows_sum _ _ j

/-- **The base level answers after weak normalization** (`baseParamW`), with a checked answer. -/
theorem baseParamW_isSome {m : ℕ} (f : Frac ℚ) (g : Fin m → Frac ℚ) :
    letI : Differential ℚ := ⟨0⟩
    letI : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩
    ∃ a, baseParamW f g = some a ∧ ansCheckX f g a = true := by
  let _ : Differential ℚ := ⟨0⟩
  have hq0 : (weakNormWitG (CPolynomial.C 1) (splitWit (CPolynomial.C 1)) f).1 ≠ 0 :=
    weakNormWitG_fst_ne_zero _ _ (fun _ hd => hd) _
  have hsolve : letI : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩
      ∀ (f' : Frac ℚ) (M : ℕ) (g' : Fin M → Frac ℚ), ∃ a qs,
        (baseParamX f' g').map (fun a => (a, ([] : List Unit))) = some (a, qs) ∧
          ansCheckX f' g' a = true := by
    intro f' M g'
    obtain ⟨a, ha, hc⟩ := baseParamX_isSome f' g'
    exact ⟨a, [], by rw [ha]; rfl, hc⟩
  obtain ⟨a, qs, ha, hc⟩ := viaWeak_isSome (Q := Unit) _ _ hq0
    (fun f' _ g' => (baseParamX f' g').map fun a => (a, [])) hsolve f g
  refine ⟨a, ?_, hc⟩
  unfold baseParamW
  dsimp only
  rw [ha]
  rfl

end Risch.P11b
