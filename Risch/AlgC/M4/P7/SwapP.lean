import Risch.AlgC.M4.P7.ParIndepP
import Risch.AlgC.M4.BranchA

/-!
# ADR 0062 P7 (A3, step 5): orders under `x ↔ y`

`Bivariate.swap` exchanges the roles of `x` and `y`. On a field: evaluations, `∂/∂x` and `∂/∂y` and the series
`evalSerL` swap (`evalAt_swap`, `evalAt_derivative_swap`, `evalSerL_swap`), and at a point with `F_y = 0` (so `parP`
uses the x-branch) the order of `a` is the order of `swap a` on `swap F` at the swapped point (`ordAff_swap_red`).
Over `𝕂` the same holds at every smooth point, by `ordAff_eq_par` (`ordAff_swap_K`).
-/

set_option linter.unusedSectionVars false

open Polynomial Polynomial.Bivariate Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

section Gen

variable {E : Type} [Field E]

lemma map_swap {R : Type*} [CommRing R] (f : R →+* E) (F : R[X][X]) :
    (swap F).map (mapRingHom f) = swap (F.map (mapRingHom f)) := by
  show ((mapRingHom (mapRingHom f)).comp (swap (R := R)).toRingEquiv.toRingHom) F =
    (((swap (R := E)).toRingEquiv.toRingHom).comp (mapRingHom (mapRingHom f))) F
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext r; simp [Bivariate.swap_C_C]
  · simp [Bivariate.swap_X]
  · simp [Bivariate.swap_Y]

lemma evalSerL_swap (a : E[X][X]) (A B : PowerSeries E) : evalSerL (swap a) A B = evalSerL a B A := by
  rw [evalSerL_eq, evalSerL_eq]
  show ((evalHomL A B).comp (swap (R := E)).toRingEquiv.toRingHom) a = evalHomL B A a
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext r; simp [evalHomL, Bivariate.swap_C_C]
  · simp [evalHomL, Bivariate.swap_X]
  · simp [evalHomL, Bivariate.swap_Y]

lemma map_eval_swap (F : E[X][X]) (η : E) : (swap F).map (evalRingHom η) = F.eval (Polynomial.C η) := by
  show ((mapRingHom (evalRingHom η)).comp (swap (R := E)).toRingEquiv.toRingHom) F = evalRingHom (C η) F
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext r; simp [Bivariate.swap_C_C]
  · simp [Bivariate.swap_X]
  · simp [Bivariate.swap_Y]

lemma evalAt_swap (F : E[X][X]) (x y : E) : evalAt (swap F) y x = evalAt F x y := by
  rw [evalAt, map_eval_swap, eval_eval_C]

lemma evalAt_derivative_swap (F : E[X][X]) (x y : E) :
    evalAt (derivative (swap F)) y x = evalAt (dXL F) x y := by
  rw [evalAt, ← derivative_map, map_eval_swap, derivative_eval_C, eval_eval_C]

lemma evalAt_dXL_swap (F : E[X][X]) (x y : E) : evalAt (dXL (swap F)) y x = evalAt (derivative F) x y := by
  rw [← evalAt_derivative_swap, swap_swap_apply]

/-- **At a point with `F_y = 0`, `F_x ≠ 0`**, the order of `a` is that of `swap a` on `swap F` at `(η, ξ)`. -/
theorem ordAff_swap_red (F a : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) (hy : evalAt (derivative F) ξ η = 0)
    (hx : evalAt (dXL F) ξ η ≠ 0) : ordAff F a ξ η = ordAff (swap F) (swap a) η ξ := by
  have hys : evalAt (derivative (swap F)) η ξ ≠ 0 := by rw [evalAt_derivative_swap]; exact hx
  obtain ⟨hZ, hZ0⟩ := brX_spec F ξ η h0 hx
  have hbr : brY (swap F) η ξ = brX F ξ η := by
    refine brY_unique (swap F) η ξ hys _ ?_ hZ0
    rw [IsRoot, shiftX_eval, evalSerL_swap, ← shiftY_eval]
    exact hZ
  rw [ordAff, ordAff, parP, parP, if_neg (not_not.2 hy), if_pos hys, hbr, evalSerL_swap]

end Gen

section K

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- **Over `𝕂`, at every smooth point**, the order of `a` is that of `swap a` on `swap F` at `(η, ξ)`. -/
theorem ordAff_swap_K (F a : Biv p) (hF : SmoothCp F) (ξ η : 𝕂) (h0 : evalAt (F.map (mapRingHom ψ)) ξ η = 0)
    (hsmK : evalAt (dXL (F.map (mapRingHom ψ))) ξ η ≠ 0 ∨ evalAt (derivative (F.map (mapRingHom ψ))) ξ η ≠ 0) :
    ordAff (F.map (mapRingHom ψ)) (a.map (mapRingHom ψ)) ξ η =
      ordAff ((swap F).map (mapRingHom ψ)) ((swap a).map (mapRingHom ψ)) η ξ := by
  set F' := F.map (mapRingHom ψ)
  rw [map_swap, map_swap]
  set G := swap F'
  have h0s : evalAt G η ξ = 0 := by rw [evalAt_swap]; exact h0
  have hsms : evalAt (dXL G) η ξ ≠ 0 ∨ evalAt (derivative G) η ξ ≠ 0 := by
    rw [evalAt_dXL_swap, evalAt_derivative_swap]; exact hsmK.symm
  set A := (parP G η ξ).1
  set B := (parP G η ξ).2
  have hAB : evalSerL G A B = 0 := evalSerL_parP_self G η ξ h0s hsms
  rw [ordAff_eq_par F a hF ξ η hsmK B A (cc_parP_snd G η ξ h0s) (cc_parP_fst G η ξ h0s hsms)
    (by rw [← evalSerL_swap]; exact hAB) (coeff_one_parP G η ξ).symm, ← evalSerL_swap]
  rfl

end K

end Risch.AlgC.M4.P7
