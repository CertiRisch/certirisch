import Risch.AlgC.M4.P6.ELink
import Risch.AlgC.M4.P7.EqDAPa

/-!
# ADR 0062 P7 (A3, step 4): orders over `𝕂` along any local parametrization

`ordAff_eq_par`: for `F, a ∈ ℤ_p[x][y]` with `F` smooth over `ℂ_p` (`SmoothCp`), the order of `a` at a point
`(ξ, η)` of `F = 0` over `𝕂` is its order along **any** local parametrization `(Xs, Ys)` over `𝕂` there (constant
terms `ξ, η`, on the curve, nonzero velocity). Through `𝕂 → ℂ_p` (`ordAff_mapP`) this is `order_evalSer_parAt`.
Used to read orders along the y-branch and along the chart at infinity.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma jz_eq : (jz : ℤ_[p] →+* ℂ_[p]) = (algebraMap 𝕂 ℂ_[p]).comp ψ := by
  ext z
  simp only [jz, RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂]
  exact IsScalarTower.algebraMap_apply ℚ_[p] 𝕂 ℂ_[p] _

/-- **Orders over `𝕂` along any local parametrization.** -/
theorem ordAff_eq_par (F a : Biv p) (hF : SmoothCp F) (ξ η : 𝕂)
    (hsmK : evalAt (dXL (F.map (mapRingHom ψ))) ξ η ≠ 0 ∨ evalAt (derivative (F.map (mapRingHom ψ))) ξ η ≠ 0)
    (Xs Ys : PowerSeries 𝕂) (h1 : PowerSeries.constantCoeff Xs = ξ) (h2 : PowerSeries.constantCoeff Ys = η)
    (h3 : evalSerL (F.map (mapRingHom ψ)) Xs Ys = 0)
    (h4 : PowerSeries.coeff 1 Xs ≠ 0 ∨ PowerSeries.coeff 1 Ys ≠ 0) :
    ordAff (F.map (mapRingHom ψ)) (a.map (mapRingHom ψ)) ξ η = (evalSerL (a.map (mapRingHom ψ)) Xs Ys).order := by
  set ι := algebraMap 𝕂 ℂ_[p]
  set F' := F.map (mapRingHom ψ)
  set G := F.map (mapRingHom jz)
  have hG : F'.map (mapRingHom ι) = G := by rw [Polynomial.map_map, mapRingHom_comp, ← jz_eq]
  have ha : (a.map (mapRingHom ψ)).map (mapRingHom ι) = a.map (mapRingHom jz) := by
    rw [Polynomial.map_map, mapRingHom_comp, ← jz_eq]
  have h0K : evalAt F' ξ η = 0 := by
    rw [← h1, ← h2, ← constantCoeff_evalSerL, h3, map_zero]
  have h0 : evalAt G (ι ξ) (ι η) = 0 := by rw [← hG, evalAt_mapP, h0K, map_zero]
  have hsmP : evalAt (dXL G) (ι ξ) (ι η) ≠ 0 ∨ evalAt (derivative G) (ι ξ) (ι η) ≠ 0 := by
    rw [← hG, dXL_mapP, derivative_mapP, evalAt_mapP, evalAt_mapP]
    rcases hsmK with h | h
    · exact Or.inl ((map_ne_zero ι).2 h)
    · exact Or.inr ((map_ne_zero ι).2 h)
  have hpar : ParAt F (ι ξ) (ι η) (parP G (ι ξ) (ι η)).1 (parP G (ι ξ) (ι η)).2 := by
    refine ⟨cc_parP_fst G _ _ h0 hsmP, cc_parP_snd G _ _ h0, ?_, coeff_one_parP G _ _⟩
    rw [evalSer_eq_evalSerL]; exact evalSerL_parP_self G _ _ h0 hsmP
  have hpar' : ParAt F (ι ξ) (ι η) (Xs.map ι) (Ys.map ι) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h1]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h2]
    · rw [evalSer_eq_evalSerL, show F.map (mapRingHom jz) = G from rfl, ← hG, evalSerL_mapP, h3, map_zero]
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
      rcases h4 with h | h
      · exact Or.inl ((map_ne_zero ι).2 h)
      · exact Or.inr ((map_ne_zero ι).2 h)
  have hord := order_evalSer_parAt F hF _ _ _ _ _ _ hpar hpar' a
  have hR : evalSerL (a.map (mapRingHom jz)) (Xs.map ι) (Ys.map ι) =
      PowerSeries.map ι (evalSerL (a.map (mapRingHom ψ)) Xs Ys) := by rw [← ha, evalSerL_mapP]
  rw [evalSer_eq_evalSerL, evalSer_eq_evalSerL, hR, Risch.G5.order_map_field] at hord
  rw [← ordAff_mapP ι _ _ ξ η h0K hsmK, hG, ha, ordAff]
  exact hord

end Risch.AlgC.M4.P7
