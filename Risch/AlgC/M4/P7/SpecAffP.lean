import Risch.AlgC.M4.P7.SpecCentreP
import Risch.AlgC.M4.P7.SwapP

/-!
# ADR 0062 P7 (A3, step 6): `ord_{P̄}(ā) ≤ Σ_{P ↦ P̄} ord_P(a)` at every smooth affine point of `C̄`

For `F, a ∈ ℤ_p[x][y]` and a smooth point `P̄ = (ξ̄, η̄)` of `F̄ = 0` with algebraic coordinates, where `ā` has finite
order: `ord_{P̄}(ā)` is at most the sum of `ord_P(a)` over the points `P` of `F = 0` over `𝕂` in any finite set
containing the zeros of `a` reducing to `P̄` (`ordAff_red_le_aff`).
* `F̄_y(P̄) ≠ 0`: a centre and a branch over `𝒪_r` (`exists_centreP`), then `ord_red_le_sum`;
* `F̄_y(P̄) = 0`: the same for `swap F`, `swap a` at `(η̄, ξ̄)` (`ordAff_swap_red`, `ordAff_swap_K`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.JacK Risch.JacK.Unram Risch.G5 Risch.AlgC.M4 Risch.AlgC.M4.P6

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The case `F̄_y(P̄) ≠ 0`. -/
theorem ordAff_red_le_x (F a : Biv p) {ξb ηb : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξb = 0)
    (hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ηb = 0)
    (hpt : evalAt (F.map (mapRingHom (zmodK.comp red))) ξb ηb = 0)
    (hy : evalAt (derivative (F.map (mapRingHom (zmodK.comp red)))) ξb ηb ≠ 0)
    (hfin : ordAff (F.map (mapRingHom (zmodK.comp red))) (a.map (mapRingHom (zmodK.comp red))) ξb ηb ≠ ⊤)
    (T : Finset (𝕂 × 𝕂))
    (hT : ∀ ξ η : 𝕂, evalAt (F.map (mapRingHom ψ)) ξ η = 0 → evalAt (a.map (mapRingHom ψ)) ξ η = 0 →
      ‖ξ‖ ≤ 1 → rd ξ = ξb → ‖η‖ ≤ 1 → rd η = ηb → (ξ, η) ∈ T) :
    ordAff (F.map (mapRingHom (zmodK.comp red))) (a.map (mapRingHom (zmodK.comp red))) ξb ηb ≤
      ∑ P ∈ T, ordAff (F.map (mapRingHom ψ)) (a.map (mapRingHom ψ)) P.1 P.2 := by
  obtain ⟨r, G, c, Y, hc, hY, hYu, hY0⟩ := exists_centreP F hξ hη hpt hy
  have hS := G.intSub
  have hrdS : (rdS hS).comp G.zp = zmodK.comp red := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi]
  have hsub : G.R.subtype.comp G.zp = ψ := RingHom.ext fun z => rfl
  have hmr : ∀ Q : Biv p, (Q.map (mapRingHom G.zp)).map (mapRingHom (rdS hS)) =
      Q.map (mapRingHom (zmodK.comp red)) := fun Q => by
    rw [Polynomial.map_map, mapRingHom_comp, hrdS]
  have hms : ∀ Q : Biv p, (Q.map (mapRingHom G.zp)).map (mapRingHom G.R.subtype) = Q.map (mapRingHom ψ) :=
    fun Q => by rw [Polynomial.map_map, mapRingHom_comp, hsub]
  have hcξ : rdS hS c = ξb := hc
  have hYη : rdS hS (PowerSeries.constantCoeff Y) = ηb := hY0
  have hg : PowerSeries.map (rdS hS) (((a.map (mapRingHom G.zp)).map (shSRH c)).eval Y) ≠ 0 := by
    intro h0
    apply hfin
    have := (ord_red_eq hS (F.map (mapRingHom G.zp)) (a.map (mapRingHom G.zp)) c Y hY hYu).2.2
    rw [h0, PowerSeries.order_zero, hmr, hmr, hcξ, hYη] at this
    exact this
  have h := ord_red_le_sum hS (F.map (mapRingHom G.zp)) (a.map (mapRingHom G.zp)) c Y hY hYu hg T
    (fun ξ η h1 h2 h3 h4 h5 h6 => hT ξ η (by rw [← hms]; exact h1) (by rw [← hms]; exact h2) h3
      (by rw [h4, hcξ]) h5 (by rw [h6, hYη]))
  rw [hmr, hmr, hms, hms, hcξ, hYη] at h
  exact h

open Classical in
/-- **The bound at every smooth affine point of `C̄`.** -/
theorem ordAff_red_le_aff (F a : Biv p) (hF : SmoothCp F)
    (hsmK : ∀ ξ η : 𝕂, evalAt (F.map (mapRingHom ψ)) ξ η = 0 →
      evalAt (dXL (F.map (mapRingHom ψ))) ξ η ≠ 0 ∨ evalAt (derivative (F.map (mapRingHom ψ))) ξ η ≠ 0)
    {ξb ηb : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξb = 0)
    (hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ηb = 0)
    (hpt : evalAt (F.map (mapRingHom (zmodK.comp red))) ξb ηb = 0)
    (hsmb : evalAt (dXL (F.map (mapRingHom (zmodK.comp red)))) ξb ηb ≠ 0 ∨
      evalAt (derivative (F.map (mapRingHom (zmodK.comp red)))) ξb ηb ≠ 0)
    (hfin : ordAff (F.map (mapRingHom (zmodK.comp red))) (a.map (mapRingHom (zmodK.comp red))) ξb ηb ≠ ⊤)
    (T : Finset (𝕂 × 𝕂))
    (hT : ∀ ξ η : 𝕂, evalAt (F.map (mapRingHom ψ)) ξ η = 0 → evalAt (a.map (mapRingHom ψ)) ξ η = 0 →
      ‖ξ‖ ≤ 1 → rd ξ = ξb → ‖η‖ ≤ 1 → rd η = ηb → (ξ, η) ∈ T) :
    ordAff (F.map (mapRingHom (zmodK.comp red))) (a.map (mapRingHom (zmodK.comp red))) ξb ηb ≤
      ∑ P ∈ T.filter (fun P => evalAt (F.map (mapRingHom ψ)) P.1 P.2 = 0),
        ordAff (F.map (mapRingHom ψ)) (a.map (mapRingHom ψ)) P.1 P.2 := by
  classical
  by_cases hy : evalAt (derivative (F.map (mapRingHom (zmodK.comp red)))) ξb ηb ≠ 0
  · exact ordAff_red_le_x F a hξ hη hpt hy hfin _ fun ξ η h1 h2 h3 h4 h5 h6 =>
      Finset.mem_filter.2 ⟨hT ξ η h1 h2 h3 h4 h5 h6, h1⟩
  have hy' : evalAt (derivative (F.map (mapRingHom (zmodK.comp red)))) ξb ηb = 0 := not_not.1 hy
  have hx := hsmb.resolve_right hy
  have hsw := ordAff_swap_red _ (a.map (mapRingHom (zmodK.comp red))) _ _ hpt hy' hx
  rw [hsw, ← map_swap, ← map_swap]
  set T' := (T.filter (fun P => evalAt (F.map (mapRingHom ψ)) P.1 P.2 = 0)).image Prod.swap
  have h := ordAff_red_le_x (Bivariate.swap F) (Bivariate.swap a) hη hξ
    (by rw [map_swap, evalAt_swap]; exact hpt) (by rw [map_swap, evalAt_derivative_swap]; exact hx)
    (by rw [map_swap, map_swap, ← hsw]; exact hfin) T' (fun η ξ h1 h2 h3 h4 h5 h6 => by
      rw [map_swap, evalAt_swap] at h1 h2
      exact Finset.mem_image.2 ⟨(ξ, η), Finset.mem_filter.2 ⟨hT ξ η h1 h2 h5 h6 h3 h4, h1⟩, rfl⟩)
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_image (fun P _ Q _ hPQ => Prod.swap_injective hPQ)]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hon := (Finset.mem_filter.1 hP).2
  exact (ordAff_swap_K F a hF P.1 P.2 hon (hsmK _ _ hon)).symm

end Risch.AlgC.M4.P7
