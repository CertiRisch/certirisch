import Risch.AlgC.M4.P7.SpecSumP
import Risch.G5.RedCentre

/-!
# ADR 0062 P7 (A3, step 3): centres and branches over `𝒪_r` at a point of `C̄` with `F̄_y ≠ 0`

`exists_centreP`: a point `(ξ̄, η̄)` of `F̄ = 0` (`F ∈ ℤ_p[x][y]`) with algebraic coordinates and `F̄_y(ξ̄, η̄) ≠ 0` lifts
to `c ∈ 𝒪_r` and a branch `Y ∈ 𝒪_r⟦t⟧` of `F(c + t, Y) = 0` with `F_y(c, Y(0))` a unit, over some `𝒪_r`
(`exists_gen_point`; Hensel in `𝒪_r`, then in `𝒪_r⟦t⟧` along `(t)`, by Mathlib's `IsAdicComplete (span {X})`).
Milestone 2's `exists_centre_n` for a plane curve.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.JacK Risch.JacK.Unram Risch.G5 Risch.AlgC.M4

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma cc_shSRH {S : Subring 𝕂} (c : S) (q : S[X]) : PowerSeries.constantCoeff (shSRH c q) = q.eval c := by
  rw [shSRH_apply, shS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]

lemma cc_eval_shS {S : Subring 𝕂} (c : S) (Q : S[X][X]) (W : PowerSeries S) :
    PowerSeries.constantCoeff ((Q.map (shSRH c)).eval W) = (Q.map (evalRingHom c)).eval (PowerSeries.constantCoeff W) := by
  rw [eval_map, eval_map, hom_eval₂, ← eval_map, ← eval_map]
  congr 1
  ext q <;> simp [cc_shSRH]

/-- **A point of `F̄ = 0` with `F̄_y ≠ 0` lifts to a centre and a branch over some `𝒪_r`.** -/
theorem exists_centreP (F : ℤ_[p][X][X]) {ξ η : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0)
    (hpt : evalAt (F.map (mapRingHom (zmodK.comp red))) ξ η = 0)
    (hy : evalAt (derivative (F.map (mapRingHom (zmodK.comp red)))) ξ η ≠ 0) :
    ∃ (r : ℕ) (G : Gen p r) (c : G.R) (Y : PowerSeries G.R), rd (c : 𝕂) = ξ ∧
      ((F.map (mapRingHom G.zp)).map (shSRH c)).IsRoot Y ∧
      IsUnit (PowerSeries.constantCoeff (((F.map (mapRingHom G.zp)).derivative.map (shSRH c)).eval Y)) ∧
      rd ((PowerSeries.constantCoeff Y : G.R) : 𝕂) = η := by
  obtain ⟨r, G, a, b, ha, hb⟩ := exists_gen_point hξ hη
  have hS := G.intSub
  set c := G.at a
  set η' := G.at b
  set FG := F.map (mapRingHom G.zp)
  have hrdS : (rdS hS).comp G.zp = zmodK.comp red := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi]
  have hc : rdS hS c = ξ := ha
  have hη' : rdS hS η' = η := hb
  have hred : ∀ Q : ℤ_[p][X][X], ∀ x y : G.R, rdS hS (((Q.map (mapRingHom G.zp)).map (evalRingHom x)).eval y) =
      evalAt (Q.map (mapRingHom (zmodK.comp red))) (rdS hS x) (rdS hS y) := fun Q x y => by
    rw [evalAt, eval_map, eval_map, hom_eval₂, ← eval_map, ← eval_map, Polynomial.map_map,
      Polynomial.map_map]
    congr 2
    refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom]
    rw [eval_map, hom_eval₂, hrdS, ← eval_map]
  have hunit : ∀ x : G.R, rdS hS x ≠ 0 → IsUnit x := fun x hx => by
    rw [hS.isUnit_iff]; exact norm_eq_one_of_rd_ne_zero (hS.norm_le x) hx
  -- Hensel in `𝒪_r`
  set f₀ : G.R[X] := FG.map (evalRingHom c)
  have hf₀' : ∀ y, f₀.derivative.eval y = ((derivative FG).map (evalRingHom c)).eval y := fun y => by
    rw [derivative_map]
  obtain ⟨y₀, hy₀, hy₀η⟩ := Risch.GC.exists_isRoot_of_isAdicComplete (IsLocalRing.maximalIdeal G.R) f₀ η'
    (by rw [← rdS_eq_zero_iff hS, hred, hc, hη']; exact hpt)
    (by
      apply IsUnit.map
      refine hunit _ ?_
      rw [hf₀', derivative_map, hred, hc, hη', ← derivative_map]
      exact hy)
  have hy₀r : rdS hS y₀ = η := by
    rw [← hη', ← sub_eq_zero, ← map_sub, rdS_eq_zero_iff]; exact hy₀η
  have hd0 : IsUnit (((derivative FG).map (evalRingHom c)).eval y₀) := hunit _ (by
    rw [derivative_map, hred, hc, hy₀r, ← derivative_map]; exact hy)
  -- Hensel in `𝒪_r⟦t⟧` along `(t)`
  obtain ⟨Y, hY, hY0⟩ := Risch.GC.exists_isRoot_of_isAdicComplete (Ideal.span {PowerSeries.X})
    (FG.map (shSRH c)) (PowerSeries.C y₀)
    (by rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, cc_eval_shS, PowerSeries.constantCoeff_C]; exact hy₀)
    (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, derivative_map, cc_eval_shS, PowerSeries.constantCoeff_C]
      exact hd0)
  have hYc : PowerSeries.constantCoeff Y = y₀ := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hY0
    exact hY0
  refine ⟨r, G, c, Y, ha, hY, ?_, ?_⟩
  · rw [cc_eval_shS, hYc]; exact hd0
  · rw [hYc]; exact hy₀r

end Risch.AlgC.M4.P7
