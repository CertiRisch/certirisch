import Risch.AlgC.M4.P6.RamOrd
import Risch.AlgC.M4.BranchA

/-!
# ADR 0062 P6 (§2.27, A): the normalized ramified branch and its Hensel data

At a point `(a₀, b₀)` of `F = 0` over a field `E` of characteristic `0` with `F_y = 0`, `F_x ≠ 0`:
- `subst_evalSerL`: substitution commutes with `a ↦ a(X, Y)` (`ParAt.subst_evalSer` over any field);
- `ram_branch`: the normalized branch `x(t) = a₀ + c₀·tᵉ`, `y(t) = b₀ + σ(t)` (`e = mult_{b₀} F(a₀, ·)`,
  `σ` of order `1`) with `F(x, y) = 0` and `F_y(x, y) = t^{e−1}·u`, `u` a unit.
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC

variable {E : Type} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))
local notation "dS" => (PowerSeries.derivative (R := E))

/-- Substitution commutes with `a ↦ a(X, Y)`. -/
theorem subst_evalSerL (a : E[X][X]) (A B τ : PowerSeries E) (hτ0 : cc τ = 0) :
    PowerSeries.subst τ (evalSerL a A B) = evalSerL a (PowerSeries.subst τ A) (PowerSeries.subst τ B) := by
  have hτ : PowerSeries.HasSubst τ := PowerSeries.HasSubst.of_constantCoeff_zero' hτ0
  let ψ : PowerSeries E →+* PowerSeries E := (PowerSeries.substAlgHom hτ).toRingHom
  have hψ : ∀ g : PowerSeries E, ψ g = PowerSeries.subst τ g := fun g => by
    simp [ψ, PowerSeries.coe_substAlgHom]
  rw [← hψ, ← hψ, ← hψ, Risch.AlgC.M4.evalSerL_eq, Risch.AlgC.M4.evalSerL_eq, ← RingHom.comp_apply]
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext r
    simp only [Risch.AlgC.M4.evalHomL, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [hψ, PowerSeries.subst_C]; rfl
  · simp [Risch.AlgC.M4.evalHomL]
  · simp [Risch.AlgC.M4.evalHomL]

/-- **The normalized ramified branch.** At a point of `F = 0` with `F_y = 0`, `F_x ≠ 0`, `e = mult_{b₀} F(a₀, ·)`:
`x = a₀ + c₀·tᵉ`, `y = b₀ + σ` (`σ` of order `1`), `F(x, y) = 0` and `F_y(x, y) = t^{e−1}·u` with `u` a unit. -/
theorem ram_branch [CharZero E] (F : E[X][X]) (a₀ b₀ : E) (h0 : evalAt F a₀ b₀ = 0)
    (hy : evalAt (derivative F) a₀ b₀ = 0) (hx : evalAt (dXL F) a₀ b₀ ≠ 0) (hf : F.map (evalRingHom a₀) ≠ 0) :
    ∃ (σ : PowerSeries E) (c₀ : E) (u : PowerSeries E), cc σ = 0 ∧ PowerSeries.coeff 1 σ ≠ 0 ∧ c₀ ≠ 0 ∧
      cc u ≠ 0 ∧ 1 ≤ (F.map (evalRingHom a₀)).rootMultiplicity b₀ ∧
      evalSerL F (PowerSeries.C a₀ + PowerSeries.C c₀ *
        PowerSeries.X ^ (F.map (evalRingHom a₀)).rootMultiplicity b₀) (PowerSeries.C b₀ + σ) = 0 ∧
      evalSerL (derivative F) (PowerSeries.C a₀ + PowerSeries.C c₀ *
        PowerSeries.X ^ (F.map (evalRingHom a₀)).rootMultiplicity b₀) (PowerSeries.C b₀ + σ) =
        PowerSeries.X ^ ((F.map (evalRingHom a₀)).rootMultiplicity b₀ - 1) * u := by
  set e := (F.map (evalRingHom a₀)).rootMultiplicity b₀ with he
  have he1 : 1 ≤ e := (rootMultiplicity_pos hf).2 h0
  obtain ⟨hroot, hcc⟩ := brX_spec F a₀ b₀ h0 hx
  set Xs := brX F a₀ b₀
  -- `ord (Xs − a₀) = e`
  have hτ : (Xs - PowerSeries.C a₀).order = e := by
    have h := ordAff_xsub F a₀ b₀ h0 (Or.inl hx) hf
    rw [ordAff, parP, if_neg (by rw [not_not]; exact hy), evalSerL_C] at h
    simpa [Polynomial.eval₂_sub] using h
  have hτ0 : cc (Xs - PowerSeries.C a₀) = 0 := by rw [map_sub, hcc, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨σ, c₀, hσ0, hσ1, hc₀, hsub⟩ := normalize_branch (Xs - PowerSeries.C a₀) e he1 hτ
  have hσ : PowerSeries.HasSubst σ := PowerSeries.HasSubst.of_constantCoeff_zero' hσ0
  have hX : PowerSeries.subst σ Xs = PowerSeries.C a₀ + PowerSeries.C c₀ * PowerSeries.X ^ e := by
    have : Xs = (Xs - PowerSeries.C a₀) + PowerSeries.C a₀ := by ring
    rw [this, ← PowerSeries.coe_substAlgHom hσ, map_add, PowerSeries.coe_substAlgHom hσ, hsub,
      PowerSeries.subst_C]
    rw [add_comm]; rfl
  have hY : PowerSeries.subst σ (PowerSeries.C b₀ + PowerSeries.X) = PowerSeries.C b₀ + σ := by
    rw [← PowerSeries.coe_substAlgHom hσ, map_add, PowerSeries.coe_substAlgHom hσ, PowerSeries.subst_C,
      PowerSeries.subst_X hσ]
    rfl
  -- `F(x, y) = 0`
  have hF0 : evalSerL F Xs (PowerSeries.C b₀ + PowerSeries.X) = 0 := by
    rw [← shiftY_eval]; exact hroot.eq_zero
  have hFxy : evalSerL F (PowerSeries.C a₀ + PowerSeries.C c₀ * PowerSeries.X ^ e) (PowerSeries.C b₀ + σ) = 0 := by
    rw [← hX, ← hY, ← subst_evalSerL F _ _ σ hσ0, hF0, ← PowerSeries.coe_substAlgHom hσ, map_zero]
  -- the order of `F_y` along it
  set x := PowerSeries.C a₀ + PowerSeries.C c₀ * PowerSeries.X ^ e with hxdef
  set y := PowerSeries.C b₀ + σ with hydef
  have hY' : cc (dS y) ≠ 0 := by
    rw [hydef, map_add, PowerSeries.derivative_C, zero_add, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative]
    simpa using hσ1
  have hFx : cc (evalSerL (dXL F) x y) ≠ 0 := by
    rw [Risch.AlgC.M4.constantCoeff_evalSerL]
    simpa [hxdef, hydef, hσ0, zero_pow (show e ≠ 0 by omega)] using hx
  have hord := order_Fy_branch F x y hFxy hY' hFx
  have hdx : (dS x).order = (e - 1 : ℕ) := by
    have : dS x = PowerSeries.C (c₀ * e) * PowerSeries.X ^ (e - 1) := by
      rw [hxdef, map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz, PowerSeries.derivative_C,
        smul_zero, add_zero, Derivation.leibniz_pow, PowerSeries.derivative_X, smul_eq_mul, nsmul_eq_mul,
        smul_eq_mul, mul_one, map_mul, map_natCast]
      ring
    rw [this, mul_comm, order_mul_unit _ _ (by
      rw [PowerSeries.constantCoeff_C]; exact mul_ne_zero hc₀ (by exact_mod_cast (show e ≠ 0 by omega))),
      PowerSeries.order_X_pow]
  rw [hdx] at hord
  set Fy := evalSerL (derivative F) x y
  have htn : Fy.order.toNat = e - 1 := by rw [hord]; rfl
  refine ⟨σ, c₀, Fy.divXPowOrder, hσ0, hσ1, hc₀, ?_, he1, hFxy, ?_⟩
  · rw [PowerSeries.constantCoeff_divXPowOrder, htn]
    exact (PowerSeries.order_eq_nat.1 hord).1
  · rw [← htn, PowerSeries.X_pow_order_mul_divXPowOrder]

end Risch.AlgC.M4.P6
