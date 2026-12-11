import Risch.TB.NL.FlatPure
import Risch.TB.NL.WalkN

/-!
# ADR 0063 step 2: the exact realization's field and model

As `Real4` for `RI`: `Ev φ₀` is closed under the derivation, `φ₀` is a `RealizationK` of the
descended tower into it (`RX.realizationK`), and `F_p ⊆ Ev φ₀` (`RX.Fv_le_Ev`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- **The realization as a `RealizationK`** into `Ev φ₀`. -/
theorem RX.realizationK {s : StC K} (I : RX φ κ'' S e₀ s) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = cc z₀ (κ c)) :
    letI := restrictDifferential (Ev I.φ₀) (Ev_deriv_mem I.hD)
    ∃ ρ : RealizationK I.T₀ ℂ (Ev I.φ₀), ∀ a, ((ρ.ρ a : Ev I.φ₀) : M z₀) = I.φ₀ a := by
  let _ := restrictDifferential (Ev I.φ₀) (Ev_deriv_mem I.hD)
  let ρ : LvlK K₀ s.n →+* Ev I.φ₀ := I.φ₀.codRestrict (Ev I.φ₀).toSubalgebra.toSubsemiring (mem_Ev I.φ₀)
  refine ⟨⟨ρ, κ, fun c => Subtype.ext ?_, fun a => Subtype.ext ?_, fun c => Subtype.ext ?_,
    fun y hy => ?_, ?_⟩, fun a => rfl⟩
  · show I.φ₀ (LvlK.cst s.n c) = algebraMap ℂ (M z₀) (κ c)
    rw [I.hc, hκ]
  · show I.φ₀ (I.T₀.D a) = (I.φ₀ a)′
    exact I.hD a
  · show (algebraMap ℂ (M z₀) c)′ = 0
    exact const_deriv z₀ c
  · obtain ⟨γ, hγ⟩ := constants (𝕜 := ℂ) z₀ (y : M z₀) (by simpa using congrArg Subtype.val hy)
    exact ⟨γ, Subtype.ext hγ⟩
  · apply IntermediateField.map_injective (Ev I.φ₀).val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨ρ a, ⟨a, rfl⟩, rfl⟩

/-- `F_p ⊆ ℂ(φ₀(level))`. -/
theorem RX.Fv_le_Ev {s : StC K} (I : RX φ κ'' S e₀ s) : Fv κ'' S e₀ s ≤ Ev I.φ₀ := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y (rfl | ⟨pv, hpv, rfl⟩)
  · rw [← I.hx]; exact mem_Ev _ _
  · exact (I.hval pv hpv).mem_Ev

/-- **The exp value is a radical product** (exact): from `D v = Σ rⱼ wⱼ`, `ŷ = E(b̂)` satisfies
`ŷᴺ = γ · Π φ₀(radⱼ)^{N rⱼ}`. -/
theorem RX.pow (hι : Function.Injective φ) {s : StC K} (I : RX φ κ'' S e₀ s) {p : ℕ} {b₀ : ExprK K₀}
    (hn₀ : e₀.subterms[p]? = some (.exp b₀))
    {v : LvlK K s.n} (hg : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some v) {r : Fin s.n → ℚ}
    (hr : spanQS s.T.w (s.T.D v) = some r) (hdA : b₀.eval κ'' S (X z₀) ∈ S.A) {N : ℕ} (hN : N ≠ 0)
    {a : Fin s.n → ℤ} (ha : ∀ j, (a j : ℚ) = N * r j) :
    ∃ γ : ℂ, γ ≠ 0 ∧ S.E (b₀.eval κ'' S (X z₀)) ^ N = cc z₀ γ * ∏ j, I.φ₀ (I.T₀.rad j) ^ a j := by
  obtain ⟨⟨v₀, hv₀, he⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hg
  have hD0 : I.T₀.D v₀ = combQK r I.T₀.w := by
    apply (LvlK.mapRH φ s.n).injective
    rw [I.lift.D, mapRH_combQK]
    have := (spanQS_spec s.T.w (s.T.D v)).1 r hr
    rw [hv₀] at this
    rw [← this]
    congr 1; funext j; exact I.lift.w j
  have hρ : ∀ j, I.φ₀ (I.T₀.rad j) ≠ 0 := fun j =>
    (_root_.map_ne_zero I.φ₀).mpr (TowerK.rad_specS I.T₀ j).1
  have hy0 : S.E (b₀.eval κ'' S (X z₀)) ≠ 0 := S.P_ne_zero _ (S.E_mem _ hdA)
  obtain ⟨γ, hγ⟩ := pow_eq_const_mul_zprod a (fun j => I.φ₀ (I.T₀.rad j)) hρ hN (y := S.E _) (by
    rw [S.deriv_E _ hdA, he, ← I.hD, hD0]
    congr 1
    unfold combQK
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_ratCast, ha j]
    obtain ⟨h0, hDr⟩ := TowerK.rad_specS I.T₀ j
    have hw : I.T₀.w j = I.T₀.D (I.T₀.rad j) / I.T₀.rad j := by rw [hDr, mul_div_cancel_right₀ _ h0]
    rw [hw, map_div₀, I.hD]
    push_cast
    field_simp)
  refine ⟨γ, fun h0 => ?_, hγ⟩
  rw [h0] at hγ
  simp only [cc, map_zero, zero_mul] at hγ
  exact hy0 (pow_eq_zero_iff hN |>.mp hγ)

end Risch.TB.NL
