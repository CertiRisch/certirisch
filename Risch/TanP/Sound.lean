import Risch.TanP.Pull
import Risch.ChangeGen

/-!
# ADR 0053 T3–T4: soundness (TP-S3, TP-S3A) and totality (TP-S4)

**TP-S4.** On the base level the tower check answers `regular`, `runXK` is `baseRunK`, which never
answers `no`, and `PD_total` excludes `unknown` (`integrateP_ne_unknown` at `n = 0`): a computed
problem gets `integral`.

**TP-S3.** With TP-S2's `φ : K(t) → L` and its chain rule `(φ a)′ = φ(D a)·t′` (`phiT_deriv`),
the change of generator (`Risch.ChangeGen`, `s = (t′)⁻¹`) realizes the base level over `K` in
`B = C⟮φ(K(t))⟯ ⊆ Scaled L s` (`x ↦ t`, `κ`); S2's soundness there (`rischK₀_sound` with
`RunParamsK.dyn_sound`) gives an elementary integral of `g` over `B`, and
`hasElementaryIntegral_of_changeGen` (`g = s·f`) carries it to `f` over `L`.
-/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run Risch.G0 Risch.ChangeGen Risch.FF
open scoped Differential

universe u

section Total

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem tanRun_eq_ran (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :
    tanRun e = .ran p hp (rischK₀ PD checkTowerS TowerK.base p.g) := by
  unfold tanRun
  split
  · rename_i why h; rw [hp] at h; cases h
  · rename_i p' h; rw [hp] at h; cases h; rfl

theorem tanRun_eq_refused (e : ExprT K) (why : TanRefuse) (h : toTan e = .error why) :
    tanRun e = .refused why := by
  unfold tanRun
  split
  · rename_i w h'; rw [h] at h'; cases h'; rfl
  · rename_i p' h'; rw [h] at h'; cases h'

omit [ConstSpan K] in
private theorem baseRunK_ne_no (f : LvlK K 0) :
    baseRunK (PD : RunParamsK K).stage0 f ≠ .no := by
  unfold baseRunK
  split
  · split <;> simp
  · simp
  · simp

/-- **TP-S4. Totality: whenever the problem is computed, the answer is `integral`.** -/
theorem tanRun_total (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :
    ∃ c h, tanRun e = .ran p hp (.integral c h) := by
  rw [tanRun_eq_ran e p hp]
  have hne := integrateP_ne_unknown (K := K) (TowerK.base : TowerK K 0) trivial p.g
  have hno := baseRunK_ne_no (K := K) p.g
  have hrx : runXK PD (TowerK.base : TowerK K 0) p.g = baseRunK (PD : RunParamsK K).stage0 p.g :=
    rfl
  have hck : checkTowerS (TowerK.base : TowerK K 0) = .regular := rfl
  revert hne
  unfold rischK₀
  simp only [hck, hrx]
  generalize baseRunK (PD : RunParamsK K).stage0 p.g = r at hno
  intro hne
  cases r with
  | int v logs roots =>
    dsimp only at hne ⊢
    by_cases hc : checkTowerIntegralK TowerK.base p.g ⟨v, logs, roots⟩ = true
    · rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, hc, rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at hne; exact absurd rfl hne
  | no => exact absurd rfl hno
  | _ => simp at hne

end Total

section Sound

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S3. The stage is sound.** -/
theorem tanRun_sound (e : ExprT K) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (κ : K →+* C)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (T : TrigFns L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined ((algebraMap C L).comp κ) T X) : (tanRun e).Holds κ T X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  cases hr : toTan e with
  | error w => rw [tanRun_eq_refused e w hr]; trivial
  | ok p =>
    obtain ⟨c, h, hrun⟩ := tanRun_total e p hr
    rw [hrun]
    show HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) T X)
    set σ : K →+* L := (algebraMap C L).comp κ with hσdef
    have hσ : ∀ c, (σ c)′ = 0 := fun c => hconst (κ c)
    obtain ⟨-, -, htne, hev⟩ := pull_eval_phiT e p hr σ hσ T X hX hdef
    generalize T.S (σ ((p.q : K) * p.a₀) * X + σ ((p.q : K) * p.b₀)) /
      (1 + T.C (σ ((p.q : K) * p.a₀) * X + σ ((p.q : K) * p.b₀))) = t at htne hev
    set φ := phiT σ hσ t htne with hφ
    -- the change of generator: source `(L, ′)`, target the base level, `Φ = φ`, `s = (t′)⁻¹`
    let D : L → L := fun y => y′
    let D' : LvlK K 0 → LvlK K 0 := fun a => (TowerK.base : TowerK K 0).D a
    have hρ : ∀ y : L, (RingHom.id L) (D y) = ((RingHom.id L) y)′ := fun _ => rfl
    have hΦ : ∀ a, φ (D' a) = (t′)⁻¹ * D (φ a) := by
      intro a
      show φ ((TowerK.base : TowerK K 0).D a) = (t′)⁻¹ * (φ a)′
      rw [hφ, phiT_deriv σ hσ _ htne a]; field_simp
    have hs : (RingHom.id L) (t′)⁻¹ ≠ 0 := inv_ne_zero htne
    have hB := imageField_stable (C := C) hconst D D' (RingHom.id L) hρ φ (t′)⁻¹ hΦ
    let _ := restrictDifferential _ hB
    let B := imageField (C := C) (RingHom.id L) φ (t′)⁻¹
    let ρB : RealizationK (TowerK.base : TowerK K 0) C B :=
      { ρ := imageHom (RingHom.id L) φ (t′)⁻¹
        κ := κ
        cst := fun c => by
          apply Subtype.ext
          rw [coe_imageHom]
          show (Scaled.of (φ (LvlK.const c)) : Scaled L (t′)⁻¹) = Scaled.of (algebraMap C L (κ c))
          rw [phiT_const]
          rfl
        deriv := fun a => (imageHom_deriv hconst D D' (RingHom.id L) hρ φ (t′)⁻¹ hΦ a)
        const := fun c => by
          apply Subtype.ext
          exact Scaled.const_of _ hconst c
        constants := imageField_constants hC (RingHom.id L) φ (t′)⁻¹ hs hB
        gen := by
          rw [← IntermediateField.lift_inj, IntermediateField.lift_top,
            IntermediateField.lift_adjoin, ← Set.range_comp]
          rfl }
    have hS := rischK₀_sound PD checkTowerS RunParamsK.dyn_sound (TowerK.base : TowerK K 0)
      trivial p.g ρB
    have hgB : HasElementaryIntegral B (imageHom (C := C) (RingHom.id L) φ (t′)⁻¹ p.g) := by
      generalize hR : rischK₀ PD checkTowerS TowerK.base p.g = R at hS
      have hrun' := tanRun_eq_ran e p hr
      rw [hrun, hR] at hrun'
      cases hrun'
      exact hS
    refine hasElementaryIntegral_of_changeGen (inv_ne_zero htne) B hB _ ?_ hgB
    rw [coe_imageHom]
    congr 1
    show φ p.g = (t′)⁻¹ * _
    rw [hev]; field_simp

set_option linter.unusedVariables false in
/-- **TP-S3A. At independent parameter values.** -/
theorem tanRun_sound_indepFQ (k : ℕ) (e : ExprT (FQ k)) {C L : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (T : TrigFns L) (X : L),
        X′ = 1 → e.Defined ((algebraMap C L).comp κ) T X → (tanRun e).Holds κ T X := by
  obtain ⟨κ, hκ⟩ := evalFQ_exists k γ hγ
  exact ⟨κ, hκ, fun hconst hC T X hX hdef => tanRun_sound e κ hconst hC T X hX hdef⟩

end Sound

end Risch.TanP
