import Risch.GC.R2H0

/-!
# C1 T9: the facts at infinity (ADR 0065 §11.4 T9)

The basis at infinity `t^{δᵢ}·φ(W1ᵢ)` built from Trager's output spans the integral closure of `K[t]` in
`FF C.atInf` (`InfFacts`). Ingredients: the inverse `ψ` of `φ` (`psiInf`, no irreducibility needed), the
"pole only at infinity" lemma (an element integral over `K[x]` becomes integral over `K[t]` after `·t^N`), the
local coordinates at `t = 0` (`LocIn`, via `local_mem`), and the leading-coefficient bound (`lead_bound`).
-/

namespace Risch.GC.R2

open CompPoly Polynomial Risch.GC.K Risch.Diag

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## The inverse of `φ` -/

section Psi

variable (C : Curve K)

/-- `x^{−E}` in `FF C`. -/
noncomputable def xInvE : FF C := AdjoinRoot.of C.toPolyK (((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹)

lemma psi_root : eval₂ ((AdjoinRoot.of C.toPolyK).comp sigK) (yF C * xInvE C) C.atInf.toPolyK = 0 := by
  rw [toPolyK_atInf, eval₂_mul, eval₂_C, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval₂_map,
    RingHom.comp_assoc, sigK_comp_sigK, RingHom.comp_id]
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hs : sigK ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹ = RatFunc.X ^ C.infExp := by
    rw [map_inv₀, map_pow, sigK_X, inv_pow, inv_inv]
  have : ((AdjoinRoot.of C.toPolyK).comp sigK) ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹ * (yF C * xInvE C) =
      yF C := by
    rw [RingHom.comp_apply, hs, xInvE, mul_comm (yF C), ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hX), map_one, one_mul]
  rw [this, yF, AdjoinRoot.eval₂_root, mul_zero]

/-- **ψ**: `FF C.atInf → FF C`, `t ↦ 1/x` (via `σ`), `w ↦ y·x^{−E}`. -/
noncomputable def psiInf : FF C.atInf →+* FF C := AdjoinRoot.lift _ _ (psi_root C)

lemma psiInf_of (r : RatFunc K) :
    psiInf C (algebraMap (RatFunc K) (FF C.atInf) r) = algebraMap (RatFunc K) (FF C) (sigK r) := by
  rw [AdjoinRoot.algebraMap_eq, psiInf, AdjoinRoot.lift_of, AdjoinRoot.algebraMap_eq]; rfl

lemma psiInf_y : psiInf C (yF C.atInf) = yF C * xInvE C := AdjoinRoot.lift_root (psi_root C)

lemma psi_phi (z : FF C) : psiInf C (AC.phiInf C z) = z := by
  have : (psiInf C).comp (AC.phiInf C) = RingHom.id (FF C) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← AdjoinRoot.algebraMap_eq, AC.phiInf_of, psiInf_of, sigK_sigK]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [show AdjoinRoot.root C.toPolyK = yF C from rfl, AC.phiInf_y, map_mul, psiInf_y, AC.tInvE,
        ← AdjoinRoot.algebraMap_eq, psiInf_of, xInvE, ← AdjoinRoot.algebraMap_eq, mul_comm (yF C), ← mul_assoc,
        ← map_mul, map_inv₀, map_pow, sigK_X, inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),
        map_one, one_mul]
  exact RingHom.congr_fun this z

lemma phi_psi (z : FF C.atInf) : AC.phiInf C (psiInf C z) = z := by
  have : (AC.phiInf C).comp (psiInf C) = RingHom.id (FF C.atInf) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← AdjoinRoot.algebraMap_eq, psiInf_of, AC.phiInf_of, sigK_sigK]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [show AdjoinRoot.root C.atInf.toPolyK = yF C.atInf from rfl, psiInf_y, map_mul, AC.phiInf_y, xInvE,
        ← AdjoinRoot.algebraMap_eq, AC.phiInf_of, AC.tInvE, ← AdjoinRoot.algebraMap_eq, mul_comm _ (yF C.atInf),
        mul_assoc, ← map_mul, map_inv₀, map_pow, sigK_X, inv_pow, inv_inv,
        inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), map_one, mul_one]
  exact RingHom.congr_fun this z

lemma phiInf_injective : Function.Injective (AC.phiInf C) :=
  Function.LeftInverse.injective (psi_phi C)

end Psi

/-! ## Pole only at infinity -/

section PoleInf

/-- If `θ` sends `x ↦ 1/t` on `K(x)`, an element integral over `K[x]` is sent to one that becomes integral over
`K[t]` after multiplying by a power of `t` (`K[t, 1/t]`-integrality, then clearing the localization). -/
theorem exists_pow_integral {S1 S2 : Type*} [CommRing S1] [CommRing S2] [Algebra (RatFunc K) S1]
    [Algebra (RatFunc K) S2] [Algebra (Polynomial K) S1] [Algebra (Polynomial K) S2]
    [IsScalarTower (Polynomial K) (RatFunc K) S1] [IsScalarTower (Polynomial K) (RatFunc K) S2]
    (θ : S1 →+* S2) (hθ : ∀ r, θ (algebraMap (RatFunc K) S1 r) = algebraMap (RatFunc K) S2 (sigK r))
    {z : S1} (hz : IsIntegral (Polynomial K) z) :
    ∃ N : ℕ, IsIntegral (Polynomial K) (algebraMap (Polynomial K) S2 (Polynomial.X ^ N) * θ z) := by
  classical
  set Rm := Localization.Away (Polynomial.X : Polynomial K)
  set g : Polynomial K →+* S2 := algebraMap (Polynomial K) S2
  have hXr : (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) ≠ 0 := by
    rw [RatFunc.algebraMap_X]; exact RatFunc.X_ne_zero
  have hu : IsUnit (g Polynomial.X) := by
    rw [show g Polynomial.X = algebraMap (RatFunc K) S2 (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) from
      IsScalarTower.algebraMap_apply _ _ _ _]
    exact (isUnit_iff_ne_zero.2 hXr).map _
  letI : Algebra Rm S2 := (IsLocalization.Away.lift (Polynomial.X : Polynomial K) hu).toAlgebra
  have hlift : ∀ r, algebraMap Rm S2 (algebraMap (Polynomial K) Rm r) = g r := fun r =>
    IsLocalization.lift_eq _ r
  haveI : IsScalarTower (Polynomial K) Rm S2 := IsScalarTower.of_algebraMap_eq fun r => (hlift r).symm
  set φ0 : Polynomial K →+* Rm := Polynomial.eval₂RingHom (algebraMap K Rm)
    (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K))
  have hinv : algebraMap Rm S2 (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) * g Polynomial.X = 1 := by
    rw [← hlift, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hcomp : (algebraMap Rm S2).comp φ0 = θ.comp (algebraMap (Polynomial K) S1) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, φ0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) Rm, hlift,
        IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S1, hθ,
        show (algebraMap (Polynomial K) (RatFunc K)) (Polynomial.C a) = algebraMap K (RatFunc K) a from by
          rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), Polynomial.algebraMap_eq], sigK_const]
      simp only [g]
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S2,
        IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), Polynomial.algebraMap_eq]
    · simp only [RingHom.comp_apply, φ0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S1, hθ, RatFunc.algebraMap_X, sigK_X]
      have hg : g Polynomial.X = algebraMap (RatFunc K) S2 RatFunc.X := by
        simp only [g]; rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S2, RatFunc.algebraMap_X]
      rw [hg] at hinv hu
      have hu' : IsUnit (algebraMap (RatFunc K) S2 RatFunc.X) := hu
      calc algebraMap Rm S2 (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K))
          = algebraMap Rm S2 (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) *
              (algebraMap (RatFunc K) S2 RatFunc.X * algebraMap (RatFunc K) S2 RatFunc.X⁻¹) := by
            rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one, mul_one]
        _ = algebraMap (RatFunc K) S2 RatFunc.X⁻¹ := by rw [← mul_assoc, hinv, one_mul]
  have hz' : IsIntegral Rm (θ z) := IsIntegral.map_of_comp_eq φ0 θ hcomp hz
  obtain ⟨⟨m, hm⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial K)) (θ z) hz'
  obtain ⟨N, rfl⟩ := hm
  exact ⟨N, by rwa [Submonoid.smul_def, Algebra.smul_def] at hint⟩

end PoleInf

end Risch.GC.R2
