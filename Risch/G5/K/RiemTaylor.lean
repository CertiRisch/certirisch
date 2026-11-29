import Risch.G5.K.RedGood2
import Risch.G5.K.TaylorRowSpec
import Risch.G5.K.S5Disc
import Risch.G5.K.SheetHom
import Risch.G5.K.SheetInt
import Risch.G5.Base.RedNorm

/-!
# ADR 0058 part A S2: the reduced Taylor matrix, through `σ₀` (G5 `RiemTaylor` over `K`)

`main`'s `rd_algebraMap_of_coe` and `taylorRow_red` (C4b) with the readings through `σ₀ : K →+* ℚ_[R.p]`
at a good service prime `R` (`R.Realizes σ₀`): on the branch `Y₀` of `yⁿ = f(x_A + t)` (`exists_Y0σ`,
integral by `intPS_branch`), the reduction `ℤ_p → 𝓀[𝕂]` maps `taylorRowK`'s entries to the
coefficients of `(x̄_A + t)ⁱ·W^{−j}`, `W` the branch of `C̄` at `Ā` (`brK`). `rhoZK` is `main`'s `rhoZ`
(the reduction `ℤ_p → 𝓀[𝕂]`, over `ℤ_p` only).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

/-- The reduction `ℤ_p → 𝓀[𝕂]` (`main`'s `rhoZ`). -/
noncomputable def rhoZK : ℤ_[p] →+* 𝓀[𝕂] := Risch.JacK.zmodK.comp red

lemma rd_algebraMap_of_coeσ (σ₀ : K →+* ℚ_[p]) (x : K) (z : ℤ_[p]) (hz : (ι z : ℚ_[p]) = σ₀ x) :
    Risch.JacK.rd (embσ σ₀ x) = rhoZK z := by
  have : embσ σ₀ x = ψ z := by
    rw [psi_eqσ, RingHom.comp_apply, hz]; rfl
  rw [this, Risch.JacK.Unram.rd_psi]; rfl

end Padic

variable (R : DegOnePrime K) [hp : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

local notation "𝕂" => PadicAlgCl R.p
local notation "ι" => algebraMap ℤ_[R.p] ℚ_[R.p]

/-- **C4b over `K`.** The reduced Taylor matrix is the branch's on `C̄`. -/
theorem taylorRow_redσ (n : ℕ) (f : Poly K) (gw : GoodWK K) (hp5 : goodRed5K R n f gw = true) (xA yA : K)
    (hA : yA ^ n = (CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true) (hy : pUnitK R yA = true)
    (Kc i j : ℕ) :
    ∀ k < Kc, Risch.JacK.rd (embσ σ₀ (sgetK (taylorRowK n f xA yA Kc (i, j)) k)) =
      PowerSeries.coeff k (G5.shiftK ((X : (𝓀[𝕂])[X]) ^ i) (Risch.JacK.rd (embσ σ₀ xA)) *
        (G5.brK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (Risch.JacK.rd (embσ σ₀ xA))
          (Risch.JacK.rd (embσ σ₀ yA)))⁻¹ ^ j) := by
  intro k hk
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn2 := G5.two_le_of_mod n hmod
  have hpn := G5.not_dvd_of_mod n hmod
  have hyA1 : ‖σ₀ yA‖ = 1 := by have := norm_eq_one_of_pUnitσ R hR yA hy; rwa [norm_embσ] at this
  have hy0 : yA ≠ 0 := by rintro rfl; simp at hyA1
  have hxA1 : ‖σ₀ xA‖ ≤ 1 := (hR.isInt_iff _).1 hx
  obtain ⟨Y₀, hY, hY0⟩ := exists_Y0σ σ₀ ⟨n, []⟩ f xA yA hy0 (by simp; omega) hA
  have hF : G5.IntPS (shiftQpσ σ₀ f xA) :=
    G5.intPS_coe _ (G5.intP_shift _ (fun i => by
      rw [qpPolyσ]; exact norm_coeff_map_leσ R hR f hfi i) _ hxA1)
  have hYint : G5.IntPS Y₀ := G5.intPS_branch n (by omega) hpn _ Y₀ hF hY (by rw [hY0]; exact hyA1)
  set Z := G5.liftZ Y₀ hYint with hZdef
  have hZι : PowerSeries.map ι Z = Y₀ := G5.map_liftZ _ _
  set xZ : ℤ_[R.p] := G5.toZp _ hxA1
  set yZ : ℤ_[R.p] := G5.toZp _ (le_of_eq hyA1)
  have hZ0 : PowerSeries.constantCoeff Z = yZ := by
    apply FaithfulSMul.algebraMap_injective ℤ_[R.p] ℚ_[R.p]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, hZι,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]; rfl
  have hyZu : IsUnit yZ := PadicInt.isUnit_iff.2 hyA1
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.2
    (hZ0 ▸ hyZu : IsUnit (PowerSeries.constantCoeff Z))
  set Zi : PowerSeries ℤ_[R.p] := ((u⁻¹ : (PowerSeries ℤ_[R.p])ˣ) : PowerSeries ℤ_[R.p])
  have hZZi : Z * Zi = 1 := by rw [← hu]; exact u.mul_inv
  have hspec := taylorRow_specσ σ₀ n (by omega) f xA yA hy0 Y₀ (PowerSeries.map ι Zi) hY hY0
    (by rw [← hZι, ← map_mul, hZZi, map_one]) Kc i j k hk
  set SZ : ℤ_[R.p][X] := (X + Polynomial.C xZ) ^ i
  have hSZ : shHomσ σ₀ xA ((X : K[X]) ^ i) = PowerSeries.map ι (SZ : PowerSeries ℤ_[R.p]) := by
    rw [shHomσ_apply, ← Polynomial.polynomial_map_coe]
    congr 1
    simp only [SZ, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, X_pow_comp]
    rfl
  rw [hSZ, ← map_pow, ← map_mul, PowerSeries.coeff_map] at hspec
  rw [rd_algebraMap_of_coeσ σ₀ _ _ hspec.symm, ← PowerSeries.coeff_map, map_mul, map_pow]
  have hxρ : rhoZK xZ = Risch.JacK.rd (embσ σ₀ xA) := (rd_algebraMap_of_coeσ σ₀ _ _ rfl).symm
  have hyρ : rhoZK yZ = Risch.JacK.rd (embσ σ₀ yA) := (rd_algebraMap_of_coeσ σ₀ _ _ rfl).symm
  have hS : PowerSeries.map rhoZK (SZ : PowerSeries ℤ_[R.p]) =
      G5.shiftK ((X : (𝓀[𝕂])[X]) ^ i) (Risch.JacK.rd (embσ σ₀ xA)) := by
    rw [G5.shiftK, ← Polynomial.polynomial_map_coe]
    congr 1
    simp only [SZ, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, hxρ, X_pow_comp]
  set W := PowerSeries.map rhoZK Z
  have hη : Risch.JacK.rd (embσ σ₀ yA) ≠ 0 := by
    rw [← hyρ]; exact (hyZu.map rhoZK).ne_zero
  have hW0 : PowerSeries.constantCoeff W = Risch.JacK.rd (embσ σ₀ yA) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0, hyρ]
  have hfQ : QIntσ σ₀ (CPolynomial.toPoly f) := qInt_of_pIntσ R hR _ fun i => by
    rcases Nat.lt_or_ge i (f.natDegree + 1) with hi | hi
    · simp only [polyIntK, List.all_eq_true, List.mem_range] at hfi
      rw [← CPolynomial.coeff_toPoly]; exact hfi i hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
      exact (hR.isInt_iff 0).2 (by simp)
  have hZn : Z ^ n = ((zLiftσ σ₀ _ hfQ).comp (X + Polynomial.C xZ) : PowerSeries ℤ_[R.p]) := by
    apply G5.map_ι_injective
    rw [map_pow, hZι, hY, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, map_zLiftσ,
      Polynomial.map_add, map_X, map_C]
    rfl
  have hWn : W ^ n = G5.shiftK (redPolyσ σ₀ (CPolynomial.toPoly f)) (Risch.JacK.rd (embσ σ₀ xA)) := by
    rw [← map_pow, hZn, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, Polynomial.map_add,
      map_X, map_C, hxρ, redPoly_zLiftσ σ₀ _ hfQ, Polynomial.map_map]
    rfl
  have hnk : (n : 𝓀[𝕂]) ≠ 0 := G5.natCast_ne_zero_res n hmod
  have hbr := G5.brK_eq n hnk _ _ _ hη W hWn hW0
  have hWi : PowerSeries.map rhoZK Zi = W⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [hW0]; exact hη), mul_comm, ← map_mul, hZZi, map_one]
  rw [hS, hWi, hbr]

end Risch.G5.K
