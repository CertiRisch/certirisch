import Risch.G5.K.SheetInt
import Risch.G5.Base.RedNormNe
import Risch.JacK.Unram

/-!
# ADR 0058 part A S2: `p`-integral polynomials over `ℤ_p` through `σ₀` (G5 `RedInt` over `K`)

`main`'s `RedInt` reads `ℚ → ℚ_p`; here every reading goes through `σ₀ : K →+* ℚ_[p]` (`RedDefs`'s
`embσ`, `toKKσ`, `redPolyσ`). `QIntσ σ₀ P`: `P`'s coefficients are `σ₀`-integral; it lifts to
`zLiftσ σ₀ P ∈ ℤ_p[x]`, whose image in `𝕂[x]` is `toKKσ (embσ σ₀) P` and whose reduction is
`redPolyσ σ₀ P`, so the norm commutes with reduction (`redP_nrmKσ`). `main`'s `algebraMap_rat_K`
(`ℚ → ℚ_p → 𝕂` is `ℚ → 𝕂`) is `embσ`'s definition here.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- `P ∈ K[x]` has `σ₀`-integral coefficients. -/
def QIntσ (σ₀ : K →+* ℚ_[p]) (P : K[X]) : Prop := ∀ i, ‖σ₀ (P.coeff i)‖ ≤ 1

lemma qInt_of_pIntσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
    (P : K[X]) (h : ∀ i, pIntK R (P.coeff i) = true) : QIntσ σ₀ P :=
  fun i => norm_rat_le_one_of_pIntσ R hR _ (h i)

lemma qInt_toPolyσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
    (a : Poly K) (ha : polyIntK R a = true) : QIntσ σ₀ (CompPoly.CPolynomial.toPoly a) :=
  fun i => by simpa [coeff_map] using norm_coeff_map_leσ R hR a ha i

/-- The lift of a `σ₀`-integral polynomial to `ℤ_p[x]`. -/
noncomputable def zLiftσ (σ₀ : K →+* ℚ_[p]) (P : K[X]) (h : QIntσ σ₀ P) : ℤ_[p][X] :=
  liftZP (P.map σ₀) fun i => by rw [coeff_map]; exact h i

lemma psi_eqσ : (ψ : ℤ_[p] →+* 𝕂) = (algebraMap ℚ_[p] 𝕂).comp (algebraMap ℤ_[p] ℚ_[p]) :=
  IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂

lemma zLift_psiσ (σ₀ : K →+* ℚ_[p]) (P : K[X]) (h : QIntσ σ₀ P) :
    (zLiftσ σ₀ P h).map ψ = toKKσ (embσ σ₀) P := by
  rw [psi_eqσ, ← Polynomial.map_map, zLiftσ, map_liftZP, Polynomial.map_map]; rfl

lemma redPoly_zLiftσ (σ₀ : K →+* ℚ_[p]) (P : K[X]) (h : QIntσ σ₀ P) :
    redPolyσ σ₀ P = ((zLiftσ σ₀ P h).map red).map Risch.JacK.zmodK := by
  rw [redPolyσ, ← zLift_psiσ σ₀ P h, Risch.JacK.Unram.redP_map_psi]

lemma intPoly_toKKσ (σ₀ : K →+* ℚ_[p]) (P : K[X]) (h : QIntσ σ₀ P) :
    Risch.JacK.IntPoly (toKKσ (embσ σ₀) P) := by
  rw [← zLift_psiσ σ₀ P h]; exact Risch.JacK.Unram.intPoly_map_psi _

/-- The norm over `𝕂` of `σ₀`-integral data is the image of the norm over `ℤ_p`. -/
lemma nrmK_toKK_zLiftσ (σ₀ : K →+* ℚ_[p]) (n : ℕ) (f : K[X]) (hf : QIntσ σ₀ f) (b : Fin n → K[X])
    (hb : ∀ k, QIntσ σ₀ (b k)) :
    G5.nrmK n (toKKσ (embσ σ₀) f) (fun k => toKKσ (embσ σ₀) (b k)) =
      ((G5.mulMatG n (zLiftσ σ₀ f hf) fun k => zLiftσ σ₀ (b k) (hb k)).det).map ψ := by
  rw [G5.nrmK, G5.mulMatK_eq, ← coe_mapRingHom, RingHom.map_det, G5.map_mulMatG]
  simp only [coe_mapRingHom, zLift_psiσ]

/-- The norm over `k` of the reductions is the reduction of the norm over `ℤ_p`. -/
lemma nrmK_redPoly_zLiftσ (σ₀ : K →+* ℚ_[p]) (n : ℕ) (f : K[X]) (hf : QIntσ σ₀ f) (b : Fin n → K[X])
    (hb : ∀ k, QIntσ σ₀ (b k)) :
    G5.nrmK n (redPolyσ σ₀ f) (fun k => redPolyσ σ₀ (b k)) =
      (((G5.mulMatG n (zLiftσ σ₀ f hf) fun k => zLiftσ σ₀ (b k) (hb k)).det).map red).map
        Risch.JacK.zmodK := by
  rw [G5.nrmK, G5.mulMatK_eq, Polynomial.map_map, ← coe_mapRingHom, RingHom.map_det, G5.map_mulMatG]
  simp only [coe_mapRingHom, ← Polynomial.map_map, ← redPoly_zLiftσ]

/-- **The norm commutes with reduction** (`σ₀`-integral data). -/
theorem redP_nrmKσ (σ₀ : K →+* ℚ_[p]) (n : ℕ) (f : K[X]) (hf : QIntσ σ₀ f) (b : Fin n → K[X])
    (hb : ∀ k, QIntσ σ₀ (b k)) :
    Risch.JacK.redP (G5.nrmK n (toKKσ (embσ σ₀) f) (fun k => toKKσ (embσ σ₀) (b k))) =
      G5.nrmK n (redPolyσ σ₀ f) (fun k => redPolyσ σ₀ (b k)) := by
  rw [nrmK_toKK_zLiftσ σ₀ n f hf b hb, Risch.JacK.Unram.redP_map_psi, nrmK_redPoly_zLiftσ σ₀ n f hf b hb]

/-- The norm over `𝕂` of `σ₀`-integral data is integral. -/
lemma intPoly_nrmKσ (σ₀ : K →+* ℚ_[p]) (n : ℕ) (f : K[X]) (hf : QIntσ σ₀ f) (b : Fin n → K[X])
    (hb : ∀ k, QIntσ σ₀ (b k)) :
    Risch.JacK.IntPoly (G5.nrmK n (toKKσ (embσ σ₀) f) (fun k => toKKσ (embσ σ₀) (b k))) := by
  rw [nrmK_toKK_zLiftσ σ₀ n f hf b hb]; exact Risch.JacK.Unram.intPoly_map_psi _

end Risch.G5.K
