import Risch.G5.RedNormNe
import Risch.G5.SheetInt
import Risch.JacK.Unram

/-!
# G5c milestone 2 (C2a): `p`-integral polynomials over `ℤ_p`; the norm commutes with reduction

A `p`-integral `P ∈ ℚ[x]` (`QInt`) lifts to `zLift P ∈ ℤ_p[x]`, whose image in `𝕂[x]` is `toKK P`
(`zLift_psi`) and whose reduction is `redPoly P` (`redPoly_zLift`). So the norm over `𝕂` of
`p`-integral data is the image of the norm over `ℤ_p` (`nrmK_toKK_zLift`), and its reduction is the
norm of the reductions (`redP_nrmK`).
-/

namespace Risch.G5

open Polynomial Risch.GC

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- `P ∈ ℚ[x]` has `p`-integral coefficients. -/
def QInt (p : ℕ) [Fact p.Prime] (P : ℚ[X]) : Prop := ∀ i, ‖((P.coeff i : ℚ) : ℚ_[p])‖ ≤ 1

lemma qInt_of_pInt (P : ℚ[X]) (h : ∀ i, pInt p (P.coeff i) = true) : QInt p P :=
  fun i => norm_rat_le_one_of_pInt _ (h i)

lemma qInt_toPoly (a : PQ) (ha : polyInt p a = true) : QInt p (CompPoly.CPolynomial.toPoly a) :=
  fun i => by
    have := norm_coeff_map_le (p := p) a ha i
    rwa [coeff_map, eq_ratCast] at this

/-- The lift of a `p`-integral polynomial to `ℤ_p[x]`. -/
noncomputable def zLift (P : ℚ[X]) (h : QInt p P) : ℤ_[p][X] :=
  liftZP (P.map (algebraMap ℚ ℚ_[p])) fun i => by rw [coeff_map, eq_ratCast]; exact h i

lemma algebraMap_rat_K : (algebraMap ℚ_[p] 𝕂).comp (algebraMap ℚ ℚ_[p]) = algebraMap ℚ 𝕂 :=
  RingHom.ext_rat _ _

lemma psi_eq : (ψ : ℤ_[p] →+* 𝕂) = (algebraMap ℚ_[p] 𝕂).comp (algebraMap ℤ_[p] ℚ_[p]) :=
  IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂

lemma zLift_psi (P : ℚ[X]) (h : QInt p P) : (zLift P h).map ψ = toKK (p := p) P := by
  rw [psi_eq, ← Polynomial.map_map, zLift, map_liftZP, Polynomial.map_map, algebraMap_rat_K]; rfl

lemma redPoly_zLift (P : ℚ[X]) (h : QInt p P) :
    redPoly (p := p) P = ((zLift P h).map red).map Risch.JacK.zmodK := by
  rw [redPoly, ← zLift_psi P h, Risch.JacK.Unram.redP_map_psi]

lemma intPoly_toKK (P : ℚ[X]) (h : QInt p P) : Risch.JacK.IntPoly (toKK (p := p) P) := by
  rw [← zLift_psi P h]; exact Risch.JacK.Unram.intPoly_map_psi _

/-- The norm over `𝕂` of `p`-integral data is the image of the norm over `ℤ_p`. -/
lemma nrmK_toKK_zLift (n : ℕ) (f : ℚ[X]) (hf : QInt p f) (b : Fin n → ℚ[X])
    (hb : ∀ k, QInt p (b k)) :
    nrmK n (toKK (p := p) f) (fun k => toKK (p := p) (b k)) =
      ((mulMatG n (zLift f hf) fun k => zLift (b k) (hb k)).det).map ψ := by
  rw [nrmK, mulMatK_eq, ← coe_mapRingHom, RingHom.map_det, map_mulMatG]
  simp only [coe_mapRingHom, zLift_psi]

/-- The norm over `k` of the reductions is the reduction of the norm over `ℤ_p`. -/
lemma nrmK_redPoly_zLift (n : ℕ) (f : ℚ[X]) (hf : QInt p f) (b : Fin n → ℚ[X])
    (hb : ∀ k, QInt p (b k)) :
    nrmK n (redPoly (p := p) f) (fun k => redPoly (p := p) (b k)) =
      (((mulMatG n (zLift f hf) fun k => zLift (b k) (hb k)).det).map red).map Risch.JacK.zmodK := by
  rw [nrmK, mulMatK_eq, Polynomial.map_map, ← coe_mapRingHom, RingHom.map_det, map_mulMatG]
  simp only [coe_mapRingHom, ← Polynomial.map_map, ← redPoly_zLift]

/-- **The norm commutes with reduction** (`p`-integral data). -/
theorem redP_nrmK (n : ℕ) (f : ℚ[X]) (hf : QInt p f) (b : Fin n → ℚ[X]) (hb : ∀ k, QInt p (b k)) :
    Risch.JacK.redP (nrmK n (toKK (p := p) f) (fun k => toKK (p := p) (b k))) =
      nrmK n (redPoly (p := p) f) (fun k => redPoly (p := p) (b k)) := by
  rw [nrmK_toKK_zLift n f hf b hb, Risch.JacK.Unram.redP_map_psi, nrmK_redPoly_zLift n f hf b hb]

/-- The norm over `𝕂` of `p`-integral data is integral. -/
lemma intPoly_nrmK (n : ℕ) (f : ℚ[X]) (hf : QInt p f) (b : Fin n → ℚ[X]) (hb : ∀ k, QInt p (b k)) :
    Risch.JacK.IntPoly (nrmK n (toKK (p := p) f) (fun k => toKK (p := p) (b k))) := by
  rw [nrmK_toKK_zLift n f hf b hb]; exact Risch.JacK.Unram.intPoly_map_psi _

end Risch.G5
