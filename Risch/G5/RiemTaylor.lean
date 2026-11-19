import Risch.G5.RedInt
import Risch.G5.TaylorRowSpec
import Risch.G5.S5Disc
import Risch.G5.RedGood
import Risch.G5.RedPrim

/-!
# G5c milestone 4 (C4b, ADR 0038 amendment F): the reduced Taylor matrix is the branch's on `C̄`

`taylorRow_red`: under good reduction, at `A = (x_A, y_A)` with `x_A` `p`-integral and `y_A` a
`p`-unit, the reduction of entry `k` of `taylorRow n f x_A y_A K (i, j)` is the coefficient `k` of
`(x̄_A + t)ⁱ·Ȳ^{−j}`, where `Ȳ = brK n f̄ x̄_A ȳ_A` is the branch of `C̄` at `Ā`.

Proof: `taylorRow_spec` describes the entries over `ℚ_p` on a branch `Y₀` (`exists_Y0`), which is
integral (`intPS_branch`); over `ℤ_p` the entries are coefficients of `(x_A + t)ⁱ·Z^{−j}`
(`Z = liftZ Y₀`), and the reduction `ρ : ℤ_p → 𝓀[𝕂]` maps `Z` to a branch of `C̄` at `Ā`, which
is `brK` (`brK_eq`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

/-- The reduction `ℤ_p → 𝓀[𝕂]`. -/
noncomputable def rhoZ : ℤ_[p] →+* 𝓀[𝕂] := Risch.JacK.zmodK.comp red

lemma rd_algebraMap_of_coe (x : ℚ) (z : ℤ_[p]) (hz : (ι z : ℚ_[p]) = (x : ℚ_[p])) :
    Risch.JacK.rd (algebraMap ℚ 𝕂 x) = rhoZ z := by
  have : algebraMap ℚ 𝕂 x = ψ z := by
    rw [psi_eq, RingHom.comp_apply, hz, ← algebraMap_rat_K, RingHom.comp_apply, eq_ratCast]
  rw [this, Risch.JacK.Unram.rd_psi]; rfl

/-- **C4b.** The reduced Taylor matrix is the branch's on `C̄`. -/
theorem taylorRow_red (n : ℕ) (f : PQ) (gw : GoodW) (hp5 : goodRed5 p n f gw = true) (xA yA : ℚ)
    (hA : yA ^ n = (CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true) (hy : pUnit p yA = true)
    (K i j : ℕ) :
    ∀ k < K, Risch.JacK.rd (algebraMap ℚ 𝕂 (sget (taylorRow n f xA yA K (i, j)) k)) =
      PowerSeries.coeff k (shiftK ((X : (𝓀[𝕂])[X]) ^ i) (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) *
        (brK n (redPoly (p := p) (CPolynomial.toPoly f)) (Risch.JacK.rd (algebraMap ℚ 𝕂 xA))
          (Risch.JacK.rd (algebraMap ℚ 𝕂 yA)))⁻¹ ^ j) := by
  intro k hk
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn2 := two_le_of_mod n hmod
  have hpn := not_dvd_of_mod n hmod
  have hyA1 : ‖((yA : ℚ) : ℚ_[p])‖ = 1 := by
    rw [← norm_algebraMap_rat (p := p)]; exact norm_eq_one_of_pUnit _ hy
  have hy0 : yA ≠ 0 := by rintro rfl; simp at hyA1
  have hxA1 : ‖((xA : ℚ) : ℚ_[p])‖ ≤ 1 := norm_rat_le_one_of_pInt _ hx
  -- the branch over `ℚ_p`, integral
  obtain ⟨Y₀, hY, hY0⟩ := exists_Y0 (p := p) ⟨n, []⟩ f xA yA hy0 (by simp; omega) hA
  have hF : IntPS (shiftQp p f xA) := intPS_coe _ (intP_shift _ (norm_coeff_map_le f hfi) _ hxA1)
  have hYint : IntPS Y₀ := intPS_branch n (by omega) hpn _ Y₀ hF hY (by rw [hY0]; exact hyA1)
  set Z := liftZ Y₀ hYint with hZdef
  have hZι : PowerSeries.map ι Z = Y₀ := map_liftZ _ _
  set xZ : ℤ_[p] := toZp _ hxA1
  set yZ : ℤ_[p] := toZp _ (le_of_eq hyA1)
  have hZ0 : PowerSeries.constantCoeff Z = yZ := by
    apply FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, hZι,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]; rfl
  have hyZu : IsUnit yZ := PadicInt.isUnit_iff.2 hyA1
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.2 (hZ0 ▸ hyZu : IsUnit (PowerSeries.constantCoeff Z))
  set Zi : PowerSeries ℤ_[p] := ((u⁻¹ : (PowerSeries ℤ_[p])ˣ) : PowerSeries ℤ_[p])
  have hZZi : Z * Zi = 1 := by rw [← hu]; exact u.mul_inv
  -- `taylorRow_spec` over `ℚ_p`
  have hspec := taylorRow_spec (p := p) n (by omega) f xA yA hy0 Y₀ (PowerSeries.map ι Zi) hY hY0
    (by rw [← hZι, ← map_mul, hZZi, map_one]) K i j k hk
  -- the shifted monomial over `ℤ_p`
  set SZ : ℤ_[p][X] := (X + Polynomial.C xZ) ^ i
  have hSZ : shHom (p := p) xA ((X : ℚ[X]) ^ i) = PowerSeries.map ι (SZ : PowerSeries ℤ_[p]) := by
    rw [shHom_apply, ← Polynomial.polynomial_map_coe]
    congr 1
    simp only [SZ, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, X_pow_comp]
    rfl
  rw [hSZ, ← map_pow, ← map_mul, PowerSeries.coeff_map] at hspec
  rw [rd_algebraMap_of_coe _ _ hspec.symm, ← PowerSeries.coeff_map, map_mul, map_pow]
  -- `ρ` on the monomial and on the branch
  have hxρ : rhoZ xZ = Risch.JacK.rd (algebraMap ℚ 𝕂 xA) := (rd_algebraMap_of_coe _ _ rfl).symm
  have hyρ : rhoZ yZ = Risch.JacK.rd (algebraMap ℚ 𝕂 yA) := (rd_algebraMap_of_coe _ _ rfl).symm
  have hS : PowerSeries.map rhoZ (SZ : PowerSeries ℤ_[p]) =
      shiftK ((X : (𝓀[𝕂])[X]) ^ i) (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) := by
    rw [shiftK, ← Polynomial.polynomial_map_coe]
    congr 1
    simp only [SZ, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, hxρ, X_pow_comp]
  set W := PowerSeries.map rhoZ Z
  have hη : Risch.JacK.rd (algebraMap ℚ 𝕂 yA) ≠ 0 := by
    rw [← hyρ]; exact (hyZu.map rhoZ).ne_zero
  have hW0 : PowerSeries.constantCoeff W = Risch.JacK.rd (algebraMap ℚ 𝕂 yA) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0, hyρ]
  -- `Zⁿ = f(x_A + t)` over `ℤ_p`
  have hfQ : QInt p (CPolynomial.toPoly f) := qInt_of_pInt _ fun i => by
    rcases Nat.lt_or_ge i (f.natDegree + 1) with hi | hi
    · simp only [polyInt, List.all_eq_true, List.mem_range] at hfi
      rw [← CPolynomial.coeff_toPoly]; exact hfi i hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
      exact pInt_zero
  have hZn : Z ^ n = ((zLift _ hfQ).comp (X + Polynomial.C xZ) : PowerSeries ℤ_[p]) := by
    apply map_ι_injective
    rw [map_pow, hZι, hY, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, map_zLift,
      Polynomial.map_add, map_X, map_C]
    rfl
  have hWn : W ^ n = shiftK (redPoly (p := p) (CPolynomial.toPoly f)) (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) := by
    rw [← map_pow, hZn, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, Polynomial.map_add,
      map_X, map_C, hxρ, redPoly_zLift _ hfQ, Polynomial.map_map]
    rfl
  have hnk : (n : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res n hmod
  have hbr := brK_eq n hnk _ _ _ hη W hWn hW0
  have hWi : PowerSeries.map rhoZ Zi = W⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [hW0]; exact hη), mul_comm, ← map_mul, hZZi, map_one]
  rw [hS, hWi, hbr]

end Risch.G5
