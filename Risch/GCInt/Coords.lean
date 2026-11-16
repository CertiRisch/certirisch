import Risch.GCInt.Bound

/-!
# ADR 0032 stage GI4: GI-S5, step C — polynomial coordinates

At an unlisted `α`, the `n` Hensel places `σᵢ` give `det [σᵢ(bₖ)](0) ≠ 0`: `yᵐ = Σₖ Mₘₖ(x) bₖ` with
`Mₘₖ ∈ ℚ[x]` (G1's basis spans the integral closure), so the Vandermonde matrix of the distinct
`βᵢ = σᵢ(y)(0)` factors through `[σᵢ(bₖ)](0)`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

lemma GReal.toFF_algebraMap_poly (q : ℚ[X]) :
    R.toFF (algebraMap ℚ[X] (FF inp.C) q) = aeval R.x q := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C), AdjoinRoot.algebraMap_eq, R.toFF_of,
    R.Φ₀_algebraMap]

/-- **Powers of `y` in G1's basis, with `ℚ[x]` coefficients.** -/
lemma GReal.ypow_coords [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) (m : ℕ) :
    ∃ M : Fin inp.C.n → ℚ[X], R.y ^ m = ∑ k, aeval R.x (M k) * R.bL B k := by
  have hint : IsIntegral ℚ[X] (yF inp.C ^ m) := (isIntegral_yF inp.C).pow m
  have hmem : yF inp.C ^ m ∈ B.span inp.C := by
    rw [span_eq_integralClosure inp.C B mc hB]; exact hint
  obtain ⟨M, hM⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ[X]).1 hmem
  refine ⟨M, ?_⟩
  have h := congrArg R.toFF hM
  rw [map_sum, map_pow, show R.toFF (yF inp.C) = R.y from R.toFF_root] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, map_mul, R.toFF_algebraMap_poly,
    ← bv_eq_elem (checkMaxAt_of_checkMax hB), show R.toFF (bv B inp.C k) = R.bL B k from R.toFF_bE B k]

lemma exists_lift_of_NN {f : LaurentSeries Ck} (h : NN f) :
    ∃ F : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck F = f := by
  rcases h with h | h
  · exact ⟨0, by rw [map_zero, h]⟩
  · exact exists_coe_of_order_nonneg h

/-- **The values of the basis at the `n` points over an unlisted `α` are independent.** -/
theorem GReal.det_vals_ne_zero [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) (σ : Fin inp.C.n → (L →+* LaurentSeries Ck)) (α : Ck)
    (hx : ∀ i, σ i R.x = algebraMap Ck (LaurentSeries Ck) α + T) (β : Fin inp.C.n → Ck)
    (hβ : Function.Injective β) (hyN : ∀ i, NN (σ i R.y)) (hy0 : ∀ i, (σ i R.y).coeff 0 = β i)
    (hb : ∀ i (k : Fin inp.C.n), NN (σ i (R.bL B k))) :
    (Matrix.of fun i (k : Fin inp.C.n) => (σ i (R.bL B k)).coeff 0).det ≠ 0 := by
  classical
  choose Bk hBk using fun i k => exists_lift_of_NN (hb i k)
  choose Y hY using fun i => exists_lift_of_NN (hyN i)
  choose M hM using fun m : Fin inp.C.n => R.ypow_coords hB m
  have hX : ∀ i, σ i R.x = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C α + PowerSeries.X) := fun i => by
    rw [hx, ofPowerSeries_shift]
  -- `βᵢᵐ = Σₖ Mₘₖ(α) bₖ(Pᵢ)(0)`
  have hrel : ∀ (i m : Fin inp.C.n), β i ^ (m : ℕ) =
      ∑ k, aeval α (M m k) * PowerSeries.constantCoeff (Bk i k) := by
    intro i m
    have h := congrArg (σ i) (hM m)
    have hl : σ i (R.y ^ (m : ℕ)) = HahnSeries.ofPowerSeries ℤ Ck (Y i ^ (m : ℕ)) := by
      rw [map_pow, map_pow, hY]
    have hr : σ i (∑ k, aeval R.x (M m k) * R.bL B k) = HahnSeries.ofPowerSeries ℤ Ck
        (∑ k, aeval (PowerSeries.C α + PowerSeries.X) (M m k) * Bk i k) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_aeval_rat, map_aeval_rat, hX, hBk]
    rw [hl, hr] at h
    have h2 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h)
    rw [map_pow, map_sum] at h2
    have hY0 : PowerSeries.constantCoeff (Y i) = β i := by
      rw [← hy0 i, ← hY i, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hY0] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_aeval_rat]
    congr 2
    simp
  -- the Vandermonde matrix factors
  have hfac : Matrix.vandermonde β = (Matrix.of fun i (k : Fin inp.C.n) => (σ i (R.bL B k)).coeff 0) *
      Matrix.of fun k (m : Fin inp.C.n) => aeval α (M m k) := by
    ext i m
    rw [Matrix.vandermonde_apply, Matrix.mul_apply, hrel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, Matrix.of_apply, ← hBk, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm]
  intro h0
  have := Matrix.det_vandermonde_ne_zero_iff.2 hβ
  rw [hfac, Matrix.det_mul, h0, zero_mul] at this
  exact this rfl

end Risch.GCInt
