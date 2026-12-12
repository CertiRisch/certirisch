import Risch.AlgC.M4.P8.ResReadP
import Risch.AlgC.M2.RB.ResDivKRes
import Risch.AlgC.M2.RB.DescKMain

/-!
# ADR 0062 P8 (§2.29.2 step 3): the center at a place over a `Kᵢ`-place

P7's `center_over_fin` over `K`: at a `DPlace` `p` over a finite `K`-place `v` of `C_K` (via `τ`), the center
`(φ(x)₀, φ(y)₀)` lies over `v` in P6's sense (`OverPlσP τ`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

/-- `Σ bₖ(s)·Yᵏ` (coefficients through `τ`) at nonnegative `s`, `Y`: nonnegative, constant coefficient at the
constant coefficients. -/
lemma coeff0_sum_eval₂ (τ : K →+* Ck) {s Y : LaurentSeries Ck} (hs : (0 : WithTop ℤ) ≤ s.orderTop)
    (hY : (0 : WithTop ℤ) ≤ Y.orderTop) {n : ℕ} (b : Fin n → K[X]) :
    (0 : WithTop ℤ) ≤ (∑ k : Fin n, (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).orderTop ∧
      (∑ k : Fin n, (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).coeff 0 =
        ∑ k : Fin n, (b k).eval₂ τ (s.coeff 0) * Y.coeff 0 ^ (k : ℕ) := by
  classical
  have hterm : ∀ k : Fin n,
      (0 : WithTop ℤ) ≤ ((b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).orderTop ∧
      ((b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).coeff 0 =
        (b k).eval₂ τ (s.coeff 0) * Y.coeff 0 ^ (k : ℕ) := fun k => by
    have h1 := Risch.AlgC.M1.coeff_zero_eval₂ τ s hs (b k)
    have h2 := coeff_zero_pow hY k
    exact ⟨nonneg_mul h1.1 h2.1, by rw [coeff_zero_mul h1.1 h2.1, h1.2, h2.2]⟩
  have := nn_sum Finset.univ _ fun k _ => (hterm k).1
  exact ⟨this.1, by rw [this.2]; exact Finset.sum_congr rfl fun k _ => (hterm k).2⟩

/-- **The center over a finite `K`-place** (`center_over_fin` over `K`). -/
theorem center_over_fin_K (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) {e : ℕ} (hD : DOverK K R τ p (.inl v) e) :
    (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop ∧ (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop ∧
      OverPlσP τ (inp.C.baseChange K) (.inl v) (.inl ((p.φ R.x).coeff 0, (p.φ R.y).coeff 0)) := by
  classical
  have hxR : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    have := orderTop_nonneg_of_DOverK K R τ p v hD (xF (inp.C.baseChange K)) (by
      rw [Risch.GC.K.xF_eq_algebraMap, IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (FF (inp.C.baseChange K))]
      exact HeightOneSpectrum.valuation_le_one _ _)
    rwa [hxR] at this
  have hy : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
    have := orderTop_nonneg_of_DOverK K R τ p v hD (yF (inp.C.baseChange K)) (by
      exact HeightOneSpectrum.valuation_le_one _ (Risch.GC.K.yOC _))
    rwa [embRK_y] at this
  refine ⟨hx, hy, ?_, fun z b hb hz => ?_⟩
  · have h := phi_eval_bivar R p hx hy inp.C.toPoly
    rw [R.curve, map_zero, HahnSeries.coeff_zero] at h
    rw [Risch.GC.toPoly_baseChange, Polynomial.map_map, mapRingHom_comp,
      show τ.comp (Rat.castHom K) = algebraMap ℚ Ck from RingHom.ext_rat _ _]
    exact h.2.symm
  · have h0 := coeff_zero_of_DOverK K R τ p v hD z hz
    rw [hb] at h0
    erw [embRK_sum (K := K) R τ b] at h0
    rw [map_sum] at h0
    have hs : ∀ k : Fin inp.C.n, p.φ ((b k).eval₂ ((algebraMap Ck L).comp τ) R.x * R.y ^ (k : ℕ)) =
        (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ R.x) * (p.φ R.y) ^ (k : ℕ) := fun k => by
      rw [map_mul, map_pow, phi_poly]
    rw [Finset.sum_congr rfl fun k _ => hs k] at h0
    erw [(coeff0_sum_eval₂ K τ hx hy (n := inp.C.n) b).2] at h0
    exact h0

end Risch.AlgC.M4.P8
