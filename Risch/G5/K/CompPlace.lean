import Risch.G5.K.RedOverPl2

/-!
# ADR 0058 part A S2: the place of a `K`-point (G5 `CompPlace` over `K`)

`main`'s `exists_ratPlace`, `overPl_rat_eq` with `OverPl` → `OverPlσ σ` and `toKK` → `toKKσ σ`, for every
`σ : K →+* 𝕂` (class σ (kind 1)).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **A place over a `K`-point.** -/
theorem exists_ratPlaceσ (σ : K →+* 𝕂) (xA yA : K) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∃ v : HeightOneSpectrum (Risch.GC.K.OC C), OverPlσ σ C f (.inl v) (some (σ xA, σ yA)) := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  set ξ := σ xA
  set η := σ yA
  have hon : η ^ C.n = (toKKσ σ (CPolynomial.toPoly f)).eval ξ := by
    rw [toKKσ, eval_map, ← map_pow, hA, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
  set I := evIdealσ C hf gw hgw σ ξ η hon
  have hI0 : I ≠ ⊥ := by
    intro hbot
    have hu : algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ I := by
      rw [mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by omega)]
      simp [toKKσ, ξ]
    rw [hbot, Ideal.mem_bot] at hu
    exact X_sub_C_ne_zero xA ((Risch.GC.K.algebraMap_OC_injective C) (hu.trans (map_zero _).symm))
  exact ⟨⟨I, evIdeal_isPrimeσ C hf gw hgw σ ξ η hon, hI0⟩, overPl_of_eqσ C hf gw hgw σ ξ η hon _ rfl⟩

include hf gw hgw in
/-- **The only point over the place of a `K`-point.** -/
theorem overPl_rat_eqσ (σ : K →+* 𝕂) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (xA yA : K)
    (hA : OverPlσ σ C f (.inl v) (some (σ xA, σ yA)))
    (P : G5.PtK 𝕂) (hP : OverPlσ σ C f (.inl v) P) : P = some (σ xA, σ yA) := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  set x₀ := σ xA
  set y₀ := σ yA
  set cy : Fin C.n → K[X] := yBK C.n - G5.polyB C.n (Polynomial.C yA)
  have hcy : InRK C (yF C - algebraMap K[X] (FF C) (Polynomial.C yA)) cy :=
    inR_subK C (inR_yK C hn) (inR_polyBK C _)
  have hevy : ∀ ξ' η' : 𝕂, evKσ σ cy ξ' η' = η' - y₀ := by
    intro ξ' η'
    rw [evK_subσ, evK_yBσ σ hn, evKσ_polyB σ (by omega)]
    simp [toKKσ, y₀]
  rcases P with _ | ⟨ξ, η⟩
  · exact absurd hP (by simp [OverPlσ])
  have hv₀ := overPl_inl_eqσ C hf gw hgw σ v x₀ y₀ hA
  have hv := overPl_inl_eqσ C hf gw hgw σ v ξ η hP
  have hxv : algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
    rw [hv₀, mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by omega)]
    simp [toKKσ, x₀]
  rw [hv, mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by omega)] at hxv
  have hξ : ξ = x₀ := by
    have : ξ - x₀ = 0 := by simpa [toKKσ, x₀] using hxv
    exact sub_eq_zero.1 this
  set yv : Risch.GC.K.OC C := ⟨_, mem_OC_of_inRK C hcy⟩
  have hco : coOCK C hf gw hgw yv = cy := inR_uniqueK C hf (coOC_specK C hf gw hgw yv) hcy
  have hyv : yv ∈ v.asIdeal := by
    rw [hv₀, mem_evIdealσ, hco, hevy, sub_self]
  rw [hv, mem_evIdealσ, hco, hevy] at hyv
  rw [hξ, sub_eq_zero.1 hyv]

end Risch.G5.K
