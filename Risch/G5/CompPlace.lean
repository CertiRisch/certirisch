import Risch.G5.RedDS2
import Risch.G5.RedOverPl

/-!
# G5c milestone 4 (C5a-1, ADR 0038 amendment F): the place of a rational point

For a rational point `(x_A, y_A)` of `C`:
* `exists_ratPlace`: a finite place `v_A` lies over it (the evaluation kernel, as in
  `overPl_unique`);
* `overPl_rat_eq`: it is the only `𝕂`-point over `v_A` (`x − x_A, y − y_A ∈ v_A`; the step of
  `redDiv_single`'s proof, factored out).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **A place over a rational point.** -/
theorem exists_ratPlace (xA yA : ℚ) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∃ v : HeightOneSpectrum (OC C),
      OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  set ξ := algebraMap ℚ 𝕂 xA
  set η := algebraMap ℚ 𝕂 yA
  have hon : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := by
    rw [toKK, eval_map, ← map_pow, hA, eval₂_at_apply]
  set I := evIdeal C hf gw hgw ξ η hon
  have hI0 : I ≠ ⊥ := by
    intro hbot
    have hu : algebraMap ℚ[X] (OC C) (X - Polynomial.C xA) ∈ I := by
      rw [mem_evIdeal, coOC_poly, evK_polyB (p := p) (by omega)]
      simp [toKK, ξ]
    rw [hbot, Ideal.mem_bot] at hu
    exact X_sub_C_ne_zero xA ((algebraMap_OC_injective C) (hu.trans (map_zero _).symm))
  exact ⟨⟨I, evIdeal_isPrime C hf gw hgw ξ η hon, hI0⟩, overPl_of_eq C hf gw hgw ξ η hon _ rfl⟩

include hf gw hgw in
/-- **The only point over the place of a rational point.** -/
theorem overPl_rat_eq (v : HeightOneSpectrum (OC C)) (xA yA : ℚ)
    (hA : OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)))
    (P : PtK 𝕂) (hP : OverPl (p := p) C f (.inl v) P) :
    P = some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA) := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  set x₀ := algebraMap ℚ 𝕂 xA
  set y₀ := algebraMap ℚ 𝕂 yA
  set cy : Fin C.n → ℚ[X] := yB C.n - polyB C.n (Polynomial.C yA)
  have hcy : InR C (yF C - algebraMap ℚ[X] (FF C) (Polynomial.C yA)) cy :=
    inR_sub C (inR_y C hn) (inR_polyB C _)
  have hevy : ∀ ξ' η' : 𝕂, evK (p := p) cy ξ' η' = η' - y₀ := by
    intro ξ' η'
    rw [evK_sub, evK_yB hn, evK_polyB (p := p) (by omega)]
    simp [toKK, y₀]
  rcases P with _ | ⟨ξ, η⟩
  · exact absurd hP (by simp [OverPl])
  have hv₀ := overPl_inl_eq C hf gw hgw v x₀ y₀ hA
  have hv := overPl_inl_eq C hf gw hgw v ξ η hP
  have hxv : algebraMap ℚ[X] (OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
    rw [hv₀, mem_evIdeal, coOC_poly, evK_polyB (p := p) (by omega)]
    simp [toKK, x₀]
  rw [hv, mem_evIdeal, coOC_poly, evK_polyB (p := p) (by omega)] at hxv
  have hξ : ξ = x₀ := by
    have : ξ - x₀ = 0 := by simpa [toKK, x₀] using hxv
    exact sub_eq_zero.1 this
  set yv : OC C := ⟨_, mem_OC_of_inR C hcy⟩
  have hco : coOC C hf gw hgw yv = cy := inR_unique C hf (coOC_spec C hf gw hgw yv) hcy
  have hyv : yv ∈ v.asIdeal := by
    rw [hv₀, mem_evIdeal, hco, hevy, sub_self]
  rw [hv, mem_evIdeal, hco, hevy] at hyv
  rw [hξ, sub_eq_zero.1 hyv]

end Risch.G5
