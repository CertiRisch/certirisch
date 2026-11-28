import Risch.G5.RedCompare
import Risch.G5.InfBound
import Risch.G5.Base.RedBridge

/-!
# G5c milestone 2 (C2-br): D-S2 at a finite place (`ordK_bridge` for `v = .inl v`)

At a point `P = (ξ, η)` of `C` over `𝕂` lying over a finite place `v` (`OverPl`), the recipe's
order of `z ∈ R` is `ord_v(z)`:
* `φ(a) = ordK_P(a)` is additive on `OC C` (`ordK_mul`), finite on nonzero elements;
* the elements of `OC C` vanishing at `P` form a proper prime ideal containing the maximal `v`, so
  equal to `v`; hence `φ` vanishes exactly off `v` (`ordK_pos_iff`), and `φ = φ(ϖ)·ord_v`
  (`eq_mul_ordV`);
* `φ(ϖ) = 1`: at `η ≠ 0` the minimal polynomial `π` of `ξ` over `ℚ` has `φ(π) = 1`; at `η = 0`,
  `f = yⁿ ∈ v^n` has `φ(f) = n` (a simple root of `f`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Generic

variable {K : Type*} [Field K]

variable [IsAlgClosed K]

end Generic

section Bridge

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma inR_add {z₁ z₂ : FF C} {b₁ b₂ : Fin C.n → ℚ[X]} (h₁ : InR C z₁ b₁) (h₂ : InR C z₂ b₂) :
    InR C (z₁ + z₂) (b₁ + b₂) := by
  unfold InR at *
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

lemma inR_zero : InR C 0 0 := by
  unfold InR; simp

lemma inR_polyB (a : ℚ[X]) :
    InR C (algebraMap ℚ[X] (FF C) a) (polyB C.n a) := by
  have hn : 0 < C.n := by
    rcases Nat.eq_zero_or_pos C.n with h | h
    · exfalso
      have h1 : C.toPolyK.natDegree = 0 := by
        rw [Curve.toPolyK, Curve.toPoly, h]; simp
      exact (Fact.out : Irreducible C.toPolyK).not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree (Fact.out : Irreducible C.toPolyK).ne_zero, h1]; rfl))
    · exact h
  unfold InR
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [polyB, if_true, pow_zero, mul_one]
    exact IsScalarTower.algebraMap_apply _ _ _ _
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [polyB, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evK_add {n : ℕ} (b₁ b₂ : Fin n → ℚ[X]) (ξ η : 𝕂) :
    evK (p := p) (b₁ + b₂) ξ η = evK (p := p) b₁ ξ η + evK (p := p) b₂ ξ η := by
  unfold evK toKK
  simp only [Pi.add_apply, Polynomial.map_add, eval_add, add_mul, Finset.sum_add_distrib]

lemma evK_polyB {n : ℕ} (hn : 0 < n) (a : ℚ[X]) (ξ η : 𝕂) :
    evK (p := p) (polyB n a) ξ η = (toKK (p := p) a).eval ξ := by
  rw [evK, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [polyB]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [polyB, this, toKK]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma toKK_polyB {n : ℕ} (a : ℚ[X]) :
    (fun k => toKK (p := p) (polyB n a k)) = polyB n (toKK (p := p) a) := by
  funext k; simp only [polyB, toKK]; split_ifs <;> simp

/-- An element with coordinates lies in `OC C`. -/
lemma mem_OC_of_inR {z : FF C} {b : Fin C.n → ℚ[X]} (hz : InR C z b) : z ∈ OC C := by
  rw [hz]
  refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · rw [← IsScalarTower.algebraMap_apply]; exact Subalgebra.algebraMap_mem _ _
  · exact isIntegral_yF C

end Bridge

end Risch.G5
