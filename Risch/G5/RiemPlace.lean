import Risch.G5.RiemCore
import Risch.G5.RedDS2
import Risch.G5.RedOverPl
import Risch.G5.RedBridge
import Mathlib.RingTheory.Jacobson.Ring

/-!
# G5c milestone 3 (C1d, places): a point over every place, and the pullback of divisors

* `exists_overPl` (review L-5, "a point over every place"): the residue field `OC C / v` is a
  finitely generated `ℚ`-algebra and a field, so finite over `ℚ` (Zariski's lemma,
  `finite_of_finite_type_of_isJacobsonRing`); it embeds in `𝕂` (`IsAlgClosed.lift`), and the images
  of `x`, `y` are a point whose evaluation ideal is `v` (`overPl_of_eq`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section PointOver

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

set_option synthInstance.maxHeartbeats 200000 in
include hf gw hgw in
/-- **A `𝕂`-point over every place.** -/
theorem exists_overPl (v : Place C) : ∃ P : PtK 𝕂, OverPl (p := p) C f v P := by
  rcases v with v | w
  · have hn : 2 ≤ C.n := two_le_n_of_superF hf
    have := v.isMaximal
    let _ : Field (OC C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : Algebra.FiniteType ℚ (OC C) :=
      Algebra.FiniteType.trans (S := ℚ[X]) inferInstance inferInstance
    have : Algebra.FiniteType ℚ (OC C ⧸ v.asIdeal) :=
      Algebra.FiniteType.trans (S := OC C) inferInstance inferInstance
    have : Module.Finite ℚ (OC C ⧸ v.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing ℚ (OC C ⧸ v.asIdeal)
    have : Algebra.IsAlgebraic ℚ (OC C ⧸ v.asIdeal) := Algebra.IsAlgebraic.of_finite ℚ _
    let ψ : (OC C ⧸ v.asIdeal) →ₐ[ℚ] 𝕂 := IsAlgClosed.lift
    let φ : OC C →+* 𝕂 := (ψ : (OC C ⧸ v.asIdeal) →+* 𝕂).comp (Ideal.Quotient.mk v.asIdeal)
    let yO : OC C := ⟨yF C, isIntegral_yF C⟩
    set ξ := φ (algebraMap ℚ[X] (OC C) X)
    set η := φ yO
    -- `φ` on polynomials in `x`
    have hφq : ∀ q : ℚ[X], φ (algebraMap ℚ[X] (OC C) q) = (toKK (p := p) q).eval ξ := by
      intro q
      have : φ.comp (algebraMap ℚ[X] (OC C)) =
          (Polynomial.eval₂RingHom (algebraMap ℚ 𝕂) ξ) := by
        refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
        simp [ξ]
      have h := congrArg (fun g : ℚ[X] →+* 𝕂 => g q) this
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at h
      rw [h, toKK, eval_map]
    -- `φ a` is the evaluation of `a`'s coordinates
    have hφa : ∀ a : OC C, φ a = evK (p := p) (coOC C hf gw hgw a) ξ η := by
      intro a
      have hA : a = ∑ k : Fin C.n, algebraMap ℚ[X] (OC C) (coOC C hf gw hgw a k) * yO ^ (k : ℕ) := by
        apply Subtype.ext
        rw [coOC_spec C hf gw hgw a]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← IsScalarTower.algebraMap_apply]
      conv_lhs => rw [hA]
      simp only [map_sum, map_mul, map_pow, hφq, evK]
      rfl
    -- the point is on the curve
    have hon : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := by
      have hy : yO ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow]
        exact yF_pow_n C hf
      rw [← hφq, ← hy, map_pow]
    refine ⟨some (ξ, η), overPl_of_eq C hf gw hgw ξ η hon v ?_⟩
    ext a
    rw [mem_evIdeal, ← hφa]
    show a ∈ v.asIdeal ↔ ψ (Ideal.Quotient.mk v.asIdeal a) = 0
    rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]
  · exact ⟨none, trivial⟩

end PointOver

end Risch.G5
