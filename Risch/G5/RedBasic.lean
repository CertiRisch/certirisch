import Risch.G5.RedDefs
import Risch.G5.Base.RedBasic
import Risch.G5.K.RedBasic
import Risch.K0.G5Compat

/-!
# G5c milestone 2 (C2a): basic facts about amendment D's definitions

From the ADR's Appendix A (v2c), proved there: `brK_spec`; the reduction of points (`redPt_int`,
`redPt_big`) and of integer polynomials (`redPoly_map_int`, `redPoly_X`); the degree of a reduction as
a weighted point count (`degK_single`, `Risch.G5.K.degK_ptsRedσ`, `degK_redDiv`); `overPl_card_inf`,
`not_overPl_off` (deleted in debt 21 S6); and **D-S3a `redDiv_add`** (signed off, statement verbatim).
-/

namespace Risch.G5

open Polynomial Valued Risch.GC

section Generic

variable {K : Type*} [Field K]

end Generic

/-- The degree of a single point. -/
lemma degK_single {K : Type*} (a : PtK K) (m : ℤ) : degK (Finsupp.single a m) = m :=
  Finsupp.sum_single_index rfl

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- An integral point reduces to an affine point. -/
lemma redPt_int (ξ η : 𝕂) (h : ‖ξ‖ ≤ 1) :
    redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
  simp [redPt, h]

/-- A point with `‖x‖ > 1` reduces to `∞`. -/
lemma redPt_big (ξ η : 𝕂) (h : 1 < ‖ξ‖) : redPt (some (ξ, η)) = none := by
  simp [redPt, not_le.2 h]

/-- `redPoly` on integer polynomials is the coefficientwise cast (v2, review L-1: pins `rd`'s
argument on every coefficient, not only `0` and `1`). -/
lemma redPoly_map_int (P : Polynomial ℤ) :
    redPoly (p := p) (P.map (Int.castRingHom ℚ)) = P.map (Int.castRingHom 𝓀[𝕂]) := by
  ext k
  rw [redPoly, Risch.JacK.coeff_redP, toKK, coeff_map, coeff_map, coeff_map, eq_intCast, eq_intCast,
    map_intCast, show ((P.coeff k : ℤ) : 𝕂) = (((P.coeff k : ℤ) : 𝒪[𝕂]) : 𝕂) by push_cast; rfl,
    Risch.JacK.rd_coe, map_intCast]

/-- `x` reduces to `x`. -/
lemma redPoly_X : redPoly (p := p) (X : Polynomial ℚ) = X := by
  simpa using redPoly_map_int (p := p) (X : Polynomial ℤ)

/-- **(proved)** The degree of `red D` is `Σ D(v)·#(points over v)`; with D-S3b's count this is
`deg D`. -/
lemma degK_redDiv (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D : Divisor C) :
    degK (redDiv (p := p) C f D) = D.sum fun v m => m * ({P | OverPl (p := p) C f v P}.ncard : ℤ) := by
  have := Risch.G5.K.degK_redDivσ (algebraMap ℚ ℚ_[p]) C f D
  rw [Risch.K0.G5C.redDivσ_eq] at this
  have hs : ∀ v, {P | Risch.G5.K.OverPlσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f v P} =
      {P | OverPl (p := p) C f v P} := fun v => by ext P; exact Risch.K0.G5C.overPlσ_iff C f v P
  simp only [hs] at this
  exact this

/-- Exactly one point (`∞`) lies over an infinite place. -/
lemma overPl_card_inf (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (w : InfPlace C) :
    {P | OverPl (p := p) C f (.inr w) P}.ncard = 1 := by
  have : {P | OverPl (p := p) C f (.inr w) P} = {none} := by
    ext P; cases P <;> simp [OverPl]
  rw [this, Set.ncard_singleton]

/-- **D-S3a (proved).** `red` is additive. -/
theorem redDiv_add (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D E : Divisor C) :
    redDiv (p := p) C f (D + E) = redDiv (p := p) C f D + redDiv (p := p) C f E := by
  unfold redDiv
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

end Padic

end Risch.G5
