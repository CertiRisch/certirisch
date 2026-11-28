import Risch.G5.K.RedDefs
import Risch.G5.Base.RedBasic

/-!
# K0-3: basic facts on the reduction over `K` (G5 `RedBasic`, generic)

`main`'s `brK_spec`, `degK_single`, `redPt_int`, `redPt_big` are generic (in the field, or over `𝕂`
only) and are reused. The rest read `ℚ → 𝕂`; here through `σ₀ : K →+* ℚ_[p]` (`RedDefs`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Valued Risch.GC Risch.GC.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Padic

variable {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

/-- `redPolyσ` on integer polynomials is the coefficientwise cast (`main`'s `redPoly_map_int`). -/
lemma redPolyσ_map_int (P : Polynomial ℤ) :
    redPolyσ σ₀ (P.map (Int.castRingHom K)) = P.map (Int.castRingHom 𝓀[𝕂]) := by
  ext k
  rw [redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map, coeff_map, coeff_map, eq_intCast, eq_intCast,
    map_intCast, show ((P.coeff k : ℤ) : 𝕂) = (((P.coeff k : ℤ) : 𝒪[𝕂]) : 𝕂) by push_cast; rfl,
    Risch.JacK.rd_coe, map_intCast]

/-- `x` reduces to `x`. -/
lemma redPolyσ_X : redPolyσ σ₀ (X : Polynomial K) = X := by
  simpa using redPolyσ_map_int σ₀ (X : Polynomial ℤ)

/-- `ptsRedσ`'s degree is the point count (`0` for an infinite set). -/
lemma degK_ptsRedσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (v : Risch.GC.K.Place C) :
    G5.degK (ptsRedσ σ₀ C f v) = ({P | OverPlσ (embσ σ₀) C f v P}.ncard : ℤ) := by
  unfold ptsRedσ
  split_ifs with h
  · rw [G5.degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    rw [Set.ncard_eq_toFinset_card _ h]; simp
  · rw [Set.Infinite.ncard h]; rfl

/-- The degree of `red D` is `Σ D(v)·#(points over v)`. -/
lemma degK_redDivσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (D : Risch.GC.K.Divisor C) :
    G5.degK (redDivσ σ₀ C f D) =
      D.sum fun v m => m * ({P | OverPlσ (embσ σ₀) C f v P}.ncard : ℤ) := by
  rw [redDivσ, Finsupp.sum, G5.degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, ← G5.degK, degK_ptsRedσ]

/-- Exactly one point (`∞`) lies over an infinite place. -/
lemma overPlσ_card_inf {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (w : Risch.GC.K.InfPlace C) :
    {P | OverPlσ σ C f (.inr w) P}.ncard = 1 := by
  have : {P | OverPlσ σ C f (.inr w) P} = {none} := by
    ext P; cases P <;> simp [OverPlσ]
  rw [this, Set.ncard_singleton]

/-- A point off the curve lies over no place. -/
lemma not_overPlσ_off {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : Risch.GC.K.Place C) (ξ η : T)
    (h : η ^ C.n ≠ (CPolynomial.toPoly f).eval₂ σ ξ) :
    ¬ OverPlσ σ C f v (some (ξ, η)) := by
  cases v <;> simp [OverPlσ, h]

/-- **D-S3a over `K`.** `red` is additive. -/
theorem redDivσ_add (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (D E : Risch.GC.K.Divisor C) :
    redDivσ σ₀ C f (D + E) = redDivσ σ₀ C f D + redDivσ σ₀ C f E := by
  unfold redDivσ
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

end Padic

end Risch.G5.K
