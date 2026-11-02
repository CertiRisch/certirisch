import Risch

/-!
# P8 tests: the RDE stages, Lean level (ADR 0005, P8)

* The definitions are not vacuous:
  - `Dy = 1` over `ℚ(x)` is solvable;
  - the Gaussian `Dy − 2x·y = 1` is not;
  - `PolyRdeSolvable` is degree-sensitive (`q′ = 1`: bound 1 yes, bound 0 no).
* **N1** (review 1, H-1): the stages need characteristic 0.
* **S1** (review 2, H-1): `a = 0` must be excluded from SPDE. **S2** (review 2, H-2): the bounded
  `⇔` is false, which is why the stage form `Outcome.SoundBounded` has only `⇒` plus recovery.
* **Chaining** (lead, 2026-11-02): two SPDE stages compose (`Outcome.SoundBounded.bind`). An
  exact stage followed by a bounded one composes too (`Outcome.Sound.bind`).

The executable harness, with the honest-input controls and forgeries, is `Test/RdeExec.lean`.
-/

namespace Risch.RdeLeanTest

open Risch Risch.Rde Polynomial
open scoped Differential

section Sanity
open scoped Risch

/-- `Dy = 1` over `ℚ(x)` (`t = x`): solvable by `y = x`. -/
example : RdeSolvable (k := ℚ) 1 0 1 :=
  ⟨RatFunc.X, by rw [monomialDerivation_X, zero_mul, add_zero, map_one]⟩

/-- The Gaussian RDE `Dy − 2x·y = 1` over `ℚ(x)` is not solvable (Phase 2, H6). -/
example : ¬ RdeSolvable (k := ℚ) 1 (-2 * RatFunc.X) 1 := by
  rintro ⟨y, hy⟩
  apply not_exists_deriv_add_mul_neg_two_X_eq_one (C := ℚ)
  refine ⟨y, ?_⟩
  rw [ratFunc_deriv_eq_monomialDerivation, map_one, ← hy]
  ring

/-- `q′ = 1` has the polynomial solution `q = t`, within bound 1. -/
example : PolyRdeSolvable (k := ℚ) 1 1 0 1 1 :=
  ⟨X, Or.inr (by simp), by simp [Differential.implicitDeriv]⟩

/-- ... but none within bound 0. -/
example : ¬ PolyRdeSolvable (k := ℚ) 1 1 0 1 0 := by
  rintro ⟨q, hq, h⟩
  have hq0 : q.natDegree = 0 := by
    rcases hq with rfl | hq
    · simp
    · omega
  rw [eq_C_of_natDegree_eq_zero hq0] at h
  simp [Differential.implicitDeriv] at h
  rw [(Fact.out : ∀ c : ℚ, c′ = 0), C_0] at h
  exact zero_ne_one h


/-! ## The two NoCancel2 corners (paper-notes; pending independent check): solutions exist

On both, Bronstein's p.209 pseudo-code answers "no" (traced in `Test/RdeExec.lean`). The
formalized `noCancel2` is proved correct (`noCancel2_spec`). -/

/-- Corner 1: `Dt = t²` over `ℚ(x)`, `b = 0`, `c = 1`, bound 0: `q = x`. -/
example : PolyRdeSolvable (k := RatFunc ℚ) (X ^ 2) 1 0 1 0 :=
  ⟨C RatFunc.X, Or.inr (by simp), by
    rw [Differential.implicitDeriv_C, deriv_X, zero_mul, add_zero, one_mul, C_1]⟩

/-- Corner 2: `Dt = t³` over `ℚ`, `b = t`, `c = t`, bound 5: `q = 1`. -/
example : PolyRdeSolvable (k := ℚ) (X ^ 3) 1 X X 5 :=
  ⟨1, Or.inr (by simp), by simp⟩

/-- Both lie in `noCancel2`'s domain (`deg b < δ − 1` or `b = 0`, and `δ ≥ 2`). -/
example : 2 ≤ delta (X ^ 2 : (RatFunc ℚ)[X]) := by simp [delta]

example : ((X : ℚ[X]).natDegree : ℤ) < delta (X ^ 3 : ℚ[X]) - 1 ∧ 2 ≤ delta (X ^ 3 : ℚ[X]) := by
  simp [delta]

end Sanity

section N1

local instance instDiffZMod3 : Differential (ZMod 3) := ⟨0⟩

local notation "ψ" => algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))
local notation "Δ3" => monomialDerivation (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) 1)

/-- `RdeSolvable` without `CharZero` (same body, since S25's definitions carry the section's
`CharZero`). -/
def RdeSolvable3 (f g : RatFunc (ZMod 3)) : Prop := ∃ y, Δ3 y + f * y = g

lemma N1_D_X3 : Δ3 (ψ (X ^ 3)) = 0 := by
  rw [monomialDerivation_algebraMap_eq_implicitDeriv, Derivation.leibniz_pow,
    Differential.implicitDeriv_X]
  have : ((3 : ℕ) : (ZMod 3)[X]) = 0 := by
    rw [← map_natCast C 3, show ((3 : ℕ) : ZMod 3) = 0 from rfl, map_zero]
  simp only [Nat.reduceSub, smul_eq_mul, mul_one, nsmul_eq_mul, this, zero_mul, map_zero]

theorem N1_solvable : RdeSolvable3 (ψ (X ^ 2)) (ψ X)⁻¹ := by
  refine ⟨(ψ (X ^ 3))⁻¹, ?_⟩
  rw [Derivation.leibniz_inv, N1_D_X3, smul_zero, zero_add]
  have hX : (ψ (X : (ZMod 3)[X])) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact X_ne_zero
  simp only [map_pow]
  field_simp

theorem not_charZero_zmod3 : ¬ CharZero (ZMod 3) := fun h =>
  absurd (h.cast_injective (show ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) from rfl)) (by norm_num)

/-- The stage statements no longer apply at `ZMod 3`: the instance is missing. -/
example : True := by
  fail_if_success have := @Risch.Rde.normalDenom_no (ZMod 3) _ inferInstance
  trivial

end N1

section SPDE
open scoped Risch

lemma R2_D (p : ℚ[X]) : Differential.implicitDeriv (1 : ℚ[X]) p = derivative p := by
  ext i
  simp [Differential.implicitDeriv]
  rfl

/-- **S1** (H-1): `a = b = c = 0`, `n = 0`. `g = 0` passes with the free quotient `qa = x`; the
problem is solvable (`q = 0`) but the computed next problem is not. Now excluded by `a ≠ 0`. -/
noncomputable def S1 : SpdeEv ℚ := ⟨⟨0, X, 0, 0, 0⟩, X, 0, 1⟩

theorem S1_check : S1.Check (0 : ℚ[X]) 0 0 := by
  refine ⟨⟨by simp [S1], by simp [S1], by simp [S1]⟩, by simp [S1], by simp [S1], Or.inl rfl⟩

theorem S1_ha : 0 < S1.g.qa.natDegree := by simp [S1]

theorem S1_lhs : PolyRdeSolvable (k := ℚ) 1 0 0 0 0 := ⟨0, Or.inl rfl, by simp⟩

theorem S1_rhs : ¬ PolyRdeSolvable (k := ℚ) 1 S1.g.qa (S1.g.qb + Differential.implicitDeriv 1 S1.g.qa)
    (S1.z - Differential.implicitDeriv 1 S1.r) (0 - S1.g.qa.natDegree) := by
  rintro ⟨q, hq, h⟩
  simp only [S1, R2_D, natDegree_X] at hq h
  rcases hq with rfl | hq
  · simp at h
  · omega

/-- **S2** (H-2): `x²·Dq + q = x² + x`, `n = 0`; `g = 1`, `r = x`, `z = 1`. There is no solution
of degree `≤ 0`, but `h = 0` solves the next problem: the bounded `⇔` is false. The bounded form
holds (`⇒` vacuously), and the recovery gives `q = x²·0 + x = x`, of degree 1 > 0. -/
noncomputable def S2 : SpdeEv ℚ := ⟨⟨1, X ^ 2, 1, 0, 1⟩, X ^ 2 + X, X, 1⟩

theorem S2_check : S2.Check (X ^ 2 : ℚ[X]) 1 (X ^ 2 + X) := by
  refine ⟨⟨by simp [S2], by simp [S2], by simp [S2]⟩, by simp [S2], by simp [S2], Or.inr ?_⟩
  simp [S2]

theorem S2_lhs : ¬ PolyRdeSolvable (k := ℚ) 1 (X ^ 2) 1 (X ^ 2 + X) 0 := by
  rintro ⟨q, hq, h⟩
  have hq0 : q.natDegree = 0 := by
    rcases hq with rfl | hq
    · simp
    · omega
  rw [eq_C_of_natDegree_eq_zero hq0, R2_D] at h
  have := congrArg (fun p => p.coeff 1) h
  simp at this

theorem S2_rhs : PolyRdeSolvable (k := ℚ) 1 S2.g.qa (S2.g.qb + Differential.implicitDeriv 1 S2.g.qa)
    (S2.z - Differential.implicitDeriv 1 S2.r) (0 - S2.g.qa.natDegree) :=
  ⟨0, Or.inl rfl, by simp [S2, R2_D]⟩

/-- The recovered solution: `q = x` solves `x²·Dq + q = x² + x` at bound 1. -/
theorem S2_recovered : PolyRdeSolvable (k := ℚ) 1 (X ^ 2) 1 (X ^ 2 + X) 1 :=
  ⟨X, Or.inr (by simp), by simp⟩

/-- So the old bounded `⇔` is refuted (kept as a statement-level control). -/
theorem S2_not_iff : ¬ (PolyRdeSolvable (k := ℚ) 1 (X ^ 2) 1 (X ^ 2 + X) 0 ↔
    PolyRdeSolvable (k := ℚ) 1 S2.g.qa (S2.g.qb + Differential.implicitDeriv 1 S2.g.qa)
      (S2.z - Differential.implicitDeriv 1 S2.r) (0 - S2.g.qa.natDegree)) :=
  fun h => S2_lhs (h.mpr S2_rhs)

end SPDE

/-! ## Chaining (lead, 2026-11-02) -/

section Chain

variable {k : Type*} [Field k] [CharZero k] [Differential k]

/-- **Two bounded stages compose**: SPDE then SPDE, for every pair of witnesses. "No" refutes the
first bounded problem, and a solution of the last problem recovers one of the first. -/
example (η : k[X]) (p : PolyProb k) (e₁ e₂ : SpdeEv k) :
    Outcome.SoundBounded (PolyProb.S η) (PolyProb.Sinf η) (PolyProb.S η) (PolyProb.Sinf η) p
      ((spdeStage η p e₁).bind fun p' => spdeStage η p' e₂) :=
  Outcome.SoundBounded.bind (spdeStage_sound η p e₁) fun p' => spdeStage_sound η p' e₂

/-- Three stages: the composition iterates. -/
example (η : k[X]) (p : PolyProb k) (e₁ e₂ e₃ : SpdeEv k) :
    Outcome.SoundBounded (PolyProb.S η) (PolyProb.Sinf η) (PolyProb.S η) (PolyProb.Sinf η) p
      (((spdeStage η p e₁).bind fun p' => spdeStage η p' e₂).bind fun p'' => spdeStage η p'' e₃) :=
  Outcome.SoundBounded.bind
    (Outcome.SoundBounded.bind (spdeStage_sound η p e₁) fun p' => spdeStage_sound η p' e₂)
    fun p'' => spdeStage_sound η p'' e₃

/-- **An exact stage then a bounded one**: an exact stage `o` (as weak normalization or the normal
denominator would give), followed by SPDE, is a bounded stage. -/
example {P : Type*} (η : k[X]) (S : P → Prop) (p : P) (o : Outcome (PolyProb k))
    (ho : Outcome.Sound S (PolyProb.Sinf η) p o) (e : SpdeEv k)
    (hbound : ∀ p' : PolyProb k, PolyProb.Sinf η p' → PolyProb.S η p') :
    Outcome.SoundBounded S S (PolyProb.S η) (PolyProb.Sinf η) p (o.bind fun p' => spdeStage η p' e) :=
  Outcome.Sound.bind (S' := PolyProb.S η) (S'inf := PolyProb.Sinf η)
    (by
      cases o with
      | next p' => exact ⟨fun h => hbound p' (ho.mp h), fun h => ho.mpr ⟨_, h⟩⟩
      | no => exact ho
      | reject => trivial)
    (fun p' h => hbound p' h) fun p' => spdeStage_sound η p' e

end Chain

end Risch.RdeLeanTest
