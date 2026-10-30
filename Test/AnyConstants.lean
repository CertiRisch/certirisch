import Risch
import Mathlib.NumberTheory.Real.Irrational

/-!
# T14 controls (ADR 0004): S8, S9, H7

* S8: S7 implies S8; over `ℚ(x)` the model `t′ = 0` is an elementary
  extension (a logarithm of `1`) with a new constant `t`, so S8's
  extensions may add constants; with H7 and H8, S7 ↔ S8 when the constants
  are algebraically closed.
* S9: holds for `C(x)` with `C = AlgebraicClosure ℚ`; fails for `ℚ(x)`
  (`X² − 2` has no root among the constants `ℚ`).
* H7 instantiated at `C(x)`, `C = AlgebraicClosure ℚ`, `f = 1/x` (an
  implication; no S8 witness is constructed).
-/

namespace Risch.AnyConstants.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

/-! ### S8 -/

example {K : Type} [Field K] [Differential K] {f : K} (h : HasElementaryIntegral K f) :
    HasElementaryIntegralAnyConstants K f :=
  h.anyConstants

noncomputable def η₀ : F[X] := 0
abbrev L₀ := MonomialExt F η₀
noncomputable def t₀ : L₀ := MonomialExt.t

lemma t₀_deriv : t₀′ = 0 := by
  rw [t₀, MonomialExt.deriv_t_of_eq_C (η := η₀) (a := 0) (by simp [η₀]), map_zero]

/-- `t₀` (a logarithm of `1`) is an elementary extension of `ℚ(x)`. -/
noncomputable def tower₀ : ElementaryTower F L₀ where
  n := 1
  gen := ![t₀]
  elementary i := by
    fin_cases i
    refine Or.inr (Or.inl ⟨1, one_ne_zero, ?_⟩)
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    rw [t₀_deriv, OneMemClass.coe_one, Differential.logDeriv_one]
  top := by
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty, t₀, MonomialExt.adjoin_t]

/-- ... with a new constant: S8's extensions may add constants. -/
example : ¬ Differential.ContainConstants F L₀ := by
  intro h
  exact not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := F) η₀)
    (h.mem_range_of_deriv_eq_zero t₀_deriv)

/-- S8 holds through `L₀`, an extension that adds a constant. -/
example : HasElementaryIntegralAnyConstants F 0 :=
  ⟨L₀, inferInstance, inferInstance, inferInstance, inferInstance, ⟨tower₀⟩, t₀, by
    rw [t₀_deriv, map_zero]⟩

/-- With H7 and H8, S7 ↔ S8 when the constants are algebraically closed. -/
example {K : Type} [Field K] [CharZero K] [Differential K] (hC : ConstantsAlgClosed K) (f : K) :
    HasElementaryIntegral K f ↔ HasElementaryIntegralAnyConstants K f :=
  hasElementaryIntegral_iff_anyConstants hC

/-! ### S9 -/

/-- The constants of `C(x)` (with `d/dx`, `C` constant) are `C`. -/
lemma mem_range_of_deriv_eq_zero {C : Type} [Field C] [CharZero C] [Differential C]
    [Fact (∀ c : C, c′ = 0)] {y : RatFunc C} (hy : y′ = 0) :
    y ∈ (algebraMap C (RatFunc C)).range :=
  modelNoNewConstants_of_primitive 1
    (fun v hv => one_ne_zero (hv.symm.trans ((Fact.out : ∀ c : C, c′ = 0) v))) y
    (by rw [← ratFunc_deriv_eq_monomialDerivation]; exact hy)

/-- `C ≃ Const(C(x))`. -/
noncomputable def constantsEquiv (C : Type) [Field C] [CharZero C] [Differential C]
    [Fact (∀ c : C, c′ = 0)] : C ≃+* Constants (RatFunc C) :=
  RingEquiv.ofBijective
    ((algebraMap C (RatFunc C)).codRestrict (Constants (RatFunc C)) fun c => by
      rw [mem_constants_iff, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
        ratFunc_deriv_eq_monomialDerivation,
        monomialDerivation_algebraMap_polynomial]
      simp [(Fact.out : ∀ c : C, c′ = 0)])
    ⟨fun a b h => (FaithfulSMul.algebraMap_injective C (RatFunc C)) (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨c, rfl⟩ := mem_range_of_deriv_eq_zero hy
        exact ⟨c, rfl⟩⟩

/-- S9 holds at `C(x)`, `C = AlgebraicClosure ℚ` (the H6c field). -/
example :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    ConstantsAlgClosed (RatFunc (AlgebraicClosure ℚ)) :=
  letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  IsAlgClosed.of_ringEquiv _ _ (constantsEquiv (AlgebraicClosure ℚ))

/-- Negative: S9 fails for `ℚ(x)`: `X² − 2` has no root among the constants. -/
example : ¬ ConstantsAlgClosed F := by
  intro h
  have : IsAlgClosed (Constants F) := h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 2 - C 2 : (Constants F)[X])
    (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨q, hq⟩ := (constantsEquiv ℚ).surjective r
  rw [← hq, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero,
    show (2 : Constants F) = constantsEquiv ℚ 2 by simp, ← map_pow] at hr
  have hq2 : (q : ℝ) ^ 2 = 2 := by exact_mod_cast (constantsEquiv ℚ).injective hr
  have hs : Real.sqrt 2 = |(q : ℝ)| := by rw [← hq2, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|q|, by push_cast; rw [hs]⟩

/-! ### H7 -/

/-- H7 instantiated at `C(x)`, `C = AlgebraicClosure ℚ` (S9 fails over `ℚ(x)`),
for `f = 1/x`: any S8 witness gives a Liouville form over `C(x)`. This only
checks that H7 applies with S9 discharged; no witness is constructed. -/
example :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    HasElementaryIntegralAnyConstants (RatFunc (AlgebraicClosure ℚ)) RatFunc.X⁻¹ →
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → RatFunc (AlgebraicClosure ℚ)) (_ : ∀ i, (c i)′ = 0)
      (u : ι → RatFunc (AlgebraicClosure ℚ)) (v : RatFunc (AlgebraicClosure ℚ)),
      RatFunc.X⁻¹ = ∑ i, c i * Differential.logDeriv (u i) + v′ :=
  letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  liouville_anyConstants (IsAlgClosed.of_ringEquiv _ _ (constantsEquiv (AlgebraicClosure ℚ)))

end Risch.AnyConstants.Test
