import Risch.DifferentialAlgebra.MonomialExt
import Risch.DifferentialAlgebra.Monomial
import Risch.Rational.LogDeriv

/-!
# Sanity tests for the predicates S3–S5 (ADR 0004, T4)

Positive and negative controls over `ℚ(x)` (`x′ = 1`), over `ℚ` (zero
derivation), and over `L₁ = ℚ(x)(t₁)`, `t₁′ = 1/x`. The positive S4 controls
(regularity of `t₁` and of the Gaussian) need T6 and are proved there; the
S5 control "`1/x²` is not one" needs T5's pole-order lemma and is proved
there.
-/

namespace Risch.Monomial.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

/-! ### Models over `ℚ(x)` -/

noncomputable def η₁ : F[X] := Polynomial.C (RatFunc.X⁻¹)
/-- `t₁ = log x`. -/
abbrev L₁ := MonomialExt F η₁

noncomputable def ηE : F[X] := Polynomial.C 1 * X
/-- `t = eˣ`. -/
abbrev Ex := MonomialExt F ηE

noncomputable def ηG : F[X] := Polynomial.C (-2 * RatFunc.X) * X
/-- `t = exp(−x²)`. -/
abbrev G := MonomialExt F ηG

noncomputable def ηS : F[X] := X ^ 2
/-- `t′ = t²`. -/
abbrev Sq := MonomialExt F ηS

lemma logDeriv_X : Differential.logDeriv (RatFunc.X : F) = RatFunc.X⁻¹ := by
  rw [Differential.logDeriv, deriv_X, one_div]

lemma X_inv_ne_zero : (RatFunc.X⁻¹ : F) ≠ 0 := inv_ne_zero RatFunc.X_ne_zero

/-! ### S3 positive -/

example : IsLogarithmic F (MonomialExt.t : L₁) :=
  ⟨RatFunc.X, RatFunc.X_ne_zero, by rw [MonomialExt.deriv_t_of_eq_C (η := η₁) rfl, logDeriv_X]⟩

example : IsExponential F (MonomialExt.t : Ex) := by
  refine ⟨(MonomialExt.transcendental_t _).ne_zero, RatFunc.X, ?_⟩
  rw [Differential.logDeriv, MonomialExt.deriv_t_of_eq_C_mul_X (η := ηE) rfl, map_one, one_mul,
    div_self (MonomialExt.transcendental_t _).ne_zero, deriv_X, map_one]

example : IsExponential F (MonomialExt.t : G) := by
  refine ⟨(MonomialExt.transcendental_t _).ne_zero, -RatFunc.X ^ 2, ?_⟩
  rw [Differential.logDeriv, MonomialExt.deriv_t_of_eq_C_mul_X (η := ηG) rfl,
    mul_div_assoc, div_self (MonomialExt.transcendental_t _).ne_zero, mul_one]
  congr 1
  rw [Derivation.map_neg, Derivation.leibniz_pow, deriv_X]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

example : IsMonomial F (MonomialExt.t : Sq) :=
  ⟨MonomialExt.transcendental_t _, ηS, MonomialExt.deriv_t _⟩

/-! ### S3 negative -/

/-- The Gaussian `t` is not a logarithm. -/
example : ¬ IsLogarithmic F (MonomialExt.t : G) := by
  rintro ⟨b, -, h⟩
  rw [MonomialExt.deriv_t_of_eq_C_mul_X (η := ηG) rfl] at h
  apply not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := F) ηG)
  refine ⟨Differential.logDeriv b / (-2 * RatFunc.X), ?_⟩
  have h2 : (-2 * RatFunc.X : F) ≠ 0 := mul_ne_zero (by norm_num) RatFunc.X_ne_zero
  rw [map_div₀, ← h, mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).mpr h2)]

/-- `t₁ = log x` is not an exponential. -/
example : ¬ IsExponential F (MonomialExt.t : L₁) := by
  rintro ⟨ht, b, h⟩
  rw [Differential.logDeriv, MonomialExt.deriv_t_of_eq_C (η := η₁) rfl] at h
  by_cases hb : b′ = 0
  · rw [hb, map_zero, div_eq_zero_iff, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
      at h
    exact h.elim X_inv_ne_zero ht
  · apply not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := F) η₁)
    refine ⟨RatFunc.X⁻¹ / b′, ?_⟩
    rw [map_div₀, ← h, div_div_cancel₀ ((_root_.map_ne_zero _).mpr X_inv_ne_zero)]

/-- `t′ = t²` is a monomial but neither a logarithm ... -/
example : ¬ IsLogarithmic F (MonomialExt.t : Sq) := by
  rintro ⟨b, -, h⟩
  rw [MonomialExt.deriv_t_of_eq (η := ηS) (p := X ^ 2) rfl, aeval_X_pow] at h
  exact (MonomialExt.transcendental_t (K := F) ηS)
    (IsAlgebraic.of_pow two_pos (h ▸ isAlgebraic_algebraMap _))

/-- ... nor an exponential. -/
example : ¬ IsExponential F (MonomialExt.t : Sq) := by
  rintro ⟨ht, b, h⟩
  rw [Differential.logDeriv, MonomialExt.deriv_t_of_eq (η := ηS) (p := X ^ 2) rfl, aeval_X_pow, pow_two,
    mul_div_assoc, div_self ht, mul_one] at h
  exact not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := F) ηS) ⟨_, h.symm⟩

/-! ### Over `ℚ`, `t′ = 1` -/

noncomputable def η1 : ℚ[X] := Polynomial.C 1
abbrev Q1 := MonomialExt ℚ η1

lemma Q1_deriv_t : (MonomialExt.t : Q1)′ = 1 := by
  rw [MonomialExt.deriv_t_of_eq_C (η := η1) rfl, map_one]

example : IsMonomial ℚ (MonomialExt.t : Q1) :=
  ⟨MonomialExt.transcendental_t _, η1, MonomialExt.deriv_t _⟩

example : ¬ IsLogarithmic ℚ (MonomialExt.t : Q1) := by
  rintro ⟨b, -, h⟩
  rw [Q1_deriv_t, Differential.logDeriv, rat_deriv_eq_zero, zero_div, map_zero] at h
  exact one_ne_zero h

example : ¬ IsExponential ℚ (MonomialExt.t : Q1) := by
  rintro ⟨ht, b, h⟩
  rw [Differential.logDeriv, Q1_deriv_t, rat_deriv_eq_zero, map_zero, one_div] at h
  exact inv_ne_zero ht h

/-- With `t′ = 1`, `t²` is transcendental but not a monomial:
`(t²)′ = 2t` is not a polynomial in `t²`. -/
example : Transcendental ℚ ((MonomialExt.t : Q1) ^ 2) ∧
    ¬ IsMonomial ℚ ((MonomialExt.t : Q1) ^ 2) := by
  have htr := MonomialExt.transcendental_t (K := ℚ) η1
  refine ⟨htr.pow two_pos, fun ⟨_, η', h⟩ => ?_⟩
  rw [Derivation.leibniz_pow, Q1_deriv_t, ← expand_aeval] at h
  have h2 : aeval (MonomialExt.t : Q1) (Polynomial.C (2 : ℚ) * X) =
      aeval (MonomialExt.t : Q1) (expand ℚ 2 η') := by
    rw [← h]
    simp only [map_mul, aeval_C, aeval_X, nsmul_eq_mul, smul_eq_mul, mul_one]
    norm_num
  have h3 := congrArg (fun p => p.coeff 1) (transcendental_iff_injective.mp htr h2)
  simp only [coeff_C_mul, coeff_X_one, mul_one, coeff_expand two_pos] at h3
  norm_num at h3

/-! ### S4 negative: transcendental and elementary, but not regular, over `L₁` -/

noncomputable def x₁ : L₁ := algebraMap F L₁ RatFunc.X
noncomputable def t₁ : L₁ := MonomialExt.t

lemma t₁_deriv : t₁′ = algebraMap F L₁ RatFunc.X⁻¹ :=
  MonomialExt.deriv_t_of_eq_C (η := η₁) rfl

/-- `t′ = 1/x` over `L₁`: another `log x`. -/
noncomputable def ηL : L₁[X] := Polynomial.C (algebraMap F L₁ RatFunc.X⁻¹)
abbrev ML := MonomialExt L₁ ηL

example : IsLogarithmic L₁ (MonomialExt.t : ML) := by
  refine ⟨x₁, (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero, ?_⟩
  rw [MonomialExt.deriv_t_of_eq_C (η := ηL) rfl, x₁, Differential.logDeriv, deriv_algebraMap,
    ← map_div₀, ← Differential.logDeriv, logDeriv_X]

/-- `t − t₁` is a new constant. -/
example : ¬ NoNewConstants L₁ (MonomialExt.t : ML) := by
  intro h
  have hy := h (MonomialExt.t - algebraMap L₁ ML t₁)
    (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
    (by rw [Derivation.map_sub, MonomialExt.deriv_t_of_eq_C (η := ηL) rfl, deriv_algebraMap,
      t₁_deriv, sub_self])
  obtain ⟨c, hc⟩ := hy
  apply not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := L₁) ηL)
  exact ⟨c + t₁, by rw [map_add, hc, sub_add_cancel]⟩

/-- `t′ = t/(2x)` over `L₁`: `t = √x`, an exponential of `t₁/2`. -/
noncomputable def ηN : L₁[X] := Polynomial.C (algebraMap F L₁ (2 * RatFunc.X)⁻¹) * X
abbrev MN := MonomialExt L₁ ηN

lemma MN_deriv_t : (MonomialExt.t : MN)′ =
    algebraMap L₁ MN (algebraMap F L₁ (2 * RatFunc.X)⁻¹) * MonomialExt.t :=
  MonomialExt.deriv_t_of_eq_C_mul_X (η := ηN) rfl

lemma half_deriv : (algebraMap F L₁ 2⁻¹)′ = 0 := by
  rw [deriv_algebraMap, show (2⁻¹ : F) = RatFunc.C (2⁻¹ : ℚ) by simp, deriv_C, map_zero]

example : IsExponential L₁ (MonomialExt.t : MN) := by
  have ht := (MonomialExt.transcendental_t (K := L₁) ηN).ne_zero
  refine ⟨ht, t₁ * algebraMap F L₁ 2⁻¹, ?_⟩
  rw [Differential.logDeriv, MN_deriv_t, mul_div_assoc, div_self ht, mul_one,
    Derivation.leibniz, half_deriv, t₁_deriv, smul_zero, zero_add, smul_eq_mul, ← map_mul,
    mul_inv]

/-- `t²/x` is a new constant. -/
example : ¬ NoNewConstants L₁ (MonomialExt.t : MN) := by
  intro h
  have htr := MonomialExt.transcendental_t (K := L₁) ηN
  obtain ⟨x, hx⟩ : ∃ x : MN, x = algebraMap L₁ MN x₁ := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  have hx' : x′ = 1 := by
    rw [hx, deriv_algebraMap, x₁, deriv_algebraMap, deriv_X, map_one, map_one]
  have h2x : algebraMap L₁ MN (algebraMap F L₁ (2 * RatFunc.X)⁻¹) = (2 * x)⁻¹ := by
    rw [hx, x₁, map_inv₀, map_inv₀, map_mul, map_mul, map_ofNat, map_ofNat]
  have hy := h (MonomialExt.t ^ 2 / x)
    (div_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
      (by rw [hx]; exact IntermediateField.algebraMap_mem _ _))
    (by
      rw [Derivation.leibniz_div, Derivation.leibniz_pow, MN_deriv_t, h2x, hx']
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one, mul_one,
        Nat.add_one_sub_one]
      rw [mul_inv, show x * (2 * (MonomialExt.t * (2⁻¹ * x⁻¹ * MonomialExt.t))) =
        MonomialExt.t ^ 2 * (x * x⁻¹) by ring, mul_inv_cancel₀ hx0, mul_one, sub_self,
        mul_zero])
  obtain ⟨c, hc⟩ := hy
  apply htr
  apply IsAlgebraic.of_pow two_pos
  have : (MonomialExt.t : MN) ^ 2 = algebraMap L₁ MN (c * x₁) := by
    rw [map_mul, hc, ← hx, div_mul_cancel₀ _ hx0]
  rw [this]
  exact isAlgebraic_algebraMap _

/-- `η = 0`: `t` is a new constant. -/
example : ¬ IsRegular F (MonomialExt.t : MonomialExt F 0) := by
  rintro ⟨htr, h⟩
  exact not_mem_range_of_transcendental htr
    (h _ (IntermediateField.mem_adjoin_simple_self _ _)
      (by rw [MonomialExt.deriv_t_of_eq_C (a := 0) (by simp), map_zero]))

/-! ### S5 -/

example : IsLogDerivRadical (2 / RatFunc.X : F) := by
  refine ⟨1, RatFunc.X ^ 2, one_ne_zero, pow_ne_zero _ RatFunc.X_ne_zero, ?_⟩
  rw [Differential.logDeriv, Derivation.leibniz_pow, deriv_X]
  field_simp [RatFunc.X_ne_zero]
  simp

example : IsLogDerivRadical (1 / (2 * RatFunc.X) : F) := by
  refine ⟨2, RatFunc.X, two_ne_zero, RatFunc.X_ne_zero, ?_⟩
  rw [logDeriv_X]
  field_simp [RatFunc.X_ne_zero]
  simp

example : IsLogDerivRadical (0 : F) :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by rw [Differential.logDeriv_one, mul_zero]⟩

/-- Negative control: `−2x` is not one (ADR 0004 D7). -/
example : ¬ IsLogDerivRadical (-2 * RatFunc.X : F) := by
  have h : (-2 * RatFunc.X : F) = algebraMap ℚ[X] F (Polynomial.C (-2) * X) := by
    rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp
  rw [h]
  exact not_isLogDerivRadical_algebraMap_polynomial
    (mul_ne_zero (by simp) X_ne_zero)

end Risch.Monomial.Test
