import Risch.Rational.Derivation

/-!
# Hermite reduction: existence

`exists_hermite`: every `f ∈ K(x)`, `K` of characteristic 0, can be written
`f = g′ + h` with `h` having a squarefree denominator, and with the
denominators of `g` and `h` dividing that of `f` (ADR 0003 §1; Bronstein,
*Symbolic Integration I*, 2nd ed., §2.2, p.40).

The proof is Bronstein's quadratic variant (p.41): if `D = U·Vᵐ⁺¹` with
`m ≥ 1` and `gcd(U·V′, V) = 1`, solve `B·U·V′·(−m) + C·V = A`; then
`A/(U·Vᵐ⁺¹) = (B/Vᵐ)′ + (C − U·B′)/(U·Vᵐ)`. Instead of a squarefree
factorization, each step takes `V` to be an irreducible factor of
multiplicity at least 2 (irreducible polynomials are separable in
characteristic 0), and the induction is on the degree of the denominator.

The executable version, `hermiteReduce`, is task 6.
-/

namespace Risch

open Polynomial
open scoped Differential

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- The quotient rule for `d/dX` on `p / q`. -/
lemma ratDeriv_div (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    ratDeriv (ι p / ι q) = (ι (derivative p) * ι q - ι p * ι (derivative q)) / ι q ^ 2 := by
  rw [← RatFunc.mk_eq_div, ratDeriv_mk _ _ hq, ratDerivAux]

/-- If `p` and `q` are coprime, `q` divides the denominator of `p / q`. -/
lemma dvd_denom_div_of_isCoprime {p q : K[X]} (hq : q ≠ 0) (h : IsCoprime p q) :
    q ∣ (ι p / ι q).denom := by
  have key := RatFunc.num_div_denom (ι p / ι q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq), ← map_mul, ← map_mul] at key
  have key := RatFunc.algebraMap_injective K key
  exact h.symm.dvd_of_dvd_mul_left ⟨_, key.symm.trans (mul_comm _ _)⟩

variable [CharZero K]

/-- One reduction step (Bronstein p.41): if `gcd(U·V′, V) = 1`, then
`A/(U·Vⁿ⁺²) = (B/Vⁿ⁺¹)′ + E/(U·Vⁿ⁺¹)` for some `B`, `E`. -/
lemma hermite_step (A : K[X]) {U V : K[X]} (n : ℕ) (hU : U ≠ 0) (hV : V ≠ 0)
    (hUV : IsCoprime (U * derivative V) V) :
    ∃ B E : K[X], ι A / ι (U * V ^ (n + 2)) =
      ratDeriv (ι B / ι (V ^ (n + 1))) + ι E / ι (U * V ^ (n + 1)) := by
  obtain ⟨a, b, hab⟩ := hUV
  set B := C (-((n + 1 : ℕ) : K)⁻¹) * (a * A)
  -- `(n+1)·B·U·V′ = C·V − A` with `C = b·A`
  have hkey : C ((n + 1 : ℕ) : K) * B * U * derivative V = b * A * V - A := by
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have : C ((n + 1 : ℕ) : K) * C (-((n + 1 : ℕ) : K)⁻¹) = -1 := by
      rw [← C_mul, mul_neg, mul_inv_cancel₀ hn, C_neg, C_1]
    linear_combination (a * A * U * derivative V) * this - A * hab
  refine ⟨B, b * A - U * derivative B, ?_⟩
  have hkey' := congrArg ι hkey
  simp only [map_mul, map_sub, map_natCast] at hkey'
  have hU' := RatFunc.algebraMap_ne_zero hU
  have hV' := RatFunc.algebraMap_ne_zero hV
  rw [ratDeriv_div _ (pow_ne_zero _ hV), derivative_pow]
  simp only [map_mul, map_pow, map_sub, map_natCast, Nat.add_sub_cancel]
  field_simp
  linear_combination (ι V ^ 2 * ι V ^ (n * 2)) * hkey'

/-- The induction behind `exists_hermite`, for `A / D` with `D` fixed: `g` and
`h` are again fractions over `D`. -/
lemma exists_hermite_aux (D : K[X]) (hD : D ≠ 0) (A : K[X]) :
    ∃ g h : RatFunc K, ι A / ι D = ratDeriv g + h ∧ Squarefree h.denom ∧
      (∃ n, g = ι n / ι D) ∧ (∃ n, h = ι n / ι D) := by
  induction hN : D.natDegree using Nat.strong_induction_on generalizing D A with
  | _ N ih =>
  by_cases hsq : Squarefree D
  · exact ⟨0, ι A / ι D, by rw [ratDeriv_zero, zero_add],
      hsq.squarefree_of_dvd (RatFunc.denom_div_dvd A D), ⟨0, by simp⟩, ⟨A, rfl⟩⟩
  obtain ⟨p, hp, hpp⟩ : ∃ p, Irreducible p ∧ p * p ∣ D := by
    simpa [squarefree_iff_no_irreducibles hD] using hsq
  obtain ⟨k, U, hpU, rfl⟩ := WfDvdMonoid.max_power_factor hD hp
  have hp0 := hp.ne_zero
  have hU : U ≠ 0 := right_ne_zero_of_mul hD
  -- the multiplicity `k` of `p` is at least 2
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := by
    match k, hpp with
    | 0, h => exact absurd ((dvd_mul_right p p).trans (by simpa using h)) hpU
    | 1, h => exact absurd ((mul_dvd_mul_iff_left hp0).mp (by simpa using h)) hpU
    | n + 2, _ => exact ⟨n, rfl⟩
  have hcop : IsCoprime (U * derivative p) p :=
    ((hp.coprime_iff_not_dvd.mpr hpU).symm).mul_left
      ((separable_def p).mp hp.separable).symm
  obtain ⟨B, E, hBE⟩ := hermite_step A n hU hp0 hcop
  have hD₂ : U * p ^ (n + 1) ≠ 0 := mul_ne_zero hU (pow_ne_zero _ hp0)
  have hlt : (U * p ^ (n + 1)).natDegree < N := by
    rw [← hN, natDegree_mul hU (pow_ne_zero _ hp0), natDegree_mul (pow_ne_zero _ hp0) hU,
      natDegree_pow, natDegree_pow]
    have := hp.natDegree_pos
    nlinarith
  obtain ⟨g₂, h₂, hf₂, hsq₂, ⟨n₂, rfl⟩, ⟨m₂, rfl⟩⟩ := ih _ hlt _ hD₂ E rfl
  have hU' := RatFunc.algebraMap_ne_zero hU
  have hp' := RatFunc.algebraMap_ne_zero hp0
  refine ⟨ι B / ι (p ^ (n + 1)) + ι n₂ / ι (U * p ^ (n + 1)), ι m₂ / ι (U * p ^ (n + 1)),
    ?_, hsq₂, ⟨B * U * p + n₂ * p, ?_⟩, ⟨m₂ * p, ?_⟩⟩
  · rw [mul_comm, hBE, hf₂, ratDeriv_add]
    ring
  all_goals
    simp only [map_mul, map_pow, map_add]
    field_simp
    ring

section Instance

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open scoped Risch

omit [CharZero K] in
/-- The quotient rule for `′` on `p / q`. -/
lemma deriv_div_algebraMap (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    (ι p / ι q)′ = (ι (derivative p) * ι q - ι p * ι (derivative q)) / ι q ^ 2 :=
  ratDeriv_div p hq

/-- **Hermite reduction**, existence form (ADR 0003 §1; Bronstein §2.2, p.40):
`f = g′ + h` with `h` having a squarefree denominator, and the denominators of
`g` and `h` dividing that of `f`. Following Bronstein's original version, `h`
keeps the polynomial part. -/
theorem exists_hermite (f : RatFunc K) :
    ∃ g h : RatFunc K, f = g′ + h ∧ Squarefree h.denom ∧
      g.denom ∣ f.denom ∧ h.denom ∣ f.denom := by
  obtain ⟨g, h, hf, hsq, ⟨n, rfl⟩, ⟨m, rfl⟩⟩ := exists_hermite_aux f.denom f.denom_ne_zero f.num
  rw [RatFunc.num_div_denom] at hf
  exact ⟨_, _, hf, hsq, RatFunc.denom_div_dvd _ _, RatFunc.denom_div_dvd _ _⟩

end Instance

end Risch
