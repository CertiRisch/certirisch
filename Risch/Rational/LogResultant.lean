import Risch.Rational.Hermite
import Risch.Rational.RothsteinTrager

/-!
# The logarithmic part and its resultant, canonically

Hermite reduction writes `f = g′ + P + A/D` with `D` squarefree and
`deg A < deg D`. `g` and `P` are not unique (`x = (x²/2)′`), but `A/D` is
(`logPart_unique`): a difference of two such fractions has only simple poles,
while a polynomial plus a nonzero non-polynomial derivative has a pole of
order at least 2 (`exists_eq_algebraMap_of_deriv_mul`).

So `rationalLogPart f`, the `A/D` of any such decomposition, is a function of
`f`, and so is `logResultant f = res_x(D, A − z·D′)` taken at `A/D` in lowest
terms with `D` monic. The resultant depends on that normalization: scaling
`A` and `D` by `c` scales `R` by a power of `c`.
-/

namespace Risch

open Polynomial
open scoped Differential Risch

variable {K : Type*} [Field K] [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-! ## Derivatives have no simple poles -/

/-- If, for every irreducible `q`, `h′·S` is a polynomial for some `S ≠ 0` with
`q² ∤ S`, then `h` is a polynomial. A pole of `h` of order `m ≥ 1` at `q`
is a pole of `h′` of order `m + 1 ≥ 2` (characteristic 0). -/
lemma exists_eq_algebraMap_of_deriv_mul {h : RatFunc K}
    (hS : ∀ q : K[X], Irreducible q →
      ∃ S M : K[X], S ≠ 0 ∧ ¬ q ^ 2 ∣ S ∧ h′ * ι S = ι M) :
    ∃ p : K[X], h = ι p := by
  set a := h.num
  set b := h.denom
  have hb0 : b ≠ 0 := h.denom_ne_zero
  by_cases hu : IsUnit b
  · refine ⟨a, ?_⟩
    rw [← RatFunc.num_div_denom h, (RatFunc.monic_denom h).eq_one_of_isUnit hu, map_one, div_one]
  obtain ⟨q, hq, hqb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb0
  obtain ⟨k, c, hqc, hbc⟩ := WfDvdMonoid.max_power_factor hb0 hq
  obtain ⟨S, M, hS0, hqS, hSM⟩ := hS q hq
  have hqp := hq.prime
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
    refine Nat.exists_eq_add_one_of_ne_zero fun hk => hqc ?_
    have := hqb
    rwa [hbc, hk, pow_zero, one_mul] at this
  -- the polynomial identity `(a′b − ab′)·S = b²·M`
  have hpoly : (derivative a * b - a * derivative b) * S = b ^ 2 * M := by
    apply RatFunc.algebraMap_injective K
    have hh : h′ = (ι (derivative a) * ι b - ι a * ι (derivative b)) / ι b ^ 2 := by
      conv_lhs => rw [← RatFunc.num_div_denom h]
      exact ratDeriv_div a hb0
    rw [hh] at hSM
    have hbι := RatFunc.algebraMap_ne_zero hb0
    simp only [map_mul, map_sub, map_pow]
    rw [← hSM]
    field_simp
  -- write `b = q^(n+1)·c` and cancel `q^n`
  set T := q * derivative a * c - C ((n + 1 : ℕ) : K) * a * derivative q * c - q * a * derivative c
  have hT : T * S = q ^ (n + 2) * c ^ 2 * M := by
    have hq0 : q ^ n ≠ 0 := pow_ne_zero _ hq.ne_zero
    apply mul_left_cancel₀ hq0
    rw [hbc] at hpoly
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel] at hpoly
    simp only [T]
    linear_combination hpoly
  -- `q ∤ T`: modulo `q`, `T ≡ −(n+1)·a·q′·c`
  have hqT : ¬ q ∣ T := by
    intro hdvd
    have h1 : q ∣ C ((n + 1 : ℕ) : K) * a * derivative q * c := by
      have he : C ((n + 1 : ℕ) : K) * a * derivative q * c =
          q * (derivative a * c - a * derivative c) - T := by simp only [T]; ring
      rw [he]; exact dvd_sub (dvd_mul_right _ _) hdvd
    rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact hq.not_isUnit (isUnit_of_dvd_unit h4 (isUnit_C.mpr
            (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))))
        · exact hq.not_isUnit ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' h4 hqb)
      · exact hq.not_isUnit (((separable_def q).mp hq.separable).isUnit_of_dvd' dvd_rfl h3)
    · exact hqc h2
  exact (hqS (hqp.pow_dvd_of_dvd_mul_left 2 hqT
    ⟨q ^ n * c ^ 2 * M, by rw [hT]; ring⟩)).elim

omit [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- A proper fraction that is a polynomial is `0`. -/
lemma div_eq_zero_of_eq_algebraMap {A D Q : K[X]} (hD : D ≠ 0) (hA : A.degree < D.degree)
    (h : ι A / ι D = ι Q) : ι A / ι D = 0 := by
  have hpoly : A = Q * D := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, ← h, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hD)]
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [h, map_zero]
  · refine absurd hA (not_lt.mpr ?_)
    rw [hpoly, degree_mul]
    exact le_add_of_nonneg_left (zero_le_degree_iff.mpr hQ)

/-- **Uniqueness of the logarithmic part.** If `g₁′ + P₁ + A₁/D₁ = g₂′ + P₂ + A₂/D₂`
with `Dᵢ` squarefree and `deg Aᵢ < deg Dᵢ`, then `A₁/D₁ = A₂/D₂`. -/
theorem logPart_unique {g₁ g₂ : RatFunc K} {P₁ P₂ A₁ A₂ D₁ D₂ : K[X]}
    (hD₁ : Squarefree D₁) (hD₂ : Squarefree D₂)
    (hA₁ : A₁.degree < D₁.degree) (hA₂ : A₂.degree < D₂.degree)
    (h : g₁′ + ι P₁ + ι A₁ / ι D₁ = g₂′ + ι P₂ + ι A₂ / ι D₂) :
    ι A₁ / ι D₁ = ι A₂ / ι D₂ := by
  have hD₁0 := hD₁.ne_zero
  have hD₂0 := hD₂.ne_zero
  have hι₁ := RatFunc.algebraMap_ne_zero hD₁0
  have hι₂ := RatFunc.algebraMap_ne_zero hD₂0
  -- `(g₁ − g₂)′ = (P₂ − P₁) + A₂/D₂ − A₁/D₁`
  have hd : (g₁ - g₂)′ = ι (P₂ - P₁) + ι A₂ / ι D₂ - ι A₁ / ι D₁ := by
    rw [map_sub, map_sub]; linear_combination h
  obtain ⟨p, hp⟩ := exists_eq_algebraMap_of_deriv_mul (h := g₁ - g₂) fun q hq => by
    have hqp := hq.prime
    by_cases hboth : q ∣ D₁ ∧ q ∣ D₂
    · obtain ⟨⟨F, rfl⟩, ⟨E, rfl⟩⟩ := hboth
      have hF : F ≠ 0 := right_ne_zero_of_mul hD₁0
      have hE : E ≠ 0 := right_ne_zero_of_mul hD₂0
      refine ⟨q * F * E, (P₂ - P₁) * (q * F * E) + A₂ * F - A₁ * E,
        mul_ne_zero hD₁0 hE, fun hdvd => ?_, ?_⟩
      · have h2 : q * q ∣ q * (F * E) := by rw [← pow_two, ← mul_assoc]; exact hdvd
        rcases hqp.dvd_or_dvd ((mul_dvd_mul_iff_left hq.ne_zero).mp h2) with h3 | h3
        · exact hq.not_isUnit (hD₁ q (mul_dvd_mul_left q h3))
        · exact hq.not_isUnit (hD₂ q (mul_dvd_mul_left q h3))
      · rw [hd]
        have hq0 := RatFunc.algebraMap_ne_zero hq.ne_zero
        have hF0 := RatFunc.algebraMap_ne_zero hF
        have hE0 := RatFunc.algebraMap_ne_zero hE
        simp only [map_mul, map_sub, map_add]
        field_simp
    · refine ⟨D₁ * D₂, (P₂ - P₁) * (D₁ * D₂) + A₂ * D₁ - A₁ * D₂,
        mul_ne_zero hD₁0 hD₂0, fun hdvd => ?_, ?_⟩
      · have hsq : ∀ D : K[X], Squarefree D → ¬ q ^ 2 ∣ D := fun D hD h2 =>
          hq.not_isUnit (hD q (by rwa [← pow_two]))
        rcases not_and_or.mp hboth with h1 | h1
        · exact hsq D₂ hD₂ (hqp.pow_dvd_of_dvd_mul_left 2 h1 hdvd)
        · exact hsq D₁ hD₁ (hqp.pow_dvd_of_dvd_mul_right 2 h1 hdvd)
      · rw [hd]
        simp only [map_mul, map_sub, map_add]
        field_simp
  -- so `A₁/D₁ − A₂/D₂` is a proper fraction and a polynomial
  have hpd : (g₁ - g₂)′ = ι (derivative p) := by rw [hp]; exact ratDeriv_algebraMap p
  have hprop : ι (A₁ * D₂ - A₂ * D₁) / ι (D₁ * D₂) = ι (P₂ - P₁ - derivative p) := by
    rw [map_sub, map_sub, ← hpd, hd]
    simp only [map_mul, map_sub]
    field_simp
    ring
  have hdeg : (A₁ * D₂ - A₂ * D₁).degree < (D₁ * D₂).degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hD₂0) hA₁
    · rw [degree_mul, degree_mul, add_comm D₁.degree]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hD₁0) hA₂
  have h0 := div_eq_zero_of_eq_algebraMap (mul_ne_zero hD₁0 hD₂0) hdeg hprop
  simp only [map_mul, map_sub] at h0
  rw [div_eq_zero_iff, sub_eq_zero] at h0
  rcases h0 with h0 | h0
  · rw [div_eq_div_iff hι₁ hι₂]; exact h0
  · exact absurd h0 (mul_ne_zero hι₁ hι₂)

/-! ## The canonical logarithmic part and resultant -/

/-- `r` is a logarithmic part of `f`: `f = g′ + P + r` for some `g` and
polynomial `P`, with `r` proper and its denominator squarefree. Unique by
`isLogPart_unique`. -/
def IsLogPart (f r : RatFunc K) : Prop :=
  Squarefree r.denom ∧ r.num.degree < r.denom.degree ∧
    ∃ (g : RatFunc K) (P : K[X]), f = g′ + ι P + r

omit [CharZero K] in
/-- Any decomposition `f = g′ + P + A/D`, `D` squarefree, `deg A < deg D` (not
necessarily in lowest terms) gives a logarithmic part. -/
lemma isLogPart_of_eq {f g : RatFunc K} {P A D : K[X]} (hD : Squarefree D)
    (hA : A.degree < D.degree) (hf : f = g′ + ι P + ι A / ι D) :
    IsLogPart f (ι A / ι D) := by
  set r := ι A / ι D
  have hD0 := hD.ne_zero
  refine ⟨hD.squarefree_of_dvd (RatFunc.denom_div_dvd A D), ?_, g, P, hf⟩
  -- `num·D = A·denom`, so `deg num + deg D = deg A + deg denom`
  have hcross : r.num * D = A * r.denom := by
    apply RatFunc.algebraMap_injective K
    have h1 := RatFunc.num_div_denom r
    have hd := RatFunc.algebraMap_ne_zero r.denom_ne_zero
    have hD' := RatFunc.algebraMap_ne_zero hD0
    simp only [map_mul]
    rw [div_eq_iff hd] at h1
    rw [h1]; simp only [r]; field_simp
  have hdeg := congrArg degree hcross
  rw [degree_mul, degree_mul] at hdeg
  have hden := degree_ne_bot.mpr r.denom_ne_zero
  have hDb := degree_ne_bot.mpr hD0
  by_contra hle
  refine (lt_irrefl (A.degree + r.denom.degree)) ?_
  calc A.degree + r.denom.degree < D.degree + r.denom.degree :=
        WithBot.add_lt_add_right hden hA
    _ ≤ r.num.degree + D.degree := by
        rw [add_comm r.num.degree]; exact add_le_add_right (not_lt.mp hle) _
    _ = A.degree + r.denom.degree := hdeg

/-- Every `f` has a logarithmic part (Hermite reduction, `exists_hermite`). -/
theorem exists_isLogPart (f : RatFunc K) : ∃ r, IsLogPart f r := by
  obtain ⟨g, h, hf, hsq, -, -⟩ := exists_hermite f
  have hD0 : h.denom ≠ 0 := h.denom_ne_zero
  refine ⟨_, isLogPart_of_eq hsq (degree_mod_lt h.num hD0) (g := g) (P := h.num / h.denom) ?_⟩
  rw [hf, add_assoc]
  congr 1
  conv_lhs => rw [← RatFunc.num_div_denom h]
  have hDι := RatFunc.algebraMap_ne_zero hD0
  rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul]
  field_simp
  ring

/-- **Uniqueness of the logarithmic part**, in terms of `IsLogPart`. -/
theorem isLogPart_unique {f r₁ r₂ : RatFunc K} (h₁ : IsLogPart f r₁) (h₂ : IsLogPart f r₂) :
    r₁ = r₂ := by
  obtain ⟨hsq₁, hdeg₁, g₁, P₁, hf₁⟩ := h₁
  obtain ⟨hsq₂, hdeg₂, g₂, P₂, hf₂⟩ := h₂
  have e₁ := RatFunc.num_div_denom r₁
  have e₂ := RatFunc.num_div_denom r₂
  rw [← e₁, ← e₂]
  exact logPart_unique hsq₁ hsq₂ hdeg₁ hdeg₂ (by rw [e₁, e₂]; exact hf₁.symm.trans hf₂)

/-- **The logarithmic part of `f`**: the `A/D` of any decomposition
`f = g′ + P + A/D` with `D` squarefree and `deg A < deg D`
(`rationalLogPart_eq`). A choice, made canonical by `isLogPart_unique`. -/
noncomputable def rationalLogPart (f : RatFunc K) : RatFunc K :=
  Classical.choose (exists_isLogPart f)

lemma isLogPart_rationalLogPart (f : RatFunc K) : IsLogPart f (rationalLogPart f) :=
  Classical.choose_spec (exists_isLogPart f)

/-- `rationalLogPart` computed from any decomposition. -/
theorem rationalLogPart_eq {f g : RatFunc K} {P A D : K[X]} (hD : Squarefree D)
    (hA : A.degree < D.degree) (hf : f = g′ + ι P + ι A / ι D) :
    rationalLogPart f = ι A / ι D :=
  isLogPart_unique (isLogPart_rationalLogPart f) (isLogPart_of_eq hD hA hf)

/-- **The Rothstein–Trager resultant of `f`**: `res_x(D, A − z·D′)` for the
logarithmic part `A/D` of `f` in lowest terms with `D` monic. -/
noncomputable def logResultant (f : RatFunc K) : K[X] :=
  rtResultantMath (rationalLogPart f).num (rationalLogPart f).denom

omit [CharZero K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `A/D` with `gcd(A, D) = 1` and `D` monic is in lowest terms. -/
lemma num_denom_div_of_isCoprime {A D : K[X]} (hcop : IsCoprime A D) (hmon : D.Monic) :
    (ι A / ι D).num = A ∧ (ι A / ι D).denom = D := by
  have hD0 := hmon.ne_zero
  have hden : (ι A / ι D).denom = D :=
    eq_of_monic_of_associated (RatFunc.monic_denom _) hmon
      (associated_of_dvd_dvd (RatFunc.denom_div_dvd _ _) (dvd_denom_div_of_isCoprime hD0 hcop))
  refine ⟨?_, hden⟩
  apply RatFunc.algebraMap_injective K
  have h1 := RatFunc.num_div_denom (ι A / ι D)
  rw [hden] at h1
  exact (div_left_inj' (RatFunc.algebraMap_ne_zero hD0)).mp h1

/-- `logResultant` computed from a decomposition in lowest terms with `D` monic. -/
theorem logResultant_eq {f g : RatFunc K} {P A D : K[X]} (hD : Squarefree D)
    (hA : A.degree < D.degree) (hcop : IsCoprime A D) (hmon : D.Monic)
    (hf : f = g′ + ι P + ι A / ι D) :
    logResultant f = rtResultantMath A D := by
  obtain ⟨hnum, hden⟩ := num_denom_div_of_isCoprime hcop hmon
  rw [logResultant, rationalLogPart_eq hD hA hf, hnum, hden]

end Risch
