import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra
import Risch.Lint.DroppedHyp

/-!
# The kernel of reduction has no torsion (ADR 0020, U3)

For a Weierstrass curve `y² = x³ + a₂x² + a₄x + a₆` over `ℚ_p` (`p` odd) with `p`-integral
coefficients, the points with `‖x‖ > 1` (Silverman's `E₁(ℚ_p)`, AEC VII.2) together with `0` form a
subgroup with no element of finite order other than `0` (AEC VII.3.4, printed pp. 193–194; there
via the formal group's logarithm, here elementarily).

The proof uses the parameter `τ = −x/y` (Silverman's `z`, AEC IV.1) and only norms:

* on `E₁`, `‖x‖ = ‖τ‖⁻²` and `‖y‖ = ‖τ‖⁻³`;
* **(the error is cubic)** for `P₁, P₂ ∈ E₁`, `P₁ + P₂ ∈ E₁` and
  `‖τ(P₁ + P₂) − τ(P₁) − τ(P₂)‖ ≤ max(‖τ(P₁)‖, ‖τ(P₂)‖)³` (`add_E1`). The line through `P₁, P₂`
  in the coordinates `(τ, σ) = (−x/y, −1/y)` is `σ = ατ + β` with `‖α‖ ≤ ρ²`, `‖β‖ ≤ ρ³`
  (`lineData`), and the three `τ`'s on it are the roots of a cubic whose two leading coefficients
  are a unit and a multiple of `β` (`vieta_A_B`, from Mathlib's factorization
  `addPolynomial_slope` through `x ↦ x β / (1 − α x)`);
* **(no torsion)** if `Q ∈ E₁ \ {0}` has prime order `ℓ` then `‖ℓ‖·‖τ(Q)‖ ≤ ‖τ(Q)‖³`, while
  `‖ℓ‖ ≥ p⁻¹` and `‖τ(Q)‖² = ‖x‖⁻¹ ≤ p⁻²` (the valuation of `x` is even).

`p ≠ 2` is used once, in the tangent case (`‖2‖ = 1`).
-/

namespace Risch.Tor.Kernel

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## The algebraic identity behind Vieta in `τ` -/

/-- If `x₁, x₂, x₃` are the roots of `x³ + a₂x² + a₄x + a₆ − (ℓx + ν)²` with `ℓ = −να`, the cubic
in `τ` obtained on the line `σ = ατ + β` has leading coefficient `∏ (1 − α xᵢ)` and second
coefficient `−β Σ xᵢ ∏_{j ≠ i} (1 − α xⱼ)`. -/
theorem vieta_A_B {K : Type*} [CommRing K] {a₂ a₄ a₆ ℓ ν α β x₁ x₂ x₃ : K} (hℓ : ℓ = -(ν * α))
    (e1 : x₁ + x₂ + x₃ = ℓ ^ 2 - a₂) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a₄ - 2 * ℓ * ν)
    (e3 : x₁ * x₂ * x₃ = ν ^ 2 - a₆) :
    1 + a₂ * α + a₄ * α ^ 2 + a₆ * α ^ 3 = (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) ∧
    (a₂ + 2 * a₄ * α + 3 * a₆ * α ^ 2) * β =
      -(β * (x₁ * (1 - α * x₂) * (1 - α * x₃) + x₂ * (1 - α * x₁) * (1 - α * x₃) +
        x₃ * (1 - α * x₁) * (1 - α * x₂))) := by
  subst hℓ
  constructor
  · linear_combination α * e1 - α ^ 2 * e2 + α ^ 3 * e3
  · linear_combination β * e1 - 2 * α * β * e2 + 3 * α ^ 2 * β * e3

/-! ## Ultrametric bookkeeping -/

section Norms

variable {p : ℕ} [Fact p.Prime]

lemma nadd {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma nsub {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) : ‖a - b‖ ≤ B := by
  rw [sub_eq_add_neg]; exact nadd ha (by rwa [norm_neg])

/-- A dominant term fixes the norm of a sum. -/
lemma norm_add_dom {a b : ℚ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

lemma norm_one_sub {a : ℚ_[p]} (h : ‖a‖ < 1) : ‖1 - a‖ = 1 := by
  rw [sub_eq_add_neg, norm_add_dom (by rwa [norm_neg, norm_one]), norm_one]

lemma norm_two (hp : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr
    ((Nat.coprime_primes (Fact.out) Nat.prime_two).mpr hp)
  exact_mod_cast this

end Norms

/-! ## The curve near infinity -/

section Curve

variable {p : ℕ} [Fact p.Prime]

/-- The hypotheses of U3 on the curve: `a₁ = a₃ = 0`, the other coefficients `p`-integral. -/
def Integral (W : WeierstrassCurve ℚ_[p]) : Prop :=
  W.a₁ = 0 ∧ W.a₃ = 0 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1

variable {W : WeierstrassCurve ℚ_[p]}

lemma eqn {x y : ℚ_[p]} (hW : Integral W) (h : W.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff] at h
  obtain ⟨h1, h3, -⟩ := hW
  rw [h1, h3] at h
  linear_combination h

/-- `‖a₂x² + a₄x + a₆‖ ≤ ‖x‖²` for `‖x‖ ≥ 1`. -/
lemma norm_rest_le (hW : Integral W) {x : ℚ_[p]} (hx : 1 ≤ ‖x‖) :
    ‖W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ ‖x‖ ^ 2 := by
  obtain ⟨-, -, h2, h4, h6⟩ := hW
  have hx2 : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
  refine nadd (nadd ?_ ?_) ?_
  · rw [norm_mul, norm_pow]; nlinarith [norm_nonneg W.a₂, sq_nonneg ‖x‖]
  · rw [norm_mul]; nlinarith [norm_nonneg W.a₄, norm_nonneg x]
  · nlinarith

lemma norm_y_sq (hW : Integral W) {x y : ℚ_[p]} (h : W.toAffine.Equation x y) (hx : 1 < ‖x‖) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
  have e := eqn hW h
  have hr := norm_rest_le hW hx.le
  have : ‖x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)‖ = ‖x‖ ^ 3 := by
    have h23 : ‖x‖ ^ 2 < ‖x‖ ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
    rw [norm_add_dom, norm_pow]
    rw [norm_pow]; linarith
  rw [← norm_pow, e, ← this]; ring_nf

/-- A point with `‖y‖ > 1` has `‖x‖ > 1`. -/
lemma one_lt_norm_x (hW : Integral W) {x y : ℚ_[p]} (h : W.toAffine.Equation x y)
    (hy : 1 < ‖y‖) : 1 < ‖x‖ := by
  by_contra hx
  replace hx := not_lt.mp hx
  have e := eqn hW h
  obtain ⟨-, -, h2, h4, h6⟩ := hW
  have : ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ 1 := by
    have hx0 := norm_nonneg x
    refine nadd (nadd (nadd ?_ ?_) ?_) h6
    · rw [norm_pow]; exact pow_le_one₀ hx0 hx
    · rw [norm_mul, norm_pow]
      have := pow_le_one₀ hx0 hx (n := 2)
      nlinarith [norm_nonneg W.a₂, pow_nonneg hx0 2]
    · rw [norm_mul]; nlinarith [norm_nonneg W.a₄]
  rw [← e, norm_pow] at this
  nlinarith

/-- The parameter `τ = −x/y` and the norms on `E₁`: `‖x‖ ‖τ‖² = 1`, `‖y‖ ‖τ‖³ = 1`. -/
lemma norms_tau (hW : Integral W) {x y : ℚ_[p]} (h : W.toAffine.Equation x y) (hx : 1 < ‖x‖) :
    y ≠ 0 ∧ 0 < ‖-x / y‖ ∧ ‖-x / y‖ < 1 ∧ ‖x‖ * ‖-x / y‖ ^ 2 = 1 ∧ ‖y‖ * ‖-x / y‖ ^ 3 = 1 := by
  have hy2 := norm_y_sq hW h hx
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by
    rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy2; nlinarith [pow_pos hx0 3]
  have hy : y ≠ 0 := norm_pos_iff.mp hy0
  have hn : ‖-x / y‖ = ‖x‖ / ‖y‖ := by rw [norm_div, norm_neg]
  have h2 : ‖x‖ * ‖-x / y‖ ^ 2 = 1 := by
    rw [hn, div_pow, hy2]; field_simp
  have h3 : ‖y‖ * ‖-x / y‖ ^ 3 = 1 := by
    rw [hn, div_pow, show ‖y‖ ^ 3 = ‖y‖ * ‖y‖ ^ 2 by ring, hy2]; field_simp
  refine ⟨hy, by rw [hn]; positivity, ?_, h2, h3⟩
  by_contra hc
  replace hc := not_lt.mp hc
  nlinarith [pow_le_pow_left₀ zero_le_one hc 2]

/-- `(τ, σ) = (−x/y, −1/y)` satisfies `σ = τ³ + a₂τ²σ + a₄τσ² + a₆σ³`. -/
lemma ts_eqn (hW : Integral W) {x y : ℚ_[p]} (h : W.toAffine.Equation x y) (hy : y ≠ 0) :
    -1 / y = (-x / y) ^ 3 + W.a₂ * (-x / y) ^ 2 * (-1 / y) + W.a₄ * (-x / y) * (-1 / y) ^ 2 +
      W.a₆ * (-1 / y) ^ 3 := by
  have e := eqn hW h
  field_simp
  linear_combination (-1 : ℚ_[p]) * e

end Curve

/-! ## The line through two points of `E₁`, in the coordinates `(τ, σ)` -/

section Line

variable {p : ℕ} [Fact p.Prime]

lemma bnd {a b : ℚ_[p]} {A B C : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hA : 0 ≤ A) (h : A * B ≤ C) :
    ‖a * b‖ ≤ C := by
  rw [norm_mul]; exact (mul_le_mul ha hb (norm_nonneg b) hA).trans h

lemma bpow {a : ℚ_[p]} {A : ℝ} (ha : ‖a‖ ≤ A) (n : ℕ) : ‖a ^ n‖ ≤ A ^ n := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg a) ha n

lemma norm_two_le : ‖(2 : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := p) 2

lemma norm_three_le : ‖(3 : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := p) 3

variable {W : WeierstrassCurve ℚ_[p]}

/-- **The chord's slope, with a unit denominator.** Two points `(tᵢ, sᵢ)` of the curve
`s = t³ + a₂t²s + a₄ts² + a₆s³` with `‖tᵢ‖ ≤ ρ`, `‖sᵢ‖ ≤ ρ³` (`ρ < 1`) satisfy
`(s₂ − s₁) D = (t₂ − t₁) N` with `‖D‖ = 1` and `‖N‖ ≤ ρ²`. -/
lemma slope_ts (hW : Integral W) {t₁ t₂ s₁ s₂ : ℚ_[p]} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ht₁ : ‖t₁‖ ≤ ρ) (ht₂ : ‖t₂‖ ≤ ρ) (hs₁ : ‖s₁‖ ≤ ρ ^ 3) (hs₂ : ‖s₂‖ ≤ ρ ^ 3)
    (h₁ : s₁ = t₁ ^ 3 + W.a₂ * t₁ ^ 2 * s₁ + W.a₄ * t₁ * s₁ ^ 2 + W.a₆ * s₁ ^ 3)
    (h₂ : s₂ = t₂ ^ 3 + W.a₂ * t₂ ^ 2 * s₂ + W.a₄ * t₂ * s₂ ^ 2 + W.a₆ * s₂ ^ 3) :
    ∃ D N : ℚ_[p], ‖D‖ = 1 ∧ ‖N‖ ≤ ρ ^ 2 ∧ (s₂ - s₁) * D = (t₂ - t₁) * N := by
  obtain ⟨-, -, h2, h4, h6⟩ := hW
  have r1 : ρ ≤ 1 := hρ1.le
  have rle : ∀ {m n : ℕ}, m ≤ n → ρ ^ n ≤ ρ ^ m := fun h => pow_le_pow_of_le_one hρ0 r1 h
  have hs : ∀ {s : ℚ_[p]}, ‖s‖ ≤ ρ ^ 3 → ‖s‖ ≤ ρ := fun h => h.trans (by simpa using rle (m := 1) (n := 3) (by norm_num))
  refine ⟨1 - (W.a₂ * t₁ ^ 2 + W.a₄ * t₁ * (s₁ + s₂) + W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)),
    t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + W.a₂ * (t₁ + t₂) * s₂ + W.a₄ * s₂ ^ 2, ?_, ?_, ?_⟩
  · apply norm_one_sub
    refine lt_of_le_of_lt (nadd (nadd ?_ ?_) ?_) (show ρ ^ 2 < 1 from pow_lt_one₀ hρ0 hρ1 (by norm_num))
    · exact bnd h2 (bpow ht₁ 2) zero_le_one (by linarith)
    · refine bnd (bnd h4 ht₁ zero_le_one le_rfl) (nadd (hs hs₁) (hs hs₂)) (by linarith) ?_
      nlinarith
    · refine bnd h6 (nadd (nadd (bpow (hs hs₁) 2) (bnd (hs hs₁) (hs hs₂) hρ0 (by nlinarith)))
        (bpow (hs hs₂) 2)) zero_le_one (by nlinarith)
  · have hs2 : ‖s₂‖ ≤ ρ := hs hs₂
    refine nadd (nadd (nadd (nadd (by simpa [sq] using bpow ht₁ 2) (bnd ht₁ ht₂ hρ0 (by nlinarith)))
      (by simpa [sq] using bpow ht₂ 2)) ?_) ?_
    · refine bnd (bnd h2 (nadd ht₁ ht₂) zero_le_one le_rfl) hs2 (by linarith) (by nlinarith)
    · exact bnd h4 (bpow hs2 2) zero_le_one (by linarith)
  · linear_combination h₂ - h₁

/-- `‖σ‖ = ‖τ‖³` on `E₁`. -/
lemma norm_sigma (hW : Integral W) {x y : ℚ_[p]} (h : W.toAffine.Equation x y) (hx : 1 < ‖x‖) :
    ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
  obtain ⟨hy, -, -, -, h3⟩ := norms_tau hW h hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have : ‖-x / y‖ ^ 3 = 1 / ‖y‖ := by rw [eq_div_iff hy0.ne']; linarith
  rw [this, norm_div, norm_neg, norm_one]

/-- **The chord.** For `P₁ ≠ ±P₂` with `x₁ ≠ x₂` on `E₁`, with `‖τᵢ‖ ≤ ρ < 1`, the line
`y = ℓx + ν` through them (`ℓ` Mathlib's slope) is `σ = ατ + β` with `ℓ = −να`, `νβ = −1`,
`‖α‖ ≤ ρ²`, `‖β‖ ≤ ρ³`. -/
lemma line_chord (hW : Integral W) {x₁ y₁ x₂ y₂ : ℚ_[p]} (he₁ : W.toAffine.Equation x₁ y₁)
    (he₂ : W.toAffine.Equation x₂ y₂) (hx₁ : 1 < ‖x₁‖) (hx₂ : 1 < ‖x₂‖) (hne : x₁ ≠ x₂)
    {ρ : ℝ} (hρ1 : ρ < 1) (ht₁ : ‖-x₁ / y₁‖ ≤ ρ) (ht₂ : ‖-x₂ / y₂‖ ≤ ρ) :
    ∃ α β ν : ℚ_[p], (y₁ - y₂) / (x₁ - x₂) = -(ν * α) ∧ ν * β = -1 ∧
      y₁ = (y₁ - y₂) / (x₁ - x₂) * x₁ + ν ∧ y₂ = (y₁ - y₂) / (x₁ - x₂) * x₂ + ν ∧
      ‖α‖ ≤ ρ ^ 2 ∧ ‖β‖ ≤ ρ ^ 3 := by
  obtain ⟨hy₁, -, -, -, -⟩ := norms_tau hW he₁ hx₁
  obtain ⟨hy₂, -, -, -, -⟩ := norms_tau hW he₂ hx₂
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans ht₁
  have hs₁ : ‖-1 / y₁‖ ≤ ρ ^ 3 := by rw [norm_sigma hW he₁ hx₁]; exact pow_le_pow_left₀ (norm_nonneg _) ht₁ 3
  have hs₂ : ‖-1 / y₂‖ ≤ ρ ^ 3 := by rw [norm_sigma hW he₂ hx₂]; exact pow_le_pow_left₀ (norm_nonneg _) ht₂ 3
  obtain ⟨D, N, hD, hN, hDN⟩ := slope_ts hW hρ0 hρ1 ht₁ ht₂ hs₁ hs₂ (ts_eqn hW he₁ hy₁)
    (ts_eqn hW he₂ hy₂)
  have hD0 : D ≠ 0 := by intro h; rw [h, norm_zero] at hD; exact zero_ne_one hD
  set t₁ := -x₁ / y₁ with ht₁d
  set t₂ := -x₂ / y₂ with ht₂d
  set s₁ := -1 / y₁ with hs₁d
  set s₂ := -1 / y₂ with hs₂d
  set ℓ := (y₁ - y₂) / (x₁ - x₂) with hℓd
  have hx12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  -- the slope `α = N / D` and the intercept `β`
  set α := N / D
  set β := s₁ - α * t₁
  have k1' : s₁ = α * t₁ + β := by simp only [β]; ring
  have k2' : s₂ = α * t₂ + β := by
    have : s₂ - s₁ = α * (t₂ - t₁) := by
      simp only [α]; field_simp; linear_combination hDN
    linear_combination this + k1'
  set ν := y₁ - ℓ * x₁
  have hl₁ : y₁ = ℓ * x₁ + ν := by simp only [ν]; ring
  have hl₂ : y₂ = ℓ * x₂ + ν := by
    simp only [ν, ℓ]; field_simp; ring
  have k1 : -1 = ℓ * t₁ + ν * s₁ := by
    simp only [t₁, s₁]; field_simp; linear_combination -hl₁
  have k2 : -1 = ℓ * t₂ + ν * s₂ := by
    simp only [t₂, s₂]; field_simp; linear_combination -hl₂
  have ht12 : t₁ ≠ t₂ := by
    intro h
    have hs : s₁ = s₂ := by
      rw [h, sub_self, zero_mul] at hDN
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hDN).resolve_right hD0)).symm
    have hy : y₁ = y₂ := by
      simp only [s₁, s₂] at hs; rw [div_eq_div_iff hy₁ hy₂] at hs; linear_combination hs
    apply hne
    simp only [t₁, t₂] at h; rw [hy, div_left_inj' hy₂] at h; exact neg_inj.mp h
  have hℓ : ℓ = -(ν * α) := by
    have : (ℓ + ν * α) * (t₁ - t₂) = 0 := by
      linear_combination k2 - k1 - ν * k1' + ν * k2'
    linear_combination (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr ht12)
  have hνβ : ν * β = -1 := by linear_combination -k1 - ν * k1' - t₁ * hℓ
  have hα : ‖α‖ ≤ ρ ^ 2 := by simp only [α]; rw [norm_div, hD, div_one]; exact hN
  refine ⟨α, β, ν, hℓ, hνβ, hl₁, hl₂, hα, ?_⟩
  refine nsub hs₁ (bnd hα ht₁ (by positivity) (by ring_nf; rfl))

/-- **The tangent.** At `P ∈ E₁`, with `‖τ‖ ≤ ρ` and `p ≠ 2`, the tangent `y = ℓx + ν`
(`ℓ = (3x² + 2a₂x + a₄)/(2y)`) is `σ = ατ + β` with `ℓ = −να`, `νβ = −1`, `‖α‖ ≤ ρ²`,
`‖β‖ ≤ ρ³`. -/
lemma line_tangent (hp : p ≠ 2) (hW : Integral W) {x y : ℚ_[p]} (he : W.toAffine.Equation x y)
    (hx : 1 < ‖x‖) {ρ : ℝ} (ht : ‖-x / y‖ ≤ ρ) :
    ∃ α β ν : ℚ_[p], (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) = -(ν * α) ∧ ν * β = -1 ∧
      y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) * x + ν ∧
      ‖α‖ ≤ ρ ^ 2 ∧ ‖β‖ ≤ ρ ^ 3 := by
  obtain ⟨hy, hr0, hr1, H3, H1⟩ := norms_tau hW he hx
  have e := eqn hW he
  obtain ⟨-, -, h2, h4, h6⟩ := hW
  set r := ‖-x / y‖
  have h2y : (2 : ℚ_[p]) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  set ℓ := (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) with hℓd
  set ν := y - ℓ * x
  have hν : ν * (2 * y) = -x ^ 3 + (W.a₄ * x + 2 * W.a₆) := by
    simp only [ν, ℓ]; field_simp; linear_combination 2 * e
  have hx1 : ‖x‖ < ‖x‖ ^ 3 := by simpa using pow_lt_pow_right₀ hx (show 1 < 3 by norm_num)
  have hrest : ‖W.a₄ * x + 2 * W.a₆‖ ≤ ‖x‖ := by
    refine nadd ?_ ?_
    · rw [norm_mul]; nlinarith [norm_nonneg W.a₄, norm_nonneg x]
    · refine bnd norm_two_le h6 zero_le_one ?_; linarith
  have H2 : ‖ν‖ * ‖y‖ = ‖x‖ ^ 3 := by
    have := congrArg norm hν
    rw [norm_add_dom (by rw [norm_neg, norm_pow]; linarith), norm_neg, norm_pow, norm_mul,
      norm_mul, norm_two hp, one_mul] at this
    exact this
  have hνr : ‖ν‖ * r ^ 3 = 1 := by
    linear_combination (-‖ν‖ * r ^ 3) * H1 + r ^ 6 * H2 + ((‖x‖ * r ^ 2) ^ 2 + ‖x‖ * r ^ 2 + 1) * H3
  have hν0 : ν ≠ 0 := by intro h; rw [h, norm_zero, zero_mul] at hνr; exact zero_ne_one hνr
  have hℓy : ‖ℓ‖ * ‖y‖ ≤ ‖x‖ ^ 2 := by
    have : ‖ℓ‖ * ‖2 * y‖ = ‖3 * x ^ 2 + 2 * W.a₂ * x + W.a₄‖ := by
      rw [← norm_mul, hℓd, div_mul_cancel₀ _ h2y]
    rw [norm_mul, norm_two hp, one_mul] at this
    rw [this]
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    refine nadd (nadd ?_ ?_) ?_
    · refine bnd norm_three_le (bpow le_rfl 2) zero_le_one ?_; linarith
    · refine bnd (bnd norm_two_le h2 zero_le_one le_rfl) le_rfl (by norm_num) ?_; nlinarith
    · nlinarith
  have hℓr : ‖ℓ‖ * r ≤ 1 := by
    have e4 : ‖ℓ‖ * r = ‖ℓ‖ * ‖y‖ * r ^ 4 := by linear_combination (-‖ℓ‖ * r) * H1
    have e5 : ‖x‖ ^ 2 * r ^ 4 = 1 := by linear_combination (‖x‖ * r ^ 2 + 1) * H3
    rw [e4, ← e5]; exact mul_le_mul_of_nonneg_right hℓy (by positivity)
  have hrρ : r ≤ ρ := ht
  refine ⟨-ℓ / ν, -1 / ν, ν, by field_simp, by field_simp, by simp only [ν]; ring, ?_, ?_⟩
  · rw [norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr hν0)]
    have : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0.le hrρ 2
    calc ‖ℓ‖ = ‖ℓ‖ * (‖ν‖ * r ^ 3) := by rw [hνr, mul_one]
      _ = (‖ℓ‖ * r) * (r ^ 2 * ‖ν‖) := by ring
      _ ≤ 1 * (ρ ^ 2 * ‖ν‖) :=
        mul_le_mul hℓr (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (by positivity) zero_le_one
      _ = ρ ^ 2 * ‖ν‖ := one_mul _
  · rw [norm_div, norm_neg, norm_one, div_le_iff₀ (norm_pos_iff.mpr hν0)]
    have : r ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ hr0.le hrρ 3
    nlinarith [norm_nonneg ν]

/-- **The third point.** Given the line data of `line_chord`/`line_tangent` and Vieta in `x` for
the roots `x₁, x₂, x₃` of the line's cubic, the third point `(x₃, y₃)` with `y₃ = −(ℓx₃ + ν)` (the
sum, in Mathlib's convention) lies in `E₁`, and `τ₃ − τ₁ − τ₂ = B/A` has norm `≤ ρ³`. -/
lemma third (hW : Integral W) {x₁ y₁ x₂ y₂ x₃ y₃ ℓ ν α β : ℚ_[p]} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (he₃ : W.toAffine.Equation x₃ y₃) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (ht₁ : ‖-x₁ / y₁‖ ≤ ρ) (ht₂ : ‖-x₂ / y₂‖ ≤ ρ) (hℓ : ℓ = -(ν * α)) (hνβ : ν * β = -1)
    (hl₁ : y₁ = ℓ * x₁ + ν) (hl₂ : y₂ = ℓ * x₂ + ν) (hl₃ : y₃ = -(ℓ * x₃ + ν))
    (e1 : x₁ + x₂ + x₃ = ℓ ^ 2 - W.a₂) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = W.a₄ - 2 * ℓ * ν)
    (e3 : x₁ * x₂ * x₃ = ν ^ 2 - W.a₆) (hα : ‖α‖ ≤ ρ ^ 2) (hβ : ‖β‖ ≤ ρ ^ 3) :
    y₃ ≠ 0 ∧ 1 < ‖x₃‖ ∧ ‖-x₃ / y₃ - -x₁ / y₁ - -x₂ / y₂‖ ≤ ρ ^ 3 := by
  obtain ⟨hA, hB⟩ := vieta_A_B hℓ e1 e2 e3 (β := β)
  have hW' := hW
  obtain ⟨-, -, h2, h4, h6⟩ := hW'
  have r1 : ρ ≤ 1 := hρ1.le
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0 hρ1 (by norm_num)
  have hρ3 : ρ ^ 3 ≤ ρ := by simpa using pow_le_pow_of_le_one hρ0 r1 (show 1 ≤ 3 by norm_num)
  have hα1 : ‖α‖ ≤ 1 := hα.trans hρ2.le
  have hβ0 : β ≠ 0 := by rintro rfl; rw [mul_zero] at hνβ; exact zero_ne_one (neg_eq_zero.mp hνβ.symm).symm |>.elim
  have hν : ν = -β⁻¹ := by field_simp; linear_combination hνβ
  -- `yᵢ = ν uᵢ`
  have hu₁ : y₁ = ν * (1 - α * x₁) := by rw [hl₁, hℓ]; ring
  have hu₂ : y₂ = ν * (1 - α * x₂) := by rw [hl₂, hℓ]; ring
  have hu₃ : y₃ = -(ν * (1 - α * x₃)) := by rw [hl₃, hℓ]; ring
  have hu₁0 : 1 - α * x₁ ≠ 0 := fun h => hy₁ (by rw [hu₁, h, mul_zero])
  have hu₂0 : 1 - α * x₂ ≠ 0 := fun h => hy₂ (by rw [hu₂, h, mul_zero])
  -- the leading coefficient is a unit
  have hAn : ‖1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3‖ = 1 := by
    have : 1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3 =
        1 - (-(W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3)) := by ring
    rw [this]
    apply norm_one_sub
    rw [norm_neg]
    refine lt_of_le_of_lt (nadd (nadd ?_ ?_) ?_) (hα.trans_lt hρ2)
    · exact bnd h2 le_rfl zero_le_one (by linarith)
    · refine bnd h4 (bpow le_rfl 2) zero_le_one ?_
      nlinarith [norm_nonneg α]
    · refine bnd h6 (bpow le_rfl 3) zero_le_one ?_
      nlinarith [norm_nonneg α, pow_le_one₀ (norm_nonneg α) hα1 (n := 2)]
  have hA0 : 1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3 ≠ 0 := by
    intro h; rw [h, norm_zero] at hAn; exact zero_ne_one hAn
  have hu₃0 : 1 - α * x₃ ≠ 0 := by
    intro h; apply hA0; rw [hA, h, mul_zero]
  have hy₃ : y₃ ≠ 0 := by
    rw [hu₃, neg_ne_zero]; exact mul_ne_zero (by rw [hν]; exact neg_ne_zero.mpr (inv_ne_zero hβ0)) hu₃0
  -- `τ₃ − τ₁ − τ₂ = B / A`
  have key : -x₃ / y₃ - -x₁ / y₁ - -x₂ / y₂ =
      (W.a₂ + 2 * W.a₄ * α + 3 * W.a₆ * α ^ 2) * β / (1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3) := by
    have hs : x₁ / (1 - α * x₁) + x₂ / (1 - α * x₂) + x₃ / (1 - α * x₃) =
        (x₁ * (1 - α * x₂) * (1 - α * x₃) + x₂ * (1 - α * x₁) * (1 - α * x₃) +
          x₃ * (1 - α * x₁) * (1 - α * x₂)) / ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) := by
      rw [div_add_div _ _ hu₁0 hu₂0, div_add_div _ _ (mul_ne_zero hu₁0 hu₂0) hu₃0,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hu₁0 hu₂0) hu₃0)
          (mul_ne_zero (mul_ne_zero hu₁0 hu₂0) hu₃0)]
      ring
    have hτ : ∀ {x u : ℚ_[p]}, u ≠ 0 → -x / (-β⁻¹ * u) = β * (x / u) := by
      intro x u hu
      rw [neg_mul, div_neg, neg_div, neg_neg, div_mul_eq_div_div, div_inv_eq_mul]; ring
    have hτ' : ∀ {x u : ℚ_[p]}, u ≠ 0 → x / (-β⁻¹ * u) = -(β * (x / u)) := by
      intro x u hu; rw [← hτ hu, neg_div, neg_neg]
    rw [hA, hB, hu₁, hu₂, hu₃, hν, hτ hu₁0, hτ hu₂0, div_neg, neg_div, neg_neg, hτ' hu₃0]
    rw [neg_div, mul_div_assoc, ← hs]
    ring
  have hBn : ‖(W.a₂ + 2 * W.a₄ * α + 3 * W.a₆ * α ^ 2) * β‖ ≤ ρ ^ 3 := by
    refine bnd ?_ hβ zero_le_one (by linarith)
    refine nadd (nadd h2 ?_) ?_
    · refine bnd (bnd norm_two_le h4 zero_le_one (by norm_num)) hα1 zero_le_one (by norm_num)
    · refine bnd (bnd norm_three_le h6 zero_le_one (by norm_num)) (bpow hα1 2) zero_le_one
        (by norm_num)
  have hsum : ‖-x₃ / y₃ - -x₁ / y₁ - -x₂ / y₂‖ ≤ ρ ^ 3 := by
    rw [key, norm_div, hAn, div_one]; exact hBn
  refine ⟨hy₃, ?_, hsum⟩
  -- `‖x₃‖ > 1`, through `σ₃ = ατ₃ − β`
  have ht₃ : ‖-x₃ / y₃‖ ≤ ρ := by
    have : -x₃ / y₃ = (-x₃ / y₃ - -x₁ / y₁ - -x₂ / y₂) + -x₁ / y₁ + -x₂ / y₂ := by ring
    rw [this]; exact nadd (nadd (hsum.trans hρ3) ht₁) ht₂
  have hσ : -1 / y₃ = α * (-x₃ / y₃) - β := by
    rw [hu₃, hν]; field_simp; ring
  have hσn : ‖-1 / y₃‖ ≤ ρ ^ 3 := by
    rw [hσ]; refine nsub (bnd hα ht₃ (by positivity) (by ring_nf; rfl)) hβ
  have hy3n : 1 < ‖y₃‖ := by
    have hy0 : 0 < ‖y₃‖ := norm_pos_iff.mpr hy₃
    rw [norm_div, norm_neg, norm_one] at hσn
    have h1 : 1 / ‖y₃‖ < 1 := hσn.trans_lt (lt_of_le_of_lt hρ3 hρ1)
    rwa [div_lt_one hy0] at h1
  exact one_lt_norm_x hW he₃ hy3n

end Line

/-! ## The subgroup `E₁` and the parameter `τ` on Mathlib's points -/

section Points

open Classical

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ_[p]}

/-- `E₁ = {0} ∪ {(x, y) : ‖x‖ > 1}`. -/
def E1 : W.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => 1 < ‖x‖

/-- `τ(0) = 0`, `τ(x, y) = −x/y`. -/
noncomputable def tau : W.toAffine.Point → ℚ_[p]
  | .zero => 0
  | .some x y _ => -x / y

lemma E1_zero : E1 (0 : W.toAffine.Point) := by rw [Affine.Point.zero_def]; trivial

lemma tau_zero : tau (0 : W.toAffine.Point) = 0 := by rw [Affine.Point.zero_def]; rfl

lemma norm_tau_lt_one (hW : Integral W) {P : W.toAffine.Point} (hP : E1 P) : ‖tau P‖ < 1 := by
  cases P with
  | zero => simp [tau]
  | some x y h => exact (norms_tau hW h.1 hP).2.2.1

/-- **`E₁` is closed under addition, and `τ` is additive up to a cubic error.** -/
theorem add_E1 (hp : p ≠ 2) (hW : Integral W) {P Q : W.toAffine.Point} (hP : E1 P) (hQ : E1 Q) :
    E1 (P + Q) ∧ ‖tau (P + Q) - tau P - tau Q‖ ≤ max ‖tau P‖ ‖tau Q‖ ^ 3 := by
  classical
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, zero_add, tau_zero, sub_zero, sub_self, norm_zero]
    exact ⟨hQ, by positivity⟩
  | some x₁ y₁ h₁ =>
  cases Q with
  | zero =>
    rw [← Affine.Point.zero_def, add_zero, tau_zero, sub_self, sub_zero, norm_zero]
    exact ⟨hP, by positivity⟩
  | some x₂ y₂ h₂ =>
  have hW' := hW
  obtain ⟨ha1, ha3, -, -, -⟩ := hW'
  change 1 < ‖x₁‖ at hP
  change 1 < ‖x₂‖ at hQ
  change E1 _ ∧ ‖tau _ - -x₁ / y₁ - -x₂ / y₂‖ ≤ max ‖-x₁ / y₁‖ ‖-x₂ / y₂‖ ^ 3
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, tau_zero]
    refine ⟨E1_zero, ?_⟩
    have : (0 : ℚ_[p]) - -x₁ / y₁ - -x₂ / y₂ = 0 := by
      rw [hxy.1, hxy.2]; simp only [Affine.negY, ha1, ha3]; rw [zero_mul, sub_zero, sub_zero,
        neg_div, div_neg, neg_neg, neg_div, sub_neg_eq_add, zero_sub, neg_add_cancel]
    rw [this, norm_zero]; positivity
  rw [Affine.Point.add_some hxy]
  obtain ⟨hy₁, -, ht₁1, -, -⟩ := norms_tau hW h₁.1 hP
  obtain ⟨hy₂, -, ht₂1, -, -⟩ := norms_tau hW h₂.1 hQ
  set ρ := max ‖-x₁ / y₁‖ ‖-x₂ / y₂‖ with hρd
  have hρ1 : ρ < 1 := max_lt ht₁1 ht₂1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (le_max_left _ _)
  have ht₁ : ‖-x₁ / y₁‖ ≤ ρ := le_max_left _ _
  have ht₂ : ‖-x₂ / y₂‖ ≤ ρ := le_max_right _ _
  have he₃ := (Affine.nonsingular_add h₁ h₂ hxy).1
  -- Vieta in `x`, from Mathlib's factorization of the line's cubic
  have hv := W.toAffine.addPolynomial_slope h₁.1 h₂.1 hxy
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hv
  simp only [Cubic.mk.injEq] at hv
  obtain ⟨-, hb, hc, hd⟩ := hv
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂ with hℓd
  set x₃ := W.toAffine.addX x₁ x₂ ℓ with hx₃d
  change E1 (Affine.Point.some x₃ _ _) ∧ ‖-x₃ / W.toAffine.addY x₁ x₂ y₁ ℓ - _ - _‖ ≤ _
  change 1 < ‖x₃‖ ∧ _
  -- the line data
  obtain ⟨α, β, ν, hℓ, hνβ, hl₁, hl₂, hα, hβ⟩ : ∃ α β ν : ℚ_[p], ℓ = -(ν * α) ∧ ν * β = -1 ∧
      y₁ = ℓ * x₁ + ν ∧ y₂ = ℓ * x₂ + ν ∧ ‖α‖ ≤ ρ ^ 2 ∧ ‖β‖ ≤ ρ ^ 3 := by
    by_cases hx : x₁ = x₂
    · have hny : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have hy := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hny
      subst hx hy
      have hsl : ℓ = (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄) / (2 * y₁) := by
        rw [hℓd, Affine.slope_of_Y_ne rfl hny]
        simp only [Affine.negY, ha1, ha3]
        congr 1 <;> ring
      obtain ⟨α, β, ν, h1, h2, h3, h4, h5⟩ := line_tangent hp hW h₁.1 hP ht₁
      exact ⟨α, β, ν, hsl ▸ h1, h2, hsl ▸ h3, hsl ▸ h3, h4, h5⟩
    · have hsl : ℓ = (y₁ - y₂) / (x₁ - x₂) := by rw [hℓd, Affine.slope_of_X_ne hx]
      obtain ⟨α, β, ν, h1, h2, h3, h4, h5, h6⟩ := line_chord hW h₁.1 h₂.1 hP hQ hx hρ1 ht₁ ht₂
      exact ⟨α, β, ν, hsl ▸ h1, h2, hsl ▸ h3, hsl ▸ h4, h5, h6⟩
  have hl₃ : W.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * x₃ + ν) := by
    simp only [Affine.addY, Affine.negY, Affine.negAddY, ha1, ha3]
    rw [← hx₃d]
    linear_combination -hl₁
  simp only [ha1, ha3] at hb hc hd
  have e1 : x₁ + x₂ + x₃ = ℓ ^ 2 - W.a₂ := by linear_combination hb
  have e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = W.a₄ - 2 * ℓ * ν := by
    linear_combination -hc - 2 * ℓ * hl₁
  have e3 : x₁ * x₂ * x₃ = ν ^ 2 - W.a₆ := by
    linear_combination hd + (y₁ - ℓ * x₁ + ν) * hl₁
  rw [hl₃] at he₃ ⊢
  obtain ⟨-, h3, h4⟩ := third hW hρ0 hρ1 he₃ hy₁ hy₂ ht₁ ht₂ hℓ hνβ hl₁ hl₂ rfl e1 e2 e3 hα hβ
  exact ⟨h3, h4⟩

/-- Multiples stay in `E₁`, with `‖τ(kQ) − kτ(Q)‖ ≤ ‖τ(Q)‖³` and `‖τ(kQ)‖ ≤ ‖τ(Q)‖`. -/
theorem nsmul_E1 (hp : p ≠ 2) (hW : Integral W) {Q : W.toAffine.Point} (hQ : E1 Q) (k : ℕ) :
    E1 (k • Q) ∧ ‖tau (k • Q) - k * tau Q‖ ≤ ‖tau Q‖ ^ 3 ∧ ‖tau (k • Q)‖ ≤ ‖tau Q‖ := by
  have r1 : ‖tau Q‖ ≤ 1 := (norm_tau_lt_one hW hQ).le
  have r3 : ‖tau Q‖ ^ 3 ≤ ‖tau Q‖ := by
    simpa using pow_le_pow_of_le_one (norm_nonneg _) r1 (show 1 ≤ 3 by norm_num)
  induction k with
  | zero =>
    rw [zero_nsmul, tau_zero, Nat.cast_zero, zero_mul, sub_zero, norm_zero]
    exact ⟨E1_zero, by positivity, norm_nonneg _⟩
  | succ k ih =>
    obtain ⟨hk, hk1, hk2⟩ := ih
    obtain ⟨hs, hs1⟩ := add_E1 hp hW hk hQ
    have hm : max ‖tau (k • Q)‖ ‖tau Q‖ ^ 3 ≤ ‖tau Q‖ ^ 3 :=
      pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) (max_le hk2 le_rfl) 3
    rw [succ_nsmul]
    refine ⟨hs, ?_, ?_⟩
    · have : tau (k • Q + Q) - ((k + 1 : ℕ) : ℚ_[p]) * tau Q =
          (tau (k • Q + Q) - tau (k • Q) - tau Q) + (tau (k • Q) - k * tau Q) := by push_cast; ring
      rw [this]; exact nadd (hs1.trans hm) hk1
    · have : tau (k • Q + Q) = (tau (k • Q + Q) - tau (k • Q) - tau Q) + tau (k • Q) + tau Q := by
        ring
      rw [this]; exact nadd (nadd ((hs1.trans hm).trans r3) hk2) le_rfl

/-- On `E₁ \ {0}`, `‖τ‖² ≤ p⁻²`: the valuation of `x` is even (`‖y‖² = ‖x‖³`) and negative. -/
lemma norm_tau_sq_le (hW : Integral W) {x y : ℚ_[p]} (h : W.toAffine.Equation x y)
    (hx : 1 < ‖x‖) : ‖-x / y‖ ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ := by
  obtain ⟨hy, -, -, H3, -⟩ := norms_tau hW h hx
  have hy2 := norm_y_sq hW h hx
  have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx0, Padic.norm_eq_zpow_neg_valuation hy,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hy2
  have hv : -y.valuation * (2 : ℕ) = -x.valuation * (3 : ℕ) :=
    zpow_right_injective₀ (by positivity) hp1.ne' hy2
  have hxv : 0 < -x.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx
    by_contra hc; push Not at hc
    have : (p : ℝ) ^ (-x.valuation) ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le hc
    linarith
  have hxv2 : 2 ≤ -x.valuation := by push_cast at hv; omega
  have hxn : (p : ℝ) ^ 2 ≤ ‖x‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hx0]
    calc (p : ℝ) ^ 2 = (p : ℝ) ^ (2 : ℤ) := by norm_cast
      _ ≤ _ := zpow_le_zpow_right₀ hp1.le hxv2
  have : 0 < ‖-x / y‖ ^ 2 := by
    have : 0 < ‖-x / y‖ := (norms_tau hW h hx).2.1
    positivity
  rw [le_inv_comm₀ this (by positivity)]
  calc (p : ℝ) ^ 2 ≤ ‖x‖ := hxn
    _ = (‖-x / y‖ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left H3

/-- `‖ℓ‖ ≥ p⁻¹` for a prime `ℓ`. -/
lemma norm_prime_ge {l : ℕ} (hl : l.Prime) : ((p : ℝ))⁻¹ ≤ ‖(l : ℚ_[p])‖ := by
  by_cases hpl : p ∣ l
  · have : l = p := ((Nat.prime_dvd_prime_iff_eq (Fact.out) hl).mp hpl).symm
    rw [this, Padic.norm_p]
  · have : ‖(l : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).mpr hpl)
    rw [this]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

end Points

end Risch.Tor.Kernel

namespace Risch.Tor

open Kernel WeierstrassCurve

section U3

open Classical

/-- **U3 (the kernel lemma; AEC VII.3.4, printed pp. 193–194).** For an odd prime `p` and a curve
with `p`-integral coefficients (`a₁ = a₃ = 0`; the equation need not be minimal): a point of `E₁`
(`‖x‖ > 1`) has no finite order. (Draft v2; review M-1, option (b).) -/
theorem kernel_torsion_free {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (W : WeierstrassCurve ℚ_[p])
    (hW : W.a₁ = 0 ∧ W.a₃ = 0 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1)
    {x y : ℚ_[p]} (h : W.toAffine.Nonsingular x y) (hx : 1 < ‖x‖)
    {n : ℕ} (hn : 1 ≤ n)
    (htor : n • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0) : False := by
  have hW' : Integral W := hW
  set P : W.toAffine.Point := .some x y h
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hfin : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, htor⟩
  set o := addOrderOf P
  have ho0 : 0 < o := addOrderOf_pos_iff.mpr hfin
  have ho1 : o ≠ 1 := fun h => hP0 (AddMonoid.addOrderOf_eq_one_iff.mp h)
  obtain ⟨l, hl, hlo⟩ := Nat.exists_prime_and_dvd ho1
  set Q := (o / l) • P
  have hdiv0 : o / l ≠ 0 := (Nat.div_pos (Nat.le_of_dvd ho0 hlo) hl.pos).ne'
  have hQ0 : Q ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf hdiv0 (Nat.div_lt_self ho0 hl.one_lt)
  have hlQ : l • Q = 0 := by
    simp only [Q, ← mul_nsmul', Nat.mul_div_cancel' hlo]; exact addOrderOf_nsmul_eq_zero P
  have hQE : E1 Q := (nsmul_E1 hp hW' (Q := P) (show E1 P from hx) (o / l)).1
  obtain ⟨-, hb, -⟩ := nsmul_E1 hp hW' hQE l
  rw [hlQ, tau_zero, zero_sub, norm_neg, norm_mul] at hb
  -- `Q = (x', y')` with `‖x'‖ > 1`
  cases hQd : Q with
  | zero => exact hQ0 hQd
  | some x' y' h' =>
  rw [hQd] at hQE hb
  change 1 < ‖x'‖ at hQE
  change ‖(l : ℚ_[p])‖ * ‖-x' / y'‖ ≤ ‖-x' / y'‖ ^ 3 at hb
  obtain ⟨-, hr0, -, -, -⟩ := norms_tau hW' h'.1 hQE
  have hsq := norm_tau_sq_le hW' h'.1 hQE
  have hlp := norm_prime_ge (p := p) hl
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  -- `p⁻¹ ≤ ‖l‖ ≤ ‖τ‖² ≤ p⁻²`
  have h1 : ‖(l : ℚ_[p])‖ ≤ ‖-x' / y'‖ ^ 2 := by
    have : ‖(l : ℚ_[p])‖ * ‖-x' / y'‖ ≤ ‖-x' / y'‖ ^ 2 * ‖-x' / y'‖ := by linarith [hb]
    exact le_of_mul_le_mul_right this hr0
  have h2 : ((p : ℝ))⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ := hlp.trans (h1.trans hsq)
  rw [inv_le_inv₀ (by positivity) (by positivity)] at h2
  nlinarith

end U3

end Risch.Tor
