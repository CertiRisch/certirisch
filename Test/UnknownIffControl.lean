import Risch

/-!
# Control: the old `unknown` iff is false (ADR 0005 P7.5 §8.4, §9 item 4)

The exit's old wording: when `risch` answers `unknown` with the parametric logarithmic derivative
instance `(g, w)`, "`∫ f` is elementary **iff** the instance is solvable". Bronstein uses the PLD
answer only as a degree bound (RdeBoundDegreeExp, p.200), so the iff fails. Concrete `f`:

* the tower `K(θ)(φ)` with `θ′ = θ` (`θ = eˣ` over `K = C(x)`) and `φ′ = β·φ`,
  `β = 1/2 − 1/θ = (x/2 + e^{−x})′`, so `φ = exp(x/2 + e^{−x})`; `f = φ`;
* Thm 5.9.1 / H5: `∫ φ` is elementary iff `Dy + β·y = 1` has a solution `y ∈ K(θ)`;
* RdeSpecialDenomExp (p.190) on `(a, b, c) = (1, β, 1)`: `n_b = ν_θ(β) = −1`, `n_c = 0`,
  `n = min(0, n_c − min(0, n_b)) = 0`, `N = max(0, −n_b, n − n_c) = 1`; it returns
  `θ·Dq + (θ/2 − 1)·q = θ` (`rde_iff_special`);
* RdeBoundDegreeExp (p.200): `d_a = d_b = d_c = 1`, so `n₀ = 0`, and since `d_a = d_b` it asks
  whether `α = −lc(b)/lc(a) = −1/2` (`alpha_eq`) is `m·Dθ/θ + Dz/z` with `m ∈ ℤ`, `z ∈ K*`;
* the p.253 heuristic on `(f, θ) = (−1/2, θ)`, `w = Dθ/θ = 1`: `d = e = 1`, `p = −1/2`, `q = 1`,
  `B = max(0, deg_x(Dx) − 1) = 0`; `deg q = 0 ≤ B`, `deg p = 0 ≤ B`; `l = 1`, `z = 1 ∈ k`:
  it returns **"failed"** (argued from the pseudo-code, not executed: the heuristic is P11).

So the run reaches `unknown` with the instance `(g, w) = (−1/2, 1)` over `K`. Then:
* **(7.37) is solvable** (`pld_solvable`): `2·(−1/2) = (1)′/1 + (−1)·1`;
* **`∫ φ` is not elementary** (`phi_not_elementary_anyConstants`): `Dy + β·y = 1` has no solution
  in `K(θ)` (`not_exists_rde`);
* hence the old iff fails (`old_unknown_iff_fails`).

The corrected statement (§8.4) uses the element form of the bound question, `α = m + Dz/z`,
`z ∈ K*`, which is unsolvable here (`bound_question_unsolvable`), and its corollary
"unsolvable ⇒ `∫ f` not elementary" holds on this `f` (`corollary_consistent`).

**The second control** (§8.4, the other half; `solvable_instance_not_elementary`):
`f = x·exp(−x + e^{−x})`. The element-form instance `(1, 1)` is solvable (`m = 1`), but the
RDE has no solution of degree `≤ max(n₀, m) = 1` (none at all), and `∫ f` is not elementary.
So even the element-form iff fails, and the RDE clause of the corrected statement is needed.
-/

namespace Risch.UnknownIffControl

open Polynomial IsDedekindDomain WithZero
open scoped Differential

universe u

section Model

variable {K : Type u} [Field K] [CharZero K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "Δ" => monomialDerivation (algebraMap K[X] (RatFunc K) (C (1 : K) * X))

/-- `K(θ)` with `θ′ = θ`. -/
abbrev Th (K : Type u) [Field K] [Differential K] : Type u := MonomialExt K (C (1 : K) * X)

/-- `β = 1/2 − 1/θ`, in `RatFunc K`. -/
noncomputable def βR : RatFunc K := (1 / 2 : RatFunc K) - 1 / RatFunc.X

/-- The hypothesis on `K`: no nonzero rational constant is a logarithmic derivative. True for
`C(x)` (`hK_ratFunc`). -/
def NoConstLogDeriv (K : Type u) [Field K] [Differential K] : Prop :=
  ∀ (r : ℚ), r ≠ 0 → ∀ y : K, y′ = (r : K) * y → y = 0

omit [CharZero K] in
theorem hnc₁ (hK : NoConstLogDeriv K) : ModelNoNewConstants (C (1 : K) * X) := by
  apply modelNoNewConstants_of_hyperexp
  rintro ⟨n, v, hn, hv, h⟩
  apply hv
  apply hK n (by exact_mod_cast hn) v
  rw [mul_one, Differential.logDeriv] at h
  rw [Rat.cast_intCast, h, div_mul_cancel₀ _ hv]

/-! ## `∫ φ` is not elementary: `Dy + β·y = 1` has no solution in `K(θ)` -/

/-- `β_s = s − 1/θ`, in `RatFunc K` (`βR = β_{1/2}`; the second control uses `β_{−1}`). -/
noncomputable def βs (s : ℚ) : RatFunc K := (s : RatFunc K) - 1 / RatFunc.X

omit [Differential K] in
theorem βR_eq : (βR : RatFunc K) = βs (1 / 2) := by
  rw [βR, βs]
  push_cast
  rfl

/-- **The reduction of `Dy + β_s·y = e`** (`e ∈ K*`): a solution forces `y = q/θᵏ` with
`q ≠ 0`, lowest coefficient `q_{k+1} = −e` at `θ^{k+1}`, and top coefficient `q_d`
(`d ≥ k + 1`) with `q_d′ + (d − k + s)·q_d = 0` (pole orders, then the lowest and top
coefficients of `θ^{k+1}·e = θ·(Dq − k·q + s·q) − q`). -/
theorem rde_reduce (hK : NoConstLogDeriv K) (s : ℚ) (e : K) (he : e ≠ 0) (a : RatFunc K)
    (ha : φ (C e) = Δ a + a * βs s) :
    ∃ (q : K[X]) (k : ℕ), q ≠ 0 ∧ k + 1 ≤ q.natDegree ∧ q.coeff (k + 1) = -e ∧
      (q.coeff q.natDegree)′ + ((q.natDegree : K) - k + s) * q.coeff q.natDegree = 0 := by
  have hnc := hnc₁ hK
  have hX0 : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hRX : (RatFunc.X : RatFunc K) = φ X := (RatFunc.algebraMap_X).symm
  have hsC : (s : RatFunc K) = φ (C (s : K)) := by rw [RatFunc.algebraMap_C, map_ratCast]
  -- 1. no pole at a normal `p` (`p ≠ θ`)
  have hpole : ∀ (p : K[X]) (hp : Irreducible p), ¬ p ∣ X → valuationAt hp a ≤ 1 := by
    intro p hp hpX
    by_contra hlt
    push Not at hlt
    have hn := not_dvd_implicitDeriv_of_hyperexp 1 hnc hp hpX
    have ha0 : a ≠ 0 := by rintro rfl; simp at hlt
    obtain ⟨ex, hex⟩ := exists_valuation_eq_exp hp ha0
    rw [hex, ← exp_zero, exp_lt_exp] at hlt
    obtain ⟨r, hr⟩ : ∃ r : ℕ, -ex = (r : ℤ) + 1 := ⟨(-ex - 1).toNat, by omega⟩
    rw [hr] at hex
    have hd := valuation_deriv_of_pole hp (C 1 * X) hn hex
    have hβ : valuationAt hp (βs s : RatFunc K) ≤ 1 := by
      have hXv : valuationAt hp (φ X) = 1 := (valuation_algebraMap_eq_one_iff hp X).mpr hpX
      rw [βs, hsC, hRX]
      refine (Valuation.map_sub _ _ _).trans (max_le (valuation_algebraMap_le_one hp _) ?_)
      rw [one_div, map_inv₀, hXv, inv_one]
    have hsmall : valuationAt hp (a * βs s) < valuationAt hp (Δ a) := by
      rw [map_mul, hd, hex]
      calc exp ((r : ℤ) + 1) * valuationAt hp (βs s : RatFunc K)
          ≤ exp ((r : ℤ) + 1) * 1 := by gcongr
        _ < exp ((r : ℤ) + 2) := by rw [mul_one, exp_lt_exp]; omega
    have h1 := congrArg (valuationAt hp) ha
    rw [Valuation.map_add_eq_of_lt_left _ hsmall, hd] at h1
    have h2 := valuation_algebraMap_le_one hp (C e)
    rw [h1, ← exp_zero, exp_le_exp] at h2
    omega
  -- 2. `a = q/θᵏ`, and the polynomial identity `θ^{k+1}·e = θ·(Dq − k·q + s·q) − q`
  obtain ⟨q, k, hq⟩ := exists_eq_div_X_pow_of_valuation_le_one hpole
  have hpoly : (X ^ (k + 1) * C e : K[X]) =
      X * (Differential.implicitDeriv (C 1 * X) q - C ((1 : K) * k) * q + C (s : K) * q) - q := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [hq, monomialDerivation_div_X_pow, βs, hRX, hsC] at ha
    have hXk : φ X ^ k ≠ 0 := pow_ne_zero _ hX0
    simp only [map_sub, map_mul, map_add, map_pow, map_one] at ha ⊢
    field_simp at ha
    linear_combination ha
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp [he] at hpoly
  -- 3. the lowest coefficient: `natTrailingDegree q = k + 1`, `q_{k+1} = −e`
  set t := q.natTrailingDegree
  have hcs := congrArg (fun r => r.coeff t) hpoly
  have hlow : (X * (Differential.implicitDeriv (C 1 * X) q - C ((1 : K) * k) * q +
      C (s : K) * q)).coeff t = 0 := by
    rcases ht : t with _ | t'
    · simp
    · rw [coeff_X_mul]
      have h0 : q.coeff t' = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      simp only [coeff_add, coeff_sub, coeff_implicitDeriv_C_mul_X, coeff_C_mul, h0,
        map_zero, mul_zero, add_zero, sub_zero]
  simp only [coeff_sub, hlow, zero_sub, coeff_mul_C, coeff_X_pow] at hcs
  have htc : q.coeff t ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hq0
  have htk : t = k + 1 := by
    by_contra hne
    simp only [hne, ↓reduceIte, zero_mul] at hcs
    exact htc (neg_eq_zero.mp hcs.symm)
  simp only [htk, ↓reduceIte, one_mul] at hcs
  -- 4. the top coefficient
  set d := q.natDegree
  have hds : t ≤ d := natTrailingDegree_le_natDegree q
  have hct := congrArg (fun r => r.coeff (d + 1)) hpoly
  simp only [coeff_mul_C, coeff_X_pow, coeff_sub, coeff_X_mul, coeff_add,
    coeff_implicitDeriv_C_mul_X, coeff_C_mul] at hct
  have hne : d + 1 ≠ k + 1 := by omega
  simp only [hne, ↓reduceIte, zero_mul] at hct
  rw [coeff_eq_zero_of_natDegree_lt (by omega : d < d + 1), sub_zero] at hct
  refine ⟨q, k, hq0, by omega, by rw [hcs, neg_neg], ?_⟩
  linear_combination -hct

/-- **The RDE is unsolvable** (`s = 1/2`, `e = 1`): the top coefficient would satisfy
`q_d′ = (k − d − 1/2)·q_d`. -/
theorem not_exists_rde (hK : NoConstLogDeriv K) :
    ¬ ∃ a : RatFunc K, (1 : RatFunc K) = Δ a + a * βR := by
  rintro ⟨a, ha⟩
  rw [βR_eq, show (1 : RatFunc K) = φ (C 1) by simp] at ha
  obtain ⟨q, k, hq0, -, -, htop⟩ := rde_reduce hK (1 / 2) 1 one_ne_zero a ha
  apply (leadingCoeff_ne_zero.mpr hq0 : q.coeff q.natDegree ≠ 0)
  apply hK ((k : ℚ) - q.natDegree - 1 / 2) (by
    intro h0
    have : (2 : ℚ) * k - 2 * q.natDegree = 1 := by linarith
    have h2 : (2 : ℤ) * k - 2 * q.natDegree = 1 := by exact_mod_cast this
    omega) (q.coeff q.natDegree)
  push_cast at htop ⊢
  linear_combination htop

/-- **Regularity of the step `φ`**: `β = 1/2 − 1/θ` is not the logarithmic derivative of a
`K(θ)`-radical (at `θ`, a logarithmic derivative has no pole, `β` has a simple one). -/
theorem not_isLogDerivRadical_βs (s : ℚ) :
    ¬ ∃ (n : ℤ) (v : RatFunc K), n ≠ 0 ∧ v ≠ 0 ∧ (n : RatFunc K) * βs s = Δ v / v := by
  rintro ⟨n, v, hn, hv, h⟩
  have hXi : Irreducible (X : K[X]) := irreducible_X
  set ν := valuationAt hXi
  have hX0 : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  -- logarithmic derivatives of polynomials have no pole at `θ`
  have hpoly : ∀ b : K[X], b ≠ 0 → ν (Δ (φ b) / φ b) ≤ 1 := by
    intro b hb
    obtain ⟨b₀, hd, hb₀⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd b hb 0
    simp only [map_zero, sub_zero] at hd hb₀
    have hb₀0 : b₀ ≠ 0 := by rintro rfl; exact hb (by rw [hd, mul_zero])
    have h1 : φ b₀ ≠ 0 := RatFunc.algebraMap_ne_zero hb₀0
    have hval : ν (φ b₀) = 1 := (valuation_algebraMap_eq_one_iff hXi b₀).mpr hb₀
    set e := b.rootMultiplicity 0
    have hsplit : Δ (φ b) / φ b =
        (e : RatFunc K) + φ (Differential.implicitDeriv (C 1 * X) b₀) / φ b₀ := by
      rw [hd, map_mul φ (X ^ e) b₀, map_pow φ X e, Derivation.leibniz, Derivation.leibniz_pow,
        monomialDerivation_X_of_hyperexp, monomialDerivation_algebraMap_eq_implicitDeriv]
      simp only [smul_eq_mul, nsmul_eq_mul, map_one, one_mul]
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · rw [he0]
        simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, one_mul, zero_add]
      · rw [show φ X ^ (e - 1) * φ X = φ X ^ e by rw [← pow_succ, Nat.sub_add_cancel hepos]]
        field_simp
        ring
    rw [hsplit]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [show (e : RatFunc K) = φ (C (e : K)) by simp]
      exact valuation_algebraMap_le_one hXi _
    · rw [map_div₀, hval, div_one]
      exact valuation_algebraMap_le_one hXi _
  have hlog : ν (Δ v / v) ≤ 1 := by
    have hnum : v.num ≠ 0 := RatFunc.num_ne_zero hv
    have hden : v.denom ≠ 0 := RatFunc.denom_ne_zero v
    have hn' : φ v.num ≠ 0 := RatFunc.algebraMap_ne_zero hnum
    have hd' : φ v.denom ≠ 0 := RatFunc.algebraMap_ne_zero hden
    have e : Δ v / v = Δ (φ v.num) / φ v.num - Δ (φ v.denom) / φ v.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom v]
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hpoly _ hnum) (hpoly _ hden))
  -- `ν(n·β) = ν(n/θ) > 1`
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast hn
  have hnθ : ν ((n : RatFunc K) / RatFunc.X) = exp 1 := by
    rw [map_div₀, show (n : RatFunc K) = φ (C (n : K)) by simp, ← RatFunc.algebraMap_X,
      (valuation_algebraMap_eq_one_iff hXi _).mpr (by
        rw [X_dvd_iff, coeff_C_zero]; exact hn0), valuation_algebraMap_self, one_div, ← exp_neg,
      neg_neg]
  have hn2 : ν ((n : RatFunc K) * s) ≤ 1 := by
    rw [show (n : RatFunc K) * s = φ (C ((n : K) * s)) by
      rw [RatFunc.algebraMap_C, map_mul, map_intCast, map_ratCast]]
    exact valuation_algebraMap_le_one hXi _
  have hlt : ν ((n : RatFunc K) * s) < ν ((n : RatFunc K) / RatFunc.X) := by
    rw [hnθ]
    exact hn2.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)
  have hβv : ν ((n : RatFunc K) * βs s) = exp 1 := by
    rw [βs, mul_sub, mul_one_div, Valuation.map_sub_eq_of_lt_right _ hlt, hnθ]
  rw [h] at hβv
  have := hβv ▸ hlog
  rw [← exp_zero, exp_le_exp] at this
  omega

/-! ## The model `K(θ)(φ)` -/

/-- `θ ∈ K(θ)`. -/
noncomputable abbrev θ : Th K := MonomialExt.t

/-- `β = 1/2 − 1/θ ∈ K(θ)`. -/
noncomputable def β : Th K := (βR : RatFunc K)

/-- `K(θ)(φ)` with `φ′ = β·φ`. -/
abbrev Ph (K : Type u) [Field K] [CharZero K] [Differential K] : Type u :=
  MonomialExt (Th K) (C (β : Th K) * X)

omit [CharZero K] in
theorem θ_ne_zero : (θ : Th K) ≠ 0 := RatFunc.X_ne_zero

omit [CharZero K] in
/-- `θ′ = θ`. -/
theorem deriv_θ : (θ : Th K)′ = θ := by
  change Δ (RatFunc.X : RatFunc K) = RatFunc.X
  rw [monomialDerivation_X, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_one, one_mul]

omit [CharZero K] in
/-- `Dθ/θ = 1`: the PLD instance's `w`. -/
theorem logDeriv_θ : Differential.logDeriv (θ : Th K) = 1 := by
  rw [Differential.logDeriv, deriv_θ, div_self θ_ne_zero]

/-- `g = x/2 + 1/θ` (`x′ = 1`) has `g′ = β`, so `φ = exp(g)`. -/
theorem deriv_g (x : K) (hx : x′ = 1) :
    (algebraMap K (Th K) (x / 2) + (θ : Th K)⁻¹)′ = β := by
  rw [Derivation.map_add, DifferentialAlgebra.deriv_algebraMap, Derivation.leibniz_inv, deriv_θ,
    smul_eq_mul]
  have h2 : (x / 2)′ = 1 / 2 := by
    have e : x = 2 • (x / 2) := by rw [two_nsmul]; ring
    have h : x′ = 2 • (x / 2)′ := by rw [← map_nsmul, ← e]
    rw [hx, two_nsmul] at h
    linear_combination -h / 2
  have hθ := θ_ne_zero (K := K)
  rw [h2, map_div₀, show algebraMap K (Th K) 1 = 1 from map_one _, map_ofNat,
    show (β : Th K) = 1 / 2 - 1 / θ from rfl]
  field_simp
  ring

/-- **The step `φ` is regular** (Thm 5.1.2): `β` is not the logarithmic derivative of a
`K(θ)`-radical. -/
theorem not_isLogDerivRadical_β' : ¬ IsLogDerivRadical (β : Th K) :=
  fun ⟨n, v, hn, hv, h⟩ => not_isLogDerivRadical_βs (1 / 2) ⟨n, v, hn, hv, by
    rw [← βR_eq]; exact h⟩

/-- `∫ φ` elementary iff `Dy + β·y = 1` is solvable in `K(θ)` (H5); it is not. -/
theorem phi_not_elementary (hK : NoConstLogDeriv K) (x : K) (hx : x′ = 1) :
    ¬ HasElementaryIntegral (Ph K) (MonomialExt.t : Ph K) := by
  intro h
  have hg := deriv_g x hx
  have ht : (MonomialExt.t : Ph K)′ = algebraMap (Th K) (Ph K)
      (algebraMap K (Th K) (x / 2) + (θ : Th K)⁻¹)′ * MonomialExt.t := by
    rw [hg]
    exact MonomialExt.deriv_t_of_eq_C_mul_X rfl
  have hreg : IsRegular (Th K) (MonomialExt.t : Ph K) :=
    ⟨MonomialExt.transcendental_t _, noNewConstants_of_exponential _ _ ht
      (MonomialExt.transcendental_t _) (by rw [hg]; exact not_isLogDerivRadical_β')⟩
  obtain ⟨a, ha⟩ := (hasElementaryIntegral_mul_exp_iff _ _ 1 ht hreg
    (MonomialExt.adjoin_t _)).mp (by
      rw [show algebraMap (Th K) (Ph K) 1 = 1 from map_one _, one_mul]; exact h)
  rw [hg] at ha
  exact not_exists_rde hK ⟨a, ha⟩

theorem constantsAlgClosed_Ph (hK : NoConstLogDeriv K) (hC : ConstantsAlgClosed K) :
    ConstantsAlgClosed (Ph K) :=
  constantsAlgClosed_monomialExt _ (modelNoNewConstants_of_hyperexp _ not_isLogDerivRadical_β')
    (constantsAlgClosed_monomialExt _ (hnc₁ hK) hC)

/-- **`∫ φ` is not elementary, new constants allowed.** -/
theorem phi_not_elementary_anyConstants (hK : NoConstLogDeriv K) (hC : ConstantsAlgClosed K)
    (x : K) (hx : x′ = 1) :
    ¬ HasElementaryIntegralAnyConstants (Ph K) (MonomialExt.t : Ph K) := fun h =>
  phi_not_elementary hK x hx ((hasElementaryIntegral_iff_anyConstants
    (constantsAlgClosed_Ph hK hC)).mpr h)

/-- **Positive control** in the same field: `∫ β·φ = φ` is elementary (`Dy + β·y = β` has the
solution `y = 1`), so the negative above is not an artifact of the model. -/
theorem positive_control :
    HasElementaryIntegral (Ph K) (algebraMap (Th K) (Ph K) β * MonomialExt.t) :=
  hasElementaryIntegral_of_eq_deriv (MonomialExt.deriv_t_of_eq_C_mul_X rfl)

/-! ## The PLD instance the run cites, `(g, w) = (−1/2, 1)` over `K` -/

/-- (7.37), p.250, as in the draft `PLDSolvable`: `n·g = v′/v + m·w`, `n ≠ 0`, `v ≠ 0`. -/
def PLD737 (L : Type u) [Field L] [Differential L] (g w : L) : Prop :=
  ∃ (n m : ℤ) (v : L), n ≠ 0 ∧ v ≠ 0 ∧ (n : L) * g = Differential.logDeriv v + (m : L) * w

/-- **(7.37) is solvable**: `2·(−1/2) = 1′/1 + (−1)·1`. -/
theorem pld_solvable : PLD737 K (-1 / 2) 1 :=
  ⟨2, -1, 1, two_ne_zero, one_ne_zero, by rw [Differential.logDeriv_one]; push_cast; ring⟩

/-- **The bound's actual question (p.200), element form, is unsolvable**: `−1/2 = m + z′/z` with
`m ∈ ℤ`, `z ∈ K*` fails. -/
theorem bound_question_unsolvable (hK : NoConstLogDeriv K) :
    ¬ ∃ (m : ℤ) (z : K), z ≠ 0 ∧ (-1 / 2 : K) = (m : K) * 1 + Differential.logDeriv z := by
  rintro ⟨m, z, hz, h⟩
  apply hz
  apply hK (-1 / 2 - m) (by
    intro h0
    have : (2 : ℚ) * m = -1 := by linarith
    have h2 : (2 : ℤ) * m = -1 := by exact_mod_cast this
    omega) z
  rw [Differential.logDeriv] at h
  push_cast
  field_simp at h ⊢
  linear_combination -h

/-- **The integer-`m` radical form is unsolvable too** (form (3) of `structure-theorems-scope.md`
§6, Bronstein 1990 Def. 3.2): `N·(−1/2 − m·1) = z′/z` with `N, m ∈ ℤ`, `N ≠ 0`, `z ∈ K*` fails.
So this control separates (7.37) (`pld_solvable`) from both the element form and this form, but not
these two from each other. -/
theorem integer_m_radical_unsolvable (hK : NoConstLogDeriv K) :
    ¬ ∃ (N m : ℤ) (z : K), N ≠ 0 ∧ z ≠ 0 ∧
      (N : K) * ((-1 / 2 : K) - (m : K) * 1) = Differential.logDeriv z := by
  rintro ⟨N, m, z, hN, hz, h⟩
  apply hz
  apply hK (N * (-1 / 2 - m)) (by
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hN (by exact_mod_cast h1)
    · have : (2 : ℚ) * m = -1 := by linarith
      have h2 : (2 : ℤ) * m = -1 := by exact_mod_cast this
      omega) z
  rw [Differential.logDeriv] at h
  push_cast
  field_simp at h ⊢
  linear_combination -h

/-! ## The reduction the run performs -/

/-- RdeSpecialDenomExp (p.190) on `(1, β, 1)` returns `θ·Dq + (θ/2 − 1)·q = θ` with `h = 1`. -/
theorem rde_iff_special (y : Th K) :
    y′ + β * y = 1 ↔ θ * y′ + (θ / 2 - 1) * y = θ := by
  have hβ : (β : Th K) = 1 / 2 - 1 / θ := rfl
  have key : θ * (y′ + (1 / 2 - 1 / θ) * y) = θ * y′ + (θ / 2 - 1) * y := by
    rw [mul_add, ← mul_assoc, mul_sub, mul_one_div_cancel θ_ne_zero]
    ring
  rw [hβ]
  constructor
  · intro h
    rw [← key, h, mul_one]
  · intro h
    apply mul_left_cancel₀ (θ_ne_zero (K := K))
    rw [key, h, mul_one]

omit [Differential K] in
/-- RdeBoundDegreeExp (p.200): `d_a = d_b`, and `α = −lc(b)/lc(a) = −1/2`. -/
theorem alpha_eq :
    (X : K[X]).natDegree = (C (1 / 2 : K) * X - 1).natDegree ∧
      -(C (1 / 2 : K) * X - 1).leadingCoeff / (X : K[X]).leadingCoeff = -1 / 2 := by
  have e : (C (1 / 2 : K) * X - 1) = C (1 / 2) * (X - C 2) := by
    rw [mul_sub, ← C_mul, show (1 / 2 : K) * 2 = 1 by norm_num, C_1]
  rw [e, natDegree_C_mul (by norm_num), natDegree_X_sub_C, natDegree_X, leadingCoeff_mul,
    leadingCoeff_C, leadingCoeff_X_sub_C, leadingCoeff_X]
  norm_num

/-! ## The control -/

/-- **The old `unknown` iff fails** on `f = φ = exp(x/2 + e^{−x})`: the cited instance is
solvable in the (7.37) sense, but `∫ φ` is not elementary. -/
theorem old_unknown_iff_fails (hK : NoConstLogDeriv K) (hC : ConstantsAlgClosed K) (x : K)
    (hx : x′ = 1) :
    ¬ (HasElementaryIntegralAnyConstants (Ph K) (MonomialExt.t : Ph K) ↔ PLD737 K (-1 / 2) 1) :=
  fun h => phi_not_elementary_anyConstants hK hC x hx (h.mpr pld_solvable)

/-- **The corrected statement's corollary holds here**: the bound question is unsolvable and
`∫ φ` is not elementary. -/
theorem corollary_consistent (hK : NoConstLogDeriv K) (hC : ConstantsAlgClosed K) (x : K)
    (hx : x′ = 1) :
    (¬ ∃ (m : ℤ) (z : K), z ≠ 0 ∧ (-1 / 2 : K) = (m : K) * 1 + Differential.logDeriv z) ∧
      ¬ HasElementaryIntegralAnyConstants (Ph K) (MonomialExt.t : Ph K) :=
  ⟨bound_question_unsolvable hK, phi_not_elementary_anyConstants hK hC x hx⟩

/-! ## When the heuristic decides the bound question (§10, lead 2026-11-02)

The bound question at RdeBoundDegreeExp (p.200) is the element form `BoundQ α w`. The p.253
heuristic answers (7.37), which allows any `n ≠ 0`. It **decides** `BoundQ` only if it
returns
- a solution with `n = 1` (decided yes, with that `m`), or
- a verified "no solution" (no (7.37) solution, hence no element-form one).

A solution with `n ≠ 1` decides nothing: below, `α = −1/2` and `α = −1` both have an `n = 2`
solution, yet `BoundQ` is false for the first and true for the second. In that case, and on
"failed", the run reports `unknown` citing the element-form instance `(α, θ)`. -/

/-- The heuristic's outputs on `(α, θ)` (p.253; a test-local model of `PLDOutcome`). -/
inductive HeurOut (K : Type u) where
  | failed
  | noSolution
  | solution (n m : ℤ) (v : K)

/-- The element-form bound question (p.200): `α = m·w + z′/z` with `m ∈ ℤ`, `z ∈ k*`. -/
def BoundQ (α w : K) : Prop :=
  ∃ (m : ℤ) (z : K), z ≠ 0 ∧ α = (m : K) * w + Differential.logDeriv z

/-- The decision rule: `some (some m)` decided yes (bound `max(n₀, m)`), `some none` decided no
(bound `n₀`), `none` undecided (`unknown`, citing `BoundQ α w`). -/
def boundAnswer : HeurOut K → Option (Option ℤ)
  | .solution n m _ => if n = 1 then some (some m) else none
  | .noSolution => some none
  | .failed => none

omit [CharZero K] in
/-- A (7.37) solution with `n = 1` answers `BoundQ` positively. -/
theorem boundQ_of_solution_one {α w v : K} {m : ℤ} (hv : v ≠ 0)
    (h : ((1 : ℤ) : K) * α = Differential.logDeriv v + (m : K) * w) : BoundQ α w :=
  ⟨m, v, hv, by rw [Int.cast_one, one_mul] at h; rw [h, add_comm]⟩

omit [CharZero K] in
/-- A verified "no solution" for (7.37) answers `BoundQ` negatively. -/
theorem not_boundQ_of_not_pld {α w : K} (h : ¬ PLD737 K α w) : ¬ BoundQ α w :=
  fun ⟨m, z, hz, hα⟩ => h ⟨1, m, z, one_ne_zero, hz, by rw [Int.cast_one, one_mul, hα, add_comm]⟩

omit [Field K] [CharZero K] [Differential K] in
theorem boundAnswer_solution_one (m : ℤ) (v : K) :
    boundAnswer (.solution 1 m v) = some (some m) := rfl

/-- **`n = 2`, answer "no"**: at `α = −1/2` the solution `(2, −1, 1)` is valid for (7.37), the
rule leaves the question undecided, and `BoundQ` is false. -/
theorem n_two_undecided_no (hK : NoConstLogDeriv K) :
    PLD737 K (-1 / 2) 1 ∧ boundAnswer (HeurOut.solution 2 (-1) (1 : K)) = none ∧
      ¬ BoundQ (-1 / 2 : K) 1 :=
  ⟨pld_solvable, rfl, bound_question_unsolvable hK⟩

/-- **`n = 2`, answer "yes"**: at `α = −1` the solution `(2, −2, 1)` is valid for (7.37), the
rule leaves the question undecided, and `BoundQ` is true (`m = −1`, `z = 1`). So an `n ≠ 1`
solution is compatible with both answers. -/
theorem n_two_undecided_yes :
    PLD737 K (-1) 1 ∧ boundAnswer (HeurOut.solution 2 (-2) (1 : K)) = none ∧ BoundQ (-1 : K) 1 :=
  ⟨⟨2, -2, 1, two_ne_zero, one_ne_zero, by rw [Differential.logDeriv_one]; push_cast; ring⟩, rfl,
    ⟨-1, 1, one_ne_zero, by rw [Differential.logDeriv_one]; push_cast; ring⟩⟩

omit [Field K] [CharZero K] [Differential K] in
theorem boundAnswer_failed : boundAnswer (HeurOut.failed : HeurOut K) = none := rfl

/-! ## The second control (§8.4, the other half): a solvable instance, no solution within the bound

On `K(θ)(ψ)` with `ψ′ = β₂·ψ`, `β₂ = −1 − 1/θ = (−x + e^{−x})′`, so `ψ = exp(−x + e^{−x})`,
take `f = x·ψ`. The run:
* H5 / Thm 5.9.1: `∫ x·ψ` is elementary iff `Dy + β₂·y = x` is solvable in `K(θ)`;
* RdeSpecialDenomExp (p.190): `n_b = −1`, `n_c = 0`, `n = 0`, `N = 1`, giving
  `θ·Dq − (θ + 1)·q = x·θ` (`rde_iff_special₂`);
* RdeBoundDegreeExp (p.200): `d_a = d_b = d_c = 1`, `n₀ = 0`, `α = 1` (`alpha_eq₂`);
* the p.253 heuristic on `(1, θ)` with `w = 1` returns "failed", as for every constant `α`
  (`d = e = 1`, `p = 1`, `q = 1`, `B = 0`, `l = 1`, `z = 1 ∈ k`; cf. Example 7.3.2, p.254);
* the element-form question **is solvable**: `1 = 1·1 + 1′/1`, so `m = 1` and the bound is
  `max(n₀, m) = 1`;
* but the RDE has **no solution of degree `≤ 1`**, indeed none at all (`not_exists_rde₂`), and
  `∫ x·ψ` is not elementary.

So "the instance is solvable ⇒ `∫ f` elementary" fails, even in the element form: the RDE
clause of the corrected statement (§8.4, §10) is needed. -/

/-- `β₂ = −1 − 1/θ ∈ K(θ)`. -/
noncomputable def β₂ : Th K := (βs (-1) : RatFunc K)

/-- `K(θ)(ψ)` with `ψ′ = β₂·ψ`. -/
abbrev Ps (K : Type u) [Field K] [CharZero K] [Differential K] : Type u :=
  MonomialExt (Th K) (C (β₂ : Th K) * X)

/-- **The RDE `Dy + β₂·y = x` is unsolvable** (`x′ = 1`): the top coefficient would satisfy
`q_d′ = (k + 1 − d)·q_d`; at `d = k + 1` it is `q_d = −x`, whose derivative is `−1 ≠ 0`. -/
theorem not_exists_rde₂ (hK : NoConstLogDeriv K) (x : K) (hx : x′ = 1) :
    ¬ ∃ a : RatFunc K, φ (C x) = Δ a + a * βs (-1) := by
  rintro ⟨a, ha⟩
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx
  obtain ⟨q, k, hq0, -, hlow, htop⟩ := rde_reduce hK (-1) x hx0 a ha
  by_cases hd : q.natDegree = k + 1
  · rw [hd, hlow] at htop
    have h0 : (-x)′ = 0 := by push_cast at htop; linear_combination htop
    rw [Derivation.map_neg, hx] at h0
    norm_num at h0
  · apply (leadingCoeff_ne_zero.mpr hq0 : q.coeff q.natDegree ≠ 0)
    apply hK ((k : ℚ) + 1 - q.natDegree) (by
      intro h0
      apply hd
      have : (q.natDegree : ℚ) = k + 1 := by linarith
      exact_mod_cast this) (q.coeff q.natDegree)
    push_cast at htop ⊢
    linear_combination htop

/-- `g₂ = −x + 1/θ` has `g₂′ = β₂`, so `ψ = exp(g₂)`. -/
theorem deriv_g₂ (x : K) (hx : x′ = 1) :
    (algebraMap K (Th K) (-x) + (θ : Th K)⁻¹)′ = β₂ := by
  rw [Derivation.map_add, DifferentialAlgebra.deriv_algebraMap, Derivation.leibniz_inv, deriv_θ,
    smul_eq_mul, Derivation.map_neg, hx]
  have hθ := θ_ne_zero (K := K)
  rw [show algebraMap K (Th K) (-1) = -1 by
      rw [map_neg, show algebraMap K (Th K) 1 = 1 from map_one _],
    show (β₂ : Th K) = -1 - 1 / θ by
      change ((((-1 : ℚ)) : RatFunc K) - 1 / RatFunc.X) = _
      push_cast
      rfl]
  field_simp
  ring

theorem not_isLogDerivRadical_β₂ : ¬ IsLogDerivRadical (β₂ : Th K) :=
  fun ⟨n, v, hn, hv, h⟩ => not_isLogDerivRadical_βs (-1) ⟨n, v, hn, hv, h⟩

/-- `∫ x·ψ` elementary iff `Dy + β₂·y = x` is solvable in `K(θ)` (H5); it is not. -/
theorem psi_not_elementary (hK : NoConstLogDeriv K) (x : K) (hx : x′ = 1) :
    ¬ HasElementaryIntegral (Ps K)
      (algebraMap (Th K) (Ps K) (algebraMap K (Th K) x) * MonomialExt.t) := by
  intro h
  have hg := deriv_g₂ x hx
  have ht : (MonomialExt.t : Ps K)′ = algebraMap (Th K) (Ps K)
      (algebraMap K (Th K) (-x) + (θ : Th K)⁻¹)′ * MonomialExt.t := by
    rw [hg]
    exact MonomialExt.deriv_t_of_eq_C_mul_X rfl
  have hreg : IsRegular (Th K) (MonomialExt.t : Ps K) :=
    ⟨MonomialExt.transcendental_t _, noNewConstants_of_exponential _ _ ht
      (MonomialExt.transcendental_t _) (by rw [hg]; exact not_isLogDerivRadical_β₂)⟩
  obtain ⟨a, ha⟩ := (hasElementaryIntegral_mul_exp_iff _ _ _ ht hreg
    (MonomialExt.adjoin_t _)).mp h
  rw [hg] at ha
  exact not_exists_rde₂ hK x hx ⟨a, by
    change algebraMap K (RatFunc K) x = _ at ha
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C] at ha
    exact ha⟩

theorem constantsAlgClosed_Ps (hK : NoConstLogDeriv K) (hC : ConstantsAlgClosed K) :
    ConstantsAlgClosed (Ps K) :=
  constantsAlgClosed_monomialExt _ (modelNoNewConstants_of_hyperexp _ not_isLogDerivRadical_β₂)
    (constantsAlgClosed_monomialExt _ (hnc₁ hK) hC)

/-- **`∫ x·ψ` is not elementary, new constants allowed.** -/
theorem psi_not_elementary_anyConstants (hK : NoConstLogDeriv K) (hC : ConstantsAlgClosed K)
    (x : K) (hx : x′ = 1) :
    ¬ HasElementaryIntegralAnyConstants (Ps K)
      (algebraMap (Th K) (Ps K) (algebraMap K (Th K) x) * MonomialExt.t) := fun h =>
  psi_not_elementary hK x hx ((hasElementaryIntegral_iff_anyConstants
    (constantsAlgClosed_Ps hK hC)).mpr h)

omit [CharZero K] in
/-- RdeSpecialDenomExp (p.190) on `(1, β₂, x)` returns `θ·Dq − (θ + 1)·q = x·θ` with `h = 1`. -/
theorem rde_iff_special₂ (x : K) (y : Th K) :
    y′ + β₂ * y = algebraMap K (Th K) x ↔
      θ * y′ + (-θ - 1) * y = algebraMap K (Th K) x * θ := by
  have hβ : (β₂ : Th K) = -1 - 1 / θ := by
    change ((((-1 : ℚ)) : RatFunc K) - 1 / RatFunc.X) = _
    push_cast
    rfl
  have key : θ * (y′ + (-1 - 1 / θ) * y) = θ * y′ + (-θ - 1) * y := by
    rw [mul_add, ← mul_assoc, mul_sub, mul_one_div_cancel θ_ne_zero]
    ring
  rw [hβ]
  constructor
  · intro h
    rw [← key, h, mul_comm]
  · intro h
    apply mul_left_cancel₀ (θ_ne_zero (K := K))
    rw [key, h, mul_comm]

omit [Differential K] in
/-- RdeBoundDegreeExp (p.200): `d_a = d_b`, and `α = −lc(b)/lc(a) = 1`. -/
theorem alpha_eq₂ :
    (X : K[X]).natDegree = (C (-1 : K) * X - 1).natDegree ∧
      -(C (-1 : K) * X - 1).leadingCoeff / (X : K[X]).leadingCoeff = 1 := by
  have e : (C (-1 : K) * X - 1) = C (-1) * (X - C (-1)) := by
    rw [mul_sub, ← C_mul, show (-1 : K) * -1 = 1 by norm_num, C_1]
  rw [e, natDegree_C_mul (by norm_num), natDegree_X_sub_C, natDegree_X, leadingCoeff_mul,
    leadingCoeff_C, leadingCoeff_X_sub_C, leadingCoeff_X]
  norm_num

/-- **The second control**: the element-form instance `(1, 1)` is solvable (`m = 1`, `z = 1`),
the RDE has no solution (in particular none of degree `≤ max(n₀, m) = 1`), and `∫ x·ψ` is not
elementary. So the element-form iff "`∫ f` elementary ⇔ `BoundQ α w`" fails too; the RDE
clause is needed. -/
theorem solvable_instance_not_elementary (hK : NoConstLogDeriv K) (hC : ConstantsAlgClosed K)
    (x : K) (hx : x′ = 1) :
    BoundQ (1 : K) 1 ∧ (¬ ∃ y : Th K, y′ + β₂ * y = algebraMap K (Th K) x) ∧
      ¬ (HasElementaryIntegralAnyConstants (Ps K)
        (algebraMap (Th K) (Ps K) (algebraMap K (Th K) x) * MonomialExt.t) ↔ BoundQ (1 : K) 1) := by
  have hq : BoundQ (1 : K) 1 := ⟨1, 1, one_ne_zero, by rw [Differential.logDeriv_one]; push_cast; ring⟩
  refine ⟨hq, fun ⟨y, hy⟩ => not_exists_rde₂ hK x hx ⟨y, ?_⟩,
    fun h => psi_not_elementary_anyConstants hK hC x hx (h.mpr hq)⟩
  rw [mul_comm (β₂ : Th K) y] at hy
  have hy' := hy.symm
  change algebraMap K (RatFunc K) x = _ at hy'
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C] at hy'
  exact hy'

end Model

/-! ## `K = C(x)` -/

section RatFuncC

open scoped Risch

variable (C : Type u) [Field C] [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)]

theorem hK_ratFunc : NoConstLogDeriv (RatFunc C) := by
  intro r hr y hy
  by_contra hy0
  apply not_isLogDerivRadical_algebraMap_polynomial (K := C) (r := Polynomial.C (r : C))
    (by simpa using hr)
  refine ⟨1, y, one_ne_zero, hy0, ?_⟩
  rw [Differential.logDeriv, hy, mul_div_cancel_right₀ _ hy0, Int.cast_one, one_mul,
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_ratCast]

/-- **The control over `C(x)`**, `C` algebraically closed of characteristic 0. -/
theorem old_unknown_iff_fails_ratFunc [IsAlgClosed C] :
    ¬ (HasElementaryIntegralAnyConstants (Ph (RatFunc C)) (MonomialExt.t : Ph (RatFunc C)) ↔
      PLD737 (RatFunc C) (-1 / 2) 1) :=
  old_unknown_iff_fails (hK_ratFunc C) (constantsAlgClosed_ratFunc C) RatFunc.X deriv_X

theorem corollary_consistent_ratFunc [IsAlgClosed C] :
    (¬ ∃ (m : ℤ) (z : RatFunc C), z ≠ 0 ∧
        (-1 / 2 : RatFunc C) = (m : RatFunc C) * 1 + Differential.logDeriv z) ∧
      ¬ HasElementaryIntegralAnyConstants (Ph (RatFunc C)) (MonomialExt.t : Ph (RatFunc C)) :=
  corollary_consistent (hK_ratFunc C) (constantsAlgClosed_ratFunc C) RatFunc.X deriv_X

/-- Form (3) over `C(x)`. -/
theorem integer_m_radical_unsolvable_ratFunc :
    ¬ ∃ (N m : ℤ) (z : RatFunc C), N ≠ 0 ∧ z ≠ 0 ∧
      (N : RatFunc C) * ((-1 / 2 : RatFunc C) - (m : RatFunc C) * 1) =
        Differential.logDeriv z :=
  integer_m_radical_unsolvable (hK_ratFunc C)

/-- **The second control over `C(x)`** (`f = x·exp(−x + e^{−x})`). -/
theorem solvable_instance_not_elementary_ratFunc [IsAlgClosed C] :
    BoundQ (1 : RatFunc C) 1 ∧
      (¬ ∃ y : Th (RatFunc C), y′ + β₂ * y = algebraMap (RatFunc C) (Th (RatFunc C)) RatFunc.X) ∧
      ¬ (HasElementaryIntegralAnyConstants (Ps (RatFunc C))
        (algebraMap (Th (RatFunc C)) (Ps (RatFunc C))
          (algebraMap (RatFunc C) (Th (RatFunc C)) RatFunc.X) * MonomialExt.t) ↔
        BoundQ (1 : RatFunc C) 1) :=
  solvable_instance_not_elementary (hK_ratFunc C) (constantsAlgClosed_ratFunc C) RatFunc.X deriv_X

end RatFuncC

end Risch.UnknownIffControl

