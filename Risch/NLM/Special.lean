import Risch.NLM.Defs

/-!
# ADR 0028 stage X2: the special polynomials of Bernoulli monomials (B2, B2′, B3)

`Dt = α·t + β·t^(n+1)`. The helpers in `Risch.NLM.Core` are the spike's Lemmas A, B, D, E and
Lemma C's core (`spike/mixed-core/lean/AlgExp.lean`), with `eta` replaced by `bernoulliEta`, and
the new Lemma A′ (`exists_sol_of_alg_affine`). B2, B2′, B3 are Appendix A's statements verbatim.
-/

namespace Risch.NLM

namespace Core

open Polynomial Differential
open scoped Differential


variable {F K : Type*} [Field F] [CharZero F] [Differential F]
  [Field K] [Algebra F K] [Differential K] [DifferentialAlgebra F K]

theorem minpoly_coeff_deriv {w : K} (hw : IsIntegral F w) {u : F}
    (hu : w′ = algebraMap F K u * w) (i : ℕ) :
    ((minpoly F w).coeff i)′ =
      ((minpoly F w).natDegree - i : F) * u * (minpoly F w).coeff i := by
  set P := minpoly F w with hP
  set d := P.natDegree with hd
  have hmon : P.Monic := minpoly.monic hw
  set R : F[X] := mapCoeffs P + C u * (X * derivative P) with hRdef
  have hR : aeval w R = 0 := by
    have h0 : (aeval w P)′ = 0 := by rw [hP, minpoly.aeval]; simp
    rw [deriv_aeval_eq, hu] at h0
    simp only [hRdef, map_add, map_mul, aeval_C, aeval_X]
    linear_combination h0
  -- coefficients of R
  have hcoeff : ∀ j, R.coeff j = (P.coeff j)′ + u * ((j : F) * P.coeff j) := by
    intro j
    simp only [hRdef, coeff_add, coeff_mapCoeffs, coeff_C_mul]
    congr 2
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  -- S := R − C (u·d) · P has all coefficients ≥ d equal to zero, and P ∣ S
  set S : F[X] := R - C (u * d) * P with hS
  have hSc : ∀ j, S.coeff j =
      (P.coeff j)′ + u * ((j : F) * P.coeff j) - u * d * P.coeff j := by
    intro j
    rw [hS, coeff_sub, hcoeff, coeff_C_mul]
  have hdpos : 0 < d := minpoly.natDegree_pos hw
  have hSdeg : S.natDegree < d := by
    have hle : S.natDegree ≤ d - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hN' : d ≤ N := by
        omega
      rw [hSc]
      rcases hN'.eq_or_lt with h | h
      · subst h
        rw [hmon.coeff_natDegree]; simp
      · rw [coeff_eq_zero_of_natDegree_lt h]; simp
    omega
  have hdvd : P ∣ S := dvd_sub (minpoly.dvd F w hR) (dvd_mul_left _ _)
  have hS0 : S = 0 := eq_zero_of_dvd_of_natDegree_lt hdvd hSdeg
  have := hSc i
  rw [hS0, coeff_zero] at this
  linear_combination -this

/-- **Corollary B.** A nonzero `w`, integral over `F`, with `w′ = u·w` (`u ∈ F`) gives a
nonzero `f ∈ F` and `d ≥ 1` with `f′ = d·u·f` (`f` is the constant coefficient of the
minimal polynomial of `w`). -/
theorem exists_of_alg_hyperexp {w : K} (hw : IsIntegral F w) (hw0 : w ≠ 0) {u : F}
    (hu : w′ = algebraMap F K u * w) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : F, f ≠ 0 ∧ f′ = (d : F) * u * f := by
  refine ⟨(minpoly F w).natDegree, minpoly.natDegree_pos hw, (minpoly F w).coeff 0,
    minpoly.coeff_zero_ne_zero hw hw0, ?_⟩
  have := minpoly_coeff_deriv hw hu 0
  simpa using this

/-- **Lemma A′** (ADR 0028, B2′'s proof plan): if `w` is integral over `F` and
`w′ = A·w + B` (`A, B ∈ F`), then `s = −p_{d−1}/d` (from the minimal polynomial `P`, degree `d`)
lies in `F` and solves `s′ = A·s + B`. -/
theorem exists_sol_of_alg_affine {w : K} (hw : IsIntegral F w) {A B : F}
    (hu : w′ = algebraMap F K A * w + algebraMap F K B) :
    ∃ s : F, s′ = A * s + B := by
  set P := minpoly F w with hP
  set d := P.natDegree with hd
  have hmon : P.Monic := minpoly.monic hw
  have hdpos : 0 < d := minpoly.natDegree_pos hw
  set R : F[X] := mapCoeffs P + (C A * X + C B) * derivative P with hRdef
  have hR : aeval w R = 0 := by
    have h0 : (aeval w P)′ = 0 := by rw [hP, minpoly.aeval]; simp
    rw [deriv_aeval_eq, hu] at h0
    simp only [hRdef, map_add, map_mul, aeval_C, aeval_X]
    linear_combination h0
  have hcoeff : ∀ j, R.coeff j = (P.coeff j)′ + A * ((j : F) * P.coeff j)
      + B * (P.coeff (j + 1) * ((j : F) + 1)) := by
    intro j
    have h1 : (X * derivative P).coeff j = (j : F) * P.coeff j := by
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
    rw [hRdef, add_mul, coeff_add, coeff_add, coeff_mapCoeffs, mul_assoc, coeff_C_mul,
      coeff_C_mul, h1, coeff_derivative]
    ring
  set S : F[X] := R - C (A * d) * P with hS
  have hSc : ∀ j, S.coeff j = (P.coeff j)′ + A * ((j : F) * P.coeff j)
      + B * (P.coeff (j + 1) * ((j : F) + 1)) - A * d * P.coeff j := by
    intro j; rw [hS, coeff_sub, hcoeff, coeff_C_mul]
  have hSdeg : S.natDegree < d := by
    have hle : S.natDegree ≤ d - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hN' : d ≤ N := by omega
      rw [hSc, coeff_eq_zero_of_natDegree_lt (by omega : d < N + 1)]
      rcases hN'.eq_or_lt with h | h
      · subst h
        rw [hmon.coeff_natDegree]; simp
      · rw [coeff_eq_zero_of_natDegree_lt h]; simp
    omega
  have hdvd : P ∣ S := dvd_sub (minpoly.dvd F w hR) (dvd_mul_left _ _)
  have hS0 : S = 0 := eq_zero_of_dvd_of_natDegree_lt hdvd hSdeg
  have h1 := hSc (d - 1)
  rw [hS0, coeff_zero, Nat.sub_add_cancel hdpos, hmon.coeff_natDegree] at h1
  have hd0 : (d : F) ≠ 0 := by exact_mod_cast hdpos.ne'
  refine ⟨-P.coeff (d - 1) / d, ?_⟩
  have hcast : ((d - 1 : ℕ) : F) + 1 = d := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
  rw [hcast] at h1
  have hder : (-P.coeff (d - 1) / d)′ = -(P.coeff (d - 1))′ / d := by
    rw [div_eq_mul_inv, div_eq_mul_inv, Derivation.leibniz, show ((d : F)⁻¹)′ = 0 by
      rw [show ((d : F))⁻¹ = (((d : ℚ))⁻¹ : ℚ) by push_cast; rfl]; exact derivation_ratCast _ _]
    simp; ring
  have hcd : ((d - 1 : ℕ) : F) = d - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
  rw [hcd] at h1
  have hp : (P.coeff (d - 1))′ = A * P.coeff (d - 1) - B * d := by linear_combination -h1
  rw [hder, hp]
  field_simp
  ring

/-! ## Lemma D: the special polynomials of `Dt = α t + β t^(n+1)` -/

omit [CharZero F] in
/-- In any differential `F`-algebra, a root `r` of a special `p` has `r′ = η(r)` when
`p′(r) ≠ 0`. -/
theorem deriv_root_of_special {R : Type*} [Field R] [Differential R] [Algebra F R]
    [DifferentialAlgebra F R] {v p : F[X]} {r : R} (hr : aeval r p = 0)
    (hsep : aeval r (derivative p) ≠ 0) (hsp : p ∣ implicitDeriv v p) :
    r′ = aeval r v := by
  have h0 : (aeval r p)′ = 0 := by rw [hr]; simp
  rw [deriv_aeval_eq] at h0
  obtain ⟨q, hq⟩ := hsp
  have h1 : aeval r (implicitDeriv v p) = 0 := by rw [hq, map_mul, hr, zero_mul]
  simp only [implicitDeriv, Derivation.add_apply, Derivation.smul_apply,
    Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, map_add, map_mul] at h1
  have : aeval r (derivative p) * (r′ - aeval r v) = 0 := by linear_combination h0 - h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hsep)

/-- **Lemma D (special classification).** Let `Dt = α t + β t^(n+1)` over `F`, `n ≥ 1`, and
`b ∈ F` with `b′ = −nαb − nβ` (`s = b` solves `s′ = −nα s − nβ`, the equation of `s = t^(−n)`).
Suppose no nonzero `f ∈ F` has `f′ = N·(−nα)·f` for `N ≥ 1` (for `F = ℚ(x)` and the
radicand `aθ + b`, `−nα = a′/a + 1`, and this is "no `(aθ)^N` in `ℚ(x)`").
Then every monic irreducible special `p ≠ X` divides `1 − b·Xⁿ`. -/
theorem special_dvd {α β b : F} {n : ℕ} (hn : 0 < n)
    (hb : b′ = -(n : F) * α * b - n * β)
    (hexp : ∀ N : ℕ, 0 < N → ∀ f : F, f′ = (N : F) * (-(n : F) * α) * f → f = 0)
    {p : F[X]} (hirr : Irreducible p) (hmon : p.Monic) (hX : p ≠ X)
    (hsp : p ∣ implicitDeriv (bernoulliEta α β n) p) :
    p ∣ 1 - C b * X ^ n := by
  have : Fact (Irreducible p) := ⟨hirr⟩
  have : Fact p.Monic := ⟨hmon⟩
  set r : AdjoinRoot p := AdjoinRoot.root p
  have hr : aeval r p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hsep : aeval r (derivative p) ≠ 0 := by
    rw [AdjoinRoot.aeval_eq, Ne, AdjoinRoot.mk_eq_zero]
    have hpos : 0 < p.natDegree := hirr.natDegree_pos
    apply not_dvd_of_natDegree_lt
    · intro h0
      have := (derivative_eq_zero).1 h0
      omega
    · exact natDegree_derivative_lt (by omega)
  have hr' : r′ = aeval r (bernoulliEta α β n) := deriv_root_of_special hr hsep hsp
  have hr0 : r ≠ 0 := by
    intro h
    have hdX : p ∣ X := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_X]; exact h
    exact hX (eq_of_monic_of_dvd_of_natDegree_le hmon monic_X hdX
      (by rw [natDegree_X]; exact hirr.natDegree_pos)).symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set ι := algebraMap F (AdjoinRoot p)
  have hr'' : r′ = ι α * r + ι β * r ^ (m + 2) := by
    rw [hr']; simp [bernoulliEta, ι]
  have hrn : r ^ (m + 1) ≠ 0 := pow_ne_zero _ hr0
  set s : AdjoinRoot p := (r ^ (m + 1))⁻¹ with hsdef
  have hs : s * r ^ (m + 1) = 1 := inv_mul_cancel₀ hrn
  have hD : (r ^ (m + 1))′ = ((m + 1 : ℕ) : AdjoinRoot p) * r ^ m * r′ := by
    rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring
  have hs' : s′ = -((m + 1 : ℕ) : AdjoinRoot p) * ι α * s - ((m + 1 : ℕ) : AdjoinRoot p) * ι β := by
    have h1 : (s * r ^ (m + 1))′ = 0 := by rw [hs]; simp
    rw [Derivation.leibniz, hD, hr'', smul_eq_mul, smul_eq_mul] at h1
    have h2 : r ^ (m + 1) * (s′ + ((m + 1 : ℕ) : AdjoinRoot p) * ι α * s
        + ((m + 1 : ℕ) : AdjoinRoot p) * ι β) = 0 := by
      linear_combination h1 - ((m + 1 : ℕ) : AdjoinRoot p) * ι β * r ^ (m + 1) * hs
    have := (mul_eq_zero.mp h2).resolve_left hrn
    linear_combination this
  set z := s - ι b with hzdef
  have hz' : z′ = ι (-((m + 1 : ℕ) : F) * α) * z := by
    have hb' : (ι b)′ = ι (b′) := (algebraMap.coe_deriv b).symm
    rw [hzdef, Derivation.map_sub, hs', hb', hb]
    simp [ι, map_mul, map_neg, map_sub, map_natCast]
    ring
  by_contra hndvd
  have hz0 : z ≠ 0 := by
    intro hz
    apply hndvd
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    have hsb : s = ι b := sub_eq_zero.mp hz
    have : ι b * r ^ (m + 1) = 1 := hsb ▸ hs
    simp [ι] at this ⊢
    linear_combination -this
  haveI : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  obtain ⟨d, hd, f, hf0, hf⟩ := exists_of_alg_hyperexp (IsIntegral.of_finite F z) hz0 hz'
  exact hf0 (hexp d hd f (by rw [hf]))

/-- **Lemma D′** (B2′): if `s′ = −nα·s − nβ` has no solution in `F`, no monic irreducible `p ≠ X`
is special (Lemma A′ on `s = r⁻ⁿ` in `AdjoinRoot p`). -/
theorem special_false_of_no_sol {α β : F} {n : ℕ} (hn : 0 < n)
    (hno : ∀ s : F, s′ ≠ -(n : F) * α * s - n * β)
    {p : F[X]} (hirr : Irreducible p) (hmon : p.Monic) (hX : p ≠ X)
    (hsp : p ∣ implicitDeriv (bernoulliEta α β n) p) :
    False := by
  have : Fact (Irreducible p) := ⟨hirr⟩
  have : Fact p.Monic := ⟨hmon⟩
  set r : AdjoinRoot p := AdjoinRoot.root p
  have hr : aeval r p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hsep : aeval r (derivative p) ≠ 0 := by
    rw [AdjoinRoot.aeval_eq, Ne, AdjoinRoot.mk_eq_zero]
    have hpos : 0 < p.natDegree := hirr.natDegree_pos
    apply not_dvd_of_natDegree_lt
    · intro h0
      have := (derivative_eq_zero).1 h0
      omega
    · exact natDegree_derivative_lt (by omega)
  have hr' : r′ = aeval r (bernoulliEta α β n) := deriv_root_of_special hr hsep hsp
  have hr0 : r ≠ 0 := by
    intro h
    have hdX : p ∣ X := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_X]; exact h
    exact hX (eq_of_monic_of_dvd_of_natDegree_le hmon monic_X hdX
      (by rw [natDegree_X]; exact hirr.natDegree_pos)).symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set ι := algebraMap F (AdjoinRoot p)
  have hr'' : r′ = ι α * r + ι β * r ^ (m + 2) := by
    rw [hr']; simp [bernoulliEta, ι]
  have hrn : r ^ (m + 1) ≠ 0 := pow_ne_zero _ hr0
  set s : AdjoinRoot p := (r ^ (m + 1))⁻¹ with hsdef
  have hs : s * r ^ (m + 1) = 1 := inv_mul_cancel₀ hrn
  have hD : (r ^ (m + 1))′ = ((m + 1 : ℕ) : AdjoinRoot p) * r ^ m * r′ := by
    rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring
  have hs' : s′ = -((m + 1 : ℕ) : AdjoinRoot p) * ι α * s - ((m + 1 : ℕ) : AdjoinRoot p) * ι β := by
    have h1 : (s * r ^ (m + 1))′ = 0 := by rw [hs]; simp
    rw [Derivation.leibniz, hD, hr'', smul_eq_mul, smul_eq_mul] at h1
    have h2 : r ^ (m + 1) * (s′ + ((m + 1 : ℕ) : AdjoinRoot p) * ι α * s
        + ((m + 1 : ℕ) : AdjoinRoot p) * ι β) = 0 := by
      linear_combination h1 - ((m + 1 : ℕ) : AdjoinRoot p) * ι β * r ^ (m + 1) * hs
    have := (mul_eq_zero.mp h2).resolve_left hrn
    linear_combination this
  haveI : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  obtain ⟨s0, hs0⟩ := exists_sol_of_alg_affine (IsIntegral.of_finite F s)
    (A := -((m + 1 : ℕ) : F) * α) (B := -((m + 1 : ℕ) : F) * β)
    (by rw [hs']; simp [ι, map_mul, map_neg, map_natCast]; ring)
  exact hno s0 (by rw [hs0]; ring)

/-- An irreducible factor of `1 − b·Xⁿ` (`b ≠ 0`, `n ≥ 1`, char 0) is a simple factor. -/
theorem simple_factor {b : F} {n : ℕ} (hn : 0 < n) (hb0 : b ≠ 0) {p h : F[X]}
    (hirr : Irreducible p) (hg : 1 - C b * X ^ n = p * h) : ¬ p ∣ h := by
  rintro ⟨h', hh'⟩
  have hd : p ∣ derivative (1 - C b * X ^ n) := by
    rw [hg, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (hh' ▸ dvd_mul_right p h') _) (dvd_mul_right p _)
  have hder : derivative (1 - C b * X ^ n) = C (-(b * n)) * X ^ (n - 1) := by
    simp [derivative_X_pow]; ring
  rw [hder] at hd
  have hunit : IsUnit (C (-(b * (n : F)))) := by
    apply isUnit_C.mpr
    exact (neg_ne_zero.mpr (mul_ne_zero hb0 (by exact_mod_cast hn.ne'))).isUnit
  have hpX : p ∣ X := hirr.prime.dvd_of_dvd_pow ((hunit.dvd_mul_left).mp hd)
  have h1 : p ∣ 1 := by
    have hpg : p ∣ 1 - C b * X ^ n := ⟨h, hg⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : (1 : F[X]) = (1 - C b * X ^ (m + 1)) + C b * X ^ m * X := by ring
    rw [this]; exact dvd_add hpg (dvd_mul_of_dvd_right hpX _)
  exact hirr.not_isUnit (isUnit_of_dvd_one h1)

/-- `D(1 − b Xⁿ) = nβ Xⁿ (1 − b Xⁿ)` when `b′ = −nαb − nβ`: `1 − b tⁿ` is special. -/
theorem implicitDeriv_g {α β b : F} {m : ℕ}
    (hb : b′ = -((m + 1 : ℕ) : F) * α * b - ((m + 1 : ℕ) : F) * β) :
    implicitDeriv (bernoulliEta α β (m + 1)) (1 - C b * X ^ (m + 1)) =
      C (((m + 1 : ℕ) : F) * β) * X ^ (m + 1) * (1 - C b * X ^ (m + 1)) := by
  simp only [implicitDeriv, bernoulliEta, Derivation.add_apply, Derivation.smul_apply,
    Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, map_sub, map_one,
    Derivation.map_one_eq_zero, Derivation.leibniz, mapCoeffs_C, Derivation.leibniz_pow,
    mapCoeffs_X, smul_zero, derivative_one, derivative_mul, derivative_C, derivative_X_pow,
    hb, map_mul, map_neg, map_natCast, derivative_X, nsmul_eq_mul, smul_eq_mul]
  rw [Nat.add_sub_cancel]
  ring

/-- **Lemma E (core): no cancellation at a special factor of `1 − b tⁿ`.**
Let `p` be monic irreducible with `p ∣ 1 − b Xⁿ`, so `p` is special: `Dp = λ p`.
If `p ∤ w` and `k ≥ 1`, then `p ∤ Dw − k λ w`. Hence `D(w/pᵏ) = (Dw − kλw)/pᵏ` has a pole
of order exactly `k` at `p`: an integrand without a pole at `p` (at `θ = 0`) has no `v`
with a pole there. Same hypothesis `hexp` as Lemma D. -/
theorem no_cancel_at_special {α β b : F} {m : ℕ}
    (hb : b′ = -((m + 1 : ℕ) : F) * α * b - ((m + 1 : ℕ) : F) * β)
    (hexp : ∀ N : ℕ, 0 < N → ∀ f : F, f′ = (N : F) * (-((m + 1 : ℕ) : F) * α) * f → f = 0)
    {p h lam w : F[X]} (hirr : Irreducible p) (hmon : p.Monic)
    (hg : 1 - C b * X ^ (m + 1) = p * h) (hph : ¬ p ∣ h)
    (hlam : implicitDeriv (bernoulliEta α β (m + 1)) p = lam * p)
    (hw : ¬ p ∣ w) {k : ℕ} (hk : 0 < k) :
    ¬ p ∣ implicitDeriv (bernoulliEta α β (m + 1)) w - C (k : F) * lam * w := by
  intro hdvd
  have : Fact (Irreducible p) := ⟨hirr⟩
  have : Fact p.Monic := ⟨hmon⟩
  set r : AdjoinRoot p := AdjoinRoot.root p
  set ι := algebraMap F (AdjoinRoot p)
  set D := implicitDeriv (bernoulliEta α β (m + 1))
  have ev : ∀ q : F[X], aeval r q = 0 ↔ p ∣ q := fun q => by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have hr : aeval r p = 0 := (ev p).2 dvd_rfl
  have hsep : aeval r (derivative p) ≠ 0 := by
    rw [Ne, ev]
    have hpos : 0 < p.natDegree := hirr.natDegree_pos
    apply not_dvd_of_natDegree_lt
    · intro h0
      have := (derivative_eq_zero).1 h0
      omega
    · exact natDegree_derivative_lt (by omega)
  have hsp : p ∣ D p := ⟨lam, by rw [hlam, mul_comm]⟩
  have hr' : r′ = aeval r (bernoulliEta α β (m + 1)) := deriv_root_of_special hr hsep hsp
  have hev : ∀ q : F[X], (aeval r q)′ = aeval r (D q) := fun q =>
    deriv_aeval_eq_implicitDeriv r _ hr' q
  -- r^(m+1) * b = 1
  have hrb : ι b * r ^ (m + 1) = 1 := by
    have := (ev (1 - C b * X ^ (m + 1))).2 ⟨h, hg⟩
    simp [ι] at this ⊢; linear_combination -this
  -- the identity D h = (nβ Xⁿ − λ) h, from D g = nβ Xⁿ g and g = p h
  have hDh : p * D h = p * ((C (((m + 1 : ℕ) : F) * β) * X ^ (m + 1) - lam) * h) := by
    have h1 := implicitDeriv_g (α := α) (β := β) (b := b) hb
    rw [hg, Derivation.leibniz, hlam, smul_eq_mul, smul_eq_mul] at h1
    linear_combination h1
  have hDh' : D h = (C (((m + 1 : ℕ) : F) * β) * X ^ (m + 1) - lam) * h :=
    mul_left_cancel₀ hirr.ne_zero hDh
  set W0 := aeval r w
  set H := aeval r h
  set L := aeval r lam
  have hW0 : W0 ≠ 0 := fun h0 => hw ((ev w).1 h0)
  have hH : H ≠ 0 := fun h0 => hph ((ev h).1 h0)
  have hW0' : W0′ = (k : AdjoinRoot p) * L * W0 := by
    have := (ev _).2 hdvd
    simp only [map_sub, map_mul, aeval_C] at this
    rw [hev w]; simp [ι] at this; linear_combination this
  have hH' : H′ = (((m + 1 : ℕ) : AdjoinRoot p) * ι β * r ^ (m + 1) - L) * H := by
    rw [hev h, hDh']; simp [ι, H, L]
  -- z := W0 * H^k * b^k satisfies z′ = k(−nα) z
  set z := W0 * H ^ k * ι b ^ k with hzdef
  have hz0 : z ≠ 0 := by
    have hb0 : ι b ≠ 0 := by intro h0; rw [h0, zero_mul] at hrb; exact zero_ne_one hrb
    exact mul_ne_zero (mul_ne_zero hW0 (pow_ne_zero _ hH)) (pow_ne_zero _ hb0)
  have hbD : (ι b)′ = ι (b′) := (algebraMap.coe_deriv b).symm
  have hz' : z′ = ι ((k : F) * (-((m + 1 : ℕ) : F) * α)) * z := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hzdef, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.leibniz_pow, hW0', hH', hbD, hb]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_mul, map_neg, map_sub,
      map_natCast, ι] at *
    linear_combination (((j + 1 : ℕ) : AdjoinRoot p) * ((m + 1 : ℕ) : AdjoinRoot p) *
      (algebraMap F (AdjoinRoot p)) β * W0 * H ^ (j + 1) * (algebraMap F (AdjoinRoot p)) b ^ j)
      * hrb
  have : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  obtain ⟨d, hd, f, hf0, hf⟩ := exists_of_alg_hyperexp (IsIntegral.of_finite F z) hz0 hz'
  exact hf0 (hexp (d * k) (Nat.mul_pos hd hk) f (by rw [hf]; push_cast; ring))

/-! ## Lemma C: `hexp` holds over `ℚ(x)` (polynomial core) -/

/-- **Lemma C (core).** Over any field, `P′Q − PQ′ = c·P·Q` with `c ≠ 0`, `Q ≠ 0` forces `P = 0`.
So no nonzero `g = P/Q ∈ K₀(x)` has `g′ = c·g` (`d/dx`, `c ≠ 0` constant). For the radicand
`aθ + b` (`a ∈ ℚ(x)ˣ`), `f′ = N(a′/a + 1) f` gives `g = f/aᴺ` with `g′ = N g`, so `hexp` of
Lemmas D–E holds with `F = ℚ(x)`, `−nα = a′/a + 1`. (The glue to `RatFunc` and the repo's
`ratDeriv` is routine and not done in this scratch file.) -/
theorem eq_zero_of_wronskian_eq {K₀ : Type*} [Field K₀] {P Q : K₀[X]} {c : K₀} (hc : c ≠ 0)
    (hQ : Q ≠ 0) (h : derivative P * Q - P * derivative Q = C c * P * Q) : P = 0 := by
  by_contra hP
  set dP := P.natDegree
  set dQ := Q.natDegree
  have h1 : (derivative P * Q).coeff (dP + dQ) = 0 := by
    rw [coeff_mul_add_eq_of_natDegree_le (df := dP) (dg := dQ)
      (by have := natDegree_derivative_le P; omega) le_rfl, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : dP < dP + 1), zero_mul, zero_mul]
  have h2 : (P * derivative Q).coeff (dP + dQ) = 0 := by
    rw [coeff_mul_add_eq_of_natDegree_le (df := dP) (dg := dQ) le_rfl
      (by have := natDegree_derivative_le Q; omega), coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : dQ < dQ + 1), zero_mul, mul_zero]
  have h3 : (C c * P * Q).coeff (dP + dQ) = c * P.leadingCoeff * Q.leadingCoeff := by
    rw [mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]; simp only [leadingCoeff]; ring
  have := congrArg (fun R => R.coeff (dP + dQ)) h
  simp only [coeff_sub, h1, h2, h3, sub_zero] at this
  exact mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.2 hP)) (leadingCoeff_ne_zero.2 hQ)
    this.symm


end Core

open Risch CompPoly
open scoped Differential

universe u

section Bernoulli

open Polynomial

variable {K : Type u} [Field K] [CharZero K] [Differential K]

/-- **B2 (Lemma D; proved in the spike, `AlgExp.lean` `special_dvd`).** If `b` solves
`b′ = −nαb − nβ` and (F3) holds, every monic irreducible special `p ≠ t` divides `1 − b·tⁿ`. -/
theorem bernoulli_specialSupport {α β b : K} {n : ℕ} (hn : 0 < n)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n) :
    SpecialSupport (bernoulliEta α β n) (1 - C b * X ^ n) := by
  intro p hmon hirr hX hsp
  exact Core.special_dvd hn hb hexp hirr hmon hX hsp

/-- **B2′ (Lemma D′).** If `s′ = −nα·s − nβ` has no solution in `K`, `t` is the only monic
irreducible special. (An algebraic solution `s` gives `−p_{d−1}/d ∈ K`, a solution: Lemma A′.) -/
theorem bernoulli_special_eq_X {α β : K} {n : ℕ} (hn : 0 < n)
    (hno : ∀ s : K, s′ ≠ -(n : K) * α * s - n * β) :
    SpecialSupport (bernoulliEta α β n) 1 := by
  intro p hmon hirr hX hsp
  exact (Core.special_false_of_no_sol hn hno hirr hmon hX hsp).elim

/-- **B3 (Lemma E; core proved in the spike, `no_cancel_at_special`).** No cancellation at the
factors of `1 − b·tⁿ`. -/
theorem bernoulli_noCancel {α β b : K} {n : ℕ} (hn : 0 < n) (hb0 : b ≠ 0)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n)
    (p : K[X]) (hmon : p.Monic) (hirr : Irreducible p) (hp : p ∣ 1 - C b * X ^ n) :
    NoCancelAt (bernoulliEta α β n) p := by
  intro lam w hlam hw k hk
  obtain ⟨h, hg⟩ := hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Core.no_cancel_at_special hb hexp hirr hmon hg (Core.simple_factor hn hb0 hirr hg)
    hlam hw hk

end Bernoulli

end Risch.NLM
