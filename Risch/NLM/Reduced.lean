import Risch.NLM.Special
import Risch.Monomial.AnyConstants
import Risch.Monomial.Converse
import Risch.Monomial.Valuation
import Risch.Monomial.ResidueCriterion

/-!
# ADR 0028 stage X2: the reduced form (G1), Theorem NL for Bernoulli monomials (B4), closure (B5)

Appendix A's statements verbatim. B5 by H7 (`liouville_anyConstants`) and H8
(`hasElementaryIntegral_of_liouville`), as the re-review's L-1′ proposed. G1 by H7, then
Bronstein SI-I Thm 5.7.1's argument at normal places (as `Risch.reduced_integral_form`), and N3 at
special places through `Core.valuation_le_one_of_noCancel` (a residue argument in `AdjoinRoot q`).
B4 by G1 with `S = 1 − b·tⁿ` (B2, B3), the factorization `uᵢ = κ·tᵃ·Sᵇ`, `S′/S = nβtⁿ =
n(t′/t − α)`, and H7 on `α` (`hα`) then H8 for `w`; (⇐) by H7 on `w` and H8.
-/

namespace Risch.NLM

namespace Core


open Risch Polynomial IsDedekindDomain WithZero Differential
open scoped Differential

variable {K : Type*} [Field K] [CharZero K] [Differential K] (η : K[X])

local notation "Δ" => monomialDerivation (algebraMap K[X] (RatFunc K) η)

/-- The residue step: for a special monic irreducible `q` with `Dq = λq` and N3 at `q`, and
`a, b` prime to `q`, `q ∤ Da·b − a·Db − k·λ·a·b` (`k ≥ 1`). -/
theorem not_dvd_wronskian_of_noCancel {q lam a b : K[X]} (hq : Irreducible q) (hmon : q.Monic)
    (hlam : implicitDeriv η q = lam * q) (hnc : NoCancelAt η q) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b)
    {k : ℕ} (hk : 0 < k) :
    ¬ q ∣ implicitDeriv η a * b - a * implicitDeriv η b - C (k : K) * lam * a * b := by
  intro hN
  have : Fact (Irreducible q) := ⟨hq⟩
  have : Fact q.Monic := ⟨hmon⟩
  set r : AdjoinRoot q := AdjoinRoot.root q
  have ev : ∀ g : K[X], aeval r g = 0 ↔ q ∣ g := fun g => by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have hr : aeval r q = 0 := (ev q).2 dvd_rfl
  have hsep : aeval r (derivative q) ≠ 0 := by
    rw [Ne, ev]
    have hpos : 0 < q.natDegree := hq.natDegree_pos
    apply not_dvd_of_natDegree_lt
    · intro h0
      have := (derivative_eq_zero).1 h0
      omega
    · exact natDegree_derivative_lt (by omega)
  have hsp : q ∣ implicitDeriv η q := ⟨lam, by rw [hlam, mul_comm]⟩
  have hr' : r′ = aeval r η := Core.deriv_root_of_special hr hsep hsp
  have hev : ∀ g : K[X], (aeval r g)′ = aeval r (implicitDeriv η g) := fun g =>
    deriv_aeval_eq_implicitDeriv r _ hr' g
  have ha0 : aeval r a ≠ 0 := fun h0 => ha ((ev a).1 h0)
  have hb0 : aeval r b ≠ 0 := fun h0 => hb ((ev b).1 h0)
  -- the residue W = a(r)/b(r), a polynomial w with w(r) = W
  obtain ⟨w, hw⟩ := AdjoinRoot.mk_surjective (aeval r a / aeval r b)
  have hwr : aeval r w = aeval r a / aeval r b := by rw [AdjoinRoot.aeval_eq]; exact hw
  have hw0 : ¬ q ∣ w := fun hd => by
    have := (ev w).2 hd
    rw [hwr] at this
    exact div_ne_zero ha0 hb0 this
  apply hnc lam w hlam hw0 k hk
  rw [← ev]
  have hN' := (ev _).2 hN
  simp only [map_sub, map_mul, aeval_C, ← hev] at hN' ⊢
  rw [hwr, Derivation.leibniz_div]
  simp only [smul_eq_mul] at hN' ⊢
  field_simp
  linear_combination hN'

/-- **N3 ⇒ no pole.** At a special monic irreducible `q` (`Dq = λq`) with no cancellation (N3), an
`x` whose derivative has no pole at `q` has no pole there: a pole of order `k ≥ 1` gives
`ν(Δx) = exp k`. -/
theorem valuation_le_one_of_noCancel {q lam : K[X]} (hq : Irreducible q) (hmon : q.Monic)
    (hlam : implicitDeriv η q = lam * q) (hnc : NoCancelAt η q) {x : RatFunc K}
    (hx : valuationAt hq (Δ x) ≤ 1) : valuationAt hq x ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  have hx0 : x ≠ 0 := by rintro rfl; simp at hgt
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hq hx0
  have he' : 0 < -e := by
    rw [he, ← exp_zero, exp_lt_exp] at hgt; omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -e := ⟨(-e).toNat, Int.toNat_of_nonneg he'.le⟩
  have hkpos : 0 < k := by omega
  set P := algebraMap K[X] (RatFunc K) q with hPdef
  have hP0 : P ≠ 0 := RatFunc.algebraMap_ne_zero hq.ne_zero
  have hνP : valuationAt hq P = exp (-1 : ℤ) := valuation_algebraMap_self hq
  set h := x * P ^ k with hh
  have hνh : valuationAt hq h = 1 := by
    rw [hh, map_mul, map_pow, he, hνP, ← exp_nsmul, ← exp_add, exp_eq_one]
    simp only [nsmul_eq_mul]; push_cast; omega
  have hxh : x = h / P ^ k := by rw [hh, mul_div_cancel_right₀ _ (pow_ne_zero _ hP0)]
  set Λ := algebraMap K[X] (RatFunc K) lam with hΛ
  have hΔP : Δ P = Λ * P := by
    rw [hPdef, monomialDerivation_algebraMap_eq_implicitDeriv, hlam, map_mul]
  have key : Δ x * P ^ k = Δ h - (k : RatFunc K) * Λ * h := by
    rw [hxh, Derivation.leibniz_div, Derivation.leibniz_pow, hΔP]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  -- `h = a/b` with `a`, `b` prime to `q`
  set a := h.num
  set b := h.denom
  have hb0 : (algebraMap K[X] (RatFunc K) b) ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero h)
  have hab : h = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
    (RatFunc.num_div_denom h).symm
  have hqb : ¬ q ∣ b := (valuation_le_one_iff hq h).mp hνh.le
  have hqa : ¬ q ∣ a := fun hqa => by
    have h1 := (valuation_algebraMap_lt_one_iff hq a).mpr hqa
    have h2 := (valuation_algebraMap_eq_one_iff hq b).mpr hqb
    have : valuationAt hq h < 1 := by
      rw [hab, map_div₀, h2, div_one]; exact h1
    rw [hνh] at this; exact lt_irrefl _ this
  set N := implicitDeriv η a * b - a * implicitDeriv η b - C (k : K) * lam * a * b
  have hN : Δ h - (k : RatFunc K) * Λ * h =
      algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) (b ^ 2) := by
    rw [hab, Derivation.leibniz_div, monomialDerivation_algebraMap_eq_implicitDeriv,
      monomialDerivation_algebraMap_eq_implicitDeriv]
    simp only [smul_eq_mul, N, map_sub, map_mul, map_pow, hΛ, map_natCast,
      show algebraMap K[X] (RatFunc K) (C (k : K)) = (k : RatFunc K) by simp]
    field_simp
  have hνN : valuationAt hq (Δ h - (k : RatFunc K) * Λ * h) = 1 := by
    rw [hN, map_div₀, (valuation_algebraMap_eq_one_iff hq N).mpr
      (not_dvd_wronskian_of_noCancel η hq hmon hlam hnc hqa hqb hkpos),
      (valuation_algebraMap_eq_one_iff hq (b ^ 2)).mpr
        (fun hd => hqb (hq.prime.dvd_of_dvd_pow hd)), div_one]
  have hmul := congrArg (valuationAt hq) key
  rw [map_mul, map_pow, hνP, hνN, ← exp_nsmul] at hmul
  have : valuationAt hq (Δ x) = exp (k : ℤ) := by
    rw [eq_inv_of_mul_eq_one_left hmul, ← exp_neg]; congr 1; simp
  rw [this, ← exp_zero, exp_le_exp] at hx
  omega

/-- `valuationAt` depends only on the prime ideal: associated irreducibles give the same one. -/
theorem valuationAt_eq_of_associated {p p' : K[X]} (hp : Irreducible p) (hp' : Irreducible p')
    (h : Associated p p') : valuationAt hp = valuationAt hp' := by
  have : heightOneOfIrreducible hp = heightOneOfIrreducible hp' := by
    ext1
    simp only [heightOneOfIrreducible]
    exact Ideal.span_singleton_eq_span_singleton.mpr h
  simp only [valuationAt, this]

/-- At a special irreducible `q` (`Dq = λq`), a logarithmic derivative has no pole. -/
theorem valuation_logDeriv_le_one_of_special {q lam : K[X]} (hq : Irreducible q)
    (hlam : implicitDeriv η q = lam * q) (u : RatFunc K) :
    valuationAt hq (Δ u / u) ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hq hu
  have h1 := valuation_logDeriv_sub_le_one hq η hu he
  have hΔP : Δ (algebraMap K[X] (RatFunc K) q) / algebraMap K[X] (RatFunc K) q =
      algebraMap K[X] (RatFunc K) lam := by
    rw [monomialDerivation_algebraMap_eq_implicitDeriv, hlam, map_mul,
      mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hq.ne_zero)]
  rw [hΔP] at h1
  have h2 : valuationAt hq ((e : RatFunc K) * algebraMap K[X] (RatFunc K) lam) ≤ 1 := by
    rw [map_mul]
    have : (e : RatFunc K) = algebraMap K (RatFunc K) (e : K) := by simp
    rw [this]
    exact mul_le_one' (valuationAt_algebraMap_le_one hq _) (valuation_algebraMap_le_one hq _)
  have := (Valuation.map_add _ (Δ u / u - (e : RatFunc K) * algebraMap K[X] (RatFunc K) lam)
    ((e : RatFunc K) * algebraMap K[X] (RatFunc K) lam)).trans (max_le h1 h2)
  simpa using this



open Risch Polynomial Differential
open scoped Differential

variable {K : Type*} [Field K] [CharZero K] [Differential K]

/-- Divisors of `(X·S)^N`, `S` irreducible and not associated to `X`: `C κ · Xᵃ · Sᵇ`. -/
theorem dvd_X_mul_pow {S u : K[X]} (hS : Irreducible S) {N : ℕ} (h : u ∣ (X * S) ^ N) :
    ∃ (κ : K) (a b : ℕ), κ ≠ 0 ∧ u = C κ * X ^ a * S ^ b := by
  rw [mul_pow] at h
  obtain ⟨u₁, u₂, h₁, h₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨a, -, ha⟩ := (dvd_prime_pow prime_X N).mp h₁
  obtain ⟨b, -, hb⟩ := (dvd_prime_pow hS.prime N).mp h₂
  obtain ⟨e₁, he₁⟩ := ha.symm
  obtain ⟨e₂, he₂⟩ := hb.symm
  obtain ⟨r₁, hr₁, hr₁e⟩ := Polynomial.isUnit_iff.mp e₁.isUnit
  obtain ⟨r₂, hr₂, hr₂e⟩ := Polynomial.isUnit_iff.mp e₂.isUnit
  refine ⟨r₁ * r₂, a, b, mul_ne_zero hr₁.ne_zero hr₂.ne_zero, ?_⟩
  rw [← he₁, ← he₂, ← hr₁e, ← hr₂e, C_mul]
  ring

variable {α β b : K} {n : ℕ}

local notation "M" => MonomialExt K (bernoulliEta α β n)

theorem t_ne_zero : (MonomialExt.t : M) ≠ 0 := fun h => by
  have := (MonomialExt.transcendental_t (K := K) (η := bernoulliEta α β n))
  rw [h] at this
  exact this (isAlgebraic_zero)

theorem aeval_t_ne_zero {p : K[X]} (hp : p ≠ 0) : aeval (MonomialExt.t : M) p ≠ 0 := fun h =>
  MonomialExt.transcendental_t (K := K) (η := bernoulliEta α β n) ⟨p, hp, h⟩

/-- `t′/t = α + β·tⁿ`. -/
theorem logDeriv_t :
    Differential.logDeriv (MonomialExt.t : M) =
      algebraMap K M α + algebraMap K M β * MonomialExt.t ^ n := by
  rw [Differential.logDeriv, MonomialExt.deriv_t, div_eq_iff t_ne_zero, bernoulliEta, map_add,
    map_mul, map_mul, aeval_C, aeval_C, map_pow, aeval_X]
  ring

/-- `S(t)′/S(t) = n·β·tⁿ` for `S = 1 − b·tⁿ` when `b′ = −nαb − nβ`. -/
theorem logDeriv_S (hn : 0 < n) (hb : b′ = -(n : K) * α * b - n * β) :
    Differential.logDeriv (aeval (MonomialExt.t : M) (1 - C b * X ^ n)) =
      algebraMap K M ((n : K) * β) * MonomialExt.t ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hS0 : (1 - C b * X ^ (m + 1) : K[X]) ≠ 0 := fun h => by
    have := congrArg (fun p : K[X] => p.coeff 0) h
    simp at this
  have hD := Core.implicitDeriv_g (α := α) (β := β) (b := b) (m := m) hb
  rw [Differential.logDeriv,
    deriv_aeval_eq_implicitDeriv _ _ (MonomialExt.deriv_t (bernoulliEta α β (m + 1))) _, hD]
  simp only [map_mul, aeval_C, map_pow, aeval_X]
  rw [mul_div_assoc, div_self (aeval_t_ne_zero hS0), mul_one]


end Core

open Risch CompPoly
open scoped Differential

universe u

section Generic

open Polynomial

variable {K : Type u} [Field K] [Differential K]

/-- **G1. The reduced form (any nonlinear monomial with classified specials).** Over a field
`K` whose constants contain an algebraically closed `C` that is all of `K(t)`'s constants: if
the specials are supported by `S` (N2) with no cancellation at `S`'s factors (N3), then a Laurent
`f` has an elementary integral (any constants) iff `f = v′ + Σ cᵢ·uᵢ′/uᵢ` with `v` Laurent,
`cᵢ ∈ C`, and every `uᵢ ∈ K[t]` a nonzero divisor of a power of `t·S`. (The proof is Bronstein
SI-I Thm 5.7.1's argument at normal places, generic in `η` in `Risch/Monomial/`, plus N3 at the
factors of `S`.) -/
theorem nl_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C K]
    {η : K[X]} (hη : IsNonlinear η)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
    (hC : ∀ y : MonomialExt K η, y′ = 0 → y ∈ (algebraMap C (MonomialExt K η)).range)
    {S : K[X]} (hS0 : S ≠ 0) (hS : SpecialSupport η S)
    (hnc : ∀ p : K[X], p.Monic → Irreducible p → p ∣ S → NoCancelAt η p)
    {f : MonomialExt K η} (hf : IsLaurent f) :
    HasElementaryIntegralAnyConstants (MonomialExt K η) f ↔
      ∃ v : MonomialExt K η, IsLaurent v ∧ ∃ (m : ℕ) (c : Fin m → C) (u : Fin m → K[X]),
        (∀ i, u i ≠ 0 ∧ ∃ N : ℕ, u i ∣ (X * S) ^ N) ∧
        f = v′ + ∑ i, algebraMap C (MonomialExt K η) (c i) *
          Differential.logDeriv (aeval (MonomialExt.t : MonomialExt K η) (u i)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  -- the constants of the model are the image of `C`, so they are algebraically closed
  have hmem : ∀ c : C, algebraMap C (MonomialExt K η) c ∈ Constants (MonomialExt K η) := fun c => by
    rw [mem_constants_iff, IsScalarTower.algebraMap_apply C K (MonomialExt K η), DifferentialAlgebra.deriv_algebraMap,
      hconst c, map_zero]
  have hCA : ConstantsAlgClosed (MonomialExt K η) := by
    let φ : C →+* Constants (MonomialExt K η) :=
      { toFun := fun c => ⟨_, hmem c⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    have hbij : Function.Bijective φ := by
      refine ⟨fun x y hxy => (algebraMap C (MonomialExt K η)).injective
        (congrArg Subtype.val hxy), fun y => ?_⟩
      obtain ⟨c, hc⟩ := hC y.1 y.2
      exact ⟨c, Subtype.ext hc⟩
    exact IsAlgClosed.of_ringEquiv C _ (RingEquiv.ofBijective φ hbij)
  constructor
  · intro hint
    obtain ⟨ι', _, c, hc, u', v, hfL⟩ := liouville_anyConstants hCA hint
    have hcK : ∀ i, ∃ c' : C, algebraMap C (MonomialExt K η) c' = c i := fun i => hC (c i) (hc i)
    choose c' hc'e using hcK
    set ck : ι' → K := fun i => algebraMap C K (c' i) with hck
    set Δ := monomialDerivation (algebraMap K[X] (RatFunc K) η) with hΔ
    let fR : RatFunc K := f
    let vR : RatFunc K := v
    let uR : ι' → RatFunc K := u'
    have hf' : fR = ∑ i, algebraMap K (RatFunc K) (ck i) * (Δ (uR i) / uR i) + Δ vR := by
      have e : ∀ i, c i = algebraMap K (MonomialExt K η) (ck i) := fun i => by
        rw [← hc'e i, hck, ← IsScalarTower.algebraMap_apply]
      have := hfL
      simp only [e, Differential.logDeriv] at this
      exact this
    have hΔv : Δ vR = fR - ∑ i, algebraMap K (RatFunc K) (ck i) * (Δ (uR i) / uR i) := by
      rw [hf']; ring
    -- `f` has no pole off `t`
    obtain ⟨s, p, hsp⟩ := hf
    have hfe : fR = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) X ^ s := by
      have hX0 : algebraMap K[X] (RatFunc K) X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
      have h1 : fR * algebraMap K[X] (RatFunc K) X ^ s = algebraMap K[X] (RatFunc K) p := by
        have := hsp
        rw [MonomialExt.aeval_t] at this
        exact this
      rw [← h1, mul_div_cancel_right₀ _ (pow_ne_zero _ hX0)]
    have hfq : ∀ q (hq : Irreducible q), ¬ q ∣ X → valuationAt hq fR ≤ 1 := fun q hq hqX => by
      rw [hfe, map_div₀, map_pow, (valuation_algebraMap_eq_one_iff hq X).mpr hqX, one_pow, div_one]
      exact valuation_algebraMap_le_one hq p
    -- `v` has no pole off `t`
    have hvq : ∀ q (hq : Irreducible q), ¬ q ∣ X → valuationAt hq vR ≤ 1 := fun q hq hqX => by
      by_cases hn : q ∣ Differential.implicitDeriv η q
      · have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
        set q' := q * Polynomial.C q.leadingCoeff⁻¹ with hq'def
        have hq'm : q'.Monic := monic_mul_leadingCoeff_inv hq.ne_zero
        have hassoc : Associated q q' :=
          associated_mul_unit_right q _ (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero hlc)))
        have hq' : Irreducible q' := hassoc.irreducible hq
        rw [Core.valuationAt_eq_of_associated hq hq' hassoc]
        have hu : Polynomial.C q.leadingCoeff * Polynomial.C q.leadingCoeff⁻¹ = (1 : K[X]) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1]
        obtain ⟨l, hl⟩ := hn
        have hDq' : Differential.implicitDeriv η q' = q' * (Polynomial.C q.leadingCoeff *
            (Polynomial.C (q.leadingCoeff⁻¹)′ + Polynomial.C q.leadingCoeff⁻¹ * l)) := by
          rw [hq'def, Derivation.leibniz, Differential.implicitDeriv_C, hl, smul_eq_mul, smul_eq_mul]
          linear_combination (-(q * (Polynomial.C (q.leadingCoeff⁻¹)′ +
            Polynomial.C q.leadingCoeff⁻¹ * l))) * hu
        have hsp' : IsSpecialPoly η q' := ⟨_, hDq'⟩
        have hlam : Differential.implicitDeriv η q' = (Polynomial.C q.leadingCoeff *
            (Polynomial.C (q.leadingCoeff⁻¹)′ + Polynomial.C q.leadingCoeff⁻¹ * l)) * q' := by
          rw [hDq', mul_comm]
        have hq'X : q' ≠ X := fun h => hqX (hassoc.dvd.trans (by rw [h]))
        have hq'S : q' ∣ S := hS q' hq'm hq' hq'X hsp'
        have hq'X' : ¬ q' ∣ X := fun h => hqX (hassoc.dvd_iff_dvd_left.mpr h)
        apply Core.valuation_le_one_of_noCancel η hq' hq'm hlam (hnc q' hq'm hq' hq'S)
        rw [hΔv]
        refine (Valuation.map_sub _ _ _).trans (max_le (hfq q' hq' hq'X') ?_)
        refine Valuation.map_sum_le _ fun i _ => ?_
        rw [map_mul]
        exact mul_le_one' (valuationAt_algebraMap_le_one hq' _)
          (Core.valuation_logDeriv_le_one_of_special η hq' hlam (uR i))
      · apply valuation_le_one_of_deriv_le η hq hn
        rw [hΔv]
        refine (Valuation.map_sub _ _ _).trans (max_le ((hfq q hq hqX).trans ?_)
          (valuation_sum_logDeriv_le hq hn ck uR))
        rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by norm_num)
    -- `v` is Laurent
    have hvL : IsLaurent v := by
      obtain ⟨a, k, hak⟩ := exists_eq_div_X_pow_of_valuation_le_one hvq
      refine ⟨k, a, ?_⟩
      rw [MonomialExt.aeval_t]
      have hX0 : algebraMap K[X] (RatFunc K) X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
      show vR * (RatFunc.X : RatFunc K) ^ k = _
      rw [hak, ← RatFunc.algebraMap_X, div_mul_cancel₀ _ (pow_ne_zero _ hX0)]
    -- group the logarithmic part over monic irreducibles
    obtain ⟨P, dd, hP, hdd, hsum⟩ := exists_sum_logDeriv_eq η ck uR
    have hdd0 := hdd (fun i => by simp only [hck]; exact hconst (c' i))
    have hnormal : ∀ p ∈ P, ¬ p ∣ Differential.implicitDeriv η p → ¬ p ∣ X → dd p = 0 :=
      fun p hpP hn hpX => by
        have hp := (hP p hpP).1
        refine eq_zero_of_valuation_sum_le_one η hp (hP p hpP).2 hn P hP hpP dd ?_
        have hfv : ∑ p ∈ P, algebraMap K (RatFunc K) (dd p) *
            (Δ (algebraMap K[X] (RatFunc K) p) / algebraMap K[X] (RatFunc K) p) = fR - Δ vR -
            algebraMap K (RatFunc K) (∑ x, ck x * Differential.logDeriv (uR x).num.leadingCoeff) := by
          rw [hf', hsum]; ring
        rw [hfv]
        refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le
          (hfq p hp hpX) (valuation_deriv_le_one hp η (hvq p hp hpX))))
          (valuationAt_algebraMap_le_one hp _))
    -- the coefficients are in `C`
    have hddC : ∀ p, ∃ e : C, algebraMap C K e = dd p := fun p => by
      obtain ⟨e, he⟩ := hC (algebraMap K (MonomialExt K η) (dd p))
        (by rw [DifferentialAlgebra.deriv_algebraMap, hdd0 p, map_zero])
      exact ⟨e, (algebraMap K (MonomialExt K η)).injective
        (by rw [← IsScalarTower.algebraMap_apply]; exact he)⟩
    choose ddC hddC using hddC
    -- the output
    let I := Finset.univ.filter fun i => (uR i).num.leadingCoeff ≠ 0
    let Ps := P.filter fun p => p ∣ Differential.implicitDeriv η p ∨ p ∣ X
    let L : List (C × K[X]) := (I.toList.map fun i => (c' i, Polynomial.C (uR i).num.leadingCoeff))
      ++ (Ps.toList.map fun p => (ddC p, p))
    refine ⟨v, hvL, L.length, fun i => (L.get i).1, fun i => (L.get i).2, ?_, ?_⟩
    · intro i
      show (L.get i).2 ≠ 0 ∧ ∃ N : ℕ, (L.get i).2 ∣ (X * S) ^ N
      have hmem := List.get_mem L i
      rcases List.mem_append.mp hmem with h | h
      · obtain ⟨j, hj, hji⟩ := List.mem_map.mp h
        rw [← hji]
        have hj' := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
        refine ⟨Polynomial.C_ne_zero.mpr hj', 1, ?_⟩
        exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hj')).dvd
      · obtain ⟨p, hp, hpi⟩ := List.mem_map.mp h
        rw [← hpi]
        have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
        have hpirr := (hP p hp'.1).1
        refine ⟨hpirr.ne_zero, 1, ?_⟩
        rw [pow_one]
        rcases hp'.2 with hsp | hpX
        · by_cases hpX : p ∣ X
          · exact dvd_mul_of_dvd_left hpX S
          · have hpne : p ≠ X := fun h => hpX (h ▸ dvd_rfl)
            exact dvd_mul_of_dvd_right (hS p (hP p hp'.1).2 hpirr hpne hsp) X
        · exact dvd_mul_of_dvd_left hpX S
    · -- the sum over `Fin L.length` is the list's sum
      set g : C × K[X] → MonomialExt K η := fun cu => algebraMap C (MonomialExt K η) cu.1 *
        Differential.logDeriv (aeval (MonomialExt.t : MonomialExt K η) cu.2) with hgdef
      have hfin : (∑ i : Fin L.length, algebraMap C (MonomialExt K η) (L.get i).1 *
          Differential.logDeriv (aeval (MonomialExt.t : MonomialExt K η) (L.get i).2)) =
          (L.map g).sum := by
        rw [← List.sum_ofFn]
        congr 1
        conv_rhs => rw [← List.ofFn_get L]
        rw [List.map_ofFn]
        rfl
      -- each term, read in `RatFunc K`
      let gR : C × K[X] → RatFunc K := g
      have hg : ∀ (e : C) (w : K[X]), gR (e, w) =
          algebraMap K (RatFunc K) (algebraMap C K e) *
            (Δ (algebraMap K[X] (RatFunc K) w) / algebraMap K[X] (RatFunc K) w) := fun e w => by
        simp only [gR, hgdef, Differential.logDeriv, MonomialExt.aeval_t]
        rw [IsScalarTower.algebraMap_apply C K (MonomialExt K η)]
        rfl
      rw [hfin, List.map_append, List.sum_append, List.map_map, List.map_map,
        Finset.sum_map_toList, Finset.sum_map_toList]
      change fR = Δ vR + (∑ i ∈ I, gR (c' i, Polynomial.C (uR i).num.leadingCoeff)
        + ∑ p ∈ Ps, gR (ddC p, p))
      simp only [hg]
      rw [hf', hsum]
      have h1 : algebraMap K (RatFunc K)
          (∑ x, ck x * Differential.logDeriv (uR x).num.leadingCoeff) =
          ∑ i ∈ I, algebraMap K (RatFunc K) (algebraMap C K (c' i)) *
            (Δ (algebraMap K[X] (RatFunc K) (Polynomial.C (uR i).num.leadingCoeff)) /
              algebraMap K[X] (RatFunc K) (Polynomial.C (uR i).num.leadingCoeff)) := by
        rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          fun i => (uR i).num.leadingCoeff ≠ 0]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (uR i).num.leadingCoeff ≠ 0),
            algebraMap K (RatFunc K) (ck i * Differential.logDeriv (uR i).num.leadingCoeff) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [not_not.mp (Finset.mem_filter.mp hi).2, Differential.logDeriv_zero, mul_zero,
              map_zero]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, monomialDerivation_div_algebraMap,
          map_mul]
      have h2 : ∑ p ∈ P, algebraMap K (RatFunc K) (dd p) *
          (Δ (algebraMap K[X] (RatFunc K) p) / algebraMap K[X] (RatFunc K) p) =
          ∑ p ∈ Ps, algebraMap K (RatFunc K) (algebraMap C K (ddC p)) *
            (Δ (algebraMap K[X] (RatFunc K) p) / algebraMap K[X] (RatFunc K) p) := by
        rw [← Finset.sum_filter_add_sum_filter_not P
          fun p => p ∣ Differential.implicitDeriv η p ∨ p ∣ X]
        have h0 : ∑ p ∈ P.filter (fun p => ¬ (p ∣ Differential.implicitDeriv η p ∨ p ∣ X)),
            algebraMap K (RatFunc K) (dd p) *
              (Δ (algebraMap K[X] (RatFunc K) p) / algebraMap K[X] (RatFunc K) p) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have hp' := Finset.mem_filter.mp hp
            rw [hnormal p hp'.1 (fun h => hp'.2 (Or.inl h)) (fun h => hp'.2 (Or.inr h)), map_zero,
              zero_mul]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hddC p]
      rw [h1, h2]
      ring
  · rintro ⟨v, -, m, c, u, -, hf⟩
    apply HasElementaryIntegral.anyConstants
    apply hasElementaryIntegral_of_liouville
    refine ⟨Fin m, inferInstance, fun i => algebraMap C (MonomialExt K η) (c i),
      fun i => (hmem (c i)), fun i => aeval (MonomialExt.t : MonomialExt K η) (u i), v, ?_⟩
    rw [hf, add_comm]

end Generic

section Bernoulli

open Polynomial

variable {K : Type u} [Field K] [CharZero K] [Differential K]

/-- **B5. Closure** (v2, review M-1; v3, re-review L-1′): `C`-linear combinations of elements
of `K` with elementary integrals (any constants) have one, when `K`'s constants are
algebraically closed. Proof: H7 (`liouville_anyConstants`, needs `ConstantsAlgClosed K`) gives
Liouville forms for `a` and `b`; their `C`-combination is one (`c·cᵢ` is constant by
`hconst`); H8 (`hasElementaryIntegral_of_liouville`) gives the integral. Without
`ConstantsAlgClosed K` the two antiderivatives' extensions would need amalgamating. -/
theorem hasElementaryIntegralAnyConstants_lincomb {C : Type u} [Field C] [Algebra C K]
    (hK : ConstantsAlgClosed K)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)
    (ha : HasElementaryIntegralAnyConstants K a) (hb : HasElementaryIntegralAnyConstants K b) :
    HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * b) := by
  obtain ⟨ι, hι, ca, hca, ua, va, hA⟩ := liouville_anyConstants hK ha
  obtain ⟨κ, hκ, cb, hcb, ub, vb, hB⟩ := liouville_anyConstants hK hb
  apply HasElementaryIntegral.anyConstants
  apply hasElementaryIntegral_of_liouville
  refine ⟨ι ⊕ κ, inferInstance,
    Sum.elim (fun i => algebraMap C K c * ca i) (fun j => algebraMap C K d * cb j), ?_,
    Sum.elim ua ub, algebraMap C K c * va + algebraMap C K d * vb, ?_⟩
  · rintro (i | j)
    · simp only [Sum.elim_inl, Derivation.leibniz, smul_eq_mul, hca i, hconst c, mul_zero,
        add_zero]
    · simp only [Sum.elim_inr, Derivation.leibniz, smul_eq_mul, hcb j, hconst d, mul_zero,
        add_zero]
  · rw [hA, hB, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Derivation.map_add, Derivation.leibniz, smul_eq_mul,
      hconst c, hconst d, mul_zero, add_zero, mul_add, Finset.mul_sum]
    ring

/-- **B4. Theorem NL (Bernoulli).** With `β ≠ 0`, `b ≠ 0`, `b′ = −nαb − nβ`, (F3), `1 − b·tⁿ`
irreducible (the guard X4 gives this for G0X), **and `α` integrable over `K`** (`hα`; v2, review
M-1: the log of `S = 1 − btⁿ` is `S′/S = n·t′/t − nα`, and folding it into `c₀·t′/t` moves
`−nα·c₁` into `w`; without `hα` B4 is false, by the review's counterexamples (a), the zero
derivation, Appendix D §6, and (b), `K = C(x, eˣ)`): a Laurent `f` has an elementary integral
(any constants) iff `f = v′ + c₀·t′/t + w` with `v` Laurent, `c₀ ∈ C`, and `w ∈ K` having an
elementary integral over `K`. For G0X (`K = C(X)`) `hα` holds: every element of `C(X)` has an
elementary integral. (v3, re-review L-1′: `ConstantsAlgClosed K` follows from `hconst` and `hC`,
since `Const(K) ⊆ Const(K(t)) = C`; the proof uses it for H7 on `w`, then H8 over `K(t)`.) -/
theorem bernoulli_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [Algebra C K]
    {α β b : K} {n : ℕ} (hn : 0 < n) (hβ : β ≠ 0) (hb0 : b ≠ 0)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
    (hC : ∀ y : MonomialExt K (bernoulliEta α β n), y′ = 0 →
      y ∈ (algebraMap C (MonomialExt K (bernoulliEta α β n))).range)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n)
    (hirr : Irreducible (1 - Polynomial.C b * X ^ n))
    (hα : HasElementaryIntegralAnyConstants K α)
    {f : MonomialExt K (bernoulliEta α β n)} (hf : IsLaurent f) :
    HasElementaryIntegralAnyConstants (MonomialExt K (bernoulliEta α β n)) f ↔
      ∃ v : MonomialExt K (bernoulliEta α β n), IsLaurent v ∧ ∃ (c₀ : C) (w : K),
        HasElementaryIntegralAnyConstants K w ∧
        f = v′ + algebraMap C _ c₀ * Differential.logDeriv (MonomialExt.t :
          MonomialExt K (bernoulliEta α β n)) + algebraMap K _ w := by
  classical
  have hCz : CharZero C := ⟨fun a b h => by
    have := congrArg (algebraMap C K) h
    simpa using this⟩
  -- the constants of `K` are `C`'s image, hence algebraically closed (re-review L-1′)
  have hmemK : ∀ c : C, algebraMap C K c ∈ Constants K := fun c => by
    rw [mem_constants_iff]; exact hconst c
  have hKA : ConstantsAlgClosed K := by
    let φ : C →+* Constants K :=
      { toFun := fun c => ⟨_, hmemK c⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    have hbij : Function.Bijective φ := by
      refine ⟨fun x y hxy => (algebraMap C K).injective (congrArg Subtype.val hxy), fun y => ?_⟩
      obtain ⟨c, hc⟩ := hC (algebraMap K (MonomialExt K (bernoulliEta α β n)) y.1)
        (by rw [DifferentialAlgebra.deriv_algebraMap, y.2, map_zero])
      refine ⟨c, Subtype.ext ?_⟩
      apply (algebraMap K (MonomialExt K (bernoulliEta α β n))).injective
      show algebraMap K _ (algebraMap C K c) = _
      rw [← IsScalarTower.algebraMap_apply]; exact hc
    exact IsAlgClosed.of_ringEquiv C _ (RingEquiv.ofBijective φ hbij)
  have hS0 : (1 - Polynomial.C b * X ^ n : K[X]) ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    simp [zero_pow (show n ≠ 0 by omega)] at this
  have hη : IsNonlinear (bernoulliEta α β n) := by
    unfold IsNonlinear bernoulliEta
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_C_mul_X_pow _ _ hβ]; omega
    · rw [natDegree_C_mul_X_pow _ _ hβ]
      exact ((natDegree_C_mul_le α X).trans natDegree_X_le).trans_lt (by omega)
  constructor
  · intro hint
    obtain ⟨v, hvL, m, c, u, hu, hfv⟩ := (nl_reduced_iff hη hconst hC hS0
      (bernoulli_specialSupport hn hb hexp)
      (fun p hm hi hp => bernoulli_noCancel hn hb0 hb hexp p hm hi hp) hf).mp hint
    have hdec : ∀ i, ∃ (κ : K) (a bb : ℕ), κ ≠ 0 ∧
        u i = Polynomial.C κ * X ^ a * (1 - Polynomial.C b * X ^ n) ^ bb := fun i => by
      obtain ⟨N, hN⟩ := (hu i).2
      exact Core.dvd_X_mul_pow hirr hN
    choose κ a bb hκ hdu using hdec
    have h2 : (MonomialExt.t : MonomialExt K (bernoulliEta α β n)) ≠ 0 := Core.t_ne_zero
    have h3 : aeval (MonomialExt.t : MonomialExt K (bernoulliEta α β n))
        (1 - Polynomial.C b * X ^ n) ≠ 0 := Core.aeval_t_ne_zero hS0
    have hlog : ∀ i, Differential.logDeriv
        (aeval (MonomialExt.t : MonomialExt K (bernoulliEta α β n)) (u i)) =
        algebraMap K (MonomialExt K (bernoulliEta α β n)) (Differential.logDeriv (κ i)) +
        ((a i : MonomialExt K (bernoulliEta α β n)) + (bb i : MonomialExt K (bernoulliEta α β n)) * n)
          * Differential.logDeriv (MonomialExt.t : MonomialExt K (bernoulliEta α β n)) -
        algebraMap K (MonomialExt K (bernoulliEta α β n)) ((bb i : K) * n * α) := fun i => by
      have h1 : algebraMap K (MonomialExt K (bernoulliEta α β n)) (κ i) ≠ 0 := by
        rw [Ne, map_eq_zero]; exact hκ i
      rw [hdu i, map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_X,
        Differential.logDeriv_mul _ _ (mul_ne_zero h1 (pow_ne_zero _ h2)) (pow_ne_zero _ h3),
        Differential.logDeriv_mul _ _ h1 (pow_ne_zero _ h2), Differential.logDeriv_pow,
        Differential.logDeriv_pow, Differential.logDeriv_algebraMap, Core.logDeriv_S hn hb,
        Core.logDeriv_t]
      simp only [map_mul, map_natCast]
      ring
    refine ⟨v, hvL, ∑ i, c i * ((a i : C) + (bb i : C) * n),
      ∑ i, algebraMap C K (c i) * (Differential.logDeriv (κ i) - (bb i : K) * n * α), ?_, ?_⟩
    · -- `w` is integrable over `K`: H7 on `α` (from `hα`), then H8
      obtain ⟨ι, hι, d, hd, μ, ν, hα'⟩ := liouville_anyConstants hKA hα
      set e : K := -∑ i, algebraMap C K (c i) * ((bb i : K) * n) with he
      have he' : e′ = 0 := by
        rw [he, Derivation.map_neg, map_sum, neg_eq_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Derivation.leibniz, hconst, smul_zero, add_zero, smul_eq_mul]
        simp
      apply HasElementaryIntegral.anyConstants
      apply hasElementaryIntegral_of_liouville
      refine ⟨Fin m ⊕ ι, inferInstance,
        Sum.elim (fun i => algebraMap C K (c i)) (fun j => e * d j), ?_,
        Sum.elim κ μ, e * ν, ?_⟩
      · rintro (i | j)
        · exact hconst (c i)
        · simp only [Sum.elim_inr]
          rw [Derivation.leibniz, hd j, he', smul_zero, smul_zero, add_zero]
      · rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Derivation.leibniz, he', smul_zero, add_zero, smul_eq_mul]
        have hw : ∑ i, algebraMap C K (c i) * (Differential.logDeriv (κ i) - (bb i : K) * n * α) =
            ∑ i, algebraMap C K (c i) * Differential.logDeriv (κ i) + e * α := by
          rw [he, neg_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hw, hα', mul_add, Finset.mul_sum]
        simp only [mul_assoc]
        ring
    · -- the identity, summand by summand
      rw [hfv, add_assoc]
      congr 1
      rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlog]
      simp only [IsScalarTower.algebraMap_apply C K (MonomialExt K (bernoulliEta α β n)), map_mul,
        map_add, map_sub, map_natCast]
      ring
  · rintro ⟨v, -, c₀, w, hw, hfv⟩
    obtain ⟨ι, hι, d, hd, μ, ν, hw'⟩ := liouville_anyConstants hKA hw
    apply HasElementaryIntegral.anyConstants
    apply hasElementaryIntegral_of_liouville
    refine ⟨Unit ⊕ ι, inferInstance,
      Sum.elim (fun _ => algebraMap C (MonomialExt K (bernoulliEta α β n)) c₀)
        (fun j => algebraMap K (MonomialExt K (bernoulliEta α β n)) (d j)), ?_,
      Sum.elim (fun _ => MonomialExt.t)
        (fun j => algebraMap K (MonomialExt K (bernoulliEta α β n)) (μ j)),
      v + algebraMap K (MonomialExt K (bernoulliEta α β n)) ν, ?_⟩
    · rintro (_ | j)
      · simp only [Sum.elim_inl]
        rw [IsScalarTower.algebraMap_apply C K, DifferentialAlgebra.deriv_algebraMap, hconst,
          map_zero]
      · simp only [Sum.elim_inr]
        rw [DifferentialAlgebra.deriv_algebraMap, hd j, map_zero]
    · rw [hfv, hw', Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, map_add,
        map_sum, map_mul, Derivation.map_add, DifferentialAlgebra.deriv_algebraMap,
        Differential.logDeriv_algebraMap]
      ring


end Bernoulli

end Risch.NLM
