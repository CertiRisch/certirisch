import Risch.G5.K.RedGood
import Risch.G5.K.RedInt
import Risch.G5.K.DiscRoots
import Risch.G5.K.RedBasic

/-!
# ADR 0058 part A S2: what good reduction gives, through `σ₀` (G5 `RedGood` over `K`)

`main`'s `RedGood` reads `ℚ → ℚ_p`; here `σ₀ : K →+* ℚ_[R.p]` with `R.Realizes σ₀` at a service prime
`R`: `redPolyσ σ₀` is a ring map on `σ₀`-integral polynomials commuting with `d/dx`; from
`goodRed5K R n f gw`, `f̄` and `f` (over `𝕂`, through `embσ σ₀`) have simple roots; a `p`-unit
coefficient survives reduction. `two_le_of_mod` is `main`'s (it is about `p` only), copied so that this
chain imports no `ℚ` proof module.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

lemma two_le_of_mod (n : ℕ) (h : p % n = 1) : 2 ≤ n := by
  rcases n with _ | _ | n
  · rw [Nat.mod_zero] at h; exact absurd h hp.out.one_lt.ne'
  · rw [Nat.mod_one] at h; exact absurd h zero_ne_one
  · omega

variable (σ₀ : K →+* ℚ_[p])

lemma map_zLiftσ (P : K[X]) (h : QIntσ σ₀ P) : (zLiftσ σ₀ P h).map ι = P.map σ₀ :=
  map_liftZP _ _

lemma qInt_of_mapσ (P : K[X]) (Z : ℤ_[p][X]) (hZ : Z.map ι = P.map σ₀) : QIntσ σ₀ P := fun i => by
  have := congrArg (fun Q => Q.coeff i) hZ
  simp only [coeff_map] at this
  rw [← this]; exact (Z.coeff i).2

lemma zLift_uniqueσ (P : K[X]) (h : QIntσ σ₀ P) (Z : ℤ_[p][X]) (hZ : Z.map ι = P.map σ₀) :
    zLiftσ σ₀ P h = Z :=
  Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
    ((map_zLiftσ σ₀ P h).trans hZ.symm)

variable {σ₀}

lemma qInt_mulσ {P Q : K[X]} (hP : QIntσ σ₀ P) (hQ : QIntσ σ₀ Q) : QIntσ σ₀ (P * Q) :=
  qInt_of_mapσ σ₀ _ (zLiftσ σ₀ P hP * zLiftσ σ₀ Q hQ) (by
    rw [Polynomial.map_mul, map_zLiftσ, map_zLiftσ, Polynomial.map_mul])

lemma qInt_addσ {P Q : K[X]} (hP : QIntσ σ₀ P) (hQ : QIntσ σ₀ Q) : QIntσ σ₀ (P + Q) :=
  qInt_of_mapσ σ₀ _ (zLiftσ σ₀ P hP + zLiftσ σ₀ Q hQ) (by
    rw [Polynomial.map_add, map_zLiftσ, map_zLiftσ, Polynomial.map_add])

lemma qInt_derivativeσ {P : K[X]} (hP : QIntσ σ₀ P) : QIntσ σ₀ (derivative P) :=
  qInt_of_mapσ σ₀ _ (derivative (zLiftσ σ₀ P hP)) (by
    rw [← derivative_map, map_zLiftσ, derivative_map])

lemma redPoly_mulσ {P Q : K[X]} (hP : QIntσ σ₀ P) (hQ : QIntσ σ₀ Q) :
    redPolyσ σ₀ (P * Q) = redPolyσ σ₀ P * redPolyσ σ₀ Q := by
  rw [redPoly_zLiftσ σ₀ _ (qInt_mulσ hP hQ), redPoly_zLiftσ σ₀ _ hP, redPoly_zLiftσ σ₀ _ hQ,
    zLift_uniqueσ σ₀ _ _ (zLiftσ σ₀ P hP * zLiftσ σ₀ Q hQ) (by
      rw [Polynomial.map_mul, map_zLiftσ, map_zLiftσ, Polynomial.map_mul]),
    Polynomial.map_mul, Polynomial.map_mul]

lemma redPoly_addσ {P Q : K[X]} (hP : QIntσ σ₀ P) (hQ : QIntσ σ₀ Q) :
    redPolyσ σ₀ (P + Q) = redPolyσ σ₀ P + redPolyσ σ₀ Q := by
  rw [redPoly_zLiftσ σ₀ _ (qInt_addσ hP hQ), redPoly_zLiftσ σ₀ _ hP, redPoly_zLiftσ σ₀ _ hQ,
    zLift_uniqueσ σ₀ _ _ (zLiftσ σ₀ P hP + zLiftσ σ₀ Q hQ) (by
      rw [Polynomial.map_add, map_zLiftσ, map_zLiftσ, Polynomial.map_add]),
    Polynomial.map_add, Polynomial.map_add]

lemma redPoly_derivativeσ {P : K[X]} (hP : QIntσ σ₀ P) :
    redPolyσ σ₀ (derivative P) = derivative (redPolyσ σ₀ P) := by
  rw [redPoly_zLiftσ σ₀ _ (qInt_derivativeσ hP), redPoly_zLiftσ σ₀ _ hP,
    zLift_uniqueσ σ₀ _ _ (derivative (zLiftσ σ₀ P hP)) (by
      rw [← derivative_map, map_zLiftσ, derivative_map]),
    derivative_map, derivative_map]

variable (σ₀) in
lemma redPoly_oneσ : redPolyσ σ₀ (1 : K[X]) = 1 := by
  have h := redPolyσ_map_int σ₀ 1
  rwa [Polynomial.map_one, Polynomial.map_one] at h

end Padic

section Service

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

local notation "𝕂" => PadicAlgCl R.p

omit [CharZero K] [Fact R.p.Prime] in
lemma goodRed5_unpackK {n : ℕ} {f : Poly K} {gw : GoodWK K} (h : goodRed5K R n f gw = true) :
    R.p % n = 1 ∧ polyIntK R f = true ∧ polyIntK R gw.s = true ∧ polyIntK R gw.t = true ∧
      pUnitK R (f.coeff f.natDegree) = true ∧ gw.s * f + gw.t * CPolynomial.derivative f = 1 := by
  simp only [goodRed5K, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The leading coefficient of `P` stays nonzero in `P̄`, so `deg P̄ ≥ deg P`. -/
lemma natDegree_redPoly_geσ (hR : R.Realizes σ₀) (P : K[X]) (hlc : pUnitK R (P.coeff P.natDegree) = true) :
    P.natDegree ≤ (redPolyσ σ₀ P).natDegree := by
  refine le_natDegree_of_ne_zero ?_
  rw [redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map]
  intro h0
  have h1 := norm_eq_one_of_pUnitσ R hR _ hlc
  rw [Risch.JacK.rd_eq_zero_iff h1.le, h1] at h0
  exact lt_irrefl _ h0

/-- **`f̄` has a simple root** at a good service prime with `gcd(n, deg f) = 1`. -/
theorem exists_simple_root_redσ (hR : R.Realizes σ₀) {n : ℕ} {f : Poly K} {gw : GoodWK K}
    (h : goodRed5K R n f gw = true) (hgcd : Nat.gcd n f.natDegree = 1) :
    ∃ a : 𝓀[𝕂], X - C a ∣ redPolyσ σ₀ (CPolynomial.toPoly f) ∧
      ¬ (X - C a) ^ 2 ∣ redPolyσ σ₀ (CPolynomial.toPoly f) := by
  obtain ⟨hmod, hf, hs, ht, hlc, hb⟩ := goodRed5_unpackK R h
  have hfi := qInt_toPolyσ R hR f hf
  have hsi := qInt_toPolyσ R hR gw.s hs
  have hti := qInt_toPolyσ R hR gw.t ht
  have hB := congrArg (redPolyσ σ₀) (bezout_toPolyK hb)
  rw [redPoly_addσ (qInt_mulσ hsi hfi) (qInt_mulσ hti (qInt_derivativeσ hfi)), redPoly_mulσ hsi hfi,
    redPoly_mulσ hti (qInt_derivativeσ hfi), redPoly_derivativeσ hfi, redPoly_oneσ] at hB
  refine G5.exists_simple_root _ _ _ hB ?_
  have hn2 := two_le_of_mod n hmod
  have hd1 : 1 ≤ f.natDegree := by
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · rw [h0, Nat.gcd_zero_right] at hgcd; omega
    · exact h0
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have := natDegree_redPoly_geσ R hR _ hlc'
  rw [← CPolynomial.natDegree_toPoly] at this
  omega

/-- **`f` has a simple root over `𝕂`** (through `embσ σ₀`) at a good service prime with
`gcd(n, deg f) = 1`. -/
theorem exists_simple_root_Kσ {n : ℕ} {f : Poly K} {gw : GoodWK K} (σ₀ : K →+* ℚ_[R.p])
    (h : goodRed5K R n f gw = true) (hgcd : Nat.gcd n f.natDegree = 1) :
    ∃ a : 𝕂, X - C a ∣ toKKσ (embσ σ₀) (CPolynomial.toPoly f) ∧
      ¬ (X - C a) ^ 2 ∣ toKKσ (embσ σ₀) (CPolynomial.toPoly f) := by
  obtain ⟨hmod, -, -, -, -, hb⟩ := goodRed5_unpackK R h
  have hB := congrArg (toKKσ (embσ σ₀)) (bezout_toPolyK hb)
  simp only [toKKσ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hB
  rw [← derivative_map] at hB
  refine G5.exists_simple_root _ _ _ hB ?_
  have hn2 := two_le_of_mod n hmod
  rw [toKKσ, natDegree_map, ← CPolynomial.natDegree_toPoly]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · rw [h0, Nat.gcd_zero_right] at hgcd; omega
  · exact h0

/-- A `p`-unit coefficient survives reduction: `b̄ ≠ 0`. -/
lemma redPoly_ne_zero_of_pUnitσ (hR : R.Realizes σ₀) {n : ℕ} (b : Fin n → K[X])
    (hb0 : ∃ k i, pUnitK R ((b k).coeff i) = true) : (fun k => redPolyσ σ₀ (b k)) ≠ 0 := by
  obtain ⟨k, i, hki⟩ := hb0
  intro h0
  have := congrArg (fun g => (g k).coeff i) h0
  simp only [Pi.zero_apply, coeff_zero, redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map] at this
  have h1 := norm_eq_one_of_pUnitσ R hR _ hki
  rw [Risch.JacK.rd_eq_zero_iff h1.le, h1] at this
  exact lt_irrefl _ this

/-- … and `b ≠ 0` over `𝕂`. -/
lemma toKK_ne_zero_of_pUnitσ (hR : R.Realizes σ₀) {n : ℕ} (b : Fin n → K[X])
    (hb0 : ∃ k i, pUnitK R ((b k).coeff i) = true) : (fun k => toKKσ (embσ σ₀) (b k)) ≠ 0 := by
  obtain ⟨k, i, hki⟩ := hb0
  intro h0
  have := congrArg (fun g => (g k).coeff i) h0
  simp only [Pi.zero_apply, coeff_zero, toKKσ, coeff_map] at this
  have h1 := norm_eq_one_of_pUnitσ R hR _ hki
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

end Service

end Risch.G5.K
