import Risch.GC.C5c.RedL4d

/-!
# ADR 0065 C5c-4, L4 (part e): `W = (x − ξ)^d·φ`

For `E ≥ 0` and `div φ = E − d·A` (`A = wA`, with `x − ξ ∈ wA`): `W` is integral (`W_val_le_one`), lies in `L(d·x_∞)`
(`W_mem_LSpace`), and `W·(1 − ε̃) ∈ (x − ξ)^d·O` (`W_one_sub_epsO`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F]
  {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
  {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

lemma val_le_exp_neg_one_gen (v : HeightOneSpectrum (K.OC D)) {y : K.OC D} (hy : y ∈ v.asIdeal) :
    v.valuation (FF D) (y : FF D) ≤ WithZero.exp (-1 : ℤ) := by
  refine (HeightOneSpectrum.valuation_of_algebraMap (K := FF D) v y).trans_le ?_
  have := (v.intValuation_le_pow_iff_mem y 1).2 (by rwa [pow_one])
  simpa using this

section W

variable {wA : HeightOneSpectrum (K.OC D)} {ξ : F} (hx : algebraMap F[X] (K.OC D) (X - C ξ) ∈ wA.asIdeal)
  {E : K.Divisor D} (hE0 : 0 ≤ E) {d : ℕ} {φ : FF D}
  (hφ : K.PrincipalRel D E ((d : ℤ) • Finsupp.single (.inl wA) 1) φ)

include hE0 hφ in
lemma phi_val_off (P : K.Place D) (hP : P ≠ .inl wA) : K.Place.val D P φ ≤ 1 := by
  rw [hφ.2 P, Finsupp.smul_apply, Finsupp.single_eq_of_ne hP, smul_zero, zero_sub, ← WithZero.exp_zero,
    WithZero.exp_le_exp]
  have := hE0 P; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega

include hx hE0 hφ in
lemma W_val_le_one (v : HeightOneSpectrum (K.OC D)) :
    v.valuation (FF D) (algebraMap F[X] (FF D) ((X - C ξ) ^ d) * φ) ≤ 1 := by
  have hsO : (algebraMap F[X] (FF D) (X - C ξ)) = ((algebraMap F[X] (K.OC D) (X - C ξ) : K.OC D) : FF D) := rfl
  rw [map_mul, map_pow, map_pow]
  by_cases hv : v = wA
  · subst hv
    have h1 := val_le_exp_neg_one_gen v hx
    rw [← hsO] at h1
    have h2 : v.valuation (FF D) φ = WithZero.exp ((d : ℤ) - E (.inl v)) := by
      have := hφ.2 (.inl v)
      rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
      exact this
    have hE := hE0 (.inl v); simp only [Finsupp.coe_zero, Pi.zero_apply] at hE
    calc v.valuation (FF D) (algebraMap F[X] (FF D) (X - C ξ)) ^ d * v.valuation (FF D) φ
        ≤ WithZero.exp (-1 : ℤ) ^ d * WithZero.exp ((d : ℤ) - E (.inl v)) := by rw [h2]; gcongr
      _ ≤ 1 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, nsmul_eq_mul]
        linarith
  · have h1 : v.valuation (FF D) (algebraMap F[X] (FF D) (X - C ξ)) ≤ 1 := by
      rw [hsO]; exact v.valuation_le_one (K := FF D) (algebraMap F[X] (K.OC D) (X - C ξ))
    have h2 : v.valuation (FF D) φ ≤ 1 :=
      phi_val_off hE0 hφ (.inl v) (fun h => hv (Sum.inl_injective h))
    exact mul_le_one' (pow_le_one₀ zero_le h1) h2

include hx hE0 hφ in
lemma W_mem_LSpace :
    algebraMap F[X] (FF D) ((X - C ξ) ^ d) * φ ∈ K.LSpace D (d • xInf D) := by
  rintro (v | w)
  · rw [Finsupp.smul_apply, xInf_inl, smul_zero, WithZero.exp_zero]
    exact W_val_le_one hx hE0 hφ v
  · rw [Finsupp.smul_apply, xInf_inr, nsmul_eq_mul]
    change w.1.valuation (FF D.atInf) (K.phiInf D _) ≤ _
    have hX0 : (X - C ξ : F[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero ξ
    have h1 := val_phi_poly w hX0
    rw [Polynomial.natDegree_X_sub_C, Nat.cast_one, one_mul] at h1
    have h2 : K.Place.val D (.inr w) φ ≤ 1 := phi_val_off hE0 hφ (.inr w) (by simp)
    change w.1.valuation (FF D.atInf) (K.phiInf D φ) ≤ 1 at h2
    simp only [map_mul, map_pow]
    rw [h1]
    calc WithZero.exp (eInf D w : ℤ) ^ d * w.1.valuation (FF D.atInf) (K.phiInf D φ)
        ≤ WithZero.exp (eInf D w : ℤ) ^ d * 1 := mul_le_mul' le_rfl h2
      _ = WithZero.exp ((d : ℤ) * eInf D w) := by
        rw [mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul]

end W

section W2

variable {wA : HeightOneSpectrum (K.OC D)} {ξ : F} {a : Fin D.n → F} {ε : Fin D.n → PowerSeries F}
  {E : K.Divisor D} (hE0 : 0 ≤ E) {d : ℕ} {φ : FF D}
  (hφ : K.PrincipalRel D E ((d : ℤ) • Finsupp.single (.inl wA) 1) φ)

include hE0 hφ in
/-- `W·(1 − ε̃) ∈ (x − ξ)^d·O`: `φ·(1 − ε̃)` is integral. -/
lemma W_one_sub_epsO (hA : AC.checkAccept D B mc Bi mci δ = true) (hT : TubeAt D B mc wA ξ a ε) (hd : 1 ≤ d) :
    InS D ξ d (algebraMap F[X] (FF D) ((X - C ξ) ^ d) * φ * (1 - LamG D B (epsT ξ d ε))) := by
  set e := LamG D B (epsT ξ d ε)
  obtain ⟨eO, heO⟩ : ∃ eO : K.OC D, (eO : FF D) = e := ⟨⟨e, LamG_isIntegral hA _⟩, rfl⟩
  have hval : ∀ v : HeightOneSpectrum (K.OC D), v.valuation (FF D) (φ * (1 - e)) ≤ 1 := fun v => by
    rw [map_mul]
    have h1e : v.valuation (FF D) (1 - e) ≤ 1 := by
      have : (1 - e : FF D) = ((1 - eO : K.OC D) : FF D) := by rw [AddSubgroupClass.coe_sub, heO]; rfl
      rw [this]; exact v.valuation_le_one (K := FF D) (1 - eO)
    by_cases hv : v = wA
    · subst hv
      have hs := val_le_exp_neg_one_gen v hT.x_mem
      have hsO : (algebraMap F[X] (FF D) (X - C ξ)) =
          ((algebraMap F[X] (K.OC D) (X - C ξ) : K.OC D) : FF D) := rfl
      rw [← hsO] at hs
      have h1 := val_one_sub_epsO hA hT hd
      have h2 : v.valuation (FF D) φ = WithZero.exp ((d : ℤ) - E (.inl v)) := by
        have := hφ.2 (.inl v)
        rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
        exact this
      have hE := hE0 (.inl v); simp only [Finsupp.coe_zero, Pi.zero_apply] at hE
      calc v.valuation (FF D) φ * v.valuation (FF D) (1 - e)
          ≤ WithZero.exp ((d : ℤ) - E (.inl v)) * WithZero.exp (-1 : ℤ) ^ d := by
            rw [h2]; exact mul_le_mul' le_rfl (h1.trans (pow_le_pow_left₀ zero_le hs d))
        _ ≤ 1 := by
          rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, nsmul_eq_mul]
          linarith
    · have h2 : v.valuation (FF D) φ ≤ 1 :=
        phi_val_off hE0 hφ (.inl v) (fun h => hv (Sum.inl_injective h))
      exact mul_le_one' h2 h1e
  have hint := isIntegral_of_val_le_one hval
  exact ⟨⟨_, hint⟩, by simp only; ring⟩

end W2

end Risch.GC.C5c
