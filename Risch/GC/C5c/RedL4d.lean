import Risch.GC.C5c.RedL4c

/-!
# ADR 0065 C5c-4, L4 (part d): `y·ε̃ ≡ λ·ε̃ (mod (x − ξ)^k)` for `k ≤ d`

`InS ξ k z`: `z ∈ (x − ξ)^k·O`. Every `y ∈ O` has `y·ε̃ ≡ λ(x)·ε̃ (mod (x − ξ)^k)` for some `λ ∈ F[x]` and every
`k ≤ d` (`exists_lambda`), by induction on `k`: `ε̃² ≡ ε̃ (mod (x − ξ)^d)` and `z·ε̃ ≡ z(A)·ε̃ (mod x − ξ)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F]
  {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
  {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

variable (D) in
/-- `z ∈ (x − ξ)^k·O`. -/
def InS (ξ : F) (k : ℕ) (z : FF D) : Prop :=
  ∃ y : K.OC D, z = algebraMap F[X] (FF D) ((X - C ξ) ^ k) * (y : FF D)

lemma InS_add {ξ : F} {k : ℕ} {z w : FF D} (hz : InS D ξ k z) (hw : InS D ξ k w) : InS D ξ k (z + w) := by
  obtain ⟨y, rfl⟩ := hz; obtain ⟨y', rfl⟩ := hw
  exact ⟨y + y', by rw [Subalgebra.coe_add, mul_add]⟩

lemma InS_neg {ξ : F} {k : ℕ} {z : FF D} (hz : InS D ξ k z) : InS D ξ k (-z) := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨-y, by rw [NegMemClass.coe_neg, mul_neg]⟩

lemma InS_sub {ξ : F} {k : ℕ} {z w : FF D} (hz : InS D ξ k z) (hw : InS D ξ k w) : InS D ξ k (z - w) := by
  rw [sub_eq_add_neg]; exact InS_add hz (InS_neg hw)

lemma InS_mul {ξ : F} {k : ℕ} {z : FF D} (hz : InS D ξ k z) (t : K.OC D) : InS D ξ k (z * (t : FF D)) := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨y * t, by rw [Subalgebra.coe_mul, mul_assoc]⟩

lemma InS_mono {ξ : F} {k l : ℕ} (hkl : k ≤ l) {z : FF D} (hz : InS D ξ l z) : InS D ξ k z := by
  obtain ⟨y, rfl⟩ := hz
  refine ⟨algebraMap F[X] (K.OC D) ((X - C ξ) ^ (l - k)) * y, ?_⟩
  rw [Subalgebra.coe_mul, ← mul_assoc, show ((algebraMap F[X] (K.OC D) ((X - C ξ) ^ (l - k)) : K.OC D) : FF D) =
    algebraMap F[X] (FF D) ((X - C ξ) ^ (l - k)) from rfl, ← map_mul, ← pow_add, Nat.add_sub_cancel' hkl]

lemma InS_pow_mul {ξ : F} {k l : ℕ} {z : FF D} (hz : InS D ξ l z) :
    InS D ξ (k + l) (algebraMap F[X] (FF D) ((X - C ξ) ^ k) * z) := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨y, by rw [← mul_assoc, ← map_mul, ← pow_add]⟩

/-- **`y·ε̃ ≡ λ·ε̃ (mod (x − ξ)^k)`.** -/
lemma exists_lambda (hA : AC.checkAccept D B mc Bi mci δ = true) {wA : HeightOneSpectrum (K.OC D)} {ξ : F}
    {a : Fin D.n → F} {ε : Fin D.n → PowerSeries F} (hT : TubeAt D B mc wA ξ a ε) {d : ℕ} (hd : 1 ≤ d) :
    ∀ k ≤ d, ∀ y : K.OC D, ∃ lam : F[X],
      InS D ξ k ((y : FF D) * LamG D B (epsT ξ d ε) - algebraMap F[X] (FF D) lam * LamG D B (epsT ξ d ε)) := by
  have hf := KR.checkMaxAt_basis (by
    have := accept_checkMax hA; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  set e := LamG D B (epsT ξ d ε)
  obtain ⟨eO, heO⟩ : ∃ eO : K.OC D, (eO : FF D) = e := ⟨⟨e, LamG_isIntegral hA _⟩, rfl⟩
  have hidem : InS D ξ d (e * e - e) := by
    obtain ⟨q2, hq2⟩ := epsO_idem hf ξ d ε hT.idem
    exact ⟨⟨_, LamG_isIntegral hA q2⟩, hq2⟩
  have hval : ∀ z : K.OC D, ∃ zA : F, InS D ξ 1 ((z : FF D) * e - algebraMap F[X] (FF D) (C zA) * e) := fun z => by
    obtain ⟨c, hc⟩ := exists_LamG hA z.2
    obtain ⟨q, hq⟩ := epsO_value hf ξ hd a ε hT.rank_one c
    exact ⟨_, ⟨_, LamG_isIntegral hA q⟩, by rw [← hc, hq, pow_one]⟩
  intro k
  induction k with
  | zero =>
    intro _ y
    exact ⟨0, y * eO, by rw [map_zero, zero_mul, sub_zero, pow_zero, map_one, one_mul, Subalgebra.coe_mul, heO]⟩
  | succ k ih =>
    intro hk y
    obtain ⟨lam, z, hz⟩ := ih (by omega) y
    obtain ⟨zA, hzA⟩ := hval z
    refine ⟨lam + (X - C ξ) ^ k * C zA, ?_⟩
    have hid' : InS D ξ (k + 1) ((e * e - e) * ((y : FF D) - algebraMap F[X] (FF D) lam)) := by
      have := InS_mul (InS_mono (by omega : k + 1 ≤ d) hidem) (y - algebraMap F[X] (K.OC D) lam)
      simpa using this
    have hfirst : InS D ξ (k + 1) (algebraMap F[X] (FF D) ((X - C ξ) ^ k) *
        ((z : FF D) * e - algebraMap F[X] (FF D) (C zA) * e)) := InS_pow_mul hzA
    have heq : (y : FF D) * e - algebraMap F[X] (FF D) (lam + (X - C ξ) ^ k * C zA) * e =
        algebraMap F[X] (FF D) ((X - C ξ) ^ k) * ((z : FF D) * e - algebraMap F[X] (FF D) (C zA) * e) -
          (e * e - e) * ((y : FF D) - algebraMap F[X] (FF D) lam) := by
      have h2 : algebraMap F[X] (FF D) ((X - C ξ) ^ k) * (z : FF D) * e =
          ((y : FF D) - algebraMap F[X] (FF D) lam) * e * e := by
        rw [← hz]; ring
      rw [map_add, map_mul]
      linear_combination (-1 : FF D) * h2
    rw [heq]
    exact InS_sub hfirst hid'

end Risch.GC.C5c
