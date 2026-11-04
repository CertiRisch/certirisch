import Risch.Run.ToRat

/-!
# The rational reader on levels (ADR 0005 P10c status 7, Appendix I v2 §1)

`lvlToRat` is complete on rationals (`lvlToRat_ratCast`) and sound (`lvlToRat_sound`), at every
level and on every tower (no regularity). Both rest on `Frac.repr_of_toRF_eq_C`: a reduced
fraction that denotes a constant `c` is represented as `C c / 1`.
-/

namespace Risch

open CompPoly CPolynomial

namespace Frac

variable {K : Type} [Field K] [DecidableEq K]

/-- **The representative of a constant**: denominator `1`, numerator `C c`. -/
theorem repr_of_toRF_eq_C (f : Frac K) (c : K) (h : f.toRF = RatFunc.C c) :
    f.1.den = 1 ∧ f.1.num = CPolynomial.C c := by
  obtain ⟨⟨n, d, hd⟩, hm, hg⟩ := f
  have hcop : IsCoprime (n : Polynomial K) d := Risch.Poly.isCoprime_of_gcdMonic_eq_one hg
  have hM : (d : Polynomial K).Monic := (monic_toPoly_iff d).mp hm
  have hd0 : (d : Polynomial K) ≠ 0 := hM.ne_zero
  change RatFn.toRatFunc ⟨n, d, hd⟩ = _ at h
  rw [RatFn.toRatFunc_def, ← RatFunc.algebraMap_C, div_eq_iff (RatFunc.algebraMap_ne_zero hd0),
    ← map_mul] at h
  have hnd : (n : Polynomial K) = Polynomial.C c * d := RatFunc.algebraMap_injective K h
  have hunit : IsUnit (d : Polynomial K) :=
    hcop.isUnit_of_dvd' ⟨Polynomial.C c, by rw [hnd, mul_comm]⟩ dvd_rfl
  have hd1 : (d : Polynomial K) = 1 := hM.isUnit_iff.mp hunit
  refine ⟨toPoly_injective (by rw [hd1, toPoly_one]), toPoly_injective ?_⟩
  rw [hnd, hd1, mul_one, C_toPoly]

/-- A fraction with constant numerator and denominator denotes their ratio. -/
theorem toRF_of_natDegree_zero (f : Frac K) (hn : f.1.num.natDegree = 0)
    (hd : f.1.den.natDegree = 0) : f.toRF = RatFunc.C (f.1.num.coeff 0 / f.1.den.coeff 0) := by
  have e : ∀ p : Poly K, p.natDegree = 0 → (p : Polynomial K) = Polynomial.C (p.coeff 0) :=
    fun p hp => by
      rw [coeff_toPoly]
      exact Polynomial.eq_C_of_natDegree_eq_zero (by rw [← natDegree_toPoly]; exact hp)
  change RatFn.toRatFunc f.1 = _
  rw [RatFn.toRatFunc_def, e _ hn, e _ hd, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]

end Frac

lemma Poly.coeff_C_zero' {K : Type*} [Field K] [DecidableEq K] (c : K) :
    (CPolynomial.C c : Poly K).coeff 0 = c := by
  rw [coeff_toPoly, C_toPoly, Polynomial.coeff_C_zero]

lemma Poly.coeff_one_zero' {K : Type*} [Field K] [DecidableEq K] : (1 : Poly K).coeff 0 = 1 := by
  rw [coeff_toPoly, toPoly_one, Polynomial.coeff_one_zero]

namespace Run

/-- **Complete on rationals** (Appendix I v2 §1; no regularity). -/
theorem lvlToRat_ratCast : (n : ℕ) → (q : ℚ) → lvlToRat n (q : Lvl n) = some q
  | 0, q => by
    have h := Frac.repr_of_toRF_eq_C (q : Frac ℚ) q (by simp)
    change ToRat.toRat? (K := Frac ℚ) (q : Frac ℚ) = some q
    simp only [ToRat.toRat?]
    rw [h.1, h.2]
    simp only [natDegree_C, natDegree_one, Poly.coeff_C_zero', Poly.coeff_one_zero', div_one,
      and_self, ite_true]
  | n + 1, q => by
    have h := Frac.repr_of_toRF_eq_C (K := Lvl n) (q : Frac (Lvl n)) (q : Lvl n) (by simp)
    change (letI : ToRat (Lvl n) := ⟨lvlToRat n⟩; ToRat.toRat? (K := Frac (Lvl n))
      (q : Frac (Lvl n))) = some q
    simp only [ToRat.toRat?]
    rw [h.1, h.2]
    simp only [natDegree_C, natDegree_one, Poly.coeff_C_zero', Poly.coeff_one_zero', div_one,
      and_self, ite_true]
    exact lvlToRat_ratCast n q

/-- **Sound** (Appendix I v2 §1): a read rational is the element. -/
theorem lvlToRat_sound_aux : (n : ℕ) → (a : Lvl n) → (q : ℚ) → lvlToRat n a = some q →
    a = (q : Lvl n)
  | 0, a, q, h => by
    change ToRat.toRat? (K := Frac ℚ) a = some q at h
    simp only [ToRat.toRat?] at h
    split_ifs at h with hdeg
    have hq : a.1.num.coeff 0 / a.1.den.coeff 0 = q := Option.some.inj h
    change (a : Frac ℚ) = ((q : Lvl 0) : Frac ℚ)
    apply Frac.toRF_injective
    rw [Frac.toRF_of_natDegree_zero a hdeg.1 hdeg.2, hq]
    change _ = Frac.toRF ((q : Frac ℚ))
    rw [Frac.toRF_ratCast, show (q : RatFunc ℚ) = RatFunc.C (q : ℚ) from (map_ratCast _ q).symm]
  | n + 1, a, q, h => by
    change (letI : ToRat (Lvl n) := ⟨lvlToRat n⟩; ToRat.toRat? (K := Frac (Lvl n)) a) = some q
      at h
    simp only [ToRat.toRat?] at h
    split_ifs at h with hdeg
    have hq := lvlToRat_sound_aux n _ q h
    change (a : Frac (Lvl n)) = ((q : Lvl (n + 1)) : Frac (Lvl n))
    apply Frac.toRF_injective
    rw [Frac.toRF_of_natDegree_zero (K := Lvl n) a hdeg.1 hdeg.2, hq]
    change _ = Frac.toRF ((q : Frac (Lvl n)))
    rw [Frac.toRF_ratCast, map_ratCast]

/-- **The reader is sound** (Appendix I v2, signed off; binder names as signed off, v0.5 review
L-2). -/
theorem lvlToRat_sound (n : ℕ) (a : Lvl n) (q : ℚ) (h : lvlToRat n a = some q) :
    a = (q : Lvl n) :=
  lvlToRat_sound_aux n a q h

end Run

end Risch
