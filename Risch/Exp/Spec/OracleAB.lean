import Risch.Exp.Spec.OracleDefs

/-!
# P11a item (3), first part: the oracles' "no" answers (statements; proofs by group)

Groups A–D are generic in one monomial level `K(t)` (`Frac K`, `Dt = tp`), stated against the
executable definitions `intOfG`, `stripG`, `candG` (`Risch/Exp/OracleCore.lean`). Group E (the
assembly by induction on the tower) is done in the main session.
-/

open Risch Risch.Exp Risch.Run Polynomial
open scoped Differential

namespace Risch.Exp.OracleSpec


/-! ## Group A: reading constants -/

/-- `lvlToRat` is lawful at every level. -/
theorem lvlToRat_lawful (n : ℕ) : ToRatLawful (Lvl n) := ⟨fun x q h => Run.lvlToRat_sound n x q h, fun q => Run.lvlToRat_ratCast n q⟩

/-! ## Helpers: the polynomial part on `RatFunc K` -/

section Model

variable {F : Type} [Field F]

local notation "ιF" => algebraMap F[X] (RatFunc F)

/-- Proper: zero or negative degree. -/
def PropRF (f : RatFunc F) : Prop := f = 0 ∨ f.intDegree < 0

lemma propRF_zero : PropRF (0 : RatFunc F) := Or.inl rfl

lemma propRF_add {f g : RatFunc F} (hf : PropRF f) (hg : PropRF g) : PropRF (f + g) := by
  rcases hf with hf | hf
  · simpa [hf] using hg
  rcases hg with hg | hg
  · rw [hg, add_zero]; exact Or.inr hf
  by_cases hfg : f + g = 0
  · exact Or.inl hfg
  · right
    have h0 : g ≠ 0 := by
      intro h; rw [h, RatFunc.intDegree_zero] at hg; exact lt_irrefl _ hg
    exact lt_of_le_of_lt (RatFunc.intDegree_add_le h0 hfg) (max_lt hf hg)

lemma propRF_neg {f : RatFunc F} (hf : PropRF f) : PropRF (-f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  · right; rwa [RatFunc.intDegree_neg]

lemma propRF_sub {f g : RatFunc F} (hf : PropRF f) (hg : PropRF g) : PropRF (f - g) := by
  rw [sub_eq_add_neg]; exact propRF_add hf (propRF_neg hg)

lemma propRF_C_mul (k : F) {f : RatFunc F} (hf : PropRF f) : PropRF (RatFunc.C k * f) := by
  by_cases hk : k = 0
  · left; simp [hk]
  rcases hf with hf | hf
  · left; simp [hf]
  · right
    have h0 : f ≠ 0 := by
      intro h; rw [h, RatFunc.intDegree_zero] at hf; exact lt_irrefl _ hf
    have hk' : RatFunc.C k ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hk)
    rw [RatFunc.intDegree_mul hk' h0, RatFunc.intDegree_C, zero_add]
    exact hf

lemma propRF_div (a b : F[X]) (hb : b ≠ 0) (h : a = 0 ∨ a.natDegree < b.natDegree) :
    PropRF (ιF a / ιF b) := by
  rcases h with h | h
  · left; simp [h]
  · by_cases ha : a = 0
    · left; simp [ha]
    right
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero hb),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    omega

lemma eq_zero_of_propRF {p : F[X]} (h : PropRF (ιF p)) : p = 0 := by
  rcases h with h | h
  · exact (RatFunc.algebraMap_injective F) (h.trans (map_zero _).symm)
  · rw [RatFunc.intDegree_polynomial] at h; omega

/-- The polynomial part on `RatFunc`. -/
noncomputable def ppRF (f : RatFunc F) : F[X] := f.num / f.denom

lemma ppRF_spec (f : RatFunc F) : PropRF (f - ιF (ppRF f)) := by
  have hd := RatFunc.denom_ne_zero f
  have e : f - ιF (ppRF f) = ιF (f.num % f.denom) / ιF f.denom := by
    rw [ppRF, EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, sub_div,
      mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hd), RatFunc.num_div_denom]
  rw [e]
  apply propRF_div _ _ hd
  by_cases hr : f.num % f.denom = 0
  · exact Or.inl hr
  · exact Or.inr (Polynomial.natDegree_lt_natDegree hr (Polynomial.degree_mod_lt _ hd))

lemma ppRF_unique (f : RatFunc F) (p : F[X]) (h : PropRF (f - ιF p)) : ppRF f = p := by
  have h2 := propRF_sub h (ppRF_spec f)
  have e : f - ιF p - (f - ιF (ppRF f)) = ιF (ppRF f - p) := by rw [map_sub]; ring
  rw [e] at h2
  exact sub_eq_zero.mp (eq_zero_of_propRF h2)

lemma ppRF_add (f g : RatFunc F) : ppRF (f + g) = ppRF f + ppRF g := by
  apply ppRF_unique
  have e : f + g - ιF (ppRF f + ppRF g) = (f - ιF (ppRF f)) + (g - ιF (ppRF g)) := by
    rw [map_add]; ring
  rw [e]; exact propRF_add (ppRF_spec f) (ppRF_spec g)

lemma ppRF_sub (f g : RatFunc F) : ppRF (f - g) = ppRF f - ppRF g := by
  apply ppRF_unique
  have e : f - g - ιF (ppRF f - ppRF g) = (f - ιF (ppRF f)) - (g - ιF (ppRF g)) := by
    rw [map_sub]; ring
  rw [e]; exact propRF_sub (ppRF_spec f) (ppRF_spec g)

lemma ppRF_C_mul (k : F) (f : RatFunc F) : ppRF (RatFunc.C k * f) = Polynomial.C k * ppRF f := by
  apply ppRF_unique
  have e : RatFunc.C k * f - ιF (Polynomial.C k * ppRF f) = RatFunc.C k * (f - ιF (ppRF f)) := by
    rw [map_mul, RatFunc.algebraMap_C]; ring
  rw [e]; exact propRF_C_mul k (ppRF_spec f)

lemma ppRF_poly (p : F[X]) : ppRF (ιF p) = p :=
  ppRF_unique _ _ (by rw [sub_self]; exact propRF_zero)

/-- A quotient of polynomials with `deg A ≤ deg P` has a constant polynomial part. -/
lemma ppRF_div_of_le (A P : F[X]) (hP : P ≠ 0) (hle : A.natDegree ≤ P.natDegree) :
    ppRF (ιF A / ιF P) = Polynomial.C (A.coeff P.natDegree / P.leadingCoeff) := by
  apply ppRF_unique
  set s := A.coeff P.natDegree / P.leadingCoeff
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have e : ιF A / ιF P - ιF (Polynomial.C s) = ιF (A - Polynomial.C s * P) / ιF P := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hP), sub_mul,
      div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hP), map_sub, map_mul]
  rw [e]
  apply propRF_div _ _ hP
  by_cases hR : A - Polynomial.C s * P = 0
  · exact Or.inl hR
  right
  have hle' : (A - Polynomial.C s * P).natDegree ≤ P.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hle (Polynomial.natDegree_C_mul_le _ _))
  have hc : (A - Polynomial.C s * P).coeff P.natDegree = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree]
    simp only [s]; field_simp; ring
  rcases lt_or_eq_of_le hle' with h | h
  · exact h
  · exfalso; apply hR
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h]; exact hc

variable [Differential F]

/-- `D` on `F[t]`, `Dt = T`, as a polynomial. -/
noncomputable def dP (T P : F[X]) : F[X] := Differential.mapCoeffs P + derivative P * T

lemma algebraMap_dP (T P : F[X]) : ιF (dP T P) = monomialPolyDeriv (ιF T) P := by
  rw [dP, map_add, map_mul, monomialPolyDeriv]; ring

lemma natDegree_dP_le (T P : F[X]) (hT : T.natDegree ≤ 1) : (dP T P).natDegree ≤ P.natDegree := by
  rw [dP]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Differential.coeff_mapCoeffs, Polynomial.coeff_eq_zero_of_natDegree_lt hN, map_zero]
  · by_cases h0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, zero_mul,
        Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_derivative_le P
      omega

/-- The logarithmic derivative splits over numerator and denominator. -/
lemma logDeriv_split (T : F[X]) (z : RatFunc F) (hz : z ≠ 0) :
    monomialDeriv (ιF T) z / z =
      ιF (dP T z.num) / ιF z.num - ιF (dP T z.denom) / ιF z.denom := by
  have hn : z.num ≠ 0 := RatFunc.num_ne_zero hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hz' : z = RatFunc.mk z.num z.denom := by rw [RatFunc.mk_eq_div, RatFunc.num_div_denom]
  have hn' := RatFunc.algebraMap_ne_zero hn
  have hd' := RatFunc.algebraMap_ne_zero hd
  set P := z.num
  set Q := z.denom
  rw [hz', monomialDeriv_mk, monomialDerivAux, RatFunc.mk_eq_div, algebraMap_dP, algebraMap_dP]
  field_simp

lemma ppRF_logDeriv (T : F[X]) (hT : T.natDegree ≤ 1) (z : RatFunc F) (hz : z ≠ 0) :
    ppRF (monomialDeriv (ιF T) z / z) =
      Polynomial.C ((dP T z.num).coeff z.num.natDegree / z.num.leadingCoeff) -
        Polynomial.C ((dP T z.denom).coeff z.denom.natDegree / z.denom.leadingCoeff) := by
  rw [logDeriv_split T z hz, ppRF_sub,
    ppRF_div_of_le _ _ (RatFunc.num_ne_zero hz) (natDegree_dP_le _ _ hT),
    ppRF_div_of_le _ _ (RatFunc.denom_ne_zero z) (natDegree_dP_le _ _ hT)]

lemma coeff_dP_C (η₀ : F) (P : F[X]) :
    (dP (Polynomial.C η₀) P).coeff P.natDegree = P.leadingCoeff′ := by
  rw [dP, Polynomial.coeff_add, Differential.coeff_mapCoeffs, Polynomial.coeff_mul_C,
    Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    Polynomial.coeff_natDegree]
  ring

lemma coeff_dP_CX (η₀ : F) (P : F[X]) :
    (dP (Polynomial.C η₀ * Polynomial.X) P).coeff P.natDegree =
      P.leadingCoeff′ + (P.natDegree : F) * η₀ * P.leadingCoeff := by
  rw [dP, Polynomial.coeff_add, Differential.coeff_mapCoeffs, Polynomial.coeff_natDegree,
    ← mul_assoc]
  rcases h : P.natDegree with _ | k
  · rw [Polynomial.coeff_mul_X_zero]; simp
  · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Polynomial.coeff_derivative, ← h,
      Polynomial.coeff_natDegree, h]
    push_cast; ring

end Model

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

theorem intOfG_sound (hL : ToRatLawful K) {s : K} {M : ℤ} (h : intOfG s = some M) :
    s = (M : K) := by
  unfold intOfG at h
  rcases hr : ToRat.toRat? s with _ | r
  · rw [hr] at h; exact absurd h (by simp)
  · rw [hr] at h
    simp only at h
    split_ifs at h with hd
    have hM : r.num = M := Option.some.inj h
    subst hM
    rw [hL.1 s r hr]
    calc ((r : ℚ) : K) = (((r.num : ℚ)) : K) := by rw [Rat.coe_int_num_of_den_eq_one hd]
      _ = (r.num : K) := Rat.cast_intCast _

theorem intOfG_int (hL : ToRatLawful K) (m : ℤ) : intOfG (m : K) = some m := by
  unfold intOfG
  rw [show (m : K) = ((m : ℚ) : K) from (Rat.cast_intCast m).symm, hL.2]
  simp

/-! ## Group B: polynomial parts of logarithmic derivatives -/


/-! Helpers (transfer to `RatFunc K`). -/

lemma toPoly_polyPart (f : Frac K) :
    CompPoly.CPolynomial.toPoly (polyPart f) = ppRF (Frac.toRF f) := by
  rw [polyPart, Run.toPoly_divR, ← (Exp.toRF_num_denom f).1, ← (Exp.toRF_num_denom f).2]; rfl

lemma toRF_derivDiv (tp : Poly K) (w : Frac K) :
    Frac.toRF (Frac.derivation tp w / w) =
      monomialDeriv (algebraMap K[X] (RatFunc K) (CompPoly.CPolynomial.toPoly tp)) (Frac.toRF w) /
        Frac.toRF w := by
  rw [Frac.toRF_div, Frac.toRF_derivation]; rfl

lemma toRF_ne_zero' {w : Frac K} (hw : w ≠ 0) : Frac.toRF w ≠ 0 :=
  fun h => hw (Frac.toRF_injective (h.trans Frac.toRF_zero.symm))

/-- **Primitive `t`** (`Dt = η₀ ∈ K`): a polynomial logarithmic derivative is `Dc/c`, `c ∈ K*`. -/
theorem polyLogDeriv_prim (η₀ : K) {w : Frac K} (hw : w ≠ 0) {r : Poly K}
    (h : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      ofP r = w′ / w) :
    ∃ c : K, c ≠ 0 ∧ r = CompPoly.CPolynomial.C (c′ / c) := by
  change ofP r = Frac.derivation (CompPoly.CPolynomial.C η₀) w / w at h
  have hW := toRF_ne_zero' hw
  have h1 : ppRF (Frac.toRF (ofP r)) = ppRF (Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C η₀) w / w)) := by rw [h]
  rw [Run.toRF_ofP, ppRF_poly, toRF_derivDiv, CompPoly.CPolynomial.C_toPoly,
    ppRF_logDeriv (Polynomial.C η₀) (by simp) _ hW, coeff_dP_C, coeff_dP_C,
    (RatFunc.monic_denom _).leadingCoeff] at h1
  refine ⟨(Frac.toRF w).num.leadingCoeff,
    Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hW), ?_⟩
  apply CompPoly.CPolynomial.toPoly_injective
  rw [h1, CompPoly.CPolynomial.C_toPoly, ← Polynomial.C_sub]
  congr 1
  simp

/-- **Hyperexponential `t`** (`Dt = η₀·t`): a polynomial logarithmic derivative is
`q·η₀ + Dc/c`, `q ∈ ℤ`, `c ∈ K*`. -/
theorem polyLogDeriv_exp (η₀ : K) {w : Frac K} (hw : w ≠ 0) {r : Poly K}
    (h : letI : Differential (Frac K) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      ofP r = w′ / w) :
    ∃ (c : K) (q : ℤ), c ≠ 0 ∧ r = CompPoly.CPolynomial.C ((q : K) * η₀ + c′ / c) := by
  change ofP r = Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) w / w at h
  have hW := toRF_ne_zero' hw
  have h1 : ppRF (Frac.toRF (ofP r)) = ppRF (Frac.toRF (Frac.derivation
      (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) w / w)) := by rw [h]
  rw [Run.toRF_ofP, ppRF_poly, toRF_derivDiv, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.X_toPoly,
    ppRF_logDeriv (Polynomial.C η₀ * Polynomial.X)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) _ hW, coeff_dP_CX, coeff_dP_CX,
    (RatFunc.monic_denom _).leadingCoeff] at h1
  have hc : (Frac.toRF w).num.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hW)
  refine ⟨(Frac.toRF w).num.leadingCoeff,
    ((Frac.toRF w).num.natDegree : ℤ) - ((Frac.toRF w).denom.natDegree : ℤ), hc, ?_⟩
  apply CompPoly.CPolynomial.toPoly_injective
  rw [h1, CompPoly.CPolynomial.C_toPoly, ← Polynomial.C_sub]
  congr 1
  simp only [Derivation.map_one_eq_zero, mul_one, zero_add, div_one]
  field_simp
  push_cast
  ring

/-- The polynomial part is additive and `ℤ`-linear (`Frac` is reduced, so it is well defined). -/
theorem polyPart_add (f g : Frac K) : polyPart (f + g) = polyPart f + polyPart g := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [CompPoly.CPolynomial.toPoly_add, toPoly_polyPart, toPoly_polyPart, toPoly_polyPart,
    Frac.toRF_add, ppRF_add]
theorem polyPart_intMul (m : ℤ) (f : Frac K) :
    polyPart ((m : Frac K) * f) = CompPoly.CPolynomial.C (m : K) * polyPart f := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, toPoly_polyPart,
    toPoly_polyPart, Frac.toRF_mul, Frac.toRF_intCast,
    show ((m : RatFunc K)) = RatFunc.C (m : K) from (map_intCast _ m).symm, ppRF_C_mul]

/-- **The polynomial part of a logarithmic derivative** has degree `0`, for `deg tp ≤ 1`. -/
theorem polyPart_logDeriv_natDegree (tp : Poly K) (htp : tp.natDegree ≤ 1) {z : Frac K}
    (hz : z ≠ 0) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    (polyPart (z′ / z)).natDegree = 0 := by
  show (polyPart (Frac.derivation tp z / z)).natDegree = 0
  rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_polyPart, toRF_derivDiv,
    ppRF_logDeriv _ (by rwa [← CompPoly.CPolynomial.natDegree_toPoly]) _ (toRF_ne_zero' hz),
    ← Polynomial.C_sub, Polynomial.natDegree_C]

end Generic

end Risch.Exp.OracleSpec


