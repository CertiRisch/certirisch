import Risch.JacK.FinPartComplete

/-!
# ADR 0027 K6 (F9): the producer's helpers are correct

* `bezout1_spec`: for coprime inputs, `bezout1` returns a Bézout pair;
* `multAt_spec`: `multAt` is the root multiplicity (with enough fuel);
* the coefficient round trips `ofList (coeffs u) = u` (also through `ZMod.val` and `(re, im)`).
-/

open Polynomial

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

section Generic

variable {K : Type} [Field K] [DecidableEq K]

lemma bezout1_spec {a b : Poly K} (h : IsCoprime (tp a) (tp b)) :
    tp (bezout1 a b).1 * tp a + tp (bezout1 a b).2 * tp b = 1 := by
  have hb := CPolynomial.xgcd_bezout a b 0
  have hg := CPolynomial.xgcd_toPoly_eq_gcd a b
  set r := CPolynomial.xgcd a b 0
  have hr : r = CPolynomial.xgcd a b := rfl
  have hu : IsUnit (tp r.1) := by
    rw [hr, hg]; exact EuclideanDomain.gcd_isUnit_iff.2 h
  obtain ⟨k, hk, hkr⟩ := Polynomial.isUnit_iff.1 hu
  have hc0 : r.1.coeff 0 = k := by
    rw [CPolynomial.coeff_toPoly, ← hkr, coeff_C_zero]
  have hk0 : k ≠ 0 := hk.ne_zero
  simp only [CPolynomial.Bezout] at hb
  have e := congrArg CPolynomial.toPoly hb
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, ← hkr] at e
  simp only [bezout1, ← hr, hc0, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  calc Polynomial.C k⁻¹ * tp r.2.1 * tp a + Polynomial.C k⁻¹ * tp r.2.2 * tp b
      = Polynomial.C k⁻¹ * (tp r.2.1 * tp a + tp r.2.2 * tp b) := by ring
    _ = Polynomial.C k⁻¹ * Polynomial.C k := by rw [e]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hk0, C_1]

lemma tp_ofList_coeffs (u : Poly K) : tp (ofList (coeffs u)) = tp u := by
  ext j
  rw [tp_ofList, coeffs_getD, CPolynomial.coeff_toPoly]

lemma tp_ofList_map_coeffs {L : Type} [Field L] [DecidableEq L] (φ : K → L) (ψ' : L → K)
    (hφ : ∀ x, ψ' (φ x) = x) (h0 : ψ' 0 = 0) (u : Poly K) :
    tp (ofList ((coeffs u).map φ |>.map ψ')) = tp u := by
  ext j
  rw [tp_ofList, List.map_map, ← CPolynomial.coeff_toPoly, ← coeffs_getD]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (coeffs u)[j]? with
  | none => simp [h0]
  | some x => simp [hφ]

end Generic

section Mult

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

lemma multAt_spec (c : ZMod p) : ∀ (fuel : ℕ) (P : Poly (ZMod p)),
    rootMultiplicity c (tp P) ≤ fuel → multAt c fuel P = rootMultiplicity c (tp P)
  | 0, P, h => by rw [multAt]; omega
  | fuel + 1, P, h => by
    rw [multAt]
    by_cases hP : P ≠ 0 ∧ CPolynomial.eval c P = 0
    · rw [if_pos hP]
      have hP0 : tp P ≠ 0 := fun h0 => hP.1 (CPolynomial.toPoly_injective
        (h0.trans CPolynomial.toPoly_zero.symm))
      have hroot : (tp P).IsRoot c := by
        rw [IsRoot, ← CPolynomial.eval_toPoly]; exact hP.2
      have hdvd : (X - C c) ∣ tp P := dvd_iff_isRoot.2 hroot
      have hq : tp (P / (CPolynomial.X - CPolynomial.C c)) = tp P / (X - C c) := by
        rw [tp_div, CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly]
      have hmul : tp P = (X - C c) * (tp P / (X - C c)) := (EuclideanDomain.mul_div_cancel' 
        (X_sub_C_ne_zero c) hdvd).symm
      have hQ0 : tp P / (X - C c) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; exact hP0 hmul
      have hm : rootMultiplicity c (tp P) = rootMultiplicity c (tp P / (X - C c)) + 1 := by
        conv_lhs => rw [hmul]
        rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero c) hQ0), rootMultiplicity_X_sub_C_self]
        ring
      rw [multAt_spec c fuel _ (by rw [hq]; omega), hq, hm]
      ring
    · rw [if_neg hP]
      symm
      by_cases hP0 : P = 0
      · rw [hP0, CPolynomial.toPoly_zero, rootMultiplicity_zero]
      · refine rootMultiplicity_eq_zero fun hr => hP ⟨hP0, ?_⟩
        rw [CPolynomial.eval_toPoly]; exact hr

end Mult

end Risch.JacK
