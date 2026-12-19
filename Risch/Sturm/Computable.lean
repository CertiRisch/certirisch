import Risch.Sturm.Theorem
import CompPoly.Univariate.DivisionCorrectness
import CompPoly.Univariate.Deriv
import CompPoly.Univariate.ToPoly.RingHom

/-!
# ADR 0071: the computable Sturm sequence (D-SC, F3-C)

`sturmSeqC p q` on CompPoly's `CPolynomial ℚ`, proved equal to Mathlib's `Polynomial.sturmSeq` (F3-C).

CompPoly's `mod` is Mathlib's `%` divided by the divisor's leading coefficient
(`CPolynomial.mod_toPoly_eq_smul_mod`), which flips signs when that coefficient is negative; the step rescales by
`C q.leadingCoeff` to recover Mathlib's `-p % q` exactly (ADR 0071 §1).
-/

namespace Risch.Sturm

open CompPoly

/-- Rational polynomials, computably. -/
abbrev QP := CPolynomial ℚ

/-- The real polynomial of a rational one. -/
noncomputable def toR (p : QP) : Polynomial ℝ := (CPolynomial.toPoly p).map (algebraMap ℚ ℝ)

theorem toPoly_neg' (p : QP) : (-p).toPoly = -p.toPoly := by
  rw [← CPolynomial.toPolyRingHom_apply, map_neg, CPolynomial.toPolyRingHom_apply]

theorem toPoly_mul' (p q : QP) : (p * q).toPoly = p.toPoly * q.toPoly := by
  rw [← CPolynomial.toPolyRingHom_apply, map_mul, CPolynomial.toPolyRingHom_apply,
    CPolynomial.toPolyRingHom_apply]

/-- The rescaled step is Mathlib's `-p % q`. -/
theorem toPoly_step (p : QP) {q : QP} (hq : q ≠ 0) :
    (-(CPolynomial.C q.leadingCoeff * p.mod q)).toPoly = -p.toPoly % q.toPoly := by
  rw [toPoly_neg', toPoly_mul', CPolynomial.C_toPoly, CPolynomial.mod_toPoly_eq_smul_mod,
    CPolynomial.leadingCoeff_toPoly, Polynomial.neg_mod]
  have hq' : q.toPoly ≠ 0 := (CPolynomial.toPoly_eq_zero_iff q).not.2 hq
  rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 hq'), Polynomial.C_1, one_mul]

/-- **D-SC.** The computable Sturm sequence. -/
def sturmSeqC (p q : QP) : List QP :=
  if p = 0 then [] else p :: sturmSeqC q (-(CPolynomial.C q.leadingCoeff * p.mod q))
termination_by if p = 0 then 0 else if q = 0 then 1 else 2 + q.natDegree
decreasing_by
  rename_i hp
  by_cases hq : q = 0
  · simp [hq, hp]
  · have hst := toPoly_step p hq
    by_cases hr : -(CPolynomial.C q.leadingCoeff * p.mod q) = 0
    · simp only [hq, hr, hp, ↓reduceIte]; omega
    · simp only [hq, hr, hp, ↓reduceIte]
      have hq' : q.toPoly ≠ 0 := (CPolynomial.toPoly_eq_zero_iff q).not.2 hq
      have hr' : (-(CPolynomial.C q.leadingCoeff * p.mod q)).toPoly ≠ 0 :=
        (CPolynomial.toPoly_eq_zero_iff _).not.2 hr
      rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly q]
      have := Polynomial.natDegree_lt_natDegree hr' (by rw [hst]; exact EuclideanDomain.mod_lt _ hq')
      omega

/-- **F3-C.** The computable sequence is Mathlib's. -/
theorem sturmSeqC_toPoly (p q : QP) :
    (sturmSeqC p q).map CPolynomial.toPoly = Polynomial.sturmSeq p.toPoly q.toPoly := by
  induction p, q using sturmSeqC.induct with
  | case1 q =>
    rw [sturmSeqC]
    simp [CPolynomial.toPoly_zero]
  | case2 p q hp ih =>
    have hp' : p.toPoly ≠ 0 := (CPolynomial.toPoly_eq_zero_iff p).not.2 hp
    by_cases hq : q = 0
    · subst hq
      rw [sturmSeqC, ite_eq_right hp, List.map_cons, sturmSeqC]
      simp [CPolynomial.toPoly_zero, hp']
    · rw [sturmSeqC, ite_eq_right hp, List.map_cons, ih, toPoly_step p hq, Polynomial.sturmSeq_cons hp']

/-- The Sturm sequence commutes with a map of fields. -/
theorem map_sturmSeq {K L : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L] (f : K →+* L)
    (p q : Polynomial K) :
    (Polynomial.sturmSeq p q).map (Polynomial.map f) = Polynomial.sturmSeq (p.map f) (q.map f) := by
  induction p, q using Polynomial.sturmSeq.induct with
  | case1 q => simp
  | case2 p q hp ih =>
    have hp' : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).2 hp
    rw [Polynomial.sturmSeq_cons hp, List.map_cons, ih, Polynomial.sturmSeq_cons hp', Polynomial.map_mod,
      Polynomial.map_neg]

/-- `toR` commutes with the Sturm sequence. -/
theorem sturmSeqC_toR (p q : QP) : (sturmSeqC p q).map toR = Polynomial.sturmSeq (toR p) (toR q) := by
  have h : toR = Polynomial.map (algebraMap ℚ ℝ) ∘ CPolynomial.toPoly := rfl
  rw [h, ← List.map_map, sturmSeqC_toPoly, map_sturmSeq]
  rfl

/-! ## Sturm's theorem in the `Risch` namespace

`Risch/Sturm/Theorem.lean` states Sturm's theorem in Mathlib's `Polynomial` namespace (a possible upstream file). These
aliases are what the lemma map and the statement check (`Test/Adr71Statements.lean`) cite; the statement check also
compares their types with the `Polynomial` originals. -/

theorem card_roots_Ioo_eq_sturmVar {p : Polynomial ℝ} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0) :
    ((p.roots.toFinset.filter fun x => a < x ∧ x < b).card : ℤ) =
      Polynomial.sturmVar (Polynomial.sturmSeq p (Polynomial.derivative p)) a -
        Polynomial.sturmVar (Polynomial.sturmSeq p (Polynomial.derivative p)) b :=
  Polynomial.card_roots_Ioo_eq_sturmVar hp hab ha hb

theorem card_roots_Ioc_eq_sturmVar {p : Polynomial ℝ} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0 ∨ (Polynomial.derivative p).eval b ≠ 0) :
    ((p.roots.toFinset.filter fun x => a < x ∧ x ≤ b).card : ℤ) =
      Polynomial.sturmVar (Polynomial.sturmSeq p (Polynomial.derivative p)) a -
        Polynomial.sturmVar (Polynomial.sturmSeq p (Polynomial.derivative p)) b :=
  Polynomial.card_roots_Ioc_eq_sturmVar hp hab ha hb

theorem card_roots_eq_sturmVarBot_sub_sturmVarTop {p : Polynomial ℝ} (hp : p ≠ 0) :
    (p.roots.toFinset.card : ℤ) =
      Polynomial.sturmVarBot (Polynomial.sturmSeq p (Polynomial.derivative p)) -
        Polynomial.sturmVarTop (Polynomial.sturmSeq p (Polynomial.derivative p)) :=
  Polynomial.card_roots_eq_sturmVarBot_sub_sturmVarTop hp

end Risch.Sturm
