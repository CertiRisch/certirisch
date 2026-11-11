import Risch.HypK.LogCert

/-!
# ADR 0015: M1–M3, the Liouville form over `K` and `integralLogK`'s meaning

M1 (`checkLogK_liouville`), M2 (`checkLogK_srcVal`) and M3 (`checkLogK_sound`), statements verbatim
from ADR 0015's Appendix A (signed off 2026-11-10, draft v2). The proof of M1, its norm step
(`ofQ_P_not_sq`) and the converse of M1 (`liouville_val`, `checkLogK_of_liouville`) are the
independent review's (`notes/reviews/2026-11-10-adr15.md`; `~/scratch/review-adr15/probe/M1.lean`
and `Keys.lean`), adopted with attribution: here `liouville_val` carries the computation and M1 is
it plus the checked identity.
-/

universe u

namespace Risch.HypK

open Risch Risch.G0 Risch.G0K Risch.Hyp
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The norm step over `K` (review, `Keys.lean`): with a checked curve, `ofQ P` is not a square in
`K(x)` (`P` is squarefree over every field of characteristic `0`, ADR 0011's
`checkCurve_separable`). -/
theorem ofQ_P_not_sq {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (g : LvlK K 0) : g ^ 2 ≠ ofQ inp.P := by
  intro h
  have h2 := congrArg toRK h
  have hP : isPoly inp.P = true := by
    simp only [checkCurve, Bool.and_eq_true] at hc; exact hc.1.1.1.1
  rw [map_pow, toRK_ofQ, toRF_of_isPoly hP, ratFuncMap_algebraMap] at h2
  obtain ⟨hsep, h3⟩ := checkCurve_separable hc K
  exact not_sq_of_squarefree hsep.squarefree (by omega) (toRK g) h2

/-- `ofQ` sends `x` to `x` (review). -/
lemma ofQ_x : (ofQ (Lvl.x 0) : LvlK K 0) = LvlK.x 0 :=
  toRK_injective (by rw [toRK_ofQ, toR0_x, ratFuncMap_X, toRK_x])

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

omit [IsAlgClosed C] in
/-- `d/dx` along `evK` (review): `(evK g)′ = evK(DK g)`, from ADR 0012's `chain_ruleK`, K0 and
`agree` at `x`. -/
lemma HypRealizationK.deriv_evK [Algebra.IsAlgebraic ℚ K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (g : LvlK K 0) : (R.evK g)′ = R.evK (DK g) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hx : (R.evK (LvlK.x 0))′ = 1 := by rw [← ofQ_x, R.agree]; exact R.x_deriv
  rw [chain_ruleK R.evK (deriv_const_eq_zero (K := K) R.evK) g, hx, mul_one]

/-- The paired log over `evK` (review; ADR 0013's `HypRealization.logDeriv_pair`, repeated over
`evK`): `(log u)′ − (log σu)′ = evK(logOddK)·y`, both sides `0` when `a = b = 0`. -/
lemma HypRealizationK.logDeriv_pair [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypCert}
    (hc : checkCurve inp c = true) (R : HypRealizationK K inp C L) (l : LogTermK K) :
    Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
      Differential.logDeriv (R.evK l.a - R.evK l.b * R.y) =
      R.evK (logOddK (ofQ inp.P) l) * R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hD := R.deriv_evK
  have hP := P_ne_zero hc
  have hPe : R.ev inp.P ≠ 0 := (map_ne_zero R.ev).mpr hP
  have hyy : R.y ^ 2 = R.evK (ofQ inp.P) := by rw [R.agree]; exact R.rad
  have hy' : R.y′ = R.evK (DK (ofQ inp.P) / (2 * ofQ inp.P)) * R.y := by
    rw [(R.deriv hP inp.P).2]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, ← hD, R.agree, (R.deriv hP inp.P).1]
  by_cases hab : l.a = 0 ∧ l.b = 0
  · obtain ⟨ha, hb⟩ := hab
    simp [logOddK, ha, hb, Differential.logDeriv]
  · have hn : l.a ^ 2 - l.b ^ 2 * ofQ inp.P ≠ 0 := by
      intro h0
      by_cases hb : l.b = 0
      · apply hab; refine ⟨?_, hb⟩
        rw [hb] at h0; simpa using h0
      · apply ofQ_P_not_sq hc (l.a / l.b)
        field_simp; linear_combination h0
    have hNe : R.evK (l.a ^ 2 - l.b ^ 2 * ofQ inp.P) ≠ 0 := (map_ne_zero R.evK).mpr hn
    have hN : (R.evK l.a + R.evK l.b * R.y) * (R.evK l.a - R.evK l.b * R.y) ≠ 0 := by
      intro h; apply hNe
      rw [map_sub, map_mul, map_pow, map_pow, ← hyy]; linear_combination h
    have hu := left_ne_zero_of_mul hN
    have hs := right_ne_zero_of_mul hN
    have hoP : R.evK (ofQ inp.P) ≠ 0 := by rw [R.agree]; exact hPe
    unfold Differential.logDeriv
    rw [div_sub_div _ _ hu hs, div_eq_iff (mul_ne_zero hu hs)]
    simp only [Derivation.map_add, Derivation.map_sub, Derivation.leibniz, smul_eq_mul, hD, hy',
      logOddK]
    simp only [map_div₀, map_mul, map_sub, map_add, map_pow, map_ofNat] at hNe ⊢
    rw [← hyy] at hNe ⊢
    have hy0 : R.y ≠ 0 := R.y_ne_zero hc
    field_simp
    ring

/-- The right-hand side of M1 is the checked identity's right-hand side, mapped by `evK`, times
`y`, for **any** certificate on a checked curve (review, `liouville_val`). -/
theorem liouville_val [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (hc : checkCurve inp c.toCert = true) (R : HypRealizationK K inp C L) :
    (R.evK c.w * R.y)′ + c.logValK R = R.evK (DK c.w + c.w * DK (ofQ inp.P) / (2 * ofQ inp.P) +
      (c.logs.map fun l => LvlK.const l.c * logOddK (ofQ inp.P) l).sum) * R.y := by
  have hD := R.deriv_evK
  have hP := P_ne_zero hc
  have hy' : R.y′ = R.evK (DK (ofQ inp.P) / (2 * ofQ inp.P)) * R.y := by
    rw [(R.deriv hP inp.P).2]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, ← hD, R.agree, (R.deriv hP inp.P).1]
  have hsum : c.logValK R =
      R.evK ((c.logs.map fun l => LvlK.const l.c * logOddK (ofQ inp.P) l).sum) * R.y := by
    unfold HypLogCertK.logValK
    induction c.logs with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons, List.sum_cons, map_add, add_mul, ih, map_mul]
      rw [R.logDeriv_pair hc l]; ring
  rw [hsum, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy', hD]
  simp only [map_add, map_mul, map_div₀, map_ofNat]
  ring

/-- **M1 (the Liouville form over `K`).** With a checked curve and identity, in every realization
over `K` the odd part is `(w·y)′ + Σ evK(c)·((log u)′ − (log σu)′)`. *Proof: the review's
(`liouville_val`, then the checked identity mapped by `evK` and `agree` at `B`).* -/
theorem checkLogK_liouville [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (hc : checkCurve inp c.toCert = true) (hl : checkLogK inp c = true)
    (R : HypRealizationK K inp C L) :
    R.ev inp.B * R.y = (R.evK c.w * R.y)′ + c.logValK R := by
  simp only [checkLogK, decide_eq_true_eq] at hl
  rw [liouville_val hc R, ← hl, R.agree]

/-- The converse of M1 (review, `checkLogK_of_liouville`; a helper, not a signed-off statement).
With a checked curve, M1's conclusion in one realization implies the check: a certificate the
checker rejects makes M1's conclusion false in every realization. -/
theorem checkLogK_of_liouville [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (hc : checkCurve inp c.toCert = true) (R : HypRealizationK K inp C L)
    (h : R.ev inp.B * R.y = (R.evK c.w * R.y)′ + c.logValK R) : checkLogK inp c = true := by
  rw [liouville_val hc R, ← R.agree] at h
  have hy0 : R.y ≠ 0 := R.y_ne_zero hc
  have := mul_right_cancel₀ hy0 h
  simp only [checkLogK, decide_eq_true_eq]
  exact R.evK.injective this

/-- **M2 (`integralLogK`'s meaning).** A checked curve, source and identity give the source as the
even part plus the certificate's antiderivative, differentiated, in every realization over `K`.
*Plan: `srcVal_eq` (ADR 0011), then M1. (`integralLogK`'s `hasGen` conjunct is
`checkSrcH_hasGen`, in M4.)* -/
theorem checkLogK_srcVal [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true)
    (R : HypRealizationK K inp C L) :
    R.srcVal = R.ev inp.A + (R.evK c.w * R.y)′ + c.logValK R := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hc, hs⟩, hl⟩ := h
  rw [R.srcVal_eq hc hs, checkLogK_liouville hc hl R, add_assoc]

omit [IsAlgClosed C] in
/-- The log part over `K` is a Liouville form: its coefficients `evK(c)` are constants (K0). -/
lemma HypLogCertK.hasLF_logValK [Algebra.IsAlgebraic ℚ K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (c : HypLogCertK K) : HasLF L (c.logValK R) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  apply hasLF_list_sum
  intro l _
  refine ⟨Bool, inferInstance, fun b => if b then R.evK (LvlK.const l.c)
      else -R.evK (LvlK.const l.c), fun b => ?_,
    fun b => if b then R.evK l.a + R.evK l.b * R.y else R.evK l.a - R.evK l.b * R.y, 0, ?_⟩
  · cases b <;> simp [deriv_const_eq_zero (K := K) R.evK]
  · simp; ring

/-- **M3 (the corollary).** A checked curve, source and identity give an elementary integral of the
source. *Proof: as ADR 0013's G2: M1 is a Liouville form with constants `evK(c)` (K0:
`deriv_const_eq_zero`), H4 for the even part, `hasElementaryIntegral_of_hasLF`.* -/
theorem checkLogK_sound [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true)
    (R : HypRealizationK K inp C L) : HasElementaryIntegral L R.srcVal := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hc, hs⟩, hl⟩ := h
  rw [R.srcVal_eq hc hs]
  refine (hasElementaryIntegral_odd_iff hc R.toHypRealization).1.mpr
    (hasElementaryIntegral_of_hasLF ?_)
  rw [checkLogK_liouville hc hl R, add_comm]
  exact HasLF.add (c.hasLF_logValK R)
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, R.evK c.w * R.y, by simp⟩

end Risch.HypK
