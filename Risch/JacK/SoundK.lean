import Risch.JacK.DivFactsT9
import Risch.Jac.Sound

/-!
# ADR 0027 T10–T14: infinite order, no elementary integral, soundness, consistency

* T10 `checkK_infinite_order`: `N·D` principal makes `(N·m)·X` principal (`rel_cnsmul`: `m·D − X`
  is principal), against T9;
* T11 `checkK_not_elementary`: Trager (`trager_step_odd`, ADR 0023 V5) with `sigmaQF`, then T10;
* T12 `rischK_sound`, T13 `rischK_jac`, T14 `checkK_consistent`: as ADR 0023's V11, V12, V15.
-/

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Statements

open Classical

/-- **T10 (V9′, infinite order).** For a checked certificate, `N·D` is never principal, `N ≥ 1`. -/
theorem checkK_infinite_order {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkK, Bool.and_eq_true] at h; exact h.1)) R w
      ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  rintro ⟨w, hw⟩
  have hres : checkRes inp c.res = true := by simp only [checkK, Bool.and_eq_true] at h; exact h.1
  set hcc := checkCurve_of_checkRes hres
  have hr := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hodd : Odd (pdeg inp.P) := hr.1.1.1.1.1.2
  have hD := resDiv_valid (inp := inp) (res := c.res) hodd hr.1.1.2
  have h1 : Rel hcc R σ (resDiv inp.P c.res) (resDiv inp.P c.res) 1 :=
    ⟨hD, prin_congr hcc R (by simp) (prin_zero hcc R)⟩
  -- `m·D − X` is principal
  have hX : Prin hcc R ((c.m : ℤ) • mpDiv σ (resDiv inp.P c.res) - mpDiv σ (XK inp c)) := by
    have := (rel_cnsmul hcc hodd R σ h1 c.m).2
    rw [mul_one] at this
    exact this
  have hND : Prin hcc R ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := ⟨w, hw⟩
  have hNX : Prin hcc R ((N : ℤ) • mpDiv σ (XK inp c)) :=
    prin_congr hcc R (by rw [smul_sub, smul_smul, smul_smul, mul_comm (c.m : ℤ)]; abel)
      (prin_sub hcc R (prin_zsmul hcc R hND c.m) (prin_zsmul hcc R hX N))
  obtain ⟨w', hw'⟩ := hNX
  exact divisor_factsK h R σ N hN ⟨w', hw'⟩

/-- **T11 (V10′, no elementary integral).** -/
theorem checkK_not_elementary {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  intro he
  have hres : checkRes inp c.res = true := by
    simp only [checkK, Bool.and_eq_true] at h; exact h.1
  have hres' := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hres'
  have := QF.fact_not_isSquare hres'.1.2
  let σ : QF c.res.d →+* C := (sigmaQF c.res.d C).toRingHom
  obtain ⟨M, w, hM, hw⟩ := trager_step_odd hres R σ he
  exact checkK_infinite_order h R σ M hM ⟨w, hw⟩

/-- **T14 (V15′, consistency).** A checked certificate never coexists with a checked
`integralLogK` certificate (ADR 0015). -/
theorem checkK_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : KCert}
    (h : checkK inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  have hK' := hK
  simp only [Bool.and_eq_true] at hK'
  obtain ⟨⟨hcK, -⟩, -⟩ := hK'
  let σ : K →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨L, _, _, _, R, -⟩ := exists_hypRealizationK hcK (AlgebraicClosure ℚ) σ
  exact checkK_not_elementary h R.toHypRealization (checkLogK_sound hK R).anyConstants

/-- **T12 (V11′, soundness).** Every answer holds in every realization over `K`, for every producer
and all bounds. -/
theorem rischK_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (bK : KBounds) (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischK prodA prodL prodK prodT prodR b bK inp).Holds R := by
  unfold rischK
  split
  · split
    · trivial
    · split
      · split
        · trivial
        · split
          · trivial
          · split
            · next c' hc' => exact ⟨checkSrcH_hasGen (by
                simp only [checkK, checkRes, Bool.and_eq_true] at hc'
                exact hc'.1.1.1.1.2), checkK_not_elementary hc' R.toHypRealization⟩
            · trivial
      · trivial
  · next j' _ => exact rischJac_sound prodA prodL prodK prodT prodR b inp R

/-- **T13 (V12′, ADR 0023's answers are kept).** Every answer of `rischJac` other than
`noCertificate` is returned unchanged. -/
theorem rischK_jac (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds) (inp : HypInput)
    {j : JacResult K inp} (hj : rischJac prodA prodL prodK prodT prodR b inp = j)
    (hnc : ∀ r b', j ≠ .refused r (.noCertificate b')) :
    rischK prodA prodL prodK prodT prodR b bK inp = .jac j := by
  unfold rischK
  rw [hj]
  split
  · simp_all
  · rfl

end Statements

end Risch.JacK
