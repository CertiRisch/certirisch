import Risch.Hyp.LogCert
import Risch.Hyp.EvenPartB

/-!
# ADR 0013 S2: the run's statements G3–G8, G10

Soundness of `rischHypB` (G3, with G10 its corollary), stage 2a unchanged (G4), the refusal
reasons (G5), and the consistency of opposite answers (G6, G8). `notElementaryLog`'s soundness
(G7) is H8's argument on the remainder `remInput inp c`, which has the same curve, so a
realization of the input is one of the remainder (`HypRealization.toRem`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Risch.Run Risch.G0
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- A realization of the input is one of the remainder (only `B` differs). -/
def HypRealization.toRem {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) :
    HypRealization (remInput inp c) C L :=
  ⟨R.ev, R.y, R.x_deriv, R.rad, R.const, R.constants, R.gen⟩

/-- H8's `notElementary` chain: with stage 2a's checks and an inconsistency vector, `c_r/y` has no
elementary integral. -/
lemma not_anyConstants_cr {inp : HypInput} {c : HypCert} {lam : List ℚ}
    (hc : checkCurve inp c = true) (hfin : isPoly (crOf inp c) = true)
    (hinf : checkInf inp c = true) (hlin : checkLin inp c = true) (hl : c.lin = .incons lam)
    (R : HypRealization inp C L) :
    ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf inp c) / R.y) := by
  intro hcr
  have hinf' : pdeg inp.P % 2 = 1 ∨ resInfQ inp.P (crOf inp c) = 0 := by
    simp only [checkInf, Bool.or_eq_true, beq_iff_eq] at hinf; exact hinf
  obtain ⟨v, hv⟩ := residueFree_algebraic hc R hfin hinf' hcr
  obtain ⟨-, bC, -, hdeg, heq⟩ := antideriv_poly_bound hc R hfin hv
  exact checkLin_incons_sound hc hl hlin bC hdeg heq

/-- ... and so `B·y` has none. -/
lemma not_anyConstants_B {inp : HypInput} {c : HypCert} {lam : List ℚ}
    (hc : checkCurve inp c = true) (hfin : isPoly (crOf inp c) = true)
    (hinf : checkInf inp c = true) (hlin : checkLin inp c = true) (hl : c.lin = .incons lam)
    (R : HypRealization inp C L) :
    ¬ HasElementaryIntegralAnyConstants L (R.ev inp.B * R.y) := fun hB => by
  have hcr := hasElementaryIntegralAnyConstants_sub_deriv R (R.ev c.h * R.y) hB
  rw [R.sub_deriv_eq_cr hc] at hcr
  exact not_anyConstants_cr hc hfin hinf hlin hl R hcr

/-- H8's `integral` branch: a fully checked stage-2a solution gives an elementary integral of the
source. -/
lemma stage2a_integral_sound {inp : HypInput} {c : HypCert} {b : Lvl 0}
    (h : checkCurve inp c && checkSrcH inp && isPoly (crOf inp c) && checkInf inp c &&
      checkLin inp c = true) (hb : c.lin = .sol b) (R : HypRealization inp C L) :
    HasElementaryIntegral L R.srcVal := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcur, hsrc⟩, -⟩, -⟩, hlin⟩ := h
  simp only [checkLin, hb, Bool.and_eq_true, decide_eq_true_eq] at hlin
  have hBy : R.ev inp.B * R.y = ((R.ev c.h + R.ev b) * R.y)′ := by
    rw [add_mul, Derivation.map_add, R.deriv_b_y hcur hlin.2, ← R.sub_deriv_eq_cr hcur]
    ring
  rw [R.srcVal_eq hcur hsrc]
  exact (hasElementaryIntegral_odd_iff hcur R).1.mpr (hasElementaryIntegral_of_eq_deriv hBy.symm)

/-- **G7 (soundness of `notElementaryLog`).** A checked curve and source, and stage 2a's checks
with an inconsistency vector on the remainder, give `notElementaryLog`'s meaning in every
realization: the decomposition, and no elementary integral of the remainder or the source. -/
theorem checkRem_sound {inp : HypInput} {c : HypLogCert} {c₂ : HypCert} {lam : List ℚ}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
    (hl : c₂.lin = .incons lam) (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hs⟩, hr⟩ := h
  simp only [checkRem, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hc₂, hfin⟩, hinf⟩, hlin⟩ := hr
  set R' := R.toRem c
  have h1 : R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R := by
    rw [R.srcVal_eq hc hs, R.deriv_mul_y hc, c.logVal_eq hc R]
    simp only [remInput, map_sub, map_add, map_mul, map_div₀, map_ofNat]
    ring
  have h2 : R.ev (remInput inp c).B * R.y =
      (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y := by
    have := R'.sub_deriv_eq_cr hc₂
    exact eq_add_of_sub_eq' this
  have h3 : ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) :=
    not_anyConstants_cr hc₂ hfin hinf hlin hl R'
  refine ⟨h1, h2, h3, fun hsrc => h3 ?_⟩
  rw [R.srcVal_eq hc hs] at hsrc
  have hB := liouville_anyConstants R.constantsAlgClosed ((hasElementaryIntegral_odd_iff hc R).2.mp hsrc)
  have hrem : HasLF L (R.ev (remInput inp c).B * R.y) := by
    have hBy : R.ev (remInput inp c).B * R.y =
        R.ev inp.B * R.y + (-(R.ev c.w * R.y))′ + (-1) * c.logVal R := by
      rw [Derivation.map_neg, R.deriv_mul_y hc, c.logVal_eq hc R]
      simp only [remInput, map_sub, map_add, map_mul, map_div₀, map_ofNat]
      ring
    rw [hBy]
    refine HasLF.add (HasLF.add hB ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim,
      -(R.ev c.w * R.y), by simp⟩) (HasLF.const_mul (by simp) (c.hasLF_logVal R))
  have hrem' := (hasElementaryIntegral_of_hasLF hrem).anyConstants
  have := hasElementaryIntegralAnyConstants_sub_deriv R (R.ev c₂.h * R.y) hrem'
  rwa [h2, add_sub_cancel_left] at this

/-- G3 under F5's body as signed off before ADR 0011 amendment A (`HoldsOdd`): the proof of G3,
which S-E3 (`holds_iff_holdsOdd`) turns into G3 itself. -/
theorem rischHypB_soundOdd (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).HoldsOdd R := by
  unfold rischHypB
  split
  · split
    · trivial
    · next c _ =>
      split
      · split
        · split
          · exact ⟨checkSrcH_hasGen (by simp_all), checkLog_srcVal (by simp_all) R⟩
          · split
            · next c₂ _ =>
              split
              · split
                · next lam hc' =>
                  exact ⟨checkSrcH_hasGen (by simp_all), checkRem_sound (by simp_all) hc' R⟩
                · trivial
              · trivial
            · trivial
        · trivial
      · trivial
  · exact rischHyp_soundOdd prodA inp R

/-- **G3 (soundness)** (its meaning F5 amended by ADR 0011 amendment A, 2026-11-20). Every answer
of `rischHypB` holds in every realization, for every pair of producers. -/
theorem rischHypB_sound (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).Holds R :=
  (EvenPart.HypBResult.holds_iff_holdsOdd R _).2 (rischHypB_soundOdd prodA prodL inp R)

/-- **G10 (the corollary).** An `integralLog` answer gives an elementary integral of the source. -/
theorem rischHypB_integralLog_elementary (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L)
    {c : HypLogCert} {h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true}
    (he : rischHypB prodA prodL inp = .integralLog c h) : HasElementaryIntegral L R.srcVal := by
  exact (fun _ => checkLog_sound h R) he

/-- **G4 (stage 2a unchanged).** When stage 2a answers, `rischHypB` returns that answer. -/
theorem rischHypB_stage2a (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    (h : ∀ why, rischHyp prodA inp ≠ .refused why) :
    rischHypB prodA prodL inp = .stage2a (rischHyp prodA inp) := by
  unfold rischHypB
  split
  · next why hr => exact absurd hr (h why)
  · rfl

/-- **G5 (refusals).** `rischHypB` refuses exactly when stage 2a refuses and the log certificate
fails, with the first failing check as the reason (`identityFails`: the identity fails and no
checked inconsistency vector for the remainder was produced). -/
theorem rischHypB_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (why : HypRefuse) :
    (rischHypB prodA prodL inp = .refused why .noCertificate ↔
      rischHyp prodA inp = .refused why ∧ prodL inp = none) ∧
    (∀ c, prodL inp = some c →
      (rischHypB prodA prodL inp = .refused why .notCurve ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = false) ∧
      (rischHypB prodA prodL inp = .refused why .sourceMismatch ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = false) ∧
      (rischHypB prodA prodL inp = .refused why .identityFails ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = true ∧ checkLog inp c = false ∧
          ¬ ∃ c₂ lam, prodA (remInput inp c) = some c₂ ∧ checkRem inp c c₂ = true ∧
            c₂.lin = .incons lam)) := by
  unfold rischHypB
  rcases hA : rischHyp prodA inp with _ | _ | why'
  · simp
  · simp
  · rcases hL : prodL inp with _ | c
    · simp
    · dsimp only
      split_ifs with h1 h2 h3
      · simp_all
      · rcases hR : prodA (remInput inp c) with _ | c₂
        · simp_all
        · simp only
          split_ifs with h4
          · split
            · simp_all
            · rename_i hl
              simp only [Bool.not_eq_true] at h3
              simp_all
          · simp_all
      · simp_all
      · simp_all

/-- **G6 (no contradictory certificates).** A checked log certificate and a fully checked
stage-2a inconsistency vector never coexist for one input. -/
theorem checkLog_consistent {inp : HypInput} {c₁ : HypLogCert} {c₂ : HypCert}
    (h₁ : checkCurve inp c₁.toCert && checkSrcH inp && checkLog inp c₁ = true)
    (h₂ : checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
      checkLin inp c₂ = true) : ∀ lam, c₂.lin ≠ .incons lam := by
  intro lam hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  obtain ⟨⟨hc₁, hs⟩, hl₁⟩ := h₁
  obtain ⟨⟨⟨⟨hc₂, -⟩, hfin⟩, hinf⟩, hlin⟩ := h₂
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_hypRealization hc₁ (AlgebraicClosure ℚ)
  have hE := (checkLog_sound (c := c₁) (by simp [hc₁, hs, hl₁]) R).anyConstants
  rw [R.srcVal_eq hc₁ hs] at hE
  exact not_anyConstants_B hc₂ hfin hinf hlin hl R ((hasElementaryIntegral_odd_iff hc₁ R).2.mp hE)

/-- **G8 (no contradictory certificates, `notElementaryLog`).** A checked `notElementaryLog` pair
never coexists with a checked log certificate, nor with a fully checked stage-2a solution. -/
theorem checkRem_consistent {inp : HypInput} {c : HypLogCert} {c₂ : HypCert} {lam : List ℚ}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
    (hl : c₂.lin = .incons lam) :
    (∀ c₁ : HypLogCert, (checkCurve inp c₁.toCert && checkSrcH inp && checkLog inp c₁) = false) ∧
    (∀ c₃ : HypCert, checkCurve inp c₃ && checkSrcH inp && isPoly (crOf inp c₃) &&
      checkInf inp c₃ && checkLin inp c₃ = true → ∀ b, c₃.lin ≠ .sol b) := by
  have h' := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hc, hs⟩, -⟩ := h'
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_hypRealization hc (AlgebraicClosure ℚ)
  have hne := (checkRem_sound h hl R).2.2.2
  refine ⟨fun c₁ => Bool.eq_false_iff.mpr fun h₁ => hne (checkLog_sound h₁ R).anyConstants, ?_⟩
  intro c₃ h₃ b hb
  exact hne (stage2a_integral_sound h₃ hb R).anyConstants

end Risch.Hyp
