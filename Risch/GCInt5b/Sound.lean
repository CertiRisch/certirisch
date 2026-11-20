import Risch.GCInt5b.Run

/-!
# GI5b-S3, S3b (ADR 0043): soundness

On GI5a's `residuesIrrational` path the run's answers are ADR 0032's on the remainder `g₁` it
computes, whose value is `g − Σ a·u′/u − Σ rootPart` (GI5b-S2b): `integral` gives
`g = h′ + Σ a·u′/u + Σ rootPart`, and `notElementary` transfers because a root part's coefficients
`α/e` are constants (`hasElemAny_sub_finset`). Every other answer is GI5a's (GI5-S3).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- Subtracting a root part (constant coefficients `α/e`) does not change elementary
integrability. -/
lemma GReal.hasElemAny_sub_rootPart (R : GReal inp Ck L) (c : GCert) (rt : RootTerm) (f : L) :
    HasElementaryIntegralAnyConstants L (f - R.rootPart c rt) ↔
      HasElementaryIntegralAnyConstants L f := by
  rw [GReal.rootPart, Finset.mul_sum]
  simp only [← mul_assoc]
  refine Risch.Run.hasElemAny_sub_finset f _ _ _ fun α => ?_
  rw [IsScalarTower.algebraMap_apply ℚ Ck L, ← map_inv₀, ← map_mul]
  exact R.const _

lemma GReal.hasElemAny_sub_rootParts (R : GReal inp Ck L) (c : GCert) (rts : List RootTerm)
    (f : L) :
    HasElementaryIntegralAnyConstants L (f - (rts.map (R.rootPart c)).sum) ↔
      HasElementaryIntegralAnyConstants L f :=
  Risch.Run.hasElemAny_sub_listSum f rts _ fun rt _ X => R.hasElemAny_sub_rootPart c rt X

/-- The base checks hold on GI5a's `residuesIrrational` path. -/
lemma rischGC5_irr_base {prod : GInput → GCert5} {inp : GInput} {A : Bool × ℕ × ℕ}
    (h : rischGC5 prod inp = .refused (.residuesIrrational A)) :
    checkCurveG inp (prod inp).base = true ∧ checkSrcG inp (prod inp).base = true ∧
      checkHerm inp.C (prod inp).base.B (prod inp).base.dw (prod inp).base.g
        (prod inp).base.hw = true := by
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  exact rischGC_resid ((hiff.2.2.1 A).1 h).1

/-- **GI5b-S3. Soundness:** every answer holds in every realization, for every producer. -/
theorem rischGC5b_sound (prod : GInput → GCert5b) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC5b prod inp).Holds R := by
  have hiff := rischGC5b_iff prod inp
  simp only at hiff
  obtain ⟨hG, hI, hN, -, -⟩ := hiff
  set cb := prod inp with hcb
  set c := cb.c5.base with hcdef
  set g₁ := remGB inp.C.n c cb.c5.logs cb.rts with hg₁def
  rcases h5 : rischGC5b prod inp with r | ⟨c', ts, rts⟩ | ⟨c', ts, rts⟩ | r
  · obtain ⟨hr, -⟩ := (hG r).1 h5
    have := rischGC5_sound (fun _ => cb.c5) inp R
    rw [hr] at this
    exact this
  · obtain ⟨⟨A, v, hirr, -⟩, hok, h1, rfl, rfl⟩ := (hI c' ts rts).1 h5
    obtain ⟨hc, hs, hh⟩ := rischGC5_irr_base hirr
    rw [Bool.and_eq_true] at hok
    obtain ⟨hu, huz, hrem⟩ := R.eVal_remGB c hc hs hh cb.c5.logs cb.rts hok.1 hok.2
    obtain ⟨rfl, hc₁, hs₁, hh₁⟩ := rischGC_answer (Or.inl h1)
    have hsound := rischGC_sound (fun _ => c.withRem g₁ cb.rem) _ (R.toRem c.B g₁)
    rw [h1] at hsound
    simp only [GResult.Holds] at hsound
    have key := (R.toRem c.B g₁).gVal_eq _ hc₁ hs₁ hh₁
    rw [R.toRem_eVal, show (c.withRem g₁ cb.rem).B = c.B from rfl,
      show (c.withRem g₁ cb.rem).g = g₁ from rfl, hsound, R.toRem_antider, hrem] at key
    refine ⟨fun t ht => ?_, huz, ?_⟩
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      exact hu t' ht'
    · change R.gVal = _ + R.logPart c _ + (cb.rts.map (R.rootPart c)).sum
      rw [key]; ring
  · obtain ⟨⟨A, v, hirr, -⟩, hok, h1, rfl, rfl⟩ := (hN c' ts rts).1 h5
    obtain ⟨hc, hs, hh⟩ := rischGC5_irr_base hirr
    rw [Bool.and_eq_true] at hok
    obtain ⟨-, -, hrem⟩ := R.eVal_remGB c hc hs hh cb.c5.logs cb.rts hok.1 hok.2
    obtain ⟨rfl, hc₁, hs₁, hh₁⟩ := rischGC_answer (Or.inr h1)
    have hsound := rischGC_sound (fun _ => c.withRem g₁ cb.rem) _ (R.toRem c.B g₁)
    rw [h1] at hsound
    simp only [GResult.Holds] at hsound
    have key := (R.toRem c.B g₁).gVal_eq _ hc₁ hs₁ hh₁
    rw [R.toRem_eVal, show (c.withRem g₁ cb.rem).B = c.B from rfl,
      show (c.withRem g₁ cb.rem).g = g₁ from rfl, hrem] at key
    show ¬ HasElementaryIntegralAnyConstants L R.gVal
    rw [← R.hasElemAny_sub_logPart c (cb.c5.logs.map LogTerm.out),
      ← R.hasElemAny_sub_rootParts c cb.rts, ← key]
    exact hsound
  · trivial

/-- **GI5b-S3b. An `integral` answer is an elementary integral** (new constants allowed). -/
theorem GResult5b.Holds.elementary (R : GReal inp Ck L) {c : GCert} {ts : List (ℚ × PCert)}
    {rts : List RootTerm} (h : (GResult5b.integral (inp := inp) c ts rts).Holds R) :
    HasElementaryIntegralAnyConstants L R.gVal := by
  obtain ⟨-, -, h⟩ := h
  rw [← R.hasElemAny_sub_logPart c ts, ← R.hasElemAny_sub_rootParts c rts, h]
  rw [show (R.antider c)′ + R.logPart c ts + (rts.map (R.rootPart c)).sum - R.logPart c ts -
    (rts.map (R.rootPart c)).sum = (R.antider c)′ by ring]
  exact (hasElementaryIntegral_of_eq_deriv rfl).anyConstants

end Risch.GCInt
