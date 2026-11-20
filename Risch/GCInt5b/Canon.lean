import Risch.GCInt5b.Sound
import Risch.GCInt5.Canon

/-!
# GI5b-S8, S9 (ADR 0043): consistency and residue-level canonicity; the degenerate-witness lemmas

GI5b-S8 from S3 and S3b (and GI5a's GI5-S3b) in a realization over `ℚ̄` (ADR 0032's
`exists_gReal`). GI5b-S9 from S3: an `integral` answer's log part is `g − (antider c)′`, whose
residue is `g`'s (`DPlace.res_sub`, `DPlace.res_deriv`). `deg0_harmless`, `e0_harmless` (review
L-1): a root term with `deg R = 0` or `e = 0` contributes `0` to the trace and to the meaning.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

/-- The curve check holds whenever the run answers `integral` or `notElementary`. -/
lemma rischGC5b_curve {prod : GInput → GCert5b} {inp : GInput}
    (h : (rischGC5b prod inp).IsIntegral ∨ (rischGC5b prod inp).IsNotElementary) :
    checkCurveG inp (prod inp).c5.base = true := by
  have hiff := rischGC5b_iff prod inp
  simp only at hiff
  obtain ⟨hG, hI, hN, -, -⟩ := hiff
  have h5 := rischGC5_iff (fun _ => (prod inp).c5) inp
  simp only at h5
  rcases hr : rischGC5b prod inp with r | ⟨c', ts, rts⟩ | ⟨c', ts, rts⟩ | r <;>
    rw [hr] at h <;> simp only [GResult5b.IsIntegral, GResult5b.IsNotElementary, or_false,
      false_or] at h
  · obtain ⟨hr5, -⟩ := (hG r).1 hr
    rcases r with ⟨c', ts⟩ | ⟨c', ts⟩ | r
    · rcases (h5.2.2.2.2.2.1 c' ts).1 hr5 with ⟨-, hb⟩ | ⟨-, hres, -⟩
      · exact (rischGC_answer (Or.inl hb)).2.1
      · exact (rischGC_resid hres).1
    · rcases (h5.2.2.2.2.2.2 c' ts).1 hr5 with ⟨-, hb⟩ | ⟨-, hres, -⟩
      · exact (rischGC_answer (Or.inr hb)).2.1
      · exact (rischGC_resid hres).1
    · simp at h
  · exact (rischGC5_irr_base ((hI c' ts rts).1 hr).1.choose_spec.choose_spec.1).1
  · exact (rischGC5_irr_base ((hN c' ts rts).1 hr).1.choose_spec.choose_spec.1).1

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- An `integral` answer (GI5a's or GI5b's) that holds is an elementary integral. -/
lemma GResult5b.elementary_of_holds (R : GReal inp Ck L) {r : GResult5b inp} (hi : r.IsIntegral)
    (hr : r.Holds R) : HasElementaryIntegralAnyConstants L R.gVal := by
  match r, hi, hr with
  | .gi5a (.integral c ts), _, hr => exact GResult5.Holds.elementary R hr
  | .integral c ts rts, _, hr => exact GResult5b.Holds.elementary R hr

/-- A `notElementary` answer (GI5a's or GI5b's) that holds says so. -/
lemma GResult5b.not_elementary_of_holds (R : GReal inp Ck L) {r : GResult5b inp}
    (hn : r.IsNotElementary) (hr : r.Holds R) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  match r, hn, hr with
  | .gi5a (.notElementary c ts), _, hr => exact hr
  | .notElementary c ts rts, _, hr => exact hr

/-- **GI5b-S8. Consistency:** two producers never give `integral` and `notElementary` (GI5a's or
GI5b's) on one input. -/
theorem rischGC5b_consistent (p₁ p₂ : GInput → GCert5b) (inp : GInput)
    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsNotElementary) : False := by
  obtain ⟨L', _, _, _, _, ⟨R'⟩⟩ := exists_gReal (p₁ inp).c5.base (rischGC5b_curve (Or.inl h₁))
  exact GResult5b.not_elementary_of_holds R' h₂ (rischGC5b_sound p₂ inp R')
    (GResult5b.elementary_of_holds R' h₁ (rischGC5b_sound p₁ inp R'))

/-- An `integral` answer that holds has log part `g − (antider c)′` for some `c` (for S9). -/
theorem GResult5b.logPartVal_of_holds (R : GReal inp Ck L) {r : GResult5b inp} (hi : r.IsIntegral)
    (hr : r.Holds R) : ∃ c : GCert, r.logPartVal R = R.gVal - (R.antider c)′ := by
  match r, hi, hr with
  | .gi5a (.integral c ts), _, hr =>
    exact ⟨c, by rw [GResult5b.logPartVal, hr.2]; ring⟩
  | .integral c ts rts, _, hr =>
    exact ⟨c, by rw [GResult5b.logPartVal, hr.2.2]; ring⟩

/-- **GI5b-S9. Residue-level canonicity** (Q3): the log parts of two `integral` answers (GI5a's or
GI5b's, from any two producers) have the same residue at every place of every realization. -/
theorem rischGC5b_logPart_residues (p₁ p₂ : GInput → GCert5b) (inp : GInput)
    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral)
    (R : GReal inp Ck L) (p : DPlace Ck L) :
    p.res ((rischGC5b p₁ inp).logPartVal R) = p.res ((rischGC5b p₂ inp).logPartVal R) := by
  obtain ⟨c₁, e₁⟩ := GResult5b.logPartVal_of_holds R h₁ (rischGC5b_sound p₁ inp R)
  obtain ⟨c₂, e₂⟩ := GResult5b.logPartVal_of_holds R h₂ (rischGC5b_sound p₂ inp R)
  rw [e₁, e₂, p.res_sub, p.res_sub, p.res_deriv, p.res_deriv]

/-! ## Sanity lemmas (proved) -/

/-- `deg R = 0` reduces everything to `[]` (the zero ring); harmless (`deg0_harmless`). -/
theorem rzRed_deg0 (R : PQ) (a : ZX) (h : R.natDegree = 0) : rzRed R a = [] := by
  simp [rzRed, h]

/-- A `deg R = 0` root term has no roots. -/
theorem rootsZ_deg0 (R : PQ) (h : R.natDegree = 0) : rootsZ Ck R = ∅ := by
  have h' : (CPolynomial.toPoly R).natDegree = 0 := by rw [← CPolynomial.natDegree_toPoly]; exact h
  unfold rootsZ
  rw [Polynomial.eq_C_of_natDegree_eq_zero h', Polynomial.map_C, Polynomial.roots_C]
  rfl

/-- **`deg R = 0`: both sides vanish** (the run's trace coordinates and the meaning), so
`checkRoot`'s `1 ≤ deg R` is needed by no statement: it rejects a degenerate witness (M2; adopted
from the review's `rev_deg0_harmless`). -/
theorem deg0_harmless (R : GReal inp Ck L) (n : ℕ) (c : GCert) (rt : RootTerm)
    (h : rt.R.natDegree = 0) :
    (∀ q ∈ (ldTrace n c rt).c, q = 0) ∧ R.rootPart c rt = 0 := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [ldTrace, trZ, h, List.range_zero, List.map_nil, List.sum_nil, mul_zero,
      List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    rfl
  · rw [GReal.rootPart, rootsZ_deg0 _ h, Finset.sum_empty, mul_zero]

/-- **`e = 0`: both sides vanish** (`1/0 = 0` in `ℚ`, `0⁻¹ = 0` in `L`), so `checkRoot`'s `e ≠ 0` is
needed by no statement: it rejects a degenerate witness (M3; adopted from the review's
`rev_e0_harmless`). -/
theorem e0_harmless (R : GReal inp Ck L) (n : ℕ) (c : GCert) (rt : RootTerm) (h : rt.e = 0) :
    (∀ q ∈ (ldTrace n c rt).c, q = 0) ∧ R.rootPart c rt = 0 := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [ldTrace, h, div_zero, List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    simp [pC]
  · rw [GReal.rootPart, h, map_zero, inv_zero, zero_mul]

end Risch.GCInt
