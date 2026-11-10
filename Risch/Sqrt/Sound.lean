import Risch.Sqrt.Comp

/-!
# ADR 0016 S2: the `integral` answer (Q4's `integral` case, Q4′) and the refusals (Q8)

`rischSq_integral_holds`: an `integral` answer's meaning (the source is the sum of the components'
certified derivatives, F3's form) holds in every realization: Q2, then Q3 per component. Q4 itself,
which also covers `notElementary`, is stated with S3's lemmas (ADR 0016's build plan). Q4′ is the
corollary `HasElementaryIntegral`. Q8 characterizes the refusals; its proof is the independent
review's (`notes/reviews/2026-11-10-adr16.md`, `w/Q8.lean`), adopted with attribution.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The components' sum over `comps.zipIdx` is the sum over `range (length)`. -/
lemma sum_zipIdx {M : Type*} [AddCommMonoid M] (l : List CompCert) (g : ℕ → M) :
    (l.zipIdx.map fun p => g p.2).sum = ((List.range l.length).map g).sum := by
  rw [show (fun p : CompCert × ℕ => g p.2) = g ∘ Prod.snd from rfl, ← List.map_map,
    List.zipIdx_map_snd, List.range_eq_range']

/-- **Q4, the `integral` case** (S2). Certified components: the source is the sum of their
certified derivatives, in every realization. -/
theorem rischSq_integral_holds {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true)
    (R : SqRealization inp C L) :
    R.srcVal = (c.comps.zipIdx.map fun p => R.compVal p.2 p.1).sum := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, hs⟩, ha⟩ := h
  simp only [checkAllComps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
  obtain ⟨hlen, hall⟩ := ha
  rw [R.srcVal_eq hs, ← hlen, ← sum_zipIdx]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hpn : p.2 < c.comps.length := by
    have := List.mem_zipIdx hp
    omega
  exact checkComp_identity hi (hlen ▸ hpn) (hall p hp) R

/-- A component certificate's value is a Liouville form. -/
lemma SqRealization.hasLF_compVal {inp : SqInput} (R : SqRealization inp C L) (n : ℕ)
    (cc : CompCert) : HasLF L (R.compVal n cc) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hderiv : ∀ z : L, HasLF L z′ := fun z =>
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, z, by simp⟩
  cases cc with
  | zero =>
    simp only [SqRealization.compVal]
    exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, 0, by simp⟩
  | rat v logs roots =>
    simp only [SqRealization.compVal]
    exact hasLF_certVal R.const R.ev _
  | log w logs =>
    simp only [SqRealization.compVal]
    refine HasLF.add (hderiv _) (hasLF_list_sum' _ _ fun l _ => ?_)
    rw [mul_sub, sub_eq_add_neg, ← neg_mul, show -((l.c : ℚ) : L) = (((-l.c : ℚ)) : L) by
      push_cast; ring]
    exact HasLF.add (hasLF_log (k := ((l.c : ℚ) : L)) (Risch.G0.derivation_ratCast _ _) _)
      (hasLF_log (k := ((-l.c : ℚ) : L)) (Risch.G0.derivation_ratCast _ _) _)
  | g0 X Y coord v logs roots =>
    simp only [SqRealization.compVal, certValAt]
    refine HasLF.add (HasLF.add (hderiv _) (hasLF_list_sum' _ _ fun cu _ =>
      hasLF_log (R.const _) _)) (hasLF_list_sum' _ _ fun rs _ => ?_)
    induction ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset
      using Finset.induction_on with
    | empty => simpa using hderiv 0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact HasLF.add (hasLF_log (R.const a) _) ih

/-- **Q4′ (the corollary)** (ADR 0016, signed off). An `integral` answer gives an elementary integral of the source. -/
theorem rischSq_hasElementaryIntegral (prod : SqInput → Option SqCert) (inp : SqInput)
    (R : SqRealization inp C L) {c : SqCert}
    {h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true}
    (he : rischSq prod inp = .integral c h) : HasElementaryIntegral L R.srcVal := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  refine (fun _ => ?_) he
  rw [rischSq_integral_holds h R]
  exact hasElementaryIntegral_of_hasLF (hasLF_list_sum' _ _ fun p _ => R.hasLF_compVal p.2 p.1)

/-- **Q8 (refusals)** (ADR 0016, signed off; the proof is the review's, `~/scratch/review-adr16/w/Q8.lean`). Each refusal reason occurs exactly when the checks fail in order. -/
theorem rischSq_refused_iff (prod : SqInput → Option SqCert) (inp : SqInput) :
    (rischSq prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischSq prod inp = .refused .notIndependent ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = false) ∧
    (rischSq prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = true ∧ checkSrcQ inp = false) ∧
    (rischSq prod inp = .refused .componentRejected ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = true ∧ checkSrcQ inp = true ∧
        checkAllComps inp c = false ∧ ∀ r, c.refute = some r → checkRefute inp r = false) := by
  unfold rischSq
  rcases hp : prod inp with _ | c
  · simp
  · simp only [reduceCtorEq, Option.some.injEq, exists_eq_left']
    by_cases hi : checkIndep inp.P c.indep = true
    · by_cases hs : checkSrcQ inp = true
      · by_cases ha : checkAllComps inp c = true
        · simp [hi, hs, ha]
        · rcases hr0 : c.refute with _ | r
          · simp [hi, hs, ha]
          · by_cases hr : checkRefute inp r = true
            · simp [hi, hs, ha, hr]
            · simp [hi, hs, ha, hr]
      · simp [hi, hs]
    · simp [hi]

end Risch.Sqrt
