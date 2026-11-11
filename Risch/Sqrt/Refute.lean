import Risch.Sqrt.Descend
import Risch.Hyp.LogSound

/-!
# ADR 0016 S3: Q4 (soundness, both answers)

`notElementary`: if the source had an elementary integral, Q2 and Q5 would give one to the refuted
component `c·y_T` in `L`, and Q6 one in every realization of its own problem `compHyp inp T`; the
subfield `B = C⟮x, y_T⟯ ⊆ L` with the restricted derivation (`restrictDifferential`; ADR 0016 v2,
review L-1) is such a realization, and stage 2a's refutation (`not_anyConstants_B`, H8's chain, on
`checkRefute`'s checks) says it has none there.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)

/-- `B = C⟮x, y_T⟯ ⊆ L`. -/
noncomputable def SqRealization.Bf (n : ℕ) : IntermediateField C L :=
  IntermediateField.adjoin C (Set.range R.ev ∪ {R.yS n})

lemma SqRealization.ev_mem_Bf (n : ℕ) (g : Lvl 0) : R.ev g ∈ R.Bf n :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨g, rfl⟩)

lemma SqRealization.yS_mem_Bf (n : ℕ) : R.yS n ∈ R.Bf n :=
  IntermediateField.subset_adjoin _ _ (Or.inr rfl)

/-- `B` is closed under the derivation (`x′ = 1`, `y_T′ = (R_T′/(2R_T))·y_T`). The zero
derivation on `C` is local to this proof (ADR 0016 v2, review N-2: not an instance). -/
lemma SqRealization.Bf_deriv {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) : ∀ w ∈ R.Bf n, w′ ∈ R.Bf n := by
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C L := ⟨fun c => by rw [R.const]; exact (map_zero (algebraMap C L)).symm⟩
  apply adjoin_deriv_mem
  rintro s (⟨g, rfl⟩ | hs)
  · rw [R.ev_deriv]; exact R.ev_mem_Bf n _
  · rw [Set.mem_singleton_iff.mp hs, R.yS_deriv hi hn0 hn]
    exact mul_mem (R.ev_mem_Bf n _) (R.yS_mem_Bf n)

/-- **`B` as a realization of the component problem** (ADR 0016's Q6 detail, review L-1). -/
noncomputable def SqRealization.toB {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) :
    letI := restrictDifferential (R.Bf n) (R.Bf_deriv hi hn0 hn)
    HypRealization (compHyp inp n) C (R.Bf n) :=
  letI := restrictDifferential (R.Bf n) (R.Bf_deriv hi hn0 hn)
  { ev := R.ev.codRestrict (R.Bf n) (R.ev_mem_Bf n)
    y := ⟨R.yS n, R.yS_mem_Bf n⟩
    x_deriv := Subtype.ext (by
      rw [coe_restrictDifferential_deriv]; exact R.x_deriv)
    rad := Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, RingHom.codRestrict_apply, compHyp]
      exact R.yS_sq n)
    const := fun c => Subtype.ext (by
      rw [coe_restrictDifferential_deriv]; exact R.const c)
    constants := fun z hz => by
      have hz' : (z : L)′ = 0 := by
        rw [← coe_restrictDifferential_deriv (R.Bf n) (R.Bf_deriv hi hn0 hn), hz]; rfl
      obtain ⟨c, hc⟩ := R.constants z hz'
      exact ⟨c, Subtype.ext hc⟩
    gen := by
      rw [eq_top_iff]; intro w _
      have hS : (R.Bf n).val '' (Set.range (R.ev.codRestrict (R.Bf n) (R.ev_mem_Bf n)) ∪
          {⟨R.yS n, R.yS_mem_Bf n⟩}) = Set.range R.ev ∪ {R.yS n} := by
        rw [Set.image_union, Set.image_singleton, ← Set.range_comp]; rfl
      have hw : (w : L) ∈ (IntermediateField.adjoin C (Set.range (R.ev.codRestrict (R.Bf n)
          (R.ev_mem_Bf n)) ∪ {⟨R.yS n, R.yS_mem_Bf n⟩})).map (R.Bf n).val := by
        rw [IntermediateField.adjoin_map, hS]; exact w.2
      obtain ⟨a, ha, haw⟩ := (IntermediateField.mem_map _).mp hw
      rwa [show a = w from Subtype.ext haw] at ha }

/-- The `notElementary` case of Q4. -/
theorem rischSq_notElementary_holds {inp : SqInput} {c : SqCert} {r : ℕ × HypCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkRefute inp r = true)
    (R : SqRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  intro hE
  obtain ⟨n, c₂⟩ := r
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hi, hs⟩, hr⟩ := h
  simp only [checkRefute, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hn0, hn⟩, -⟩, ⟨⟨⟨hc, hfin⟩, hinf⟩, hlin⟩, hl⟩ := hr
  obtain ⟨lam, hlam⟩ : ∃ lam, c₂.lin = .incons lam := by
    revert hl; cases c₂.lin with
    | incons lam => exact fun _ => ⟨lam, rfl⟩
    | sol b => exact fun h => absurd h (by simp)
  rw [R.srcVal_eq hs] at hE
  have hn' := ((split_iff hi R).mp hE) n hn
  let _ := restrictDifferential (R.Bf n) (R.Bf_deriv hi hn0 hn)
  have hB := descend hi hn0 hn R hn' (R.toB hi hn0 hn)
  exact not_anyConstants_B hc hfin hinf hlin hlam (R.toB hi hn0 hn) hB

/-- **Q4 (soundness)** (ADR 0016, signed off). Every answer holds in every realization, for every
producer. -/
theorem rischSq_sound (prod : SqInput → Option SqCert) (inp : SqInput)
    (R : SqRealization inp C L) : (rischSq prod inp).Holds R := by
  rcases h : rischSq prod inp with ⟨c, hc⟩ | ⟨c, r, hc⟩ | why
  · exact rischSq_integral_holds hc R
  · exact rischSq_notElementary_holds hc R
  · trivial

end Risch.Sqrt
