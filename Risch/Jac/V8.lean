import Risch.Jac.V8Model

/-!
# V8, `divisor_facts` (ADR 0023 J5b–J5h)

For a checked certificate, `N·(E − B)` principal (`N ≥ 1`) is impossible: V6 gives `A`, `B₁` over
`ℚ(√d)` (or `ℚ`) working in every realization; read in a realization over `𝕂 = ℚ̄_p` through the
embedding data, scaled to a primitive pair over `ℤ_p`, the run's data satisfy `divisor_core`'s
hypotheses (Hensel, the discs, the degree bound), which ends in V7.

This file: the checker's conditions read as facts (`admissible_spec`, `congNe_spec`), and V8.
-/

open Polynomial

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly Risch.Jac.Padic

local notation "tp" => CompPoly.CPolynomial.toPoly

section Checks

variable {d : ℚ} [Fact (¬ IsSquare d)]

lemma admissible_spec {p s g : ℕ} {Pbar : List (ZMod p)} {B : MP (QF d)}
    (h : admissible p s g Pbar B = true) :
    ∃ ub bv : List (ZMod p), redCoeffs p s B.u = some ub ∧ redCoeffs p s B.v = some bv ∧
      1 ≤ B.u.natDegree ∧ B.u.natDegree ≤ g ∧
      ∃ xb : Fin B.u.natDegree → ZMod p, Function.Injective xb ∧
        (∀ i, evalList ub (xb i) = 0) ∧ (∀ i, evalList Pbar (xb i) ≠ 0) := by
  unfold admissible at h
  split at h
  · rename_i ub bv hub hbv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hlen⟩, hP⟩ := h
    have hL : (do let a ← List.range p; pure (a : ZMod p) : List (ZMod p)) =
        (List.range p).map (fun a : ℕ => (a : ZMod p)) := by simp [List.map_eq_flatMap]
    rw [hL] at hlen hP
    set rts := ((List.range p).map (fun a : ℕ => (a : ZMod p))).filter
      (fun a => evalList ub a == 0) with hrts
    have hinj : ∀ a ∈ List.range p, ∀ b ∈ List.range p, (a : ZMod p) = b → a = b := by
      intro a ha b hb h
      have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
      rwa [Nat.mod_eq_of_lt (List.mem_range.1 ha), Nat.mod_eq_of_lt (List.mem_range.1 hb)] at this
    have hnd : rts.Nodup := (List.Nodup.map_on hinj List.nodup_range).filter _
    refine ⟨ub, bv, hub, hbv, h1, h2, fun i => rts.get (i.cast hlen.symm), ?_, ?_, ?_⟩
    · intro i j hij
      have := (List.Nodup.get_inj_iff hnd).1 hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro i
      have := List.get_mem rts (i.cast hlen.symm)
      simp only [rts, List.mem_filter, beq_iff_eq] at this
      exact this.2
    · intro i
      exact hP _ (List.get_mem _ _)
  · simp at h

lemma congNe_spec {p s : ℕ} {E B : MP (QF d)} (h : congNe p s E B = true) :
    E.u.natDegree = B.u.natDegree ∧
      ∃ eu bu ev bv : List (ZMod p), redCoeffs p s E.u = some eu ∧ redCoeffs p s B.u = some bu ∧
        redCoeffs p s E.v = some ev ∧ redCoeffs p s B.v = some bv ∧ eu = bu ∧
        (∀ i, ev.getD i 0 = bv.getD i 0) ∧ ¬(E.u = B.u ∧ E.v = B.v) := by
  unfold congNe at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hdeg, hm⟩, hne'⟩ := h
  have hne : ¬(E.u = B.u ∧ E.v = B.v) := by
    rintro ⟨h1, h2⟩; simp [h1, h2] at hne'
  refine ⟨hdeg, ?_⟩
  split at hm
  · rename_i eu bu ev bv heu hbu hev hbv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hm
    refine ⟨eu, bu, ev, bv, heu, hbu, hev, hbv, hm.1, fun i => ?_, hne⟩
    by_cases hi : i < max ev.length bv.length
    · exact hm.2 i hi
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  · simp at hm

end Checks

end Risch.Jac
