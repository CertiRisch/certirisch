import Risch.Analytic.BranchPlane
import Risch.Analytic.Coverage2

/-!
# ADR 0068, stage AC-2a-P: A8-G form (b) along plane-curve branches

AC-2a's statement with the superelliptic branch `branchFn` replaced by any branch continued along `J`
(ADR 0067 D-BA `BranchAlong`, A8-B′). No new definitions. Statements signed off by the lead (ADR 0068 §15,
2026-12-15).

* **AC-2a-P-S** `algAnti_along`: an answer holding in every realization is, along `Y` with `BranchAlong inp.C J Y`,
  one antiderivative of `gFn inp Y` on all of `J`, differing from `algAntiFn a Y ℓ` (any continuous logarithms) by a
  locally constant function with jumps in `algJumpLattice a` across `exclAlg a Y J` (closed and discrete in `J`).
* **AC-2a-P-E** `algLogs_exist_along`: such continuous logarithms exist (non-vacuity).
* **AC-2a-P-M** `interval_M4_along`: milestone 4's `integral` answers (its whole scope, class P included).
* **AC-2a-P-C** `interval_M4_sep`: with A8-B′-J, on an open interval of separable fibres free of zeros of `den`,
  through each root of `f(t₀, ·)`.

The proofs go through AC-2a's core lemmas `algAnti_core` and `algLogs_core`, which take only "analytic at every point
of `J`" and "a branch at every point of `J`"; `BranchAlong` gives both (`curveBranch_of_along`).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.A8 Risch.AlgC Risch.GC Risch.AlgC.M2

/-- **AC-2a-P-S.** -/
theorem algAnti_along {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y) :
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  intro Z
  rcases J.eq_empty_or_nonempty with hJ | ⟨t₀, ht₀⟩
  · -- `J = ∅`: every clause is vacuous
    subst hJ
    refine ⟨fun x hx => hx.elim, 0, fun t ht => ht.elim, fun ℓ _ => ⟨?_, ?_⟩⟩
    · rintro t ⟨ht, -⟩; exact ht.elim
    · rintro t₁ ⟨ht, -⟩; exact ht.elim
  · exact algAnti_core J hJo hJc hdenJ a h (fun t ht => (hY t ht).1) (fun t ht => curveBranch_of_along hY ht) ht₀

/-- **AC-2a-P-E.** Continuous logarithms exist along every continued branch. -/
theorem algLogs_exist_along {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (a : AlgAntider2) {Y : ℂ → ℂ}
    (hY : BranchAlong inp.C J Y) :
    ∃ ℓ, ContLogAlg a Y J (exclAlg a Y J) ℓ :=
  algLogs_core J hJo a fun t ht => (hY t ht).1

/-- **AC-2a-P-M (milestone 4, its whole scope).** -/
theorem interval_M4_along {inp : AlgInput} (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y) :
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨hZ, F, hF, hℓ⟩ := algAnti_along J hJo hJc hdenJ a
    (fun Ck L _ _ _ _ _ _ _ R => h4 ▸ Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R) hY
  exact ⟨hZ, F, hF, fun ℓ h => (hℓ ℓ h).2⟩

/-- **AC-2a-P-C.** With A8-B′-J: on an open interval of separable fibres free of zeros of `den`, through each root
of `f(t₀, ·)`, a continued branch carrying milestone 4's answer. -/
theorem interval_M4_sep {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℂ} (hc : (fibreC inp.C t₀).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c ∧
      let Z := exclAlg a Y J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y J Z ℓ →
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨Y, hY, hYt⟩ := branch_along inp hv J hJo hJc hsep ht₀ hc
  exact ⟨Y, hY, hYt, interval_M4_along a h4 J hJo hJc hdenJ hY⟩

end Risch.Analytic.AC2
