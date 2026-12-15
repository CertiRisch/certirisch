import Risch.Analytic.BranchPlane
import Risch.Analytic.Coverage2
import Risch.AlgC.M4.P8.RbBranchP

/-!
# ADR 0068 stage AC-2a-P draft v1 (for sign-off): A8-G form (b) along plane-curve branches

AC-2a's statement with the superelliptic branch `branchFn` replaced by any branch continued along `J`
(ADR 0067 D-BA `BranchAlong`, A8-B′). No new definitions.

* **AC-2a-P-S** `algAnti_along`: an answer holding in every realization is, along `Y` with `BranchAlong inp.C J Y`,
  one antiderivative of `gFn inp Y` on all of `J`, differing from `algAntiFn a Y ℓ` (any continuous logarithms) by a
  locally constant function with jumps in `algJumpLattice a` across `exclAlg a Y J` (closed and discrete in `J`).
* **AC-2a-P-E** `algLogs_exist_along`: such continuous logarithms exist (non-vacuity).
* **AC-2a-P-M** `interval_M4_along`: milestone 4's `integral` answers (its whole scope, class P included).
* **AC-2a-P-C** `interval_M4_sep`: with A8-B′-J, on an open interval of separable fibres free of zeros of `den`,
  through each root of `f(t₀, ·)`.

Proofs `sorry` (plan in ADR 0068 §15). AC-2a-S's proof is refactored through a core lemma taking only "analytic at
every point of `J`" and "a branch at every point of `J`", which both `branchFn` and `BranchAlong` give; AC-2a-S's
statement is unchanged.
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
  sorry

/-- **AC-2a-P-E.** Continuous logarithms exist along every continued branch. -/
theorem algLogs_exist_along {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (a : AlgAntider2) {Y : ℂ → ℂ}
    (hY : BranchAlong inp.C J Y) :
    ∃ ℓ, ContLogAlg a Y J (exclAlg a Y J) ℓ := by
  sorry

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
  sorry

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

/-! ## Tests (draft) -/

namespace Risch.Analytic.AC2.TestsP

open CompPoly Risch.GC Risch.AlgC Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC2 Risch.AlgC.M2
open Polynomial hiding X
local notation "Xp" => Polynomial.X

/-! `y³ + xy + x³ − 1` (ADR 0062's `C5`; class P, not superelliptic: it has the cross term `xy`), with
`∫ y′`, `y′ = −F_x/F_y = (−6x(x³ + 1) + x²(27x³ − 25)·y − 9(x³ + 1)·y²)/E`, `E = 27x⁶ − 50x³ + 27` (ADR 0062's
sympy check, pinned there by `colP`'s `#guard`). The fibre discriminant is `−E` and `E > 0` on `ℝ`, so every real
fibre is separable and `den ≠ 0` on `ℝ`: `J = ℝ`. -/

/-- `y³ + xy + x³ − 1`. -/
def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩
def inpY5 : AlgInput := ⟨C5, [-6 * pXK * (pXK ^ 3 + 1), pXK ^ 2 * (27 * pXK ^ 3 - 25), -9 * (pXK ^ 3 + 1)],
  27 * pXK ^ 6 - 50 * pXK ^ 3 + 27⟩

#guard Risch.AlgC.M4.classPB inpY5.C
#guard match Risch.AlgC.M4.P8.integrateM4 inpY5 with | .integral a => a.blocks.isEmpty | _ => false

theorem toPoly_pXK : CPolynomial.toPoly (pXK : PQ) = Polynomial.X := CPolynomial.X_toPoly

theorem polyFn_eq (S : PQ) (z : ℂ) : polyFn S z = (CPolynomial.toPoly S).eval₂ (algebraMap ℚ ℂ) z := by
  rw [polyFn, eval_map]

theorem toPoly_hom (p q : PQ) : CPolynomial.toPoly (p * q) = CPolynomial.toPoly p * CPolynomial.toPoly q ∧
    CPolynomial.toPoly (p + q) = CPolynomial.toPoly p + CPolynomial.toPoly q ∧
    CPolynomial.toPoly (p - q) = CPolynomial.toPoly p - CPolynomial.toPoly q := by
  simp only [← CPolynomial.ringEquiv_apply, map_mul, map_add, map_sub, and_self]

theorem ringEquiv_pX : CPolynomial.ringEquiv (Risch.GC.pX : PQ) = Polynomial.X := by
  rw [CPolynomial.ringEquiv_apply]; exact CPolynomial.X_toPoly

theorem fibreC_C5 (z : ℂ) : fibreC C5 z = Xp ^ 3 + C z * Xp + C (z ^ 3 - 1) := by
  refine Polynomial.funext fun y => ?_
  rw [eval_fibreC]
  simp [C5, polyFn_eq, Finset.sum_range_succ, ← CPolynomial.ringEquiv_apply, map_sub, map_pow, ringEquiv_pX]
  ring

theorem E_pos (t : ℝ) : 0 < 27 * t ^ 6 - 50 * t ^ 3 + 27 := by nlinarith [sq_nonneg (t ^ 3 - 25 / 27)]

theorem C5_sep (t : ℝ) : (fibreC C5 t).Separable := by
  rw [fibreC_C5]
  have hE : ((27 * (t : ℂ) ^ 6 - 50 * (t : ℂ) ^ 3 + 27)) ≠ 0 := by exact_mod_cast (E_pos t).ne'
  refine ⟨C ((27 * (t : ℂ) ^ 6 - 50 * (t : ℂ) ^ 3 + 27)⁻¹) * (-18 * C (t : ℂ) * Xp + C (27 * (t : ℂ) ^ 3 - 27)),
    C ((27 * (t : ℂ) ^ 6 - 50 * (t : ℂ) ^ 3 + 27)⁻¹) *
      (6 * C (t : ℂ) * Xp ^ 2 - C (9 * (t : ℂ) ^ 3 - 9) * Xp + C (4 * (t : ℂ) ^ 2)), ?_⟩
  refine Polynomial.funext fun y => ?_
  simp [derivative_pow]
  have hE' : (27 - (t : ℂ) ^ 3 * 50 + (t : ℂ) ^ 6 * 27) ≠ 0 := by convert hE using 1; ring
  linear_combination mul_inv_cancel₀ hE'

theorem den_ne (t : ℝ) : polyFn inpY5.den t ≠ 0 := by
  simp [inpY5, polyFn_eq, ← CPolynomial.ringEquiv_apply, map_sub, map_pow, map_ofNat, ringEquiv_pX]
  have h := (E_pos t).ne'
  have h' : ((27 * t ^ 6 - 50 * t ^ 3 + 27 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  simpa using h'

theorem root0 : (fibreC inpY5.C ((0 : ℝ) : ℂ)).IsRoot 1 := by
  show (fibreC C5 ((0 : ℝ) : ℂ)).eval 1 = 0
  rw [fibreC_C5]; simp

/-- **Path (AC-2a-P-C) on a class-P curve that is not superelliptic, over all of `ℝ`,** through `y = 1` at `x = 0`.
The answer is a hypothesis pinned by the `#guard` above (`integral`, no log blocks; a stand-in, as AC-3's path
tests). -/
theorem path_M4_C5 (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) :
    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧
      ∃ F : ℝ → ℂ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t) t := by
  obtain ⟨Y, hY, hY0, -, F, hF, -⟩ := interval_M4_sep (inp := inpY5) rfl a h4 Set.univ isOpen_univ
    isPreconnected_univ (fun t _ => C5_sep t) (fun t _ => den_ne t) (Set.mem_univ 0) root0
  exact ⟨Y, hY, hY0, F, fun t => hF t (Set.mem_univ t)⟩

end Risch.Analytic.AC2.TestsP
