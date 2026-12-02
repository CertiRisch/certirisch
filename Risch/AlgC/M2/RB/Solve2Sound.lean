import Risch.AlgC.M2.RB.RatPart
import Risch.AlgC.M1.RunM1Sound

/-!
# ADR 0058 part B, B5 (for M2-S1): `solveRest2`'s `integral` answers

`solveRest2_holds`: an `integral` from `solveRest2 inp J extra` is `extra` after blocks `l` that meet
A-D5′'s block conditions, with `g_J = (v)′ + Σ_{b ∈ l} blockVal b`. Where `ratCert J` answers it is
milestone 1's `solveRest_holds` (one block `(z, logs)`, `blockVal_pX`); otherwise `ratPart2`'s blocks
(M2-S15 `ratPart2_sound`) and M1's `upper_sol_deriv` for the `y^{≥1}` part.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.NumField
open scoped Differential

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- The block `(z, logs)` is the logs at `ρ = 0`. -/
lemma blockVal_pX {J : AlgInput} (R : AlgReal J Ck L) (logs : List (PQ × AElt)) :
    blockVal R (pX, logs) = (logs.map (logTerm R 0)).sum := by
  simp only [blockVal, rootsZ_pX, Finset.sum_singleton]
  rfl

/-- **`solveRest2`'s `integral` answers.** -/
theorem solveRest2_holds {inp J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (extra : List (PQ × List (PQ × AElt))) (a : AlgAntider2)
    (h : solveRest2 inp J extra = .integral a) (R : AlgReal J Ck L) :
    R.kx 0 a.v.den ≠ 0 ∧ ∃ l : List (PQ × List (PQ × AElt)), a.blocks = l ++ extra ∧
      (∀ b ∈ l, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      (∀ b ∈ l, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (l.map (blockVal R)).sum := by
  unfold solveRest2 at h
  split at h
  · -- milestone 1's `solveRest`
    rename_i rc hrc
    cases h1 : solveRest inp J [] with
    | integral a₁ =>
      rw [h1] at h
      simp only [toR2, addBlocks, AlgResult2.integral.injEq] at h
      subst h
      obtain ⟨hμ, hden, l₁, hl₁, hlogs, hval⟩ := solveRest_holds hS hd [] a₁ h1 R
      rw [List.append_nil] at hl₁
      refine ⟨hden, [(a₁.μ, a₁.logs)], rfl, ?_, ?_, ?_⟩
      · intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        rw [hμ, Risch.NumField.toPoly_pX]
        exact ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
      · intro b hb ρ hρ cu hcu
        rw [List.mem_singleton] at hb
        subst hb
        rw [hμ, rootsZ_pX, Finset.mem_singleton] at hρ
        subst hρ
        exact hlogs cu (hl₁ ▸ hcu)
      · show R.gVal = (R.eval 0 a₁.v)′ + _
        rw [List.map_singleton, List.sum_singleton, hμ, blockVal_pX, hl₁]
        exact hval
    | notElementary => rw [h1] at h; cases h
    | refused w => rw [h1] at h; cases h
  · split at h
    · rename_i cs hcs
      cases h
      obtain ⟨hmi, hrd, hbl, hg0⟩ := ratPart2_sound hS hd R
      have hup := upper_sol_deriv hS hd R cs hcs 0
      have hDd := vx_ne_zero hS R (antiDd_ne_zero hS hd)
      have hDr : R.vx (ratPart2 J).1.2 ≠ 0 := by
        have := hrd
        rwa [show (ratV2 J).den = aeltPoly (ratPart2 J).1.2 from rfl, kx_aeltPoly] at this
      have hlen : 1 ≤ (gcertOf J).B.num.length := by
        rw [gcertOf_B]; simp [powB]; have := (infData_facts hS).choose_spec.2.1; omega
      refine ⟨?_, (ratPart2 J).2, rfl, hmi, hbl, ?_⟩
      · show R.kx 0 (aeltPoly _) ≠ 0
        rw [kx_aeltPoly, ← vxHom_apply, map_mul]
        exact mul_ne_zero hDd hDr
      · rw [eval_addAnti R 0 hlen _ _ _ _ hDd hDr, map_add]
        have hA : R.eval 0 ⟨(List.range (gcertOf J).B.num.length).map fun k =>
            aeltPoly (antiNs (gcertOf J) cs k), aeltPoly (antiDd (gcertOf J))⟩ =
            R.eval 0 (antiderOf (gcertOf J) cs) := rfl
        have hV : R.eval 0 ⟨[aeltPoly (ratPart2 J).1.1], aeltPoly (ratPart2 J).1.2⟩ =
            R.eval 0 (ratV2 J) := rfl
        rw [hA, hV, hup]
        linear_combination hg0
    · cases h

end Risch.AlgC.M2
