import Risch.GC.C6c7.Main
import Risch.GC.C6c.CompRun
import Risch.GC.C6c5.Real
import Risch.Run.RischSound
import Risch.Exp.Spec.LogLevelDriverSpec

/-!
# ADR 0065 C6c-7 (part 4): elementary integrals and the genus-0 zero-residue case (signed text, draft v1)

Statements and docstrings verbatim from the signed draft v1 (`~/scratch/adr65/c6c/d7/Draft.lean`): S7
`AlgResult2.elementary_of_holds`, S8 `integral_of_genus0_resZero` (unpinned, under `CG5C`).

The draft's S9 `integral_of_genus0` (the genus-0 corollary in full, under CG-5 and the residue theorem) is
**deferred** and not built here: it needs the residue calculus for class C (debt `2026-12-17-residue-calculus-c`),
C6-9 (debt 51) and C6-RT (debt `2026-12-17-curve-residue-thm`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Risch.GC.C6c7

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch

/-- **C6c-7-S7.** An `integral` answer that holds is an elementary integral (new constants allowed): `v′` plus
constant multiples of logarithmic derivatives (`hasElemAny_deriv`, `hasElemAny_sub_listSum`,
`hasElemAny_sub_finset`). -/
theorem AlgResult2.elementary_of_holds {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : (AlgResult2.integral a : AlgResult2 inp).Holds R) : HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  obtain ⟨-, -, -, hg⟩ := h
  -- one log term `c(ρ)·u′/u` can be subtracted
  have hterm : ∀ (ρ : Ck) (cu : PQ × AElt) (X : L),
      HasElementaryIntegralAnyConstants L
          (X - algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2) ↔
        HasElementaryIntegralAnyConstants L X := by
    intro ρ cu X
    rw [mul_div_assoc]
    exact Risch.Run.hasElemAny_sub_logDeriv' X _ _ (R.const _)
  have hblock : ∀ b : PQ × List (PQ × AElt), ∀ X : L,
      HasElementaryIntegralAnyConstants L (X - blockVal R b) ↔ HasElementaryIntegralAnyConstants L X := by
    intro b X
    unfold blockVal
    rw [← Finset.sum_map_toList]
    refine Risch.Run.hasElemAny_sub_listSum X _ _ fun ρ _ Y => ?_
    exact Risch.Run.hasElemAny_sub_listSum Y _ _ fun cu _ Z => hterm ρ cu Z
  rw [hg, ← Risch.Run.hasElemAny_sub_listSum _ a.blocks (blockVal R) (fun b _ X => hblock b X), add_sub_cancel_right]
  exact Risch.Exp.hasElemAny_deriv _

/-- **C6c-7-S8 (unpinned, §28.12, §28.16).** The genus-0 corollary's zero-residue case, through `integrateMC`: under
`SC`, at genus `0`, with CG-5 on the curve (`CG5C`, debt 51), an input whose Hermite remainder is residue-free on the
run's certificate gets `integral`. The genus-0 run `integrateMC0` answers `integral` there
(`integral_of_genus0_MC0_resZero`), so in the realization `exists_algReal_C` the integrand is elementary (S7). Whichever
stage answers `integrateMC` is sound there, so none answers `notElementary`, and the last stage, `integrateMCcQ`, does
not refuse on `SC` (S-K2; route R's switch, ADR 0065 §28.48 step 3). -/
theorem integral_of_genus0_resZero (inp : AlgInput) (hS : SC inp) (hg : genusMC inp = 0)
    (h5 : CG5C inp.C hS.1.2.1)
    (hz : ∀ B mc Bi mci δ, R2.absIrrDecide inp.C = .accept B mc Bi mci δ →
      C4.resZeroC inp.C B mc (remC inp B mc) = true) :
    ∃ a, integrateMC inp = .integral a := by
  obtain ⟨a0, h0⟩ := integral_of_genus0_MC0_resZero inp hS hg h5 hz
  obtain ⟨L, i1, i2, i3, i4, ⟨R⟩⟩ := Risch.GC.C6c.D5.exists_algReal_C hS
  have hel : HasElementaryIntegralAnyConstants L R.gVal := by
    have h' := integrateMC0_sound inp (AlgebraicClosure ℚ) L R
    rw [h0] at h'
    exact AlgResult2.elementary_of_holds R a0 h'
  unfold integrateMC
  rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w
  · exact ⟨a, rfl⟩
  · exfalso
    have h3 := Risch.AlgC.M3.completeOn_M3.sound inp (AlgebraicClosure ℚ) L R
    rw [e3] at h3
    exact h3 hel
  · rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w'
    · exact ⟨a, rfl⟩
    · exfalso
      have h4 := Risch.AlgC.M4.P8.completeOn_M4.sound inp (AlgebraicClosure ℚ) L R
      rw [e4] at h4
      exact h4 hel
    · rcases e : Risch.AlgCK.integrateMCcQ inp with a | _ | w
      · exact ⟨a, rfl⟩
      · exfalso
        have hq := Risch.AlgCK.completeOn_MCcQ.sound inp (AlgebraicClosure ℚ) L R
        rw [e] at hq
        exact hq hel
      · exact absurd e (Risch.AlgCK.completeOn_MCcQ.total inp hS.1 hS w)

end Risch.GC.C6c7
