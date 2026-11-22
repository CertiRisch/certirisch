import Risch.AlgC.M1.P3
import Risch.NLM.PsiX
import Risch.NLM.Reduced
import Risch.Hyp.Split

/-!
# ADR 0054 stage P4 (M1⁰): the `y⁰` split

M1-D19 (`upper`, `g0Val`) and M1-S21 (`elementary_iff_upper`), verbatim from ADR 0054 Appendix A
(v3). The rational part `g₀ = num₀/den` is `psiX` of an element of `Ck(x)`, so it has a Liouville
form (`hasLF_psiX`); closure under `Ck`-combinations (`hasElementaryIntegralAnyConstants_lincomb`)
gives the split.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5 Polynomial
open scoped Differential

/-- **M1-D19. The `y⁰` split** (review M-2; Trager p. 74's `T₀`): `g₀ = num₀/den` goes to the
rational integrator; `upper inp` keeps `Σ_{i ≥ 1} numᵢ yⁱ / den`. -/
def upper (inp : AlgInput) : AlgInput := { inp with num := 0 :: inp.num.drop 1 }

/-- The `y⁰` part's value in a realization. -/
noncomputable def g0Val {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : L :=
  R.vx (inp.num.getD 0 0) / R.vx inp.den

/-- The rational part has an elementary integral (`psiX`, `hasLF_psiX`). -/
lemma hasElemAny_g0 {inp : AlgInput} (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    HasElementaryIntegralAnyConstants L (g0Val R) := by
  set φ := algebraMap ℚ Ck
  have hcomp : (algebraMap Ck L).comp φ = algebraMap ℚ L := RingHom.ext_rat _ _
  have hv : ∀ p : PQ, Risch.NLM.Core.psiX R.const R.x_deriv
      (algebraMap Ck[X] (RatFunc Ck) ((CPolynomial.toPoly p).map φ)) = R.vx p := by
    intro p
    rw [Risch.NLM.Core.psiX_algebraMap, Polynomial.aeval_def, Polynomial.eval₂_map, AlgReal.vx, hcomp]
  have hg : g0Val R = Risch.NLM.Core.psiX R.const R.x_deriv
      (algebraMap Ck[X] (RatFunc Ck) ((CPolynomial.toPoly (inp.num.getD 0 0)).map φ) /
        algebraMap Ck[X] (RatFunc Ck) ((CPolynomial.toPoly inp.den).map φ)) := by
    rw [map_div₀, hv, hv]; rfl
  rw [hg]
  exact (Risch.Hyp.hasElementaryIntegral_of_hasLF (Risch.NLM.Core.hasLF_psiX R.const R.x_deriv _)).anyConstants

/-- **M1-S21 (the split; Trager p. 74).** The rational part always has an elementary integral, so
`g` has one iff its `y^{≥1}` part does. -/
theorem elementary_iff_upper {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔
      Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R) := by
  have hK := constantsAlgClosed_of R.const R.constants
  have h0 := hasElemAny_g0 Ck L R
  constructor
  · intro h
    have := Risch.NLM.hasElementaryIntegralAnyConstants_lincomb hK R.const (1 : Ck) (-1) h h0
    simpa [sub_eq_add_neg] using this
  · intro h
    have := Risch.NLM.hasElementaryIntegralAnyConstants_lincomb hK R.const (1 : Ck) 1 h h0
    simpa using this

end Risch.AlgC.M1
