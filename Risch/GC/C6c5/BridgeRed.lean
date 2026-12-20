import Risch.GC.C6c3b.S10
import Risch.GC.C6c4.Defs

/-!
# ADR 0065 C6c-5, S8′ chain P1: the reductions of the mapped data are the reductions at `R′ ∘ ι`

Internal, unsigned (the S8 design check's P1, P1c, P1d, P1b). `comapF ι R′` reads `R′` on `K` through `ι`, so
reducing `x` at `R′ ∘ ι` is reducing `ι x` at `R′`, coefficientwise for every polynomial, list, curve, basis and
certificate (`(comapF ι R′).p` is `R′.p` by definition).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c5

open CompPoly Risch Risch.GC Polynomial
open Risch.GC.K (DegOnePrime)
open Risch.GC.C6c.Srch (comapF comapF_realizes)

variable {K K' : Type} [Field K] [DecidableEq K] [Field K'] [DecidableEq K']

section P1

variable (ι : K →+* K') (R : DegOnePrime K') [Fact R.p.Prime]

lemma redRatK_comapF (x : K) : Risch.GC.C6.redRatK (comapF ι R) x = Risch.GC.C6.redRatK R (ι x) := rfl

lemma redPK_comapF (a : Poly K) : Risch.GC.C6.redPK (comapF ι R) a = Risch.GC.C6.redPK R (CM.pm ι a) := by
  have e : (List.range ((CM.pm ι a).natDegree + 1)).map (CM.pm ι a).coeff =
      ((List.range (a.natDegree + 1)).map a.coeff).map ι := by
    rw [CM.natDegree_pm, List.map_map]
    exact List.map_congr_left fun i _ => CM.coeff_pm ι a i
  unfold Risch.GC.C6.redPK
  simp only [e, List.mapM_map]
  rfl

lemma redLK_comapF (l : List (Poly K)) : Risch.GC.C6.redLK (comapF ι R) l = Risch.GC.C6.redLK R (CM.LM ι l) := by
  unfold Risch.GC.C6.redLK
  rw [CM.LM, List.mapM_map]
  exact congrArg (fun f => List.mapM f l) (funext fun a => redPK_comapF ι R a)

lemma redMK_comapF (m : List (List (Poly K))) :
    Risch.GC.C6.redMK (comapF ι R) m = Risch.GC.C6.redMK R (CM.MM ι m) := by
  unfold Risch.GC.C6.redMK
  rw [CM.MM, List.mapM_map]
  exact congrArg (fun f => List.mapM f m) (funext fun a => redLK_comapF ι R a)

lemma redM3K_comapF (m : List (List (List (Poly K)))) :
    Risch.GC.C6.redM3K (comapF ι R) m = Risch.GC.C6.redM3K R (m.map (CM.MM ι)) := by
  unfold Risch.GC.C6.redM3K
  rw [List.mapM_map]
  exact congrArg (fun f => List.mapM f m) (funext fun a => redMK_comapF ι R a)

lemma redM3K_list_comapF (l : List (List (List (List (Poly K))))) :
    l.mapM (Risch.GC.C6.redM3K (comapF ι R)) = (l.map (·.map (CM.MM ι))).mapM (Risch.GC.C6.redM3K R) := by
  rw [List.mapM_map]
  exact congrArg (fun f => List.mapM f l) (funext fun a => redM3K_comapF ι R a)

/-- **P1** (curve). -/
theorem redCK_comapF (C : Curve K) :
    Risch.GC.C6.redCK (comapF ι R) C = Risch.GC.C6.redCK R (CM.mapC ι C) := by
  simp only [Risch.GC.C6.redCK, CM.mapC, redLK_comapF]
  rfl

/-- **P1** (basis). -/
theorem redBK_comapF (B : OrderBasis K) :
    Risch.GC.C6.redBK (comapF ι R) B = Risch.GC.C6.redBK R (CM.mapB ι B) := by
  simp only [Risch.GC.C6.redBK, CM.mapB, redLK_comapF, redMK_comapF, CM.MM]
  rfl

/-- **P1** (certificate). -/
theorem redMCK_comapF (mc : MaxCert K) :
    Risch.GC.C6.redMCK (comapF ι R) mc = Risch.GC.C6.redMCK R (CM.mapMC ι mc) := by
  simp only [Risch.GC.C6.redMCK, CM.mapMC, redLK_comapF, redMK_comapF, redM3K_comapF, redPK_comapF,
    redM3K_list_comapF]
  rfl

/-- **P1c**: the two good-reduction checks are one check. -/
theorem goodRedCK_comapF (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) :
    Risch.GC.C6.goodRedCK (comapF ι R) C B mc Bi mci δ =
      Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ := by
  simp only [Risch.GC.C6.goodRedCK, redCK_comapF, redBK_comapF, redMCK_comapF]
  rcases Risch.GC.C6.redCK R (CM.mapC ι C) with _ | C' <;> rcases Risch.GC.C6.redBK R (CM.mapB ι B) with _ | B' <;>
    rcases Risch.GC.C6.redMCK R (CM.mapMC ι mc) with _ | mc' <;> rcases Risch.GC.C6.redBK R (CM.mapB ι Bi) with _ | Bi' <;>
    rcases Risch.GC.C6.redMCK R (CM.mapMC ι mci) with _ | mci' <;> rfl

/-- **P1d** (v1's S7, internal): both reduced curves over `𝔽̄_p` are `mapC C₀`. -/
theorem redCurveK_comapF [CharZero K] (C : Curve K) :
    Risch.GC.C5c.OverK.redCurveK (comapF ι R) C = Risch.GC.C5c.OverK.redCurveK R (CM.mapC ι C) := by
  unfold Risch.GC.C5c.OverK.redCurveK
  rw [redCK_comapF]
  cases Risch.GC.C6.redCK R (CM.mapC ι C) <;> rfl

/-- **P1b**: a polynomial over `K` mapped by `ι` reduces at `R′` as it reduces at `R′ ∘ ι`. -/
theorem redK_map [CharZero K] (f : K[X]) :
    Risch.GC.C5c.OverK.redK R (f.map ι) = Risch.GC.C5c.OverK.redK (comapF ι R) f := by
  simp only [Risch.GC.C5c.OverK.redK, Risch.GC.C5c.OverK.resKbar,
    Polynomial.natDegree_map_eq_of_injective ι.injective, Polynomial.coeff_map]
  rfl

/-- **P1b** (integrality). -/
theorem IntP_map [CharZero K] [CharZero K'] {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ) {f : K[X]}
    (hf : Risch.GC.C5c.OverK.IntP (comapF_realizes ι R σ hR) f) : Risch.GC.C5c.OverK.IntP hR (f.map ι) :=
  fun k => by rw [Polynomial.coeff_map]; exact hf k

end P1

end Risch.GC.C6c5
