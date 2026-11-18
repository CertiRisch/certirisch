
/-! # ADR 0040 draft v2: NV-E, the kernel path test (compiled appended to `DraftA3.lean`;
at build, a new section of `Test/Kernel/ExitExamples.lean`, M-1) -/

namespace Risch.Analytic.KernelA3

open Risch.Analytic Risch.Build
open scoped Differential
open Filter Topology

/-- `exp(−x²)`. -/
def eG : Expr := .exp (.neg (.zpow .x 2))

def isNE {e : Expr} : ExprResult e → Bool
  | .ran _ _ _ .notElementary => true
  | _ => false

theorem exists_of_isNE {e : Expr} (h : isNE (integrateExpr e) = true) :
    ∃ c o h, integrateExpr e = .ran c o h .notElementary := by
  revert h
  generalize integrateExpr e = r
  rcases r with ⟨c, o, h, r⟩ | _ | _ <;> simp [isNE]
  cases r <;> simp_all

-- **Item 2 (L-5), `e = 0`:** `integrateExpr` does not answer `notElementary` on `0`.
#guard isNE (integrateExpr (.rat 0)) == false

/-- `integrateExpr` answers `notElementary` on `exp(−x²)` (kernel). -/
theorem gauss_isNE : isNE (integrateExpr eG) = true := by decide +kernel

/-- **NV-E.** At **every** real `r`, `t ↦ e^{−t²}` near `r` is the restriction of a function `F`
analytic at `r`, and no elementary germ at `r` is an antiderivative of `F`: A3-H on a run. -/
theorem gauss_real_not_elementary (r : ℝ) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r),
      (∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨c, o, h, hr⟩ := exists_of_isNE gauss_isNE
  refine integrateExpr_notElementary_real eG c o h hr r ?_
  intro c hc
  simp [eG, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
  subst hc
  trivial

end Risch.Analytic.KernelA3

#print axioms Risch.Analytic.KernelA3.gauss_isNE
#print axioms Risch.Analytic.KernelA3.gauss_real_not_elementary
