import Risch.TB.NL.ChainLog
import Risch.TB.Guard

/-!
# ADR 0063 step 3: a non-vacuity instance of the widened class

`log(log x)` is outside `sfIn` and in ADR 0055's transcendental class `InTransClass` (at `r = 3`,
real parameters): it is defined in `cS 3` (`x` and `log x` are positive near `3`, so both have a
logarithm in `cS 3`'s domain), and its chain is transcendental by `chainTrans_of_expFree`. Its run
half, `NoLedgerRun (cfFQ repCanon 0 2) logLog`, is checked by evaluation of `noLedgerB` with S2-S5b
(`noLedgerB_spec`), not by a kernel proof (`Test/Adr63NonVacuity.lean`): the kernel does not reduce
`FQ` arithmetic.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB Risch.M2I Risch.Analytic Risch.FF
open Risch.Build (ExpLog)
open scoped Differential
open Filter Topology Complex

/-- `log(log x)` over `FQ 0`. -/
def logLog : ExprK (FQ 0) := .log (.log .x)

theorem logLog_subterms : logLog.subterms = [.x, .log .x, .log (.log .x)] := rfl

theorem sfIn_logLog : sfIn logLog = false := by decide

/-- A germ with an analytic real-on-the-axis logarithm near `r` lies in `cS r`'s `P`. -/
theorem mk_mem_Pc {r : ℝ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f r) (hg : AnalyticAt ℂ g r)
    (him : ∀ᶠ t : ℝ in 𝓝 r, (g t).im = 0) (hfg : ∀ᶠ z in 𝓝 (r : ℂ), cexp (g z) = f z) :
    mk (r : ℂ) f hf.meromorphicAt ∈ Pc r ∧
      Lgc r (mk (r : ℂ) f hf.meromorphicAt) = mk (r : ℂ) g hg.meromorphicAt := by
  have hC : mk (r : ℂ) g hg.meromorphicAt ∈ Cset r :=
    ⟨g, hg, fun _ => ((0 : ℚ) : ℝ), ImAdm.const 0, by simpa using him, rfl⟩
  have hE : Ec r (mk (r : ℂ) g hg.meromorphicAt) = mk (r : ℂ) f hf.meromorphicAt := by
    rw [Ec_mk hg hC, mk_eq_mk]
    exact (nhdsWithin_le_nhds hfg)
  exact ⟨hE ▸ mem_Pc hC, by rw [← hE]; exact Lgc_E hC⟩

theorem three_pos : (0 : ℝ) < 3 := by norm_num

theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-- `x` near `3` has the logarithm `log z`. -/
theorem X_mem_Pc3 :
    X ((3 : ℝ) : ℂ) ∈ Pc 3 ∧
      Lgc 3 (X ((3 : ℝ) : ℂ)) = mk ((3 : ℝ) : ℂ) Complex.log
        ((analyticAt_id.clog (by simpa using ofReal_mem_slitPlane.mpr three_pos)).meromorphicAt) := by
  have hg : AnalyticAt ℂ (fun z => Complex.log (id z)) ((3 : ℝ) : ℂ) :=
    analyticAt_id.clog (by simpa using ofReal_mem_slitPlane.mpr three_pos)
  have him : ∀ᶠ t : ℝ in 𝓝 (3 : ℝ), (Complex.log (id (t : ℂ))).im = 0 := by
    filter_upwards [lt_mem_nhds three_pos] with t ht
    rw [id, ← ofReal_log ht.le, ofReal_im]
  have hfg : ∀ᶠ z in 𝓝 ((3 : ℝ) : ℂ), cexp (Complex.log (id z)) = id z := by
    filter_upwards [isOpen_ne.mem_nhds (show ((3 : ℝ) : ℂ) ≠ 0 by exact_mod_cast three_pos.ne')]
      with z hz
    exact exp_log hz
  exact mk_mem_Pc analyticAt_id hg him hfg

/-- `log x` near `3` has the logarithm `log (log z)`. -/
theorem logX_mem_Pc3 :
    mk ((3 : ℝ) : ℂ) Complex.log
      ((analyticAt_id.clog (by simpa using ofReal_mem_slitPlane.mpr three_pos)).meromorphicAt) ∈ Pc 3 := by
  have hf : AnalyticAt ℂ (fun z => Complex.log (id z)) ((3 : ℝ) : ℂ) :=
    analyticAt_id.clog (by simpa using ofReal_mem_slitPlane.mpr three_pos)
  have hl3 : Complex.log (id ((3 : ℝ) : ℂ)) ∈ slitPlane := by
    rw [id, ← ofReal_log three_pos.le]; exact ofReal_mem_slitPlane.mpr log_three_pos
  have hg : AnalyticAt ℂ (fun z => Complex.log (Complex.log (id z))) ((3 : ℝ) : ℂ) := hf.clog hl3
  have him : ∀ᶠ t : ℝ in 𝓝 (3 : ℝ), (Complex.log (Complex.log (id (t : ℂ)))).im = 0 := by
    filter_upwards [lt_mem_nhds (show (1 : ℝ) < 3 by norm_num)] with t ht
    rw [id, ← ofReal_log (by linarith), ← ofReal_log (Real.log_pos ht).le, ofReal_im]
  have hfg : ∀ᶠ z in 𝓝 ((3 : ℝ) : ℂ), cexp (Complex.log (Complex.log (id z))) = Complex.log (id z) := by
    have hc : ContinuousAt (fun z => Complex.log (id z)) ((3 : ℝ) : ℂ) := hf.continuousAt
    have h0 : Complex.log (id ((3 : ℝ) : ℂ)) ≠ 0 := slitPlane_ne_zero hl3
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds h0)] with z hz
    exact exp_log hz
  exact (mk_mem_Pc hf hg him hfg).1

/-- **ADR 0063 step 3, non-vacuity.** `log(log x)` is in ADR 0055's transcendental class and
outside `sfIn`. -/
theorem logLog_inTransClass : InTransClass logLog ∧ sfIn logLog = false := by
  refine ⟨?_, sfIn_logLog⟩
  obtain ⟨κ, hκ⟩ := exists_realK 0
  have hX := X_mem_Pc3
  have hdef : logLog.Defined ((algebraMap ℂ (M ((3 : ℝ) : ℂ))).comp κ) (cS 3) (X ((3 : ℝ) : ℂ)) := by
    refine ⟨⟨trivial, hX.1⟩, ?_⟩
    show (cS 3).Lg (X ((3 : ℝ) : ℂ)) ∈ (cS 3).P
    show Lgc 3 (X ((3 : ℝ) : ℂ)) ∈ Pc 3
    rw [hX.2]; exact logX_mem_Pc3
  refine ⟨κ, 3, hκ, hdef, ?_⟩
  have hC : ∀ y : M ((3 : ℝ) : ℂ), y′ = 0 → y ∈ (algebraMap ℂ (M ((3 : ℝ) : ℂ))).range := by
    intro y hy
    obtain ⟨c, hc⟩ := constants _ y hy
    exact ⟨c, hc⟩
  refine chainTrans_of_expFree (C := ℂ) (X_deriv _) (const_deriv _) hC
    (fun c => const_deriv _ (κ c)) hdef ?_
  intro a ha
  rw [logLog_subterms] at ha
  simp at ha

end Risch.TB.NL
