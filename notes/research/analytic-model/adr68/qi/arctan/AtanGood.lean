import Risch.Analytic.QI.Adm
/-! Scratch (ADR 0076 arctan, step 3): the arctan node meets `KHypsκ`'s log conditions with `acDom s` when its
argument has `val0 = some 0`. The generalized log condition `LogGood` is what `khyps_of_good` needs. -/
set_option autoImplicit false
open Risch Risch.M2I Risch.Printed Risch.Analytic Risch.Analytic.QI Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b Topology Filter
namespace ScratchAtan
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The proposed QI-D2 helper. -/
def atanQ (ι : K) (b : ExprK K) : ExprK K :=
  .mul (.cst (ι / 2)) (.add (.log (.add (.cst 1) (.neg (.mul (.cst ι) b)))) (.neg (.log (.add (.cst 1) (.mul (.cst ι) b)))))

/-- What `KHypsκ` asks of a log subterm, for the principal branch and `acDom s` (the generalization of `GoodSub`'s
log case, which asked for a positive real argument). -/
def LogGood (κ : K →+* ℂ) (s : ℝ) (a : ExprK K) : Prop :=
  AnalyticAt ℂ (cvalP κ a) s ∧ cvalP κ a s ∈ Complex.slitPlane ∧
    ∀ h : AnalyticAt ℂ (fun z => Complex.log (cvalP κ a z)) s,
      mk (s : ℂ) (fun z => Complex.log (cvalP κ a z)) h.meromorphicAt ∈ Cset s

/-- The key step: `log(1 + c·A)` for `c = ±i` and `A` real-analytic on `ℝ` with `A 0 = 0`. -/
theorem logGood_one_add (κ : K →+* ℂ) (s : ℝ) (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) (b : ExprK K)
    (A : ℝ → ℝ) (hA : ∀ t, AnalyticAt ℝ A t) (hA0 : A 0 = 0) (hb : AnalyticAt ℂ (cvalP κ b) s)
    (eb : ∀ᶠ t : ℝ in 𝓝 s, cvalP κ b t = A t) (e : ExprK K) (he : ∀ z, cvalP κ e z = 1 + c * cvalP κ b z) :
    LogGood κ s e := by
  have hre : ∀ y : ℝ, 0 < (1 + c * (y : ℂ)).re := by
    intro y; rcases hc with rfl | rfl <;> simp
  have hsl : ∀ y : ℝ, (1 + c * (y : ℂ)) ∈ Complex.slitPlane := fun y => Complex.mem_slitPlane_iff.2 (Or.inl (hre y))
  have hes : cvalP κ e s = 1 + c * (A s : ℂ) := by rw [he, eb.self_of_nhds]
  have hean : AnalyticAt ℂ (cvalP κ e) s := by
    have : cvalP κ e = fun z => 1 + c * cvalP κ b z := funext he
    rw [this]; exact analyticAt_const.add (analyticAt_const.mul hb)
  refine ⟨hean, by rw [hes]; exact hsl _, fun h => ?_⟩
  let u : ℝ → ℝ := fun t => Complex.imCLM (Complex.log (1 + c * Complex.ofRealCLM (A t)))
  have hu : ∀ t, AnalyticAt ℝ u t := by
    intro t
    have hin : AnalyticAt ℝ (fun t => 1 + c * Complex.ofRealCLM (A t)) t :=
      analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _ |>.comp (hA t)))
    have hlog : AnalyticAt ℝ Complex.log (1 + c * Complex.ofRealCLM (A t)) :=
      (analyticAt_clog (hsl (A t))).restrictScalars
    exact (Complex.imCLM.analyticAt _).comp (hlog.comp (f := fun t => 1 + c * Complex.ofRealCLM (A t)) hin)
  refine ⟨_, h, u, ⟨fun t _ => hu t, 0, ?_⟩, ?_, rfl⟩
  · simp [u, hA0]
  · filter_upwards [eb] with t ht
    simp [u, he, ht]

end ScratchAtan
