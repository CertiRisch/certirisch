import Risch.Analytic.QI.Run
import Risch.Analytic.QI.RealOn

/-!
# ADR 0076 Q2: the route's statements at `ℚ(i)` (QI-RE; QI-I, QI-NEg, QI-NE, QI-NV, QI-R to follow)

Statements are the signed texts of the frozen draft v2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Risch.Analytic.QI

open Filter Topology
open scoped Differential
open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig
open Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b Risch.S2b.E1b

/-! ## The shape of an answer that ran -/

section ShapeQ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

theorem runOn_ran' {P : RunParamsE K} {k₁ k' : ExprK K} {rc : RepCertK} {o : RepOutK K}
    {h : repOfK k' rc = .ok o} {r : RischResultK o.T o.top} (hr : runOn P k₁ = .ran k' rc o h r) : k' = k₁ := by
  unfold runOn at hr
  split at hr
  · cases hr
  · cases hr
  · split at hr
    · cases hr
    · cases hr; rfl

/-- An answer that ran was run on the lowered input `k`, or on `rebase (pr k) k` with the witness checked. -/
theorem runQ_ran {P : RunParamsE K} {ι : K} {pr : ExprK K → RebaseW K} {e : DExpr} {k' : ExprK K}
    {rc : RepCertK} {o : RepOutK K} {h : repOfK k' rc = .ok o} {r : RischResultK o.T o.top}
    (hr : runQ P ι pr e = .ran k' rc o h r) :
    ∃ k, lowerQ ι e = some k ∧ (k' = k ∨ (k' = rebase (pr k) k ∧ coordsIn (pr k) k = true ∧
      ∃ rc' o', repOfK (chkQ (pr k)) rc' = .ok o' ∧ idsZero (pr k) (chkQ (pr k)) o' = true)) := by
  unfold runQ at hr
  split at hr
  · split at hr
    · cases hr
    · rename_i k hl
      refine ⟨k, hl, ?_⟩
      dsimp only at hr
      split at hr
      · exact .inl (runOn_ran' hr)
      · rename_i hw
        have hco : coordsIn (pr k) k = true := by simp at hw; exact hw.2
        split at hr
        · rename_i rc' hb
          split at hr
          · rename_i o' ho
            split at hr
            · rename_i hz
              exact .inr ⟨runOn_ran' hr, hco, rc', o', ho, hz⟩
            · exact .inl (runOn_ran' hr)
          · exact .inl (runOn_ran' hr)
        · exact .inl (runOn_ran' hr)
  · cases hr

/-- Under `KHypsκ` for the lowered input, the expression the run built meets `KHypsκ` for some branches, with the
same germ (`rebase_germ` when the witness was used). -/
theorem runQ_khyps {P : RunParamsE K} {ι : K} {pr : ExprK K → RebaseW K} {e : DExpr} {k k' : ExprK K}
    {rc : RepCertK} {o : RepOutK K} {h : repOfK k' rc = .ok o} {r : RischResultK o.T o.top}
    (hr : runQ P ι pr e = .ran k' rc o h r) (hk : lowerQ ι e = some k)
    (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (hkh : KHypsκ κ k z₀ L D) :
    ∃ L', KHypsκ κ k' z₀ L' D ∧ ∀ᶠ z in 𝓝 z₀, cvalκ κ L' k' z = cvalκ κ L k z := by
  obtain ⟨k₀, hl, hk'⟩ := runQ_ran hr
  rw [hk] at hl; cases hl
  rcases hk' with rfl | ⟨rfl, hco, rc', o', ho, hz⟩
  · exact ⟨L, hkh, .of_forall fun _ => rfl⟩
  · exact rebase_germ _ _ hco rc' o' ho hz κ z₀ L D hkh

end ShapeQ

/-- **QI-I.** An `integral` answer: for either embedding `κ` (a parameter; the tool uses `ιI ↦ I`) and any branches
and domain meeting `KHypsκ` for the lowered input, the certificate's antiderivative germ (constants read by `κ`)
differentiates to the input's germ, for every choice of the certificate's branches (AC-3b's `CertGerm`). -/
theorem runQ_integral_germ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true)
    (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (z₀ : ℂ) (L : ExprK KI → ℂ → ℂ) (D : ExpDomain z₀)
    (hkh : KHypsκ κ k z₀ L D) :
    ∃ hF : AnalyticAt ℂ (cvalκ κ L k) z₀, CertGerm z₀ κ o.T o.top c (mk z₀ (cvalκ κ L k) hF.meromorphicAt) := by
  obtain ⟨L', hk2, heq⟩ := runQ_khyps hr hk κ z₀ L D hkh
  obtain ⟨hdef', hF', hev'⟩ := kbridgeκ κ z₀ L' D k' hk2
  obtain ⟨-, hF, -⟩ := kbridgeκ κ z₀ L D k hkh
  obtain ⟨-, -, hsound⟩ := repOfK_sound (L := M z₀) k' rc o h
  obtain ⟨φ, ⟨hD, -, hcst, -⟩, htop⟩ :=
    hsound ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) (X_deriv z₀) hdef'
  refine ⟨hF, certGerm_of z₀ κ o.top c hc _ φ ⟨hD, fun c₀ => by rw [hcst]; rfl, ?_⟩⟩
  rw [htop, hev']
  exact (mk_eq_mk _ _ _).2 (by filter_upwards [nhdsWithin_le_nhds heq] with z hz; exact hz)

/-- **QI-NEg.** A `notElementary` answer: at any `z₀`, for either embedding and any branches and domain meeting
`KHypsκ` for the lowered input, no elementary germ has the input's germ as derivative. -/
theorem runQ_notElementary_germ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary)
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (z₀ : ℂ) (L : ExprK KI → ℂ → ℂ) (D : ExpDomain z₀)
    (hkh : KHypsκ κ k z₀ L D) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧
      g′ = k.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) := by
  classical
  obtain ⟨L', hk2, heq⟩ := runQ_khyps hr hk κ z₀ L D hkh
  obtain ⟨hdef', hF', hev'⟩ := kbridgeκ κ z₀ L' D k' hk2
  obtain ⟨-, hF, hev⟩ := kbridgeκ κ z₀ L D k hkh
  set σ : KI →+* M z₀ := (algebraMap ℂ (M z₀)).comp κ with hσdef
  have heval : k.eval σ D.toExpLog (X z₀) = k'.eval σ D.toExpLog (X z₀) := by
    rw [hev, hev']
    exact (mk_eq_mk _ _ _).2 (by filter_upwards [nhdsWithin_le_nhds heq] with z hz; exact hz.symm)
  have hrun : rischK₀E PE checkTowerS o.T o.top = .notElementary := by
    rcases runQ_cases PE ιI pr e with h0 | ⟨k₁, h1⟩
    · rw [h0] at hr; cases hr
    · rw [h1] at hr; exact (runOn_ran hr).symm
  have hσc : ∀ c, (σ c)′ = 0 := fun c => const_deriv z₀ _
  have hFs := valFieldG_stable (C := ℂ) (const_deriv z₀) σ hσc D.toExpLog (X z₀) (X_deriv z₀) k' hdef'
  obtain ⟨hcF, hCF, -, hXF, hgenF, hdefF, hevF⟩ :=
    valFieldG_model (C := ℂ) (const_deriv z₀) (constants_range z₀) σ hσc D.toExpLog (X z₀)
      (X_deriv z₀) k' hdef'
  letI := restrictDifferential (valFieldG ℂ σ D.toExpLog (X z₀) k') hFs
  have hσeq : σ.codRestrict (valFieldG ℂ σ D.toExpLog (X z₀) k')
      (σ_memG (constants_range z₀) _ hσc _) =
      (algebraMap ℂ (valFieldG ℂ σ D.toExpLog (X z₀) k')).comp κ :=
    RingHom.ext fun c => Subtype.ext rfl
  rw [hσeq] at hgenF hdefF hevF
  obtain ⟨-, hcov, hrep⟩ := repOfK_sound (L := valFieldG ℂ σ D.toExpLog (X z₀) k') k' rc o h
  obtain ⟨φ, hφ, htop⟩ := hrep _ _ _ hXF hdefF
  let ρ : RealizationK o.T ℂ (valFieldG ℂ σ D.toExpLog (X z₀) k') :=
    { ρ := φ, κ := κ, cst := hφ.2.2.1, deriv := hφ.1, const := hcF, constants := hCF,
      gen := Risch.PF.adjoin_range_of_isRepS _ k' o hcov _ _ φ hφ hgenF }
  have hs := rischK₀E_sound PE checkTowerS (RunParamsE.dyn_sound _) o.T o.top ρ
  rw [hrun] at hs
  rintro ⟨g, hg, hg'⟩
  refine not_elemOver_of_formal _ hFs (ρ.ρ o.top) hs ⟨g, ?_, ?_⟩
  · exact elemOver_mono (ratZ_le_of_deriv_one _ (mem_valFieldG_X _ _ (X z₀) k') (X_deriv z₀)) hg
  · show g′ = ((φ o.top : _) : M z₀)
    rw [hg', heval, htop, hevF]

/-- **QI-RE (the real reading).** An `integral` answer: on any open `J` where the input is defined, with any family
of realizations and representatives meeting `RealReadOn` (continuous arguments for every log term: never the
principal `Arg`), the real form is an antiderivative of the real integrand at every point of `J`. -/
theorem runQ_real_on (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true)
    (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (J : Set ℝ) (hJ : IsOpen J)
    (hdef : ∀ s ∈ J, e.DefinedAt (fun _ => 0) s)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK KI o.n →+* M (s : ℂ))) (V : ℝ → ℂ) (U : LvlK KI o.n → ℝ → ℂ)
    (θU : LvlK KI o.n → ℝ → ℝ) (S : RootSumC KI (LvlK KI o.n) → ℂ → ℝ → ℂ)
    (θS : RootSumC KI (LvlK KI o.n) → ℂ → ℝ → ℝ)
    (hR : RealReadOn κ o.top c J (fun t => e.val (fun _ => 0) t) φ V U θU S θS) :
    ∀ t ∈ J, HasDerivAt (realFormK κ c V U θU S θS) (e.val (fun _ => 0) t) t :=
  realFormK_hasDerivAt κ o.top c hc J hJ (fun t => e.val (fun _ => 0) t) φ V U θU S θS hR

/-! ## QI-R -/

section Refused

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- `runOn`'s refusals: the builder's report, checked by `checkReportK`, or `buildFailed`. -/
theorem runOn_refused {P : RunParamsE K} {k₁ : ExprK K} {why : QRefuse K} (hr : runOn P k₁ = .refused why) :
    (∃ (w : ReportCertK K) (out : ReportOutK K), buildK k₁ = .report w ∧ why = .report w.rep ∧
      checkReportK k₁ w = .ok out) ∨ why = .buildFailed := by
  unfold runOn at hr
  split at hr
  · rename_i rw hb
    simp only [QResult.refused.injEq] at hr
    obtain ⟨out, ho⟩ := buildK_report_ok k₁ rw hb
    exact .inl ⟨rw, out, hb, hr.symm, ho⟩
  · simp only [QResult.refused.injEq] at hr; exact .inr hr.symm
  · split at hr
    · simp only [QResult.refused.injEq] at hr; exact .inr hr.symm
    · cases hr

end Refused

/-- **QI-R.** Every refusal is typed: outside the fragment exactly when `InQI` fails; otherwise the builder's own
report on the expression the run built (`k` lowered from `e`, or `rebase (pr k) k`: a function of `e` and of the
checked witness, rule 9c), checked by ADR 0018's `checkReportK` (its meaning is `ReportOutK.Holds`). -/
theorem runQ_refused (pr : ExprK KI → RebaseW KI) (e : DExpr) (why : QRefuse KI)
    (hr : runQ PE ιI pr e = .refused why) :
    (why = .notInFragment ∧ InQI e = false) ∨
      ∃ k : ExprK KI, lowerQ ιI e = some k ∧ ∃ k' : ExprK KI, (k' = k ∨ k' = rebase (pr k) k) ∧
        ∃ (w : ReportCertK KI) (out : ReportOutK KI), buildK k' = .report w ∧ why = .report w.rep ∧
          checkReportK k' w = .ok out := by
  have key : ∀ k₁, runOn PE k₁ = .refused why →
      ∃ (w : ReportCertK KI) (out : ReportOutK KI), buildK k₁ = .report w ∧ why = .report w.rep ∧
        checkReportK k₁ w = .ok out := by
    intro k₁ h1
    rcases runOn_refused h1 with h | h
    · exact h
    · subst h; exact absurd h1 (runOn_ne_buildFailed PE k₁)
  unfold runQ at hr
  split at hr
  · rename_i hq
    split at hr
    · rename_i hl
      have := lowerQ_isSome ιI e hq
      rw [hl] at this; cases this
    · rename_i k hl
      right
      refine ⟨k, hl, ?_⟩
      dsimp only at hr
      split at hr
      · exact ⟨k, .inl rfl, key k hr⟩
      · split at hr
        · split at hr
          · split at hr
            · exact ⟨_, .inr rfl, key _ hr⟩
            · exact ⟨k, .inl rfl, key k hr⟩
          · exact ⟨k, .inl rfl, key k hr⟩
        · exact ⟨k, .inl rfl, key k hr⟩
  · rename_i hq
    simp only [QResult.refused.injEq] at hr
    exact .inl ⟨hr.symm, by simpa using hq⟩

end Risch.Analytic.QI
