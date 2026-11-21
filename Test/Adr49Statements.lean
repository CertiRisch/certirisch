import Risch.Analytic.Glue

/-!
# ADR 0049's signed-off statements (stage A6a), machine-checked against the repository

The statements of ADR 0049 (signed off by the lead 2026-11-21 as draft v2): A6-I `mk_inv'`; A6-G
`coherent_of_gens`; A6-G′ `run_gens`; A6-G″ `run_coherent`; A6-G‴ `rootArg_coherent`; A6-Z
`branch_eventually`, `branch_codiscrete`; A6-ZR `run_branches_codiscrete`; A6-NV
`run_branches_exist`; A6-O `conditions_eventually`; A6-NVR `integral_germ_real_nonvacuous`; A6-B0
`log_sub_log`; A6-B `antiGerm_sub_mem_periods`; A6-B′ `sub_antiGerm_const`; A6-C
`integrateC_hasDerivAt_all`. Each copy is the signed-off text (section variables written out),
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0042's check). **Body pins** for D-C (`CohF`, `Iff.rfl`) and D-Π
(`periods`, `rfl`), so a changed body fails to compile even when its type is unchanged. Negative
controls, and the check that the path tests' and controls' signed-off statements are in
`Test/Adr49.lean` and `Test/Kernel/Adr49*.lean`: `scripts/test_adr49_statements.py`. Docstrings
are not compared.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"





set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

noncomputable section

namespace Adr49Check

open Filter Topology
open Risch Risch.Build Risch.Analytic Risch.Analytic.A6 Risch.Interval Risch.M2I Risch.Trig
  Risch.Const
open scoped Differential

-- D-C: `CohF` (v2: the full neighbourhood, no separate `MeromorphicAt A r` conjunct)
example (I : Set ℝ) (p : ∀ s : ℝ, s ∈ I → M (s : ℂ)) :
    CohF I p ↔ ∀ r (_ : r ∈ I), ∃ A : ℂ → ℂ,
      ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A s, p s hs = mk (s : ℂ) A h :=
  Iff.rfl
-- D-Π: `periods`
example {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) :
    periods c =
      AddSubgroup.closure ({p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} ∪
        {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = 2 * Real.pi * Complex.I * α}) := rfl

-- A6-I: mk_inv'
theorem mk_inv' {z₀ : ℂ} {A : ℂ → ℂ} (h : MeromorphicAt A z₀) :
    (mk z₀ A h)⁻¹ = mk z₀ A⁻¹ h.inv :=
  _root_.Risch.Analytic.A6.mk_inv' h
example : type_of% @mk_inv' = type_of% @_root_.Risch.Analytic.A6.mk_inv' := rfl
#same_binders mk_inv' _root_.Risch.Analytic.A6.mk_inv'

-- A6-G: coherent_of_gens
theorem coherent_of_gens {n : ℕ} (I : Set ℝ) (φ : ∀ s : ℝ, s ∈ I → (Lvl n →+* M (s : ℂ))) (g : Fin (n + 1) → ℂ → ℂ)
    (hg : ∀ i s (hs : s ∈ I), ∃ h : AnalyticAt ℂ (g i) s,
      φ s hs (Lvl.gens n i) = mk (s : ℂ) (g i) h.meromorphicAt)
    (a : Lvl n) : CohF I fun s hs => φ s hs a :=
  _root_.Risch.Analytic.A6.coherent_of_gens I φ g hg a
example : type_of% @coherent_of_gens = type_of% @_root_.Risch.Analytic.A6.coherent_of_gens := rfl
#same_binders coherent_of_gens _root_.Risch.Analytic.A6.coherent_of_gens

-- A6-G′: run_gens
theorem run_gens (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) :
    ∃ g : Fin (o.n + 1) → ℂ → ℂ, ∀ i (r : ℝ), (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →
      ∀ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ →
        ∃ hA : AnalyticAt ℂ (g i) r, φ (Lvl.gens o.n i) = mk (r : ℂ) (g i) hA.meromorphicAt :=
  _root_.Risch.Analytic.A6.run_gens e rc o h
example : type_of% @run_gens = type_of% @_root_.Risch.Analytic.A6.run_gens := rfl
#same_binders run_gens _root_.Risch.Analytic.A6.run_gens

-- A6-G″: run_coherent
theorem run_coherent (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (I : Set ℝ) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (a : Lvl o.n) : CohF I fun s hs => φ s hs a :=
  _root_.Risch.Analytic.A6.run_coherent e rc o h I hcond φ hφ a
example : type_of% @run_coherent = type_of% @_root_.Risch.Analytic.A6.run_coherent := rfl
#same_binders run_coherent _root_.Risch.Analytic.A6.run_coherent

-- A6-G‴: rootArg_coherent
theorem rootArg_coherent {n : ℕ} (I : Set ℝ) (φ : ∀ s : ℝ, s ∈ I → (Lvl n →+* M (s : ℂ))) (hφ : ∀ a : Lvl n, CohF I fun s hs => φ s hs a) (rs : RootSumX n)
    (α : ℂ) : CohF I fun s hs => rootArg (s : ℂ) (φ s hs) rs α :=
  _root_.Risch.Analytic.A6.rootArg_coherent I φ hφ rs α
example : type_of% @rootArg_coherent = type_of% @_root_.Risch.Analytic.A6.rootArg_coherent := rfl
#same_binders rootArg_coherent _root_.Risch.Analytic.A6.rootArg_coherent

-- A6-Z: branch_eventually
theorem branch_eventually (I : Set ℝ) {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p)
    (hne : ∀ s (hs : s ∈ I), p s hs ≠ 0) {r : ℝ} (hr : r ∈ I) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ hs : s ∈ I, ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = p s hs :=
  _root_.Risch.Analytic.A6.branch_eventually I hI hp hne hr
example : type_of% @branch_eventually = type_of% @_root_.Risch.Analytic.A6.branch_eventually := rfl
#same_binders branch_eventually _root_.Risch.Analytic.A6.branch_eventually

-- A6-Z: branch_codiscrete
theorem branch_codiscrete (I : Set ℝ) {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p)
    (hne : ∀ s (hs : s ∈ I), p s hs ≠ 0) :
    {s : ℝ | ∀ hs : s ∈ I, ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = p s hs} ∈
      codiscreteWithin I :=
  _root_.Risch.Analytic.A6.branch_codiscrete I hI hp hne
example : type_of% @branch_codiscrete = type_of% @_root_.Risch.Analytic.A6.branch_codiscrete := rfl
#same_binders branch_codiscrete _root_.Risch.Analytic.A6.branch_codiscrete

-- A6-ZR: run_branches_codiscrete
theorem run_branches_codiscrete (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (I : Set ℝ) (hI : IsOpen I) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) :
    (∀ cu ∈ c.logs, {s : ℝ | ∀ hs : s ∈ I,
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2} ∈ codiscreteWithin I) ∧
    (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, {s : ℝ | ∀ hs : s ∈ I,
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α} ∈
          codiscreteWithin I) :=
  _root_.Risch.Analytic.A6.run_branches_codiscrete e rc o h c hc I hI hcond φ hφ
example : type_of% @run_branches_codiscrete = type_of% @_root_.Risch.Analytic.A6.run_branches_codiscrete := rfl
#same_binders run_branches_codiscrete _root_.Risch.Analytic.A6.run_branches_codiscrete

-- A6-NV: run_branches_exist
theorem run_branches_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (I : Set ℝ) (hI : IsOpen I) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    {r : ℝ} (hr : r ∈ I) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∃ hs : s ∈ I,
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ :=
  _root_.Risch.Analytic.A6.run_branches_exist e rc o h c hc I hI hcond φ hφ hr
example : type_of% @run_branches_exist = type_of% @_root_.Risch.Analytic.A6.run_branches_exist := rfl
#same_binders run_branches_exist _root_.Risch.Analytic.A6.run_branches_exist

-- A6-O: conditions_eventually
theorem conditions_eventually (e : Expr) {r : ℝ} (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    ∀ᶠ t : ℝ in 𝓝 r, ∀ cd ∈ e.conditions, cd.RealHoldsAt t :=
  _root_.Risch.Analytic.A6.conditions_eventually e hcond
example : type_of% @conditions_eventually = type_of% @_root_.Risch.Analytic.A6.conditions_eventually := rfl
#same_binders conditions_eventually _root_.Risch.Analytic.A6.conditions_eventually

-- A6-NVR: integral_germ_real_nonvacuous
theorem integral_germ_real_nonvacuous (e : Expr) (rc : RepCert) (o : RepOut)
    (h : repOf e rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) {r : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, (∀ cd ∈ e.conditions, cd.RealHoldsAt s) ∧
      ∃ φ : Lvl o.n →+* M (s : ℂ),
        IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) ∧
        ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
          LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧
          ∃ hF : AnalyticAt ℂ (cval (toK e)) s,
            (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK e)) hF.meromorphicAt ∧
            ∀ᶠ t : ℝ in 𝓝 s, cval (toK e) t = (realValAt t e : ℂ) :=
  _root_.Risch.Analytic.A6.integral_germ_real_nonvacuous e rc o h c hc hr hcond
example : type_of% @integral_germ_real_nonvacuous = type_of% @_root_.Risch.Analytic.A6.integral_germ_real_nonvacuous := rfl
#same_binders integral_germ_real_nonvacuous _root_.Risch.Analytic.A6.integral_germ_real_nonvacuous

-- A6-B0: log_sub_log
theorem log_sub_log (z₀ : ℂ) {a b : M z₀} (ha : a ∈ AnG z₀) (hb : b ∈ AnG z₀)
    (h : expAn z₀ a = expAn z₀ b) :
    ∃ k : ℤ, a - b = algebraMap ℂ (M z₀) (k * (2 * Real.pi * Complex.I)) :=
  _root_.Risch.Analytic.A6.log_sub_log z₀ ha hb h
example : type_of% @log_sub_log = type_of% @_root_.Risch.Analytic.A6.log_sub_log := rfl
#same_binders log_sub_log _root_.Risch.Analytic.A6.log_sub_log

-- A6-B: antiGerm_sub_mem_periods
theorem antiGerm_sub_mem_periods (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (φ : Lvl n →+* M z₀)
    (ℓ ℓ' : Lvl n → M z₀) (ρ ρ' : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hℓ' : LogBranches z₀ φ c ℓ')
    (hρ : RootBranches z₀ φ c ρ) (hρ' : RootBranches z₀ φ c ρ') :
    ∃ p ∈ periods c, antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' = algebraMap ℂ (M z₀) p :=
  _root_.Risch.Analytic.A6.antiGerm_sub_mem_periods z₀ c φ ℓ ℓ' ρ ρ' hℓ hℓ' hρ hρ'
example : type_of% @antiGerm_sub_mem_periods = type_of% @_root_.Risch.Analytic.A6.antiGerm_sub_mem_periods := rfl
#same_binders antiGerm_sub_mem_periods _root_.Risch.Analytic.A6.antiGerm_sub_mem_periods

-- A6-B′: sub_antiGerm_const
theorem sub_antiGerm_const (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (φ : Lvl n →+* M z₀)
    (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) (g : M z₀)
    (hg : g′ = (antiGerm z₀ φ c ℓ ρ)′) :
    ∃ C : ℂ, g = antiGerm z₀ φ c ℓ ρ + algebraMap ℂ (M z₀) C :=
  _root_.Risch.Analytic.A6.sub_antiGerm_const z₀ c φ ℓ ρ g hg
example : type_of% @sub_antiGerm_const = type_of% @_root_.Risch.Analytic.A6.sub_antiGerm_const := rfl
#same_binders sub_antiGerm_const _root_.Risch.Analytic.A6.sub_antiGerm_const

-- A6-C: integrateC_hasDerivAt_all
theorem integrateC_hasDerivAt_all (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam}
    {p : ℕ} {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) (r : ℝ)
    (hr : ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r) :
    HasDerivAt (fun t => realValAt t G) (realValAt r e) r :=
  _root_.Risch.Analytic.A6.integrateC_hasDerivAt_all e G x₀ hint r hr
example : type_of% @integrateC_hasDerivAt_all = type_of% @_root_.Risch.Analytic.A6.integrateC_hasDerivAt_all := rfl
#same_binders integrateC_hasDerivAt_all _root_.Risch.Analytic.A6.integrateC_hasDerivAt_all

end Adr49Check
