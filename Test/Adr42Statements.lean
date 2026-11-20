import Risch.Analytic.Antideriv

/-!
# ADR 0042's signed-off statements (stage A5a), machine-checked against the repository

The statements of ADR 0042 (signed off by the lead 2026-11-19 as draft v2): D-E′ `toK_eval`,
`toK_defined`; A5a-S `integral_germ_struct`; A5a-S′ `rep_exists`; A5a `integral_germ`; A5a-X
`branch_exists_iff`; A5a-NV `real_principal_hyps`; A5a-R `integral_germ_real`; v2's A5a-S″
`rep_exists_of_kbridge`, A5a-D `logArg_ne_zero`, `rootArg_ne_zero`, A5a-NV′ `negq_nonvacuous`,
`negq_integral_nonvacuous`. Each copy is the signed-off text, proved by the repository lemma of the
same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0041's
check). **Body pins** for D-E (`toK`, one per constructor), D-B0–D-B2 (`rootsC`, `rootArg`,
`LogBranches`, `RootBranches`), D-A (`antiGerm`), D-P (`Lprin`) and D-N (`negq`, `zI`, `negqDom`'s
group), each `Iff.rfl` or `rfl`, so a changed body fails to compile even when its type is
unchanged. Negative controls, and the check that the path tests' signed-off conclusions are in
`Test/Adr42.lean` and `Test/Kernel/Adr42Atan.lean`: `scripts/test_adr42_statements.py`. Docstrings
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

namespace Adr42Check

open Filter Topology
open Risch Risch.Build Risch.Analytic Risch.Interval Risch.M2I Risch.Trig
open scoped Differential

-- D-E: `toK`, one pin per constructor
example : toK .x = .x := rfl
example (q : ℚ) : toK (.rat q) = .cst (q : QI) := rfl
example (a b : Expr) : toK (.add a b) = .add (toK a) (toK b) := rfl
example (a b : Expr) : toK (.mul a b) = .mul (toK a) (toK b) := rfl
example (a : Expr) : toK (.neg a) = .neg (toK a) := rfl
example (a : Expr) : toK (.inv a) = .inv (toK a) := rfl
example (a : Expr) (k : ℤ) : toK (.zpow a k) = .zpow (toK a) k := rfl
example (a : Expr) : toK (.exp a) = .exp (toK a) := rfl
example (a : Expr) : toK (.log a) = .log (toK a) := rfl
-- D-B0: `rootsC`, `rootArg`
open Classical in
example {n : ℕ} (rs : RootSumX n) :
    rootsC rs = ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ)).roots.toFinset := rfl
example (z₀ : ℂ) {n : ℕ} (φ : Lvl n →+* M z₀) (rs : RootSumX n) (α : ℂ) :
    rootArg z₀ φ rs α =
      ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α) := rfl
-- D-B1, D-B2
example (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (φ : Lvl n →+* M z₀)
    (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀) :
    LogBranches z₀ φ c ℓ ↔ ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2 := Iff.rfl
example (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (φ : Lvl n →+* M z₀)
    (c : TowerIntegralCert T f) (ρ : RootSumX n → ℂ → M z₀) :
    RootBranches z₀ φ c ρ ↔
      ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArg z₀ φ rs α :=
  Iff.rfl
-- D-A
example (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (φ : Lvl n →+* M z₀)
    (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) :
    antiGerm z₀ φ c ℓ ρ = φ c.v + (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum := rfl
-- D-P
example (a : ExprK QI) (z : ℂ) : Lprin a z = Complex.log (cval a z) := rfl
-- D-N (v2): the instance's data
example : negq = .neg (.add (.mul .x .x) (.rat 1)) := rfl
example : zI = 2 * Complex.I := rfl
example : negqDom.A =
    AddSubgroup.closure {mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt} := rfl

-- D-E′: toK_eval
theorem toK_eval {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L) (e : Expr) :
    (toK e).eval σ S X = e.eval S X :=
  _root_.Risch.Analytic.toK_eval σ S X e
example : type_of% @toK_eval = type_of% @_root_.Risch.Analytic.toK_eval := rfl
#same_binders toK_eval _root_.Risch.Analytic.toK_eval

-- D-E′: toK_defined
theorem toK_defined {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L) (e : Expr) :
    (toK e).Defined σ S X ↔ e.Defined S X :=
  _root_.Risch.Analytic.toK_defined σ S X e
example : type_of% @toK_defined = type_of% @_root_.Risch.Analytic.toK_defined := rfl
#same_binders toK_defined _root_.Risch.Analytic.toK_defined

-- A5a-S: integral_germ_struct
theorem integral_germ_struct (e : Expr) (o : RepOut)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (z₀ : ℂ) (S : ExpLog (M z₀))
    (φ : Lvl o.n →+* M z₀) (hφ : IsRep e.subterms o.T o.vals S (X z₀) φ)
    (htop : φ o.top = e.eval S (X z₀)) (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    (antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀) :=
  _root_.Risch.Analytic.integral_germ_struct e o c hc z₀ S φ hφ htop ℓ ρ hℓ hρ
example : type_of% @integral_germ_struct = type_of% @_root_.Risch.Analytic.integral_germ_struct := rfl
#same_binders integral_germ_struct _root_.Risch.Analytic.integral_germ_struct

-- A5a-S′: rep_exists
theorem rep_exists (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) (z₀ : ℂ)
    (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ φ : Lvl o.n →+* M z₀, IsRep e.subterms o.T o.vals S (X z₀) φ ∧ φ o.top = e.eval S (X z₀) :=
  _root_.Risch.Analytic.rep_exists e rc o h z₀ S hdef
example : type_of% @rep_exists = type_of% @_root_.Risch.Analytic.rep_exists := rfl
#same_binders rep_exists _root_.Risch.Analytic.rep_exists

-- A5a: integral_germ
theorem integral_germ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A)
    (φ : Lvl o.n →+* M z₀) (hφ : IsRep e.subterms o.T o.vals D.toExpLog (X z₀) φ)
    (htop : φ o.top = e.eval D.toExpLog (X z₀)) (ℓ : Lvl o.n → M z₀)
    (ρ : RootSumX o.n → ℂ → M z₀) (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
      (antiGerm z₀ φ c ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt :=
  _root_.Risch.Analytic.integral_germ e rc o h c hc hr z₀ L D hL hnz hexp hlogA φ hφ htop ℓ ρ hℓ hρ
example : type_of% @integral_germ = type_of% @_root_.Risch.Analytic.integral_germ := rfl
#same_binders integral_germ _root_.Risch.Analytic.integral_germ

-- A5a-X: branch_exists_iff
theorem branch_exists_iff (z₀ : ℂ) (p : M z₀) :
    (∃ a ∈ AnG z₀, expAn z₀ a = p) ↔
      ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g z₀, g z₀ ≠ 0 ∧ p = mk z₀ g hg.meromorphicAt :=
  _root_.Risch.Analytic.branch_exists_iff z₀ p
example : type_of% @branch_exists_iff = type_of% @_root_.Risch.Analytic.branch_exists_iff := rfl
#same_binders branch_exists_iff _root_.Risch.Analytic.branch_exists_iff

-- A5a-NV: real_principal_hyps
theorem real_principal_hyps (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :
    (∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (Lprin a) r ∧ ∀ᶠ z in 𝓝 (r : ℂ), Complex.exp (Lprin a z) = cvalL Lprin a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL Lprin a r ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL Lprin a) r,
      mk (r : ℂ) (cvalL Lprin a) h.meromorphicAt ∈ (cSDom r).A) ∧
    (∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (Lprin a) r,
      mk (r : ℂ) (Lprin a) h.meromorphicAt ∈ (cSDom r).A) :=
  _root_.Risch.Analytic.real_principal_hyps r e h
example : type_of% @real_principal_hyps = type_of% @_root_.Risch.Analytic.real_principal_hyps := rfl
#same_binders real_principal_hyps _root_.Risch.Analytic.real_principal_hyps

-- A5a-R: integral_germ_real
theorem integral_germ_real (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    e.Defined (cSDom r).toExpLog (X (r : ℂ)) ∧
    (∃ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ ∧
      φ o.top = e.eval (cSDom r).toExpLog (X (r : ℂ))) ∧
    ∀ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ →
      φ o.top = e.eval (cSDom r).toExpLog (X (r : ℂ)) →
      ∀ (ℓ : Lvl o.n → M (r : ℂ)) (ρ : RootSumX o.n → ℂ → M (r : ℂ)),
        LogBranches (r : ℂ) φ c ℓ → RootBranches (r : ℂ) φ c ρ →
        ∃ hF : AnalyticAt ℂ (cval (toK e)) r,
          (antiGerm (r : ℂ) φ c ℓ ρ)′ = mk (r : ℂ) (cval (toK e)) hF.meromorphicAt ∧
          ∀ᶠ t : ℝ in 𝓝 r, cval (toK e) t = (realValAt t e : ℂ) :=
  _root_.Risch.Analytic.integral_germ_real e rc o h c hc hr r hcond
example : type_of% @integral_germ_real = type_of% @_root_.Risch.Analytic.integral_germ_real := rfl
#same_binders integral_germ_real _root_.Risch.Analytic.integral_germ_real

-- A5a-S″ (v2): rep_exists_of_kbridge
theorem rep_exists_of_kbridge (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ φ : Lvl o.n →+* M z₀,
      IsRep e.subterms o.T o.vals D.toExpLog (X z₀) φ ∧ φ o.top = e.eval D.toExpLog (X z₀) :=
  _root_.Risch.Analytic.rep_exists_of_kbridge e rc o h z₀ L D hL hnz hexp hlogA
example : type_of% @rep_exists_of_kbridge = type_of% @_root_.Risch.Analytic.rep_exists_of_kbridge := rfl
#same_binders rep_exists_of_kbridge _root_.Risch.Analytic.rep_exists_of_kbridge

-- A5a-D (v2): logArg_ne_zero
theorem logArg_ne_zero {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) {L : Type*} [Field L]
    (φ : Lvl n →+* L) : ∀ cu ∈ c.logs, φ cu.2 ≠ 0 :=
  _root_.Risch.Analytic.logArg_ne_zero c hc φ
-- `L : Type*` gives the copy and the library lemma one universe each: compare at a common `u`.
universe u in
example : type_of% @logArg_ne_zero.{u} = type_of% @_root_.Risch.Analytic.logArg_ne_zero.{u} := rfl
#same_binders logArg_ne_zero _root_.Risch.Analytic.logArg_ne_zero

-- A5a-D (v2): rootArg_ne_zero
theorem rootArg_ne_zero (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) (φ : Lvl n →+* M z₀) :
    ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 :=
  _root_.Risch.Analytic.rootArg_ne_zero z₀ c hc φ
example : type_of% @rootArg_ne_zero = type_of% @_root_.Risch.Analytic.rootArg_ne_zero := rfl
#same_binders rootArg_ne_zero _root_.Risch.Analytic.rootArg_ne_zero

-- A5a-NV′ (v2): negq_nonvacuous
theorem negq_nonvacuous :
    (∀ a, ExprK.log a ∈ (toK (.log negq)).subterms →
      AnalyticAt ℂ (Lprin a) zI ∧ ∀ᶠ z in 𝓝 zI, Complex.exp (Lprin a z) = cvalL Lprin a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ (toK (.log negq)).conditions → cvalL Lprin a zI ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ (toK (.log negq)).subterms → ∀ h : AnalyticAt ℂ (cvalL Lprin a) zI,
      mk zI (cvalL Lprin a) h.meromorphicAt ∈ negqDom.A) ∧
    (∀ a, ExprK.log a ∈ (toK (.log negq)).subterms → ∀ h : AnalyticAt ℂ (Lprin a) zI,
      mk zI (Lprin a) h.meromorphicAt ∈ negqDom.A) :=
  _root_.Risch.Analytic.negq_nonvacuous
example : type_of% @negq_nonvacuous = type_of% @_root_.Risch.Analytic.negq_nonvacuous := rfl
#same_binders negq_nonvacuous _root_.Risch.Analytic.negq_nonvacuous

-- A5a-NV′ (v2): negq_integral_nonvacuous
theorem negq_integral_nonvacuous (rc : RepCert) (o : RepOut) (h : repOf (.log negq) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (_hr : integrateExpr (.log negq) = .ran rc o h (.integral c hc)) :
    (Expr.log negq).Defined negqDom.toExpLog (X zI) ∧ ∃ φ : Lvl o.n →+* M zI,
      IsRep (Expr.log negq).subterms o.T o.vals negqDom.toExpLog (X zI) φ ∧
        φ o.top = (Expr.log negq).eval negqDom.toExpLog (X zI) :=
  _root_.Risch.Analytic.negq_integral_nonvacuous rc o h c hc _hr
example : type_of% @negq_integral_nonvacuous = type_of% @_root_.Risch.Analytic.negq_integral_nonvacuous := rfl
#same_binders negq_integral_nonvacuous _root_.Risch.Analytic.negq_integral_nonvacuous

end Adr42Check
