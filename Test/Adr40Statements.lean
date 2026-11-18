import Risch.Analytic.TrigTransfer

/-!
# ADR 0040's signed-off statements (stage A3), machine-checked against the repository

The statements of ADR 0040 (signed off by the lead 2026-11-18, draft v3's Appendix A): A3-T1,
A3-T1′, A3-T2, A3-D, A3-T2r, A3-B, A3-H, NV-T (with `eEll_defined_eval`), R4 for entry 205
(`eEll_hmod`, `eEll_no_flip`), and the D-C1/D-C2 lemmas the meaning rests on (`Ec_injOn`,
`neg_not_mem_Pc`, `mk_eq_of_real`). Each copy is the signed-off text, proved by the repository
lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(as ADR 0037's check). **Body pins** for D-C1 to D-C4 (`ImAdm`, `Cset`, `Ac`, `Ec`, `Pc`, `Lgc`,
`cS`'s fields, `σI`, `σC` at `i`, `cval` per constructor) and NV-T's `eEll`, `ellF`, each `Iff.rfl`
or `rfl` (or the value at the generator `i`), so a changed body fails to compile even when its type
is unchanged. Negative control and the `RouteNorm03` link check (re-review L-3):
`scripts/test_adr40_statements.py`. Docstrings are not compared. NV-E is a test
(`Test/Kernel/ExitExamples.lean`), not a library statement.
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

namespace Adr40Check

open Filter Topology
open Risch Risch.Build Risch.Interval Risch.Analytic Risch.M2I Risch.Trig Risch.Route
open scoped Differential

-- D-C1 (v3): body pins
example (r : ℝ) (u : ℝ → ℝ) :
    ImAdm r u ↔ AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℚ, u 0 = β := Iff.rfl
example (r : ℝ) : Cset r =
    {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f r, ∃ u : ℝ → ℝ, ImAdm r u ∧
      (∀ᶠ t : ℝ in 𝓝 r, (f t).im = u t) ∧ a = mk (r : ℂ) f hf.meromorphicAt} := rfl
example (r : ℝ) : ((Ac r : AddSubgroup (M (r : ℂ))) : Set (M (r : ℂ))) = Cset r := rfl
-- D-C2: body pins
open Classical in
example (r : ℝ) (a : M (r : ℂ)) : Ec r a =
    if h : a ∈ Cset r then
      mk (r : ℂ) (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt
    else 0 := rfl
example (r : ℝ) : Pc r = {p | ∃ a ∈ Cset r, Ec r a = p} := rfl
open Classical in
example (r : ℝ) (p : M (r : ℂ)) : Lgc r p = if h : p ∈ Pc r then h.choose else 0 := rfl
example (r : ℝ) : (cS r).A = Ac r ∧ (cS r).P = Pc r ∧ (cS r).E = Ec r ∧ (cS r).Lg = Lgc r :=
  ⟨rfl, rfl, rfl, rfl⟩
-- D-C3, D-C4: ring homs out of ℚ(i) are fixed by the image of `i`
example (r : ℝ) : σI r ι = algebraMap ℂ (M (r : ℂ)) Complex.I := by
  simp [σI, ι, QF.ω, QuadraticAlgebra.lift_apply_apply]
example : σC ι = Complex.I := by
  simp [σC, ι, QF.ω, QuadraticAlgebra.lift_apply_apply]
-- D-C4: `cval`, one pin per constructor
example : cval (.x : ExprK QI) = fun z => z := rfl
example (c : QI) : cval (.cst c) = fun _ => σC c := rfl
example (a b : ExprK QI) : cval (.add a b) = fun z => cval a z + cval b z := rfl
example (a b : ExprK QI) : cval (.mul a b) = fun z => cval a z * cval b z := rfl
example (a : ExprK QI) : cval (.neg a) = fun z => -cval a z := rfl
example (a : ExprK QI) : cval (.inv a) = fun z => (cval a z)⁻¹ := rfl
example (a : ExprK QI) (k : ℤ) : cval (.zpow a k) = fun z => cval a z ^ k := rfl
example (a : ExprK QI) : cval (.exp a) = fun z => Complex.exp (cval a z) := rfl
example (a : ExprK QI) : cval (.log a) = fun z => Complex.log (cval a z) := rfl
-- NV-T's integrand and function: body pins
example : eEll = .exp (.mul (.cst ((-1/2 : ℚ) : QI)) (.log (.add (.cst ((1 : ℚ) : QI))
    (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
      (.inv (.cst ((2 : ℚ) : QI)))) 2)))) := rfl
example (z : ℂ) : ellF z = Complex.exp (-(1/2) * Complex.log (1 + Complex.cos z ^ 2)) := rfl

-- ran_notElementary_germ (A3-T1)
theorem ran_notElementary_germ (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (hr : risch o.T o.top = .notElementary) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  _root_.Risch.Analytic.ran_notElementary_germ e c o h hr z₀ S hdef
example : type_of% @ran_notElementary_germ = type_of% @_root_.Risch.Analytic.ran_notElementary_germ := rfl
#same_binders ran_notElementary_germ _root_.Risch.Analytic.ran_notElementary_germ

-- integrateExpr_notElementary_germ (A3-T1′)
theorem integrateExpr_notElementary_germ (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (z₀ : ℂ)
    (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  _root_.Risch.Analytic.integrateExpr_notElementary_germ e c o h hr z₀ S hdef
example : type_of% @integrateExpr_notElementary_germ = type_of% @_root_.Risch.Analytic.integrateExpr_notElementary_germ := rfl
#same_binders integrateExpr_notElementary_germ _root_.Risch.Analytic.integrateExpr_notElementary_germ

-- routeTrig3_notElementary_germ (A3-T2)
theorem routeTrig3_notElementary_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) (z₀ : ℂ) (σ : QI →+* M z₀)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog (M z₀)) (hdef : e.Defined σ S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval σ S (X z₀) :=
  _root_.Risch.Analytic.routeTrig3_notElementary_germ pr pr2 e hv z₀ σ hσ S hdef
example : type_of% @routeTrig3_notElementary_germ = type_of% @_root_.Risch.Analytic.routeTrig3_notElementary_germ := rfl
#same_binders routeTrig3_notElementary_germ _root_.Risch.Analytic.routeTrig3_notElementary_germ

-- toTrig_defined (A3-D)
theorem toTrig_defined (e : ExprK QI) (hp : toTrig e ≠ none) (r : ℝ)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms →
      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :
    e.Defined (σI r) (cS r) (X (r : ℂ)) ∧ ∃ hF : AnalyticAt ℂ (cval e) r,
      e.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) (cval e) hF.meromorphicAt :=
  _root_.Risch.Analytic.toTrig_defined e hp r hlog hnz
example : type_of% @toTrig_defined = type_of% @_root_.Risch.Analytic.toTrig_defined := rfl
#same_binders toTrig_defined _root_.Risch.Analytic.toTrig_defined

-- routeTrig3_notElementary_real (A3-T2r (v3, L-1))
theorem routeTrig3_notElementary_real (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) (r : ℝ)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms →
      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :
    ∃ hF : AnalyticAt ℂ (cval e) r, ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) (cval e) hF.meromorphicAt :=
  _root_.Risch.Analytic.routeTrig3_notElementary_real pr pr2 e hv r hlog hnz
example : type_of% @routeTrig3_notElementary_real = type_of% @_root_.Risch.Analytic.routeTrig3_notElementary_real := rfl
#same_binders routeTrig3_notElementary_real _root_.Risch.Analytic.routeTrig3_notElementary_real

-- cbridge (A3-B)
theorem cbridge (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :
    e.Defined (cS r) (X (r : ℂ)) ∧ ∃ F : ℂ → ℂ, ∃ hF : AnalyticAt ℂ F r,
      e.eval (cS r) (X (r : ℂ)) = mk (r : ℂ) F hF.meromorphicAt ∧
      ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ) :=
  _root_.Risch.Analytic.cbridge r e h
example : type_of% @cbridge = type_of% @_root_.Risch.Analytic.cbridge := rfl
#same_binders cbridge _root_.Risch.Analytic.cbridge

-- integrateExpr_notElementary_real (A3-H)
theorem integrateExpr_notElementary_real (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt :=
  _root_.Risch.Analytic.integrateExpr_notElementary_real e c o h hr r hcond
example : type_of% @integrateExpr_notElementary_real = type_of% @_root_.Risch.Analytic.integrateExpr_notElementary_real := rfl
#same_binders integrateExpr_notElementary_real _root_.Risch.Analytic.integrateExpr_notElementary_real

-- ell_germ_not_elementary (NV-T)
theorem ell_germ_not_elementary (pr : Producers) (pr2 : Producers2)
    (hv : (routeTrig3 pr pr2 eEll).verdict = some false) (r : ℝ) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
  _root_.Risch.Analytic.ell_germ_not_elementary pr pr2 hv r
example : type_of% @ell_germ_not_elementary = type_of% @_root_.Risch.Analytic.ell_germ_not_elementary := rfl
#same_binders ell_germ_not_elementary _root_.Risch.Analytic.ell_germ_not_elementary

-- eEll_defined_eval (NV-T definedness, A3-D at entry 205)
theorem eEll_defined_eval (r : ℝ) :
    eEll.Defined (σI r) (cS r) (X (r : ℂ)) ∧
      eEll.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
  _root_.Risch.Analytic.eEll_defined_eval r
example : type_of% @eEll_defined_eval = type_of% @_root_.Risch.Analytic.eEll_defined_eval := rfl
#same_binders eEll_defined_eval _root_.Risch.Analytic.eEll_defined_eval

-- eEll_hmod (R4 (205), L-3)
theorem eEll_hmod (r : ℝ) : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L)
    (σ : QI →+* L) (S : ExpLog L) (X : L),
    (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) ∧
    (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ eEll.subterms, y = s.eval σ S X}) = ⊤ ∧
    eEll.Defined σ S X :=
  _root_.Risch.Analytic.eEll_hmod r
example : type_of% @eEll_hmod = type_of% @_root_.Risch.Analytic.eEll_hmod := rfl
#same_binders eEll_hmod _root_.Risch.Analytic.eEll_hmod

-- eEll_no_flip (R4 (205))
theorem eEll_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeTrig3 pr pr2 eEll).verdict = some true ∧ (routeTrig3 pr' pr2' eEll).verdict = some false) :=
  _root_.Risch.Analytic.eEll_no_flip pr pr' pr2 pr2'
example : type_of% @eEll_no_flip = type_of% @_root_.Risch.Analytic.eEll_no_flip := rfl
#same_binders eEll_no_flip _root_.Risch.Analytic.eEll_no_flip

-- Ec_injOn (D-C2: E injective on the domain); `{r : ℝ}` is the library's section variable
theorem Ec_injOn {r : ℝ} {a b : M (r : ℂ)} (ha : a ∈ Cset r) (hb : b ∈ Cset r)
    (h : Ec r a = Ec r b) : a = b :=
  _root_.Risch.Analytic.Ec_injOn ha hb h
example : type_of% @Ec_injOn = type_of% @_root_.Risch.Analytic.Ec_injOn := rfl
#same_binders Ec_injOn _root_.Risch.Analytic.Ec_injOn

-- neg_not_mem_Pc (H-1: the exclusion); `{r : ℝ}` as above
theorem neg_not_mem_Pc {r : ℝ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F r)
    (hre : ∀ᶠ t : ℝ in 𝓝 r, (F t).im = 0) (hneg : (F r).re < 0) :
    mk (r : ℂ) F hF.meromorphicAt ∉ Pc r :=
  _root_.Risch.Analytic.neg_not_mem_Pc hF hre hneg
example : type_of% @neg_not_mem_Pc = type_of% @_root_.Risch.Analytic.neg_not_mem_Pc := rfl
#same_binders neg_not_mem_Pc _root_.Risch.Analytic.neg_not_mem_Pc

-- mk_eq_of_real (A3-H: the germ of F is unique); `{r : ℝ}` as above
theorem mk_eq_of_real {r : ℝ} {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F r) (hG : AnalyticAt ℂ G r)
    (h : ∀ᶠ t : ℝ in 𝓝 r, F t = G t) :
    mk (r : ℂ) F hF.meromorphicAt = mk (r : ℂ) G hG.meromorphicAt :=
  _root_.Risch.Analytic.mk_eq_of_real hF hG h
example : type_of% @mk_eq_of_real = type_of% @_root_.Risch.Analytic.mk_eq_of_real := rfl
#same_binders mk_eq_of_real _root_.Risch.Analytic.mk_eq_of_real

end Adr40Check
