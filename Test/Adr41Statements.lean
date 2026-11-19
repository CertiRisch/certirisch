import Risch.Analytic.Branch

/-!
# ADR 0041's signed-off statements (stage A4), machine-checked against the repository

The statements of ADR 0041 (signed off by the lead 2026-11-18 as draft v2, with the v1.1 addendum
and v2's additions): D-F2's `ExpDomain.injOn`, `Lg_E`, `Lg_mk`; A4-K `kbridge`; A4-N0 `negDom_inj`;
A4-N1 `eNeg_defined_eval`; A4-N `negRad_not_elementary`; A4-Nb `negRad_not_elementary_branch`;
D-F3′ `expAn_eq_one_iff`, `exists_domain_iff`, `ofClosure_cond_of_const`. Each copy is the
signed-off text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0040's check). **Body
pins** for D-F1 to D-F3 (`AnG`, `anSub`'s carrier, `expAn`, `ExpDomain`'s fields, `P`, `Lg`,
`toExpLog`'s data, `ofClosure`'s group), D-K1 to D-K2 (`σZ`, `cvalL` per constructor) and A4-N's data
(`ellNeg`, `negGens`, `negDom`'s group, `eNeg`, `LNeg`, `negF`), each `Iff.rfl` or `rfl`, so a
changed body fails to compile even when its type is unchanged. Negative controls and the corpus
link check (the four entries' lines in `Test/RouteNorm0{2,3}.lean`):
`scripts/test_adr41_statements.py`. Docstrings are not compared.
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

namespace Adr41Check

open Filter Topology
open Risch Risch.Build Risch.Analytic Risch.M2I Risch.Trig Risch.Route
open scoped Differential

-- D-F1: body pins
example (z₀ : ℂ) : AnG z₀ =
    {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, a = mk z₀ f hf.meromorphicAt} := rfl
example (z₀ : ℂ) : ((anSub z₀ : AddSubgroup (M z₀)) : Set (M z₀)) = AnG z₀ := rfl
open Classical in
example (z₀ : ℂ) (a : M z₀) : expAn z₀ a =
    if h : a ∈ AnG z₀ then
      mk z₀ (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt
    else 0 := rfl
-- D-F2: the fields (exactly these three) and the derived data
example (z₀ : ℂ) (A : AddSubgroup (M z₀)) (an : ∀ a ∈ A, a ∈ AnG z₀)
    (inj : ∀ a ∈ A, expAn z₀ a = 1 → a = 0) : (ExpDomain.mk A an inj).A = A := rfl
example (z₀ : ℂ) (D : ExpDomain z₀) : ∀ a ∈ D.A, a ∈ AnG z₀ := D.an
example (z₀ : ℂ) (D : ExpDomain z₀) : ∀ a ∈ D.A, expAn z₀ a = 1 → a = 0 := D.inj
example (z₀ : ℂ) (D : ExpDomain z₀) : D = ⟨D.A, D.an, D.inj⟩ := rfl
example (z₀ : ℂ) (D : ExpDomain z₀) : D.P = {p | ∃ a ∈ D.A, expAn z₀ a = p} := rfl
open Classical in
example (z₀ : ℂ) (D : ExpDomain z₀) (p : M z₀) : D.Lg p = if h : p ∈ D.P then h.choose else 0 := rfl
example (z₀ : ℂ) (D : ExpDomain z₀) : D.toExpLog.A = D.A ∧ D.toExpLog.P = D.P ∧
    D.toExpLog.E = expAn z₀ ∧ D.toExpLog.Lg = D.Lg := ⟨rfl, rfl, rfl, rfl⟩
-- D-F3: `ofClosure`'s group
example (z₀ : ℂ) (S : Set (M z₀)) (hS : S ⊆ AnG z₀)
    (h : ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure S → n = 0) :
    (ExpDomain.ofClosure z₀ S hS h).A = AddSubgroup.closure S := rfl
-- D-K1: `σZ`
example (z₀ : ℂ) : σZ z₀ = (algebraMap ℂ (M z₀)).comp σC := rfl
-- D-K2: `cvalL`, one pin per constructor
example (L : ExprK QI → ℂ → ℂ) : cvalL L (.x : ExprK QI) = fun z => z := rfl
example (L : ExprK QI → ℂ → ℂ) (c : QI) : cvalL L (.cst c) = fun _ => σC c := rfl
example (L : ExprK QI → ℂ → ℂ) (a b : ExprK QI) :
    cvalL L (.add a b) = fun z => cvalL L a z + cvalL L b z := rfl
example (L : ExprK QI → ℂ → ℂ) (a b : ExprK QI) :
    cvalL L (.mul a b) = fun z => cvalL L a z * cvalL L b z := rfl
example (L : ExprK QI → ℂ → ℂ) (a : ExprK QI) : cvalL L (.neg a) = fun z => -cvalL L a z := rfl
example (L : ExprK QI → ℂ → ℂ) (a : ExprK QI) : cvalL L (.inv a) = fun z => (cvalL L a z)⁻¹ := rfl
example (L : ExprK QI → ℂ → ℂ) (a : ExprK QI) (k : ℤ) :
    cvalL L (.zpow a k) = fun z => cvalL L a z ^ k := rfl
example (L : ExprK QI → ℂ → ℂ) (a : ExprK QI) :
    cvalL L (.exp a) = fun z => Complex.exp (cvalL L a z) := rfl
example (L : ExprK QI → ℂ → ℂ) (a : ExprK QI) : cvalL L (.log a) = L a := rfl
-- A4-N's data: body pins
example (z : ℂ) : ellNeg z = Complex.log (1 + Complex.cos z ^ 2) + Real.pi * Complex.I := rfl
example (r : ℝ) : negGens r = {mk (r : ℂ) (fun z => Complex.I * z) (iX_analytic r).meromorphicAt,
    mk (r : ℂ) (fun z => ellNeg z / 2) (halfEll_analytic r).meromorphicAt} := rfl
example (r : ℝ) : (negDom r).A = AddSubgroup.closure (negGens r) := rfl
example (γ : ℚ) : eNeg γ =
    .exp (.mul (.cst ((γ : ℚ) : QI)) (.log (.add (.cst ((-1 : ℚ) : QI))
      (.neg (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
        (.inv (.cst ((2 : ℚ) : QI)))) 2))))) := rfl
example (a : ExprK QI) : LNeg a = ellNeg := rfl
example (γ : ℚ) (z : ℂ) : negF γ z = Complex.exp ((γ : ℂ) * ellNeg z) := rfl

-- ExpDomain.injOn
theorem injOn {z₀ : ℂ} (D : ExpDomain z₀) {a b : M z₀} (ha : a ∈ D.A) (hb : b ∈ D.A)
    (h : expAn z₀ a = expAn z₀ b) : a = b :=
  _root_.Risch.Analytic.ExpDomain.injOn D ha hb h
example : type_of% @injOn = type_of% @_root_.Risch.Analytic.ExpDomain.injOn := rfl
#same_binders injOn _root_.Risch.Analytic.ExpDomain.injOn

-- ExpDomain.Lg_E
theorem Lg_E {z₀ : ℂ} (D : ExpDomain z₀) {a : M z₀} (ha : a ∈ D.A) :
    D.Lg (expAn z₀ a) = a :=
  _root_.Risch.Analytic.ExpDomain.Lg_E D ha
example : type_of% @Lg_E = type_of% @_root_.Risch.Analytic.ExpDomain.Lg_E := rfl
#same_binders Lg_E _root_.Risch.Analytic.ExpDomain.Lg_E

-- ExpDomain.Lg_mk
theorem Lg_mk {z₀ : ℂ} (D : ExpDomain z₀) {ℓ : ℂ → ℂ} (hℓ : AnalyticAt ℂ ℓ z₀)
    (hA : mk z₀ ℓ hℓ.meromorphicAt ∈ D.A) :
    mk z₀ (Complex.exp ∘ ℓ) hℓ.cexp.meromorphicAt ∈ D.P ∧
      D.Lg (mk z₀ (Complex.exp ∘ ℓ) hℓ.cexp.meromorphicAt) = mk z₀ ℓ hℓ.meromorphicAt :=
  _root_.Risch.Analytic.ExpDomain.Lg_mk D hℓ hA
example : type_of% @Lg_mk = type_of% @_root_.Risch.Analytic.ExpDomain.Lg_mk := rfl
#same_binders Lg_mk _root_.Risch.Analytic.ExpDomain.Lg_mk

-- kbridge
theorem kbridge (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK QI)
    (hL : ∀ a, ExprK.log a ∈ e.subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
      e.eval (σZ z₀) D.toExpLog (X z₀) = mk z₀ (cvalL L e) hF.meromorphicAt :=
  _root_.Risch.Analytic.kbridge z₀ L D e hL hnz hexp hlogA
example : type_of% @kbridge = type_of% @_root_.Risch.Analytic.kbridge := rfl
#same_binders kbridge _root_.Risch.Analytic.kbridge

-- negDom_inj
theorem negDom_inj (r : ℝ) :
    ∀ a ∈ AddSubgroup.closure (negGens r), expAn (r : ℂ) a = 1 → a = 0 :=
  _root_.Risch.Analytic.negDom_inj r
example : type_of% @negDom_inj = type_of% @_root_.Risch.Analytic.negDom_inj := rfl
#same_binders negDom_inj _root_.Risch.Analytic.negDom_inj

-- eNeg_defined_eval
theorem eNeg_defined_eval (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (r : ℝ) :
    (eNeg γ).Defined (σZ r) (negDom r).toExpLog (X (r : ℂ)) ∧ ∃ hF : AnalyticAt ℂ (negF γ) r,
      (eNeg γ).eval (σZ r) (negDom r).toExpLog (X (r : ℂ)) = mk (r : ℂ) (negF γ) hF.meromorphicAt :=
  _root_.Risch.Analytic.eNeg_defined_eval γ hγ r
example : type_of% @eNeg_defined_eval = type_of% @_root_.Risch.Analytic.eNeg_defined_eval := rfl
#same_binders eNeg_defined_eval _root_.Risch.Analytic.eNeg_defined_eval

-- negRad_not_elementary
theorem negRad_not_elementary (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (pr : Producers)
    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) :
    ∃ hF : AnalyticAt ℂ (negF γ) r, ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) (negF γ) hF.meromorphicAt :=
  _root_.Risch.Analytic.negRad_not_elementary γ hγ pr pr2 hv r
example : type_of% @negRad_not_elementary = type_of% @_root_.Risch.Analytic.negRad_not_elementary := rfl
#same_binders negRad_not_elementary _root_.Risch.Analytic.negRad_not_elementary

-- negRad_not_elementary_branch
theorem negRad_not_elementary_branch (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (pr : Producers)
    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) (k : ℤ) :
    ∃ hF : AnalyticAt ℂ (fun z => Complex.exp ((γ : ℂ) *
        (ellNeg z + 2 * Real.pi * Complex.I * k))) r,
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) _ hF.meromorphicAt :=
  _root_.Risch.Analytic.negRad_not_elementary_branch γ hγ pr pr2 hv r k
example : type_of% @negRad_not_elementary_branch = type_of% @_root_.Risch.Analytic.negRad_not_elementary_branch := rfl
#same_binders negRad_not_elementary_branch _root_.Risch.Analytic.negRad_not_elementary_branch

-- expAn_eq_one_iff
theorem expAn_eq_one_iff (z₀ : ℂ) {a : M z₀} (ha : a ∈ AnG z₀) :
    expAn z₀ a = 1 ↔ ∃ n : ℤ, a = algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) :=
  _root_.Risch.Analytic.expAn_eq_one_iff z₀ ha
example : type_of% @expAn_eq_one_iff = type_of% @_root_.Risch.Analytic.expAn_eq_one_iff := rfl
#same_binders expAn_eq_one_iff _root_.Risch.Analytic.expAn_eq_one_iff

-- exists_domain_iff
theorem exists_domain_iff (z₀ : ℂ) (S : Set (M z₀)) (hS : S ⊆ AnG z₀) :
    (∃ D : ExpDomain z₀, S ⊆ D.A) ↔
      ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈ AddSubgroup.closure S →
        n = 0 :=
  _root_.Risch.Analytic.exists_domain_iff z₀ S hS
example : type_of% @exists_domain_iff = type_of% @_root_.Risch.Analytic.exists_domain_iff := rfl
#same_binders exists_domain_iff _root_.Risch.Analytic.exists_domain_iff

-- ofClosure_cond_of_const
theorem ofClosure_cond_of_const (z₀ : ℂ) (S : Set (M z₀))
    (h : ∀ c : ℂ, algebraMap ℂ (M z₀) c ∈ AddSubgroup.closure S → c = 0) :
    ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure S → n = 0 :=
  _root_.Risch.Analytic.ofClosure_cond_of_const z₀ S h
example : type_of% @ofClosure_cond_of_const = type_of% @_root_.Risch.Analytic.ofClosure_cond_of_const := rfl
#same_binders ofClosure_cond_of_const _root_.Risch.Analytic.ofClosure_cond_of_const

end Adr41Check
