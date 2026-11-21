import Risch.Analytic.RealForm

/-!
# ADR 0050's signed-off statements (stage A6b), machine-checked against the repository

The statements of ADR 0050 (signed off by the lead 2026-11-21 as draft v1): A6b-L
`realForm_hasDerivAt_at`; A6b-S `realForm_hasDerivAt_struct`; A6b-R `realForm_hasDerivAt`; A6b-U
`realRep_unique`; A6b-E `realRep_exists`; A6b-E′ `contArg_exists`; A6b-E″ `realForm_reps_exist`;
A6b-A `anG_of_deriv`, `v_mem_AnG`; A6b-NV `realForm_nonvacuous`; and the build's additions, for
the lead's sign-off: `isRep_unique`, `realRep_family_indep` (review L-6) and `realRep_real` (the
lead's Q5 answer). Each copy is the library text, proved by the repository lemma of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0049's check).
**Body pins** for D-V (`RealRep`, `Iff.rfl`), D-θ (`ContArg`, `Iff.rfl`) and D-G (`realForm`,
`rfl`), so a changed body fails to compile even when its type is unchanged. Negative controls, and
the check that the path tests' and controls' statements are in `Test/Adr50.lean` and
`Test/Kernel/Adr50*.lean`: `scripts/test_adr50_statements.py`. Docstrings are not compared.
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

set_option linter.unusedVariables false

noncomputable section

namespace Adr50Check

open Filter Topology
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open Risch.M2I Risch.Trig
open scoped Differential

-- D-V: `RealRep`
example (J : Set ℝ) (p : ∀ s : ℝ, s ∈ J → M (s : ℂ)) (V : ℝ → ℂ) :
    RealRep J p V ↔ ∀ t (ht : t ∈ J), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s :=
  Iff.rfl
-- D-θ: `ContArg`
example (J : Set ℝ) (S : ℝ → ℂ) (θ : ℝ → ℝ) :
    ContArg J S θ ↔
      ContinuousOn θ J ∧ ∀ t ∈ J, S t = (‖S t‖ : ℂ) * Complex.exp (θ t * Complex.I) :=
  Iff.rfl
-- D-G: `realForm`
example {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (V : ℝ → ℂ)
    (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ) (θ : RootSumX n → ℂ → ℝ → ℝ) (t : ℝ) :
    realForm c V U S θ t =
      (V t).re + (c.logs.map fun cu => ((cu.1 : ℚ) : ℝ) * Real.log ‖U cu.2 t‖).sum +
        (c.roots.map fun rs => ∑ α ∈ rootsC rs,
          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum := rfl

-- A6b-L: realForm_hasDerivAt_at
theorem realForm_hasDerivAt_at (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true) (t : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (φ : Lvl o.n →+* M (t : ℂ))
    (hφ : IsRep e.subterms o.T o.vals (cSDom t).toExpLog (X (t : ℂ)) φ)
    (htop : φ o.top = e.eval (cSDom t).toExpLog (X (t : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ c.v = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s)
    (hU : ∀ cu ∈ c.logs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, U cu.2 s = g s)
    (hU0 : ∀ cu ∈ c.logs, U cu.2 t ≠ 0)
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      rootArg (t : ℂ) φ rs α = mk (t : ℂ) g hg.meromorphicAt ∧
        ∀ᶠ s : ℝ in 𝓝 t, S rs α s = g s)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, S rs α t ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContinuousAt (θ rs α) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S rs α s = (‖S rs α s‖ : ℂ) * Complex.exp (θ rs α s * Complex.I)) :
    HasDerivAt (realForm c V U S θ) (realValAt t e) t :=
  @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_at e o c hc t hcond φ hφ htop V U S θ hV hU hU0 hS hS0 hθ
example : type_of% @realForm_hasDerivAt_at = type_of% @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_at := rfl
#same_binders realForm_hasDerivAt_at _root_.Risch.Analytic.A6b.realForm_hasDerivAt_at

-- A6b-S: realForm_hasDerivAt_struct
theorem realForm_hasDerivAt_struct (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJ : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep J (fun s hs => φ s hs c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)) :
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t :=
  @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_struct e o c hc J hJ hcond φ hφ htop V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_hasDerivAt_struct = type_of% @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_struct := rfl
#same_binders realForm_hasDerivAt_struct _root_.Risch.Analytic.A6b.realForm_hasDerivAt_struct

-- A6b-R: realForm_hasDerivAt
theorem realForm_hasDerivAt (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJ : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep J (fun s hs => φ s hs c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)) :
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t :=
  @_root_.Risch.Analytic.A6b.realForm_hasDerivAt e rc o h c hc hr J hJ hcond φ hφ htop V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_hasDerivAt = type_of% @_root_.Risch.Analytic.A6b.realForm_hasDerivAt := rfl
#same_binders realForm_hasDerivAt _root_.Risch.Analytic.A6b.realForm_hasDerivAt

-- A6b-U: realRep_unique
theorem realRep_unique {J : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V V' : ℝ → ℂ}
    (hV : RealRep J p V) (hV' : RealRep J p V') : ∀ t ∈ J, V t = V' t :=
  @_root_.Risch.Analytic.A6b.realRep_unique J p V V' hV hV'
example : type_of% @realRep_unique = type_of% @_root_.Risch.Analytic.A6b.realRep_unique := rfl
#same_binders realRep_unique _root_.Risch.Analytic.A6b.realRep_unique

-- A6b-E: realRep_exists
theorem realRep_exists (J : Set ℝ) (hJ : IsOpen J) (p : ∀ s : ℝ, s ∈ J → M (s : ℂ))
    (hp : CohF J p) (han : ∀ s (hs : s ∈ J), p s hs ∈ AnG (s : ℂ)) : ∃ V, RealRep J p V :=
  @_root_.Risch.Analytic.A6b.realRep_exists J hJ p hp han
example : type_of% @realRep_exists = type_of% @_root_.Risch.Analytic.A6b.realRep_exists := rfl
#same_binders realRep_exists _root_.Risch.Analytic.A6b.realRep_exists

-- A6b-E′: contArg_exists
theorem contArg_exists (J : Set ℝ) (hJ : IsOpen J) (hJc : Convex ℝ J) (S : ℝ → ℂ)
    (hS : ContinuousOn S J) (hS0 : ∀ t ∈ J, S t ≠ 0) : ∃ θ : ℝ → ℝ, ContArg J S θ :=
  @_root_.Risch.Analytic.A6b.contArg_exists J hJ hJc S hS hS0
example : type_of% @contArg_exists = type_of% @_root_.Risch.Analytic.A6b.contArg_exists := rfl
#same_binders contArg_exists _root_.Risch.Analytic.A6b.contArg_exists

-- A6b-E″: realForm_reps_exist
theorem realForm_reps_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (hfree : ∀ s (hs : s ∈ J), ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ) :
    ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ),
      RealRep J (fun s hs => φ s hs c.v) V ∧
      (∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
        RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg J (S rs α) (θ rs α)) :=
  @_root_.Risch.Analytic.A6b.realForm_reps_exist e rc o h c hc J hJ hJc hcond φ hφ htop hfree
example : type_of% @realForm_reps_exist = type_of% @_root_.Risch.Analytic.A6b.realForm_reps_exist := rfl
#same_binders realForm_reps_exist _root_.Risch.Analytic.A6b.realForm_reps_exist

-- A6b-A: anG_of_deriv
theorem anG_of_deriv {z₀ : ℂ} (a : M z₀) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (ha : a′ = mk z₀ f hf.meromorphicAt) : a ∈ AnG z₀ :=
  @_root_.Risch.Analytic.A6b.anG_of_deriv z₀ a f hf ha
example : type_of% @anG_of_deriv = type_of% @_root_.Risch.Analytic.A6b.anG_of_deriv := rfl
#same_binders anG_of_deriv _root_.Risch.Analytic.A6b.anG_of_deriv

-- A6b-A: v_mem_AnG
theorem v_mem_AnG {z₀ : ℂ} {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (φ : Lvl n →+* M z₀) (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ)
    (hA : antiGerm z₀ φ c ℓ ρ ∈ AnG z₀) : φ c.v ∈ AnG z₀ :=
  @_root_.Risch.Analytic.A6b.v_mem_AnG z₀ n T f c φ ℓ ρ hℓ hρ hA
example : type_of% @v_mem_AnG = type_of% @_root_.Risch.Analytic.A6b.v_mem_AnG := rfl
#same_binders v_mem_AnG _root_.Risch.Analytic.A6b.v_mem_AnG

-- A6b-NV: realForm_nonvacuous
theorem realForm_nonvacuous (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) {r : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧
      (∀ s ∈ Set.Ioo a b, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) ∧
      ∃ φ : ∀ s : ℝ, s ∈ Set.Ioo a b → (Lvl o.n →+* M (s : ℂ)),
        (∀ s (hs : s ∈ Set.Ioo a b),
          IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
        (∀ s (hs : s ∈ Set.Ioo a b), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
        ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
          (θ : RootSumX o.n → ℂ → ℝ → ℝ),
          RealRep (Set.Ioo a b) (fun s hs => φ s hs c.v) V ∧
          (∀ cu ∈ c.logs, RealRep (Set.Ioo a b) (fun s hs => φ s hs cu.2) (U cu.2)) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
            RealRep (Set.Ioo a b) (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α)) ∧
          (∀ cu ∈ c.logs, ∀ s ∈ Set.Ioo a b, U cu.2 s ≠ 0) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ Set.Ioo a b, S rs α s ≠ 0) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (Set.Ioo a b) (S rs α) (θ rs α)) ∧
          ∀ t ∈ Set.Ioo a b, HasDerivAt (realForm c V U S θ) (realValAt t e) t :=
  @_root_.Risch.Analytic.A6b.realForm_nonvacuous e rc o h c hc hr r hcond ε hε
example : type_of% @realForm_nonvacuous = type_of% @_root_.Risch.Analytic.A6b.realForm_nonvacuous := rfl
#same_binders realForm_nonvacuous _root_.Risch.Analytic.A6b.realForm_nonvacuous

-- A6b-U (build; review L-6): isRep_unique
theorem isRep_unique (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) (φ ψ : Lvl o.n →+* M (r : ℂ))
    (hφ : IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ)
    (hψ : IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) ψ) : φ = ψ :=
  @_root_.Risch.Analytic.A6b.isRep_unique e rc o h r hcond φ ψ hφ hψ
example : type_of% @isRep_unique = type_of% @_root_.Risch.Analytic.A6b.isRep_unique := rfl
#same_binders isRep_unique _root_.Risch.Analytic.A6b.isRep_unique

-- A6b-U′ (build; review L-6): realRep_family_indep
theorem realRep_family_indep (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (J : Set ℝ) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ ψ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (hψ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (ψ s hs))
    (a : Lvl o.n) (V V' : ℝ → ℂ) (hV : RealRep J (fun s hs => φ s hs a) V)
    (hV' : RealRep J (fun s hs => ψ s hs a) V') : ∀ t ∈ J, V t = V' t :=
  @_root_.Risch.Analytic.A6b.realRep_family_indep e rc o h J hcond φ ψ hφ hψ a V V' hV hV'
example : type_of% @realRep_family_indep = type_of% @_root_.Risch.Analytic.A6b.realRep_family_indep := rfl
#same_binders realRep_family_indep _root_.Risch.Analytic.A6b.realRep_family_indep

-- A6b-Re (build; the lead's Q5 answer): realRep_real
theorem realRep_real (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (J : Set ℝ) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (a : Lvl o.n) (V : ℝ → ℂ) (hV : RealRep J (fun s hs => φ s hs a) V) :
    ∀ t ∈ J, (V t).im = 0 :=
  @_root_.Risch.Analytic.A6b.realRep_real e rc o h J hcond φ hφ a V hV
example : type_of% @realRep_real = type_of% @_root_.Risch.Analytic.A6b.realRep_real := rfl
#same_binders realRep_real _root_.Risch.Analytic.A6b.realRep_real

end Adr50Check
