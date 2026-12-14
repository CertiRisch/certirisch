import Risch.Analytic.TrigCross

/-!
# ADR 0066's signed-off statements (stage A6c), machine-checked against the repository

The statements of ADR 0066 stage A6c (signed off by the lead 2026-12-13 as draft v2, with §14's
additions for sign-off with the build: D-Λ `jumpHom`/`jumpLattice`, A6c-X `jump_exact`,
`realForm_shift`, A6c-DIR `realForm_cross_integral`, and N-1's form of `realForm_cross_unconditional`).
Each copy is the library text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0050's check). **Body
pins** for D-ord (`ordZ`), D-Z (`exclSet`) and D-Λ (`jumpHom`, `jumpLattice`), so a changed body fails
to compile even when its type is unchanged. Negative controls, and the check that the path tests' and
controls' statements are in `Test/Adr66.lean`, `Test/Kernel/Adr66Quad.lean` and `Test/Kernel/Adr66Trig.lean`:
`scripts/test_adr66_statements.py`. Docstrings are not compared.

**Stage A6d-1a** (the trig route's `direct` answers; ADR 0066 §17–§18): body pins for D-τ `tauq` and
`certRHS`, and the statements of `Risch/Analytic/TrigCross.lean`, checked the same way.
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

universe u

set_option linter.unusedVariables false

noncomputable section

namespace Adr66Check

open Filter Topology
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Build
open Risch.Interval Risch.M2I Risch.Trig
open scoped Differential

-- D-ord: `ordZ`
example (u : ℂ → ℂ) (x : ℂ) : ordZ u x = (meromorphicOrderAt u x).untop₀ := rfl
-- D-Z: `exclSet`
example {n : ℕ} {T : Tower n} {f₀ : Lvl n} (J : Set ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ))) (c : TowerIntegralCert T f₀) :
    exclSet J φ c = {s | ∃ hs : s ∈ J,
      (∃ cu ∈ c.logs, ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2) ∨
      (∃ rs ∈ c.roots, ∃ α ∈ rootsC rs,
        ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α)} := rfl
-- D-Λ: `jumpHom`, `jumpLattice`
example {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀) (k : RootSumX n → ℂ → ℤ) :
    jumpHom c k =
      -(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.im).sum := rfl
example {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀) :
    jumpLattice c = (jumpHom c).range := rfl

-- cross_v_nonneg
theorem cross_v_nonneg {x : ℂ} {ι : Type u} (s : Finset ι) {f V : ℂ → ℂ} {U : ι → ℂ → ℂ} (c : ι → ℂ)
    (hf : AnalyticAt ℂ f x)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) x ∧ meromorphicOrderAt (U i) x ≠ ⊤)
    (hid : f =ᶠ[𝓝[≠] x] fun z => deriv V z + ∑ i ∈ s, c i * logDeriv (U i) z) :
    0 ≤ meromorphicOrderAt V x :=
  @_root_.Risch.Analytic.A6c.cross_v_nonneg x ι s f V U c hf hU hid
example : type_of% @cross_v_nonneg.{u} = type_of% @_root_.Risch.Analytic.A6c.cross_v_nonneg.{u} := rfl
#same_binders cross_v_nonneg _root_.Risch.Analytic.A6c.cross_v_nonneg

-- cross_local
theorem cross_local {x : ℂ} {ι : Type u} (s : Finset ι) {f V : ℂ → ℂ} {U : ι → ℂ → ℂ} (c : ι → ℂ)
    (hf : AnalyticAt ℂ f x) (hV : MeromorphicAt V x)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) x ∧ meromorphicOrderAt (U i) x ≠ ⊤)
    (hid : f =ᶠ[𝓝[≠] x] fun z => deriv V z + ∑ i ∈ s, c i * logDeriv (U i) z) :
    0 ≤ meromorphicOrderAt V x ∧ ∑ i ∈ s, c i * (ordZ (U i) x : ℂ) = 0 :=
  @_root_.Risch.Analytic.A6c.cross_local x ι s f V U c hf hV hU hid
example : type_of% @cross_local.{u} = type_of% @_root_.Risch.Analytic.A6c.cross_local.{u} := rfl
#same_binders cross_local _root_.Risch.Analytic.A6c.cross_local

-- cross_real
theorem cross_real {ι : Type u} (s : Finset ι) {t₀ : ℝ} {f Vc : ℂ → ℂ} {U : ι → ℂ → ℂ}
    (c : ι → ℂ) (hf : AnalyticAt ℂ f t₀) (hV : MeromorphicAt Vc t₀)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) t₀ ∧ meromorphicOrderAt (U i) t₀ ≠ ⊤)
    (hid : f =ᶠ[𝓝[≠] (t₀ : ℂ)] fun z => deriv Vc z + ∑ i ∈ s, c i * logDeriv (U i) z)
    (V : ℝ → ℂ) (hVr : ∀ᶠ t : ℝ in 𝓝[≠] t₀, V t = Vc t)
    (Ur : ι → ℝ → ℂ) (hUr : ∀ i ∈ s, ∀ᶠ t : ℝ in 𝓝[≠] t₀, Ur i t = U i t)
    (θ : ι → ℝ → ℝ) {a b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hθl : ∀ i ∈ s, (c i).im ≠ 0 → Risch.Analytic.A6b.ContArg (Set.Ioo a t₀) (Ur i) (θ i))
    (hθr : ∀ i ∈ s, (c i).im ≠ 0 → Risch.Analytic.A6b.ContArg (Set.Ioo t₀ b) (Ur i) (θ i)) :
    let R := fun t : ℝ => (V t).re + ∑ i ∈ s, ((c i).re * Real.log ‖Ur i t‖ - (c i).im * θ i t)
    ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] t₀) (𝓝 Lm) ∧ Tendsto R (𝓝[>] t₀) (𝓝 Lp) ∧
      ∃ k : ι → ℤ, Lp - Lm = -(2 * Real.pi) * ∑ i ∈ s, (k i : ℝ) * (c i).im :=
  @_root_.Risch.Analytic.A6c.cross_real ι s t₀ f Vc U c hf hV hU hid V hVr Ur hUr θ a b ha hb hθl hθr
example : type_of% @cross_real.{u} = type_of% @_root_.Risch.Analytic.A6c.cross_real.{u} := rfl
#same_binders cross_real _root_.Risch.Analytic.A6c.cross_real

-- cross_global
theorem cross_global {J Z : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {f R : ℝ → ℝ}
    (hf : ContinuousOn f J) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (hR : ∀ t ∈ J \ Z, HasDerivAt R (f t) t) (Λ : AddSubgroup ℝ)
    (hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto R (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ Λ) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (f t) t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - R t₂) - (F t₁ - R t₁) ∈ Λ :=
  @_root_.Risch.Analytic.A6c.cross_global J Z hJo hJc f R hf hZd hR Λ hjump
example : type_of% @cross_global = type_of% @_root_.Risch.Analytic.A6c.cross_global := rfl
#same_binders cross_global _root_.Risch.Analytic.A6c.cross_global

-- cross_exists_shift
theorem cross_exists_shift {ι : Type u} (s : Finset ι) (c : ι → ℂ) {J Z : Set ℝ} {F R : ℝ → ℝ}
    (hFR : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - R y = F t - R t)
    (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, ∃ k : ι → ℤ,
      (F t₂ - R t₂) - (F t₁ - R t₁) = -(2 * Real.pi) * ∑ i ∈ s, (k i : ℝ) * (c i).im) :
    ∃ (n : ℝ → ι → ℤ) (C : ℝ), (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, n y = n t) ∧
      ∀ t ∈ J \ Z, F t - C = R t - 2 * Real.pi * ∑ i ∈ s, (n t i : ℝ) * (c i).im :=
  @_root_.Risch.Analytic.A6c.cross_exists_shift ι s c J Z F R hFR hΛ
example : type_of% @cross_exists_shift.{u} = type_of% @_root_.Risch.Analytic.A6c.cross_exists_shift.{u} := rfl
#same_binders cross_exists_shift _root_.Risch.Analytic.A6c.cross_exists_shift

-- integrand_continuousOn
theorem integrand_continuousOn (e : Risch.Build.Expr) {J : Set ℝ} (hJo : IsOpen J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) :
    ContinuousOn (fun t => Risch.Interval.realValAt t e) J :=
  @_root_.Risch.Analytic.A6c.integrand_continuousOn e J hJo hcond
example : type_of% @integrand_continuousOn = type_of% @_root_.Risch.Analytic.A6c.integrand_continuousOn := rfl
#same_binders integrand_continuousOn _root_.Risch.Analytic.A6c.integrand_continuousOn

-- realForm_cross_struct
theorem realForm_cross_struct (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c :=
  @_root_.Risch.Analytic.A6c.realForm_cross_struct e rc o h c hc J hJo hJc hcond φ hφ htop Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_cross_struct = type_of% @_root_.Risch.Analytic.A6c.realForm_cross_struct := rfl
#same_binders realForm_cross_struct _root_.Risch.Analytic.A6c.realForm_cross_struct

-- realForm_cross
theorem realForm_cross (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c :=
  @_root_.Risch.Analytic.A6c.realForm_cross e rc o h c hc hr J hJo hJc hcond φ hφ htop Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_cross = type_of% @_root_.Risch.Analytic.A6c.realForm_cross := rfl
#same_binders realForm_cross _root_.Risch.Analytic.A6c.realForm_cross

-- realForm_cross_exists_struct
theorem realForm_cross_exists_struct (e : Expr) (rc : RepCert) (o : RepOut)
    (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t :=
  @_root_.Risch.Analytic.A6c.realForm_cross_exists_struct e rc o h c hc J hJo hJc hcond φ hφ htop Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_cross_exists_struct = type_of% @_root_.Risch.Analytic.A6c.realForm_cross_exists_struct := rfl
#same_binders realForm_cross_exists_struct _root_.Risch.Analytic.A6c.realForm_cross_exists_struct

-- realForm_cross_exists
theorem realForm_cross_exists (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t :=
  @_root_.Risch.Analytic.A6c.realForm_cross_exists e rc o h c hc hr J hJo hJc hcond φ hφ htop Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_cross_exists = type_of% @_root_.Risch.Analytic.A6c.realForm_cross_exists := rfl
#same_binders realForm_cross_exists _root_.Risch.Analytic.A6c.realForm_cross_exists

-- realForm_shift
theorem realForm_shift {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀) (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ)
    (S : RootSumX n → ℂ → ℝ → ℂ) (θ θ' : RootSumX n → ℂ → ℝ → ℝ) (m : RootSumX n → ℂ → ℤ) (t : ℝ)
    (h : ∀ rs α, θ' rs α t = θ rs α t + 2 * Real.pi * m rs α) :
    realForm c V U S θ' t = realForm c V U S θ t + jumpHom c m :=
  @_root_.Risch.Analytic.A6c.realForm_shift n T f₀ c V U S θ θ' m t h
example : type_of% @realForm_shift = type_of% @_root_.Risch.Analytic.A6c.realForm_shift := rfl
#same_binders realForm_shift _root_.Risch.Analytic.A6c.realForm_shift

-- jump_exact
theorem jump_exact {n : ℕ} {T : Tower n} {f₀ : Lvl n} {J Z : Set ℝ} (hJo : IsOpen J) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (c : TowerIntegralCert T f₀) (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α))
    {z : ℝ} (hzJ : z ∈ J) (hzZ : z ∈ Z) {l : ℝ} (hl : l ∈ jumpLattice c) :
    ∃ θ' : RootSumX n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ ε > 0, (∀ t ∈ Set.Ioo z (z + ε), realForm c V U S θ' t = realForm c V U S θ t + l) ∧
        (∀ t ∈ Set.Ioo (z - ε) z, realForm c V U S θ' t = realForm c V U S θ t) :=
  @_root_.Risch.Analytic.A6c.jump_exact n T f₀ J Z hJo hZd c V U S θ hθ z hzJ hzZ l hl
example : type_of% @jump_exact = type_of% @_root_.Risch.Analytic.A6c.jump_exact := rfl
#same_binders jump_exact _root_.Risch.Analytic.A6c.jump_exact

-- contArg_exists_open
theorem contArg_exists_open (J : Set ℝ) (hJ : IsOpen J) (S : ℝ → ℂ) (hS : ContinuousOn S J)
    (hS0 : ∀ t ∈ J, S t ≠ 0) : ∃ θ : ℝ → ℝ, ContArg J S θ :=
  @_root_.Risch.Analytic.A6c.contArg_exists_open J hJ S hS hS0
example : type_of% @contArg_exists_open = type_of% @_root_.Risch.Analytic.A6c.contArg_exists_open := rfl
#same_binders contArg_exists_open _root_.Risch.Analytic.A6c.contArg_exists_open

-- exclSet_discrete
theorem exclSet_discrete (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) :
    ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c :=
  @_root_.Risch.Analytic.A6c.exclSet_discrete e rc o h c hc J hJo hcond φ hφ
example : type_of% @exclSet_discrete = type_of% @_root_.Risch.Analytic.A6c.exclSet_discrete := rfl
#same_binders exclSet_discrete _root_.Risch.Analytic.A6c.exclSet_discrete

-- cross_reps_exist
theorem cross_reps_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) :
    ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ),
      RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
      (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
        (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J \ exclSet J φ c, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ exclSet J φ c, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) :=
  @_root_.Risch.Analytic.A6c.cross_reps_exist e rc o h c hc J hJo hcond φ hφ htop
example : type_of% @cross_reps_exist = type_of% @_root_.Risch.Analytic.A6c.cross_reps_exist := rfl
#same_binders cross_reps_exist _root_.Risch.Analytic.A6c.cross_reps_exist

-- run_maps_exist
theorem run_maps_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (J : Set ℝ)
    (hJ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) :
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) :=
  @_root_.Risch.Analytic.A6c.run_maps_exist e rc o h c hc hr J hJ
example : type_of% @run_maps_exist = type_of% @_root_.Risch.Analytic.A6c.run_maps_exist := rfl
#same_binders run_maps_exist _root_.Risch.Analytic.A6c.run_maps_exist

-- realForm_cross_unconditional
theorem realForm_cross_unconditional (e : Expr) (rc : RepCert) (o : RepOut)
    (h : repOf e rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) :
      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
        (θ : RootSumX o.n → ℂ → ℝ → ℝ),
        RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
          (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
          ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
          ∀ t ∈ J \ exclSet J φ c, F t = realForm c V U S θ t :=
  @_root_.Risch.Analytic.A6c.realForm_cross_unconditional e rc o h c hc hr J hJo hJc hcond φ hφ htop
example : type_of% @realForm_cross_unconditional = type_of% @_root_.Risch.Analytic.A6c.realForm_cross_unconditional := rfl
#same_binders realForm_cross_unconditional _root_.Risch.Analytic.A6c.realForm_cross_unconditional

-- antideriv_unique
theorem antideriv_unique {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {f F G : ℝ → ℝ}
    (hF : ∀ t ∈ J, HasDerivAt F (f t) t) (hG : ∀ t ∈ J, HasDerivAt G (f t) t) :
    ∃ C : ℝ, ∀ t ∈ J, F t = G t + C :=
  @_root_.Risch.Analytic.A6c.antideriv_unique J hJo hJc f F G hF hG
example : type_of% @antideriv_unique = type_of% @_root_.Risch.Analytic.A6c.antideriv_unique := rfl
#same_binders antideriv_unique _root_.Risch.Analytic.A6c.antideriv_unique

-- cross_integral
theorem cross_integral {J : Set ℝ} (hJc : IsPreconnected J) {f F : ℝ → ℝ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t) {a b : ℝ} (ha : a ∈ J)
    (hb : b ∈ J) : ∫ x in a..b, f x = F b - F a :=
  @_root_.Risch.Analytic.A6c.cross_integral J hJc f F hf hF a b ha hb
example : type_of% @cross_integral = type_of% @_root_.Risch.Analytic.A6c.cross_integral := rfl
#same_binders cross_integral _root_.Risch.Analytic.A6c.cross_integral

-- realForm_cross_integral
theorem realForm_cross_integral (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∀ a ∈ J \ Z, ∀ b ∈ J \ Z,
        ∫ x in a..b, realValAt x e = realForm c V U S θ' b - realForm c V U S θ' a :=
  @_root_.Risch.Analytic.A6c.realForm_cross_integral e rc o h c hc hr J hJo hJc hcond φ hφ htop Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_cross_integral = type_of% @_root_.Risch.Analytic.A6c.realForm_cross_integral := rfl
#same_binders realForm_cross_integral _root_.Risch.Analytic.A6c.realForm_cross_integral


/-! ## Stage A6d-1a (signed off by the lead 2026-12-13, with the review's fixes M-1, M-2)

D-τ `tauq` and `certRHS` are pinned by body; the statements below are copied from
`Risch/Analytic/TrigCross.lean`, in sections with the library's own `open`s. -/

section A6dPre

open Risch.Analytic.A6d Risch.Analytic.A5b

-- D-τ: `tauq`
example (q : ℚ) (z : ℂ) : tauq q z =
    -Complex.I * (Complex.exp (Complex.I * q * z) - 1) / (Complex.exp (Complex.I * q * z) + 1) := rfl
-- `certRHS`
example {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀) {z : ℂ} (φ : Lvl n →+* M z) :
    certRHS c φ = (φ c.v)′ + (c.logs.map fun cu => ((cu.1 : ℚ) : M z) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z) α * Differential.logDeriv (rootArg z φ rs α)).sum := rfl

-- tGerm_eq
theorem tGerm_eq {z₀ : ℂ} (D : ExpDomain z₀) (q : ℚ) :
    tGerm D q = mk z₀ (tauq q) (tauq_mero q z₀) :=
  @_root_.Risch.Analytic.A6d.tGerm_eq z₀ D q
example : type_of% @tGerm_eq = type_of% @_root_.Risch.Analytic.A6d.tGerm_eq := rfl
#same_binders tGerm_eq _root_.Risch.Analytic.A6d.tGerm_eq

-- coherent_of_gens_mero
theorem coherent_of_gens_mero {n : ℕ} (I : Set ℝ) (φ : ∀ s : ℝ, s ∈ I → (Lvl n →+* M (s : ℂ)))
    (g : Fin (n + 1) → ℂ → ℂ)
    (hg : ∀ i s (hs : s ∈ I), ∃ h : MeromorphicAt (g i) s, φ s hs (Lvl.gens n i) = mk (s : ℂ) (g i) h)
    (a : Lvl n) : CohF I fun s hs => φ s hs a :=
  @_root_.Risch.Analytic.A6d.coherent_of_gens_mero n I φ g hg a
example : type_of% @coherent_of_gens_mero = type_of% @_root_.Risch.Analytic.A6d.coherent_of_gens_mero := rfl
#same_binders coherent_of_gens_mero _root_.Risch.Analytic.A6d.coherent_of_gens_mero

-- scaled_identity
open Classical in
theorem scaled_identity {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true) {z₀ : ℂ} {K : Type} [Field K] [Differential K]
    [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hw : w ≠ 0) (hι : ∀ a : K, ι a′ = w * (ι a)′)
    (ψ : Lvl n →+* K) (hψ : ∀ a, ψ (T.D a) = (ψ a)′) (F : M z₀) (htop : ι (ψ f₀) = w * F) :
    F = ((ι.toRingHom.comp ψ) c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) *
        Differential.logDeriv ((ι.toRingHom.comp ψ) cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α *
        Differential.logDeriv (rootArg z₀ (ι.toRingHom.comp ψ) rs α)).sum :=
  @_root_.Risch.Analytic.A6d.scaled_identity n T f₀ c hc z₀ K _ _ _ ι w hw hι ψ hψ F htop
example : type_of% @scaled_identity = type_of% @_root_.Risch.Analytic.A6d.scaled_identity := rfl
#same_binders scaled_identity _root_.Risch.Analytic.A6d.scaled_identity

end A6dPre

section A6dGen

open Classical
open Risch.Analytic.A6d Risch.Analytic.A5b

-- realForm_cross_gen
theorem realForm_cross_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (s : ℂ)) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArg (s : ℂ) (φ s hs) rs α)).sum)
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c :=
  @_root_.Risch.Analytic.A6d.realForm_cross_gen n T f₀ c hc J hJo hJc φ hcoh Fc hF hid Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_cross_gen = type_of% @_root_.Risch.Analytic.A6d.realForm_cross_gen := rfl
#same_binders realForm_cross_gen _root_.Risch.Analytic.A6d.realForm_cross_gen

-- realForm_cross_exists_gen
theorem realForm_cross_exists_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (s : ℂ)) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArg (s : ℂ) (φ s hs) rs α)).sum)
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t :=
  @_root_.Risch.Analytic.A6d.realForm_cross_exists_gen n T f₀ c hc J hJo hJc φ hcoh Fc hF hid Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @realForm_cross_exists_gen = type_of% @_root_.Risch.Analytic.A6d.realForm_cross_exists_gen := rfl
#same_binders realForm_cross_exists_gen _root_.Risch.Analytic.A6d.realForm_cross_exists_gen

-- exclSet_discrete_gen
theorem exclSet_discrete_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true) (J : Set ℝ) (hJo : IsOpen J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a) :
    ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c :=
  @_root_.Risch.Analytic.A6d.exclSet_discrete_gen n T f₀ c hc J hJo φ hcoh
example : type_of% @exclSet_discrete_gen = type_of% @_root_.Risch.Analytic.A6d.exclSet_discrete_gen := rfl
#same_binders exclSet_discrete_gen _root_.Risch.Analytic.A6d.exclSet_discrete_gen

-- cross_reps_exist_gen
theorem cross_reps_exist_gen {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀)
    (hc : checkTowerIntegral T f₀ c = true) (J : Set ℝ) (hJo : IsOpen J)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ)))
    (hcoh : ∀ a : Lvl n, CohF J fun s hs => φ s hs a)
    (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) Fc (hF s hs).meromorphicAt = (φ s hs c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M (s : ℂ)) * Differential.logDeriv (φ s hs cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M (s : ℂ)) α * Differential.logDeriv (rootArg (s : ℂ) (φ s hs) rs α)).sum) :
    ∃ (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
      (θ : RootSumX n → ℂ → ℝ → ℝ),
      RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
      (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
        (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J \ exclSet J φ c, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ exclSet J φ c, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) :=
  @_root_.Risch.Analytic.A6d.cross_reps_exist_gen n T f₀ c hc J hJo φ hcoh Fc hF hid
example : type_of% @cross_reps_exist_gen = type_of% @_root_.Risch.Analytic.A6d.cross_reps_exist_gen := rfl
#same_binders cross_reps_exist_gen _root_.Risch.Analytic.A6d.cross_reps_exist_gen

end A6dGen

section A6dTrig

open Classical
open Risch.Analytic.A6d Risch.Analytic.A5b
open Risch.Analytic.Alg Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.M2I
open Risch.Interval

-- trig_family_exists
theorem trig_family_exists (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (J : Set ℝ) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s ∈ J, KHypsK e s L (D s)) :
    ∃ hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s,
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s)) ∧
      ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs) :=
  @_root_.Risch.Analytic.A6d.trig_family_exists pr pr2 e p hp rc o h c hc hr J L D hk
example : type_of% @trig_family_exists = type_of% @_root_.Risch.Analytic.A6d.trig_family_exists := rfl
#same_binders trig_family_exists _root_.Risch.Analytic.A6d.trig_family_exists

-- trig_coherent
theorem trig_coherent {o : RepOut} (ho : o.n = 0) (q : ℚ) (J : Set ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq q) (tauq_mero q s)) :
    ∀ a : Lvl o.n, CohF J fun s hs => φ s hs a :=
  @_root_.Risch.Analytic.A6d.trig_coherent o ho q J φ hx
example : type_of% @trig_coherent = type_of% @_root_.Risch.Analytic.A6d.trig_coherent := rfl
#same_binders trig_coherent _root_.Risch.Analytic.A6d.trig_coherent

-- trig_cross
theorem trig_cross (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s))
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c :=
  @_root_.Risch.Analytic.A6d.trig_cross pr pr2 e p hp rc o h c hc hr ho J hJo hJc L hF φ hx hid Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @trig_cross = type_of% @_root_.Risch.Analytic.A6d.trig_cross := rfl
#same_binders trig_cross _root_.Risch.Analytic.A6d.trig_cross

-- trig_cross_exists
theorem trig_cross_exists (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s))
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t :=
  @_root_.Risch.Analytic.A6d.trig_cross_exists pr pr2 e p hp rc o h c hc hr ho J hJo hJc L hF φ hx hid Z hZd V U S θ hV hU hS hU0 hS0 hθ
example : type_of% @trig_cross_exists = type_of% @_root_.Risch.Analytic.A6d.trig_cross_exists := rfl
#same_binders trig_cross_exists _root_.Risch.Analytic.A6d.trig_cross_exists

-- trig_cross_unconditional
theorem trig_cross_unconditional (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s))
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs)) :
    (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c) ∧
    ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ),
      RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
      (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
        (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
        ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
        ∀ t ∈ J \ exclSet J φ c, F t = realForm c V U S θ t :=
  @_root_.Risch.Analytic.A6d.trig_cross_unconditional pr pr2 e p hp rc o h c hc hr ho J hJo hJc L hF φ hx hid
example : type_of% @trig_cross_unconditional = type_of% @_root_.Risch.Analytic.A6d.trig_cross_unconditional := rfl
#same_binders trig_cross_unconditional _root_.Risch.Analytic.A6d.trig_cross_unconditional

-- tauq_eq_tan
theorem tauq_eq_tan (q : ℚ) (z : ℂ) (hc : Complex.cos (q * z / 2) ≠ 0) :
    tauq q z = Complex.tan (q * z / 2) :=
  @_root_.Risch.Analytic.A6d.tauq_eq_tan q z hc
example : type_of% @tauq_eq_tan = type_of% @_root_.Risch.Analytic.A6d.tauq_eq_tan := rfl
#same_binders tauq_eq_tan _root_.Risch.Analytic.A6d.tauq_eq_tan

-- tauq_real
theorem tauq_real (q : ℚ) {x : ℝ} (hcos : Real.cos (q * x / 2) ≠ 0) :
    AnalyticAt ℂ (tauq q) x ∧ tauq q x = (Real.tan (q * x / 2) : ℂ) ∧
      HasDerivAt (tauq q) ((q / 2 * (1 + Real.tan (q * x / 2) ^ 2) : ℝ) : ℂ) x :=
  @_root_.Risch.Analytic.A6d.tauq_real q x hcos
example : type_of% @tauq_real = type_of% @_root_.Risch.Analytic.A6d.tauq_real := rfl
#same_binders tauq_real _root_.Risch.Analytic.A6d.tauq_real

-- comp_all
theorem comp_all {n : ℕ} {z w : ℂ} (φ : Lvl n →+* M w) (χ : Lvl n →+* M z) (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g z) (hgz : g z = w)
    (hgen : ∀ i, ∃ A : ℂ → ℂ, ∃ hA : MeromorphicAt A w, φ (Lvl.gens n i) = mk w A hA ∧
      ∃ h' : MeromorphicAt (A ∘ g) z, χ (Lvl.gens n i) = mk z (A ∘ g) h') (a : Lvl n) :
    ∃ A : ℂ → ℂ, ∃ hA : MeromorphicAt A w, φ a = mk w A hA ∧
      ∃ h' : MeromorphicAt (A ∘ g) z, χ a = mk z (A ∘ g) h' :=
  @_root_.Risch.Analytic.A6d.comp_all n z w φ χ g hg hgz hgen a
example : type_of% @comp_all = type_of% @_root_.Risch.Analytic.A6d.comp_all := rfl
#same_binders comp_all _root_.Risch.Analytic.A6d.comp_all

-- trig_pullback
theorem trig_pullback (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) {x : ℝ} (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2))) :
    cvalL L e x = ((realValAt (Real.tan (p.q * x / 2)) p.et *
      (p.q / 2 * (1 + Real.tan (p.q * x / 2) ^ 2)) : ℝ) : ℂ) :=
  @_root_.Risch.Analytic.A6d.trig_pullback pr pr2 e p hp rc o h c hc hr ho x L D hk hcos hcond
example : type_of% @trig_pullback = type_of% @_root_.Risch.Analytic.A6d.trig_pullback := rfl
#same_binders trig_pullback _root_.Risch.Analytic.A6d.trig_pullback

-- trig_cross_of_hyps
theorem trig_cross_of_hyps (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (D : ∀ s : ℝ, ExpDomain (s : ℂ)) (hk : ∀ s ∈ J, KHypsK e s L (D s)) :
    ∃ hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s,
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (tauq p.q) (tauq_mero p.q s)) ∧
      (∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs)) ∧
      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
        (θ : RootSumX o.n → ℂ → ℝ → ℝ),
        RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
          (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
          ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
          ∀ t ∈ J \ exclSet J φ c, F t = realForm c V U S θ t :=
  @_root_.Risch.Analytic.A6d.trig_cross_of_hyps pr pr2 e p hp rc o h c hc hr ho J hJo hJc L D hk
example : type_of% @trig_cross_of_hyps = type_of% @_root_.Risch.Analytic.A6d.trig_cross_of_hyps := rfl
#same_binders trig_cross_of_hyps _root_.Risch.Analytic.A6d.trig_cross_of_hyps

-- trig_real
theorem trig_real (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) {x : ℝ} (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2))) :
    (cvalL L e x).im = 0 :=
  @_root_.Risch.Analytic.A6d.trig_real pr pr2 e p hp rc o h c hc hr ho x L D hk hcos hcond
example : type_of% @trig_real = type_of% @_root_.Risch.Analytic.A6d.trig_real := rfl
#same_binders trig_real _root_.Risch.Analytic.A6d.trig_real

end A6dTrig

end Adr66Check
